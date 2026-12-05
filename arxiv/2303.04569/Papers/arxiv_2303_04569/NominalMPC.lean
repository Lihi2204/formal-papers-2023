module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janine Matschek, Johanna Bethge, Rolf
   Findeisen, "Safe Machine-Learning-supported Model Predictive Force and Motion Control in
   Robotics", arXiv:2303.04569 (v1), https://arxiv.org/abs/2303.04569. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04569.Defs

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nominal Path-Following Model Predictive Control and GP Output Regularity

Stability, recursive feasibility, and asymptotic convergence of sampled-data path-following model
predictive control, smoothness and local Lipschitz regularity of hybrid Gaussian process posterior
mean output models, nominal GP-supported MPC guarantees, and hypothesis-sharpness counterexamples
for constrained robot force and motion control (`arXiv:2303.04569v1`), proved under standard Lean
axioms:

1. **Path-following stage-cost coercivity and control-Lyapunov terminal pairs**:
   `IsPathFollowingStageCost`, `IsPathFollowingStageCost.continuous_augmentedStageCost`,
   `IsPathFollowingStageCost.intervalIntegrable_of_continuousOn`,
   `IsPathFollowingTerminalPair`, `fderiv_augmentedTerminalCost_apply`, and
   `IsPathFollowingTerminalPair.to_isTerminalCLFPair`.
2. **Sampled-data path-following MPC recursive feasibility, dissipation, and convergence**:
   `pathFollowingMPC_step_dissipation`, `pathFollowingMPC_recursiveFeasibility`,
   `isPathFollowingMPCLoop_of_isOptimalPathFollowingOCP`,
   `pathFollowingMPC_closedLoop_constraints_and_monotone_cost`,
   `pathFollowingMPC_tendsto_error_zero_of_bound`, `pathFollowingMPC_tendsto_error_zero`,
   `pathFollowingMPC_satisfiesPathFollowingTask`, and
   `exists_unbounded_closed_state_nonconvergent_mpc`.
3. **Hybrid Gaussian process output regularity and nominal GP-supported MPC**:
   `IsSmoothHybridGPPrior`, `contDiffOn_hybridGPMean`,
   `exists_lipschitzOnWith_hybridGPMean_of_isCompact`,
   `isRegularOutputMap_hybridGPMean_of_convex`, `isRegularOutputMap_hybridGPMean_of_contDiff`,
   `exists_smooth_hybridGPPrior_closed_not_locallyLipschitzOn`,
   `nominalLearnedMPC_recursiveFeasibility`, and `nominalLearnedMPC_tendsto_error_zero`.

## Main declarations

- `Papers.arxiv_2303_04569.IsPathFollowingStageCost`,
  `Papers.arxiv_2303_04569.IsPathFollowingTerminalPair`,
  `Papers.arxiv_2303_04569.IsPathFollowingTerminalPair.to_isTerminalCLFPair`.
- `Papers.arxiv_2303_04569.pathFollowingMPC_step_dissipation`,
  `Papers.arxiv_2303_04569.pathFollowingMPC_recursiveFeasibility`,
  `Papers.arxiv_2303_04569.isPathFollowingMPCLoop_of_isOptimalPathFollowingOCP`,
  `Papers.arxiv_2303_04569.pathFollowingMPC_closedLoop_constraints_and_monotone_cost`,
  `Papers.arxiv_2303_04569.pathFollowingMPC_tendsto_error_zero_of_bound`,
  `Papers.arxiv_2303_04569.pathFollowingMPC_tendsto_error_zero`,
  `Papers.arxiv_2303_04569.pathFollowingMPC_satisfiesPathFollowingTask`,
  `Papers.arxiv_2303_04569.exists_unbounded_closed_state_nonconvergent_mpc`.
- `Papers.arxiv_2303_04569.IsSmoothHybridGPPrior`,
  `Papers.arxiv_2303_04569.contDiffOn_hybridGPMean`,
  `Papers.arxiv_2303_04569.exists_lipschitzOnWith_hybridGPMean_of_isCompact`,
  `Papers.arxiv_2303_04569.isRegularOutputMap_hybridGPMean_of_convex`,
  `Papers.arxiv_2303_04569.isRegularOutputMap_hybridGPMean_of_contDiff`,
  `Papers.arxiv_2303_04569.exists_smooth_hybridGPPrior_closed_not_locallyLipschitzOn`,
  `Papers.arxiv_2303_04569.nominalLearnedMPC_recursiveFeasibility`,
  `Papers.arxiv_2303_04569.nominalLearnedMPC_tendsto_error_zero`.

## Source correspondence

Compiled source in `arXiv:2303.04569v1`:
- `Section_MPC_Force.tex:45-51`: `IsPathFollowingStageCost`,
  `IsPathFollowingStageCost.continuous_augmentedStageCost`,
  `IsPathFollowingStageCost.intervalIntegrable_of_continuousOn`.
- `Section_MPC_Force.tex:24,52-67`: `IsPathFollowingTerminalPair`,
  `fderiv_augmentedTerminalCost_apply`, `IsPathFollowingTerminalPair.to_isTerminalCLFPair`.
- `Section_MPC_Force.tex:71-74`:
  `pathFollowingMPC_step_dissipation`, `pathFollowingMPC_recursiveFeasibility`,
  `isPathFollowingMPCLoop_of_isOptimalPathFollowingOCP`,
  `pathFollowingMPC_closedLoop_constraints_and_monotone_cost`,
  `pathFollowingMPC_tendsto_error_zero_of_bound`, `pathFollowingMPC_tendsto_error_zero`,
  `pathFollowingMPC_satisfiesPathFollowingTask`.
- `Section_GPMPC.tex:15-17`: `IsSmoothHybridGPPrior`.
- `Section_GPMPC.tex:19-30`: `contDiffOn_hybridGPMean`,
  `exists_lipschitzOnWith_hybridGPMean_of_isCompact`,
  `isRegularOutputMap_hybridGPMean_of_convex`, `isRegularOutputMap_hybridGPMean_of_contDiff`.
- `Section_GPMPC.tex:31-35`: `nominalLearnedMPC_recursiveFeasibility`,
  `nominalLearnedMPC_tendsto_error_zero`.

## Formalization Notes

See `README.md#formalization-notes` for details on `arXiv:2303.04569v1`:
- `Section_MPC_Force.tex:71-74`: closedness of `X_set` alone without
  boundedness/compactness of `(X_set, Z_set, V_set)` or a uniform velocity bound allows an
  unbounded optimal sampled-data trajectory whose square-integrable output error has unit peaks
  at all positive integers (`exists_unbounded_closed_state_nonconvergent_mpc`).
- `Section_GPMPC.tex:19-30`: `ContDiffOn ℝ 1` on an
  arbitrary closed non-convex state set `X_set` does not imply `LocallyLipschitzOn` without
  convexity of `X_set` or ambient `C¹` smoothness
  (`exists_smooth_hybridGPPrior_closed_not_locallyLipschitzOn`).
-/

public section

namespace Papers.arxiv_2303_04569

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ContDiff ENNReal NNReal

/-! ### 1. Path-following stage-cost coercivity and terminal CLF conditions -/

section StageAndTerminalAssumptions

variable {nx nu ny nz : ℕ}

/-- Stage-cost continuity, nonnegativity, and class-`𝒦_∞` coercivity in the joint path-following
error and terminal parameter deviation `(e, θ - θ_end)`. -/
def IsPathFollowingStageCost
    (L_pf : EuclideanSpace ℝ (Fin ny) → ℝ → EuclideanSpace ℝ (Fin nu) → ℝ → ℝ)
    (α₁ : ℝ → ℝ) (θ_end : ℝ) : Prop :=
  Continuous
      (fun p : EuclideanSpace ℝ (Fin ny) × ℝ × EuclideanSpace ℝ (Fin nu) × ℝ ↦
        L_pf p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
    (∀ e θ u v, 0 ≤ L_pf e θ u v) ∧
    ODE.IsClassKInf α₁ ∧
    ∀ e θ u v, α₁ ‖WithLp.toLp 2 (e, θ - θ_end)‖ ≤ L_pf e θ u v

theorem isPathFollowingStageCost_def
    (L_pf : EuclideanSpace ℝ (Fin ny) → ℝ → EuclideanSpace ℝ (Fin nu) → ℝ → ℝ)
    (α₁ : ℝ → ℝ) (θ_end : ℝ) :
    IsPathFollowingStageCost L_pf α₁ θ_end =
      (Continuous
          (fun p : EuclideanSpace ℝ (Fin ny) × ℝ × EuclideanSpace ℝ (Fin nu) × ℝ ↦
            L_pf p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (∀ e θ u v, 0 ≤ L_pf e θ u v) ∧
        ODE.IsClassKInf α₁ ∧
        ∀ e θ u v, α₁ ‖WithLp.toLp 2 (e, θ - θ_end)‖ ≤ L_pf e θ u v) := by rfl

@[simp, grind =]
theorem isPathFollowingStageCost_iff
    {L_pf : EuclideanSpace ℝ (Fin ny) → ℝ → EuclideanSpace ℝ (Fin nu) → ℝ → ℝ}
    {α₁ : ℝ → ℝ} {θ_end : ℝ} :
    IsPathFollowingStageCost L_pf α₁ θ_end ↔
      Continuous
          (fun p : EuclideanSpace ℝ (Fin ny) × ℝ × EuclideanSpace ℝ (Fin nu) × ℝ ↦
            L_pf p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (∀ e θ u v, 0 ≤ L_pf e θ u v) ∧
        ODE.IsClassKInf α₁ ∧
        ∀ e θ u v, α₁ ‖WithLp.toLp 2 (e, θ - θ_end)‖ ≤ L_pf e θ u v := by rfl

private noncomputable def augProjFst (nx nz : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nz)) →L[ℝ]
      EuclideanSpace ℝ (Fin nx) :=
  (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin nx)) (EuclideanSpace ℝ (Fin nz))).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ
      (EuclideanSpace ℝ (Fin nx)) (EuclideanSpace ℝ (Fin nz))).toContinuousLinearMap

private noncomputable def augProjSnd (nx nz : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nz)) →L[ℝ]
      EuclideanSpace ℝ (Fin nz) :=
  (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin nx)) (EuclideanSpace ℝ (Fin nz))).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ
      (EuclideanSpace ℝ (Fin nx)) (EuclideanSpace ℝ (Fin nz))).toContinuousLinearMap

private noncomputable def augEmbedInl (nx nz : ℕ) :
    EuclideanSpace ℝ (Fin nx) →L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nz)) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ
    (EuclideanSpace ℝ (Fin nx)) (EuclideanSpace ℝ (Fin nz))).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin nx)) (EuclideanSpace ℝ (Fin nz)))

private noncomputable def augEmbedInr (nx nz : ℕ) :
    EuclideanSpace ℝ (Fin nz) →L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nz)) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ
    (EuclideanSpace ℝ (Fin nx)) (EuclideanSpace ℝ (Fin nz))).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin nx)) (EuclideanSpace ℝ (Fin nz)))

/-- Under `IsPathFollowingStageCost` and continuity of `r_pf`, `l`, `h` on `Θ_set`, `Z_set`,
`X_set`, the uncurried augmented stage cost is continuous on the product of
`augmentedConstraintSet` with `U_set ×ˢ V_set`. -/
theorem IsPathFollowingStageCost.continuous_augmentedStageCost
    {L_pf : EuclideanSpace ℝ (Fin ny) → ℝ → EuclideanSpace ℝ (Fin nu) → ℝ → ℝ} {α₁ : ℝ → ℝ}
    {θ_end : ℝ} (hstage : IsPathFollowingStageCost L_pf α₁ θ_end)
    {r_pf : ℝ → EuclideanSpace ℝ (Fin ny)} {l : EuclideanSpace ℝ (Fin nz) → ℝ}
    {h : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny)}
    {X_set : Set (EuclideanSpace ℝ (Fin nx))} {Y_set : Set (EuclideanSpace ℝ (Fin ny))}
    {Z_set : Set (EuclideanSpace ℝ (Fin nz))} {U_set : Set (EuclideanSpace ℝ (Fin nu))}
    {V_set Θ_set : Set ℝ} (hr : ContinuousOn r_pf Θ_set) (hl : ContinuousOn l Z_set)
    (hh : ContinuousOn h X_set) :
    ContinuousOn (Function.uncurry (augmentedStageCost r_pf l h L_pf))
      ((augmentedConstraintSet X_set Y_set Z_set Θ_set h l) ×ˢ (U_set ×ˢ V_set)) := by
  let S := (augmentedConstraintSet X_set Y_set Z_set Θ_set h l) ×ˢ (U_set ×ˢ V_set)
  have hx : ContinuousOn (fun q : WithLp 2 (EuclideanSpace ℝ (Fin nx) ×
      EuclideanSpace ℝ (Fin nz)) × (EuclideanSpace ℝ (Fin nu) × ℝ) ↦ q.1.ofLp.1) S :=
    ((augProjFst nx nz).continuous.comp continuous_fst).continuousOn
  have hz : ContinuousOn (fun q : WithLp 2 (EuclideanSpace ℝ (Fin nx) ×
      EuclideanSpace ℝ (Fin nz)) × (EuclideanSpace ℝ (Fin nu) × ℝ) ↦ q.1.ofLp.2) S :=
    ((augProjSnd nx nz).continuous.comp continuous_fst).continuousOn
  have hl_q : ContinuousOn (fun q ↦ l q.1.ofLp.2) S :=
    hl.comp hz fun q hq ↦ (mem_augmentedConstraintSet_iff.mp hq.1).2.2.1
  have hr_q : ContinuousOn (fun q ↦ r_pf (l q.1.ofLp.2)) S :=
    hr.comp hl_q fun q hq ↦ (mem_augmentedConstraintSet_iff.mp hq.1).2.2.2
  have hh_q : ContinuousOn (fun q ↦ h q.1.ofLp.1) S :=
    hh.comp hx fun q hq ↦ (mem_augmentedConstraintSet_iff.mp hq.1).1
  have herr : ContinuousOn (fun q ↦ pathFollowingError r_pf l h q.1.ofLp.1 q.1.ofLp.2) S :=
    (hr_q.sub hh_q).congr fun q _ ↦ by simp
  have htuple : ContinuousOn (fun q ↦ (pathFollowingError r_pf l h q.1.ofLp.1 q.1.ofLp.2,
      (l q.1.ofLp.2, (q.2.1, q.2.2)))) S :=
    herr.prodMk (hl_q.prodMk ((continuous_fst.comp continuous_snd).continuousOn.prodMk
      (continuous_snd.comp continuous_snd).continuousOn))
  exact ((isPathFollowingStageCost_iff.mp hstage).1.comp_continuousOn htuple).congr fun q _ ↦ by
    rcases q with ⟨xz, u, v⟩; simp

/-- Interval integrability of the path-following stage cost along any feasible open-loop
trajectory on `[0, T]` (`0 ≤ T`) with continuous inputs `(u, v)`. -/
theorem IsPathFollowingStageCost.intervalIntegrable_of_continuousOn
    {L_pf : EuclideanSpace ℝ (Fin ny) → ℝ → EuclideanSpace ℝ (Fin nu) → ℝ → ℝ} {α₁ : ℝ → ℝ}
    {θ_end : ℝ} (hstage : IsPathFollowingStageCost L_pf α₁ θ_end)
    {f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nx)}
    {g : EuclideanSpace ℝ (Fin nz) → ℝ → EuclideanSpace ℝ (Fin nz)}
    {r_pf : ℝ → EuclideanSpace ℝ (Fin ny)} {l : EuclideanSpace ℝ (Fin nz) → ℝ}
    {h : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny)}
    {X_set : Set (EuclideanSpace ℝ (Fin nx))} {U_set : Set (EuclideanSpace ℝ (Fin nu))}
    {Y_set : Set (EuclideanSpace ℝ (Fin ny))} {Z_set : Set (EuclideanSpace ℝ (Fin nz))}
    {V_set Θ_set : Set ℝ}
    {F_pf : Set (WithLp 2 (EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nz)))}
    {T : ℝ} (hT : 0 ≤ T) {x₀ : EuclideanSpace ℝ (Fin nx)} {z₀ : EuclideanSpace ℝ (Fin nz)}
    {x : ℝ → EuclideanSpace ℝ (Fin nx)} {z : ℝ → EuclideanSpace ℝ (Fin nz)}
    {u : ℝ → EuclideanSpace ℝ (Fin nu)} {v : ℝ → ℝ}
    (hfeas : IsFeasiblePathFollowingOCP f g h l X_set U_set Y_set Z_set V_set Θ_set F_pf T
      x₀ z₀ x z u v)
    (hr : ContinuousOn r_pf Θ_set) (hl : ContinuousOn l Z_set) (hh : ContinuousOn h X_set)
    (hu : ContinuousOn u (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T)) :
    IntervalIntegrable
      (fun τ ↦ L_pf (pathFollowingError r_pf l h (x τ) (z τ)) (l (z τ)) (u τ) (v τ))
      volume 0 T := by
  obtain ⟨haug_ac, haug_c, _⟩ := Dynamics.isFeasibleOCP_iff.mp
    ((isFeasiblePathFollowingOCP_iff_augmented f g h l X_set U_set Y_set Z_set V_set
      Θ_set F_pf T x₀ z₀ x z u v).mp hfeas)
  have hx_cont : ContinuousOn (augmentedTraj x z) (Icc 0 T) := by
    simpa only [uIcc_of_le hT] using haug_ac.continuousOn
  have huv_cont : ContinuousOn (augmentedInput u v) (Icc 0 T) :=
    (hu.prodMk hv).congr fun τ _ ↦ by simp
  have hcomp : ContinuousOn
      (fun τ ↦ augmentedStageCost r_pf l h L_pf (augmentedTraj x z τ) (augmentedInput u v τ))
      (uIcc 0 T) := by
    rw [uIcc_of_le hT]
    exact (hstage.continuous_augmentedStageCost hr hl hh).comp
      (hx_cont.prodMk huv_cont) fun τ hτ ↦ ⟨(haug_c τ hτ).1, (haug_c τ hτ).2⟩
  simpa only [augmentedStageCost_apply, augmentedTraj_apply, augmentedInput_apply] using
    hcomp.intervalIntegrable

/-- Partial-derivative decomposition of the Fréchet derivative of `augmentedTerminalCost E_pf`
on the `ℓ²`-product state space `WithLp 2 (EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nz))`.
-/
theorem fderiv_augmentedTerminalCost_apply
    {E_pf : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nz) → ℝ}
    (hE : ContDiff ℝ 1 (augmentedTerminalCost E_pf))
    (x dx : EuclideanSpace ℝ (Fin nx)) (z dz : EuclideanSpace ℝ (Fin nz)) :
    fderiv ℝ (augmentedTerminalCost E_pf) (WithLp.toLp 2 (x, z)) (WithLp.toLp 2 (dx, dz)) =
      fderiv ℝ (fun x' ↦ E_pf x' z) x dx + fderiv ℝ (fun z' ↦ E_pf x z') z dz := by
  have hdiff := (hE.differentiable one_ne_zero) (WithLp.toLp 2 (x, z))
  let D := fderiv ℝ (augmentedTerminalCost E_pf) (WithLp.toLp 2 (x, z))
  have hsum : ∀ (a : EuclideanSpace ℝ (Fin nx)) (b : EuclideanSpace ℝ (Fin nz)),
      augEmbedInl nx nz a + augEmbedInr nx nz b = WithLp.toLp 2 (a, b) := fun a b ↦ by
    apply WithLp.ofLp_injective; ext <;> simp [augEmbedInl, augEmbedInr]
  have hdiff_pt : HasFDerivAt (augmentedTerminalCost E_pf) D
      (augEmbedInl nx nz x + augEmbedInr nx nz z) := (hsum x z).symm ▸ hdiff.hasFDerivAt
  have hc₁ : HasFDerivAt (fun x' ↦ E_pf x' z) (D.comp (augEmbedInl nx nz)) x :=
    (hdiff_pt.comp x ((augEmbedInl nx nz).hasFDerivAt.add_const (augEmbedInr nx nz z)))
      |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x' ↦ by simp [hsum x' z])
  have hc₂ : HasFDerivAt (fun z' ↦ E_pf x z') (D.comp (augEmbedInr nx nz)) z :=
    (hdiff_pt.comp z ((augEmbedInr nx nz).hasFDerivAt.const_add (augEmbedInl nx nz x)))
      |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z' ↦ by simp [hsum x z'])
  rw [hc₁.fderiv, hc₂.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  change D (WithLp.toLp 2 (dx, dz)) = _
  rw [← hsum dx dz, map_add]

section TerminalPairDef

variable (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nx))
  (g : EuclideanSpace ℝ (Fin nz) → ℝ → EuclideanSpace ℝ (Fin nz))
  (r_pf : ℝ → EuclideanSpace ℝ (Fin ny)) (l : EuclideanSpace ℝ (Fin nz) → ℝ)
  (h : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny))
  (L_pf : EuclideanSpace ℝ (Fin ny) → ℝ → EuclideanSpace ℝ (Fin nu) → ℝ → ℝ)
  (E_pf : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nz) → ℝ)
  (X_set : Set (EuclideanSpace ℝ (Fin nx))) (U_set : Set (EuclideanSpace ℝ (Fin nu)))
  (Y_set : Set (EuclideanSpace ℝ (Fin ny))) (Z_set : Set (EuclideanSpace ℝ (Fin nz)))
  (V_set Θ_set : Set ℝ)
  (F_pf : Set (WithLp 2 (EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nz))))

/-- Terminal cost and terminal region assumption for path-following sampled-data MPC on
`[0, Ts)`: `E_pf` is jointly `C¹` and nonnegative on `X_set × Z_set`, `F_pf` is closed and
contained in `augmentedConstraintSet`, and `F_pf` is control invariant on `[0, Ts)` with
control-Lyapunov dissipation of `E_pf` against `L_pf`. -/
def IsPathFollowingTerminalPair (Ts : ℝ) : Prop :=
  ContDiff ℝ 1 (augmentedTerminalCost E_pf) ∧
    (∀ x ∈ X_set, ∀ z ∈ Z_set, 0 ≤ E_pf x z) ∧ IsClosed F_pf ∧
    F_pf ⊆ augmentedConstraintSet X_set Y_set Z_set Θ_set h l ∧
    ∀ xz₀ ∈ F_pf, ∃ (x : ℝ → EuclideanSpace ℝ (Fin nx)) (z : ℝ → EuclideanSpace ℝ (Fin nz))
      (u_F : ℝ → EuclideanSpace ℝ (Fin nu)) (v_F : ℝ → ℝ),
      Dynamics.IsACTrajectoryOn f 0 Ts xz₀.ofLp.1 x u_F ∧
        Dynamics.IsACTrajectoryOn g 0 Ts xz₀.ofLp.2 z v_F ∧
        IntervalIntegrable
          (fun τ ↦ L_pf (pathFollowingError r_pf l h (x τ) (z τ)) (l (z τ)) (u_F τ) (v_F τ))
          volume 0 Ts ∧
        ∀ τ ∈ Ico 0 Ts,
          WithLp.toLp 2 (x τ, z τ) ∈ F_pf ∧ u_F τ ∈ U_set ∧ v_F τ ∈ V_set ∧
            fderiv ℝ (fun x' ↦ E_pf x' (z τ)) (x τ) (f (x τ) (u_F τ)) +
              fderiv ℝ (fun z' ↦ E_pf (x τ) z') (z τ) (g (z τ) (v_F τ)) +
              L_pf (pathFollowingError r_pf l h (x τ) (z τ)) (l (z τ)) (u_F τ) (v_F τ) ≤ 0

theorem isPathFollowingTerminalPair_def (Ts : ℝ) :
    IsPathFollowingTerminalPair f g r_pf l h L_pf E_pf X_set U_set Y_set Z_set V_set Θ_set F_pf
      Ts =
      (ContDiff ℝ 1 (augmentedTerminalCost E_pf) ∧
        (∀ x ∈ X_set, ∀ z ∈ Z_set, 0 ≤ E_pf x z) ∧ IsClosed F_pf ∧
        F_pf ⊆ augmentedConstraintSet X_set Y_set Z_set Θ_set h l ∧
        ∀ xz₀ ∈ F_pf, ∃ (x : ℝ → EuclideanSpace ℝ (Fin nx)) (z : ℝ → EuclideanSpace ℝ (Fin nz))
          (u_F : ℝ → EuclideanSpace ℝ (Fin nu)) (v_F : ℝ → ℝ),
          Dynamics.IsACTrajectoryOn f 0 Ts xz₀.ofLp.1 x u_F ∧
            Dynamics.IsACTrajectoryOn g 0 Ts xz₀.ofLp.2 z v_F ∧
            IntervalIntegrable
              (fun τ ↦ L_pf (pathFollowingError r_pf l h (x τ) (z τ)) (l (z τ)) (u_F τ) (v_F τ))
              volume 0 Ts ∧
            ∀ τ ∈ Ico 0 Ts,
              WithLp.toLp 2 (x τ, z τ) ∈ F_pf ∧ u_F τ ∈ U_set ∧ v_F τ ∈ V_set ∧
                fderiv ℝ (fun x' ↦ E_pf x' (z τ)) (x τ) (f (x τ) (u_F τ)) +
                  fderiv ℝ (fun z' ↦ E_pf (x τ) z') (z τ) (g (z τ) (v_F τ)) +
                  L_pf (pathFollowingError r_pf l h (x τ) (z τ)) (l (z τ)) (u_F τ) (v_F τ) ≤
                    0) := by rfl

variable {f g r_pf l h L_pf E_pf X_set U_set Y_set Z_set V_set Θ_set F_pf}

@[simp, grind =]
theorem isPathFollowingTerminalPair_iff {Ts : ℝ} :
    IsPathFollowingTerminalPair f g r_pf l h L_pf E_pf X_set U_set Y_set Z_set V_set Θ_set F_pf
      Ts ↔
      ContDiff ℝ 1 (augmentedTerminalCost E_pf) ∧
        (∀ x ∈ X_set, ∀ z ∈ Z_set, 0 ≤ E_pf x z) ∧ IsClosed F_pf ∧
        F_pf ⊆ augmentedConstraintSet X_set Y_set Z_set Θ_set h l ∧
        ∀ xz₀ ∈ F_pf, ∃ (x : ℝ → EuclideanSpace ℝ (Fin nx)) (z : ℝ → EuclideanSpace ℝ (Fin nz))
          (u_F : ℝ → EuclideanSpace ℝ (Fin nu)) (v_F : ℝ → ℝ),
          Dynamics.IsACTrajectoryOn f 0 Ts xz₀.ofLp.1 x u_F ∧
            Dynamics.IsACTrajectoryOn g 0 Ts xz₀.ofLp.2 z v_F ∧
            IntervalIntegrable
              (fun τ ↦ L_pf (pathFollowingError r_pf l h (x τ) (z τ)) (l (z τ)) (u_F τ) (v_F τ))
              volume 0 Ts ∧
            ∀ τ ∈ Ico 0 Ts,
              WithLp.toLp 2 (x τ, z τ) ∈ F_pf ∧ u_F τ ∈ U_set ∧ v_F τ ∈ V_set ∧
                fderiv ℝ (fun x' ↦ E_pf x' (z τ)) (x τ) (f (x τ) (u_F τ)) +
                  fderiv ℝ (fun z' ↦ E_pf (x τ) z') (z τ) (g (z τ) (v_F τ)) +
                  L_pf (pathFollowingError r_pf l h (x τ) (z τ)) (l (z τ)) (u_F τ) (v_F τ) ≤
                    0 := by rfl

/-- Bridging `IsPathFollowingTerminalPair` on `[0, Ts)` to `Dynamics.IsTerminalCLFPair` on the
augmented `ℓ²`-product control system via `Dynamics.IsTerminalCLFPair.of_Ico`. -/
theorem IsPathFollowingTerminalPair.to_isTerminalCLFPair {Ts : ℝ} (hTs : 0 < Ts)
    (hterm : IsPathFollowingTerminalPair f g r_pf l h L_pf E_pf X_set U_set Y_set Z_set V_set
      Θ_set F_pf Ts) :
    Dynamics.IsTerminalCLFPair (augmentedDynamics f g) (augmentedStageCost r_pf l h L_pf)
      (augmentedTerminalCost E_pf) (augmentedConstraintSet X_set Y_set Z_set Θ_set h l)
      (U_set ×ˢ V_set) F_pf Ts := by
  obtain ⟨hE_diff, hE_nonneg, hF_closed, hFX, hinv⟩ := isPathFollowingTerminalPair_iff.mp hterm
  refine Dynamics.IsTerminalCLFPair.of_Ico hTs hF_closed hE_diff (fun xz hxz ↦ ?_) hFX
    fun xz₀ hxz₀ ↦ ?_
  · rw [augmentedTerminalCost_apply]
    exact hE_nonneg xz.ofLp.1 (mem_augmentedConstraintSet_iff.mp (hFX hxz)).1
      xz.ofLp.2 (mem_augmentedConstraintSet_iff.mp (hFX hxz)).2.2.1
  · obtain ⟨x, z, u_F, v_F, hx, hz, hL, hτ_all⟩ := hinv xz₀ hxz₀
    refine ⟨augmentedTraj x z, augmentedInput u_F v_F, ?_, fun τ hτ ↦ ?_,
      by simpa only [augmentedStageCost_apply, augmentedTraj_apply, augmentedInput_apply] using hL,
      fun τ hτ ↦ ?_⟩
    · exact (isACTrajectoryOn_augmentedDynamics_iff f g 0 Ts xz₀.ofLp.1 xz₀.ofLp.2 x z
        u_F v_F).mpr ⟨hx, hz⟩
    · rw [augmentedTraj_apply, augmentedInput_apply]
      exact ⟨(hτ_all τ hτ).1, (hτ_all τ hτ).2.1, (hτ_all τ hτ).2.2.1⟩
    · simp only [augmentedTraj_apply, augmentedDynamics_apply, augmentedInput_apply,
        augmentedStageCost_apply, fderiv_augmentedTerminalCost_apply hE_diff]
      exact (hτ_all τ hτ).2.2.2

end TerminalPairDef

end StageAndTerminalAssumptions

/-! ### 2. Nominal path-following sampled-data MPC recursive feasibility and convergence -/

section NominalPathFollowingMPC

variable {nx nu ny nz : ℕ}
  {f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nx)}
  {g : EuclideanSpace ℝ (Fin nz) → ℝ → EuclideanSpace ℝ (Fin nz)}
  {r_pf : ℝ → EuclideanSpace ℝ (Fin ny)} {l : EuclideanSpace ℝ (Fin nz) → ℝ}
  {h : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny)}
  {L_pf : EuclideanSpace ℝ (Fin ny) → ℝ → EuclideanSpace ℝ (Fin nu) → ℝ → ℝ}
  {E_pf : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nz) → ℝ}
  {X_set : Set (EuclideanSpace ℝ (Fin nx))} {U_set : Set (EuclideanSpace ℝ (Fin nu))}
  {Y_set : Set (EuclideanSpace ℝ (Fin ny))} {Z_set : Set (EuclideanSpace ℝ (Fin nz))}
  {V_set Θ_set : Set ℝ}
  {F_pf : Set (WithLp 2 (EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nz)))}

/-- One-step shifted-tail feasibility and cost dissipation for path-following sampled-data MPC. -/
theorem pathFollowingMPC_step_dissipation {Ts T : ℝ} (hTs : 0 < Ts) (hTsT : Ts ≤ T)
    (hterm : IsPathFollowingTerminalPair f g r_pf l h L_pf E_pf X_set U_set Y_set Z_set V_set
      Θ_set F_pf Ts)
    {x₀ : EuclideanSpace ℝ (Fin nx)} {z₀ : EuclideanSpace ℝ (Fin nz)}
    {x : ℝ → EuclideanSpace ℝ (Fin nx)} {z : ℝ → EuclideanSpace ℝ (Fin nz)}
    {u : ℝ → EuclideanSpace ℝ (Fin nu)} {v : ℝ → ℝ}
    (hfeas : IsFeasiblePathFollowingOCP f g h l X_set U_set Y_set Z_set V_set Θ_set F_pf T
      x₀ z₀ x z u v)
    (hL : IntervalIntegrable
      (fun τ ↦ L_pf (pathFollowingError r_pf l h (x τ) (z τ)) (l (z τ)) (u τ) (v τ))
      volume 0 T) :
    ∃ (x_hat : ℝ → EuclideanSpace ℝ (Fin nx)) (z_hat : ℝ → EuclideanSpace ℝ (Fin nz))
      (u_hat : ℝ → EuclideanSpace ℝ (Fin nu)) (v_hat : ℝ → ℝ),
      IsFeasiblePathFollowingOCP f g h l X_set U_set Y_set Z_set V_set Θ_set F_pf T
        (x Ts) (z Ts) x_hat z_hat u_hat v_hat ∧
        IntervalIntegrable
          (fun τ ↦
            L_pf (pathFollowingError r_pf l h (x_hat τ) (z_hat τ)) (l (z_hat τ))
              (u_hat τ) (v_hat τ)) volume 0 T ∧
        pathFollowingCost r_pf l h L_pf E_pf T x_hat z_hat u_hat v_hat ≤
          pathFollowingCost r_pf l h L_pf E_pf T x z u v -
            ∫ τ in (0 : ℝ)..Ts,
              L_pf (pathFollowingError r_pf l h (x τ) (z τ)) (l (z τ)) (u τ) (v τ) := by
  have hfeas_aug := (isFeasiblePathFollowingOCP_iff_augmented f g h l X_set U_set Y_set Z_set
    V_set Θ_set F_pf T x₀ z₀ x z u v).mp hfeas
  have hL_aug : IntervalIntegrable
      (fun τ ↦ augmentedStageCost r_pf l h L_pf (augmentedTraj x z τ) (augmentedInput u v τ))
      volume 0 T := by
    simpa only [augmentedStageCost_apply, augmentedTraj_apply, augmentedInput_apply] using hL
  obtain ⟨xz_hat, uv_hat, hfeas_hat, hL_hat, hdiss⟩ :=
    Dynamics.exists_isFeasibleOCP_step_dissipation hTs.le hTsT
      (hterm.to_isTerminalCLFPair hTs) hfeas_aug hL_aug
  let x_hat : ℝ → EuclideanSpace ℝ (Fin nx) := fun τ ↦ (xz_hat τ).ofLp.1
  let z_hat : ℝ → EuclideanSpace ℝ (Fin nz) := fun τ ↦ (xz_hat τ).ofLp.2
  let u_hat : ℝ → EuclideanSpace ℝ (Fin nu) := fun τ ↦ (uv_hat τ).1
  let v_hat : ℝ → ℝ := fun τ ↦ (uv_hat τ).2
  have hxz_eq : augmentedTraj x_hat z_hat = xz_hat := by funext τ; rw [augmentedTraj_apply]
  have huv_eq : augmentedInput u_hat v_hat = uv_hat := by funext τ; rw [augmentedInput_apply]
  refine ⟨x_hat, z_hat, u_hat, v_hat, ?_, ?_, ?_⟩
  · rw [isFeasiblePathFollowingOCP_iff_augmented, hxz_eq, huv_eq]
    simpa only [augmentedTraj_apply] using hfeas_hat
  · simpa only [← hxz_eq, ← huv_eq, augmentedStageCost_apply, augmentedTraj_apply,
      augmentedInput_apply] using hL_hat
  · rw [pathFollowingCost_eq_bolzaCost, pathFollowingCost_eq_bolzaCost, hxz_eq, huv_eq]
    simpa only [augmentedStageCost_apply, augmentedTraj_apply, augmentedInput_apply] using hdiss

/-- Recursive feasibility of path-following sampled-data MPC: from any initial feasible,
stage-integrable open-loop trajectory `(x_init, z_init, u_init, v_init)` at `(x₀, z₀)`, there
exists a full receding-horizon loop `IsPathFollowingMPCLoop` that is feasible at all sampling
instants `k : ℕ`. -/
theorem pathFollowingMPC_recursiveFeasibility {Ts T : ℝ} (hTs : 0 < Ts) (hTsT : Ts ≤ T)
    (hterm : IsPathFollowingTerminalPair f g r_pf l h L_pf E_pf X_set U_set Y_set Z_set V_set
      Θ_set F_pf Ts)
    {x₀ : EuclideanSpace ℝ (Fin nx)} {z₀ : EuclideanSpace ℝ (Fin nz)}
    {x_init : ℝ → EuclideanSpace ℝ (Fin nx)} {z_init : ℝ → EuclideanSpace ℝ (Fin nz)}
    {u_init : ℝ → EuclideanSpace ℝ (Fin nu)} {v_init : ℝ → ℝ}
    (hfeas₀ : IsFeasiblePathFollowingOCP f g h l X_set U_set Y_set Z_set V_set Θ_set F_pf T
      x₀ z₀ x_init z_init u_init v_init)
    (hL₀ : IntervalIntegrable
      (fun τ ↦ L_pf (pathFollowingError r_pf l h (x_init τ) (z_init τ)) (l (z_init τ))
        (u_init τ) (v_init τ)) volume 0 T) :
    ∃ (x_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin nx))
      (z_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin nz))
      (u_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin nu)) (v_seq : ℕ → ℝ → ℝ),
      x_seq 0 = x_init ∧ z_seq 0 = z_init ∧ u_seq 0 = u_init ∧ v_seq 0 = v_init ∧
        IsPathFollowingMPCLoop f g r_pf l h L_pf E_pf X_set U_set Y_set Z_set V_set Θ_set F_pf
          Ts T x₀ z₀ x_seq z_seq u_seq v_seq ∧
        ∀ k : ℕ, IsFeasiblePathFollowingOCP f g h l X_set U_set Y_set Z_set V_set Θ_set F_pf T
          (x_seq k 0) (z_seq k 0) (x_seq k) (z_seq k) (u_seq k) (v_seq k) := by
  have hfeas₀_aug := (isFeasiblePathFollowingOCP_iff_augmented f g h l X_set U_set Y_set Z_set
    V_set Θ_set F_pf T x₀ z₀ x_init z_init u_init v_init).mp hfeas₀
  have hL₀_aug : IntervalIntegrable
      (fun τ ↦ augmentedStageCost r_pf l h L_pf
        (augmentedTraj x_init z_init τ) (augmentedInput u_init v_init τ)) volume 0 T := by
    simpa only [augmentedStageCost_apply, augmentedTraj_apply, augmentedInput_apply] using hL₀
  obtain ⟨xz_seq, uv_seq, hxz0, huv0, hseq⟩ :=
    Dynamics.exists_isSampledDataMPCSequence_of_feasible hTs.le hTsT
      (hterm.to_isTerminalCLFPair hTs) hfeas₀_aug hL₀_aug
  let x_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin nx) := fun k τ ↦ (xz_seq k τ).ofLp.1
  let z_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin nz) := fun k τ ↦ (xz_seq k τ).ofLp.2
  let u_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin nu) := fun k τ ↦ (uv_seq k τ).1
  let v_seq : ℕ → ℝ → ℝ := fun k τ ↦ (uv_seq k τ).2
  have hxz_eq : (fun k ↦ augmentedTraj (x_seq k) (z_seq k)) = xz_seq := by
    funext k τ; rw [augmentedTraj_apply]
  have huv_eq : (fun k ↦ augmentedInput (u_seq k) (v_seq k)) = uv_seq := by
    funext k τ; rw [augmentedInput_apply]
  have hloop : IsPathFollowingMPCLoop f g r_pf l h L_pf E_pf X_set U_set Y_set Z_set V_set
      Θ_set F_pf Ts T x₀ z₀ x_seq z_seq u_seq v_seq := by
    rw [isPathFollowingMPCLoop_iff_augmented, hxz_eq, huv_eq]
    exact hseq
  refine ⟨x_seq, z_seq, u_seq, v_seq, ?_, ?_, ?_, ?_, hloop,
    fun k ↦ ((isPathFollowingMPCLoop_iff.mp hloop).2.2 k).1⟩
  · funext τ; simpa [x_seq] using congr_arg (fun p ↦ (p τ).ofLp.1) hxz0
  · funext τ; simpa [z_seq] using congr_arg (fun p ↦ (p τ).ofLp.2) hxz0
  · funext τ; simpa [u_seq] using congr_arg (fun p ↦ (p τ).1) huv0
  · funext τ; simpa [v_seq] using congr_arg (fun p ↦ (p τ).2) huv0

/-- Any receding-horizon sequence of optimal open-loop solutions `IsOptimalPathFollowingOCP`
with sampling state transitions `x_seq (k + 1) 0 = x_seq k Ts` and
`z_seq (k + 1) 0 = z_seq k Ts` forms an `IsPathFollowingMPCLoop`. -/
theorem isPathFollowingMPCLoop_of_isOptimalPathFollowingOCP {Ts T : ℝ} (hTs : 0 < Ts)
    (hTsT : Ts ≤ T)
    (hterm : IsPathFollowingTerminalPair f g r_pf l h L_pf E_pf X_set U_set Y_set Z_set V_set
      Θ_set F_pf Ts)
    {x₀ : EuclideanSpace ℝ (Fin nx)} {z₀ : EuclideanSpace ℝ (Fin nz)}
    {x_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin nx)} {z_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin nz)}
    {u_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin nu)} {v_seq : ℕ → ℝ → ℝ}
    (hx₀ : x_seq 0 0 = x₀) (hz₀ : z_seq 0 0 = z₀)
    (htrans_x : ∀ k : ℕ, x_seq (k + 1) 0 = x_seq k Ts)
    (htrans_z : ∀ k : ℕ, z_seq (k + 1) 0 = z_seq k Ts)
    (hopt : ∀ k : ℕ, IsOptimalPathFollowingOCP f g r_pf l h L_pf E_pf X_set U_set Y_set Z_set
      V_set Θ_set F_pf T (x_seq k 0) (z_seq k 0) (x_seq k) (z_seq k) (u_seq k) (v_seq k)) :
    IsPathFollowingMPCLoop f g r_pf l h L_pf E_pf X_set U_set Y_set Z_set V_set Θ_set F_pf
      Ts T x₀ z₀ x_seq z_seq u_seq v_seq := by
  rw [isPathFollowingMPCLoop_iff_augmented]
  refine Dynamics.isSampledDataMPCSequence_of_isOptimalOCP hTs.le hTsT
    (hterm.to_isTerminalCLFPair hTs) ?_ (fun k ↦ ?_) fun k ↦ ?_
  · simp [hx₀, hz₀]
  · simp [htrans_x k, htrans_z k]
  · rw [augmentedTraj_apply]
    exact (isOptimalPathFollowingOCP_iff_augmented f g r_pf l h L_pf E_pf X_set U_set Y_set
      Z_set V_set Θ_set F_pf T (x_seq k 0) (z_seq k 0) (x_seq k) (z_seq k) (u_seq k)
      (v_seq k)).mp (hopt k)

/-- Global Carathéodory plant and virtual trajectories, hard state/input/output/virtual
constraints on `[0, ∞)`, nonnegativity and monotonicity (`Antitone`) of the finite-horizon loop
cost, and `L¹([0, ∞))` integrability of the closed-loop stage cost along any
`IsPathFollowingMPCLoop`. -/
theorem pathFollowingMPC_closedLoop_constraints_and_monotone_cost {α₁ : ℝ → ℝ}
    {θ_end Ts T : ℝ} (hTs : 0 < Ts) (hTsT : Ts ≤ T)
    (hstage : IsPathFollowingStageCost L_pf α₁ θ_end)
    (hterm : IsPathFollowingTerminalPair f g r_pf l h L_pf E_pf X_set U_set Y_set Z_set V_set
      Θ_set F_pf Ts)
    {x₀ : EuclideanSpace ℝ (Fin nx)} {z₀ : EuclideanSpace ℝ (Fin nz)}
    {x_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin nx)} {z_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin nz)}
    {u_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin nu)} {v_seq : ℕ → ℝ → ℝ}
    (hloop : IsPathFollowingMPCLoop f g r_pf l h L_pf E_pf X_set U_set Y_set Z_set V_set Θ_set
      F_pf Ts T x₀ z₀ x_seq z_seq u_seq v_seq) :
    IsGlobalSystemTrajectory f x₀
        (Dynamics.sampledDataState Ts x_seq) (Dynamics.sampledDataControl Ts u_seq) ∧
      (∀ b ≥ (0 : ℝ), Dynamics.IsACTrajectoryOn g 0 b z₀
        (Dynamics.sampledDataState Ts z_seq) (Dynamics.sampledDataControl Ts v_seq)) ∧
      (∀ t ≥ 0,
        Dynamics.sampledDataState Ts x_seq t ∈ X_set ∧
          Dynamics.sampledDataControl Ts u_seq t ∈ U_set ∧
          h (Dynamics.sampledDataState Ts x_seq t) ∈ Y_set ∧
          Dynamics.sampledDataState Ts z_seq t ∈ Z_set ∧
          Dynamics.sampledDataControl Ts v_seq t ∈ V_set ∧
          l (Dynamics.sampledDataState Ts z_seq t) ∈ Θ_set) ∧
      (∀ k : ℕ, 0 ≤ pathFollowingCost r_pf l h L_pf E_pf T
        (x_seq k) (z_seq k) (u_seq k) (v_seq k)) ∧
      Antitone (fun k ↦ pathFollowingCost r_pf l h L_pf E_pf T
        (x_seq k) (z_seq k) (u_seq k) (v_seq k)) ∧
      IntegrableOn
        (fun t ↦ L_pf
          (pathFollowingError r_pf l h
            (Dynamics.sampledDataState Ts x_seq t) (Dynamics.sampledDataState Ts z_seq t))
          (l (Dynamics.sampledDataState Ts z_seq t))
          (Dynamics.sampledDataControl Ts u_seq t) (Dynamics.sampledDataControl Ts v_seq t))
        (Ici 0) volume := by
  have hseq := (isPathFollowingMPCLoop_iff_augmented f g r_pf l h L_pf E_pf X_set U_set Y_set
    Z_set V_set Θ_set F_pf Ts T x₀ z₀ x_seq z_seq u_seq v_seq).mp hloop
  have hL_nonneg : ∀ xz ∈ augmentedConstraintSet X_set Y_set Z_set Θ_set h l,
      ∀ uv ∈ U_set ×ˢ V_set, 0 ≤ augmentedStageCost r_pf l h L_pf xz uv := by
    intro xz _ uv _
    rw [augmentedStageCost_apply]
    exact (isPathFollowingStageCost_iff.mp hstage).2.1 _ _ _ _
  have hE_nonneg : ∀ xz ∈ F_pf, 0 ≤ augmentedTerminalCost E_pf xz :=
    (Dynamics.isTerminalCLFPair_iff.mp (hterm.to_isTerminalCLFPair hTs)).2.1
  have hAC : ∀ b ≥ (0 : ℝ),
      Dynamics.IsACTrajectoryOn f 0 b x₀
        (Dynamics.sampledDataState Ts x_seq) (Dynamics.sampledDataControl Ts u_seq) ∧
      Dynamics.IsACTrajectoryOn g 0 b z₀
        (Dynamics.sampledDataState Ts z_seq) (Dynamics.sampledDataControl Ts v_seq) := by
    intro b hb
    have hb_aug := Dynamics.sampledDataMPC_isACTrajectoryOn hTs hTsT hseq hb
    rw [sampledDataState_augmentedTraj, sampledDataControl_augmentedInput,
      isACTrajectoryOn_augmentedDynamics_iff] at hb_aug
    exact hb_aug
  refine ⟨isGlobalSystemTrajectory_iff.mpr fun b hb ↦ (hAC b hb).1,
    fun b hb ↦ (hAC b hb).2, fun t ht ↦ ?_, fun k ↦ ?_, ?_, ?_⟩
  · have hm := Dynamics.sampledDataMPC_mem_constraints hTs hTsT hseq ht
    rw [sampledDataState_augmentedTraj, sampledDataControl_augmentedInput,
      mem_augmentedConstraintSet_iff, augmentedTraj_apply, augmentedInput_apply, mem_prod] at hm
    exact ⟨hm.1.1, hm.2.1, hm.1.2.1, hm.1.2.2.1, hm.2.2, hm.1.2.2.2⟩
  · rw [pathFollowingCost_eq_bolzaCost]
    exact Dynamics.sampledDataMPC_bolzaCost_nonneg (hTs.le.trans hTsT) hseq hL_nonneg hE_nonneg k
  · simpa only [pathFollowingCost_eq_bolzaCost] using
      Dynamics.sampledDataMPC_bolzaCost_antitone hTs.le hTsT hseq hL_nonneg
  · have hint := Dynamics.sampledDataMPC_integrable_stageCost hTs hTsT hseq hL_nonneg hE_nonneg
    simpa only [sampledDataState_augmentedTraj, sampledDataControl_augmentedInput,
      augmentedStageCost_apply, augmentedTraj_apply, augmentedInput_apply] using hint

private def regulatedErrorAndParam (r_pf : ℝ → EuclideanSpace ℝ (Fin ny))
    (l : EuclideanSpace ℝ (Fin nz) → ℝ)
    (h : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny)) (θ_end : ℝ)
    (xz : WithLp 2 (EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nz))) :
    WithLp 2 (EuclideanSpace ℝ (Fin ny) × ℝ) :=
  WithLp.toLp 2 (pathFollowingError r_pf l h xz.ofLp.1 xz.ofLp.2, l xz.ofLp.2 - θ_end)

/-- Velocity-bounded asymptotic convergence of the closed-loop path-following error, path
parameter, and distance to `referencePathSet` under `IsPathFollowingMPCLoop`. -/
theorem pathFollowingMPC_tendsto_error_zero_of_bound {α₁ : ℝ → ℝ} {Ts T M_x M_z : ℝ}
    (hTs : 0 < Ts) (hTsT : Ts ≤ T) (hM_x : 0 ≤ M_x) (hM_z : 0 ≤ M_z)
    (hf_bound : ∀ x ∈ X_set, ∀ u ∈ U_set, ‖f x u‖ ≤ M_x)
    (hg_bound : ∀ z ∈ Z_set, ∀ v ∈ V_set, ‖g z v‖ ≤ M_z)
    (hh_uc : UniformContinuousOn h X_set) (hl_uc : UniformContinuousOn l Z_set)
    (hr_cont : ContinuousOn r_pf pathParamInterval)
    (hstage : IsPathFollowingStageCost L_pf α₁ pathEndParam)
    (hterm : IsPathFollowingTerminalPair f g r_pf l h L_pf E_pf X_set U_set Y_set Z_set V_set
      pathParamInterval F_pf Ts)
    {x₀ : EuclideanSpace ℝ (Fin nx)} {z₀ : EuclideanSpace ℝ (Fin nz)}
    {x_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin nx)} {z_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin nz)}
    {u_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin nu)} {v_seq : ℕ → ℝ → ℝ}
    (hloop : IsPathFollowingMPCLoop f g r_pf l h L_pf E_pf X_set U_set Y_set Z_set V_set
      pathParamInterval F_pf Ts T x₀ z₀ x_seq z_seq u_seq v_seq) :
    Tendsto
        (fun t ↦ pathFollowingError r_pf l h
          (Dynamics.sampledDataState Ts x_seq t) (Dynamics.sampledDataState Ts z_seq t))
        atTop (𝓝 0) ∧
      Tendsto (fun t ↦ l (Dynamics.sampledDataState Ts z_seq t)) atTop (𝓝 pathEndParam) ∧
      Tendsto
        (fun t ↦ Metric.infDist (h (Dynamics.sampledDataState Ts x_seq t))
          (referencePathSet r_pf)) atTop (𝓝 0) := by
  have hseq := (isPathFollowingMPCLoop_iff_augmented f g r_pf l h L_pf E_pf X_set U_set Y_set
    Z_set V_set pathParamInterval F_pf Ts T x₀ z₀ x_seq z_seq u_seq v_seq).mp hloop
  have hE_nonneg : ∀ xz ∈ F_pf, 0 ≤ augmentedTerminalCost E_pf xz :=
    (Dynamics.isTerminalCLFPair_iff.mp (hterm.to_isTerminalCLFPair hTs)).2.1
  let C_aug := augmentedConstraintSet X_set Y_set Z_set pathParamInterval h l
  have hdyn_bound : ∀ xz ∈ C_aug, ∀ uv ∈ U_set ×ˢ V_set,
      ‖augmentedDynamics f g xz uv‖ ≤ M_x + M_z := by
    intro xz hxz uv huv
    rw [augmentedDynamics_apply]
    have hsq : ‖WithLp.toLp 2 (f xz.ofLp.1 uv.1, g xz.ofLp.2 uv.2)‖ ^ 2 =
        ‖f xz.ofLp.1 uv.1‖ ^ 2 + ‖g xz.ofLp.2 uv.2‖ ^ 2 :=
      WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (f xz.ofLp.1 uv.1, g xz.ofLp.2 uv.2))
    have hfx := hf_bound xz.ofLp.1 (mem_augmentedConstraintSet_iff.mp hxz).1 uv.1 huv.1
    have hgz := hg_bound xz.ofLp.2 (mem_augmentedConstraintSet_iff.mp hxz).2.2.1 uv.2 huv.2
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (add_nonneg hM_x hM_z)]
    refine Real.sqrt_le_sqrt ?_
    rw [hsq]
    nlinarith [norm_nonneg (f xz.ofLp.1 uv.1), norm_nonneg (g xz.ofLp.2 uv.2)]
  have hr_uc : UniformContinuousOn r_pf pathParamInterval :=
    isCompact_pathParamInterval.uniformContinuousOn_of_continuous hr_cont
  have hx_uc : UniformContinuousOn (fun xz :
      WithLp 2 (EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nz)) ↦ xz.ofLp.1) C_aug :=
    (augProjFst nx nz).uniformContinuous.uniformContinuousOn
  have hz_uc : UniformContinuousOn (fun xz :
      WithLp 2 (EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nz)) ↦ xz.ofLp.2) C_aug :=
    (augProjSnd nx nz).uniformContinuous.uniformContinuousOn
  have hl_aug : UniformContinuousOn (fun xz ↦ l xz.ofLp.2) C_aug :=
    hl_uc.comp hz_uc fun xz hxz ↦ (mem_augmentedConstraintSet_iff.mp hxz).2.2.1
  have hr_aug : UniformContinuousOn (fun xz ↦ r_pf (l xz.ofLp.2)) C_aug :=
    hr_uc.comp hl_aug fun xz hxz ↦ (mem_augmentedConstraintSet_iff.mp hxz).2.2.2
  have hh_aug : UniformContinuousOn (fun xz ↦ h xz.ofLp.1) C_aug :=
    hh_uc.comp hx_uc fun xz hxz ↦ (mem_augmentedConstraintSet_iff.mp hxz).1
  have hφ_uc : UniformContinuousOn (regulatedErrorAndParam r_pf l h pathEndParam) C_aug := by
    rw [Metric.uniformContinuousOn_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.uniformContinuousOn_iff.mp hr_aug (ε / 4) (by positivity)
    obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.uniformContinuousOn_iff.mp hh_aug (ε / 4) (by positivity)
    obtain ⟨δ₃, hδ₃, h₃⟩ := Metric.uniformContinuousOn_iff.mp hl_aug (ε / 2) (by positivity)
    refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), fun a ha b hb hab ↦ ?_⟩
    have hd_err : dist (pathFollowingError r_pf l h a.ofLp.1 a.ofLp.2)
        (pathFollowingError r_pf l h b.ofLp.1 b.ofLp.2) ≤
        dist (r_pf (l a.ofLp.2)) (r_pf (l b.ofLp.2)) + dist (h a.ofLp.1) (h b.ofLp.1) := by
      rw [pathFollowingError_apply, pathFollowingError_apply, dist_eq_norm, dist_eq_norm,
        dist_eq_norm]
      have hsub : (r_pf (l a.ofLp.2) - h a.ofLp.1) - (r_pf (l b.ofLp.2) - h b.ofLp.1) =
          (r_pf (l a.ofLp.2) - r_pf (l b.ofLp.2)) - (h a.ofLp.1 - h b.ofLp.1) := by abel
      rw [hsub]
      exact norm_sub_le _ _
    have hd_θ : dist (l a.ofLp.2 - pathEndParam) (l b.ofLp.2 - pathEndParam) =
        dist (l a.ofLp.2) (l b.ofLp.2) := dist_sub_right _ _ _
    have hd_lp : dist (regulatedErrorAndParam r_pf l h pathEndParam a)
        (regulatedErrorAndParam r_pf l h pathEndParam b) ≤
        dist (pathFollowingError r_pf l h a.ofLp.1 a.ofLp.2)
          (pathFollowingError r_pf l h b.ofLp.1 b.ofLp.2) +
          dist (l a.ofLp.2 - pathEndParam) (l b.ofLp.2 - pathEndParam) := by
      let u := pathFollowingError r_pf l h a.ofLp.1 a.ofLp.2
      let v := pathFollowingError r_pf l h b.ofLp.1 b.ofLp.2
      let sa := l a.ofLp.2 - pathEndParam
      let sb := l b.ofLp.2 - pathEndParam
      have hsq : dist (WithLp.toLp 2 (u, sa)) (WithLp.toLp 2 (v, sb)) =
          Real.sqrt (dist u v ^ 2 + dist sa sb ^ 2) := WithLp.prod_dist_eq_of_L2 _ _
      change dist (WithLp.toLp 2 (u, sa)) (WithLp.toLp 2 (v, sb)) ≤ dist u v + dist sa sb
      rw [hsq, ← Real.sqrt_sq (add_nonneg dist_nonneg dist_nonneg)]
      exact Real.sqrt_le_sqrt (by nlinarith [ @dist_nonneg _ _ u v, @dist_nonneg _ _ sa sb])
    have hr_lt := h₁ a ha b hb (hab.trans_le (min_le_left _ _))
    have hh_lt := h₂ a ha b hb (hab.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have hl_lt := h₃ a ha b hb (hab.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    linarith
  have hlim := Dynamics.sampledDataMPC_tendsto_output_zero_of_bound hTs hTsT hseq hE_nonneg
    (add_nonneg hM_x hM_z) hdyn_bound hφ_uc (isPathFollowingStageCost_iff.mp hstage).2.2.1
    fun xz _ uv _ ↦ by
      rw [augmentedStageCost_apply]
      exact (isPathFollowingStageCost_iff.mp hstage).2.2.2 _ _ _ _
  rw [sampledDataState_augmentedTraj] at hlim
  have hlim_prod :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin ny)) ℝ).continuous.tendsto 0).comp
      hlim
  have herr_zero : Tendsto
      (fun t ↦ pathFollowingError r_pf l h
        (Dynamics.sampledDataState Ts x_seq t) (Dynamics.sampledDataState Ts z_seq t))
      atTop (𝓝 0) := by
    simpa [Function.comp_def, regulatedErrorAndParam] using
      (continuous_fst.tendsto (0 : EuclideanSpace ℝ (Fin ny) × ℝ)).comp hlim_prod
  have hθ_sub : Tendsto
      (fun t ↦ l (Dynamics.sampledDataState Ts z_seq t) - pathEndParam) atTop (𝓝 0) := by
    simpa [Function.comp_def, regulatedErrorAndParam] using
      (continuous_snd.tendsto (0 : EuclideanSpace ℝ (Fin ny) × ℝ)).comp hlim_prod
  have hθ_zero : Tendsto
      (fun t ↦ l (Dynamics.sampledDataState Ts z_seq t)) atTop (𝓝 pathEndParam) := by
    simpa only [sub_add_cancel, zero_add] using hθ_sub.add (tendsto_const_nhds (x := pathEndParam))
  have hcl := pathFollowingMPC_closedLoop_constraints_and_monotone_cost hTs hTsT hstage hterm hloop
  have hdist_zero := tendsto_infDist_referencePathSet_zero
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hcl.2.2.1 t ht).2.2.2.2.2)
    (tendsto_pathFollowingError_zero_iff.mp herr_zero)
  exact ⟨herr_zero, hθ_zero, hdist_zero⟩

/-- Main convergence theorem for nominal sampled-data path-following MPC on compact state,
virtual-state, and virtual-input sets: the closed-loop path-following error converges to `0`,
the path parameter converges to `pathEndParam`, and the output distance to `referencePathSet`
converges to `0`. -/
theorem pathFollowingMPC_tendsto_error_zero {α₁ : ℝ → ℝ} {Ts T : ℝ}
    (hTs : 0 < Ts) (hTsT : Ts ≤ T)
    (hset : IsClosedOutputCompactInput X_set Y_set U_set)
    (hsys : IsRegularSystemDynamics f h X_set U_set)
    (hstage : IsPathFollowingStageCost L_pf α₁ pathEndParam)
    (hterm : IsPathFollowingTerminalPair f g r_pf l h L_pf E_pf X_set U_set Y_set Z_set V_set
      pathParamInterval F_pf Ts)
    (hX_comp : IsCompact X_set) (hZ_comp : IsCompact Z_set) (hV_comp : IsCompact V_set)
    (hg_cont : ContinuousOn (Function.uncurry g) (Z_set ×ˢ V_set))
    (hl_cont : ContinuousOn l Z_set) (hr_cont : ContinuousOn r_pf pathParamInterval)
    {x₀ : EuclideanSpace ℝ (Fin nx)} {z₀ : EuclideanSpace ℝ (Fin nz)}
    {x_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin nx)} {z_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin nz)}
    {u_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin nu)} {v_seq : ℕ → ℝ → ℝ}
    (hloop : IsPathFollowingMPCLoop f g r_pf l h L_pf E_pf X_set U_set Y_set Z_set V_set
      pathParamInterval F_pf Ts T x₀ z₀ x_seq z_seq u_seq v_seq) :
    Tendsto
        (fun t ↦ pathFollowingError r_pf l h
          (Dynamics.sampledDataState Ts x_seq t) (Dynamics.sampledDataState Ts z_seq t))
        atTop (𝓝 0) ∧
      Tendsto (fun t ↦ l (Dynamics.sampledDataState Ts z_seq t)) atTop (𝓝 pathEndParam) ∧
      Tendsto
        (fun t ↦ Metric.infDist (h (Dynamics.sampledDataState Ts x_seq t))
          (referencePathSet r_pf)) atTop (𝓝 0) := by
  obtain ⟨_, _, hU_comp⟩ := isClosedOutputCompactInput_iff.mp hset
  obtain ⟨hf_reg, hh_reg⟩ := isRegularSystemDynamics_iff.mp hsys
  have hf_cont : ContinuousOn (Function.uncurry f) (X_set ×ˢ U_set) :=
    (isRegularStateDynamics_iff.mp hf_reg).1.continuousOn
  have hh_cont : ContinuousOn h X_set := (isRegularOutputMap_iff.mp hh_reg).1.continuousOn
  obtain ⟨Mx, hMx⟩ := ((hX_comp.prod hU_comp).image_of_continuousOn hf_cont.norm).bddAbove
  obtain ⟨Mz, hMz⟩ := ((hZ_comp.prod hV_comp).image_of_continuousOn hg_cont.norm).bddAbove
  exact pathFollowingMPC_tendsto_error_zero_of_bound hTs hTsT
    (le_max_right Mx 0) (le_max_right Mz 0)
    (fun x hx u hu ↦ (hMx ⟨(x, u), ⟨hx, hu⟩, rfl⟩).trans (le_max_left Mx 0))
    (fun z hz v hv ↦ (hMz ⟨(z, v), ⟨hz, hv⟩, rfl⟩).trans (le_max_left Mz 0))
    (hX_comp.uniformContinuousOn_of_continuous hh_cont)
    (hZ_comp.uniformContinuousOn_of_continuous hl_cont)
    hr_cont hstage hterm hloop

/-- Closed-loop satisfaction of `SatisfiesPathFollowingTask` under the hypotheses of
`pathFollowingMPC_tendsto_error_zero` together with forward path-parameter evolution
`0 ≤ deriv (l ∘ z_cl) t` a.e. on `(0, ∞)`. -/
theorem pathFollowingMPC_satisfiesPathFollowingTask {α₁ : ℝ → ℝ} {Ts T : ℝ}
    (hTs : 0 < Ts) (hTsT : Ts ≤ T)
    (hset : IsClosedOutputCompactInput X_set Y_set U_set)
    (hsys : IsRegularSystemDynamics f h X_set U_set)
    (hstage : IsPathFollowingStageCost L_pf α₁ pathEndParam)
    (hterm : IsPathFollowingTerminalPair f g r_pf l h L_pf E_pf X_set U_set Y_set Z_set V_set
      pathParamInterval F_pf Ts)
    (hX_comp : IsCompact X_set) (hZ_comp : IsCompact Z_set) (hV_comp : IsCompact V_set)
    (hg_cont : ContinuousOn (Function.uncurry g) (Z_set ×ˢ V_set))
    (hl_cont : ContinuousOn l Z_set) (hr_cont : ContinuousOn r_pf pathParamInterval)
    {x₀ : EuclideanSpace ℝ (Fin nx)} {z₀ : EuclideanSpace ℝ (Fin nz)}
    {x_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin nx)} {z_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin nz)}
    {u_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin nu)} {v_seq : ℕ → ℝ → ℝ}
    (hloop : IsPathFollowingMPCLoop f g r_pf l h L_pf E_pf X_set U_set Y_set Z_set V_set
      pathParamInterval F_pf Ts T x₀ z₀ x_seq z_seq u_seq v_seq)
    (hmono_θ : ∀ᵐ t, 0 < t → 0 ≤ deriv (fun s ↦ l (Dynamics.sampledDataState Ts z_seq s)) t) :
    SatisfiesPathFollowingTask h r_pf X_set U_set Y_set
      (Dynamics.sampledDataState Ts x_seq) (Dynamics.sampledDataControl Ts u_seq)
      (fun t ↦ l (Dynamics.sampledDataState Ts z_seq t)) := by
  have hconv := pathFollowingMPC_tendsto_error_zero hTs hTsT hset hsys hstage hterm hX_comp
    hZ_comp hV_comp hg_cont hl_cont hr_cont hloop
  have hcl := pathFollowingMPC_closedLoop_constraints_and_monotone_cost hTs hTsT hstage hterm hloop
  rw [satisfiesPathFollowingTask_iff]
  exact ⟨tendsto_pathFollowingError_zero_iff.mp hconv.1,
    ⟨fun t ht ↦ (hcl.2.2.1 t ht).2.2.2.2.2, hmono_θ, hconv.2.1⟩,
    fun t ht ↦ ⟨(hcl.2.2.1 t ht).1, (hcl.2.2.1 t ht).2.1, (hcl.2.2.1 t ht).2.2.1⟩⟩

end NominalPathFollowingMPC

/-! ### 3. Unbounded closed-state non-convergence counterexample -/

section UnboundedStateCounterexample

private noncomputable def vecOne1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)

private noncomputable def injReal1 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) vecOne1

private noncomputable def projReal1 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0

private lemma projReal1_injReal1 (a : ℝ) : projReal1 (injReal1 a) = a := by
  simp [projReal1, injReal1, vecOne1]

private lemma injReal1_projReal1 (x : EuclideanSpace ℝ (Fin 1)) : injReal1 (projReal1 x) = x := by
  ext i; fin_cases i; simp [projReal1, injReal1, vecOne1]

private lemma norm_injReal1 (a : ℝ) : ‖injReal1 a‖ = |a| := by
  have h1 : ‖vecOne1‖ = 1 := by simp [vecOne1, PiLp.norm_eq_of_L2]
  simp [injReal1, norm_smul, h1]

private noncomputable def bumpPiece (k : ℕ) : ContDiffBump ((k : ℝ) + 1) where
  rIn := (1 / 2 : ℝ) ^ (k + 4)
  rOut := (1 / 2 : ℝ) ^ (k + 3)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have h : (1 / 2 : ℝ) ^ (k + 4) = (1 / 2 : ℝ) ^ (k + 3) * (1 / 2) := by ring
    have hp : 0 < (1 / 2 : ℝ) ^ (k + 3) := by positivity
    linarith

private lemma bumpPiece_rOut_le (k : ℕ) : (bumpPiece k).rOut ≤ 1 / 8 := by
  dsimp [bumpPiece]
  have h1 : (1 / 2 : ℝ) ^ (k + 3) ≤ (1 / 2 : ℝ) ^ 3 :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_add_left 3 k)
  linarith [show (1 / 2 : ℝ) ^ 3 = 1 / 8 by norm_num]

private noncomputable def bumpTrain (s : ℝ) : ℝ := ∑' k : ℕ, bumpPiece k s

private lemma bumpPiece_eq_zero_of_dist {k : ℕ} {s : ℝ} (h : 1 / 8 ≤ |s - ((k : ℝ) + 1)|) :
    bumpPiece k s = 0 :=
  (bumpPiece k).zero_of_le_dist ((bumpPiece_rOut_le k).trans (by simpa [Real.dist_eq] using h))

private lemma bumpTrain_local (x : ℝ) :
    (∀ y ∈ ball x (1 / 4), bumpTrain y = 0) ∨
      ∃ k₀ : ℕ, ∀ y ∈ ball x (1 / 4), bumpTrain y = bumpPiece k₀ y := by
  by_cases hex : ∃ k₀ : ℕ, |x - ((k₀ : ℝ) + 1)| < 3 / 8
  · right
    obtain ⟨k₀, hk₀⟩ := hex
    refine ⟨k₀, fun y hy ↦ ?_⟩
    rw [mem_ball, Real.dist_eq] at hy
    dsimp [bumpTrain]
    refine tsum_eq_single k₀ fun k hk ↦ bumpPiece_eq_zero_of_dist ?_
    have hsep : (1 : ℝ) ≤ |(k : ℝ) - k₀| := by
      rcases lt_or_gt_of_ne hk with hlt | hgt
      · have hle : (k : ℝ) + 1 ≤ k₀ := by exact_mod_cast hlt
        rw [abs_of_nonpos (by linarith)]; linarith
      · have hle : (k₀ : ℝ) + 1 ≤ k := by exact_mod_cast hgt
        rw [abs_of_nonneg (by linarith)]; linarith
    have htri : |(k : ℝ) - k₀| ≤ |y - x| + |x - ((k₀ : ℝ) + 1)| + |y - ((k : ℝ) + 1)| := by
      have h1 := abs_add_le (y - ((k₀ : ℝ) + 1)) (((k : ℝ) + 1) - y)
      have h2 := abs_add_le (y - x) (x - ((k₀ : ℝ) + 1))
      have heq1 : (y - ((k₀ : ℝ) + 1)) + (((k : ℝ) + 1) - y) = (k : ℝ) - k₀ := by ring
      have heq2 : (y - x) + (x - ((k₀ : ℝ) + 1)) = y - ((k₀ : ℝ) + 1) := by ring
      rw [heq1] at h1; rw [heq2] at h2
      rw [abs_sub_comm ((k : ℝ) + 1) y] at h1
      linarith
    linarith
  · left
    push Not at hex
    intro y hy
    rw [mem_ball, Real.dist_eq] at hy
    have hall : ∀ k : ℕ, bumpPiece k y = 0 := fun k ↦ by
      refine bumpPiece_eq_zero_of_dist ?_
      have htri := abs_add_le (x - y) (y - ((k : ℝ) + 1))
      have heq : (x - y) + (y - ((k : ℝ) + 1)) = x - ((k : ℝ) + 1) := by ring
      rw [heq, abs_sub_comm x y] at htri
      linarith [hex k]
    simp [bumpTrain, hall]

private lemma contDiff_bumpTrain : ContDiff ℝ ∞ bumpTrain := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases bumpTrain_local x with h0 | ⟨k₀, hk₀⟩
  · exact contDiffAt_const.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (ball_mem_nhds x (by norm_num)) h0)
  · exact (bumpPiece k₀).contDiffAt.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (ball_mem_nhds x (by norm_num)) hk₀)

private lemma bumpTrain_mem_Icc (s : ℝ) : bumpTrain s ∈ Icc (0 : ℝ) 1 := by
  have hs : s ∈ ball s (1 / 4) := mem_ball_self (by norm_num)
  rcases bumpTrain_local s with h0 | ⟨k₀, hk₀⟩
  · rw [h0 s hs]; exact ⟨le_rfl, zero_le_one⟩
  · rw [hk₀ s hs]; exact ⟨(bumpPiece k₀).nonneg, (bumpPiece k₀).le_one⟩

private lemma bumpTrain_nat_succ (k : ℕ) : bumpTrain ((k : ℝ) + 1) = 1 := by
  dsimp [bumpTrain]
  rw [tsum_eq_single k]
  · exact (bumpPiece k).one_of_mem_closedBall
      (Metric.mem_closedBall_self (bumpPiece k).rIn_pos.le)
  · intro j hj
    refine bumpPiece_eq_zero_of_dist ?_
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · have hle : (j : ℝ) + 1 ≤ k := by exact_mod_cast hlt
      have hd : ((k : ℝ) + 1) - ((j : ℝ) + 1) ≥ 1 := by linarith
      rw [abs_of_nonneg (by linarith)]; linarith
    · have hle : (k : ℝ) + 1 ≤ j := by exact_mod_cast hgt
      have hd : ((j : ℝ) + 1) - ((k : ℝ) + 1) ≥ 1 := by linarith
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith

private lemma integrable_bumpTrain_sq : Integrable (fun s : ℝ ↦ (bumpTrain s) ^ 2) volume := by
  have hcont : Continuous (fun s : ℝ ↦ (bumpTrain s) ^ 2) :=
    contDiff_bumpTrain.continuous.pow 2
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  let S : ℕ → Set ℝ := fun k ↦ closedBall ((k : ℝ) + 1) ((1 / 2 : ℝ) ^ (k + 3))
  have hbound : ∀ s : ℝ, ‖(bumpTrain s) ^ 2‖ₑ ≤
      ∑' k : ℕ, (S k).indicator (fun _ ↦ (1 : ℝ≥0∞)) s := by
    intro s
    have hmem := bumpTrain_mem_Icc s
    rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
    by_cases hzero : bumpTrain s = 0
    · simp [hzero]
    · have hs : s ∈ ball s (1 / 4) := mem_ball_self (by norm_num)
      rcases bumpTrain_local s with h0 | ⟨k₀, hk₀⟩
      · exact absurd (h0 s hs) hzero
      · have hk₀_ne : bumpPiece k₀ s ≠ 0 := by rwa [← hk₀ s hs]
        have hs_mem : s ∈ S k₀ := by
          by_contra hnot
          rw [mem_closedBall, not_le] at hnot
          exact hk₀_ne ((bumpPiece k₀).zero_of_le_dist hnot.le)
        have hsq_le : ENNReal.ofReal ((bumpTrain s) ^ 2) ≤
            (S k₀).indicator (fun _ ↦ (1 : ℝ≥0∞)) s := by
          rw [Set.indicator_of_mem hs_mem]
          exact ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by nlinarith [hmem.1, hmem.2])
        exact hsq_le.trans (le_tsum (fun k ↦ (S k).indicator (fun _ ↦ (1 : ℝ≥0∞)) s) k₀)
  refine lt_of_le_of_lt (lintegral_mono hbound) ?_
  rw [lintegral_tsum fun k ↦ (measurable_const.indicator measurableSet_closedBall).aemeasurable]
  rw [tsum_congr fun k ↦ by
    rw [lintegral_indicator measurableSet_closedBall, setLIntegral_one, Real.volume_closedBall]]
  have hsum : Summable (fun k : ℕ ↦ 2 * (1 / 2 : ℝ) ^ (k + 3)) :=
    ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by positivity) (by norm_num)).mul_left
      (1 / 4)).congr fun k ↦ by ring
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum]
  exact ENNReal.ofReal_lt_top

private lemma isACTrajectoryOn_const_vel (a b : ℝ) (v x₀ : EuclideanSpace ℝ (Fin 1))
    {U : Type*} (u : ℝ → U) :
    Dynamics.IsACTrajectoryOn (fun _ _ ↦ v) a b x₀ (fun τ ↦ x₀ + (τ - a) • v) u := by
  refine Dynamics.IsACTrajectoryOn.of_hasDerivAt_off_countable (s := ∅)
    (by simp) ?_ countable_empty (fun τ _ ↦ ?_) intervalIntegrable_const
  · exact (continuous_const.add
      ((continuous_id.sub continuous_const).smul continuous_const)).continuousOn
  · simpa using (((hasDerivAt_id τ).sub_const a).smul_const v).const_add x₀

private lemma eq_of_isACTrajectoryOn_const {b : ℝ}
    {v x₀ : EuclideanSpace ℝ (Fin 1)} {x : ℝ → EuclideanSpace ℝ (Fin 1)} {U : Type*}
    {u : ℝ → U} (hx : Dynamics.IsACTrajectoryOn (fun _ _ ↦ v) 0 b x₀ x u)
    {τ : ℝ} (hτ : τ ∈ Icc 0 b) : x τ = x₀ + τ • v := by
  have hftc := (hx.mono_Icc le_rfl hτ.1 hτ.2).integral_fderiv_apply_eq_sub projReal1.contDiff
  simp only [ContinuousLinearMap.fderiv, hx.init, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul] at hftc
  apply_fun projReal1 using fun p q hpq ↦ by
    rw [← injReal1_projReal1 p, ← injReal1_projReal1 q, hpq]
  simp only [map_add, map_smul, smul_eq_mul]
  linarith

/-- Concrete `1`-dimensional counterexample showing that when `X_set = univ` (closed under
Assumption 1, but unbounded), all of Assumptions 1–4 and `IsOptimalPathFollowingOCP` at every
sampling instant hold on `Ts = T = 1`, yet the closed-loop path-following error has norm `1` at
every positive integer time `t = k + 1` and does not converge to `0`. -/
theorem exists_unbounded_closed_state_nonconvergent_mpc :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (g : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1))
      (r_pf : ℝ → EuclideanSpace ℝ (Fin 1)) (l : EuclideanSpace ℝ (Fin 1) → ℝ)
      (h : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (L_pf : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ)
      (E_pf : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (X_set U_set Y_set Z_set : Set (EuclideanSpace ℝ (Fin 1))) (V_set : Set ℝ)
      (F_pf : Set (WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))))
      (α₁ : ℝ → ℝ) (x₀ z₀ : EuclideanSpace ℝ (Fin 1))
      (x_seq z_seq u_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin 1)) (v_seq : ℕ → ℝ → ℝ),
      X_set = univ ∧
        IsClosedOutputCompactInput X_set Y_set U_set ∧
        IsRegularSystemDynamics f h X_set U_set ∧
        IsPathFollowingStageCost L_pf α₁ pathEndParam ∧
        IsPathFollowingTerminalPair f g r_pf l h L_pf E_pf X_set U_set Y_set Z_set V_set
          pathParamInterval F_pf 1 ∧
        IsPathFollowingMPCLoop f g r_pf l h L_pf E_pf X_set U_set Y_set Z_set V_set
          pathParamInterval F_pf 1 1 x₀ z₀ x_seq z_seq u_seq v_seq ∧
        (∀ k : ℕ, IsOptimalPathFollowingOCP f g r_pf l h L_pf E_pf X_set U_set Y_set Z_set
          V_set pathParamInterval F_pf 1 (x_seq k 0) (z_seq k 0)
          (x_seq k) (z_seq k) (u_seq k) (v_seq k)) ∧
        (∀ k : ℕ, ‖pathFollowingError r_pf l h
          (Dynamics.sampledDataState 1 x_seq ((k + 1 : ℕ) : ℝ))
          (Dynamics.sampledDataState 1 z_seq ((k + 1 : ℕ) : ℝ))‖ = 1) ∧
        ¬ Tendsto
          (fun t ↦ pathFollowingError r_pf l h
            (Dynamics.sampledDataState 1 x_seq t) (Dynamics.sampledDataState 1 z_seq t))
          atTop (𝓝 0) := by
  let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun _ _ ↦ vecOne1
  let g : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
  let r_pf : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let l : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
  let h : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x ↦ injReal1 (bumpTrain (projReal1 x))
  let L_pf : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ :=
    fun e θ u v ↦ ‖e‖ ^ 2 + (θ - pathEndParam) ^ 2 + ‖u‖ ^ 2 + v ^ 2
  let φ : ℝ → ℝ := fun s ↦ (bumpTrain s) ^ 2
  have hφ_cont : Continuous φ := contDiff_bumpTrain.continuous.pow 2
  let Φ : ℝ → ℝ := fun a ↦ (∫ s : ℝ, φ s) - ∫ s in (0 : ℝ)..a, φ s
  let E_pf : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun x _ ↦ Φ (projReal1 x)
  let F_pf : Set (WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) :=
    {xz | xz.ofLp.2 = 0}
  let α₁ : ℝ → ℝ := fun r ↦ r ^ 2
  let x_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin 1) := fun k τ ↦ ((k : ℝ) + τ) • vecOne1
  let z_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
  let u_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
  let v_seq : ℕ → ℝ → ℝ := fun _ _ ↦ 0
  have hΦ_deriv : ∀ a : ℝ, HasDerivAt Φ (-φ a) a := fun a ↦ by
    have hstrict := intervalIntegral.integral_hasStrictDerivAt_right
      (hφ_cont.intervalIntegrable 0 a) (hφ_cont.stronglyMeasurableAtFilter volume (𝓝 a))
      hφ_cont.continuousAt
    have hd := (hasDerivAt_const a (∫ s : ℝ, φ s)).sub hstrict.hasDerivAt
    rw [zero_sub] at hd
    exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hΦ_diff : ContDiff ℝ 1 Φ := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun a ↦ (hΦ_deriv a).differentiableAt, ?_⟩
    have hder_eq : deriv Φ = fun a ↦ -φ a := funext fun a ↦ (hΦ_deriv a).deriv
    rw [hder_eq]; exact hφ_cont.neg
  have hΦ_nonneg : ∀ a : ℝ, 0 ≤ Φ a := fun a ↦ by
    dsimp [Φ]
    rcases le_total 0 a with ha | ha
    · rw [intervalIntegral.integral_of_le ha]
      linarith [setIntegral_le_integral integrable_bumpTrain_sq
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) (s := Ioc 0 a)]
    · rw [intervalIntegral.integral_symm a 0]
      linarith [MeasureTheory.integral_nonneg (μ := volume) fun s : ℝ ↦ sq_nonneg (bumpTrain s),
        intervalIntegral.integral_nonneg (μ := volume) ha fun s _ ↦ sq_nonneg (bumpTrain s)]
  have hset : IsClosedOutputCompactInput
      (univ : Set (EuclideanSpace ℝ (Fin 1))) (univ : Set (EuclideanSpace ℝ (Fin 1)))
      ({0} : Set (EuclideanSpace ℝ (Fin 1))) :=
    isClosedOutputCompactInput_iff.mpr ⟨isClosed_univ, isClosed_univ, isCompact_singleton⟩
  have hsys : IsRegularSystemDynamics f h univ {0} := by
    have hb1 : ContDiff ℝ 1 bumpTrain := contDiff_bumpTrain.of_le (by simp)
    rw [isRegularSystemDynamics_iff]
    refine ⟨isRegularStateDynamics_iff.mpr ⟨contDiffOn_const,
      (contDiffOn_const (c := vecOne1)).locallyLipschitzOn convex_univ |>.mono (subset_univ _),
      fun b _ x₀ _ u _ _ ↦ ⟨⟨fun τ ↦ x₀ + τ • vecOne1, ?_⟩, fun x₁ x₂ hx₁ hx₂ τ hτ ↦ ?_⟩⟩,
      isRegularOutputMap_of_contDiff _ ((injReal1.contDiff.comp hb1).comp projReal1.contDiff)⟩
    · simpa only [sub_zero] using isACTrajectoryOn_const_vel 0 b vecOne1 x₀ u
    · rw [eq_of_isACTrajectoryOn_const hx₁ hτ, eq_of_isACTrajectoryOn_const hx₂ hτ]
  have hstage : IsPathFollowingStageCost L_pf α₁ pathEndParam := by
    rw [isPathFollowingStageCost_iff]
    refine ⟨by dsimp [L_pf]; fun_prop, fun _ _ _ _ ↦ by positivity,
      ODE.isClassKInf_pow (by norm_num), fun e θ u v ↦ ?_⟩
    have hsq : ‖WithLp.toLp 2 (e, θ - pathEndParam)‖ ^ 2 =
        ‖e‖ ^ 2 + ‖θ - pathEndParam‖ ^ 2 :=
      WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (e, θ - pathEndParam))
    rw [Real.norm_eq_abs, sq_abs] at hsq
    dsimp [α₁, L_pf]
    rw [hsq]
    linarith [sq_nonneg ‖u‖, sq_nonneg v]
  have hE_aug_diff : ContDiff ℝ 1 (augmentedTerminalCost E_pf) := by
    have heq : augmentedTerminalCost E_pf = Φ ∘ (projReal1.comp (augProjFst 1 1)) := by
      funext xz; simp [augmentedTerminalCost_apply, E_pf, augProjFst]
    rw [heq]
    exact hΦ_diff.comp (projReal1.comp (augProjFst 1 1)).contDiff
  have hterm : IsPathFollowingTerminalPair f g r_pf l h L_pf E_pf univ {0} univ {0} {0}
      pathParamInterval F_pf 1 := by
    rw [isPathFollowingTerminalPair_iff]
    refine ⟨hE_aug_diff, fun x _ _ _ ↦ hΦ_nonneg (projReal1 x),
      isClosed_singleton.preimage (augProjSnd 1 1).continuous,
      fun xz hxz ↦ mem_augmentedConstraintSet_iff.mpr
        ⟨mem_univ _, mem_univ _, hxz, by simp [l]⟩,
      fun xz₀ hxz₀ ↦ ?_⟩
    let x_F : ℝ → EuclideanSpace ℝ (Fin 1) := fun τ ↦ xz₀.ofLp.1 + τ • vecOne1
    have hx_F : Dynamics.IsACTrajectoryOn f 0 1 xz₀.ofLp.1 x_F (fun _ ↦ 0) := by
      simpa only [x_F, sub_zero] using isACTrajectoryOn_const_vel 0 1 vecOne1 xz₀.ofLp.1
        (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 1)))
    have hz_F : Dynamics.IsACTrajectoryOn g 0 1 xz₀.ofLp.2 (fun _ ↦ 0) (fun _ ↦ 0) := by
      have hz0 : xz₀.ofLp.2 = 0 := hxz₀
      rw [hz0]
      exact (isACTrajectoryOn_const_vel 0 1 0 0 (fun _ : ℝ ↦ (0 : ℝ))).congr
        (fun _ _ ↦ by simp) (Filter.Eventually.of_forall fun _ _ ↦ rfl)
    have hL_eq : (fun τ ↦ L_pf (pathFollowingError r_pf l h (x_F τ) 0) (l 0) 0 0) =
        fun τ ↦ φ (projReal1 (x_F τ)) := by
      funext τ; simp [L_pf, r_pf, l, h, φ, norm_injReal1, sq_abs]
    have hL_int : IntervalIntegrable
        (fun τ ↦ L_pf (pathFollowingError r_pf l h (x_F τ) 0) (l 0) 0 0) volume 0 1 := by
      rw [hL_eq]
      exact (hφ_cont.comp (projReal1.continuous.comp
        (continuous_const.add (continuous_id.smul continuous_const)))).intervalIntegrable 0 1
    refine ⟨x_F, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, hx_F, hz_F, hL_int,
      fun τ _ ↦ ⟨rfl, rfl, rfl, ?_⟩⟩
    have hfx : HasFDerivAt (fun x' ↦ E_pf x' 0)
        (((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (-φ (projReal1 (x_F τ))))).comp
          projReal1) (x_F τ) :=
      (hΦ_deriv (projReal1 (x_F τ))).hasFDerivAt.comp (x_F τ) projReal1.hasFDerivAt
    have hfz : fderiv ℝ (fun z' ↦ E_pf (x_F τ) z') 0 (g 0 0) = 0 := by simp [g]
    have hval1 : fderiv ℝ (fun x' ↦ E_pf x' 0) (x_F τ) (f (x_F τ) 0) =
        -φ (projReal1 (x_F τ)) := by
      rw [hfx.fderiv]; simp [f, projReal1, vecOne1]
    have hvalL : L_pf (pathFollowingError r_pf l h (x_F τ) 0) (l 0) 0 0 =
        φ (projReal1 (x_F τ)) := congr_fun hL_eq τ
    rw [hval1, hfz, hvalL]; linarith
  have hopt_all : ∀ k : ℕ, IsOptimalPathFollowingOCP f g r_pf l h L_pf E_pf univ {0} univ {0}
      {0} pathParamInterval F_pf 1 (x_seq k 0) (z_seq k 0)
      (x_seq k) (z_seq k) (u_seq k) (v_seq k) := by
    intro k
    have hfeas_k : IsFeasiblePathFollowingOCP f g h l univ {0} univ {0} {0} pathParamInterval
        F_pf 1 (x_seq k 0) (z_seq k 0) (x_seq k) (z_seq k) (u_seq k) (v_seq k) := by
      rw [isFeasiblePathFollowingOCP_iff]
      refine ⟨?_, ?_, fun _ _ ↦ ⟨mem_univ _, rfl, mem_univ _⟩,
        fun _ _ ↦ ⟨rfl, rfl, by simp [l]⟩, rfl⟩
      · have hlin := isACTrajectoryOn_const_vel 0 1 vecOne1 (x_seq k 0) (u_seq k)
        refine hlin.congr (fun τ _ ↦ ?_) (Filter.Eventually.of_forall fun _ _ ↦ rfl)
        simp [x_seq, add_smul]
      · exact (isACTrajectoryOn_const_vel 0 1 0 0 (v_seq k)).congr
          (fun _ _ ↦ by simp [z_seq]) (Filter.Eventually.of_forall fun _ _ ↦ rfl)
    have hL_k : IntervalIntegrable
        (fun τ ↦ L_pf (pathFollowingError r_pf l h (x_seq k τ) (z_seq k τ))
          (l (z_seq k τ)) (u_seq k τ) (v_seq k τ)) volume 0 1 := by
      have heq : (fun τ ↦ L_pf (pathFollowingError r_pf l h (x_seq k τ) (z_seq k τ))
          (l (z_seq k τ)) (u_seq k τ) (v_seq k τ)) = fun τ ↦ φ ((k : ℝ) + τ) := by
        funext τ
        simp [L_pf, r_pf, l, h, x_seq, z_seq, u_seq, v_seq, φ, projReal1, vecOne1,
          norm_injReal1, sq_abs]
      rw [heq]
      exact (hφ_cont.comp (continuous_const.add continuous_id)).intervalIntegrable 0 1
    rw [isOptimalPathFollowingOCP_iff]
    refine ⟨hfeas_k, hL_k, fun x' z' u' v' hfeas' _ ↦ ?_⟩
    obtain ⟨hx', hz', hcX', hcZ', _⟩ := isFeasiblePathFollowingOCP_iff.mp hfeas'
    have hx_eq : EqOn (x_seq k) x' (Icc 0 1) := fun τ hτ ↦ by
      rw [eq_of_isACTrajectoryOn_const hx' hτ]; simp [x_seq, add_smul]
    have hz_eq : EqOn (z_seq k) z' (Icc 0 1) := fun τ hτ ↦ by
      have h0 := eq_of_isACTrajectoryOn_const hz' hτ; simpa [z_seq] using h0.symm
    refine le_of_eq ?_
    rw [pathFollowingCost_apply, pathFollowingCost_apply,
      hx_eq ⟨zero_le_one, le_rfl⟩, hz_eq ⟨zero_le_one, le_rfl⟩]
    congr 1
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le zero_le_one] at hτ
    have hu' : u' τ = 0 := (hcX' τ hτ).2.1
    have hv' : v' τ = 0 := (hcZ' τ hτ).2.1
    rw [hx_eq hτ, hz_eq hτ, hu', hv']
  have hloop : IsPathFollowingMPCLoop f g r_pf l h L_pf E_pf univ {0} univ {0} {0}
      pathParamInterval F_pf 1 1 0 0 x_seq z_seq u_seq v_seq :=
    isPathFollowingMPCLoop_of_isOptimalPathFollowingOCP zero_lt_one le_rfl hterm
      (by simp [x_seq]) rfl (fun k ↦ by simp [x_seq]) (fun _ ↦ rfl) hopt_all
  have hpeak : ∀ k : ℕ, ‖pathFollowingError r_pf l h
      (Dynamics.sampledDataState 1 x_seq ((k + 1 : ℕ) : ℝ))
      (Dynamics.sampledDataState 1 z_seq ((k + 1 : ℕ) : ℝ))‖ = 1 := by
    intro k
    have hx_cl := Dynamics.sampledDataState_mul_nat zero_lt_one x_seq (k + 1)
    have hz_cl := Dynamics.sampledDataState_mul_nat zero_lt_one z_seq (k + 1)
    rw [mul_one] at hx_cl hz_cl
    rw [hx_cl, hz_cl]
    have hp : projReal1 (x_seq (k + 1) 0) = (k : ℝ) + 1 := by
      simp [x_seq, projReal1, vecOne1]
    simp [r_pf, l, h, hp, bumpTrain_nat_succ k, norm_injReal1]
  have hnot_conv : ¬ Tendsto
      (fun t ↦ pathFollowingError r_pf l h
        (Dynamics.sampledDataState 1 x_seq t) (Dynamics.sampledDataState 1 z_seq t))
      atTop (𝓝 0) := by
    intro htend
    have hnorm : Tendsto
        (fun t ↦ ‖pathFollowingError r_pf l h
          (Dynamics.sampledDataState 1 x_seq t) (Dynamics.sampledDataState 1 z_seq t)‖)
        atTop (𝓝 0) := by
      simpa only [norm_zero] using htend.norm
    have hnat : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
    have hsub : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) :=
      (hnorm.comp hnat).congr fun k ↦ hpeak k
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hsub)
  exact ⟨f, g, r_pf, l, h, L_pf, E_pf, univ, {0}, univ, {0}, {0}, F_pf, α₁, 0, 0,
    x_seq, z_seq, u_seq, v_seq, rfl, hset, hsys, hstage, hterm, hloop, hopt_all,
    hpeak, hnot_conv⟩

end UnboundedStateCounterexample

/-! ### 4. Hybrid Gaussian process output regularity and nominal GP-supported MPC -/

section NominalLearnedMPC

variable {nx nu ny nz nD : ℕ}

/-- Smoothness assumption on the hybrid Gaussian process prior and first-principles model on
`X_set`: `h_fp` is `C¹` on `X_set`, and for every output coordinate `j : Fin ny`, the prior
mean `m j` is `C¹` on `X_set` and `Function.uncurry (κ j)` is `C¹` on `X_set ×ˢ X_set`. -/
def IsSmoothHybridGPPrior
    (h_fp : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny))
    (m : Fin ny → EuclideanSpace ℝ (Fin nx) → ℝ)
    (κ : Fin ny → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx) → ℝ)
    (X_set : Set (EuclideanSpace ℝ (Fin nx))) : Prop :=
  ContDiffOn ℝ 1 h_fp X_set ∧
    ∀ j : Fin ny, ContDiffOn ℝ 1 (m j) X_set ∧
      ContDiffOn ℝ 1 (Function.uncurry (κ j)) (X_set ×ˢ X_set)

theorem isSmoothHybridGPPrior_def
    (h_fp : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny))
    (m : Fin ny → EuclideanSpace ℝ (Fin nx) → ℝ)
    (κ : Fin ny → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx) → ℝ)
    (X_set : Set (EuclideanSpace ℝ (Fin nx))) :
    IsSmoothHybridGPPrior h_fp m κ X_set =
      (ContDiffOn ℝ 1 h_fp X_set ∧
        ∀ j : Fin ny, ContDiffOn ℝ 1 (m j) X_set ∧
          ContDiffOn ℝ 1 (Function.uncurry (κ j)) (X_set ×ˢ X_set)) := by rfl

section HybridGPMeanRegularity

variable {h_fp : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny)}
  {m : Fin ny → EuclideanSpace ℝ (Fin nx) → ℝ}
  {κ : Fin ny → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx) → ℝ}
  {X_set : Set (EuclideanSpace ℝ (Fin nx))} {xs : Fin nD → EuclideanSpace ℝ (Fin nx)}

@[simp, grind =]
theorem isSmoothHybridGPPrior_iff :
    IsSmoothHybridGPPrior h_fp m κ X_set ↔
      ContDiffOn ℝ 1 h_fp X_set ∧
        ∀ j : Fin ny, ContDiffOn ℝ 1 (m j) X_set ∧
          ContDiffOn ℝ 1 (Function.uncurry (κ j)) (X_set ×ˢ X_set) := by rfl

/-- Under `IsSmoothHybridGPPrior` and training inputs `xs i ∈ X_set`, the hybrid GP posterior
mean `hybridGPMean` is `C¹` on `X_set`. -/
theorem contDiffOn_hybridGPMean (σ : Fin ny → ℝ) (F_hat : Fin ny → Fin nD → ℝ)
    (hgp : IsSmoothHybridGPPrior h_fp m κ X_set) (hxs : ∀ i : Fin nD, xs i ∈ X_set) :
    ContDiffOn ℝ 1 (hybridGPMean h_fp m κ xs σ F_hat) X_set := by
  obtain ⟨hh_fp, hmκ⟩ := isSmoothHybridGPPrior_iff.mp hgp
  have hsum_eq : hybridGPMean h_fp m κ xs σ F_hat = fun x ↦ h_fp x +
      ∑ j : Fin ny, gpPosteriorMean (m j) (κ j) xs (σ j)
        (gpResidualTargets (fun x' ↦ h_fp x' j) xs (F_hat j)) x •
          EuclideanSpace.single j (1 : ℝ) := by
    funext x; ext i; simp [Finset.sum_apply, Pi.single_apply]
  rw [hsum_eq]
  exact hh_fp.add (ContDiffOn.sum fun j _ ↦
    (contDiffOn_gpPosteriorMean_of_uncurry (σ j)
      (gpResidualTargets (fun x' ↦ h_fp x' j) xs (F_hat j))
      (hmκ j).1 (hmκ j).2 hxs).smul contDiffOn_const)

/-- Uniform Lipschitz continuity of `hybridGPMean` on any compact subset `X_tilde ⊆ X_set` of a
convex state constraint set `X_set` under `IsSmoothHybridGPPrior`. -/
theorem exists_lipschitzOnWith_hybridGPMean_of_isCompact
    {X_tilde : Set (EuclideanSpace ℝ (Fin nx))} (σ : Fin ny → ℝ) (F_hat : Fin ny → Fin nD → ℝ)
    (hgp : IsSmoothHybridGPPrior h_fp m κ X_set) (hX_conv : Convex ℝ X_set)
    (hxs : ∀ i : Fin nD, xs i ∈ X_set) (hK : IsCompact X_tilde) (hKX : X_tilde ⊆ X_set) :
    ∃ K : ℝ≥0, LipschitzOnWith K (hybridGPMean h_fp m κ xs σ F_hat) X_tilde := by
  have hloc := (contDiffOn_hybridGPMean σ F_hat hgp hxs).locallyLipschitzOn hX_conv
  have hloc_K : LocallyLipschitzOn X_tilde (hybridGPMean h_fp m κ xs σ F_hat) := fun x hx ↦
    let ⟨K, t, ht, hL⟩ := hloc (hKX hx); ⟨K, t, nhdsWithin_mono x hKX ht, hL⟩
  exact hloc_K.exists_lipschitzOnWith_of_compact hK

/-- On a convex state set `X_set` containing the training inputs `xs`, `IsSmoothHybridGPPrior`
implies `IsRegularOutputMap` (`ContDiffOn ℝ 1` and `LocallyLipschitzOn`) for `hybridGPMean`. -/
theorem isRegularOutputMap_hybridGPMean_of_convex (σ : Fin ny → ℝ) (F_hat : Fin ny → Fin nD → ℝ)
    (hgp : IsSmoothHybridGPPrior h_fp m κ X_set) (hX_conv : Convex ℝ X_set)
    (hxs : ∀ i : Fin nD, xs i ∈ X_set) :
    IsRegularOutputMap (hybridGPMean h_fp m κ xs σ F_hat) X_set :=
  isRegularOutputMap_of_contDiffOn_convex hX_conv (contDiffOn_hybridGPMean σ F_hat hgp hxs)

/-- When `h_fp` and each prior mean `m j` and covariance kernel `Function.uncurry (κ j)` are
globally `C¹` on `ℝ^{nx}`, `hybridGPMean` satisfies `IsRegularOutputMap` on every state set
`X_set` without convexity or training-input placement hypotheses. -/
theorem isRegularOutputMap_hybridGPMean_of_contDiff
    (X_set : Set (EuclideanSpace ℝ (Fin nx)))
    (xs : Fin nD → EuclideanSpace ℝ (Fin nx)) (σ : Fin ny → ℝ) (F_hat : Fin ny → Fin nD → ℝ)
    (hh_fp : ContDiff ℝ 1 h_fp) (hm : ∀ j : Fin ny, ContDiff ℝ 1 (m j))
    (hκ : ∀ j : Fin ny, ContDiff ℝ 1 (Function.uncurry (κ j))) :
    IsRegularOutputMap (hybridGPMean h_fp m κ xs σ F_hat) X_set := by
  refine isRegularOutputMap_of_contDiff X_set ?_
  have hsum_eq : hybridGPMean h_fp m κ xs σ F_hat = fun x ↦ h_fp x +
      ∑ j : Fin ny, gpPosteriorMean (m j) (κ j) xs (σ j)
        (gpResidualTargets (fun x' ↦ h_fp x' j) xs (F_hat j)) x •
          EuclideanSpace.single j (1 : ℝ) := by
    funext x; ext i; simp [Finset.sum_apply, Pi.single_apply]
  rw [hsum_eq]
  exact hh_fp.add (ContDiff.sum fun j _ ↦
    (contDiff_gpPosteriorMean_of_uncurry (σ j)
      (gpResidualTargets (fun x' ↦ h_fp x' j) xs (F_hat j)) (hm j) (hκ j)).smul contDiff_const)

end HybridGPMeanRegularity

/-- Concrete `1`-dimensional counterexample with nonempty compact closed non-convex state set
`X_set ⊆ EuclideanSpace ℝ (Fin 1)` satisfying `IsSmoothHybridGPPrior`, yet failing
`LocallyLipschitzOn X_set` and `IsRegularOutputMap` for `hybridGPMean`. -/
theorem exists_smooth_hybridGPPrior_closed_not_locallyLipschitzOn :
    ∃ (X_set : Set (EuclideanSpace ℝ (Fin 1)))
      (h_fp : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (m : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (κ : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (xs : Fin 0 → EuclideanSpace ℝ (Fin 1)) (σ : Fin 1 → ℝ) (F_hat : Fin 1 → Fin 0 → ℝ),
      X_set.Nonempty ∧ IsCompact X_set ∧ IsClosed X_set ∧
        IsSmoothHybridGPPrior h_fp m κ X_set ∧
        ¬ LocallyLipschitzOn X_set (hybridGPMean h_fp m κ xs σ F_hat) ∧
        ¬ IsRegularOutputMap (hybridGPMean h_fp m κ xs σ F_hat) X_set := by
  obtain ⟨S, φ, hS_ne, hS_comp, _, hφ_diff, hφ_not_lip⟩ :=
    ProbabilityTheory.exists_contDiffOn_isClosed_not_locallyLipschitzOn
  let X_set : Set (EuclideanSpace ℝ (Fin 1)) := injReal1 '' S
  let h_fp : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x ↦ injReal1 (φ (projReal1 x))
  let m : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 0
  let κ : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ _ ↦ 0
  let xs : Fin 0 → EuclideanSpace ℝ (Fin 1) := Fin.elim0
  let σ : Fin 1 → ℝ := fun _ ↦ 0
  let F_hat : Fin 1 → Fin 0 → ℝ := fun _ ↦ Fin.elim0
  have hX_comp : IsCompact X_set := hS_comp.image injReal1.continuous
  have hh_fp_diff : ContDiffOn ℝ 1 h_fp X_set := by
    refine injReal1.contDiff.comp_contDiffOn
      (hφ_diff.comp projReal1.contDiff.contDiffOn fun x hx ↦ ?_)
    obtain ⟨a, ha, rfl⟩ := hx
    rwa [projReal1_injReal1]
  have hgp : IsSmoothHybridGPPrior h_fp m κ X_set :=
    isSmoothHybridGPPrior_iff.mpr ⟨hh_fp_diff, fun _ ↦ ⟨contDiffOn_const, contDiffOn_const⟩⟩
  have hmean_eq : hybridGPMean h_fp m κ xs σ F_hat = h_fp := by
    funext x; ext j; fin_cases j
    simp [gpPosteriorMean_apply, gpCrossCov_def, m, κ, xs]
  have hnot_lip : ¬ LocallyLipschitzOn X_set (hybridGPMean h_fp m κ xs σ F_hat) := by
    rw [hmean_eq]
    intro hlip
    refine hφ_not_lip fun a ha ↦ ?_
    obtain ⟨K, t, ht, hKt⟩ := hlip ⟨a, ha, rfl⟩
    have ht_pre : injReal1 ⁻¹' t ∈ 𝓝[S] a := by
      rw [mem_nhdsWithin] at ht ⊢
      obtain ⟨u, hu_open, ha_u, hut⟩ := ht
      exact ⟨injReal1 ⁻¹' u, hu_open.preimage injReal1.continuous, ha_u,
        fun b ⟨hb_u, hb_S⟩ ↦ hut ⟨hb_u, b, hb_S, rfl⟩⟩
    refine ⟨K, injReal1 ⁻¹' t, ht_pre, LipschitzOnWith.of_dist_le_mul fun b hb c hc ↦ ?_⟩
    have hdist_out : dist (φ b) (φ c) = dist (h_fp (injReal1 b)) (h_fp (injReal1 c)) := by
      simp only [h_fp, projReal1_injReal1, dist_eq_norm, ← map_sub, norm_injReal1, Real.norm_eq_abs]
    have hdist_in : dist (injReal1 b) (injReal1 c) = dist b c := by
      simp only [dist_eq_norm, ← map_sub, norm_injReal1, Real.norm_eq_abs]
    rw [hdist_out, ← hdist_in]
    exact hKt.dist_le_mul (injReal1 b) hb (injReal1 c) hc
  refine ⟨X_set, h_fp, m, κ, xs, σ, F_hat, hS_ne.image injReal1, hX_comp, hX_comp.isClosed,
    hgp, hnot_lip, fun hreg ↦ hnot_lip (isRegularOutputMap_iff.mp hreg).2⟩

section LearnedMPCCorollaries

variable {f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nx)}
  {g : EuclideanSpace ℝ (Fin nz) → ℝ → EuclideanSpace ℝ (Fin nz)}
  {r_pf : ℝ → EuclideanSpace ℝ (Fin ny)} {l : EuclideanSpace ℝ (Fin nz) → ℝ}
  {h h_fp : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin ny)}
  {m : Fin ny → EuclideanSpace ℝ (Fin nx) → ℝ}
  {κ : Fin ny → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx) → ℝ}
  {xs : Fin nD → EuclideanSpace ℝ (Fin nx)} {σ : Fin ny → ℝ} {F_hat : Fin ny → Fin nD → ℝ}
  {L_pf : EuclideanSpace ℝ (Fin ny) → ℝ → EuclideanSpace ℝ (Fin nu) → ℝ → ℝ}
  {E_pf : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nz) → ℝ}
  {X_set : Set (EuclideanSpace ℝ (Fin nx))} {U_set : Set (EuclideanSpace ℝ (Fin nu))}
  {Y_set : Set (EuclideanSpace ℝ (Fin ny))} {Z_set : Set (EuclideanSpace ℝ (Fin nz))}
  {V_set Θ_set : Set ℝ}
  {F_pf : Set (WithLp 2 (EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nz)))}

/-- Recursive feasibility and plant-level feasibility of nominal GP-supported path-following MPC
under `IsSmoothHybridGPPrior` on a convex state set `X_set` and exact output match
`EqOn h (hybridGPMean h_fp m κ xs σ F_hat) X_set`. -/
theorem nominalLearnedMPC_recursiveFeasibility {Ts T : ℝ} (hTs : 0 < Ts) (hTsT : Ts ≤ T)
    (hf : IsRegularStateDynamics f X_set U_set)
    (hgp : IsSmoothHybridGPPrior h_fp m κ X_set) (hX_conv : Convex ℝ X_set)
    (hxs : ∀ i : Fin nD, xs i ∈ X_set)
    (hh_match : EqOn h (hybridGPMean h_fp m κ xs σ F_hat) X_set)
    (hterm : IsPathFollowingTerminalPair f g r_pf l (hybridGPMean h_fp m κ xs σ F_hat)
      L_pf E_pf X_set U_set Y_set Z_set V_set Θ_set F_pf Ts)
    {x₀ : EuclideanSpace ℝ (Fin nx)} {z₀ : EuclideanSpace ℝ (Fin nz)}
    {x_init : ℝ → EuclideanSpace ℝ (Fin nx)} {z_init : ℝ → EuclideanSpace ℝ (Fin nz)}
    {u_init : ℝ → EuclideanSpace ℝ (Fin nu)} {v_init : ℝ → ℝ}
    (hfeas₀ : IsFeasiblePathFollowingOCP f g (hybridGPMean h_fp m κ xs σ F_hat) l
      X_set U_set Y_set Z_set V_set Θ_set F_pf T x₀ z₀ x_init z_init u_init v_init)
    (hL₀ : IntervalIntegrable
      (fun τ ↦ L_pf
        (pathFollowingError r_pf l (hybridGPMean h_fp m κ xs σ F_hat) (x_init τ) (z_init τ))
        (l (z_init τ)) (u_init τ) (v_init τ)) volume 0 T) :
    IsRegularSystemDynamics f (hybridGPMean h_fp m κ xs σ F_hat) X_set U_set ∧
      ∃ (x_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin nx))
        (z_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin nz))
        (u_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin nu)) (v_seq : ℕ → ℝ → ℝ),
        IsPathFollowingMPCLoop f g r_pf l (hybridGPMean h_fp m κ xs σ F_hat) L_pf E_pf
          X_set U_set Y_set Z_set V_set Θ_set F_pf Ts T x₀ z₀ x_seq z_seq u_seq v_seq ∧
          ∀ k : ℕ, IsFeasiblePathFollowingOCP f g h l X_set U_set Y_set Z_set V_set Θ_set F_pf T
            (x_seq k 0) (z_seq k 0) (x_seq k) (z_seq k) (u_seq k) (v_seq k) := by
  have hsys_nom : IsRegularSystemDynamics f (hybridGPMean h_fp m κ xs σ F_hat) X_set U_set :=
    isRegularSystemDynamics_iff.mpr
      ⟨hf, isRegularOutputMap_hybridGPMean_of_convex σ F_hat hgp hX_conv hxs⟩
  obtain ⟨x_seq, z_seq, u_seq, v_seq, _, _, _, _, hloop, hfeas_nom⟩ :=
    pathFollowingMPC_recursiveFeasibility hTs hTsT hterm hfeas₀ hL₀
  refine ⟨hsys_nom, x_seq, z_seq, u_seq, v_seq, hloop, fun k ↦ ?_⟩
  obtain ⟨hx, hz, hcX, hcZ, hF⟩ := isFeasiblePathFollowingOCP_iff.mp (hfeas_nom k)
  exact isFeasiblePathFollowingOCP_iff.mpr ⟨hx, hz, fun τ hτ ↦
    ⟨(hcX τ hτ).1, (hcX τ hτ).2.1, hh_match (hcX τ hτ).1 ▸ (hcX τ hτ).2.2⟩, hcZ, hF⟩

/-- Asymptotic convergence of both the nominal GP path-following error and the true plant
path-following error to `0` (along with parameter convergence to `pathEndParam`, output distance
convergence to `referencePathSet`, and true plant constraint satisfaction) under nominal
GP-supported MPC without model-reality mismatch (`EqOn h (hybridGPMean ...) X_set`). -/
theorem nominalLearnedMPC_tendsto_error_zero {α₁ : ℝ → ℝ} {Ts T : ℝ}
    (hTs : 0 < Ts) (hTsT : Ts ≤ T)
    (hset : IsClosedOutputCompactInput X_set Y_set U_set)
    (hf : IsRegularStateDynamics f X_set U_set)
    (hgp : IsSmoothHybridGPPrior h_fp m κ X_set) (hX_conv : Convex ℝ X_set)
    (hxs : ∀ i : Fin nD, xs i ∈ X_set)
    (hh_match : EqOn h (hybridGPMean h_fp m κ xs σ F_hat) X_set)
    (hstage : IsPathFollowingStageCost L_pf α₁ pathEndParam)
    (hterm : IsPathFollowingTerminalPair f g r_pf l (hybridGPMean h_fp m κ xs σ F_hat)
      L_pf E_pf X_set U_set Y_set Z_set V_set pathParamInterval F_pf Ts)
    (hX_comp : IsCompact X_set) (hZ_comp : IsCompact Z_set) (hV_comp : IsCompact V_set)
    (hg_cont : ContinuousOn (Function.uncurry g) (Z_set ×ˢ V_set))
    (hl_cont : ContinuousOn l Z_set) (hr_cont : ContinuousOn r_pf pathParamInterval)
    {x₀ : EuclideanSpace ℝ (Fin nx)} {z₀ : EuclideanSpace ℝ (Fin nz)}
    {x_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin nx)} {z_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin nz)}
    {u_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin nu)} {v_seq : ℕ → ℝ → ℝ}
    (hloop : IsPathFollowingMPCLoop f g r_pf l (hybridGPMean h_fp m κ xs σ F_hat) L_pf E_pf
      X_set U_set Y_set Z_set V_set pathParamInterval F_pf Ts T x₀ z₀ x_seq z_seq u_seq v_seq) :
    Tendsto
        (fun t ↦ pathFollowingError r_pf l (hybridGPMean h_fp m κ xs σ F_hat)
          (Dynamics.sampledDataState Ts x_seq t) (Dynamics.sampledDataState Ts z_seq t))
        atTop (𝓝 0) ∧
      Tendsto
        (fun t ↦ pathFollowingError r_pf l h
          (Dynamics.sampledDataState Ts x_seq t) (Dynamics.sampledDataState Ts z_seq t))
        atTop (𝓝 0) ∧
      Tendsto (fun t ↦ l (Dynamics.sampledDataState Ts z_seq t)) atTop (𝓝 pathEndParam) ∧
      Tendsto
        (fun t ↦ Metric.infDist (h (Dynamics.sampledDataState Ts x_seq t))
          (referencePathSet r_pf)) atTop (𝓝 0) ∧
      ∀ t ≥ 0,
        Dynamics.sampledDataState Ts x_seq t ∈ X_set ∧
          Dynamics.sampledDataControl Ts u_seq t ∈ U_set ∧
          h (Dynamics.sampledDataState Ts x_seq t) ∈ Y_set := by
  have hsys_nom : IsRegularSystemDynamics f (hybridGPMean h_fp m κ xs σ F_hat) X_set U_set :=
    isRegularSystemDynamics_iff.mpr
      ⟨hf, isRegularOutputMap_hybridGPMean_of_convex σ F_hat hgp hX_conv hxs⟩
  have hconv_nom := pathFollowingMPC_tendsto_error_zero hTs hTsT hset hsys_nom hstage hterm
    hX_comp hZ_comp hV_comp hg_cont hl_cont hr_cont hloop
  have hcl := pathFollowingMPC_closedLoop_constraints_and_monotone_cost hTs hTsT hstage hterm hloop
  have herr_true : Tendsto
      (fun t ↦ pathFollowingError r_pf l h
        (Dynamics.sampledDataState Ts x_seq t) (Dynamics.sampledDataState Ts z_seq t))
      atTop (𝓝 0) := by
    refine hconv_nom.1.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simp only [pathFollowingError_apply, hh_match (hcl.2.2.1 t ht).1]
  have hdist_true := tendsto_infDist_referencePathSet_zero
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hcl.2.2.1 t ht).2.2.2.2.2)
    (tendsto_pathFollowingError_zero_iff.mp herr_true)
  exact ⟨hconv_nom.1, herr_true, hconv_nom.2.1, hdist_true, fun t ht ↦
    ⟨(hcl.2.2.1 t ht).1, (hcl.2.2.1 t ht).2.1,
      hh_match (hcl.2.2.1 t ht).1 ▸ (hcl.2.2.1 t ht).2.2.1⟩⟩

end LearnedMPCCorollaries

end NominalLearnedMPC

end Papers.arxiv_2303_04569
