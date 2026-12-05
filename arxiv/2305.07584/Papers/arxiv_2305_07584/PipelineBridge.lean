module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Biqian Feng, Chenyuan Feng, Daquan Feng,
   Yongpeng Wu, Xiang-Gen Xia, "Proactive Content Caching Scheme in Urban Vehicular Networks",
   arXiv:2305.07584 (v1), https://arxiv.org/abs/2305.07584. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_07584.AdaptiveDescent
public import Papers.arxiv_2305_07584.DynamicCaching
public import Papers.arxiv_2305_07584.Smoothness

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# End-to-End Caching Pipeline Bridge, Explicit Smoothness Instantiations, and Witnesses

This module connects the global Lipschitz gradient constants (`Smoothness`), the adaptive
penalty descent and convergence guarantees (`AdaptiveDescent`), and the neural prediction and
dynamic caching algorithms (`TrajectoryPrediction`, `RecommendationSystem`, `DynamicCaching`) of
`arXiv:2305.07584v1`:

1. **Explicit Proposition 0 + Propositions 1–2 & Combined Rules**: specializes `AdaptiveDescent`
   theorems directly to `costGradLipConst` and `constraintGradLipConst` via
   `hasLipschitzGrad_relaxedCachingCost`, `hasLipschitzGrad_relaxedRsuConstraint`, and
   `hasLipschitzGrad_relaxedMbsConstraint`, including the exact Eq. (34) theorem under the
   physical delay hierarchy `0 ≤ τMR ≤ τMM`, `τMM + τMR ≤ τCM`
   (`combined_all_feasible_rule_caching_of_delay_order`).
2. **Algorithm 2 + `practicalBeta` Integration**: proves simultaneous objective/constraint
   descent for `dynamicCachingGdStep ... (practicalBeta ...)`, convergence and subsequential
   compactness for `dynamicCachingGdIter ... (practicalBeta ...)` (including directly from
   per-step Regime 1–2 assumptions), and end-to-end soundness of `dynamicCachingEpisode`
   instantiated with `practicalBeta`.
3. **Non-Vacuity Witnesses**: constructs concrete non-degenerate multi-cluster networks jointly
   instantiating `SasrecBlock`, `dynamicCachingEpisode` with `practicalBeta`, and
   `combined_simultaneous_descent_rule` with `practicalBeta`.

See `Papers.arxiv_2305_07584.ErrataCounterexamples` for compiling genuine-carrier
counterexamples to Eqs. (5), (28), (32a), (33), (35b), Propositions 2–3, and Algorithm 1 Step 11.
-/

namespace Papers.arxiv_2305_07584

open Filter Topology
open scoped RealInnerProductSpace

public section

noncomputable section

/-! ### 1. Explicit Smoothness Instantiations of Propositions 1–2 and Combined Rules -/

section ExplicitSmoothnessBridge

variable {M R V F : ℕ} (localMbs : Fin R → Fin M) (τMR τMM τCM : ℝ) (fileSize : Fin F → ℝ)
  (capRSU : Fin R → ℝ) (capMBS : Fin M → ℝ) (reqProb : Fin V → Fin F → ℝ)
  (resTime : Fin V → Fin R → ℝ)

/-- **Proposition 1 (Explicit Network Form, Eqs. (28)–(29))**: using `costGradLipConst`, any
stepsize in `[0, etaW (costGradLipConst ...)]` keeps `relaxedCachingCost` non-increasing. -/
theorem prop1_cost_nonincreasing_caching {β η : ℝ} (z : CachingJointSpace M R F)
    (hη : 0 ≤ η ∧ η ≤ etaW (costGradLipConst M τMR τMM τCM fileSize reqProb resTime) β
      (penaltyCrossInner localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime z)
      (relaxedCachingCostGrad localMbs τMR τMM τCM fileSize reqProb resTime z)
      (penaltyObjectiveGrad localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime β z)) :
    relaxedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime (gdStep η z
      (penaltyObjectiveGrad localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime β z)) ≤
      relaxedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime z :=
  prop1_cost_nonincreasing localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime z
    (hasLipschitzGrad_relaxedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime) hη

/-- **Proposition 2, Part 1 (Explicit RSU Form, Eqs. (30a)–(30b))**: using
`constraintGradLipConst`, stepsizes in `[0, etaRsu1]` keep `relaxedRsuConstraint`
non-increasing. -/
theorem prop2_rsu_violated_nonincreasing_caching {β η : ℝ} (z : CachingJointSpace M R F)
    (r : Fin R)
    (hη : 0 ≤ η ∧ η ≤ etaRsu1 (constraintGradLipConst fileSize) β
      (relaxedRsuConstraint fileSize (capRSU r) (z.ofLp.1 r))
      (relaxedRsuConstraintGrad fileSize (z.ofLp.1 r))
      (relaxedCachingCostGradRsu localMbs τMR τMM τCM fileSize reqProb resTime z r)) :
    relaxedRsuConstraint fileSize (capRSU r) (rsuGdStep η (z.ofLp.1 r)
      (penaltyObjectiveGradRsu localMbs τMR τMM τCM fileSize capRSU reqProb resTime β z r)) ≤
      relaxedRsuConstraint fileSize (capRSU r) (z.ofLp.1 r) :=
  prop2_rsu_violated_nonincreasing localMbs τMR τMM τCM fileSize capRSU reqProb resTime z r
    (hasLipschitzGrad_relaxedRsuConstraint fileSize (capRSU r)) hη

/-- **Proposition 2, Part 2 (Explicit RSU Form, Eq. (31))**: using `constraintGradLipConst`,
stepsizes in `[0, etaRsu2]` preserve `relaxedRsuConstraint ≤ 0`. -/
theorem prop2_rsu_feasible_preserved_caching {η : ℝ} (z : CachingJointSpace M R F) (r : Fin R)
    (hNonpos : relaxedRsuConstraint fileSize (capRSU r) (z.ofLp.1 r) ≤ 0)
    (hη : 0 ≤ η ∧ η ≤ etaRsu2 (constraintGradLipConst fileSize)
      (relaxedRsuConstraint fileSize (capRSU r) (z.ofLp.1 r))
      (relaxedRsuConstraintGrad fileSize (z.ofLp.1 r))
      (relaxedCachingCostGradRsu localMbs τMR τMM τCM fileSize reqProb resTime z r)) :
    relaxedRsuConstraint fileSize (capRSU r) (rsuGdStep η (z.ofLp.1 r)
      (relaxedCachingCostGradRsu localMbs τMR τMM τCM fileSize reqProb resTime z r)) ≤ 0 :=
  (prop2_rsu_feasible_preserved localMbs τMR τMM τCM fileSize capRSU reqProb resTime z r
    (hasLipschitzGrad_relaxedRsuConstraint fileSize (capRSU r)) hNonpos hη).1

/-- **Combined All-Feasible Rule (Explicit Network Form, exact Eq. (34) under physical delay
ordering)**: under `0 ≤ τMR ≤ τMM`, `τMM + τMR ≤ τCM`, and nonnegative file sizes and demand
weights, setting `β = 0` and `0 ≤ η ≤ min(η_r^2, η_m^2)` preserves all constraints and keeps
`relaxedCachingCost` non-increasing **without** requiring `η ≤ η_w`. -/
theorem combined_all_feasible_rule_caching_of_delay_order {η : ℝ} (z : CachingJointSpace M R F)
    (hMR : 0 ≤ τMR) (hMRMM : τMR ≤ τMM) (hCM : τMM + τMR ≤ τCM)
    (hs : ∀ f, 0 ≤ fileSize f) (hreq : ∀ v f, 0 ≤ reqProb v f) (hres : ∀ v r, 0 ≤ resTime v r)
    (hR_feas : ∀ r : Fin R, relaxedRsuConstraint fileSize (capRSU r) (z.ofLp.1 r) ≤ 0)
    (hM_feas : ∀ m : Fin M, relaxedMbsConstraint fileSize (capMBS m) (z.ofLp.2 m) ≤ 0)
    (hη_nonneg : 0 ≤ η)
    (hη_r : ∀ r : Fin R, η ≤ etaRsu2 (constraintGradLipConst fileSize)
      (relaxedRsuConstraint fileSize (capRSU r) (z.ofLp.1 r))
      (relaxedRsuConstraintGrad fileSize (z.ofLp.1 r))
      (relaxedCachingCostGradRsu localMbs τMR τMM τCM fileSize reqProb resTime z r))
    (hη_m : ∀ m : Fin M, η ≤ etaMbs2 (constraintGradLipConst fileSize)
      (relaxedMbsConstraint fileSize (capMBS m) (z.ofLp.2 m))
      (relaxedMbsConstraintGrad fileSize (z.ofLp.2 m))
      (relaxedCachingCostGradMbs localMbs τMR τMM τCM fileSize reqProb resTime z m)) :
    let g := penaltyObjectiveGrad localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime 0 z
    (∀ r : Fin R, relaxedRsuConstraint fileSize (capRSU r) ((gdStep η z g).ofLp.1 r) ≤ 0) ∧
    (∀ m : Fin M, relaxedMbsConstraint fileSize (capMBS m) ((gdStep η z g).ofLp.2 m) ≤ 0) ∧
    relaxedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime (gdStep η z g) ≤
      relaxedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime z :=
  combined_all_feasible_rule_of_delay_order localMbs τMR τMM τCM fileSize capRSU capMBS reqProb
    resTime z hMR hMRMM hCM hs hreq hres
    (fun r ↦ hasLipschitzGrad_relaxedRsuConstraint fileSize (capRSU r))
    (fun m ↦ hasLipschitzGrad_relaxedMbsConstraint fileSize (capMBS m))
    hR_feas hM_feas hη_nonneg hη_r hη_m

/-- **Combined All-Feasible Rule (Explicit Network Form, Eq. (34) + `η ≤ η_w` for arbitrary
real delay parameters)**. -/
theorem combined_all_feasible_rule_caching {η : ℝ} (z : CachingJointSpace M R F)
    (hR_feas : ∀ r : Fin R, relaxedRsuConstraint fileSize (capRSU r) (z.ofLp.1 r) ≤ 0)
    (hM_feas : ∀ m : Fin M, relaxedMbsConstraint fileSize (capMBS m) (z.ofLp.2 m) ≤ 0)
    (hη_nonneg : 0 ≤ η)
    (hη_r : ∀ r : Fin R, η ≤ etaRsu2 (constraintGradLipConst fileSize)
      (relaxedRsuConstraint fileSize (capRSU r) (z.ofLp.1 r))
      (relaxedRsuConstraintGrad fileSize (z.ofLp.1 r))
      (relaxedCachingCostGradRsu localMbs τMR τMM τCM fileSize reqProb resTime z r))
    (hη_m : ∀ m : Fin M, η ≤ etaMbs2 (constraintGradLipConst fileSize)
      (relaxedMbsConstraint fileSize (capMBS m) (z.ofLp.2 m))
      (relaxedMbsConstraintGrad fileSize (z.ofLp.2 m))
      (relaxedCachingCostGradMbs localMbs τMR τMM τCM fileSize reqProb resTime z m))
    (hη_w : η ≤ etaW (costGradLipConst M τMR τMM τCM fileSize reqProb resTime) 0
      (penaltyCrossInner localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime z)
      (relaxedCachingCostGrad localMbs τMR τMM τCM fileSize reqProb resTime z)
      (penaltyObjectiveGrad localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime 0 z)) :
    let g := penaltyObjectiveGrad localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime 0 z
    (∀ r : Fin R, relaxedRsuConstraint fileSize (capRSU r) ((gdStep η z g).ofLp.1 r) ≤ 0) ∧
    (∀ m : Fin M, relaxedMbsConstraint fileSize (capMBS m) ((gdStep η z g).ofLp.2 m) ≤ 0) ∧
    relaxedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime (gdStep η z g) ≤
      relaxedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime z :=
  combined_all_feasible_rule localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime z
    (hasLipschitzGrad_relaxedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime)
    (fun r ↦ hasLipschitzGrad_relaxedRsuConstraint fileSize (capRSU r))
    (fun m ↦ hasLipschitzGrad_relaxedMbsConstraint fileSize (capMBS m))
    hR_feas hM_feas hη_nonneg hη_r hη_m hη_w

/-- **Combined Simultaneous Descent Rule (Explicit Network Form, Eqs. (35a)–(35b))**. -/
theorem combined_simultaneous_descent_rule_caching {β : ℝ} (z : CachingJointSpace M R F)
    (hβ_obj : IsValidBetaObj
      (relaxedCachingCostGrad localMbs τMR τMM τCM fileSize reqProb resTime z)
      (penaltyCrossInner localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime z) β)
    (hβ_r : ∀ r : Fin R, 0 < relaxedRsuConstraint fileSize (capRSU r) (z.ofLp.1 r) →
      betaRsu (relaxedRsuConstraint fileSize (capRSU r) (z.ofLp.1 r))
        (relaxedRsuConstraintGrad fileSize (z.ofLp.1 r))
        (relaxedCachingCostGradRsu localMbs τMR τMM τCM fileSize reqProb resTime z r) ≤ β)
    (hβ_m : ∀ m : Fin M, 0 < relaxedMbsConstraint fileSize (capMBS m) (z.ofLp.2 m) →
      betaMbs (relaxedMbsConstraint fileSize (capMBS m) (z.ofLp.2 m))
        (relaxedMbsConstraintGrad fileSize (z.ofLp.2 m))
        (relaxedCachingCostGradMbs localMbs τMR τMM τCM fileSize reqProb resTime z m) ≤ β) :
    let Lw := costGradLipConst M τMR τMM τCM fileSize reqProb resTime
    let Lc := constraintGradLipConst fileSize
    let w := relaxedCachingCostGrad localMbs τMR τMM τCM fileSize reqProb resTime z
    let φ := penaltyCrossInner localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime z
    let g := penaltyObjectiveGrad localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime β z
    let Pr := fun r ↦ relaxedRsuConstraint fileSize (capRSU r) (z.ofLp.1 r)
    let pr := fun r ↦ relaxedRsuConstraintGrad fileSize (z.ofLp.1 r)
    let wr := fun r ↦ relaxedCachingCostGradRsu localMbs τMR τMM τCM fileSize reqProb resTime z r
    let Qm := fun m ↦ relaxedMbsConstraint fileSize (capMBS m) (z.ofLp.2 m)
    let qm := fun m ↦ relaxedMbsConstraintGrad fileSize (z.ofLp.2 m)
    let wm := fun m ↦ relaxedCachingCostGradMbs localMbs τMR τMM τCM fileSize reqProb resTime z m
    ∀ η : ℝ, 0 ≤ η → η ≤ etaW Lw β φ w g →
      (∀ r, 0 < Pr r → η ≤ etaRsu1 Lc β (Pr r) (pr r) (wr r)) →
      (∀ r, Pr r ≤ 0 → η ≤ etaRsu2 Lc (Pr r) (pr r) (wr r)) →
      (∀ m, 0 < Qm m → η ≤ etaMbs1 Lc β (Qm m) (qm m) (wm m)) →
      (∀ m, Qm m ≤ 0 → η ≤ etaMbs2 Lc (Qm m) (qm m) (wm m)) →
      relaxedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime (gdStep η z g) ≤
        relaxedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime z ∧
      (∀ r, 0 < Pr r → relaxedRsuConstraint fileSize (capRSU r) ((gdStep η z g).ofLp.1 r) ≤
        Pr r) ∧
      (∀ r, Pr r ≤ 0 → relaxedRsuConstraint fileSize (capRSU r) ((gdStep η z g).ofLp.1 r) ≤ 0) ∧
      (∀ m, 0 < Qm m → relaxedMbsConstraint fileSize (capMBS m) ((gdStep η z g).ofLp.2 m) ≤
        Qm m) ∧
      (∀ m, Qm m ≤ 0 → relaxedMbsConstraint fileSize (capMBS m) ((gdStep η z g).ofLp.2 m) ≤ 0) :=
  (combined_simultaneous_descent_rule localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime z
    (hasLipschitzGrad_relaxedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime)
    (fun r ↦ hasLipschitzGrad_relaxedRsuConstraint fileSize (capRSU r))
    (fun m ↦ hasLipschitzGrad_relaxedMbsConstraint fileSize (capMBS m))
    hβ_obj hβ_r hβ_m).2

end ExplicitSmoothnessBridge

/-! ### 2. Algorithm 2 Integrated with `practicalBeta` and Convergence -/

section Algorithm2Bridge

variable {M R V F : ℕ} (localMbs : Fin R → Fin M) (τMR τMM τCM : ℝ) (fileSize : Fin F → ℝ)
  (capRSU : Fin R → ℝ) (capMBS : Fin M → ℝ) (reqProb : Fin V → Fin F → ℝ)
  (resTime : Fin V → Fin R → ℝ)

/-- One step of `dynamicCachingGdStep` driven by `practicalBeta` in Regimes 1–2 of Eq. (38)
simultaneously keeps `relaxedCachingCost` and violated constraints non-increasing while
preserving feasible constraints under the explicit `Smoothness` step-size bounds. -/
theorem dynamicCachingGdStep_practicalBeta_simultaneous_descent {η : ℝ}
    (z : CachingJointSpace M R F)
    (hregime :
      0 ≤ penaltyCrossInner localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime z ∨
      max
        (Finset.univ.fold max (0 : ℝ) fun r : Fin R ↦
          betaRsu (relaxedRsuConstraint fileSize (capRSU r) (z.ofLp.1 r))
            (relaxedRsuConstraintGrad fileSize (z.ofLp.1 r))
            (relaxedCachingCostGradRsu localMbs τMR τMM τCM fileSize reqProb resTime z r))
        (Finset.univ.fold max (0 : ℝ) fun m : Fin M ↦
          betaMbs (relaxedMbsConstraint fileSize (capMBS m) (z.ofLp.2 m))
            (relaxedMbsConstraintGrad fileSize (z.ofLp.2 m))
            (relaxedCachingCostGradMbs localMbs τMR τMM τCM fileSize reqProb resTime z m)) <
        -‖relaxedCachingCostGrad localMbs τMR τMM τCM fileSize reqProb resTime z‖ ^ 2 /
          penaltyCrossInner localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime z)
    (hη0 : 0 ≤ η)
    (hηw : η ≤ etaW (costGradLipConst M τMR τMM τCM fileSize reqProb resTime)
      (practicalBeta localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime η z)
      (penaltyCrossInner localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime z)
      (relaxedCachingCostGrad localMbs τMR τMM τCM fileSize reqProb resTime z)
      (penaltyObjectiveGrad localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime
        (practicalBeta localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime η z) z))
    (hηrv : ∀ r, 0 < relaxedRsuConstraint fileSize (capRSU r) (z.ofLp.1 r) →
      η ≤ etaRsu1 (constraintGradLipConst fileSize)
        (practicalBeta localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime η z)
        (relaxedRsuConstraint fileSize (capRSU r) (z.ofLp.1 r))
        (relaxedRsuConstraintGrad fileSize (z.ofLp.1 r))
        (relaxedCachingCostGradRsu localMbs τMR τMM τCM fileSize reqProb resTime z r))
    (hηrf : ∀ r, relaxedRsuConstraint fileSize (capRSU r) (z.ofLp.1 r) ≤ 0 →
      η ≤ etaRsu2 (constraintGradLipConst fileSize)
        (relaxedRsuConstraint fileSize (capRSU r) (z.ofLp.1 r))
        (relaxedRsuConstraintGrad fileSize (z.ofLp.1 r))
        (relaxedCachingCostGradRsu localMbs τMR τMM τCM fileSize reqProb resTime z r))
    (hηmv : ∀ m, 0 < relaxedMbsConstraint fileSize (capMBS m) (z.ofLp.2 m) →
      η ≤ etaMbs1 (constraintGradLipConst fileSize)
        (practicalBeta localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime η z)
        (relaxedMbsConstraint fileSize (capMBS m) (z.ofLp.2 m))
        (relaxedMbsConstraintGrad fileSize (z.ofLp.2 m))
        (relaxedCachingCostGradMbs localMbs τMR τMM τCM fileSize reqProb resTime z m))
    (hηmf : ∀ m, relaxedMbsConstraint fileSize (capMBS m) (z.ofLp.2 m) ≤ 0 →
      η ≤ etaMbs2 (constraintGradLipConst fileSize)
        (relaxedMbsConstraint fileSize (capMBS m) (z.ofLp.2 m))
        (relaxedMbsConstraintGrad fileSize (z.ofLp.2 m))
        (relaxedCachingCostGradMbs localMbs τMR τMM τCM fileSize reqProb resTime z m)) :
    let zNext := dynamicCachingGdStep localMbs τMR τMM τCM fileSize capRSU capMBS
      reqProb resTime η
      (practicalBeta localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime η) z
    relaxedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime zNext ≤
      relaxedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime z ∧
    (∀ r, 0 < relaxedRsuConstraint fileSize (capRSU r) (z.ofLp.1 r) →
      relaxedRsuConstraint fileSize (capRSU r) (zNext.ofLp.1 r) ≤
        relaxedRsuConstraint fileSize (capRSU r) (z.ofLp.1 r)) ∧
    (∀ r, relaxedRsuConstraint fileSize (capRSU r) (z.ofLp.1 r) ≤ 0 →
      relaxedRsuConstraint fileSize (capRSU r) (zNext.ofLp.1 r) ≤ 0) ∧
    (∀ m, 0 < relaxedMbsConstraint fileSize (capMBS m) (z.ofLp.2 m) →
      relaxedMbsConstraint fileSize (capMBS m) (zNext.ofLp.2 m) ≤
        relaxedMbsConstraint fileSize (capMBS m) (z.ofLp.2 m)) ∧
    (∀ m, relaxedMbsConstraint fileSize (capMBS m) (z.ofLp.2 m) ≤ 0 →
      relaxedMbsConstraint fileSize (capMBS m) (zNext.ofLp.2 m) ≤ 0) := by
  have hcond := practicalBeta_satisfies_simultaneous_conditions localMbs τMR τMM τCM fileSize
    capRSU capMBS reqProb resTime η z hregime
  have hstep : dynamicCachingGdStep localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime η
      (practicalBeta localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime η) z =
      gdStep η z (penaltyObjectiveGrad localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime
        (practicalBeta localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime η z) z) := by
    rw [dynamicCachingGdStep_def, gdStep_def]
  rw [show dynamicCachingGdStep localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime η
    (practicalBeta localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime η) z =
    gdStep η z (penaltyObjectiveGrad localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime
      (practicalBeta localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime η z) z)
      from hstep]
  exact combined_simultaneous_descent_rule_caching localMbs τMR τMM τCM fileSize capRSU capMBS
    reqProb resTime z hcond.1 (fun r _ ↦ hcond.2.1 r) (fun m _ ↦ hcond.2.2 m)
    η hη0 hηw hηrv hηrf hηmv hηmf

/-- Along any monotone-cost `dynamicCachingGdIter` trajectory using `practicalBeta` under
nonnegative parameters, `relaxedCachingCost` converges to an infimum `L* ≥ 0` and the sigmoid
decisions admit a convergent subsequence in `[0, 1]^{R×F} × [0, 1]^{M×F}`. -/
theorem dynamicCachingGdIter_practicalBeta_converges
    (hMR : 0 ≤ τMR) (hMM : 0 ≤ τMM) (hCM : 0 ≤ τCM) (hs : ∀ f, 0 ≤ fileSize f)
    (hreq : ∀ v f, 0 ≤ reqProb v f) (hres : ∀ v r, 0 ≤ resTime v r)
    (η : ℝ) (z₀ : CachingJointSpace M R F)
    (hmono : ∀ k : ℕ,
      let zSeq := dynamicCachingGdIter localMbs τMR τMM τCM fileSize capRSU capMBS
        reqProb resTime η
        (practicalBeta localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime η) z₀
      relaxedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime (zSeq (k + 1)) ≤
        relaxedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime (zSeq k)) :
    let zSeq := dynamicCachingGdIter localMbs τMR τMM τCM fileSize capRSU capMBS
      reqProb resTime η
      (practicalBeta localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime η) z₀
    (0 ≤ (⨅ k : ℕ, relaxedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime (zSeq k)) ∧
      Tendsto (fun k : ℕ ↦
        relaxedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime (zSeq k))
        atTop (𝓝 (⨅ k : ℕ,
          relaxedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime (zSeq k)))) ∧
    ∃ (xStar : Fin R → Fin F → ℝ) (yStar : Fin M → Fin F → ℝ),
      (∀ r f, xStar r f ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ m f, yStar m f ∈ Set.Icc (0 : ℝ) 1) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k : ℕ ↦
        (sigmoidRsuVec (zSeq (φ k)).ofLp.1, sigmoidMbsVec (zSeq (φ k)).ofLp.2))
        atTop (𝓝 (xStar, yStar)) :=
  ⟨objective_tendsto_of_antitone_nonneg localMbs hMR hMM hCM hs hreq hres hmono,
    exists_convergent_subseq_sigmoid_decisions _⟩

/-- If every iterate `zSeq k` of `dynamicCachingGdIter` driven by `practicalBeta` stays in
Regimes 1–2 of Eq. (38) with `η` within the explicit `Smoothness` step-size bounds, then
simultaneous cost/constraint descent and feasibility preservation hold at every step,
`relaxedCachingCost (zSeq k)` converges to an infimum `L* ≥ 0`, and `(σ(x̃_k), σ(ỹ_k))` admits a
convergent subsequence in `[0, 1]^{R×F} × [0, 1]^{M×F}`. -/
theorem dynamicCachingGdIter_practicalBeta_converges_of_regimes
    (hMR : 0 ≤ τMR) (hMM : 0 ≤ τMM) (hCM : 0 ≤ τCM) (hs : ∀ f, 0 ≤ fileSize f)
    (hreq : ∀ v f, 0 ≤ reqProb v f) (hres : ∀ v r, 0 ≤ resTime v r)
    (η : ℝ) (z₀ : CachingJointSpace M R F) (hη0 : 0 ≤ η)
    (hregime : ∀ k : ℕ,
      let z := dynamicCachingGdIter localMbs τMR τMM τCM fileSize capRSU capMBS
        reqProb resTime η
        (practicalBeta localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime η) z₀ k
      0 ≤ penaltyCrossInner localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime z ∨
      max
        (Finset.univ.fold max (0 : ℝ) fun r : Fin R ↦
          betaRsu (relaxedRsuConstraint fileSize (capRSU r) (z.ofLp.1 r))
            (relaxedRsuConstraintGrad fileSize (z.ofLp.1 r))
            (relaxedCachingCostGradRsu localMbs τMR τMM τCM fileSize reqProb resTime z r))
        (Finset.univ.fold max (0 : ℝ) fun m : Fin M ↦
          betaMbs (relaxedMbsConstraint fileSize (capMBS m) (z.ofLp.2 m))
            (relaxedMbsConstraintGrad fileSize (z.ofLp.2 m))
            (relaxedCachingCostGradMbs localMbs τMR τMM τCM fileSize reqProb resTime z m)) <
        -‖relaxedCachingCostGrad localMbs τMR τMM τCM fileSize reqProb resTime z‖ ^ 2 /
          penaltyCrossInner localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime z)
    (hηw : ∀ k : ℕ,
      let z := dynamicCachingGdIter localMbs τMR τMM τCM fileSize capRSU capMBS
        reqProb resTime η
        (practicalBeta localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime η) z₀ k
      η ≤ etaW (costGradLipConst M τMR τMM τCM fileSize reqProb resTime)
        (practicalBeta localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime η z)
        (penaltyCrossInner localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime z)
        (relaxedCachingCostGrad localMbs τMR τMM τCM fileSize reqProb resTime z)
        (penaltyObjectiveGrad localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime
          (practicalBeta localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime η z) z))
    (hηrv : ∀ k : ℕ, ∀ r,
      let z := dynamicCachingGdIter localMbs τMR τMM τCM fileSize capRSU capMBS
        reqProb resTime η
        (practicalBeta localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime η) z₀ k
      0 < relaxedRsuConstraint fileSize (capRSU r) (z.ofLp.1 r) →
      η ≤ etaRsu1 (constraintGradLipConst fileSize)
        (practicalBeta localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime η z)
        (relaxedRsuConstraint fileSize (capRSU r) (z.ofLp.1 r))
        (relaxedRsuConstraintGrad fileSize (z.ofLp.1 r))
        (relaxedCachingCostGradRsu localMbs τMR τMM τCM fileSize reqProb resTime z r))
    (hηrf : ∀ k : ℕ, ∀ r,
      let z := dynamicCachingGdIter localMbs τMR τMM τCM fileSize capRSU capMBS
        reqProb resTime η
        (practicalBeta localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime η) z₀ k
      relaxedRsuConstraint fileSize (capRSU r) (z.ofLp.1 r) ≤ 0 →
      η ≤ etaRsu2 (constraintGradLipConst fileSize)
        (relaxedRsuConstraint fileSize (capRSU r) (z.ofLp.1 r))
        (relaxedRsuConstraintGrad fileSize (z.ofLp.1 r))
        (relaxedCachingCostGradRsu localMbs τMR τMM τCM fileSize reqProb resTime z r))
    (hηmv : ∀ k : ℕ, ∀ m,
      let z := dynamicCachingGdIter localMbs τMR τMM τCM fileSize capRSU capMBS
        reqProb resTime η
        (practicalBeta localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime η) z₀ k
      0 < relaxedMbsConstraint fileSize (capMBS m) (z.ofLp.2 m) →
      η ≤ etaMbs1 (constraintGradLipConst fileSize)
        (practicalBeta localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime η z)
        (relaxedMbsConstraint fileSize (capMBS m) (z.ofLp.2 m))
        (relaxedMbsConstraintGrad fileSize (z.ofLp.2 m))
        (relaxedCachingCostGradMbs localMbs τMR τMM τCM fileSize reqProb resTime z m))
    (hηmf : ∀ k : ℕ, ∀ m,
      let z := dynamicCachingGdIter localMbs τMR τMM τCM fileSize capRSU capMBS
        reqProb resTime η
        (practicalBeta localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime η) z₀ k
      relaxedMbsConstraint fileSize (capMBS m) (z.ofLp.2 m) ≤ 0 →
      η ≤ etaMbs2 (constraintGradLipConst fileSize)
        (relaxedMbsConstraint fileSize (capMBS m) (z.ofLp.2 m))
        (relaxedMbsConstraintGrad fileSize (z.ofLp.2 m))
        (relaxedCachingCostGradMbs localMbs τMR τMM τCM fileSize reqProb resTime z m)) :
    let zSeq := dynamicCachingGdIter localMbs τMR τMM τCM fileSize capRSU capMBS
      reqProb resTime η
      (practicalBeta localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime η) z₀
    (∀ k : ℕ,
      relaxedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime (zSeq (k + 1)) ≤
        relaxedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime (zSeq k) ∧
      (∀ r, 0 < relaxedRsuConstraint fileSize (capRSU r) ((zSeq k).ofLp.1 r) →
        relaxedRsuConstraint fileSize (capRSU r) ((zSeq (k + 1)).ofLp.1 r) ≤
          relaxedRsuConstraint fileSize (capRSU r) ((zSeq k).ofLp.1 r)) ∧
      (∀ r, relaxedRsuConstraint fileSize (capRSU r) ((zSeq k).ofLp.1 r) ≤ 0 →
        relaxedRsuConstraint fileSize (capRSU r) ((zSeq (k + 1)).ofLp.1 r) ≤ 0) ∧
      (∀ m, 0 < relaxedMbsConstraint fileSize (capMBS m) ((zSeq k).ofLp.2 m) →
        relaxedMbsConstraint fileSize (capMBS m) ((zSeq (k + 1)).ofLp.2 m) ≤
          relaxedMbsConstraint fileSize (capMBS m) ((zSeq k).ofLp.2 m)) ∧
      (∀ m, relaxedMbsConstraint fileSize (capMBS m) ((zSeq k).ofLp.2 m) ≤ 0 →
        relaxedMbsConstraint fileSize (capMBS m) ((zSeq (k + 1)).ofLp.2 m) ≤ 0)) ∧
    (0 ≤ (⨅ k : ℕ, relaxedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime (zSeq k)) ∧
      Tendsto (fun k : ℕ ↦
        relaxedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime (zSeq k))
        atTop (𝓝 (⨅ k : ℕ,
          relaxedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime (zSeq k)))) ∧
    ∃ (xStar : Fin R → Fin F → ℝ) (yStar : Fin M → Fin F → ℝ),
      (∀ r f, xStar r f ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ m f, yStar m f ∈ Set.Icc (0 : ℝ) 1) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k : ℕ ↦
        (sigmoidRsuVec (zSeq (φ k)).ofLp.1, sigmoidMbsVec (zSeq (φ k)).ofLp.2))
        atTop (𝓝 (xStar, yStar)) := by
  have hstep : ∀ k : ℕ,
      let zSeq := dynamicCachingGdIter localMbs τMR τMM τCM fileSize capRSU capMBS
        reqProb resTime η
        (practicalBeta localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime η) z₀
      relaxedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime (zSeq (k + 1)) ≤
        relaxedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime (zSeq k) ∧
      (∀ r, 0 < relaxedRsuConstraint fileSize (capRSU r) ((zSeq k).ofLp.1 r) →
        relaxedRsuConstraint fileSize (capRSU r) ((zSeq (k + 1)).ofLp.1 r) ≤
          relaxedRsuConstraint fileSize (capRSU r) ((zSeq k).ofLp.1 r)) ∧
      (∀ r, relaxedRsuConstraint fileSize (capRSU r) ((zSeq k).ofLp.1 r) ≤ 0 →
        relaxedRsuConstraint fileSize (capRSU r) ((zSeq (k + 1)).ofLp.1 r) ≤ 0) ∧
      (∀ m, 0 < relaxedMbsConstraint fileSize (capMBS m) ((zSeq k).ofLp.2 m) →
        relaxedMbsConstraint fileSize (capMBS m) ((zSeq (k + 1)).ofLp.2 m) ≤
          relaxedMbsConstraint fileSize (capMBS m) ((zSeq k).ofLp.2 m)) ∧
      (∀ m, relaxedMbsConstraint fileSize (capMBS m) ((zSeq k).ofLp.2 m) ≤ 0 →
        relaxedMbsConstraint fileSize (capMBS m) ((zSeq (k + 1)).ofLp.2 m) ≤ 0) := fun k ↦ by
    simpa only [dynamicCachingGdIter_succ] using
      dynamicCachingGdStep_practicalBeta_simultaneous_descent localMbs τMR τMM τCM fileSize capRSU
        capMBS reqProb resTime _ (hregime k) hη0 (hηw k) (hηrv k) (hηrf k) (hηmv k) (hηmf k)
  have hconv := dynamicCachingGdIter_practicalBeta_converges localMbs τMR τMM τCM fileSize capRSU
    capMBS reqProb resTime hMR hMM hCM hs hreq hres η z₀ (fun k ↦ (hstep k).1)
  exact ⟨hstep, hconv.1, hconv.2⟩

/-- End-to-end Algorithm 2 soundness instantiated directly with `practicalBeta`. -/
theorem dynamicCachingEpisode_practicalBeta_sound {dRsu dDaily dHid L N K dRec : ℕ}
    (hR : ∀ r, 0 ≤ capRSU r) (hM : ∀ m, 0 ≤ capMBS m)
    (rsuEmbed : Fin (R + 1) → Fin dRsu → ℝ) (lstm1 : NeuralNetwork.LstmCell dRsu dDaily)
    (lstm2 : NeuralNetwork.LstmCell (dDaily + dDaily) dHid)
    (lstm3 : NeuralNetwork.LstmCell dRsu dHid) (trajHead : NeuralNetwork.AffineLayer dHid R)
    (zHist : Fin V → Fin L → Fin N → Fin (R + 1)) (zIntra : Fin V → Fin N → Fin (R + 1))
    (εRec : ℝ) (recBlocks : List (SasrecBlock dRec))
    (itemEmbed : Fin (F + 1) → Fin dRec → ℝ) (posEmbed : Fin K → Fin dRec → ℝ)
    (reqHist : Fin V → Fin K → Fin (F + 1)) (queryStep : Fin K)
    (η : ℝ) (z₀ : CachingJointSpace M R F) (numGdSteps : ℕ) :
    let out := dynamicCachingEpisode localMbs τMR τMM τCM fileSize capRSU capMBS rsuEmbed
      lstm1 lstm2 lstm3 trajHead zHist zIntra εRec recBlocks itemEmbed posEmbed reqHist queryStep
      η (practicalBeta localMbs τMR τMM τCM fileSize capRSU capMBS
          (fun v f ↦ sasrecOutputProb itemEmbed
            (sasrecStack εRec recBlocks (sasrecEmbed itemEmbed posEmbed (reqHist v)) queryStep) f)
          (fun v ↦ predictResidenceTime rsuEmbed lstm1 lstm2 lstm3 trajHead (zHist v) (zIntra v))
          η)
      z₀ numGdSteps
    (∀ r f, 0 ≤ out.1 r f) ∧
    IsFeasibleBinaryCache fileSize capRSU capMBS out.2.1 out.2.2 :=
  dynamicCachingEpisode_sound localMbs τMR τMM τCM fileSize hR hM rsuEmbed lstm1 lstm2 lstm3
    trajHead zHist zIntra εRec recBlocks itemEmbed posEmbed reqHist queryStep η _ z₀ numGdSteps

end Algorithm2Bridge

/-! ### 3. Concrete Non-Degenerate Pipeline and `SasrecBlock` Witnesses -/

section NonVacuityWitnesses

private def witnessLstmGate (inDim hidDim : ℕ) (w0 r0 b0 : ℝ) :
    NeuralNetwork.LstmGate inDim hidDim where
  inWeight := Matrix.of fun _ _ ↦ w0
  recWeight := Matrix.of fun _ _ ↦ r0
  bias := fun _ ↦ b0

private def witnessLstmCell (inDim hidDim : ℕ) : NeuralNetwork.LstmCell inDim hidDim where
  inputGate := witnessLstmGate inDim hidDim (1 / 4) (1 / 8) (1 / 10)
  forgetGate := witnessLstmGate inDim hidDim (1 / 5) (1 / 8) (1 / 5)
  cellGate := witnessLstmGate inDim hidDim (1 / 3) (1 / 10) 0
  outputGate := witnessLstmGate inDim hidDim (1 / 4) (1 / 8) (1 / 10)

private def witnessSasrecBlock (s1 s2 : ℝ) : SasrecBlock 2 where
  norm1 := ⟨![1, 1], ![0, 0]⟩
  wq := Matrix.of ![![s1, 0], ![0, s2]]
  wk := Matrix.of ![![1, 1 / 2], ![0, 1]]
  wv := Matrix.of ![![1, 0], ![0, 1]]
  norm2 := ⟨![1, 1], ![0, 0]⟩
  w1 := Matrix.of ![![1, 0], ![0, 1]]
  b1 := ![1 / 4, 1 / 4]
  w2 := Matrix.of ![![1 / 2, 0], ![0, 1 / 2]]
  b2 := ![1, 1]

private lemma sum_sasrecSelfAttention_wv_id {K : ℕ} (wq wk : Matrix (Fin 2) (Fin 2) ℝ)
    (X : Fin K → Fin 2 → ℝ) (hsum : ∀ k : Fin K, ∑ j : Fin 2, X k j = 0) (i : Fin K) :
    ∑ j : Fin 2, sasrecSelfAttention wq wk (Matrix.of ![![1, 0], ![0, 1]]) X i j = 0 := by
  have hwv : Matrix.of ![![1, 0], ![0, 1]] = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext a b; fin_cases a <;> fin_cases b <;> rfl
  rw [sasrecSelfAttention_def, hwv, Matrix.transpose_one]
  simp only [Matrix.one_mulVec, NeuralNetwork.scaledDotProductAttention_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun r _ ↦ by
    rw [← Finset.mul_sum, hsum r, mul_zero]

private lemma sum_witnessSasrecBlock_ge {K : ℕ} (s1 s2 : ℝ) (X : Fin K → Fin 2 → ℝ) (i : Fin K) :
    (∑ j : Fin 2, X i j) + 2 ≤ ∑ j : Fin 2, sasrecResidualBlock (1 / 100)
      (witnessSasrecBlock s1 s2) X i j := by
  rw [sasrecResidualBlock_def]; dsimp only
  let blk := witnessSasrecBlock s1 s2
  have hsa : ∑ j : Fin 2, sasrecSelfAttention blk.wq blk.wk blk.wv
      (fun r ↦ blk.norm1.eval (1 / 100) (X r)) i j = 0 := by
    have hunit1 : blk.norm1.gain = 1 := by ext j; fin_cases j <;> rfl
    have hunit2 : blk.norm1.bias = 0 := by ext j; fin_cases j <;> rfl
    have hnorm : (fun r ↦ blk.norm1.eval (1 / 100) (X r)) =
        fun r ↦ NeuralNetwork.layerNorm (1 / 100) 1 0 (X r) := by
      ext r j; rw [NeuralNetwork.LayerNormAffine.eval_def, hunit1, hunit2]
    rw [hnorm]
    exact sum_sasrecSelfAttention_wv_id blk.wq blk.wk _
      (fun k ↦ NeuralNetwork.sum_layerNorm_unit_eq_zero (by norm_num) (1 / 100) (X k)) i
  let mid := fun k ↦ X k + sasrecSelfAttention blk.wq blk.wk blk.wv
    (fun r ↦ blk.norm1.eval (1 / 100) (X r)) k
  have hmid : ∑ j : Fin 2, mid i j = ∑ j : Fin 2, X i j := by
    simp only [mid, Pi.add_apply, Finset.sum_add_distrib, hsa, add_zero]
  have hffn : 2 ≤ ∑ j : Fin 2, sasrecFfn blk.w1 blk.b1 blk.w2 blk.b2
      (fun r ↦ blk.norm2.eval (1 / 100) (mid r)) i j := by
    rw [sasrecFfn_apply]
    have hnonneg : ∀ j : Fin 2, 0 ≤ blk.w2.transpose.mulVec
        (NeuralNetwork.multidimAct NeuralNetwork.relu (blk.w1.transpose.mulVec
          (blk.norm2.eval (1 / 100) (mid i)) + blk.b1)) j := fun j ↦ by
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_nonneg fun k _ ↦ mul_nonneg ?_ ?_
      · fin_cases j <;> fin_cases k <;> norm_num [blk, witnessSasrecBlock]
      · rw [NeuralNetwork.multidimAct_apply]; exact NeuralNetwork.relu_nonneg _
    have hb2 : ∑ j : Fin 2, blk.b2 j = 2 := by
      rw [Fin.sum_univ_two]; norm_num [blk, witnessSasrecBlock]
    calc (2 : ℝ) = ∑ j : Fin 2, blk.b2 j := hb2.symm
      _ ≤ ∑ j : Fin 2, (blk.w2.transpose.mulVec _ j + blk.b2 j) :=
          Finset.sum_le_sum fun j _ ↦ le_add_of_nonneg_left (hnonneg j)
  change (∑ j : Fin 2, X i j) + 2 ≤ ∑ j : Fin 2, (mid i j + sasrecFfn blk.w1 blk.b1 blk.w2 blk.b2
    (fun r ↦ blk.norm2.eval (1 / 100) (mid r)) i j)
  rw [Finset.sum_add_distrib]; linarith

/-- Non-degenerate instantiation of stacked Pre-LN `SasrecBlock`s (`d = 2`, 2 residual blocks,
`K = 3`, `F = 3`) producing strictly distinct item probabilities in `(0, 1)`. -/
theorem exists_sasrecBlock_stack_nontrivial :
    ∃ (blocks : List (SasrecBlock 2)) (itemEmbed : Fin 4 → Fin 2 → ℝ)
      (posEmbed : Fin 3 → Fin 2 → ℝ) (seq : Fin 3 → Fin 4),
      blocks.length = 2 ∧
      (∀ f : Fin 3,
        sasrecOutputProb itemEmbed
          (sasrecStack (1 / 100) blocks (sasrecEmbed itemEmbed posEmbed seq) 2) f ∈
          Set.Ioo (0 : ℝ) 1) ∧
      sasrecOutputProb itemEmbed
        (sasrecStack (1 / 100) blocks (sasrecEmbed itemEmbed posEmbed seq) 2) 0 ≠
      sasrecOutputProb itemEmbed
        (sasrecStack (1 / 100) blocks (sasrecEmbed itemEmbed posEmbed seq) 2) 1 := by
  let blocks : List (SasrecBlock 2) := [witnessSasrecBlock 1 1, witnessSasrecBlock (1 / 2) 1]
  let itemEmbed : Fin 4 → Fin 2 → ℝ := ![![0, 0], ![1, 1], ![0, 0], ![0, 1]]
  let posEmbed : Fin 3 → Fin 2 → ℝ := ![![1 / 10, 0], ![0, 1 / 10], ![1 / 5, 0]]
  let seq : Fin 3 → Fin 4 := ![1, 3, 1]
  let X0 := sasrecEmbed itemEmbed posEmbed seq
  let X1 := sasrecResidualBlock (1 / 100) (witnessSasrecBlock 1 1) X0
  let feat := sasrecStack (1 / 100) blocks X0 2
  have hX0 : ∑ j : Fin 2, X0 2 j = 11 / 5 := by
    rw [Fin.sum_univ_two]
    simp [X0, sasrecEmbed_apply, seq, itemEmbed, posEmbed]; norm_num
  have hX1 : 21 / 5 ≤ ∑ j : Fin 2, X1 2 j := by
    have h := sum_witnessSasrecBlock_ge 1 1 X0 2; linarith
  have hfeat_pos : 0 < ∑ j : Fin 2, feat j := by
    have hfeat_eq : feat = sasrecResidualBlock (1 / 100) (witnessSasrecBlock (1 / 2) 1) X1 2 := by
      simp [feat, blocks, X1]
    rw [hfeat_eq]
    have h := sum_witnessSasrecBlock_ge (1 / 2) 1 X1 2
    linarith
  refine ⟨blocks, itemEmbed, posEmbed, seq, rfl,
    fun f ↦ sasrecOutputProb_mem_Ioo itemEmbed feat f, fun heq ↦ ?_⟩
  rw [Fin.sum_univ_two] at hfeat_pos
  rw [sasrecOutputProb_def, sasrecOutputProb_def] at heq
  have hinj := Real.sigmoid_strictMono.injective heq
  rw [Fin.sum_univ_two, Fin.sum_univ_two] at hinj
  have h10 : itemEmbed (0 : Fin 3).succ 0 = 1 := rfl
  have h11 : itemEmbed (0 : Fin 3).succ 1 = 1 := rfl
  have h20 : itemEmbed (1 : Fin 3).succ 0 = 0 := rfl
  have h21 : itemEmbed (1 : Fin 3).succ 1 = 0 := rfl
  rw [h10, h11, h20, h21] at hinj
  linarith

/-- Concrete non-degenerate end-to-end instantiation of `dynamicCachingEpisode` with
`practicalBeta` across `M = 2` MBSs, `R = 3` RSUs, `V = 2` vehicles, `F = 3` files, 2 stacked
`SasrecBlock 2` residual layers, and 2 iterations of `dynamicCachingGdIter`. -/
theorem exists_dynamicCachingEpisode_practicalBeta_nontrivial :
    ∃ (localMbs : Fin 3 → Fin 2) (τMR τMM τCM : ℝ) (fileSize : Fin 3 → ℝ)
      (capRSU : Fin 3 → ℝ) (capMBS : Fin 2 → ℝ)
      (rsuEmbed : Fin 4 → Fin 2 → ℝ) (lstm1 : NeuralNetwork.LstmCell 2 2)
      (lstm2 : NeuralNetwork.LstmCell 4 2) (lstm3 : NeuralNetwork.LstmCell 2 2)
      (trajHead : NeuralNetwork.AffineLayer 2 3)
      (zHist : Fin 2 → Fin 2 → Fin 2 → Fin 4) (zIntra : Fin 2 → Fin 2 → Fin 4)
      (recBlocks : List (SasrecBlock 2))
      (itemEmbed : Fin 4 → Fin 2 → ℝ) (posEmbed : Fin 3 → Fin 2 → ℝ)
      (reqHist : Fin 2 → Fin 3 → Fin 4) (z₀ : CachingJointSpace 2 3 3),
      0 < τMR ∧ 0 < τMM ∧ 0 < τCM ∧ (∀ f, 0 < fileSize f) ∧
      (∀ r, 0 < capRSU r) ∧ (∀ m, 0 < capMBS m) ∧ recBlocks.length = 2 ∧
      let p1 := fun v ↦
        predictResidenceTime rsuEmbed lstm1 lstm2 lstm3 trajHead (zHist v) (zIntra v)
      let p2 := fun v f ↦ sasrecOutputProb itemEmbed
        (sasrecStack (1 / 100) recBlocks (sasrecEmbed itemEmbed posEmbed (reqHist v)) 2) f
      let out := dynamicCachingEpisode localMbs τMR τMM τCM fileSize capRSU capMBS rsuEmbed
        lstm1 lstm2 lstm3 trajHead zHist zIntra (1 / 100) recBlocks itemEmbed posEmbed reqHist 2
        (1 / 10) (practicalBeta localMbs τMR τMM τCM fileSize capRSU capMBS p2 p1 (1 / 10))
        z₀ 2
      (∀ r f, 0 ≤ out.1 r f) ∧
      IsFeasibleBinaryCache fileSize capRSU capMBS out.2.1 out.2.2 ∧
      ∃ f : Fin 3, out.2.1 0 f = 1 := by
  let localMbs : Fin 3 → Fin 2 := ![0, 0, 1]
  let fileSize : Fin 3 → ℝ := ![1, 2, 1]
  let capRSU : Fin 3 → ℝ := ![2, 2, 2]
  let capMBS : Fin 2 → ℝ := ![3, 3]
  let rsuEmbed : Fin 4 → Fin 2 → ℝ := ![![0, 0], ![1, 0], ![0, 1], ![1, 1]]
  let lstm1 := witnessLstmCell 2 2
  let lstm2 := witnessLstmCell 4 2
  let lstm3 := witnessLstmCell 2 2
  let trajHead : NeuralNetwork.AffineLayer 2 3 :=
    { weight := Matrix.of ![![1, 0], ![0, 1], ![1, 1]], bias := ![1 / 2, 1 / 2, 1 / 2] }
  let zHist : Fin 2 → Fin 2 → Fin 2 → Fin 4 := fun _ _ _ ↦ 1
  let zIntra : Fin 2 → Fin 2 → Fin 4 := fun _ _ ↦ 2
  let recBlocks : List (SasrecBlock 2) := [witnessSasrecBlock 1 1, witnessSasrecBlock (1 / 2) 1]
  let itemEmbed : Fin 4 → Fin 2 → ℝ := ![![0, 0], ![1, 1], ![0, 0], ![0, 1]]
  let posEmbed : Fin 3 → Fin 2 → ℝ := ![![1 / 10, 0], ![0, 1 / 10], ![1 / 5, 0]]
  let reqHist : Fin 2 → Fin 3 → Fin 4 := fun _ ↦ ![1, 3, 1]
  let z₀ : CachingJointSpace 2 3 3 := 0
  refine ⟨localMbs, 1 / 100, 1 / 50, 1 / 10, fileSize, capRSU, capMBS, rsuEmbed,
    lstm1, lstm2, lstm3, trajHead, zHist, zIntra, recBlocks, itemEmbed, posEmbed, reqHist, z₀,
    by norm_num, by norm_num, by norm_num,
    fun f ↦ by fin_cases f <;> norm_num [fileSize],
    fun r ↦ by fin_cases r <;> norm_num [capRSU],
    fun m ↦ by fin_cases m <;> norm_num [capMBS], rfl, ?_⟩
  have hsound := dynamicCachingEpisode_practicalBeta_sound localMbs (1 / 100) (1 / 50) (1 / 10)
    fileSize capRSU capMBS (fun r ↦ by fin_cases r <;> norm_num [capRSU])
    (fun m ↦ by fin_cases m <;> norm_num [capMBS]) rsuEmbed lstm1 lstm2 lstm3 trajHead
    zHist zIntra (1 / 100) recBlocks itemEmbed posEmbed reqHist 2 (1 / 10) z₀ 2
  refine ⟨hsound.1, hsound.2, ?_⟩
  let p1 := fun v ↦
    predictResidenceTime rsuEmbed lstm1 lstm2 lstm3 trajHead (zHist v) (zIntra v)
  let p2 := fun v f ↦ sasrecOutputProb itemEmbed
    (sasrecStack (1 / 100) recBlocks (sasrecEmbed itemEmbed posEmbed (reqHist v)) 2) f
  let chooseBeta := practicalBeta localMbs (1 / 100) (1 / 50) (1 / 10) fileSize capRSU capMBS
    p2 p1 (1 / 10)
  let zStar := dynamicCachingGdIter localMbs (1 / 100) (1 / 50) (1 / 10) fileSize capRSU capMBS
    p2 p1 (1 / 10) chooseBeta z₀ 2
  let perm := descendingOrderPerm (zStar.ofLp.1 0)
  refine ⟨perm 0, ?_⟩
  rw [dynamicCachingEpisode_def]
  change greedyJointCacheRsu fileSize capRSU zStar 0 (perm 0) = 1
  rw [greedyJointCacheRsu_def, greedyBinaryCache_def, Equiv.symm_apply_apply]
  change (if greedyPrefixWeight fileSize (capRSU 0) perm 0 + fileSize (perm 0) ≤ capRSU 0 then
    (1 : ℝ) else 0) = 1
  rw [greedyPrefixWeight_zero, zero_add]
  have hleAll : ∀ f : Fin 3, fileSize f ≤ capRSU 0 := fun f ↦ by
    fin_cases f <;> norm_num [fileSize, capRSU]
  exact ite_eq_left_iff.mpr fun h ↦ (h (hleAll (perm 0))).elim

/-- Joint non-vacuity witness for `dynamicCachingGdStep_practicalBeta_simultaneous_descent`
in Regime 2 of Eq. (38) on a multi-cluster network (`M = 2, R = 3, V = 2, F = 2`) where RSU `0` is
strictly violated and RSUs `1, 2` and MBSs `0, 1` are feasible, yielding positive admissible `η`
with simultaneous objective and violated-constraint non-increase and feasible-constraint
preservation. -/
theorem exists_simultaneous_descent_practicalBeta_nontrivial :
    ∃ (localMbs : Fin 3 → Fin 2) (τMR τMM τCM : ℝ) (fileSize : Fin 2 → ℝ)
      (capRSU : Fin 3 → ℝ) (capMBS : Fin 2 → ℝ)
      (reqProb : Fin 2 → Fin 2 → ℝ) (resTime : Fin 2 → Fin 3 → ℝ)
      (z : CachingJointSpace 2 3 2) (η : ℝ),
      0 < τMR ∧ 0 < τMM ∧ 0 < τCM ∧ (∀ f, 0 < fileSize f) ∧
      (∀ r, 0 < capRSU r) ∧ (∀ m, 0 < capMBS m) ∧
      (∀ v f, 0 < reqProb v f) ∧ (∀ v r, 0 < resTime v r) ∧
      0 < relaxedRsuConstraint fileSize (capRSU 0) (z.ofLp.1 0) ∧
      relaxedRsuConstraint fileSize (capRSU 1) (z.ofLp.1 1) ≤ 0 ∧
      relaxedRsuConstraint fileSize (capRSU 2) (z.ofLp.1 2) ≤ 0 ∧
      (∀ m, relaxedMbsConstraint fileSize (capMBS m) (z.ofLp.2 m) ≤ 0) ∧
      0 < η ∧
      let zNext := dynamicCachingGdStep localMbs τMR τMM τCM fileSize capRSU capMBS
        reqProb resTime η
        (practicalBeta localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime η) z
      relaxedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime zNext ≤
        relaxedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime z ∧
      relaxedRsuConstraint fileSize (capRSU 0) (zNext.ofLp.1 0) ≤
        relaxedRsuConstraint fileSize (capRSU 0) (z.ofLp.1 0) ∧
      relaxedRsuConstraint fileSize (capRSU 1) (zNext.ofLp.1 1) ≤ 0 ∧
      relaxedRsuConstraint fileSize (capRSU 2) (zNext.ofLp.1 2) ≤ 0 ∧
      (∀ m, relaxedMbsConstraint fileSize (capMBS m) (zNext.ofLp.2 m) ≤ 0) := by
  let localMbs : Fin 3 → Fin 2 := ![0, 0, 1]
  let fileSize : Fin 2 → ℝ := ![1, 2]
  let capRSU : Fin 3 → ℝ := ![1 / 4, 2, 2]
  let capMBS : Fin 2 → ℝ := ![3, 3]
  let reqProb : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
  let resTime : Fin 2 → Fin 3 → ℝ := fun _ _ ↦ 1
  let z : CachingJointSpace 2 3 2 := 0
  have hP0 : relaxedRsuConstraint fileSize (capRSU 0) (z.ofLp.1 0) = 5 / 4 := by
    simp [z, relaxedRsuConstraint_apply, Fin.sum_univ_two, fileSize, capRSU, Real.sigmoid_zero]
    norm_num
  have hP1 : relaxedRsuConstraint fileSize (capRSU 1) (z.ofLp.1 1) = -1 / 2 := by
    simp [z, relaxedRsuConstraint_apply, Fin.sum_univ_two, fileSize, capRSU, Real.sigmoid_zero]
    norm_num
  have hP2 : relaxedRsuConstraint fileSize (capRSU 2) (z.ofLp.1 2) = -1 / 2 := by
    simp [z, relaxedRsuConstraint_apply, Fin.sum_univ_two, fileSize, capRSU, Real.sigmoid_zero]
    norm_num
  have hQm : ∀ m : Fin 2, relaxedMbsConstraint fileSize (capMBS m) (z.ofLp.2 m) = -3 / 2 := by
    intro m; fin_cases m <;>
      · simp [z, relaxedMbsConstraint_apply, Fin.sum_univ_two, fileSize, capMBS, Real.sigmoid_zero]
        norm_num
  let w := relaxedCachingCostGrad localMbs (1 / 100) (1 / 50) (1 / 10) fileSize reqProb resTime z
  let w0 := relaxedCachingCostGradRsu localMbs (1 / 100) (1 / 50) (1 / 10) fileSize
    reqProb resTime z 0
  let p0 := relaxedRsuConstraintGrad fileSize (z.ofLp.1 0)
  let φ := penaltyCrossInner localMbs (1 / 100) (1 / 50) (1 / 10) fileSize capRSU capMBS
    reqProb resTime z
  have hp0_ne : p0 ≠ 0 := by
    intro h0
    have hc := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h0
    rw [relaxedRsuConstraintGrad_apply] at hc
    simp [z, Real.deriv_sigmoid, Real.sigmoid_zero, fileSize] at hc; norm_num at hc
  have hpart_neg : ∀ r r₀ : Fin 3, ∀ f : Fin 2,
      retrievalDelayRsuPartial localMbs (1 / 100) (1 / 50) (1 / 10) fileSize z r r₀ f < 0 := by
    intro r r₀ f
    rw [retrievalDelayRsuPartial_def]
    have hs : ∀ r', Real.sigmoid (z.ofLp.1 r' f) = 1 / 2 := fun r' ↦ by
      simp [z, Real.sigmoid_zero]
    have hm : ∀ m', Real.sigmoid (z.ofLp.2 m' f) = 1 / 2 := fun m' ↦ by
      simp [z, Real.sigmoid_zero]
    have hd : deriv Real.sigmoid (z.ofLp.1 r₀ f) = 1 / 4 := by
      simp [z, Real.deriv_sigmoid, Real.sigmoid_zero]; norm_num
    have hfpos : 0 < fileSize f := by fin_cases f <;> norm_num [fileSize]
    simp only [hs, hm, hd]
    have hinner_pos : 0 <
        (if r = r₀ then (1 / 100 : ℝ) * fileSize f * (1 + (1 - 1 / 2)) else 0) +
        (if r₀ ∈ clusterRsus localMbs (localMbs r) then
          ((1 / 100 : ℝ) * fileSize f * (∏ m' : Fin 2, (1 - 1 / 2 : ℝ)) +
            (1 / 50 - 1 / 100 : ℝ) * fileSize f * (1 - 1 / 2)) *
            ∏ r' ∈ (clusterRsus localMbs (localMbs r)).erase r₀, (1 - 1 / 2 : ℝ)
        else 0) +
        (1 / 10 - 1 / 50 - 1 / 100 : ℝ) * fileSize f * (∏ m' : Fin 2, (1 - 1 / 2 : ℝ)) *
          ∏ r' ∈ Finset.univ.erase r₀, (1 - 1 / 2 : ℝ) := by
      have ht1 : 0 ≤ if r = r₀ then (1 / 100 : ℝ) * fileSize f * (1 + (1 - 1 / 2)) else 0 := by
        split_ifs <;> positivity
      have ht2 : 0 ≤ if r₀ ∈ clusterRsus localMbs (localMbs r) then
          ((1 / 100 : ℝ) * fileSize f * (∏ m' : Fin 2, (1 - 1 / 2 : ℝ)) +
            (1 / 50 - 1 / 100 : ℝ) * fileSize f * (1 - 1 / 2)) *
            ∏ r' ∈ (clusterRsus localMbs (localMbs r)).erase r₀, (1 - 1 / 2 : ℝ) else 0 := by
        split_ifs
        · refine mul_nonneg (add_nonneg (by positivity) (by norm_num; positivity))
            (Finset.prod_nonneg fun _ _ ↦ by norm_num)
        · exact le_rfl
      have ht3 : 0 < (1 / 10 - 1 / 50 - 1 / 100 : ℝ) * fileSize f *
          (∏ m' : Fin 2, (1 - 1 / 2 : ℝ)) *
          ∏ r' ∈ Finset.univ.erase r₀, (1 - 1 / 2 : ℝ) := by
        have h1 : (0 : ℝ) < 1 / 10 - 1 / 50 - 1 / 100 := by norm_num
        have h2 : 0 < ∏ m' : Fin 2, (1 - 1 / 2 : ℝ) := Finset.prod_pos fun _ _ ↦ by norm_num
        have h3 : 0 < ∏ r' ∈ Finset.univ.erase r₀, (1 - 1 / 2 : ℝ) :=
          Finset.prod_pos fun _ _ ↦ by norm_num
        positivity
      linarith
    nlinarith
  have hw0_neg : ∀ f : Fin 2, w0 f < 0 := fun f ↦ by
    dsimp only [w0]; rw [relaxedCachingCostGradRsu_apply]
    exact Finset.sum_neg (fun r _ ↦ Finset.sum_neg
      (fun v _ ↦ mul_neg_of_pos_of_neg (by norm_num [reqProb, resTime]) (hpart_neg r 0 f))
      Finset.univ_nonempty) Finset.univ_nonempty
  have hw1_neg : ∀ f : Fin 2,
      relaxedCachingCostGradRsu localMbs (1 / 100) (1 / 50) (1 / 10) fileSize reqProb resTime z 1 f
        < 0 := fun f ↦ by
    rw [relaxedCachingCostGradRsu_apply]
    exact Finset.sum_neg (fun r _ ↦ Finset.sum_neg
      (fun v _ ↦ mul_neg_of_pos_of_neg (by norm_num [reqProb, resTime]) (hpart_neg r 1 f))
      Finset.univ_nonempty) Finset.univ_nonempty
  have hw_norm_gt : ‖w0‖ ^ 2 < ‖w‖ ^ 2 := by
    have hw_split : ‖w‖ ^ 2 = (∑ r : Fin 3, ‖w.ofLp.1 r‖ ^ 2) +
        (∑ m : Fin 2, ‖w.ofLp.2 m‖ ^ 2) := by
      rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      rfl
    have hsum_r : ‖w0‖ ^ 2 < ∑ r : Fin 3, ‖w.ofLp.1 r‖ ^ 2 := by
      rw [Fin.sum_univ_three]
      have h0eq : w.ofLp.1 0 = w0 := by dsimp only [w, w0]; rw [relaxedCachingCostGrad_fst]
      have h1pos : 0 < ‖w.ofLp.1 1‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        have h10 : w.ofLp.1 1 0 < 0 := by
          dsimp only [w]; rw [relaxedCachingCostGrad_fst]; exact hw1_neg 0
        have h10sq : 0 < ‖w.ofLp.1 1 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h10.ne)
        linarith [sq_nonneg ‖w.ofLp.1 1 1‖]
      rw [h0eq]
      linarith [sq_nonneg ‖w.ofLp.1 2‖]
    have hnonneg_m : 0 ≤ ∑ m : Fin 2, ‖w.ofLp.2 m‖ ^ 2 :=
      Finset.sum_nonneg fun m _ ↦ sq_nonneg ‖w.ofLp.2 m‖
    linarith
  have hp0_pos : ∀ f : Fin 2, 0 < p0 f := fun f ↦ by
    dsimp only [p0]; rw [relaxedRsuConstraintGrad_apply]
    simp only [z, Real.deriv_sigmoid]
    have hsig0 : Real.sigmoid ((0 : CachingJointSpace 2 3 2).ofLp.1 0 f) = 1 / 2 := by
      simp [Real.sigmoid_zero]
    rw [hsig0]
    have hfpos : 0 < fileSize f := by fin_cases f <;> norm_num [fileSize]
    positivity
  have hinner0_neg : inner ℝ w0 p0 < 0 := by
    rw [PiLp.inner_apply]
    exact Finset.sum_neg (fun f _ ↦ by
      rw [RCLike.inner_apply, conj_trivial]
      exact mul_neg_of_pos_of_neg (hp0_pos f) (hw0_neg f)) Finset.univ_nonempty
  have hφ_eq : φ = (5 / 4 : ℝ) * inner ℝ p0 w0 := by
    dsimp only [φ]
    rw [penaltyCrossInner_def, Fin.sum_univ_three, Fin.sum_univ_two, hP0, hP1, hP2, hQm 0, hQm 1]
    simp only [max_eq_left (by norm_num : (0 : ℝ) ≤ 5 / 4),
      max_eq_right (by norm_num : (-1 / 2 : ℝ) ≤ 0),
      max_eq_right (by norm_num : (-3 / 2 : ℝ) ≤ 0), zero_mul, add_zero]
    change (5 / 4 : ℝ) * inner ℝ p0 w0 = _
    rfl
  have hφ_neg : φ < 0 := by
    rw [hφ_eq, real_inner_comm]; exact mul_neg_of_pos_of_neg (by norm_num) hinner0_neg
  let βr := fun r : Fin 3 ↦ betaRsu (relaxedRsuConstraint fileSize (capRSU r) (z.ofLp.1 r))
    (relaxedRsuConstraintGrad fileSize (z.ofLp.1 r))
    (relaxedCachingCostGradRsu localMbs (1 / 100) (1 / 50) (1 / 10) fileSize reqProb resTime z r)
  let βm := fun m : Fin 2 ↦ betaMbs (relaxedMbsConstraint fileSize (capMBS m) (z.ofLp.2 m))
    (relaxedMbsConstraintGrad fileSize (z.ofLp.2 m))
    (relaxedCachingCostGradMbs localMbs (1 / 100) (1 / 50) (1 / 10) fileSize reqProb resTime z m)
  have hβr1 : βr 1 = 0 := by
    dsimp only [βr]; rw [betaRsu_def, hP1, max_eq_right (by norm_num : (-1 / 2 : ℝ) ≤ 0)]; simp
  have hβr2 : βr 2 = 0 := by
    dsimp only [βr]; rw [betaRsu_def, hP2, max_eq_right (by norm_num : (-1 / 2 : ℝ) ≤ 0)]; simp
  have hβm01 : ∀ m : Fin 2, βm m = 0 := fun m ↦ by
    dsimp only [βm]; rw [betaMbs_def, hQm m, max_eq_right (by norm_num : (-3 / 2 : ℝ) ≤ 0)]; simp
  have hβr0_pos : 0 < βr 0 := by
    dsimp only [βr]; rw [betaRsu_def, hP0, max_eq_left (by norm_num : (0 : ℝ) ≤ 5 / 4)]
    exact div_pos (neg_pos.mpr hinner0_neg)
      (mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr hp0_ne)))
  have hβmax_eq : max (Finset.univ.fold max (0 : ℝ) βr) (Finset.univ.fold max (0 : ℝ) βm) =
      βr 0 := by
    have hfold_r : Finset.univ.fold max (0 : ℝ) βr = βr 0 := by
      refine le_antisymm ?_ ((Finset.le_fold_max _).mpr (Or.inr ⟨0, Finset.mem_univ 0, le_rfl⟩))
      rw [Finset.fold_max_le]
      refine ⟨hβr0_pos.le, fun r _ ↦ ?_⟩
      fin_cases r
      · exact le_rfl
      · simpa only [Fin.mk_one, Fin.isValue] using hβr1.le.trans hβr0_pos.le
      · simpa only [Fin.reduceFinMk, Fin.isValue] using hβr2.le.trans hβr0_pos.le
    have hfold_m : Finset.univ.fold max (0 : ℝ) βm = 0 := by
      refine le_antisymm ?_ ((Finset.le_fold_max _).mpr (Or.inl le_rfl))
      rw [Finset.fold_max_le]
      exact ⟨le_rfl, fun m _ ↦ by rw [hβm01 m]⟩
    rw [hfold_r, hfold_m, max_eq_left hβr0_pos.le]
  have hβmax_lt : max (Finset.univ.fold max (0 : ℝ) βr) (Finset.univ.fold max (0 : ℝ) βm) <
      -‖w‖ ^ 2 / φ := by
    have hrhs_phi : φ = (5 / 4 : ℝ) * inner ℝ w0 p0 := by
      rw [hφ_eq, real_inner_comm]
    rw [hβmax_eq]; dsimp only [βr]
    rw [betaRsu_def, hP0, max_eq_left (by norm_num : (0 : ℝ) ≤ 5 / 4), hrhs_phi]
    change -(inner ℝ w0 p0) / (5 / 4 * ‖p0‖ ^ 2) < -‖w‖ ^ 2 / (5 / 4 * inner ℝ w0 p0)
    have hcs : (inner ℝ w0 p0) ^ 2 ≤ ‖w0‖ ^ 2 * ‖p0‖ ^ 2 := by
      rw [← sq_abs]
      calc |inner ℝ w0 p0| ^ 2 ≤ (‖w0‖ * ‖p0‖) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm w0 p0) 2
        _ = ‖w0‖ ^ 2 * ‖p0‖ ^ 2 := mul_pow _ _ _
    have hstrict : (inner ℝ w0 p0) ^ 2 < ‖w‖ ^ 2 * ‖p0‖ ^ 2 :=
      hcs.trans_lt (mul_lt_mul_of_pos_right hw_norm_gt (sq_pos_of_pos (norm_pos_iff.mpr hp0_ne)))
    have hden1 : 0 < (5 / 4 : ℝ) * ‖p0‖ ^ 2 :=
      mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr hp0_ne))
    have hden2 : 0 < -((5 / 4 : ℝ) * inner ℝ w0 p0) := by
      rw [← mul_neg]; exact mul_pos (by norm_num) (neg_pos.mpr hinner0_neg)
    have hdiv : (-inner ℝ w0 p0) / ((5 / 4 : ℝ) * ‖p0‖ ^ 2) <
        ‖w‖ ^ 2 / (-((5 / 4 : ℝ) * inner ℝ w0 p0)) := by
      rw [div_lt_div_iff₀ hden1 hden2]; nlinarith
    have heq1 : (-inner ℝ w0 p0) / ((5 / 4 : ℝ) * ‖p0‖ ^ 2) =
        -(inner ℝ w0 p0) / (5 / 4 * ‖p0‖ ^ 2) := by ring
    have heq2 : ‖w‖ ^ 2 / (-((5 / 4 : ℝ) * inner ℝ w0 p0)) =
        -‖w‖ ^ 2 / (5 / 4 * inner ℝ w0 p0) := by ring
    linarith
  have hβr0_lt : βr 0 < -‖w‖ ^ 2 / φ := hβmax_eq ▸ hβmax_lt
  have hregime :
      0 ≤ φ ∨
      max (Finset.univ.fold max (0 : ℝ) βr) (Finset.univ.fold max (0 : ℝ) βm) <
        -‖w‖ ^ 2 / φ := Or.inr hβmax_lt
  let β := -‖w‖ ^ 2 / (2 * φ) + (1 / 2) * βr 0
  have hβ_eq : ∀ η' : ℝ,
      practicalBeta localMbs (1 / 100) (1 / 50) (1 / 10) fileSize capRSU capMBS reqProb
        resTime η' z = β := fun η' ↦ by
    rw [practicalBeta_def]; dsimp only
    change (if 0 ≤ φ then _ else if max (Finset.univ.fold max (0 : ℝ) βr)
        (Finset.univ.fold max (0 : ℝ) βm) < -‖w‖ ^ 2 / φ then _ else _) = β
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hφ_neg)),
      ite_eq_left_iff.mpr (fun h ↦ absurd hβmax_lt h), hβmax_eq]
  have hcond := practicalBeta_satisfies_simultaneous_conditions localMbs (1 / 100) (1 / 50)
    (1 / 10) fileSize capRSU capMBS reqProb resTime 0 z hregime
  rw [hβ_eq 0] at hcond
  let Lw := costGradLipConst 2 (1 / 100) (1 / 50) (1 / 10) fileSize reqProb resTime
  let Lc := constraintGradLipConst fileSize
  let g := penaltyObjectiveGrad localMbs (1 / 100) (1 / 50) (1 / 10) fileSize capRSU capMBS
    reqProb resTime β z
  let bW := etaW Lw β φ w g
  let bR0 := etaRsu1 Lc β (relaxedRsuConstraint fileSize (capRSU 0) (z.ofLp.1 0)) p0 w0
  let bR1 := etaRsu2 Lc (relaxedRsuConstraint fileSize (capRSU 1) (z.ofLp.1 1))
    (relaxedRsuConstraintGrad fileSize (z.ofLp.1 1))
    (relaxedCachingCostGradRsu localMbs (1 / 100) (1 / 50) (1 / 10) fileSize reqProb resTime z 1)
  let bR2 := etaRsu2 Lc (relaxedRsuConstraint fileSize (capRSU 2) (z.ofLp.1 2))
    (relaxedRsuConstraintGrad fileSize (z.ofLp.1 2))
    (relaxedCachingCostGradRsu localMbs (1 / 100) (1 / 50) (1 / 10) fileSize reqProb resTime z 2)
  let bM0 := etaMbs2 Lc (relaxedMbsConstraint fileSize (capMBS 0) (z.ofLp.2 0))
    (relaxedMbsConstraintGrad fileSize (z.ofLp.2 0))
    (relaxedCachingCostGradMbs localMbs (1 / 100) (1 / 50) (1 / 10) fileSize reqProb resTime z 0)
  let bM1 := etaMbs2 Lc (relaxedMbsConstraint fileSize (capMBS 1) (z.ofLp.2 1))
    (relaxedMbsConstraintGrad fileSize (z.ofLp.2 1))
    (relaxedCachingCostGradMbs localMbs (1 / 100) (1 / 50) (1 / 10) fileSize reqProb resTime z 1)
  have hLw_pos : 0 < Lw := by
    dsimp only [Lw]; rw [costGradLipConst_def]; refine Real.sqrt_pos.mpr ?_
    have hR : 0 < ((3 : ℕ) : ℝ) * ∑ f : Fin 2,
        ((∑ r : Fin 3, ∑ v : Fin 2, |reqProb v f * resTime v r|) *
          (retrievalDelayRsuPartialLip 2 3 (1 / 100) (1 / 50) (1 / 10) (fileSize f) : ℝ)) ^ 2 := by
      refine mul_pos (by norm_num) (Finset.sum_pos (fun f _ ↦ sq_pos_of_ne_zero ?_)
        Finset.univ_nonempty)
      refine mul_ne_zero (Finset.sum_pos (fun _ _ ↦ Finset.sum_pos
        (fun _ _ ↦ by norm_num [reqProb, resTime]) Finset.univ_nonempty)
        Finset.univ_nonempty).ne' ?_
      rw [retrievalDelayRsuPartialLip_def]
      have hf : 0 < fileSize f := by fin_cases f <;> norm_num [fileSize]
      have hnn : 0 < ‖(1 / 100 : ℝ) * fileSize f‖₊ :=
        nnNorm_pos.mpr (mul_ne_zero (by norm_num) hf.ne')
      exact (NNReal.coe_pos.mpr (by positivity)).ne'
    have hM : 0 ≤ ((2 : ℕ) : ℝ) * ∑ f : Fin 2,
        ((∑ r : Fin 3, ∑ v : Fin 2, |reqProb v f * resTime v r|) *
          (retrievalDelayMbsPartialLip 2 3 (1 / 100) (1 / 50) (1 / 10) (fileSize f) : ℝ)) ^ 2 := by
      positivity
    linarith
  have hLc_pos : 0 < Lc := by
    dsimp only [Lc]; rw [constraintGradLipConst_def, Fin.sum_univ_two]
    rw [show fileSize 0 ^ 2 + fileSize 1 ^ 2 = 5 by norm_num [fileSize]]
    positivity
  have hg_ne : g ≠ 0 := by
    intro hg0
    have hc := congrArg (fun u : CachingJointSpace 2 3 2 ↦ u.ofLp.1 1 0) hg0
    dsimp only [g] at hc
    rw [penaltyObjectiveGrad_fst, penaltyObjectiveGradRsu_apply, hP1,
      max_eq_right (by norm_num : (-1 / 2 : ℝ) ≤ 0), mul_zero, zero_smul, add_zero] at hc
    exact (hw1_neg 0).ne hc
  have hbW_pos : 0 < bW := by
    refine etaW_pos hLw_pos hg_ne ?_
    have hβ_lt_w : β < -‖w‖ ^ 2 / φ := by
      dsimp only [β]
      have hhalf : -‖w‖ ^ 2 / (2 * φ) = (1 / 2) * (-‖w‖ ^ 2 / φ) := by ring
      linarith [hβr0_lt]
    have hmul := mul_lt_mul_of_neg_right hβ_lt_w hφ_neg
    rw [div_mul_cancel₀ _ hφ_neg.ne] at hmul; linarith
  have hbR0_pos : 0 < bR0 := by
    have hβ_lt : βr 0 < β := by
      dsimp only [β]
      have hhalf : -‖w‖ ^ 2 / (2 * φ) = (1 / 2) * (-‖w‖ ^ 2 / φ) := by ring
      linarith [hβr0_lt]
    have hden_pos : 0 < max (relaxedRsuConstraint fileSize (capRSU 0) (z.ofLp.1 0)) 0 * ‖p0‖ ^ 2 :=
      mul_pos (by rw [hP0, max_eq_left (by norm_num : (0 : ℝ) ≤ 5 / 4)]; norm_num)
        (sq_pos_of_pos (norm_pos_iff.mpr hp0_ne))
    have hnum_pos : 0 < inner ℝ w0 p0 +
        β * max (relaxedRsuConstraint fileSize (capRSU 0) (z.ofLp.1 0)) 0 * ‖p0‖ ^ 2 := by
      have hmul := mul_lt_mul_of_pos_right hβ_lt hden_pos
      dsimp only [βr] at hmul; rw [betaRsu_def, div_mul_cancel₀ _ hden_pos.ne'] at hmul
      linarith
    have hgr0_ne : w0 + (β * max (relaxedRsuConstraint fileSize (capRSU 0) (z.ofLp.1 0)) 0) •
        p0 ≠ 0 := by
      intro h0
      have hi : inner ℝ p0 (w0 +
          (β * max (relaxedRsuConstraint fileSize (capRSU 0) (z.ofLp.1 0)) 0) • p0) = 0 := by
        rw [h0, inner_zero_right]
      rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm] at hi
      linarith
    dsimp only [bR0]; rw [etaRsu1_def]
    exact div_pos (by linarith) (mul_pos hLc_pos (sq_pos_of_pos (norm_pos_iff.mpr hgr0_ne)))
  have heta2_pos : ∀ {P : ℝ} {p wg : EuclideanSpace ℝ (Fin 2)}, P < 0 → wg ≠ 0 →
      0 < etaRsu2 Lc P p wg := fun {P p wg} hP hwg ↦ by
    rw [etaRsu2_def]
    have hwg_pos : 0 < ‖wg‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hwg)
    have hlt : (inner ℝ wg p) ^ 2 < (inner ℝ wg p) ^ 2 - 2 * Lc * ‖wg‖ ^ 2 * P := by
      have : 0 < -(2 * Lc * ‖wg‖ ^ 2 * P) := neg_pos.mpr (mul_neg_of_pos_of_neg (by positivity) hP)
      linarith
    have habs : |inner ℝ wg p| < Real.sqrt ((inner ℝ wg p) ^ 2 - 2 * Lc * ‖wg‖ ^ 2 * P) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt
    exact div_pos (by linarith [(abs_lt.mp habs).1]) (mul_pos hLc_pos hwg_pos)
  have heta2m_pos : ∀ {Q : ℝ} {q wg : EuclideanSpace ℝ (Fin 2)}, Q < 0 → wg ≠ 0 →
      0 < etaMbs2 Lc Q q wg := fun {Q q wg} hQ hwg ↦ by
    simpa only [etaMbs2_def, etaRsu2_def] using heta2_pos hQ hwg
  have hpartM_neg : ∀ r : Fin 3, ∀ m₀ : Fin 2, ∀ f : Fin 2,
      retrievalDelayMbsPartial localMbs (1 / 100) (1 / 50) (1 / 10) fileSize z r m₀ f < 0 := by
    intro r m₀ f
    rw [retrievalDelayMbsPartial_def]
    have hs : ∀ r', Real.sigmoid (z.ofLp.1 r' f) = 1 / 2 := fun r' ↦ by
      simp [z, Real.sigmoid_zero]
    have hm : ∀ m', Real.sigmoid (z.ofLp.2 m' f) = 1 / 2 := fun m' ↦ by
      simp [z, Real.sigmoid_zero]
    have hd : deriv Real.sigmoid (z.ofLp.2 m₀ f) = 1 / 4 := by
      simp [z, Real.deriv_sigmoid, Real.sigmoid_zero]; norm_num
    have hfpos : 0 < fileSize f := by fin_cases f <;> norm_num [fileSize]
    simp only [hs, hm, hd]
    have h1 : 0 ≤ if localMbs r = m₀ then
        (1 / 100 : ℝ) * fileSize f * (1 - 1 / 2) +
          (1 / 50 - 1 / 100) * fileSize f *
            ∏ r' ∈ clusterRsus localMbs (localMbs r), (1 - 1 / 2 : ℝ) else 0 := by
      split_ifs
      · refine add_nonneg (by positivity)
          (mul_nonneg (by norm_num; positivity) (Finset.prod_nonneg fun _ _ ↦ by norm_num))
      · exact le_rfl
    have h2 : 0 < ((1 / 100 : ℝ) * fileSize f *
        (∏ r' ∈ clusterRsus localMbs (localMbs r), (1 - 1 / 2 : ℝ)) +
        (1 / 10 - 1 / 50 - 1 / 100) * fileSize f * (∏ r' : Fin 3, (1 - 1 / 2 : ℝ))) *
        ∏ m' ∈ Finset.univ.erase m₀, (1 - 1 / 2 : ℝ) := by
      have ha : 0 < (1 / 100 : ℝ) * fileSize f *
          ∏ r' ∈ clusterRsus localMbs (localMbs r), (1 - 1 / 2 : ℝ) :=
        mul_pos (by positivity) (Finset.prod_pos fun _ _ ↦ by norm_num)
      have hb : 0 < (1 / 10 - 1 / 50 - 1 / 100 : ℝ) * fileSize f *
          ∏ r' : Fin 3, (1 - 1 / 2 : ℝ) :=
        mul_pos (by norm_num; positivity) (Finset.prod_pos fun _ _ ↦ by norm_num)
      have hc : 0 < ∏ m' ∈ Finset.univ.erase m₀, (1 - 1 / 2 : ℝ) :=
        Finset.prod_pos fun _ _ ↦ by norm_num
      exact mul_pos (add_pos ha hb) hc
    nlinarith
  have hw2_ne : relaxedCachingCostGradRsu localMbs (1 / 100) (1 / 50) (1 / 10)
      fileSize reqProb resTime z 2 ≠ 0 := fun h ↦ by
    have hc := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h
    rw [relaxedCachingCostGradRsu_apply] at hc
    have hneg : ∑ r : Fin 3, ∑ v : Fin 2, reqProb v 0 * resTime v r *
        retrievalDelayRsuPartial localMbs (1 / 100) (1 / 50) (1 / 10) fileSize z r 2 0 < 0 :=
      Finset.sum_neg (fun r _ ↦ Finset.sum_neg (fun v _ ↦
        mul_neg_of_pos_of_neg (by norm_num [reqProb, resTime]) (hpart_neg r 2 0))
        Finset.univ_nonempty) Finset.univ_nonempty
    exact hneg.ne hc
  have hw1_ne : relaxedCachingCostGradRsu localMbs (1 / 100) (1 / 50) (1 / 10)
      fileSize reqProb resTime z 1 ≠ 0 := fun h ↦
    (hw1_neg 0).ne (congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h)
  have hwm_ne : ∀ m : Fin 2, relaxedCachingCostGradMbs localMbs (1 / 100) (1 / 50) (1 / 10)
      fileSize reqProb resTime z m ≠ 0 := fun m h ↦ by
    have hc := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h
    rw [relaxedCachingCostGradMbs_apply] at hc
    have hneg : ∑ r : Fin 3, ∑ v : Fin 2, reqProb v 0 * resTime v r *
        retrievalDelayMbsPartial localMbs (1 / 100) (1 / 50) (1 / 10) fileSize z r m 0 < 0 :=
      Finset.sum_neg (fun r _ ↦ Finset.sum_neg (fun v _ ↦
        mul_neg_of_pos_of_neg (by norm_num [reqProb, resTime]) (hpartM_neg r m 0))
        Finset.univ_nonempty) Finset.univ_nonempty
    exact hneg.ne hc
  have hbR1_pos : 0 < bR1 := heta2_pos (by rw [hP1]; norm_num) hw1_ne
  have hbR2_pos : 0 < bR2 := heta2_pos (by rw [hP2]; norm_num) hw2_ne
  have hbM0_pos : 0 < bM0 := heta2m_pos (by rw [hQm 0]; norm_num) (hwm_ne 0)
  have hbM1_pos : 0 < bM1 := heta2m_pos (by rw [hQm 1]; norm_num) (hwm_ne 1)
  let dmin : ℝ := min bW (min bR0 (min bR1 (min bR2 (min bM0 bM1))))
  have hdmin_pos : 0 < dmin :=
    lt_min hbW_pos (lt_min hbR0_pos (lt_min hbR1_pos (lt_min hbR2_pos
      (lt_min hbM0_pos hbM1_pos))))
  let η : ℝ := dmin / 2
  have hη_pos : 0 < η := half_pos hdmin_pos
  have hη_le : η ≤ dmin := (half_lt_self hdmin_pos).le
  have hr_viol_zero : ∀ r : Fin 3,
      0 < relaxedRsuConstraint fileSize (capRSU r) (z.ofLp.1 r) → r = 0 := fun r hr ↦ by
    fin_cases r
    · rfl
    · change 0 < relaxedRsuConstraint fileSize (capRSU 1) (z.ofLp.1 1) at hr
      exact absurd hr (not_lt.mpr (by rw [hP1]; norm_num))
    · change 0 < relaxedRsuConstraint fileSize (capRSU 2) (z.ofLp.1 2) at hr
      exact absurd hr (not_lt.mpr (by rw [hP2]; norm_num))
  have hm_not_pos : ∀ m : Fin 2,
      ¬ 0 < relaxedMbsConstraint fileSize (capMBS m) (z.ofLp.2 m) := fun m hm ↦
    absurd hm (not_lt.mpr (by rw [hQm m]; norm_num))
  have hdes := dynamicCachingGdStep_practicalBeta_simultaneous_descent localMbs
    (1 / 100) (1 / 50) (1 / 10) fileSize capRSU capMBS reqProb resTime z
    (by
      have h' : 0 ≤ φ ∨ max (Finset.univ.fold max (0 : ℝ) fun r : Fin 3 ↦
          betaRsu (relaxedRsuConstraint fileSize (capRSU r) (z.ofLp.1 r))
            (relaxedRsuConstraintGrad fileSize (z.ofLp.1 r))
            (relaxedCachingCostGradRsu localMbs (1 / 100) (1 / 50) (1 / 10)
              fileSize reqProb resTime z r))
          (Finset.univ.fold max (0 : ℝ) fun m : Fin 2 ↦
            betaMbs (relaxedMbsConstraint fileSize (capMBS m) (z.ofLp.2 m))
              (relaxedMbsConstraintGrad fileSize (z.ofLp.2 m))
              (relaxedCachingCostGradMbs localMbs (1 / 100) (1 / 50) (1 / 10)
                fileSize reqProb resTime z m)) < -‖w‖ ^ 2 / φ := hregime
      exact h')
    hη_pos.le
    (by rw [hβ_eq η]; exact hη_le.trans (min_le_left _ _))
    (fun r hr ↦ by
      obtain rfl := hr_viol_zero r hr
      rw [hβ_eq η]; exact hη_le.trans ((min_le_right _ _).trans (min_le_left _ _)))
    (fun r hr ↦ by
      fin_cases r
      · change relaxedRsuConstraint fileSize (capRSU 0) (z.ofLp.1 0) ≤ 0 at hr
        exact absurd hr (not_le.mpr (by rw [hP0]; norm_num))
      · exact hη_le.trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      · exact hη_le.trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans
            ((min_le_right _ _).trans (min_le_left _ _)))))
    (fun m hm ↦ absurd hm (hm_not_pos m))
    (fun m _ ↦ by
      fin_cases m
      · exact hη_le.trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
            ((min_le_right _ _).trans (min_le_left _ _)))))
      · exact hη_le.trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
            ((min_le_right _ _).trans (min_le_right _ _))))))
  refine ⟨localMbs, 1 / 100, 1 / 50, 1 / 10, fileSize, capRSU, capMBS, reqProb, resTime, z, η,
    by norm_num, by norm_num, by norm_num,
    fun f ↦ by fin_cases f <;> norm_num [fileSize],
    fun r ↦ by fin_cases r <;> norm_num [capRSU],
    fun m ↦ by fin_cases m <;> norm_num [capMBS],
    fun _ _ ↦ by norm_num [reqProb], fun _ _ ↦ by norm_num [resTime],
    by rw [hP0]; norm_num, by rw [hP1]; norm_num, by rw [hP2]; norm_num,
    fun m ↦ by rw [hQm m]; norm_num, hη_pos, hdes.1,
    hdes.2.1 0 (by rw [hP0]; norm_num),
    hdes.2.2.1 1 (by rw [hP1]; norm_num),
    hdes.2.2.1 2 (by rw [hP2]; norm_num),
    fun m ↦ hdes.2.2.2.2 m (by rw [hQm m]; norm_num)⟩

end NonVacuityWitnesses

end

end

end Papers.arxiv_2305_07584
