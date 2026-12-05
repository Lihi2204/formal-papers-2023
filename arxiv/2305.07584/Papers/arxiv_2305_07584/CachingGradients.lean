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

public import Papers.arxiv_2305_07584.CachingModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Exact Riesz Gradients for Relaxed Constraints, Expected Cost, and Penalty Objective

This module defines the closed-form Riesz gradients of the sigmoid-relaxed RSU and MBS capacity
constraints, the relaxed total expected caching cost, and the exterior penalty objective from
`arXiv:2305.07584v1` (Section 6.1, Equation (26)), and proves `HasGradientAt` everywhere on
`EuclideanSpace ℝ (Fin F)` and `CachingJointSpace M R F`.

## Main declarations

- **Constraint gradients**: `relaxedRsuConstraintGrad`, `relaxedMbsConstraintGrad`,
  `hasGradientAt_relaxedRsuConstraint`, `hasGradientAt_relaxedMbsConstraint`.
- **Objective and penalty gradients**: `retrievalDelayRsuPartial`, `retrievalDelayMbsPartial`,
  `relaxedCachingCostGradRsu`, `relaxedCachingCostGradMbs`, `relaxedCachingCostGrad`,
  `penaltyObjectiveGradRsu`, `penaltyObjectiveGradMbs`, `penaltyObjectiveGrad`,
  `hasGradientAt_relaxedCachingCost`, `hasGradientAt_penaltyObjective`.

## Source correspondence

- `FINAL_VERSION.tex`: Section 6.1, Equation (26).

## Formalization Notes

- Section 6.1 (line 401) contains the notation typo $\mathbf{w}_{\tilde{\mathbf{y}}_r}$
  for $\mathbf{w}_{\tilde{\mathbf{y}}_m}$.
-/

namespace Papers.arxiv_2305_07584

open scoped ENNReal RealInnerProductSpace

public section

noncomputable section

/-- Exact Riesz gradient `p_r(x̃_r)` of `relaxedRsuConstraint` on `EuclideanSpace ℝ (Fin F)`. -/
def relaxedRsuConstraintGrad {F : ℕ} (fileSize : Fin F → ℝ)
    (xr : EuclideanSpace ℝ (Fin F)) : EuclideanSpace ℝ (Fin F) :=
  WithLp.toLp 2 fun f : Fin F ↦ fileSize f * deriv Real.sigmoid (xr f)

/-- Definitional formula for `relaxedRsuConstraintGrad`. -/
theorem relaxedRsuConstraintGrad_def {F : ℕ} (fileSize : Fin F → ℝ)
    (xr : EuclideanSpace ℝ (Fin F)) :
    relaxedRsuConstraintGrad fileSize xr =
      WithLp.toLp 2 fun f : Fin F ↦ fileSize f * deriv Real.sigmoid (xr f) := by
  unfold relaxedRsuConstraintGrad; rfl

@[simp]
theorem relaxedRsuConstraintGrad_apply {F : ℕ} (fileSize : Fin F → ℝ)
    (xr : EuclideanSpace ℝ (Fin F)) (f : Fin F) :
    relaxedRsuConstraintGrad fileSize xr f = fileSize f * deriv Real.sigmoid (xr f) := by
  unfold relaxedRsuConstraintGrad; rfl

/-- Exact Riesz gradient `q_m(ỹ_m)` of `relaxedMbsConstraint` on `EuclideanSpace ℝ (Fin F)`. -/
def relaxedMbsConstraintGrad {F : ℕ} (fileSize : Fin F → ℝ)
    (ym : EuclideanSpace ℝ (Fin F)) : EuclideanSpace ℝ (Fin F) :=
  WithLp.toLp 2 fun f : Fin F ↦ fileSize f * deriv Real.sigmoid (ym f)

/-- Definitional formula for `relaxedMbsConstraintGrad`. -/
theorem relaxedMbsConstraintGrad_def {F : ℕ} (fileSize : Fin F → ℝ)
    (ym : EuclideanSpace ℝ (Fin F)) :
    relaxedMbsConstraintGrad fileSize ym =
      WithLp.toLp 2 fun f : Fin F ↦ fileSize f * deriv Real.sigmoid (ym f) := by
  unfold relaxedMbsConstraintGrad; rfl

@[simp]
theorem relaxedMbsConstraintGrad_apply {F : ℕ} (fileSize : Fin F → ℝ)
    (ym : EuclideanSpace ℝ (Fin F)) (f : Fin F) :
    relaxedMbsConstraintGrad fileSize ym f = fileSize f * deriv Real.sigmoid (ym f) := by
  unfold relaxedMbsConstraintGrad; rfl

/-- Partial derivative of `retrievalDelayPoly localMbs τMR τMM τCM fileSize (σ x̃) (σ ỹ) r f`
with respect to the RSU decision variable `x̃_{r₀, f}`. -/
def retrievalDelayRsuPartial {M R F : ℕ} (localMbs : Fin R → Fin M) (τMR τMM τCM : ℝ)
    (fileSize : Fin F → ℝ) (z : CachingJointSpace M R F) (r r₀ : Fin R) (f : Fin F) : ℝ :=
  let α : Fin R → ℝ := fun r' ↦ 1 - Real.sigmoid (z.ofLp.1 r' f)
  let βv : Fin M → ℝ := fun m' ↦ 1 - Real.sigmoid (z.ofLp.2 m' f)
  let Q : ℝ := ∏ m' : Fin M, βv m'
  let dAlpha : ℝ :=
    (if r = r₀ then τMR * fileSize f * (1 + βv (localMbs r)) else 0) +
    (if r₀ ∈ clusterRsus localMbs (localMbs r) then
      (τMR * fileSize f * Q + (τMM - τMR) * fileSize f * βv (localMbs r)) *
        ∏ r' ∈ (clusterRsus localMbs (localMbs r)).erase r₀, α r'
    else 0) +
    (τCM - τMM - τMR) * fileSize f * Q * ∏ r' ∈ Finset.univ.erase r₀, α r'
  (-(deriv Real.sigmoid (z.ofLp.1 r₀ f))) * dAlpha

/-- Definitional formula for `retrievalDelayRsuPartial`. -/
theorem retrievalDelayRsuPartial_def {M R F : ℕ} (localMbs : Fin R → Fin M) (τMR τMM τCM : ℝ)
    (fileSize : Fin F → ℝ) (z : CachingJointSpace M R F) (r r₀ : Fin R) (f : Fin F) :
    retrievalDelayRsuPartial localMbs τMR τMM τCM fileSize z r r₀ f =
      (-(deriv Real.sigmoid (z.ofLp.1 r₀ f))) *
        ((if r = r₀ then τMR * fileSize f * (1 + (1 - Real.sigmoid (z.ofLp.2 (localMbs r) f)))
          else 0) +
         (if r₀ ∈ clusterRsus localMbs (localMbs r) then
            (τMR * fileSize f * (∏ m' : Fin M, (1 - Real.sigmoid (z.ofLp.2 m' f))) +
              (τMM - τMR) * fileSize f * (1 - Real.sigmoid (z.ofLp.2 (localMbs r) f))) *
              ∏ r' ∈ (clusterRsus localMbs (localMbs r)).erase r₀,
                (1 - Real.sigmoid (z.ofLp.1 r' f))
          else 0) +
         (τCM - τMM - τMR) * fileSize f * (∏ m' : Fin M, (1 - Real.sigmoid (z.ofLp.2 m' f))) *
           ∏ r' ∈ Finset.univ.erase r₀, (1 - Real.sigmoid (z.ofLp.1 r' f))) := by
  unfold retrievalDelayRsuPartial; rfl

/-- Partial derivative of `retrievalDelayPoly localMbs τMR τMM τCM fileSize (σ x̃) (σ ỹ) r f`
with respect to the MBS decision variable `ỹ_{m₀, f}`. -/
def retrievalDelayMbsPartial {M R F : ℕ} (localMbs : Fin R → Fin M) (τMR τMM τCM : ℝ)
    (fileSize : Fin F → ℝ) (z : CachingJointSpace M R F) (r : Fin R) (m₀ : Fin M)
    (f : Fin F) : ℝ :=
  let α : Fin R → ℝ := fun r' ↦ 1 - Real.sigmoid (z.ofLp.1 r' f)
  let βv : Fin M → ℝ := fun m' ↦ 1 - Real.sigmoid (z.ofLp.2 m' f)
  let Pm : ℝ := ∏ r' ∈ clusterRsus localMbs (localMbs r), α r'
  let P : ℝ := ∏ r' : Fin R, α r'
  let dBeta : ℝ :=
    (if localMbs r = m₀ then τMR * fileSize f * α r + (τMM - τMR) * fileSize f * Pm else 0) +
    (τMR * fileSize f * Pm + (τCM - τMM - τMR) * fileSize f * P) *
      ∏ m' ∈ Finset.univ.erase m₀, βv m'
  (-(deriv Real.sigmoid (z.ofLp.2 m₀ f))) * dBeta

/-- Definitional formula for `retrievalDelayMbsPartial`. -/
theorem retrievalDelayMbsPartial_def {M R F : ℕ} (localMbs : Fin R → Fin M) (τMR τMM τCM : ℝ)
    (fileSize : Fin F → ℝ) (z : CachingJointSpace M R F) (r : Fin R) (m₀ : Fin M)
    (f : Fin F) :
    retrievalDelayMbsPartial localMbs τMR τMM τCM fileSize z r m₀ f =
      (-(deriv Real.sigmoid (z.ofLp.2 m₀ f))) *
        ((if localMbs r = m₀ then
            τMR * fileSize f * (1 - Real.sigmoid (z.ofLp.1 r f)) +
              (τMM - τMR) * fileSize f *
                ∏ r' ∈ clusterRsus localMbs (localMbs r), (1 - Real.sigmoid (z.ofLp.1 r' f))
          else 0) +
         (τMR * fileSize f *
            (∏ r' ∈ clusterRsus localMbs (localMbs r), (1 - Real.sigmoid (z.ofLp.1 r' f))) +
          (τCM - τMM - τMR) * fileSize f *
            (∏ r' : Fin R, (1 - Real.sigmoid (z.ofLp.1 r' f)))) *
           ∏ m' ∈ Finset.univ.erase m₀, (1 - Real.sigmoid (z.ofLp.2 m' f))) := by
  unfold retrievalDelayMbsPartial; rfl

/-- Block RSU gradient `w_{x̃_r}(z)` of `relaxedCachingCost` with respect to `x̃_r`. -/
def relaxedCachingCostGradRsu {M R V F : ℕ} (localMbs : Fin R → Fin M) (τMR τMM τCM : ℝ)
    (fileSize : Fin F → ℝ) (reqProb : Fin V → Fin F → ℝ) (resTime : Fin V → Fin R → ℝ)
    (z : CachingJointSpace M R F) (r₀ : Fin R) : EuclideanSpace ℝ (Fin F) :=
  WithLp.toLp 2 fun f : Fin F ↦
    ∑ r : Fin R, ∑ v : Fin V,
      reqProb v f * resTime v r * retrievalDelayRsuPartial localMbs τMR τMM τCM fileSize z r r₀ f

/-- Block MBS gradient `w_{ỹ_m}(z)` of `relaxedCachingCost` with respect to `ỹ_m`. -/
def relaxedCachingCostGradMbs {M R V F : ℕ} (localMbs : Fin R → Fin M) (τMR τMM τCM : ℝ)
    (fileSize : Fin F → ℝ) (reqProb : Fin V → Fin F → ℝ) (resTime : Fin V → Fin R → ℝ)
    (z : CachingJointSpace M R F) (m₀ : Fin M) : EuclideanSpace ℝ (Fin F) :=
  WithLp.toLp 2 fun f : Fin F ↦
    ∑ r : Fin R, ∑ v : Fin V,
      reqProb v f * resTime v r * retrievalDelayMbsPartial localMbs τMR τMM τCM fileSize z r m₀ f

/-- Full Riesz gradient `w(z) = (w_{x̃}, w_{ỹ})` of `relaxedCachingCost` on
`CachingJointSpace M R F`. -/
def relaxedCachingCostGrad {M R V F : ℕ} (localMbs : Fin R → Fin M) (τMR τMM τCM : ℝ)
    (fileSize : Fin F → ℝ) (reqProb : Fin V → Fin F → ℝ) (resTime : Fin V → Fin R → ℝ)
    (z : CachingJointSpace M R F) : CachingJointSpace M R F :=
  WithLp.toLp 2
    (WithLp.toLp 2 (relaxedCachingCostGradRsu localMbs τMR τMM τCM fileSize reqProb resTime z),
     WithLp.toLp 2 (relaxedCachingCostGradMbs localMbs τMR τMM τCM fileSize reqProb resTime z))

@[simp]
theorem relaxedCachingCostGradRsu_apply {M R V F : ℕ} (localMbs : Fin R → Fin M)
    (τMR τMM τCM : ℝ) (fileSize : Fin F → ℝ) (reqProb : Fin V → Fin F → ℝ)
    (resTime : Fin V → Fin R → ℝ) (z : CachingJointSpace M R F) (r₀ : Fin R) (f : Fin F) :
    relaxedCachingCostGradRsu localMbs τMR τMM τCM fileSize reqProb resTime z r₀ f =
      ∑ r : Fin R, ∑ v : Fin V,
        reqProb v f * resTime v r *
          retrievalDelayRsuPartial localMbs τMR τMM τCM fileSize z r r₀ f := by
  unfold relaxedCachingCostGradRsu; rfl

@[simp]
theorem relaxedCachingCostGradMbs_apply {M R V F : ℕ} (localMbs : Fin R → Fin M)
    (τMR τMM τCM : ℝ) (fileSize : Fin F → ℝ) (reqProb : Fin V → Fin F → ℝ)
    (resTime : Fin V → Fin R → ℝ) (z : CachingJointSpace M R F) (m₀ : Fin M) (f : Fin F) :
    relaxedCachingCostGradMbs localMbs τMR τMM τCM fileSize reqProb resTime z m₀ f =
      ∑ r : Fin R, ∑ v : Fin V,
        reqProb v f * resTime v r *
          retrievalDelayMbsPartial localMbs τMR τMM τCM fileSize z r m₀ f := by
  unfold relaxedCachingCostGradMbs; rfl

theorem relaxedCachingCostGrad_fst {M R V F : ℕ} (localMbs : Fin R → Fin M) (τMR τMM τCM : ℝ)
    (fileSize : Fin F → ℝ) (reqProb : Fin V → Fin F → ℝ) (resTime : Fin V → Fin R → ℝ)
    (z : CachingJointSpace M R F) (r₀ : Fin R) :
    (relaxedCachingCostGrad localMbs τMR τMM τCM fileSize reqProb resTime z).ofLp.1 r₀ =
      relaxedCachingCostGradRsu localMbs τMR τMM τCM fileSize reqProb resTime z r₀ := by
  unfold relaxedCachingCostGrad; rfl

@[simp]
theorem relaxedCachingCostGrad_withLp_fst {M R V F : ℕ} (localMbs : Fin R → Fin M)
    (τMR τMM τCM : ℝ) (fileSize : Fin F → ℝ) (reqProb : Fin V → Fin F → ℝ)
    (resTime : Fin V → Fin R → ℝ) (z : CachingJointSpace M R F) (r₀ : Fin R) :
    (WithLp.fst (relaxedCachingCostGrad localMbs τMR τMM τCM
      fileSize reqProb resTime z)).ofLp r₀ =
      relaxedCachingCostGradRsu localMbs τMR τMM τCM fileSize reqProb resTime z r₀ := by
  unfold relaxedCachingCostGrad; rfl

theorem relaxedCachingCostGrad_snd {M R V F : ℕ} (localMbs : Fin R → Fin M) (τMR τMM τCM : ℝ)
    (fileSize : Fin F → ℝ) (reqProb : Fin V → Fin F → ℝ) (resTime : Fin V → Fin R → ℝ)
    (z : CachingJointSpace M R F) (m₀ : Fin M) :
    (relaxedCachingCostGrad localMbs τMR τMM τCM fileSize reqProb resTime z).ofLp.2 m₀ =
      relaxedCachingCostGradMbs localMbs τMR τMM τCM fileSize reqProb resTime z m₀ := by
  unfold relaxedCachingCostGrad; rfl

@[simp]
theorem relaxedCachingCostGrad_withLp_snd {M R V F : ℕ} (localMbs : Fin R → Fin M)
    (τMR τMM τCM : ℝ) (fileSize : Fin F → ℝ) (reqProb : Fin V → Fin F → ℝ)
    (resTime : Fin V → Fin R → ℝ) (z : CachingJointSpace M R F) (m₀ : Fin M) :
    (WithLp.snd (relaxedCachingCostGrad localMbs τMR τMM τCM
      fileSize reqProb resTime z)).ofLp m₀ =
      relaxedCachingCostGradMbs localMbs τMR τMM τCM fileSize reqProb resTime z m₀ := by
  unfold relaxedCachingCostGrad; rfl

/-- Block RSU component `(∇L)_{x̃_r} = w_{x̃_r} + β ReLU(P_r(x̃_r)) p_r` (Equation (26)). -/
def penaltyObjectiveGradRsu {M R V F : ℕ} (localMbs : Fin R → Fin M) (τMR τMM τCM : ℝ)
    (fileSize : Fin F → ℝ) (capRSU : Fin R → ℝ)
    (reqProb : Fin V → Fin F → ℝ) (resTime : Fin V → Fin R → ℝ) (β : ℝ)
    (z : CachingJointSpace M R F) (r : Fin R) : EuclideanSpace ℝ (Fin F) :=
  relaxedCachingCostGradRsu localMbs τMR τMM τCM fileSize reqProb resTime z r +
    (β * max (relaxedRsuConstraint fileSize (capRSU r) (z.ofLp.1 r)) 0) •
      relaxedRsuConstraintGrad fileSize (z.ofLp.1 r)

/-- Block MBS component `(∇L)_{ỹ_m} = w_{ỹ_m} + β ReLU(Q_m(ỹ_m)) q_m` (Equation (26)). -/
def penaltyObjectiveGradMbs {M R V F : ℕ} (localMbs : Fin R → Fin M) (τMR τMM τCM : ℝ)
    (fileSize : Fin F → ℝ) (capMBS : Fin M → ℝ)
    (reqProb : Fin V → Fin F → ℝ) (resTime : Fin V → Fin R → ℝ) (β : ℝ)
    (z : CachingJointSpace M R F) (m : Fin M) : EuclideanSpace ℝ (Fin F) :=
  relaxedCachingCostGradMbs localMbs τMR τMM τCM fileSize reqProb resTime z m +
    (β * max (relaxedMbsConstraint fileSize (capMBS m) (z.ofLp.2 m)) 0) •
      relaxedMbsConstraintGrad fileSize (z.ofLp.2 m)

/-- Full Riesz gradient `∇L(x̃, ỹ)` of the extended penalty objective (Equation (26)). -/
def penaltyObjectiveGrad {M R V F : ℕ} (localMbs : Fin R → Fin M) (τMR τMM τCM : ℝ)
    (fileSize : Fin F → ℝ) (capRSU : Fin R → ℝ) (capMBS : Fin M → ℝ)
    (reqProb : Fin V → Fin F → ℝ) (resTime : Fin V → Fin R → ℝ) (β : ℝ)
    (z : CachingJointSpace M R F) : CachingJointSpace M R F :=
  WithLp.toLp 2
    (WithLp.toLp 2
      (penaltyObjectiveGradRsu localMbs τMR τMM τCM fileSize capRSU reqProb resTime β z),
     WithLp.toLp 2
      (penaltyObjectiveGradMbs localMbs τMR τMM τCM fileSize capMBS reqProb resTime β z))

theorem penaltyObjectiveGrad_fst {M R V F : ℕ} (localMbs : Fin R → Fin M) (τMR τMM τCM : ℝ)
    (fileSize : Fin F → ℝ) (capRSU : Fin R → ℝ) (capMBS : Fin M → ℝ)
    (reqProb : Fin V → Fin F → ℝ) (resTime : Fin V → Fin R → ℝ) (β : ℝ)
    (z : CachingJointSpace M R F) (r : Fin R) :
    (penaltyObjectiveGrad localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime β z).ofLp.1
      r =
      penaltyObjectiveGradRsu localMbs τMR τMM τCM fileSize capRSU reqProb resTime β z r := by
  unfold penaltyObjectiveGrad; rfl

@[simp]
theorem penaltyObjectiveGrad_withLp_fst {M R V F : ℕ} (localMbs : Fin R → Fin M) (τMR τMM τCM : ℝ)
    (fileSize : Fin F → ℝ) (capRSU : Fin R → ℝ) (capMBS : Fin M → ℝ)
    (reqProb : Fin V → Fin F → ℝ) (resTime : Fin V → Fin R → ℝ) (β : ℝ)
    (z : CachingJointSpace M R F) (r : Fin R) :
    (WithLp.fst (penaltyObjectiveGrad localMbs τMR τMM τCM
      fileSize capRSU capMBS reqProb resTime β z)).ofLp r =
      penaltyObjectiveGradRsu localMbs τMR τMM τCM fileSize capRSU reqProb resTime β z r := by
  unfold penaltyObjectiveGrad; rfl

theorem penaltyObjectiveGrad_snd {M R V F : ℕ} (localMbs : Fin R → Fin M) (τMR τMM τCM : ℝ)
    (fileSize : Fin F → ℝ) (capRSU : Fin R → ℝ) (capMBS : Fin M → ℝ)
    (reqProb : Fin V → Fin F → ℝ) (resTime : Fin V → Fin R → ℝ) (β : ℝ)
    (z : CachingJointSpace M R F) (m : Fin M) :
    (penaltyObjectiveGrad localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime β z).ofLp.2
      m =
      penaltyObjectiveGradMbs localMbs τMR τMM τCM fileSize capMBS reqProb resTime β z m := by
  unfold penaltyObjectiveGrad; rfl

@[simp]
theorem penaltyObjectiveGrad_withLp_snd {M R V F : ℕ} (localMbs : Fin R → Fin M) (τMR τMM τCM : ℝ)
    (fileSize : Fin F → ℝ) (capRSU : Fin R → ℝ) (capMBS : Fin M → ℝ)
    (reqProb : Fin V → Fin F → ℝ) (resTime : Fin V → Fin R → ℝ) (β : ℝ)
    (z : CachingJointSpace M R F) (m : Fin M) :
    (WithLp.snd (penaltyObjectiveGrad localMbs τMR τMM τCM
      fileSize capRSU capMBS reqProb resTime β z)).ofLp m =
      penaltyObjectiveGradMbs localMbs τMR τMM τCM fileSize capMBS reqProb resTime β z m := by
  unfold penaltyObjectiveGrad; rfl

theorem penaltyObjectiveGradRsu_apply {M R V F : ℕ} (localMbs : Fin R → Fin M) (τMR τMM τCM : ℝ)
    (fileSize : Fin F → ℝ) (capRSU : Fin R → ℝ)
    (reqProb : Fin V → Fin F → ℝ) (resTime : Fin V → Fin R → ℝ) (β : ℝ)
    (z : CachingJointSpace M R F) (r : Fin R) :
    penaltyObjectiveGradRsu localMbs τMR τMM τCM fileSize capRSU reqProb resTime β z r =
      relaxedCachingCostGradRsu localMbs τMR τMM τCM fileSize reqProb resTime z r +
        (β * max (relaxedRsuConstraint fileSize (capRSU r) (z.ofLp.1 r)) 0) •
          relaxedRsuConstraintGrad fileSize (z.ofLp.1 r) := by
  unfold penaltyObjectiveGradRsu; rfl

theorem penaltyObjectiveGradMbs_apply {M R V F : ℕ} (localMbs : Fin R → Fin M) (τMR τMM τCM : ℝ)
    (fileSize : Fin F → ℝ) (capMBS : Fin M → ℝ)
    (reqProb : Fin V → Fin F → ℝ) (resTime : Fin V → Fin R → ℝ) (β : ℝ)
    (z : CachingJointSpace M R F) (m : Fin M) :
    penaltyObjectiveGradMbs localMbs τMR τMM τCM fileSize capMBS reqProb resTime β z m =
      relaxedCachingCostGradMbs localMbs τMR τMM τCM fileSize reqProb resTime z m +
        (β * max (relaxedMbsConstraint fileSize (capMBS m) (z.ofLp.2 m)) 0) •
          relaxedMbsConstraintGrad fileSize (z.ofLp.2 m) := by
  unfold penaltyObjectiveGradMbs; rfl

private def rsuCoordCLM {M R F : ℕ} (r : Fin R) (f : Fin F) :
    CachingJointSpace M R F →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) f).comp
    ((PiLp.proj (2 : ℝ≥0∞) (fun _ : Fin R ↦ EuclideanSpace ℝ (Fin F)) r).comp
      (WithLp.fstL 2 ℝ (CachingRsuSpace R F) (CachingMbsSpace M F)))

private def mbsCoordCLM {M R F : ℕ} (m : Fin M) (f : Fin F) :
    CachingJointSpace M R F →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) f).comp
    ((PiLp.proj (2 : ℝ≥0∞) (fun _ : Fin M ↦ EuclideanSpace ℝ (Fin F)) m).comp
      (WithLp.sndL 2 ℝ (CachingRsuSpace R F) (CachingMbsSpace M F)))

private lemma rsuCoordCLM_apply {M R F : ℕ} (r : Fin R) (f : Fin F)
    (z : CachingJointSpace M R F) :
    rsuCoordCLM r f z = z.ofLp.1 r f := by
  unfold rsuCoordCLM; rfl

private lemma mbsCoordCLM_apply {M R F : ℕ} (m : Fin M) (f : Fin F)
    (z : CachingJointSpace M R F) :
    mbsCoordCLM m f z = z.ofLp.2 m f := by
  unfold mbsCoordCLM; rfl

private lemma innerSL_joint_eq_sum {M R F : ℕ} (g v : CachingJointSpace M R F) :
    inner ℝ g v =
      (∑ r : Fin R, ∑ f : Fin F, g.ofLp.1 r f * v.ofLp.1 r f) +
        (∑ m : Fin M, ∑ f : Fin F, g.ofLp.2 m f * v.ofLp.2 m f) := by
  rw [WithLp.prod_inner_apply, PiLp.inner_apply, PiLp.inner_apply]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
  · rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    simp [mul_comm]
  · rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    simp [mul_comm]

private lemma hasFDerivAt_euclid_coord_comp {F : ℕ} (g : ℝ → ℝ) (g' : ℝ → ℝ)
    (hg : ∀ t, HasDerivAt g (g' t) t) (f : Fin F) (x : EuclideanSpace ℝ (Fin F)) :
    HasFDerivAt (fun u : EuclideanSpace ℝ (Fin F) ↦ g (u f))
      (g' (x f) • EuclideanSpace.proj (𝕜 := ℝ) f) x := by
  have hproj : HasFDerivAt (EuclideanSpace.proj (𝕜 := ℝ) f)
      (EuclideanSpace.proj (𝕜 := ℝ) f) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) f).hasFDerivAt
  refine ((hg (x f)).comp_hasFDerivAt x hproj).congr_fderiv ?_
  ext v
  simp [smul_eq_mul]

/-- Exact Riesz gradient of `relaxedRsuConstraint` on `EuclideanSpace ℝ (Fin F)`. -/
theorem hasGradientAt_relaxedRsuConstraint {F : ℕ} (fileSize : Fin F → ℝ) (capRSU : ℝ)
    (xr : EuclideanSpace ℝ (Fin F)) :
    HasGradientAt (relaxedRsuConstraint fileSize capRSU)
      (relaxedRsuConstraintGrad fileSize xr) xr := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hf : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin F) ↦
      (∑ f : Fin F, Real.sigmoid (u f) * fileSize f) - capRSU)
      (∑ f : Fin F, (fileSize f * deriv Real.sigmoid (xr f)) •
        EuclideanSpace.proj (𝕜 := ℝ) f) xr := by
    refine (HasFDerivAt.fun_sum fun f _ ↦ ?_).sub_const capRSU
    have hsig := hasFDerivAt_euclid_coord_comp Real.sigmoid (deriv Real.sigmoid)
      (fun t ↦ by rw [(Real.hasDerivAt_sigmoid t).deriv]; exact Real.hasDerivAt_sigmoid t) f xr
    refine (hsig.mul_const (fileSize f)).congr_fderiv ?_
    ext v
    simp [smul_eq_mul]
    ring
  have hfn : relaxedRsuConstraint fileSize capRSU =
      fun u : EuclideanSpace ℝ (Fin F) ↦ (∑ f : Fin F, Real.sigmoid (u f) * fileSize f) - capRSU :=
    relaxedRsuConstraint_def fileSize capRSU
  rw [hfn]
  refine hf.congr_fderiv ?_
  ext v
  change (∑ f : Fin F, (fileSize f * deriv Real.sigmoid (xr f)) •
      EuclideanSpace.proj (𝕜 := ℝ) f) v =
    inner ℝ (relaxedRsuConstraintGrad fileSize xr) v
  rw [PiLp.inner_apply]
  simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
    EuclideanSpace.coe_proj, smul_eq_mul, relaxedRsuConstraintGrad_apply, RCLike.inner_apply,
    conj_trivial]
  refine Finset.sum_congr rfl fun f _ ↦ by ring

/-- Exact Riesz gradient of `relaxedMbsConstraint` on `EuclideanSpace ℝ (Fin F)`. -/
theorem hasGradientAt_relaxedMbsConstraint {F : ℕ} (fileSize : Fin F → ℝ) (capMBS : ℝ)
    (ym : EuclideanSpace ℝ (Fin F)) :
    HasGradientAt (relaxedMbsConstraint fileSize capMBS)
      (relaxedMbsConstraintGrad fileSize ym) ym := by
  have h := hasGradientAt_relaxedRsuConstraint fileSize capMBS ym
  simpa only [relaxedMbsConstraint_def, relaxedRsuConstraint_def,
    relaxedMbsConstraintGrad_def, relaxedRsuConstraintGrad_def] using h

private lemma hasFDerivAt_finset_prod {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq ι] (s : Finset ι) (a : ι → E → ℝ) (a' : ι → E →L[ℝ] ℝ) {z : E}
    (ha : ∀ i ∈ s, HasFDerivAt (a i) (a' i) z) :
    HasFDerivAt (fun u ↦ ∏ i ∈ s, a i u)
      (∑ i ∈ s, (∏ j ∈ s.erase i, a j z) • a' i) z := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using hasFDerivAt_const (1 : ℝ) z
  | @insert k s hk ih =>
    have hak : HasFDerivAt (a k) (a' k) z := ha k (Finset.mem_insert_self k s)
    have his : HasFDerivAt (fun u ↦ ∏ i ∈ s, a i u)
        (∑ i ∈ s, (∏ j ∈ s.erase i, a j z) • a' i) z :=
      ih fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    have hprod : (fun u ↦ ∏ i ∈ insert k s, a i u) = a k * fun u ↦ ∏ i ∈ s, a i u := by
      ext u; exact Finset.prod_insert hk
    rw [hprod]
    have hmul := hak.mul his
    refine hmul.congr_fderiv ?_
    ext v
    simp only [Finset.sum_insert hk, add_apply, smul_apply,
      FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.erase_insert hk]
    have hsum : (∑ i ∈ s, (∏ j ∈ (insert k s).erase i, a j z) * a' i v) =
        a k z * ∑ i ∈ s, (∏ j ∈ s.erase i, a j z) * a' i v := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : k ≠ i := fun h ↦ hk (h ▸ hi)
      rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [hk])]
      ring
    rw [hsum]
    ring

private lemma hasFDerivAt_one_sub_sigmoid_rsu {M R F : ℕ} (r : Fin R) (f : Fin F)
    (z : CachingJointSpace M R F) :
    HasFDerivAt (fun u : CachingJointSpace M R F ↦ 1 - Real.sigmoid (u.ofLp.1 r f))
      ((-deriv Real.sigmoid (z.ofLp.1 r f)) • rsuCoordCLM r f) z := by
  have hsig : HasDerivAt Real.sigmoid (Real.sigmoid (rsuCoordCLM (M := M) r f z) *
      (1 - Real.sigmoid (rsuCoordCLM (M := M) r f z))) (rsuCoordCLM (M := M) r f z) :=
    Real.hasDerivAt_sigmoid _
  have hs := hsig.comp_hasFDerivAt z (rsuCoordCLM (M := M) r f).hasFDerivAt
  have hfun : (fun u : CachingJointSpace M R F ↦ 1 - Real.sigmoid (u.ofLp.1 r f)) =
      fun u ↦ 1 - Real.sigmoid (rsuCoordCLM r f u) := by
    ext u; rw [rsuCoordCLM_apply]
  rw [hfun]
  have h1 := (hasFDerivAt_const (1 : ℝ) z).sub hs
  refine h1.congr_fderiv ?_
  ext v
  rw [rsuCoordCLM_apply, (Real.hasDerivAt_sigmoid (z.ofLp.1 r f)).deriv]
  simp [smul_eq_mul]

private lemma hasFDerivAt_one_sub_sigmoid_mbs {M R F : ℕ} (m : Fin M) (f : Fin F)
    (z : CachingJointSpace M R F) :
    HasFDerivAt (fun u : CachingJointSpace M R F ↦ 1 - Real.sigmoid (u.ofLp.2 m f))
      ((-deriv Real.sigmoid (z.ofLp.2 m f)) • mbsCoordCLM m f) z := by
  have hsig : HasDerivAt Real.sigmoid (Real.sigmoid (mbsCoordCLM (R := R) m f z) *
      (1 - Real.sigmoid (mbsCoordCLM (R := R) m f z))) (mbsCoordCLM (R := R) m f z) :=
    Real.hasDerivAt_sigmoid _
  have hs := hsig.comp_hasFDerivAt z (mbsCoordCLM (R := R) m f).hasFDerivAt
  have hfun : (fun u : CachingJointSpace M R F ↦ 1 - Real.sigmoid (u.ofLp.2 m f)) =
      fun u ↦ 1 - Real.sigmoid (mbsCoordCLM m f u) := by
    ext u; rw [mbsCoordCLM_apply]
  rw [hfun]
  have h1 := (hasFDerivAt_const (1 : ℝ) z).sub hs
  refine h1.congr_fderiv ?_
  ext v
  rw [mbsCoordCLM_apply, (Real.hasDerivAt_sigmoid (z.ofLp.2 m f)).deriv]
  simp [smul_eq_mul]

private lemma hasFDerivAt_retrievalDelayPoly_sigmoid {M R F : ℕ} (localMbs : Fin R → Fin M)
    (τMR τMM τCM : ℝ) (fileSize : Fin F → ℝ) (z : CachingJointSpace M R F)
    (r : Fin R) (f : Fin F) :
    HasFDerivAt (fun u : CachingJointSpace M R F ↦
        retrievalDelayPoly localMbs τMR τMM τCM fileSize
          (sigmoidRsuVec u.ofLp.1) (sigmoidMbsVec u.ofLp.2) r f)
      ((∑ r₀ : Fin R, retrievalDelayRsuPartial localMbs τMR τMM τCM fileSize z r r₀ f •
          rsuCoordCLM r₀ f) +
       (∑ m₀ : Fin M, retrievalDelayMbsPartial localMbs τMR τMM τCM fileSize z r m₀ f •
          mbsCoordCLM m₀ f)) z := by
  let α : Fin R → CachingJointSpace M R F → ℝ := fun r' u ↦ 1 - Real.sigmoid (u.ofLp.1 r' f)
  let βv : Fin M → CachingJointSpace M R F → ℝ := fun m' u ↦ 1 - Real.sigmoid (u.ofLp.2 m' f)
  let α' : Fin R → CachingJointSpace M R F →L[ℝ] ℝ :=
    fun r' ↦ (-deriv Real.sigmoid (z.ofLp.1 r' f)) • rsuCoordCLM r' f
  let β' : Fin M → CachingJointSpace M R F →L[ℝ] ℝ :=
    fun m' ↦ (-deriv Real.sigmoid (z.ofLp.2 m' f)) • mbsCoordCLM m' f
  have hα : ∀ r', HasFDerivAt (α r') (α' r') z := fun r' ↦
    hasFDerivAt_one_sub_sigmoid_rsu r' f z
  have hβ : ∀ m', HasFDerivAt (βv m') (β' m') z := fun m' ↦
    hasFDerivAt_one_sub_sigmoid_mbs m' f z
  let S := clusterRsus localMbs (localMbs r)
  have hPm := hasFDerivAt_finset_prod S α α' (fun r' _ ↦ hα r')
  have hP := hasFDerivAt_finset_prod Finset.univ α α' (fun r' _ ↦ hα r')
  have hQ := hasFDerivAt_finset_prod Finset.univ βv β' (fun m' _ ↦ hβ m')
  have hαβ := (hα r).mul (hβ (localMbs r))
  have hPmQ := hPm.mul hQ
  have hPmβ := hPm.mul (hβ (localMbs r))
  have hPQ := hP.mul hQ
  have hterm1 := (((hα r).add hαβ).add hPmQ).const_mul (τMR * fileSize f)
  have hterm2 := hPmβ.const_mul ((τMM - τMR) * fileSize f)
  have hterm3 := hPQ.const_mul ((τCM - τMM - τMR) * fileSize f)
  have htot := (hterm1.add hterm2).add hterm3
  have heq : (fun u : CachingJointSpace M R F ↦
      retrievalDelayPoly localMbs τMR τMM τCM fileSize
        (sigmoidRsuVec u.ofLp.1) (sigmoidMbsVec u.ofLp.2) r f) =
      fun u ↦ τMR * fileSize f * (α r u + α r u * βv (localMbs r) u +
          (∏ r' ∈ S, α r' u) * (∏ m' : Fin M, βv m' u)) +
        (τMM - τMR) * fileSize f * ((∏ r' ∈ S, α r' u) * βv (localMbs r) u) +
        (τCM - τMM - τMR) * fileSize f * ((∏ r' : Fin R, α r' u) * (∏ m' : Fin M, βv m' u)) := by
    ext u
    simp only [retrievalDelayPoly_def, sigmoidRsuVec_apply, sigmoidMbsVec_apply, α, βv, S]
    ring
  rw [heq]
  refine htot.congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, rsuCoordCLM_apply, mbsCoordCLM_apply]
  have hSumR1 : (∑ r₀ : Fin R, (if r = r₀ then τMR * fileSize f * (1 + βv (localMbs r) z) else 0) *
      ((-deriv Real.sigmoid (z.ofLp.1 r₀ f)) * v.ofLp.1 r₀ f)) =
      τMR * fileSize f * (1 + βv (localMbs r) z) *
        ((-deriv Real.sigmoid (z.ofLp.1 r f)) * v.ofLp.1 r f) := by
    rw [Finset.sum_eq_single r]
    · simp
    · intro r₀ _ hne; simp [hne.symm]
    · intro hr; exact (hr (Finset.mem_univ r)).elim
  have hSumR2 : (∑ r₀ : Fin R, (if r₀ ∈ S then
      (τMR * fileSize f * (∏ m' : Fin M, βv m' z) + (τMM - τMR) * fileSize f * βv (localMbs r) z) *
        ∏ r' ∈ S.erase r₀, α r' z else 0) *
      ((-deriv Real.sigmoid (z.ofLp.1 r₀ f)) * v.ofLp.1 r₀ f)) =
      (τMR * fileSize f * (∏ m' : Fin M, βv m' z) + (τMM - τMR) * fileSize f * βv (localMbs r) z) *
        ∑ r₀ ∈ S, (∏ r' ∈ S.erase r₀, α r' z) *
          ((-deriv Real.sigmoid (z.ofLp.1 r₀ f)) * v.ofLp.1 r₀ f) := by
    have hite : ∀ r₀ : Fin R, (if r₀ ∈ S then
        (τMR * fileSize f * (∏ m' : Fin M, βv m' z) +
          (τMM - τMR) * fileSize f * βv (localMbs r) z) * ∏ r' ∈ S.erase r₀, α r' z else 0) *
        ((-deriv Real.sigmoid (z.ofLp.1 r₀ f)) * v.ofLp.1 r₀ f) =
        if r₀ ∈ S then
          (τMR * fileSize f * (∏ m' : Fin M, βv m' z) +
            (τMM - τMR) * fileSize f * βv (localMbs r) z) *
          ((∏ r' ∈ S.erase r₀, α r' z) *
            ((-deriv Real.sigmoid (z.ofLp.1 r₀ f)) * v.ofLp.1 r₀ f))
        else 0 := fun r₀ ↦ by split_ifs <;> ring
    simp_rw [hite, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.mul_sum]
  have hSumM1 : (∑ m₀ : Fin M, (if localMbs r = m₀ then
      τMR * fileSize f * α r z + (τMM - τMR) * fileSize f * (∏ r' ∈ S, α r' z) else 0) *
      ((-deriv Real.sigmoid (z.ofLp.2 m₀ f)) * v.ofLp.2 m₀ f)) =
      (τMR * fileSize f * α r z + (τMM - τMR) * fileSize f * (∏ r' ∈ S, α r' z)) *
        ((-deriv Real.sigmoid (z.ofLp.2 (localMbs r) f)) * v.ofLp.2 (localMbs r) f) := by
    rw [Finset.sum_eq_single (localMbs r)]
    · simp
    · intro m₀ _ hne; simp [hne.symm]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  simp only [retrievalDelayRsuPartial_def, retrievalDelayMbsPartial_def, α, βv, S] at *
  have hR_split :
      (∑ x : Fin R, -(deriv Real.sigmoid (z.ofLp.1 x f)) *
        ((if r = x then τMR * fileSize f * (1 + βv (localMbs r) z) else 0) +
          (if x ∈ S then
            (τMR * fileSize f * (∏ m' : Fin M, βv m' z) +
              (τMM - τMR) * fileSize f * βv (localMbs r) z) *
              ∏ r' ∈ S.erase x, α r' z else 0) +
          (τCM - τMM - τMR) * fileSize f * (∏ m' : Fin M, βv m' z) *
            ∏ r' ∈ Finset.univ.erase x, α r' z) * v.ofLp.1 x f) =
      (∑ x : Fin R, (if r = x then τMR * fileSize f * (1 + βv (localMbs r) z) else 0) *
        ((-deriv Real.sigmoid (z.ofLp.1 x f)) * v.ofLp.1 x f)) +
      (∑ x : Fin R, (if x ∈ S then
        (τMR * fileSize f * (∏ m' : Fin M, βv m' z) +
          (τMM - τMR) * fileSize f * βv (localMbs r) z) *
          ∏ r' ∈ S.erase x, α r' z else 0) *
        ((-deriv Real.sigmoid (z.ofLp.1 x f)) * v.ofLp.1 x f)) +
      (τCM - τMM - τMR) * fileSize f * (∏ m' : Fin M, βv m' z) *
        ∑ x : Fin R, (∏ r' ∈ Finset.univ.erase x, α r' z) *
          ((-deriv Real.sigmoid (z.ofLp.1 x f)) * v.ofLp.1 x f) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  have hM_split :
      (∑ x : Fin M, -(deriv Real.sigmoid (z.ofLp.2 x f)) *
        ((if localMbs r = x then
          τMR * fileSize f * α r z + (τMM - τMR) * fileSize f * (∏ r' ∈ S, α r' z) else 0) +
         (τMR * fileSize f * (∏ r' ∈ S, α r' z) +
          (τCM - τMM - τMR) * fileSize f * (∏ r' : Fin R, α r' z)) *
           ∏ m' ∈ Finset.univ.erase x, βv m' z) * v.ofLp.2 x f) =
      (∑ x : Fin M, (if localMbs r = x then
        τMR * fileSize f * α r z + (τMM - τMR) * fileSize f * (∏ r' ∈ S, α r' z) else 0) *
        ((-deriv Real.sigmoid (z.ofLp.2 x f)) * v.ofLp.2 x f)) +
      (τMR * fileSize f * (∏ r' ∈ S, α r' z) +
        (τCM - τMM - τMR) * fileSize f * (∏ r' : Fin R, α r' z)) *
        ∑ x : Fin M, (∏ m' ∈ Finset.univ.erase x, βv m' z) *
          ((-deriv Real.sigmoid (z.ofLp.2 x f)) * v.ofLp.2 x f) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  dsimp only [α', β']
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, rsuCoordCLM_apply, mbsCoordCLM_apply]
  rw [hR_split, hM_split, hSumR1, hSumR2, hSumM1]
  ring

/-- Exact Riesz gradient `w(z)` of `relaxedCachingCost` on `CachingJointSpace M R F`. -/
theorem hasGradientAt_relaxedCachingCost {M R V F : ℕ} (localMbs : Fin R → Fin M)
    (τMR τMM τCM : ℝ) (fileSize : Fin F → ℝ) (reqProb : Fin V → Fin F → ℝ)
    (resTime : Fin V → Fin R → ℝ) (z : CachingJointSpace M R F) :
    HasGradientAt (relaxedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime)
      (relaxedCachingCostGrad localMbs τMR τMM τCM fileSize reqProb resTime z) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsum : HasFDerivAt
      (fun u : CachingJointSpace M R F ↦ ∑ r : Fin R, ∑ f : Fin F, ∑ v : Fin V,
        reqProb v f * retrievalDelayPoly localMbs τMR τMM τCM fileSize
          (sigmoidRsuVec u.ofLp.1) (sigmoidMbsVec u.ofLp.2) r f * resTime v r)
      (∑ r : Fin R, ∑ f : Fin F, ∑ v : Fin V,
        (reqProb v f * resTime v r) •
          ((∑ r₀ : Fin R, retrievalDelayRsuPartial localMbs τMR τMM τCM fileSize z r r₀ f •
              rsuCoordCLM r₀ f) +
           (∑ m₀ : Fin M, retrievalDelayMbsPartial localMbs τMR τMM τCM fileSize z r m₀ f •
              mbsCoordCLM m₀ f))) z := by
    refine HasFDerivAt.fun_sum fun r _ ↦ HasFDerivAt.fun_sum fun f _ ↦
      HasFDerivAt.fun_sum fun v _ ↦ ?_
    have hd := (hasFDerivAt_retrievalDelayPoly_sigmoid localMbs τMR τMM τCM
        fileSize z r f).const_mul (reqProb v f * resTime v r)
    have hfun : (fun u : CachingJointSpace M R F ↦ reqProb v f *
        retrievalDelayPoly localMbs τMR τMM τCM fileSize
          (sigmoidRsuVec u.ofLp.1) (sigmoidMbsVec u.ofLp.2) r f * resTime v r) =
        fun u ↦ (reqProb v f * resTime v r) * retrievalDelayPoly localMbs τMR τMM τCM fileSize
          (sigmoidRsuVec u.ofLp.1) (sigmoidMbsVec u.ofLp.2) r f := by
      ext u; ring
    rw [hfun]
    exact hd
  have heq : relaxedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime =
      fun u : CachingJointSpace M R F ↦ ∑ r : Fin R, ∑ f : Fin F, ∑ v : Fin V,
        reqProb v f * retrievalDelayPoly localMbs τMR τMM τCM fileSize
          (sigmoidRsuVec u.ofLp.1) (sigmoidMbsVec u.ofLp.2) r f * resTime v r := by
    ext u
    rw [relaxedCachingCost_def, expectedCachingCost_def]
  rw [heq]
  refine hsum.congr_fderiv ?_
  ext v
  change (∑ r : Fin R, ∑ f : Fin F, ∑ v_1 : Fin V, (reqProb v_1 f * resTime v_1 r) •
      ((∑ r₀ : Fin R, retrievalDelayRsuPartial localMbs τMR τMM τCM fileSize z r r₀ f •
          rsuCoordCLM (M := M) r₀ f) +
       (∑ m₀ : Fin M, retrievalDelayMbsPartial localMbs τMR τMM τCM fileSize z r m₀ f •
          mbsCoordCLM (R := R) m₀ f))) v =
    inner ℝ (relaxedCachingCostGrad localMbs τMR τMM τCM fileSize reqProb resTime z) v
  rw [innerSL_joint_eq_sum]
  simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, add_apply,
    smul_eq_mul, rsuCoordCLM_apply, mbsCoordCLM_apply, relaxedCachingCostGrad_fst,
    relaxedCachingCostGrad_snd, relaxedCachingCostGradRsu_apply, relaxedCachingCostGradMbs_apply]
  simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  simp only [Finset.sum_mul, mul_assoc]
  congr 1
  · calc (∑ r : Fin R, ∑ f : Fin F, ∑ v_1 : Fin V, ∑ r₀ : Fin R,
          reqProb v_1 f * (resTime v_1 r *
            (retrievalDelayRsuPartial localMbs τMR τMM τCM fileSize z r r₀ f * v.ofLp.1 r₀ f)))
        = ∑ r : Fin R, ∑ f : Fin F, ∑ r₀ : Fin R, ∑ v_1 : Fin V,
            reqProb v_1 f * (resTime v_1 r *
              (retrievalDelayRsuPartial localMbs τMR τMM τCM fileSize z r r₀ f *
                v.ofLp.1 r₀ f)) := by
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun f _ ↦ Finset.sum_comm
      _ = ∑ r : Fin R, ∑ r₀ : Fin R, ∑ f : Fin F, ∑ v_1 : Fin V,
            reqProb v_1 f * (resTime v_1 r *
              (retrievalDelayRsuPartial localMbs τMR τMM τCM fileSize z r r₀ f *
                v.ofLp.1 r₀ f)) := by
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
      _ = ∑ r₀ : Fin R, ∑ r : Fin R, ∑ f : Fin F, ∑ v_1 : Fin V,
            reqProb v_1 f * (resTime v_1 r *
              (retrievalDelayRsuPartial localMbs τMR τMM τCM fileSize z r r₀ f *
                v.ofLp.1 r₀ f)) :=
          Finset.sum_comm
      _ = ∑ r₀ : Fin R, ∑ f : Fin F, ∑ r : Fin R, ∑ v_1 : Fin V,
            reqProb v_1 f * (resTime v_1 r *
              (retrievalDelayRsuPartial localMbs τMR τMM τCM fileSize z r r₀ f *
                v.ofLp.1 r₀ f)) := by
          refine Finset.sum_congr rfl fun r₀ _ ↦ Finset.sum_comm
  · calc (∑ r : Fin R, ∑ f : Fin F, ∑ v_1 : Fin V, ∑ m₀ : Fin M,
          reqProb v_1 f * (resTime v_1 r *
            (retrievalDelayMbsPartial localMbs τMR τMM τCM fileSize z r m₀ f * v.ofLp.2 m₀ f)))
        = ∑ r : Fin R, ∑ f : Fin F, ∑ m₀ : Fin M, ∑ v_1 : Fin V,
            reqProb v_1 f * (resTime v_1 r *
              (retrievalDelayMbsPartial localMbs τMR τMM τCM fileSize z r m₀ f *
                v.ofLp.2 m₀ f)) := by
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun f _ ↦ Finset.sum_comm
      _ = ∑ r : Fin R, ∑ m₀ : Fin M, ∑ f : Fin F, ∑ v_1 : Fin V,
            reqProb v_1 f * (resTime v_1 r *
              (retrievalDelayMbsPartial localMbs τMR τMM τCM fileSize z r m₀ f *
                v.ofLp.2 m₀ f)) := by
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
      _ = ∑ m₀ : Fin M, ∑ r : Fin R, ∑ f : Fin F, ∑ v_1 : Fin V,
            reqProb v_1 f * (resTime v_1 r *
              (retrievalDelayMbsPartial localMbs τMR τMM τCM fileSize z r m₀ f *
                v.ofLp.2 m₀ f)) :=
          Finset.sum_comm
      _ = ∑ m₀ : Fin M, ∑ f : Fin F, ∑ r : Fin R, ∑ v_1 : Fin V,
            reqProb v_1 f * (resTime v_1 r *
              (retrievalDelayMbsPartial localMbs τMR τMM τCM fileSize z r m₀ f *
                v.ofLp.2 m₀ f)) := by
          refine Finset.sum_congr rfl fun m₀ _ ↦ Finset.sum_comm

/-- Exact Riesz gradient `∇L(x̃, ỹ)` of the extended penalty objective `L` everywhere on
`CachingJointSpace M R F` (Equation (26)). -/
theorem hasGradientAt_penaltyObjective {M R V F : ℕ} (localMbs : Fin R → Fin M)
    (τMR τMM τCM : ℝ) (fileSize : Fin F → ℝ) (capRSU : Fin R → ℝ) (capMBS : Fin M → ℝ)
    (reqProb : Fin V → Fin F → ℝ) (resTime : Fin V → Fin R → ℝ) (β : ℝ)
    (z : CachingJointSpace M R F) :
    HasGradientAt
      (penaltyObjective localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime β)
      (penaltyObjectiveGrad localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime β z) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hW := (hasGradientAt_relaxedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime
    z).hasFDerivAt
  let rsuProj (r : Fin R) : CachingJointSpace M R F →L[ℝ] EuclideanSpace ℝ (Fin F) :=
    (PiLp.proj (2 : ℝ≥0∞) (fun _ : Fin R ↦ EuclideanSpace ℝ (Fin F)) r).comp
      (WithLp.fstL 2 ℝ (CachingRsuSpace R F) (CachingMbsSpace M F))
  let mbsProj (m : Fin M) : CachingJointSpace M R F →L[ℝ] EuclideanSpace ℝ (Fin F) :=
    (PiLp.proj (2 : ℝ≥0∞) (fun _ : Fin M ↦ EuclideanSpace ℝ (Fin F)) m).comp
      (WithLp.sndL 2 ℝ (CachingRsuSpace R F) (CachingMbsSpace M F))
  have hP : ∀ r : Fin R, HasFDerivAt
      (fun u : CachingJointSpace M R F ↦
        reluPosSq (relaxedRsuConstraint fileSize (capRSU r) (u.ofLp.1 r)))
      ((2 * max (relaxedRsuConstraint fileSize (capRSU r) (z.ofLp.1 r)) 0) •
        ((innerSL ℝ (relaxedRsuConstraintGrad fileSize (z.ofLp.1 r))).comp (rsuProj r))) z := by
    intro r
    have h1 := (hasGradientAt_relaxedRsuConstraint fileSize (capRSU r)
      (z.ofLp.1 r)).hasFDerivAt.comp z (rsuProj r).hasFDerivAt
    exact (hasDerivAt_reluPosSq (relaxedRsuConstraint fileSize (capRSU r)
      (z.ofLp.1 r))).comp_hasFDerivAt z h1
  have hQ : ∀ m : Fin M, HasFDerivAt
      (fun u : CachingJointSpace M R F ↦
        reluPosSq (relaxedMbsConstraint fileSize (capMBS m) (u.ofLp.2 m)))
      ((2 * max (relaxedMbsConstraint fileSize (capMBS m) (z.ofLp.2 m)) 0) •
        ((innerSL ℝ (relaxedMbsConstraintGrad fileSize (z.ofLp.2 m))).comp (mbsProj m))) z := by
    intro m
    have h1 := (hasGradientAt_relaxedMbsConstraint fileSize (capMBS m)
      (z.ofLp.2 m)).hasFDerivAt.comp z (mbsProj m).hasFDerivAt
    exact (hasDerivAt_reluPosSq (relaxedMbsConstraint fileSize (capMBS m)
      (z.ofLp.2 m))).comp_hasFDerivAt z h1
  have hsumP_raw : HasFDerivAt
      (fun u : CachingJointSpace M R F ↦
        ∑ r : Fin R, reluPosSq (relaxedRsuConstraint fileSize (capRSU r) (u.ofLp.1 r)))
      (∑ r : Fin R, (2 * max (relaxedRsuConstraint fileSize (capRSU r) (z.ofLp.1 r)) 0) •
        ((innerSL ℝ (relaxedRsuConstraintGrad fileSize (z.ofLp.1 r))).comp (rsuProj r))) z :=
    HasFDerivAt.fun_sum fun r _ ↦ hP r
  have hsumQ_raw : HasFDerivAt
      (fun u : CachingJointSpace M R F ↦
        ∑ m : Fin M, reluPosSq (relaxedMbsConstraint fileSize (capMBS m) (u.ofLp.2 m)))
      (∑ m : Fin M, (2 * max (relaxedMbsConstraint fileSize (capMBS m) (z.ofLp.2 m)) 0) •
        ((innerSL ℝ (relaxedMbsConstraintGrad fileSize (z.ofLp.2 m))).comp (mbsProj m))) z :=
    HasFDerivAt.fun_sum fun m _ ↦ hQ m
  have hsumP := hsumP_raw.const_mul ((1 / 2) * β)
  have hsumQ := hsumQ_raw.const_mul ((1 / 2) * β)
  have htot := (hW.add hsumP).add hsumQ
  have heq : penaltyObjective localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime β =
      fun u ↦ relaxedCachingCost localMbs τMR τMM τCM fileSize reqProb resTime u +
        (1 / 2) * β *
          ∑ r : Fin R, reluPosSq (relaxedRsuConstraint fileSize (capRSU r) (u.ofLp.1 r)) +
        (1 / 2) * β *
          ∑ m : Fin M, reluPosSq (relaxedMbsConstraint fileSize (capMBS m) (u.ofLp.2 m)) :=
    funext (penaltyObjective_def localMbs τMR τMM τCM fileSize capRSU capMBS reqProb resTime β)
  rw [heq]
  refine htot.congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, FunLike.coe_sum, FunLike.coe_smul,
    ContinuousLinearMap.comp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    innerSL_apply_apply]
  change _ = inner ℝ (penaltyObjectiveGrad localMbs τMR τMM τCM fileSize capRSU capMBS reqProb
      resTime β z) v
  rw [WithLp.prod_inner_apply, PiLp.inner_apply, PiLp.inner_apply]
  simp only [penaltyObjectiveGrad_fst, penaltyObjectiveGrad_snd, penaltyObjectiveGradRsu_apply,
    penaltyObjectiveGradMbs_apply, inner_add_left, inner_smul_left]
  change _ = (∑ r : Fin R, (inner ℝ (relaxedCachingCostGradRsu localMbs τMR τMM τCM fileSize
      reqProb resTime z r) (v.ofLp.1 r) +
      (β * max (relaxedRsuConstraint fileSize (capRSU r) (z.ofLp.1 r)) 0) *
        inner ℝ (relaxedRsuConstraintGrad fileSize (z.ofLp.1 r)) (v.ofLp.1 r))) +
    (∑ m : Fin M, (inner ℝ (relaxedCachingCostGradMbs localMbs τMR τMM τCM fileSize reqProb
      resTime z m) (v.ofLp.2 m) +
      (β * max (relaxedMbsConstraint fileSize (capMBS m) (z.ofLp.2 m)) 0) *
        inner ℝ (relaxedMbsConstraintGrad fileSize (z.ofLp.2 m)) (v.ofLp.2 m)))
  have hinnerW : inner ℝ (relaxedCachingCostGrad localMbs τMR τMM τCM fileSize reqProb resTime z)
      v = (∑ r : Fin R, inner ℝ (relaxedCachingCostGradRsu localMbs τMR τMM τCM fileSize reqProb
        resTime z r) (v.ofLp.1 r)) +
      (∑ m : Fin M, inner ℝ (relaxedCachingCostGradMbs localMbs τMR τMM τCM fileSize reqProb
        resTime z m) (v.ofLp.2 m)) := by
    rw [WithLp.prod_inner_apply, PiLp.inner_apply, PiLp.inner_apply]
    rfl
  change inner ℝ (relaxedCachingCostGrad localMbs τMR τMM τCM fileSize reqProb resTime z) v +
      1 / 2 * β * ∑ c : Fin R, 2 * max (relaxedRsuConstraint fileSize (capRSU c) (z.ofLp.1 c)) 0 *
        inner ℝ (relaxedRsuConstraintGrad fileSize (z.ofLp.1 c)) (rsuProj c v) +
      1 / 2 * β * ∑ c : Fin M, 2 * max (relaxedMbsConstraint fileSize (capMBS c) (z.ofLp.2 c)) 0 *
        inner ℝ (relaxedMbsConstraintGrad fileSize (z.ofLp.2 c)) (mbsProj c v) = _
  rw [hinnerW]
  simp only [rsuProj, mbsProj, ContinuousLinearMap.comp_apply, PiLp.proj_apply, WithLp.fstL_apply,
    WithLp.sndL_apply, Finset.sum_add_distrib, Finset.mul_sum]
  change (∑ x : Fin R, inner ℝ (relaxedCachingCostGradRsu localMbs τMR τMM τCM fileSize reqProb
      resTime z x) (v.ofLp.1 x)) +
    (∑ x : Fin M, inner ℝ (relaxedCachingCostGradMbs localMbs τMR τMM τCM fileSize reqProb
      resTime z x) (v.ofLp.2 x)) +
    (∑ x : Fin R, (1 / 2) * β * (2 * max (relaxedRsuConstraint fileSize (capRSU x)
      (z.ofLp.1 x)) 0 * inner ℝ (relaxedRsuConstraintGrad fileSize (z.ofLp.1 x)) (v.ofLp.1 x))) +
    (∑ x : Fin M, (1 / 2) * β * (2 * max (relaxedMbsConstraint fileSize (capMBS x)
      (z.ofLp.2 x)) 0 * inner ℝ (relaxedMbsConstraintGrad fileSize (z.ofLp.2 x)) (v.ofLp.2 x))) = _
  have h1 : (∑ x : Fin R, (1 / 2) * β * (2 * max (relaxedRsuConstraint fileSize (capRSU x)
      (z.ofLp.1 x)) 0 * inner ℝ (relaxedRsuConstraintGrad fileSize (z.ofLp.1 x)) (v.ofLp.1 x))) =
      ∑ x : Fin R, β * max (relaxedRsuConstraint fileSize (capRSU x) (z.ofLp.1 x)) 0 *
        inner ℝ (relaxedRsuConstraintGrad fileSize (z.ofLp.1 x)) (v.ofLp.1 x) := by
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  have h2 : (∑ x : Fin M, (1 / 2) * β * (2 * max (relaxedMbsConstraint fileSize (capMBS x)
      (z.ofLp.2 x)) 0 * inner ℝ (relaxedMbsConstraintGrad fileSize (z.ofLp.2 x)) (v.ofLp.2 x))) =
      ∑ x : Fin M, β * max (relaxedMbsConstraint fileSize (capMBS x) (z.ofLp.2 x)) 0 *
        inner ℝ (relaxedMbsConstraintGrad fileSize (z.ofLp.2 x)) (v.ofLp.2 x) := by
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  rw [h1, h2]
  ring

end

end

end Papers.arxiv_2305_07584
