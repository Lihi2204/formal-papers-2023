module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yujie Wang, Xiangru Xu, "Immersion and
   Invariance-based Disturbance Observer and Its Application to Safe Control", arXiv:2309.06718
   (v2), https://arxiv.org/abs/2309.06718. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_06718.Observer

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# IIDOB Disturbance Filter and Exponential Control Barrier Function Hierarchy

Section IV modified disturbance-estimation filter, global integrating-factor trajectory existence,
filtering-error norm envelope bound (Lemma 1), recursive exponential control barrier function (ECBF)
hierarchy $h_0, \dots, h_{\iota-1}$, augmented top-level barrier $h_\iota$, and calculus
infrastructure for `arXiv:2309.06718v2`, proved under standard Lean axioms.

## Main declarations

* **Disturbance-estimation filter, global existence, and Lemma 1**:
  `iidobFilterGain`, `iidobFilterGain_def`, `iidobFilterRHS`, `iidobFilterRHS_def`,
  `filteringError`, `filteringError_def`, `filteringError_apply`,
  `IsIIDOBFilterTrajectory`, `isIIDOBFilterTrajectory_def`, `isIIDOBFilterTrajectory_iff`,
  `exists_isIIDOBFilterTrajectory`, `filterLyapunov`, `filterLyapunov_def`,
  `iidobZeta`, `iidobZeta_def`, `iidobZeta_pos`,
  `iidobVarpiF`, `iidobVarpiF_def`, `iidobVarpiF_nonneg`, `iidobVarpiF_sq_argument_nonneg`,
  `hasDerivWithinAt_filteringError`, `hasDerivWithinAt_filterLyapunov`,
  `filterLyapunovDeriv_le`, `norm_filteringError_le_varpiF`, `norm_filteredDisturbance_le`.
* **Recursive ECBF hierarchy and augmented barrier $h_\iota$**:
  `ecbfHierarchy`, `ecbfHierarchy_def`, `ecbfHierarchy_zero`, `ecbfHierarchy_succ`,
  `contDiff_ecbfHierarchy`, `ecbfHierarchy_inner_gradient_g_eq_zero`,
  `ecbfHierarchy_inner_gradient_p_eq_zero`, `hasDerivWithinAt_ecbfHierarchy_comp`,
  `iidobAugmentedBarrier`, `iidobAugmentedBarrier_def`,
  `iidobHGradX`, `iidobHGradX_def`, `iidobHGradU`, `iidobHGradU_def`,
  `iidobHDerivR`, `iidobHDerivR_def`, `iidobHGradDHatF`, `iidobHGradDHatF_def`,
  `iidobHGradU_eq`, `contDiff_iidobAugmentedBarrier`,
  `hasDerivWithinAt_iidobAugmentedBarrier_comp`.

## Source correspondence

From `main.tex` (`arXiv:2309.06718v2`), Section IV
(`\label{sec:dobcbf}`, lines 468–529):
* Modified low-pass filter `\label{commandfilter1}` (eq. (20)), filtering error
  `\label{filteringerror}` (eq. (21)), and global integrating-factor trajectory existence:
  `iidobFilterGain`, `iidobFilterRHS`, `filteringError`, `IsIIDOBFilterTrajectory`,
  `exists_isIIDOBFilterTrajectory`.
* Filter error dynamics `\label{ezt}` (eq. (22)), Lyapunov candidate `\label{eqnvf}` (eq. (23)),
  dissipation `\label{dotvz0}` (eq. (24)), and Lemma 1 `\label{lemma:filteriidob}` /
  `\label{efboundlemma1}` (eq. (25)): `filterLyapunov`, `iidobZeta`, `iidobVarpiF`,
  `hasDerivWithinAt_filteringError`, `filterLyapunovDeriv_le`,
  `norm_filteringError_le_varpiF`, `norm_filteredDisturbance_le`.
* Recursive exponential CBF hierarchy `\label{ecbf:total}`,
  `\label{definitionbarh:h1}` (eqs. (22a)–(22c)): `ecbfHierarchy`, `contDiff_ecbfHierarchy`,
  `hasDerivWithinAt_ecbfHierarchy_comp`, `iidobAugmentedBarrier`, `iidobHGradU_eq`,
  `contDiff_iidobAugmentedBarrier`, `hasDerivWithinAt_iidobAugmentedBarrier_comp`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped Matrix Matrix.Norms.Frobenius ContDiff RealInnerProductSpace Topology

namespace Papers.arxiv_2309_06718

/-! ### Internal Calculus and Smoothness Helpers -/

section PrivateHelpers

private def scProjCLM {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  EuclideanSpace.proj i

private def scMatrixEntryCLM {n m : ℕ} (i : Fin n) (j : Fin m) :
    Matrix (Fin n) (Fin m) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun A ↦ by
      change ‖A i j‖ ≤ 1 * ‖A‖
      rw [one_mul]
      exact Matrix.norm_apply_le_frobenius_norm A i j)

private lemma sc_euclideanSpace_eq_sum_single {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    v = ∑ j : Fin n, v.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
  ext i; simp [Pi.single_apply]

private lemma sc_contDiff_lieDeriv {n : ℕ} {m k : ℕ}
    {V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : ContDiff ℝ (m : ℕ∞ω) V) (hφ : ContDiff ℝ (k : ℕ∞ω) φ) (hmk : m + 1 ≤ k) :
    ContDiff ℝ (m : ℕ∞ω) (Dynamics.lieDeriv V φ) := by
  rw [← contDiffOn_univ] at hV hφ ⊢
  have hle : ((m : ℕ∞ω) + 1) ≤ (k : ℕ∞ω) := by exact_mod_cast hmk
  exact Dynamics.contDiffOn_lieDeriv isOpen_univ hV hφ hle

private lemma sc_hasDerivWithinAt_comp₄ {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ×
      EuclideanSpace ℝ (Fin n) → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {x' : EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} {u' : EuclideanSpace ℝ (Fin m)}
    {r : ℝ → ℝ} {r' : ℝ}
    {dHatF : ℝ → EuclideanSpace ℝ (Fin n)} {dHatF' : EuclideanSpace ℝ (Fin n)}
    {s : Set ℝ} {t : ℝ}
    (hF : DifferentiableAt ℝ F (x t, u t, r t, dHatF t))
    (hx : HasDerivWithinAt x x' s t) (hu : HasDerivWithinAt u u' s t)
    (hr : HasDerivWithinAt r r' s t) (hd : HasDerivWithinAt dHatF dHatF' s t) :
    HasDerivWithinAt (fun τ ↦ F (x τ, u τ, r τ, dHatF τ))
      (⟪gradient (fun y ↦ F (y, u t, r t, dHatF t)) (x t), x'⟫ +
        ⟪gradient (fun w ↦ F (x t, w, r t, dHatF t)) (u t), u'⟫ +
        deriv (fun ρ ↦ F (x t, u t, ρ, dHatF t)) (r t) * r' +
        ⟪gradient (fun d ↦ F (x t, u t, r t, d)) (dHatF t), dHatF'⟫) s t := by
  have htuple : HasDerivWithinAt (fun τ ↦ (x τ, u τ, r τ, dHatF τ)) (x', u', r', dHatF') s t :=
    hx.prodMk (hu.prodMk (hr.prodMk hd))
  have hcomp := hF.hasFDerivAt.comp_hasDerivWithinAt t htuple
  have h1 : fderiv ℝ (fun y ↦ F (y, u t, r t, dHatF t)) (x t) x' =
      fderiv ℝ F (x t, u t, r t, dHatF t) (x', 0, 0, 0) :=
    congrArg (· x') (hF.hasFDerivAt.comp (x t)
      ((hasFDerivAt_id (𝕜 := ℝ) (x t)).prodMk
        (hasFDerivAt_const (𝕜 := ℝ) (u t, r t, dHatF t) (x t)))).fderiv
  have h2 : fderiv ℝ (fun w ↦ F (x t, w, r t, dHatF t)) (u t) u' =
      fderiv ℝ F (x t, u t, r t, dHatF t) (0, u', 0, 0) :=
    congrArg (· u') (hF.hasFDerivAt.comp (u t)
      ((hasFDerivAt_const (𝕜 := ℝ) (x t) (u t)).prodMk
        ((hasFDerivAt_id (𝕜 := ℝ) (u t)).prodMk
          (hasFDerivAt_const (𝕜 := ℝ) (r t, dHatF t) (u t))))).fderiv
  have h3 : deriv (fun ρ ↦ F (x t, u t, ρ, dHatF t)) (r t) * r' =
      fderiv ℝ F (x t, u t, r t, dHatF t) (0, 0, r', 0) := by
    have hhd : HasDerivAt (fun ρ ↦ F (x t, u t, ρ, dHatF t))
        (fderiv ℝ F (x t, u t, r t, dHatF t) (0, 0, 1, 0)) (r t) :=
      hF.hasFDerivAt.comp_hasDerivAt (r t)
        ((hasDerivAt_const (r t) (x t)).prodMk
          ((hasDerivAt_const (r t) (u t)).prodMk
            ((hasDerivAt_id (r t)).prodMk (hasDerivAt_const (r t) (dHatF t)))))
    rw [hhd.deriv, mul_comm, ← smul_eq_mul, ← map_smul]
    congr 1; ext <;> simp
  have h4 : fderiv ℝ (fun d ↦ F (x t, u t, r t, d)) (dHatF t) dHatF' =
      fderiv ℝ F (x t, u t, r t, dHatF t) (0, 0, 0, dHatF') :=
    congrArg (· dHatF') (hF.hasFDerivAt.comp (dHatF t)
      ((hasFDerivAt_const (𝕜 := ℝ) (x t) (dHatF t)).prodMk
        ((hasFDerivAt_const (𝕜 := ℝ) (u t) (dHatF t)).prodMk
          ((hasFDerivAt_const (𝕜 := ℝ) (r t) (dHatF t)).prodMk
            (hasFDerivAt_id (𝕜 := ℝ) (dHatF t)))))).fderiv
  refine hcomp.congr_deriv ?_
  rw [inner_gradient_left, inner_gradient_left, inner_gradient_left, h1, h2, h3, h4,
    ← map_add, ← map_add, ← map_add]
  congr 1; ext <;> simp

end PrivateHelpers

/-! ### 1. Disturbance Estimation Filter, Global Existence, and Lemma 1 -/

section DisturbanceFilter

/-- Scalar gain $T_1 + T_2 r^2 \left\|\frac{\partial \beta}{\partial x}(x, \hat{x}, u)\right\|_F^2$
of the disturbance-estimation low-pass filter. -/
def iidobFilterGain {n m : ℕ} (T₁ T₂ : ℝ)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x xHat : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) (r : ℝ) : ℝ :=
  T₁ + T₂ * r ^ 2 * ‖iidobBetaJacX ψ x xHat u‖ ^ 2

/-- Definitional unfolding of `iidobFilterGain`. -/
theorem iidobFilterGain_def {n m : ℕ} (T₁ T₂ : ℝ)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x xHat : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) (r : ℝ) :
    iidobFilterGain T₁ T₂ ψ x xHat u r =
      T₁ + T₂ * r ^ 2 * ‖iidobBetaJacX ψ x xHat u‖ ^ 2 := rfl

/-- Right-hand side of the modified disturbance-estimation filter
$\dot{\hat{d}}_f = -\left(T_1 + T_2 r^2 \left\|\frac{\partial \beta}{\partial x}\right\|_F^2\right)
(\hat{d}_f - \hat{d})$. -/
def iidobFilterRHS {n m : ℕ} (T₁ T₂ : ℝ)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x xHat : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (ξ : EuclideanSpace ℝ (Fin n)) (r : ℝ) (dHatF : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  -iidobFilterGain T₁ T₂ ψ x xHat u r • (dHatF - iidobEstDisturbance ψ ξ x xHat u)

/-- Definitional unfolding of `iidobFilterRHS`. -/
theorem iidobFilterRHS_def {n m : ℕ} (T₁ T₂ : ℝ)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x xHat : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (ξ : EuclideanSpace ℝ (Fin n)) (r : ℝ) (dHatF : EuclideanSpace ℝ (Fin n)) :
    iidobFilterRHS T₁ T₂ ψ x xHat u ξ r dHatF =
      -iidobFilterGain T₁ T₂ ψ x xHat u r • (dHatF - iidobEstDisturbance ψ ξ x xHat u) := rfl

/-- Filter tracking error $e_f = \hat{d}_f - \hat{d}$. -/
def filteringError {n : ℕ} (dHatF dHat : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  dHatF - dHat

/-- Definitional unfolding of `filteringError`. -/
theorem filteringError_def {n : ℕ} (dHatF dHat : EuclideanSpace ℝ (Fin n)) :
    filteringError dHatF dHat = dHatF - dHat := rfl

@[simp, grind =]
theorem filteringError_apply {n : ℕ} (dHatF dHat : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (filteringError dHatF dHat).ofLp i = dHatF.ofLp i - dHat.ofLp i := rfl

/-- Trajectory predicate for the filtered disturbance signal $\hat{d}_f$ on `[0, ∞)`:
$\hat{d}_f(0) = \hat{d}(0)$ and $\dot{\hat{d}}_f(t) = \mathrm{iidobFilterRHS}$ on `Set.Ici 0`. -/
def IsIIDOBFilterTrajectory {n m : ℕ} (T₁ T₂ : ℝ)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x xHat : ℝ → EuclideanSpace ℝ (Fin n)) (u : ℝ → EuclideanSpace ℝ (Fin m))
    (ξ : ℝ → EuclideanSpace ℝ (Fin n)) (r : ℝ → ℝ)
    (dHatF : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  dHatF 0 = iidobEstDisturbance ψ (ξ 0) (x 0) (xHat 0) (u 0) ∧
    ∀ t ∈ Set.Ici 0,
      HasDerivWithinAt dHatF
        (iidobFilterRHS T₁ T₂ ψ (x t) (xHat t) (u t) (ξ t) (r t) (dHatF t))
        (Set.Ici 0) t

/-- Definitional unfolding of `IsIIDOBFilterTrajectory`. -/
theorem isIIDOBFilterTrajectory_def {n m : ℕ} (T₁ T₂ : ℝ)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x xHat : ℝ → EuclideanSpace ℝ (Fin n)) (u : ℝ → EuclideanSpace ℝ (Fin m))
    (ξ : ℝ → EuclideanSpace ℝ (Fin n)) (r : ℝ → ℝ)
    (dHatF : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsIIDOBFilterTrajectory T₁ T₂ ψ x xHat u ξ r dHatF =
      (dHatF 0 = iidobEstDisturbance ψ (ξ 0) (x 0) (xHat 0) (u 0) ∧
        ∀ t ∈ Set.Ici 0,
          HasDerivWithinAt dHatF
            (iidobFilterRHS T₁ T₂ ψ (x t) (xHat t) (u t) (ξ t) (r t) (dHatF t))
            (Set.Ici 0) t) := rfl

@[simp, grind =]
theorem isIIDOBFilterTrajectory_iff {n m : ℕ} (T₁ T₂ : ℝ)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x xHat : ℝ → EuclideanSpace ℝ (Fin n)) (u : ℝ → EuclideanSpace ℝ (Fin m))
    (ξ : ℝ → EuclideanSpace ℝ (Fin n)) (r : ℝ → ℝ)
    (dHatF : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsIIDOBFilterTrajectory T₁ T₂ ψ x xHat u ξ r dHatF ↔
      dHatF 0 = iidobEstDisturbance ψ (ξ 0) (x 0) (xHat 0) (u 0) ∧
        ∀ t ∈ Set.Ici 0,
          HasDerivWithinAt dHatF
            (iidobFilterRHS T₁ T₂ ψ (x t) (xHat t) (u t) (ξ t) (r t) (dHatF t))
            (Set.Ici 0) t := Iff.rfl

/-- Global existence of a filter trajectory solving the non-autonomous linear ODE
$\dot{\hat{d}}_f = -\alpha(t) (\hat{d}_f - \hat{d}(t))$ on `[0, ∞)` via the integrating factor
$\hat{d}_f(t) = e^{-A(t)} (\hat{d}(0) + \int_0^t e^{A(s)} \alpha(s) \hat{d}(s)\,ds)$ where
$A(t) = \int_0^t \alpha(\tau)\,d\tau$. -/
theorem exists_isIIDOBFilterTrajectory {n m : ℕ} (T₁ T₂ : ℝ)
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hψ : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ ψ q.1 q.2))
    {x xHat : ℝ → EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    {ξ : ℝ → EuclideanSpace ℝ (Fin n)} {r : ℝ → ℝ}
    (hx : ContinuousOn x (Set.Ici 0)) (hxHat : ContinuousOn xHat (Set.Ici 0))
    (hu : ContinuousOn u (Set.Ici 0)) (hξ : ContinuousOn ξ (Set.Ici 0))
    (hr : ContinuousOn r (Set.Ici 0)) :
    ∃ dHatF : ℝ → EuclideanSpace ℝ (Fin n),
      IsIIDOBFilterTrajectory T₁ T₂ ψ x xHat u ξ r dHatF := by
  let dHat : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦
    iidobEstDisturbance ψ (ξ s) (x s) (xHat s) (u s)
  let α : ℝ → ℝ := fun s ↦ iidobFilterGain T₁ T₂ ψ (x s) (xHat s) (u s) (r s)
  let A : ℝ → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..t, α τ
  let F : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦
    ∫ s in (0 : ℝ)..t, (Real.exp (A s) * α s) • dHat s
  let dHatF : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦
    Real.exp (-A t) • (dHat 0 + F t)
  have hβ_cont : ContinuousOn (fun s ↦ iidobBeta ψ (x s) (xHat s) (u s)) (Set.Ici 0) :=
    (contDiff_iidobBeta hψ).continuous.comp_continuousOn (hx.prodMk (hxHat.prodMk hu))
  have hdHat_cont : ContinuousOn dHat (Set.Ici 0) := by
    have heq : dHat = fun s ↦ ξ s + iidobBeta ψ (x s) (xHat s) (u s) :=
      funext fun s ↦ iidobEstDisturbance_def ψ (ξ s) (x s) (xHat s) (u s)
    rw [heq]; exact hξ.add hβ_cont
  have hJ_cont : ContinuousOn (fun s ↦ iidobBetaJacX ψ (x s) (xHat s) (u s)) (Set.Ici 0) :=
    (continuous_iidobBetaJacX hψ).comp_continuousOn (hx.prodMk (hxHat.prodMk hu))
  have hα_cont : ContinuousOn α (Set.Ici 0) := by
    have heq : α = fun s ↦ T₁ + T₂ * r s ^ 2 * ‖iidobBetaJacX ψ (x s) (xHat s) (u s)‖ ^ 2 :=
      funext fun s ↦ iidobFilterGain_def T₁ T₂ ψ (x s) (xHat s) (u s) (r s)
    rw [heq]
    exact continuousOn_const.add
      ((continuousOn_const.mul (hr.pow 2)).mul (hJ_cont.norm.pow 2))
  let αExt : ℝ → ℝ := fun s ↦ α (max s 0)
  have hαExt_cont : Continuous αExt :=
    hα_cont.comp_continuous (continuous_id.max continuous_const) fun s ↦ le_max_right s 0
  have hA_eq : ∀ s ∈ Set.Ici (0 : ℝ), A s = ∫ τ in (0 : ℝ)..s, αExt τ := fun s hs ↦
    intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [Set.uIcc_of_le hs] at hτ
      simp [αExt, max_eq_left hτ.1]
  have hA_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt A (α t) (Set.Ici 0) t := fun t ht ↦ by
    have hd : HasDerivWithinAt (fun s ↦ ∫ τ in (0 : ℝ)..s, αExt τ) (αExt t) (Set.Ici 0) t :=
      (hαExt_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.hasDerivWithinAt
    have hcongr := hd.congr (fun s hs ↦ hA_eq s hs) (hA_eq t ht)
    simpa only [αExt, max_eq_left ht] using hcongr
  have hA_cont : ContinuousOn A (Set.Ici 0) := fun t ht ↦ (hA_deriv t ht).continuousWithinAt
  have hG_cont : ContinuousOn (fun s ↦ (Real.exp (A s) * α s) • dHat s) (Set.Ici 0) :=
    ((Real.continuous_exp.comp_continuousOn hA_cont).mul hα_cont).smul hdHat_cont
  let GExt : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦
    (Real.exp (A (max s 0)) * α (max s 0)) • dHat (max s 0)
  have hGExt_cont : Continuous GExt :=
    hG_cont.comp_continuous (continuous_id.max continuous_const) fun s ↦ le_max_right s 0
  have hF_eq : ∀ s ∈ Set.Ici (0 : ℝ), F s = ∫ τ in (0 : ℝ)..s, GExt τ := fun s hs ↦
    intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [Set.uIcc_of_le hs] at hτ
      simp [GExt, max_eq_left hτ.1]
  have hF_deriv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt F ((Real.exp (A t) * α t) • dHat t) (Set.Ici 0) t := fun t ht ↦ by
    have hd : HasDerivWithinAt (fun s ↦ ∫ τ in (0 : ℝ)..s, GExt τ) (GExt t) (Set.Ici 0) t :=
      (hGExt_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.hasDerivWithinAt
    have hcongr := hd.congr (fun s hs ↦ hF_eq s hs) (hF_eq t ht)
    simpa only [GExt, max_eq_left ht] using hcongr
  refine ⟨dHatF, ?_, fun t ht ↦ ?_⟩
  · have hA0 : A 0 = 0 := by simp [A]
    have hF0 : F 0 = 0 := by simp [F]
    simp [dHatF, hA0, hF0, dHat]
  · have hexp_deriv : HasDerivWithinAt (fun s ↦ Real.exp (-A s))
        (-α t * Real.exp (-A t)) (Set.Ici 0) t := by
      have hneg := (hA_deriv t ht).neg
      have hcomp := (Real.hasDerivAt_exp (-A t)).comp_hasDerivWithinAt t hneg
      exact hcomp.congr_deriv (mul_comm (Real.exp (-A t)) (-α t))
    have hsum_deriv : HasDerivWithinAt (fun s ↦ dHat 0 + F s)
        ((Real.exp (A t) * α t) • dHat t) (Set.Ici 0) t :=
      (hF_deriv t ht).const_add (dHat 0)
    have hprod := hexp_deriv.smul hsum_deriv
    refine hprod.congr_deriv ?_
    rw [iidobFilterRHS_def]
    dsimp only [dHatF, α]
    have hexp_cancel : Real.exp (-A t) * (Real.exp (A t) * α t) = α t := by
      calc Real.exp (-A t) * (Real.exp (A t) * α t)
          = (Real.exp (-A t) * Real.exp (A t)) * α t := by ring
        _ = Real.exp (-A t + A t) * α t := by rw [← Real.exp_add]
        _ = α t := by simp
    change Real.exp (-A t) • ((Real.exp (A t) * α t) • dHat t) +
        (-α t * Real.exp (-A t)) • (dHat 0 + F t) =
      -α t • (Real.exp (-A t) • (dHat 0 + F t) - dHat t)
    ext j
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    have hpow := congrArg (· * (dHat t).ofLp j) hexp_cancel
    ring_nf at hpow ⊢
    linarith

/-- Filter-augmented Lyapunov function $V_f(e_f, z) = \frac{1}{2} \|e_f\|^2 +
\frac{1}{2} \|z\|^2$. -/
def filterLyapunov {n : ℕ} (ef z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ‖ef‖ ^ 2 + (1 / 2 : ℝ) * ‖z‖ ^ 2

/-- Definitional unfolding of `filterLyapunov`. -/
theorem filterLyapunov_def {n : ℕ} (ef z : EuclideanSpace ℝ (Fin n)) :
    filterLyapunov ef z = (1 / 2 : ℝ) * ‖ef‖ ^ 2 + (1 / 2 : ℝ) * ‖z‖ ^ 2 := rfl

/-- Filter Lyapunov decay rate $\zeta = \min\left\{2 T_1, 2 \kappa - \frac{1}{2 T_2}\right\}$. -/
def iidobZeta (T₁ T₂ κ : ℝ) : ℝ :=
  min (2 * T₁) (2 * κ - 1 / (2 * T₂))

/-- Definitional unfolding of `iidobZeta`. -/
theorem iidobZeta_def (T₁ T₂ κ : ℝ) :
    iidobZeta T₁ T₂ κ = min (2 * T₁) (2 * κ - 1 / (2 * T₂)) := rfl

/-- Strict positivity of `iidobZeta T₁ T₂ κ` when `0 < T₁`, `0 < κ`, and `1 / (4 * κ) < T₂`. -/
theorem iidobZeta_pos {T₁ T₂ κ : ℝ} (hT₁ : 0 < T₁) (hκ : 0 < κ)
    (hT₂ : 1 / (4 * κ) < T₂) : 0 < iidobZeta T₁ T₂ κ := by
  rw [iidobZeta_def, lt_min_iff]
  have hT₂_pos : 0 < T₂ := lt_trans (by positivity) hT₂
  have h1 : 1 < 4 * κ * T₂ := by
    have hmul := mul_lt_mul_of_pos_right hT₂ (by positivity : (0 : ℝ) < 4 * κ)
    rwa [div_mul_cancel₀ _ (by positivity), mul_comm T₂ (4 * κ)] at hmul
  have hdiff : 0 < 2 * κ - 1 / (2 * T₂) := by
    rw [sub_pos, div_lt_iff₀ (by positivity)]
    linarith
  exact ⟨by positivity, hdiff⟩

/-- Time-varying filtering-error norm envelope
$\varrho_f(t) = \sqrt{\left(\|z_0\|^2 - \frac{2 \omega}{\zeta}\right) e^{-\zeta t} +
\frac{2 \omega}{\zeta}}$. -/
def iidobVarpiF {n : ℕ} (ζ obsOmega : ℝ) (z₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  Real.sqrt ((‖z₀‖ ^ 2 - 2 * obsOmega / ζ) * Real.exp (-ζ * t) + 2 * obsOmega / ζ)

/-- Definitional unfolding of `iidobVarpiF`. -/
theorem iidobVarpiF_def {n : ℕ} (ζ obsOmega : ℝ) (z₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    iidobVarpiF ζ obsOmega z₀ t =
      Real.sqrt ((‖z₀‖ ^ 2 - 2 * obsOmega / ζ) * Real.exp (-ζ * t) + 2 * obsOmega / ζ) := rfl

/-- Nonnegativity of `iidobVarpiF` (unconditional via `Real.sqrt_nonneg`). -/
theorem iidobVarpiF_nonneg {n : ℕ} (ζ obsOmega : ℝ) (z₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    0 ≤ iidobVarpiF ζ obsOmega z₀ t :=
  Real.sqrt_nonneg _

/-- Exact positivity/nonnegativity of the expression under the square root in `iidobVarpiF` for
all `t ≥ 0` when `0 < ζ` and `0 ≤ obsOmega`. -/
theorem iidobVarpiF_sq_argument_nonneg {n : ℕ} {ζ obsOmega : ℝ} (hζ : 0 < ζ) (hω : 0 ≤ obsOmega)
    (z₀ : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t) :
    (‖z₀‖ ^ 2 - 2 * obsOmega / ζ) * Real.exp (-ζ * t) + 2 * obsOmega / ζ =
      ‖z₀‖ ^ 2 * Real.exp (-ζ * t) + (2 * obsOmega / ζ) * (1 - Real.exp (-ζ * t)) ∧
    0 ≤ (‖z₀‖ ^ 2 - 2 * obsOmega / ζ) * Real.exp (-ζ * t) + 2 * obsOmega / ζ := by
  have hex : (‖z₀‖ ^ 2 - 2 * obsOmega / ζ) * Real.exp (-ζ * t) + 2 * obsOmega / ζ =
      ‖z₀‖ ^ 2 * Real.exp (-ζ * t) + (2 * obsOmega / ζ) * (1 - Real.exp (-ζ * t)) := by ring
  have hexp_le : Real.exp (-ζ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hnn : 0 ≤ ‖z₀‖ ^ 2 * Real.exp (-ζ * t) + (2 * obsOmega / ζ) * (1 - Real.exp (-ζ * t)) :=
    add_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))
      (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hω) hζ.le) (sub_nonneg.mpr hexp_le))
  exact ⟨hex, hex ▸ hnn⟩

/-- Exact right-hand derivative of the filtering error $e_f = \hat{d}_f - \hat{d}$ along `[0, ∞)`:
$\dot{e}_f = -T_1 e_f - T_2 r^2 \left\|\frac{\partial \beta}{\partial x}\right\|_F^2 e_f +
r \frac{\partial \beta}{\partial x} z$. -/
theorem hasDerivWithinAt_filteringError {n m l : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin l)}
    {δ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {c η k₁ k₂ θ γ T₁ T₂ : ℝ} (hc : 0 ≤ c)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hp : ContDiff ℝ 2 p)
    {x xHat : ℝ → EuclideanSpace ℝ (Fin n)} {u v : ℝ → EuclideanSpace ℝ (Fin m)}
    {ξ : ℝ → EuclideanSpace ℝ (Fin n)} {r : ℝ → ℝ}
    {dHatF : ℝ → EuclideanSpace ℝ (Fin n)}
    (htraj : IsIIDOBTrajectory f g p w δ c η k₁ k₂ θ γ x xHat u v ξ r)
    (hfilt : IsIIDOBFilterTrajectory T₁ T₂ (iidobPsi f g p η γ) x xHat u ξ r dHatF)
    {t : ℝ} (ht : 0 ≤ t) :
    let ψ := iidobPsi f g p η γ
    let ef : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦
      filteringError (dHatF s) (iidobEstDisturbance ψ (ξ s) (x s) (xHat s) (u s))
    let zt := scaledEstError (ξ t) (iidobBeta ψ (x t) (xHat t) (u t))
      (totalDisturbance p w (x t) t) (r t)
    HasDerivWithinAt ef
      (-T₁ • ef t - (T₂ * r t ^ 2 * ‖iidobBetaJacX ψ (x t) (xHat t) (u t)‖ ^ 2) • ef t +
        r t • matMulVec (iidobBetaJacX ψ (x t) (xHat t) (u t)) zt)
      (Set.Ici 0) t := by
  intro ψ ef zt
  have hdHat := (hasDerivWithinAt_iidobEstDisturbance hc hf hg hp htraj ht).2
  have hdF := hfilt.2 t ht
  refine (hdF.sub hdHat).congr_deriv ?_
  rw [iidobFilterRHS_def, iidobFilterGain_def]
  dsimp only [ef, zt, ψ]
  rw [filteringError_def]
  ext j
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Right-hand derivative of the filter-augmented Lyapunov function $V_f(e_f(s), z(s))$ along
`Set.Ici 0`. -/
theorem hasDerivWithinAt_filterLyapunov {n m l : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin l)}
    {δ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {c η k₁ k₂ θ γ T₁ T₂ ω₀ ω₁ : ℝ} (hc : 0 ≤ c)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hp : ContDiff ℝ 2 p)
    (hw : SatisfiesDisturbanceBound w ω₀ ω₁)
    {x xHat : ℝ → EuclideanSpace ℝ (Fin n)} {u v : ℝ → EuclideanSpace ℝ (Fin m)}
    {ξ : ℝ → EuclideanSpace ℝ (Fin n)} {r : ℝ → ℝ}
    {dHatF : ℝ → EuclideanSpace ℝ (Fin n)}
    (htraj : IsIIDOBTrajectory f g p w δ c η k₁ k₂ θ γ x xHat u v ξ r)
    (hfilt : IsIIDOBFilterTrajectory T₁ T₂ (iidobPsi f g p η γ) x xHat u ξ r dHatF)
    {t : ℝ} (ht : 0 ≤ t) :
    let ψ := iidobPsi f g p η γ
    let ef : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦
      filteringError (dHatF s) (iidobEstDisturbance ψ (ξ s) (x s) (xHat s) (u s))
    let z : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦
      scaledEstError (ξ s) (iidobBeta ψ (x s) (xHat s) (u s)) (totalDisturbance p w (x s) s) (r s)
    let dDeriv : EuclideanSpace ℝ (Fin n) :=
      matMulVec (p (x t)) (derivWithin w (Set.Ici 0) t) + ∑ i : Fin l, (w t).ofLp i •
        matMulVec (jacobianMat (fun y ↦ matCol (p y) i) (x t))
          (disturbedControlAffineRHS f g p w (x t) (u t) t)
    let ef' : EuclideanSpace ℝ (Fin n) :=
      -T₁ • ef t - (T₂ * r t ^ 2 * ‖iidobBetaJacX ψ (x t) (xHat t) (u t)‖ ^ 2) • ef t +
        r t • matMulVec (iidobBetaJacX ψ (x t) (xHat t) (u t)) (z t)
    let z' : EuclideanSpace ℝ (Fin n) :=
      (-(iidobRRHS δ θ c (x t) (xHat t) (u t) (r t) / r t)) • z t -
        matMulVec (iidobBetaJacX ψ (x t) (xHat t) (u t)) (z t) - (r t)⁻¹ • dDeriv
    HasDerivWithinAt (fun s ↦ filterLyapunov (ef s) (z s))
      (⟪ef t, ef'⟫ + ⟪z t, z'⟫) (Set.Ici 0) t := by
  intro ψ ef z dDeriv ef' z'
  have hef := hasDerivWithinAt_half_norm_sq
    (hasDerivWithinAt_filteringError hc hf hg hp htraj hfilt ht)
  have hz := hasDerivWithinAt_iidobLyapunovV hc hf hg hp hw htraj ht
  have heq : (fun s ↦ filterLyapunov (ef s) (z s)) =
      fun s ↦ (1 / 2 : ℝ) * ‖ef s‖ ^ 2 + iidobLyapunovV (z s) := by
    funext s; rw [filterLyapunov_def, iidobLyapunovV_def]
  rw [heq]
  exact hef.add hz

/-- Pointwise filter Lyapunov dissipation inequality:
$\dot{V}_f(t) \le -\zeta V_f(t) + \omega$. -/
theorem filterLyapunovDeriv_le {n m l : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin l)}
    {δ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {c η k₁ k₂ θ γ T₁ T₂ ω₀ ω₁ : ℝ}
    (hparams : ValidIIDOBParams c η k₁ k₂ θ γ n)
    (hT₂ : 1 / (4 * iidobKappa γ c θ n) < T₂)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hp : ContDiff ℝ 2 p)
    (hw : SatisfiesDisturbanceBound w ω₀ ω₁)
    (hδ : IsHadamardDecomposition (iidobPsi f g p η γ) δ)
    {x xHat : ℝ → EuclideanSpace ℝ (Fin n)} {u v : ℝ → EuclideanSpace ℝ (Fin m)}
    {ξ : ℝ → EuclideanSpace ℝ (Fin n)} {r : ℝ → ℝ}
    {dHatF : ℝ → EuclideanSpace ℝ (Fin n)}
    (htraj : IsIIDOBTrajectory f g p w δ c η k₁ k₂ θ γ x xHat u v ξ r)
    {t : ℝ} (ht : 0 ≤ t) :
    let ψ := iidobPsi f g p η γ
    let ef : EuclideanSpace ℝ (Fin n) :=
      filteringError (dHatF t) (iidobEstDisturbance ψ (ξ t) (x t) (xHat t) (u t))
    let zt := scaledEstError (ξ t) (iidobBeta ψ (x t) (xHat t) (u t))
      (totalDisturbance p w (x t) t) (r t)
    let dDeriv : EuclideanSpace ℝ (Fin n) :=
      matMulVec (p (x t)) (derivWithin w (Set.Ici 0) t) + ∑ i : Fin l, (w t).ofLp i •
        matMulVec (jacobianMat (fun y ↦ matCol (p y) i) (x t))
          (disturbedControlAffineRHS f g p w (x t) (u t) t)
    let ef' : EuclideanSpace ℝ (Fin n) :=
      -T₁ • ef - (T₂ * r t ^ 2 * ‖iidobBetaJacX ψ (x t) (xHat t) (u t)‖ ^ 2) • ef +
        r t • matMulVec (iidobBetaJacX ψ (x t) (xHat t) (u t)) zt
    let z' : EuclideanSpace ℝ (Fin n) :=
      (-(iidobRRHS δ θ c (x t) (xHat t) (u t) (r t) / r t)) • zt -
        matMulVec (iidobBetaJacX ψ (x t) (xHat t) (u t)) zt - (r t)⁻¹ • dDeriv
    ⟪ef, ef'⟫ + ⟪zt, z'⟫ ≤
      -iidobZeta T₁ T₂ (iidobKappa γ c θ n) * filterLyapunov ef zt +
        iidobOmega η ω₀ ω₁ l := by
  intro ψ ef zt dDeriv ef' z'
  have hκ : 0 < iidobKappa γ c θ n := hparams.kappa_pos
  have hT₂_pos : 0 < T₂ := lt_trans (by positivity) hT₂
  have hVd := (iidobLyapunovVDeriv_le hparams hf hg hp hw hδ htraj ht).2
  have hr_pos : 0 < r t :=
    lt_trans zero_lt_one (one_lt_r_of_isIIDOBTrajectory hparams.1.le htraj ht)
  let J := iidobBetaJacX ψ (x t) (xHat t) (u t)
  have hef' : ⟪ef, ef'⟫ = -T₁ * ‖ef‖ ^ 2 - (T₂ * r t ^ 2 * ‖J‖ ^ 2) * ‖ef‖ ^ 2 +
      r t * ⟪ef, matMulVec J zt⟫ := by
    dsimp only [ef']
    rw [inner_add_right, inner_sub_right, neg_smul, inner_neg_right, inner_smul_right,
      inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hcross : r t * ⟪ef, matMulVec J zt⟫ ≤ (r t * ‖J‖ * ‖ef‖) * ‖zt‖ := by
    have h1 : ⟪ef, matMulVec J zt⟫ ≤ ‖ef‖ * (‖J‖ * ‖zt‖) :=
      (real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (norm_matMulVec_le J zt) (norm_nonneg ef))
    calc r t * ⟪ef, matMulVec J zt⟫ ≤ r t * (‖ef‖ * (‖J‖ * ‖zt‖)) :=
          mul_le_mul_of_nonneg_left h1 hr_pos.le
      _ = (r t * ‖J‖ * ‖ef‖) * ‖zt‖ := by ring
  have hyoung : (r t * ‖J‖ * ‖ef‖) * ‖zt‖ ≤
      (T₂ * r t ^ 2 * ‖J‖ ^ 2) * ‖ef‖ ^ 2 + 1 / (4 * T₂) * ‖zt‖ ^ 2 := by
    have hsq : 0 ≤ (2 * T₂ * (r t * ‖J‖ * ‖ef‖) - ‖zt‖) ^ 2 := sq_nonneg _
    have hid : (T₂ * r t ^ 2 * ‖J‖ ^ 2) * ‖ef‖ ^ 2 + 1 / (4 * T₂) * ‖zt‖ ^ 2 -
        (r t * ‖J‖ * ‖ef‖) * ‖zt‖ =
        (2 * T₂ * (r t * ‖J‖ * ‖ef‖) - ‖zt‖) ^ 2 / (4 * T₂) := by
      field_simp [hT₂_pos.ne']; ring
    linarith [div_nonneg hsq (by positivity : (0 : ℝ) ≤ 4 * T₂)]
  let ζ := iidobZeta T₁ T₂ (iidobKappa γ c θ n)
  have hζ₁ : ζ * ((1 / 2 : ℝ) * ‖ef‖ ^ 2) ≤ T₁ * ‖ef‖ ^ 2 := by
    have hle : ζ ≤ 2 * T₁ := min_le_left _ _
    calc ζ * ((1 / 2 : ℝ) * ‖ef‖ ^ 2) ≤ (2 * T₁) * ((1 / 2 : ℝ) * ‖ef‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hle (by positivity)
      _ = T₁ * ‖ef‖ ^ 2 := by ring
  have hζ₂ : ζ * ((1 / 2 : ℝ) * ‖zt‖ ^ 2) ≤ (iidobKappa γ c θ n - 1 / (4 * T₂)) * ‖zt‖ ^ 2 := by
    have hle : ζ ≤ 2 * iidobKappa γ c θ n - 1 / (2 * T₂) := min_le_right _ _
    calc ζ * ((1 / 2 : ℝ) * ‖zt‖ ^ 2)
        ≤ (2 * iidobKappa γ c θ n - 1 / (2 * T₂)) * ((1 / 2 : ℝ) * ‖zt‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hle (by positivity)
      _ = (iidobKappa γ c θ n - 1 / (4 * T₂)) * ‖zt‖ ^ 2 := by ring
  rw [filterLyapunov_def]
  linarith

/-- Filter Lyapunov comparison bound: along coupled IIDOB and filter trajectories,
$2 V_f(t) \le \left(\|z(0)\|^2 - \frac{2 \omega}{\zeta}\right) e^{-\zeta t} +
\frac{2 \omega}{\zeta}$ for all $t \ge 0$. -/
private lemma two_mul_filterLyapunov_le {n m l : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin l)}
    {δ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {c η k₁ k₂ θ γ T₁ T₂ ω₀ ω₁ : ℝ}
    (hparams : ValidIIDOBParams c η k₁ k₂ θ γ n)
    (hT₁ : 0 < T₁) (hT₂ : 1 / (4 * iidobKappa γ c θ n) < T₂)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hp : ContDiff ℝ 2 p)
    (hw : SatisfiesDisturbanceBound w ω₀ ω₁)
    (hδ : IsHadamardDecomposition (iidobPsi f g p η γ) δ)
    {x xHat : ℝ → EuclideanSpace ℝ (Fin n)} {u v : ℝ → EuclideanSpace ℝ (Fin m)}
    {ξ : ℝ → EuclideanSpace ℝ (Fin n)} {r : ℝ → ℝ}
    {dHatF : ℝ → EuclideanSpace ℝ (Fin n)}
    (htraj : IsIIDOBTrajectory f g p w δ c η k₁ k₂ θ γ x xHat u v ξ r)
    (hfilt : IsIIDOBFilterTrajectory T₁ T₂ (iidobPsi f g p η γ) x xHat u ξ r dHatF)
    {t : ℝ} (ht : 0 ≤ t) :
    let ψ := iidobPsi f g p η γ
    let ef : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦
      filteringError (dHatF s) (iidobEstDisturbance ψ (ξ s) (x s) (xHat s) (u s))
    let z : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦
      scaledEstError (ξ s) (iidobBeta ψ (x s) (xHat s) (u s)) (totalDisturbance p w (x s) s) (r s)
    let ζ := iidobZeta T₁ T₂ (iidobKappa γ c θ n)
    let obsOmega := iidobOmega η ω₀ ω₁ l
    2 * filterLyapunov (ef t) (z t) ≤
      (‖z 0‖ ^ 2 - 2 * obsOmega / ζ) * Real.exp (-ζ * t) + 2 * obsOmega / ζ := by
  intro ψ ef z ζ obsOmega
  have hζ : 0 < ζ := iidobZeta_pos hT₁ hparams.kappa_pos hT₂
  have hω_nn : 0 ≤ obsOmega := iidobOmega_nonneg hparams.2.1.le ω₀ ω₁ l
  have hVf := (le_affine_exp_const_of_hasDerivWithinAt_Ici
    (V := fun s ↦ filterLyapunov (ef s) (z s)) (μ := ζ) (c := obsOmega) hζ hω_nn
    (fun s hs ↦ hasDerivWithinAt_filterLyapunov hparams.1.le hf hg hp hw htraj hfilt hs)
    (fun s hs ↦ filterLyapunovDeriv_le hparams hT₂ hf hg hp hw hδ htraj hs) ht).1
  have hef0 : ef 0 = 0 := by
    change dHatF 0 - iidobEstDisturbance ψ (ξ 0) (x 0) (xHat 0) (u 0) = 0
    rw [hfilt.1, sub_self]
  have hVf0 : filterLyapunov (ef 0) (z 0) = (1 / 2 : ℝ) * ‖z 0‖ ^ 2 := by
    rw [filterLyapunov_def, hef0, norm_zero, sq, mul_zero, mul_zero, zero_add]
  rw [hVf0] at hVf
  have hmul := mul_le_mul_of_nonneg_left hVf (by norm_num : (0 : ℝ) ≤ 2)
  refine hmul.trans_eq ?_
  ring

/-- Filtering-error norm envelope bound $\|e_f(t)\| \le \varrho_f(t)$ for all $t \ge 0$ along
coupled IIDOB and filter trajectories. -/
theorem norm_filteringError_le_varpiF {n m l : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin l)}
    {δ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {c η k₁ k₂ θ γ T₁ T₂ ω₀ ω₁ : ℝ}
    (hparams : ValidIIDOBParams c η k₁ k₂ θ γ n)
    (hT₁ : 0 < T₁) (hT₂ : 1 / (4 * iidobKappa γ c θ n) < T₂)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hp : ContDiff ℝ 2 p)
    (hw : SatisfiesDisturbanceBound w ω₀ ω₁)
    (hδ : IsHadamardDecomposition (iidobPsi f g p η γ) δ)
    {x xHat : ℝ → EuclideanSpace ℝ (Fin n)} {u v : ℝ → EuclideanSpace ℝ (Fin m)}
    {ξ : ℝ → EuclideanSpace ℝ (Fin n)} {r : ℝ → ℝ}
    {dHatF : ℝ → EuclideanSpace ℝ (Fin n)}
    (htraj : IsIIDOBTrajectory f g p w δ c η k₁ k₂ θ γ x xHat u v ξ r)
    (hfilt : IsIIDOBFilterTrajectory T₁ T₂ (iidobPsi f g p η γ) x xHat u ξ r dHatF)
    {t : ℝ} (ht : 0 ≤ t) :
    let ψ := iidobPsi f g p η γ
    let ef := filteringError (dHatF t) (iidobEstDisturbance ψ (ξ t) (x t) (xHat t) (u t))
    let z0 := scaledEstError (ξ 0) (iidobBeta ψ (x 0) (xHat 0) (u 0))
      (totalDisturbance p w (x 0) 0) (r 0)
    ‖ef‖ ≤ iidobVarpiF (iidobZeta T₁ T₂ (iidobKappa γ c θ n)) (iidobOmega η ω₀ ω₁ l) z0 t := by
  intro ψ ef z0
  have h2Vf := two_mul_filterLyapunov_le hparams hT₁ hT₂ hf hg hp hw hδ htraj hfilt ht
  rw [iidobVarpiF_def]
  refine Real.le_sqrt_of_sq_le ?_
  have hef_le : ‖ef‖ ^ 2 ≤ 2 * filterLyapunov ef
      (scaledEstError (ξ t) (iidobBeta ψ (x t) (xHat t) (u t))
        (totalDisturbance p w (x t) t) (r t)) := by
    rw [filterLyapunov_def]
    linarith [sq_nonneg ‖scaledEstError (ξ t) (iidobBeta ψ (x t) (xHat t) (u t))
      (totalDisturbance p w (x t) t) (r t)‖]
  exact hef_le.trans h2Vf

/-- Pointwise norm bound on the filtered disturbance estimate
$\|\hat{d}_f(t)\| \le \|p(x(t))\|_F \omega_0 + \varrho_d(t) + \varrho_f(t)$ for all $t \ge 0$. -/
theorem norm_filteredDisturbance_le {n m l : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin l)}
    {δ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {c η k₁ k₂ θ γ T₁ T₂ ω₀ ω₁ : ℝ}
    (hparams : ValidIIDOBParams c η k₁ k₂ θ γ n)
    (hT₁ : 0 < T₁) (hT₂ : 1 / (4 * iidobKappa γ c θ n) < T₂)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hp : ContDiff ℝ 2 p)
    (hw : SatisfiesDisturbanceBound w ω₀ ω₁)
    (hδ : IsHadamardDecomposition (iidobPsi f g p η γ) δ)
    {x xHat : ℝ → EuclideanSpace ℝ (Fin n)} {u v : ℝ → EuclideanSpace ℝ (Fin m)}
    {ξ : ℝ → EuclideanSpace ℝ (Fin n)} {r : ℝ → ℝ}
    {dHatF : ℝ → EuclideanSpace ℝ (Fin n)}
    (htraj : IsIIDOBTrajectory f g p w δ c η k₁ k₂ θ γ x xHat u v ξ r)
    (hfilt : IsIIDOBFilterTrajectory T₁ T₂ (iidobPsi f g p η γ) x xHat u ξ r dHatF)
    {t : ℝ} (ht : 0 ≤ t) :
    let ψ := iidobPsi f g p η γ
    let κ := iidobKappa γ c θ n
    let obsOmega := iidobOmega η ω₀ ω₁ l
    let χ := iidobChi κ k₁ k₂ θ
    let ζ := iidobZeta T₁ T₂ κ
    let z0 := scaledEstError (ξ 0) (iidobBeta ψ (x 0) (xHat 0) (u 0))
      (totalDisturbance p w (x 0) 0) (r 0)
    let e0 := stateEstError (x 0) (xHat 0)
    ‖dHatF t‖ ≤ ‖p (x t)‖ * ω₀ +
      iidobVarpiD κ χ obsOmega θ z0 (iidobLyapunovW z0 e0 (r 0)) t +
      iidobVarpiF ζ obsOmega z0 t := by
  intro ψ κ obsOmega χ ζ z0 e0
  let dHat_t := iidobEstDisturbance ψ (ξ t) (x t) (xHat t) (u t)
  have hsplit : dHatF t = dHat_t + filteringError (dHatF t) dHat_t := by
    simp [filteringError_def]
  have hdHat_le := norm_iidobEstDisturbance_le hparams hf hg hp hw hδ htraj ht
  have hef_le := norm_filteringError_le_varpiF hparams hT₁ hT₂ hf hg hp hw hδ htraj hfilt ht
  exact (hsplit ▸ norm_add_le _ _).trans (add_le_add hdHat_le hef_le)

end DisturbanceFilter

/-! ### 2. Recursive ECBF Hierarchy and Augmented Barrier $h_\iota$ -/

section ExponentialCBFHierarchy

/-- Recursive exponential CBF hierarchy $h_0, h_1, \dots$:
$h_0(x) = h(x)$ and $h_{i+1}(x) = L_f h_i(x) + \lambda_i h_i(x)$. -/
def ecbfHierarchy {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℕ → ℝ) :
    ℕ → EuclideanSpace ℝ (Fin n) → ℝ
  | 0 => h
  | i + 1 => fun x ↦ Dynamics.lieDeriv f (ecbfHierarchy f h lam i) x +
      lam i * ecbfHierarchy f h lam i x

/-- Structural recursion characterization of `ecbfHierarchy`. -/
theorem ecbfHierarchy_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℕ → ℝ) (i : ℕ) :
    ecbfHierarchy f h lam i =
      Nat.rec h (fun k acc x ↦ Dynamics.lieDeriv f acc x + lam k * acc x) i := by
  induction i with
  | zero => rfl
  | succ k ih => simp only [ecbfHierarchy, ih]

@[simp, grind =]
theorem ecbfHierarchy_zero {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℕ → ℝ) :
    ecbfHierarchy f h lam 0 = h := rfl

@[simp, grind =]
theorem ecbfHierarchy_succ {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℕ → ℝ) (i : ℕ) :
    ecbfHierarchy f h lam (i + 1) =
      fun x ↦ Dynamics.lieDeriv f (ecbfHierarchy f h lam i) x +
        lam i * ecbfHierarchy f h lam i x := rfl

/-- Regularity propagation for `ecbfHierarchy`: if `h` is $C^{r + i}$ and (for `i ≠ 0`) `f` is
$C^{r + i - 1}$, then `ecbfHierarchy f h lam i` is $C^r$. -/
theorem contDiff_ecbfHierarchy {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (lam : ℕ → ℝ) :
    ∀ (i r : ℕ), (i = 0 ∨ ContDiff ℝ ((r + i - 1 : ℕ) : ℕ∞ω) f) →
      ContDiff ℝ ((r + i : ℕ) : ℕ∞ω) h →
      ContDiff ℝ (r : ℕ∞ω) (ecbfHierarchy f h lam i) := by
  intro i
  induction i with
  | zero =>
    intro r _ hh
    simpa only [ecbfHierarchy_zero, add_zero] using hh
  | succ i ih =>
    intro r hf hh
    have hf' : ContDiff ℝ ((r + i : ℕ) : ℕ∞ω) f := by
      rcases hf with h0 | hf_pos
      · exact (Nat.succ_ne_zero i h0).elim
      · simpa only [Nat.add_succ_sub_one] using hf_pos
    have hprev : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞ω) (ecbfHierarchy f h lam i) := by
      refine ih (r + 1) ?_ ?_
      · by_cases hi : i = 0
        · exact Or.inl hi
        · exact Or.inr (hf'.of_le (by exact_mod_cast (by omega : r + 1 + i - 1 ≤ r + i)))
      · exact hh.of_le (by exact_mod_cast (by omega : r + 1 + i ≤ r + (i + 1)))
    have hlie : ContDiff ℝ (r : ℕ∞ω) (Dynamics.lieDeriv f (ecbfHierarchy f h lam i)) :=
      sc_contDiff_lieDeriv (hf'.of_le (by exact_mod_cast (by omega : r ≤ r + i))) hprev le_rfl
    have hprev_r : ContDiff ℝ (r : ℕ∞ω) (ecbfHierarchy f h lam i) :=
      hprev.of_le (by exact_mod_cast (by omega : r ≤ r + 1))
    rw [ecbfHierarchy_succ]
    exact hlie.add (contDiff_const.mul hprev_r)

/-- Expansion of `ecbfHierarchy f h lam i` as a finite linear combination of iterated Lie
derivatives $L_f^k h$ ($k \le i$), enabling relative-degree decoupling for intermediate barrier
functions. -/
private lemma exists_ecbfHierarchy_eq_sum_iteratedLieDeriv {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (lam : ℕ → ℝ) (i : ℕ)
    (hf : ContDiff ℝ (i : ℕ∞ω) f) (hh : ContDiff ℝ ((i + 1 : ℕ) : ℕ∞ω) h) :
    ∃ c : ℕ → ℝ, ∀ x : EuclideanSpace ℝ (Fin n),
      ecbfHierarchy f h lam i x = ∑ k ∈ Finset.range (i + 1),
        c k * Dynamics.iteratedLieDeriv f k h x := by
  induction i with
  | zero =>
    refine ⟨fun _ ↦ 1, fun x ↦ by simp⟩
  | succ i ih =>
    obtain ⟨c, hc⟩ := ih (hf.of_le (by exact_mod_cast Nat.le_succ i))
      (hh.of_le (by exact_mod_cast Nat.le_succ (i + 1)))
    have hdiff_iter : ∀ k ≤ i, ∀ x : EuclideanSpace ℝ (Fin n),
        DifferentiableAt ℝ (Dynamics.iteratedLieDeriv f k h) x := fun k hk x ↦ by
      rw [← contDiffOn_univ] at hf hh
      refine Dynamics.differentiableAt_iteratedLieDeriv_of_contDiffOn isOpen_univ (Set.mem_univ x)
        hf hh k ?_ ?_
      · intro hk0
        exact_mod_cast (by omega : k ≤ i + 1)
      · exact_mod_cast (by omega : k + 1 ≤ i + 1 + 1)
    have hlin : ∀ x : EuclideanSpace ℝ (Fin n),
        Dynamics.lieDeriv f (ecbfHierarchy f h lam i) x =
          ∑ k ∈ Finset.range (i + 1), c k * Dynamics.iteratedLieDeriv f (k + 1) h x := fun x ↦ by
      have heq : ecbfHierarchy f h lam i =
          fun y ↦ ∑ k ∈ Finset.range (i + 1), c k * Dynamics.iteratedLieDeriv f k h y :=
        funext hc
      rw [heq, Dynamics.lieDeriv_def]
      have hfd : fderiv ℝ (fun y ↦ ∑ k ∈ Finset.range (i + 1),
          c k * Dynamics.iteratedLieDeriv f k h y) x =
          ∑ k ∈ Finset.range (i + 1),
            c k • fderiv ℝ (Dynamics.iteratedLieDeriv f k h) x := by
        have hsum := fderiv_fun_sum (𝕜 := ℝ) (u := Finset.range (i + 1))
          (A := fun k y ↦ c k * Dynamics.iteratedLieDeriv f k h y) (x := x) fun k hk ↦
            ((hdiff_iter k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) x).const_mul (c k))
        rw [hsum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        change fderiv ℝ (c k • Dynamics.iteratedLieDeriv f k h) x = _
        rw [fderiv_const_smul_field (c k)]
        rfl
      rw [hfd, sum_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [Dynamics.iteratedLieDeriv_succ, Dynamics.lieDeriv_def]
    let c' : ℕ → ℝ := fun k ↦
      (if k = 0 then 0 else c (k - 1)) + (if k ≤ i then lam i * c k else 0)
    refine ⟨c', fun x ↦ ?_⟩
    rw [ecbfHierarchy_succ]
    change Dynamics.lieDeriv f (ecbfHierarchy f h lam i) x +
      lam i * ecbfHierarchy f h lam i x = _
    rw [hlin x, hc x, Finset.mul_sum]
    have hshift : ∑ k ∈ Finset.range (i + 1), c k * Dynamics.iteratedLieDeriv f (k + 1) h x =
        ∑ k ∈ Finset.range (i + 2),
          (if k = 0 then 0 else c (k - 1)) * Dynamics.iteratedLieDeriv f k h x := by
      rw [Finset.sum_range_succ' (fun k ↦
        (if k = 0 then 0 else c (k - 1)) * Dynamics.iteratedLieDeriv f k h x) (i + 1)]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, zero_mul, add_zero]
    have hext : ∑ k ∈ Finset.range (i + 1), lam i * (c k * Dynamics.iteratedLieDeriv f k h x) =
        ∑ k ∈ Finset.range (i + 2),
          (if k ≤ i then lam i * c k else 0) * Dynamics.iteratedLieDeriv f k h x := by
      rw [Finset.sum_range_succ (fun k ↦
        (if k ≤ i then lam i * c k else 0) * Dynamics.iteratedLieDeriv f k h x) (i + 1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_succ_le_self i)), zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hki : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hki h)]; ring
    rw [hshift, hext, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by dsimp only [c']; ring

/-- Under `HasUniformLowerRelDeg f g p h ι`, every intermediate barrier function
`ecbfHierarchy f h lam i` with `i + 1 < ι` is decoupled from the control input `g(x) u`. -/
theorem ecbfHierarchy_inner_gradient_g_eq_zero {n m l : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (lam : ℕ → ℝ) {ι i : ℕ}
    (hrel : HasUniformLowerRelDeg f g p h ι) (hi : i + 1 < ι)
    (hf : ContDiff ℝ (i : ℕ∞ω) f) (hh : ContDiff ℝ ((i + 1 : ℕ) : ℕ∞ω) h)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    ⟪gradient (ecbfHierarchy f h lam i) x, matMulVec (g x) u⟫ = 0 := by
  obtain ⟨c, hc⟩ := exists_ecbfHierarchy_eq_sum_iteratedLieDeriv lam i hf hh
  have heq : ecbfHierarchy f h lam i =
      fun y ↦ ∑ k ∈ Finset.range (i + 1), c k * Dynamics.iteratedLieDeriv f k h y := funext hc
  have hdiff_iter : ∀ k ≤ i, DifferentiableAt ℝ (Dynamics.iteratedLieDeriv f k h) x := by
    intro k hk
    rw [← contDiffOn_univ] at hf hh
    exact Dynamics.differentiableAt_iteratedLieDeriv_of_contDiffOn isOpen_univ (Set.mem_univ x)
      hf hh k (fun _ ↦ by exact_mod_cast (by omega : k ≤ i))
      (by exact_mod_cast (by omega : k + 1 ≤ i + 1))
  rw [heq, inner_gradient_left]
  have hfd := fderiv_fun_sum (𝕜 := ℝ) (u := Finset.range (i + 1))
    (A := fun k y ↦ c k * Dynamics.iteratedLieDeriv f k h y) (x := x) fun k hk ↦
      (hdiff_iter k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).const_mul (c k)
  rw [hfd, sum_apply]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hki : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  change fderiv ℝ (c k • Dynamics.iteratedLieDeriv f k h) x (matMulVec (g x) u) = 0
  rw [fderiv_const_smul_field (c k)]
  change c k * fderiv ℝ (Dynamics.iteratedLieDeriv f k h) x (matMulVec (g x) u) = 0
  rw [← inner_gradient_left, hrel.inner_gradient_matMulVec_g_eq_zero (by omega) x u, mul_zero]

/-- Under `HasUniformLowerRelDeg f g p h ι`, every intermediate barrier function
`ecbfHierarchy f h lam i` with `i + 1 < ι` is decoupled from the disturbance `p(x) w`. -/
theorem ecbfHierarchy_inner_gradient_p_eq_zero {n m l : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (lam : ℕ → ℝ) {ι i : ℕ}
    (hrel : HasUniformLowerRelDeg f g p h ι) (hi : i + 1 < ι)
    (hf : ContDiff ℝ (i : ℕ∞ω) f) (hh : ContDiff ℝ ((i + 1 : ℕ) : ℕ∞ω) h)
    (x : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin l)) :
    ⟪gradient (ecbfHierarchy f h lam i) x, matMulVec (p x) w⟫ = 0 := by
  obtain ⟨c, hc⟩ := exists_ecbfHierarchy_eq_sum_iteratedLieDeriv lam i hf hh
  have heq : ecbfHierarchy f h lam i =
      fun y ↦ ∑ k ∈ Finset.range (i + 1), c k * Dynamics.iteratedLieDeriv f k h y := funext hc
  have hdiff_iter : ∀ k ≤ i, DifferentiableAt ℝ (Dynamics.iteratedLieDeriv f k h) x := by
    intro k hk
    rw [← contDiffOn_univ] at hf hh
    exact Dynamics.differentiableAt_iteratedLieDeriv_of_contDiffOn isOpen_univ (Set.mem_univ x)
      hf hh k (fun _ ↦ by exact_mod_cast (by omega : k ≤ i))
      (by exact_mod_cast (by omega : k + 1 ≤ i + 1))
  rw [heq, inner_gradient_left]
  have hfd := fderiv_fun_sum (𝕜 := ℝ) (u := Finset.range (i + 1))
    (A := fun k y ↦ c k * Dynamics.iteratedLieDeriv f k h y) (x := x) fun k hk ↦
      (hdiff_iter k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).const_mul (c k)
  rw [hfd, sum_apply]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hki : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  change fderiv ℝ (c k • Dynamics.iteratedLieDeriv f k h) x (matMulVec (p x) w) = 0
  rw [fderiv_const_smul_field (c k)]
  change c k * fderiv ℝ (Dynamics.iteratedLieDeriv f k h) x (matMulVec (p x) w) = 0
  rw [← inner_gradient_left, hrel.inner_gradient_matMulVec_p_eq_zero (by omega) x w, mul_zero]

/-- Trajectory derivative of intermediate ECBF levels $h_i(x(s))$ for $i + 1 < \iota$ along any
disturbed control-affine plant trajectory: $\frac{d}{dt} h_i(x(t)) = h_{i+1}(x(t)) - \lambda_i
h_i(x(t))$. -/
theorem hasDerivWithinAt_ecbfHierarchy_comp {n m l : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin l) ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin l)}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (lam : ℕ → ℝ) {ι i : ℕ}
    (hrel : HasUniformLowerRelDeg f g p h ι) (hi : i + 1 < ι)
    (hf : ContDiff ℝ (i : ℕ∞ω) f) (hh : ContDiff ℝ ((i + 1 : ℕ) : ℕ∞ω) h)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin m)} {t : ℝ}
    (hx : HasDerivWithinAt x (disturbedControlAffineRHS f g p w (x t) (u t) t) (Set.Ici 0) t) :
    HasDerivWithinAt (fun s ↦ ecbfHierarchy f h lam i (x s))
      (ecbfHierarchy f h lam (i + 1) (x t) - lam i * ecbfHierarchy f h lam i (x t))
      (Set.Ici 0) t := by
  have hci : ContDiff ℝ 1 (ecbfHierarchy f h lam i) := by
    refine contDiff_ecbfHierarchy lam i 1 ?_ ?_
    · by_cases hi0 : i = 0
      · exact Or.inl hi0
      · exact Or.inr (hf.of_le (by exact_mod_cast (by omega : 1 + i - 1 ≤ i)))
    · simpa only [add_comm] using hh
  have hcomp := hasDerivWithinAt_comp_gradient ((hci.differentiable one_ne_zero) (x t)) hx
  refine hcomp.congr_deriv ?_
  rw [disturbedControlAffineRHS_def, inner_add_right, inner_add_right,
    inner_gradient_eq_lieDeriv, ecbfHierarchy_inner_gradient_g_eq_zero lam hrel hi hf hh,
    ecbfHierarchy_inner_gradient_p_eq_zero lam hrel hi hf hh, add_zero, add_zero,
    ecbfHierarchy_succ]
  ring

/-- Augmented top-level control barrier function $h_\iota(x, u, r, \hat{d}_f)$ combining the
$(\iota - 1)$-th ECBF level with the filtering-error compensation term:
$h_\iota(x, u, r, \hat{d}_f) = \nabla h_{\iota-1}(x) \cdot (f(x) + g(x) u + \hat{d}_f) -
\frac{(1 + r^2)\|\nabla h_{\iota-1}(x)\|^2}{2 \tilde{\rho} (\zeta - \lambda_{\iota-1})} -
\tilde{\rho} \omega + \lambda_{\iota-1} h_{\iota-1}(x)$. -/
def iidobAugmentedBarrier {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℕ → ℝ) (ι : ℕ) (ρTilde ζ obsOmega : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) (r : ℝ)
    (dHatF : EuclideanSpace ℝ (Fin n)) : ℝ :=
  let hPrev := ecbfHierarchy f h lam (ι - 1)
  ⟪gradient hPrev x, f x + matMulVec (g x) u + dHatF⟫ -
    (1 + r ^ 2) * ‖gradient hPrev x‖ ^ 2 / (2 * ρTilde * (ζ - lam (ι - 1))) -
    ρTilde * obsOmega + lam (ι - 1) * hPrev x

/-- Definitional unfolding of `iidobAugmentedBarrier`. -/
theorem iidobAugmentedBarrier_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℕ → ℝ) (ι : ℕ) (ρTilde ζ obsOmega : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) (r : ℝ)
    (dHatF : EuclideanSpace ℝ (Fin n)) :
    iidobAugmentedBarrier f g h lam ι ρTilde ζ obsOmega x u r dHatF =
      let hPrev := ecbfHierarchy f h lam (ι - 1)
      ⟪gradient hPrev x, f x + matMulVec (g x) u + dHatF⟫ -
        (1 + r ^ 2) * ‖gradient hPrev x‖ ^ 2 / (2 * ρTilde * (ζ - lam (ι - 1))) -
        ρTilde * obsOmega + lam (ι - 1) * hPrev x := rfl

/-- Partial gradient $\frac{\partial h_\iota}{\partial x}(x, u, r, \hat{d}_f)$. -/
def iidobHGradX {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℕ → ℝ) (ι : ℕ) (ρTilde ζ obsOmega : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) (r : ℝ)
    (dHatF : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  gradient (fun y ↦ iidobAugmentedBarrier f g h lam ι ρTilde ζ obsOmega y u r dHatF) x

/-- Definitional unfolding of `iidobHGradX`. -/
theorem iidobHGradX_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℕ → ℝ) (ι : ℕ) (ρTilde ζ obsOmega : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) (r : ℝ)
    (dHatF : EuclideanSpace ℝ (Fin n)) :
    iidobHGradX f g h lam ι ρTilde ζ obsOmega x u r dHatF =
      gradient (fun y ↦ iidobAugmentedBarrier f g h lam ι ρTilde ζ obsOmega y u r dHatF) x := rfl

/-- Partial gradient $\frac{\partial h_\iota}{\partial u}(x, u, r, \hat{d}_f)$. -/
def iidobHGradU {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℕ → ℝ) (ι : ℕ) (ρTilde ζ obsOmega : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) (r : ℝ)
    (dHatF : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  gradient (fun w ↦ iidobAugmentedBarrier f g h lam ι ρTilde ζ obsOmega x w r dHatF) u

/-- Definitional unfolding of `iidobHGradU`. -/
theorem iidobHGradU_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℕ → ℝ) (ι : ℕ) (ρTilde ζ obsOmega : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) (r : ℝ)
    (dHatF : EuclideanSpace ℝ (Fin n)) :
    iidobHGradU f g h lam ι ρTilde ζ obsOmega x u r dHatF =
      gradient (fun w ↦ iidobAugmentedBarrier f g h lam ι ρTilde ζ obsOmega x w r dHatF) u := rfl

/-- Partial derivative $\frac{\partial h_\iota}{\partial r}(x, u, r, \hat{d}_f)$. -/
def iidobHDerivR {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℕ → ℝ) (ι : ℕ) (ρTilde ζ obsOmega : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) (r : ℝ)
    (dHatF : EuclideanSpace ℝ (Fin n)) : ℝ :=
  deriv (fun ρ ↦ iidobAugmentedBarrier f g h lam ι ρTilde ζ obsOmega x u ρ dHatF) r

/-- Definitional unfolding of `iidobHDerivR`. -/
theorem iidobHDerivR_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℕ → ℝ) (ι : ℕ) (ρTilde ζ obsOmega : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) (r : ℝ)
    (dHatF : EuclideanSpace ℝ (Fin n)) :
    iidobHDerivR f g h lam ι ρTilde ζ obsOmega x u r dHatF =
      deriv (fun ρ ↦ iidobAugmentedBarrier f g h lam ι ρTilde ζ obsOmega x u ρ dHatF) r := rfl

/-- Partial gradient $\frac{\partial h_\iota}{\partial \hat{d}_f}(x, u, r, \hat{d}_f)$. -/
def iidobHGradDHatF {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℕ → ℝ) (ι : ℕ) (ρTilde ζ obsOmega : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) (r : ℝ)
    (dHatF : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  gradient (fun d ↦ iidobAugmentedBarrier f g h lam ι ρTilde ζ obsOmega x u r d) dHatF

/-- Definitional unfolding of `iidobHGradDHatF`. -/
theorem iidobHGradDHatF_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℕ → ℝ) (ι : ℕ) (ρTilde ζ obsOmega : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) (r : ℝ)
    (dHatF : EuclideanSpace ℝ (Fin n)) :
    iidobHGradDHatF f g h lam ι ρTilde ζ obsOmega x u r dHatF =
      gradient (fun d ↦ iidobAugmentedBarrier f g h lam ι ρTilde ζ obsOmega x u r d) dHatF := rfl

/-- Exact algebraic formula for `iidobHGradU`:
$\frac{\partial h_\iota}{\partial u}(x, u, r, \hat{d}_f) = g(x)^\top \nabla h_{\iota-1}(x)$,
showing that $\psi_1 = \frac{\partial h_\iota}{\partial u}$ depends only on $x$. -/
theorem iidobHGradU_eq {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℕ → ℝ) (ι : ℕ) (ρTilde ζ obsOmega : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) (r : ℝ)
    (dHatF : EuclideanSpace ℝ (Fin n)) :
    iidobHGradU f g h lam ι ρTilde ζ obsOmega x u r dHatF =
      matMulVec (g x)ᵀ (gradient (ecbfHierarchy f h lam (ι - 1)) x) := by
  let hPrev := ecbfHierarchy f h lam (ι - 1)
  let M : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearMap.mkContinuous
      { toFun := fun w ↦ matMulVec (g x) w
        map_add' := fun a b ↦ matMulVec_add (g x) a b
        map_smul' := fun c a ↦ matMulVec_smul (g x) c a }
      ‖g x‖ (fun w ↦ norm_matMulVec_le (g x) w)
  let L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := (innerSL ℝ (gradient hPrev x)).comp M
  let c₀ : ℝ :=
    ⟪gradient hPrev x, f x + dHatF⟫ -
      (1 + r ^ 2) * ‖gradient hPrev x‖ ^ 2 / (2 * ρTilde * (ζ - lam (ι - 1))) -
      ρTilde * obsOmega + lam (ι - 1) * hPrev x
  have heq : (fun w ↦ iidobAugmentedBarrier f g h lam ι ρTilde ζ obsOmega x w r dHatF) =
      fun w ↦ L w + c₀ := by
    funext w
    rw [iidobAugmentedBarrier_def]
    dsimp only [hPrev, L, M, c₀]
    change ⟪gradient hPrev x, f x + matMulVec (g x) w + dHatF⟫ -
        (1 + r ^ 2) * ‖gradient hPrev x‖ ^ 2 / (2 * ρTilde * (ζ - lam (ι - 1))) -
        ρTilde * obsOmega + lam (ι - 1) * hPrev x =
      ⟪gradient hPrev x, matMulVec (g x) w⟫ + c₀
    have hsplit : f x + matMulVec (g x) w + dHatF = (f x + dHatF) + matMulVec (g x) w := by abel
    rw [hsplit, inner_add_right]
    dsimp only [c₀]
    ring
  have hderiv : fderiv ℝ (fun w ↦ iidobAugmentedBarrier f g h lam ι ρTilde ζ obsOmega x w r dHatF)
      u = L := by
    rw [heq]
    exact (L.hasFDerivAt.add_const c₀).fderiv
  ext j
  rw [iidobHGradU_def, gradient_ofLp_eq_fderiv, hderiv]
  change ⟪gradient hPrev x, matMulVec (g x) (EuclideanSpace.single j 1)⟫ =
    (matMulVec (g x)ᵀ (gradient hPrev x)).ofLp j
  rw [inner_matMulVec_eq, PiLp.inner_apply]
  simp

/-- Joint $C^1$ smoothness of `(x, u, r, dHatF) ↦ iidobAugmentedBarrier ... x u r dHatF` when
`1 ≤ ι`, `f` is $C^{\iota}$, `g` is $C^1$, and `h` is $C^{\iota + 1}$. -/
theorem contDiff_iidobAugmentedBarrier {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (lam : ℕ → ℝ) {ι : ℕ}
    (hι : 1 ≤ ι) (hf : ContDiff ℝ (ι : ℕ∞ω) f) (hg : ContDiff ℝ 1 g)
    (hh : ContDiff ℝ ((ι + 1 : ℕ) : ℕ∞ω) h) (ρTilde ζ obsOmega : ℝ) :
    ContDiff ℝ 1
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ×
          EuclideanSpace ℝ (Fin n) ↦
        iidobAugmentedBarrier f g h lam ι ρTilde ζ obsOmega q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  let Q := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin n)
  let hPrev := ecbfHierarchy f h lam (ι - 1)
  have hhPrev2 : ContDiff ℝ (2 : ℕ∞ω) hPrev := by
    refine contDiff_ecbfHierarchy lam (ι - 1) 2 ?_ ?_
    · by_cases hi : ι - 1 = 0
      · exact Or.inl hi
      · exact Or.inr (hf.of_le (by exact_mod_cast (by omega : 2 + (ι - 1) - 1 ≤ ι)))
    · exact hh.of_le (by exact_mod_cast (by omega : 2 + (ι - 1) ≤ ι + 1))
  have hgrad1 : ContDiff ℝ 1 (gradient hPrev) :=
    contDiff_gradient (hhPrev2.of_le (by norm_num))
  have hgrad_q : ContDiff ℝ (1 : ℕ∞ω) (fun q : Q ↦ gradient hPrev q.1) := hgrad1.comp contDiff_fst
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast hι)
  have hrhs : ContDiff ℝ (1 : ℕ∞ω) (fun q : Q ↦ f q.1 + matMulVec (g q.1) q.2.1 + q.2.2.2) :=
    ((hf1.comp contDiff_fst).add
      (contDiff_matMulVec (hg.comp contDiff_fst) (contDiff_fst.comp contDiff_snd))).add
      (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  have h1 : ContDiff ℝ 1 (fun q : Q ↦
      ⟪gradient hPrev q.1, f q.1 + matMulVec (g q.1) q.2.1 + q.2.2.2⟫) :=
    hgrad_q.inner ℝ hrhs
  have h2 : ContDiff ℝ 1 (fun q : Q ↦
      (1 + q.2.2.1 ^ 2) * ‖gradient hPrev q.1‖ ^ 2 / (2 * ρTilde * (ζ - lam (ι - 1)))) :=
    ((contDiff_const.add ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).pow 2)).mul
      (contDiff_euclidean_norm_sq hgrad_q)).div_const _
  have h4 : ContDiff ℝ 1 (fun q : Q ↦ lam (ι - 1) * hPrev q.1) :=
    contDiff_const.mul ((hhPrev2.of_le (by norm_num)).comp contDiff_fst)
  have heq : (fun q : Q ↦
      iidobAugmentedBarrier f g h lam ι ρTilde ζ obsOmega q.1 q.2.1 q.2.2.1 q.2.2.2) =
      fun q ↦ ⟪gradient hPrev q.1, f q.1 + matMulVec (g q.1) q.2.1 + q.2.2.2⟫ -
        (1 + q.2.2.1 ^ 2) * ‖gradient hPrev q.1‖ ^ 2 / (2 * ρTilde * (ζ - lam (ι - 1))) -
        ρTilde * obsOmega + lam (ι - 1) * hPrev q.1 := by
    funext q; rw [iidobAugmentedBarrier_def]
  rw [heq]
  exact ((h1.sub h2).sub contDiff_const).add h4

/-- Four-variable chain rule for `iidobAugmentedBarrier` along `HasDerivWithinAt` trajectories
on `Set.Ici 0`. -/
theorem hasDerivWithinAt_iidobAugmentedBarrier_comp {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (lam : ℕ → ℝ) {ι : ℕ}
    (hι : 1 ≤ ι) (hf : ContDiff ℝ (ι : ℕ∞ω) f) (hg : ContDiff ℝ 1 g)
    (hh : ContDiff ℝ ((ι + 1 : ℕ) : ℕ∞ω) h) (ρTilde ζ obsOmega : ℝ)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {x' : EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} {u' : EuclideanSpace ℝ (Fin m)}
    {r : ℝ → ℝ} {r' : ℝ}
    {dHatF : ℝ → EuclideanSpace ℝ (Fin n)} {dHatF' : EuclideanSpace ℝ (Fin n)}
    {s : Set ℝ} {t : ℝ}
    (hx : HasDerivWithinAt x x' s t) (hu : HasDerivWithinAt u u' s t)
    (hr : HasDerivWithinAt r r' s t) (hd : HasDerivWithinAt dHatF dHatF' s t) :
    HasDerivWithinAt
      (fun τ ↦ iidobAugmentedBarrier f g h lam ι ρTilde ζ obsOmega (x τ) (u τ) (r τ) (dHatF τ))
      (⟪iidobHGradX f g h lam ι ρTilde ζ obsOmega (x t) (u t) (r t) (dHatF t), x'⟫ +
        ⟪iidobHGradU f g h lam ι ρTilde ζ obsOmega (x t) (u t) (r t) (dHatF t), u'⟫ +
        iidobHDerivR f g h lam ι ρTilde ζ obsOmega (x t) (u t) (r t) (dHatF t) * r' +
        ⟪iidobHGradDHatF f g h lam ι ρTilde ζ obsOmega (x t) (u t) (r t) (dHatF t), dHatF'⟫)
      s t := by
  have hF := contDiff_iidobAugmentedBarrier lam hι hf hg hh ρTilde ζ obsOmega
  exact sc_hasDerivWithinAt_comp₄ ((hF.differentiable one_ne_zero) (x t, u t, r t, dHatF t))
    hx hu hr hd

end ExponentialCBFHierarchy

end Papers.arxiv_2309_06718
