module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiting Chen, Liliaokeawawa Cothren, Jorge
   Cortes, Emiliano Dall'Anese, "Online Regulation of Dynamical Systems to Solutions of
   Constrained Optimization Problems", arXiv:2311.18020 (v2), https://arxiv.org/abs/2311.18020.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_18020.Defs
public import PaperLib.Analysis.ODE.LocalStability

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Steady-State Controller Jacobian, Hurwitz Stability, and Lyapunov Bounds (`arXiv:2311.18020v2`)

Differentiability, Hurwitz stability, continuous-time Lyapunov quadratic form, quadratic Taylor
remainder bound, and trajectory differential inequality for the steady-state approximate projected
gradient controller $u \mapsto F_\beta(h(u, w), u)$ at a regular local minimizer $u^*$ from
Section III-B and Section IV-(d) of Chen, Cothren, Cortés, and Dall'Anese (`arXiv:2311.18020v2`):

1. **Differentiability and Hurwitz stability of $E$
   (`exists_steadyStateController_fderiv_isHurwitzStable`)**:
   Under Assumption 4 (`HasOptimizerRegularity`), applying the implicit function theorem to the
   active-set KKT system of the quadratic program defining $F_\beta(h(u, w), u)$ at $u^*$ shows
   that $u \mapsto F_\beta(h(u, w), u)$ is $C^1$ near $u^*$ with Jacobian
   $E = \left.\frac{\partial F_\beta(h(u, w), u)}{\partial u}\right|_{u = u^*}$ satisfying
   $D_u g_k(u^*)(E v) = -\beta\, D_u g_k(u^*)(v)$ on active constraints and
   $\langle v, E y \rangle = -\nabla^2_{uu}\mathcal{L}(u^*, \lambda^*)(v, y)$ on the active
   constraint kernel, whence every complex eigenvalue of $E$ has strictly negative real part
   (`ContinuousLinearMap.IsHurwitzStable`).
2. **Continuous-time Lyapunov form and Taylor remainder (`ControllerLyapunovData`,
   `exists_controllerLyapunovData`)**:
   Constructs $V_\kappa(u) = \kappa (u - u^*)^\top P (u - u^*)$ via
   `ContinuousLinearMap.lyapunovQuadratic` satisfying the continuous-time Lyapunov equation
   $P E + E^\top P = -\kappa I$, quadratic sandwich bounds with positive constants
   $0 < e_1 \le e_2$, and the quadratic Taylor remainder bound
   $\|F_\beta(h(u, w), u) - E(u - u^*)\| \le L \|u - u^*\|^2$ on $\mathcal{B}_{n_u}(u^*, \delta)$.
3. **Closed-loop controller Lyapunov derivative bound (`sMin`, `deriv_controllerLyapunov_le`)**:
   Establishes the decay threshold $s_{\min}$ and the trajectory differential inequality Eq. (517)
   for $\frac{d}{dt}\big(\frac{1}{\eta} V_\kappa(u(t))\big)$ along closed-loop trajectories.

## Main declarations

* `Papers.«arxiv-2311.18020».exists_steadyStateController_fderiv_isHurwitzStable`
* `Papers.«arxiv-2311.18020».ControllerLyapunovData`
* `Papers.«arxiv-2311.18020».ControllerLyapunovData.V`
* `Papers.«arxiv-2311.18020».exists_controllerLyapunovData`
* `Papers.«arxiv-2311.18020».sMin`
* `Papers.«arxiv-2311.18020».deriv_controllerLyapunov_le`

## Source correspondence

* `main_final.tex` (lines 357–363 and 487–519):
  - Jacobian $E = \left.\frac{\partial F_\beta(h(u, w), u)}{\partial u}\right|_{u = u^*}$ and
    Hurwitz stability (citing Allibhoy & Cortés 2024 Lemma 5.11 and Theorem 5.6(iii)):
    `exists_steadyStateController_fderiv_isHurwitzStable`.
  - Continuous-time Lyapunov equation $PE + E^\top P = -\kappa I$, quadratic bounds
    $\frac{\kappa}{2 e_2}\|u - u^*\|^2 \le V(u) \le \frac{\kappa}{2 e_1}\|u - u^*\|^2$, and
    Taylor remainder $\|\hat{g}(u)\| \le L \|u - u^*\|^2$: `ControllerLyapunovData`,
    `exists_controllerLyapunovData`.
  - Decay threshold $s_{\min}$ (lines 360–362): `sMin`.
  - Trajectory differential inequality Eq. (517) (`\label{bound-for-Vdot}`):
    `deriv_controllerLyapunov_le`.
  - Note on spectral bounds and $C^3$ regularity: `ControllerLyapunovData` exposes valid positive
    constants $0 < e_1 \le e_2$ satisfying the quadratic and bilinear Lyapunov inequalities in
    Eq. (492)–(517) even when $E$ is non-normal, and `exists_controllerLyapunovData` requires
    local $C^3$ regularity (`ContDiffAt ℝ 3`) at $u^*$ for the quadratic Taylor remainder bound.
    See `README.md#formalization-notes`.
-/

public section

open Filter Metric Set Topology
open scoped InnerProductSpace Matrix NNReal ContDiff

namespace Papers.arxiv_2311_18020

/-! ### 1. KKT / CBF Constraint Bridge and Positive Definiteness of Lagrangian Second Derivative -/

section KKTBridge

variable {n n_u n_w p m : ℕ} {plant : PlantModel n n_u n_w}

private lemma h_hasFDerivAt_of_mem_U (ss : HasSteadyStateMap plant)
    (w : EuclideanSpace ℝ (Fin n_w)) {u : EuclideanSpace ℝ (Fin n_u)} (hu : u ∈ plant.U) :
    HasFDerivAt (fun v ↦ ss.h v w) (jacobianH ss u) u := by
  have heq : (fun v ↦ ss.h v w) = fun v ↦ ss.hu v + ss.hw w :=
    funext fun v ↦ ss.h_eq_add v w
  rw [heq]
  have hdiff : DifferentiableAt ℝ ss.hu u :=
    (ss.contDiffOn_hu u hu).differentiableWithinAt one_ne_zero |>.differentiableAt
      (plant.isOpen_U.mem_nhds hu)
  exact hdiff.hasFDerivAt.add_const (ss.hw w)

private lemma fderiv_ineqCon_inl (ss : HasSteadyStateMap plant) (prob : ControlProblem n n_u p m)
    (w : EuclideanSpace ℝ (Fin n_w)) {u : EuclideanSpace ℝ (Fin n_u)} (hu : u ∈ plant.U)
    (j : Fin p) (θ : EuclideanSpace ℝ (Fin n_u)) :
    fderiv ℝ ((targetNonlinearProgram ss prob w).ineqCon (Sum.inl j)) u θ =
      -fderiv ℝ prob.ℓ (ss.h u w) (jacobianH ss u θ) j := by
  have hℓ : HasFDerivAt prob.ℓ (fderiv ℝ prob.ℓ (ss.h u w)) (ss.h u w) :=
    (prob.contDiff_ℓ.differentiable one_ne_zero (ss.h u w)).hasFDerivAt
  have hh := h_hasFDerivAt_of_mem_U ss w hu
  have hcomp : HasFDerivAt (fun v ↦ prob.ℓ (ss.h v w))
      ((fderiv ℝ prob.ℓ (ss.h u w)).comp (jacobianH ss u)) u := hℓ.comp u hh
  let projJ : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ := (EuclideanSpace.proj j).toContinuousLinearMap
  have hproj : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin p) ↦ projJ x)
      projJ (prob.ℓ (ss.h u w)) := projJ.hasFDerivAt
  have hneg : HasFDerivAt (fun v ↦ -projJ (prob.ℓ (ss.h v w)))
      (-(projJ.comp ((fderiv ℝ prob.ℓ (ss.h u w)).comp (jacobianH ss u)))) u :=
    (hproj.comp u hcomp).neg
  change fderiv ℝ (fun v ↦ -projJ (prob.ℓ (ss.h v w))) u θ = _
  rw [hneg.fderiv]
  rfl

private lemma fderiv_ineqCon_inr (ss : HasSteadyStateMap plant) (prob : ControlProblem n n_u p m)
    (w : EuclideanSpace ℝ (Fin n_w)) (u : EuclideanSpace ℝ (Fin n_u))
    (i : Fin m) (θ : EuclideanSpace ℝ (Fin n_u)) :
    fderiv ℝ ((targetNonlinearProgram ss prob w).ineqCon (Sum.inr i)) u θ =
      -fderiv ℝ prob.γ u θ i := by
  have hγ : HasFDerivAt prob.γ (fderiv ℝ prob.γ u) u :=
    (prob.contDiff_γ.differentiable one_ne_zero u).hasFDerivAt
  let projI : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := (EuclideanSpace.proj i).toContinuousLinearMap
  have hproj : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin m) ↦ projI x)
      projI (prob.γ u) := projI.hasFDerivAt
  have hneg : HasFDerivAt (fun v ↦ -projI (prob.γ v))
      (-(projI.comp (fderiv ℝ prob.γ u))) u :=
    (hproj.comp u hγ).neg
  change fderiv ℝ (fun v ↦ -projI (prob.γ v)) u θ = _
  rw [hneg.fderiv]
  rfl

private lemma mem_cbfConstraintSet_iff_ineqCon (ss : HasSteadyStateMap plant)
    (prob : ControlProblem n n_u p m) (β : ℝ) (w : EuclideanSpace ℝ (Fin n_w))
    {u : EuclideanSpace ℝ (Fin n_u)} (hu : u ∈ plant.U) (θ : EuclideanSpace ℝ (Fin n_u)) :
    θ ∈ cbfConstraintSet ss prob β (ss.h u w) u ↔
      ∀ k : Fin p ⊕ Fin m,
        0 ≤ fderiv ℝ ((targetNonlinearProgram ss prob w).ineqCon k) u θ +
          β * (targetNonlinearProgram ss prob w).ineqCon k u := by
  change ((∀ j : Fin p,
        fderiv ℝ prob.ℓ (ss.h u w) (jacobianH ss u θ) j ≤ -β * prob.ℓ (ss.h u w) j) ∧
      (∀ i : Fin m, fderiv ℝ prob.γ u θ i ≤ -β * prob.γ u i)) ↔ _
  simp only [Sum.forall]
  refine and_congr ?_ ?_
  · refine forall_congr' fun j ↦ ?_
    rw [fderiv_ineqCon_inl ss prob w hu j θ]
    change fderiv ℝ prob.ℓ (ss.h u w) (jacobianH ss u θ) j ≤ -β * prob.ℓ (ss.h u w) j ↔
      0 ≤ -fderiv ℝ prob.ℓ (ss.h u w) (jacobianH ss u θ) j + β * -(prob.ℓ (ss.h u w) j)
    constructor <;> intro h <;> linarith
  · refine forall_congr' fun i ↦ ?_
    rw [fderiv_ineqCon_inr ss prob w u i θ]
    change fderiv ℝ prob.γ u θ i ≤ -β * prob.γ u i ↔
      0 ≤ -fderiv ℝ prob.γ u θ i + β * -(prob.γ u i)
    constructor <;> intro h <;> linarith

private lemma nominalDescentDir_eq_neg_gradient (ss : HasSteadyStateMap plant)
    (prob : ControlProblem n n_u p m) (w : EuclideanSpace ℝ (Fin n_w))
    {u : EuclideanSpace ℝ (Fin n_u)} (hu : u ∈ plant.U) :
    nominalDescentDir ss prob (ss.h u w) u =
      -gradient (targetNonlinearProgram ss prob w).obj u := by
  apply ext_inner_right ℝ
  intro v
  change ⟪-(gradient prob.φ u +
      (ContinuousLinearMap.adjoint (jacobianH ss u)) (gradient prob.ψ (ss.h u w))), v⟫_ℝ = _
  rw [inner_neg_left, inner_neg_left, neg_inj, inner_add_left,
    ContinuousLinearMap.adjoint_inner_left]
  have hφ : ⟪gradient prob.φ u, v⟫_ℝ = fderiv ℝ prob.φ u v := by
    change InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n_u)) (gradient prob.φ u) v = _
    simp [gradient]
  have hψ : ⟪gradient prob.ψ (ss.h u w), jacobianH ss u v⟫_ℝ =
      fderiv ℝ prob.ψ (ss.h u w) (jacobianH ss u v) := by
    change InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient prob.ψ (ss.h u w)) _ = _
    simp [gradient]
  have hobj : ⟪gradient (targetNonlinearProgram ss prob w).obj u, v⟫_ℝ =
      fderiv ℝ (targetNonlinearProgram ss prob w).obj u v := by
    change InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n_u))
      (gradient (targetNonlinearProgram ss prob w).obj u) v = _
    simp [gradient]
  have hφ_diff : DifferentiableAt ℝ prob.φ u :=
    (prob.contDiff_φ.differentiable one_ne_zero).differentiableAt
  have hψ_comp : HasFDerivAt (fun z ↦ prob.ψ (ss.h z w))
      ((fderiv ℝ prob.ψ (ss.h u w)).comp (jacobianH ss u)) u :=
    ((prob.contDiff_ψ.differentiable one_ne_zero (ss.h u w)).hasFDerivAt).comp u
      (h_hasFDerivAt_of_mem_U ss w hu)
  have hobj_fderiv : fderiv ℝ (targetNonlinearProgram ss prob w).obj u =
      fderiv ℝ prob.φ u + (fderiv ℝ prob.ψ (ss.h u w)).comp (jacobianH ss u) :=
    (hφ_diff.hasFDerivAt.add hψ_comp).fderiv
  rw [hφ, hψ, hobj, hobj_fderiv, add_apply, ContinuousLinearMap.comp_apply]

private lemma lagrangianSecondDeriv_pos {ss : HasSteadyStateMap plant}
    {prob : ControlProblem n n_u p m} {w : EuclideanSpace ℝ (Fin n_w)}
    {uStar : EuclideanSpace ℝ (Fin n_u)} (opt : HasOptimizerRegularity ss prob w uStar)
    {lam : Fin p ⊕ Fin m → ℝ}
    (hkkt : (targetNonlinearProgram ss prob w).IsKKTPoint uStar Empty.elim lam)
    {v : EuclideanSpace ℝ (Fin n_u)} (hv : v ≠ 0) :
    0 < (targetNonlinearProgram ss prob w).lagrangianSecondDeriv uStar Empty.elim lam v v := by
  let P := targetNonlinearProgram ss prob w
  obtain ⟨hφ2, hψ2, hℓ2, hγ2⟩ := opt.contDiffAt_two
  have hobj2 : ContDiffAt ℝ 2 P.obj uStar := hφ2.add hψ2
  have hineq2 : ∀ k : Fin p ⊕ Fin m, ContDiffAt ℝ 2 (P.ineqCon k) uStar := fun k ↦
    match k with
    | Sum.inl j => (hℓ2 j).neg
    | Sum.inr i => (hγ2 i).neg
  rw [P.lagrangianSecondDeriv_eq_sub Empty.elim lam hobj2 (fun i ↦ Empty.elim i) hineq2]
  simp only [Fintype.sum_empty, sub_zero, sub_apply, sum_apply, smul_apply, smul_eq_mul]
  have hfderiv_obj : fderiv ℝ (fderiv ℝ P.obj) uStar =
      fderiv ℝ (fderiv ℝ prob.φ) uStar +
        fderiv ℝ (fderiv ℝ (fun u ↦ prob.ψ (ss.h u w))) uStar := by
    have heq : fderiv ℝ P.obj =ᶠ[𝓝 uStar]
        fun u ↦ fderiv ℝ prob.φ u + fderiv ℝ (fun z ↦ prob.ψ (ss.h z w)) u := by
      filter_upwards
        [(hφ2.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num),
         (hψ2.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num)]
        with u hu1 hu2
      exact (hu1.hasFDerivAt.add hu2.hasFDerivAt).fderiv
    rw [heq.fderiv_eq]
    have hd1 : DifferentiableAt ℝ (fderiv ℝ prob.φ) uStar :=
      ((hφ2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    have hd2 : DifferentiableAt ℝ (fderiv ℝ (fun z ↦ prob.ψ (ss.h z w))) uStar :=
      ((hψ2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    exact (hd1.hasFDerivAt.add hd2.hasFDerivAt).fderiv
  have hfderiv_neg : ∀ (g : EuclideanSpace ℝ (Fin n_u) → ℝ),
      ContDiffAt ℝ 2 g uStar →
      fderiv ℝ (fderiv ℝ (fun u ↦ -g u)) uStar = -fderiv ℝ (fderiv ℝ g) uStar := fun g hg2 ↦ by
    have heq : fderiv ℝ (fun u ↦ -g u) =ᶠ[𝓝 uStar] fun u ↦ -fderiv ℝ g u := by
      filter_upwards
        [(hg2.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num)]
        with u hu
      exact hu.hasFDerivAt.neg.fderiv
    rw [heq.fderiv_eq]
    have hd : DifferentiableAt ℝ (fderiv ℝ g) uStar :=
      ((hg2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    exact hd.hasFDerivAt.neg.fderiv
  rw [hfderiv_obj, add_apply, add_apply]
  have hφ_pos : 0 < fderiv ℝ (fderiv ℝ prob.φ) uStar v v := by
    rw [Optimization.fderiv_fderiv_eq_dotProduct_mulVec]
    have hv_ne : v.ofLp ≠ 0 := fun h0 ↦ hv (by ext k; exact congr_fun h0 k)
    exact opt.hessian_φ_posDef.dotProduct_mulVec_pos hv_ne
  obtain ⟨_, hψ_psd, hℓ_psd, hγ_psd⟩ := opt.hessians_posSemidef
  have hψ_nonneg : 0 ≤ fderiv ℝ (fderiv ℝ (fun u ↦ prob.ψ (ss.h u w))) uStar v v := by
    rw [Optimization.fderiv_fderiv_eq_dotProduct_mulVec]
    have h := hψ_psd.dotProduct_mulVec_nonneg v.ofLp
    rwa [star_trivial] at h
  have hlam_nonneg : ∀ k : Fin p ⊕ Fin m, 0 ≤ lam k := ((P.isKKTPoint_iff _ _ _).1 hkkt).2.1
  have hsum_nonpos :
      ∑ k : Fin p ⊕ Fin m, lam k * fderiv ℝ (fderiv ℝ (P.ineqCon k)) uStar v v ≤ 0 := by
    refine Finset.sum_nonpos fun k _ ↦ ?_
    cases k with
    | inl j =>
      change lam (Sum.inl j) *
        fderiv ℝ (fderiv ℝ (fun u ↦ -(prob.ℓ (ss.h u w) j))) uStar v v ≤ 0
      rw [hfderiv_neg _ (hℓ2 j), neg_apply, neg_apply,
        Optimization.fderiv_fderiv_eq_dotProduct_mulVec]
      have hnonneg := (hℓ_psd j).dotProduct_mulVec_nonneg v.ofLp
      rw [star_trivial] at hnonneg
      nlinarith [hlam_nonneg (Sum.inl j)]
    | inr i =>
      change lam (Sum.inr i) * fderiv ℝ (fderiv ℝ (fun u ↦ -(prob.γ u i))) uStar v v ≤ 0
      rw [hfderiv_neg _ (hγ2 i), neg_apply, neg_apply,
        Optimization.fderiv_fderiv_eq_dotProduct_mulVec]
      have hnonneg := (hγ_psd i).dotProduct_mulVec_nonneg v.ofLp
      rw [star_trivial] at hnonneg
      nlinarith [hlam_nonneg (Sum.inr i)]
  linarith

end KKTBridge

/-! ### 2. Active-Set KKT Implicit Function System and Local Representation of $F_\beta$ -/

section ActiveSetImplicit

variable {n n_u n_w p m : ℕ} {plant : PlantModel n n_u n_w}

private lemma one_le_sub_one_of_two_le {r : WithTop ℕ∞} (hr : 2 ≤ r) : 1 ≤ r - 1 := by
  cases r with
  | top => exact le_top
  | coe a =>
    cases a with
    | top => exact WithTop.coe_le_coe.mpr le_top
    | coe k =>
      have hk : 2 ≤ k := ENat.natCast_le_natCast.mp (WithTop.coe_le_coe.mp hr)
      have hsub : 1 ≤ k - 1 := by omega
      exact_mod_cast hsub

private lemma sub_one_ne_zero_of_two_le {r : WithTop ℕ∞} (hr : 2 ≤ r) : r - 1 ≠ 0 := by
  have h1 := one_le_sub_one_of_two_le hr
  intro h0
  rw [h0] at h1
  norm_num at h1

private lemma sub_one_le_of_two_le {r : WithTop ℕ∞} (hr : 2 ≤ r) : r - 1 ≤ r := by
  cases r with
  | top => exact le_top
  | coe a =>
    cases a with
    | top => exact WithTop.coe_le_coe.mpr le_top
    | coe k =>
      have hsub : k - 1 ≤ k := by omega
      exact_mod_cast hsub

private lemma sub_one_add_one_le_of_two_le {r : WithTop ℕ∞} (hr : 2 ≤ r) : r - 1 + 1 ≤ r := by
  cases r with
  | top => exact le_top
  | coe a =>
    cases a with
    | top => exact WithTop.coe_le_coe.mpr le_top
    | coe k =>
      have hk : 2 ≤ k := ENat.natCast_le_natCast.mp (WithTop.coe_le_coe.mp hr)
      have hsub : k - 1 + 1 ≤ k := by omega
      exact_mod_cast hsub

private lemma two_sub_one_withTop : (2 : WithTop ℕ∞) - 1 = 1 := rfl

private lemma three_sub_one_withTop : (3 : WithTop ℕ∞) - 1 = 2 := rfl

private lemma inner_gradient_eq_fderiv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (g : E → ℝ) (x v : E) :
    ⟪gradient g x, v⟫_ℝ = fderiv ℝ g x v := by
  change InnerProductSpace.toDual ℝ E (gradient g x) v = fderiv ℝ g x v
  simp [gradient]

private lemma inner_fderiv_gradient_eq_fderiv_fderiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E] {g : E → ℝ} {x : E}
    (hd : DifferentiableAt ℝ (fderiv ℝ g) x) (v y : E) :
    ⟪v, fderiv ℝ (gradient g) x y⟫_ℝ = fderiv ℝ (fderiv ℝ g) x y v := by
  let toDualInv := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap
  have hgrad : gradient g = toDualInv ∘ fderiv ℝ g := by ext z; rfl
  rw [hgrad, (toDualInv.hasFDerivAt.comp x hd.hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply, real_inner_comm]
  exact InnerProductSpace.toDual_symm_apply (x := v) (y := fderiv ℝ (fderiv ℝ g) x y)

private lemma activeSetKKT_partial_bijective {ι : Type*} [Fintype ι]
    {g : ι → EuclideanSpace ℝ (Fin n_u)} (hli : LinearIndependent ℝ g) :
    Function.Bijective
      (fun p : EuclideanSpace ℝ (Fin n_u) × (ι → ℝ) ↦
        (p.1 - ∑ k : ι, p.2 k • g k, fun k : ι ↦ ⟪g k, p.1⟫_ℝ)) := by
  let M : (EuclideanSpace ℝ (Fin n_u) × (ι → ℝ)) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin n_u) × (ι → ℝ)) :=
    { toFun := fun p ↦ (p.1 - ∑ k : ι, p.2 k • g k, fun k : ι ↦ ⟪g k, p.1⟫_ℝ)
      map_add' := fun p q ↦ by
        ext
        · simp [Finset.sum_add_distrib, add_smul]; abel
        · simp [inner_add_right]
      map_smul' := fun c p ↦ by
        ext
        · simp [Finset.smul_sum, smul_sub, smul_smul]
        · simp [inner_smul_right] }
  have hinj : Function.Injective M := by
    rw [injective_iff_map_eq_zero]
    intro ⟨δθ, δμ⟩ hzero
    have h1 : δθ = ∑ k : ι, δμ k • g k := sub_eq_zero.mp (congr_arg Prod.fst hzero)
    have h2 : ∀ k : ι, ⟪g k, δθ⟫_ℝ = 0 := fun k ↦ congr_fun (congr_arg Prod.snd hzero) k
    have hθ_norm : ⟪δθ, δθ⟫_ℝ = 0 := by
      calc ⟪δθ, δθ⟫_ℝ = ⟪∑ k : ι, δμ k • g k, δθ⟫_ℝ := by rw [h1]
        _ = ∑ k : ι, δμ k * ⟪g k, δθ⟫_ℝ := by
          rw [sum_inner]
          exact Finset.sum_congr rfl fun k _ ↦ real_inner_smul_left _ _ _
        _ = 0 := Finset.sum_eq_zero fun k _ ↦ by rw [h2 k, mul_zero]
    have hθ0 : δθ = 0 := inner_self_eq_zero.mp hθ_norm
    have hsum0 : ∑ k : ι, δμ k • g k = 0 := by rw [← h1, hθ0]
    have hμ0 : δμ = 0 := funext fun k ↦ Fintype.linearIndependent_iff.mp hli δμ hsum0 k
    exact Prod.ext hθ0 hμ0
  exact (LinearEquiv.ofInjectiveEndo M hinj).bijective

private lemma exists_local_kkt_solution_of_contDiffAt {ss : HasSteadyStateMap plant}
    {prob : ControlProblem n n_u p m} {β : ℝ} {w : EuclideanSpace ℝ (Fin n_w)}
    {uStar : EuclideanSpace ℝ (Fin n_u)} (opt : HasOptimizerRegularity ss prob w uStar)
    (hβ : 0 < β) {lam : Fin p ⊕ Fin m → ℝ}
    (hkkt : (targetNonlinearProgram ss prob w).IsKKTPoint uStar Empty.elim lam)
    (hlicq : (targetNonlinearProgram ss prob w).HasLICQ uStar)
    (hsc : (targetNonlinearProgram ss prob w).HasStrictComplementarity uStar lam)
    {r : WithTop ℕ∞} (hr : 2 ≤ r)
    (hcd : ContDiffAt ℝ r prob.φ uStar ∧
      ContDiffAt ℝ r (fun u ↦ prob.ψ (ss.h u w)) uStar ∧
      (∀ j : Fin p, ContDiffAt ℝ r (fun u ↦ prob.ℓ (ss.h u w) j) uStar) ∧
      (∀ i : Fin m, ContDiffAt ℝ r (fun u ↦ prob.γ u i) uStar)) :
    ∃ θ : EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_u),
      ContDiffAt ℝ (r - 1) θ uStar ∧
      θ uStar = 0 ∧
      (∀ᶠ u in 𝓝 uStar, safeGradientController ss prob β (ss.h u w) u = θ u) ∧
      (∀ k ∈ (targetNonlinearProgram ss prob w).activeSet uStar,
        ∀ v : EuclideanSpace ℝ (Fin n_u),
          fderiv ℝ ((targetNonlinearProgram ss prob w).ineqCon k) uStar (fderiv ℝ θ uStar v) =
            -β * fderiv ℝ ((targetNonlinearProgram ss prob w).ineqCon k) uStar v) ∧
      (∀ v ∈ (targetNonlinearProgram ss prob w).activeKernel uStar,
        ∀ y ∈ (targetNonlinearProgram ss prob w).activeKernel uStar,
          inner ℝ v (fderiv ℝ θ uStar y) =
            -(targetNonlinearProgram ss prob w).lagrangianSecondDeriv
              uStar Empty.elim lam v y) := by
  classical
  let U := EuclideanSpace ℝ (Fin n_u)
  let P := targetNonlinearProgram ss prob w
  let A := P.activeSet uStar
  let V := U × (A → ℝ)
  let toDualInv := (InnerProductSpace.toDual ℝ U).symm.toContinuousLinearMap
  have hobj_cd : ContDiffAt ℝ r P.obj uStar := hcd.1.add hcd.2.1
  have hineq_cd : ∀ k : Fin p ⊕ Fin m, ContDiffAt ℝ r (P.ineqCon k) uStar := fun k ↦
    match k with
    | Sum.inl j => (hcd.2.2.1 j).neg
    | Sum.inr i => (hcd.2.2.2 i).neg
  have hr1_ne : r - 1 ≠ 0 := sub_one_ne_zero_of_two_le hr
  have hr1_le : r - 1 ≤ r := sub_one_le_of_two_le hr
  have hr1_add : r - 1 + 1 ≤ r := sub_one_add_one_le_of_two_le hr
  have hfderiv_obj_cd : ContDiffAt ℝ (r - 1) (fderiv ℝ P.obj) uStar :=
    hobj_cd.fderiv_right (m := r - 1) hr1_add
  have hgrad_obj_cd : ContDiffAt ℝ (r - 1) (gradient P.obj) uStar :=
    toDualInv.contDiff.contDiffAt.comp uStar hfderiv_obj_cd
  have hfderiv_ineq_cd : ∀ k : Fin p ⊕ Fin m, ContDiffAt ℝ (r - 1) (fderiv ℝ (P.ineqCon k)) uStar :=
    fun k ↦ (hineq_cd k).fderiv_right (m := r - 1) hr1_add
  have hgrad_ineq_cd : ∀ k : Fin p ⊕ Fin m, ContDiffAt ℝ (r - 1) (gradient (P.ineqCon k)) uStar :=
    fun k ↦ toDualInv.contDiff.contDiffAt.comp uStar (hfderiv_ineq_cd k)
  let Φ : U × V → V := fun q ↦
    (q.2.1 + gradient P.obj q.1 - ∑ k : A, q.2.2 k • gradient (P.ineqCon k.1) q.1,
     fun k : A ↦ fderiv ℝ (P.ineqCon k.1) q.1 q.2.1 + β * P.ineqCon k.1 q.1)
  let p₀ : U × V := (uStar, (0, fun k : A ↦ lam k.1))
  have hΦ_p₀ : Φ p₀ = (0, 0) := by
    ext1
    · change 0 + gradient P.obj uStar - ∑ k : A, lam k.1 • gradient (P.ineqCon k.1) uStar = 0
      have hstat := ((P.isKKTPoint_iff_gradient _ _ _).1 hkkt).2.2.2
      simp only [Fintype.sum_empty, sub_zero] at hstat
      have hsum_eq : ∑ k : A, lam k.1 • gradient (P.ineqCon k.1) uStar =
          ∑ k : Fin p ⊕ Fin m, lam k • gradient (P.ineqCon k) uStar := by
        rw [← Finset.sum_subtype (Finset.univ.filter (fun k ↦ k ∈ P.activeSet uStar))
          (fun k ↦ by simp [A]) (fun k ↦ lam k • gradient (P.ineqCon k) uStar)]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk_not ↦ ?_
        have hkA : k ∉ P.activeSet uStar := by simpa using hk_not
        rw [hkkt.lam_eq_zero_of_not_mem_activeSet hkA, zero_smul]
      rw [zero_add, hsum_eq, hstat]
    · ext k
      change fderiv ℝ (P.ineqCon k.1) uStar 0 + β * P.ineqCon k.1 uStar = 0
      rw [map_zero, (P.mem_activeSet_iff.1 k.2), mul_zero, add_zero]
  have hΦ_cd : ContDiffAt ℝ (r - 1) Φ p₀ := by
    refine ContDiffAt.prodMk ?_ ?_
    · refine (contDiffAt_snd.fst.add (hgrad_obj_cd.comp p₀ contDiffAt_fst)).sub ?_
      refine ContDiffAt.sum fun k _ ↦ ?_
      exact (contDiffAt_pi.1 contDiffAt_snd.snd k).smul
        ((hgrad_ineq_cd k.1).comp p₀ contDiffAt_fst)
    · refine contDiffAt_pi.2 fun k ↦ ?_
      refine ((hfderiv_ineq_cd k.1).comp p₀ contDiffAt_fst).clm_apply contDiffAt_snd.fst |>.add ?_
      exact contDiffAt_const.mul (((hineq_cd k.1).of_le hr1_le).comp p₀ contDiffAt_fst)
  let L_lag : U → ℝ := fun y ↦ P.lagrangian y Empty.elim lam
  have hL_lag_cd2 : ContDiffAt ℝ 2 L_lag uStar :=
    P.contDiffAt_lagrangian Empty.elim lam (hobj_cd.of_le hr) (fun i ↦ Empty.elim i)
      (fun k ↦ (hineq_cd k).of_le hr)
  have hd_grad_obj : HasFDerivAt (gradient P.obj) (fderiv ℝ (gradient P.obj) uStar) uStar :=
    (hgrad_obj_cd.differentiableAt hr1_ne).hasFDerivAt
  have hd_ineq : ∀ k : Fin p ⊕ Fin m,
      HasFDerivAt (P.ineqCon k) (fderiv ℝ (P.ineqCon k) uStar) uStar := fun k ↦
    ((hineq_cd k).of_le hr).differentiableAt (by norm_num) |>.hasFDerivAt
  have hd_fderiv_ineq : ∀ k : Fin p ⊕ Fin m,
      HasFDerivAt (fderiv ℝ (P.ineqCon k)) (fderiv ℝ (fderiv ℝ (P.ineqCon k)) uStar) uStar :=
    fun k ↦ (hfderiv_ineq_cd k).differentiableAt hr1_ne |>.hasFDerivAt
  have hd_grad_ineq : ∀ k : Fin p ⊕ Fin m,
      HasFDerivAt (gradient (P.ineqCon k)) (fderiv ℝ (gradient (P.ineqCon k)) uStar) uStar :=
    fun k ↦ (hgrad_ineq_cd k).differentiableAt hr1_ne |>.hasFDerivAt
  have hfderiv_grad_L : fderiv ℝ (gradient L_lag) uStar =
      fderiv ℝ (gradient P.obj) uStar -
        ∑ k : A, lam k.1 • fderiv ℝ (gradient (P.ineqCon k.1)) uStar := by
    have heq : gradient L_lag =ᶠ[𝓝 uStar]
        fun y ↦ gradient P.obj y - ∑ k : A, lam k.1 • gradient (P.ineqCon k.1) y := by
      filter_upwards [((hobj_cd.of_le hr).eventually (by norm_num)).mono
          fun _ h ↦ h.differentiableAt (by norm_num),
        Filter.eventually_all.2 fun k : Fin p ⊕ Fin m ↦
          (((hineq_cd k).of_le hr).eventually (by norm_num)).mono
            fun _ h ↦ h.differentiableAt (by norm_num)] with y hy_obj hy_ineq
      change gradient (fun z ↦ P.lagrangian z Empty.elim lam) y = _
      rw [P.gradient_lagrangian Empty.elim lam hy_obj (fun i ↦ Empty.elim i) hy_ineq]
      simp only [Fintype.sum_empty, sub_zero]
      congr 1
      symm
      rw [← Finset.sum_subtype (Finset.univ.filter (fun k ↦ k ∈ P.activeSet uStar))
        (fun k ↦ by simp [A]) (fun k ↦ lam k • gradient (P.ineqCon k) y)]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk_not ↦ ?_
      have hkA : k ∉ P.activeSet uStar := by simpa using hk_not
      rw [hkkt.lam_eq_zero_of_not_mem_activeSet hkA, zero_smul]
    rw [heq.fderiv_eq]
    exact (hd_grad_obj.sub (HasFDerivAt.fun_sum fun k _ ↦
      (hd_grad_ineq k.1).const_smul (lam k.1))).fderiv
  let DΦ₁ : U × V →L[ℝ] U :=
    (ContinuousLinearMap.fst ℝ U (A → ℝ)).comp (ContinuousLinearMap.snd ℝ U V) +
      (fderiv ℝ (gradient L_lag) uStar).comp (ContinuousLinearMap.fst ℝ U V) -
      ∑ k : A, ((ContinuousLinearMap.proj k).comp
        ((ContinuousLinearMap.snd ℝ U (A → ℝ)).comp (ContinuousLinearMap.snd ℝ U V))).smulRight
        (gradient (P.ineqCon k.1) uStar)
  let DΦ₂ : U × V →L[ℝ] (A → ℝ) :=
    ContinuousLinearMap.pi fun k : A ↦
      (fderiv ℝ (P.ineqCon k.1) uStar).comp
        ((ContinuousLinearMap.fst ℝ U (A → ℝ)).comp (ContinuousLinearMap.snd ℝ U V)) +
      β • ((fderiv ℝ (P.ineqCon k.1) uStar).comp (ContinuousLinearMap.fst ℝ U V))
  let DΦ : U × V →L[ℝ] V := DΦ₁.prod DΦ₂
  have hfst_p₀ : HasFDerivAt (fun q : U × V ↦ q.1) (ContinuousLinearMap.fst ℝ U V) p₀ :=
    (ContinuousLinearMap.fst ℝ U V).hasFDerivAt
  have hsnd_p₀ : HasFDerivAt (fun q : U × V ↦ q.2) (ContinuousLinearMap.snd ℝ U V) p₀ :=
    (ContinuousLinearMap.snd ℝ U V).hasFDerivAt
  have hΦ_fderiv : HasFDerivAt Φ DΦ p₀ := by
    refine HasFDerivAt.prodMk ?_ ?_
    · have h1 : HasFDerivAt (fun q : U × V ↦ q.2.1 + gradient P.obj q.1)
          ((ContinuousLinearMap.fst ℝ U (A → ℝ)).comp (ContinuousLinearMap.snd ℝ U V) +
            (fderiv ℝ (gradient P.obj) uStar).comp (ContinuousLinearMap.fst ℝ U V)) p₀ :=
        show HasFDerivAt (fun q : U × V ↦ q.2.1 + (gradient P.obj ∘ fun q : U × V ↦ q.1) q)
            _ p₀ from
          hsnd_p₀.fst.add (hd_grad_obj.comp p₀ hfst_p₀)
      have h2 : HasFDerivAt
          (fun q : U × V ↦ ∑ k : A, q.2.2 k • gradient (P.ineqCon k.1) q.1)
          (∑ k : A,
            (((ContinuousLinearMap.proj k).comp
              ((ContinuousLinearMap.snd ℝ U (A → ℝ)).comp
                (ContinuousLinearMap.snd ℝ U V))).smulRight
              (gradient (P.ineqCon k.1) uStar) +
              lam k.1 • ((fderiv ℝ (gradient (P.ineqCon k.1)) uStar).comp
                (ContinuousLinearMap.fst ℝ U V)))) p₀ := by
        refine HasFDerivAt.fun_sum fun k _ ↦ ?_
        have hproj : HasFDerivAt (fun q : U × V ↦ q.2.2 k)
            ((ContinuousLinearMap.proj k).comp
              ((ContinuousLinearMap.snd ℝ U (A → ℝ)).comp (ContinuousLinearMap.snd ℝ U V))) p₀ :=
          show HasFDerivAt
              (fun q : U × V ↦ ((ContinuousLinearMap.proj k) ∘ fun x : U × V ↦ x.2.2) q)
              _ p₀ from
            (ContinuousLinearMap.proj k).hasFDerivAt.comp p₀ hsnd_p₀.snd
        refine (hproj.smul ((hd_grad_ineq k.1).comp p₀ hfst_p₀)).congr_fderiv ?_
        refine ContinuousLinearMap.ext fun δq ↦ ?_
        change p₀.2.2 k • (fderiv ℝ (gradient (P.ineqCon k.1)) uStar δq.1) +
          (δq.2.2 k) • gradient (P.ineqCon k.1) uStar =
          (δq.2.2 k) • gradient (P.ineqCon k.1) uStar +
          lam k.1 • (fderiv ℝ (gradient (P.ineqCon k.1)) uStar δq.1)
        dsimp only [p₀]
        abel
      refine (h1.sub h2).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun δq ↦ ?_
      simp [DΦ₁, hfderiv_grad_L, Finset.sum_add_distrib]
      abel
    · refine hasFDerivAt_pi.2 fun k ↦ ?_
      have h1 : HasFDerivAt (fun q : U × V ↦ fderiv ℝ (P.ineqCon k.1) q.1 q.2.1)
          ((fderiv ℝ (P.ineqCon k.1) uStar).comp
            ((ContinuousLinearMap.fst ℝ U (A → ℝ)).comp (ContinuousLinearMap.snd ℝ U V))) p₀ := by
        have hclm := ((hd_fderiv_ineq k.1).comp p₀ hfst_p₀).clm_apply hsnd_p₀.fst
        refine hclm.congr_fderiv ?_
        refine ContinuousLinearMap.ext fun δq ↦ ?_
        change fderiv ℝ (P.ineqCon k.1) uStar δq.2.1 +
          (fderiv ℝ (fderiv ℝ (P.ineqCon k.1)) uStar δq.1) 0 =
          fderiv ℝ (P.ineqCon k.1) uStar δq.2.1
        simp
      have h2 : HasFDerivAt (fun q : U × V ↦ β * P.ineqCon k.1 q.1)
          (β • ((fderiv ℝ (P.ineqCon k.1) uStar).comp (ContinuousLinearMap.fst ℝ U V))) p₀ :=
        ((hd_ineq k.1).comp p₀ hfst_p₀).const_smul β
      exact h1.add h2
  let DΦ_v : V →L[ℝ] V := DΦ.comp (ContinuousLinearMap.inr ℝ U V)
  have hli_grad : LinearIndependent ℝ (fun k : A ↦ gradient (P.ineqCon k.1) uStar) := by
    have hli := (P.hasLICQ_iff_gradient uStar).1 hlicq
    exact hli.comp Sum.inr Sum.inr_injective
  have hDΦ_v_bij : Function.Bijective DΦ_v := by
    have heq : (DΦ_v : V → V) = fun δv : V ↦
        (δv.1 - ∑ k : A, δv.2 k • gradient (P.ineqCon k.1) uStar,
         fun k : A ↦ ⟪gradient (P.ineqCon k.1) uStar, δv.1⟫_ℝ) := by
      ext δv : 1
      refine Prod.ext ?_ (funext fun k ↦ ?_)
      · change DΦ₁ (0, δv) = δv.1 - ∑ k : A, δv.2 k • gradient (P.ineqCon k.1) uStar
        simp [DΦ₁]
      · change DΦ₂ (0, δv) k = ⟪gradient (P.ineqCon k.1) uStar, δv.1⟫_ℝ
        simp [DΦ₂]
    rw [heq]
    exact activeSetKKT_partial_bijective hli_grad
  let L_v : V ≃L[ℝ] V :=
    (LinearEquiv.ofBijective (DΦ_v : V →ₗ[ℝ] V) hDΦ_v_bij).toContinuousLinearEquiv
  have hL_v_coe : (L_v : V →L[ℝ] V) = DΦ_v := by
    ext <;> rfl
  let G : U × V → U × V := fun q ↦ (q.1, Φ q)
  let L_lin : (U × V) ≃ₗ[ℝ] (U × V) :=
    { toFun := fun δq ↦ (δq.1, DΦ δq)
      invFun := fun δr ↦ (δr.1, L_v.symm (δr.2 - DΦ (δr.1, 0)))
      map_add' := fun a b ↦ by simp
      map_smul' := fun c a ↦ by simp
      left_inv := fun ⟨δu, δv⟩ ↦ by
        ext1
        · rfl
        · have hsplit : DΦ (δu, δv) - DΦ (δu, 0) = DΦ_v δv := by
            have hadd : (δu, δv) = (δu, 0) + (0, δv) := by ext <;> simp
            conv_lhs => rw [hadd, map_add, add_sub_cancel_left]
            rfl
          simp [hsplit, ← hL_v_coe]
      right_inv := fun ⟨δu, δw⟩ ↦ by
        ext1
        · rfl
        · have hadd : (δu, L_v.symm (δw - DΦ (δu, 0))) =
              (δu, 0) + (0, L_v.symm (δw - DΦ (δu, 0))) := by ext <;> simp
          dsimp
          rw [hadd, map_add]
          change DΦ (δu, 0) + DΦ_v (L_v.symm (δw - DΦ (δu, 0))) = δw
          simp [← hL_v_coe] }
  let L : (U × V) ≃L[ℝ] (U × V) := L_lin.toContinuousLinearEquiv
  have hG_cd : ContDiffAt ℝ (r - 1) G p₀ := contDiffAt_fst.prodMk hΦ_cd
  have hG_fderiv : HasFDerivAt G (L : (U × V) →L[ℝ] (U × V)) p₀ :=
    hfst_p₀.prodMk hΦ_fderiv
  let inv := hG_cd.localInverse hG_fderiv hr1_ne
  have hGp₀ : G p₀ = (uStar, (0, 0)) := Prod.ext rfl hΦ_p₀
  have hinv_pt : inv (uStar, (0, 0)) = p₀ := by
    rw [← hGp₀]
    exact hG_cd.localInverse_apply_image hG_fderiv hr1_ne
  have hinv_cd : ContDiffAt ℝ (r - 1) inv (uStar, (0, 0)) := by
    rw [← hGp₀]
    exact hG_cd.to_localInverse hG_fderiv hr1_ne
  let θ : U → U := fun u ↦ (inv (u, (0, 0))).2.1
  let μ : U → (A → ℝ) := fun u ↦ (inv (u, (0, 0))).2.2
  have h_in_cd : ContDiffAt ℝ (r - 1) (fun u : U ↦ (u, ((0 : U), (0 : A → ℝ)))) uStar :=
    contDiffAt_id.prodMk contDiffAt_const
  have hinv_comp_cd : ContDiffAt ℝ (r - 1) (fun u : U ↦ inv (u, (0, 0))) uStar :=
    hinv_cd.comp uStar h_in_cd
  have hθ_cd : ContDiffAt ℝ (r - 1) θ uStar := hinv_comp_cd.snd.fst
  have hμ_cd : ContDiffAt ℝ (r - 1) μ uStar := hinv_comp_cd.snd.snd
  have hθ_uStar : θ uStar = 0 := by simp [θ, hinv_pt, p₀]
  have hμ_uStar : μ uStar = fun k : A ↦ lam k.1 := by simp [μ, hinv_pt, p₀]
  have hright_inv : ∀ᶠ u in 𝓝 uStar, G (inv (u, (0, 0))) = (u, (0, 0)) := by
    have h1 := (hG_cd.hasStrictFDerivAt hG_fderiv hr1_ne).eventually_right_inverse
    rw [hGp₀] at h1
    exact h_in_cd.continuousAt.tendsto.eventually h1
  have hΦ_eq_zero : ∀ᶠ u in 𝓝 uStar, Φ (u, (θ u, μ u)) = (0, 0) := by
    filter_upwards [hright_inv] with u hu
    have hfst : (inv (u, (0, 0))).1 = u := congr_arg Prod.fst hu
    have hsnd : Φ (inv (u, (0, 0))) = (0, 0) := congr_arg Prod.snd hu
    have hinv_eq : inv (u, (0, 0)) = (u, (θ u, μ u)) := by
      ext1
      · exact hfst
      · rfl
    rwa [← hinv_eq]
  have hμ_pos : ∀ᶠ u in 𝓝 uStar, ∀ k : A, 0 < μ u k := by
    refine Filter.eventually_all.2 fun k ↦ ?_
    have hcont : ContinuousAt (fun u ↦ μ u k) uStar :=
      (continuous_apply k).continuousAt.comp hμ_cd.continuousAt
    have hpos : 0 < μ uStar k := by
      rw [hμ_uStar]
      exact hsc k.1 k.2
    exact hcont.eventually (Ioi_mem_nhds hpos)
  have hinact_pos : ∀ᶠ u in 𝓝 uStar,
      ∀ j : Fin p ⊕ Fin m, j ∉ P.activeSet uStar →
        0 < fderiv ℝ (P.ineqCon j) u (θ u) + β * P.ineqCon j u := by
    refine Filter.eventually_all.2 fun j ↦ ?_
    by_cases hj : j ∈ P.activeSet uStar
    · exact Eventually.of_forall fun _ hnot ↦ absurd hj hnot
    · have hcont : ContinuousAt
          (fun u ↦ fderiv ℝ (P.ineqCon j) u (θ u) + β * P.ineqCon j u) uStar := by
        have h1 : ContinuousAt (fderiv ℝ (P.ineqCon j)) uStar :=
          (hfderiv_ineq_cd j).continuousAt
        have h2 : ContinuousAt θ uStar := hθ_cd.continuousAt
        have h3 : ContinuousAt (P.ineqCon j) uStar := ((hineq_cd j).of_le hr).continuousAt
        exact (h1.clm_apply h2).add (continuousAt_const.mul h3)
      have hfeas : P.IsFeasible uStar := ((P.isKKTPoint_iff _ _ _).1 hkkt).1
      have hpos : 0 < fderiv ℝ (P.ineqCon j) uStar (θ uStar) + β * P.ineqCon j uStar := by
        rw [hθ_uStar, map_zero, zero_add]
        exact mul_pos hβ (hfeas.ineqCon_pos_of_not_mem_activeSet hj)
      exact (hcont.eventually (Ioi_mem_nhds hpos)).mono fun _ h _ ↦ h
  have hctrl_eq : ∀ᶠ u in 𝓝 uStar,
      safeGradientController ss prob β (ss.h u w) u = θ u := by
    filter_upwards [plant.isOpen_U.mem_nhds (plant.Uc_subset_U opt.uStar_mem_Uc),
      hΦ_eq_zero, hμ_pos, hinact_pos] with u huU hΦu hμu hinactu
    have hθ_mem : θ u ∈ cbfConstraintSet ss prob β (ss.h u w) u := by
      rw [mem_cbfConstraintSet_iff_ineqCon ss prob β w huU]
      intro j
      by_cases hj : j ∈ P.activeSet uStar
      · have hact : fderiv ℝ (P.ineqCon j) u (θ u) + β * P.ineqCon j u = 0 :=
          congr_fun (congr_arg Prod.snd hΦu) ⟨j, hj⟩
        linarith
      · exact (hinactu j hj).le
    have hne_u : (cbfConstraintSet ss prob β (ss.h u w) u).Nonempty := ⟨θ u, hθ_mem⟩
    rw [safeGradientController_eq_hilbertProjection ss prob β hne_u]
    symm
    rw [GameTheory.eq_hilbertProjection_iff]
    refine ⟨hθ_mem, fun y hy ↦ ?_⟩
    rw [mem_cbfConstraintSet_iff_ineqCon ss prob β w huU] at hy
    have hstat_u : nominalDescentDir ss prob (ss.h u w) u - θ u =
        -∑ k : A, μ u k • gradient (P.ineqCon k.1) u := by
      rw [nominalDescentDir_eq_neg_gradient ss prob w huU]
      have h1 : θ u + gradient P.obj u - ∑ k : A, μ u k • gradient (P.ineqCon k.1) u = 0 :=
        congr_arg Prod.fst hΦu
      calc -gradient P.obj u - θ u
          = -(θ u + gradient P.obj u) := by abel
        _ = -∑ k : A, μ u k • gradient (P.ineqCon k.1) u := by
            congr 1; exact sub_eq_zero.mp h1
    rw [hstat_u, inner_neg_left, neg_nonpos, sum_inner]
    refine Finset.sum_nonneg fun k _ ↦ ?_
    rw [real_inner_smul_left]
    refine mul_nonneg (hμu k).le ?_
    rw [inner_gradient_eq_fderiv, map_sub, sub_nonneg]
    have hact : fderiv ℝ (P.ineqCon k.1) u (θ u) + β * P.ineqCon k.1 u = 0 :=
      congr_fun (congr_arg Prod.snd hΦu) k
    linarith [hy k.1]
  have hθ_diff : DifferentiableAt ℝ θ uStar := hθ_cd.differentiableAt hr1_ne
  have hμ_diff : DifferentiableAt ℝ μ uStar := hμ_cd.differentiableAt hr1_ne
  have hp₀_eq : (uStar, (θ uStar, μ uStar)) = p₀ :=
    Prod.ext rfl (Prod.ext hθ_uStar hμ_uStar)
  have hcurve_fderiv : HasFDerivAt (fun u : U ↦ (u, (θ u, μ u)))
      ((ContinuousLinearMap.id ℝ U).prod
        ((fderiv ℝ θ uStar).prod (fderiv ℝ μ uStar))) uStar :=
    (hasFDerivAt_id uStar).prodMk (hθ_diff.hasFDerivAt.prodMk hμ_diff.hasFDerivAt)
  have hcomp_zero : fderiv ℝ (fun u : U ↦ Φ (u, (θ u, μ u))) uStar = 0 := by
    have heq : (fun u : U ↦ Φ (u, (θ u, μ u))) =ᶠ[𝓝 uStar] fun _ ↦ ((0 : U), (0 : A → ℝ)) :=
      hΦ_eq_zero
    rw [heq.fderiv_eq, (hasFDerivAt_const ((0 : U), (0 : A → ℝ)) uStar).fderiv]
  have hΦ_fderiv' : HasFDerivAt Φ DΦ (uStar, (θ uStar, μ uStar)) := by
    rw [hp₀_eq]
    exact hΦ_fderiv
  have hchain : DΦ.comp ((ContinuousLinearMap.id ℝ U).prod
      ((fderiv ℝ θ uStar).prod (fderiv ℝ μ uStar))) = 0 := by
    rw [← (hΦ_fderiv'.comp uStar hcurve_fderiv).fderiv]
    exact hcomp_zero
  refine ⟨θ, hθ_cd, hθ_uStar, hctrl_eq, ?_, ?_⟩
  · intro k hk v
    have h2 : ((DΦ.comp ((ContinuousLinearMap.id ℝ U).prod
        ((fderiv ℝ θ uStar).prod (fderiv ℝ μ uStar)))) v).2 ⟨k, hk⟩ = 0 := by
      rw [hchain]
      rfl
    change fderiv ℝ (P.ineqCon k) uStar (fderiv ℝ θ uStar v) +
      β * fderiv ℝ (P.ineqCon k) uStar v = 0 at h2
    linarith
  · intro v hv y hy
    have h1 : ((DΦ.comp ((ContinuousLinearMap.id ℝ U).prod
        ((fderiv ℝ θ uStar).prod (fderiv ℝ μ uStar)))) y).1 = 0 := by
      rw [hchain]
      rfl
    have h1_dphi : DΦ₁ (y, ((fderiv ℝ θ uStar).prod (fderiv ℝ μ uStar)) y) = 0 := h1
    have h1' : fderiv ℝ θ uStar y + fderiv ℝ (gradient L_lag) uStar y -
        ∑ k : A, (fderiv ℝ μ uStar y k) • gradient (P.ineqCon k.1) uStar = 0 := by
      simpa [DΦ₁] using h1_dphi
    have hEy : fderiv ℝ θ uStar y = -fderiv ℝ (gradient L_lag) uStar y +
        ∑ k : A, (fderiv ℝ μ uStar y k) • gradient (P.ineqCon k.1) uStar := by
      calc fderiv ℝ θ uStar y
          = (fderiv ℝ θ uStar y + fderiv ℝ (gradient L_lag) uStar y -
              ∑ k : A, (fderiv ℝ μ uStar y k) • gradient (P.ineqCon k.1) uStar) -
            fderiv ℝ (gradient L_lag) uStar y +
            ∑ k : A, (fderiv ℝ μ uStar y k) • gradient (P.ineqCon k.1) uStar := by abel
        _ = -fderiv ℝ (gradient L_lag) uStar y +
            ∑ k : A, (fderiv ℝ μ uStar y k) • gradient (P.ineqCon k.1) uStar := by
            rw [h1', zero_sub]
    rw [hEy, inner_add_right, inner_neg_right, inner_sum]
    have hsum_zero :
        ∑ k : A, inner ℝ v ((fderiv ℝ μ uStar y k) • gradient (P.ineqCon k.1) uStar) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [real_inner_smul_right, real_inner_comm, inner_gradient_eq_fderiv,
        (P.mem_activeKernel_iff.1 hv).2 k.1 k.2, mul_zero]
    rw [hsum_zero, add_zero, neg_inj]
    have hd_fderiv_L : DifferentiableAt ℝ (fderiv ℝ L_lag) uStar :=
      (hL_lag_cd2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    rw [inner_fderiv_gradient_eq_fderiv_fderiv hd_fderiv_L v y]
    exact P.lagrangianSecondDeriv_symm Empty.elim lam (hobj_cd.of_le hr) (fun i ↦ Empty.elim i)
      (fun k ↦ (hineq_cd k).of_le hr) y v

end ActiveSetImplicit

/-! ### 3. Hurwitz Stability of the Steady-State Controller Jacobian $E$ -/

section ControllerHurwitz

variable {n n_u n_w p m : ℕ} {plant : PlantModel n n_u n_w}

private lemma isHurwitzStable_of_active_and_kernel
    {ss : HasSteadyStateMap plant} {prob : ControlProblem n n_u p m} {β : ℝ}
    {w : EuclideanSpace ℝ (Fin n_w)} {uStar : EuclideanSpace ℝ (Fin n_u)} (hβ : 0 < β)
    {lam : Fin p ⊕ Fin m → ℝ}
    {E : EuclideanSpace ℝ (Fin n_u) →L[ℝ] EuclideanSpace ℝ (Fin n_u)}
    (hact : ∀ k ∈ (targetNonlinearProgram ss prob w).activeSet uStar,
      ∀ v : EuclideanSpace ℝ (Fin n_u),
        fderiv ℝ ((targetNonlinearProgram ss prob w).ineqCon k) uStar (E v) =
          -β * fderiv ℝ ((targetNonlinearProgram ss prob w).ineqCon k) uStar v)
    (hker : ∀ v ∈ (targetNonlinearProgram ss prob w).activeKernel uStar,
      ∀ y ∈ (targetNonlinearProgram ss prob w).activeKernel uStar,
        inner ℝ v (E y) =
          -(targetNonlinearProgram ss prob w).lagrangianSecondDeriv uStar Empty.elim lam v y)
    (hpos : ∀ v : EuclideanSpace ℝ (Fin n_u), v ≠ 0 →
      0 < (targetNonlinearProgram ss prob w).lagrangianSecondDeriv uStar Empty.elim lam v v) :
    E.IsHurwitzStable := by
  let U := EuclideanSpace ℝ (Fin n_u)
  let P := targetNonlinearProgram ss prob w
  let e : U ≃L[ℝ] (Fin n_u → ℝ) := (WithLp.linearEquiv 2 ℝ (Fin n_u → ℝ)).toContinuousLinearEquiv
  let E_pi : (Fin n_u → ℝ) →L[ℝ] (Fin n_u → ℝ) :=
    (e : U →L[ℝ] (Fin n_u → ℝ)).comp (E.comp (e.symm : (Fin n_u → ℝ) →L[ℝ] U))
  let M_E : Matrix (Fin n_u) (Fin n_u) ℝ :=
    LinearMap.toMatrix (Pi.basisFun ℝ (Fin n_u)) (Pi.basisFun ℝ (Fin n_u))
      (E_pi : (Fin n_u → ℝ) →ₗ[ℝ] (Fin n_u → ℝ))
  have hM_entry : ∀ i j : Fin n_u, M_E i j = E_pi (Pi.single j 1) i := fun i j ↦ by
    simp [M_E]
  have hE_pi_eq : (LinearMap.toContinuousLinearMap M_E.mulVecLin :
      (Fin n_u → ℝ) →L[ℝ] (Fin n_u → ℝ)) = E_pi := by
    ext x i
    have hx_sum : (∑ j : Fin n_u, x j • Pi.single j (1 : ℝ)) = x := by
      ext k
      simp [Pi.single_apply]
    calc (M_E *ᵥ x) i = ∑ j : Fin n_u, M_E i j * x j := rfl
      _ = ∑ j : Fin n_u, x j * E_pi (Pi.single j 1) i := by
          refine Finset.sum_congr rfl fun j _ ↦ by rw [hM_entry, mul_comm]
      _ = (∑ j : Fin n_u, x j • E_pi (Pi.single j 1)) i := by simp
      _ = E_pi (∑ j : Fin n_u, x j • Pi.single j 1) i := by
          rw [map_sum]
          simp [Finset.sum_apply]
      _ = E_pi x i := by rw [hx_sum]
  rw [← ContinuousLinearMap.isHurwitzStable_conj_iff e E]
  change E_pi.IsHurwitzStable
  rw [← hE_pi_eq, Matrix.isHurwitzStable_toContinuousLinearMap_mulVecLin_iff,
    Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro z v hv heig
  let vx : Fin n_u → ℝ := fun i ↦ (v i).re
  let vy : Fin n_u → ℝ := fun i ↦ (v i).im
  let ux : U := WithLp.toLp 2 vx
  let uy : U := WithLp.toLp 2 vy
  have huxy_ne : ux ≠ 0 ∨ uy ≠ 0 := by
    by_contra hboth
    push Not at hboth
    apply hv
    funext i
    apply Complex.ext
    · exact congr_fun (congr_arg WithLp.ofLp hboth.1) i
    · exact congr_fun (congr_arg WithLp.ofLp hboth.2) i
  have hE_re : ∀ i : Fin n_u, (E ux).ofLp i = (M_E *ᵥ vx) i := fun i ↦ by
    have := congr_fun (congr_arg (fun T : (Fin n_u → ℝ) →L[ℝ] (Fin n_u → ℝ) ↦ T vx) hE_pi_eq) i
    exact this.symm
  have hE_im : ∀ i : Fin n_u, (E uy).ofLp i = (M_E *ᵥ vy) i := fun i ↦ by
    have := congr_fun (congr_arg (fun T : (Fin n_u → ℝ) →L[ℝ] (Fin n_u → ℝ) ↦ T vy) hE_pi_eq) i
    exact this.symm
  have hEx : E ux = z.re • ux - z.im • uy := by
    ext i
    have hi := congr_arg Complex.re (congr_fun heig i)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.re_sum, Complex.mul_re,
      Pi.smul_apply, smul_eq_mul] at hi
    rw [hE_re i]
    change (M_E *ᵥ vx) i = z.re * vx i - z.im * vy i
    simpa [Matrix.mulVec, dotProduct, vx, vy] using hi
  have hEy : E uy = z.re • uy + z.im • ux := by
    ext i
    have hi := congr_arg Complex.im (congr_fun heig i)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.im_sum, Complex.mul_im,
      Pi.smul_apply, smul_eq_mul] at hi
    rw [hE_im i]
    change (M_E *ᵥ vy) i = z.re * vy i + z.im * vx i
    simpa [Matrix.mulVec, dotProduct, vx, vy] using hi
  by_cases hnull : (∀ k ∈ P.activeSet uStar, fderiv ℝ (P.ineqCon k) uStar ux = 0) ∧
      (∀ k ∈ P.activeSet uStar, fderiv ℝ (P.ineqCon k) uStar uy = 0)
  · have hux_ker : ux ∈ P.activeKernel uStar :=
      (P.mem_activeKernel_iff).2 ⟨fun i ↦ Empty.elim i, hnull.1⟩
    have huy_ker : uy ∈ P.activeKernel uStar :=
      (P.mem_activeKernel_iff).2 ⟨fun i ↦ Empty.elim i, hnull.2⟩
    have hquad : inner ℝ ux (E ux) + inner ℝ uy (E uy) =
        z.re * (inner ℝ ux ux + inner ℝ uy uy) := by
      rw [hEx, hEy, inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right,
        inner_smul_right, inner_smul_right, real_inner_comm uy ux]
      ring
    have hneg_sum : inner ℝ ux (E ux) + inner ℝ uy (E uy) < 0 := by
      rw [hker ux hux_ker ux hux_ker, hker uy huy_ker uy huy_ker]
      rcases huxy_ne with hx | hy
      · have h1 := hpos ux hx
        have h2 : 0 ≤ P.lagrangianSecondDeriv uStar Empty.elim lam uy uy := by
          by_cases hy0 : uy = 0
          · simp [hy0]
          · exact (hpos uy hy0).le
        linarith
      · have h1 : 0 ≤ P.lagrangianSecondDeriv uStar Empty.elim lam ux ux := by
          by_cases hx0 : ux = 0
          · simp [hx0]
          · exact (hpos ux hx0).le
        have h2 := hpos uy hy
        linarith
    have hnorm_pos : 0 < inner ℝ ux ux + inner ℝ uy uy := by
      rcases huxy_ne with hx | hy
      · have h1 : 0 < inner ℝ ux ux := real_inner_self_pos.2 hx
        have h2 : 0 ≤ inner ℝ uy uy := real_inner_self_nonneg
        linarith
      · have h1 : 0 ≤ inner ℝ ux ux := real_inner_self_nonneg
        have h2 : 0 < inner ℝ uy uy := real_inner_self_pos.2 hy
        linarith
    nlinarith
  · push Not at hnull
    have hex : ∃ k ∈ P.activeSet uStar,
        fderiv ℝ (P.ineqCon k) uStar ux ≠ 0 ∨ fderiv ℝ (P.ineqCon k) uStar uy ≠ 0 := by
      by_cases h1 : ∀ k ∈ P.activeSet uStar, fderiv ℝ (P.ineqCon k) uStar ux = 0
      · obtain ⟨k, hk, hne⟩ := hnull h1
        exact ⟨k, hk, Or.inr hne⟩
      · push Not at h1
        obtain ⟨k, hk, hne⟩ := h1
        exact ⟨k, hk, Or.inl hne⟩
    obtain ⟨k, hk, hne_ab⟩ := hex
    let a := fderiv ℝ (P.ineqCon k) uStar ux
    let b := fderiv ℝ (P.ineqCon k) uStar uy
    have ha : -β * a = z.re * a - z.im * b := by
      have h := congr_arg (fderiv ℝ (P.ineqCon k) uStar) hEx
      rw [hact k hk ux, map_sub, map_smul, map_smul] at h
      simpa [a, b, smul_eq_mul] using h
    have hb : -β * b = z.re * b + z.im * a := by
      have h := congr_arg (fderiv ℝ (P.ineqCon k) uStar) hEy
      rw [hact k hk uy, map_add, map_smul, map_smul] at h
      simpa [a, b, smul_eq_mul] using h
    have hab_pos : 0 < a ^ 2 + b ^ 2 := by
      rcases hne_ab with ha0 | hb0
      · have : 0 < a ^ 2 := sq_pos_of_ne_zero ha0
        have : 0 ≤ b ^ 2 := sq_nonneg b
        linarith
      · have : 0 ≤ a ^ 2 := sq_nonneg a
        have : 0 < b ^ 2 := sq_pos_of_ne_zero hb0
        linarith
    have hid : (-β) * (a ^ 2 + b ^ 2) = z.re * (a ^ 2 + b ^ 2) := by
      calc (-β) * (a ^ 2 + b ^ 2)
          = (-β * a) * a + (-β * b) * b := by ring
        _ = (z.re * a - z.im * b) * a + (z.re * b + z.im * a) * b := by rw [ha, hb]
        _ = z.re * (a ^ 2 + b ^ 2) := by ring
    nlinarith

/-- **Differentiability and Hurwitz stability of the steady-state controller Jacobian $E$**
(citing Allibhoy & Cortés 2024 Lemma 5.11 and Theorem 5.6(iii); `main_final.tex` lines 489–490):
at a regular local minimizer $u^*$ satisfying Assumption 4 (`HasOptimizerRegularity`), the map
$u \mapsto F_\beta(h(u, w), u)$ is $C^1$ at $u^*$ with Jacobian
$E = \left.\frac{\partial F_\beta(h(u, w), u)}{\partial u}\right|_{u = u^*}$ satisfying
$D_u g_k(u^*)(E v) = -\beta\, D_u g_k(u^*)(v)$ on active constraints and
$\langle v, E y \rangle = -\nabla^2_{uu}\mathcal{L}(u^*, \lambda^*)(v, y)$ on the active
constraint kernel, and $E$ is Hurwitz stable (`E.IsHurwitzStable`). -/
theorem exists_steadyStateController_fderiv_isHurwitzStable
    {n n_u n_w p m : ℕ} {plant : PlantModel n n_u n_w}
    (ss : HasSteadyStateMap plant) (prob : ControlProblem n n_u p m) (β : ℝ)
    (w : EuclideanSpace ℝ (Fin n_w)) (uStar : EuclideanSpace ℝ (Fin n_u))
    (opt : HasOptimizerRegularity ss prob w uStar) (hβ : 0 < β)
    (_hw : w ∈ plant.Wc)
    (_hne : (cbfConstraintSet ss prob β (ss.h uStar w) uStar).Nonempty) :
    ∃ E : EuclideanSpace ℝ (Fin n_u) →L[ℝ] EuclideanSpace ℝ (Fin n_u),
      ContDiffAt ℝ 1 (fun u ↦ safeGradientController ss prob β (ss.h u w) u) uStar ∧
      HasFDerivAt (fun u ↦ safeGradientController ss prob β (ss.h u w) u) E uStar ∧
      E.IsHurwitzStable ∧
      (∀ k ∈ (targetNonlinearProgram ss prob w).activeSet uStar,
        ∀ v : EuclideanSpace ℝ (Fin n_u),
          fderiv ℝ ((targetNonlinearProgram ss prob w).ineqCon k) uStar (E v) =
            -β * fderiv ℝ ((targetNonlinearProgram ss prob w).ineqCon k) uStar v) ∧
      (∃ lam : Fin p ⊕ Fin m → ℝ,
        (targetNonlinearProgram ss prob w).IsKKTPoint uStar Empty.elim lam ∧
        ∀ v ∈ (targetNonlinearProgram ss prob w).activeKernel uStar,
          ∀ y ∈ (targetNonlinearProgram ss prob w).activeKernel uStar,
            inner ℝ v (E y) =
              -(targetNonlinearProgram ss prob w).lagrangianSecondDeriv uStar
                Empty.elim lam v y) := by
  obtain ⟨lam, hkkt, hlicq, hsc⟩ := opt.exists_kkt_licq_sc
  obtain ⟨θ, hθ_cd, _, heq_nhds, hact_θ, hker_θ⟩ :=
    exists_local_kkt_solution_of_contDiffAt opt hβ hkkt hlicq hsc le_rfl opt.contDiffAt_two
  rw [two_sub_one_withTop] at hθ_cd
  have hctrl_cd : ContDiffAt ℝ 1 (fun u ↦ safeGradientController ss prob β (ss.h u w) u) uStar :=
    hθ_cd.congr_of_eventuallyEq heq_nhds
  let E := fderiv ℝ (fun u ↦ safeGradientController ss prob β (ss.h u w) u) uStar
  have hE_eq : E = fderiv ℝ θ uStar := Filter.EventuallyEq.fderiv_eq heq_nhds
  have hE_fderiv : HasFDerivAt (fun u ↦ safeGradientController ss prob β (ss.h u w) u) E uStar :=
    (hctrl_cd.differentiableAt one_ne_zero).hasFDerivAt
  have hact_E : ∀ k ∈ (targetNonlinearProgram ss prob w).activeSet uStar,
      ∀ v : EuclideanSpace ℝ (Fin n_u),
        fderiv ℝ ((targetNonlinearProgram ss prob w).ineqCon k) uStar (E v) =
          -β * fderiv ℝ ((targetNonlinearProgram ss prob w).ineqCon k) uStar v := by
    intro k hk v
    rw [hE_eq]
    exact hact_θ k hk v
  have hker_E : ∀ v ∈ (targetNonlinearProgram ss prob w).activeKernel uStar,
      ∀ y ∈ (targetNonlinearProgram ss prob w).activeKernel uStar,
        inner ℝ v (E y) =
          -(targetNonlinearProgram ss prob w).lagrangianSecondDeriv uStar Empty.elim lam v y := by
    intro v hv y hy
    rw [hE_eq]
    exact hker_θ v hv y hy
  have hE_hurwitz : E.IsHurwitzStable :=
    isHurwitzStable_of_active_and_kernel hβ hact_E hker_E
      (fun v hv ↦ lagrangianSecondDeriv_pos opt hkkt hv)
  exact ⟨E, hctrl_cd, hE_fderiv, hE_hurwitz, hact_E, ⟨lam, hkkt, hker_E⟩⟩

end ControllerHurwitz

/-! ### 4. Continuous-Time Lyapunov Form, Taylor Remainder, and Eq. (517) -/

section ControllerLyapunov

variable {n n_u n_w p m : ℕ} {plant : PlantModel n n_u n_w}

/-- Local linearization and continuous-time Lyapunov quadratic form data for the steady-state
safe gradient controller $u \mapsto F_\beta(h(u, w), u)$ at $u^*$, packaging the Hurwitz
Jacobian $E$, positive spectral bounds $0 < e_1 \le e_2$, quadratic form
$V_\kappa(u) = \kappa (u - u^*)^\top P (u - u^*)$ (`khalil2002nonlinear` Theorem 4.10), and
quadratic Taylor remainder constants $L, \delta > 0$. -/
structure ControllerLyapunovData (ss : HasSteadyStateMap plant) (prob : ControlProblem n n_u p m)
    (β : ℝ) (w : EuclideanSpace ℝ (Fin n_w)) (uStar : EuclideanSpace ℝ (Fin n_u)) where
  /-- Jacobian $E = \left.\frac{\partial F_\beta(h(u, w), u)}{\partial u}\right|_{u = u^*}$. -/
  E : EuclideanSpace ℝ (Fin n_u) →L[ℝ] EuclideanSpace ℝ (Fin n_u)
  /-- Fréchet differentiability of $u \mapsto F_\beta(h(u, w), u)$ at $u^*$ with derivative $E$. -/
  hasFDerivAt : HasFDerivAt (fun u ↦ safeGradientController ss prob β (ss.h u w) u) E uStar
  /-- Hurwitz stability of $E$. -/
  isHurwitzStable : E.IsHurwitzStable
  /-- Positive lower spectral bound $e_1 > 0$ (governing $\frac{\kappa}{2 e_1}$). -/
  e1 : ℝ
  /-- Positive upper spectral bound $e_2 \ge e_1$ (governing $\frac{\kappa}{2 e_2}$). -/
  e2 : ℝ
  /-- Positivity $0 < e_1$. -/
  e1_pos : 0 < e1
  /-- Ordering $e_1 \le e_2$. -/
  e1_le_e2 : e1 ≤ e2
  /-- Quadratic lower bound $\frac{\kappa}{2 e_2} \|u - u^*\|^2 \le V_\kappa(u)$
  for $\kappa > 0$. -/
  quad_lower : ∀ {κ : ℝ}, 0 < κ → ∀ u : EuclideanSpace ℝ (Fin n_u),
    (κ / (2 * e2)) * ‖u - uStar‖ ^ 2 ≤ κ * E.lyapunovQuadratic (u - uStar)
  /-- Quadratic upper bound $V_\kappa(u) \le \frac{\kappa}{2 e_1} \|u - u^*\|^2$
  for $\kappa > 0$. -/
  quad_upper : ∀ {κ : ℝ}, 0 < κ → ∀ u : EuclideanSpace ℝ (Fin n_u),
    κ * E.lyapunovQuadratic (u - uStar) ≤ (κ / (2 * e1)) * ‖u - uStar‖ ^ 2
  /-- Bilinear cross-term bound
  $2 \kappa |B_P(u - u^*, y)| \le \frac{\kappa}{e_1} \|u - u^*\| \|y\|$ for $\kappa > 0$. -/
  bilin_bound : ∀ {κ : ℝ}, 0 < κ → ∀ u y : EuclideanSpace ℝ (Fin n_u),
    2 * κ * |E.lyapunovBilinForm (u - uStar) y| ≤ (κ / e1) * ‖u - uStar‖ * ‖y‖
  /-- Continuous-time Lyapunov equation
  $2 \kappa B_P(u - u^*, E(u - u^*)) = -\kappa \|u - u^*\|^2$ for $\kappa > 0$. -/
  lyapunov_eq : ∀ {κ : ℝ}, 0 < κ → ∀ u : EuclideanSpace ℝ (Fin n_u),
    2 * κ * E.lyapunovBilinForm (u - uStar) (E (u - uStar)) = -κ * ‖u - uStar‖ ^ 2
  /-- Quadratic Taylor remainder constant $L > 0$. -/
  L : ℝ
  /-- Taylor remainder neighborhood radius $\delta > 0$. -/
  δ : ℝ
  /-- Positivity $0 < L$. -/
  L_pos : 0 < L
  /-- Positivity $0 < \delta$. -/
  δ_pos : 0 < δ
  /-- Quadratic Taylor remainder bound
  $\|F_\beta(h(u, w), u) - E(u - u^*)\| \le L \|u - u^*\|^2$ on $\mathcal{B}_{n_u}(u^*, \delta)$. -/
  taylor_bound : ∀ u ∈ Metric.ball uStar δ,
    ‖safeGradientController ss prob β (ss.h u w) u - E (u - uStar)‖ ≤ L * ‖u - uStar‖ ^ 2

/-- Scaled continuous-time Lyapunov quadratic form
$V_\kappa(u) := \kappa (u - u^*)^\top P (u - u^*)$. -/
@[expose] noncomputable def ControllerLyapunovData.V {ss : HasSteadyStateMap plant}
    {prob : ControlProblem n n_u p m} {β : ℝ} {w : EuclideanSpace ℝ (Fin n_w)}
    {uStar : EuclideanSpace ℝ (Fin n_u)}
    (data : ControllerLyapunovData ss prob β w uStar) (κ : ℝ)
    (u : EuclideanSpace ℝ (Fin n_u)) : ℝ :=
  κ * data.E.lyapunovQuadratic (u - uStar)

/-- Definitional unfolding of `ControllerLyapunovData.V`. -/
theorem ControllerLyapunovData.V_def {ss : HasSteadyStateMap plant}
    {prob : ControlProblem n n_u p m} {β : ℝ} {w : EuclideanSpace ℝ (Fin n_w)}
    {uStar : EuclideanSpace ℝ (Fin n_u)}
    (data : ControllerLyapunovData ss prob β w uStar) :
    data.V = fun κ u ↦ κ * data.E.lyapunovQuadratic (u - uStar) := rfl

/-- Evaluation of `ControllerLyapunovData.V`. -/
@[simp, grind =]
theorem ControllerLyapunovData.V_apply {ss : HasSteadyStateMap plant}
    {prob : ControlProblem n n_u p m} {β : ℝ} {w : EuclideanSpace ℝ (Fin n_w)}
    {uStar : EuclideanSpace ℝ (Fin n_u)}
    (data : ControllerLyapunovData ss prob β w uStar) (κ : ℝ)
    (u : EuclideanSpace ℝ (Fin n_u)) :
    data.V κ u = κ * data.E.lyapunovQuadratic (u - uStar) := rfl

private lemma exists_ball_lipschitzOnWith_of_contDiffAt_one {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {x₀ : E}
    (hg : ContDiffAt ℝ 1 g x₀) :
    ∃ r > (0 : ℝ), ∃ K : ℝ≥0, LipschitzOnWith K g (Metric.ball x₀ r) := by
  have hdiff_ev : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ g x :=
    (hg.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num)
  have hcont_fderiv : ContinuousAt (fderiv ℝ g) x₀ :=
    (hg.fderiv_right (m := 0) (by norm_num)).continuousAt
  let C : ℝ≥0 := ‖fderiv ℝ g x₀‖₊ + 1
  have hnorm_ev : ∀ᶠ x in 𝓝 x₀, ‖fderiv ℝ g x‖₊ ≤ C := by
    have hlt : ‖fderiv ℝ g x₀‖₊ < C := lt_add_one _
    exact (continuous_nnNorm.continuousAt.comp hcont_fderiv).eventually (Iio_mem_nhds hlt)
      |>.mono fun _ h ↦ le_of_lt h
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (hdiff_ev.and hnorm_ev)
  refine ⟨r, hr, C, ?_⟩
  exact (convex_ball x₀ r).lipschitzOnWith_of_nnNorm_fderiv_le
    (fun x hx ↦ (hball hx).1) (fun x hx ↦ (hball hx).2)

private lemma norm_sub_fderiv_le_of_lipschitzOnWith_fderiv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {θ : E → F} {x₀ : E}
    (hθ0 : θ x₀ = 0) {δ : ℝ} (hδ : 0 < δ) {K : ℝ≥0}
    (hdiff : ∀ x ∈ Metric.ball x₀ δ, DifferentiableAt ℝ θ x)
    (hlip : LipschitzOnWith K (fderiv ℝ θ) (Metric.ball x₀ δ))
    {u : E} (hu : u ∈ Metric.ball x₀ δ) :
    ‖θ u - fderiv ℝ θ x₀ (u - x₀)‖ ≤ (K : ℝ) * ‖u - x₀‖ ^ 2 := by
  by_cases hu0 : u = x₀
  · simp [hu0, hθ0]
  · let r : ℝ := ‖u - x₀‖
    have hr_pos : 0 < r := norm_pos_iff.2 (sub_ne_zero.2 hu0)
    have hr_lt : r < δ := by simpa [r, dist_eq_norm] using hu
    have hsub_ball : Metric.closedBall x₀ r ⊆ Metric.ball x₀ δ :=
      Metric.closedBall_subset_ball hr_lt
    let g : E → F := fun x ↦ θ x - fderiv ℝ θ x₀ (x - x₀)
    have hg_diff : ∀ x ∈ Metric.closedBall x₀ r, DifferentiableAt ℝ g x := fun x hx ↦
      (hdiff x (hsub_ball hx)).sub
        ((fderiv ℝ θ x₀).differentiableAt.comp x ((differentiableAt_id).sub_const x₀))
    have hg_fderiv_le : ∀ x ∈ Metric.closedBall x₀ r, ‖fderiv ℝ g x‖ ≤ (K : ℝ) * r := by
      intro x hx
      have hfd : fderiv ℝ g x = fderiv ℝ θ x - fderiv ℝ θ x₀ := by
        have hlin : HasFDerivAt (fun y : E ↦ fderiv ℝ θ x₀ (y - x₀)) (fderiv ℝ θ x₀) x :=
          ((fderiv ℝ θ x₀).hasFDerivAt.comp x
            ((hasFDerivAt_id x).sub_const x₀)).congr_fderiv (by ext y; simp)
        exact ((hdiff x (hsub_ball hx)).hasFDerivAt.sub hlin).fderiv
      rw [hfd, ← dist_eq_norm]
      have hlip_x := hlip.dist_le_mul x (hsub_ball hx) x₀ (Metric.mem_ball_self hδ)
      have hx_le : dist x x₀ ≤ r := by simpa [dist_eq_norm] using hx
      exact hlip_x.trans (mul_le_mul_of_nonneg_left hx_le K.coe_nonneg)
    have hu_mem_cb : u ∈ Metric.closedBall x₀ r := by
      rw [Metric.mem_closedBall, dist_eq_norm]
    have hmvt := (convex_closedBall x₀ r).norm_image_sub_le_of_norm_fderiv_le hg_diff hg_fderiv_le
      (Metric.mem_closedBall_self hr_pos.le) hu_mem_cb
    have hgx₀ : g x₀ = 0 := by simp [g, hθ0]
    rw [hgx₀, sub_zero] at hmvt
    simpa [g, r, sq, mul_assoc] using hmvt

/-- **Existence of continuous-time Lyapunov form and quadratic Taylor remainder data**
(`main_final.tex` lines 490–501, citing `khalil2002nonlinear` Theorem 4.10):
under Assumption 4 (`HasOptimizerRegularity`) and local $C^3$ regularity at $u^*$, constructs
`ControllerLyapunovData` packaging the Hurwitz Jacobian $E$, spectral bounds $0 < e_1 \le e_2$,
Lyapunov quadratic form $V_\kappa(u) = \kappa (u - u^*)^\top P (u - u^*)$, and Taylor remainder
constants $L, \delta > 0$. -/
theorem exists_controllerLyapunovData
    {n n_u n_w p m : ℕ} {plant : PlantModel n n_u n_w}
    (ss : HasSteadyStateMap plant) (prob : ControlProblem n n_u p m) (β : ℝ)
    (w : EuclideanSpace ℝ (Fin n_w)) (uStar : EuclideanSpace ℝ (Fin n_u))
    (opt : HasOptimizerRegularity ss prob w uStar) (hβ : 0 < β)
    (_hw : w ∈ plant.Wc)
    (_hne : (cbfConstraintSet ss prob β (ss.h uStar w) uStar).Nonempty)
    (hc3 : ContDiffAt ℝ 3 prob.φ uStar ∧
      ContDiffAt ℝ 3 (fun u ↦ prob.ψ (ss.h u w)) uStar ∧
      (∀ j : Fin p, ContDiffAt ℝ 3 (fun u ↦ prob.ℓ (ss.h u w) j) uStar) ∧
      (∀ i : Fin m, ContDiffAt ℝ 3 (fun u ↦ prob.γ u i) uStar)) :
    Nonempty (ControllerLyapunovData ss prob β w uStar) := by
  obtain ⟨lam, hkkt, hlicq, hsc⟩ := opt.exists_kkt_licq_sc
  obtain ⟨θ, hθ_cd2, hθ0, heq_nhds, hact_θ, hker_θ⟩ :=
    exists_local_kkt_solution_of_contDiffAt opt hβ hkkt hlicq hsc (by norm_num) hc3
  rw [three_sub_one_withTop] at hθ_cd2
  have hctrl_cd2 : ContDiffAt ℝ 2 (fun u ↦ safeGradientController ss prob β (ss.h u w) u) uStar :=
    hθ_cd2.congr_of_eventuallyEq heq_nhds
  let E := fderiv ℝ (fun u ↦ safeGradientController ss prob β (ss.h u w) u) uStar
  have hE_eq : E = fderiv ℝ θ uStar := Filter.EventuallyEq.fderiv_eq heq_nhds
  have hE_fderiv : HasFDerivAt (fun u ↦ safeGradientController ss prob β (ss.h u w) u) E uStar :=
    (hctrl_cd2.differentiableAt (by norm_num)).hasFDerivAt
  have hE_hurwitz : E.IsHurwitzStable := by
    refine isHurwitzStable_of_active_and_kernel hβ ?_ ?_
      (fun v hv ↦ lagrangianSecondDeriv_pos opt hkkt hv)
    · intro k hk v; rw [hE_eq]; exact hact_θ k hk v
    · intro v hv y hy; rw [hE_eq]; exact hker_θ v hv y hy
  obtain ⟨c₂, hc₂, hbilin_le⟩ := hE_hurwitz.exists_abs_lyapunovBilinForm_le
  let M : ℝ := max (max c₂ (‖E‖ + 1)) 1
  have hM_ge_one : 1 ≤ M := le_max_right _ _
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge_one
  have hc₂_le_M : c₂ ≤ M := (le_max_left c₂ _).trans (le_max_left _ 1)
  have hEnorm_le_M : ‖E‖ + 1 ≤ M := (le_max_right c₂ _).trans (le_max_left _ 1)
  let e1 : ℝ := 1 / (2 * M)
  let e2 : ℝ := M
  have he1_pos : 0 < e1 := by positivity
  have he1_le_e2 : e1 ≤ e2 := by
    dsimp [e1, e2]
    have h1 : 1 / (2 * M) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    exact h1.trans hM_ge_one
  have hfderiv_θ_cd1 : ContDiffAt ℝ 1 (fderiv ℝ θ) uStar :=
    hθ_cd2.fderiv_right (m := 1) le_rfl
  obtain ⟨r₁, hr₁, K, hlip_fderiv⟩ := exists_ball_lipschitzOnWith_of_contDiffAt_one hfderiv_θ_cd1
  obtain ⟨r₂, hr₂, heq_ball⟩ := Metric.eventually_nhds_iff.1 heq_nhds
  obtain ⟨r₃, hr₃, hdiff_ball⟩ := Metric.eventually_nhds_iff.1
    ((hθ_cd2.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num))
  let δ : ℝ := min (min r₁ r₂) r₃
  have hδ_pos : 0 < δ := lt_min (lt_min hr₁ hr₂) hr₃
  let L : ℝ := (K : ℝ) + 1
  have hL_pos : 0 < L := by positivity
  refine ⟨{
    E := E
    hasFDerivAt := hE_fderiv
    isHurwitzStable := hE_hurwitz
    e1 := e1
    e2 := e2
    e1_pos := he1_pos
    e1_le_e2 := he1_le_e2
    quad_lower := fun {κ} hκ u ↦ by
      have hlow := hE_hurwitz.le_lyapunovQuadratic (u - uStar)
      have hdiv : κ / (2 * e2) ≤ κ * (1 / (2 * (‖E‖ + 1))) := by
        have h1 : 1 / (2 * e2) ≤ 1 / (2 * (‖E‖ + 1)) := by
          gcongr
        calc κ / (2 * e2) = κ * (1 / (2 * e2)) := by ring
          _ ≤ κ * (1 / (2 * (‖E‖ + 1))) := mul_le_mul_of_nonneg_left h1 hκ.le
      calc (κ / (2 * e2)) * ‖u - uStar‖ ^ 2
          ≤ (κ * (1 / (2 * (‖E‖ + 1)))) * ‖u - uStar‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hdiv (sq_nonneg _)
        _ = κ * ((1 / (2 * (‖E‖ + 1))) * ‖u - uStar‖ ^ 2) := by ring
        _ ≤ κ * E.lyapunovQuadratic (u - uStar) := mul_le_mul_of_nonneg_left hlow hκ.le
    quad_upper := fun {κ} hκ u ↦ by
      have hup : E.lyapunovQuadratic (u - uStar) ≤ c₂ * ‖u - uStar‖ ^ 2 := by
        calc E.lyapunovQuadratic (u - uStar)
            ≤ |E.lyapunovBilinForm (u - uStar) (u - uStar)| := le_abs_self _
          _ ≤ c₂ * ‖u - uStar‖ * ‖u - uStar‖ := hbilin_le (u - uStar) (u - uStar)
          _ = c₂ * ‖u - uStar‖ ^ 2 := by ring
      have he1_inv : 1 / (2 * e1) = M := by
        dsimp [e1]
        field_simp
      calc κ * E.lyapunovQuadratic (u - uStar)
          ≤ κ * (c₂ * ‖u - uStar‖ ^ 2) := mul_le_mul_of_nonneg_left hup hκ.le
        _ ≤ κ * (M * ‖u - uStar‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc₂_le_M (sq_nonneg _)) hκ.le
        _ = (κ / (2 * e1)) * ‖u - uStar‖ ^ 2 := by
            rw [← he1_inv]; ring
    bilin_bound := fun {κ} hκ u y ↦ by
      have he1_inv : κ / e1 = 2 * κ * M := by
        dsimp [e1]
        field_simp
      rw [he1_inv]
      calc 2 * κ * |E.lyapunovBilinForm (u - uStar) y|
          ≤ 2 * κ * (c₂ * ‖u - uStar‖ * ‖y‖) :=
            mul_le_mul_of_nonneg_left (hbilin_le (u - uStar) y) (by positivity)
        _ = (2 * κ * c₂) * ‖u - uStar‖ * ‖y‖ := by ring
        _ ≤ (2 * κ * M) * ‖u - uStar‖ * ‖y‖ := by
            gcongr
    lyapunov_eq := fun {κ} _ u ↦ by
      calc 2 * κ * E.lyapunovBilinForm (u - uStar) (E (u - uStar))
          = κ * (2 * E.lyapunovBilinForm (u - uStar) (E (u - uStar))) := by ring
        _ = κ * (-(‖u - uStar‖ ^ 2)) := by rw [hE_hurwitz.two_mul_lyapunovBilinForm_apply]
        _ = -κ * ‖u - uStar‖ ^ 2 := by ring
    L := L
    δ := δ
    L_pos := hL_pos
    δ_pos := hδ_pos
    taylor_bound := fun u hu ↦ by
      have hu2 : dist u uStar < r₂ :=
        lt_of_lt_of_le (Metric.mem_ball.1 hu) ((min_le_left _ _).trans (min_le_right _ _))
      rw [heq_ball hu2, hE_eq]
      have hlip_δ : LipschitzOnWith K (fderiv ℝ θ) (Metric.ball uStar δ) :=
        hlip_fderiv.mono (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)))
      have hbound := norm_sub_fderiv_le_of_lipschitzOnWith_fderiv hθ0 hδ_pos
        (fun x hx ↦ hdiff_ball (y := x)
          (lt_of_lt_of_le (Metric.mem_ball.1 hx) (min_le_right (min r₁ r₂) r₃)))
        hlip_δ hu
      refine hbound.trans ?_
      have hKL : (K : ℝ) ≤ L := le_add_of_nonneg_right zero_le_one
      exact mul_le_mul_of_nonneg_right hKL (sq_nonneg _)
  }⟩

/-- Minimum allowable decay fraction $s_{\min}$ in `main_final.tex` lines 360–362. -/
@[expose] noncomputable def sMin (e1 L δ : ℝ) : ℝ :=
  if δ ≥ e1 / L then 0 else 1 - δ * L / e1

/-- Definitional unfolding of `sMin`. -/
theorem sMin_def :
    sMin = fun e1 L δ ↦ if δ ≥ e1 / L then 0 else 1 - δ * L / e1 := rfl

/-- Evaluation of `sMin`. -/
@[simp, grind =]
theorem sMin_apply (e1 L δ : ℝ) :
    sMin e1 L δ = if δ ≥ e1 / L then 0 else 1 - δ * L / e1 := rfl

private lemma norm_sub_lt_delta_of_mem_Ioc_sMin
    {n_u : ℕ} {u_t uStar : EuclideanSpace ℝ (Fin n_u)} {e1 L δ s : ℝ}
    (he1 : 0 < e1) (hL : 0 < L) (hδ : 0 < δ)
    (hs : s ∈ Set.Ioc (sMin e1 L δ) 1)
    (hu : ‖u_t - uStar‖ ≤ (e1 / L) * (1 - s)) :
    u_t ∈ Metric.ball uStar δ := by
  rw [Metric.mem_ball, dist_eq_norm]
  have hs_gt : sMin e1 L δ < s := hs.1
  have he1L : 0 < e1 / L := div_pos he1 hL
  by_cases hcase : δ ≥ e1 / L
  · rw [sMin_apply, ite_eq_left_iff.mpr (fun hnot ↦ absurd hcase hnot)] at hs_gt
    have h1s : 1 - s < 1 := by linarith
    calc ‖u_t - uStar‖ ≤ (e1 / L) * (1 - s) := hu
      _ < (e1 / L) * 1 := mul_lt_mul_of_pos_left h1s he1L
      _ = e1 / L := mul_one _
      _ ≤ δ := hcase
  · rw [sMin_apply, ite_eq_right_iff.mpr (fun hpos ↦ absurd hpos hcase)] at hs_gt
    have h1s : 1 - s < δ * L / e1 := by linarith
    have hprod : (e1 / L) * (δ * L / e1) = δ := by
      field_simp [he1.ne', hL.ne']
    calc ‖u_t - uStar‖ ≤ (e1 / L) * (1 - s) := hu
      _ < (e1 / L) * (δ * L / e1) := mul_lt_mul_of_pos_left h1s he1L
      _ = δ := hprod

/-- **Closed-loop controller Lyapunov derivative bound** (`main_final.tex` Eq. (517),
`\label{bound-for-Vdot}`):
along a trajectory $(x(t), u(t))$ with $\dot{u}(t) = \eta F_\beta(x(t), u(t))$ inside
$\|u(t) - u^*\| \le \frac{e_1}{L}(1 - s)$ for $s \in (s_{\min}, 1]$, the scaled Lyapunov
function $\frac{1}{\eta} V_\kappa(u(t))$ satisfies
$$\frac{d}{dt}\left(\frac{1}{\eta} V_\kappa(u(t))\right) \le
-\kappa s \|u(t) - u^*\|^2 +
\frac{\kappa \ell_{F_x}}{e_1} \|u(t) - u^*\| \|x(t) - h(u(t), w)\|.$$ -/
theorem deriv_controllerLyapunov_le
    {n n_u n_w p m : ℕ} {plant : PlantModel n n_u n_w}
    {ss : HasSteadyStateMap plant} {prob : ControlProblem n n_u p m} {β : ℝ}
    {w : EuclideanSpace ℝ (Fin n_w)} {uStar : EuclideanSpace ℝ (Fin n_u)}
    (data : ControllerLyapunovData ss prob β w uStar)
    {η κ s l_Fx : ℝ} (hη : 0 < η) (hκ : 0 < κ)
    (hs : s ∈ Set.Ioc (sMin data.e1 data.L data.δ) 1)
    {u : ℝ → EuclideanSpace ℝ (Fin n_u)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {I : Set ℝ} {t : ℝ}
    (hu_deriv : HasDerivWithinAt u (η • safeGradientController ss prob β (x t) (u t)) I t)
    (hu_ball : ‖u t - uStar‖ ≤ (data.e1 / data.L) * (1 - s))
    (hFx_lip : ‖safeGradientController ss prob β (x t) (u t) -
      safeGradientController ss prob β (ss.h (u t) w) (u t)‖ ≤
        l_Fx * ‖x t - ss.h (u t) w‖) :
    ∃ dV : ℝ,
      HasDerivWithinAt (fun τ ↦ (1 / η) * data.V κ (u τ)) dV I t ∧
      dV ≤ -κ * s * ‖u t - uStar‖ ^ 2 +
        (κ * l_Fx / data.e1) * ‖u t - uStar‖ * ‖x t - ss.h (u t) w‖ := by
  let Fxu := safeGradientController ss prob β (x t) (u t)
  let Fu := safeGradientController ss prob β (ss.h (u t) w) (u t)
  let uTilde := u t - uStar
  let gHat := Fu - data.E uTilde
  have hu_shift : HasDerivWithinAt (fun τ ↦ u τ - uStar) (η • Fxu) I t :=
    hu_deriv.sub_const uStar
  have hquad_deriv := data.isHurwitzStable.hasDerivWithinAt_lyapunovQuadratic_comp hu_shift
  have hV_deriv : HasDerivWithinAt (fun τ ↦ (1 / η) * data.V κ (u τ))
      ((1 / η) * (κ * (2 * data.E.lyapunovBilinForm uTilde (η • Fxu)))) I t := by
    simpa only [ControllerLyapunovData.V_apply] using
      (hquad_deriv.const_mul κ).const_mul (1 / η)
  let dV : ℝ := 2 * κ * data.E.lyapunovBilinForm uTilde Fxu
  have hdV_eq : (1 / η) * (κ * (2 * data.E.lyapunovBilinForm uTilde (η • Fxu))) = dV := by
    rw [ContinuousLinearMap.lyapunovBilinForm_smul_right]
    dsimp [dV]
    field_simp [hη.ne']
  rw [hdV_eq] at hV_deriv
  refine ⟨dV, hV_deriv, ?_⟩
  have hdecomp : Fxu = data.E uTilde + gHat + (Fxu - Fu) := by
    dsimp [gHat]
    abel
  have hbilin_split : dV =
      2 * κ * data.E.lyapunovBilinForm uTilde (data.E uTilde) +
      2 * κ * data.E.lyapunovBilinForm uTilde gHat +
      2 * κ * data.E.lyapunovBilinForm uTilde (Fxu - Fu) := by
    dsimp [dV]
    conv_lhs => rw [hdecomp]
    rw [data.isHurwitzStable.lyapunovBilinForm_add_right,
      data.isHurwitzStable.lyapunovBilinForm_add_right]
    ring
  have hterm1 : 2 * κ * data.E.lyapunovBilinForm uTilde (data.E uTilde) =
      -κ * ‖uTilde‖ ^ 2 :=
    data.lyapunov_eq hκ (u t)
  have hu_mem_ball : u t ∈ Metric.ball uStar data.δ :=
    norm_sub_lt_delta_of_mem_Ioc_sMin data.e1_pos data.L_pos data.δ_pos hs hu_ball
  have hgHat_norm : ‖gHat‖ ≤ data.L * ‖uTilde‖ ^ 2 :=
    data.taylor_bound (u t) hu_mem_ball
  have hterm2 : 2 * κ * data.E.lyapunovBilinForm uTilde gHat ≤
      κ * (1 - s) * ‖uTilde‖ ^ 2 := by
    have hb := data.bilin_bound hκ (u t) gHat
    have hcoeff_pos : 0 < κ * data.L / data.e1 := by
      have := data.e1_pos
      have := data.L_pos
      positivity
    calc 2 * κ * data.E.lyapunovBilinForm uTilde gHat
        ≤ 2 * κ * |data.E.lyapunovBilinForm uTilde gHat| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
      _ ≤ (κ / data.e1) * ‖uTilde‖ * ‖gHat‖ := hb
      _ ≤ (κ / data.e1) * ‖uTilde‖ * (data.L * ‖uTilde‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hgHat_norm (by have := data.e1_pos; positivity)
      _ = (κ * data.L / data.e1) * ‖uTilde‖ * ‖uTilde‖ ^ 2 := by ring
      _ ≤ (κ * data.L / data.e1) * ((data.e1 / data.L) * (1 - s)) * ‖uTilde‖ ^ 2 := by
          gcongr
      _ = κ * (1 - s) * ‖uTilde‖ ^ 2 := by
          have := data.e1_pos
          have := data.L_pos
          field_simp [data.e1_pos.ne', data.L_pos.ne']
  have hterm3 : 2 * κ * data.E.lyapunovBilinForm uTilde (Fxu - Fu) ≤
      (κ * l_Fx / data.e1) * ‖uTilde‖ * ‖x t - ss.h (u t) w‖ := by
    have hb := data.bilin_bound hκ (u t) (Fxu - Fu)
    calc 2 * κ * data.E.lyapunovBilinForm uTilde (Fxu - Fu)
        ≤ 2 * κ * |data.E.lyapunovBilinForm uTilde (Fxu - Fu)| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
      _ ≤ (κ / data.e1) * ‖uTilde‖ * ‖Fxu - Fu‖ := hb
      _ ≤ (κ / data.e1) * ‖uTilde‖ * (l_Fx * ‖x t - ss.h (u t) w‖) :=
          mul_le_mul_of_nonneg_left hFx_lip (by have := data.e1_pos; positivity)
      _ = (κ * l_Fx / data.e1) * ‖uTilde‖ * ‖x t - ss.h (u t) w‖ := by ring
  calc dV = 2 * κ * data.E.lyapunovBilinForm uTilde (data.E uTilde) +
            2 * κ * data.E.lyapunovBilinForm uTilde gHat +
            2 * κ * data.E.lyapunovBilinForm uTilde (Fxu - Fu) := hbilin_split
    _ ≤ -κ * ‖uTilde‖ ^ 2 + κ * (1 - s) * ‖uTilde‖ ^ 2 +
          (κ * l_Fx / data.e1) * ‖uTilde‖ * ‖x t - ss.h (u t) w‖ := by linarith
    _ = -κ * s * ‖uTilde‖ ^ 2 +
          (κ * l_Fx / data.e1) * ‖uTilde‖ * ‖x t - ss.h (u t) w‖ := by ring

end ControllerLyapunov

end Papers.arxiv_2311_18020
