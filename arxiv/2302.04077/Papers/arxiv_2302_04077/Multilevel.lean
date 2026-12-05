/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andersen Ang, Hans De Sterck, Stephen
   Vavasis, "MGProx: A Nonsmooth Multigrid Proximal Gradient Method with Adaptive Restriction
   for Strongly Convex Optimization", arXiv:2302.04077, https://arxiv.org/abs/2302.04077, DOI:
   https://doi.org/10.1137/23m1552140. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04077.LinearConvergence
public import Papers.arxiv_2302_04077.SublinearConvergence

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.Strong

/-!
# Multilevel V-Cycle MGProx, Recursive Coarse Descent, Complexity, and FAS Tilt Counterexample

Formalizes Section 4 of Ang, De Sterck, and Vavasis (`arXiv:2302.04077`, `4multilevel.tex:1–124`)
under standard Lean axioms: tilted smoothing (`mgproxTiltedSmoothStep`) and recursive inexact
coarse-angle transfer; executable $L$-level V-cycle `MGProx` (`mgproxVCycleAux`, `mgproxVCycleStep`,
`mgproxVCycleIter`) with `L = 1` specialization, levelwise descent, multi-level fixed-point
preservation, `IsMGProxIterSeq` bridge, $\mathcal{O}(1 / (k + 1))$ sublinear rate, and
$(1 - \mu_0 / L_0)^k$ Prox-PL linear objective and R-linear iterate convergence; per-iteration cost
`mgproxVCycleCost`; a 3-level $\ell_1$ witness; and a 3-level Galerkin counterexample refuting
untitled intermediate `τ`-vectors (`4multilevel.tex:35`, needing `∂F_ℓ - τ_{ℓ-1 → ℓ}` for `ℓ ≥ 1`).
-/

public section
noncomputable section
open Filter Metric Set Topology
open scoped InnerProductSpace NNReal
namespace Papers.arxiv_2302_04077
/-! ### 1. Tilted proximal-gradient smoothing and recursive coarse-angle transfer -/
section TiltedSmoothingAndAngle
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {f g : H → ℝ} {grad_f : H → H} {ψ : H → EReal} {L : ℝ} {γ : ℝ≥0}

/-- Pointwise Fréchet derivative of `mgproxTiltedCoarseObj f τ` with gradient `grad_f x - τ`. -/
theorem hasFDerivAt_mgproxTiltedCoarseObj (τ : H) {x : H}
    (hf : HasFDerivAt f (innerSL ℝ (grad_f x)) x) :
    HasFDerivAt (mgproxTiltedCoarseObj f τ) (innerSL ℝ (grad_f x - τ)) x :=
  (hf.sub (innerSL ℝ τ).hasFDerivAt).congr_fderiv (by ext w; simp)
@[simp, grind =] theorem compositeObj_mgproxTiltedCoarseObj (f : H → ℝ) (ψ : H → EReal) (τ x : H) :
    TauCeti.compositeObj (mgproxTiltedCoarseObj f τ) ψ x =
      mgproxTiltedCoarseObj (TauCeti.compositeObj f ψ) τ x := by
  simp only [TauCeti.compositeObj_def, mgproxTiltedCoarseObj_apply]; ring
/-- Tilted proximal-gradient smoothing step `prox_{γ ψ}(x - γ (grad_f x - τ))`. -/
def mgproxTiltedSmoothStep (grad_f : H → H) (ψ : H → EReal) (γ : ℝ≥0) (τ x : H) : H :=
  TauCeti.proxGradStep (fun z ↦ grad_f z - τ) ψ γ x
theorem mgproxTiltedSmoothStep_def (grad_f : H → H) (ψ : H → EReal) (γ : ℝ≥0) (τ x : H) :
    mgproxTiltedSmoothStep grad_f ψ γ τ x =
      TauCeti.proxGradStep (fun z ↦ grad_f z - τ) ψ γ x := by rfl
@[simp, grind =] theorem mgproxTiltedSmoothStep_apply (grad_f : H → H) (ψ : H → EReal) (γ : ℝ≥0)
    (τ x : H) : mgproxTiltedSmoothStep grad_f ψ γ τ x =
      TauCeti.proxGradStep (fun z ↦ grad_f z - τ) ψ γ x := by rfl
theorem mgproxTiltedSmoothStep_zero_tau (grad_f : H → H) (ψ : H → EReal) (γ : ℝ≥0) (x : H) :
    mgproxTiltedSmoothStep grad_f ψ γ 0 x = TauCeti.proxGradStep grad_f ψ γ x := by simp

variable [CompleteSpace H]
/-- Quadratic sufficient descent of `mgproxTiltedSmoothStep` on tilted `compositeObj f ψ`. -/
theorem mgproxTiltedCoarseObj_mgproxTiltedSmoothStep_le_sub_norm_sub_sq (τ : H)
    (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hf : TauCeti.HasLipschitzGrad L f grad_f)
    (hL : 0 < L) (hγ : (γ : ℝ) = 1 / L) {x : H} (hx : ψ x ≠ ⊤) :
    mgproxTiltedCoarseObj (TauCeti.compositeObj f ψ) τ (mgproxTiltedSmoothStep grad_f ψ γ τ x) ≤
      mgproxTiltedCoarseObj (TauCeti.compositeObj f ψ) τ x -
        L / 2 * ‖mgproxTiltedSmoothStep grad_f ψ γ τ x - x‖ ^ 2 := by
  simpa only [mgproxTiltedSmoothStep_apply, compositeObj_mgproxTiltedCoarseObj] using
    compositeObj_proxGradStep_le_sub_norm_sub_sq hψ hlsc hconv
      (hasLipschitzGrad_mgproxTiltedCoarseObj τ hf) hL hγ hx
theorem mgproxTiltedCoarseObj_mgproxTiltedSmoothStep_le (τ : H) (hψ : TauCeti.IsProper ψ)
    (hlsc : LowerSemicontinuous ψ) (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2})
    (hf : TauCeti.HasLipschitzGrad L f grad_f) (hL : 0 < L) (hγ : (γ : ℝ) = 1 / L) {x : H}
    (hx : ψ x ≠ ⊤) :
    mgproxTiltedCoarseObj (TauCeti.compositeObj f ψ) τ (mgproxTiltedSmoothStep grad_f ψ γ τ x) ≤
      mgproxTiltedCoarseObj (TauCeti.compositeObj f ψ) τ x := by
  have hsq : 0 ≤ L / 2 * ‖mgproxTiltedSmoothStep grad_f ψ γ τ x - x‖ ^ 2 := by positivity
  linarith [mgproxTiltedCoarseObj_mgproxTiltedSmoothStep_le_sub_norm_sub_sq τ hψ hlsc hconv hf hL
    hγ hx]
theorem mgproxTiltedCoarseObj_mgproxTiltedSmoothStep_lt_of_ne (τ : H) (hψ : TauCeti.IsProper ψ)
    (hlsc : LowerSemicontinuous ψ) (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2})
    (hf : TauCeti.HasLipschitzGrad L f grad_f) (hL : 0 < L) (hγ : (γ : ℝ) = 1 / L) {x : H}
    (hx : ψ x ≠ ⊤) (hne : mgproxTiltedSmoothStep grad_f ψ γ τ x ≠ x) :
    mgproxTiltedCoarseObj (TauCeti.compositeObj f ψ) τ (mgproxTiltedSmoothStep grad_f ψ γ τ x) <
      mgproxTiltedCoarseObj (TauCeti.compositeObj f ψ) τ x := by
  simpa only [mgproxTiltedSmoothStep_apply, compositeObj_mgproxTiltedCoarseObj] using
    compositeObj_proxGradStep_lt_of_ne hψ hlsc hconv
      (hasLipschitzGrad_mgproxTiltedCoarseObj τ hf) hL hγ hx hne
/-- Fixed-point optimality characterization for `mgproxTiltedSmoothStep` on `f + g`. -/
theorem mgproxTiltedSmoothStep_eq_self_iff_isMinOn (τ : H) (hf_conv : ConvexOn ℝ univ f)
    (hf_deriv : ∀ z, HasFDerivAt f (innerSL ℝ (grad_f z)) z) (hg_conv : ConvexOn ℝ univ g)
    (hg_lsc : LowerSemicontinuous g) (hγ : 0 < γ) (x : H) :
    mgproxTiltedSmoothStep grad_f (fun y ↦ (g y : EReal)) γ τ x = x ↔
      IsMinOn (mgproxTiltedCoarseObj (fun y ↦ f y + g y) τ) univ x := by
  have hψ_lsc := continuous_coe_real_ereal.comp_lowerSemicontinuous hg_lsc
    EReal.coe_strictMono.monotone
  have hψ_conv : Convex ℝ {p : H × ℝ | (g p.1 : EReal) ≤ p.2} := by
    simpa only [mem_univ, ↓reduceIte] using TauCeti.convexOn_iff_convex_epigraph_ite.1 hg_conv
  rw [mgproxTiltedSmoothStep_apply, TauCeti.proxGradStep_eq_self_iff_forall_erealCompositeObj_le
    (TauCeti.isProper_coe g) hψ_lsc hψ_conv hγ (convexOn_mgproxTiltedCoarseObj τ hf_conv)
    (fun z ↦ hasFDerivAt_mgproxTiltedCoarseObj τ (hf_deriv z)) x, isMinOn_univ_iff]
  refine forall_congr' fun z ↦ ?_
  have hcoe (u : H) : TauCeti.erealCompositeObj (mgproxTiltedCoarseObj f τ) (fun y ↦ ↑(g y)) u =
      ((mgproxTiltedCoarseObj (fun y ↦ f y + g y) τ u : ℝ) : EReal) := by
    simp only [TauCeti.erealCompositeObj_coe, mgproxTiltedCoarseObj_apply]; congr 1; ring
  rw [hcoe x, hcoe z, EReal.coe_le_coe_iff]
/-- Recursive inexact V-cycle coarse-angle negativity and positive-stepsize strict descent. -/
theorem exists_pos_forall_Ioo_tilted_inexact_coarse_descent {H₁ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] {c : ℝ} {R : H →L[ℝ] H₁} {F_next : H₁ → ℝ}
    {τ_in y : H} {τ_next w_next : H₁} (hc : 0 < c) (hf_conv : ConvexOn ℝ univ f)
    (hf_deriv : HasFDerivAt f (innerSL ℝ (grad_f y)) y) (hg_conv : ConvexOn ℝ univ g)
    (hg_cont : ContinuousAt g y) (hR : IsSubdiffSingletonUnder R
      (TauCeti.erealCompositeObj (mgproxTiltedCoarseObj f τ_in) (fun u ↦ (g u : EReal))) y)
    (hτ : τ_next ∈ mgproxTauSet R
      (TauCeti.erealCompositeObj (mgproxTiltedCoarseObj f τ_in) (fun u ↦ (g u : EReal)))
      (fun ξ ↦ (F_next ξ : EReal)) y (R y)) (himp : mgproxTiltedCoarseObj F_next τ_next w_next <
      mgproxTiltedCoarseObj F_next τ_next (R y)) : (∀ s ∈ TauCeti.subdifferential (innerₗ H)
        (TauCeti.erealCompositeObj (mgproxTiltedCoarseObj f τ_in) (fun u ↦ (g u : EReal))) y,
      ⟪s, mgproxCoarseDir (mgproxProlongation c R) (R y) w_next⟫_ℝ < 0) ∧
    ∃ αBar : ℝ, 0 < αBar ∧ ∀ α ∈ Ioo (0 : ℝ) αBar, mgproxTiltedCoarseObj (fun x ↦ f x + g x) τ_in
      (mgproxTrialPt y (mgproxCoarseDir (mgproxProlongation c R) (R y) w_next) α) <
        mgproxTiltedCoarseObj (fun x ↦ f x + g x) τ_in y := by
  refine ⟨fun s hs ↦ (inner_mgproxCoarseDir_lt_zero_of_tiltedCoarseObj_lt hc hR hτ himp hs).1
    |>.trans_lt (inner_mgproxCoarseDir_lt_zero_of_tiltedCoarseObj_lt hc hR hτ himp hs).2, ?_⟩
  obtain ⟨αBar, hαBar, hstep⟩ := exists_pos_forall_Ioo_inexact_coarse_descent
    (grad_f₀ := fun z ↦ grad_f z - τ_in) hc (convexOn_mgproxTiltedCoarseObj τ_in hf_conv)
    (hasFDerivAt_mgproxTiltedCoarseObj τ_in hf_deriv) hg_conv hg_cont hR hτ himp
  exact ⟨αBar, hαBar, fun α hα ↦ by
    have hlt := hstep α hα; dsimp only at hlt; simp only [mgproxTiltedCoarseObj_apply] at hlt ⊢
    linarith⟩
end TiltedSmoothingAndAngle
/-! ### 2. Executable $L$-level V-cycle `MGProx` and global convergence -/
section ExecutableMultilevelVCycle
universe u
variable {ι : ℕ → Type u} [∀ ℓ, Fintype (ι ℓ)]
section VCycleDefs
variable (f : ∀ ℓ, EuclideanSpace ℝ (ι ℓ) → ℝ)
  (grad_f : ∀ ℓ, EuclideanSpace ℝ (ι ℓ) → EuclideanSpace ℝ (ι ℓ)) (g_coord : ∀ ℓ, ι ℓ → ℝ → ℝ)
  (γ : ℕ → ℝ≥0) (c : ℕ → ℝ) (Rbar : ∀ ℓ, EuclideanSpace ℝ (ι ℓ) →L[ℝ] EuclideanSpace ℝ (ι (ℓ + 1)))
  (N : ℕ)
/-- Structural recursion for an $L$-level `MGProx` V-cycle with remaining coarse depth at `ℓ`. -/
def mgproxVCycleAux : ℕ → ∀ ℓ : ℕ, EuclideanSpace ℝ (ι ℓ) → EuclideanSpace ℝ (ι ℓ) →
    EuclideanSpace ℝ (ι ℓ)
  | 0, ℓ, τ_in, _ => Classical.epsilon fun ξ : EuclideanSpace ℝ (ι ℓ) ↦
      IsMinOn (mgproxTiltedCoarseObj (fun u ↦ f ℓ u + separableObj (g_coord ℓ) u) τ_in) univ ξ
  | m + 1, ℓ, τ_in, x_ℓ =>
    let ψ_ℓ := separableERealObj (fun i s ↦ (g_coord ℓ i s : EReal))
    let ψ_next := separableERealObj (fun i s ↦ (g_coord (ℓ + 1) i s : EReal))
    let y_ℓ := mgproxTiltedSmoothStep (grad_f ℓ) ψ_ℓ (γ ℓ) τ_in x_ℓ
    let R_ℓ := adaptiveRestriction (Rbar ℓ) (fun i s ↦ (g_coord ℓ i s : EReal)) y_ℓ
    let τ_next := Classical.epsilon fun t : EuclideanSpace ℝ (ι (ℓ + 1)) ↦
      t ∈ mgproxTauSet R_ℓ (TauCeti.erealCompositeObj (mgproxTiltedCoarseObj (f ℓ) τ_in) ψ_ℓ)
        (TauCeti.erealCompositeObj (f (ℓ + 1)) ψ_next) y_ℓ (R_ℓ y_ℓ)
    mgproxTiltedSmoothStep (grad_f ℓ) ψ_ℓ (γ ℓ) τ_in
      (mgproxBacktrackStep (mgproxTiltedCoarseObj (TauCeti.compositeObj (f ℓ) ψ_ℓ) τ_in) y_ℓ
        (mgproxCoarseDir (mgproxProlongation (c ℓ) R_ℓ) (R_ℓ y_ℓ)
          (mgproxVCycleAux m (ℓ + 1) τ_next (R_ℓ y_ℓ))) N)
@[simp, grind =] theorem mgproxVCycleAux_zero (ℓ : ℕ) (τ_in x_ℓ : EuclideanSpace ℝ (ι ℓ)) :
    mgproxVCycleAux f grad_f g_coord γ c Rbar N 0 ℓ τ_in x_ℓ = Classical.epsilon fun ξ ↦
      IsMinOn (mgproxTiltedCoarseObj (fun u ↦ f ℓ u + separableObj (g_coord ℓ) u) τ_in) univ ξ :=
  by rfl
theorem mgproxVCycleAux_succ (m ℓ : ℕ) (τ_in x_ℓ : EuclideanSpace ℝ (ι ℓ)) :
    mgproxVCycleAux f grad_f g_coord γ c Rbar N (m + 1) ℓ τ_in x_ℓ =
      let ψ_ℓ := separableERealObj (fun i s ↦ (g_coord ℓ i s : EReal))
      let ψ_next := separableERealObj (fun i s ↦ (g_coord (ℓ + 1) i s : EReal))
      let y_ℓ := mgproxTiltedSmoothStep (grad_f ℓ) ψ_ℓ (γ ℓ) τ_in x_ℓ
      let R_ℓ := adaptiveRestriction (Rbar ℓ) (fun i s ↦ (g_coord ℓ i s : EReal)) y_ℓ
      let τ_next := Classical.epsilon fun t : EuclideanSpace ℝ (ι (ℓ + 1)) ↦
        t ∈ mgproxTauSet R_ℓ (TauCeti.erealCompositeObj (mgproxTiltedCoarseObj (f ℓ) τ_in) ψ_ℓ)
          (TauCeti.erealCompositeObj (f (ℓ + 1)) ψ_next) y_ℓ (R_ℓ y_ℓ)
      mgproxTiltedSmoothStep (grad_f ℓ) ψ_ℓ (γ ℓ) τ_in
        (mgproxBacktrackStep (mgproxTiltedCoarseObj (TauCeti.compositeObj (f ℓ) ψ_ℓ) τ_in) y_ℓ
          (mgproxCoarseDir (mgproxProlongation (c ℓ) R_ℓ) (R_ℓ y_ℓ)
            (mgproxVCycleAux f grad_f g_coord γ c Rbar N m (ℓ + 1) τ_next (R_ℓ y_ℓ))) N) := by rfl
theorem mgproxVCycleAux_def (rem ℓ : ℕ) (τ_in x_ℓ : EuclideanSpace ℝ (ι ℓ)) :
    mgproxVCycleAux f grad_f g_coord γ c Rbar N rem ℓ τ_in x_ℓ =
      Nat.casesOn rem (Classical.epsilon fun ξ : EuclideanSpace ℝ (ι ℓ) ↦
        IsMinOn (mgproxTiltedCoarseObj (fun u ↦ f ℓ u + separableObj (g_coord ℓ) u) τ_in) univ ξ)
        (fun m ↦ mgproxVCycleAux f grad_f g_coord γ c Rbar N (m + 1) ℓ τ_in x_ℓ) := by
  cases rem <;> rfl
/-- Single outer $L$-level V-cycle `MGProx` step on level `0` with zero incoming tilt. -/
def mgproxVCycleStep (L : ℕ) (x₀ : EuclideanSpace ℝ (ι 0)) : EuclideanSpace ℝ (ι 0) :=
  mgproxVCycleAux f grad_f g_coord γ c Rbar N L 0 0 x₀
theorem mgproxVCycleStep_def (L : ℕ) (x₀ : EuclideanSpace ℝ (ι 0)) :
    mgproxVCycleStep f grad_f g_coord γ c Rbar N L x₀ =
      mgproxVCycleAux f grad_f g_coord γ c Rbar N L 0 0 x₀ := by rfl
@[simp, grind =] theorem mgproxVCycleStep_apply (L : ℕ) (x₀ : EuclideanSpace ℝ (ι 0)) :
    mgproxVCycleStep f grad_f g_coord γ c Rbar N L x₀ =
      mgproxVCycleAux f grad_f g_coord γ c Rbar N L 0 0 x₀ := by rfl
/-- Iterate sequence generated by $L$-level V-cycle `MGProx` starting from `x_init`. -/
def mgproxVCycleIter (L : ℕ) (x_init : EuclideanSpace ℝ (ι 0)) : ℕ → EuclideanSpace ℝ (ι 0)
  | 0 => x_init
  | k + 1 => mgproxVCycleStep f grad_f g_coord γ c Rbar N L (mgproxVCycleIter L x_init k)
@[simp, grind =] theorem mgproxVCycleIter_zero (L : ℕ) (x_init : EuclideanSpace ℝ (ι 0)) :
    mgproxVCycleIter f grad_f g_coord γ c Rbar N L x_init 0 = x_init := by rfl
@[simp, grind =] theorem mgproxVCycleIter_succ (L : ℕ) (x_init : EuclideanSpace ℝ (ι 0)) (k : ℕ) :
    mgproxVCycleIter f grad_f g_coord γ c Rbar N L x_init (k + 1) = mgproxVCycleStep f grad_f
      g_coord γ c Rbar N L (mgproxVCycleIter f grad_f g_coord γ c Rbar N L x_init k) := by rfl
theorem mgproxVCycleIter_def (L : ℕ) (x_init : EuclideanSpace ℝ (ι 0)) (k : ℕ) :
    mgproxVCycleIter f grad_f g_coord γ c Rbar N L x_init k =
      Nat.casesOn k x_init (fun m ↦ mgproxVCycleStep f grad_f g_coord γ c Rbar N L
        (mgproxVCycleIter f grad_f g_coord γ c Rbar N L x_init m)) := by cases k <;> rfl
/-- At `L = 1`, `mgproxVCycleStep` specializes identically to `mgproxTwoLevelStepExec`. -/
theorem mgproxVCycleStep_one_eq_twoLevelStepExec (x₀ : EuclideanSpace ℝ (ι 0)) :
    mgproxVCycleStep f grad_f g_coord γ c Rbar N 1 x₀ =
      mgproxTwoLevelStepExec (f 0) (grad_f 0) (g_coord 0) (γ 0) (c 0) (Rbar 0)
        (fun u ↦ f 1 u + separableObj (g_coord 1) u) N x₀ := by
  rw [mgproxVCycleStep_def, mgproxVCycleAux_succ, mgproxTwoLevelStepExec_def]; dsimp only
  rw [mgproxTwoLevelCoarseStep_def]; dsimp only
  have hf0 : mgproxTiltedCoarseObj (f 0) 0 = f 0 := funext (mgproxTiltedCoarseObj_zero_tau (f 0))
  have hcomp0 := funext (mgproxTiltedCoarseObj_zero_tau
    (TauCeti.compositeObj (f 0) (separableERealObj (fun i s ↦ (g_coord 0 i s : EReal)))))
  have hF1 : TauCeti.erealCompositeObj (f 1)
      (separableERealObj (fun i s ↦ (g_coord 1 i s : EReal))) =
      fun ξ ↦ ((f 1 ξ + separableObj (g_coord 1) ξ : ℝ) : EReal) := by
    rw [funext (separableERealObj_coe (g_coord 1))]; ext ξ; rw [TauCeti.erealCompositeObj_coe]
  simp only [mgproxTiltedSmoothStep_zero_tau, mgproxVCycleAux_zero, hf0, hcomp0, hF1]
theorem mgproxVCycleIter_one_eq_twoLevelIter (x_init : EuclideanSpace ℝ (ι 0)) (k : ℕ) :
    mgproxVCycleIter f grad_f g_coord γ c Rbar N 1 x_init k =
      mgproxTwoLevelIter (f 0) (grad_f 0) (g_coord 0) (γ 0) (c 0) (Rbar 0)
        (fun u ↦ f 1 u + separableObj (g_coord 1) u) N x_init k := by
  induction k with | zero => rfl | succ _ ih =>
    rw [mgproxVCycleIter_succ, mgproxTwoLevelIter_succ, ih,
      mgproxVCycleStep_one_eq_twoLevelStepExec]
end VCycleDefs
private lemma convexOn_separableObj_level {m : Type u} [Fintype m] {g : m → ℝ → ℝ}
    (hg : ∀ i : m, ConvexOn ℝ univ (g i)) : ConvexOn ℝ univ (separableObj g) :=
  ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    simp only [separableObj_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ by
      simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
        (hg i).2 (mem_univ (x i)) (mem_univ (y i)) ha hb hab⟩
private lemma continuous_of_convexOn_euclid {m : Type u} [Finite m] {h : EuclideanSpace ℝ m → ℝ}
    (hh : ConvexOn ℝ univ h) : Continuous h := by
  cases nonempty_fintype m
  exact PaperLib.Optimization.continuous_of_isWeaklyConvexOn_finiteDimensional (ρ := 0) <|
    PaperLib.Optimization.isWeaklyConvexOn_iff.2
      ⟨le_rfl, by simpa only [zero_div, zero_mul, add_zero] using hh⟩
private lemma separableERealObj_coe_props {m : Type u} [Fintype m] {g : m → ℝ → ℝ}
    (hg : ∀ i : m, ConvexOn ℝ univ (g i)) :
    let ψ := separableERealObj (fun i s ↦ (g i s : EReal))
    TauCeti.IsProper ψ ∧ LowerSemicontinuous ψ ∧
      Convex ℝ {p : EuclideanSpace ℝ m × ℝ | ψ p.1 ≤ p.2} ∧ ∀ u, ψ u ≠ ⊤ := by
  have heq : separableERealObj (fun i s ↦ (g i s : EReal)) = fun u ↦ (separableObj g u : EReal) :=
    funext (separableERealObj_coe g)
  have hconv := convexOn_separableObj_level hg
  refine ⟨heq ▸ TauCeti.isProper_coe _, ?_, ?_, fun u ↦ by rw [heq]; exact EReal.coe_ne_top _⟩
  · rw [heq]; exact continuous_coe_real_ereal.comp_lowerSemicontinuous
      (continuous_of_convexOn_euclid hconv).lowerSemicontinuous EReal.coe_strictMono.monotone
  · rw [heq]; simpa only [mem_univ, ↓reduceIte] using
      TauCeti.convexOn_iff_convex_epigraph_ite.1 hconv
variable {f : ∀ ℓ, EuclideanSpace ℝ (ι ℓ) → ℝ}
  {grad_f : ∀ ℓ, EuclideanSpace ℝ (ι ℓ) → EuclideanSpace ℝ (ι ℓ)}
  {g_coord : ∀ ℓ, ι ℓ → ℝ → ℝ} {γ : ℕ → ℝ≥0} (c : ℕ → ℝ)
  (Rbar : ∀ ℓ, EuclideanSpace ℝ (ι ℓ) →L[ℝ] EuclideanSpace ℝ (ι (ℓ + 1))) (N : ℕ)
/-- Recursive levelwise descent of `mgproxVCycleAux` on `mgproxTiltedCoarseObj F_ℓ τ_in`. -/
theorem mgproxTiltedCoarseObj_mgproxVCycleAux_le {L_ℓ μ_coarse : ℝ} (rem ℓ : ℕ)
    (h_smooth : 1 ≤ rem → 0 < L_ℓ ∧ TauCeti.HasLipschitzGrad L_ℓ (f ℓ) (grad_f ℓ) ∧
      (γ ℓ : ℝ) = 1 / L_ℓ ∧ ∀ i, ConvexOn ℝ univ (g_coord ℓ i))
    (h_coarsest : rem = 0 → 0 < μ_coarse ∧
      StrongConvexOn univ μ_coarse (fun u ↦ f ℓ u + separableObj (g_coord ℓ) u) ∧
      Continuous (f ℓ) ∧ ∀ i, ConvexOn ℝ univ (g_coord ℓ i))
    (τ_in x_ℓ : EuclideanSpace ℝ (ι ℓ)) : let F_ℓ := fun u ↦ f ℓ u + separableObj (g_coord ℓ) u
    mgproxTiltedCoarseObj F_ℓ τ_in (mgproxVCycleAux f grad_f g_coord γ c Rbar N rem ℓ τ_in x_ℓ) ≤
      mgproxTiltedCoarseObj F_ℓ τ_in x_ℓ := by
  dsimp only; cases rem with
  | zero =>
    obtain ⟨hμ, hsc, hf_cont, hg_conv⟩ := h_coarsest rfl; rw [mgproxVCycleAux_zero]
    exact Classical.epsilon_spec (existsUnique_isMinOn_mgproxTiltedCoarseObj τ_in hμ hsc
      (hf_cont.add (continuous_of_convexOn_euclid (convexOn_separableObj_level hg_conv)))).exists
      (mem_univ x_ℓ)
  | succ m =>
    obtain ⟨hL, hf_lip, hγ_eq, hg_conv⟩ := h_smooth (Nat.succ_pos m)
    obtain ⟨hψ_prop, hψ_lsc, hψ_conv, hdom⟩ := separableERealObj_coe_props hg_conv
    have hcomp_eq : TauCeti.compositeObj (f ℓ)
        (separableERealObj (fun i s ↦ (g_coord ℓ i s : EReal))) =
        fun u ↦ f ℓ u + separableObj (g_coord ℓ) u := by
      rw [funext (separableERealObj_coe (g_coord ℓ))]; ext u; rw [TauCeti.compositeObj_coe]
    rw [mgproxVCycleAux_succ]; dsimp only; rw [← hcomp_eq]
    exact (mgproxTiltedCoarseObj_mgproxTiltedSmoothStep_le τ_in hψ_prop hψ_lsc hψ_conv hf_lip hL
      hγ_eq (hdom _)).trans ((apply_mgproxBacktrackStep_le _ _ _ N).trans
        (mgproxTiltedCoarseObj_mgproxTiltedSmoothStep_le τ_in hψ_prop hψ_lsc hψ_conv hf_lip hL
          hγ_eq (hdom x_ℓ)))
theorem mgproxVCycleAux_eq_self_of_isMinOn (rem ℓ : ℕ)
    (hf_conv : ∀ j, ℓ ≤ j → j ≤ ℓ + rem → ConvexOn ℝ univ (f j))
    (hf_deriv : ∀ j, ℓ ≤ j → j < ℓ + rem → ∀ z, HasFDerivAt (f j) (innerSL ℝ (grad_f j z)) z)
    (hg_conv : ∀ j, ℓ ≤ j → j ≤ ℓ + rem → ∀ i, ConvexOn ℝ univ (g_coord j i))
    (hγ_pos : ∀ j, ℓ ≤ j → j < ℓ + rem → 0 < γ j) (h_sc : ∀ j, j = ℓ + rem → ∃ μ_j > 0,
      StrongConvexOn univ μ_j (fun u ↦ f j u + separableObj (g_coord j) u))
    {τ_in x_ℓ : EuclideanSpace ℝ (ι ℓ)} (hmin : IsMinOn (mgproxTiltedCoarseObj
      (fun u ↦ f ℓ u + separableObj (g_coord ℓ) u) τ_in) univ x_ℓ) :
    mgproxVCycleAux f grad_f g_coord γ c Rbar N rem ℓ τ_in x_ℓ = x_ℓ := by
  induction rem generalizing ℓ with
  | zero =>
    obtain ⟨μ_L, hμ_L, hsc_L⟩ := h_sc ℓ (Nat.add_zero ℓ).symm; rw [mgproxVCycleAux_zero]
    exact eq_of_isMinOn_univ_mgproxTiltedCoarseObj hμ_L hsc_L
      (Classical.epsilon_spec ⟨x_ℓ, hmin⟩) hmin
  | succ m ih =>
    let g_ℓ := separableObj (g_coord ℓ)
    let ψ_ℓ := separableERealObj fun i s ↦ (g_coord ℓ i s : EReal)
    let ψ_next := separableERealObj fun i s ↦ (g_coord (ℓ + 1) i s : EReal)
    let F_next := fun u ↦ f (ℓ + 1) u + separableObj (g_coord (ℓ + 1)) u
    let Φ_ℓ := TauCeti.erealCompositeObj (mgproxTiltedCoarseObj (f ℓ) τ_in) fun u ↦ (g_ℓ u : EReal)
    have hψ_ℓ_eq : ψ_ℓ = fun u ↦ (g_ℓ u : EReal) := funext (separableERealObj_coe (g_coord ℓ))
    have hF_next_ereal : TauCeti.erealCompositeObj (f (ℓ + 1)) ψ_next = fun ξ ↦ ↑(F_next ξ) := by
      dsimp only [ψ_next, F_next]; rw [funext (separableERealObj_coe _)]
      ext ξ; rw [TauCeti.erealCompositeObj_coe]
    have hf_ℓ_conv := hf_conv ℓ le_rfl (by omega); have hf_ℓ_deriv := hf_deriv ℓ le_rfl (by omega)
    have hg_ℓ_conv := convexOn_separableObj_level (hg_conv ℓ le_rfl (by omega))
    have hg_ℓ_cont := continuous_of_convexOn_euclid hg_ℓ_conv
    have hF_next_conv := (hf_conv (ℓ + 1) (by omega) (by omega)).add
      (convexOn_separableObj_level (hg_conv (ℓ + 1) (by omega) (by omega)))
    have hmin' : IsMinOn (fun u ↦ mgproxTiltedCoarseObj (f ℓ) τ_in u + g_ℓ u) univ x_ℓ := by
      rw [isMinOn_univ_iff] at hmin ⊢; intro u; have h := hmin u
      simp only [mgproxTiltedCoarseObj_apply, g_ℓ] at h ⊢; linarith
    have hy_ℓ : mgproxTiltedSmoothStep (grad_f ℓ) ψ_ℓ (γ ℓ) τ_in x_ℓ = x_ℓ := by
      rw [hψ_ℓ_eq]; exact (mgproxTiltedSmoothStep_eq_self_iff_isMinOn τ_in hf_ℓ_conv hf_ℓ_deriv
        hg_ℓ_conv hg_ℓ_cont.lowerSemicontinuous (hγ_pos ℓ le_rfl (by omega)) x_ℓ).2 hmin
    rw [mgproxVCycleAux_succ]; dsimp only; rw [hy_ℓ]
    let R_ℓ := adaptiveRestriction (Rbar ℓ) (fun i s ↦ (g_coord ℓ i s : EReal)) x_ℓ
    obtain ⟨_, _, hψ_ℓ_conv, _⟩ := separableERealObj_coe_props (hg_conv ℓ le_rfl (by omega))
    have hR_sing : IsSubdiffSingletonUnder R_ℓ Φ_ℓ x_ℓ := by
      dsimp only [Φ_ℓ]; rw [← hψ_ℓ_eq]
      exact isSubdiffSingletonUnder_erealCompositeObj (grad_f := fun z ↦ grad_f ℓ z - τ_in)
        (convexOn_mgproxTiltedCoarseObj τ_in hf_ℓ_conv)
        (hasFDerivAt_mgproxTiltedCoarseObj τ_in (hf_ℓ_deriv x_ℓ)) hψ_ℓ_conv
        (isSubdiffSingletonUnder_adaptiveRestriction (Rbar ℓ)
          (fun _ ↦ EReal.coe_ne_top _) (fun _ _ ↦ EReal.coe_ne_bot _))
    have hτ_ne : (mgproxTauSet R_ℓ
        (TauCeti.erealCompositeObj (mgproxTiltedCoarseObj (f ℓ) τ_in) ψ_ℓ)
        (TauCeti.erealCompositeObj (f (ℓ + 1)) ψ_next) x_ℓ (R_ℓ x_ℓ)).Nonempty := by
      rw [hψ_ℓ_eq, hF_next_ereal]
      exact nonempty_mgproxTauSet_composite (grad_f₀ := fun z ↦ grad_f ℓ z - τ_in) R_ℓ
        (convexOn_mgproxTiltedCoarseObj τ_in hf_ℓ_conv)
        (hasFDerivAt_mgproxTiltedCoarseObj τ_in (hf_ℓ_deriv x_ℓ)) hg_ℓ_conv hg_ℓ_cont.continuousAt
        hF_next_conv (continuous_of_convexOn_euclid hF_next_conv).continuousAt
    let τ_next := Classical.epsilon fun t : EuclideanSpace ℝ (ι (ℓ + 1)) ↦
      t ∈ mgproxTauSet R_ℓ (TauCeti.erealCompositeObj (mgproxTiltedCoarseObj (f ℓ) τ_in) ψ_ℓ)
        (TauCeti.erealCompositeObj (f (ℓ + 1)) ψ_next) x_ℓ (R_ℓ x_ℓ)
    have hτ_mem : τ_next ∈ mgproxTauSet R_ℓ Φ_ℓ (fun ξ ↦ (F_next ξ : EReal)) x_ℓ (R_ℓ x_ℓ) := by
      dsimp only [Φ_ℓ]; rw [← hψ_ℓ_eq, ← hF_next_ereal]; exact Classical.epsilon_spec hτ_ne
    have hx_next_min := (isMinOn_univ_mgproxTiltedCoarseObj_iff_mem_subdifferential F_next τ_next
      (R_ℓ x_ℓ)).2 (mem_subdifferential_coarse_of_isMinOn_of_mem_mgproxTauSet hmin' hR_sing hτ_mem)
    have hw_next := ih (ℓ + 1) (fun j _ _ ↦ hf_conv j (by omega) (by omega))
      (fun j _ _ ↦ hf_deriv j (by omega) (by omega)) (fun j _ _ ↦ hg_conv j (by omega) (by omega))
      (fun j _ _ ↦ hγ_pos j (by omega) (by omega)) (fun j _ ↦ h_sc j (by omega)) hx_next_min
    change mgproxTiltedSmoothStep (grad_f ℓ) ψ_ℓ (γ ℓ) τ_in
      (mgproxBacktrackStep (mgproxTiltedCoarseObj (TauCeti.compositeObj (f ℓ) ψ_ℓ) τ_in) x_ℓ
        (mgproxCoarseDir (mgproxProlongation (c ℓ) R_ℓ) (R_ℓ x_ℓ)
          (mgproxVCycleAux f grad_f g_coord γ c Rbar N m (ℓ + 1) τ_next (R_ℓ x_ℓ))) N) = x_ℓ
    rw [hw_next, mgproxCoarseDir_self, mgproxBacktrackStep_zero_dir, hy_ℓ]
/-- Multi-level fixed-point preservation of `mgproxVCycleStep` and `mgproxVCycleIter` (`1 ≤ L`). -/
theorem mgproxVCycleStep_eq_self_of_isMinOn {L : ℕ} {μ : ℕ → ℝ} (hL : 1 ≤ L)
    (hf_conv : ∀ ℓ, ℓ ≤ L → ConvexOn ℝ univ (f ℓ))
    (hf_deriv : ∀ ℓ, ℓ < L → ∀ z, HasFDerivAt (f ℓ) (innerSL ℝ (grad_f ℓ z)) z)
    (hg_conv : ∀ ℓ, ℓ ≤ L → ∀ i, ConvexOn ℝ univ (g_coord ℓ i)) (hγ_pos : ∀ ℓ, ℓ < L → 0 < γ ℓ)
    (h_sc : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ L → 0 < μ ℓ ∧
      StrongConvexOn univ (μ ℓ) (fun u ↦ f ℓ u + separableObj (g_coord ℓ) u))
    {xStar : EuclideanSpace ℝ (ι 0)}
    (hmin : IsMinOn (fun u ↦ f 0 u + separableObj (g_coord 0) u) univ xStar) :
    mgproxVCycleStep f grad_f g_coord γ c Rbar N L xStar = xStar ∧
      ∀ k : ℕ, mgproxVCycleIter f grad_f g_coord γ c Rbar N L xStar k = xStar := by
  have hstep : mgproxVCycleStep f grad_f g_coord γ c Rbar N L xStar = xStar :=
    mgproxVCycleAux_eq_self_of_isMinOn c Rbar N L 0 (fun j _ _ ↦ hf_conv j (by omega))
      (fun j _ _ ↦ hf_deriv j (by omega)) (fun j _ _ ↦ hg_conv j (by omega))
      (fun j _ _ ↦ hγ_pos j (by omega))
      (fun j _ ↦ ⟨μ j, (h_sc j (by omega) (by omega)).1, (h_sc j (by omega) (by omega)).2⟩)
      (by simpa only [funext (mgproxTiltedCoarseObj_zero_tau _)] using hmin)
  exact ⟨hstep, fun k ↦ Nat.rec rfl (fun _ ih ↦ by rw [mgproxVCycleIter_succ, ih, hstep]) k⟩
/-- Trajectory bridge: for every `1 ≤ L`, `mgproxVCycleIter` satisfies `IsMGProxIterSeq` on `0`. -/
theorem isMGProxIterSeq_mgproxVCycleIter {L : ℕ} (hL : 1 ≤ L) (x_init : EuclideanSpace ℝ (ι 0)) :
    ∃ y₀ z₀ : ℕ → EuclideanSpace ℝ (ι 0),
      IsMGProxIterSeq (f 0) (grad_f 0) (separableERealObj (fun i s ↦ (g_coord 0 i s : EReal)))
        (γ 0) (mgproxVCycleIter f grad_f g_coord γ c Rbar N L x_init) y₀ z₀ := by
  cases L with
  | zero => omega
  | succ m =>
    let ψ_0 := separableERealObj (fun i s ↦ (g_coord 0 i s : EReal))
    let ψ_1 := separableERealObj (fun i s ↦ (g_coord 1 i s : EReal))
    let ySeq := fun k ↦ TauCeti.proxGradStep (grad_f 0) ψ_0 (γ 0)
      (mgproxVCycleIter f grad_f g_coord γ c Rbar N (m + 1) x_init k)
    let zSeq : ℕ → EuclideanSpace ℝ (ι 0) := fun k ↦
      let R_0 := adaptiveRestriction (Rbar 0) (fun i s ↦ (g_coord 0 i s : EReal)) (ySeq k)
      let τ_next := Classical.epsilon fun t : EuclideanSpace ℝ (ι 1) ↦
        t ∈ mgproxTauSet R_0 (TauCeti.erealCompositeObj (mgproxTiltedCoarseObj (f 0) 0) ψ_0)
          (TauCeti.erealCompositeObj (f 1) ψ_1) (ySeq k) (R_0 (ySeq k))
      mgproxBacktrackStep (mgproxTiltedCoarseObj (TauCeti.compositeObj (f 0) ψ_0) 0) (ySeq k)
        (mgproxCoarseDir (mgproxProlongation (c 0) R_0) (R_0 (ySeq k))
          (mgproxVCycleAux f grad_f g_coord γ c Rbar N m 1 τ_next (R_0 (ySeq k)))) N
    refine ⟨ySeq, zSeq, fun k ↦ ⟨rfl, by rw [separableERealObj_coe]; exact EReal.coe_ne_top _,
      by simpa only [mgproxTiltedCoarseObj_zero_tau] using
        apply_mgproxBacktrackStep_le (mgproxTiltedCoarseObj (TauCeti.compositeObj (f 0) ψ_0) 0)
          (ySeq k) _ N, ?_⟩⟩
    rw [mgproxVCycleIter_succ, mgproxVCycleStep_def, mgproxVCycleAux_succ]
    simp only [mgproxTiltedSmoothStep_zero_tau]; rfl
/-- End-to-end global $\mathcal{O}(1 / (k + 1))$ sublinear rate for $L$-level V-cycle `MGProx`. -/
theorem compositeObj_mgproxVCycleIter_sub_le_max_div_succ {L : ℕ} {μ₀ L₀ : ℝ} (hL : 1 ≤ L)
    (hμ₀ : 0 < μ₀) (hf₀_sc : StrongConvexOn univ μ₀ (f 0))
    (hf₀_lip : TauCeti.HasLipschitzGrad L₀ (f 0) (grad_f 0))
    (hg₀_conv : ∀ i : ι 0, ConvexOn ℝ univ (g_coord 0 i)) (hL₀ : 0 < L₀) (hγ₀ : (γ 0 : ℝ) = 1 / L₀)
    {xStar : EuclideanSpace ℝ (ι 0)}
    (hxStar_min : IsMinOn (fun x ↦ f 0 x + separableObj (g_coord 0) x) univ xStar)
    (x_init : EuclideanSpace ℝ (ι 0)) (k : ℕ) :
    let ψ₀ := separableERealObj (fun i s ↦ (g_coord 0 i s : EReal))
    TauCeti.compositeObj (f 0) ψ₀ (mgproxVCycleIter f grad_f g_coord γ c Rbar N L x_init k) -
      TauCeti.compositeObj (f 0) ψ₀ xStar ≤ max (8 * mgproxSublevelDiam (f 0) ψ₀ x_init ^ 2 * L₀)
        (TauCeti.compositeObj (f 0) ψ₀ x_init - TauCeti.compositeObj (f 0) ψ₀ xStar) / (k + 1) := by
  dsimp only; obtain ⟨y₀, z₀, hseq⟩ := isMGProxIterSeq_mgproxVCycleIter c Rbar N hL x_init
  rw [funext (separableERealObj_coe (g_coord 0))] at hseq ⊢
  simpa only [mgproxVCycleIter_zero, TauCeti.compositeObj_coe] using hseq.add_sub_le_max_div_succ
    hμ₀ hf₀_sc hf₀_lip (convexOn_separableObj_level hg₀_conv)
    (continuous_of_convexOn_euclid (convexOn_separableObj_level hg₀_conv)).lowerSemicontinuous
    hL₀ hγ₀ hxStar_min k
/-- Global Proximal Polyak–Łojasiewicz $(1 - \mu_0 / L_0)^k$ linear rate for `mgproxVCycleIter`. -/
theorem compositeObj_mgproxVCycleIter_sub_le_pow_mul_of_isProxPolyakLojasiewicz {L : ℕ}
    {μ₀ L₀ FStar : ℝ} (hL : 1 ≤ L) (hf₀_lip : TauCeti.HasLipschitzGrad L₀ (f 0) (grad_f 0))
    (hg₀_conv : ∀ i : ι 0, ConvexOn ℝ univ (g_coord 0 i))
    (hpl : IsProxPolyakLojasiewicz μ₀ L₀ (f 0) (grad_f 0)
      (separableERealObj (fun i s ↦ (g_coord 0 i s : EReal))) FStar)
    (hγ₀ : (γ 0 : ℝ) = 1 / L₀) (x_init : EuclideanSpace ℝ (ι 0)) (k : ℕ) :
    let ψ₀ := separableERealObj (fun i s ↦ (g_coord 0 i s : EReal))
    TauCeti.compositeObj (f 0) ψ₀
        (mgproxVCycleIter f grad_f g_coord γ c Rbar N L x_init k) - FStar ≤
      (1 - μ₀ / L₀) ^ k * (TauCeti.compositeObj (f 0) ψ₀ x_init - FStar) := by
  dsimp only; obtain ⟨y₀, z₀, hseq⟩ := isMGProxIterSeq_mgproxVCycleIter c Rbar N hL x_init
  obtain ⟨hprop, hlsc, hconv, hdom⟩ := separableERealObj_coe_props hg₀_conv
  simpa only [mgproxVCycleIter_zero] using
    hseq.compositeObj_sub_le_pow_mul_of_isProxPolyakLojasiewicz hprop hlsc hconv hf₀_lip hpl hγ₀
      (hdom x_init) k
/-- Global $(1 - \mu_0 / L_0)^k$ linear objective rate and R-linear iterate convergence. -/
theorem linear_convergence_mgproxVCycleIter {L : ℕ} {μ₀ L₀ : ℝ} (hL : 1 ≤ L) (hμ₀ : 0 < μ₀)
    (hL₀ : 0 < L₀) (hf₀_sc : StrongConvexOn univ μ₀ (f 0))
    (hf₀_lip : TauCeti.HasLipschitzGrad L₀ (f 0) (grad_f 0))
    (hg₀_conv : ∀ i : ι 0, ConvexOn ℝ univ (g_coord 0 i)) (hγ₀ : (γ 0 : ℝ) = 1 / L₀)
    {xStar : EuclideanSpace ℝ (ι 0)}
    (hxStar_min : IsMinOn (fun x ↦ f 0 x + separableObj (g_coord 0) x) univ xStar)
    (x_init : EuclideanSpace ℝ (ι 0)) :
    let xSeq := mgproxVCycleIter f grad_f g_coord γ c Rbar N L x_init
    let gap₀ := (f 0 x_init + separableObj (g_coord 0) x_init) -
      (f 0 xStar + separableObj (g_coord 0) xStar)
    (∀ k : ℕ, (f 0 (xSeq k) + separableObj (g_coord 0) (xSeq k)) -
      (f 0 xStar + separableObj (g_coord 0) xStar) ≤ (1 - μ₀ / L₀) ^ k * gap₀) ∧
    (∀ k : ℕ, ‖xSeq k - xStar‖ ^ 2 ≤ 2 / μ₀ * (1 - μ₀ / L₀) ^ k * gap₀) ∧
    Tendsto xSeq atTop (𝓝 xStar) := by
  dsimp only; obtain ⟨y₀, z₀, hseq⟩ := isMGProxIterSeq_mgproxVCycleIter c Rbar N hL x_init
  obtain ⟨hprop, hlsc, hconv, hdom⟩ := separableERealObj_coe_props hg₀_conv
  have hg_conv := convexOn_separableObj_level hg₀_conv
  have hobj : ∀ k, (f 0 (mgproxVCycleIter f grad_f g_coord γ c Rbar N L x_init k) +
      separableObj (g_coord 0) (mgproxVCycleIter f grad_f g_coord γ c Rbar N L x_init k)) -
      (f 0 xStar + separableObj (g_coord 0) xStar) ≤ (1 - μ₀ / L₀) ^ k *
        ((f 0 x_init + separableObj (g_coord 0) x_init) -
          (f 0 xStar + separableObj (g_coord 0) xStar)) := fun k ↦ by
    have hseq' := hseq; rw [funext (separableERealObj_coe (g_coord 0))] at hseq'
    simpa only [mgproxVCycleIter_zero] using hseq'.add_sub_le_one_sub_div_pow_mul hμ₀ hL₀ hf₀_sc
      hf₀_lip hg_conv (continuous_of_convexOn_euclid hg_conv).lowerSemicontinuous hγ₀ hxStar_min k
  refine ⟨hobj, fun k ↦ ?_, hseq.tendsto_iter_atTop hprop hlsc hconv hμ₀ hL₀ hf₀_sc hf₀_lip hγ₀
    (hdom _) (hdom _) fun z _ ↦ ?_⟩
  · have hqg := half_mul_norm_sub_sq_le_composite_sub hf₀_sc hg_conv hxStar_min
      (mgproxVCycleIter f grad_f g_coord γ c Rbar N L x_init k)
    have hmul := mul_le_mul_of_nonneg_left (hqg.trans (hobj k)) (by positivity : 0 ≤ 2 / μ₀)
    have : μ₀ ≠ 0 := hμ₀.ne'
    have hlhs : 2 / μ₀ * (μ₀ / 2 *
        ‖mgproxVCycleIter f grad_f g_coord γ c Rbar N L x_init k - xStar‖ ^ 2) =
        ‖mgproxVCycleIter f grad_f g_coord γ c Rbar N L x_init k - xStar‖ ^ 2 := by field_simp
    rwa [hlhs, ← mul_assoc] at hmul
  · rw [funext (separableERealObj_coe (g_coord 0)), TauCeti.compositeObj_coe,
      TauCeti.compositeObj_coe]; exact isMinOn_univ_iff.1 hxStar_min z
end ExecutableMultilevelVCycle
/-! ### 3. Per-iteration V-cycle computational complexity -/
private lemma geom_sum_one_sub_mul (r : ℝ) (L : ℕ) :
    (∑ ℓ ∈ Finset.range L, r ^ ℓ) * (1 - r) = 1 - r ^ L := by
  induction L with
  | zero => simp
  | succ _ ih => rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; ring
/-- Approximate per-iteration smoothing cost `2 * (∑ ℓ ∈ Finset.range L, r ^ ℓ) * n₀`. -/
def mgproxVCycleCost (r n₀ : ℝ) (L : ℕ) : ℝ := 2 * (∑ ℓ ∈ Finset.range L, r ^ ℓ) * n₀
theorem mgproxVCycleCost_def (r n₀ : ℝ) (L : ℕ) :
    mgproxVCycleCost r n₀ L = 2 * (∑ ℓ ∈ Finset.range L, r ^ ℓ) * n₀ := by rfl
@[simp, grind =] theorem mgproxVCycleCost_apply (r n₀ : ℝ) (L : ℕ) :
    mgproxVCycleCost r n₀ L = 2 * (∑ ℓ ∈ Finset.range L, r ^ ℓ) * n₀ := by rfl
theorem mgproxVCycleCost_eq_geom (n₀ : ℝ) (L : ℕ) {r : ℝ} (hr : r ≠ 1) :
    mgproxVCycleCost r n₀ L = 2 * ((1 - r ^ L) / (1 - r)) * n₀ := by
  rw [mgproxVCycleCost_def, (eq_div_iff (sub_ne_zero.2 hr.symm)).2 (geom_sum_one_sub_mul r L)]
theorem mgproxVCycleCost_one_fourth (n₀ : ℝ) (L : ℕ) :
    mgproxVCycleCost (1 / 4) n₀ L = (8 / 3) * (1 - (1 / 4) ^ L) * n₀ := by
  rw [mgproxVCycleCost_eq_geom n₀ L (by norm_num)]; ring
theorem mgproxVCycleCost_one_fourth_le (L : ℕ) {n₀ : ℝ} (hn₀ : 0 ≤ n₀) :
    mgproxVCycleCost (1 / 4) n₀ L ≤ (8 / 3) * n₀ ∧
      mgproxVCycleCost (1 / 4) n₀ L ≤ (267 / 100) * n₀ ∧ (8 / 3 : ℝ) < 267 / 100 := by
  rw [mgproxVCycleCost_one_fourth]; have : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ L := by positivity
  exact ⟨by nlinarith, by nlinarith, by norm_num⟩
/-! ### 4. Three-level (`Fin 3 → Fin 2 → Fin 1`) $\ell_1$ witness & FAS tilt counterexample -/
private def erratumR01 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ WithLp.toLp 2 ![u 1, u 2]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }
private def erratumR12 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 ![v 0]
      map_add' := fun _ _ ↦ by ext i; fin_cases i; simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i; simp }
private lemma erratumR01_apply (u : EuclideanSpace ℝ (Fin 3)) :
    erratumR01 u = WithLp.toLp 2 ![u 1, u 2] := rfl
private lemma erratumR12_apply (v : EuclideanSpace ℝ (Fin 2)) :
    erratumR12 v = WithLp.toLp 2 ![v 0] := rfl
private abbrev threeLevelIdx : ℕ → Type | 0 => Fin 3 | 1 => Fin 2 | _ + 2 => Fin 1
private instance instFintypeThreeLevelIdx : ∀ ℓ, Fintype (threeLevelIdx ℓ)
  | 0 => inferInstanceAs (Fintype (Fin 3)) | 1 => inferInstanceAs (Fintype (Fin 2))
  | _ + 2 => inferInstanceAs (Fintype (Fin 1))
private def threeLevelRbar :
    ∀ ℓ, EuclideanSpace ℝ (threeLevelIdx ℓ) →L[ℝ] EuclideanSpace ℝ (threeLevelIdx (ℓ + 1))
  | 0 => erratumR01 | 1 => erratumR12 | _ + 2 => 0
/-- Non-stationary 3-level (`L = 2`) nonsmooth $\ell_1$ witness for `mgproxVCycleIter`. -/
theorem mgproxVCycleIter_three_level_l1_witness :
    ∃ (ι : ℕ → Type) (hfin : ∀ ℓ, Fintype (ι ℓ)), let _ := hfin
      ∃ (Rbar : ∀ ℓ, EuclideanSpace ℝ (ι ℓ) →L[ℝ] EuclideanSpace ℝ (ι (ℓ + 1)))
        (x_init : EuclideanSpace ℝ (ι 0)),
        let f : ∀ ℓ, EuclideanSpace ℝ (ι ℓ) → ℝ := fun _ x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
        let grad_f : ∀ ℓ, EuclideanSpace ℝ (ι ℓ) → EuclideanSpace ℝ (ι ℓ) := fun _ ↦ id
        let g_coord : ∀ ℓ, ι ℓ → ℝ → ℝ := fun _ _ s ↦ |s|
        let ψ₀ := separableERealObj (fun i s ↦ (g_coord 0 i s : EReal))
        let xSeq := mgproxVCycleIter f grad_f g_coord (fun _ ↦ 1) (fun _ ↦ 1) Rbar 50 2 x_init
        Fintype.card (ι 0) = 3 ∧ Fintype.card (ι 1) = 2 ∧ Fintype.card (ι 2) = 1 ∧
        xSeq 0 ≠ xSeq 1 ∧ IsMinOn (fun x ↦ f 0 x + separableObj (g_coord 0) x) univ 0 ∧
        mgproxVCycleStep f grad_f g_coord (fun _ ↦ 1) (fun _ ↦ 1) Rbar 50 2 0 = 0 ∧
        (∀ k : ℕ, mgproxVCycleIter f grad_f g_coord (fun _ ↦ 1) (fun _ ↦ 1) Rbar 50 2 0 k = 0) ∧
        (∀ k : ℕ, TauCeti.compositeObj (f 0) ψ₀ (xSeq k) - TauCeti.compositeObj (f 0) ψ₀ 0 ≤
          max (8 * mgproxSublevelDiam (f 0) ψ₀ x_init ^ 2 * 1)
            (TauCeti.compositeObj (f 0) ψ₀ x_init - TauCeti.compositeObj (f 0) ψ₀ 0) / (k + 1)) ∧
        (∀ k : ℕ, (f 0 (xSeq k) + separableObj (g_coord 0) (xSeq k)) -
          (f 0 0 + separableObj (g_coord 0) 0) ≤ (1 - 1 / 1 : ℝ) ^ k *
            ((f 0 x_init + separableObj (g_coord 0) x_init) -
              (f 0 0 + separableObj (g_coord 0) 0))) ∧ Tendsto xSeq atTop (𝓝 0) := by
  let f : ∀ ℓ, EuclideanSpace ℝ (threeLevelIdx ℓ) → ℝ := fun _ x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  let grad_f : ∀ ℓ, EuclideanSpace ℝ (threeLevelIdx ℓ) → EuclideanSpace ℝ (threeLevelIdx ℓ) :=
    fun _ ↦ id
  let g_coord : ∀ ℓ, threeLevelIdx ℓ → ℝ → ℝ := fun _ _ s ↦ |s|
  let x_init : EuclideanSpace ℝ (threeLevelIdx 0) := WithLp.toLp 2 ![2, 0, 0]
  have hconv_abs : ConvexOn ℝ univ (abs : ℝ → ℝ) := ⟨convex_univ, fun _ _ _ _ a b ha hb _ ↦
    (abs_add_le _ _).trans
      (by simp only [smul_eq_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]; exact le_rfl)⟩
  have hf_sc : ∀ ℓ, StrongConvexOn univ 1 (f ℓ) := fun ℓ ↦ by
    rw [strongConvexOn_iff_convex]
    simpa only [f, one_div, sub_self] using convexOn_const (0 : ℝ) convex_univ
  have hf_conv : ∀ ℓ, ConvexOn ℝ univ (f ℓ) := fun ℓ ↦ (hf_sc ℓ).convexOn fun _ ↦ by positivity
  have hf_lip : ∀ ℓ, TauCeti.HasLipschitzGrad 1 (f ℓ) (grad_f ℓ) := fun ℓ ↦
    ⟨zero_le_one, fun x ↦
      ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (1 / 2 : ℝ)).congr_fderiv
        (by ext v; simp only [grad_f, id_eq, smul_apply, innerSL_apply_apply, nsmul_eq_mul,
          smul_eq_mul]; ring), fun x y ↦ by simp [grad_f]⟩
  have hF_sc : ∀ ℓ, StrongConvexOn univ 1 (fun u ↦ f ℓ u + separableObj (g_coord ℓ) u) := fun ℓ ↦
    strongConvexOn_add_of_convexOn (hf_sc ℓ) (convexOn_separableObj_level fun _ ↦ hconv_abs)
  have h0_val : f 0 0 + separableObj (g_coord 0) 0 = 0 := by simp [f, g_coord, separableObj_apply]
  have hxStar_min : IsMinOn (fun x ↦ f 0 x + separableObj (g_coord 0) x) univ 0 := by
    rw [isMinOn_univ_iff]; intro x; rw [h0_val, separableObj_apply]
    exact add_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ abs_nonneg (x i))
  have hfp := mgproxVCycleStep_eq_self_of_isMinOn (f := f) (grad_f := grad_f) (g_coord := g_coord)
    (γ := fun _ ↦ 1) (fun _ ↦ 1) threeLevelRbar 50 (by decide : 1 ≤ 2) (fun ℓ _ ↦ hf_conv ℓ)
    (fun ℓ _ z ↦ (hf_lip ℓ).hasFDerivAt z) (fun _ _ _ ↦ hconv_abs) (fun _ _ ↦ one_pos)
    (fun ℓ _ _ ↦ ⟨zero_lt_one, hF_sc ℓ⟩) hxStar_min
  have hlin := linear_convergence_mgproxVCycleIter (f := f) (grad_f := grad_f) (g_coord := g_coord)
    (γ := fun _ ↦ 1) (fun _ ↦ 1) threeLevelRbar 50 (by decide : 1 ≤ 2) zero_lt_one zero_lt_one
    (hf_sc 0) (hf_lip 0) (fun _ ↦ hconv_abs) (by norm_num) hxStar_min x_init
  let xSeq := mgproxVCycleIter f grad_f g_coord (fun _ ↦ 1) (fun _ ↦ 1) threeLevelRbar 50 2 x_init
  have hx1_zero : xSeq 1 = 0 := sub_eq_zero.1 <| norm_eq_zero.1 <|
    (sq_nonpos_iff _).1 ((hlin.2.1 1).trans_eq (by ring))
  have hx0_ne_x1 : xSeq 0 ≠ xSeq 1 := fun h0 ↦ by
    rw [hx1_zero] at h0; dsimp only [xSeq] at h0; rw [mgproxVCycleIter_zero] at h0
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0; simp [x_init] at this
  exact ⟨threeLevelIdx, instFintypeThreeLevelIdx, threeLevelRbar, x_init, by simp, by simp,
    by simp, hx0_ne_x1, hxStar_min, hfp.1, hfp.2,
    fun k ↦ compositeObj_mgproxVCycleIter_sub_le_max_div_succ (fun _ ↦ 1) threeLevelRbar 50
      (by decide) zero_lt_one (hf_sc 0) (hf_lip 0) (fun _ ↦ hconv_abs) zero_lt_one (by norm_num)
      hxStar_min x_init k, hlin.1, hlin.2.2⟩
private def erratumFineObj (u : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 2 : ℝ) * (u 0 - 2) ^ 2 + (1 / 2 : ℝ) * (u 1 - u 0) ^ 2 + (1 / 2 : ℝ) * (u 2 - u 1) ^ 2
private def erratumFineGrad (u : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![2 * u 0 - u 1 - 2, 2 * u 1 - u 0 - u 2, u 2 - u 1]
private lemma erratumP10_apply (v : EuclideanSpace ℝ (Fin 2)) :
    erratumR01.adjoint v = WithLp.toLp 2 ![0, v 0, v 1] := ext_inner_left ℝ fun u ↦ by
  rw [ContinuousLinearMap.adjoint_inner_right, erratumR01_apply, PiLp.inner_apply,
    Fin.sum_univ_two, PiLp.inner_apply, Fin.sum_univ_three]; simp [RCLike.inner_apply]
private lemma erratumP21_apply (w : EuclideanSpace ℝ (Fin 1)) :
    erratumR12.adjoint w = WithLp.toLp 2 ![w 0, 0] := ext_inner_left ℝ fun v ↦ by
  rw [ContinuousLinearMap.adjoint_inner_right, erratumR12_apply, PiLp.inner_apply,
    Fin.sum_univ_one, PiLp.inner_apply, Fin.sum_univ_two]; simp [RCLike.inner_apply]
private lemma strongConvexOn_erratumFineObj : StrongConvexOn univ (1 / 8) erratumFineObj := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [erratumFineObj, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
    PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  have hab_nn := mul_nonneg ha hb; rw [show a = 1 - b by linarith] at hab_nn ⊢
  nlinarith [mul_nonneg hab_nn (sq_nonneg ((u 2 - v 2) - (8 / 7) * (u 1 - v 1))),
    mul_nonneg hab_nn (sq_nonneg ((u 1 - v 1) - (56 / 41) * (u 0 - v 0))),
    mul_nonneg hab_nn (sq_nonneg (u 0 - v 0))]
private lemma hasLipschitzGrad_erratumFineObj :
    TauCeti.HasLipschitzGrad 4 erratumFineObj erratumFineGrad := by
  refine ⟨by norm_num, fun u ↦ ?_, fun u v ↦ ?_⟩
  · let p : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj
    have hd0 := (((p 0).hasFDerivAt (x := u)).sub_const 2).pow 2 |>.const_mul (1 / 2 : ℝ)
    have hd1 := (((p 1).hasFDerivAt (x := u)).sub ((p 0).hasFDerivAt (x := u))).pow 2
      |>.const_mul (1 / 2 : ℝ)
    have hd2 := (((p 2).hasFDerivAt (x := u)).sub ((p 1).hasFDerivAt (x := u))).pow 2
      |>.const_mul (1 / 2 : ℝ); refine ((hd0.add hd1).add hd2).congr_fderiv ?_
    ext h; simp [p, erratumFineGrad, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply]; ring
  · rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [PiLp.sub_apply, erratumFineGrad, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    set a := u 0 - v 0; set b := u 1 - v 1; set c := u 2 - v 2
    nlinarith [sq_nonneg a, sq_nonneg c, sq_nonneg (2 * a + b), sq_nonneg (b + c),
      sq_nonneg (2 * b + a), sq_nonneg (2 * b + c), sq_nonneg (a - c)]
private lemma erratumCoarse1_eq (v : EuclideanSpace ℝ (Fin 2)) :
    mgproxCoarseObj erratumR01.adjoint erratumFineObj v =
      2 + (1 / 2 : ℝ) * (v 0) ^ 2 + (1 / 2 : ℝ) * (v 1 - v 0) ^ 2 := by
  rw [mgproxCoarseObj_apply, erratumP10_apply]; simp [erratumFineObj]; ring
private lemma erratumCoarse2_eq (w : EuclideanSpace ℝ (Fin 1)) :
    mgproxCoarseObj erratumR12.adjoint (mgproxCoarseObj erratumR01.adjoint erratumFineObj) w =
      2 + (w 0) ^ 2 := by
  rw [mgproxCoarseObj_apply, erratumCoarse1_eq, erratumP21_apply]; simp; ring
private lemma erratumGradF1_eq (v : EuclideanSpace ℝ (Fin 2)) :
    erratumR01 (erratumFineGrad (erratumR01.adjoint v)) =
      WithLp.toLp 2 ![2 * v 0 - v 1, v 1 - v 0] := by
  ext i; fin_cases i <;> simp [erratumR01_apply, erratumFineGrad, erratumP10_apply]
private lemma erratumGradF2_eq (w : EuclideanSpace ℝ (Fin 1)) :
    erratumR12 (erratumR01 (erratumFineGrad (erratumR01.adjoint (erratumR12.adjoint w)))) =
      WithLp.toLp 2 ![2 * w 0] := by
  rw [erratumGradF1_eq, erratumP21_apply]; ext i; fin_cases i; simp [erratumR12_apply]
private lemma isMinOn_erratumCoarse2 {τ : EuclideanSpace ℝ (Fin 1)} (r : ℝ)
    (hτ : τ = WithLp.toLp 2 ![2 * r]) : IsMinOn (mgproxTiltedCoarseObj
      (mgproxCoarseObj erratumR12.adjoint (mgproxCoarseObj erratumR01.adjoint erratumFineObj)) τ)
      univ (WithLp.toLp 2 ![r]) := by
  rw [hτ, isMinOn_univ_iff]; intro ξ
  simp only [mgproxTiltedCoarseObj_apply, erratumCoarse2_eq, PiLp.inner_apply, Fin.sum_univ_one,
    RCLike.inner_apply, conj_trivial]; simp; nlinarith [sq_nonneg (ξ 0 - r)]
private lemma erratumCoarse1_lt_ray {y₁ τ₀₁ : EuclideanSpace ℝ (Fin 2)}
    {w x₂ : EuclideanSpace ℝ (Fin 1)} {α : ℝ} (hα : 0 < α) (hne : w 0 ≠ x₂ 0)
    (hslope : 0 ≤ (2 * y₁ 0 - y₁ 1 - τ₀₁ 0) * (w 0 - x₂ 0)) :
    mgproxTiltedCoarseObj (mgproxCoarseObj erratumR01.adjoint erratumFineObj) τ₀₁ y₁ <
      mgproxTiltedCoarseObj (mgproxCoarseObj erratumR01.adjoint erratumFineObj) τ₀₁
        (y₁ + α • erratumR12.adjoint (w - x₂)) := by
  rw [erratumP21_apply]
  simp only [mgproxTiltedCoarseObj_apply, erratumCoarse1_eq, PiLp.inner_apply, Fin.sum_univ_two,
    RCLike.inner_apply, conj_trivial, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hδ : 0 < (w 0 - x₂ 0) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 hne)
  have hid : (2 + 1 / 2 * (y₁ 0 + α * (w 0 - x₂ 0)) ^ 2 +
      1 / 2 * (y₁ 1 + α * 0 - (y₁ 0 + α * (w 0 - x₂ 0))) ^ 2 -
      ((y₁ 0 + α * (w 0 - x₂ 0)) * τ₀₁ 0 + (y₁ 1 + α * 0) * τ₀₁ 1)) -
      (2 + 1 / 2 * y₁ 0 ^ 2 + 1 / 2 * (y₁ 1 - y₁ 0) ^ 2 - (y₁ 0 * τ₀₁ 0 + y₁ 1 * τ₀₁ 1)) =
      α * ((2 * y₁ 0 - y₁ 1 - τ₀₁ 0) * (w 0 - x₂ 0)) + α ^ 2 * (w 0 - x₂ 0) ^ 2 := by ring
  linarith [mul_nonneg hα.le hslope, mul_pos (sq_pos_of_pos hα) hδ]
/-- Three-level Galerkin counterexample refuting untitled `τ₁₂_lit` vs FAS tilted `τ₁₂_fas`. -/
theorem multilevel_untitled_tau_counterexample :
    ∃ (R₀₁ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (R₁₂ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1)),
      (∀ u, R₀₁ u = WithLp.toLp 2 ![u 1, u 2]) ∧ (∀ v, R₁₂ v = WithLp.toLp 2 ![v 0]) ∧
      let F₀ : EuclideanSpace ℝ (Fin 3) → ℝ := fun u ↦
        (1 / 2 : ℝ) * (u 0 - 2) ^ 2 + (1 / 2 : ℝ) * (u 1 - u 0) ^ 2 + (1 / 2 : ℝ) * (u 2 - u 1) ^ 2
      let gradF₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun u ↦
        WithLp.toLp 2 ![2 * u 0 - u 1 - 2, 2 * u 1 - u 0 - u 2, u 2 - u 1]
      let F₁ := mgproxCoarseObj R₀₁.adjoint F₀; let gradF₁ := fun v ↦ R₀₁ (gradF₀ (R₀₁.adjoint v))
      let F₂ := mgproxCoarseObj R₁₂.adjoint F₁; let gradF₂ := fun w ↦ R₁₂ (gradF₁ (R₁₂.adjoint w))
      StrongConvexOn univ (1 / 8) F₀ ∧ TauCeti.HasLipschitzGrad 4 F₀ gradF₀ ∧
      StrongConvexOn univ (1 / 8) F₁ ∧ StrongConvexOn univ 2 F₂ ∧
      (let x₀Star : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 2, 2]
       let y₀ := x₀Star - (1 / 4 : ℝ) • gradF₀ x₀Star; let x₁ := R₀₁ y₀
       let τ₀₁ := gradF₁ x₁ - R₀₁ (gradF₀ y₀)
       let y₁ := x₁ - (1 / 4 : ℝ) • (gradF₁ x₁ - τ₀₁); let x₂ := R₁₂ y₁
       let τ₁₂_lit := gradF₂ x₂ - R₁₂ (gradF₁ y₁); let τ₁₂_fas := gradF₂ x₂ - R₁₂ (gradF₁ y₁ - τ₀₁)
       let w₂_lit : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
       let w₂_fas : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
       IsMinOn F₀ univ x₀Star ∧ (∀ u, IsMinOn F₀ univ u → u = x₀Star) ∧
       τ₁₂_lit = WithLp.toLp 2 ![2] ∧ IsMinOn (mgproxTiltedCoarseObj F₂ τ₁₂_lit) univ w₂_lit ∧
       w₂_lit ≠ x₂ ∧ (∀ α : ℝ, 0 < α → mgproxTiltedCoarseObj F₁ τ₀₁ y₁ <
         mgproxTiltedCoarseObj F₁ τ₀₁ (y₁ + α • R₁₂.adjoint (w₂_lit - x₂))) ∧
       τ₁₂_fas = WithLp.toLp 2 ![4] ∧
       IsMinOn (mgproxTiltedCoarseObj F₂ τ₁₂_fas) univ w₂_fas ∧ w₂_fas = x₂) ∧
      (let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![74 / 35, 62 / 35, 68 / 35]
       let y₀ := x₀ - (1 / 4 : ℝ) • gradF₀ x₀; let x₁ := R₀₁ y₀
       let τ₀₁ := gradF₁ x₁ - R₀₁ (gradF₀ y₀)
       let y₁ := x₁ - (1 / 4 : ℝ) • (gradF₁ x₁ - τ₀₁); let x₂ := R₁₂ y₁
       let τ₁₂_lit := gradF₂ x₂ - R₁₂ (gradF₁ y₁); let τ₁₂_fas := gradF₂ x₂ - R₁₂ (gradF₁ y₁ - τ₀₁)
       let w₂_lit : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![19 / 20]
       let w₂_fas : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![39 / 20]
       let d₁_lit := R₁₂.adjoint (w₂_lit - x₂); let d₁_fas := R₁₂.adjoint (w₂_fas - x₂)
       y₀ = WithLp.toLp 2 ![2, 19 / 10, 19 / 10] ∧
       IsMinOn (mgproxTiltedCoarseObj F₂ τ₁₂_lit) univ w₂_lit ∧
       ⟪gradF₁ y₁ - τ₀₁, d₁_lit⟫_ℝ = 39 / 800 ∧ (0 : ℝ) < 39 / 800 ∧ (∀ α : ℝ, 0 < α →
         mgproxTiltedCoarseObj F₁ τ₀₁ y₁ < mgproxTiltedCoarseObj F₁ τ₀₁ (y₁ + α • d₁_lit)) ∧
       IsMinOn (mgproxTiltedCoarseObj F₂ τ₁₂_fas) univ w₂_fas ∧
       ⟪gradF₁ y₁ - τ₀₁, d₁_fas⟫_ℝ = -1 / 800 ∧ (-1 / 800 : ℝ) < 0) := by
  refine ⟨erratumR01, erratumR12, erratumR01_apply, erratumR12_apply, ?_⟩
  intro F₀ gradF₀ F₁ gradF₁ F₂ gradF₂
  have hF0 : F₀ = erratumFineObj := rfl
  have hF1 : F₁ = mgproxCoarseObj erratumR01.adjoint erratumFineObj := rfl
  have hF2 : F₂ = mgproxCoarseObj erratumR12.adjoint
    (mgproxCoarseObj erratumR01.adjoint erratumFineObj) := rfl
  have hg1 : ∀ v, gradF₁ v = WithLp.toLp 2 ![2 * v 0 - v 1, v 1 - v 0] := erratumGradF1_eq
  have hg2 : ∀ w, gradF₂ w = WithLp.toLp 2 ![2 * w 0] := erratumGradF2_eq
  have hP10_iso : ∀ v : EuclideanSpace ℝ (Fin 2), 1 * ‖v‖ ≤ ‖erratumR01.adjoint v‖ := fun v ↦ by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), erratumP10_apply,
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_three]; simp
  have hF1_sc : StrongConvexOn univ (1 / 8) F₁ := by
    rw [hF1]; simpa using strongConvexOn_mgproxCoarseObj erratumR01.adjoint (by norm_num)
      zero_le_one strongConvexOn_erratumFineObj hP10_iso
  have hF2_sc : StrongConvexOn univ 2 F₂ := by
    rw [hF2, strongConvexOn_iff_convex]; refine (convexOn_const (2 : ℝ) convex_univ).congr fun w _ ↦
      by rw [erratumCoarse2_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]; simp
  refine ⟨strongConvexOn_erratumFineObj, hasLipschitzGrad_erratumFineObj, hF1_sc, hF2_sc, ?_, ?_⟩
  · intro xS y₀ x₁ τ₀₁ y₁ x₂ τl τf wl wf
    have h0_val : erratumFineObj xS = 0 := by simp [erratumFineObj, xS]
    have hx0_min : IsMinOn erratumFineObj univ xS := isMinOn_univ_iff.2 fun u ↦ by
      rw [h0_val, erratumFineObj]; positivity
    have hx0_uniq : ∀ u, IsMinOn F₀ univ u → u = xS := fun u hu ↦ by
      rw [hF0] at hu; exact eq_of_isMinOn_univ_mgproxTiltedCoarseObj (τ := 0) (by norm_num)
        strongConvexOn_erratumFineObj
        (by simpa only [funext (mgproxTiltedCoarseObj_zero_tau _)] using hu)
        (by simpa only [funext (mgproxTiltedCoarseObj_zero_tau _)] using hx0_min)
    have hg0 : gradF₀ xS = 0 := by (ext i; fin_cases i <;> simp [gradF₀, xS]); all_goals norm_num
    have hy0 : y₀ = xS := by dsimp only [y₀]; rw [hg0]; simp
    have hx1 : x₁ = WithLp.toLp 2 ![2, 2] := by
      dsimp only [x₁]; rw [hy0]; ext i; fin_cases i <;> simp [erratumR01_apply, xS]
    have hτ01 : τ₀₁ = WithLp.toLp 2 ![2, 0] := by
      dsimp only [τ₀₁]; rw [hy0, hg0, hg1, hx1]; (ext i; fin_cases i <;> simp [erratumR01_apply])
      norm_num
    have hy1 : y₁ = WithLp.toLp 2 ![2, 2] := by
      dsimp only [y₁]; rw [hg1, hx1, hτ01]; (ext i; fin_cases i <;> simp); norm_num
    have hx2 : x₂ = wf := by
      dsimp only [x₂]; rw [hy1]; ext i; fin_cases i; simp [erratumR12_apply, wf]
    have hτl : τl = WithLp.toLp 2 ![2 * 1] := by
      dsimp only [τl]; rw [hg2, hg1, hx2, hy1]; ext i; fin_cases i; simp [erratumR12_apply, wf]
    have hτf : τf = WithLp.toLp 2 ![2 * 2] := by
      dsimp only [τf]; rw [hg2, hg1, hx2, hy1, hτ01]; ext i; fin_cases i
      simp [erratumR12_apply, wf]; norm_num
    have hw_ne : wl ≠ x₂ := fun h ↦ by
      have := congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) (h.trans hx2); simp [wl, wf] at this
    exact ⟨hF0 ▸ hx0_min, hx0_uniq, hτl.trans (by ext i; fin_cases i; simp),
      hF2 ▸ isMinOn_erratumCoarse2 1 hτl, hw_ne,
      fun α hα ↦ hF1 ▸ erratumCoarse1_lt_ray hα (by simp [hx2, wl, wf])
        (by simp [hy1, hτ01, hx2, wl, wf]; norm_num),
      hτf.trans (by ext i; fin_cases i; simp; norm_num), hF2 ▸ isMinOn_erratumCoarse2 2 hτf,
      hx2.symm⟩
  · intro x₀ y₀ x₁ τ₀₁ y₁ x₂ τl τf wl wf dl df
    have hy0 : y₀ = WithLp.toLp 2 ![2, 19 / 10, 19 / 10] := by
      dsimp only [y₀]; ext i; fin_cases i <;> simp [gradF₀, x₀] <;> norm_num
    have hx1 : x₁ = WithLp.toLp 2 ![19 / 10, 19 / 10] := by
      dsimp only [x₁]; rw [hy0]; ext i; fin_cases i <;> simp [erratumR01_apply]
    have hτ01 : τ₀₁ = WithLp.toLp 2 ![2, 0] := by
      dsimp only [τ₀₁]; rw [hg1, hx1, hy0]; ext i; fin_cases i <;> simp [erratumR01_apply, gradF₀]
    have hy1 : y₁ = WithLp.toLp 2 ![77 / 40, 19 / 10] := by
      dsimp only [y₁]; rw [hg1, hx1, hτ01]; (ext i; fin_cases i <;> simp); norm_num
    have hx2 : x₂ = WithLp.toLp 2 ![77 / 40] := by
      dsimp only [x₂]; rw [hy1]; ext i; fin_cases i; simp [erratumR12_apply]
    have hτl : τl = WithLp.toLp 2 ![2 * (19 / 20)] := by
      dsimp only [τl]; rw [hg2, hg1, hx2, hy1]; ext i; fin_cases i
      simp [erratumR12_apply]; norm_num
    have hτf : τf = WithLp.toLp 2 ![2 * (39 / 20)] := by
      dsimp only [τf]; rw [hg2, hg1, hx2, hy1, hτ01]; ext i; fin_cases i
      simp [erratumR12_apply]; norm_num
    have hsl : ⟪gradF₁ y₁ - τ₀₁, dl⟫_ℝ = 39 / 800 := by
      dsimp only [dl]; rw [erratumP21_apply, hg1, hy1, hτ01, hx2, PiLp.inner_apply,
        Fin.sum_univ_two]; simp [wl, RCLike.inner_apply]; norm_num
    have hsf : ⟪gradF₁ y₁ - τ₀₁, df⟫_ℝ = -1 / 800 := by
      dsimp only [df]; rw [erratumP21_apply, hg1, hy1, hτ01, hx2, PiLp.inner_apply,
        Fin.sum_univ_two]; simp [wf, RCLike.inner_apply]; norm_num
    exact ⟨hy0, hF2 ▸ isMinOn_erratumCoarse2 (19 / 20) hτl, hsl, by norm_num,
      fun α hα ↦ hF1 ▸ erratumCoarse1_lt_ray hα (by simp [hx2, wl]; norm_num)
        (by simp [hy1, hτ01, hx2, wl]; norm_num),
      hF2 ▸ isMinOn_erratumCoarse2 (39 / 20) hτf, hsf, by norm_num⟩
end Papers.arxiv_2302_04077
end
end
