module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamas G. Molnar, Aaron D. Ames,
   "Safety-Critical Control with Bounded Inputs via Reduced Order Models", arXiv:2303.03247
   (v1), https://arxiv.org/abs/2303.03247v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_03247.BackupSafety

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Backup Flow Sensitivity IVP and Backup CBF Optimization Problems

Formalization of the backup flow sensitivity initial value problem and the optimization-based
control barrier function (CBF) and backup CBF formulations from Tamas G. Molnar and Aaron D. Ames,
*Safety-Critical Control with Bounded Inputs via Reduced Order Models* (`arXiv:2303.03247v1`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Sensitivity initial value problem (`SensitivityIVP`)**: chain rule for
   $D_x (h(\phi_{\rm b}(\theta, x)))$ (`fderiv_comp_backupFlow`,
   `fderiv_comp_backupFlow_of_contDiff`), joint continuity of
   $(\theta, x) \mapsto D_x (h(\phi_{\rm b}(\theta, x)))$ (`continuous_fderiv_comp_uncurry`,
   `continuousOn_fderiv_comp_uncurry`, `continuousOn_fderiv_comp_backupFlow`), and the variational
   IVP `backupFlow_sensitivity_ivp` under `IsBackupData` and $C^1$ regularity of the closed-loop
   backup field $f_{\rm b} = f + g k_{\rm b}$ (via `Papers.arxiv_2303_03247.FlowRegularity`):
   $Q(0, x) = I$, $Q'(0^+, x) = D f_{\rm b}(x)$,
   $Q'(\theta, x) = D f_{\rm b}(\phi_{\rm b}(\theta, x)) Q(\theta, x)$ for $\theta > 0$, spatial
   $C^1$ regularity, bijectivity of $Q(\theta, x)$ for $\theta \ge 0$, and joint continuity of
   $\phi_{\rm b}$ and $Q$ on $[0, T] \times \mathbb{R}^n$.
2. **CBF and backup CBF optimization problems (`OptimizationProblems`)**: weighted quadratic norm,
   objectives for `(eq:QP)` and `(eq:backupOProbust)`, feasible sets for `(eq:QP)`,
   `(eq:backupOP)`, `(eq:backupOPdiscretized)`, and `(eq:backupOProbust)`, convexity,
   continuous-to-discretized inclusion, and nonemptiness theorems.
3. **Joint backup-safety witness (`BackupWitness`)**: non-degenerate 2D bounded-input witness
   (`backup_safety_nontrivial_witness`) satisfying all joint hypotheses and conclusions of
   `backup_feasibility`, `backup_controller_exists`, `backup_controller_forward_invariant`,
   `backup_set_safety`, and `nonempty_backupOpFeasibleSet` with strict set inclusions
   $\mathcal{S}_{\rm b} \subset \mathcal{S}$ and
   $\mathcal{S}_{\rm b} \subset \mathcal{S}_{\rm I}(1)$.
-/

public section

open Metric Set
open scoped Matrix.Norms.Elementwise

namespace Papers.arxiv_2303_03247

section SensitivityIVP

variable {n m : ℕ}

/-- Spatial Fréchet derivative chain rule for composed barrier functions
$x \mapsto h(\phi_{\rm b}(\theta, x))$. -/
theorem fderiv_comp_backupFlow
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {θ : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hh : DifferentiableAt ℝ h (φ_b θ x))
    (hφ : DifferentiableAt ℝ (fun y ↦ φ_b θ y) x) :
    fderiv ℝ (fun y ↦ h (φ_b θ y)) x =
      (fderiv ℝ h (φ_b θ x)).comp (fderiv ℝ (fun y ↦ φ_b θ y) x) :=
  fderiv_comp x hh hφ

/-- **Sensitivity initial value problem for the backup flow**: under `IsBackupData` and $C^1$
regularity of the closed-loop backup field $f_{\rm b}(x) = f(x) + g(x) k_{\rm b}(x)$ (without
assuming a global Lipschitz constant), the spatial Jacobian
$Q(\theta, x) = D_x \phi_{\rm b}(\theta, x)$ satisfies $Q(0, x) = I$, the right-derivative
condition $Q'(0^+, x) = D f_{\rm b}(x)$, the variational ODE
$Q'(\theta, x) = D f_{\rm b}(\phi_{\rm b}(\theta, x)) Q(\theta, x)$ for $\theta > 0$, spatial
$C^1$ regularity and bijectivity for $\theta \ge 0$, and joint continuity of both $\phi_{\rm b}$
and $Q$ on $[0, T] \times \mathbb{R}^n$ for $T \ge 0$. -/
theorem backupFlow_sensitivity_ivp
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {h h_b : EuclideanSpace ℝ (Fin n) → ℝ}
    {k_b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hback : IsBackupData f g U h h_b k_b φ_b)
    (hfb_c1 : ContDiff ℝ 1 (closedLoopField f g k_b)) :
    (∀ x, fderiv ℝ (fun y ↦ φ_b 0 y) x = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) ∧
    (∀ x, HasDerivWithinAt (fun τ ↦ fderiv ℝ (fun y ↦ φ_b τ y) x)
      (fderiv ℝ (closedLoopField f g k_b) x) (Ici 0) 0) ∧
    (∀ θ > (0 : ℝ), ∀ x, HasDerivAt (fun τ ↦ fderiv ℝ (fun y ↦ φ_b τ y) x)
      ((fderiv ℝ (closedLoopField f g k_b) (φ_b θ x)).comp (fderiv ℝ (fun y ↦ φ_b θ y) x)) θ) ∧
    (∀ θ ≥ (0 : ℝ), ContDiff ℝ 1 (fun y ↦ φ_b θ y)) ∧
    (∀ θ ≥ (0 : ℝ), ∀ x, Function.Bijective (fderiv ℝ (fun y ↦ φ_b θ y) x)) ∧
    (∀ T ≥ (0 : ℝ), ContinuousOn (Function.uncurry φ_b) (Icc 0 T ×ˢ univ)) ∧
    (∀ T ≥ (0 : ℝ), ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ fderiv ℝ (fun y ↦ φ_b p.1 y) p.2)
      (Icc 0 T ×ˢ univ)) := by
  obtain ⟨h0, hd0, hdpos⟩ := sensitivity_ivp_of_isGlobalForwardODESol hfb_c1 hback.flow_sol
  exact ⟨h0, hd0, hdpos,
    fun _ hθ ↦ contDiff_flow_of_isGlobalForwardODESol hfb_c1 hback.flow_sol hθ,
    fun _ hθ x ↦ bijective_fderiv_flow_of_isGlobalForwardODESol hfb_c1 hback.flow_sol hθ x,
    fun _ hT ↦ continuousOn_flow_of_contDiff hfb_c1 hback.flow_sol hT,
    fun _ hT ↦ continuousOn_fderiv_flow_of_isGlobalForwardODESol hfb_c1 hback.flow_sol hT⟩

/-- Spatial Fréchet derivative chain rule for $x \mapsto h(\phi_{\rm b}(\theta, x))$
($\theta \ge 0$) under `IsBackupData`, $C^1$ closed-loop backup field $f_{\rm b} = f + g k_{\rm b}$,
and a $C^1$ scalar function $h$ (in particular $h_0$ or $h_{\rm b}$). -/
theorem fderiv_comp_backupFlow_of_contDiff
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {h₀ h_b : EuclideanSpace ℝ (Fin n) → ℝ}
    {k_b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hback : IsBackupData f g U h₀ h_b k_b φ_b)
    (hfb_c1 : ContDiff ℝ 1 (closedLoopField f g k_b))
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : ContDiff ℝ 1 h)
    {θ : ℝ} (hθ : 0 ≤ θ) (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y ↦ h (φ_b θ y)) x =
      (fderiv ℝ h (φ_b θ x)).comp (fderiv ℝ (fun y ↦ φ_b θ y) x) :=
  fderiv_comp_backupFlow ((hh.differentiable one_ne_zero) (φ_b θ x))
    (((contDiff_flow_of_isGlobalForwardODESol hfb_c1 hback.flow_sol hθ).differentiable
      one_ne_zero) x)

/-- Joint continuity on $[0, T] \times \mathbb{R}^n$ of the spatial sensitivity derivative
$(\theta, x) \mapsto \mathrm{D}_x (h \circ \phi_{\rm b}(\theta, \cdot))(x)$ under
`IsBackupData`, $C^1$ closed-loop backup field $f_{\rm b} = f + g k_{\rm b}$, and a $C^1$ scalar
function $h$. -/
theorem continuousOn_fderiv_comp_backupFlow
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {h₀ h_b : EuclideanSpace ℝ (Fin n) → ℝ}
    {k_b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hback : IsBackupData f g U h₀ h_b k_b φ_b)
    (hfb_c1 : ContDiff ℝ 1 (closedLoopField f g k_b))
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : ContDiff ℝ 1 h)
    {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ fderiv ℝ (fun y ↦ h (φ_b p.1 y)) p.2)
      (Icc 0 T ×ˢ univ) :=
  continuousOn_fderiv_comp_flow_of_isGlobalForwardODESol hfb_c1 hback.flow_sol hT hh

/-- Joint continuity of the spatial sensitivity derivative
$(\theta, x) \mapsto \mathrm{D}_x (h \circ \phi_{\rm b}(\theta, \cdot))(x)$ whenever $h$ is
$C^1$ and $(\theta, x) \mapsto \phi_{\rm b}(\theta, x)$ is jointly $C^1$. -/
theorem continuous_fderiv_comp_uncurry
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hh : ContDiff ℝ 1 h) (hφ : ContDiff ℝ 1 (Function.uncurry φ_b)) :
    Continuous
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ fderiv ℝ (fun y ↦ h (φ_b p.1 y)) p.2) := by
  have hh_diff : Differentiable ℝ h := hh.differentiable one_ne_zero
  have hφ_diff : Differentiable ℝ (Function.uncurry φ_b) := hφ.differentiable one_ne_zero
  have heq : ∀ p : ℝ × EuclideanSpace ℝ (Fin n),
      fderiv ℝ (fun y ↦ h (φ_b p.1 y)) p.2 =
        (fderiv ℝ h (Function.uncurry φ_b p)).comp
          ((fderiv ℝ (Function.uncurry φ_b) p).comp
            (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))) := by
    intro p
    have hslice : HasFDerivAt (fun y ↦ φ_b p.1 y)
        ((fderiv ℝ (Function.uncurry φ_b) (p.1, p.2)).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))) p.2 :=
      (hφ_diff (p.1, p.2)).hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)
    have hcomp : HasFDerivAt (fun y ↦ h (φ_b p.1 y))
        ((fderiv ℝ h (φ_b p.1 p.2)).comp
          ((fderiv ℝ (Function.uncurry φ_b) (p.1, p.2)).comp
            (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n))))) p.2 :=
      (hh_diff (φ_b p.1 p.2)).hasFDerivAt.comp p.2 hslice
    exact hcomp.fderiv
  have hc₁ : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      fderiv ℝ h (Function.uncurry φ_b p)) :=
    (hh.continuous_fderiv one_ne_zero).comp hφ.continuous
  have hc₂ : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      (fderiv ℝ (Function.uncurry φ_b) p).comp
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))) :=
    (hφ.continuous_fderiv one_ne_zero).clm_comp_const
      (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))
  exact (hc₁.clm_comp hc₂).congr fun p ↦ (heq p).symm

/-- Continuity on any subset $s \subseteq \mathbb{R} \times \mathbb{R}^n$ of the spatial
sensitivity derivative $(\theta, x) \mapsto \mathrm{D}_x (h \circ \phi_{\rm b}(\theta, \cdot))(x)$
for $C^1$ $h$ and jointly $C^1$ $\phi_{\rm b}$. -/
theorem continuousOn_fderiv_comp_uncurry
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hh : ContDiff ℝ 1 h) (hφ : ContDiff ℝ 1 (Function.uncurry φ_b))
    {s : Set (ℝ × EuclideanSpace ℝ (Fin n))} :
    ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ fderiv ℝ (fun y ↦ h (φ_b p.1 y)) p.2) s :=
  (continuous_fderiv_comp_uncurry hh hφ).continuousOn

end SensitivityIVP

section OptimizationProblems

variable {n m : ℕ}

/-- Feasible control set for the continuous-time backup CBF optimization problem `(eq:backupOP)`
at state $x \in \mathbb{R}^n$ and horizon $T$. -/
@[expose] def backupOpFeasibleSet
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h h_b : EuclideanSpace ℝ (Fin n) → ℝ)
    (φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (α α_b : ℝ → ℝ) (T : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {u ∈ U |
    (∀ θ ∈ Icc (0 : ℝ) T, -(α (h (φ_b θ x))) ≤ composedHDot h f g φ_b θ x u) ∧
    -(α_b (h_b (φ_b T x))) ≤ composedHDot h_b f g φ_b T x u}

theorem backupOpFeasibleSet_def
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h h_b : EuclideanSpace ℝ (Fin n) → ℝ)
    (φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (α α_b : ℝ → ℝ) (T : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    backupOpFeasibleSet U f g h h_b φ_b α α_b T x =
      {u ∈ U |
        (∀ θ ∈ Icc (0 : ℝ) T, -(α (h (φ_b θ x))) ≤ composedHDot h f g φ_b θ x u) ∧
        -(α_b (h_b (φ_b T x))) ≤ composedHDot h_b f g φ_b T x u} := rfl

@[simp]
theorem mem_backupOpFeasibleSet_iff
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {h h_b : EuclideanSpace ℝ (Fin n) → ℝ}
    {φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {α α_b : ℝ → ℝ} {T : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin m)} :
    u ∈ backupOpFeasibleSet U f g h h_b φ_b α α_b T x ↔
      u ∈ U ∧
      (∀ θ ∈ Icc (0 : ℝ) T, -(α (h (φ_b θ x))) ≤ composedHDot h f g φ_b θ x u) ∧
      -(α_b (h_b (φ_b T x))) ≤ composedHDot h_b f g φ_b T x u := Iff.rfl

/-- Feasible control set for the time-discretized backup CBF optimization problem
`(eq:backupOPdiscretized)` over grid points $\theta_i = i T / N_{\rm c}$,
$i \in \{0, \ldots, N_{\rm c}\}$. -/
@[expose] def backupOpDiscretizedFeasibleSet
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h h_b : EuclideanSpace ℝ (Fin n) → ℝ)
    (φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (α α_b : ℝ → ℝ) (T : ℝ) (N_c : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {u ∈ U |
    (∀ i : Fin (N_c + 1),
      -(α (h (φ_b ((i : ℝ) * T / (N_c : ℝ)) x))) ≤
        composedHDot h f g φ_b ((i : ℝ) * T / (N_c : ℝ)) x u) ∧
    -(α_b (h_b (φ_b T x))) ≤ composedHDot h_b f g φ_b T x u}

theorem backupOpDiscretizedFeasibleSet_def
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h h_b : EuclideanSpace ℝ (Fin n) → ℝ)
    (φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (α α_b : ℝ → ℝ) (T : ℝ) (N_c : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    backupOpDiscretizedFeasibleSet U f g h h_b φ_b α α_b T N_c x =
      {u ∈ U |
        (∀ i : Fin (N_c + 1),
          -(α (h (φ_b ((i : ℝ) * T / (N_c : ℝ)) x))) ≤
            composedHDot h f g φ_b ((i : ℝ) * T / (N_c : ℝ)) x u) ∧
        -(α_b (h_b (φ_b T x))) ≤ composedHDot h_b f g φ_b T x u} := rfl

@[simp]
theorem mem_backupOpDiscretizedFeasibleSet_iff
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {h h_b : EuclideanSpace ℝ (Fin n) → ℝ}
    {φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {α α_b : ℝ → ℝ} {T : ℝ} {N_c : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin m)} :
    u ∈ backupOpDiscretizedFeasibleSet U f g h h_b φ_b α α_b T N_c x ↔
      u ∈ U ∧
      (∀ i : Fin (N_c + 1),
        -(α (h (φ_b ((i : ℝ) * T / (N_c : ℝ)) x))) ≤
          composedHDot h f g φ_b ((i : ℝ) * T / (N_c : ℝ)) x u) ∧
      -(α_b (h_b (φ_b T x))) ≤ composedHDot h_b f g φ_b T x u := Iff.rfl

/-- Feasible control-and-slack set for the slack-relaxed input-to-state safe backup CBF
optimization problem `(eq:backupOProbust)` with decision variables
$(u, \delta, \delta_{\rm b}) \in \mathcal{U} \times \mathbb{R}_{\ge 0}^{N_{\rm c} + 1} \times
\mathbb{R}_{\ge 0}$. -/
@[expose] def robustBackupOpFeasibleSet
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h h_b : EuclideanSpace ℝ (Fin n) → ℝ)
    (φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (α α_b : ℝ → ℝ) (σ σ_b T : ℝ) (N_c : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin m) × (Fin (N_c + 1) → ℝ) × ℝ) :=
  {w |
    w.1 ∈ U ∧
    (∀ i : Fin (N_c + 1), 0 ≤ w.2.1 i) ∧
    0 ≤ w.2.2 ∧
    (∀ i : Fin (N_c + 1),
      -(α (h (φ_b ((i : ℝ) * T / (N_c : ℝ)) x))) +
          σ * ‖fderiv ℝ (fun y ↦ h (φ_b ((i : ℝ) * T / (N_c : ℝ)) y)) x‖ ^ 2 - w.2.1 i ≤
        composedHDot h f g φ_b ((i : ℝ) * T / (N_c : ℝ)) x w.1) ∧
    -(α_b (h_b (φ_b T x))) +
        σ_b * ‖fderiv ℝ (fun y ↦ h_b (φ_b T y)) x‖ ^ 2 - w.2.2 ≤
      composedHDot h_b f g φ_b T x w.1}

theorem robustBackupOpFeasibleSet_def
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h h_b : EuclideanSpace ℝ (Fin n) → ℝ)
    (φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (α α_b : ℝ → ℝ) (σ σ_b T : ℝ) (N_c : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    robustBackupOpFeasibleSet U f g h h_b φ_b α α_b σ σ_b T N_c x =
      {w |
        w.1 ∈ U ∧
        (∀ i : Fin (N_c + 1), 0 ≤ w.2.1 i) ∧
        0 ≤ w.2.2 ∧
        (∀ i : Fin (N_c + 1),
          -(α (h (φ_b ((i : ℝ) * T / (N_c : ℝ)) x))) +
              σ * ‖fderiv ℝ (fun y ↦ h (φ_b ((i : ℝ) * T / (N_c : ℝ)) y)) x‖ ^ 2 - w.2.1 i ≤
            composedHDot h f g φ_b ((i : ℝ) * T / (N_c : ℝ)) x w.1) ∧
        -(α_b (h_b (φ_b T x))) +
            σ_b * ‖fderiv ℝ (fun y ↦ h_b (φ_b T y)) x‖ ^ 2 - w.2.2 ≤
          composedHDot h_b f g φ_b T x w.1} := rfl

@[simp]
theorem mem_robustBackupOpFeasibleSet_iff
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {h h_b : EuclideanSpace ℝ (Fin n) → ℝ}
    {φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {α α_b : ℝ → ℝ} {σ σ_b T : ℝ} {N_c : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    {w : EuclideanSpace ℝ (Fin m) × (Fin (N_c + 1) → ℝ) × ℝ} :
    w ∈ robustBackupOpFeasibleSet U f g h h_b φ_b α α_b σ σ_b T N_c x ↔
      w.1 ∈ U ∧
      (∀ i : Fin (N_c + 1), 0 ≤ w.2.1 i) ∧
      0 ≤ w.2.2 ∧
      (∀ i : Fin (N_c + 1),
        -(α (h (φ_b ((i : ℝ) * T / (N_c : ℝ)) x))) +
            σ * ‖fderiv ℝ (fun y ↦ h (φ_b ((i : ℝ) * T / (N_c : ℝ)) y)) x‖ ^ 2 - w.2.1 i ≤
          composedHDot h f g φ_b ((i : ℝ) * T / (N_c : ℝ)) x w.1) ∧
      -(α_b (h_b (φ_b T x))) +
          σ_b * ‖fderiv ℝ (fun y ↦ h_b (φ_b T y)) x‖ ^ 2 - w.2.2 ≤
        composedHDot h_b f g φ_b T x w.1 := Iff.rfl

private lemma composedHDot_affine
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (θ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (u v : EuclideanSpace ℝ (Fin m)) {a b : ℝ} (hab : a + b = 1) :
    composedHDot h f g φ_b θ x (a • u + b • v) =
      a * composedHDot h f g φ_b θ x u + b * composedHDot h f g φ_b θ x v := by
  simp only [composedHDot_apply, controlAffineRhs_apply]
  have hrhs : f x + WithLp.toLp 2 ((g x).mulVec (a • u + b • v).ofLp) =
      a • (f x + WithLp.toLp 2 ((g x).mulVec u.ofLp)) +
        b • (f x + WithLp.toLp 2 ((g x).mulVec v.ofLp)) := by
    have hfx : f x = a • f x + b • f x := by rw [← add_smul, hab, one_smul]
    rw [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul, WithLp.toLp_add, WithLp.toLp_smul,
      WithLp.toLp_smul]
    conv_lhs => rw [hfx]
    module
  rw [hrhs, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

private lemma affine_ge_combination {a b c d₁ d₂ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (h₁ : c ≤ d₁) (h₂ : c ≤ d₂) :
    c ≤ a * d₁ + b * d₂ := by
  have hm₁ := mul_le_mul_of_nonneg_left h₁ ha
  have hm₂ := mul_le_mul_of_nonneg_left h₂ hb
  have hc : (a + b) * c = c := by rw [hab, one_mul]
  linarith

/-- Convexity of the continuous-time backup CBF feasible set `(eq:backupOP)` whenever
$\mathcal{U}$ is convex. -/
theorem convex_backupOpFeasibleSet
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : Convex ℝ U)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h h_b : EuclideanSpace ℝ (Fin n) → ℝ)
    (φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (α α_b : ℝ → ℝ) (T : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Convex ℝ (backupOpFeasibleSet U f g h h_b φ_b α α_b T x) := by
  refine convex_iff_forall_pos.mpr fun u hu v hv a b ha hb hab ↦ ?_
  rw [mem_backupOpFeasibleSet_iff] at hu hv ⊢
  refine ⟨hU hu.1 hv.1 ha.le hb.le hab, fun θ hθ ↦ ?_, ?_⟩
  · rw [composedHDot_affine h f g φ_b θ x u v hab]
    exact affine_ge_combination ha.le hb.le hab (hu.2.1 θ hθ) (hv.2.1 θ hθ)
  · rw [composedHDot_affine h_b f g φ_b T x u v hab]
    exact affine_ge_combination ha.le hb.le hab hu.2.2 hv.2.2

/-- Convexity of the time-discretized backup CBF feasible set `(eq:backupOPdiscretized)`
whenever $\mathcal{U}$ is convex. -/
theorem convex_backupOpDiscretizedFeasibleSet
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : Convex ℝ U)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h h_b : EuclideanSpace ℝ (Fin n) → ℝ)
    (φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (α α_b : ℝ → ℝ) (T : ℝ) (N_c : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    Convex ℝ (backupOpDiscretizedFeasibleSet U f g h h_b φ_b α α_b T N_c x) := by
  refine convex_iff_forall_pos.mpr fun u hu v hv a b ha hb hab ↦ ?_
  rw [mem_backupOpDiscretizedFeasibleSet_iff] at hu hv ⊢
  refine ⟨hU hu.1 hv.1 ha.le hb.le hab, fun i ↦ ?_, ?_⟩
  · rw [composedHDot_affine h f g φ_b ((i : ℝ) * T / (N_c : ℝ)) x u v hab]
    exact affine_ge_combination ha.le hb.le hab (hu.2.1 i) (hv.2.1 i)
  · rw [composedHDot_affine h_b f g φ_b T x u v hab]
    exact affine_ge_combination ha.le hb.le hab hu.2.2 hv.2.2

/-- Convexity of the slack-relaxed input-to-state safe backup CBF feasible set
`(eq:backupOProbust)` whenever $\mathcal{U}$ is convex. -/
theorem convex_robustBackupOpFeasibleSet
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : Convex ℝ U)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h h_b : EuclideanSpace ℝ (Fin n) → ℝ)
    (φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (α α_b : ℝ → ℝ) (σ σ_b T : ℝ) (N_c : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    Convex ℝ (robustBackupOpFeasibleSet U f g h h_b φ_b α α_b σ σ_b T N_c x) := by
  refine convex_iff_forall_pos.mpr fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦ ?_
  rw [mem_robustBackupOpFeasibleSet_iff] at hw₁ hw₂ ⊢
  refine ⟨hU hw₁.1 hw₂.1 ha.le hb.le hab, fun i ↦ ?_, ?_, fun i ↦ ?_, ?_⟩
  · exact add_nonneg (mul_nonneg ha.le (hw₁.2.1 i)) (mul_nonneg hb.le (hw₂.2.1 i))
  · exact add_nonneg (mul_nonneg ha.le hw₁.2.2.1) (mul_nonneg hb.le hw₂.2.2.1)
  · rw [show (a • w₁ + b • w₂).1 = a • w₁.1 + b • w₂.1 from rfl,
      composedHDot_affine h f g φ_b ((i : ℝ) * T / (N_c : ℝ)) x w₁.1 w₂.1 hab]
    have hcomb := affine_ge_combination ha.le hb.le hab
      (sub_le_iff_le_add.mp (hw₁.2.2.2.1 i)) (sub_le_iff_le_add.mp (hw₂.2.2.2.1 i))
    have hs : (a • w₁ + b • w₂).2.1 i = a * w₁.2.1 i + b * w₂.2.1 i := rfl
    linarith
  · rw [show (a • w₁ + b • w₂).1 = a • w₁.1 + b • w₂.1 from rfl,
      composedHDot_affine h_b f g φ_b T x w₁.1 w₂.1 hab]
    have hcomb := affine_ge_combination ha.le hb.le hab
      (sub_le_iff_le_add.mp hw₁.2.2.2.2) (sub_le_iff_le_add.mp hw₂.2.2.2.2)
    have hs : (a • w₁ + b • w₂).2.2 = a * w₁.2.2 + b * w₂.2.2 := rfl
    linarith

/-- **Nonemptiness of the backup CBF optimization feasible set `(eq:backupOP)`**: under the
backup feasibility hypotheses, there exist $\alpha, \alpha_{\rm b} \in \mathcal{K}_\infty$ such
that for every $x \in \mathcal{S}_{\rm I}(T)$, $k_{\rm b}(x)$ belongs to the feasible set. -/
theorem nonempty_backupOpFeasibleSet
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {h h_b : EuclideanSpace ℝ (Fin n) → ℝ}
    {k_b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hback : IsBackupData f g U h h_b k_b φ_b)
    (hfb_c1 : ContDiff ℝ 1 (closedLoopField f g k_b))
    {T : ℝ} (hT : 0 ≤ T)
    (hSI_comp : IsCompact (backupEnlargedSet h h_b φ_b T)) :
    ∃ α α_b : ℝ → ℝ, ODE.IsClassKInf α ∧ ODE.IsClassKInf α_b ∧
      ∀ x ∈ backupEnlargedSet h h_b φ_b T,
        (backupOpFeasibleSet U f g h h_b φ_b α α_b T x).Nonempty := by
  obtain ⟨α, α_b, hα, hαb, hfeas⟩ :=
    backup_feasibility hback hfb_c1 hT hSI_comp
  refine ⟨α, α_b, hα, hαb, fun x hx ↦ ⟨k_b x, ?_⟩⟩
  rw [mem_backupOpFeasibleSet_iff]
  have hxS : x ∈ superlevelSet h :=
    backupEnlargedSet_subset_safe hT (fun y ↦ (hback.flow_sol y).apply_zero) hx
  exact ⟨hback.kb_mem_U x hxS, hfeas x hx⟩

/-- **Unconditional nonemptiness of the slack-relaxed robust backup QP `(eq:backupOProbust)`**:
whenever $\mathcal{U}$ is nonempty, choosing nonnegative slack variables renders the relaxed
problem feasible at every state $x \in \mathbb{R}^n$. -/
theorem nonempty_robustBackupOpFeasibleSet
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : U.Nonempty)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h h_b : EuclideanSpace ℝ (Fin n) → ℝ)
    (φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (α α_b : ℝ → ℝ) (σ σ_b T : ℝ) (N_c : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    (robustBackupOpFeasibleSet U f g h h_b φ_b α α_b σ σ_b T N_c x).Nonempty := by
  obtain ⟨u₀, hu₀⟩ := hU
  let δ : Fin (N_c + 1) → ℝ := fun i ↦
    max 0 (-(α (h (φ_b ((i : ℝ) * T / (N_c : ℝ)) x))) +
      σ * ‖fderiv ℝ (fun y ↦ h (φ_b ((i : ℝ) * T / (N_c : ℝ)) y)) x‖ ^ 2 -
      composedHDot h f g φ_b ((i : ℝ) * T / (N_c : ℝ)) x u₀)
  let δ_b : ℝ :=
    max 0 (-(α_b (h_b (φ_b T x))) + σ_b * ‖fderiv ℝ (fun y ↦ h_b (φ_b T y)) x‖ ^ 2 -
      composedHDot h_b f g φ_b T x u₀)
  refine ⟨(u₀, δ, δ_b), ?_⟩
  rw [mem_robustBackupOpFeasibleSet_iff]
  exact ⟨hu₀, fun _ ↦ le_max_left 0 _, le_max_left 0 _,
    fun _ ↦ sub_le_comm.mp (le_max_right _ _), sub_le_comm.mp (le_max_right _ _)⟩

section

open scoped Matrix

/-- Weighted quadratic norm squared $\|u\|_{\Gamma}^2 = u^\top \Gamma u$ for
$\Gamma \in \mathbb{R}^{m \times m}$ and $u \in \mathbb{R}^m$. -/
@[expose] noncomputable def quadFormNormSq
    (Γ : Matrix (Fin m) (Fin m) ℝ) (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  dotProduct u.ofLp (Γ *ᵥ u.ofLp)

theorem quadFormNormSq_def (Γ : Matrix (Fin m) (Fin m) ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    quadFormNormSq Γ u = dotProduct u.ofLp (Γ *ᵥ u.ofLp) := rfl

@[simp]
theorem quadFormNormSq_apply (Γ : Matrix (Fin m) (Fin m) ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    quadFormNormSq Γ u = dotProduct u.ofLp (Γ *ᵥ u.ofLp) := rfl

end

/-- Objective $\|u - k_{\rm d}(x)\|_{\Gamma}^2$ of the CBF quadratic program `(eq:QP)`. -/
@[expose] noncomputable def cbfQpObjective
    (Γ : Matrix (Fin m) (Fin m) ℝ)
    (k_d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  quadFormNormSq Γ (u - k_d x)

theorem cbfQpObjective_def
    (Γ : Matrix (Fin m) (Fin m) ℝ)
    (k_d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    cbfQpObjective Γ k_d x u = quadFormNormSq Γ (u - k_d x) := rfl

@[simp]
theorem cbfQpObjective_apply
    (Γ : Matrix (Fin m) (Fin m) ℝ)
    (k_d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    cbfQpObjective Γ k_d x u = quadFormNormSq Γ (u - k_d x) := rfl

/-- Feasible control set for the CBF quadratic program `(eq:QP)` at state
$x \in \mathbb{R}^n$. -/
@[expose] def cbfQpFeasibleSet
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin m)) :=
  {u ∈ U | -(α (h x)) ≤ hDot h f g x u}

theorem cbfQpFeasibleSet_def
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    cbfQpFeasibleSet U f g h α x = {u ∈ U | -(α (h x)) ≤ hDot h f g x u} := rfl

@[simp]
theorem mem_cbfQpFeasibleSet_iff
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {α : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin m)} :
    u ∈ cbfQpFeasibleSet U f g h α x ↔ u ∈ U ∧ -(α (h x)) ≤ hDot h f g x u := Iff.rfl

private lemma hDot_affine
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u v : EuclideanSpace ℝ (Fin m)) {a b : ℝ} (hab : a + b = 1) :
    hDot h f g x (a • u + b • v) = a * hDot h f g x u + b * hDot h f g x v := by
  simp only [hDot_apply, controlAffineRhs_apply]
  have hrhs : f x + WithLp.toLp 2 ((g x).mulVec (a • u + b • v).ofLp) =
      a • (f x + WithLp.toLp 2 ((g x).mulVec u.ofLp)) +
        b • (f x + WithLp.toLp 2 ((g x).mulVec v.ofLp)) := by
    have hfx : f x = a • f x + b • f x := by rw [← add_smul, hab, one_smul]
    rw [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul, WithLp.toLp_add, WithLp.toLp_smul,
      WithLp.toLp_smul]
    conv_lhs => rw [hfx]
    module
  rw [hrhs, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- Convexity of the CBF quadratic program feasible set `(eq:QP)` whenever
$\mathcal{U}$ is convex. -/
theorem convex_cbfQpFeasibleSet
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : Convex ℝ U)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Convex ℝ (cbfQpFeasibleSet U f g h α x) := by
  refine convex_iff_forall_pos.mpr fun u hu v hv a b ha hb hab ↦ ?_
  rw [mem_cbfQpFeasibleSet_iff] at hu hv ⊢
  refine ⟨hU hu.1 hv.1 ha.le hb.le hab, ?_⟩
  rw [hDot_affine h f g x u v hab]
  exact affine_ge_combination ha.le hb.le hab hu.2 hv.2

/-- Nonemptiness of the CBF quadratic program feasible set `(eq:QP)` at any state
$x \in \mathcal{S} = \{x : h(x) \ge 0\}$ when $h$ is a control barrier function with witness
$\alpha$. -/
theorem nonempty_cbfQpFeasibleSet
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {α : ℝ → ℝ}
    (hcbf : IsControlBarrierFunctionWith f g U h α)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ superlevelSet h) :
    (cbfQpFeasibleSet U f g h α x).Nonempty := by
  obtain ⟨u, huU, hlt⟩ := (isControlBarrierFunctionWith_iff.mp hcbf).2 x hx
  exact ⟨u, mem_cbfQpFeasibleSet_iff.mpr ⟨huU, hlt.le⟩⟩

/-- Inclusion of the continuous-time backup QP feasible set `(eq:backupOP)` inside the
time-discretized feasible set `(eq:backupOPdiscretized)` for horizon $T \ge 0$ and
$N_{\rm c} > 0$. -/
theorem backupOpFeasibleSet_subset_discretized
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {h h_b : EuclideanSpace ℝ (Fin n) → ℝ}
    {φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {α α_b : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) {N_c : ℕ} (hNc : 0 < N_c)
    {x : EuclideanSpace ℝ (Fin n)} :
    backupOpFeasibleSet U f g h h_b φ_b α α_b T x ⊆
      backupOpDiscretizedFeasibleSet U f g h h_b φ_b α α_b T N_c x := by
  intro u hu
  rw [mem_backupOpFeasibleSet_iff] at hu
  rw [mem_backupOpDiscretizedFeasibleSet_iff]
  refine ⟨hu.1, fun i ↦ hu.2.1 ((i : ℝ) * T / (N_c : ℝ)) ⟨by positivity, ?_⟩, hu.2.2⟩
  have hNc_pos : (0 : ℝ) < (N_c : ℝ) := Nat.cast_pos.mpr hNc
  have hi_le : (i : ℝ) ≤ (N_c : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.isLt)
  exact (div_le_iff₀ hNc_pos).mpr (by nlinarith)

/-- **Nonemptiness of the time-discretized backup CBF QP `(eq:backupOPdiscretized)`**: under the
backup feasibility hypotheses with $T \ge 0$ and $N_{\rm c} > 0$, there exist
$\alpha, \alpha_{\rm b} \in \mathcal{K}_\infty$ such that the discretized feasible set is
nonempty at every $x \in \mathcal{S}_{\rm I}(T)$. -/
theorem nonempty_backupOpDiscretizedFeasibleSet
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {h h_b : EuclideanSpace ℝ (Fin n) → ℝ}
    {k_b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hback : IsBackupData f g U h h_b k_b φ_b)
    (hfb_c1 : ContDiff ℝ 1 (closedLoopField f g k_b))
    {T : ℝ} (hT : 0 ≤ T) {N_c : ℕ} (hNc : 0 < N_c)
    (hSI_comp : IsCompact (backupEnlargedSet h h_b φ_b T)) :
    ∃ α α_b : ℝ → ℝ, ODE.IsClassKInf α ∧ ODE.IsClassKInf α_b ∧
      ∀ x ∈ backupEnlargedSet h h_b φ_b T,
        (backupOpDiscretizedFeasibleSet U f g h h_b φ_b α α_b T N_c x).Nonempty := by
  obtain ⟨α, α_b, hα, hαb, hne⟩ :=
    nonempty_backupOpFeasibleSet hback hfb_c1 hT hSI_comp
  refine ⟨α, α_b, hα, hαb, fun x hx ↦ ?_⟩
  obtain ⟨u, hu⟩ := hne x hx
  exact ⟨u, backupOpFeasibleSet_subset_discretized hT hNc hu⟩

/-- Slack-augmented objective $\|u - k_{\rm d}(x)\|_{\Gamma}^2 + \sum_{i=0}^{N_{\rm c}}
p_i \delta_i^2 + p_{\rm b} \delta_{\rm b}^2$ for the robust backup QP `(eq:backupOProbust)`. -/
@[expose] noncomputable def robustBackupOpObjective
    (Γ : Matrix (Fin m) (Fin m) ℝ)
    (k_d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    {N_c : ℕ} (p : Fin (N_c + 1) → ℝ) (p_b : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin m) × (Fin (N_c + 1) → ℝ) × ℝ) : ℝ :=
  cbfQpObjective Γ k_d x w.1 + (∑ i : Fin (N_c + 1), p i * (w.2.1 i) ^ 2) + p_b * w.2.2 ^ 2

theorem robustBackupOpObjective_def
    (Γ : Matrix (Fin m) (Fin m) ℝ)
    (k_d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    {N_c : ℕ} (p : Fin (N_c + 1) → ℝ) (p_b : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin m) × (Fin (N_c + 1) → ℝ) × ℝ) :
    robustBackupOpObjective Γ k_d p p_b x w =
      cbfQpObjective Γ k_d x w.1 +
        (∑ i : Fin (N_c + 1), p i * (w.2.1 i) ^ 2) + p_b * w.2.2 ^ 2 := rfl

@[simp]
theorem robustBackupOpObjective_apply
    (Γ : Matrix (Fin m) (Fin m) ℝ)
    (k_d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    {N_c : ℕ} (p : Fin (N_c + 1) → ℝ) (p_b : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin m) × (Fin (N_c + 1) → ℝ) × ℝ) :
    robustBackupOpObjective Γ k_d p p_b x w =
      cbfQpObjective Γ k_d x w.1 +
        (∑ i : Fin (N_c + 1), p i * (w.2.1 i) ^ 2) + p_b * w.2.2 ^ 2 := rfl

end OptimizationProblems

section BackupWitness

/-- Non-degenerate 2D bounded-input joint-hypothesis witness for `backup_feasibility`,
`backup_controller_exists`, `backup_controller_forward_invariant`, `backup_set_safety`, and
`nonempty_backupOpFeasibleSet`: with $\mathcal{U} = [-2, 2]^2$, $f(x) = -x$, $g \equiv I_2$,
$h(x) = 1 - \|x\|^2$, $h_{\rm b}(x) = 1/4 - \|x\|^2$, $k_{\rm b} \equiv 0$,
$\phi_{\rm b}(\theta, x) = \mathrm{e}^{-\theta} x$, and $T = 1$, every joint hypothesis and
conclusion holds simultaneously together with strict inclusions $\mathcal{S}_{\rm b} \subset
\mathcal{S}$ and $\mathcal{S}_{\rm b} \subset \mathcal{S}_{\rm I}(1)$ witnessed by
$(1, 0) \in \mathcal{S}_{\rm I}(1) \setminus \mathcal{S}_{\rm b}$. -/
theorem backup_safety_nontrivial_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (g : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (U : Set (EuclideanSpace ℝ (Fin 2)))
      (h h_b : EuclideanSpace ℝ (Fin 2) → ℝ)
      (k_b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (φ_b : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (T : ℝ) (α α_b : ℝ → ℝ)
      (k : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      (superlevelSet h_b).Nonempty ∧ superlevelSet h ≠ Set.univ ∧
      U.Nonempty ∧ U ≠ Set.univ ∧ Bornology.IsBounded U ∧ Convex ℝ U ∧ 0 < T ∧
      IsBackupData f g U h h_b k_b φ_b ∧ ContDiff ℝ 1 (closedLoopField f g k_b) ∧
      (∀ x, k_b x ∈ U) ∧
      IsCompact (backupEnlargedSet h h_b φ_b T) ∧
      ContinuousOn (Function.uncurry φ_b) (Icc (0 : ℝ) T ×ˢ univ) ∧
      (∀ θ ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (fun y ↦ φ_b θ y)) ∧
      ContinuousOn
        (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ (fun y ↦ h (φ_b p.1 y)) p.2)
        (Icc (0 : ℝ) T ×ˢ univ) ∧
      HasInwardBackupDirection h h_b φ_b T ∧
      ODE.IsClassKInf α ∧ ODE.IsClassKInf α_b ∧ LocallyLipschitz k ∧ (∀ x, k x ∈ U) ∧
      (∀ x ∈ backupEnlargedSet h h_b φ_b T,
        (∀ θ ∈ Icc (0 : ℝ) T, -(α (h (φ_b θ x))) ≤ composedHDot h f g φ_b θ x (k x)) ∧
        -(α_b (h_b (φ_b T x))) ≤ composedHDot h_b f g φ_b T x (k x)) ∧
      IsForwardInvariantClosedLoop f g k (backupEnlargedSet h h_b φ_b T) ∧
      backupEnlargedSet h h_b φ_b T ⊆ superlevelSet h ∧
      IsControlInvariant f g U (backupEnlargedSet h h_b φ_b T) ∧
      (∀ (α' α_b' : ℝ → ℝ) (k' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
        ODE.IsClassKInf α' → ODE.IsClassKInf α_b' → LocallyLipschitz k' →
        (∀ x, k' x ∈ U) →
        (∀ x ∈ backupEnlargedSet h h_b φ_b T,
          (∀ θ ∈ Icc (0 : ℝ) T, -(α' (h (φ_b θ x))) ≤ composedHDot h f g φ_b θ x (k' x)) ∧
          -(α_b' (h_b (φ_b T x))) ≤ composedHDot h_b f g φ_b T x (k' x)) →
        IsForwardInvariantClosedLoop f g k' (backupEnlargedSet h h_b φ_b T)) ∧
      (∀ x ∈ backupEnlargedSet h h_b φ_b T,
        (backupOpFeasibleSet U f g h h_b φ_b α α_b T x).Nonempty) ∧
      superlevelSet h_b ⊂ superlevelSet h ∧
      superlevelSet h_b ⊂ backupEnlargedSet h h_b φ_b T ∧
      WithLp.toLp 2 ![1, 0] ∈ backupEnlargedSet h h_b φ_b T \ superlevelSet h_b := by
  let U : Set (EuclideanSpace ℝ (Fin 2)) := {u | ∀ i, u i ∈ Icc (-2 : ℝ) 2}
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ -x
  let g : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 1 - ‖x‖ ^ 2
  let h_b : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 1 / 4 - ‖x‖ ^ 2
  let k_b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let φ_b : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun θ x ↦ Real.exp (-θ) • x
  let T : ℝ := 1
  have hT : 0 ≤ T := by norm_num [T]
  have hT_pos : 0 < T := by norm_num [T]
  have hnorm_sq : ∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := fun x ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
  have hSb_ne : (superlevelSet h_b).Nonempty := ⟨0, by simp [h_b]⟩
  have hS_ne_univ : superlevelSet h ≠ Set.univ := fun huniv ↦ by
    have hmem := huniv ▸ Set.mem_univ (WithLp.toLp 2 ![2, 0])
    rw [mem_superlevelSet_iff] at hmem
    have hval : h (WithLp.toLp 2 ![2, 0]) = -3 := by dsimp [h]; rw [hnorm_sq]; norm_num
    linarith
  have hU_ne : U.Nonempty := ⟨0, fun _ ↦ ⟨by norm_num, by norm_num⟩⟩
  have hU_ne_univ : U ≠ Set.univ := fun huniv ↦ by
    have h0 := (huniv ▸ Set.mem_univ (WithLp.toLp 2 ![3, 0])) 0
    simp only [Matrix.cons_val_zero, mem_Icc] at h0; linarith
  have hU_bdd : Bornology.IsBounded U := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨3, fun u hu ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq0 : u 0 ^ 2 ≤ 4 := by nlinarith [(hu 0).1, (hu 0).2]
    have hsq1 : u 1 ^ 2 ≤ 4 := by nlinarith [(hu 1).1, (hu 1).2]
    exact le_of_sq_le_sq (by rw [hnorm_sq]; linarith) (by norm_num)
  have hU_conv : Convex ℝ U := by
    have heq : U = ⋂ i : Fin 2,
        ((EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap ⁻¹' Icc (-2 : ℝ) 2) := by
      ext u; simp [U]
    rw [heq]
    exact convex_iInter fun i ↦
      (convex_Icc (-2 : ℝ) 2).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hquad : ∀ c : ℝ, ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ c - ‖x‖ ^ 2) ∧
      ∀ x v, fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ c - ‖y‖ ^ 2) x v =
        -2 * (x 0 * v 0 + x 1 * v 1) := by
    intro c
    have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ c - ‖x‖ ^ 2) =
        fun x ↦ c - (p₀ x * p₀ x + p₁ x * p₁ x) := by
      ext x; dsimp [p₀, p₁]; rw [hnorm_sq, sq, sq]
    refine ⟨?_, fun x v ↦ ?_⟩
    · rw [heq]
      exact (contDiff_const.sub
        ((p₀.contDiff.mul p₀.contDiff).add (p₁.contDiff.mul p₁.contDiff))).of_le le_top
    · let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
        0 - (p₀ x • p₀ + p₀ x • p₀ + (p₁ x • p₁ + p₁ x • p₁))
      have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ c - ‖y‖ ^ 2) D x := by
        rw [heq]
        exact (hasFDerivAt_const c x).sub
          ((p₀.hasFDerivAt.mul p₀.hasFDerivAt).add (p₁.hasFDerivAt.mul p₁.hasFDerivAt))
      rw [hfd.fderiv]
      simp only [D, sub_apply, zero_apply, add_apply, smul_apply, smul_eq_mul,
        p₀, p₁, PiLp.proj_apply]
      ring
  have hreg_quad : ∀ {c : ℝ}, 0 < c →
      IsRegularZeroLevel (fun x : EuclideanSpace ℝ (Fin 2) ↦ c - ‖x‖ ^ 2) := by
    intro c hc
    refine ⟨(hquad c).1, fun x hx hfd0 ↦ ?_⟩
    have hxx : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ c - ‖y‖ ^ 2) x x = 0 := by
      rw [hfd0]; simp
    rw [(hquad c).2 x x] at hxx
    have hxc : x 0 ^ 2 + x 1 ^ 2 = c := by rw [← hnorm_sq]; linarith
    linarith [show x 0 * x 0 + x 1 * x 1 = x 0 ^ 2 + x 1 ^ 2 by ring]
  have hh_c1 : ContDiff ℝ 1 h := (hquad 1).1
  have hhb_c1 : ContDiff ℝ 1 h_b := (hquad (1 / 4)).1
  have hh_fderiv : ∀ x v, fderiv ℝ h x v = -2 * (x 0 * v 0 + x 1 * v 1) := (hquad 1).2
  have hhb_fderiv : ∀ x v, fderiv ℝ h_b x v = -2 * (x 0 * v 0 + x 1 * v 1) := (hquad (1 / 4)).2
  have hkb_U : ∀ x, k_b x ∈ U := fun _ _ ↦ ⟨by simp [k_b], by simp [k_b]⟩
  have hf_lip : LocallyLipschitz f := (LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, neg_sub_neg,
      norm_sub_rev]).locallyLipschitz
  have hg_lip : LocallyLipschitz g := (LipschitzWith.const 1).locallyLipschitz
  have hkb_lip : LocallyLipschitz k_b := (LipschitzWith.const 0).locallyLipschitz
  have hfb_eq : closedLoopField f g k_b = fun x ↦ -x := by
    ext x i; simp [closedLoopField_apply, controlAffineRhs_apply, f, g, k_b]
  have hfb_c1 : ContDiff ℝ 1 (closedLoopField f g k_b) := by
    rw [hfb_eq]; exact contDiff_id.neg
  have hφ_norm_sq : ∀ {θ : ℝ}, 0 ≤ θ → ∀ x, ‖φ_b θ x‖ ^ 2 ≤ ‖x‖ ^ 2 := fun {θ} hθ x ↦ by
    have hexp_le : Real.exp (-θ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hnorm_le : ‖φ_b θ x‖ ≤ ‖x‖ := by
      dsimp [φ_b]; rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hexp_le (norm_nonneg x)
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  have hback : IsBackupData f g U h h_b k_b φ_b := by
    refine ⟨hreg_quad one_pos, hreg_quad (by norm_num), fun x hx ↦ ?_, hf_lip, hg_lip, hkb_lip,
      fun x _ ↦ hkb_U x, fun x₀ ↦ ?_, fun x hx θ hθ ↦ ?_⟩
    · rw [mem_superlevelSet_iff] at hx ⊢; dsimp [h, h_b] at hx ⊢; linarith
    · rw [ODE.isGlobalForwardODESol_iff]
      refine ⟨by simp [φ_b], fun _ _ ↦ trivial, fun t _ ↦ ?_⟩
      rw [hfb_eq]
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa only [Function.comp_def, mul_neg, mul_one] using
          (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg' t)
      have hsmul : HasDerivAt (fun s : ℝ ↦ φ_b s x₀) (-φ_b t x₀) t := by
        simpa only [φ_b, neg_smul] using hexp.smul_const x₀
      exact hsmul.hasDerivWithinAt
    · rw [mem_superlevelSet_iff] at hx ⊢
      have hsq := hφ_norm_sq hθ x; dsimp [h_b] at hx ⊢; linarith
  have hφ_c1 : ContDiff ℝ 1 (Function.uncurry φ_b) := by
    change ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-p.1) • p.2)
    exact ((Real.contDiff_exp.comp contDiff_fst.neg).smul contDiff_snd).of_le le_top
  have hφ_smooth : ∀ θ ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (fun y ↦ φ_b θ y) := fun θ _ ↦
    hφ_c1.comp (contDiff_const.prodMk contDiff_id)
  have hSI_comp : IsCompact (backupEnlargedSet h h_b φ_b T) := by
    refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).of_isClosed_subset
      (isClosed_backupEnlargedSet hT hh_c1.continuous hhb_c1.continuous
        fun θ hθ ↦ (hφ_smooth θ hθ).continuous) fun x hx ↦ ?_
    have hxS := mem_superlevelSet_iff.mp
      (backupEnlargedSet_subset_safe hT (fun y ↦ by simp [φ_b]) hx)
    rw [mem_closedBall_zero_iff]
    exact le_of_sq_le_sq (by dsimp [h] at hxS; linarith) zero_le_one
  have hcomp_fd : ∀ {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hFc1 : ContDiff ℝ 1 F)
      (hFfd : ∀ z v, fderiv ℝ F z v = -2 * (z 0 * v 0 + z 1 * v 1))
      (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      fderiv ℝ (fun y ↦ F (φ_b θ y)) x (-x) = 2 * ‖φ_b θ x‖ ^ 2 := by
    intro F hFc1 hFfd θ x
    let c : ℝ := Real.exp (-θ)
    have hlin : HasFDerivAt (fun y ↦ φ_b θ y)
        (c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x :=
      (hasFDerivAt_id x).const_smul c
    have hcomp : HasFDerivAt (fun y ↦ F (φ_b θ y))
        ((fderiv ℝ F (φ_b θ x)).comp
          (c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))) x :=
      ((hFc1.differentiable one_ne_zero) (φ_b θ x)).hasFDerivAt.comp x hlin
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, hFfd, hnorm_sq (φ_b θ x)]
    simp only [φ_b, c, WithLp.ofLp_smul, WithLp.ofLp_neg, Pi.smul_apply, Pi.neg_apply,
      smul_eq_mul]
    ring
  have hinw : HasInwardBackupDirection h h_b φ_b T := fun x _ ↦
    ⟨-x,
      fun θ _ hx0 ↦ by rw [hcomp_fd hh_c1 hh_fderiv θ x]; dsimp [h] at hx0; linarith,
      fun hx0 ↦ by rw [hcomp_fd hhb_c1 hhb_fderiv T x]; dsimp [h_b] at hx0; linarith⟩
  obtain ⟨α, α_b, k, hα, hαb, hk_lip, hk_U, hcond⟩ :=
    backup_controller_exists hback hfb_c1 hT hkb_U hSI_comp
  have hinv := backup_controller_forward_invariant hback hfb_c1 hT hinw hα hαb hk_lip hcond
  have hsafety := backup_set_safety hback hfb_c1 hT hkb_U hSI_comp hinw
  have hne_op : ∀ x ∈ backupEnlargedSet h h_b φ_b T,
      (backupOpFeasibleSet U f g h h_b φ_b α α_b T x).Nonempty := fun x hx ↦
    ⟨k x, mem_backupOpFeasibleSet_iff.mpr ⟨hk_U x, hcond x hx⟩⟩
  let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hx₁_sq : ‖x₁‖ ^ 2 = 1 := by rw [hnorm_sq]; simp [x₁]
  have hx₁_not_sb : x₁ ∉ superlevelSet h_b := by
    rw [mem_superlevelSet_iff]; dsimp [h_b]; linarith
  have hx₁_SI : x₁ ∈ backupEnlargedSet h h_b φ_b T := by
    rw [mem_backupEnlargedSet_iff]
    refine ⟨fun θ hθ ↦ ?_, ?_⟩
    · rw [mem_superlevelSet_iff]; have hsq := hφ_norm_sq hθ.1 x₁; dsimp [h]; linarith
    · rw [mem_superlevelSet_iff]
      have hexp1 : (2 : ℝ) < Real.exp 1 := by
        linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
      have hmul : Real.exp (-1 : ℝ) * Real.exp 1 = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hexp_neg1 : Real.exp (-1 : ℝ) < 1 / 2 := by nlinarith [Real.exp_pos (-1 : ℝ)]
      have hsq_lt : ‖φ_b T x₁‖ ^ 2 < 1 / 4 := by
        dsimp [φ_b, T]
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, hx₁_sq, mul_one]
        nlinarith [Real.exp_pos (-1 : ℝ)]
      dsimp [h_b]; linarith
  exact ⟨f, g, U, h, h_b, k_b, φ_b, T, α, α_b, k,
    hSb_ne, hS_ne_univ, hU_ne, hU_ne_univ, hU_bdd, hU_conv, hT_pos, hback, hfb_c1, hkb_U,
    hSI_comp, hφ_c1.continuous.continuousOn, hφ_smooth,
    continuousOn_fderiv_comp_backupFlow hback hfb_c1 hh_c1 hT,
    hinw, hα, hαb, hk_lip, hk_U, hcond, hinv, hsafety.1, hsafety.2.2.1, hsafety.2.2.2, hne_op,
    ssubset_iff_subset_ne.mpr ⟨hback.subset_safe,
      fun heq ↦ hx₁_not_sb (heq ▸ by rw [mem_superlevelSet_iff]; dsimp [h]; linarith)⟩,
    ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ mem_backupEnlargedSet_iff.mpr
      ⟨fun θ hθ ↦ hback.subset_safe (hback.backup_inv x hx θ hθ.1), hback.backup_inv x hx T hT⟩,
      fun heq ↦ hx₁_not_sb (heq ▸ hx₁_SI)⟩,
    ⟨hx₁_SI, hx₁_not_sb⟩⟩

end BackupWitness

end Papers.arxiv_2303_03247
