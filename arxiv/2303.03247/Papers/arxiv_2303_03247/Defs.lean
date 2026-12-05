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

public import PaperLib.Analysis.ODE.CompactExit
public import PaperLib.Analysis.ODE.ControlBarrier
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Core Definitions for Safety-Critical Control with Bounded Inputs via Reduced Order Models

Canonical definitions on `EuclideanSpace ℝ (Fin n)` and `Matrix` for control-affine dynamical
systems, forward and control invariance, control barrier functions (CBFs), backup sets and
enlarged invariant sets, full-order/reduced-order model projections, ideal tracking invariant
sets, and input-to-state safe (ISSf) backup sets.

## Main declarations

- `Papers.arxiv_2303_03247.controlAffineRhs`, `Papers.arxiv_2303_03247.closedLoopField`:
  control-affine vector field $f(x) + g(x) u$ and closed-loop field $f(x) + g(x) k(x)$.
- `Papers.arxiv_2303_03247.IsForwardInvariantClosedLoop`,
  `Papers.arxiv_2303_03247.IsControlInvariant`: forward and control invariance along closed-loop
  trajectories.
- `Papers.arxiv_2303_03247.superlevelSet`, `Papers.arxiv_2303_03247.IsRegularZeroLevel`,
  `Papers.arxiv_2303_03247.hDot`, `Papers.arxiv_2303_03247.IsControlBarrierFunctionWith`,
  `Papers.arxiv_2303_03247.IsControlBarrierFunction`:
  barrier superlevel safe sets and control barrier functions.
- `Papers.arxiv_2303_03247.IsBackupData`, `Papers.arxiv_2303_03247.backupEnlargedSet`,
  `Papers.arxiv_2303_03247.composedHDot`: backup set assumptions, enlarged invariant set
  $\mathcal{S}_{\rm I}$, and directional derivatives along the backup flow.
- `Papers.arxiv_2303_03247.fosSafeSet`, `Papers.arxiv_2303_03247.fosClosedLoopField`,
  `Papers.arxiv_2303_03247.romDiscrepancy`, `Papers.arxiv_2303_03247.fosBackupSet`:
  full-order system (FOS) safe set $\mathcal{C}$, closed-loop dynamics, tracking discrepancy $d$,
  and lifted invariant set $\mathcal{C}_{\rm I}$.
- `Papers.arxiv_2303_03247.IdealTrackingBound`,
  `Papers.arxiv_2303_03247.idealTrackingBarrier`,
  `Papers.arxiv_2303_03247.idealTrackingSafeSet`: exponential tracking bound and time-varying
  invariant set $\mathcal{C}_{\rm d}(t)$ under ideal tracking.
- `Papers.arxiv_2303_03247.ISSTrackingBound`,
  `Papers.arxiv_2303_03247.robustBackupNeighborhood`,
  `Papers.arxiv_2303_03247.issfTrackingBarrier`,
  `Papers.arxiv_2303_03247.issfTrackingSafeSet`: input-to-state tracking bound, neighborhood
  $\mathcal{S}_{\rm d}$, and robust time-varying safe set $\mathcal{C}_{\rm d}(t)$.

## Source correspondence

- `2022_acc.tex` (`arXiv:2303.03247v1`), Sections II–III:
  - Eqs. `(eq:system)`, `(eq:closedloop)`: `controlAffineRhs`, `closedLoopField`.
  - Section II Definitions 1–2: `IsForwardInvariantClosedLoop`, `IsControlInvariant`.
  - Eq. `(eq:safeset)` and Definition 3: `superlevelSet`,
    `IsRegularZeroLevel`, `hDot`, `IsControlBarrierFunctionWith`, `IsControlBarrierFunction`.
  - Eqs. `(eq:backupset)`, `(eq:backupsystem)`, Assumption 1,
    Eqs. `(eq:invariantset)`, `(eq:hdot)`: `IsBackupData`, `backupEnlargedSet`, `composedHDot`.
  - Eqs. `(eq:fullsystem)`–`(eq:disturbedsystem)` and $\mathcal{C}_{\rm I}$: `fosSafeSet`,
    `fosClosedLoopField`, `romDiscrepancy`, `fosBackupSet`.
  - Assumption 2, Eqs. `(eq:invariantset_timevarying)`–
    `(eq:timevarying_extension)`: `IdealTrackingBound`, `idealTrackingBarrier`,
    `idealTrackingSafeSet`.
  - Assumption 3, Eqs. `(eq:backup_condition_robust)`–
    `(eq:timevarying_extension_robust)`: `ISSTrackingBound`, `robustBackupNeighborhood`,
    `issfTrackingBarrier`, `issfTrackingSafeSet`.

## Formalization notes

None in definitions; see `Papers/arxiv_2303_03247/README.md` (`## Formalization Notes`) for the
additional compactness hypothesis in Lemma 2 (`lemma:backup_feasibility`) and the boundary
constraint qualification in Theorem 2 (`thm:backup`) and Theorem 3 (`thm:tracking`, $A = 0$).
-/

@[expose] public section

open Filter Set

namespace Papers.arxiv_2303_03247

open scoped Matrix.Norms.Elementwise

/-! ### 1. Control-Affine Systems, Invariance, and Control Barrier Functions -/

section ControlAffine

variable {n m : ℕ}

/-- Control-affine vector field $f(x) + g(x) u$ on `EuclideanSpace ℝ (Fin n)`. -/
def controlAffineRhs (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  f x + WithLp.toLp 2 (Matrix.mulVec (g x) u.ofLp)

theorem controlAffineRhs_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    controlAffineRhs f g x u = f x + WithLp.toLp 2 (Matrix.mulVec (g x) u.ofLp) := rfl

@[simp]
theorem controlAffineRhs_apply (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    controlAffineRhs f g x u = f x + WithLp.toLp 2 (Matrix.mulVec (g x) u.ofLp) := rfl

/-- Closed-loop control-affine vector field $f(x) + g(x) k(x)$. -/
def closedLoopField (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  controlAffineRhs f g x (k x)

theorem closedLoopField_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    closedLoopField f g k x = controlAffineRhs f g x (k x) := rfl

@[simp]
theorem closedLoopField_apply (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    closedLoopField f g k x = controlAffineRhs f g x (k x) := rfl

/-- Forward invariance of `S` along the closed-loop system $\dot{x} = f(x) + g(x) k(x)$
(Section II, Definition 1). -/
def IsForwardInvariantClosedLoop (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (S : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ODE.IsForwardInvariant (closedLoopField f g k) S

theorem isForwardInvariantClosedLoop_def
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (S : Set (EuclideanSpace ℝ (Fin n))) :
    IsForwardInvariantClosedLoop f g k S = ODE.IsForwardInvariant (closedLoopField f g k) S :=
  rfl

@[simp]
theorem isForwardInvariantClosedLoop_iff
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {S : Set (EuclideanSpace ℝ (Fin n))} :
    IsForwardInvariantClosedLoop f g k S ↔ ODE.IsForwardInvariant (closedLoopField f g k) S :=
  Iff.rfl

/-- Control invariance of `S` under admissible locally Lipschitz feedback controllers
$k : \mathbb{R}^n \to \mathcal{U}$ (Section II, Definition 2). -/
def IsControlInvariant (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (S : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m),
    LocallyLipschitz k ∧ (∀ x, k x ∈ U) ∧ IsForwardInvariantClosedLoop f g k S

theorem isControlInvariant_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (S : Set (EuclideanSpace ℝ (Fin n))) :
    IsControlInvariant f g U S =
      (∃ k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m),
        LocallyLipschitz k ∧ (∀ x, k x ∈ U) ∧ IsForwardInvariantClosedLoop f g k S) := rfl

@[simp]
theorem isControlInvariant_iff {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {S : Set (EuclideanSpace ℝ (Fin n))} :
    IsControlInvariant f g U S ↔
      ∃ k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m),
        LocallyLipschitz k ∧ (∀ x, k x ∈ U) ∧ IsForwardInvariantClosedLoop f g k S := Iff.rfl

/-- $0$-superlevel safe set $\{x \in \mathbb{R}^n : h(x) \ge 0\}$. -/
def superlevelSet (h : EuclideanSpace ℝ (Fin n) → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | 0 ≤ h x}

theorem superlevelSet_def (h : EuclideanSpace ℝ (Fin n) → ℝ) :
    superlevelSet h = {x | 0 ≤ h x} := rfl

@[simp]
theorem mem_superlevelSet_iff {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ superlevelSet h ↔ 0 ≤ h x := Iff.rfl

/-- Regularity hypothesis on the $0$-level set of $h$: $h$ is $C^1$ and $h(x) = 0$ implies
$\mathrm{D}h(x) \ne 0$. -/
def IsRegularZeroLevel (h : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiff ℝ 1 h ∧ ∀ x, h x = 0 → fderiv ℝ h x ≠ 0

theorem isRegularZeroLevel_def (h : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsRegularZeroLevel h = (ContDiff ℝ 1 h ∧ ∀ x, h x = 0 → fderiv ℝ h x ≠ 0) := rfl

@[simp]
theorem isRegularZeroLevel_iff {h : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsRegularZeroLevel h ↔ ContDiff ℝ 1 h ∧ ∀ x, h x = 0 → fderiv ℝ h x ≠ 0 := Iff.rfl

/-- Time derivative $\dot{h}(x, u) = \nabla h(x) (f(x) + g(x) u)$ along the control-affine
dynamics. -/
noncomputable def hDot (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  fderiv ℝ h x (controlAffineRhs f g x u)

theorem hDot_def (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    hDot h f g x u = fderiv ℝ h x (controlAffineRhs f g x u) := rfl

@[simp]
theorem hDot_apply (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    hDot h f g x u = fderiv ℝ h x (controlAffineRhs f g x u) := rfl

/-- Control barrier function (CBF) witness predicate with explicit comparison function
$\alpha \in \mathcal{K}_\infty$ on $\mathcal{S} = \{x : h(x) \ge 0\}$
(Section II-A, Definition 3, ). Over $[-\infty, +\infty]$, the strict inequality
$\sup_{u \in \mathcal{U}} \dot{h}(x, u) > -\alpha(h(x))$ is equivalent to
$\exists u \in \mathcal{U},\, -\alpha(h(x)) < \dot{h}(x, u)$, valid for both bounded and unbounded
$\mathcal{U}$ (including $\mathcal{U} = \mathbb{R}^m$) and properly false when
$\mathcal{U} = \emptyset$. -/
def IsControlBarrierFunctionWith
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (α : ℝ → ℝ) : Prop :=
  ODE.IsClassKInf α ∧
    ∀ x ∈ superlevelSet h, ∃ u ∈ U, -α (h x) < hDot h f g x u

theorem isControlBarrierFunctionWith_def
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (α : ℝ → ℝ) :
    IsControlBarrierFunctionWith f g U h α =
      (ODE.IsClassKInf α ∧
        ∀ x ∈ superlevelSet h, ∃ u ∈ U, -α (h x) < hDot h f g x u) := rfl

@[simp]
theorem isControlBarrierFunctionWith_iff
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {α : ℝ → ℝ} :
    IsControlBarrierFunctionWith f g U h α ↔
      ODE.IsClassKInf α ∧
        ∀ x ∈ superlevelSet h, ∃ u ∈ U, -α (h x) < hDot h f g x u := Iff.rfl

/-- Control barrier function (CBF) predicate on $\mathcal{S} = \{x : h(x) \ge 0\}$
(Section II-A, Definition 3, ). -/
def IsControlBarrierFunction
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ α : ℝ → ℝ, IsControlBarrierFunctionWith f g U h α

theorem isControlBarrierFunction_def
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsControlBarrierFunction f g U h =
      (∃ α : ℝ → ℝ, IsControlBarrierFunctionWith f g U h α) := rfl

@[simp]
theorem isControlBarrierFunction_iff
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsControlBarrierFunction f g U h ↔
      ∃ α : ℝ → ℝ, IsControlBarrierFunctionWith f g U h α := Iff.rfl

end ControlAffine

/-! ### 2. Backup Set Method Definitions -/

section BackupSet

variable {n m : ℕ}

/-- Backup set and backup controller assumptions (Section II-B, Assumption 1,
). -/
structure IsBackupData
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (h h_b : EuclideanSpace ℝ (Fin n) → ℝ)
    (k_b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop where
  /-- Safe set function $h$ is $C^1$ with regular zero level. -/
  reg_h : IsRegularZeroLevel h
  /-- Backup set function $h_{\rm b}$ is $C^1$ with regular zero level. -/
  reg_hb : IsRegularZeroLevel h_b
  /-- The backup set $\mathcal{S}_{\rm b}$ is contained in $\mathcal{S}$. -/
  subset_safe : superlevelSet h_b ⊆ superlevelSet h
  /-- Drift vector field $f$ is locally Lipschitz. -/
  lip_f : LocallyLipschitz f
  /-- Input matrix field $g$ is locally Lipschitz. -/
  lip_g : LocallyLipschitz g
  /-- Backup controller $k_{\rm b}$ is locally Lipschitz. -/
  lip_kb : LocallyLipschitz k_b
  /-- Backup controller satisfies input constraints on $\mathcal{S}$. -/
  kb_mem_U : ∀ x ∈ superlevelSet h, k_b x ∈ U
  /-- Backup flow $\phi_{\rm b}(\cdot, x_0)$ solves $\dot{x} = f(x) + g(x) k_{\rm b}(x)$ on
  $[0, \infty)$ for every initial state $x_0$. -/
  flow_sol : ∀ x₀, ODE.IsGlobalForwardODESol (closedLoopField f g k_b) univ x₀ (fun t ↦ φ_b t x₀)
  /-- Backup controller $k_{\rm b}$ renders $\mathcal{S}_{\rm b}$ forward invariant. -/
  backup_inv : ∀ x ∈ superlevelSet h_b, ∀ θ ≥ (0 : ℝ), φ_b θ x ∈ superlevelSet h_b

/-- Enlarged backup invariant set $\mathcal{S}_{\rm I}$ over horizon $T \ge 0$
(Section II-B, eq. `(eq:invariantset)`). -/
def backupEnlargedSet
    (h h_b : EuclideanSpace ℝ (Fin n) → ℝ)
    (φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (T : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | (∀ θ ∈ Icc (0 : ℝ) T, φ_b θ x ∈ superlevelSet h) ∧ φ_b T x ∈ superlevelSet h_b}

theorem backupEnlargedSet_def
    (h h_b : EuclideanSpace ℝ (Fin n) → ℝ)
    (φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (T : ℝ) :
    backupEnlargedSet h h_b φ_b T =
      {x | (∀ θ ∈ Icc (0 : ℝ) T, φ_b θ x ∈ superlevelSet h) ∧
        φ_b T x ∈ superlevelSet h_b} := rfl

@[simp]
theorem mem_backupEnlargedSet_iff
    {h h_b : EuclideanSpace ℝ (Fin n) → ℝ}
    {φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {T : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ backupEnlargedSet h h_b φ_b T ↔
      (∀ θ ∈ Icc (0 : ℝ) T, φ_b θ x ∈ superlevelSet h) ∧ φ_b T x ∈ superlevelSet h_b :=
  Iff.rfl

/-- Lie derivative $\dot{h}(\phi_{\rm b}(\theta, x), u) =
\frac{\partial h(\phi_{\rm b}(\theta, x))}{\partial x} (f(x) + g(x) u)$
(Section II-B, eq. `(eq:hdot)`). -/
noncomputable def composedHDot
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (θ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  fderiv ℝ (fun y ↦ h (φ_b θ y)) x (controlAffineRhs f g x u)

theorem composedHDot_def
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (θ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    composedHDot h f g φ_b θ x u = fderiv ℝ (fun y ↦ h (φ_b θ y)) x (controlAffineRhs f g x u) :=
  rfl

@[simp]
theorem composedHDot_apply
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (θ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    composedHDot h f g φ_b θ x u = fderiv ℝ (fun y ↦ h (φ_b θ y)) x (controlAffineRhs f g x u) :=
  rfl

end BackupSet

/-! ### 3. Reduced Order Models, Ideal Tracking, and ISSf Backup Sets -/

section ReducedOrderModel

variable {N M n m : ℕ}

/-- Full-order system (FOS) safe set $\mathcal{C} = \{X \in \mathbb{R}^N : h(P(X)) \ge 0\}$
(Section III, eq. `(eq:fullsafeset)`). -/
def fosSafeSet (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin N)) :=
  {X | 0 ≤ h (P X)}

theorem fosSafeSet_def (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n)) :
    fosSafeSet h P = {X | 0 ≤ h (P X)} := rfl

@[simp]
theorem mem_fosSafeSet_iff {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {P : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n)}
    {X : EuclideanSpace ℝ (Fin N)} :
    X ∈ fosSafeSet h P ↔ 0 ≤ h (P X) := Iff.rfl

/-- Closed-loop full-order vector field $F(X) + G(X) K(X, k(P(X)))$
(Section III, eq. `(eq:fullclosedloop)`). -/
def fosClosedLoopField
    (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (G : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin M) ℝ)
    (K : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin M))
    (k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (P : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n))
    (X : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  controlAffineRhs F G X (K X (k (P X)))

theorem fosClosedLoopField_def
    (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (G : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin M) ℝ)
    (K : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin M))
    (k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (P : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n))
    (X : EuclideanSpace ℝ (Fin N)) :
    fosClosedLoopField F G K k P X = controlAffineRhs F G X (K X (k (P X))) := rfl

@[simp]
theorem fosClosedLoopField_apply
    (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (G : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin M) ℝ)
    (K : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin M))
    (k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (P : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n))
    (X : EuclideanSpace ℝ (Fin N)) :
    fosClosedLoopField F G K k P X = controlAffineRhs F G X (K X (k (P X))) := rfl

/-- Model discrepancy $d = \nabla P(X) (F(X) + G(X) K(X, u)) - f(P(X)) - g(P(X)) u$ between
the true reduced-order dynamics and the ROM (Section III, eq. `(eq:disturbedsystem)`). -/
noncomputable def romDiscrepancy
    (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (G : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin M) ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (P : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n))
    (K : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin M))
    (X : EuclideanSpace ℝ (Fin N)) (u : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  fderiv ℝ P X (controlAffineRhs F G X (K X u)) - controlAffineRhs f g (P X) u

theorem romDiscrepancy_def
    (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (G : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin M) ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (P : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n))
    (K : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin M))
    (X : EuclideanSpace ℝ (Fin N)) (u : EuclideanSpace ℝ (Fin m)) :
    romDiscrepancy F G f g P K X u =
      fderiv ℝ P X (controlAffineRhs F G X (K X u)) - controlAffineRhs f g (P X) u := rfl

@[simp]
theorem romDiscrepancy_apply
    (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (G : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin M) ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (P : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n))
    (K : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin M))
    (X : EuclideanSpace ℝ (Fin N)) (u : EuclideanSpace ℝ (Fin m)) :
    romDiscrepancy F G f g P K X u =
      fderiv ℝ P X (controlAffineRhs F G X (K X u)) - controlAffineRhs f g (P X) u := rfl

/-- Lifted FOS invariant set $\mathcal{C}_{\rm I} = \{X \in \mathbb{R}^N : P(X) \in
\mathcal{S}_{\rm I}\}$ (Section III). -/
def fosBackupSet
    (h h_b : EuclideanSpace ℝ (Fin n) → ℝ)
    (φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (P : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n))
    (T : ℝ) : Set (EuclideanSpace ℝ (Fin N)) :=
  {X | (∀ θ ∈ Icc (0 : ℝ) T, 0 ≤ h (φ_b θ (P X))) ∧ 0 ≤ h_b (φ_b T (P X))}

theorem fosBackupSet_def
    (h h_b : EuclideanSpace ℝ (Fin n) → ℝ)
    (φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (P : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n))
    (T : ℝ) :
    fosBackupSet h h_b φ_b P T =
      {X | (∀ θ ∈ Icc (0 : ℝ) T, 0 ≤ h (φ_b θ (P X))) ∧ 0 ≤ h_b (φ_b T (P X))} := rfl

@[simp]
theorem mem_fosBackupSet_iff
    {h h_b : EuclideanSpace ℝ (Fin n) → ℝ}
    {φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {P : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n)}
    {T : ℝ} {X : EuclideanSpace ℝ (Fin N)} :
    X ∈ fosBackupSet h h_b φ_b P T ↔
      (∀ θ ∈ Icc (0 : ℝ) T, 0 ≤ h (φ_b θ (P X))) ∧ 0 ≤ h_b (φ_b T (P X)) := Iff.rfl

/-- Exponential tracking discrepancy decay $\|d(t)\| \le A \mathrm{e}^{-\lambda t}$
(Section III-A, Assumption 2, ). -/
def IdealTrackingBound (A lam : ℝ) (d : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  0 ≤ A ∧ 0 < lam ∧ ∀ t ≥ (0 : ℝ), ‖d t‖ ≤ A * Real.exp (-lam * t)

theorem idealTrackingBound_def (A lam : ℝ) (d : ℝ → EuclideanSpace ℝ (Fin n)) :
    IdealTrackingBound A lam d =
      (0 ≤ A ∧ 0 < lam ∧ ∀ t ≥ (0 : ℝ), ‖d t‖ ≤ A * Real.exp (-lam * t)) := rfl

@[simp]
theorem idealTrackingBound_iff {A lam : ℝ} {d : ℝ → EuclideanSpace ℝ (Fin n)} :
    IdealTrackingBound A lam d ↔
      0 ≤ A ∧ 0 < lam ∧ ∀ t ≥ (0 : ℝ), ‖d t‖ ≤ A * Real.exp (-lam * t) := Iff.rfl

/-- Time-varying barrier $H(\theta, X, t) = h(\phi_{\rm b}(\theta, P(X))) -
\frac{D A \mathrm{e}^{-\lambda t}}{\lambda - \gamma}$ under ideal exponential tracking
(Section III-A, eq. `(eq:timevarying_extension)`). -/
noncomputable def idealTrackingBarrier
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (P : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n))
    (D A lam gamma θ : ℝ) (X : EuclideanSpace ℝ (Fin N)) (t : ℝ) : ℝ :=
  h (φ_b θ (P X)) - D * A * Real.exp (-lam * t) / (lam - gamma)

theorem idealTrackingBarrier_def
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (P : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n))
    (D A lam gamma θ : ℝ) (X : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    idealTrackingBarrier h φ_b P D A lam gamma θ X t =
      h (φ_b θ (P X)) - D * A * Real.exp (-lam * t) / (lam - gamma) := rfl

@[simp]
theorem idealTrackingBarrier_apply
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (P : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n))
    (D A lam gamma θ : ℝ) (X : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    idealTrackingBarrier h φ_b P D A lam gamma θ X t =
      h (φ_b θ (P X)) - D * A * Real.exp (-lam * t) / (lam - gamma) := rfl

/-- Time-varying invariant set $\mathcal{C}_{\rm d}(t)$ under ideal exponential tracking
(Section III-A, eq. `(eq:invariantset_timevarying)`). -/
def idealTrackingSafeSet
    (h h_b : EuclideanSpace ℝ (Fin n) → ℝ)
    (φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (P : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n))
    (T D D_b A lam gamma gamma_b t : ℝ) : Set (EuclideanSpace ℝ (Fin N)) :=
  {X | (∀ θ ∈ Icc (0 : ℝ) T, 0 ≤ idealTrackingBarrier h φ_b P D A lam gamma θ X t) ∧
    0 ≤ idealTrackingBarrier h_b φ_b P D_b A lam gamma_b T X t}

theorem idealTrackingSafeSet_def
    (h h_b : EuclideanSpace ℝ (Fin n) → ℝ)
    (φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (P : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n))
    (T D D_b A lam gamma gamma_b t : ℝ) :
    idealTrackingSafeSet h h_b φ_b P T D D_b A lam gamma gamma_b t =
      {X | (∀ θ ∈ Icc (0 : ℝ) T, 0 ≤ idealTrackingBarrier h φ_b P D A lam gamma θ X t) ∧
        0 ≤ idealTrackingBarrier h_b φ_b P D_b A lam gamma_b T X t} := rfl

@[simp]
theorem mem_idealTrackingSafeSet_iff
    {h h_b : EuclideanSpace ℝ (Fin n) → ℝ}
    {φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {P : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n)}
    {T D D_b A lam gamma gamma_b t : ℝ} {X : EuclideanSpace ℝ (Fin N)} :
    X ∈ idealTrackingSafeSet h h_b φ_b P T D D_b A lam gamma gamma_b t ↔
      (∀ θ ∈ Icc (0 : ℝ) T, 0 ≤ idealTrackingBarrier h φ_b P D A lam gamma θ X t) ∧
      0 ≤ idealTrackingBarrier h_b φ_b P D_b A lam gamma_b T X t := Iff.rfl

/-- Input-to-state tracking bound $\|d(t)\|^2 \le A \mathrm{e}^{-\lambda t} + B$
(Section III-B, Assumption 3, ). -/
def ISSTrackingBound (A B lam : ℝ) (d : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  0 ≤ A ∧ 0 ≤ B ∧ 0 < lam ∧ ∀ t ≥ (0 : ℝ), ‖d t‖ ^ 2 ≤ A * Real.exp (-lam * t) + B

theorem issTrackingBound_def (A B lam : ℝ) (d : ℝ → EuclideanSpace ℝ (Fin n)) :
    ISSTrackingBound A B lam d =
      (0 ≤ A ∧ 0 ≤ B ∧ 0 < lam ∧ ∀ t ≥ (0 : ℝ), ‖d t‖ ^ 2 ≤ A * Real.exp (-lam * t) + B) := rfl

@[simp]
theorem issTrackingBound_iff {A B lam : ℝ} {d : ℝ → EuclideanSpace ℝ (Fin n)} :
    ISSTrackingBound A B lam d ↔
      0 ≤ A ∧ 0 ≤ B ∧ 0 < lam ∧ ∀ t ≥ (0 : ℝ), ‖d t‖ ^ 2 ≤ A * Real.exp (-lam * t) + B := Iff.rfl

/-- Relaxed backup neighborhood $\mathcal{S}_{\rm d}$ in ROM state space
(Section III-B, eq. `(eq:invariantset_neighborhood)`). -/
def robustBackupNeighborhood
    (h h_b : EuclideanSpace ℝ (Fin n) → ℝ)
    (φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (T B sigma sigma_b gamma gamma_b : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | (∀ θ ∈ Icc (0 : ℝ) T, -(B / (4 * sigma * gamma)) ≤ h (φ_b θ x)) ∧
    -(B / (4 * sigma_b * gamma_b)) ≤ h_b (φ_b T x)}

theorem robustBackupNeighborhood_def
    (h h_b : EuclideanSpace ℝ (Fin n) → ℝ)
    (φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (T B sigma sigma_b gamma gamma_b : ℝ) :
    robustBackupNeighborhood h h_b φ_b T B sigma sigma_b gamma gamma_b =
      {x | (∀ θ ∈ Icc (0 : ℝ) T, -(B / (4 * sigma * gamma)) ≤ h (φ_b θ x)) ∧
        -(B / (4 * sigma_b * gamma_b)) ≤ h_b (φ_b T x)} := rfl

@[simp]
theorem mem_robustBackupNeighborhood_iff
    {h h_b : EuclideanSpace ℝ (Fin n) → ℝ}
    {φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {T B sigma sigma_b gamma gamma_b : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ robustBackupNeighborhood h h_b φ_b T B sigma sigma_b gamma gamma_b ↔
      (∀ θ ∈ Icc (0 : ℝ) T, -(B / (4 * sigma * gamma)) ≤ h (φ_b θ x)) ∧
      -(B / (4 * sigma_b * gamma_b)) ≤ h_b (φ_b T x) := Iff.rfl

/-- ISSf time-varying barrier $H(\theta, X, t) = h(\phi_{\rm b}(\theta, P(X))) -
\frac{A \mathrm{e}^{-\lambda t}}{4 \sigma (\lambda - \gamma)} + \frac{B}{4 \sigma \gamma}$
(Section III-B, eq. `(eq:timevarying_extension_robust)`). -/
noncomputable def issfTrackingBarrier
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (P : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n))
    (A B lam sigma gamma θ : ℝ) (X : EuclideanSpace ℝ (Fin N)) (t : ℝ) : ℝ :=
  h (φ_b θ (P X)) - A * Real.exp (-lam * t) / (4 * sigma * (lam - gamma)) +
    B / (4 * sigma * gamma)

theorem issfTrackingBarrier_def
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (P : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n))
    (A B lam sigma gamma θ : ℝ) (X : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    issfTrackingBarrier h φ_b P A B lam sigma gamma θ X t =
      h (φ_b θ (P X)) - A * Real.exp (-lam * t) / (4 * sigma * (lam - gamma)) +
        B / (4 * sigma * gamma) := rfl

@[simp]
theorem issfTrackingBarrier_apply
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (P : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n))
    (A B lam sigma gamma θ : ℝ) (X : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    issfTrackingBarrier h φ_b P A B lam sigma gamma θ X t =
      h (φ_b θ (P X)) - A * Real.exp (-lam * t) / (4 * sigma * (lam - gamma)) +
        B / (4 * sigma * gamma) := rfl

/-- ISSf time-varying invariant set $\mathcal{C}_{\rm d}(t)$
(Section III-B, eqs. `(eq:invariantset_timevarying)` and `(eq:timevarying_extension_robust)`). -/
def issfTrackingSafeSet
    (h h_b : EuclideanSpace ℝ (Fin n) → ℝ)
    (φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (P : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n))
    (T A B lam sigma sigma_b gamma gamma_b t : ℝ) : Set (EuclideanSpace ℝ (Fin N)) :=
  {X | (∀ θ ∈ Icc (0 : ℝ) T, 0 ≤ issfTrackingBarrier h φ_b P A B lam sigma gamma θ X t) ∧
    0 ≤ issfTrackingBarrier h_b φ_b P A B lam sigma_b gamma_b T X t}

theorem issfTrackingSafeSet_def
    (h h_b : EuclideanSpace ℝ (Fin n) → ℝ)
    (φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (P : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n))
    (T A B lam sigma sigma_b gamma gamma_b t : ℝ) :
    issfTrackingSafeSet h h_b φ_b P T A B lam sigma sigma_b gamma gamma_b t =
      {X | (∀ θ ∈ Icc (0 : ℝ) T, 0 ≤ issfTrackingBarrier h φ_b P A B lam sigma gamma θ X t) ∧
        0 ≤ issfTrackingBarrier h_b φ_b P A B lam sigma_b gamma_b T X t} := rfl

@[simp]
theorem mem_issfTrackingSafeSet_iff
    {h h_b : EuclideanSpace ℝ (Fin n) → ℝ}
    {φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {P : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n)}
    {T A B lam sigma sigma_b gamma gamma_b t : ℝ} {X : EuclideanSpace ℝ (Fin N)} :
    X ∈ issfTrackingSafeSet h h_b φ_b P T A B lam sigma sigma_b gamma gamma_b t ↔
      (∀ θ ∈ Icc (0 : ℝ) T, 0 ≤ issfTrackingBarrier h φ_b P A B lam sigma gamma θ X t) ∧
      0 ≤ issfTrackingBarrier h_b φ_b P A B lam sigma_b gamma_b T X t := Iff.rfl

end ReducedOrderModel

end Papers.arxiv_2303_03247
