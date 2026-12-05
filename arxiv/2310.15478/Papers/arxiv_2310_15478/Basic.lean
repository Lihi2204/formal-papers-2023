module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oswin So, Zachary Serlin, Makai Mann, Jake
   Gonzales, Kwesi Rutledge, Nicholas Roy, Chuchu Fan, "How to Train Your Neural Control Barrier
   Function: Learning Safety Filters for Complex Input-Constrained Systems", arXiv:2310.15478,
   https://arxiv.org/abs/2310.15478. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ZeroingControlBarrier
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Control-Affine Safety Filter Synthesis, CBF-QP Selection, and HOCBF Counterexample

Foundational definitions and preliminary results from Section II of So et al.
(`arXiv:2310.15478v1`):

1. **Control-affine closed-loop dynamics and forward flows**:
   `closedLoopField` for $\dot{x} = f(x) + g(x)\pi(x)$, `IsClosedLoopFlow` bundling global forward
   solutions on $X$ with the initial-value and forward semigroup properties, and uniqueness-based
   semigroup construction for $C^1$ vector fields on open domains.
2. **Safe controller synthesis and CBF-QP safety filter**:
   `IsSafePolicy` (Problem 1), ZCBF safety certification (`isSafePolicy_of_zcb`), and the
   minimum-norm CBF-QP safety filter `cbfQpFilter` with admissibility, optimality, uniqueness, and
   minimal invasiveness (`cbfQpFilter_eq_nominal_of_mem`).
3. **Challenges of HOCBFs under actuator limits and shifted eCLF degeneracy**:
   - On the double integrator $\dot{p} = v$, $\dot{v} = u$ with box input constraint $u \in [-1, 1]$
     and safety constraint $p \ge 0$, the HOCBF candidate $B_\alpha(p, v) = -v - \alpha p$
     satisfies the CBF descent condition if and only if $\alpha = 0$
     (`doubleIntegrator_hocbf_valid_iff`), while its zero sublevel set intersects the unsafe
     region $\{p < 0\}$ (`doubleIntegrator_hocbf_intersects_unsafe`).
   - Positive constant shifts $\hat{B} + d$ of a positive-lower-bounded exponential CLF preserve
     the CLF decay inequality while yielding an empty safe sublevel set
     (`shifted_eclf_empty_safeSet`).

## Main declarations

* `Papers.arxiv_2310_15478.closedLoopField`, `Papers.arxiv_2310_15478.IsClosedLoopFlow`,
  `Papers.arxiv_2310_15478.isClosedLoopFlow_of_contDiffOn_open`.
* `Papers.arxiv_2310_15478.IsSafePolicy`, `Papers.arxiv_2310_15478.isSafePolicy_of_zcb`,
  `Papers.arxiv_2310_15478.cbfQpFilter`, `Papers.arxiv_2310_15478.cbfQpFilter_mem`,
  `Papers.arxiv_2310_15478.cbfQpFilter_min`, `Papers.arxiv_2310_15478.cbfQpFilter_unique`,
  `Papers.arxiv_2310_15478.cbfQpFilter_eq_nominal_of_mem`.
* `Papers.arxiv_2310_15478.doubleIntegratorDrift`,
  `Papers.arxiv_2310_15478.doubleIntegratorInput`,
  `Papers.arxiv_2310_15478.doubleIntegratorHocbf`,
  `Papers.arxiv_2310_15478.doubleIntegrator_hocbf_valid_iff`,
  `Papers.arxiv_2310_15478.doubleIntegrator_hocbf_intersects_unsafe`.
* `Papers.arxiv_2310_15478.shifted_eclf_empty_safeSet`.

## Source correspondence

- `arXiv:2310.15478v1`:
  - Eq. `(1)`, Problem 1, Problem 2: `closedLoopField`, `IsClosedLoopFlow`, `IsSafePolicy`.
  - Eqs. `(4a)`–`(5)`: `isSafePolicy_of_zcb`, `cbfQpFilter`, `cbfQpFilter_eq_nominal_of_mem`.
  - Section II-B double-integrator HOCBF box (Fig. 2):
    `doubleIntegratorDrift`, `doubleIntegratorInput`, `doubleIntegratorHocbf`,
    `doubleIntegrator_hocbf_valid_iff`, `doubleIntegrator_hocbf_intersects_unsafe`.
  - Section II-C Eq. `(7)` (shifted exponential CLF): `shifted_eclf_empty_safeSet`.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2310_15478

/-! ## 1. Control-Affine Closed-Loop Dynamics and Forward Flows -/

section ClosedLoopFlow

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [AddCommMonoid U] [Module ℝ U] [TopologicalSpace U]

/-- Closed-loop vector field `f(x) + g(x) π(x)` for a control-affine system under policy `π`. -/
def closedLoopField (f : E → E) (g : E → U →L[ℝ] E) (π : E → U) (x : E) : E :=
  f x + g x (π x)

/-- Definitional equality for `closedLoopField`. -/
theorem closedLoopField_def (f : E → E) (g : E → U →L[ℝ] E) (π : E → U) (x : E) :
    closedLoopField f g π x = f x + g x (π x) := by
  rw [closedLoopField]

/-- Evaluation lemma for `closedLoopField`. -/
@[simp, grind =] theorem closedLoopField_apply (f : E → E) (g : E → U →L[ℝ] E)
    (π : E → U) (x : E) :
    closedLoopField f g π x = f x + g x (π x) := by
  rw [closedLoopField_def]

/-- A forward flow `φ : ℝ → E → E` on `X` for the closed-loop system `x' = f(x) + g(x) π(x)`:
from each `x₀ ∈ X`, `t ↦ φ t x₀` is a global forward ODE solution in `X` starting at `x₀` and
satisfying the forward semigroup property `φ (t + s) x₀ = φ s (φ t x₀)` for `0 ≤ s, t`. -/
def IsClosedLoopFlow (f : E → E) (g : E → U →L[ℝ] E) (X : Set E) (π : E → U)
    (φ : ℝ → E → E) : Prop :=
  (∀ x₀ ∈ X, ODE.IsGlobalForwardODESol (closedLoopField f g π) X x₀ (fun t ↦ φ t x₀)) ∧
    ∀ x₀ ∈ X, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → φ (t + s) x₀ = φ s (φ t x₀)

/-- Definitional equality for `IsClosedLoopFlow`. -/
theorem isClosedLoopFlow_def (f : E → E) (g : E → U →L[ℝ] E) (X : Set E) (π : E → U)
    (φ : ℝ → E → E) :
    IsClosedLoopFlow f g X π φ =
      ((∀ x₀ ∈ X, ODE.IsGlobalForwardODESol (closedLoopField f g π) X x₀ (fun t ↦ φ t x₀)) ∧
        ∀ x₀ ∈ X, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → φ (t + s) x₀ = φ s (φ t x₀)) := by
  rw [IsClosedLoopFlow]

/-- Unfolding characterization for `IsClosedLoopFlow`. -/
@[simp, grind =] theorem isClosedLoopFlow_iff {f : E → E} {g : E → U →L[ℝ] E} {X : Set E}
    {π : E → U} {φ : ℝ → E → E} :
    IsClosedLoopFlow f g X π φ ↔
      (∀ x₀ ∈ X, ODE.IsGlobalForwardODESol (closedLoopField f g π) X x₀ (fun t ↦ φ t x₀)) ∧
        ∀ x₀ ∈ X, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → φ (t + s) x₀ = φ s (φ t x₀) := by
  rw [isClosedLoopFlow_def]

namespace IsClosedLoopFlow

variable {f : E → E} {g : E → U →L[ℝ] E} {X : Set E} {π : E → U} {φ : ℝ → E → E}

/-- Each trajectory `t ↦ φ t x₀` is a global forward ODE solution on `X`. -/
theorem isGlobalForwardODESol (hφ : IsClosedLoopFlow f g X π φ) {x₀ : E} (hx₀ : x₀ ∈ X) :
    ODE.IsGlobalForwardODESol (closedLoopField f g π) X x₀ (fun t ↦ φ t x₀) :=
  (isClosedLoopFlow_iff.mp hφ).1 x₀ hx₀

/-- Initial condition `φ 0 x₀ = x₀` for `x₀ ∈ X`. -/
theorem apply_zero (hφ : IsClosedLoopFlow f g X π φ) {x₀ : E} (hx₀ : x₀ ∈ X) :
    φ 0 x₀ = x₀ :=
  (hφ.isGlobalForwardODESol hx₀).apply_zero

/-- Forward invariance of the domain `X` along `φ`. -/
theorem mem_domain (hφ : IsClosedLoopFlow f g X π φ) {x₀ : E} (hx₀ : x₀ ∈ X)
    {t : ℝ} (ht : 0 ≤ t) : φ t x₀ ∈ X :=
  (hφ.isGlobalForwardODESol hx₀).mem_domain ht

/-- Right-derivative equation along `φ` on `[0, ∞)`. -/
theorem hasDerivWithinAt (hφ : IsClosedLoopFlow f g X π φ) {x₀ : E} (hx₀ : x₀ ∈ X)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun r ↦ φ r x₀) (closedLoopField f g π (φ t x₀)) (Ici 0) t :=
  (hφ.isGlobalForwardODESol hx₀).hasDerivWithinAt ht

/-- Continuity of `t ↦ φ t x₀` on `[0, ∞)`. -/
theorem continuousOn (hφ : IsClosedLoopFlow f g X π φ) {x₀ : E} (hx₀ : x₀ ∈ X) :
    ContinuousOn (fun t ↦ φ t x₀) (Ici 0) :=
  fun _ ht ↦ (hφ.hasDerivWithinAt hx₀ ht).continuousWithinAt

/-- Forward semigroup property `φ (t + s) x₀ = φ s (φ t x₀)` for `0 ≤ s, t`. -/
theorem semigroup (hφ : IsClosedLoopFlow f g X π φ) {x₀ : E} (hx₀ : x₀ ∈ X)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    φ (t + s) x₀ = φ s (φ t x₀) :=
  (isClosedLoopFlow_iff.mp hφ).2 x₀ hx₀ s t hs ht

end IsClosedLoopFlow

/-- When the closed-loop vector field `f + g ∘ π` is `C¹` on an open set `Ω` containing `X`, any
family of global forward ODE solutions on `X` automatically satisfies the forward semigroup
property and hence forms an `IsClosedLoopFlow`. -/
theorem isClosedLoopFlow_of_contDiffOn_open {f : E → E} {g : E → U →L[ℝ] E} {Ω X : Set E}
    (hΩ : IsOpen Ω) (hXΩ : X ⊆ Ω)
    {π : E → U} (hv : ContDiffOn ℝ 1 (closedLoopField f g π) Ω) {φ : ℝ → E → E}
    (hsol : ∀ x₀ ∈ X, ODE.IsGlobalForwardODESol (closedLoopField f g π) X x₀ (fun t ↦ φ t x₀)) :
    IsClosedLoopFlow f g X π φ := by
  rw [isClosedLoopFlow_iff]
  refine ⟨hsol, fun x₀ hx₀ s t hs ht ↦ ?_⟩
  have h1 := hsol x₀ hx₀
  have hxt : φ t x₀ ∈ X := h1.mem_domain ht
  have h2 := hsol (φ t x₀) hxt
  have hshift : ∀ r ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun u ↦ φ (t + u) x₀) (closedLoopField f g π (φ (t + r) x₀)) (Ici 0) r := by
    intro r hr
    have hmaps : MapsTo (fun u : ℝ ↦ t + u) (Ici 0) (Ici 0) :=
      fun u hu ↦ add_nonneg ht hu
    have hd := (h1.hasDerivWithinAt (add_nonneg ht hr)).scomp r
      ((hasDerivWithinAt_id r (Ici 0)).const_add t) hmaps
    simpa [Function.comp_def] using hd
  have heq : EqOn (fun r ↦ φ (t + r) x₀) (fun r ↦ φ r (φ t x₀)) (Ici 0) :=
    ODE.eqOn_Ici_of_contDiffOn_open hΩ hv
      (fun r hr ↦ ⟨hXΩ (h1.mem_domain (add_nonneg ht hr)), hshift r hr⟩)
      (fun r hr ↦ ⟨hXΩ (h2.mem_domain hr), h2.hasDerivWithinAt hr⟩)
      (by rw [add_zero, h2.apply_zero])
  exact heq hs

end ClosedLoopFlow

/-! ## 2. Safe Controller Synthesis and CBF-QP Safety Filter -/

section SafetyFilter

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Safe Controller Synthesis (Problem 1)**: policy `π : E → U` takes values in `Uset` on `X`
and renders `X \ A` forward-invariant under `x' = f(x) + g(x) π(x)` on `X`. -/
def IsSafePolicy [NormedAddCommGroup U] [NormedSpace ℝ U]
    (f : E → E) (g : E → U →L[ℝ] E) (X A : Set E) (Uset : Set U) (π : E → U) : Prop :=
  (∀ x ∈ X, π x ∈ Uset) ∧ ODE.IsForwardInvariantOn (closedLoopField f g π) X (X \ A)

/-- Definitional equality for `IsSafePolicy`. -/
theorem isSafePolicy_def [NormedAddCommGroup U] [NormedSpace ℝ U]
    (f : E → E) (g : E → U →L[ℝ] E) (X A : Set E) (Uset : Set U) (π : E → U) :
    IsSafePolicy f g X A Uset π =
      ((∀ x ∈ X, π x ∈ Uset) ∧ ODE.IsForwardInvariantOn (closedLoopField f g π) X (X \ A)) := by
  rw [IsSafePolicy]

/-- Unfolding characterization for `IsSafePolicy`. -/
@[simp, grind =] theorem isSafePolicy_iff [NormedAddCommGroup U] [NormedSpace ℝ U]
    {f : E → E} {g : E → U →L[ℝ] E} {X A : Set E} {Uset : Set U} {π : E → U} :
    IsSafePolicy f g X A Uset π ↔
      (∀ x ∈ X, π x ∈ Uset) ∧ ODE.IsForwardInvariantOn (closedLoopField f g π) X (X \ A) := by
  rw [isSafePolicy_def]

/-- Any policy selecting admissible CBF inputs everywhere on `X` for a zeroing CBF `B` whose zero
sublevel set contains `X \ A` solves the Safe Controller Synthesis problem (`IsSafePolicy`). -/
theorem isSafePolicy_of_zcb [NormedAddCommGroup U] [NormedSpace ℝ U]
    {f : E → E} {g : E → U →L[ℝ] E} {X A : Set E} {B : E → ℝ} {α : ℝ → ℝ} {Uset : Set U}
    (hzcb : ODE.IsZeroingControlBarrier f g X A B α Uset)
    (hsub : X \ A ⊆ ODE.zeroingSafeSet X B)
    {π : E → U} (hπ : ∀ x ∈ X, π x ∈ ODE.zeroingCbfInputSet f g B α Uset x) :
    IsSafePolicy f g X A Uset π := by
  rw [isSafePolicy_iff]
  refine ⟨fun x hx ↦ (hπ x hx).1, fun x₀ hx₀ x hx _ ht ↦ ?_⟩
  exact ODE.safe_trajectory_of_zcb hzcb hπ (hsub hx₀) hx ht

/-- **Minimum-norm CBF-QP safety filter** (Eq. `(5)`): given a nominal policy `π_nom : E → U`
in a Hilbert control space `U` with closed convex `Uset` and nonempty `zeroingCbfInputSet` at `x`,
selects the unique `u* ∈ zeroingCbfInputSet` minimizing `‖u - π_nom x‖`. -/
noncomputable def cbfQpFilter [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    (f : E → E) (g : E → U →L[ℝ] E) (B : E → ℝ) (α : ℝ → ℝ) (Uset : Set U)
    (hU_closed : IsClosed Uset) (hU_conv : Convex ℝ Uset)
    (π_nom : E → U) (hne : ∀ x, (ODE.zeroingCbfInputSet f g B α Uset x).Nonempty)
    (x : E) : U :=
  (ODE.existsUnique_zeroingCbfQp hU_closed hU_conv x (hne x) (π_nom x)).choose

/-- The CBF-QP safety filter control belongs to `zeroingCbfInputSet` at every `x`. -/
theorem cbfQpFilter_mem [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    {f : E → E} {g : E → U →L[ℝ] E} {B : E → ℝ} {α : ℝ → ℝ} {Uset : Set U}
    (hU_closed : IsClosed Uset) (hU_conv : Convex ℝ Uset)
    (π_nom : E → U) (hne : ∀ x, (ODE.zeroingCbfInputSet f g B α Uset x).Nonempty)
    (x : E) :
    cbfQpFilter f g B α Uset hU_closed hU_conv π_nom hne x ∈
      ODE.zeroingCbfInputSet f g B α Uset x :=
  (ODE.existsUnique_zeroingCbfQp hU_closed hU_conv x (hne x) (π_nom x)).choose_spec.1.1

/-- Optimality of `cbfQpFilter`: it minimizes distance to `π_nom x` over `zeroingCbfInputSet`. -/
theorem cbfQpFilter_min [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    {f : E → E} {g : E → U →L[ℝ] E} {B : E → ℝ} {α : ℝ → ℝ} {Uset : Set U}
    (hU_closed : IsClosed Uset) (hU_conv : Convex ℝ Uset)
    (π_nom : E → U) (hne : ∀ x, (ODE.zeroingCbfInputSet f g B α Uset x).Nonempty)
    (x : E) {u : U} (hu : u ∈ ODE.zeroingCbfInputSet f g B α Uset x) :
    ‖cbfQpFilter f g B α Uset hU_closed hU_conv π_nom hne x - π_nom x‖ ≤ ‖u - π_nom x‖ :=
  (ODE.existsUnique_zeroingCbfQp hU_closed hU_conv x (hne x) (π_nom x)).choose_spec.1.2 u hu

/-- Uniqueness of the CBF-QP minimizer. -/
theorem cbfQpFilter_unique [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    {f : E → E} {g : E → U →L[ℝ] E} {B : E → ℝ} {α : ℝ → ℝ} {Uset : Set U}
    (hU_closed : IsClosed Uset) (hU_conv : Convex ℝ Uset)
    (π_nom : E → U) (hne : ∀ x, (ODE.zeroingCbfInputSet f g B α Uset x).Nonempty)
    (x : E) {u : U} (hu : u ∈ ODE.zeroingCbfInputSet f g B α Uset x)
    (hmin : ∀ w ∈ ODE.zeroingCbfInputSet f g B α Uset x,
      ‖u - π_nom x‖ ≤ ‖w - π_nom x‖) :
    u = cbfQpFilter f g B α Uset hU_closed hU_conv π_nom hne x :=
  (ODE.existsUnique_zeroingCbfQp hU_closed hU_conv x (hne x) (π_nom x)).choose_spec.2 u ⟨hu, hmin⟩

/-- Minimal invasiveness: whenever `π_nom x` already satisfies the CBF constraint, `cbfQpFilter`
returns `π_nom x` unchanged. -/
theorem cbfQpFilter_eq_nominal_of_mem [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [CompleteSpace U]
    {f : E → E} {g : E → U →L[ℝ] E} {B : E → ℝ} {α : ℝ → ℝ} {Uset : Set U}
    (hU_closed : IsClosed Uset) (hU_conv : Convex ℝ Uset)
    (π_nom : E → U) (hne : ∀ x, (ODE.zeroingCbfInputSet f g B α Uset x).Nonempty)
    {x : E} (hnom : π_nom x ∈ ODE.zeroingCbfInputSet f g B α Uset x) :
    cbfQpFilter f g B α Uset hU_closed hU_conv π_nom hne x = π_nom x :=
  ODE.zeroingCbfQp_eq_nominal_of_mem hnom
    (fun _ hu ↦ cbfQpFilter_min hU_closed hU_conv π_nom hne x hu)

end SafetyFilter

/-! ## 3. Double Integrator HOCBF Limitation and Shifted eCLF Degeneracy -/

section Counterexamples

/-- Drift vector field `(p, v) ↦ (v, 0)` of the double integrator `p' = v, v' = u`. -/
noncomputable def doubleIntegratorDrift (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single (0 : Fin 2) (x.ofLp 1)

/-- Control input map `(p, v) ↦ (u ↦ (0, u))` of the double integrator `p' = v, v' = u`. -/
noncomputable def doubleIntegratorInput (_x : EuclideanSpace ℝ (Fin 2)) :
    ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))

/-- Higher-order CBF candidate `B_α(p, v) = -v - α p` for the double integrator with safety
constraint `p ≥ 0`. -/
noncomputable def doubleIntegratorHocbf (α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -x.ofLp 1 - α * x.ofLp 0

private lemma fderiv_doubleIntegratorHocbf (α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (doubleIntegratorHocbf α) x =
      -(EuclideanSpace.proj (1 : Fin 2)) - α • (EuclideanSpace.proj (0 : Fin 2)) := by
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ -(p1 z)) (-p1) x :=
    p1.hasFDerivAt.neg
  have h0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ α * (p0 z)) (α • p0) x :=
    p0.hasFDerivAt.const_mul α
  have hsub : HasFDerivAt (doubleIntegratorHocbf α) (-p1 - α • p0) x := by
    convert h1.sub h0 using 1
    ext z
    simp [doubleIntegratorHocbf, p1, p0, sub_eq_add_neg]
  exact hsub.fderiv

private lemma lie_doubleIntegratorHocbf (α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (u : ℝ) :
    fderiv ℝ (doubleIntegratorHocbf α) x
      (doubleIntegratorDrift x + doubleIntegratorInput x u) = -u - α * x.ofLp 1 := by
  rw [fderiv_doubleIntegratorHocbf]
  simp [doubleIntegratorDrift, doubleIntegratorInput]

/-- **Double integrator HOCBF characterization (Section II-B)**: under box control constraints
`u ∈ [-1, 1]`, the HOCBF candidate `B_α(p, v) = -v - α p` satisfies the CBF descent condition
`B_α(x) ≤ 0 → ∃ u ∈ [-1, 1], L_f B_α(x) + L_g B_α(x) u ≤ -γ(B_α(x))` for an extended class-`𝒦`
function `γ` if and only if `α = 0`. -/
theorem doubleIntegrator_hocbf_valid_iff {α : ℝ} {γ : ℝ → ℝ} (hγ : ODE.IsExtendedClassK γ) :
    (∀ x : EuclideanSpace ℝ (Fin 2), doubleIntegratorHocbf α x ≤ 0 →
      (ODE.zeroingCbfInputSet doubleIntegratorDrift doubleIntegratorInput
        (doubleIntegratorHocbf α) γ (Icc (-1) 1) x).Nonempty) ↔ α = 0 := by
  constructor
  · intro hvalid
    by_contra hα
    have hα2_pos : 0 < α ^ 2 := sq_pos_of_ne_zero hα
    let p0 : ℝ := 2 / α ^ 2
    let x0 : EuclideanSpace ℝ (Fin 2) :=
      EuclideanSpace.single (0 : Fin 2) p0 + EuclideanSpace.single (1 : Fin 2) (-α * p0)
    have hx0_0 : x0.ofLp 0 = p0 := by simp [x0]
    have hx0_1 : x0.ofLp 1 = -α * p0 := by simp [x0]
    have hB0 : doubleIntegratorHocbf α x0 = 0 := by
      simp [doubleIntegratorHocbf, hx0_0, hx0_1]
    obtain ⟨u, huU, hdesc⟩ := hvalid x0 hB0.le
    rw [lie_doubleIntegratorHocbf, hB0, hγ.map_zero, neg_zero, hx0_1] at hdesc
    have hu_le : u ≤ 1 := huU.2
    have hprod : α * (α * p0) = 2 := by
      have : α * (α * p0) = α ^ 2 * (2 / α ^ 2) := by dsimp only [p0]; ring
      rw [this, mul_div_cancel₀ _ (ne_of_gt hα2_pos)]
    linarith
  · rintro rfl x hx
    refine ⟨(0 : ℝ), ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [lie_doubleIntegratorHocbf]
    have hv_nonneg : 0 ≤ x.ofLp 1 := by
      have : -x.ofLp 1 - 0 * x.ofLp 0 ≤ 0 := hx
      linarith
    have hB_nonpos : doubleIntegratorHocbf 0 x ≤ 0 := hx
    have hγ_nonneg : 0 ≤ -γ (doubleIntegratorHocbf 0 x) := hγ.zero_le_neg_of_nonpos hB_nonpos
    linarith

/-- For every `α : ℝ`, the zero sublevel set `{x | B_α(x) ≤ 0}` of the double integrator HOCBF
candidate intersects the unsafe region `{x | x 0 < 0}`. -/
theorem doubleIntegrator_hocbf_intersects_unsafe (α : ℝ) :
    ∃ x : EuclideanSpace ℝ (Fin 2), x.ofLp 0 < 0 ∧ doubleIntegratorHocbf α x ≤ 0 := by
  let x : EuclideanSpace ℝ (Fin 2) :=
    EuclideanSpace.single (0 : Fin 2) (-1) + EuclideanSpace.single (1 : Fin 2) (|α| + 1)
  have hx0 : x.ofLp 0 = -1 := by simp [x]
  have hx1 : x.ofLp 1 = |α| + 1 := by simp [x]
  refine ⟨x, by linarith, ?_⟩
  simp only [doubleIntegratorHocbf, hx0, hx1]
  have hle : α ≤ |α| := le_abs_self α
  linarith

/-- **Shifted exponential CLF degeneracy (Section II-C, Eq. (7))**: if `Bhat` satisfies the
exponential CLF descent inequality with rate `chat > c > 0` and has positive lower bound `m > 0`,
then for every small shift `0 < d ≤ ((chat - c) / c) * m`, `Bhat + d` still satisfies the descent
inequality with rate `c`, while its zero sublevel set `{x | Bhat x + d ≤ 0}` is empty. -/
theorem shifted_eclf_empty_safeSet {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {f : E → E} {g : E → U →L[ℝ] E} {X : Set E} {Uset : Set U}
    {Bhat : E → ℝ} {chat c m d : ℝ}
    (hc : 0 < c) (hchat : c < chat) (hm : 0 < m)
    (hB_lb : ∀ x ∈ X, m ≤ Bhat x)
    (heclf : ∀ x ∈ X, ∃ u ∈ Uset, fderiv ℝ Bhat x (f x + g x u) + chat * Bhat x ≤ 0)
    (hd_pos : 0 < d) (hd_le : d ≤ ((chat - c) / c) * m) :
    (∀ x ∈ X, ∃ u ∈ Uset,
      fderiv ℝ (fun z ↦ Bhat z + d) x (f x + g x u) + c * (Bhat x + d) ≤ 0) ∧
      ODE.zeroingSafeSet X (fun z ↦ Bhat z + d) = ∅ := by
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · obtain ⟨u, huU, hu_ineq⟩ := heclf x hx
    refine ⟨u, huU, ?_⟩
    have hfd : fderiv ℝ (fun z ↦ Bhat z + d) x = fderiv ℝ Bhat x := fderiv_add_const d
    rw [hfd]
    have hdiv : d ≤ ((chat - c) * m) / c := by
      convert hd_le using 1; ring
    have hcd : c * d ≤ (chat - c) * m := (le_div_iff₀' hc).mp hdiv
    have hmul : (chat - c) * m ≤ (chat - c) * Bhat x :=
      mul_le_mul_of_nonneg_left (hB_lb x hx) (sub_nonneg.mpr hchat.le)
    linarith
  · ext x
    simp only [ODE.mem_zeroingSafeSet_iff, mem_empty_iff_false, iff_false, not_and, not_le]
    intro hx
    linarith [hB_lb x hx]

end Counterexamples

end Papers.arxiv_2310_15478
