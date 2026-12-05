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

public import Papers.arxiv_2310_15478.Basic

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith

/-!
# Policy Value Functions as Control Barrier Functions and Policy Distillation

Formalization of Sections III-A and III-B of So et al. (`arXiv:2310.15478v1`):

1. **Avoid set and undiscounted maximum-over-time policy value function** (`eq:A_def`,
   `eq:max_over_time_cost`):
   - `avoidSetOfCost X h := {x ∈ X | 0 < h x}`;
   - `policyValue h φ x₀ := sSup (Set.range fun t : ℝ≥0 ↦ h (φ t x₀))`, guarded by
     `IsTrajCostBddAbove h X φ`;
   - lower bound `self_le_policyValue` ($h(x) \le V^{h,\pi}(x)$, Eq. `(9a)`), trajectory
     monotonicity `policyValue_antitone_along_flow`, dynamic programming identity
     `policyValue_dynamicProgramming` (Eq. `(10)`), and Lie-derivative nonpositivity
     `fderiv_policyValue_closedLoop_nonpos` (Eq. `(9b)`).
2. **Theorem 1 (`policyValue_isZeroingControlBarrier`)**:
   For any policy `π` taking values in `Uset` on `X` whose policy value function `V^{h,π}` is
   differentiable on `X`, `V^{h,π}` is a valid zeroing CBF (`ODE.IsZeroingControlBarrier`) for
   every extended class-$\mathcal{K}$ function $\alpha$.
3. **Theorem 2 (`pncbf_fwdinvariance`, policy distillation)**:
   The zero sublevel set `{x ∈ X | V^{h,π}(x) ≤ 0}` coincides with the set of initial states in
   `X` whose trajectories under `π` remain outside `avoidSetOfCost X h` for all `t ≥ 0`, contains
   every `π`-forward-invariant safe subset of `X`, and is rendered forward-invariant by the
   CBF-QP safety filter for any new nominal policy $\tilde{\pi}$.

## Main declarations

* `Papers.arxiv_2310_15478.avoidSetOfCost`, `Papers.arxiv_2310_15478.IsTrajCostBddAbove`,
  `Papers.arxiv_2310_15478.policyValue`.
* `Papers.arxiv_2310_15478.self_le_policyValue`,
  `Papers.arxiv_2310_15478.policyValue_antitone_along_flow`,
  `Papers.arxiv_2310_15478.policyValue_dynamicProgramming`,
  `Papers.arxiv_2310_15478.fderiv_policyValue_closedLoop_nonpos`.
* `Papers.arxiv_2310_15478.policyValue_isZeroingControlBarrier` (Theorem 1).
* `Papers.arxiv_2310_15478.mem_zeroingSafeSet_policyValue_iff`,
  `Papers.arxiv_2310_15478.isForwardInvariantOn_zeroingSafeSet_policyValue`,
  `Papers.arxiv_2310_15478.subset_zeroingSafeSet_policyValue_of_isForwardInvariantOn`,
  `Papers.arxiv_2310_15478.pncbf_fwdinvariance` (Theorem 2).

## Source correspondence

- `arxiv_main.tex`:
  - Eq. `(6)`: `avoidSetOfCost`.
  - Eq. `(7)`: `policyValue`.
  - Eqs. `(9a)`–`(9b)`: `self_le_policyValue`,
    `fderiv_policyValue_closedLoop_nonpos`.
  - Section III-A Theorem 1: `policyValue_isZeroingControlBarrier`.
  - Eq. `(10)`: `policyValue_dynamicProgramming`.
  - Section III-B Theorem 2:
    `mem_zeroingSafeSet_policyValue_iff`, `isForwardInvariantOn_zeroingSafeSet_policyValue`,
    `subset_zeroingSafeSet_policyValue_of_isForwardInvariantOn`, `pncbf_fwdinvariance`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology
open scoped NNReal

namespace Papers.arxiv_2310_15478

/-! ## 1. Avoid Set and Undiscounted Policy Value Function -/

section PolicyValue

variable {E U : Type*}

/-- Avoid set `𝒜 = {x ∈ X | 0 < h x}` defined as the strict zero superlevel set of `h`
(`eq:A_def`). -/
def avoidSetOfCost (X : Set E) (h : E → ℝ) : Set E :=
  {x ∈ X | 0 < h x}

/-- Definitional equality for `avoidSetOfCost`. -/
theorem avoidSetOfCost_def (X : Set E) (h : E → ℝ) :
    avoidSetOfCost X h = {x ∈ X | 0 < h x} := by
  rw [avoidSetOfCost]

/-- Membership characterization for `avoidSetOfCost`. -/
@[simp, grind =] theorem mem_avoidSetOfCost_iff {X : Set E} {h : E → ℝ} {x : E} :
    x ∈ avoidSetOfCost X h ↔ x ∈ X ∧ 0 < h x := by
  rw [avoidSetOfCost_def]; rfl

/-- `avoidSetOfCost X h` is a subset of `X`. -/
theorem avoidSetOfCost_subset (X : Set E) (h : E → ℝ) : avoidSetOfCost X h ⊆ X :=
  fun _ hx ↦ (mem_avoidSetOfCost_iff.mp hx).1

/-- Boundedness above of `t ↦ h (φ t x₀)` on `[0, ∞)` for every `x₀ ∈ X`, ensuring `sSup` in
`policyValue` is finite and non-totalized. -/
def IsTrajCostBddAbove (h : E → ℝ) (X : Set E) (φ : ℝ → E → E) : Prop :=
  ∀ x₀ ∈ X, BddAbove (Set.range fun t : ℝ≥0 ↦ h (φ t x₀))

/-- Definitional equality for `IsTrajCostBddAbove`. -/
theorem isTrajCostBddAbove_def (h : E → ℝ) (X : Set E) (φ : ℝ → E → E) :
    IsTrajCostBddAbove h X φ = ∀ x₀ ∈ X, BddAbove (Set.range fun t : ℝ≥0 ↦ h (φ t x₀)) := by
  rw [IsTrajCostBddAbove]

/-- Unfolding characterization for `IsTrajCostBddAbove`. -/
@[simp, grind =] theorem isTrajCostBddAbove_iff {h : E → ℝ} {X : Set E} {φ : ℝ → E → E} :
    IsTrajCostBddAbove h X φ ↔ ∀ x₀ ∈ X, BddAbove (Set.range fun t : ℝ≥0 ↦ h (φ t x₀)) := by
  rw [isTrajCostBddAbove_def]

/-- Undiscounted maximum-over-time policy value function `V^{h,π}(x₀) := sup_{t ≥ 0} h(φ(t, x₀))`
(`eq:max_over_time_cost`). -/
noncomputable def policyValue (h : E → ℝ) (φ : ℝ → E → E) (x₀ : E) : ℝ :=
  sSup (Set.range fun t : ℝ≥0 ↦ h (φ t x₀))

/-- Definitional equality for `policyValue`. -/
theorem policyValue_def (h : E → ℝ) (φ : ℝ → E → E) (x₀ : E) :
    policyValue h φ x₀ = sSup (Set.range fun t : ℝ≥0 ↦ h (φ t x₀)) := by
  rw [policyValue]

/-- Pointwise lower bound `h(φ t x₀) ≤ policyValue h φ x₀` for `0 ≤ t`. -/
theorem le_policyValue {h : E → ℝ} {X : Set E} {φ : ℝ → E → E}
    (hbdd : IsTrajCostBddAbove h X φ) {x₀ : E} (hx₀ : x₀ ∈ X) {t : ℝ} (ht : 0 ≤ t) :
    h (φ t x₀) ≤ policyValue h φ x₀ :=
  le_csSup (hbdd x₀ hx₀) ⟨(⟨t, ht⟩ : ℝ≥0), rfl⟩

/-- Upper bound characterization `policyValue h φ x₀ ≤ c ↔ ∀ t ≥ 0, h(φ t x₀) ≤ c`. -/
theorem policyValue_le_iff {h : E → ℝ} {X : Set E} {φ : ℝ → E → E}
    (hbdd : IsTrajCostBddAbove h X φ) {x₀ : E} (hx₀ : x₀ ∈ X) {c : ℝ} :
    policyValue h φ x₀ ≤ c ↔ ∀ t : ℝ, 0 ≤ t → h (φ t x₀) ≤ c := by
  rw [policyValue_def, csSup_le_iff (hbdd x₀ hx₀) (Set.range_nonempty _)]
  refine ⟨fun hle t ht ↦ hle (h (φ t x₀)) ⟨(⟨t, ht⟩ : ℝ≥0), rfl⟩, ?_⟩
  rintro hle _ ⟨t, rfl⟩
  exact hle t t.2

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommMonoid U] [Module ℝ U]
variable [TopologicalSpace U]

/-- **Lower bound by instantaneous cost (`eq:V:ineq_h`)**: `h(x₀) ≤ V^{h,π}(x₀)` for `x₀ ∈ X`. -/
theorem self_le_policyValue {f : E → E} {g : E → U →L[ℝ] E} {X : Set E} {π : E → U}
    {φ : ℝ → E → E} {h : E → ℝ}
    (hφ : IsClosedLoopFlow f g X π φ) (hbdd : IsTrajCostBddAbove h X φ)
    {x₀ : E} (hx₀ : x₀ ∈ X) :
    h x₀ ≤ policyValue h φ x₀ := by
  have h0 := le_policyValue hbdd hx₀ le_rfl
  rwa [hφ.apply_zero hx₀] at h0

/-- **Non-increasing along trajectories**: for `x₀ ∈ X` and `0 ≤ s ≤ t`,
`V^{h,π}(φ t x₀) ≤ V^{h,π}(φ s x₀)`. -/
theorem policyValue_antitone_along_flow {f : E → E} {g : E → U →L[ℝ] E} {X : Set E} {π : E → U}
    {φ : ℝ → E → E} {h : E → ℝ}
    (hφ : IsClosedLoopFlow f g X π φ) (hbdd : IsTrajCostBddAbove h X φ)
    {x₀ : E} (hx₀ : x₀ ∈ X) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    policyValue h φ (φ t x₀) ≤ policyValue h φ (φ s x₀) := by
  have ht : 0 ≤ t := hs.trans hst
  rw [policyValue_le_iff hbdd (hφ.mem_domain hx₀ ht)]
  intro r hr
  rw [← hφ.semigroup hx₀ hr ht,
    show t + r = s + ((t - s) + r) by ring,
    hφ.semigroup hx₀ (add_nonneg (sub_nonneg.mpr hst) hr) hs]
  exact le_policyValue hbdd (hφ.mem_domain hx₀ hs) (add_nonneg (sub_nonneg.mpr hst) hr)

/-- **Dynamic programming equation (`eq:avoid_dp`)**: for `x₀ ∈ X` and `0 ≤ t`,
`V^{h,π}(x₀) = max (sSup {h(φ s x₀) | 0 ≤ s ≤ t}) (V^{h,π}(φ t x₀))`. -/
theorem policyValue_dynamicProgramming {f : E → E} {g : E → U →L[ℝ] E} {X : Set E} {π : E → U}
    {φ : ℝ → E → E} {h : E → ℝ}
    (hφ : IsClosedLoopFlow f g X π φ) (hbdd : IsTrajCostBddAbove h X φ)
    {x₀ : E} (hx₀ : x₀ ∈ X) {t : ℝ} (ht : 0 ≤ t) :
    policyValue h φ x₀ =
      max (sSup {y : ℝ | ∃ s : ℝ, 0 ≤ s ∧ s ≤ t ∧ y = h (φ s x₀)})
        (policyValue h φ (φ t x₀)) := by
  set S : Set ℝ := {y : ℝ | ∃ s : ℝ, 0 ≤ s ∧ s ≤ t ∧ y = h (φ s x₀)}
  have hS_ne : S.Nonempty := ⟨h (φ 0 x₀), 0, le_rfl, ht, rfl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨policyValue h φ x₀, ?_⟩
    rintro _ ⟨s, hs, _, rfl⟩
    exact le_policyValue hbdd hx₀ hs
  refine le_antisymm ?_ ?_
  · rw [policyValue_le_iff hbdd hx₀]
    intro r hr
    rcases le_total r t with hrt | htr
    · exact le_sup_of_le_left (le_csSup hS_bdd ⟨r, hr, hrt, rfl⟩)
    · have hdecomp : r = t + (r - t) := by ring
      rw [hdecomp, hφ.semigroup hx₀ (sub_nonneg.mpr htr) ht]
      exact le_sup_of_le_right
        (le_policyValue hbdd (hφ.mem_domain hx₀ ht) (sub_nonneg.mpr htr))
  · refine max_le (csSup_le hS_ne ?_) ?_
    · rintro _ ⟨s, hs, _, rfl⟩
      exact le_policyValue hbdd hx₀ hs
    · have h0 := policyValue_antitone_along_flow hφ hbdd hx₀ le_rfl ht
      rwa [hφ.apply_zero hx₀] at h0

/-- **Lie-derivative inequality (`eq:V:ineq_Vdot`)**: wherever `V^{h,π}` is Fréchet differentiable
at `x₀ ∈ X`, its directional derivative along `f(x₀) + g(x₀) π(x₀)` is nonpositive. -/
theorem fderiv_policyValue_closedLoop_nonpos {f : E → E} {g : E → U →L[ℝ] E} {X : Set E}
    {π : E → U} {φ : ℝ → E → E} {h : E → ℝ}
    (hφ : IsClosedLoopFlow f g X π φ) (hbdd : IsTrajCostBddAbove h X φ)
    {x₀ : E} (hx₀ : x₀ ∈ X) (hdiff : DifferentiableAt ℝ (policyValue h φ) x₀) :
    fderiv ℝ (policyValue h φ) x₀ (closedLoopField f g π x₀) ≤ 0 := by
  have hdiff0 : DifferentiableAt ℝ (policyValue h φ) (φ 0 x₀) := by rwa [hφ.apply_zero hx₀]
  have hd_comp : HasDerivWithinAt (fun t : ℝ ↦ policyValue h φ (φ t x₀))
      (fderiv ℝ (policyValue h φ) x₀ (closedLoopField f g π x₀)) (Ici 0) 0 := by
    have h0 := hdiff0.hasFDerivAt.comp_hasDerivWithinAt (0 : ℝ) (hφ.hasDerivWithinAt hx₀ le_rfl)
    simpa only [Function.comp_def, hφ.apply_zero hx₀] using h0
  have hsl : Tendsto (slope (fun t : ℝ ↦ policyValue h φ (φ t x₀)) 0) (𝓝[>] (0 : ℝ))
      (𝓝 (fderiv ℝ (policyValue h φ) x₀ (closedLoopField f g π x₀))) := by
    have h1 := hasDerivWithinAt_iff_tendsto_slope.mp hd_comp
    have hset : Ici (0 : ℝ) \ {0} = Ioi 0 := by ext s; simp [lt_iff_le_and_ne, eq_comm]
    rwa [hset] at h1
  have hne : (𝓝[>] (0 : ℝ)).NeBot := inferInstance
  refine le_of_tendsto hsl (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
  have ht_pos : 0 < t := ht
  rw [slope_def_field]
  have hant := policyValue_antitone_along_flow hφ hbdd hx₀ le_rfl ht_pos.le
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hant) (sub_nonneg.mpr ht_pos.le)

end PolicyValue

/-! ## 2. Theorem 1 (Policy Value Function is a CBF) and Theorem 2 (Policy Distillation) -/

section Theorems1And2

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- **Theorem 1 (`thm:policy_cbf`, Policy value function is a CBF)**: for any policy `π` taking
values in `Uset` on `X`, if `V^{h,π}` is differentiable on `X`, then `V^{h,π}` is a valid
zeroing CBF on `X` relative to `avoidSetOfCost X h` and `Uset` for every extended class-`𝒦`
function `α`. -/
theorem policyValue_isZeroingControlBarrier {f : E → E} {g : E → U →L[ℝ] E} {X : Set E}
    {Uset : Set U} {π : E → U} {φ : ℝ → E → E} {h : E → ℝ} {α : ℝ → ℝ}
    (hφ : IsClosedLoopFlow f g X π φ) (hbdd : IsTrajCostBddAbove h X φ)
    (hπU : ∀ x ∈ X, π x ∈ Uset)
    (hdiff : ∀ x ∈ X, DifferentiableAt ℝ (policyValue h φ) x)
    (hα : ODE.IsExtendedClassK α) :
    ODE.IsZeroingControlBarrier f g X (avoidSetOfCost X h) (policyValue h φ) α Uset := by
  refine ⟨hα, hdiff, ?_, ?_⟩
  · intro x hxA
    exact lt_of_lt_of_le hxA.2 (self_le_policyValue hφ hbdd hxA.1)
  · intro x hxX hVx
    refine ⟨π x, hπU x hxX, ?_⟩
    have hlie := fderiv_policyValue_closedLoop_nonpos hφ hbdd hxX (hdiff x hxX)
    rw [closedLoopField_apply] at hlie
    exact hlie.trans (hα.zero_le_neg_of_nonpos hVx)

/-- Characterization of the zero sublevel set `{x ∈ X | V^{h,π}(x) ≤ 0}`: a state `x₀ ∈ X`
belongs to `ODE.zeroingSafeSet X (policyValue h φ)` if and only if the trajectory under `π`
starting at `x₀` avoids `avoidSetOfCost X h` for all `t ≥ 0`. -/
theorem mem_zeroingSafeSet_policyValue_iff {f : E → E} {g : E → U →L[ℝ] E} {X : Set E}
    {π : E → U} {φ : ℝ → E → E} {h : E → ℝ}
    (hφ : IsClosedLoopFlow f g X π φ) (hbdd : IsTrajCostBddAbove h X φ)
    {x₀ : E} (hx₀ : x₀ ∈ X) :
    x₀ ∈ ODE.zeroingSafeSet X (policyValue h φ) ↔
      ∀ t : ℝ, 0 ≤ t → φ t x₀ ∉ avoidSetOfCost X h := by
  rw [ODE.mem_zeroingSafeSet_iff, and_iff_right hx₀, policyValue_le_iff hbdd hx₀]
  refine ⟨fun hle t ht hxA ↦ not_lt_of_ge (hle t ht) hxA.2, ?_⟩
  intro havoid t ht
  by_contra hgt
  push Not at hgt
  exact havoid t ht ⟨hφ.mem_domain hx₀ ht, hgt⟩

/-- Flow invariance of the zero sublevel set `ODE.zeroingSafeSet X (policyValue h φ)` along `φ`. -/
theorem flow_mem_zeroingSafeSet_policyValue {f : E → E} {g : E → U →L[ℝ] E}
    {X : Set E} {π : E → U} {φ : ℝ → E → E} {h : E → ℝ}
    (hφ : IsClosedLoopFlow f g X π φ) (hbdd : IsTrajCostBddAbove h X φ)
    {x₀ : E} (hx₀ : x₀ ∈ ODE.zeroingSafeSet X (policyValue h φ)) {t : ℝ} (ht : 0 ≤ t) :
    φ t x₀ ∈ ODE.zeroingSafeSet X (policyValue h φ) := by
  refine ⟨hφ.mem_domain hx₀.1 ht, ?_⟩
  have hant := policyValue_antitone_along_flow hφ hbdd hx₀.1 le_rfl ht
  rw [hφ.apply_zero hx₀.1] at hant
  exact hant.trans hx₀.2

/-- When `f + g ∘ π` is `C¹` on an open superset `Ω ⊇ X`, `ODE.zeroingSafeSet X (policyValue h φ)`
is forward-invariant under `f + g ∘ π` on `X`. -/
theorem isForwardInvariantOn_zeroingSafeSet_policyValue {f : E → E} {g : E → U →L[ℝ] E}
    {Ω X : Set E} (hΩ : IsOpen Ω) (hXΩ : X ⊆ Ω)
    {π : E → U} (hv : ContDiffOn ℝ 1 (closedLoopField f g π) Ω)
    {φ : ℝ → E → E} {h : E → ℝ}
    (hφ : IsClosedLoopFlow f g X π φ) (hbdd : IsTrajCostBddAbove h X φ) :
    ODE.IsForwardInvariantOn (closedLoopField f g π) X
      (ODE.zeroingSafeSet X (policyValue h φ)) := by
  intro x₀ hx₀ x hx t ht
  have heq : EqOn x (fun r ↦ φ r x₀) (Ici 0) :=
    ODE.eqOn_Ici_of_contDiffOn_open hΩ hv
      (fun r hr ↦ ⟨hXΩ (hx.mem_domain hr), hx.hasDerivWithinAt hr⟩)
      (fun r hr ↦ ⟨hXΩ (hφ.mem_domain hx₀.1 hr), hφ.hasDerivWithinAt hx₀.1 hr⟩)
      (by rw [hx.apply_zero, hφ.apply_zero hx₀.1])
  rw [heq ht]
  exact flow_mem_zeroingSafeSet_policyValue hφ hbdd hx₀ ht

/-- **Maximality among `π`-forward-invariant safe sets**: any subset `S ⊆ X \ avoidSetOfCost X h`
that is forward-invariant under `f + g ∘ π` on `X` is contained in
`ODE.zeroingSafeSet X (policyValue h φ)`. -/
theorem subset_zeroingSafeSet_policyValue_of_isForwardInvariantOn {f : E → E}
    {g : E → U →L[ℝ] E} {X S : Set E} {π : E → U} {φ : ℝ → E → E} {h : E → ℝ}
    (hφ : IsClosedLoopFlow f g X π φ) (hbdd : IsTrajCostBddAbove h X φ)
    (hS_safe : S ⊆ X \ avoidSetOfCost X h)
    (hS_inv : ODE.IsForwardInvariantOn (closedLoopField f g π) X S) :
    S ⊆ ODE.zeroingSafeSet X (policyValue h φ) := by
  intro x₀ hx₀
  have hx₀X : x₀ ∈ X := (hS_safe hx₀).1
  rw [mem_zeroingSafeSet_policyValue_iff hφ hbdd hx₀X]
  intro t ht
  exact (hS_safe (hS_inv x₀ hx₀ (fun r ↦ φ r x₀) (hφ.isGlobalForwardODESol hx₀X) t ht)).2

/-- **Theorem 2 (`thm:pncbf_fwdinvariance`, Policy distillation)**: when `V^{h,π}` is used as a
zeroing CBF in the CBF-QP safety filter for any new nominal policy `π_tilde`, the zero sublevel
set `ODE.zeroingSafeSet X (policyValue h φ)` is forward-invariant under the resulting CBF-QP
controller, remains disjoint from `avoidSetOfCost X h` along all trajectories, and contains every
`π`-forward-invariant safe subset `S ⊆ X \ avoidSetOfCost X h`. -/
theorem pncbf_fwdinvariance {U' : Type*} [NormedAddCommGroup U'] [InnerProductSpace ℝ U']
    [CompleteSpace U']
    {f : E → E} {g : E → U' →L[ℝ] E} {X : Set E} {Uset : Set U'}
    (hU_closed : IsClosed Uset) (hU_conv : Convex ℝ Uset)
    {π π_tilde : E → U'} {φ : ℝ → E → E} {h : E → ℝ} {α : ℝ → ℝ}
    (hφ : IsClosedLoopFlow f g X π φ) (hbdd : IsTrajCostBddAbove h X φ)
    (hπU : ∀ x ∈ X, π x ∈ Uset)
    (hdiff : ∀ x ∈ X, DifferentiableAt ℝ (policyValue h φ) x)
    (hα : ODE.IsExtendedClassK α)
    (hne : ∀ x, (ODE.zeroingCbfInputSet f g (policyValue h φ) α Uset x).Nonempty) :
    let π_qp := cbfQpFilter f g (policyValue h φ) α Uset hU_closed hU_conv π_tilde hne
    ODE.IsForwardInvariantOn (closedLoopField f g π_qp) X
        (ODE.zeroingSafeSet X (policyValue h φ)) ∧
      (∀ x₀ ∈ ODE.zeroingSafeSet X (policyValue h φ), ∀ x : ℝ → E,
        ODE.IsGlobalForwardODESol (closedLoopField f g π_qp) X x₀ x →
          ∀ t : ℝ, 0 ≤ t → x t ∈ X \ avoidSetOfCost X h) ∧
      (∀ S : Set E, S ⊆ X \ avoidSetOfCost X h →
        ODE.IsForwardInvariantOn (closedLoopField f g π) X S →
          S ⊆ ODE.zeroingSafeSet X (policyValue h φ)) := by
  intro π_qp
  have hzcb := policyValue_isZeroingControlBarrier hφ hbdd hπU hdiff hα
  have hqp_mem : ∀ z ∈ X, π_qp z ∈ ODE.zeroingCbfInputSet f g (policyValue h φ) α Uset z :=
    fun z _ ↦ cbfQpFilter_mem hU_closed hU_conv π_tilde hne z
  have hfield : closedLoopField f g π_qp = fun z ↦ f z + g z (π_qp z) :=
    funext fun z ↦ closedLoopField_apply f g π_qp z
  rw [hfield]
  refine ⟨ODE.isForwardInvariantOn_zeroingSafeSet_of_zcb hzcb hqp_mem,
    fun x₀ hx₀ x hx _ ht ↦ ODE.safe_trajectory_of_zcb hzcb hqp_mem hx₀ hx ht,
    fun S hS_safe hS_inv ↦
      subset_zeroingSafeSet_policyValue_of_isForwardInvariantOn hφ hbdd hS_safe hS_inv⟩

end Theorems1And2

end Papers.arxiv_2310_15478
