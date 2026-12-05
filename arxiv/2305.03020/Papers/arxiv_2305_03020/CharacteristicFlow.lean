module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastian Zapf, Johannes Haubner, Lukas
   Baumgärtner, Stephan Schmidt, "Medical Image Registration Using Optimal Control of a Linear
   Hyperbolic Transport Equation with a DG Discretization", arXiv:2305.03020,
   https://arxiv.org/abs/2305.03020, DOI: https://doi.org/10.1137/23m1570727. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.GlobalLipschitzODE
public import TauCeti.Analysis.ODE.GlobalSolution

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Closure
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Constructions

/-!
# Characteristic Flows, Bi-Lipschitz Domain Diffeomorphisms, and Transport Equations

Formalizes characteristic ODE flows, bi-Lipschitz domain invariance (Lemma 3.1),
transport equations (Eqs. (3.2), (3.11)), autonomous time-reversal
(Section 4.1), and piecewise-constant multi-step velocity equivalence
(Remark 3.8) from Zapf, Haubner, Baumgärtner, and Schmidt
(`arXiv:2305.03020`), together with concrete intended-domain witnesses and the sign-convention
counterexample for Eq. (3.12):

- `backwardFlow_pde_counterexample`: counterexample showing that for any constant nonzero
  velocity `v _ _ = c` (`c ≠ 0`), the backward characteristic `X(y, s) = η(y, s, 0) = y - s * c`
  satisfies `∂_s X(x, t) + ∂_x X(x, t) * c = 0` (`lemma_2_1_transport_pde`) while violating the
  minus-sign PDE `∂_s X(x, t) - ∂_x X(x, t) * c = 0` printed in Eq. (3.12) (yielding
  `-2 * c ≠ 0`; see `Papers/arxiv_2305_03020/README.md`, `## Formalization Notes`).
- `backwardFlow_pde_counterexample_unitInterval`: counterexample for Eq. (3.12)
  under all standing domain and boundary hypotheses on `Ω = Ioo (0 : ℝ) 1` with globally
  `π`-Lipschitz velocity `v _ x = Real.sin (Real.pi * x)` vanishing on `frontier (Ioo 0 1)`.
- `sinusoidalFlow_biLipschitz_unitInterval`: concrete intended-domain witness instantiating
  `domainFlowEquiv` and `lemma_2_1_biLipschitz` on `(0, 1)` with `v _ x = Real.sin (Real.pi * x)`.
- `transportSol_solves_pde_witness`: concrete non-degenerate intended-domain witness on `ℝ` with
  `v _ _ = 1` and `φa(y) = y ^ 2` verifying all hypotheses and conclusions of
  `lemma_2_1_transport_pde` and `transportSol_solves_pde` simultaneously.

## Formalization Notes

- **Sign convention in Eq. (3.12) (`main_revision.tex:455–462`) and companion
  `main_revision.tex:577`**: Eq. (3.12) prints `∂_t X - ∇X^T v = 0`, and the companion
  line `main_revision.tex:577` writes `\bar{φ}(x, s) = \bar{φ}(X(x, t - s), t)` for that
  minus-sign flow. The corrected two-time backward characteristic `η(x, s, t)` solves the
  plus-sign transport PDE `∂_s η + D_x η · v = 0` (`lemma_2_1_transport_pde`) and satisfies the
  semigroup propagation relation `φ(x, s) = φ(η(x, s, t), t)` (`transportSol_eq_comp_transportEta`).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_03020

open Filter Function Metric Set Topology
open scoped NNReal

section CharacteristicFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : ℝ → E → E)

/-- Characteristic ODE flow `X_{t₀}(x, s)` solving `∂_t X_{t₀}(x, t) = v(t, X_{t₀}(x, t))` with
initial condition `X_{t₀}(x, t₀) = x`. -/
@[expose]
def charFlow (t₀ s : ℝ) (x : E) : E :=
  ODE.timeDependentFlow v t₀ s x

theorem charFlow_def (t₀ s : ℝ) (x : E) :
    charFlow v t₀ s x = ODE.timeDependentFlow v t₀ s x := rfl

/-- At `s = t₀`, `charFlow` equals the identity `X_{t₀}(x, t₀) = x`. -/
@[simp, grind =]
theorem charFlow_self (t₀ : ℝ) (x : E) : charFlow v t₀ t₀ x = x :=
  ODE.timeDependentFlow_self v t₀ x

/-- Differential equation satisfied by `charFlow`: `∂_t X_{t₀}(x, t) = v(t, X_{t₀}(x, t))`. -/
theorem charFlow_hasDerivAt [CompleteSpace E] {L : ℝ≥0}
    (hv_cont : ∀ x, Continuous (fun t ↦ v t x)) (hv_lip : ∀ t, LipschitzWith L (v t))
    (t₀ t : ℝ) (x : E) :
    HasDerivAt (fun u ↦ charFlow v t₀ u x) (v t (charFlow v t₀ t x)) t :=
  ODE.hasDerivAt_timeDependentFlow hv_lip hv_cont t₀ x t

/-- Two-time semigroup property `X_s(X_r(x, s), t) = X_r(x, t)` for `charFlow`. -/
theorem charFlow_trans [CompleteSpace E] {L : ℝ≥0}
    (hv_cont : ∀ x, Continuous (fun t ↦ v t x)) (hv_lip : ∀ t, LipschitzWith L (v t))
    (r s t : ℝ) (x : E) :
    charFlow v s t (charFlow v r s x) = charFlow v r t x :=
  ODE.timeDependentFlow_trans hv_lip hv_cont r s t x

/-- Spatial Lipschitz continuity of `charFlow v t₀ s` with constant `exp(L * |s - t₀|)`. -/
theorem charFlow_lipschitzWith [CompleteSpace E] {L : ℝ≥0}
    (hv_cont : ∀ x, Continuous (fun t ↦ v t x)) (hv_lip : ∀ t, LipschitzWith L (v t))
    (t₀ s : ℝ) :
    LipschitzWith ⟨Real.exp (L * |s - t₀|), (Real.exp_pos _).le⟩ (charFlow v t₀ s) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hderiv : ∀ u z, HasDerivAt (fun r ↦ charFlow v t₀ r z) (v u (charFlow v t₀ u z)) u :=
    fun u z ↦ charFlow_hasDerivAt v hv_cont hv_lip t₀ u z
  have hcont : ∀ z, Continuous (fun u ↦ charFlow v t₀ u z) := fun z ↦
    continuous_iff_continuousAt.mpr fun u ↦ (hderiv u z).continuousAt
  change dist (charFlow v t₀ s x) (charFlow v t₀ s y) ≤ Real.exp (L * |s - t₀|) * dist x y
  rcases le_total t₀ s with hts | hst
  · have hle := dist_le_of_trajectories_ODE (v := v) (K := L)
      (f := fun u ↦ charFlow v t₀ u x) (g := fun u ↦ charFlow v t₀ u y)
      (a := t₀) (b := s) (δ := dist x y) hv_lip (hcont x).continuousOn
      (fun u _ ↦ (hderiv u x).hasDerivWithinAt) (hcont y).continuousOn
      (fun u _ ↦ (hderiv u y).hasDerivWithinAt) (by simp) s ⟨hts, le_rfl⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hts), mul_comm]
    exact hle
  · let v_rev : ℝ → E → E := fun u z ↦ -v (t₀ + s - u) z
    let fx : ℝ → E := fun u ↦ charFlow v t₀ (t₀ + s - u) x
    let fy : ℝ → E := fun u ↦ charFlow v t₀ (t₀ + s - u) y
    have hv_rev_lip : ∀ u, LipschitzWith L (v_rev u) := fun u ↦ (hv_lip (t₀ + s - u)).neg
    have hline : ∀ u, HasDerivAt (fun r : ℝ ↦ t₀ + s - r) (-1) u := fun u ↦ by
      simpa [sub_eq_add_neg] using ((hasDerivAt_id u).neg.const_add (t₀ + s) :
        HasDerivAt (fun r : ℝ ↦ (t₀ + s) + -r) (-1) u)
    have hfx_deriv : ∀ u, HasDerivAt fx (v_rev u (fx u)) u := fun u ↦ by
      simpa only [fx, v_rev, Function.comp_def, neg_one_smul] using
        (hderiv (t₀ + s - u) x).scomp u (hline u)
    have hfy_deriv : ∀ u, HasDerivAt fy (v_rev u (fy u)) u := fun u ↦ by
      simpa only [fy, v_rev, Function.comp_def, neg_one_smul] using
        (hderiv (t₀ + s - u) y).scomp u (hline u)
    have hfx_cont : Continuous fx :=
      continuous_iff_continuousAt.mpr fun u ↦ (hfx_deriv u).continuousAt
    have hfy_cont : Continuous fy :=
      continuous_iff_continuousAt.mpr fun u ↦ (hfy_deriv u).continuousAt
    have hinit : dist (fx s) (fy s) ≤ dist x y := by
      simp [fx, fy]
    have hle := dist_le_of_trajectories_ODE (v := v_rev) (K := L)
      (f := fx) (g := fy) (a := s) (b := t₀) (δ := dist x y)
      hv_rev_lip hfx_cont.continuousOn (fun u _ ↦ (hfx_deriv u).hasDerivWithinAt)
      hfy_cont.continuousOn (fun u _ ↦ (hfy_deriv u).hasDerivWithinAt) hinit t₀ ⟨hst, le_rfl⟩
    have hfx_end : fx t₀ = charFlow v t₀ s x := by simp [fx]
    have hfy_end : fy t₀ = charFlow v t₀ s y := by simp [fy]
    rw [hfx_end, hfy_end, show t₀ - s = |s - t₀| by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)], mul_comm] at hle
    exact hle

/-- Boundary points where `v(t, y) = 0` for all `t` remain fixed under `charFlow`. -/
theorem charFlow_frontier_fixed {L : ℝ≥0} (hv_lip : ∀ t, LipschitzWith L (v t))
    {Ω : Set E} (hv_bdry : ∀ t, ∀ y ∈ frontier Ω, v t y = 0)
    {y : E} (hy : y ∈ frontier Ω) (t₀ s : ℝ) :
    charFlow v t₀ s y = y :=
  (ODE.eq_timeDependentFlow_of_hasDerivAt hv_lip (α := fun _ ↦ y)
    rfl (fun t ↦ by rw [hv_bdry t y hy]; exact hasDerivAt_const t y) s).symm

omit [NormedSpace ℝ E] in
private theorem isConnected_subset_of_disjoint_frontier {Ω K : Set E} (hΩ : IsOpen Ω)
    (hK : IsConnected K) (hdisj : Disjoint K (frontier Ω)) (hne : (K ∩ Ω).Nonempty) : K ⊆ Ω :=
  hK.isPreconnected.subset_left_of_subset_union hΩ isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_right (compl_le_compl subset_closure))
    (fun z hz ↦ by
      by_cases hzΩ : z ∈ Ω
      · exact Or.inl hzΩ
      · exact Or.inr fun hcl ↦
          ((closure_eq_self_union_frontier Ω).subset hcl).elim hzΩ
            (Set.disjoint_left.mp hdisj hz))
    hne

/-- **Domain invariance of the characteristic flow**: if `Ω` is open and `v` vanishes on
`frontier Ω`, then `charFlow v t₀ s` maps `Ω` into `Ω` for all `t₀, s ∈ ℝ`. -/
theorem charFlow_mem_of_mem [CompleteSpace E] {L : ℝ≥0}
    (hv_cont : ∀ x, Continuous (fun t ↦ v t x)) (hv_lip : ∀ t, LipschitzWith L (v t))
    {Ω : Set E} (hΩ : IsOpen Ω) (hv_bdry : ∀ t, ∀ y ∈ frontier Ω, v t y = 0)
    {x : E} (hx : x ∈ Ω) (t₀ s : ℝ) :
    charFlow v t₀ s x ∈ Ω := by
  let γ : ℝ → E := fun t ↦ charFlow v t₀ t x
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun t ↦
    (charFlow_hasDerivAt v hv_cont hv_lip t₀ t x).continuousAt
  have hK : IsConnected (γ '' uIcc t₀ s) :=
    (isConnected_Icc min_le_max).image γ hγ_cont.continuousOn
  have hdisj : Disjoint (γ '' uIcc t₀ s) (frontier Ω) := by
    rw [Set.disjoint_left]
    rintro _ ⟨t₁, _, rfl⟩ hfront
    have hback : charFlow v t₁ t₀ (γ t₁) = x := by
      dsimp only [γ]
      rw [charFlow_trans v hv_cont hv_lip t₀ t₁ t₀ x, charFlow_self]
    rw [charFlow_frontier_fixed v hv_lip hv_bdry hfront t₁ t₀] at hback
    exact Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hΩ) hfront (hback ▸ hx)
  exact isConnected_subset_of_disjoint_frontier hΩ hK hdisj
    ⟨x, ⟨t₀, left_mem_uIcc, by simp [γ]⟩, hx⟩ ⟨s, right_mem_uIcc, rfl⟩

/-- The transformation `τ_{t₀, s} : Ω ≃ Ω` induced by the characteristic flow `X_{t₀}(·, s)`,
with explicit inverse `τ_{s, t₀}(x) = X_s(x, t₀)` (Lemma 3.1 / `\label{lemma:2-1}`). -/
@[expose]
def domainFlowEquiv [CompleteSpace E] {L : ℝ≥0}
    (hv_cont : ∀ x, Continuous (fun t ↦ v t x)) (hv_lip : ∀ t, LipschitzWith L (v t))
    {Ω : Set E} (hΩ : IsOpen Ω) (hv_bdry : ∀ t, ∀ y ∈ frontier Ω, v t y = 0)
    (t₀ s : ℝ) : Ω ≃ Ω where
  toFun x := ⟨charFlow v t₀ s x.1,
    charFlow_mem_of_mem v hv_cont hv_lip hΩ hv_bdry x.2 t₀ s⟩
  invFun x := ⟨charFlow v s t₀ x.1,
    charFlow_mem_of_mem v hv_cont hv_lip hΩ hv_bdry x.2 s t₀⟩
  left_inv x := by ext; dsimp only; rw [charFlow_trans v hv_cont hv_lip, charFlow_self]
  right_inv x := by ext; dsimp only; rw [charFlow_trans v hv_cont hv_lip, charFlow_self]

@[simp, grind =]
theorem domainFlowEquiv_apply [CompleteSpace E] {L : ℝ≥0}
    (hv_cont : ∀ x, Continuous (fun t ↦ v t x)) (hv_lip : ∀ t, LipschitzWith L (v t))
    {Ω : Set E} (hΩ : IsOpen Ω) (hv_bdry : ∀ t, ∀ y ∈ frontier Ω, v t y = 0)
    (t₀ s : ℝ) (x : Ω) :
    (domainFlowEquiv v hv_cont hv_lip hΩ hv_bdry t₀ s x : E) =
      charFlow v t₀ s x.1 := rfl

@[simp, grind =]
theorem domainFlowEquiv_symm [CompleteSpace E] {L : ℝ≥0}
    (hv_cont : ∀ x, Continuous (fun t ↦ v t x)) (hv_lip : ∀ t, LipschitzWith L (v t))
    {Ω : Set E} (hΩ : IsOpen Ω) (hv_bdry : ∀ t, ∀ y ∈ frontier Ω, v t y = 0)
    (t₀ s : ℝ) :
    (domainFlowEquiv v hv_cont hv_lip hΩ hv_bdry t₀ s).symm =
      domainFlowEquiv v hv_cont hv_lip hΩ hv_bdry s t₀ := rfl

/-- **Lemma 3.1 (`\label{lemma:2-1}`, Parts 1 & 2a)**: `τ_{t₀, s} : Ω ≃ Ω` and its inverse
are both Lipschitz with constant `exp(L * |s - t₀|)`. -/
theorem lemma_2_1_biLipschitz [CompleteSpace E] {L : ℝ≥0}
    (hv_cont : ∀ x, Continuous (fun t ↦ v t x)) (hv_lip : ∀ t, LipschitzWith L (v t))
    {Ω : Set E} (hΩ : IsOpen Ω) (hv_bdry : ∀ t, ∀ y ∈ frontier Ω, v t y = 0)
    (t₀ s : ℝ) :
    LipschitzWith ⟨Real.exp (L * |s - t₀|), (Real.exp_pos _).le⟩
        (domainFlowEquiv v hv_cont hv_lip hΩ hv_bdry t₀ s) ∧
      LipschitzWith ⟨Real.exp (L * |s - t₀|), (Real.exp_pos _).le⟩
        (domainFlowEquiv v hv_cont hv_lip hΩ hv_bdry t₀ s).symm :=
  ⟨fun x y ↦ charFlow_lipschitzWith v hv_cont hv_lip t₀ s x.1 y.1, fun x y ↦ by
    have hlip := charFlow_lipschitzWith v hv_cont hv_lip s t₀ x.1 y.1
    rwa [abs_sub_comm] at hlip⟩

/-- **Lemma 3.1 (`\label{lemma:2-1}`, Part 2b)**: The inverse transformation
`τ_{t₀, s}⁻¹(x) = X_s(x, t₀)` solves `∂_t X_s(x, t) = v(t, X_s(x, t))` with `X_s(x, s) = x`. -/
theorem lemma_2_1_inverse_ode [CompleteSpace E] {L : ℝ≥0}
    (hv_cont : ∀ x, Continuous (fun t ↦ v t x)) (hv_lip : ∀ t, LipschitzWith L (v t))
    (s t : ℝ) (x : E) :
    HasDerivAt (fun u ↦ charFlow v s u x) (v t (charFlow v s t x)) t ∧
      charFlow v s s x = x :=
  ⟨charFlow_hasDerivAt v hv_cont hv_lip s t x, charFlow_self v s x⟩

/-- The backward flow family `η(x, t, s) := X_t(x, s)` used in Lemma 3.1. -/
@[expose]
def transportEta (x : E) (t s : ℝ) : E := charFlow v t s x

theorem transportEta_def (x : E) (t s : ℝ) :
    transportEta v x t s = charFlow v t s x := rfl

@[simp, grind =]
theorem transportEta_self (x : E) (s : ℝ) :
    transportEta v x s s = x :=
  charFlow_self v s x

/-- Invariance of `η` along forward characteristics: `η(X_r(x, t), t, s) = η(x, r, s)`. -/
theorem transportEta_comp_charFlow [CompleteSpace E] {L : ℝ≥0}
    (hv_cont : ∀ x, Continuous (fun t ↦ v t x)) (hv_lip : ∀ t, LipschitzWith L (v t))
    (r t s : ℝ) (x : E) :
    transportEta v (charFlow v r t x) t s = transportEta v x r s :=
  charFlow_trans v hv_cont hv_lip r t s x

/-- **Lemma 3.1 (`\label{lemma:2-1}`, Part 3)**: Whenever `p ↦ η(p.1, p.2, s)` is differentiable
at `(x, t)`, `η` satisfies `∂_t η(x, t, s) + D_x η(x, t, s)(v(t, x)) = 0` and `η(x, s, s) = x`. -/
theorem lemma_2_1_transport_pde [CompleteSpace E] {L : ℝ≥0}
    (hv_cont : ∀ x, Continuous (fun t ↦ v t x)) (hv_lip : ∀ t, LipschitzWith L (v t))
    (x : E) (t s : ℝ) {Dη : E × ℝ →L[ℝ] E}
    (hdiff : HasFDerivAt (fun p : E × ℝ ↦ transportEta v p.1 p.2 s) Dη (x, t)) :
    Dη (0, 1) + Dη (v t x, 0) = 0 ∧ transportEta v x s s = x := by
  refine ⟨?_, transportEta_self v x s⟩
  let γ : ℝ → E × ℝ := fun u ↦ (charFlow v t u x, u)
  have hγ : HasDerivAt γ (v t x, 1) t := by
    have h1 := charFlow_hasDerivAt v hv_cont hv_lip t t x
    rw [charFlow_self] at h1; exact h1.prodMk (hasDerivAt_id t)
  have hcomp : HasDerivAt
      ((fun p : E × ℝ ↦ transportEta v p.1 p.2 s) ∘ γ) (Dη (v t x, 1)) t :=
    (by simpa [γ] using hdiff :
      HasFDerivAt (fun p : E × ℝ ↦ transportEta v p.1 p.2 s) Dη (γ t)).comp_hasDerivAt t hγ
  have hconst : ((fun p : E × ℝ ↦ transportEta v p.1 p.2 s) ∘ γ) =
      fun _ ↦ transportEta v x t s :=
    funext fun u ↦ transportEta_comp_charFlow v hv_cont hv_lip t u s x
  have hzero : Dη (v t x, 1) = 0 :=
    (hconst ▸ hcomp).unique (hasDerivAt_const t (transportEta v x t s))
  rw [show (v t x, (1 : ℝ)) = (0, 1) + (v t x, 0) by ext <;> simp, map_add] at hzero
  exact hzero

/-- Solution of the linear transport equation `\eqref{eq::pde}` via backward characteristics
`\eqref{eq::solrel}`: `φ(x, t) := φ_a(X_t(x, 0))`. -/
@[expose]
def transportSol (φa : E → ℝ) (x : E) (t : ℝ) : ℝ :=
  φa (transportEta v x t 0)

theorem transportSol_def (φa : E → ℝ) (x : E) (t : ℝ) :
    transportSol v φa x t = φa (transportEta v x t 0) := rfl

@[simp, grind =]
theorem transportSol_zero (φa : E → ℝ) (x : E) :
    transportSol v φa x 0 = φa x := by simp [transportSol]

/-- `transportSol` is constant along forward characteristics: `φ(X_0(x, t), t) = φ_a(x)`. -/
theorem transportSol_along_charFlow [CompleteSpace E] {L : ℝ≥0}
    (hv_cont : ∀ x, Continuous (fun t ↦ v t x)) (hv_lip : ∀ t, LipschitzWith L (v t))
    (φa : E → ℝ) (x : E) (t : ℝ) :
    transportSol v φa (charFlow v 0 t x) t = φa x := by
  rw [transportSol_def, transportEta_comp_charFlow v hv_cont hv_lip, transportEta_self]

/-- **Method of characteristics for `\eqref{eq::pde}`**: For differentiable `φ_a` and backward
flow `η(·, ·, 0)`, `φ(x, t) := φ_a(X_t(x, 0))` satisfies `∂_t φ(x, t) + D_x φ(x, t)(v(t, x)) = 0`
and `φ(x, 0) = φ_a(x)`. -/
theorem transportSol_solves_pde [CompleteSpace E] {L : ℝ≥0}
    (hv_cont : ∀ x, Continuous (fun t ↦ v t x)) (hv_lip : ∀ t, LipschitzWith L (v t))
    (φa : E → ℝ) (x : E) (t : ℝ) {Dη : E × ℝ →L[ℝ] E}
    (hdiff_η : HasFDerivAt (fun p : E × ℝ ↦ transportEta v p.1 p.2 0) Dη (x, t))
    {Dφa : E →L[ℝ] ℝ}
    (hdiff_φa : HasFDerivAt φa Dφa (transportEta v x t 0)) :
    HasDerivAt (fun u ↦ transportSol v φa x u) (Dφa (Dη (0, 1))) t ∧
      HasFDerivAt (fun y ↦ transportSol v φa y t)
        (Dφa.comp (Dη.comp (ContinuousLinearMap.inl ℝ E ℝ))) x ∧
      Dφa (Dη (0, 1)) + Dφa (Dη (v t x, 0)) = 0 ∧
      transportSol v φa x 0 = φa x := by
  have hpde := (lemma_2_1_transport_pde v hv_cont hv_lip x t 0 hdiff_η).1
  have hpair : HasFDerivAt (fun y : E ↦ (y, t)) (ContinuousLinearMap.inl ℝ E ℝ) x := by
    have hp := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) t x)
    rwa [show (ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] ℝ) =
      ContinuousLinearMap.inl ℝ E ℝ by ext z <;> simp] at hp
  have h2 : HasFDerivAt
      ((fun p : E × ℝ ↦ transportEta v p.1 p.2 0) ∘ fun y : E ↦ (y, t))
      (Dη.comp (ContinuousLinearMap.inl ℝ E ℝ)) x := hdiff_η.comp x hpair
  refine ⟨hdiff_φa.comp_hasDerivAt t
    (hdiff_η.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))),
    hdiff_φa.comp x h2, by rw [← map_add, hpde, map_zero],
    transportSol_zero v φa x⟩

/-- Semigroup propagation of `transportSol` along backward characteristics:
`φ(x, s) = φ(η(x, s, t), t)` for all `x : E` and `t, s : ℝ`. -/
theorem transportSol_eq_comp_transportEta [CompleteSpace E] {L : ℝ≥0}
    (hv_cont : ∀ x, Continuous (fun t ↦ v t x)) (hv_lip : ∀ t, LipschitzWith L (v t))
    (φa : E → ℝ) (x : E) (t s : ℝ) :
    transportSol v φa x s = transportSol v φa (transportEta v x s t) t := by
  rw [transportSol_def, transportSol_def, transportEta_def, transportEta_def, transportEta_def,
    charFlow_trans v hv_cont hv_lip]

end CharacteristicFlow

section AutonomousReversal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Autonomous time-reversal for `charFlow`: evolving from `s` to `t` under `v` coincides with
evolving from `t` to `s` under `-v` (Section 4.1). -/
theorem charFlow_autonomous_neg (v : E → E) {L : ℝ≥0}
    (hv_lip : ∀ _ : ℝ, LipschitzWith L v) (s t : ℝ) (x : E) :
    charFlow (fun _ ↦ v) s t x = charFlow (fun _ ↦ fun y ↦ -v y) t s x := by
  let γ : ℝ → E := fun u ↦ charFlow (fun _ ↦ v) s (s + t - u) x
  have hγ : ∀ u, HasDerivAt γ (-v (γ u)) u := fun u ↦ by
    have hline : HasDerivAt (fun r : ℝ ↦ s + t - r) (-1) u := by
      simpa [sub_eq_add_neg] using ((hasDerivAt_id u).neg.const_add (s + t) :
        HasDerivAt (fun r : ℝ ↦ (s + t) + -r) (-1) u)
    simpa only [γ, Function.comp_def, neg_one_smul] using
      (charFlow_hasDerivAt (fun _ ↦ v) (fun _ ↦ continuous_const) hv_lip s (s + t - u) x).scomp
        u hline
  have hγs : charFlow (fun _ ↦ v) s t x = γ s := by simp [γ]
  have hγt : γ t = x := by simp [γ]
  rw [hγs, charFlow_def]
  exact ODE.eq_timeDependentFlow_of_hasDerivAt (fun r ↦ (hv_lip r).neg) hγt hγ s

/-- Autonomous time-reversal for `charFlow` with canonical Lipschitz hypothesis (Section 4.1). -/
theorem charFlow_autonomous_reverse (v : E → E) {L : ℝ≥0} (hv : LipschitzWith L v)
    (s t : ℝ) (x : E) :
    charFlow (fun _ ↦ v) s t x = charFlow (fun _ ↦ fun y ↦ -v y) t s x :=
  charFlow_autonomous_neg v (fun _ ↦ hv) s t x

/-- Time-reversal identity connecting `charFlow (fun _ ↦ v) 0 T x` to
`transportEta (fun _ ↦ fun y ↦ -v y) x T 0`. -/
theorem charFlow_autonomous_reverse_zero (v : E → E) {L : ℝ≥0} (hv : LipschitzWith L v)
    (T : ℝ) (x : E) :
    charFlow (fun _ ↦ v) 0 T x = transportEta (fun _ ↦ fun y ↦ -v y) x T 0 :=
  charFlow_autonomous_reverse v hv 0 T x

/-- Left-time derivative of `transportEta` for an autonomous Lipschitz velocity `v`:
`∂_s η(x, s, t)|_{s = t} = -v(x)` without requiring differentiability of `v`. -/
theorem transportEta_autonomous_hasDerivAt_left (v : E → E) {L : ℝ≥0} (hv : LipschitzWith L v)
    (x : E) (t : ℝ) :
    HasDerivAt (fun s ↦ transportEta (fun _ ↦ v) x s t) (-v x) t := by
  have hfun : (fun s ↦ transportEta (fun _ ↦ v) x s t) =
      fun s ↦ charFlow (fun _ ↦ fun y ↦ -v y) t s x :=
    funext fun s ↦ charFlow_autonomous_reverse v hv s t x
  rw [hfun]
  have hd := charFlow_hasDerivAt (fun _ ↦ fun y ↦ -v y)
    (fun _ ↦ continuous_const) (fun _ ↦ hv.neg) t t x
  rwa [charFlow_self] at hd

/-- For an autonomous `L`-Lipschitz velocity `v : E → E`, `charFlow (fun _ ↦ v) t₀ s x`
coincides with the autonomous flow `ODE.globalSolution v hv x (s - t₀)`. -/
theorem charFlow_autonomous_eq_globalSolution (v : E → E) {L : ℝ≥0} (hv : LipschitzWith L v)
    (t₀ s : ℝ) (x : E) :
    charFlow (fun _ ↦ v) t₀ s x = ODE.globalSolution v hv x (s - t₀) := by
  have hγ : ∀ u : ℝ,
      HasDerivAt (fun r : ℝ ↦ ODE.globalSolution v hv x (r - t₀))
        (v (ODE.globalSolution v hv x (u - t₀))) u := fun u ↦
    (ODE.hasDerivAt_globalSolution v hv x (u - t₀)).comp_sub_const u t₀
  have h0 : ODE.globalSolution v hv x (t₀ - t₀) = x := by
    rw [sub_self, ODE.globalSolution_zero]
  exact (ODE.eq_timeDependentFlow_of_hasDerivAt (fun _ ↦ hv)
    (α := fun r : ℝ ↦ ODE.globalSolution v hv x (r - t₀)) h0 hγ s).symm

end AutonomousReversal

section MultiStepEquivalence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Piecewise-constant-in-time velocity field `v(t, x) = v_i(x)` on `(i, i + 1]` for `i < N`
(Remark 3.8 / `\label{sec:remark-time-dependency}`). -/
@[expose]
def piecewiseConstVelocity {N : ℕ} (vs : Fin N → E → E) (t : ℝ) (x : E) : E :=
  if h : ∃ i : Fin N, (i : ℝ) < t ∧ t ≤ (i : ℝ) + 1 then vs (Classical.choose h) x else 0

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- Helper: on `(k, k + 1)`, `piecewiseConstVelocity vs t x` equals `vs k x`. -/
theorem piecewiseConstVelocity_of_mem_Ioo {N : ℕ} (vs : Fin N → E → E) (k : Fin N)
    {t : ℝ} (ht1 : (k : ℝ) < t) (ht2 : t < (k : ℝ) + 1) (x : E) :
    piecewiseConstVelocity vs t x = vs k x := by
  have hex : ∃ i : Fin N, (i : ℝ) < t ∧ t ≤ (i : ℝ) + 1 := ⟨k, ht1, ht2.le⟩
  simp only [piecewiseConstVelocity, hex, ↓reduceDIte]
  congr 1
  let j : Fin N := Classical.choose hex
  have hspec : (j : ℝ) < t ∧ t ≤ (j : ℝ) + 1 := Classical.choose_spec hex
  have h1 : (j : ℕ) < (k : ℕ) + 1 :=
    (Nat.cast_lt (α := ℝ)).mp (by push_cast; linarith [hspec.1, ht2])
  have h2 : (k : ℕ) < (j : ℕ) + 1 :=
    (Nat.cast_lt (α := ℝ)).mp (by push_cast; linarith [hspec.2, ht1])
  exact Fin.ext (by omega)

/-- Sequential composition of `m` autonomous unit-time flows `Φ_{v_{m-1}, 1} ∘ ⋯ ∘ Φ_{v_0, 1}`. -/
@[expose]
def sequentialAutonomousFlow {N : ℕ} (vs : Fin N → E → E) {L : ℝ≥0}
    (hvs : ∀ i, LipschitzWith L (vs i)) : (m : ℕ) → (hm : m ≤ N) → E → E
  | 0, _, x => x
  | m + 1, hm, x =>
    ODE.globalSolution (vs ⟨m, by omega⟩) (hvs ⟨m, by omega⟩)
      (sequentialAutonomousFlow vs hvs m (by omega) x) 1

@[simp, grind =]
theorem sequentialAutonomousFlow_zero {N : ℕ} (vs : Fin N → E → E) {L : ℝ≥0}
    (hvs : ∀ i, LipschitzWith L (vs i)) (hm : 0 ≤ N) (x : E) :
    sequentialAutonomousFlow vs hvs 0 hm x = x := rfl

@[simp]
theorem sequentialAutonomousFlow_succ {N : ℕ} (vs : Fin N → E → E) {L : ℝ≥0}
    (hvs : ∀ i, LipschitzWith L (vs i)) (m : ℕ) (hm : m + 1 ≤ N) (x : E) :
    sequentialAutonomousFlow vs hvs (m + 1) hm x =
      ODE.globalSolution (vs ⟨m, by omega⟩) (hvs ⟨m, by omega⟩)
        (sequentialAutonomousFlow vs hvs m (by omega) x) 1 := rfl

/-- Sequential backward composition of `m` autonomous unit-time flows
`Φ_{v_0, -1} ∘ ⋯ ∘ Φ_{v_{m-1}, -1}`. -/
@[expose]
def sequentialBackwardFlow {N : ℕ} (vs : Fin N → E → E) {L : ℝ≥0}
    (hvs : ∀ i, LipschitzWith L (vs i)) : (m : ℕ) → (hm : m ≤ N) → E → E
  | 0, _, x => x
  | m + 1, hm, x =>
    sequentialBackwardFlow vs hvs m (by omega)
      (ODE.globalSolution (vs ⟨m, by omega⟩) (hvs ⟨m, by omega⟩) x (-1))

@[simp, grind =]
theorem sequentialBackwardFlow_zero {N : ℕ} (vs : Fin N → E → E) {L : ℝ≥0}
    (hvs : ∀ i, LipschitzWith L (vs i)) (hm : 0 ≤ N) (x : E) :
    sequentialBackwardFlow vs hvs 0 hm x = x := rfl

@[simp]
theorem sequentialBackwardFlow_succ {N : ℕ} (vs : Fin N → E → E) {L : ℝ≥0}
    (hvs : ∀ i, LipschitzWith L (vs i)) (m : ℕ) (hm : m + 1 ≤ N) (x : E) :
    sequentialBackwardFlow vs hvs (m + 1) hm x =
      sequentialBackwardFlow vs hvs m (by omega)
        (ODE.globalSolution (vs ⟨m, by omega⟩) (hvs ⟨m, by omega⟩) x (-1)) := rfl

/-- `sequentialBackwardFlow` is the left inverse of `sequentialAutonomousFlow`:
`sequentialBackwardFlow vs hvs m hm (sequentialAutonomousFlow vs hvs m hm x) = x`. -/
@[simp]
theorem sequentialBackwardFlow_comp_sequentialAutonomousFlow {N : ℕ} (vs : Fin N → E → E)
    {L : ℝ≥0} (hvs : ∀ i, LipschitzWith L (vs i)) :
    ∀ (m : ℕ) (hm : m ≤ N) (x : E),
      sequentialBackwardFlow vs hvs m hm (sequentialAutonomousFlow vs hvs m hm x) = x
  | 0, _, _ => rfl
  | m + 1, hm, x => by
    simp only [sequentialBackwardFlow_succ, sequentialAutonomousFlow_succ]
    rw [← ODE.globalSolution_add, add_neg_cancel, ODE.globalSolution_zero]
    exact sequentialBackwardFlow_comp_sequentialAutonomousFlow vs hvs m (by omega) x

/-- `sequentialBackwardFlow` is the right inverse of `sequentialAutonomousFlow`:
`sequentialAutonomousFlow vs hvs m hm (sequentialBackwardFlow vs hvs m hm x) = x`. -/
@[simp]
theorem sequentialAutonomousFlow_comp_sequentialBackwardFlow {N : ℕ} (vs : Fin N → E → E)
    {L : ℝ≥0} (hvs : ∀ i, LipschitzWith L (vs i)) :
    ∀ (m : ℕ) (hm : m ≤ N) (x : E),
      sequentialAutonomousFlow vs hvs m hm (sequentialBackwardFlow vs hvs m hm x) = x
  | 0, _, _ => rfl
  | m + 1, hm, x => by
    simp only [sequentialAutonomousFlow_succ, sequentialBackwardFlow_succ]
    rw [sequentialAutonomousFlow_comp_sequentialBackwardFlow vs hvs m (by omega)]
    rw [← ODE.globalSolution_add, neg_add_cancel, ODE.globalSolution_zero]

/-- **Remark 3.8**: Existence of a continuous piecewise-`C¹`
trajectory matching `sequentialAutonomousFlow` at integer time `m`. -/
theorem multistep_flow_eq_piecewise {N : ℕ} (vs : Fin N → E → E) {L : ℝ≥0}
    (hvs : ∀ i, LipschitzWith L (vs i)) :
    ∀ (m : ℕ) (hm : m ≤ N) (x : E),
      ∃ γ : ℝ → E,
        Continuous γ ∧ γ 0 = x ∧
        (∀ k < m, ∀ t ∈ Ioo (k : ℝ) ((k : ℝ) + 1),
          HasDerivAt γ (piecewiseConstVelocity vs t (γ t)) t) ∧
        γ m = sequentialAutonomousFlow vs hvs m hm x
  | 0, hm, x =>
    ⟨fun _ ↦ x, continuous_const, rfl, fun k hk ↦ (Nat.not_lt_zero k hk).elim, rfl⟩
  | m + 1, hm, x => by
    obtain ⟨γ₀, hγ₀_cont, hγ₀_zero, hγ₀_deriv, hγ₀_end⟩ :=
      multistep_flow_eq_piecewise vs hvs m (by omega) x
    let idx : Fin N := ⟨m, by omega⟩
    let y₀ := sequentialAutonomousFlow vs hvs m (by omega) x
    let γ : ℝ → E := fun t ↦
      if t ≤ (m : ℝ) then γ₀ t else ODE.globalSolution (vs idx) (hvs idx) y₀ (t - (m : ℝ))
    have hγ_cont : Continuous γ := hγ₀_cont.if_le ((continuous_iff_continuousAt.mpr fun s ↦
      (ODE.hasDerivAt_globalSolution (vs idx) (hvs idx) y₀ s).continuousAt).comp
      (continuous_id.sub continuous_const)) continuous_id continuous_const
      (fun _ h ↦ by subst h; simp [y₀, hγ₀_end])
    have hγ_end : γ ((m + 1 : ℕ) : ℝ) = sequentialAutonomousFlow vs hvs (m + 1) hm x := by
      simp only [γ, show ¬ (((m + 1 : ℕ) : ℝ) ≤ (m : ℝ)) by push_cast; linarith, ↓reduceIte,
        sequentialAutonomousFlow_succ, idx, y₀]
      congr 1; push_cast; ring
    refine ⟨γ, hγ_cont, by simp [γ, Nat.cast_nonneg m, hγ₀_zero], fun k hk t ht ↦ ?_, hγ_end⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · have ht_lt_m : t < (m : ℝ) := by
        have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hlt
        push_cast at hk1; linarith [ht.2]
      have hev : γ =ᶠ[𝓝 t] γ₀ :=
        eventually_of_mem (eventually_lt_nhds ht_lt_m) fun s hs ↦
          ite_eq_left_iff.mpr fun h ↦ (h hs.le).elim
      have hd := (hγ₀_deriv k hlt t ht).congr_of_eventuallyEq hev
      rwa [← hev.eq_of_nhds] at hd
    · have hev : γ =ᶠ[𝓝 t] fun s ↦ ODE.globalSolution (vs idx) (hvs idx) y₀ (s - (k : ℝ)) :=
        eventually_of_mem (eventually_gt_nhds ht.1) fun s hs ↦
          ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hs h).elim
      have hd := ((ODE.hasDerivAt_globalSolution (vs idx) (hvs idx) y₀
        (t - (k : ℝ))).comp_sub_const t (k : ℝ)).congr_of_eventuallyEq hev
      rw [← hev.eq_of_nhds] at hd
      rwa [piecewiseConstVelocity_of_mem_Ioo vs idx ht.1 ht.2]

/-- **Uniqueness for Remark 3.8**: any continuous curve `γ`
with `γ 0 = x` solving `γ'(t) = piecewiseConstVelocity vs t (γ t)` on each open interval
`(k, k + 1)` (`k < m`) satisfies `γ m = sequentialAutonomousFlow vs hvs m hm x`. -/
theorem multistep_flow_eq_piecewise_unique {N : ℕ} (vs : Fin N → E → E) {L : ℝ≥0}
    (hvs : ∀ i, LipschitzWith L (vs i)) :
    ∀ (m : ℕ) (hm : m ≤ N) (x : E) (γ : ℝ → E),
      Continuous γ → γ 0 = x →
      (∀ k < m, ∀ t ∈ Ioo (k : ℝ) ((k : ℝ) + 1),
        HasDerivAt γ (piecewiseConstVelocity vs t (γ t)) t) →
      γ m = sequentialAutonomousFlow vs hvs m hm x
  | 0, _, _, _, _, hγ₀, _ => by simpa using hγ₀
  | m + 1, hm, x, γ, hγ_cont, hγ₀, hγ_deriv => by
    have hm' : m ≤ N := by omega
    have hγ_m : γ m = sequentialAutonomousFlow vs hvs m hm' x :=
      multistep_flow_eq_piecewise_unique vs hvs m hm' x γ hγ_cont hγ₀
        (fun k hk ↦ hγ_deriv k (Nat.lt_succ_of_lt hk))
    let idx : Fin N := ⟨m, by omega⟩
    let y₀ := sequentialAutonomousFlow vs hvs m hm' x
    let g : ℝ → E := fun t ↦ ODE.globalSolution (vs idx) (hvs idx) y₀ (t - (m : ℝ))
    have hg_cont : Continuous g := (continuous_iff_continuousAt.mpr fun s ↦
      (ODE.hasDerivAt_globalSolution (vs idx) (hvs idx) y₀ s).continuousAt).comp
      (continuous_id.sub continuous_const)
    have h_le : ∀ ε ∈ Ioo (0 : ℝ) 1,
        dist (γ ((m : ℝ) + 1)) (g ((m : ℝ) + 1)) ≤
          dist (γ ((m : ℝ) + ε)) (g ((m : ℝ) + ε)) * Real.exp L := fun ε hε ↦
      (dist_le_of_trajectories_ODE (v := fun _ ↦ vs idx) (K := L)
        (f := γ) (g := g) (a := (m : ℝ) + ε) (b := (m : ℝ) + 1)
        (δ := dist (γ ((m : ℝ) + ε)) (g ((m : ℝ) + ε))) (fun _ ↦ hvs idx) hγ_cont.continuousOn
        (fun t ht ↦ by
          have ht' : t ∈ Ioo (m : ℝ) ((m : ℝ) + 1) := ⟨by linarith [hε.1, ht.1], ht.2⟩
          have hd := hγ_deriv m (Nat.lt_succ_self m) t ht'
          rw [piecewiseConstVelocity_of_mem_Ioo vs idx ht'.1 ht'.2] at hd
          exact hd.hasDerivWithinAt)
        hg_cont.continuousOn (fun t _ ↦ ((ODE.hasDerivAt_globalSolution (vs idx) (hvs idx) y₀
          (t - (m : ℝ))).comp_sub_const t (m : ℝ)).hasDerivWithinAt)
        le_rfl ((m : ℝ) + 1) ⟨by linarith [hε.2], le_rfl⟩).trans
        (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_of_le_one_right L.coe_nonneg (by linarith [hε.1])))
          dist_nonneg)
    have hend : γ ((m + 1 : ℕ) : ℝ) = g ((m : ℝ) + 1) := by
      have h0 : dist (γ ((m : ℝ) + 0)) (g ((m : ℝ) + 0)) * Real.exp L = 0 := by
        simp [g, hγ_m, y₀]
      have htend : Tendsto
          (fun ε : ℝ ↦ dist (γ ((m : ℝ) + ε)) (g ((m : ℝ) + ε)) * Real.exp L) (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous fun ε : ℝ ↦
            dist (γ ((m : ℝ) + ε)) (g ((m : ℝ) + ε)) * Real.exp L :=
          ((hγ_cont.comp (continuous_const.add continuous_id)).dist
            (hg_cont.comp (continuous_const.add continuous_id))).mul_const (Real.exp L)
        simpa only [h0] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      have hdist0 : dist (γ ((m : ℝ) + 1)) (g ((m : ℝ) + 1)) ≤ 0 :=
        ge_of_tendsto htend (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun ε hε ↦ h_le ε hε)
      push_cast
      exact dist_le_zero.mp hdist0
    rw [hend]; simp [g, y₀, idx]

/-- Sequential backward transport maps `φ_{k+1}(x) = φ_k(ODE.globalSolution (vs k) (hvs k) x (-1))`
(Remark 3.8 / `\label{sec:remark-time-dependency}`). -/
@[expose]
def sequentialTransportSol {N : ℕ} (vs : Fin N → E → E) {L : ℝ≥0}
    (hvs : ∀ i, LipschitzWith L (vs i)) (φ₀ : E → ℝ) : (m : ℕ) → m ≤ N → E → ℝ
  | 0, _, x => φ₀ x
  | m + 1, hm, x =>
    sequentialTransportSol vs hvs φ₀ m (by omega)
      (ODE.globalSolution (vs ⟨m, by omega⟩) (hvs ⟨m, by omega⟩) x (-1))

@[simp, grind =]
theorem sequentialTransportSol_zero {N : ℕ} (vs : Fin N → E → E) {L : ℝ≥0}
    (hvs : ∀ i, LipschitzWith L (vs i)) (φ₀ : E → ℝ) (hm : 0 ≤ N) (x : E) :
    sequentialTransportSol vs hvs φ₀ 0 hm x = φ₀ x := rfl

@[simp]
theorem sequentialTransportSol_succ {N : ℕ} (vs : Fin N → E → E) {L : ℝ≥0}
    (hvs : ∀ i, LipschitzWith L (vs i)) (φ₀ : E → ℝ) (m : ℕ) (hm : m + 1 ≤ N) (x : E) :
    sequentialTransportSol vs hvs φ₀ (m + 1) hm x =
      sequentialTransportSol vs hvs φ₀ m (by omega)
        (ODE.globalSolution (vs ⟨m, by omega⟩) (hvs ⟨m, by omega⟩) x (-1)) := rfl

/-- Representation of `sequentialTransportSol` via `sequentialBackwardFlow`:
`sequentialTransportSol vs hvs φ₀ m hm x = φ₀ (sequentialBackwardFlow vs hvs m hm x)`. -/
theorem sequentialTransportSol_eq_comp {N : ℕ} (vs : Fin N → E → E) {L : ℝ≥0}
    (hvs : ∀ i, LipschitzWith L (vs i)) (φ₀ : E → ℝ) :
    ∀ (m : ℕ) (hm : m ≤ N) (x : E),
      sequentialTransportSol vs hvs φ₀ m hm x = φ₀ (sequentialBackwardFlow vs hvs m hm x)
  | 0, _, _ => rfl
  | m + 1, hm, x => by
    simp only [sequentialTransportSol_succ, sequentialBackwardFlow_succ]
    exact sequentialTransportSol_eq_comp vs hvs φ₀ m (by omega) _

/-- Along `sequentialAutonomousFlow`, `sequentialTransportSol` is constant:
`φ_m(sequentialAutonomousFlow vs hvs m hm x) = φ₀ x`. -/
theorem multistep_transportSol_eq {N : ℕ} (vs : Fin N → E → E) {L : ℝ≥0}
    (hvs : ∀ i, LipschitzWith L (vs i)) (φ₀ : E → ℝ) :
    ∀ (m : ℕ) (hm : m ≤ N) (x : E),
      sequentialTransportSol vs hvs φ₀ m hm
        (sequentialAutonomousFlow vs hvs m hm x) = φ₀ x := fun m hm x ↦ by
  rw [sequentialTransportSol_eq_comp, sequentialBackwardFlow_comp_sequentialAutonomousFlow]

end MultiStepEquivalence

section ConcreteWitnesses

/-- **Counterexample for the minus-sign PDE in Eq. (3.12)**: for any constant nonzero velocity
`v _ _ = c` (`c ≠ 0`), the backward characteristic map `X(y, s) = y - s * c` satisfies the
corrected plus-sign transport PDE `∂_s X(x, t) + ∂_x X(x, t) * c = 0`
(`lemma_2_1_transport_pde`) while violating the minus-sign PDE `∂_s X(x, t) - ∂_x X(x, t) * c = 0`
printed in Eq. (3.12) (yielding `-2 * c ≠ 0`). -/
theorem backwardFlow_pde_counterexample {c : ℝ} (hc : c ≠ 0) (x t : ℝ) :
    let X : ℝ → ℝ → ℝ := fun y s ↦ y - s * c
    deriv (fun s ↦ X x s) t + deriv (fun y ↦ X y t) x * c = 0 ∧
      deriv (fun s ↦ X x s) t - deriv (fun y ↦ X y t) x * c ≠ 0 := by
  dsimp only
  have hdt : HasDerivAt (fun s : ℝ ↦ x - s * c) (-c) t := by
    simpa using ((hasDerivAt_id t).mul_const c).const_sub x
  have hdx : HasDerivAt (fun y : ℝ ↦ y - t * c) 1 x :=
    (hasDerivAt_id x).sub_const (t * c)
  rw [hdt.deriv, hdx.deriv]
  refine ⟨by ring, ?_⟩
  intro h
  apply hc
  linarith

/-- **Counterexample for the minus-sign PDE in Eq. (3.12) under all standing domain hypotheses**:
on the bounded open domain `Ω = Ioo (0 : ℝ) 1` with globally `π`-Lipschitz autonomous velocity
`v _ x = Real.sin (Real.pi * x)` vanishing on `frontier (Ioo 0 1) = {0, 1}`, the backward
characteristic flow `X y s := transportEta v ... y s 0` satisfies the initial condition
`X y 0 = y`, satisfies the corrected plus-sign transport PDE
`∂_s X(1 / 2, 0) + ∂_y X(1 / 2, 0) * v(0, 1 / 2) = 0`, and violates the minus-sign PDE
`∂_s X(1 / 2, 0) - ∂_y X(1 / 2, 0) * v(0, 1 / 2) = 0` printed in Eq. (3.12)
(yielding `-2 ≠ 0`). -/
theorem backwardFlow_pde_counterexample_unitInterval :
    let v : ℝ → ℝ → ℝ := fun _ x ↦ Real.sin (Real.pi * x)
    let L : ℝ≥0 := ⟨Real.pi, Real.pi_pos.le⟩
    let X : ℝ → ℝ → ℝ := fun y s ↦ transportEta v y s 0
    (∀ x, Continuous (fun t ↦ v t x)) ∧
      (∀ t, LipschitzWith L (v t)) ∧
      (∀ t, ∀ y ∈ frontier (Ioo (0 : ℝ) 1), v t y = 0) ∧
      (∀ y, X y 0 = y) ∧
      deriv (fun s ↦ X (1 / 2) s) 0 + deriv (fun y ↦ X y 0) (1 / 2) * v 0 (1 / 2) = 0 ∧
      deriv (fun s ↦ X (1 / 2) s) 0 - deriv (fun y ↦ X y 0) (1 / 2) * v 0 (1 / 2) ≠ 0 := by
  let v₀ : ℝ → ℝ := fun x ↦ Real.sin (Real.pi * x)
  let v : ℝ → ℝ → ℝ := fun _ ↦ v₀
  let L : ℝ≥0 := ⟨Real.pi, Real.pi_pos.le⟩
  have hmul_lip : LipschitzWith L (fun x : ℝ ↦ Real.pi * x) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos Real.pi_pos]
      rfl
  have hv₀_lip : LipschitzWith L v₀ := by
    simpa [v₀, Function.comp_def] using Real.lipschitzWith_sin.comp hmul_lip
  have hv_cont : ∀ x, Continuous (fun t ↦ v t x) := fun _ ↦ continuous_const
  have hv_lip : ∀ t, LipschitzWith L (v t) := fun _ ↦ hv₀_lip
  have hv_bdry : ∀ t, ∀ y ∈ frontier (Ioo (0 : ℝ) 1), v t y = 0 := fun _ y hy ↦ by
    rw [frontier_Ioo (zero_lt_one' ℝ)] at hy
    rcases hy with rfl | rfl <;> simp [v, v₀]
  refine ⟨hv_cont, hv_lip, hv_bdry, ?_⟩
  dsimp only
  have hinit : ∀ y : ℝ, transportEta v y 0 0 = y :=
    fun y ↦ transportEta_self v y 0
  have hdt : HasDerivAt (fun s ↦ transportEta v (1 / 2) s 0) (-v₀ (1 / 2)) 0 :=
    transportEta_autonomous_hasDerivAt_left v₀ hv₀_lip (1 / 2) 0
  have hdx : HasDerivAt (fun y ↦ transportEta v y 0 0) 1 (1 / 2) := by
    have hfun : (fun y : ℝ ↦ transportEta v y 0 0) = id := funext hinit
    rw [hfun]
    exact hasDerivAt_id (1 / 2)
  have hsin : Real.sin (Real.pi * (1 / 2)) = 1 := by
    rw [mul_one_div, Real.sin_pi_div_two]
  refine ⟨hinit, ?_, ?_⟩
  · rw [hdt.deriv, hdx.deriv]
    dsimp only [v₀]
    rw [hsin]
    norm_num
  · rw [hdt.deriv, hdx.deriv]
    dsimp only [v₀]
    rw [hsin]
    norm_num

/-- **Concrete intended-domain witness for `domainFlowEquiv` and `lemma_2_1_biLipschitz`**:
on `Ω = Ioo (0 : ℝ) 1` with `v _ x = Real.sin (Real.pi * x)`, `v` is continuous in time,
Lipschitz in space with constant `π`, and vanishes on `frontier (Ioo 0 1) = {0, 1}`. Hence
`domainFlowEquiv` defines a bi-Lipschitz equivalence on `(0, 1)` that reduces to `Equiv.refl`
at `(0, 0)`, fixes every boundary point `y ∈ frontier (Ioo 0 1)`, and moves the midpoint `1 / 2`
strictly rightward over `[0, 1]` (`1 / 2 < charFlow v 0 1 (1 / 2)`). -/
theorem sinusoidalFlow_biLipschitz_unitInterval (t₀ s : ℝ) :
    let v : ℝ → ℝ → ℝ := fun _ x ↦ Real.sin (Real.pi * x)
    let L : ℝ≥0 := ⟨Real.pi, Real.pi_pos.le⟩
    ∃ (hv_cont : ∀ x, Continuous (fun t ↦ v t x)) (hv_lip : ∀ t, LipschitzWith L (v t))
      (hv_bdry : ∀ t, ∀ y ∈ frontier (Ioo (0 : ℝ) 1), v t y = 0),
      LipschitzWith ⟨Real.exp (L * |s - t₀|), (Real.exp_pos _).le⟩
          (domainFlowEquiv v hv_cont hv_lip isOpen_Ioo hv_bdry t₀ s) ∧
        LipschitzWith ⟨Real.exp (L * |s - t₀|), (Real.exp_pos _).le⟩
          (domainFlowEquiv v hv_cont hv_lip isOpen_Ioo hv_bdry t₀ s).symm ∧
        domainFlowEquiv v hv_cont hv_lip isOpen_Ioo hv_bdry 0 0 =
          Equiv.refl (Ioo (0 : ℝ) 1) ∧
        (∀ y ∈ frontier (Ioo (0 : ℝ) 1), charFlow v t₀ s y = y) ∧
        1 / 2 < charFlow v 0 1 (1 / 2 : ℝ) := by
  let v : ℝ → ℝ → ℝ := fun _ x ↦ Real.sin (Real.pi * x)
  let L : ℝ≥0 := ⟨Real.pi, Real.pi_pos.le⟩
  have hv_cont : ∀ x, Continuous (fun t ↦ v t x) := fun _ ↦ continuous_const
  have hmul_lip : LipschitzWith L (fun x : ℝ ↦ Real.pi * x) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos Real.pi_pos]
      rfl
  have hv_lip : ∀ t, LipschitzWith L (v t) := fun _ ↦ by
    simpa [v, Function.comp_def] using Real.lipschitzWith_sin.comp hmul_lip
  have hv_bdry : ∀ t, ∀ y ∈ frontier (Ioo (0 : ℝ) 1), v t y = 0 := fun _ y hy ↦ by
    rw [frontier_Ioo (zero_lt_one' ℝ)] at hy
    rcases hy with rfl | rfl <;> simp [v]
  refine ⟨hv_cont, hv_lip, hv_bdry, ?_, ?_, ?_, ?_, ?_⟩
  · exact (lemma_2_1_biLipschitz v hv_cont hv_lip isOpen_Ioo hv_bdry t₀ s).1
  · exact (lemma_2_1_biLipschitz v hv_cont hv_lip isOpen_Ioo hv_bdry t₀ s).2
  · exact Equiv.ext fun x ↦ Subtype.ext (charFlow_self v 0 x.1)
  · intro y hy
    exact charFlow_frontier_fixed v hv_lip hv_bdry hy t₀ s
  · let f : ℝ → ℝ := fun u ↦ charFlow v 0 u (1 / 2 : ℝ)
    have hf_mono : StrictMono f := strictMono_of_deriv_pos fun u ↦ by
      have hmem : f u ∈ Ioo (0 : ℝ) 1 :=
        charFlow_mem_of_mem v hv_cont hv_lip isOpen_Ioo hv_bdry
          ⟨by norm_num, by norm_num⟩ 0 u
      have hd : HasDerivAt f (Real.sin (Real.pi * f u)) u :=
        charFlow_hasDerivAt v hv_cont hv_lip 0 u (1 / 2 : ℝ)
      rw [hd.deriv]
      exact Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hmem.1)
        (mul_lt_of_lt_one_right Real.pi_pos hmem.2)
    have hlt := hf_mono (zero_lt_one' ℝ)
    simpa [f] using hlt

/-- **Concrete non-degenerate witness for `lemma_2_1_transport_pde` and
`transportSol_solves_pde`**: on `E = ℝ` with constant unit velocity `v _ _ = 1` and quadratic
initial profile `φa y = y ^ 2`, the backward characteristic is `η(y, s, 0) = y - s`, the
transport solution is `φ(x, t) = (x - t) ^ 2`, and every hypothesis and conclusion of
`lemma_2_1_transport_pde` and `transportSol_solves_pde` is satisfied with derivatives
`∂_t φ(x, t) = -2 * (x - t)` and `∂_x φ(x, t) = 2 * (x - t)`. -/
theorem transportSol_solves_pde_witness (x t : ℝ) :
    let v : ℝ → ℝ → ℝ := fun _ _ ↦ (1 : ℝ)
    let φa : ℝ → ℝ := fun y ↦ y ^ 2
    ∃ (Dη : ℝ × ℝ →L[ℝ] ℝ) (Dφa : ℝ →L[ℝ] ℝ),
      (∀ y, Continuous (fun s ↦ v s y)) ∧
      (∀ s, LipschitzWith 0 (v s)) ∧
      HasFDerivAt (fun p : ℝ × ℝ ↦ transportEta v p.1 p.2 0) Dη (x, t) ∧
      HasFDerivAt φa Dφa (transportEta v x t 0) ∧
      (Dη (0, 1) + Dη (v t x, 0) = 0 ∧ transportEta v x 0 0 = x) ∧
      HasDerivAt (fun u ↦ transportSol v φa x u) (Dφa (Dη (0, 1))) t ∧
      HasFDerivAt (fun y ↦ transportSol v φa y t)
        (Dφa.comp (Dη.comp (ContinuousLinearMap.inl ℝ ℝ ℝ))) x ∧
      Dφa (Dη (0, 1)) + Dφa (Dη (v t x, 0)) = 0 ∧
      transportSol v φa x 0 = φa x ∧
      transportSol v φa x t = (x - t) ^ 2 ∧
      Dφa (Dη (0, 1)) = -(2 * (x - t)) ∧
      Dφa (Dη (v t x, 0)) = 2 * (x - t) := by
  dsimp only
  let v : ℝ → ℝ → ℝ := fun _ _ ↦ (1 : ℝ)
  let φa : ℝ → ℝ := fun y ↦ y ^ 2
  have hv_cont : ∀ y, Continuous (fun s ↦ v s y) := fun _ ↦ continuous_const
  have hv_lip : ∀ s, LipschitzWith 0 (v s) := fun _ ↦ LipschitzWith.const 1
  have hη_eq : ∀ y s : ℝ, transportEta v y s 0 = y - s := by
    intro y s
    have hγ : ∀ u : ℝ, HasDerivAt (fun r : ℝ ↦ y + (r - s)) (v u (y + (u - s))) u := fun u ↦ by
      simpa [v] using ((hasDerivAt_id u).sub_const s).const_add y
    have h0 : y + (s - s) = y := by ring
    have heq := ODE.eq_timeDependentFlow_of_hasDerivAt hv_lip (α := fun r : ℝ ↦ y + (r - s))
      h0 hγ 0
    simpa [transportEta_def, charFlow_def, sub_eq_add_neg] using heq.symm
  have hη_fun : (fun p : ℝ × ℝ ↦ transportEta v p.1 p.2 0) = fun p : ℝ × ℝ ↦ p.1 - p.2 :=
    funext fun p ↦ hη_eq p.1 p.2
  let Dη : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ
  let Dφa : ℝ →L[ℝ] ℝ := ContinuousLinearMap.toSpanSingleton ℝ (2 * (x - t))
  have hdiff_η : HasFDerivAt (fun p : ℝ × ℝ ↦ transportEta v p.1 p.2 0) Dη (x, t) := by
    rw [hη_fun]
    exact hasFDerivAt_fst.sub hasFDerivAt_snd
  have hdiff_φa : HasFDerivAt φa Dφa (transportEta v x t 0) := by
    rw [hη_eq]
    simpa [φa, Dφa] using (hasDerivAt_pow 2 (x - t)).hasFDerivAt
  have hpde := lemma_2_1_transport_pde v hv_cont hv_lip x t 0 hdiff_η
  have hsol := transportSol_solves_pde v hv_cont hv_lip φa x t hdiff_η hdiff_φa
  refine ⟨Dη, Dφa, hv_cont, hv_lip, hdiff_η, hdiff_φa, hpde,
    hsol.1, hsol.2.1, hsol.2.2.1, hsol.2.2.2, ?_, ?_, ?_⟩
  · rw [transportSol_def, hη_eq]
  · simp [Dφa, Dη]
  · simp [Dφa, Dη]

end ConcreteWitnesses

end Papers.arxiv_2305_03020
