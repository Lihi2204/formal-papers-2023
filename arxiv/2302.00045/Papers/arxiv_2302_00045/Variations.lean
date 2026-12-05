module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Gaby, Xiaojing Ye, Haomin Zhou,
   "Neural Control of Parametric Solutions for High-Dimensional Evolution PDEs",
   arXiv:2302.00045, https://arxiv.org/abs/2302.00045, DOI: https://doi.org/10.1137/23m1549870.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_00045.Architectures

/-!
# Evolution PDE Variations and Boundary-Value Generalizations

Formalization of the four Section 5 structural generalizations from `arXiv:2302.00045`:
non-autonomous state augmentation, second-order-in-time system reduction, causal history-path
lifting, and inhomogeneous boundary-value ansätze.

## Main declarations

- **Non-autonomous state augmentation**: `nonAutoAugmentedOp`, `nonAutonomous_augmented_iff`,
  `nonAutonomous_augmented_Ioo_iff`.
- **Second-order-in-time system reduction**: `secondOrderSystemOp`,
  `hasDerivAt_secondOrderSystem_iff`, `secondOrder_in_time_system_iff`.
- **History-dependent causal path lifting**: `stoppedHistory`, `IsCausalPathOp`,
  `causal_history_lifting_iff`, `exists_isCausalPathOp_and_not`.
- **Inhomogeneous boundary-value ansatz**: `inhomogBdryAnsatz`, `inhomogBdryAnsatz_eq_on_frontier`,
  `inhomogBdryAnsatz_matches_boundary_on_frontier`, `contDiff_inhomogBdryAnsatz`.

## Source correspondence

From `main.tex` (`arXiv:2302.00045`):
- Section 5 (`\label{sec:variation}`, `\eqref{eq:nonauto-auto}`, `\eqref{eq:wave}`, lines
  1548–1595): `nonAutoAugmentedOp`, `nonAutonomous_augmented_iff`,
  `nonAutonomous_augmented_Ioo_iff`, `secondOrderSystemOp`, `secondOrder_in_time_system_iff`,
  `stoppedHistory`, `IsCausalPathOp`, `causal_history_lifting_iff`, `inhomogBdryAnsatz`,
  `inhomogBdryAnsatz_eq_on_frontier`, `inhomogBdryAnsatz_matches_boundary_on_frontier`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2302_00045

open Filter Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ContDiff Topology

/-! ### 5. Variations and Generalizations (Section 5) -/

section Variations
private lemma hasDerivAt_prod_iff {f g : ℝ → ℝ} {a b t : ℝ} :
    HasDerivAt (fun s ↦ (f s, g s)) (a, b) t ↔ HasDerivAt f a t ∧ HasDerivAt g b t :=
  ⟨fun h ↦ ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h,
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h⟩,
    fun ⟨hf, hg⟩ ↦ hf.prodMk hg⟩

/-- Autonomous state-augmented operator `(τ, u) ↦ (1, F_τ(u))` lifting `F : ℝ → (X → ℝ) → X → ℝ`.
-/
def nonAutoAugmentedOp {X : Type*} (F : ℝ → (X → ℝ) → X → ℝ)
    (u_tilde : ℝ × (X → ℝ)) : ℝ × (X → ℝ) := (1, F u_tilde.1 u_tilde.2)

theorem nonAutoAugmentedOp_def {X : Type*} (F : ℝ → (X → ℝ) → X → ℝ) :
    nonAutoAugmentedOp F = fun u_tilde ↦ (1, F u_tilde.1 u_tilde.2) := rfl

@[simp, grind =] theorem nonAutoAugmentedOp_fst {X : Type*} (F : ℝ → (X → ℝ) → X → ℝ)
    (u_tilde : ℝ × (X → ℝ)) : (nonAutoAugmentedOp F u_tilde).1 = 1 := rfl

@[simp, grind =] theorem nonAutoAugmentedOp_snd {X : Type*} (F : ℝ → (X → ℝ) → X → ℝ)
    (u_tilde : ℝ × (X → ℝ)) : (nonAutoAugmentedOp F u_tilde).2 = F u_tilde.1 u_tilde.2 := rfl

/-- **Global non-autonomous state-augmentation equivalence**: on a nonempty spatial carrier `X`,
`τ(0) = 0` and `∂_t (τ(t), u(t, x)) = (1, F_{τ(t)}(u(t))(x))` hold for all `(t, x)` iff `τ(t) = t`
and `∂_t u(t, x) = F_t(u(t))(x)` hold for all `(t, x)`. -/
theorem nonAutonomous_augmented_iff {X : Type*} [Nonempty X]
    (F : ℝ → (X → ℝ) → X → ℝ) (τ : ℝ → ℝ) (u : ℝ → X → ℝ) :
    (τ 0 = 0 ∧ ∀ (t : ℝ) (x : X),
        HasDerivAt (fun s ↦ (τ s, u s x))
          ((nonAutoAugmentedOp F (τ t, u t)).1, (nonAutoAugmentedOp F (τ t, u t)).2 x) t) ↔
      ((∀ t : ℝ, τ t = t) ∧ ∀ (t : ℝ) (x : X), HasDerivAt (fun s ↦ u s x) (F t (u t) x) t) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›; constructor
  · rintro ⟨hτ0, haug⟩
    have hτ_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ τ s - s) 0 t := fun t ↦ by
      simpa only [nonAutoAugmentedOp_fst, id_eq, sub_self] using
        ((hasDerivAt_prod_iff.mp (haug t x₀)).1).fun_sub (hasDerivAt_id t)
    have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hτ_deriv t).differentiableAt)
      (fun t ↦ (hτ_deriv t).deriv)
    have hτ_id : ∀ t : ℝ, τ t = t := fun t ↦ by
      have h := hconst t 0; rw [hτ0, sub_zero] at h; exact sub_eq_zero.mp h
    refine ⟨hτ_id, fun t x ↦ ?_⟩
    have hu := (hasDerivAt_prod_iff.mp (haug t x)).2; rwa [nonAutoAugmentedOp_snd, hτ_id t] at hu
  · rintro ⟨hτ_id, hpde⟩
    refine ⟨hτ_id 0, fun t x ↦ hasDerivAt_prod_iff.mpr ⟨?_, ?_⟩⟩
    · rw [funext hτ_id, nonAutoAugmentedOp_fst]; exact hasDerivAt_id t
    · rw [nonAutoAugmentedOp_snd, hτ_id t]; exact hpde t x

/-- **Finite-horizon `(0, T) × Ω` non-autonomous state-augmentation equivalence** (`0 ≤ T`) under
continuity of `τ` on `[0, T]`. -/
theorem nonAutonomous_augmented_Ioo_iff {X : Type*} {Ω : Set X} {T : ℝ} (hT : 0 ≤ T)
    (hΩ : Ω.Nonempty) (F : ℝ → (X → ℝ) → X → ℝ) {τ : ℝ → ℝ}
    (hτ_cont : ContinuousOn τ (Icc 0 T)) (u : ℝ → X → ℝ) :
    (τ 0 = 0 ∧ ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
        HasDerivAt (fun s ↦ (τ s, u s x))
          ((nonAutoAugmentedOp F (τ t, u t)).1, (nonAutoAugmentedOp F (τ t, u t)).2 x) t) ↔
      ((∀ t ∈ Icc 0 T, τ t = t) ∧
        ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, HasDerivAt (fun s ↦ u s x) (F t (u t) x) t) := by
  obtain ⟨x₀, hx₀⟩ := hΩ; constructor
  · rintro ⟨hτ0, haug⟩
    have hτ_id : ∀ t ∈ Icc 0 T, τ t = t := fun t ht ↦ by
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · exact hτ0
      · obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope τ (fun _ ↦ (1 : ℝ)) ht_pos
          (hτ_cont.mono (Icc_subset_Icc_right ht.2)) fun s hs ↦
            (hasDerivAt_prod_iff.mp (haug s ⟨hs.1, hs.2.trans_le ht.2⟩ x₀ hx₀)).1
        rw [hτ0, sub_zero, sub_zero, eq_div_iff ht_pos.ne', one_mul] at hslope; exact hslope.symm
    refine ⟨hτ_id, fun t ht x hx ↦ ?_⟩
    have hu := (hasDerivAt_prod_iff.mp (haug t ht x hx)).2
    rwa [nonAutoAugmentedOp_snd, hτ_id t ⟨ht.1.le, ht.2.le⟩] at hu
  · rintro ⟨hτ_id, hpde⟩
    refine ⟨hτ_id 0 ⟨le_rfl, hT⟩, fun t ht x hx ↦ hasDerivAt_prod_iff.mpr ⟨?_, ?_⟩⟩
    · rw [nonAutoAugmentedOp_fst]
      have hev : τ =ᶠ[𝓝 t] id := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs; exact hτ_id s ⟨hs.1.le, hs.2.le⟩
      exact (hasDerivAt_id t).congr_of_eventuallyEq hev
    · rw [nonAutoAugmentedOp_snd, hτ_id t ⟨ht.1.le, ht.2.le⟩]; exact hpde t ht x hx

/-- First-order phase-space operator `(u, v) ↦ (v, F(u))` associated with `∂_{tt} u = F(u)`. -/
def secondOrderSystemOp {X : Type*} (F : (X → ℝ) → X → ℝ)
    (uv : (X → ℝ) × (X → ℝ)) : (X → ℝ) × (X → ℝ) := (uv.2, F uv.1)

theorem secondOrderSystemOp_def {X : Type*} (F : (X → ℝ) → X → ℝ) :
    secondOrderSystemOp F = fun uv ↦ (uv.2, F uv.1) := rfl

@[simp, grind =] theorem secondOrderSystemOp_fst {X : Type*} (F : (X → ℝ) → X → ℝ)
    (uv : (X → ℝ) × (X → ℝ)) : (secondOrderSystemOp F uv).1 = uv.2 := rfl

@[simp, grind =] theorem secondOrderSystemOp_snd {X : Type*} (F : (X → ℝ) → X → ℝ)
    (uv : (X → ℝ) × (X → ℝ)) : (secondOrderSystemOp F uv).2 = F uv.1 := rfl

/-- Pointwise equivalence `∂_t (u(t, x), v(t, x)) = (v(t, x), F(u(t))(x))` iff
`∂_t u(t, x) = v(t, x)` and `∂_t v(t, x) = F(u(t))(x)`. -/
theorem hasDerivAt_secondOrderSystem_iff {X : Type*} (F : (X → ℝ) → X → ℝ)
    (u v : ℝ → X → ℝ) (t : ℝ) (x : X) :
    HasDerivAt (fun s ↦ (u s x, v s x))
        ((secondOrderSystemOp F (u t, v t)).1 x, (secondOrderSystemOp F (u t, v t)).2 x) t ↔
      HasDerivAt (fun s ↦ u s x) (v t x) t ∧ HasDerivAt (fun s ↦ v s x) (F (u t) x) t :=
  hasDerivAt_prod_iff

/-- **Second-order-in-time PDE first-order system equivalence** on any open time set `I` and
spatial set `Ω`: `∂_{tt} u(t, x) = F(u(t))(x)` holds on `I × Ω` iff there exists an auxiliary
velocity field `v` solving `∂_t (u, v) = (v, F(u))` on `I × Ω`. -/
theorem secondOrder_in_time_system_iff {X : Type*} {I : Set ℝ} (hI : IsOpen I) (Ω : Set X)
    (F : (X → ℝ) → X → ℝ) (u : ℝ → X → ℝ) :
    (∃ v : ℝ → X → ℝ, ∀ t ∈ I, ∀ x ∈ Ω,
        HasDerivAt (fun s ↦ (u s x, v s x))
          ((secondOrderSystemOp F (u t, v t)).1 x, (secondOrderSystemOp F (u t, v t)).2 x) t) ↔
      ∀ t ∈ I, ∀ x ∈ Ω,
        DifferentiableAt ℝ (fun s ↦ u s x) t ∧
          HasDerivAt (deriv (fun s ↦ u s x)) (F (u t) x) t := by
  constructor
  · rintro ⟨v, hv⟩ t ht x hx
    have hsys := fun s hs ↦ (hasDerivAt_secondOrderSystem_iff F u v s x).mp (hv s hs x hx)
    refine ⟨(hsys t ht).1.differentiableAt, ?_⟩
    have hev : deriv (fun τ ↦ u τ x) =ᶠ[𝓝 t] fun s ↦ v s x := by
      filter_upwards [hI.mem_nhds ht] with s hs; exact (hsys s hs).1.deriv
    exact (hsys t ht).2.congr_of_eventuallyEq hev
  · intro h2
    let v : ℝ → X → ℝ := fun t x ↦ deriv (fun s ↦ u s x) t
    exact ⟨v, fun t ht x hx ↦ (hasDerivAt_secondOrderSystem_iff F u v t x).mpr
      ⟨(h2 t ht x hx).1.hasDerivAt, (h2 t ht x hx).2⟩⟩

/-- Stopped history trajectory `stoppedHistory u t s = u (min s t)` recording the path of `u` up to
time `t`. -/
def stoppedHistory {Y : Type*} (u : ℝ → Y) (t s : ℝ) : Y := u (min s t)

theorem stoppedHistory_def {Y : Type*} (u : ℝ → Y) : stoppedHistory u = fun t s ↦ u (min s t) := rfl

@[simp, grind =] theorem stoppedHistory_apply {Y : Type*} (u : ℝ → Y) (t s : ℝ) :
    stoppedHistory u t s = u (min s t) := rfl

/-- For `s ≤ t`, `stoppedHistory u t s` equals the historical value `u s`. -/
theorem stoppedHistory_of_le {Y : Type*} (u : ℝ → Y) {t s : ℝ} (hs : s ≤ t) :
    stoppedHistory u t s = u s := by rw [stoppedHistory_apply, min_eq_left hs]

/-- For `t ≤ s`, `stoppedHistory u t s` freezes at the current value `u t`. -/
theorem stoppedHistory_of_ge {Y : Type*} (u : ℝ → Y) {t s : ℝ} (ht : t ≤ s) :
    stoppedHistory u t s = u t := by rw [stoppedHistory_apply, min_eq_right ht]

@[grind =] theorem stoppedHistory_self {Y : Type*} (u : ℝ → Y) (t : ℝ) :
    stoppedHistory u t t = u t := by rw [stoppedHistory_apply, min_self]

/-- Past-freezing evolution law of `stoppedHistory`: for `s < t`, `∂_t (H_u(t, s)(x)) = 0`. -/
theorem hasDerivAt_stoppedHistory_of_lt {X : Type*} (u : ℝ → X → ℝ) {s t : ℝ} (hst : s < t)
    (x : X) : HasDerivAt (fun τ ↦ stoppedHistory u τ s x) 0 t := by
  have hev : (fun τ ↦ stoppedHistory u τ s x) =ᶠ[𝓝 t] fun _ ↦ u s x := by
    filter_upwards [Ioi_mem_nhds hst] with τ hτ; exact congrFun (stoppedHistory_of_le u hτ.le) x
  exact (hasDerivAt_const t (u s x)).congr_of_eventuallyEq hev

/-- Causality predicate on a path-dependent operator `G`: at time `t`, `G t u` depends only on the
restriction of `u` to `(-∞, t]`. -/
def IsCausalPathOp {X : Type*} (G : ℝ → (ℝ → X → ℝ) → X → ℝ) : Prop :=
  ∀ (t : ℝ) (u₁ u₂ : ℝ → X → ℝ), (∀ s ≤ t, u₁ s = u₂ s) → G t u₁ = G t u₂

theorem isCausalPathOp_def {X : Type*} (G : ℝ → (ℝ → X → ℝ) → X → ℝ) : IsCausalPathOp G =
    ∀ (t : ℝ) (u₁ u₂ : ℝ → X → ℝ), (∀ s ≤ t, u₁ s = u₂ s) → G t u₁ = G t u₂ := rfl

@[simp, grind =] theorem isCausalPathOp_iff {X : Type*} {G : ℝ → (ℝ → X → ℝ) → X → ℝ} :
    IsCausalPathOp G ↔
      ∀ (t : ℝ) (u₁ u₂ : ℝ → X → ℝ), (∀ s ≤ t, u₁ s = u₂ s) → G t u₁ = G t u₂ := Iff.rfl

/-- Every causal path operator factors at time `t` through `stoppedHistory u t`. -/
theorem IsCausalPathOp.apply_stoppedHistory {X : Type*} {G : ℝ → (ℝ → X → ℝ) → X → ℝ}
    (hG : IsCausalPathOp G) (t : ℝ) (u : ℝ → X → ℝ) : G t (stoppedHistory u t) = G t u :=
  hG t (stoppedHistory u t) u fun _ hs ↦ stoppedHistory_of_le u hs

/-- **History-dependent trajectory lifting equivalence**: for any causal path operator `G`, solving
`∂_t u(t, x) = G_t(u)(x)` is equivalent to solving the lifted trajectory equation with auxiliary
path variable `H(t) = stoppedHistory u t` satisfying `∂_t (H(t, s)(x)) = 0` for `s < t`. -/
theorem causal_history_lifting_iff {X : Type*} {G : ℝ → (ℝ → X → ℝ) → X → ℝ}
    (hG : IsCausalPathOp G) (Ω : Set X) (T : ℝ) (u : ℝ → X → ℝ) :
    (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, HasDerivAt (fun τ ↦ u τ x) (G t u x) t) ↔
      ∃ H : ℝ → ℝ → X → ℝ,
        (∀ t : ℝ, H t = stoppedHistory u t) ∧
        (∀ t ∈ Ioo 0 T, ∀ s < t, ∀ x ∈ Ω, HasDerivAt (fun τ ↦ H τ s x) 0 t) ∧
        ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, HasDerivAt (fun τ ↦ u τ x) (G t (H t) x) t := by
  constructor
  · intro hpde
    refine ⟨stoppedHistory u, fun _ ↦ rfl,
      fun t _ s hst x _ ↦ hasDerivAt_stoppedHistory_of_lt u hst x, fun t ht x hx ↦ ?_⟩
    rw [hG.apply_stoppedHistory t u]; exact hpde t ht x hx
  · rintro ⟨H, hH, _, hpde⟩ t ht x hx
    have h := hpde t ht x hx; rwa [hH t, hG.apply_stoppedHistory t u] at h

/-- Non-vacuity and non-tautology witness for `IsCausalPathOp` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_isCausalPathOp_and_not :
    ∃ G_pos G_neg : ℝ → (ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ,
      IsCausalPathOp G_pos ∧ ¬ IsCausalPathOp G_neg := by
  refine ⟨fun t u x ↦ u (t - 1) x, fun t u x ↦ u (t + 1) x, ?_, ?_⟩
  · intro t u₁ u₂ h; dsimp only; rw [h (t - 1) (by linarith)]
  · intro hbad
    have h := congrFun (hbad 0 (fun _ _ ↦ 0) (fun s _ ↦ if s ≤ 0 then 0 else 1)
      (fun s hs ↦ by simp [hs])) 0
    norm_num at h

/-- Split-parameter inhomogeneous Dirichlet boundary ansatz
`inhomogBdryAnsatz α φ ψ (η, ζ) x = φ η x + α x * ψ ζ x`. -/
def inhomogBdryAnsatz {P₁ P₂ X : Type*} (α : X → ℝ) (φ : P₁ → X → ℝ)
    (ψ : P₂ → X → ℝ) (θ : P₁ × P₂) (x : X) : ℝ := φ θ.1 x + α x * ψ θ.2 x

theorem inhomogBdryAnsatz_def {P₁ P₂ X : Type*} (α : X → ℝ) (φ : P₁ → X → ℝ) (ψ : P₂ → X → ℝ) :
    inhomogBdryAnsatz α φ ψ = fun θ x ↦ φ θ.1 x + α x * ψ θ.2 x := rfl

@[simp, grind =] theorem inhomogBdryAnsatz_apply {P₁ P₂ X : Type*} (α : X → ℝ) (φ : P₁ → X → ℝ)
    (ψ : P₂ → X → ℝ) (θ : P₁ × P₂) (x : X) :
    inhomogBdryAnsatz α φ ψ θ x = φ θ.1 x + α x * ψ θ.2 x := rfl

/-- When `φ` vanishes identically, `inhomogBdryAnsatz` reduces to `zeroBdryDistanceAnsatz`. -/
@[grind =] theorem inhomogBdryAnsatz_zero_left {P₁ P₂ X : Type*} (α : X → ℝ)
    (ψ : P₂ → X → ℝ) (θ : P₁ × P₂) (x : X) :
    inhomogBdryAnsatz α (fun _ _ ↦ 0) ψ θ x = zeroBdryDistanceAnsatz α ψ θ.2 x := by
  simp [inhomogBdryAnsatz_apply, zeroBdryDistanceAnsatz_apply]

/-- **Inhomogeneous Dirichlet boundary trace identity**: whenever `α = 0` on `frontier Ω`,
`inhomogBdryAnsatz α φ ψ θ x = φ θ.1 x` on `frontier Ω` with zero interference from `ψ θ.2`. -/
theorem inhomogBdryAnsatz_eq_on_frontier {P₁ P₂ X : Type*} [TopologicalSpace X]
    {Ω : Set X} {α : X → ℝ} (hα : ∀ x ∈ frontier Ω, α x = 0)
    (φ : P₁ → X → ℝ) (ψ : P₂ → X → ℝ) (θ : P₁ × P₂) {x : X} (hx : x ∈ frontier Ω) :
    inhomogBdryAnsatz α φ ψ θ x = φ θ.1 x := by
  rw [inhomogBdryAnsatz_apply, hα x hx, zero_mul, add_zero]

/-- If `φ η` matches `φ_bdy` on `frontier Ω`, then `inhomogBdryAnsatz α φ ψ (η, ζ)` matches
`φ_bdy` on `frontier Ω` for **every** interior parameter `ζ : P₂`. -/
theorem inhomogBdryAnsatz_matches_boundary_on_frontier {P₁ P₂ X : Type*} [TopologicalSpace X]
    {Ω : Set X} {α : X → ℝ} (hα : ∀ x ∈ frontier Ω, α x = 0)
    {φ : P₁ → X → ℝ} (ψ : P₂ → X → ℝ) {η : P₁} {φ_bdy : X → ℝ}
    (hφ : ∀ x ∈ frontier Ω, φ η x = φ_bdy x) (ζ : P₂) {x : X} (hx : x ∈ frontier Ω) :
    inhomogBdryAnsatz α φ ψ (η, ζ) x = φ_bdy x := by
  rw [inhomogBdryAnsatz_eq_on_frontier hα φ ψ (η, ζ) hx, hφ x hx]

/-- Spatial `ContDiff ℝ k` smoothness of `inhomogBdryAnsatz α φ ψ θ`. -/
theorem contDiff_inhomogBdryAnsatz {P₁ P₂ E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : WithTop ℕ∞} {α : E → ℝ} {φ : P₁ → E → ℝ} {ψ : P₂ → E → ℝ} {θ : P₁ × P₂}
    (hα : ContDiff ℝ k α) (hφ : ContDiff ℝ k (φ θ.1)) (hψ : ContDiff ℝ k (ψ θ.2)) :
    ContDiff ℝ k (inhomogBdryAnsatz α φ ψ θ) := hφ.add (hα.mul hψ)
end Variations


end Papers.arxiv_2302_00045

end
