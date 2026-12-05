module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Chern, Sadashige Ishida, "Area
   formula for spherical polygons via prequantization", arXiv:2303.14555,
   https://arxiv.org/abs/2303.14555, DOI: https://doi.org/10.1137/23m1565255. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Path
public import TauCeti.Geometry.Manifold.TwoForm.Basic

import TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-!
# Prequantum Circle Bundles

This file formalizes smooth principal circle bundles, fundamental vertical vector fields,
`Circle`-connection `1`-forms, horizontal curves, and prequantum circle bundles from Section 2.1 of
Albert Chern and Sadashige Ishida, *Area formula for spherical polygons via prequantization*
(`arXiv:2303.14555`), on smooth manifolds with corners and bundled smooth differential forms.

A smooth principal circle bundle `π : Q → B` is modeled on smooth manifolds `(IQ, Q)` and `(IB, B)`
equipped with an explicit `Circle`-action `act : MulAction Circle Q` whose action map is jointly
smooth, free, and transitive on each `π`-fiber, covered by smooth local sections whose unique fiber
division maps into `Circle` are smooth (yielding smooth `Circle`-equivariant local
trivializations). Taking `act` as an explicit `MulAction Circle Q` structure parameter rather than
a typeclass permits instantiating distinct `Circle`-actions directly on canonical ambient manifolds
such as `Metric.sphere (0 : ℍ[ℝ]) 1` and `Matrix.specialOrthogonalGroup (Fin 3) ℝ` without orphan
global instances. A prequantum bundle over `(B, β)` equips `Q` with a smooth `1`-form `α` whose
exterior derivative equals `π^* β` and such that `c • α` is a `Circle`-connection `1`-form for some
scalar `c : ℝ`.

## Main declarations

- **Smooth principal circle bundles & equivariant local trivializations**:
  - `Papers.arxiv_2303_14555.IsSmoothPrincipalCircleBundle`,
    `Papers.arxiv_2303_14555.isSmoothPrincipalCircleBundle_iff`,
    `Papers.arxiv_2303_14555.IsSmoothPrincipalCircleBundle.surjective`,
    `Papers.arxiv_2303_14555.IsSmoothPrincipalCircleBundle.existsUnique_smul_eq`,
    `Papers.arxiv_2303_14555.IsSmoothPrincipalCircleBundle.contMDiff_smul_comp`,
    `Papers.arxiv_2303_14555.IsSmoothPrincipalCircleBundle.divMap`,
    `Papers.arxiv_2303_14555.IsSmoothPrincipalCircleBundle.localTrivialization`.
- **Fundamental vertical field, connection `1`-forms, horizontal curves & prequantum bundles**:
  - `Papers.arxiv_2303_14555.circleFundamentalField`,
    `Papers.arxiv_2303_14555.curveVelocity_circleExp_smul`,
    `Papers.arxiv_2303_14555.contMDiff_circleExp_smul`,
    `Papers.arxiv_2303_14555.IsCircleConnectionOneForm`,
    `Papers.arxiv_2303_14555.IsCircleConnectionOneForm.smul_ne_zero`,
    `Papers.arxiv_2303_14555.IsCircleConnectionOneForm.pathIntegral_circleExp_smul`,
    `Papers.arxiv_2303_14555.IsCircleConnectionOneForm.pathIntegral_circleExp_comp_smul`,
    `Papers.arxiv_2303_14555.IsCircleConnectionOneForm.pathIntegral_of_smul`,
    `Papers.arxiv_2303_14555.IsHorizontalCurve`,
    `Papers.arxiv_2303_14555.IsHorizontalCurve.pathIntegral_eq_zero`,
    `Papers.arxiv_2303_14555.IsPrequantumBundle`,
    `Papers.arxiv_2303_14555.isPrequantumBundle_iff`,
    `Papers.arxiv_2303_14555.IsPrequantumBundle.exists_ne_zero_connection_smul`.

## Source correspondence

- Definition of prequantum bundle (`\label{def:PrequantumBundle}`, `main.tex:348–352`):
  `Papers.arxiv_2303_14555.IsSmoothPrincipalCircleBundle`,
  `Papers.arxiv_2303_14555.circleFundamentalField`,
  `Papers.arxiv_2303_14555.IsCircleConnectionOneForm`,
  `Papers.arxiv_2303_14555.IsPrequantumBundle`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_14555

open TauCeti Set TopologicalSpace
open scoped Manifold ContDiff

section ActionHelpers

private theorem act_one_smul {Q : Type*} (act : MulAction Circle Q) (q : Q) :
    act.smul 1 q = q :=
  act.one_smul q

private theorem act_mul_smul {Q : Type*} (act : MulAction Circle Q) (u v : Circle) (q : Q) :
    act.smul (u * v) q = act.smul u (act.smul v q) :=
  act.mul_smul u v q

private theorem act_inv_smul_smul {Q : Type*} (act : MulAction Circle Q) (u : Circle) (q : Q) :
    act.smul u⁻¹ (act.smul u q) = q := by
  rw [← act_mul_smul, inv_mul_cancel, act_one_smul]

end ActionHelpers

/-! ### 1. Smooth principal circle bundles and equivariant local trivializations -/

section PrincipalCircleBundle

variable {EQ HQ Q EB HB B : Type*}
  [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ]
  [TopologicalSpace Q] [ChartedSpace HQ Q]
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  [TopologicalSpace B] [ChartedSpace HB B]

/-- A smooth map `π : Q → B` between smooth manifolds equipped with an explicit `Circle`-action
`act : MulAction Circle Q` is a **smooth principal circle bundle** if the projection and action are
smooth, `π` is `Circle`-invariant with free transitive action on each fiber, `B` is covered by
smooth local sections of `π`, and along every smooth local section the unique fiber division map
into `Circle` is smooth. -/
structure IsSmoothPrincipalCircleBundle
    (IQ : ModelWithCorners ℝ EQ HQ) (IB : ModelWithCorners ℝ EB HB)
    [IsManifold IQ ∞ Q] [IsManifold IB ∞ B] (act : MulAction Circle Q) (π : Q → B) : Prop where
  /-- The bundle projection `π : Q → B` is smooth. -/
  contMDiff_proj : ContMDiff IQ IB ∞ π
  /-- The `Circle`-action `Circle × Q → Q` is jointly smooth. -/
  contMDiff_smul : ContMDiff ((𝓡 1).prod IQ) IQ ∞ (fun p : Circle × Q ↦ act.smul p.1 p.2)
  /-- The projection `π` is invariant under the `Circle`-action. -/
  proj_smul : ∀ (u : Circle) (q : Q), π (act.smul u q) = π q
  /-- Two points lie in the same fiber of `π` if and only if they lie in the same `Circle`-orbit. -/
  fiber_iff : ∀ q q' : Q, π q = π q' ↔ ∃ u : Circle, act.smul u q = q'
  /-- The `Circle`-action on `Q` is free. -/
  smul_eq_self : ∀ (u : Circle) (q : Q), act.smul u q = q → u = 1
  /-- Every point of `B` admits a smooth local section of `π` on an open neighborhood. -/
  exists_local_section : ∀ x : B, ∃ U : Set B, IsOpen U ∧ x ∈ U ∧
    ∃ s : B → Q, ContMDiffOn IB IQ ∞ s U ∧ ∀ y ∈ U, π (s y) = y
  /-- Along every smooth local section `s` over an open set `U`, the fiber division factor
  carrying `s (π q)` to `q` is smooth on `π ⁻¹' U`. -/
  exists_divMap : ∀ (U : Set B), IsOpen U → ∀ (s : B → Q), ContMDiffOn IB IQ ∞ s U →
    (∀ y ∈ U, π (s y) = y) → ∃ divMap : Q → Circle,
      ContMDiffOn IQ (𝓡 1) ∞ divMap (π ⁻¹' U) ∧
        ∀ q ∈ π ⁻¹' U, act.smul (divMap q) (s (π q)) = q

variable {IQ : ModelWithCorners ℝ EQ HQ} {IB : ModelWithCorners ℝ EB HB}
  [IsManifold IQ ∞ Q] [IsManifold IB ∞ B] {act : MulAction Circle Q} {π : Q → B}

@[grind =]
theorem isSmoothPrincipalCircleBundle_iff :
    IsSmoothPrincipalCircleBundle IQ IB act π ↔
      ContMDiff IQ IB ∞ π ∧
      ContMDiff ((𝓡 1).prod IQ) IQ ∞ (fun p : Circle × Q ↦ act.smul p.1 p.2) ∧
      (∀ (u : Circle) (q : Q), π (act.smul u q) = π q) ∧
      (∀ q q' : Q, π q = π q' ↔ ∃ u : Circle, act.smul u q = q') ∧
      (∀ (u : Circle) (q : Q), act.smul u q = q → u = 1) ∧
      (∀ x : B, ∃ U : Set B, IsOpen U ∧ x ∈ U ∧
        ∃ s : B → Q, ContMDiffOn IB IQ ∞ s U ∧ ∀ y ∈ U, π (s y) = y) ∧
      (∀ (U : Set B), IsOpen U → ∀ (s : B → Q), ContMDiffOn IB IQ ∞ s U →
        (∀ y ∈ U, π (s y) = y) → ∃ divMap : Q → Circle,
          ContMDiffOn IQ (𝓡 1) ∞ divMap (π ⁻¹' U) ∧
            ∀ q ∈ π ⁻¹' U, act.smul (divMap q) (s (π q)) = q) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩⟩

namespace IsSmoothPrincipalCircleBundle

/-- The projection of a smooth principal circle bundle is surjective. -/
theorem surjective (h : IsSmoothPrincipalCircleBundle IQ IB act π) :
    Function.Surjective π := fun x ↦ by
  obtain ⟨U, -, hxU, s, -, hs⟩ := h.exists_local_section x
  exact ⟨s x, hs x hxU⟩

/-- Freeness of the `Circle`-action cancels right orbit points. -/
theorem smul_right_cancel (h : IsSmoothPrincipalCircleBundle IQ IB act π)
    {u₁ u₂ : Circle} (q : Q) (hu : act.smul u₁ q = act.smul u₂ q) : u₁ = u₂ :=
  (inv_mul_eq_one.mp <| h.smul_eq_self (u₂⁻¹ * u₁) q <| by
    rw [act_mul_smul, hu, act_inv_smul_smul]).symm

/-- Orbit points with a fixed base element `q` agree if and only if their `Circle` factors agree. -/
theorem smul_eq_smul_iff (h : IsSmoothPrincipalCircleBundle IQ IB act π)
    {u₁ u₂ : Circle} {q : Q} : act.smul u₁ q = act.smul u₂ q ↔ u₁ = u₂ :=
  ⟨h.smul_right_cancel q, fun hu ↦ hu ▸ rfl⟩

/-- Any two points in the same fiber are related by a unique element of `Circle`. -/
theorem existsUnique_smul_eq (h : IsSmoothPrincipalCircleBundle IQ IB act π)
    {q q' : Q} (hq : π q = π q') : ∃! u : Circle, act.smul u q = q' := by
  obtain ⟨u, hu⟩ := (h.fiber_iff q q').mp hq
  exact ⟨u, hu, fun u' hu' ↦ h.smul_right_cancel q (hu'.trans hu.symm)⟩

/-- Smoothness of the left orbit translation `q ↦ act.smul u q` by a fixed element `u : Circle`. -/
theorem contMDiff_const_smul (h : IsSmoothPrincipalCircleBundle IQ IB act π) (u : Circle) :
    ContMDiff IQ IQ ∞ (fun q : Q ↦ act.smul u q) :=
  h.contMDiff_smul.comp (contMDiff_const.prodMk contMDiff_id)

/-- Smoothness of the fiber orbit map `u ↦ act.smul u q` through a fixed point `q : Q`. -/
theorem contMDiff_smul_right (h : IsSmoothPrincipalCircleBundle IQ IB act π) (q : Q) :
    ContMDiff (𝓡 1) IQ ∞ (fun u : Circle ↦ act.smul u q) :=
  h.contMDiff_smul.comp (contMDiff_id.prodMk contMDiff_const)

/-- `C^k`-smoothness (`k ≤ ∞`) of a gauge-transformed map `x ↦ act.smul (u x) (γ x)`. -/
theorem contMDiff_smul_comp (h : IsSmoothPrincipalCircleBundle IQ IB act π)
    {EX HX X : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
    {IX : ModelWithCorners ℝ EX HX} [TopologicalSpace X] [ChartedSpace HX X]
    {k : ℕ∞ω} {u : X → Circle} {γ : X → Q}
    (hu : ContMDiff IX (𝓡 1) k u) (hγ : ContMDiff IX IQ k γ) (hk : k ≤ ∞ := by simp) :
    ContMDiff IX IQ k (fun x ↦ act.smul (u x) (γ x)) :=
  (h.contMDiff_smul.of_le hk).comp (hu.prodMk hγ)

/-- The smooth fiber division map `Q → Circle` associated with a smooth local section `s` of `π`
over an open subset `U ⊆ B`. -/
def divMap (h : IsSmoothPrincipalCircleBundle IQ IB act π) {U : Set B} (hU : IsOpen U)
    {s : B → Q} (hs : ContMDiffOn IB IQ ∞ s U) (hπs : ∀ y ∈ U, π (s y) = y) : Q → Circle :=
  (h.exists_divMap U hU s hs hπs).choose

/-- Smoothness of `divMap` on the open preimage `π ⁻¹' U`. -/
theorem contMDiffOn_divMap (h : IsSmoothPrincipalCircleBundle IQ IB act π)
    {U : Set B} (hU : IsOpen U)
    {s : B → Q} (hs : ContMDiffOn IB IQ ∞ s U) (hπs : ∀ y ∈ U, π (s y) = y) :
    ContMDiffOn IQ (𝓡 1) ∞ (h.divMap hU hs hπs) (π ⁻¹' U) :=
  (h.exists_divMap U hU s hs hπs).choose_spec.1

@[simp]
theorem divMap_smul_section (h : IsSmoothPrincipalCircleBundle IQ IB act π)
    {U : Set B} (hU : IsOpen U)
    {s : B → Q} (hs : ContMDiffOn IB IQ ∞ s U) (hπs : ∀ y ∈ U, π (s y) = y)
    {q : Q} (hq : q ∈ π ⁻¹' U) : act.smul (h.divMap hU hs hπs q) (s (π q)) = q :=
  (h.exists_divMap U hU s hs hπs).choose_spec.2 q hq

/-- Characterization of `divMap q` on `π ⁻¹' U` by its orbit equation along the section `s`. -/
theorem divMap_eq_iff (h : IsSmoothPrincipalCircleBundle IQ IB act π)
    {U : Set B} (hU : IsOpen U)
    {s : B → Q} (hs : ContMDiffOn IB IQ ∞ s U) (hπs : ∀ y ∈ U, π (s y) = y)
    {q : Q} (hq : q ∈ π ⁻¹' U) {u : Circle} :
    h.divMap hU hs hπs q = u ↔ act.smul u (s (π q)) = q := by
  rw [← h.smul_eq_smul_iff (q := s (π q)), h.divMap_smul_section hU hs hπs hq, eq_comm]

@[simp]
theorem divMap_section (h : IsSmoothPrincipalCircleBundle IQ IB act π)
    {U : Set B} (hU : IsOpen U)
    {s : B → Q} (hs : ContMDiffOn IB IQ ∞ s U) (hπs : ∀ y ∈ U, π (s y) = y)
    {y : B} (hy : y ∈ U) : h.divMap hU hs hπs (s y) = 1 := by
  have hsy : s y ∈ π ⁻¹' U := by change π (s y) ∈ U; rwa [hπs y hy]
  rw [h.divMap_eq_iff hU hs hπs hsy, hπs y hy, act_one_smul]

@[simp]
theorem divMap_smul_apply (h : IsSmoothPrincipalCircleBundle IQ IB act π)
    {U : Set B} (hU : IsOpen U)
    {s : B → Q} (hs : ContMDiffOn IB IQ ∞ s U) (hπs : ∀ y ∈ U, π (s y) = y)
    {q : Q} (hq : q ∈ π ⁻¹' U) (u : Circle) :
    h.divMap hU hs hπs (act.smul u q) = u * h.divMap hU hs hπs q := by
  have huq : act.smul u q ∈ π ⁻¹' U := by change π (act.smul u q) ∈ U; rwa [h.proj_smul]
  rw [h.divMap_eq_iff hU hs hπs huq, h.proj_smul, act_mul_smul,
    h.divMap_smul_section hU hs hπs hq]

/-- The smooth `Circle`-equivariant local trivialization diffeomorphism `π ⁻¹' U ≃ₘ U × Circle`
determined by a smooth local section `s` over an open subset `U : Opens B`. -/
def localTrivialization (h : IsSmoothPrincipalCircleBundle IQ IB act π)
    (U : Opens B) {s : B → Q} (hs : ContMDiffOn IB IQ ∞ s U) (hπs : ∀ y ∈ U, π (s y) = y) :
    (⟨π ⁻¹' U, U.isOpen.preimage h.contMDiff_proj.continuous⟩ : Opens Q) ≃ₘ⟮IQ, IB.prod (𝓡 1)⟯
      (U × Circle) where
  toFun q := (⟨π q.1, q.2⟩, h.divMap U.isOpen hs hπs q.1)
  invFun p := ⟨act.smul p.2 (s p.1.1), by
    change π (act.smul p.2 (s p.1.1)) ∈ U; rw [h.proj_smul, hπs p.1.1 p.1.2]; exact p.1.2⟩
  left_inv q := Subtype.ext (h.divMap_smul_section U.isOpen hs hπs q.2)
  right_inv p := by
    refine Prod.ext (Subtype.ext (by dsimp only; rw [h.proj_smul, hπs p.1.1 p.1.2])) ?_
    dsimp only
    have hp : act.smul p.2 (s p.1.1) ∈ π ⁻¹' (U : Set B) := by
      change π (act.smul p.2 (s p.1.1)) ∈ (U : Set B)
      rw [h.proj_smul, hπs p.1.1 p.1.2]; exact p.1.2
    rw [h.divMap_eq_iff U.isOpen hs hπs hp, h.proj_smul, hπs p.1.1 p.1.2]
  contMDiff_toFun := ContMDiff.prodMk
    ((ContMDiff.subtypeVal_comp_iff _ _).mp (h.contMDiff_proj.comp contMDiff_subtype_val))
    ((h.contMDiffOn_divMap U.isOpen hs hπs).comp_contMDiff contMDiff_subtype_val fun q ↦ q.2)
  contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff _ _).mp <|
    h.contMDiff_smul.comp <| contMDiff_snd.prodMk <|
      hs.comp_contMDiff (contMDiff_subtype_val.comp contMDiff_fst) fun p ↦ p.1.2

@[simp] theorem coe_localTrivialization_fst (h : IsSmoothPrincipalCircleBundle IQ IB act π)
    (U : Opens B) {s : B → Q} (hs : ContMDiffOn IB IQ ∞ s U) (hπs : ∀ y ∈ U, π (s y) = y)
    (q : (⟨π ⁻¹' U, U.isOpen.preimage h.contMDiff_proj.continuous⟩ : Opens Q)) :
    ((h.localTrivialization U hs hπs q).1 : B) = π q.1 := (rfl)

@[simp] theorem localTrivialization_snd (h : IsSmoothPrincipalCircleBundle IQ IB act π)
    (U : Opens B) {s : B → Q} (hs : ContMDiffOn IB IQ ∞ s U) (hπs : ∀ y ∈ U, π (s y) = y)
    (q : (⟨π ⁻¹' U, U.isOpen.preimage h.contMDiff_proj.continuous⟩ : Opens Q)) :
    (h.localTrivialization U hs hπs q).2 = h.divMap U.isOpen hs hπs q.1 := (rfl)

@[simp] theorem coe_localTrivialization_symm (h : IsSmoothPrincipalCircleBundle IQ IB act π)
    (U : Opens B) {s : B → Q} (hs : ContMDiffOn IB IQ ∞ s U) (hπs : ∀ y ∈ U, π (s y) = y)
    (p : U × Circle) :
    ((h.localTrivialization U hs hπs).symm p : Q) = act.smul p.2 (s p.1.1) := (rfl)

end IsSmoothPrincipalCircleBundle

end PrincipalCircleBundle

/-! ### 2. Fundamental vertical field, connection `1`-forms, horizontal curves & prequantization -/

section ConnectionForms

variable {EQ HQ Q : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ]
  [TopologicalSpace Q] [ChartedSpace HQ Q]

/-- The **fundamental vertical vector field** of a `Circle`-action `act` on a manifold `Q`: at
`q : Q`, it is the velocity at `θ = 0` of the angular orbit `θ ↦ act.smul (Circle.exp θ) q`. -/
def circleFundamentalField (IQ : ModelWithCorners ℝ EQ HQ) (act : MulAction Circle Q) (q : Q) :
    TangentSpace IQ q :=
  Manifold.curveVelocity IQ (fun θ : ℝ ↦ act.smul (Circle.exp θ) q) 0

/-- Unfolding identity for `circleFundamentalField`. -/
theorem circleFundamentalField_def (IQ : ModelWithCorners ℝ EQ HQ) (act : MulAction Circle Q)
    (q : Q) :
    circleFundamentalField IQ act q =
      Manifold.curveVelocity IQ (fun θ : ℝ ↦ act.smul (Circle.exp θ) q) 0 :=
  (rfl)

/-- Along any angular orbit `θ ↦ act.smul (Circle.exp θ) q`, the curve velocity at parameter `t`
is the fundamental vertical vector field at the orbit point `act.smul (Circle.exp t) q`. -/
@[simp]
theorem curveVelocity_circleExp_smul (IQ : ModelWithCorners ℝ EQ HQ) (act : MulAction Circle Q)
    (q : Q) (t : ℝ) :
    Manifold.curveVelocity IQ (fun θ : ℝ ↦ act.smul (Circle.exp θ) q) t =
      circleFundamentalField IQ act (act.smul (Circle.exp t) q) := by
  let γ : ℝ → Q := fun θ ↦ act.smul (Circle.exp θ) q
  have hshift :
      (fun s : ℝ ↦ act.smul (Circle.exp s) (act.smul (Circle.exp t) q)) = γ ∘ fun s ↦ s + t :=
    funext fun s ↦ by simp only [γ, Function.comp_apply, Circle.exp_add, act_mul_smul]
  rw [circleFundamentalField_def, hshift]
  by_cases hγ : MDifferentiableAt 𝓘(ℝ, ℝ) IQ γ t
  · have hγ0 : MDifferentiableAt 𝓘(ℝ, ℝ) IQ γ (0 + t) := by simpa only [zero_add] using hγ
    have hc := Manifold.curveVelocity_comp (I := IQ) ((hasDerivAt_id' (0 : ℝ)).add_const t) hγ0
    rw [one_smul] at hc
    generalize h0t : (0 : ℝ) + t = t' at hc
    rw [zero_add] at h0t; subst h0t
    exact hc.symm
  · have hγ0 : ¬ MDifferentiableAt 𝓘(ℝ, ℝ) IQ (γ ∘ fun s ↦ s + t) 0 := fun h0 ↦ hγ <| by
      have hψ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ ↦ r - t) t :=
        (differentiableAt_id.sub_const t).mdifferentiableAt
      have h0' : MDifferentiableAt 𝓘(ℝ, ℝ) IQ (γ ∘ fun s ↦ s + t) (t - t) := by
        simpa only [sub_self] using h0
      have hcomp := MDifferentiableAt.comp (g := γ ∘ fun s ↦ s + t) (f := fun r ↦ r - t) t h0' hψ
      rwa [show ((γ ∘ fun s ↦ s + t) ∘ fun r ↦ r - t) = γ from
        funext fun r ↦ by simp only [Function.comp_apply, sub_add_cancel]] at hcomp
    dsimp only [γ] at hγ
    rw [Manifold.curveVelocity_apply, Manifold.curveVelocity_apply,
      mfderiv_zero_of_not_mdifferentiableAt hγ, mfderiv_zero_of_not_mdifferentiableAt hγ0]
    rfl

/-- Each angular orbit `θ ↦ act.smul (Circle.exp θ) q` of a smooth `Circle`-action is smooth. -/
theorem contMDiff_circleExp_smul {IQ : ModelWithCorners ℝ EQ HQ} {act : MulAction Circle Q}
    (hsmul : ContMDiff ((𝓡 1).prod IQ) IQ ∞ (fun p : Circle × Q ↦ act.smul p.1 p.2)) (q : Q) :
    ContMDiff 𝓘(ℝ, ℝ) IQ ∞ (fun θ : ℝ ↦ act.smul (Circle.exp θ) q) :=
  hsmul.comp (contMDiff_circleExp.prodMk contMDiff_const)

/-- A smooth `1`-form `α` on a smooth manifold `Q` equipped with a smooth `Circle`-action `act` is
a **circle connection `1`-form** if it is `Circle`-invariant under pullback and normalized to `1`
on the fundamental vertical vector field `circleFundamentalField IQ act`. -/
structure IsCircleConnectionOneForm
    (IQ : ModelWithCorners ℝ EQ HQ) [IsManifold IQ ∞ Q] {act : MulAction Circle Q}
    (hsmul : ContMDiff ((𝓡 1).prod IQ) IQ ∞ (fun p : Circle × Q ↦ act.smul p.1 p.2))
    (α : SmoothForm IQ Q ℝ 1) : Prop where
  /-- Pullback invariance under every `Circle`-translation `q ↦ act.smul u q`. -/
  mpullback_smul : ∀ u : Circle,
    SmoothForm.mpullback (fun q : Q ↦ act.smul u q)
      (hsmul.comp (contMDiff_const.prodMk contMDiff_id)) α = α
  /-- Vertical normalization `α_q(X_q) = 1` on the fundamental vertical vector field. -/
  apply_circleFundamentalField : ∀ q : Q, α.1 q ![circleFundamentalField IQ act q] = 1

section ConnectionAPI

variable {IQ : ModelWithCorners ℝ EQ HQ} [IsManifold IQ ∞ Q] {act : MulAction Circle Q}

@[grind =]
theorem isCircleConnectionOneForm_iff
    {hsmul : ContMDiff ((𝓡 1).prod IQ) IQ ∞ (fun p : Circle × Q ↦ act.smul p.1 p.2)}
    {α : SmoothForm IQ Q ℝ 1} :
    IsCircleConnectionOneForm IQ hsmul α ↔
      (∀ u : Circle, SmoothForm.mpullback (fun q : Q ↦ act.smul u q)
        (hsmul.comp (contMDiff_const.prodMk contMDiff_id)) α = α) ∧
      (∀ q : Q, α.1 q ![circleFundamentalField IQ act q] = 1) :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

namespace IsCircleConnectionOneForm

variable {hsmul : ContMDiff ((𝓡 1).prod IQ) IQ ∞ (fun p : Circle × Q ↦ act.smul p.1 p.2)}
  {α : SmoothForm IQ Q ℝ 1}

/-- Evaluation of a circle connection `1`-form on the constant `Fin 1`-tuple returning
`circleFundamentalField IQ act q`. -/
theorem apply_const_circleFundamentalField (h : IsCircleConnectionOneForm IQ hsmul α) (q : Q) :
    (α.1 q (fun _ ↦ circleFundamentalField IQ act q) : ℝ) = 1 := by
  rw [← h.apply_circleFundamentalField q]
  exact congrArg (α.1 q) (funext fun i ↦ by fin_cases i; rfl)

/-- On a nonempty manifold `Q`, any scalar `c : ℝ` scaling `α` to a circle connection `1`-form must
be nonzero. -/
theorem smul_ne_zero [Nonempty Q] {c : ℝ}
    (h : IsCircleConnectionOneForm IQ hsmul (c • α)) : c ≠ 0 := by
  obtain ⟨q⟩ := ‹Nonempty Q›
  intro hc
  have h1 := h.apply_circleFundamentalField q
  rw [hc, zero_smul] at h1
  exact zero_ne_one h1

/-- Along the angular fiber orbit `θ ↦ act.smul (Circle.exp θ) q`, a circle connection `1`-form
integrates over `a..b` to `b - a`. -/
@[simp]
theorem pathIntegral_circleExp_smul (h : IsCircleConnectionOneForm IQ hsmul α)
    (q : Q) (a b : ℝ) :
    pathIntegral α.1 (fun θ : ℝ ↦ act.smul (Circle.exp θ) q) a b = b - a := by
  rw [pathIntegral_def]
  have hcongr (θ : ℝ) : (α.1 (act.smul (Circle.exp θ) q)
      (fun _ ↦ Manifold.curveVelocity IQ (fun t : ℝ ↦ act.smul (Circle.exp t) q) θ) : ℝ) =
      (1 : ℝ) := by
    rw [curveVelocity_circleExp_smul, h.apply_const_circleFundamentalField]
  refine (intervalIntegral.integral_congr fun θ _ ↦ hcongr θ).trans ?_
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]

/-- Along a `C¹`-reparametrized fiber curve `t ↦ act.smul (Circle.exp (θ t)) q`, a circle
connection `1`-form integrates over `a..b` to `θ b - θ a`. -/
theorem pathIntegral_circleExp_comp_smul (h : IsCircleConnectionOneForm IQ hsmul α)
    (q : Q) {θ : ℝ → ℝ} (hθ : ContDiff ℝ 1 θ) (a b : ℝ) :
    pathIntegral α.1 (fun t : ℝ ↦ act.smul (Circle.exp (θ t)) q) a b = θ b - θ a := by
  have horb : ContMDiff 𝓘(ℝ, ℝ) IQ 1 (fun s : ℝ ↦ act.smul (Circle.exp s) q) :=
    (contMDiff_circleExp_smul hsmul q).of_le (by simp)
  exact (pathIntegral_comp (α.isSmoothForm.of_le zero_le) horb (σ := θ) (σ' := deriv θ)
    (fun t _ ↦ (hθ.differentiable one_ne_zero t).hasDerivAt)
    hθ.continuous_deriv_one.continuousOn).trans (h.pathIntegral_circleExp_smul q (θ a) (θ b))

/-- If `c • α` is a circle connection `1`-form, then `α` integrates along
`θ ↦ act.smul (Circle.exp θ) q` over `a..b` to `(b - a) / c`. -/
theorem pathIntegral_of_smul {c : ℝ} (h : IsCircleConnectionOneForm IQ hsmul (c • α))
    (q : Q) (a b : ℝ) :
    pathIntegral α.1 (fun θ : ℝ ↦ act.smul (Circle.exp θ) q) a b = (b - a) / c := by
  have : Nonempty Q := ⟨q⟩
  have h1 := h.pathIntegral_circleExp_smul q a b
  rw [Submodule.coe_smul_of_tower, pathIntegral_smul, smul_eq_mul] at h1
  exact eq_div_of_mul_eq h.smul_ne_zero (by linarith)

end IsCircleConnectionOneForm

end ConnectionAPI

end ConnectionForms

section HorizontalCurves

variable {EQ HQ Q : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ]
  [TopologicalSpace Q] [ChartedSpace HQ Q]

/-- A curve `γ : ℝ → Q` is **horizontal** on `[[a, b]]` with respect to a `1`-form `α` if `α`
vanishes on the velocity `curveVelocity IQ γ t` at every `t ∈ Set.uIcc a b`. -/
def IsHorizontalCurve (IQ : ModelWithCorners ℝ EQ HQ) [IsManifold IQ ∞ Q]
    (α : SmoothForm IQ Q ℝ 1) (γ : ℝ → Q) (a b : ℝ) : Prop :=
  ∀ t ∈ Set.uIcc a b, α.1 (γ t) ![Manifold.curveVelocity IQ γ t] = 0

variable {IQ : ModelWithCorners ℝ EQ HQ} [IsManifold IQ ∞ Q]

/-- Unfolding equivalence for `IsHorizontalCurve`. -/
theorem isHorizontalCurve_def (α : SmoothForm IQ Q ℝ 1) (γ : ℝ → Q) (a b : ℝ) :
    IsHorizontalCurve IQ α γ a b ↔
      ∀ t ∈ Set.uIcc a b, α.1 (γ t) ![Manifold.curveVelocity IQ γ t] = 0 := Iff.rfl

@[simp]
theorem isHorizontalCurve_const (α : SmoothForm IQ Q ℝ 1) (q : Q) (a b : ℝ) :
    IsHorizontalCurve IQ α (fun _ ↦ q) a b := fun _ _ ↦ by
  rw [Manifold.curveVelocity_const,
    show (![(0 : TangentSpace IQ q)] : Fin 1 → TangentSpace IQ q) = 0 from
      funext fun i ↦ by fin_cases i; rfl,
    (α.1 q).map_zero]

@[simp]
theorem isHorizontalCurve_smul_iff {c : ℝ} (hc : c ≠ 0) (α : SmoothForm IQ Q ℝ 1)
    (γ : ℝ → Q) (a b : ℝ) :
    IsHorizontalCurve IQ (c • α) γ a b ↔ IsHorizontalCurve IQ α γ a b := by
  simp only [isHorizontalCurve_def, Submodule.coe_smul_of_tower, Pi.smul_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, mul_eq_zero, hc, false_or]

/-- Horizontality on `[[a, b]]` is symmetric in the interval endpoints `a` and `b`. -/
theorem IsHorizontalCurve.symm {α : SmoothForm IQ Q ℝ 1} {γ : ℝ → Q} {a b : ℝ}
    (hγ : IsHorizontalCurve IQ α γ a b) : IsHorizontalCurve IQ α γ b a := by
  rwa [isHorizontalCurve_def, Set.uIcc_comm]

/-- Restricting an `α`-horizontal curve to a subinterval preserves horizontality. -/
theorem IsHorizontalCurve.mono {α : SmoothForm IQ Q ℝ 1} {γ : ℝ → Q} {a b c d : ℝ}
    (hsub : Set.uIcc c d ⊆ Set.uIcc a b) (hγ : IsHorizontalCurve IQ α γ a b) :
    IsHorizontalCurve IQ α γ c d :=
  fun t ht ↦ hγ t (hsub ht)

/-- The line integral of `α` vanishes along any `α`-horizontal curve on `a..b`. -/
theorem IsHorizontalCurve.pathIntegral_eq_zero {α : SmoothForm IQ Q ℝ 1} {γ : ℝ → Q} {a b : ℝ}
    (hγ : IsHorizontalCurve IQ α γ a b) : pathIntegral α.1 γ a b = 0 := by
  rw [pathIntegral_def]
  refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans intervalIntegral.integral_zero
  rw [show (fun _ : Fin 1 ↦ Manifold.curveVelocity IQ γ t) = ![Manifold.curveVelocity IQ γ t] from
    funext fun i ↦ by fin_cases i; rfl, hγ t ht]

end HorizontalCurves

section PrequantumBundle

variable {EQ HQ Q EB HB B : Type*}
  [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ]
  [TopologicalSpace Q] [ChartedSpace HQ Q]
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  [TopologicalSpace B] [ChartedSpace HB B]

/-- A **prequantum bundle** over a manifold `B` equipped with a closed `2`-form `β` consists of a
smooth principal circle bundle `π : Q → B` with explicit `Circle`-action `act` and a smooth
`1`-form `α` on `Q` such that `c • α` is a circle connection `1`-form for some constant `c : ℝ`
and `dα = π^* β`. -/
structure IsPrequantumBundle
    (IQ : ModelWithCorners ℝ EQ HQ) (IB : ModelWithCorners ℝ EB HB)
    [IsManifold IQ ∞ Q] [IsManifold IB ∞ B] (act : MulAction Circle Q)
    (π : Q → B) (α : SmoothForm IQ Q ℝ 1) (β : SmoothTwoForm IB B) : Prop where
  /-- The base `2`-form `β` is closed (`dβ = 0`). -/
  isClosed_base : β.IsClosed
  /-- The projection `π : Q → B` is a smooth principal circle bundle under `act`. -/
  principal : IsSmoothPrincipalCircleBundle IQ IB act π
  /-- Some scalar multiple `c • α` is a `Circle`-connection `1`-form on `Q`. -/
  exists_connection_smul :
    ∃ c : ℝ, IsCircleConnectionOneForm IQ principal.contMDiff_smul (c • α)
  /-- The exterior derivative of `α` equals the pullback of `β` along `π` (`dα = π^* β`). -/
  mextDeriv_eq_mpullback :
    TauCeti.mextDeriv α.1 = (SmoothForm.mpullback π principal.contMDiff_proj β).1

variable {IQ : ModelWithCorners ℝ EQ HQ} {IB : ModelWithCorners ℝ EB HB}
  [IsManifold IQ ∞ Q] [IsManifold IB ∞ B] {act : MulAction Circle Q}

@[grind =]
theorem isPrequantumBundle_iff {π : Q → B} {α : SmoothForm IQ Q ℝ 1} {β : SmoothTwoForm IB B} :
    IsPrequantumBundle IQ IB act π α β ↔
      β.IsClosed ∧ ∃ hP : IsSmoothPrincipalCircleBundle IQ IB act π,
        (∃ c : ℝ, IsCircleConnectionOneForm IQ hP.contMDiff_smul (c • α)) ∧
        TauCeti.mextDeriv α.1 = (SmoothForm.mpullback π hP.contMDiff_proj β).1 :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

/-- Over a nonempty base manifold `B`, the connection scaling constant `c` of any prequantum bundle
is nonzero. -/
theorem IsPrequantumBundle.exists_ne_zero_connection_smul [Nonempty B]
    {π : Q → B} {α : SmoothForm IQ Q ℝ 1} {β : SmoothTwoForm IB B}
    (h : IsPrequantumBundle IQ IB act π α β) :
    ∃ c : ℝ, c ≠ 0 ∧ IsCircleConnectionOneForm IQ h.principal.contMDiff_smul (c • α) := by
  obtain ⟨x⟩ := ‹Nonempty B›
  obtain ⟨q, -⟩ := h.principal.surjective x
  have : Nonempty Q := ⟨q⟩
  obtain ⟨c, hc⟩ := h.exists_connection_smul
  exact ⟨c, hc.smul_ne_zero, hc⟩

end PrequantumBundle

end Papers.arxiv_2303_14555
