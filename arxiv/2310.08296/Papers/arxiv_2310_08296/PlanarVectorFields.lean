module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Johannes G. Borgqvist, Fredrik Ohlsson,
Xingjian Zhou, Ruth E. Baker, "Construction of integrable generalised travelling wave models and
analytical solutions using Lie symmetries", arXiv:2310.08296 (v2),
https://arxiv.org/abs/2310.08296. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Analysis.QCalculus.Basic
public import PaperLib.Geometry.Manifold.JetBundle.OdeSymmetry
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Planar Infinitesimal Generators via `Manifold.PointVectorField 1`

This module formalizes planar infinitesimal generators
$X = \xi(z, u)\partial_z + \eta(z, u)\partial_u$ directly on the canonical carrier
`Manifold.PointVectorField 1` from `PaperLib.Geometry.Manifold.JetBundle.OdeSymmetry`,
together with their directional derivative action (`planarAct`), Mathlib `VectorField.lieBracket`
compatibility, fibre-preserving generators $X_G = \xi(z)\partial_z + f(z)u\partial_u$, Gungor's
integrating factor $\nu$ bridged to `QCalculus.IsClassicalIntegratingFactor`, and the commutation
relation $[X_z, X_G] = p X_G$ from Section 2 (lines 116–212) of Borgqvist, Ohlsson, Zhou, and
Baker (`arXiv:2310.08296v2`).

## Main declarations

* `Papers.«arxiv-2310.08296».planarField`, `Papers.«arxiv-2310.08296».planarXi`,
  `Papers.«arxiv-2310.08296».planarEta`, `Papers.«arxiv-2310.08296».planarAct`:
  coordinate constructors, projections, and directional derivative action on
  `Manifold.PointVectorField 1`.
* `Papers.«arxiv-2310.08296».planarToVectorField`,
  `Papers.«arxiv-2310.08296».planarToVectorField_lieBracket`,
  `Papers.«arxiv-2310.08296».planarAct_lieBracket`: equivalence between
  `Manifold.PointVectorField.lieBracket` and Mathlib's `VectorField.lieBracket ℝ`, and the
  commutator identity $[X, Y](F) = X(Y(F)) - Y(X(F))$.
* `Papers.«arxiv-2310.08296».translationGenerator`,
  `Papers.«arxiv-2310.08296».fibrePreservingGenerator`,
  `Papers.«arxiv-2310.08296».generalisedGenerator`,
  `Papers.«arxiv-2310.08296».fibrePreservingIntegratingFactor`,
  `Papers.«arxiv-2310.08296».isClassicalIntegratingFactor_fibrePreserving`: canonical
  `Manifold.PointVectorField.paramTrans 1` translation generator $X_z = \partial_z$,
  fibre-preserving generator $X_G = -K\exp(pz)\partial_z + u\exp(pz)\partial_u$, and
  `QCalculus.IsClassicalIntegratingFactor` bridge for $\nu(z) = \exp(-z / K)$.
* `Papers.«arxiv-2310.08296».lieBracket_translation_fibrePreserving`,
  `Papers.«arxiv-2310.08296».lieBracket_translation_generalised`: differentiation of
  fibre-preserving generators under $[X_z, \cdot]$ and the relation $[X_z, X_G] = p X_G$.

## Source correspondence

* Section 2, Eq. `eq:X` and Section 2.1, Eq. `eq:canonical`:
  `Papers.«arxiv-2310.08296».planarField`, `Papers.«arxiv-2310.08296».planarXi`,
  `Papers.«arxiv-2310.08296».planarEta`, `Papers.«arxiv-2310.08296».planarAct`,
  `Papers.«arxiv-2310.08296».planarAct_eq_coord_sum`.
* Section 2.2, Eqs. `eq:Lie_bracket`, `eq:Lie_bracket_2`:
  `Papers.«arxiv-2310.08296».planarToVectorField_lieBracket`,
  `Papers.«arxiv-2310.08296».planarAct_lieBracket`,
  `Papers.«arxiv-2310.08296».planarXi_lieBracket`,
  `Papers.«arxiv-2310.08296».planarEta_lieBracket`.
* Section 2.3, Eqs. `eq:fibre_preserving`–`eq:generalised_generator`:
  `Papers.«arxiv-2310.08296».fibrePreservingGenerator`,
  `Papers.«arxiv-2310.08296».fibrePreservingClassLHS`,
  `Papers.«arxiv-2310.08296».fibrePreservingClassRHS`,
  `Papers.«arxiv-2310.08296».fibrePreservingIntegratingFactor`,
  `Papers.«arxiv-2310.08296».isClassicalIntegratingFactor_fibrePreserving`,
  `Papers.«arxiv-2310.08296».translationGenerator`,
  `Papers.«arxiv-2310.08296».generalisedGenerator`,
  `Papers.«arxiv-2310.08296».lieBracket_translation_fibrePreserving`,
  `Papers.«arxiv-2310.08296».lieBracket_translation_generalised`.

## Formalization notes

* Section 2.3 Eqs. `eq:class_fibre` and `eq:nu` (lines 188–196) place $\nu$ in the denominator
  $H(r, v) / (\nu \xi^2)$ (alongside the typo $u_x$ for $u_z$), whereas $X_G^{(2)}$-invariance
  requires $\nu(z) H(r, v) / \xi(z)^2$ (`fibrePreservingClassRHS`). Both the counterexample and
  the general $C^2$ invariance theorem live in
  `Papers/arxiv-2310.08296/IntegrableClassClassification.lean`.
-/

public section

namespace Papers.arxiv_2310_08296

/-! ### Planar Coordinates on `Manifold.PointVectorField 1` -/

private lemma fin1_eq_const (x : Fin 1 → ℝ) : (fun _ : Fin 1 ↦ x 0) = x :=
  funext fun i ↦ by rw [Fin.eq_zero i]

private noncomputable def proj0CLM : ℝ × (Fin 1 → ℝ) →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (Fin 1 → ℝ)).prod
    ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
      (ContinuousLinearMap.snd ℝ ℝ (Fin 1 → ℝ)))

private lemma proj0CLM_apply (z : ℝ) (x : Fin 1 → ℝ) :
    proj0CLM (z, x) = (z, x 0) := by rfl

/-- Construct a `Manifold.PointVectorField 1` from planar coefficient functions
$\xi, \eta : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$. -/
def planarField (xi eta : ℝ → ℝ → ℝ) : Manifold.PointVectorField 1 where
  xi z x := xi z (x 0)
  eta z x _ := eta z (x 0)

theorem planarField_def (xi eta : ℝ → ℝ → ℝ) :
    planarField xi eta = ⟨fun z x ↦ xi z (x 0), fun z x _ ↦ eta z (x 0)⟩ := by rfl

@[simp, grind =]
theorem planarField_xi (xi eta : ℝ → ℝ → ℝ) (z : ℝ) (x : Fin 1 → ℝ) :
    (planarField xi eta).xi z x = xi z (x 0) := by rfl

@[simp, grind =]
theorem planarField_eta (xi eta : ℝ → ℝ → ℝ) (z : ℝ) (x : Fin 1 → ℝ) (μ : Fin 1) :
    (planarField xi eta).eta z x μ = eta z (x 0) := by rfl

/-- Planar $\partial_z$-coefficient $\xi(z, u)$ extracted from a `Manifold.PointVectorField 1`. -/
def planarXi (X : Manifold.PointVectorField 1) (z u : ℝ) : ℝ :=
  X.xi z (fun _ ↦ u)

theorem planarXi_def (X : Manifold.PointVectorField 1) (z u : ℝ) :
    planarXi X z u = X.xi z (fun _ ↦ u) := by rfl

theorem planarXi_apply (X : Manifold.PointVectorField 1) (z u : ℝ) :
    planarXi X z u = X.xi z (fun _ ↦ u) := by rfl

/-- Planar $\partial_u$-coefficient $\eta(z, u)$ extracted from a `Manifold.PointVectorField 1`. -/
def planarEta (X : Manifold.PointVectorField 1) (z u : ℝ) : ℝ :=
  X.eta z (fun _ ↦ u) 0

theorem planarEta_def (X : Manifold.PointVectorField 1) (z u : ℝ) :
    planarEta X z u = X.eta z (fun _ ↦ u) 0 := by rfl

theorem planarEta_apply (X : Manifold.PointVectorField 1) (z u : ℝ) :
    planarEta X z u = X.eta z (fun _ ↦ u) 0 := by rfl

@[simp, grind =]
theorem planarXi_planarField (xi eta : ℝ → ℝ → ℝ) (z u : ℝ) :
    planarXi (planarField xi eta) z u = xi z u := by
  rw [planarXi_def, planarField_def]

@[simp, grind =]
theorem planarEta_planarField (xi eta : ℝ → ℝ → ℝ) (z u : ℝ) :
    planarEta (planarField xi eta) z u = eta z u := by
  rw [planarEta_def, planarField_def]

theorem xi_eq_planarXi (X : Manifold.PointVectorField 1) (z : ℝ) (x : Fin 1 → ℝ) :
    X.xi z x = planarXi X z (x 0) := by
  rw [planarXi_def, fin1_eq_const x]

theorem eta_eq_planarEta (X : Manifold.PointVectorField 1) (z : ℝ) (x : Fin 1 → ℝ)
    (μ : Fin 1) : X.eta z x μ = planarEta X z (x 0) := by
  rw [planarEta_def, fin1_eq_const x, Fin.eq_zero μ]

theorem planarField_ext {X Y : Manifold.PointVectorField 1}
    (hxi : ∀ z u, planarXi X z u = planarXi Y z u)
    (heta : ∀ z u, planarEta X z u = planarEta Y z u) : X = Y := by
  ext z x μ
  · rw [xi_eq_planarXi, xi_eq_planarXi, hxi]
  · rw [eta_eq_planarEta, eta_eq_planarEta, heta]

@[simp, grind =]
theorem planarXi_zero (z u : ℝ) : planarXi 0 z u = 0 := by
  rw [planarXi_def]; rfl

@[simp, grind =]
theorem planarEta_zero (z u : ℝ) : planarEta 0 z u = 0 := by
  rw [planarEta_def]; rfl

@[simp, grind =]
theorem planarXi_add (X Y : Manifold.PointVectorField 1) (z u : ℝ) :
    planarXi (X + Y) z u = planarXi X z u + planarXi Y z u := by
  rw [planarXi_def, planarXi_def, planarXi_def]; rfl

@[simp, grind =]
theorem planarEta_add (X Y : Manifold.PointVectorField 1) (z u : ℝ) :
    planarEta (X + Y) z u = planarEta X z u + planarEta Y z u := by
  rw [planarEta_def, planarEta_def, planarEta_def]; rfl

@[simp, grind =]
theorem planarXi_neg (X : Manifold.PointVectorField 1) (z u : ℝ) :
    planarXi (-X) z u = -planarXi X z u := by
  rw [planarXi_def, planarXi_def]; rfl

@[simp, grind =]
theorem planarEta_neg (X : Manifold.PointVectorField 1) (z u : ℝ) :
    planarEta (-X) z u = -planarEta X z u := by
  rw [planarEta_def, planarEta_def]; rfl

@[simp, grind =]
theorem planarXi_sub (X Y : Manifold.PointVectorField 1) (z u : ℝ) :
    planarXi (X - Y) z u = planarXi X z u - planarXi Y z u := by
  rw [planarXi_def, planarXi_def, planarXi_def]; rfl

@[simp, grind =]
theorem planarEta_sub (X Y : Manifold.PointVectorField 1) (z u : ℝ) :
    planarEta (X - Y) z u = planarEta X z u - planarEta Y z u := by
  rw [planarEta_def, planarEta_def, planarEta_def]; rfl

@[simp, grind =]
theorem planarXi_smul (c : ℝ) (X : Manifold.PointVectorField 1) (z u : ℝ) :
    planarXi (c • X) z u = c * planarXi X z u := by
  rw [planarXi_def, planarXi_def]; rfl

@[simp, grind =]
theorem planarEta_smul (c : ℝ) (X : Manifold.PointVectorField 1) (z u : ℝ) :
    planarEta (c • X) z u = c * planarEta X z u := by
  rw [planarEta_def, planarEta_def]; rfl

/-! ### Directional Derivative Action and Vector-Field Lie Bracket -/

/-- First-order directional derivative action of a `Manifold.PointVectorField 1` on a function
$F : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$, defined directly via
`Manifold.PointVectorField.actionBase`. -/
noncomputable def planarAct (X : Manifold.PointVectorField 1) (F : ℝ → ℝ → ℝ)
    (z u : ℝ) : ℝ :=
  X.actionBase (fun p : ℝ × (Fin 1 → ℝ) ↦ F p.1 (p.2 0)) z (fun _ ↦ u)

theorem planarAct_def (X : Manifold.PointVectorField 1) (F : ℝ → ℝ → ℝ) (z u : ℝ) :
    planarAct X F z u =
      X.actionBase (fun p : ℝ × (Fin 1 → ℝ) ↦ F p.1 (p.2 0)) z (fun _ ↦ u) := by rfl

@[simp, grind =]
theorem planarAct_zero_left (F : ℝ → ℝ → ℝ) (z u : ℝ) :
    planarAct 0 F z u = 0 := by
  simp [planarAct_def]

@[simp]
theorem planarAct_const (X : Manifold.PointVectorField 1) (c z u : ℝ) :
    planarAct X (fun _ _ ↦ c) z u = 0 := by
  simp [planarAct_def, Manifold.PointVectorField.actionBase_def]

@[simp, grind =]
theorem planarAct_add_left (X Y : Manifold.PointVectorField 1) (F : ℝ → ℝ → ℝ) (z u : ℝ) :
    planarAct (X + Y) F z u = planarAct X F z u + planarAct Y F z u := by
  simp [planarAct_def, Manifold.PointVectorField.actionBase_add_left]

@[simp, grind =]
theorem planarAct_smul_left (c : ℝ) (X : Manifold.PointVectorField 1) (F : ℝ → ℝ → ℝ)
    (z u : ℝ) : planarAct (c • X) F z u = c * planarAct X F z u := by
  simp [planarAct_def, Manifold.PointVectorField.actionBase_smul_left]

@[simp, grind =]
theorem planarAct_neg_left (X : Manifold.PointVectorField 1) (F : ℝ → ℝ → ℝ) (z u : ℝ) :
    planarAct (-X) F z u = -planarAct X F z u := by
  have h : (-X : Manifold.PointVectorField 1) = (-1 : ℝ) • X := (neg_one_smul ℝ X).symm
  rw [h, planarAct_smul_left]
  ring

@[simp, grind =]
theorem planarAct_sub_left (X Y : Manifold.PointVectorField 1) (F : ℝ → ℝ → ℝ) (z u : ℝ) :
    planarAct (X - Y) F z u = planarAct X F z u - planarAct Y F z u := by
  rw [sub_eq_add_neg, planarAct_add_left, planarAct_neg_left, sub_eq_add_neg]

theorem planarAct_smul_right (X : Manifold.PointVectorField 1) (c : ℝ) (F : ℝ → ℝ → ℝ)
    (z u : ℝ) : planarAct X (fun z' u' ↦ c * F z' u') z u = c * planarAct X F z u := by
  simp [planarAct_def, Manifold.PointVectorField.actionBase_smul_right]

private lemma paramPartial_comp_proj (F : ℝ → ℝ → ℝ) (z u : ℝ) :
    Manifold.paramPartial (fun p : ℝ × (Fin 1 → ℝ) ↦ F p.1 (p.2 0)) z (fun _ ↦ u) =
      deriv (fun z' ↦ F z' u) z := by
  rw [Manifold.paramPartial_def]

private lemma statePartial_comp_proj (F : ℝ → ℝ → ℝ) (z u : ℝ) :
    Manifold.statePartial (0 : Fin 1)
        (fun p : ℝ × (Fin 1 → ℝ) ↦ F p.1 (p.2 0)) z (fun _ ↦ u) =
      deriv (fun u' ↦ F z u') u := by
  rw [Manifold.statePartial_def]
  have hfun :
      (fun τ : ℝ ↦
        F z (((fun _ : Fin 1 ↦ u) +
          τ • (Pi.single (0 : Fin 1) (1 : ℝ) : Fin 1 → ℝ)) 0)) =
        fun τ ↦ F z (τ + u) := by
    ext τ
    change F z (u + τ * (Pi.single (0 : Fin 1) (1 : ℝ) : Fin 1 → ℝ) 0) = F z (τ + u)
    have h1 : (Pi.single (0 : Fin 1) (1 : ℝ) : Fin 1 → ℝ) 0 = 1 := by simp
    rw [h1, mul_one, add_comm]
  rw [hfun, deriv_comp_add_const (fun u' ↦ F z u') u 0, zero_add]

/-- Coordinate expansion
$X(F)(z, u) = \xi(z, u)\frac{\partial F}{\partial z}(z, u) +
\eta(z, u)\frac{\partial F}{\partial u}(z, u)$ of `planarAct` for differentiable $F$. -/
theorem planarAct_eq_coord_sum (X : Manifold.PointVectorField 1) {F : ℝ → ℝ → ℝ} {z u : ℝ}
    (hF : DifferentiableAt ℝ (Function.uncurry F) (z, u)) :
    planarAct X F z u =
      planarXi X z u * deriv (fun z' ↦ F z' u) z +
        planarEta X z u * deriv (fun u' ↦ F z u') u := by
  have hcomp :
      DifferentiableAt ℝ (fun p : ℝ × (Fin 1 → ℝ) ↦ F p.1 (p.2 0)) (z, fun _ ↦ u) := by
    change DifferentiableAt ℝ (Function.uncurry F ∘ proj0CLM) (z, fun _ ↦ u)
    exact hF.comp (z, fun _ ↦ u) proj0CLM.differentiableAt
  rw [planarAct_def, X.actionBase_eq_coord_sum hcomp, Finset.univ_unique, Finset.sum_singleton]
  simp only [Fin.default_eq_zero, paramPartial_comp_proj, statePartial_comp_proj,
    planarXi_def, planarEta_def]

/-- View a `Manifold.PointVectorField 1` as a planar vector field on $\mathbb{R} \times \mathbb{R}$.
-/
def planarToVectorField (X : Manifold.PointVectorField 1) : ℝ × ℝ → ℝ × ℝ :=
  fun p ↦ (planarXi X p.1 p.2, planarEta X p.1 p.2)

theorem planarToVectorField_def (X : Manifold.PointVectorField 1) :
    planarToVectorField X = fun p ↦ (planarXi X p.1 p.2, planarEta X p.1 p.2) := by rfl

@[simp, grind =]
theorem planarToVectorField_fst (X : Manifold.PointVectorField 1) (p : ℝ × ℝ) :
    (planarToVectorField X p).1 = planarXi X p.1 p.2 := by rfl

@[simp, grind =]
theorem planarToVectorField_snd (X : Manifold.PointVectorField 1) (p : ℝ × ℝ) :
    (planarToVectorField X p).2 = planarEta X p.1 p.2 := by rfl

private lemma hasDerivAt_prod_fst (z u : ℝ) :
    HasDerivAt (fun z' : ℝ ↦ (z', u)) ((1 : ℝ), (0 : ℝ)) z := by
  have h := ((hasDerivAt_id z).smul_const ((1 : ℝ), (0 : ℝ))).add_const ((0 : ℝ), u)
  convert h using 1
  · ext x <;> simp
  · simp

private lemma hasDerivAt_prod_snd (z u : ℝ) :
    HasDerivAt (fun u' : ℝ ↦ (z, u')) ((0 : ℝ), (1 : ℝ)) u := by
  have h := ((hasDerivAt_id u).smul_const ((0 : ℝ), (1 : ℝ))).add_const (z, (0 : ℝ))
  convert h using 1
  · ext x <;> simp
  · simp

private lemma fderiv_prod_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} {z u a b : ℝ} (hf : DifferentiableAt ℝ f (z, u)) :
    fderiv ℝ f (z, u) (a, b) =
      a • deriv (fun z' ↦ f (z', u)) z + b • deriv (fun u' ↦ f (z, u')) u := by
  have hz := hf.hasFDerivAt.comp_hasDerivAt z (hasDerivAt_prod_fst z u)
  have hu := hf.hasFDerivAt.comp_hasDerivAt u (hasDerivAt_prod_snd z u)
  have hab : (a, b) = a • (1, 0) + b • (0, 1) := by ext <;> simp
  rw [hab, map_add, map_smul, map_smul]
  congr 1
  · congr 1; exact hz.deriv.symm
  · congr 1; exact hu.deriv.symm

private lemma planarAct_eq_fderiv_toVectorField {X : Manifold.PointVectorField 1}
    {F : ℝ → ℝ → ℝ} {z u : ℝ} (hF : DifferentiableAt ℝ (Function.uncurry F) (z, u)) :
    planarAct X F z u = fderiv ℝ (Function.uncurry F) (z, u) (planarToVectorField X (z, u)) := by
  rw [planarAct_eq_coord_sum X hF, planarToVectorField_def, fderiv_prod_apply hF]
  simp [Function.uncurry, smul_eq_mul]

private lemma fderiv_toVectorField_basis (X : Manifold.PointVectorField 1) {z u : ℝ}
    (hX : DifferentiableAt ℝ (planarToVectorField X) (z, u)) :
    fderiv ℝ (planarToVectorField X) (z, u) (1, 0) =
        (deriv (fun z' ↦ planarXi X z' u) z, deriv (fun z' ↦ planarEta X z' u) z) ∧
      fderiv ℝ (planarToVectorField X) (z, u) (0, 1) =
        (deriv (fun u' ↦ planarXi X z u') u, deriv (fun u' ↦ planarEta X z u') u) := by
  have hz := hX.hasFDerivAt.comp_hasDerivAt z (hasDerivAt_prod_fst z u)
  have hu := hX.hasFDerivAt.comp_hasDerivAt u (hasDerivAt_prod_snd z u)
  have hz1 : HasDerivAt (fun z' ↦ (planarToVectorField X (z', u)).1)
      (fderiv ℝ (planarToVectorField X) (z, u) (1, 0)).1 z := hz.fst
  have hz2 : HasDerivAt (fun z' ↦ (planarToVectorField X (z', u)).2)
      (fderiv ℝ (planarToVectorField X) (z, u) (1, 0)).2 z := hz.snd
  have hu1 : HasDerivAt (fun u' ↦ (planarToVectorField X (z, u')).1)
      (fderiv ℝ (planarToVectorField X) (z, u) (0, 1)).1 u := hu.fst
  have hu2 : HasDerivAt (fun u' ↦ (planarToVectorField X (z, u')).2)
      (fderiv ℝ (planarToVectorField X) (z, u) (0, 1)).2 u := hu.snd
  refine ⟨?_, ?_⟩
  · ext
    · exact hz1.deriv.symm
    · exact hz2.deriv.symm
  · ext
    · exact hu1.deriv.symm
    · exact hu2.deriv.symm

/-- Coordinate formula for the $\partial_z$-component of `[X, Y]` in terms of `planarAct`, matching
Eq. `eq:Lie_bracket_2`. -/
theorem planarXi_lieBracket (X Y : Manifold.PointVectorField 1) (z u : ℝ) :
    planarXi (X.lieBracket Y) z u =
      planarAct X (planarXi Y) z u - planarAct Y (planarXi X) z u := by
  have hXeq : (fun p : ℝ × (Fin 1 → ℝ) ↦ X.xi p.1 p.2) =
      fun p : ℝ × (Fin 1 → ℝ) ↦ planarXi X p.1 (p.2 0) :=
    funext fun p ↦ xi_eq_planarXi X p.1 p.2
  have hYeq : (fun p : ℝ × (Fin 1 → ℝ) ↦ Y.xi p.1 p.2) =
      fun p : ℝ × (Fin 1 → ℝ) ↦ planarXi Y p.1 (p.2 0) :=
    funext fun p ↦ xi_eq_planarXi Y p.1 p.2
  rw [planarXi_def, Manifold.PointVectorField.lieBracket_xi, hYeq, hXeq, planarAct_def,
    planarAct_def]

/-- Coordinate formula for the $\partial_u$-component of `[X, Y]` in terms of `planarAct`, matching
Eq. `eq:Lie_bracket_2`. -/
theorem planarEta_lieBracket (X Y : Manifold.PointVectorField 1) (z u : ℝ) :
    planarEta (X.lieBracket Y) z u =
      planarAct X (planarEta Y) z u - planarAct Y (planarEta X) z u := by
  have hXeq : (fun p : ℝ × (Fin 1 → ℝ) ↦ X.eta p.1 p.2 0) =
      fun p : ℝ × (Fin 1 → ℝ) ↦ planarEta X p.1 (p.2 0) :=
    funext fun p ↦ eta_eq_planarEta X p.1 p.2 0
  have hYeq : (fun p : ℝ × (Fin 1 → ℝ) ↦ Y.eta p.1 p.2 0) =
      fun p : ℝ × (Fin 1 → ℝ) ↦ planarEta Y p.1 (p.2 0) :=
    funext fun p ↦ eta_eq_planarEta Y p.1 p.2 0
  rw [planarEta_def, Manifold.PointVectorField.lieBracket_eta, hYeq, hXeq, planarAct_def,
    planarAct_def]

/-- Explicit partial-derivative formula for `planarXi (X.lieBracket Y)` on differentiable vector
fields. -/
theorem planarXi_lieBracket_eq_coord_sum {X Y : Manifold.PointVectorField 1} {z u : ℝ}
    (hX : DifferentiableAt ℝ (Function.uncurry (planarXi X)) (z, u))
    (hY : DifferentiableAt ℝ (Function.uncurry (planarXi Y)) (z, u)) :
    planarXi (X.lieBracket Y) z u =
      (planarXi X z u * deriv (fun z' ↦ planarXi Y z' u) z +
          planarEta X z u * deriv (fun u' ↦ planarXi Y z u') u) -
        (planarXi Y z u * deriv (fun z' ↦ planarXi X z' u) z +
          planarEta Y z u * deriv (fun u' ↦ planarXi X z u') u) := by
  rw [planarXi_lieBracket, planarAct_eq_coord_sum X hY, planarAct_eq_coord_sum Y hX]

/-- Explicit partial-derivative formula for `planarEta (X.lieBracket Y)` on differentiable vector
fields. -/
theorem planarEta_lieBracket_eq_coord_sum {X Y : Manifold.PointVectorField 1} {z u : ℝ}
    (hX : DifferentiableAt ℝ (Function.uncurry (planarEta X)) (z, u))
    (hY : DifferentiableAt ℝ (Function.uncurry (planarEta Y)) (z, u)) :
    planarEta (X.lieBracket Y) z u =
      (planarXi X z u * deriv (fun z' ↦ planarEta Y z' u) z +
          planarEta X z u * deriv (fun u' ↦ planarEta Y z u') u) -
        (planarXi Y z u * deriv (fun z' ↦ planarEta X z' u) z +
          planarEta Y z u * deriv (fun u' ↦ planarEta X z u') u) := by
  rw [planarEta_lieBracket, planarAct_eq_coord_sum X hY, planarAct_eq_coord_sum Y hX]

/-- Compatibility of `Manifold.PointVectorField.lieBracket` with Mathlib's
`VectorField.lieBracket ℝ` on $\mathbb{R} \times \mathbb{R}$. -/
theorem planarToVectorField_lieBracket {X Y : Manifold.PointVectorField 1} {z u : ℝ}
    (hX : DifferentiableAt ℝ (planarToVectorField X) (z, u))
    (hY : DifferentiableAt ℝ (planarToVectorField Y) (z, u)) :
    planarToVectorField (X.lieBracket Y) (z, u) =
      VectorField.lieBracket ℝ (planarToVectorField X) (planarToVectorField Y) (z, u) := by
  obtain ⟨hXz, hXu⟩ := fderiv_toVectorField_basis X hX
  obtain ⟨hYz, hYu⟩ := fderiv_toVectorField_basis Y hY
  have fderiv_apply_pair (W : Manifold.PointVectorField 1)
      (hW : DifferentiableAt ℝ (planarToVectorField W) (z, u)) (a b : ℝ) :
      fderiv ℝ (planarToVectorField W) (z, u) (a, b) =
        a • fderiv ℝ (planarToVectorField W) (z, u) (1, 0) +
          b • fderiv ℝ (planarToVectorField W) (z, u) (0, 1) := by
    have hab : (a, b) = a • (1, 0) + b • (0, 1) := by ext <;> simp
    rw [hab, map_add, map_smul, map_smul]
  rw [VectorField.lieBracket_eq, planarToVectorField_def]
  dsimp only
  rw [fderiv_apply_pair Y hY, fderiv_apply_pair X hX, hYz, hYu, hXz, hXu]
  ext
  · rw [planarXi_lieBracket_eq_coord_sum hX.fst hY.fst]
    simp [smul_eq_mul]
  · rw [planarEta_lieBracket_eq_coord_sum hX.snd hY.snd]
    simp [smul_eq_mul]

/-- Commutator characterization $[X, Y](F) = X(Y(F)) - Y(X(F))$ of `planarAct` for a $C^2$
function $F(z, u)$ and differentiable vector fields $X, Y$. -/
theorem planarAct_lieBracket {X Y : Manifold.PointVectorField 1} {F : ℝ → ℝ → ℝ} {z u : ℝ}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (z, u))
    (hX : DifferentiableAt ℝ (planarToVectorField X) (z, u))
    (hY : DifferentiableAt ℝ (planarToVectorField Y) (z, u)) :
    planarAct (X.lieBracket Y) F z u =
      planarAct X (fun z' u' ↦ planarAct Y F z' u') z u -
        planarAct Y (fun z' u' ↦ planarAct X F z' u') z u := by
  let G : ℝ × ℝ → ℝ := Function.uncurry F
  let p₀ : ℝ × ℝ := (z, u)
  have hG1 : DifferentiableAt ℝ G p₀ := hF.differentiableAt two_ne_zero
  obtain ⟨U, hU_nhds, hGU⟩ := hF.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨V, hV_sub, hV_open, hp₀V⟩ := mem_nhds_iff.mp hU_nhds
  have hGV : ContDiffOn ℝ 2 G V := hGU.mono hV_sub
  have hG2 : DifferentiableAt ℝ (fderiv ℝ G) p₀ :=
    ((hGV.fderiv_of_isOpen hV_open (by decide)).contDiffAt
      (hV_open.mem_nhds hp₀V)).differentiableAt one_ne_zero
  have h_act_Y_eq :
      (fun p : ℝ × ℝ ↦ planarAct Y F p.1 p.2) =ᶠ[nhds p₀]
        fun p : ℝ × ℝ ↦ fderiv ℝ G p (planarToVectorField Y p) := by
    filter_upwards [hV_open.mem_nhds hp₀V] with p hp
    exact planarAct_eq_fderiv_toVectorField
      ((hGV.differentiableOn (by simp) p hp).differentiableAt (hV_open.mem_nhds hp))
  have h_act_X_eq :
      (fun p : ℝ × ℝ ↦ planarAct X F p.1 p.2) =ᶠ[nhds p₀]
        fun p : ℝ × ℝ ↦ fderiv ℝ G p (planarToVectorField X p) := by
    filter_upwards [hV_open.mem_nhds hp₀V] with p hp
    exact planarAct_eq_fderiv_toVectorField
      ((hGV.differentiableOn (by simp) p hp).differentiableAt (hV_open.mem_nhds hp))
  have h_diff_Y : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ planarAct Y F p.1 p.2) p₀ :=
    (hG2.hasFDerivAt.clm_apply hY.hasFDerivAt).differentiableAt.congr_of_eventuallyEq
      h_act_Y_eq
  have h_diff_X : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ planarAct X F p.1 p.2) p₀ :=
    (hG2.hasFDerivAt.clm_apply hX.hasFDerivAt).differentiableAt.congr_of_eventuallyEq
      h_act_X_eq
  have h_XY_val :
      planarAct X (fun z' u' ↦ planarAct Y F z' u') z u =
        fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ G p (planarToVectorField Y p)) p₀
          (planarToVectorField X p₀) := by
    rw [planarAct_eq_fderiv_toVectorField (F := fun z' u' ↦ planarAct Y F z' u') h_diff_Y]
    change fderiv ℝ (fun p : ℝ × ℝ ↦ planarAct Y F p.1 p.2) p₀ (planarToVectorField X p₀) = _
    rw [h_act_Y_eq.fderiv_eq]
  have h_YX_val :
      planarAct Y (fun z' u' ↦ planarAct X F z' u') z u =
        fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ G p (planarToVectorField X p)) p₀
          (planarToVectorField Y p₀) := by
    rw [planarAct_eq_fderiv_toVectorField (F := fun z' u' ↦ planarAct X F z' u') h_diff_X]
    change fderiv ℝ (fun p : ℝ × ℝ ↦ planarAct X F p.1 p.2) p₀ (planarToVectorField Y p₀) = _
    rw [h_act_X_eq.fderiv_eq]
  have h_symm : IsSymmSndFDerivAt ℝ G p₀ := hF.isSymmSndFDerivAt (by simp)
  rw [planarAct_eq_fderiv_toVectorField hG1, planarToVectorField_lieBracket hX hY,
    VectorField.fderiv_apply_lieBracket_of_isSymmSndFDerivAt hF h_symm hX hY,
    h_XY_val, h_YX_val]

/-! ### Translation, Fibre-Preserving, and Generalised Symmetry Generators -/

/-- The translation symmetry generator $X_z = \partial_z$, represented directly by
`Manifold.PointVectorField.paramTrans 1`. -/
def translationGenerator : Manifold.PointVectorField 1 :=
  Manifold.PointVectorField.paramTrans 1

theorem translationGenerator_def :
    translationGenerator = Manifold.PointVectorField.paramTrans 1 := by rfl

@[simp, grind =]
theorem planarXi_translationGenerator (z u : ℝ) :
    planarXi translationGenerator z u = 1 := by
  rw [planarXi_def, translationGenerator_def]
  simp

@[simp, grind =]
theorem planarEta_translationGenerator (z u : ℝ) :
    planarEta translationGenerator z u = 0 := by
  rw [planarEta_def, translationGenerator_def]
  simp

@[simp, grind =]
theorem planarAct_translationGenerator {F : ℝ → ℝ → ℝ} {z u : ℝ}
    (hF : DifferentiableAt ℝ (Function.uncurry F) (z, u)) :
    planarAct translationGenerator F z u = deriv (fun z' ↦ F z' u) z := by
  rw [planarAct_eq_coord_sum translationGenerator hF, planarXi_translationGenerator,
    planarEta_translationGenerator]
  ring

/-- A fibre-preserving planar symmetry generator $X_G = \xi(z)\partial_z + f(z) u \partial_u$ on
`Manifold.PointVectorField 1`. -/
def fibrePreservingGenerator (xi f : ℝ → ℝ) : Manifold.PointVectorField 1 :=
  planarField (fun z _ ↦ xi z) (fun z u ↦ f z * u)

theorem fibrePreservingGenerator_def (xi f : ℝ → ℝ) :
    fibrePreservingGenerator xi f = planarField (fun z _ ↦ xi z) (fun z u ↦ f z * u) := by rfl

@[simp, grind =]
theorem planarXi_fibrePreservingGenerator (xi f : ℝ → ℝ) (z u : ℝ) :
    planarXi (fibrePreservingGenerator xi f) z u = xi z := by
  rw [fibrePreservingGenerator_def, planarXi_planarField]

@[simp, grind =]
theorem planarEta_fibrePreservingGenerator (xi f : ℝ → ℝ) (z u : ℝ) :
    planarEta (fibrePreservingGenerator xi f) z u = f z * u := by
  rw [fibrePreservingGenerator_def, planarEta_planarField]

/-- Left-hand side $u_{zz} + \xi^{-1}(\xi_z - 2f)u_z + \xi^{-2}(f^2 - \xi f_z)u$ of the
general second-order ODE invariant under a fibre-preserving generator
$X_G = \xi(z)\partial_z + f(z)u\partial_u$. -/
noncomputable def fibrePreservingClassLHS (xi f : ℝ → ℝ) (z u uz uzz : ℝ) : ℝ :=
  uzz + (xi z)⁻¹ * (deriv xi z - 2 * f z) * uz +
    (xi z ^ 2)⁻¹ * (f z ^ 2 - xi z * deriv f z) * u

theorem fibrePreservingClassLHS_def (xi f : ℝ → ℝ) (z u uz uzz : ℝ) :
    fibrePreservingClassLHS xi f z u uz uzz =
      uzz + (xi z)⁻¹ * (deriv xi z - 2 * f z) * uz +
        (xi z ^ 2)⁻¹ * (f z ^ 2 - xi z * deriv f z) * u := by rfl

@[simp, grind =]
theorem fibrePreservingClassLHS_apply (xi f : ℝ → ℝ) (z u uz uzz : ℝ) :
    fibrePreservingClassLHS xi f z u uz uzz =
      uzz + (xi z)⁻¹ * (deriv xi z - 2 * f z) * uz +
        (xi z ^ 2)⁻¹ * (f z ^ 2 - xi z * deriv f z) * u := by rfl

/-- Right-hand side $\frac{\nu(z)}{\xi(z)^2} H(r(z, u), v(z, u, u_z))$ of the general
second-order ODE invariant under a fibre-preserving generator
$X_G = \xi(z)\partial_z + f(z)u\partial_u$ with integrating factor $\nu$ satisfying
$\nu'(z) = (f(z)/\xi(z))\nu(z)$. -/
noncomputable def fibrePreservingClassRHS (xi nu : ℝ → ℝ) (r : ℝ → ℝ → ℝ) (v : ℝ → ℝ → ℝ → ℝ)
    (H : ℝ → ℝ → ℝ) (z u uz : ℝ) : ℝ :=
  (nu z / xi z ^ 2) * H (r z u) (v z u uz)

theorem fibrePreservingClassRHS_def (xi nu : ℝ → ℝ) (r : ℝ → ℝ → ℝ) (v : ℝ → ℝ → ℝ → ℝ)
    (H : ℝ → ℝ → ℝ) (z u uz : ℝ) :
    fibrePreservingClassRHS xi nu r v H z u uz =
      (nu z / xi z ^ 2) * H (r z u) (v z u uz) := by rfl

@[simp, grind =]
theorem fibrePreservingClassRHS_apply (xi nu : ℝ → ℝ) (r : ℝ → ℝ → ℝ) (v : ℝ → ℝ → ℝ → ℝ)
    (H : ℝ → ℝ → ℝ) (z u uz : ℝ) :
    fibrePreservingClassRHS xi nu r v H z u uz =
      (nu z / xi z ^ 2) * H (r z u) (v z u uz) := by rfl

/-- The $\partial_z$-infinitesimal $\xi(z) = -K \exp(pz)$ of the generalised symmetry generator
$X_G$. -/
noncomputable def generalisedXi (K p z : ℝ) : ℝ :=
  -K * Real.exp (p * z)

theorem generalisedXi_def (K p z : ℝ) :
    generalisedXi K p z = -K * Real.exp (p * z) := by rfl

/-- The $\partial_u$-infinitesimal $\eta(z, u) = u \exp(pz)$ of the generalised symmetry generator
$X_G$. -/
noncomputable def generalisedEta (p z u : ℝ) : ℝ :=
  u * Real.exp (p * z)

theorem generalisedEta_def (p z u : ℝ) :
    generalisedEta p z u = u * Real.exp (p * z) := by rfl

/-- The generalised fibre-preserving symmetry generator
$X_G = -K \exp(pz)\partial_z + u \exp(pz)\partial_u$ as a `Manifold.PointVectorField 1`. -/
noncomputable def generalisedGenerator (K p : ℝ) : Manifold.PointVectorField 1 :=
  planarField (fun z _ ↦ generalisedXi K p z) (generalisedEta p)

theorem generalisedGenerator_def (K p : ℝ) :
    generalisedGenerator K p =
      planarField (fun z _ ↦ generalisedXi K p z) (generalisedEta p) := by rfl

@[simp, grind =]
theorem planarXi_generalisedGenerator (K p z u : ℝ) :
    planarXi (generalisedGenerator K p) z u = generalisedXi K p z := by
  rw [generalisedGenerator_def, planarXi_planarField]

@[simp, grind =]
theorem planarEta_generalisedGenerator (K p z u : ℝ) :
    planarEta (generalisedGenerator K p) z u = generalisedEta p z u := by
  rw [generalisedGenerator_def, planarEta_planarField]

/-- The generalised generator $X_G$ is the fibre-preserving generator with
$\xi(z) = -K\exp(pz)$ and $f(z) = \exp(pz)$. -/
theorem generalisedGenerator_eq_fibrePreserving (K p : ℝ) :
    generalisedGenerator K p =
      fibrePreservingGenerator (generalisedXi K p) (fun z ↦ Real.exp (p * z)) := by
  apply planarField_ext <;> intro z u
  · simp
  · simp [generalisedEta_def, mul_comm]

/-- Integrating factor $\nu(z) = \exp(-z / K)$ satisfying $\nu'(z) / \nu(z) = f(z) / \xi(z) =
-1 / K$ for $\xi(z) = -K\exp(pz)$ and $f(z) = \exp(pz)$. -/
noncomputable def fibrePreservingIntegratingFactor (K z : ℝ) : ℝ :=
  Real.exp (-(z / K))

theorem fibrePreservingIntegratingFactor_def (K z : ℝ) :
    fibrePreservingIntegratingFactor K z = Real.exp (-(z / K)) := by rfl

@[simp, grind =]
theorem fibrePreservingIntegratingFactor_apply (K z : ℝ) :
    fibrePreservingIntegratingFactor K z = Real.exp (-(z / K)) := by rfl

/-- Derivative identity $\nu'(z) = \frac{\exp(pz)}{-K\exp(pz)} \nu(z)$ for the integrating factor
$\nu(z) = \exp(-z / K)$ when $K \neq 0$. -/
theorem deriv_fibrePreservingIntegratingFactor {K : ℝ} (p z : ℝ) (hK : K ≠ 0) :
    deriv (fibrePreservingIntegratingFactor K) z =
      (Real.exp (p * z) / generalisedXi K p z) * fibrePreservingIntegratingFactor K z := by
  have hd : HasDerivAt (fibrePreservingIntegratingFactor K)
      (Real.exp (-(z / K)) * (-(1 / K))) z := by
    have hlin := ((hasDerivAt_id z).div_const K).neg
    convert hlin.exp using 1 <;> rfl
  rw [hd.deriv, fibrePreservingIntegratingFactor_def, generalisedXi_def]
  have hexp : Real.exp (p * z) ≠ 0 := Real.exp_ne_zero _
  field_simp

/-- Logarithmic derivative identity $\nu'(z) / \nu(z) = \exp(pz) / (-K\exp(pz))$ for
$\nu(z) = \exp(-z / K)$ and $K \neq 0$. -/
theorem deriv_div_fibrePreservingIntegratingFactor {K : ℝ} (p z : ℝ) (hK : K ≠ 0) :
    deriv (fibrePreservingIntegratingFactor K) z / fibrePreservingIntegratingFactor K z =
      Real.exp (p * z) / generalisedXi K p z := by
  rw [deriv_fibrePreservingIntegratingFactor p z hK, fibrePreservingIntegratingFactor_def]
  have hnu : Real.exp (-(z / K)) ≠ 0 := Real.exp_ne_zero _
  field_simp

/-- The integrating factor $\nu(z) = \exp(-z / K)$ satisfies
`QCalculus.IsClassicalIntegratingFactor` for the coefficient ratio
$f(z) / \xi(z) = \exp(pz) / (-K\exp(pz))$ on any subset $S \subseteq \mathbb{R}$ when
$K \neq 0$. -/
theorem isClassicalIntegratingFactor_fibrePreserving {K : ℝ} (p : ℝ) (S : Set ℝ) (hK : K ≠ 0) :
    QCalculus.IsClassicalIntegratingFactor
      (fun z ↦ Real.exp (p * z) / generalisedXi K p z)
      (fibrePreservingIntegratingFactor K) S :=
  fun z _ ↦ deriv_fibrePreservingIntegratingFactor p z hK

/-- Pointwise Lie bracket action of $X_z = \partial_z$ on a fibre-preserving generator
$\xi(z)\partial_z + f(z)u\partial_u$ at points where $\xi$ and $f$ are differentiable. -/
theorem lieBracket_translation_fibrePreserving_at {xi f : ℝ → ℝ} {z : ℝ}
    (hxi : DifferentiableAt ℝ xi z) (hf : DifferentiableAt ℝ f z) (x : Fin 1 → ℝ) :
    (translationGenerator.lieBracket (fibrePreservingGenerator xi f)).xi z x = deriv xi z ∧
      (∀ μ : Fin 1,
        (translationGenerator.lieBracket (fibrePreservingGenerator xi f)).eta z x μ =
          deriv f z * x μ) := by
  have hxi_p : DifferentiableAt ℝ (fun p : ℝ × (Fin 1 → ℝ) ↦ xi p.1) (z, x) :=
    hxi.comp (z, x) differentiableAt_fst
  have hf_p : DifferentiableAt ℝ
      (fun p : ℝ × (Fin 1 → ℝ) ↦ f p.1 * p.2 0) (z, x) := by
    have hp2 : DifferentiableAt ℝ (fun p : ℝ × (Fin 1 → ℝ) ↦ p.2 0) (z, x) :=
      ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
        (ContinuousLinearMap.snd ℝ ℝ (Fin 1 → ℝ))).differentiableAt
    exact (hf.comp (z, x) differentiableAt_fst).mul hp2
  have hact_xi :
      translationGenerator.actionBase (fun p : ℝ × (Fin 1 → ℝ) ↦ xi p.1) z x = deriv xi z := by
    rw [translationGenerator_def, (Manifold.PointVectorField.paramTrans 1).actionBase_eq_coord_sum
      hxi_p]
    simp only [Manifold.PointVectorField.paramTrans_xi, Manifold.PointVectorField.paramTrans_eta,
      Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, one_mul, Manifold.paramPartial_def]
  have hact_eta :
      translationGenerator.actionBase (fun p : ℝ × (Fin 1 → ℝ) ↦ f p.1 * p.2 0) z x =
        deriv f z * x 0 := by
    rw [translationGenerator_def, (Manifold.PointVectorField.paramTrans 1).actionBase_eq_coord_sum
      hf_p]
    simp only [Manifold.PointVectorField.paramTrans_xi, Manifold.PointVectorField.paramTrans_eta,
      Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, one_mul, Manifold.paramPartial_def]
    exact (hf.hasDerivAt.mul_const (x 0)).deriv
  have hc1 : (fibrePreservingGenerator xi f).actionBase (fun _ ↦ (1 : ℝ)) z x = 0 := by
    simp [Manifold.PointVectorField.actionBase_def]
  have hc0 : (fibrePreservingGenerator xi f).actionBase (fun _ ↦ (0 : ℝ)) z x = 0 := by
    simp [Manifold.PointVectorField.actionBase_def]
  refine ⟨?_, ?_⟩
  · rw [Manifold.PointVectorField.lieBracket_xi]
    have hxi_f : (fun p : ℝ × (Fin 1 → ℝ) ↦ (fibrePreservingGenerator xi f).xi p.1 p.2) =
        fun p ↦ xi p.1 := by
      ext p; rw [fibrePreservingGenerator_def, planarField_xi]
    have hxi_t : (fun p : ℝ × (Fin 1 → ℝ) ↦ translationGenerator.xi p.1 p.2) =
        fun _ ↦ (1 : ℝ) := by
      ext p; rw [translationGenerator_def]; simp
    rw [hxi_f, hxi_t, hact_xi, hc1, sub_zero]
  · intro μ
    rw [Fin.eq_zero μ, Manifold.PointVectorField.lieBracket_eta]
    have heta_f : (fun p : ℝ × (Fin 1 → ℝ) ↦ (fibrePreservingGenerator xi f).eta p.1 p.2 0) =
        fun p ↦ f p.1 * p.2 0 := by
      ext p; rw [fibrePreservingGenerator_def, planarField_eta]
    have heta_t : (fun p : ℝ × (Fin 1 → ℝ) ↦ translationGenerator.eta p.1 p.2 0) =
        fun _ ↦ (0 : ℝ) := by
      ext p; rw [translationGenerator_def]; simp
    rw [heta_f, heta_t, hact_eta, hc0, sub_zero]

/-- The Lie bracket of $X_z = \partial_z$ with a differentiable fibre-preserving generator
$\xi(z)\partial_z + f(z)u\partial_u$ differentiates its coefficient functions:
$[X_z, \xi(z)\partial_z + f(z)u\partial_u] = \xi'(z)\partial_z + f'(z)u\partial_u$. -/
theorem lieBracket_translation_fibrePreserving {xi f : ℝ → ℝ}
    (hxi : Differentiable ℝ xi) (hf : Differentiable ℝ f) :
    translationGenerator.lieBracket (fibrePreservingGenerator xi f) =
      fibrePreservingGenerator (deriv xi) (deriv f) := by
  ext z x μ
  · rw [(lieBracket_translation_fibrePreserving_at (hxi z) (hf z) x).1,
      fibrePreservingGenerator_def, planarField_xi]
  · rw [Fin.eq_zero μ, (lieBracket_translation_fibrePreserving_at (hxi z) (hf z) x).2 0,
      fibrePreservingGenerator_def, planarField_eta]

/-- The commutation relation $[X_z, X_G] = p X_G$ for a differentiable fibre-preserving generator
$X_G = \xi(z)\partial_z + f(z)u\partial_u$ holds if and only if $\xi' = p \xi$ and $f' = p f$
pointwise on $\mathbb{R}$. -/
theorem lieBracket_translation_fibrePreserving_eq_smul_iff {xi f : ℝ → ℝ}
    (hxi : Differentiable ℝ xi) (hf : Differentiable ℝ f) (p : ℝ) :
    translationGenerator.lieBracket (fibrePreservingGenerator xi f) =
        p • fibrePreservingGenerator xi f ↔
      (∀ z, deriv xi z = p * xi z) ∧ (∀ z, deriv f z = p * f z) := by
  rw [lieBracket_translation_fibrePreserving hxi hf]
  constructor
  · intro h
    refine ⟨fun z ↦ ?_, fun z ↦ ?_⟩
    · have h' := congr_arg (fun W ↦ planarXi W z 0) h
      simpa using h'
    · have h' := congr_arg (fun W ↦ planarEta W z 1) h
      simpa using h'
  · rintro ⟨hxi_ode, hf_ode⟩
    apply planarField_ext <;> intro z u
    · simp [hxi_ode z]
    · simp [hf_ode z, mul_assoc]

private lemma hasDerivAt_exp_const_mul (p z : ℝ) :
    HasDerivAt (fun z' ↦ Real.exp (p * z')) (p * Real.exp (p * z)) z := by
  have hlin : HasDerivAt (fun z' ↦ p * z') p z := by
    simpa using (hasDerivAt_id z).const_mul p
  have hexp := hlin.exp
  rw [mul_comm] at hexp
  exact hexp

private lemma deriv_exp_const_mul (p z : ℝ) :
    deriv (fun z' ↦ Real.exp (p * z')) z = p * Real.exp (p * z) :=
  (hasDerivAt_exp_const_mul p z).deriv

private lemma hasDerivAt_generalisedXi (K p z : ℝ) :
    HasDerivAt (generalisedXi K p) (p * generalisedXi K p z) z := by
  have h : HasDerivAt (fun z' ↦ -K * Real.exp (p * z')) (-K * (p * Real.exp (p * z))) z :=
    (hasDerivAt_exp_const_mul p z).const_mul (-K)
  have h_eq : -K * (p * Real.exp (p * z)) = p * generalisedXi K p z := by
    rw [generalisedXi_def]
    ring
  rw [h_eq] at h
  exact h

@[simp, grind =]
theorem deriv_generalisedXi (K p z : ℝ) :
    deriv (generalisedXi K p) z = p * generalisedXi K p z :=
  (hasDerivAt_generalisedXi K p z).deriv

/-- Fundamental commutation relation $[X_z, X_G] = p X_G$ between the translation generator $X_z$
and the generalised generator $X_G$. -/
@[simp, grind =]
theorem lieBracket_translation_generalised (K p : ℝ) :
    translationGenerator.lieBracket (generalisedGenerator K p) =
      p • generalisedGenerator K p := by
  have hxi : Differentiable ℝ (generalisedXi K p) := fun z ↦
    (hasDerivAt_generalisedXi K p z).differentiableAt
  have hf : Differentiable ℝ (fun z ↦ Real.exp (p * z)) := fun z ↦
    (hasDerivAt_exp_const_mul p z).differentiableAt
  rw [generalisedGenerator_eq_fibrePreserving]
  rw [lieBracket_translation_fibrePreserving_eq_smul_iff hxi hf]
  exact ⟨fun z ↦ deriv_generalisedXi K p z, fun z ↦ deriv_exp_const_mul p z⟩

/-- Antisymmetric commutation relation $[X_G, X_z] = -p X_G$. -/
@[simp, grind =]
theorem lieBracket_generalised_translation (K p : ℝ) :
    (generalisedGenerator K p).lieBracket translationGenerator =
      (-p) • generalisedGenerator K p := by
  rw [Manifold.PointVectorField.lieBracket_skew, lieBracket_translation_generalised, neg_smul]

end Papers.arxiv_2310_08296
