module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Cherniha, "Comments on the paper
   \"Solutions of Multitime Reaction-Diffusion PDE\"", arXiv:2302.12608,
   https://arxiv.org/abs/2302.12608v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_12608/README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.Calculus.CoordinateDeriv

import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Spatial Jets and Multitime Transport Operators

This module defines the order-`n` spatial jet $(g(x), g'(x), \dots, g^{(n-1)}(x))$ on
`TauCeti.CoordinateSpace n` and the variable-coefficient and canonical constant-coefficient
first-order multitime transport operators on `TauCeti.CoordinateSpace m`, together with their
translation invariance, germ locality, Fréchet directional representations, and linearity lemmas.

## Main declarations

* `Papers.arxiv_2302_12608.spatialJet`: order-`n` spatial jet at `x : ℝ`.
* `Papers.arxiv_2302_12608.spatialJet_two_eq`: two-component representation $(g(x), g'(x))$.
* `Papers.arxiv_2302_12608.spatialJet_comp_add_right`: translation invariance of `spatialJet`.
* `Papers.arxiv_2302_12608.multitimeTransportOp`: weighted multitime first-order operator
  $\sum_{i=1}^m h^i(t)\,\partial_{t^i} w(t)$.
* `Papers.arxiv_2302_12608.canonicalMultitimeOp`: canonical constant-coefficient multitime
  operator $\sum_{i=1}^m \partial_{\tau^i} w(\tau)$.
* `Papers.arxiv_2302_12608.multitimeTransportOp_eq_fderiv`,
  `Papers.arxiv_2302_12608.canonicalMultitimeOp_eq_fderiv`: directional derivative
  representations via `fderiv`.

## Source correspondence

* Source file: `main.tex`.
* `\label{1}`: `Papers.arxiv_2302_12608.spatialJet`,
  `Papers.arxiv_2302_12608.multitimeTransportOp`.
* `\label{2}`: `Papers.arxiv_2302_12608.canonicalMultitimeOp`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_12608

open Set Filter Topology TauCeti

section SpatialJetAndOperators

variable {m n : ℕ}

/-- The order-`n` spatial jet $(g(x), g'(x), \dots, g^{(n-1)}(x)) \in \mathbb{R}^n$ of a scalar
function $g : \mathbb{R} \to \mathbb{R}$ at $x \in \mathbb{R}$. -/
def spatialJet (n : ℕ) (g : ℝ → ℝ) (x : ℝ) : CoordinateSpace n :=
  WithLp.toLp 2 fun j : Fin n ↦ iteratedDeriv j.1 g x

theorem spatialJet_def (n : ℕ) (g : ℝ → ℝ) (x : ℝ) :
    spatialJet n g x = WithLp.toLp 2 fun j : Fin n ↦ iteratedDeriv j.1 g x := (rfl)

@[simp, grind =]
theorem spatialJet_apply (n : ℕ) (g : ℝ → ℝ) (x : ℝ) (j : Fin n) :
    spatialJet n g x j = iteratedDeriv j.1 g x := (rfl)

/-- Zeroth coordinate of the second-order spatial jet `spatialJet 2 g x`. -/
theorem spatialJet_two_zero (g : ℝ → ℝ) (x : ℝ) :
    spatialJet 2 g x 0 = g x := by simp [spatialJet_apply]

/-- First coordinate of the second-order spatial jet `spatialJet 2 g x`. -/
theorem spatialJet_two_one (g : ℝ → ℝ) (x : ℝ) :
    spatialJet 2 g x 1 = deriv g x := by simp [spatialJet_apply]

/-- Explicit two-component representation $(g(x), g'(x))$ of `spatialJet 2 g x`. -/
theorem spatialJet_two_eq (g : ℝ → ℝ) (x : ℝ) :
    spatialJet 2 g x = WithLp.toLp 2 ![g x, deriv g x] := by
  ext j; fin_cases j <;> simp [spatialJet_apply]

/-- Right-translation invariance of the order-`n` spatial jet. -/
@[simp]
theorem spatialJet_comp_add_right (n : ℕ) (g : ℝ → ℝ) (c x : ℝ) :
    spatialJet n (fun y ↦ g (y + c)) x = spatialJet n g (x + c) := by
  ext j; simp [spatialJet_apply, iteratedDeriv_comp_add_const]

/-- Left-translation invariance of the order-`n` spatial jet. -/
@[simp]
theorem spatialJet_comp_add_left (n : ℕ) (g : ℝ → ℝ) (c x : ℝ) :
    spatialJet n (fun y ↦ g (c + y)) x = spatialJet n g (c + x) := by simp [add_comm c]

/-- Germ locality of `spatialJet`: functions agreeing near `x` have equal order-`n` jets at `x`. -/
theorem spatialJet_congr_of_eventuallyEq {g₁ g₂ : ℝ → ℝ} {x : ℝ} (h : g₁ =ᶠ[𝓝 x] g₂) :
    spatialJet n g₁ x = spatialJet n g₂ x := by
  ext j; exact (h.iteratedDeriv j.1).eq_of_nhds

/-- The variable-coefficient multitime first-order linear transport operator
$\sum_{i=1}^m h^i(t)\,\frac{\partial w}{\partial t^i}(t)$ on `CoordinateSpace m`. -/
def multitimeTransportOp (h : Fin m → CoordinateSpace m → ℝ)
    (w : CoordinateSpace m → ℝ) (t : CoordinateSpace m) : ℝ :=
  ∑ i : Fin m, h i t * coordinateDeriv [i] w t

theorem multitimeTransportOp_def (h : Fin m → CoordinateSpace m → ℝ)
    (w : CoordinateSpace m → ℝ) (t : CoordinateSpace m) :
    multitimeTransportOp h w t = ∑ i : Fin m, h i t * coordinateDeriv [i] w t := (rfl)

theorem multitimeTransportOp_apply (h : Fin m → CoordinateSpace m → ℝ)
    (w : CoordinateSpace m → ℝ) (t : CoordinateSpace m) :
    multitimeTransportOp h w t = ∑ i : Fin m, h i t * coordinateDeriv [i] w t := (rfl)

/-- The canonical constant-coefficient multitime transport operator
$\sum_{i=1}^m \frac{\partial w}{\partial \tau^i}(\tau)$ on `CoordinateSpace m`. -/
def canonicalMultitimeOp (w : CoordinateSpace m → ℝ) (τ : CoordinateSpace m) : ℝ :=
  ∑ i : Fin m, coordinateDeriv [i] w τ

theorem canonicalMultitimeOp_def (w : CoordinateSpace m → ℝ) (τ : CoordinateSpace m) :
    canonicalMultitimeOp w τ = ∑ i : Fin m, coordinateDeriv [i] w τ := (rfl)

theorem canonicalMultitimeOp_apply (w : CoordinateSpace m → ℝ) (τ : CoordinateSpace m) :
    canonicalMultitimeOp w τ = ∑ i : Fin m, coordinateDeriv [i] w τ := (rfl)

@[simp, grind =]
theorem multitimeTransportOp_const_one (w : CoordinateSpace m → ℝ) (τ : CoordinateSpace m) :
    multitimeTransportOp (fun _ _ ↦ 1) w τ = canonicalMultitimeOp w τ := by
  simp [multitimeTransportOp_def, canonicalMultitimeOp_def]

@[simp]
theorem multitimeTransportOp_const (h : Fin m → CoordinateSpace m → ℝ) (c : ℝ)
    (t : CoordinateSpace m) : multitimeTransportOp h (fun _ ↦ c) t = 0 := by
  simp [multitimeTransportOp_def, coordinateDeriv_const]

@[simp]
theorem canonicalMultitimeOp_const (c : ℝ) (τ : CoordinateSpace m) :
    canonicalMultitimeOp (fun _ ↦ c) τ = 0 := by
  rw [← multitimeTransportOp_const_one, multitimeTransportOp_const]

@[simp]
theorem multitimeTransportOp_const_mul (h : Fin m → CoordinateSpace m → ℝ) (c : ℝ)
    (w : CoordinateSpace m → ℝ) (t : CoordinateSpace m) :
    multitimeTransportOp h (fun s ↦ c * w s) t = c * multitimeTransportOp h w t := by
  have hw : (fun s ↦ c * w s) = c • w := rfl
  simp only [multitimeTransportOp_def, hw, coordinateDeriv_const_smul, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp]
theorem canonicalMultitimeOp_const_mul (c : ℝ) (w : CoordinateSpace m → ℝ)
    (τ : CoordinateSpace m) :
    canonicalMultitimeOp (fun s ↦ c * w s) τ = c * canonicalMultitimeOp w τ := by
  rw [← multitimeTransportOp_const_one, multitimeTransportOp_const_mul,
    multitimeTransportOp_const_one]

/-- Germ locality of `multitimeTransportOp` at `t`. -/
theorem multitimeTransportOp_congr_of_eventuallyEq (h : Fin m → CoordinateSpace m → ℝ)
    {w₁ w₂ : CoordinateSpace m → ℝ} {t : CoordinateSpace m} (hw : w₁ =ᶠ[𝓝 t] w₂) :
    multitimeTransportOp h w₁ t = multitimeTransportOp h w₂ t := by
  simp only [multitimeTransportOp_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [(hw.coordinateDeriv [i]).eq_of_nhds]

/-- Germ locality of `canonicalMultitimeOp` at `τ`. -/
theorem canonicalMultitimeOp_congr_of_eventuallyEq {w₁ w₂ : CoordinateSpace m → ℝ}
    {τ : CoordinateSpace m} (hw : w₁ =ᶠ[𝓝 τ] w₂) :
    canonicalMultitimeOp w₁ τ = canonicalMultitimeOp w₂ τ := by
  rw [← multitimeTransportOp_const_one, multitimeTransportOp_congr_of_eventuallyEq _ hw,
    multitimeTransportOp_const_one]

/-- First-order coordinate derivative as a one-dimensional directional derivative along the `i`-th
standard basis line $s \mapsto t + s e_i$ at $s = 0$. -/
theorem coordinateDeriv_singleton_eq_deriv_line {w : CoordinateSpace m → ℝ}
    {t : CoordinateSpace m} (hw : DifferentiableAt ℝ w t) (i : Fin m) :
    coordinateDeriv [i] w t = deriv (fun s : ℝ ↦ w (t + s • EuclideanSpace.single i 1)) 0 := by
  have hline : HasDerivAt (fun s : ℝ ↦ t + s • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add t
  have hcomp : HasDerivAt (fun s : ℝ ↦ w (t + s • EuclideanSpace.single i 1))
      (fderiv ℝ w t (EuclideanSpace.single i 1)) 0 :=
    hw.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  rw [coordinateDeriv_cons, coordinateDeriv_nil, hcomp.deriv]

/-- Fréchet directional representation of `multitimeTransportOp`: at any differentiability point
`t` of `w`, `multitimeTransportOp h w t` equals `fderiv ℝ w t` evaluated on
$(h^1(t), \dots, h^m(t)) \in \mathbb{R}^m$. -/
theorem multitimeTransportOp_eq_fderiv {h : Fin m → CoordinateSpace m → ℝ}
    {w : CoordinateSpace m → ℝ} {t : CoordinateSpace m} (hw : DifferentiableAt ℝ w t) :
    multitimeTransportOp h w t = fderiv ℝ w t (WithLp.toLp 2 fun i ↦ h i t) := by
  have := hw
  rw [(fderiv ℝ w t).apply_eq_sum_single (WithLp.toLp 2 fun i ↦ h i t), multitimeTransportOp_def]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [coordinateDeriv_cons]

/-- Fréchet directional representation of `canonicalMultitimeOp`: at any differentiability point
`τ` of `w`, `canonicalMultitimeOp w τ` equals `fderiv ℝ w τ` evaluated on $(1, \dots, 1)$. -/
theorem canonicalMultitimeOp_eq_fderiv {w : CoordinateSpace m → ℝ} {τ : CoordinateSpace m}
    (hw : DifferentiableAt ℝ w τ) :
    canonicalMultitimeOp w τ = fderiv ℝ w τ (WithLp.toLp 2 fun _ ↦ 1) := by
  rw [← multitimeTransportOp_const_one, multitimeTransportOp_eq_fderiv hw]

/-- Additivity of `multitimeTransportOp` at a common differentiability point `t`. -/
theorem multitimeTransportOp_add (h : Fin m → CoordinateSpace m → ℝ)
    {w₁ w₂ : CoordinateSpace m → ℝ} {t : CoordinateSpace m}
    (hw₁ : DifferentiableAt ℝ w₁ t) (hw₂ : DifferentiableAt ℝ w₂ t) :
    multitimeTransportOp h (fun s ↦ w₁ s + w₂ s) t =
      multitimeTransportOp h w₁ t + multitimeTransportOp h w₂ t := by
  have hsum : (fun s ↦ w₁ s + w₂ s) = w₁ + w₂ := rfl
  rw [hsum, multitimeTransportOp_eq_fderiv (hw₁.add hw₂), multitimeTransportOp_eq_fderiv hw₁,
    multitimeTransportOp_eq_fderiv hw₂, fderiv_add hw₁ hw₂, add_apply]

/-- Additivity of `canonicalMultitimeOp` at a common differentiability point `τ`. -/
theorem canonicalMultitimeOp_add {w₁ w₂ : CoordinateSpace m → ℝ} {τ : CoordinateSpace m}
    (hw₁ : DifferentiableAt ℝ w₁ τ) (hw₂ : DifferentiableAt ℝ w₂ τ) :
    canonicalMultitimeOp (fun s ↦ w₁ s + w₂ s) τ =
      canonicalMultitimeOp w₁ τ + canonicalMultitimeOp w₂ τ := by
  rw [← multitimeTransportOp_const_one, multitimeTransportOp_add _ hw₁ hw₂,
    multitimeTransportOp_const_one, multitimeTransportOp_const_one]

/-- First-argument slice differentiability from joint differentiability of `Function.uncurry u`. -/
theorem differentiableAt_fst_of_uncurry {u : CoordinateSpace m → ℝ → ℝ}
    {p : CoordinateSpace m × ℝ} (hu : DifferentiableAt ℝ (Function.uncurry u) p) :
    DifferentiableAt ℝ (fun t ↦ u t p.2) p.1 := by
  change DifferentiableAt ℝ (Function.uncurry u ∘ fun t ↦ (t, p.2)) p.1
  exact hu.comp p.1 (differentiableAt_id.prodMk (differentiableAt_const p.2))

/-- Second-argument slice differentiability from joint differentiability of `Function.uncurry u`. -/
theorem differentiableAt_snd_of_uncurry {u : CoordinateSpace m → ℝ → ℝ}
    {p : CoordinateSpace m × ℝ} (hu : DifferentiableAt ℝ (Function.uncurry u) p) :
    DifferentiableAt ℝ (u p.1) p.2 := by
  change DifferentiableAt ℝ (Function.uncurry u ∘ fun x ↦ (p.1, x)) p.2
  exact hu.comp p.2 ((differentiableAt_const p.1).prodMk differentiableAt_id)

end SpatialJetAndOperators

end Papers.arxiv_2302_12608
