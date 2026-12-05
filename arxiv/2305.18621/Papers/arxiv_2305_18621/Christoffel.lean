/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yekun Yang, Xiao Zhang, "Geodesics on
   metrics of Eguchi-Hanson type", arXiv:2305.18621 (v1), https://arxiv.org/abs/2305.18621v1, DOI:
   https://doi.org/10.1140/epjc/s10052-023-11762-x. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_18621/README.md.
-/

public import Papers.arxiv_2305_18621.Metric
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Maximal
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Christoffel

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Christoffel Symbols and Geodesic Equations for Metrics of Eguchi-Hanson Type

This module computes the Christoffel symbols of the Levi-Civita connection of the Eguchi-Hanson-type
metric in coordinates `(r, θ, φ, ψ)` and proves the equivalence between the intrinsic manifold
geodesic predicate `TauCeti.Manifold.IsGeodesicCurveOn` on `EguchiHansonSpace` and the coupled
second-order coordinate ODE system `\ref{eqa}`–`\ref{eqd}` of Section 2.

## Main declarations

* `Papers.arxiv_2305_18621.eguchiHansonChristoffel`: the explicit coordinate Christoffel bilinear
  map `Γ^k_{ij}` from Section 2.
* `Papers.arxiv_2305_18621.christoffelSecondKind_eguchiHansonBilin`: identification of
  `TauCeti.Manifold.christoffelSecondKind (eguchiHansonBilin f) x` with
  `eguchiHansonChristoffel f (deriv f) x` on `EguchiHansonDomain`.
* `Papers.arxiv_2305_18621.christoffelSymbol_eguchiHansonSpace`: identification of the Levi-Civita
  connection's `TauCeti.Manifold.christoffelSymbol` on `EguchiHansonSpace` with the Section 2
  component formulas.
* `Papers.arxiv_2305_18621.EguchiHansonGeodesicODE`: the four coordinate geodesic equations
  `\ref{eqa}`–`\ref{eqd}`.
* `Papers.arxiv_2305_18621.isGeodesicCurveOn_eguchiHansonSpace_iff` and
  `Papers.arxiv_2305_18621.mkEguchiHansonCurve_isGeodesicCurveOn_iff`: equivalence between
  `TauCeti.Manifold.IsGeodesicCurveOn` and `EguchiHansonGeodesicODE` on open parameter sets.
* `Papers.arxiv_2305_18621.exists_eguchiHansonGeodesic_Ioo`: local initial-value existence of
  geodesics on `EguchiHansonSpace` with prescribed initial coordinates and coordinate velocities.

## Source correspondence

* Section 2 of `arXiv:2305.18621v1`: the 14 nonvanishing Christoffel symbol formulas `Γ^r_{rr}`
  through `Γ^ψ_{θψ}` and the geodesic ODE system `\ref{eqa}`, `\ref{eqb}`, `\ref{eqc}`, `\ref{eqd}`.

## Formalization Notes

* None in Section 2.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Function Manifold Real Set TauCeti TopologicalSpace
open scoped ContDiff Manifold Matrix Topology

namespace Papers.arxiv_2305_18621

/-! ### Explicit Coordinate Christoffel Bilinear Map -/

private def coordCLM' (i : Fin 4) : CoordSpace →L[ℝ] ℝ :=
  EuclideanSpace.proj i

@[simp]
private theorem coordCLM'_apply (i : Fin 4) (x : CoordSpace) : coordCLM' i x = x i :=
  (rfl)

private def coordSymPair (i j : Fin 4) : CoordSpace →L[ℝ] CoordSpace →L[ℝ] ℝ :=
  if i = j then
    (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (coordCLM' i) (coordCLM' j)
  else
    (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (coordCLM' i) (coordCLM' j) +
      (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (coordCLM' j) (coordCLM' i)

private def christoffelTerm (i j k : Fin 4) (c : ℝ) :
    CoordSpace →L[ℝ] CoordSpace →L[ℝ] CoordSpace :=
  ContinuousLinearMap.compL ℝ CoordSpace ℝ CoordSpace
    ((1 : ℝ →L[ℝ] ℝ).smulRight (coordBasis k)) ∘L (c • coordSymPair i j)

@[simp]
private theorem christoffelTerm_apply (i j k : Fin 4) (c : ℝ) (u v : CoordSpace) (l : Fin 4) :
    christoffelTerm i j k c u v l =
      if k.1 = l.1 then c * (if i = j then u i * v j else u i * v j + u j * v i) else 0 := by
  simp only [christoffelTerm, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
    PiLp.smul_apply, coordBasis_apply, coordSymPair]
  split_ifs <;> simp [smul_eq_mul]

/-- Explicit coordinate Christoffel bilinear map `Γ(u, v)` encoding the 14 nonvanishing Christoffel
symbol components (plus symmetry `Γ^k_{ij} = Γ^k_{ji}`) in coordinates `(r, θ, φ, ψ)`:
* `Γ^r_{rr} = -f' / (2 f)`, `Γ^r_{θθ} = -(r / 4) f`,
  `Γ^r_{φφ} = -(f / 4) * (((r² f)' / 2) cos²θ + r sin²θ)`,
  `Γ^r_{φψ} = -(f (r² f)' / 8) cos θ`,
  `Γ^r_{ψψ} = -f (r² f)' / 8` (where `(r² f)' = 2 r f + r² f'`);
* `Γ^θ_{rθ} = 1 / r`, `Γ^θ_{φφ} = (f - 1) sin θ cos θ`,
  `Γ^θ_{φψ} = (f / 2) sin θ`;
* `Γ^φ_{rφ} = 1 / r`, `Γ^φ_{θφ} = (1 - f / 2) cot θ`,
  `Γ^φ_{θψ} = -f / (2 sin θ)`;
* `Γ^ψ_{rφ} = (f' / (2 f)) cos θ`, `Γ^ψ_{rψ} = 1 / r + f' / (2 f)`,
  `Γ^ψ_{θφ} = ((f - 1) cos²θ - 1) / (2 sin θ)`,
  `Γ^ψ_{θψ} = (f / 2) cot θ`. -/
def eguchiHansonChristoffel (f f' : ℝ → ℝ) (x : CoordSpace) :
    CoordSpace →L[ℝ] CoordSpace →L[ℝ] CoordSpace :=
  let r := x 0
  let θ := x 1
  let fr := f r
  let fpr := f' r
  let r2fp := 2 * r * fr + r ^ 2 * fpr
  christoffelTerm 0 0 0 (-fpr / (2 * fr)) +
    christoffelTerm 1 1 0 (-(r / 4) * fr) +
    christoffelTerm 2 2 0 (-(fr / 4) * ((r2fp / 2) * cos θ ^ 2 + r * sin θ ^ 2)) +
    christoffelTerm 2 3 0 (-(fr * r2fp / 8) * cos θ) +
    christoffelTerm 3 3 0 (-(fr * r2fp / 8)) +
    christoffelTerm 0 1 1 (1 / r) +
    christoffelTerm 2 2 1 ((fr - 1) * sin θ * cos θ) +
    christoffelTerm 2 3 1 ((fr / 2) * sin θ) +
    christoffelTerm 0 2 2 (1 / r) +
    christoffelTerm 1 2 2 ((1 - fr / 2) * (cos θ / sin θ)) +
    christoffelTerm 1 3 2 (-fr / (2 * sin θ)) +
    christoffelTerm 0 2 3 (fpr / (2 * fr) * cos θ) +
    christoffelTerm 0 3 3 (1 / r + fpr / (2 * fr)) +
    christoffelTerm 1 2 3 (((fr - 1) * cos θ ^ 2 - 1) / (2 * sin θ)) +
    christoffelTerm 1 3 3 ((fr / 2) * (cos θ / sin θ))

/-- Symmetry of `eguchiHansonChristoffel` in its two vector arguments. -/
theorem eguchiHansonChristoffel_comm (f f' : ℝ → ℝ) (x u v : CoordSpace) :
    eguchiHansonChristoffel f f' x u v = eguchiHansonChristoffel f f' x v u := by
  ext l
  fin_cases l <;>
    simp [eguchiHansonChristoffel, Fin.ext_iff, Nat.reduceEqDiff] <;> ring

/-- Evaluation of the radial component `(eguchiHansonChristoffel f f' x u u) 0`. -/
theorem eguchiHansonChristoffel_diag_zero (f f' : ℝ → ℝ) (x u : CoordSpace) :
    eguchiHansonChristoffel f f' x u u 0 =
      -(f' (x 0) / (2 * f (x 0))) * u 0 ^ 2 -
        (x 0 * f (x 0) / 4) * u 1 ^ 2 -
        (f (x 0) / 4) * (x 0 * sin (x 1) ^ 2 +
          ((2 * x 0 * f (x 0) + x 0 ^ 2 * f' (x 0)) / 2) * cos (x 1) ^ 2) * u 2 ^ 2 -
        (f (x 0) * (2 * x 0 * f (x 0) + x 0 ^ 2 * f' (x 0)) / 4) * cos (x 1) * u 2 * u 3 -
        (f (x 0) * (2 * x 0 * f (x 0) + x 0 ^ 2 * f' (x 0)) / 8) * u 3 ^ 2 := by
  have hv3 : (3 : Fin 4).val = 3 := rfl
  simp only [eguchiHansonChristoffel, PiLp.add_apply, add_apply, christoffelTerm_apply,
    Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two, hv3, Nat.reduceEqDiff, ↓reduceIte]
  ring

/-- Evaluation of the polar component `(eguchiHansonChristoffel f f' x u u) 1`. -/
theorem eguchiHansonChristoffel_diag_one (f f' : ℝ → ℝ) (x u : CoordSpace) :
    eguchiHansonChristoffel f f' x u u 1 =
      (2 / x 0) * u 0 * u 1 +
        (f (x 0) - 1) * sin (x 1) * cos (x 1) * u 2 ^ 2 +
        f (x 0) * sin (x 1) * u 2 * u 3 := by
  have hv3 : (3 : Fin 4).val = 3 := rfl
  simp only [eguchiHansonChristoffel, PiLp.add_apply, add_apply, christoffelTerm_apply,
    Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two, hv3, Nat.reduceEqDiff, ↓reduceIte]
  ring

/-- Evaluation of the azimuthal component `(eguchiHansonChristoffel f f' x u u) 2`. -/
theorem eguchiHansonChristoffel_diag_two (f f' : ℝ → ℝ) (x u : CoordSpace) :
    eguchiHansonChristoffel f f' x u u 2 =
      (2 / x 0) * u 0 * u 2 -
        (f (x 0) - 2) * (cos (x 1) / sin (x 1)) * u 2 * u 1 -
        (f (x 0) / sin (x 1)) * u 1 * u 3 := by
  have hv3 : (3 : Fin 4).val = 3 := rfl
  simp only [eguchiHansonChristoffel, PiLp.add_apply, add_apply, christoffelTerm_apply,
    Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two, hv3, Nat.reduceEqDiff, ↓reduceIte]
  ring

/-- Evaluation of the Hopf fiber component `(eguchiHansonChristoffel f f' x u u) 3`. -/
theorem eguchiHansonChristoffel_diag_three (f f' : ℝ → ℝ) (x u : CoordSpace) :
    eguchiHansonChristoffel f f' x u u 3 =
      (f' (x 0) / f (x 0)) * cos (x 1) * u 0 * u 2 +
        (2 / x 0 + f' (x 0) / f (x 0)) * u 0 * u 3 +
        (((f (x 0) - 1) * cos (x 1) ^ 2 - 1) / sin (x 1)) * u 1 * u 2 +
        f (x 0) * (cos (x 1) / sin (x 1)) * u 1 * u 3 := by
  have hv3 : (3 : Fin 4).val = 3 := rfl
  simp only [eguchiHansonChristoffel, PiLp.add_apply, add_apply, christoffelTerm_apply,
    Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two, hv3, Nat.reduceEqDiff, ↓reduceIte]
  ring

/-! ### Identification with `christoffelSecondKind` and `christoffelSymbol` -/

private theorem fderiv_eguchiHansonBilin_apply {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ioi 0))
    {x : CoordSpace} (hx : x ∈ EguchiHansonDomain f hf.continuousOn) (u v w : CoordSpace) :
    fderiv ℝ (eguchiHansonBilin f) x u v w =
      (-(deriv f (x 0) / f (x 0) ^ 2) * u 0) * (v 0 * w 0) +
        (x 0 / 2 * u 0) * (v 1 * w 1) +
        ((x 0 / 2 * (f (x 0) * cos (x 1) ^ 2 + sin (x 1) ^ 2) +
            x 0 ^ 2 / 4 * deriv f (x 0) * cos (x 1) ^ 2) * u 0 +
          (x 0 ^ 2 / 2 * (1 - f (x 0)) * sin (x 1) * cos (x 1)) * u 1) * (v 2 * w 2) +
        (((x 0 / 2 * f (x 0) + x 0 ^ 2 / 4 * deriv f (x 0)) * cos (x 1)) * u 0 -
          (x 0 ^ 2 / 4 * f (x 0) * sin (x 1)) * u 1) * (v 2 * w 3 + v 3 * w 2) +
        ((x 0 / 2 * f (x 0) + x 0 ^ 2 / 4 * deriv f (x 0)) * u 0) * (v 3 * w 3) := by
  let _ : NormedAddCommGroup (CoordSpace →L[ℝ] ℝ) := inferInstance
  let _ : NormedSpace ℝ (CoordSpace →L[ℝ] ℝ) := inferInstance
  let _ : NormedAddCommGroup (CoordSpace →L[ℝ] CoordSpace →L[ℝ] ℝ) := inferInstance
  let _ : NormedSpace ℝ (CoordSpace →L[ℝ] CoordSpace →L[ℝ] ℝ) := inferInstance
  rcases (mem_eguchiHansonDomain_iff hf.continuousOn).mp hx with ⟨hr, _, _, hfpos⟩
  have hf_diff : DifferentiableAt ℝ f (x 0) :=
    (hf.contDiffAt (isOpen_Ioi.mem_nhds hr)).differentiableAt (by simp)
  have hd_bilin : DifferentiableAt ℝ (eguchiHansonBilin f) x := by
    have hf_at : ContDiffAt ℝ ∞ (fun y : CoordSpace ↦ f (y 0)) x :=
      (hf.contDiffAt (isOpen_Ioi.mem_nhds hr)).comp x (coordCLM' 0).contDiff.contDiffAt
    have hfinv : ContDiffAt ℝ ∞ (fun y : CoordSpace ↦ (f (y 0))⁻¹) x := hf_at.inv hfpos.ne'
    have hr2 : ContDiffAt ℝ ∞ (fun y : CoordSpace ↦ y 0 ^ 2 / 4) x :=
      ((coordCLM' 0).contDiff.contDiffAt.pow 2).div_const 4
    have hcos : ContDiffAt ℝ ∞ (fun y : CoordSpace ↦ cos (y 1)) x :=
      contDiff_cos.contDiffAt.comp x (coordCLM' 1).contDiff.contDiffAt
    have hsin : ContDiffAt ℝ ∞ (fun y : CoordSpace ↦ sin (y 1)) x :=
      contDiff_sin.contDiffAt.comp x (coordCLM' 1).contDiff.contDiffAt
    have hc22 := hr2.mul ((hf_at.mul (hcos.pow 2)).add (hsin.pow 2))
    have hc23 := (hr2.mul hf_at).mul hcos
    have hc33 := hr2.mul hf_at
    have hcont : ContDiffAt ℝ ∞ (eguchiHansonBilin f) x := by
      have heq : (fun y : CoordSpace ↦
          (f (y 0))⁻¹ • coordSymPair 0 0 +
          (y 0 ^ 2 / 4) • coordSymPair 1 1 +
          (y 0 ^ 2 / 4 * (f (y 0) * cos (y 1) ^ 2 + sin (y 1) ^ 2)) • coordSymPair 2 2 +
          (y 0 ^ 2 / 4 * f (y 0) * cos (y 1)) • coordSymPair 2 3 +
          (y 0 ^ 2 / 4 * f (y 0)) • coordSymPair 3 3) = eguchiHansonBilin f := by
        funext y
        ext a b
        have hv3 : (3 : Fin 4).val = 3 := rfl
        simp only [eguchiHansonBilin_apply, add_apply, smul_apply, smul_eq_mul, coordSymPair,
          Fin.ext_iff, Fin.val_two, hv3, Nat.reduceEqDiff, ↓reduceIte,
          ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.mul_apply', coordCLM'_apply]
        ring
      rw [← heq]
      exact ((((hfinv.smul contDiffAt_const).add (hr2.smul contDiffAt_const)).add
        (hc22.smul contDiffAt_const)).add (hc23.smul contDiffAt_const)).add
        (hc33.smul contDiffAt_const)
    exact hcont.differentiableAt (by simp)
  have h1 : fderiv ℝ (fun y : CoordSpace ↦ eguchiHansonBilin f y v w) x u =
      fderiv ℝ (eguchiHansonBilin f) x u v w := by
    have ha := fderiv_clm_apply_const_apply
      (hd_bilin.clm_apply (differentiableAt_const v)) w u
    have hb := fderiv_clm_apply_const_apply hd_bilin v u
    exact ha.trans (congrArg (fun L : CoordSpace →L[ℝ] ℝ ↦ L w) hb)
  rw [← h1]
  have hdf : HasFDerivAt (fun y : CoordSpace ↦ f (y 0)) (deriv f (x 0) • coordCLM' 0) x := by
    refine (hf_diff.hasDerivAt.comp_hasFDerivAt x (coordCLM' 0).hasFDerivAt).congr_fderiv ?_
    ext z; simp [smul_eq_mul]
  have hdfinv : HasFDerivAt (fun y : CoordSpace ↦ (f (y 0))⁻¹)
      ((-(deriv f (x 0) / f (x 0) ^ 2)) • coordCLM' 0) x := by
    refine ((hasDerivAt_inv hfpos.ne').comp_hasFDerivAt x hdf).congr_fderiv ?_
    ext z
    simp [div_eq_mul_inv, smul_eq_mul]
    ring
  have hdr : HasFDerivAt (fun y : CoordSpace ↦ y 0) (coordCLM' 0) x := (coordCLM' 0).hasFDerivAt
  have hdr2 : HasFDerivAt (fun y : CoordSpace ↦ y 0 ^ 2 / 4) ((x 0 / 2) • coordCLM' 0) x := by
    have hpow : HasFDerivAt (fun y : CoordSpace ↦ y 0 ^ 2) ((2 • x 0 ^ (2 - 1)) • coordCLM' 0) x :=
      hdr.pow 2
    refine (hpow.mul_const (1 / 4 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by dsimp; ring) |>.congr_fderiv ?_
    ext z; simp [smul_eq_mul]; ring
  have hdcos : HasFDerivAt (fun y : CoordSpace ↦ cos (y 1)) ((-sin (x 1)) • coordCLM' 1) x := by
    refine ((hasDerivAt_cos (x 1)).comp_hasFDerivAt x (coordCLM' 1).hasFDerivAt).congr_fderiv ?_
    ext z; simp [smul_eq_mul]
  have hdsin : HasFDerivAt (fun y : CoordSpace ↦ sin (y 1)) (cos (x 1) • coordCLM' 1) x := by
    refine ((hasDerivAt_sin (x 1)).comp_hasFDerivAt x (coordCLM' 1).hasFDerivAt).congr_fderiv ?_
    ext z; simp [smul_eq_mul]
  have hsin2 : HasFDerivAt (fun y : CoordSpace ↦ sin (y 1) ^ 2)
      ((2 • sin (x 1) ^ (2 - 1)) • (cos (x 1) • coordCLM' 1)) x :=
    hdsin.pow 2
  have hlin1 : HasFDerivAt (fun y : CoordSpace ↦ v 3 + cos (y 1) * v 2)
      ((-sin (x 1) * v 2) • coordCLM' 1) x := by
    refine ((hasFDerivAt_const (v 3) x).add (hdcos.mul_const (v 2))).congr_fderiv ?_
    ext z; simp [smul_eq_mul]; ring
  have hlin2 : HasFDerivAt (fun y : CoordSpace ↦ w 3 + cos (y 1) * w 2)
      ((-sin (x 1) * w 2) • coordCLM' 1) x := by
    refine ((hasFDerivAt_const (w 3) x).add (hdcos.mul_const (w 2))).congr_fderiv ?_
    ext z; simp [smul_eq_mul]; ring
  have hrest := ((hasFDerivAt_const (v 1 * w 1) x).add (hsin2.mul_const (v 2 * w 2))).add
    ((hdf.mul hlin1).mul hlin2)
  have htot := ((hdfinv.mul_const (v 0 * w 0)).add (hdr2.mul hrest)).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ eguchiHansonBilin_apply f y v w)
  rw [htot.fderiv]
  simp only [Pi.add_apply, Pi.mul_apply, add_apply, smul_apply,
    zero_apply, coordCLM'_apply, smul_eq_mul]
  push_cast
  ring

/-- On `EguchiHansonDomain`, the Christoffel symbols of the second kind of `eguchiHansonBilin f`
equal `eguchiHansonChristoffel f (deriv f) x`. -/
theorem christoffelSecondKind_eguchiHansonBilin {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ioi 0))
    {x : CoordSpace} (hx : x ∈ EguchiHansonDomain f hf.continuousOn) :
    TauCeti.Manifold.christoffelSecondKind (eguchiHansonBilin f) x =
      eguchiHansonChristoffel f (deriv f) x := by
  have hsymm : (eguchiHansonBilin f x).toBilinForm.IsSymm := by
    constructor
    intro v w
    rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
      eguchiHansonBilin_apply, eguchiHansonBilin_apply]
    ring
  have hnd : (eguchiHansonBilin f x).toBilinForm.Nondegenerate := by
    have hpos : ∀ v : CoordSpace, v ≠ 0 → 0 < eguchiHansonBilin f x v v := by
      intro v hv
      rcases (mem_eguchiHansonDomain_iff hf.continuousOn).mp hx with ⟨hr, hθ0, hθπ, hfpos⟩
      have hsin : 0 < sin (x 1) := sin_pos_of_pos_of_lt_pi hθ0 hθπ
      rw [eguchiHansonBilin_apply]
      have t0 : 0 ≤ (f (x 0))⁻¹ * (v 0 * v 0) :=
        mul_nonneg (inv_nonneg.mpr hfpos.le) (mul_self_nonneg _)
      have t1 : 0 ≤ v 1 * v 1 := mul_self_nonneg _
      have t2 : 0 ≤ sin (x 1) ^ 2 * (v 2 * v 2) := mul_nonneg (sq_nonneg _) (mul_self_nonneg _)
      have t3 : 0 ≤ f (x 0) * (v 3 + cos (x 1) * v 2) * (v 3 + cos (x 1) * v 2) := by
        have : f (x 0) * (v 3 + cos (x 1) * v 2) * (v 3 + cos (x 1) * v 2) =
            f (x 0) * (v 3 + cos (x 1) * v 2) ^ 2 := by ring
        rw [this]; exact mul_nonneg hfpos.le (sq_nonneg _)
      have hr2 : 0 < x 0 ^ 2 / 4 := by positivity
      by_contra! hle
      have h0_zero : (f (x 0))⁻¹ * (v 0 * v 0) = 0 := by nlinarith
      have hv0 : v 0 = 0 := by
        rcases mul_eq_zero.mp h0_zero with h | h
        · exact absurd h (inv_pos.mpr hfpos).ne'
        · exact mul_self_eq_zero.mp h
      have hv1 : v 1 = 0 := mul_self_eq_zero.mp (by nlinarith)
      have hv2 : v 2 = 0 := by
        have : sin (x 1) ^ 2 * (v 2 * v 2) = 0 := by nlinarith
        rcases mul_eq_zero.mp this with h | h
        · exact absurd (sq_eq_zero_iff.mp h) hsin.ne'
        · exact mul_self_eq_zero.mp h
      have hv3 : v 3 = 0 := by
        have : f (x 0) * (v 3 + cos (x 1) * v 2) ^ 2 = 0 := by nlinarith
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h hfpos.ne'
        · have hsum := sq_eq_zero_iff.mp h
          rw [hv2, mul_zero, add_zero] at hsum; exact hsum
      apply hv; ext i; fin_cases i <;> simp [hv0, hv1, hv2, hv3]
    constructor <;>
    · intro v hv
      by_contra hv0
      exact (hpos v hv0).ne' (hv v)
  symm
  refine TauCeti.Manifold.eq_christoffelSecondKind_of_fderiv_apply_eq hsymm hnd
    (eguchiHansonChristoffel_comm f (deriv f) x) fun u v w ↦ ?_
  rw [fderiv_eguchiHansonBilin_apply hf hx u v w, eguchiHansonBilin_apply, eguchiHansonBilin_apply]
  rcases (mem_eguchiHansonDomain_iff hf.continuousOn).mp hx with ⟨hr, hθ0, hθπ, hfpos⟩
  have hsin : sin (x 1) ≠ 0 := (sin_pos_of_pos_of_lt_pi hθ0 hθπ).ne'
  have hr0 : x 0 ≠ 0 := hr.ne'
  have hf0 : f (x 0) ≠ 0 := hfpos.ne'
  have hv3 : (3 : Fin 4).val = 3 := rfl
  simp only [eguchiHansonChristoffel, PiLp.add_apply, add_apply, christoffelTerm_apply,
    Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two, hv3, Nat.reduceEqDiff, ↓reduceIte]
  have hsin2 : sin (x 1) ^ 2 = 1 - cos (x 1) ^ 2 := by
    linarith [sin_sq_add_cos_sq (x 1)]
  field_simp [hsin, hr0, hf0]
  have hsin3 : sin (x 1) ^ 3 = sin (x 1) * (1 - cos (x 1) ^ 2) := by
    rw [pow_succ', hsin2]
  ring_nf
  rw [hsin3, hsin2]
  ring

private theorem chartMetric_eguchiHansonSpace_eventuallyEq {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ioi 0)) (α y : EguchiHansonSpace f hf) :
    (TauCeti.Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle coordModel
      (EguchiHansonSpace f hf)).chartMetric α =ᶠ[𝓝 (extChartAt coordModel α y)]
      eguchiHansonBilin f := by
  have hyext : extChartAt coordModel α y = (y.ofWithMetric : CoordSpace) := by
    rw [TauCeti.WithMetric.extChartAt_apply]
    simp [extChartAt, Opens.chartAt_eq]
  rw [hyext]
  filter_upwards [(EguchiHansonDomain f hf.continuousOn).isOpen.mem_nhds y.ofWithMetric.2]
    with z hz
  let p : EguchiHansonSpace f hf := mkEguchiHansonPoint hf z hz
  have hpS : p ∈ (extChartAt coordModel α).source := by
    rw [extChartAt_source, TauCeti.WithMetric.mem_chartAt_source_iff]
    simp [Opens.chartAt_eq]
  have hp_val : (p.ofWithMetric : CoordSpace) = z := coe_mkEguchiHansonPoint hf z hz
  have hpz : extChartAt coordModel α p = z := by
    rw [TauCeti.WithMetric.extChartAt_apply]
    simpa [extChartAt, Opens.chartAt_eq] using hp_val
  ext u w
  rw [← hpz, TauCeti.Manifold.ContMDiffNondegenerateMetric.chartMetric_extChartAt_apply _ hpS,
    TauCeti.Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle_apply,
    eguchiHansonSpace_inner_eq]
  have hsymm_mvf (q : CoordSpace) :
      mvfderiv coordModel (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric) p
        ((trivializationAt CoordSpace (TangentSpace coordModel) α).symm p q) = q := by
    have hbase : p ∈ (trivializationAt CoordSpace (TangentSpace coordModel) α).baseSet := by
      simpa using hpS
    rw [← (trivializationAt CoordSpace (TangentSpace coordModel) α).symmL_apply (R := ℝ) hbase]
    have hpchart : p ∈ (chartAt CoordSpace α).source := by rwa [← extChartAt_source coordModel]
    rw [TangentBundle.symmL_trivializationAt hpchart, coordModel.range_eq_univ, mfderivWithin_univ]
    have hp' : (extChartAt coordModel α).symm (extChartAt coordModel α p) = p :=
      (extChartAt coordModel α).left_inv hpS
    have hdiff0 : MDifferentiableAt coordModel 𝓘(ℝ, CoordSpace)
        (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric) p :=
      (contMDiff_subtype_val.mdifferentiableAt one_ne_zero).comp p
        (TauCeti.WithMetric.contMDiff_ofWithMetric.mdifferentiableAt one_ne_zero)
    have hsymm_diff : MDifferentiableAt 𝓘(ℝ, CoordSpace) coordModel
        (extChartAt coordModel α).symm (extChartAt coordModel α p) := by
      have hzT : extChartAt coordModel α p ∈ (extChartAt coordModel α).target :=
        (extChartAt coordModel α).map_source hpS
      have h := mdifferentiableWithinAt_extChartAt_symm (I := coordModel) hzT
      rwa [coordModel.range_eq_univ, mdifferentiableWithinAt_univ] at h
    have hcomp := (mvfderiv_comp_apply_of_eq
      (g := Subtype.val ∘ TauCeti.WithMetric.ofWithMetric)
      (extChartAt coordModel α p) (hp'.symm ▸ hdiff0) hsymm_diff hp' q).symm
    refine hcomp.trans ?_
    rw [mvfderiv_eq_fderiv]
    have hev : ((Subtype.val ∘ TauCeti.WithMetric.ofWithMetric) ∘ (extChartAt coordModel α).symm)
        =ᶠ[𝓝 (extChartAt coordModel α p)] id := by
      rw [hpz]
      filter_upwards [(EguchiHansonDomain f hf.continuousOn).isOpen.mem_nhds hz] with z' hz'
      have hyS : (⟨z', hz'⟩ : EguchiHansonDomain f hf.continuousOn) ∈
          (chartAt CoordSpace α.ofWithMetric).source := by
        simp [Opens.chartAt_eq]
      have hyval : chartAt CoordSpace α.ofWithMetric ⟨z', hz'⟩ = z' := by
        simp [Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_coe]
      have hyT : z' ∈ (chartAt CoordSpace α.ofWithMetric).target :=
        hyval ▸ (chartAt CoordSpace α.ofWithMetric).map_source hyS
      have hsymm :
          (((extChartAt coordModel α.ofWithMetric).symm z' :
            EguchiHansonDomain f hf.continuousOn) : CoordSpace) = z' := by
        simpa [extChartAt, Opens.chartAt_eq] using
          (chartAt CoordSpace (α.ofWithMetric : CoordSpace)).subtypeRestr_symm_apply
            ⟨α.ofWithMetric⟩ hyT
      simpa [Function.comp_apply, TauCeti.WithMetric.extChartAt_symm_apply] using hsymm
    rw [hev.fderiv_eq, fderiv_id]
    rfl
  rw [hsymm_mvf u, hsymm_mvf w, hp_val, hpz]

/-- The Christoffel map of `leviCivitaConnection` on `EguchiHansonSpace f hf` in any chart
trivialization agrees with `eguchiHansonChristoffel f (deriv f)`. -/
theorem christoffelMap_eguchiHansonSpace {f : ℝ → ℝ} {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ CoordSpace) (hf : ContDiffOn ℝ ∞ f (Ioi 0))
    (α y : EguchiHansonSpace f hf) (v u : CoordSpace) :
    TauCeti.Manifold.christoffelMap b
        ((leviCivitaConnection coordModel (EguchiHansonSpace f hf)).isCovariantDerivativeOn
          (s := (trivializationAt CoordSpace (TangentSpace coordModel) α).baseSet)) y v u =
      eguchiHansonChristoffel f (deriv f) (y.ofWithMetric : CoordSpace) u v := by
  open TauCeti.Manifold.ContMDiffNondegenerateMetric in
  have hlc := isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection
    coordModel (EguchiHansonSpace f hf)
  have hy : y ∈ (extChartAt coordModel α).source := by
    rw [extChartAt_source, TauCeti.WithMetric.mem_chartAt_source_iff]
    simp [Opens.chartAt_eq]
  have hint : extChartAt coordModel α y ∈ interior (range coordModel) := by
    simp
  rw [hlc.christoffelMap_apply_eq_christoffelSecondKind b hy hint]
  have hev := chartMetric_eguchiHansonSpace_eventuallyEq hf α y
  have hfderiv : fderiv ℝ ((TauCeti.Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle
      coordModel (EguchiHansonSpace f hf)).chartMetric α) (extChartAt coordModel α y) =
      fderiv ℝ (eguchiHansonBilin f) (extChartAt coordModel α y) := hev.fderiv_eq
  have hval : (TauCeti.Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle
      coordModel (EguchiHansonSpace f hf)).chartMetric α (extChartAt coordModel α y) =
      eguchiHansonBilin f (extChartAt coordModel α y) := hev.self_of_nhds
  have hyext : extChartAt coordModel α y = (y.ofWithMetric : CoordSpace) := by
    rw [TauCeti.WithMetric.extChartAt_apply]
    simp [extChartAt, Opens.chartAt_eq]
  rw [TauCeti.Manifold.christoffelSecondKind_def, hval, hfderiv,
    ← TauCeti.Manifold.christoffelSecondKind_def, hyext,
    christoffelSecondKind_eguchiHansonBilin hf y.ofWithMetric.2]

/-- The scalar Christoffel symbols `christoffelSymbol` of `leviCivitaConnection` on
`EguchiHansonSpace f hf` in the coordinate basis `(∂_r, ∂_θ, ∂_φ, ∂_ψ)` equal the components of
`eguchiHansonChristoffel f (deriv f)`. -/
theorem christoffelSymbol_eguchiHansonSpace {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ioi 0))
    (α y : EguchiHansonSpace f hf) (i j k : Fin 4) :
    TauCeti.Manifold.christoffelSymbol coordModel coordBasis
        (trivializationAt CoordSpace (TangentSpace coordModel) α)
        (leviCivitaConnection coordModel (EguchiHansonSpace f hf)) i j k y =
      eguchiHansonChristoffel f (deriv f) (y.ofWithMetric : CoordSpace)
        (coordBasis i) (coordBasis j) k := by
  have hy : y ∈ (trivializationAt CoordSpace (TangentSpace coordModel) α).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet, TauCeti.WithMetric.mem_chartAt_source_iff]
    simp [Opens.chartAt_eq]
  rw [← TauCeti.Manifold.coord_christoffelMap_apply_basis coordBasis
    ((leviCivitaConnection coordModel (EguchiHansonSpace f hf)).isCovariantDerivativeOn
      (s := (trivializationAt CoordSpace (TangentSpace coordModel) α).baseSet)) hy i j k,
    christoffelMap_eguchiHansonSpace coordBasis hf α y, Module.Basis.coord_apply, coordBasis_repr]

/-! ### Coordinate Geodesic ODE System and Equivalence -/

/-- The four coupled second-order coordinate geodesic equations for coordinate functions
`(r, θ, φ, ψ) : ℝ → ℝ` on parameter set `s` and radial potential `f`. -/
structure EguchiHansonGeodesicODE (f : ℝ → ℝ) (r θ φ ψ : ℝ → ℝ) (s : Set ℝ) : Prop where
  /-- Second-order radial geodesic equation for `r''(t)`. -/
  eq_r : ∀ t ∈ s,
    let r' := deriv r t
    let θ' := deriv θ t
    let φ' := deriv φ t
    let ψ' := deriv ψ t
    let fr := f (r t)
    let fpr := deriv f (r t)
    let r2fp := 2 * r t * fr + r t ^ 2 * fpr
    deriv (deriv r) t - (fpr / (2 * fr)) * r' ^ 2 - (r t * fr / 4) * θ' ^ 2 -
      (fr / 4) * (r t * sin (θ t) ^ 2 + (r2fp / 2) * cos (θ t) ^ 2) * φ' ^ 2 -
      (fr * r2fp / 4) * cos (θ t) * φ' * ψ' - (fr * r2fp / 8) * ψ' ^ 2 = 0
  /-- Second-order polar geodesic equation for `θ''(t)`. -/
  eq_theta : ∀ t ∈ s,
    deriv (deriv θ) t + (2 / r t) * deriv r t * deriv θ t +
      (f (r t) - 1) * sin (θ t) * cos (θ t) * deriv φ t ^ 2 +
      f (r t) * sin (θ t) * deriv φ t * deriv ψ t = 0
  /-- Second-order azimuthal geodesic equation for `φ''(t)`. -/
  eq_phi : ∀ t ∈ s,
    deriv (deriv φ) t + (2 / r t) * deriv r t * deriv φ t -
      (f (r t) - 2) * (cos (θ t) / sin (θ t)) * deriv φ t * deriv θ t -
      (f (r t) / sin (θ t)) * deriv θ t * deriv ψ t = 0
  /-- Second-order Hopf-fiber geodesic equation for `ψ''(t)`. -/
  eq_psi : ∀ t ∈ s,
    let fr := f (r t)
    let fpr := deriv f (r t)
    let r2fp := 2 * r t * fr + r t ^ 2 * fpr
    deriv (deriv ψ) t + (fpr / fr) * cos (θ t) * deriv r t * deriv φ t +
      (r2fp / (r t ^ 2 * fr)) * deriv r t * deriv ψ t +
      (((fr - 1) * cos (θ t) ^ 2 - 1) / sin (θ t)) * deriv θ t * deriv φ t +
      fr * (cos (θ t) / sin (θ t)) * deriv θ t * deriv ψ t = 0

/-- Extract the coordinate curve `c : ℝ → CoordSpace` of a curve
`γ : ℝ → EguchiHansonSpace f hf`. -/
def coordCurveOf {f : ℝ → ℝ} {hf : ContDiffOn ℝ ∞ f (Ioi 0)}
    (γ : ℝ → EguchiHansonSpace f hf) (t : ℝ) : CoordSpace :=
  (γ t).ofWithMetric

@[simp]
theorem coordCurveOf_apply {f : ℝ → ℝ} {hf : ContDiffOn ℝ ∞ f (Ioi 0)}
    (γ : ℝ → EguchiHansonSpace f hf) (t : ℝ) :
    coordCurveOf γ t = ((γ t).ofWithMetric : CoordSpace) :=
  (rfl)

/-- Lift coordinate functions `(r, θ, φ, ψ)` into `EguchiHansonSpace f hf` on a set `s` where they
lie in `EguchiHansonDomain`, choosing a fallback basepoint `p₀` outside `s`. -/
def mkEguchiHansonCurve {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ioi 0))
    (p₀ : EguchiHansonSpace f hf) (r θ φ ψ : ℝ → ℝ) : ℝ → EguchiHansonSpace f hf :=
  fun t ↦ by
    classical
    exact if h : mkCoord (r t) (θ t) (φ t) (ψ t) ∈ EguchiHansonDomain f hf.continuousOn then
      mkEguchiHansonPoint hf (mkCoord (r t) (θ t) (φ t) (ψ t)) h
    else p₀

/-- Coordinate evaluation of `mkEguchiHansonCurve` at parameters lying in `EguchiHansonDomain`. -/
theorem coordCurveOf_mkEguchiHansonCurve {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ioi 0))
    (p₀ : EguchiHansonSpace f hf) {r θ φ ψ : ℝ → ℝ} {t : ℝ}
    (ht : mkCoord (r t) (θ t) (φ t) (ψ t) ∈ EguchiHansonDomain f hf.continuousOn) :
    coordCurveOf (mkEguchiHansonCurve hf p₀ r θ φ ψ) t = mkCoord (r t) (θ t) (φ t) (ψ t) := by
  simp [mkEguchiHansonCurve, ht]

@[simp]
theorem ofWithMetric_mkEguchiHansonCurve {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ioi 0))
    (p₀ : EguchiHansonSpace f hf) {r θ φ ψ : ℝ → ℝ} {t : ℝ}
    (ht : mkCoord (r t) (θ t) (φ t) (ψ t) ∈ EguchiHansonDomain f hf.continuousOn) :
    ((mkEguchiHansonCurve hf p₀ r θ φ ψ t).ofWithMetric : CoordSpace) =
      mkCoord (r t) (θ t) (φ t) (ψ t) :=
  coordCurveOf_mkEguchiHansonCurve hf p₀ ht

private theorem extChartAt_comp_eq_coordCurveOf {f : ℝ → ℝ} {hf : ContDiffOn ℝ ∞ f (Ioi 0)}
    (α : EguchiHansonSpace f hf) (γ : ℝ → EguchiHansonSpace f hf) :
    extChartAt coordModel α ∘ γ = coordCurveOf γ := by
  funext t
  rw [Function.comp_apply, TauCeti.WithMetric.extChartAt_apply]
  simp [extChartAt, Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_coe, coordCurveOf]

private theorem deriv_coordCurveOf_apply {c : ℝ → CoordSpace} {t : ℝ}
    (hc : DifferentiableAt ℝ c t) (i : Fin 4) :
    (deriv c t) i = deriv (fun τ ↦ c τ i) t := by
  have h : HasDerivAt (fun τ ↦ coordCLM' i (c τ)) (coordCLM' i (deriv c t)) t :=
    (coordCLM' i).hasFDerivAt.comp_hasDerivAt t hc.hasDerivAt
  exact h.deriv.symm

private theorem deriv_deriv_coordCurveOf_apply {c : ℝ → CoordSpace} {s : Set ℝ} {t : ℝ}
    (hs : IsOpen s) (hc : ContDiffOn ℝ 2 c s) (ht : t ∈ s) (i : Fin 4) :
    (deriv (deriv c) t) i = deriv (deriv fun τ ↦ c τ i) t := by
  have hc_nhds : ∀ᶠ τ in 𝓝 t, DifferentiableAt ℝ c τ := by
    filter_upwards [hs.mem_nhds ht] with τ hτ
    exact (hc.contDiffAt (hs.mem_nhds hτ)).differentiableAt (by norm_num)
  have hd_diff : DifferentiableAt ℝ (deriv c) t :=
    ((hc.deriv_of_isOpen hs (m := 1) le_rfl).contDiffAt (hs.mem_nhds ht)).differentiableAt
      one_ne_zero
  have hev : (fun τ ↦ (deriv c τ) i) =ᶠ[𝓝 t] deriv (fun τ ↦ c τ i) :=
    hc_nhds.mono fun τ hτ ↦ deriv_coordCurveOf_apply hτ i
  rw [deriv_coordCurveOf_apply hd_diff i, hev.deriv_eq]

/-- On an open parameter set `s`, a curve `γ : ℝ → EguchiHansonSpace f hf` is a geodesic
(`IsGeodesicCurveOn coordModel γ s`) if and only if its coordinate curve `c = coordCurveOf γ` is
`C²` on `s` and its coordinate functions `(r, θ, φ, ψ)` satisfy `EguchiHansonGeodesicODE` on
`s`. -/
theorem isGeodesicCurveOn_eguchiHansonSpace_iff {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ioi 0))
    {γ : ℝ → EguchiHansonSpace f hf} {s : Set ℝ} (hs : IsOpen s) :
    TauCeti.Manifold.IsGeodesicCurveOn coordModel γ s ↔
      ContDiffOn ℝ 2 (coordCurveOf γ) s ∧
        EguchiHansonGeodesicODE f
          (fun t ↦ coordCurveOf γ t 0)
          (fun t ↦ coordCurveOf γ t 1)
          (fun t ↦ coordCurveOf γ t 2)
          (fun t ↦ coordCurveOf γ t 3) s := by
  rw [TauCeti.Manifold.isGeodesicCurveOn_iff_chart hs.uniqueDiffOn]
  have hsmooth : ContMDiffOn 𝓘(ℝ, ℝ) coordModel 2 γ s ↔ ContDiffOn ℝ 2 (coordCurveOf γ) s := by
    constructor
    · intro hγ
      have h1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, CoordSpace) 2
          ((Subtype.val ∘ TauCeti.WithMetric.ofWithMetric) ∘ γ) s :=
        (contMDiff_subtype_val.comp TauCeti.WithMetric.contMDiff_ofWithMetric).comp_contMDiffOn hγ
      rwa [contMDiffOn_iff_contDiffOn] at h1
    · intro hc t ht
      have hmem := hs.mem_nhds ht
      have hc_at : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, CoordSpace) 2 (coordCurveOf γ) t :=
        (hc.contDiffAt hmem).contMDiffAt
      have hev_γ : γ =ᶠ[𝓝 t]
          (TauCeti.WithMetric.toWithMetric (eguchiHansonMetric f hf) ∘
            (extChartAt coordModel (γ t).ofWithMetric).symm ∘ coordCurveOf γ) := by
        refine Eventually.of_forall fun τ ↦ ?_
        have hτS : (γ τ).ofWithMetric ∈ (chartAt CoordSpace (γ t).ofWithMetric).source := by
          simp [Opens.chartAt_eq]
        have hτval : extChartAt coordModel (γ t).ofWithMetric (γ τ).ofWithMetric =
            coordCurveOf γ τ := by
          simp [extChartAt, Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_coe, coordCurveOf]
        simp only [Function.comp_apply, ← hτval]
        rw [(extChartAt coordModel (γ t).ofWithMetric).left_inv
          (by rwa [extChartAt_source]), TauCeti.WithMetric.toWithMetric_ofWithMetric]
      have hzT : coordCurveOf γ t ∈ (extChartAt coordModel (γ t).ofWithMetric).target := by
        have hS : (γ t).ofWithMetric ∈ (extChartAt coordModel (γ t).ofWithMetric).source :=
          mem_extChartAt_source (γ t).ofWithMetric
        have hval : extChartAt coordModel (γ t).ofWithMetric (γ t).ofWithMetric =
            coordCurveOf γ t := by
          simp [extChartAt, Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_coe, coordCurveOf]
        exact hval ▸ (extChartAt coordModel (γ t).ofWithMetric).map_source hS
      have hsymm_at : ContMDiffAt 𝓘(ℝ, CoordSpace) coordModel 2
          (extChartAt coordModel (γ t).ofWithMetric).symm (coordCurveOf γ t) := by
        have h := (contMDiffOn_extChartAt_symm (I := coordModel) (n := (2 : ℕ∞ω))
          (γ t).ofWithMetric) (coordCurveOf γ t) hzT
        have hnhds : (extChartAt coordModel (γ t).ofWithMetric).target ∈ 𝓝 (coordCurveOf γ t) := by
          filter_upwards [(EguchiHansonDomain f hf.continuousOn).isOpen.mem_nhds
            (γ t).ofWithMetric.2] with z hz
          have hyS : (⟨z, hz⟩ : EguchiHansonDomain f hf.continuousOn) ∈
              (chartAt CoordSpace (γ t).ofWithMetric).source := by simp [Opens.chartAt_eq]
          have hyval : extChartAt coordModel (γ t).ofWithMetric ⟨z, hz⟩ = z := by
            simp [extChartAt, Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_coe]
          exact hyval ▸ (extChartAt coordModel (γ t).ofWithMetric).map_source
            (by rwa [extChartAt_source])
        exact h.contMDiffAt hnhds
      have hcomp := (TauCeti.WithMetric.contMDiff_toWithMetric.contMDiffAt.comp t
        (hsymm_at.comp t hc_at)).congr_of_eventuallyEq hev_γ
      exact hcomp.contMDiffWithinAt
  rw [hsmooth]
  refine and_congr_right fun hc ↦ ?_
  have hchart_eq : (∀ t ∈ s,
      derivWithin (derivWithin (extChartAt coordModel (γ t) ∘ γ) s) s t +
        TauCeti.Manifold.christoffelMap (Module.finBasis ℝ CoordSpace)
          ((leviCivitaConnection coordModel (EguchiHansonSpace f hf)).isCovariantDerivativeOn
            (s := (trivializationAt CoordSpace (TangentSpace coordModel) (γ t)).baseSet)) (γ t)
          (derivWithin (extChartAt coordModel (γ t) ∘ γ) s t)
          (derivWithin (extChartAt coordModel (γ t) ∘ γ) s t) = 0) ↔
      (∀ t ∈ s,
        deriv (deriv (coordCurveOf γ)) t +
          eguchiHansonChristoffel f (deriv f) (coordCurveOf γ t)
            (deriv (coordCurveOf γ) t) (deriv (coordCurveOf γ) t) = 0) := by
    refine forall₂_congr fun t ht ↦ ?_
    rw [extChartAt_comp_eq_coordCurveOf (γ t) γ]
    have hd1 : EqOn (derivWithin (coordCurveOf γ) s) (deriv (coordCurveOf γ)) s :=
      fun τ hτ ↦ derivWithin_of_isOpen hs hτ
    rw [derivWithin_congr hd1 (hd1 ht), derivWithin_of_isOpen hs ht, hd1 ht,
      christoffelMap_eguchiHansonSpace (Module.finBasis ℝ CoordSpace) hf (γ t) (γ t)]
    rfl
  rw [hchart_eq]
  constructor
  · intro hvec
    have hcomp (t : ℝ) (ht : t ∈ s) (i : Fin 4) :
        deriv (deriv fun τ ↦ coordCurveOf γ τ i) t +
          eguchiHansonChristoffel f (deriv f) (coordCurveOf γ t)
            (deriv (coordCurveOf γ) t) (deriv (coordCurveOf γ) t) i = 0 := by
      have hi := congrArg (fun z : CoordSpace ↦ z i) (hvec t ht)
      simp only [PiLp.add_apply, PiLp.zero_apply] at hi
      rwa [deriv_deriv_coordCurveOf_apply hs hc ht i] at hi
    have hdc (t : ℝ) (ht : t ∈ s) : DifferentiableAt ℝ (coordCurveOf γ) t :=
      (hc.contDiffAt (hs.mem_nhds ht)).differentiableAt (by norm_num)
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have h0 := hcomp t ht 0
      rw [eguchiHansonChristoffel_diag_zero,
        deriv_coordCurveOf_apply (hdc t ht) 0, deriv_coordCurveOf_apply (hdc t ht) 1,
        deriv_coordCurveOf_apply (hdc t ht) 2, deriv_coordCurveOf_apply (hdc t ht) 3] at h0
      linarith
    · have h1 := hcomp t ht 1
      rw [eguchiHansonChristoffel_diag_one,
        deriv_coordCurveOf_apply (hdc t ht) 0, deriv_coordCurveOf_apply (hdc t ht) 1,
        deriv_coordCurveOf_apply (hdc t ht) 2, deriv_coordCurveOf_apply (hdc t ht) 3] at h1
      linarith
    · have h2 := hcomp t ht 2
      rw [eguchiHansonChristoffel_diag_two,
        deriv_coordCurveOf_apply (hdc t ht) 0, deriv_coordCurveOf_apply (hdc t ht) 1,
        deriv_coordCurveOf_apply (hdc t ht) 2, deriv_coordCurveOf_apply (hdc t ht) 3] at h2
      linarith
    · have h3 := hcomp t ht 3
      rcases (mem_eguchiHansonDomain_iff hf.continuousOn).mp (γ t).ofWithMetric.2 with
        ⟨hr, _, _, hfpos⟩
      have hr0 : coordCurveOf γ t 0 ≠ 0 := hr.ne'
      have hf0 : f (coordCurveOf γ t 0) ≠ 0 := hfpos.ne'
      rw [eguchiHansonChristoffel_diag_three,
        deriv_coordCurveOf_apply (hdc t ht) 0, deriv_coordCurveOf_apply (hdc t ht) 1,
        deriv_coordCurveOf_apply (hdc t ht) 2, deriv_coordCurveOf_apply (hdc t ht) 3] at h3
      have h3_coeff :
          (2 * coordCurveOf γ t 0 * f (coordCurveOf γ t 0) +
              coordCurveOf γ t 0 ^ 2 * deriv f (coordCurveOf γ t 0)) /
            (coordCurveOf γ t 0 ^ 2 * f (coordCurveOf γ t 0)) =
            2 / coordCurveOf γ t 0 + deriv f (coordCurveOf γ t 0) / f (coordCurveOf γ t 0) := by
        field_simp [hr0, hf0]
      dsimp only
      rw [h3_coeff]
      linarith
  · intro hode t ht
    have hdc : DifferentiableAt ℝ (coordCurveOf γ) t :=
      (hc.contDiffAt (hs.mem_nhds ht)).differentiableAt (by norm_num)
    ext i
    simp only [PiLp.add_apply, PiLp.zero_apply, deriv_deriv_coordCurveOf_apply hs hc ht i]
    fin_cases i
    · change deriv (deriv fun τ ↦ coordCurveOf γ τ 0) t +
        eguchiHansonChristoffel f (deriv f) (coordCurveOf γ t)
          (deriv (coordCurveOf γ) t) (deriv (coordCurveOf γ) t) 0 = 0
      have h0 := hode.eq_r t ht
      dsimp only at h0
      rw [eguchiHansonChristoffel_diag_zero,
        deriv_coordCurveOf_apply hdc 0, deriv_coordCurveOf_apply hdc 1,
        deriv_coordCurveOf_apply hdc 2, deriv_coordCurveOf_apply hdc 3]
      linarith
    · change deriv (deriv fun τ ↦ coordCurveOf γ τ 1) t +
        eguchiHansonChristoffel f (deriv f) (coordCurveOf γ t)
          (deriv (coordCurveOf γ) t) (deriv (coordCurveOf γ) t) 1 = 0
      have h1 := hode.eq_theta t ht
      rw [eguchiHansonChristoffel_diag_one,
        deriv_coordCurveOf_apply hdc 0, deriv_coordCurveOf_apply hdc 1,
        deriv_coordCurveOf_apply hdc 2, deriv_coordCurveOf_apply hdc 3]
      linarith
    · change deriv (deriv fun τ ↦ coordCurveOf γ τ 2) t +
        eguchiHansonChristoffel f (deriv f) (coordCurveOf γ t)
          (deriv (coordCurveOf γ) t) (deriv (coordCurveOf γ) t) 2 = 0
      have h2 := hode.eq_phi t ht
      rw [eguchiHansonChristoffel_diag_two,
        deriv_coordCurveOf_apply hdc 0, deriv_coordCurveOf_apply hdc 1,
        deriv_coordCurveOf_apply hdc 2, deriv_coordCurveOf_apply hdc 3]
      linarith
    · change deriv (deriv fun τ ↦ coordCurveOf γ τ 3) t +
        eguchiHansonChristoffel f (deriv f) (coordCurveOf γ t)
          (deriv (coordCurveOf γ) t) (deriv (coordCurveOf γ) t) 3 = 0
      have h3 := hode.eq_psi t ht
      dsimp only at h3
      rcases (mem_eguchiHansonDomain_iff hf.continuousOn).mp (γ t).ofWithMetric.2 with
        ⟨hr, _, _, hfpos⟩
      have hr0 : coordCurveOf γ t 0 ≠ 0 := hr.ne'
      have hf0 : f (coordCurveOf γ t 0) ≠ 0 := hfpos.ne'
      have h3_coeff :
          (2 * coordCurveOf γ t 0 * f (coordCurveOf γ t 0) +
              coordCurveOf γ t 0 ^ 2 * deriv f (coordCurveOf γ t 0)) /
            (coordCurveOf γ t 0 ^ 2 * f (coordCurveOf γ t 0)) =
            2 / coordCurveOf γ t 0 + deriv f (coordCurveOf γ t 0) / f (coordCurveOf γ t 0) := by
        field_simp [hr0, hf0]
      rw [h3_coeff] at h3
      rw [eguchiHansonChristoffel_diag_three,
        deriv_coordCurveOf_apply hdc 0, deriv_coordCurveOf_apply hdc 1,
        deriv_coordCurveOf_apply hdc 2, deriv_coordCurveOf_apply hdc 3]
      linarith

/-- Convenience characterization for a lifted coordinate curve `mkEguchiHansonCurve` on an open
interval `s` where `(r t, θ t, φ t, ψ t) ∈ EguchiHansonDomain`. -/
theorem mkEguchiHansonCurve_isGeodesicCurveOn_iff {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ioi 0))
    (p₀ : EguchiHansonSpace f hf) {r θ φ ψ : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hdom : ∀ t ∈ s, mkCoord (r t) (θ t) (φ t) (ψ t) ∈ EguchiHansonDomain f hf.continuousOn) :
    TauCeti.Manifold.IsGeodesicCurveOn coordModel (mkEguchiHansonCurve hf p₀ r θ φ ψ) s ↔
      ContDiffOn ℝ 2 r s ∧ ContDiffOn ℝ 2 θ s ∧ ContDiffOn ℝ 2 φ s ∧ ContDiffOn ℝ 2 ψ s ∧
        EguchiHansonGeodesicODE f r θ φ ψ s := by
  rw [isGeodesicCurveOn_eguchiHansonSpace_iff hf hs]
  let γ := mkEguchiHansonCurve hf p₀ r θ φ ψ
  have heq_c : EqOn (coordCurveOf γ) (fun t ↦ mkCoord (r t) (θ t) (φ t) (ψ t)) s :=
    fun t ht ↦ coordCurveOf_mkEguchiHansonCurve hf p₀ (hdom t ht)
  have heq0 : EqOn (fun t ↦ coordCurveOf γ t 0) r s := fun t ht ↦ by
    dsimp only; rw [heq_c ht, mkCoord_zero]
  have heq1 : EqOn (fun t ↦ coordCurveOf γ t 1) θ s := fun t ht ↦ by
    dsimp only; rw [heq_c ht, mkCoord_one]
  have heq2 : EqOn (fun t ↦ coordCurveOf γ t 2) φ s := fun t ht ↦ by
    dsimp only; rw [heq_c ht, mkCoord_two]
  have heq3 : EqOn (fun t ↦ coordCurveOf γ t 3) ψ s := fun t ht ↦ by
    dsimp only; rw [heq_c ht, mkCoord_three]
  have hsmooth_iff : ContDiffOn ℝ 2 (coordCurveOf γ) s ↔
      ContDiffOn ℝ 2 r s ∧ ContDiffOn ℝ 2 θ s ∧ ContDiffOn ℝ 2 φ s ∧ ContDiffOn ℝ 2 ψ s := by
    rw [contDiffOn_congr heq_c]
    constructor
    · intro h
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa only [Function.comp_def, coordCLM'_apply, mkCoord_zero] using
          (coordCLM' 0).contDiff.comp_contDiffOn h
      · simpa only [Function.comp_def, coordCLM'_apply, mkCoord_one] using
          (coordCLM' 1).contDiff.comp_contDiffOn h
      · simpa only [Function.comp_def, coordCLM'_apply, mkCoord_two] using
          (coordCLM' 2).contDiff.comp_contDiffOn h
      · simpa only [Function.comp_def, coordCLM'_apply, mkCoord_three] using
          (coordCLM' 3).contDiff.comp_contDiffOn h
    · rintro ⟨hr, hθ, hφ, hψ⟩
      have hsum : (fun t ↦ mkCoord (r t) (θ t) (φ t) (ψ t)) =
          fun t ↦ r t • coordBasis 0 + θ t • coordBasis 1 +
            φ t • coordBasis 2 + ψ t • coordBasis 3 := by
        funext t
        ext i
        fin_cases i
        · change mkCoord (r t) (θ t) (φ t) (ψ t) 0 = _
          simp [mkCoord_zero, coordBasis_apply]
        · change mkCoord (r t) (θ t) (φ t) (ψ t) 1 = _
          simp [mkCoord_one, coordBasis_apply]
        · change mkCoord (r t) (θ t) (φ t) (ψ t) 2 = _
          simp [mkCoord_two, coordBasis_apply]
        · change mkCoord (r t) (θ t) (φ t) (ψ t) 3 = _
          simp [mkCoord_three, coordBasis_apply]
      rw [hsum]
      exact (((hr.smul contDiffOn_const).add (hθ.smul contDiffOn_const)).add
        (hφ.smul contDiffOn_const)).add (hψ.smul contDiffOn_const)
  have hd0 : EqOn (deriv fun τ ↦ coordCurveOf γ τ 0) (deriv r) s := fun t ht ↦
    (heq0.eventuallyEq_of_mem (hs.mem_nhds ht)).deriv_eq
  have hd1 : EqOn (deriv fun τ ↦ coordCurveOf γ τ 1) (deriv θ) s := fun t ht ↦
    (heq1.eventuallyEq_of_mem (hs.mem_nhds ht)).deriv_eq
  have hd2 : EqOn (deriv fun τ ↦ coordCurveOf γ τ 2) (deriv φ) s := fun t ht ↦
    (heq2.eventuallyEq_of_mem (hs.mem_nhds ht)).deriv_eq
  have hd3 : EqOn (deriv fun τ ↦ coordCurveOf γ τ 3) (deriv ψ) s := fun t ht ↦
    (heq3.eventuallyEq_of_mem (hs.mem_nhds ht)).deriv_eq
  have hdd0 (t : ℝ) (ht : t ∈ s) :
      deriv (deriv fun τ ↦ coordCurveOf γ τ 0) t = deriv (deriv r) t :=
    (hd0.eventuallyEq_of_mem (hs.mem_nhds ht)).deriv_eq
  have hdd1 (t : ℝ) (ht : t ∈ s) :
      deriv (deriv fun τ ↦ coordCurveOf γ τ 1) t = deriv (deriv θ) t :=
    (hd1.eventuallyEq_of_mem (hs.mem_nhds ht)).deriv_eq
  have hdd2 (t : ℝ) (ht : t ∈ s) :
      deriv (deriv fun τ ↦ coordCurveOf γ τ 2) t = deriv (deriv φ) t :=
    (hd2.eventuallyEq_of_mem (hs.mem_nhds ht)).deriv_eq
  have hdd3 (t : ℝ) (ht : t ∈ s) :
      deriv (deriv fun τ ↦ coordCurveOf γ τ 3) t = deriv (deriv ψ) t :=
    (hd3.eventuallyEq_of_mem (hs.mem_nhds ht)).deriv_eq
  have hode_iff :
      EguchiHansonGeodesicODE f
        (fun t ↦ coordCurveOf γ t 0) (fun t ↦ coordCurveOf γ t 1)
        (fun t ↦ coordCurveOf γ t 2) (fun t ↦ coordCurveOf γ t 3) s ↔
      EguchiHansonGeodesicODE f r θ φ ψ s := by
    constructor <;> intro h <;> refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · simpa only [heq0 ht, heq1 ht, hd0 ht, hd1 ht, hd2 ht, hd3 ht, hdd0 t ht] using
        h.eq_r t ht
    · simpa only [heq0 ht, heq1 ht, hd0 ht, hd1 ht, hd2 ht, hd3 ht, hdd1 t ht] using
        h.eq_theta t ht
    · simpa only [heq0 ht, heq1 ht, hd0 ht, hd1 ht, hd2 ht, hd3 ht, hdd2 t ht] using
        h.eq_phi t ht
    · simpa only [heq0 ht, heq1 ht, hd0 ht, hd1 ht, hd2 ht, hd3 ht, hdd3 t ht] using
        h.eq_psi t ht
    · simpa only [heq0 ht, heq1 ht, hd0 ht, hd1 ht, hd2 ht, hd3 ht, hdd0 t ht] using
        h.eq_r t ht
    · simpa only [heq0 ht, heq1 ht, hd0 ht, hd1 ht, hd2 ht, hd3 ht, hdd1 t ht] using
        h.eq_theta t ht
    · simpa only [heq0 ht, heq1 ht, hd0 ht, hd1 ht, hd2 ht, hd3 ht, hdd2 t ht] using
        h.eq_phi t ht
    · simpa only [heq0 ht, heq1 ht, hd0 ht, hd1 ht, hd2 ht, hd3 ht, hdd3 t ht] using
        h.eq_psi t ht
  rw [hsmooth_iff, hode_iff]
  tauto

/-! ### Local Geodesic Initial-Value Existence in Coordinates -/

/-- Local initial-value existence for geodesics on `EguchiHansonSpace f hf`: for any initial point
`x₀ ∈ EguchiHansonDomain` and initial coordinate velocity `v₀ : CoordSpace`, there exist an open
interval `(a, b)` containing `0` and a geodesic `γ : ℝ → EguchiHansonSpace f hf` on `(a, b)` with
`coordCurveOf γ 0 = x₀` and `deriv (coordCurveOf γ) 0 = v₀`. -/
theorem exists_eguchiHansonGeodesic_Ioo {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ioi 0))
    (x₀ : CoordSpace) (hx₀ : x₀ ∈ EguchiHansonDomain f hf.continuousOn) (v₀ : CoordSpace) :
    ∃ a b : ℝ, a < 0 ∧ 0 < b ∧
      ∃ γ : ℝ → EguchiHansonSpace f hf,
        TauCeti.Manifold.IsGeodesicCurveOn coordModel γ (Ioo a b) ∧
        coordCurveOf γ 0 = x₀ ∧
        deriv (coordCurveOf γ) 0 = v₀ := by
  let p₀ : EguchiHansonSpace f hf :=
    TauCeti.WithMetric.toWithMetric (eguchiHansonMetric f hf) ⟨x₀, hx₀⟩
  let w₀ : TangentSpace coordModel p₀ :=
    mfderiv coordModel coordModel (TauCeti.WithMetric.toWithMetric (eguchiHansonMetric f hf))
      ⟨x₀, hx₀⟩ ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := coordModel) ⟨x₀, hx₀⟩).symm v₀)
  obtain ⟨a, b, _, ⟨ha0, hb0⟩, γ, hγ⟩ :=
    TauCeti.Manifold.exists_geodesicCurveOnFrom_Ioo (I := coordModel) p₀ w₀
  refine ⟨a, b, ha0, hb0, γ, hγ.isGeodesicCurveOn, ?_, ?_⟩
  · simp [coordCurveOf, hγ.base_eq, p₀]
  · have hnhds : Ioo a b ∈ 𝓝 (0 : ℝ) := isOpen_Ioo.mem_nhds ⟨ha0, hb0⟩
    have hmf0 := hγ.hasMFDerivAt_zero hnhds
    have hdiff_sub : MDifferentiableAt coordModel 𝓘(ℝ, CoordSpace)
        (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric) (γ 0) :=
      (contMDiff_subtype_val.mdifferentiableAt one_ne_zero).comp (γ 0)
        (TauCeti.WithMetric.contMDiff_ofWithMetric.mdifferentiableAt one_ne_zero)
    have hder := TauCeti.Manifold.hasDerivAt_comp_curve hdiff_sub hmf0
    have hmv : mvfderiv coordModel (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric) (γ 0)
        (cast (congrArg (TangentSpace coordModel) hγ.base_eq.symm) w₀) = v₀ := by
      have hgen : ∀ (q : EguchiHansonSpace f hf) (hq : q = p₀),
          mvfderiv coordModel (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric) q
            (cast (congrArg (TangentSpace coordModel) hq.symm) w₀) = v₀ := by
        rintro q rfl
        rw [cast_eq, TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply,
          TauCeti.Manifold.mvfderiv_subtype_val_apply]
        dsimp only [w₀, p₀]
        rw [TauCeti.WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric]
        exact TauCeti.Manifold.tangentSpaceOpenEquiv_symm_apply (I := coordModel) ⟨x₀, hx₀⟩ v₀
      exact hgen (γ 0) hγ.base_eq
    have hcomp_eq : ((Subtype.val ∘ TauCeti.WithMetric.ofWithMetric) ∘ γ) = coordCurveOf γ := rfl
    rw [← hcomp_eq, hder.deriv]
    have hcast :
        mvfderiv coordModel (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric) (γ 0) w₀ =
          mvfderiv coordModel (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric) (γ 0)
            (cast (congrArg (TangentSpace coordModel) hγ.base_eq.symm) w₀) := by
      congr 1
    exact hcast.trans hmv

end Papers.arxiv_2305_18621
