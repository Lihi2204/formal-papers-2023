module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Makiko Sasada, "An elementary and direct
   computation of cohomology with and without a group action", arXiv:2312.07543,
   https://arxiv.org/abs/2312.07543. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2312_07543.LinearGroupAction
public import TauCeti.Geometry.Manifold.DeRham.DegreeZero
public import TauCeti.Geometry.Manifold.DeRham.NormedSpace
public import TauCeti.Geometry.Manifold.DifferentialForm.Quotient

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Data.Int.Interval
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne

/-!
# Smooth Differential Forms on Euclidean Space, Lattice Actions, and Torus de Rham Cohomology

This module formalizes the first example in Section 2 (Example 2.1) of Makiko Sasada,
*An elementary and direct computation of cohomology with and without a group action*
(`arXiv:2312.07543`), under standard Lean axioms.

Let `U` and `W` be the real vector spaces of smooth `0`-forms and smooth `1`-forms on `ℝ^d`
(`EuclideanSpace ℝ (Fin d)`), and let `π : U →ₗ[ℝ] W` be the exterior derivative `d`. The kernel
`ker π` consists of the constant smooth `0`-forms and is `1`-dimensional with basis `1`. The
integer lattice `G = ℤ^d` acts on `ℝ^d` by translations `g • x = x + g`, inducing linear pullback
actions on smooth `k`-forms that commute with `π`. The standard generators `e_1, ..., e_d` of
`ℤ^d` and coordinate `0`-forms `f_1, ..., f_d` satisfy the Kronecker-delta cocycle relation
`e_i • f_j - f_j = δ_{i,j} 1`, yielding `dim_ℝ (π(U)^G / π(U^G)) = d`.

By the Poincaré lemma on `ℝ^d`, `range π` equals the space of closed smooth `1`-forms on `ℝ^d`.
Descending `ℤ^d`-invariant smooth forms to the smooth quotient manifold `𝕋^d = ℝ^d / ℤ^d`
identifies `π(U)^G` with closed smooth `1`-forms on `𝕋^d`, `π(U^G)` with exact smooth `1`-forms
on `𝕋^d`, and `π(U)^G / π(U^G)` with the first de Rham cohomology `H¹_dR(𝕋^d) ≃ₗ[ℝ] ℝ^d`.
Consequently, every closed `ℤ^d`-invariant smooth `1`-form `w` on `ℝ^d` decomposes as
`w = d(∑ i, a_i f_i + f)` for uniquely determined real coefficients `a_1, ..., a_d` and a
`ℤ^d`-invariant smooth `0`-form `f`.

## Main declarations

* `Papers.arxiv_2312_07543.EuclidZeroForm`, `Papers.arxiv_2312_07543.EuclidOneForm`, and
  `Papers.arxiv_2312_07543.euclidExtDerivZero`: smooth `0`-forms, smooth `1`-forms, and the
  bundled exterior derivative `π = d` on `ℝ^d`.
* `Papers.arxiv_2312_07543.constOneZeroForm`, `Papers.arxiv_2312_07543.coordZeroForm`,
  `Papers.arxiv_2312_07543.coordOneForm`, and
  `Papers.arxiv_2312_07543.euclidExtDerivZero_ofSmooth_eq_sum`: constant and coordinate forms
  on `ℝ^d` and the coordinate differential formula `df = ∑ i, (∂f/∂x_i) dx_i`.
* `Papers.arxiv_2312_07543.kerEuclidExtDerivZeroEquiv`,
  `Papers.arxiv_2312_07543.kerEuclidExtDerivZeroBasis`, and
  `Papers.arxiv_2312_07543.finrank_ker_euclidExtDerivZero`: identification `ker π ≃ₗ[ℝ] ℝ`
  with basis `{1}`.
* `Papers.arxiv_2312_07543.LatticeGroup`, `Papers.arxiv_2312_07543.latticeStdGen`,
  `Papers.arxiv_2312_07543.euclidExtDerivZero_smul`,
  `Papers.arxiv_2312_07543.latticeStdGen_smul_coordZeroForm_sub`, and
  `Papers.arxiv_2312_07543.finrank_invRangeQuotient_euclidExtDerivZero`: translation action of
  `ℤ^d`, induced pullback action on smooth forms, equivariance of `d`, Kronecker-delta identity,
  and `dim_ℝ (π(U)^G / π(U^G)) = d`.
* `Papers.arxiv_2312_07543.FlatTorus`, `Papers.arxiv_2312_07543.torusClosedOneFormsEquiv`,
  `Papers.arxiv_2312_07543.torusExactOneFormsEquiv`,
  `Papers.arxiv_2312_07543.invRangeQuotientEquivTorusDeRhamOne`,
  `Papers.arxiv_2312_07543.torusDeRhamOneEquiv`, and
  `Papers.arxiv_2312_07543.finrank_torusDeRhamOne`: smooth quotient manifold `𝕋^d = ℝ^d / ℤ^d`
  and `ℝ`-linear isomorphisms `π(U)^G / π(U^G) ≃ₗ[ℝ] H¹_dR(𝕋^d) ≃ₗ[ℝ] ℝ^d`.
* `Papers.arxiv_2312_07543.closed_inv_oneForm_decomp`: canonical decomposition
  `w = d(∑ i, a_i x_i + f)` of closed `ℤ^d`-invariant smooth `1`-forms on `ℝ^d`.

## Source correspondence

* Section 2, Example 2.1, smooth `0`- and `1`-forms, coordinate formula for `π`, and `ker π ≅ ℝ`:
  `EuclidZeroForm`, `EuclidOneForm`, `euclidExtDerivZero`, `euclidExtDerivZero_ofSmooth_apply`,
  `euclidExtDerivZero_ofSmooth_eq_sum`, `ker_euclidExtDerivZero_eq_closedForms`,
  `kerEuclidExtDerivZeroEquiv`, `kerEuclidExtDerivZeroBasis`, `finrank_ker_euclidExtDerivZero`.
* Section 2, Example 2.1, lattice action `G = ℤ^d`, equivariance `g ∘ π = π ∘ g`, `ker π ⊆ U^G`,
  `(e_i - id) f_j = δ_{ij} 1`, and `dim π(U)^G / π(U^G) = d`: `LatticeGroup`,
  `euclidExtDerivZero_smul`, `ker_euclidExtDerivZero_le_fixedSubmodule`, `latticeStdGen`,
  `closure_range_latticeStdGen`, `latticeStdGen_smul_coordZeroForm_sub`,
  `finrank_invRangeQuotient_euclidExtDerivZero`.
* Section 2, Example 2.1, Poincaré lemma on `ℝ^d`, descent to `𝕋^d = ℝ^d / G`,
  `π(U)^G / π(U^G) ≅ H¹(𝕋^d) ≅ ℝ^d`, and closed invariant `1`-form decomposition:
  `range_euclidExtDerivZero_eq_closedForms`, `FlatTorus`, `torusClosedOneFormsEquiv`,
  `torusExactOneFormsEquiv`, `invRangeQuotientEquivTorusDeRhamOne`, `torusDeRhamOneEquiv`,
  `finrank_torusDeRhamOne`, `closed_inv_oneForm_decomp`.
-/

public section

open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2312_07543

/-! ### Smooth `0`- and `1`-forms and exterior derivative on Euclidean space -/

/-- The real vector space of smooth `0`-forms on `ℝ^d` (`EuclideanSpace ℝ (Fin d)`). -/
abbrev EuclidZeroForm (d : ℕ) : Type :=
  TauCeti.SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) ℝ 0

/-- The real vector space of smooth `1`-forms on `ℝ^d` (`EuclideanSpace ℝ (Fin d)`). -/
abbrev EuclidOneForm (d : ℕ) : Type :=
  TauCeti.SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) ℝ 1

/-- The bundled exterior derivative `π = d : Ω⁰(ℝ^d) →ₗ[ℝ] Ω¹(ℝ^d)` on Euclidean space. -/
noncomputable def euclidExtDerivZero (d : ℕ) : EuclidZeroForm d →ₗ[ℝ] EuclidOneForm d :=
  TauCeti.mextDerivₗ 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 0

/-- Unfolding identity for `euclidExtDerivZero`. -/
theorem euclidExtDerivZero_def (d : ℕ) :
    euclidExtDerivZero d = TauCeti.mextDerivₗ 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 0 := by rfl

/-- Underlying rough form of `euclidExtDerivZero d φ`. -/
@[simp, grind =]
theorem coe_euclidExtDerivZero_apply (d : ℕ) (φ : EuclidZeroForm d) :
    (euclidExtDerivZero d φ).1 = TauCeti.mextDeriv φ.1 := by
  rw [euclidExtDerivZero_def, TauCeti.mextDerivₗ_apply]

/-- Package a smooth function `f : ℝ^d → ℝ` (`ContDiff ℝ ∞ f`) as a smooth `0`-form in
`EuclidZeroForm d`. -/
noncomputable def euclidZeroFormOfSmooth {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : ContDiff ℝ ∞ f) : EuclidZeroForm d :=
  ⟨TauCeti.RoughForm.ofFunction 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) f,
    (TauCeti.isSmoothForm_ofFunction_iff.mpr hf.contMDiff).mem_smoothBundleForms⟩

/-- Underlying rough `0`-form of `euclidZeroFormOfSmooth f hf`. -/
@[simp, grind =]
theorem coe_euclidZeroFormOfSmooth {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : ContDiff ℝ ∞ f) :
    (euclidZeroFormOfSmooth f hf).1 =
      TauCeti.RoughForm.ofFunction 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) f := by rfl

/-- Pointwise evaluation of `euclidZeroFormOfSmooth f hf` recovers `f`. -/
@[grind =]
theorem euclidZeroFormOfSmooth_apply {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : ContDiff ℝ ∞ f) (x : EuclideanSpace ℝ (Fin d))
    (v : Fin 0 → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x) :
    (euclidZeroFormOfSmooth f hf).1 x v = f x := by
  rw [coe_euclidZeroFormOfSmooth, TauCeti.RoughForm.ofFunction_apply]

/-- The constant smooth `0`-form `1` on `ℝ^d`. -/
noncomputable def constOneZeroForm (d : ℕ) : EuclidZeroForm d :=
  euclidZeroFormOfSmooth (fun _ ↦ (1 : ℝ)) contDiff_const

/-- Unfolding identity for `constOneZeroForm`. -/
theorem constOneZeroForm_def (d : ℕ) :
    constOneZeroForm d = euclidZeroFormOfSmooth (fun _ ↦ (1 : ℝ)) contDiff_const := by rfl

/-- Evaluating `constOneZeroForm d` at any point yields `1`. -/
@[simp, grind =]
theorem constOneZeroForm_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (v : Fin 0 → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x) :
    (constOneZeroForm d).1 x v = 1 := by
  rw [constOneZeroForm_def, euclidZeroFormOfSmooth_apply]

/-- The `j`-th coordinate smooth `0`-form `x ↦ x_j` on `ℝ^d`. -/
noncomputable def coordZeroForm (d : ℕ) (j : Fin d) : EuclidZeroForm d :=
  euclidZeroFormOfSmooth (EuclideanSpace.proj (𝕜 := ℝ) j)
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff

/-- Unfolding identity for `coordZeroForm`. -/
theorem coordZeroForm_def (d : ℕ) (j : Fin d) :
    coordZeroForm d j = euclidZeroFormOfSmooth (EuclideanSpace.proj (𝕜 := ℝ) j)
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff := by rfl

/-- Evaluating `coordZeroForm d j` at `x` yields the `j`-th coordinate `x j`. -/
@[simp, grind =]
theorem coordZeroForm_apply (d : ℕ) (j : Fin d) (x : EuclideanSpace ℝ (Fin d))
    (v : Fin 0 → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x) :
    (coordZeroForm d j).1 x v = x j := by
  rw [coordZeroForm_def, euclidZeroFormOfSmooth_apply, EuclideanSpace.coe_proj]

/-- The `i`-th coordinate differential `dx_i = d(x_i)` as a smooth `1`-form on `ℝ^d`. -/
noncomputable def coordOneForm (d : ℕ) (i : Fin d) : EuclidOneForm d :=
  euclidExtDerivZero d (coordZeroForm d i)

/-- Unfolding identity for `coordOneForm`. -/
theorem coordOneForm_def (d : ℕ) (i : Fin d) :
    coordOneForm d i = euclidExtDerivZero d (coordZeroForm d i) := by rfl

private theorem mextDeriv_euclidZeroFormOfSmooth_apply {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ContDiff ℝ ∞ f) (x : EuclideanSpace ℝ (Fin d))
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x) :
    (euclidExtDerivZero d (euclidZeroFormOfSmooth f hf)).1 x ![v] =
      fderiv ℝ f x (NormedSpace.fromTangentSpace (𝕜 := ℝ) x v) := by
  rw [coe_euclidExtDerivZero_apply, coe_euclidZeroFormOfSmooth,
    TauCeti.mextDeriv_ofFunction_apply, mfderiv_eq_fderiv]
  rfl

/-- The coordinate differential `dx_i` evaluates on a single tangent vector `v` as its `i`-th
Euclidean coordinate. -/
@[simp, grind =]
theorem coordOneForm_apply_vec (d : ℕ) (i : Fin d) (x : EuclideanSpace ℝ (Fin d))
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x) :
    (coordOneForm d i).1 x ![v] = (NormedSpace.fromTangentSpace (𝕜 := ℝ) x v) i := by
  rw [coordOneForm_def, coordZeroForm_def, mextDeriv_euclidZeroFormOfSmooth_apply,
    ContinuousLinearMap.fderiv, EuclideanSpace.coe_proj]

private theorem euclideanSpace_eq_sum_single {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    v = ∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ) := by
  ext j; simp [Pi.single_apply]

/-- Pointwise coordinate formula for the exterior derivative of a smooth `0`-form on `ℝ^d`:
`d(f)_x(v) = ∑ i, (∂f/∂x_i)(x) * dx_i(v)`. -/
theorem euclidExtDerivZero_ofSmooth_apply {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : ContDiff ℝ ∞ f) (x : EuclideanSpace ℝ (Fin d))
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x) :
    (euclidExtDerivZero d (euclidZeroFormOfSmooth f hf)).1 x ![v] =
      ∑ i : Fin d, fderiv ℝ f x (EuclideanSpace.single i 1) * (coordOneForm d i).1 x ![v] := by
  rw [mextDeriv_euclidZeroFormOfSmooth_apply]
  conv_lhs => rw [euclideanSpace_eq_sum_single (NormedSpace.fromTangentSpace (𝕜 := ℝ) x v)]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm, coordOneForm_apply_vec]

/-- The `i`-th partial derivative `∂f/∂x_i` of a smooth function `f : ℝ^d → ℝ`, bundled as a
smooth map on `ℝ^d`. -/
noncomputable def euclidPartialDerivMap {d : ℕ} (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : ContDiff ℝ ∞ f) : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin d)), EuclideanSpace ℝ (Fin d); ℝ⟯ :=
  ⟨fun x ↦ fderiv ℝ f x (EuclideanSpace.single i 1), by
    have hfd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
    have hev : ContDiff ℝ ∞
        (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1)) :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff
    exact (hev.comp hfd).contMDiff⟩

/-- Pointwise evaluation of `euclidPartialDerivMap`. -/
@[simp, grind =]
theorem euclidPartialDerivMap_apply {d : ℕ} (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : ContDiff ℝ ∞ f) (x : EuclideanSpace ℝ (Fin d)) :
    euclidPartialDerivMap i f hf x = fderiv ℝ f x (EuclideanSpace.single i 1) := by rfl

/-- Coordinate differential formula `df = ∑ i, (∂f/∂x_i) dx_i` as an identity of bundled smooth
`1`-forms in `EuclidOneForm d`. -/
theorem euclidExtDerivZero_ofSmooth_eq_sum {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : ContDiff ℝ ∞ f) :
    euclidExtDerivZero d (euclidZeroFormOfSmooth f hf) =
      ∑ i : Fin d, TauCeti.SmoothForm.funSMulₗ (euclidPartialDerivMap i f hf)
        (coordOneForm d i) := by
  refine TauCeti.SmoothBundleForm.ext fun x u ↦ ?_
  let evalAt : EuclidOneForm d →ₗ[ℝ] ℝ :=
    { toFun := fun η ↦ η.1 x ![u 0]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hu : u = ![u 0] := funext fun j ↦ by rw [Subsingleton.elim j 0]; rfl
  rw [hu, euclidExtDerivZero_ofSmooth_apply (v := u 0)]
  have hsum : (∑ i : Fin d, TauCeti.SmoothForm.funSMulₗ (euclidPartialDerivMap i f hf)
      (coordOneForm d i)).1 x ![u 0] =
      ∑ i : Fin d, (TauCeti.SmoothForm.funSMulₗ (euclidPartialDerivMap i f hf)
        (coordOneForm d i)).1 x ![u 0] :=
    map_sum evalAt _ _
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TauCeti.SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply,
    euclidPartialDerivMap_apply, smul_eq_mul]

/-! ### Kernel of the exterior derivative on `0`-forms -/

/-- The kernel of `euclidExtDerivZero d` coincides with the submodule of closed smooth `0`-forms
on `ℝ^d`. -/
theorem ker_euclidExtDerivZero_eq_closedForms (d : ℕ) :
    LinearMap.ker (euclidExtDerivZero d) =
      TauCeti.closedForms 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 0 := by
  ext φ
  rw [LinearMap.mem_ker, euclidExtDerivZero_def,
    ← TauCeti.mem_closedForms_iff_mextDerivₗ_eq_zero]

/-- The constant smooth `0`-form `1` lies in the kernel of `euclidExtDerivZero d`. -/
theorem constOneZeroForm_mem_ker (d : ℕ) :
    constOneZeroForm d ∈ LinearMap.ker (euclidExtDerivZero d) := by
  rw [ker_euclidExtDerivZero_eq_closedForms, TauCeti.mem_closedForms_zero_iff]
  have hconst : (fun x ↦ (constOneZeroForm d).1 x 0) = Function.const _ (1 : ℝ) :=
    funext fun x ↦ constOneZeroForm_apply d x 0
  rw [hconst]
  exact IsLocallyConstant.const 1

private noncomputable def locallyConstantEuclidEquiv (d : ℕ) :
    LocallyConstant (EuclideanSpace ℝ (Fin d)) ℝ ≃ₗ[ℝ] ℝ where
  toFun f := f 0
  invFun r := LocallyConstant.const (EuclideanSpace ℝ (Fin d)) r
  left_inv f := by obtain ⟨r, hr⟩ := f.exists_eq_const; rw [hr]; rfl
  right_inv _ := by rfl
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

/-- Canonical `ℝ`-linear isomorphism `ker(euclidExtDerivZero d) ≃ₗ[ℝ] ℝ` identifying closed
smooth `0`-forms on the connected space `ℝ^d` with constant values at the origin (valid for all
`d : ℕ`, including `d = 0`). -/
noncomputable def kerEuclidExtDerivZeroEquiv (d : ℕ) :
    ↥(LinearMap.ker (euclidExtDerivZero d)) ≃ₗ[ℝ] ℝ :=
  (LinearEquiv.ofEq _ _ (ker_euclidExtDerivZero_eq_closedForms d)).trans <|
    (TauCeti.closedFormsZeroEquiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d))).trans (locallyConstantEuclidEquiv d)

/-- `kerEuclidExtDerivZeroEquiv d` evaluates a closed smooth `0`-form at the origin. -/
@[simp, grind =]
theorem kerEuclidExtDerivZeroEquiv_apply (d : ℕ)
    (φ : ↥(LinearMap.ker (euclidExtDerivZero d))) :
    kerEuclidExtDerivZeroEquiv d φ = φ.1.1 0 0 := by
  change TauCeti.closedFormsZeroEquiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
    (LinearEquiv.ofEq _ _ (ker_euclidExtDerivZero_eq_closedForms d) φ) 0 = φ.1.1 0 0
  rw [TauCeti.closedFormsZeroEquiv_apply]
  rfl

/-- Inverse of `kerEuclidExtDerivZeroEquiv d` sends `c : ℝ` to `c • constOneZeroForm d`. -/
@[simp, grind =]
theorem coe_kerEuclidExtDerivZeroEquiv_symm_apply (d : ℕ) (c : ℝ) :
    ((kerEuclidExtDerivZeroEquiv d).symm c : EuclidZeroForm d) = c • constOneZeroForm d := by
  have heval : ∀ (x : EuclideanSpace ℝ (Fin d))
      (v : Fin 0 → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x),
      ((kerEuclidExtDerivZeroEquiv d).symm c : EuclidZeroForm d).1 x v = c := by
    intro x v
    have h0 : kerEuclidExtDerivZeroEquiv d ((kerEuclidExtDerivZeroEquiv d).symm c) = c :=
      (kerEuclidExtDerivZeroEquiv d).apply_symm_apply c
    rw [kerEuclidExtDerivZeroEquiv_apply] at h0
    have hclosed : ((kerEuclidExtDerivZeroEquiv d).symm c).1 ∈
        TauCeti.closedForms 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 0 := by
      rw [← ker_euclidExtDerivZero_eq_closedForms]
      exact ((kerEuclidExtDerivZeroEquiv d).symm c).2
    have hlc := (TauCeti.mem_closedForms_zero_iff _ _).mp hclosed
    obtain ⟨r, hr⟩ := (⟨_, hlc⟩ : LocallyConstant (EuclideanSpace ℝ (Fin d)) ℝ).exists_eq_const
    have hr0 : r = c := by
      have hx : ((kerEuclidExtDerivZeroEquiv d).symm c : EuclidZeroForm d).1 0 0 = r :=
        DFunLike.congr_fun hr 0
      exact hx.symm.trans h0
    have hrx : ((kerEuclidExtDerivZeroEquiv d).symm c : EuclidZeroForm d).1 x 0 = r :=
      DFunLike.congr_fun hr x
    rw [Subsingleton.elim v 0, hrx, hr0]
  refine TauCeti.SmoothBundleForm.ext fun x v ↦ ?_
  rw [heval x v, SetLike.val_smul, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
    constOneZeroForm_apply, smul_eq_mul, mul_one]

/-- A smooth `0`-form on `ℝ^d` lies in `ker(euclidExtDerivZero d)` if and only if it is a real
scalar multiple of `constOneZeroForm d`. -/
theorem mem_ker_euclidExtDerivZero_iff (d : ℕ) (φ : EuclidZeroForm d) :
    φ ∈ LinearMap.ker (euclidExtDerivZero d) ↔ ∃ c : ℝ, φ = c • constOneZeroForm d := by
  refine ⟨fun hφ ↦ ⟨kerEuclidExtDerivZeroEquiv d ⟨φ, hφ⟩, ?_⟩, ?_⟩
  · have hsymm := (kerEuclidExtDerivZeroEquiv d).symm_apply_apply ⟨φ, hφ⟩
    have hval : (((kerEuclidExtDerivZeroEquiv d).symm
        (kerEuclidExtDerivZeroEquiv d ⟨φ, hφ⟩) : _) : EuclidZeroForm d) = φ :=
      congrArg Subtype.val hsymm
    rw [coe_kerEuclidExtDerivZeroEquiv_symm_apply] at hval
    exact hval.symm
  · rintro ⟨c, rfl⟩
    exact Submodule.smul_mem _ c (constOneZeroForm_mem_ker d)

/-- The `1`-element `ℝ`-basis of `ker(euclidExtDerivZero d)` consisting of `constOneZeroForm d`. -/
noncomputable def kerEuclidExtDerivZeroBasis (d : ℕ) :
    Module.Basis (Fin 1) ℝ (LinearMap.ker (euclidExtDerivZero d)) :=
  (Module.Basis.singleton (Fin 1) ℝ).map (kerEuclidExtDerivZeroEquiv d).symm

/-- The single basis vector of `kerEuclidExtDerivZeroBasis d` is `constOneZeroForm d`. -/
@[simp, grind =]
theorem coe_kerEuclidExtDerivZeroBasis_apply (d : ℕ) (k : Fin 1) :
    (kerEuclidExtDerivZeroBasis d k : EuclidZeroForm d) = constOneZeroForm d := by
  rw [kerEuclidExtDerivZeroBasis, Module.Basis.map_apply, Module.Basis.singleton_apply,
    coe_kerEuclidExtDerivZeroEquiv_symm_apply, one_smul]

/-- The kernel of `euclidExtDerivZero d` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalKerEuclidExtDerivZero (d : ℕ) :
    FiniteDimensional ℝ (LinearMap.ker (euclidExtDerivZero d)) :=
  (kerEuclidExtDerivZeroEquiv d).symm.finiteDimensional

/-- The kernel of `euclidExtDerivZero d` has real dimension `1` for every `d : ℕ`. -/
theorem finrank_ker_euclidExtDerivZero (d : ℕ) :
    Module.finrank ℝ (LinearMap.ker (euclidExtDerivZero d)) = 1 := by
  rw [(kerEuclidExtDerivZeroEquiv d).finrank_eq, Module.finrank_self]

/-! ### Translation action of the integer lattice `ℤ^d` on `ℝ^d` and smooth forms -/

/-- The integer lattice group `G = ℤ^d`, packaged as a multiplicative commutative group acting by
translations on `ℝ^d` and by smooth pullback on differential forms. -/
@[ext]
structure LatticeGroup (d : ℕ) where
  /-- Underlying element of `Multiplicative (Fin d → ℤ)`. -/
  toVec : Multiplicative (Fin d → ℤ)
  deriving DecidableEq

/-- Construct an element of `LatticeGroup d` from an integer tuple `Fin d → ℤ`. -/
def LatticeGroup.ofIntVec {d : ℕ} (v : Fin d → ℤ) : LatticeGroup d :=
  ⟨Multiplicative.ofAdd v⟩

/-- The `i`-th integer coordinate of an element of `LatticeGroup d`. -/
def LatticeGroup.coord {d : ℕ} (g : LatticeGroup d) (i : Fin d) : ℤ :=
  g.toVec.toAdd i

/-- Coordinate evaluation of `LatticeGroup.ofIntVec`. -/
@[simp, grind =]
theorem LatticeGroup.coord_ofIntVec {d : ℕ} (v : Fin d → ℤ) (i : Fin d) :
    (LatticeGroup.ofIntVec v).coord i = v i := by rfl

/-- Extensionality of `LatticeGroup d` via integer coordinates. -/
theorem LatticeGroup.ext_coord {d : ℕ} {g h : LatticeGroup d}
    (H : ∀ i : Fin d, g.coord i = h.coord i) : g = h := by
  ext1; exact Multiplicative.toAdd.injective (funext H)

/-- Commutative group structure on `LatticeGroup d` inherited from `Multiplicative (Fin d → ℤ)`. -/
instance instCommGroupLatticeGroup (d : ℕ) : CommGroup (LatticeGroup d) where
  one := ⟨1⟩
  mul g h := ⟨g.toVec * h.toVec⟩
  inv g := ⟨g.toVec⁻¹⟩
  mul_assoc a b c := by ext1; exact mul_assoc a.toVec b.toVec c.toVec
  one_mul a := by ext1; exact one_mul a.toVec
  mul_one a := by ext1; exact mul_one a.toVec
  inv_mul_cancel a := by ext1; exact inv_mul_cancel a.toVec
  mul_comm a b := by ext1; exact mul_comm a.toVec b.toVec

/-- Coordinate of the identity in `LatticeGroup d`. -/
@[simp, grind =]
theorem LatticeGroup.coord_one {d : ℕ} (i : Fin d) : (1 : LatticeGroup d).coord i = 0 := by rfl

/-- Coordinate of a product in `LatticeGroup d`. -/
@[simp, grind =]
theorem LatticeGroup.coord_mul {d : ℕ} (g h : LatticeGroup d) (i : Fin d) :
    (g * h).coord i = g.coord i + h.coord i := by rfl

/-- Coordinate of an inverse in `LatticeGroup d`. -/
@[simp, grind =]
theorem LatticeGroup.coord_inv {d : ℕ} (g : LatticeGroup d) (i : Fin d) :
    g⁻¹.coord i = -g.coord i := by rfl

/-- Canonical multiplicative isomorphism `LatticeGroup d ≃* Multiplicative (Fin d → ℤ)`. -/
def latticeGroupMulEquiv (d : ℕ) : LatticeGroup d ≃* Multiplicative (Fin d → ℤ) where
  toFun := LatticeGroup.toVec
  invFun v := ⟨v⟩
  left_inv _ := by rfl
  right_inv _ := by rfl
  map_mul' _ _ := by rfl

/-- Coordinate of an integer power in `LatticeGroup d`. -/
@[simp, grind =]
theorem LatticeGroup.coord_zpow {d : ℕ} (g : LatticeGroup d) (n : ℤ) (i : Fin d) :
    (g ^ n).coord i = n * g.coord i := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih => rw [zpow_add, zpow_one, LatticeGroup.coord_mul, ih]; ring
  | pred k ih => rw [zpow_sub, zpow_one, LatticeGroup.coord_mul, LatticeGroup.coord_inv, ih]; ring

/-- Embedding of `LatticeGroup d` into `EuclideanSpace ℝ (Fin d)` as integer-coordinate vectors. -/
noncomputable def LatticeGroup.toEuclidean {d : ℕ} (g : LatticeGroup d) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦ (g.coord i : ℝ)

/-- Coordinate evaluation of `LatticeGroup.toEuclidean`. -/
@[simp, grind =]
theorem LatticeGroup.toEuclidean_apply {d : ℕ} (g : LatticeGroup d) (i : Fin d) :
    g.toEuclidean i = (g.coord i : ℝ) := by rfl

/-- `toEuclidean` maps `1` to `0`. -/
@[simp, grind =]
theorem LatticeGroup.toEuclidean_one (d : ℕ) : (1 : LatticeGroup d).toEuclidean = 0 := by
  ext i; simp

/-- `toEuclidean` converts group multiplication into vector addition. -/
@[simp, grind =]
theorem LatticeGroup.toEuclidean_mul {d : ℕ} (g h : LatticeGroup d) :
    (g * h).toEuclidean = g.toEuclidean + h.toEuclidean := by
  ext i; simp

/-- Translation action `g • x = x + g` of `LatticeGroup d` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable instance instMulActionLatticeGroupEuclideanSpace (d : ℕ) :
    MulAction (LatticeGroup d) (EuclideanSpace ℝ (Fin d)) where
  smul g x := x + g.toEuclidean
  one_smul x := by change x + (1 : LatticeGroup d).toEuclidean = x; simp
  mul_smul g h x := by
    change x + (g * h).toEuclidean = (x + h.toEuclidean) + g.toEuclidean
    rw [LatticeGroup.toEuclidean_mul]; abel

/-- Explicit translation formula `g • x = x + g.toEuclidean`. -/
theorem LatticeGroup.smul_euclidean_def {d : ℕ} (g : LatticeGroup d)
    (x : EuclideanSpace ℝ (Fin d)) :
    g • x = x + g.toEuclidean := by rfl

/-- Coordinatewise formula `(g • x)_i = x_i + g_i` for the lattice action on `ℝ^d`. -/
@[simp, grind =]
theorem LatticeGroup.smul_euclidean_apply {d : ℕ} (g : LatticeGroup d)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (g • x) i = x i + (g.coord i : ℝ) := by rfl

/-- `LatticeGroup d` acts smoothly (`C^n` for all `n`) by translations on `ℝ^d`. -/
instance instContMDiffConstSMulLatticeGroup (d : ℕ) {n : ℕ∞ω} :
    ContMDiffConstSMul 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) n (LatticeGroup d)
      (EuclideanSpace ℝ (Fin d)) where
  contMDiff_const_smul g := by
    change ContMDiff _ _ n fun x : EuclideanSpace ℝ (Fin d) ↦ x + g.toEuclidean
    exact contMDiff_id.add contMDiff_const

/-- `LatticeGroup d` acts continuously by translations on `ℝ^d`. -/
instance instContinuousConstSMulLatticeGroup (d : ℕ) :
    ContinuousConstSMul (LatticeGroup d) (EuclideanSpace ℝ (Fin d)) where
  continuous_const_smul g := by
    change Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ x + g.toEuclidean
    exact continuous_id.add continuous_const

/-- The translation action of `LatticeGroup d` on `ℝ^d` is free and cancellative. -/
instance instIsCancelSMulLatticeGroup (d : ℕ) :
    IsCancelSMul (LatticeGroup d) (EuclideanSpace ℝ (Fin d)) where
  left_cancel' _ _ _ h := add_right_cancel h
  right_cancel' g h _ heq := by
    have hvec : g.toEuclidean = h.toEuclidean := add_left_cancel heq
    refine LatticeGroup.ext_coord fun i ↦ Int.cast_injective (α := ℝ) ?_
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hvec

/-- The translation action of `LatticeGroup d` on `ℝ^d` is properly discontinuous. -/
instance instProperlyDiscontinuousSMulLatticeGroup (d : ℕ) :
    ProperlyDiscontinuousSMul (LatticeGroup d) (EuclideanSpace ℝ (Fin d)) where
  finite_disjoint_inter_image {K L} hK hL := by
    let diffSet : Set (EuclideanSpace ℝ (Fin d)) :=
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.1 - p.2) '' (L ×ˢ K)
    have hcomp : IsCompact diffSet := (hL.prod hK).image (continuous_fst.sub continuous_snd)
    obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
    let N : ℤ := ⌈max R 0⌉
    let box : Finset (LatticeGroup d) :=
      (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-N) N).image LatticeGroup.ofIntVec
    refine box.finite_toSet.subset fun g hg ↦ ?_
    rcases hg with ⟨_, ⟨x, hxK, rfl⟩, hgxL⟩
    have hdiff : g.toEuclidean ∈ diffSet := by
      refine ⟨(g • x, x), ⟨hgxL, hxK⟩, ?_⟩
      change (g • x) - x = g.toEuclidean
      rw [LatticeGroup.smul_euclidean_def, add_sub_cancel_left]
    have hnorm : ‖g.toEuclidean‖ ≤ (N : ℝ) := by
      have hball : ‖g.toEuclidean‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hR hdiff
      exact hball.trans ((le_max_left R 0).trans (Int.le_ceil _))
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨g.coord, ?_, LatticeGroup.ext_coord fun _ ↦ rfl⟩
    rw [Fintype.mem_piFinset]
    intro i
    have hi : |(g.coord i : ℝ)| ≤ (N : ℝ) := by
      calc
        |(g.coord i : ℝ)| = ‖g.toEuclidean.ofLp i‖ := by simp [Real.norm_eq_abs]
        _ ≤ ‖g.toEuclidean‖ := PiLp.norm_apply_le g.toEuclidean i
        _ ≤ (N : ℝ) := hnorm
    rcases abs_le.mp hi with ⟨hlo, hhi⟩
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

private theorem smoothForm_mpullback_congr {E H M E' H' M' F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I 1 M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    [TopologicalSpace M'] [ChartedSpace H' M'] {I' : ModelWithCorners ℝ E' H'}
    [IsManifold I' 1 M'] [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    {f₁ f₂ : M → M'} (h : f₁ = f₂) (hf₁ : ContMDiff I I' ∞ f₁) (hf₂ : ContMDiff I I' ∞ f₂)
    (φ : TauCeti.SmoothForm I' M' F k) :
    TauCeti.SmoothForm.mpullback f₁ hf₁ φ = TauCeti.SmoothForm.mpullback f₂ hf₂ φ := by
  subst h; rfl

/-- Induced left linear action of `LatticeGroup d` on smooth `k`-forms on `ℝ^d` via smooth
pullback along `x ↦ g • x` (using commutativity of `LatticeGroup d` for associativity). -/
noncomputable instance instDistribMulActionLatticeGroupSmoothForm (d k : ℕ) :
    DistribMulAction (LatticeGroup d)
      (TauCeti.SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) ℝ k) where
  smul g φ := TauCeti.SmoothForm.mpullback (g • ·) (contMDiff_const_smul g) φ
  one_smul φ := by
    change TauCeti.SmoothForm.mpullback ((1 : LatticeGroup d) • ·) _ φ = φ
    have hid : ((1 : LatticeGroup d) • · : EuclideanSpace ℝ (Fin d) → _) = id :=
      funext (one_smul _)
    rw [smoothForm_mpullback_congr hid _ contMDiff_id, TauCeti.SmoothForm.mpullback_id,
      LinearMap.id_apply]
  mul_smul g h φ := by
    change TauCeti.SmoothForm.mpullback ((g * h) • ·) _ φ =
      TauCeti.SmoothForm.mpullback (g • ·) _ (TauCeti.SmoothForm.mpullback (h • ·) _ φ)
    rw [TauCeti.SmoothForm.mpullback_mpullback]
    exact smoothForm_mpullback_congr
      (funext fun x ↦ by rw [mul_comm, mul_smul, Function.comp_apply]) _ _ φ
  smul_zero g := by exact map_zero (TauCeti.SmoothForm.mpullback (g • ·) (contMDiff_const_smul g))
  smul_add g φ ψ := by
    exact map_add (TauCeti.SmoothForm.mpullback (g • ·) (contMDiff_const_smul g)) φ ψ

/-- Unfolding identity expressing `g • φ` on smooth `k`-forms as `SmoothForm.mpullback`. -/
theorem latticeGroup_smul_smoothForm_def {d k : ℕ} (g : LatticeGroup d)
    (φ : TauCeti.SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) ℝ k) :
    g • φ = TauCeti.SmoothForm.mpullback (g • ·) (contMDiff_const_smul g) φ := by rfl

/-- Scalar multiplication by `LatticeGroup d` on smooth `k`-forms commutes with real scalars. -/
instance instSMulCommClassLatticeGroupRealSmoothForm (d k : ℕ) :
    SMulCommClass (LatticeGroup d) ℝ
      (TauCeti.SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) ℝ k) where
  smul_comm g r φ := by
    rw [latticeGroup_smul_smoothForm_def, latticeGroup_smul_smoothForm_def]
    exact map_smul (TauCeti.SmoothForm.mpullback (g • ·) (contMDiff_const_smul g)) r φ

/-- Pointwise evaluation of `g • φ` for a smooth `0`-form `φ : EuclidZeroForm d`:
`(g • φ)(x) = φ(g • x)`. -/
@[simp, grind =]
theorem smul_euclidZeroForm_apply {d : ℕ} (g : LatticeGroup d) (φ : EuclidZeroForm d)
    (x : EuclideanSpace ℝ (Fin d))
    (v : Fin 0 → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x) :
    (g • φ).1 x v = φ.1 (g • x) 0 := by
  rw [latticeGroup_smul_smoothForm_def, TauCeti.SmoothForm.mpullback_apply]
  congr 1
  exact Subsingleton.elim _ 0

/-- Equivariance `g ∘ π = π ∘ g` of the exterior derivative on smooth `0`-forms under
`LatticeGroup d`. -/
theorem euclidExtDerivZero_smul (d : ℕ) (g : LatticeGroup d) (φ : EuclidZeroForm d) :
    euclidExtDerivZero d (g • φ) = g • euclidExtDerivZero d φ := by
  rw [euclidExtDerivZero_def, latticeGroup_smul_smoothForm_def, latticeGroup_smul_smoothForm_def,
    TauCeti.SmoothForm.mextDerivₗ_mpullback]

/-- Every element of `LatticeGroup d` fixes the constant smooth `0`-form `constOneZeroForm d`. -/
@[simp, grind =]
theorem smul_constOneZeroForm (d : ℕ) (g : LatticeGroup d) :
    g • constOneZeroForm d = constOneZeroForm d := by
  refine TauCeti.SmoothBundleForm.ext fun x v ↦ ?_
  rw [smul_euclidZeroForm_apply, constOneZeroForm_apply, constOneZeroForm_apply]

/-- Inclusion `ker π ≤ U^G`: every closed smooth `0`-form on `ℝ^d` is invariant under
`LatticeGroup d`. -/
theorem ker_euclidExtDerivZero_le_fixedSubmodule (d : ℕ) :
    LinearMap.ker (euclidExtDerivZero d) ≤ fixedSubmodule (LatticeGroup d) (EuclidZeroForm d) := by
  intro φ hφ
  obtain ⟨c, rfl⟩ := (mem_ker_euclidExtDerivZero_iff d φ).mp hφ
  rw [mem_fixedSubmodule_iff]
  intro g
  rw [smul_comm, smul_constOneZeroForm]

/-- The `i`-th standard basis generator `e_i` of `LatticeGroup d = ℤ^d`. -/
def latticeStdGen (d : ℕ) (i : Fin d) : LatticeGroup d :=
  LatticeGroup.ofIntVec (Pi.single i 1)

/-- Unfolding identity for `latticeStdGen`. -/
theorem latticeStdGen_def (d : ℕ) (i : Fin d) :
    latticeStdGen d i = LatticeGroup.ofIntVec (Pi.single i 1) := by rfl

/-- Coordinate values of the `i`-th standard generator `latticeStdGen d i`. -/
@[simp, grind =]
theorem coord_latticeStdGen (d : ℕ) (i j : Fin d) :
    (latticeStdGen d i).coord j = if i = j then 1 else 0 := by
  by_cases hij : i = j <;> simp [latticeStdGen_def, hij, eq_comm]

/-- Decomposition of any lattice element `g : LatticeGroup d` in the standard generators. -/
theorem eq_prod_zpow_latticeStdGen {d : ℕ} (g : LatticeGroup d) :
    g = ∏ i : Fin d, (latticeStdGen d i) ^ g.coord i := by
  refine LatticeGroup.ext_coord fun j ↦ ?_
  have hcoord : ∀ s : Finset (Fin d),
      (∏ i ∈ s, (latticeStdGen d i) ^ g.coord i).coord j =
        ∑ i ∈ s, g.coord i * (latticeStdGen d i).coord j := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih =>
      rw [Finset.prod_cons, Finset.sum_cons, LatticeGroup.coord_mul, LatticeGroup.coord_zpow, ih]
  rw [hcoord]; simp

/-- The standard generators `e_1, ..., e_d` generate the entire lattice group `LatticeGroup d`. -/
theorem closure_range_latticeStdGen (d : ℕ) :
    Subgroup.closure (Set.range (latticeStdGen d)) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  rw [eq_prod_zpow_latticeStdGen g]
  refine Subgroup.prod_mem _ fun i _ ↦ Subgroup.zpow_mem _ ?_ (g.coord i)
  exact Subgroup.subset_closure ⟨i, rfl⟩

/-- Translation of the `j`-th coordinate `0`-form by any lattice element `g` shifts it by
`g_j • 1`. -/
theorem smul_coordZeroForm_sub (d : ℕ) (g : LatticeGroup d) (j : Fin d) :
    g • coordZeroForm d j - coordZeroForm d j = (g.coord j : ℝ) • constOneZeroForm d := by
  refine TauCeti.SmoothBundleForm.ext fun x v ↦ ?_
  simp [smul_eq_mul]

/-- Kronecker-delta cocycle identity `(e_i - id) f_j = δ_{i,j} 1` for the standard generators of
`ℤ^d` and coordinate `0`-forms on `ℝ^d`. -/
theorem latticeStdGen_smul_coordZeroForm_sub (d : ℕ) (i j : Fin d) :
    latticeStdGen d i • coordZeroForm d j - coordZeroForm d j =
      if i = j then constOneZeroForm d else 0 := by
  rw [smul_coordZeroForm_sub, coord_latticeStdGen]
  split_ifs <;> simp

/-- Every coordinate `1`-form `dx_j` on `ℝ^d` is invariant under `LatticeGroup d`. -/
theorem coordOneForm_mem_fixedSubmodule (d : ℕ) (j : Fin d) :
    coordOneForm d j ∈ fixedSubmodule (LatticeGroup d) (EuclidOneForm d) := by
  rw [mem_fixedSubmodule_iff]
  intro g
  rw [coordOneForm_def, ← euclidExtDerivZero_smul, ← sub_eq_zero, ← map_sub,
    smul_coordZeroForm_sub, map_smul,
    LinearMap.mem_ker.mp (constOneZeroForm_mem_ker d), smul_zero]

/-- Every coordinate `1`-form `dx_j` lies in the `ℤ^d`-invariant range `π(U)^G`. -/
theorem coordOneForm_mem_invRange (d : ℕ) (j : Fin d) :
    coordOneForm d j ∈ invRange (LatticeGroup d) (euclidExtDerivZero d) :=
  mem_invRange_iff.mpr ⟨⟨coordZeroForm d j, rfl⟩, coordOneForm_mem_fixedSubmodule d j⟩

/-- The quotient space `π(U)^G / π(U^G)` for the exterior derivative on `ℝ^d` under `ℤ^d` is
finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalInvRangeQuotientEuclid (d : ℕ) :
    FiniteDimensional ℝ (invRangeQuotient (LatticeGroup d) (euclidExtDerivZero d)) :=
  finiteDimensional_invRangeQuotient (euclidExtDerivZero_smul d) (latticeStdGen d)
    (closure_range_latticeStdGen d)

/-- The invariant range quotient `π(U)^G / π(U^G)` of `euclidExtDerivZero d` under
`LatticeGroup d` has real dimension `d`. -/
theorem finrank_invRangeQuotient_euclidExtDerivZero (d : ℕ) :
    Module.finrank ℝ (invRangeQuotient (LatticeGroup d) (euclidExtDerivZero d)) = d := by
  have h := finrank_invRangeQuotient_eq_of_delta (kerEuclidExtDerivZeroBasis d) (latticeStdGen d)
    (closure_range_latticeStdGen d) (euclidExtDerivZero_smul d)
    (ker_euclidExtDerivZero_le_fixedSubmodule d) (fun j _ ↦ coordZeroForm d j)
    fun i j k ↦ by
      rw [coe_kerEuclidExtDerivZeroBasis_apply, latticeStdGen_smul_coordZeroForm_sub]
  simpa only [Nat.one_mul] using h

/-! ### Poincaré lemma, quotient manifold `𝕋^d = ℝ^d / ℤ^d`, and first de Rham cohomology -/

/-- By the Poincaré lemma on the normed space `ℝ^d`, the range of `euclidExtDerivZero d` equals
the submodule of closed smooth `1`-forms on `ℝ^d`: a smooth `1`-form on `ℝ^d` is exact if and only
if it is closed. -/
theorem range_euclidExtDerivZero_eq_closedForms (d : ℕ) :
    LinearMap.range (euclidExtDerivZero d) =
      TauCeti.closedForms 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 1 := by
  rw [euclidExtDerivZero_def, ← TauCeti.exactForms_succ,
    TauCeti.exactForms_succ_eq_closedForms_normedSpace]

/-- A smooth `1`-form on `ℝ^d` lies in `invRange (LatticeGroup d) (euclidExtDerivZero d)` if and
only if it is closed and `LatticeGroup d`-invariant. -/
theorem mem_invRange_euclidExtDerivZero_iff (d : ℕ) (w : EuclidOneForm d) :
    w ∈ invRange (LatticeGroup d) (euclidExtDerivZero d) ↔
      w ∈ TauCeti.closedForms 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) 1 ∧
        w ∈ fixedSubmodule (LatticeGroup d) (EuclidOneForm d) := by
  rw [mem_invRange_iff, range_euclidExtDerivZero_eq_closedForms]

/-- The smooth `d`-dimensional flat torus `𝕋^d = ℝ^d / ℤ^d`, constructed as the orbit-space
quotient manifold of `EuclideanSpace ℝ (Fin d)` by the free, properly discontinuous translation
action of `LatticeGroup d`. -/
abbrev FlatTorus (d : ℕ) : Type :=
  MulAction.orbitRel.Quotient (LatticeGroup d) (EuclideanSpace ℝ (Fin d))

/-- The canonical smooth covering projection `ℝ^d → 𝕋^d`. -/
noncomputable abbrev flatTorusMk (d : ℕ) : EuclideanSpace ℝ (Fin d) → FlatTorus d :=
  Quotient.mk (MulAction.orbitRel (LatticeGroup d) (EuclideanSpace ℝ (Fin d)))

/-- Smoothness (`ContMDiff`) of the orbit projection `flatTorusMk d : ℝ^d → 𝕋^d`. -/
theorem contMDiff_flatTorusMk (d : ℕ) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ (flatTorusMk d) :=
  TauCeti.isLocalDiffeomorph_quotientMk.contMDiff

/-- The flat torus `FlatTorus d` is compact for every `d : ℕ`. -/
theorem compactSpace_flatTorus (d : ℕ) : CompactSpace (FlatTorus d) := by
  let cube : Set (EuclideanSpace ℝ (Fin d)) :=
    (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹' Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1
  have hcube : IsCompact cube := (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.isCompact_preimage.2
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  refine ⟨(hcube.image continuous_quot_mk).of_isClosed_subset isClosed_univ fun q _ ↦ ?_⟩
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
  refine ⟨LatticeGroup.ofIntVec (fun i ↦ -⌊x i⌋) • x, fun i _ ↦ ?_,
    MulAction.orbitRel.Quotient.quotient_smul_eq⟩
  change x i + (-⌊x i⌋ : ℤ) ∈ Set.Icc (0 : ℝ) 1
  rw [Int.cast_neg, ← sub_eq_add_neg]; exact ⟨Int.fract_nonneg (x i), (Int.fract_lt_one (x i)).le⟩

/-- Convert membership in `fixedSubmodule (LatticeGroup d)` into smooth pullback invariance. -/
theorem mpullback_eq_of_mem_fixedSubmodule {d k : ℕ}
    {α : TauCeti.SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) ℝ k}
    (hα : α ∈ fixedSubmodule (LatticeGroup d)
      (TauCeti.SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) ℝ k))
    (g : LatticeGroup d) :
    TauCeti.SmoothForm.mpullback (g • ·) (contMDiff_const_smul g) α = α := by
  rw [← latticeGroup_smul_smoothForm_def]; exact mem_fixedSubmodule_iff.mp hα g

/-- Pulling back any smooth `k`-form on `FlatTorus d` along `flatTorusMk d` produces a
`LatticeGroup d`-invariant smooth `k`-form on `ℝ^d`. -/
theorem mpullback_flatTorusMk_mem_fixedSubmodule {d k : ℕ}
    (β : TauCeti.SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (FlatTorus d) ℝ k) :
    TauCeti.SmoothForm.mpullback (flatTorusMk d) (contMDiff_flatTorusMk d) β ∈
      fixedSubmodule (LatticeGroup d)
        (TauCeti.SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) ℝ k) := by
  rw [mem_fixedSubmodule_iff]; intro g
  rw [latticeGroup_smul_smoothForm_def, TauCeti.SmoothForm.mpullback_mpullback]
  exact smoothForm_mpullback_congr
    (funext fun x ↦ Quotient.sound (MulAction.mem_orbit x g)) _ _ β

/-- Canonical `ℝ`-linear isomorphism between `LatticeGroup d`-invariant smooth `k`-forms on `ℝ^d`
and smooth `k`-forms on the quotient manifold `FlatTorus d`, given by `TauCeti.SmoothForm.descend`
and pullback along `flatTorusMk d`. -/
noncomputable def torusSmoothFormsEquiv (d k : ℕ) :
    ↥(fixedSubmodule (LatticeGroup d)
      (TauCeti.SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) ℝ k)) ≃ₗ[ℝ]
      TauCeti.SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (FlatTorus d) ℝ k where
  toFun α := TauCeti.SmoothForm.descend α.1 (mpullback_eq_of_mem_fixedSubmodule α.2)
  invFun β := ⟨TauCeti.SmoothForm.mpullback (flatTorusMk d) (contMDiff_flatTorusMk d) β,
    mpullback_flatTorusMk_mem_fixedSubmodule β⟩
  left_inv _ := by exact Subtype.ext TauCeti.SmoothForm.mpullback_quotientMk_descend
  right_inv _ := by exact (TauCeti.SmoothForm.eq_descend_iff.mpr rfl).symm
  map_add' _ _ := by
    apply TauCeti.SmoothForm.mpullback_quotientMk_injective
    rw [map_add, TauCeti.SmoothForm.mpullback_quotientMk_descend,
      TauCeti.SmoothForm.mpullback_quotientMk_descend,
      TauCeti.SmoothForm.mpullback_quotientMk_descend, Submodule.coe_add]
  map_smul' _ _ := by
    apply TauCeti.SmoothForm.mpullback_quotientMk_injective
    rw [RingHom.id_apply, map_smul, TauCeti.SmoothForm.mpullback_quotientMk_descend,
      TauCeti.SmoothForm.mpullback_quotientMk_descend, Submodule.coe_smul]

/-- `torusSmoothFormsEquiv d k` acts by `TauCeti.SmoothForm.descend`. -/
@[simp, grind =]
theorem torusSmoothFormsEquiv_apply {d k : ℕ}
    (α : ↥(fixedSubmodule (LatticeGroup d)
      (TauCeti.SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) ℝ k))) :
    torusSmoothFormsEquiv d k α =
      TauCeti.SmoothForm.descend α.1 (mpullback_eq_of_mem_fixedSubmodule α.2) := by rfl

/-- `(torusSmoothFormsEquiv d k).symm` acts by smooth pullback along `flatTorusMk d`. -/
@[simp, grind =]
theorem coe_torusSmoothFormsEquiv_symm_apply {d k : ℕ}
    (β : TauCeti.SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (FlatTorus d) ℝ k) :
    ((torusSmoothFormsEquiv d k).symm β).1 =
      TauCeti.SmoothForm.mpullback (flatTorusMk d) (contMDiff_flatTorusMk d) β := by rfl

/-- Canonical `ℝ`-linear isomorphism `π(U)^G ≃ₗ[ℝ] Ω¹_closed(𝕋^d)` identifying `ℤ^d`-invariant
exact (= closed) smooth `1`-forms on `ℝ^d` with closed smooth `1`-forms on `FlatTorus d`. -/
noncomputable def torusClosedOneFormsEquiv (d : ℕ) :
    ↥(invRange (LatticeGroup d) (euclidExtDerivZero d)) ≃ₗ[ℝ]
      ↥(TauCeti.closedForms 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (FlatTorus d) 1) where
  toFun w := ⟨TauCeti.SmoothForm.descend w.1
      (mpullback_eq_of_mem_fixedSubmodule (mem_invRange_iff.mp w.2).2), by
    rw [TauCeti.mem_closedForms, ← TauCeti.SmoothForm.isClosed_def,
      TauCeti.SmoothForm.isClosed_descend_iff, TauCeti.SmoothForm.isClosed_def,
      ← TauCeti.mem_closedForms]
    exact ((mem_invRange_euclidExtDerivZero_iff d w.1).mp w.2).1⟩
  invFun β := ⟨TauCeti.SmoothForm.mpullback (flatTorusMk d) (contMDiff_flatTorusMk d) β.1, by
    rw [mem_invRange_euclidExtDerivZero_iff, TauCeti.mem_closedForms,
      ← TauCeti.SmoothForm.isClosed_def]
    exact ⟨((TauCeti.SmoothForm.isClosed_def β.1).mpr
      ((TauCeti.mem_closedForms _ β.1).mp β.2)).mpullback _ (contMDiff_flatTorusMk d),
      mpullback_flatTorusMk_mem_fixedSubmodule β.1⟩⟩
  left_inv _ := by exact Subtype.ext TauCeti.SmoothForm.mpullback_quotientMk_descend
  right_inv _ := by exact Subtype.ext (TauCeti.SmoothForm.eq_descend_iff.mpr rfl).symm
  map_add' w₁ w₂ := by
    exact Subtype.ext ((torusSmoothFormsEquiv d 1).map_add
      ⟨w₁.1, (mem_invRange_iff.mp w₁.2).2⟩ ⟨w₂.1, (mem_invRange_iff.mp w₂.2).2⟩)
  map_smul' r w := by
    exact Subtype.ext ((torusSmoothFormsEquiv d 1).map_smul r ⟨w.1, (mem_invRange_iff.mp w.2).2⟩)

/-- Underlying smooth `1`-form of `torusClosedOneFormsEquiv d w` on `FlatTorus d`. -/
@[simp, grind =]
theorem coe_torusClosedOneFormsEquiv_apply (d : ℕ)
    (w : ↥(invRange (LatticeGroup d) (euclidExtDerivZero d))) :
    (torusClosedOneFormsEquiv d w).1 =
      TauCeti.SmoothForm.descend w.1
        (mpullback_eq_of_mem_fixedSubmodule (mem_invRange_iff.mp w.2).2) := by rfl

/-- Underlying smooth `1`-form of `(torusClosedOneFormsEquiv d).symm β` on `ℝ^d`. -/
@[simp, grind =]
theorem coe_torusClosedOneFormsEquiv_symm_apply (d : ℕ)
    (β : ↥(TauCeti.closedForms 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (FlatTorus d) 1)) :
    ((torusClosedOneFormsEquiv d).symm β).1 =
      TauCeti.SmoothForm.mpullback (flatTorusMk d) (contMDiff_flatTorusMk d) β.1 := by rfl

/-- A `LatticeGroup d`-invariant smooth `1`-form `w` on `ℝ^d` descends to an exact `1`-form on
`FlatTorus d` if and only if `w` lies in `π(U^G) = (fixedSubmodule (LatticeGroup d) U).map π`. -/
theorem descend_mem_exactForms_iff {d : ℕ} {w : EuclidOneForm d}
    (hw : ∀ g : LatticeGroup d,
      TauCeti.SmoothForm.mpullback (g • ·) (contMDiff_const_smul g) w = w) :
    TauCeti.SmoothForm.descend w hw ∈
        TauCeti.exactForms 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (FlatTorus d) 1 ↔
      w ∈ (fixedSubmodule (LatticeGroup d) (EuclidZeroForm d)).map (euclidExtDerivZero d) := by
  rw [TauCeti.exactForms_succ, LinearMap.mem_range, Submodule.mem_map]
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨TauCeti.SmoothForm.mpullback (flatTorusMk d) (contMDiff_flatTorusMk d) f,
      mpullback_flatTorusMk_mem_fixedSubmodule f, ?_⟩,
    fun ⟨φ, hφ, hπφ⟩ ↦ ⟨TauCeti.SmoothForm.descend φ (mpullback_eq_of_mem_fixedSubmodule hφ), ?_⟩⟩
  · rw [euclidExtDerivZero_def, TauCeti.SmoothForm.mextDerivₗ_mpullback]
    simpa only [TauCeti.SmoothForm.mpullback_quotientMk_descend] using
      congrArg (TauCeti.SmoothForm.mpullback (flatTorusMk d) (contMDiff_flatTorusMk d)) hf
  · rw [TauCeti.SmoothForm.mextDerivₗ_descend]
    apply TauCeti.SmoothForm.mpullback_quotientMk_injective
    rw [TauCeti.SmoothForm.mpullback_quotientMk_descend,
      TauCeti.SmoothForm.mpullback_quotientMk_descend, ← euclidExtDerivZero_def, hπφ]

/-- Canonical `ℝ`-linear isomorphism `π(U^G) ≃ₗ[ℝ] Ω¹_exact(𝕋^d)` identifying differentials of
`ℤ^d`-invariant smooth `0`-forms on `ℝ^d` with exact smooth `1`-forms on `FlatTorus d`. -/
noncomputable def torusExactOneFormsEquiv (d : ℕ) :
    ↥((fixedSubmodule (LatticeGroup d) (EuclidZeroForm d)).map (euclidExtDerivZero d)) ≃ₗ[ℝ]
      ↥(TauCeti.exactForms 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (FlatTorus d) 1) where
  toFun w := ⟨TauCeti.SmoothForm.descend w.1 (mpullback_eq_of_mem_fixedSubmodule
      (mem_invRange_iff.mp (map_fixedSubmodule_le_invRange (euclidExtDerivZero_smul d) w.2)).2),
    (descend_mem_exactForms_iff _).mpr w.2⟩
  invFun β := ⟨TauCeti.SmoothForm.mpullback (flatTorusMk d) (contMDiff_flatTorusMk d) β.1, by
    have hdesc : TauCeti.SmoothForm.descend
        (TauCeti.SmoothForm.mpullback (flatTorusMk d) (contMDiff_flatTorusMk d) β.1)
        (mpullback_eq_of_mem_fixedSubmodule (mpullback_flatTorusMk_mem_fixedSubmodule β.1)) =
        β.1 := (TauCeti.SmoothForm.eq_descend_iff.mpr rfl).symm
    exact (descend_mem_exactForms_iff _).mp (hdesc.symm ▸ β.2)⟩
  left_inv _ := by exact Subtype.ext TauCeti.SmoothForm.mpullback_quotientMk_descend
  right_inv _ := by exact Subtype.ext (TauCeti.SmoothForm.eq_descend_iff.mpr rfl).symm
  map_add' w₁ w₂ := by
    exact Subtype.ext ((torusSmoothFormsEquiv d 1).map_add
      ⟨w₁.1, (mem_invRange_iff.mp
        (map_fixedSubmodule_le_invRange (euclidExtDerivZero_smul d) w₁.2)).2⟩
      ⟨w₂.1, (mem_invRange_iff.mp
        (map_fixedSubmodule_le_invRange (euclidExtDerivZero_smul d) w₂.2)).2⟩)
  map_smul' r w := by
    exact Subtype.ext ((torusSmoothFormsEquiv d 1).map_smul r
      ⟨w.1, (mem_invRange_iff.mp
        (map_fixedSubmodule_le_invRange (euclidExtDerivZero_smul d) w.2)).2⟩)

/-- Underlying smooth `1`-form of `torusExactOneFormsEquiv d w` on `FlatTorus d`. -/
@[simp, grind =]
theorem coe_torusExactOneFormsEquiv_apply (d : ℕ)
    (w : ↥((fixedSubmodule (LatticeGroup d) (EuclidZeroForm d)).map (euclidExtDerivZero d))) :
    (torusExactOneFormsEquiv d w).1 =
      TauCeti.SmoothForm.descend w.1 (mpullback_eq_of_mem_fixedSubmodule (mem_invRange_iff.mp
        (map_fixedSubmodule_le_invRange (euclidExtDerivZero_smul d) w.2)).2) := by rfl

/-- Underlying smooth `1`-form of `(torusExactOneFormsEquiv d).symm β` on `ℝ^d`. -/
@[simp, grind =]
theorem coe_torusExactOneFormsEquiv_symm_apply (d : ℕ)
    (β : ↥(TauCeti.exactForms 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (FlatTorus d) 1)) :
    ((torusExactOneFormsEquiv d).symm β).1 =
      TauCeti.SmoothForm.mpullback (flatTorusMk d) (contMDiff_flatTorusMk d) β.1 := by rfl

/-- Canonical `ℝ`-linear isomorphism `π(U)^G / π(U^G) ≃ₗ[ℝ] H¹_dR(𝕋^d)` between the invariant
range quotient of `euclidExtDerivZero d` and the first de Rham cohomology of `FlatTorus d`. -/
noncomputable def invRangeQuotientEquivTorusDeRhamOne (d : ℕ) :
    invRangeQuotient (LatticeGroup d) (euclidExtDerivZero d) ≃ₗ[ℝ]
      TauCeti.deRhamCohomology 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (FlatTorus d) 1 :=
  invRangeQuotientEquivOfSurjective (euclidExtDerivZero d)
    ((TauCeti.deRhamCohomology.mk 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (M := FlatTorus d) 1).comp
      (torusClosedOneFormsEquiv d).toLinearMap)
    ((TauCeti.deRhamCohomology.mk_surjective 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 1).comp
      (torusClosedOneFormsEquiv d).surjective)
    (by intro x; rw [LinearMap.comp_apply, LinearEquiv.coe_coe,
          TauCeti.deRhamCohomology.mk_eq_zero_iff, coe_torusClosedOneFormsEquiv_apply,
          descend_mem_exactForms_iff])

/-- Evaluation of `invRangeQuotientEquivTorusDeRhamOne d` on the quotient class of a closed
invariant `1`-form `x`. -/
@[simp, grind =]
theorem invRangeQuotientEquivTorusDeRhamOne_mk (d : ℕ)
    (x : ↥(invRange (LatticeGroup d) (euclidExtDerivZero d))) :
    invRangeQuotientEquivTorusDeRhamOne d (invRangeQuotientMk (euclidExtDerivZero d) x) =
      TauCeti.deRhamCohomology.mk 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 1
        (torusClosedOneFormsEquiv d x) := by
  rw [invRangeQuotientEquivTorusDeRhamOne, invRangeQuotientEquivOfSurjective_mk]; rfl

/-! ### Canonical decomposition of closed `ℤ^d`-invariant `1`-forms on `ℝ^d` -/

/-- Every closed `LatticeGroup d`-invariant smooth `1`-form `w` on `ℝ^d` decomposes as
`w = d(∑ i, a i • x_i + f)` for a uniquely determined coefficient tuple `a : Fin d → ℝ` and a
`LatticeGroup d`-invariant smooth `0`-form `f`. -/
theorem closed_inv_oneForm_decomp {d : ℕ} {w : EuclidOneForm d}
    (hw_closed : w ∈ TauCeti.closedForms 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) 1)
    (hw_inv : w ∈ fixedSubmodule (LatticeGroup d) (EuclidOneForm d)) :
    ∃! a : Fin d → ℝ,
      ∃ f ∈ fixedSubmodule (LatticeGroup d) (EuclidZeroForm d),
        w = euclidExtDerivZero d (∑ i : Fin d, a i • coordZeroForm d i + f) := by
  have hw_mem := (mem_invRange_euclidExtDerivZero_iff d w).mpr ⟨hw_closed, hw_inv⟩
  have hdelta : ∀ (i j : Fin d) (k : Fin 1),
      latticeStdGen d i • coordZeroForm d j - coordZeroForm d j =
        if i = j then (kerEuclidExtDerivZeroBasis d k : EuclidZeroForm d) else 0 := fun i j k ↦ by
    rw [coe_kerEuclidExtDerivZeroBasis_apply, latticeStdGen_smul_coordZeroForm_sub]
  obtain ⟨a_mat, ⟨f, hf_inv, hwf⟩, huniq⟩ :=
    cor_decomp (kerEuclidExtDerivZeroBasis d) (latticeStdGen d) (closure_range_latticeStdGen d)
      (euclidExtDerivZero_smul d) (ker_euclidExtDerivZero_le_fixedSubmodule d)
      (fun j _ ↦ coordZeroForm d j) hdelta hw_mem
  refine ⟨fun i ↦ a_mat i 0, ⟨f, hf_inv, by simpa only [Fin.sum_univ_one] using hwf⟩,
    fun a' ⟨f', hf'_inv, hwf'⟩ ↦ ?_⟩
  have hmat := huniq (fun j _ ↦ coordZeroForm d j) hdelta (fun i _ ↦ a' i) f' hf'_inv
    (by simpa only [Fin.sum_univ_one] using hwf')
  exact funext fun i ↦ congrFun (congrFun hmat i) 0

/-- Every linear combination `∑ i, a i • dx_i` of coordinate `1`-forms lies in `π(U)^G`. -/
theorem sum_smul_coordOneForm_mem_invRange (d : ℕ) (a : Fin d → ℝ) :
    ∑ i : Fin d, a i • coordOneForm d i ∈ invRange (LatticeGroup d) (euclidExtDerivZero d) :=
  Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (a i) (coordOneForm_mem_invRange d i)

private theorem sum_smul_coordOneForm_eq_extDeriv (d : ℕ) (a : Fin d → ℝ) :
    ∑ i : Fin d, a i • coordOneForm d i =
      euclidExtDerivZero d (∑ i : Fin d, a i • coordZeroForm d i) := by
  rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, coordOneForm_def]

/-- Canonical `ℝ`-linear isomorphism `invRangeQuotient (LatticeGroup d) (euclidExtDerivZero d)
≃ₗ[ℝ] (Fin d → ℝ)` assigning to each invariant-range quotient class its unique coordinate
coefficient tuple. -/
noncomputable def invRangeQuotientEquivFinFun (d : ℕ) :
    invRangeQuotient (LatticeGroup d) (euclidExtDerivZero d) ≃ₗ[ℝ] (Fin d → ℝ) :=
  let ψ : (Fin d → ℝ) →ₗ[ℝ] invRangeQuotient (LatticeGroup d) (euclidExtDerivZero d) :=
    { toFun := fun a ↦ invRangeQuotientMk (euclidExtDerivZero d)
        ⟨∑ i : Fin d, a i • coordOneForm d i, sum_smul_coordOneForm_mem_invRange d a⟩
      map_add' := fun a₁ a₂ ↦ by
        rw [← map_add]; congr 1; ext : 1; simp [Finset.sum_add_distrib, add_smul]
      map_smul' := fun r a ↦ by
        rw [RingHom.id_apply, ← map_smul]; congr 1; ext : 1; simp [Finset.smul_sum, smul_smul] }
  (LinearEquiv.ofBijective ψ (by
    refine ⟨fun a₁ a₂ hψ ↦ ?_, fun q ↦ ?_⟩
    · rcases invRangeQuotientMk_eq_iff.mp hψ with ⟨f, hf_inv, hπf⟩
      have hmem₁ := (mem_invRange_euclidExtDerivZero_iff d _).mp
        (sum_smul_coordOneForm_mem_invRange d a₁)
      obtain ⟨a, _, huniq⟩ := closed_inv_oneForm_decomp hmem₁.1 hmem₁.2
      have ha₁ : a₁ = a := huniq a₁ ⟨0, (fixedSubmodule _ _).zero_mem, by
        rw [add_zero, sum_smul_coordOneForm_eq_extDeriv]⟩
      have ha₂ : a₂ = a := huniq a₂ ⟨f, hf_inv, by
        have hf' : euclidExtDerivZero d f =
            (∑ i : Fin d, a₁ i • coordOneForm d i) - ∑ i : Fin d, a₂ i • coordOneForm d i := hπf
        rw [map_add, ← sum_smul_coordOneForm_eq_extDeriv, hf', add_sub_cancel]⟩
      exact ha₁.trans ha₂.symm
    · obtain ⟨⟨w, hw⟩, rfl⟩ := invRangeQuotientMk_surjective (euclidExtDerivZero d) q
      have hmem := (mem_invRange_euclidExtDerivZero_iff d w).mp hw
      obtain ⟨a, ⟨f, hf_inv, hwf⟩, -⟩ := closed_inv_oneForm_decomp hmem.1 hmem.2
      refine ⟨a, invRangeQuotientMk_eq_iff.mpr ⟨-f, (fixedSubmodule _ _).neg_mem hf_inv, ?_⟩⟩
      change euclidExtDerivZero d (-f) = (∑ i : Fin d, a i • coordOneForm d i) - w
      rw [hwf, map_neg, map_add, ← sum_smul_coordOneForm_eq_extDeriv]; abel)).symm

/-- Inverse of `invRangeQuotientEquivFinFun d` maps `a : Fin d → ℝ` to the class of
`∑ i, a i • dx_i`. -/
@[simp, grind =]
theorem invRangeQuotientEquivFinFun_symm_apply (d : ℕ) (a : Fin d → ℝ) :
    (invRangeQuotientEquivFinFun d).symm a =
      invRangeQuotientMk (euclidExtDerivZero d)
        ⟨∑ i : Fin d, a i • coordOneForm d i, sum_smul_coordOneForm_mem_invRange d a⟩ := by rfl

/-- Canonical `ℝ`-linear isomorphism `H¹_dR(𝕋^d) ≃ₗ[ℝ] (Fin d → ℝ)` identifying the first de Rham
cohomology of `FlatTorus d` with `ℝ^d`. -/
noncomputable def torusDeRhamOneEquiv (d : ℕ) :
    TauCeti.deRhamCohomology 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (FlatTorus d) 1 ≃ₗ[ℝ] (Fin d → ℝ) :=
  (invRangeQuotientEquivTorusDeRhamOne d).symm.trans (invRangeQuotientEquivFinFun d)

/-- The first de Rham cohomology `H¹_dR(𝕋^d)` of the flat torus is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalTorusDeRhamOne (d : ℕ) :
    FiniteDimensional ℝ
      (TauCeti.deRhamCohomology 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (FlatTorus d) 1) :=
  (torusDeRhamOneEquiv d).symm.finiteDimensional

/-- The first de Rham cohomology `H¹_dR(𝕋^d)` of the `d`-dimensional flat torus has real
dimension `d` (valid for all `d : ℕ`, including `d = 0`). -/
theorem finrank_torusDeRhamOne (d : ℕ) :
    Module.finrank ℝ
      (TauCeti.deRhamCohomology 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (FlatTorus d) 1) = d := by
  rw [(torusDeRhamOneEquiv d).finrank_eq, Module.finrank_fin_fun]

/-- The `i`-th coordinate `1`-form `dx_i` descended to a closed smooth `1`-form on `FlatTorus d`. -/
noncomputable def torusCoordClosedOneForm (d : ℕ) (i : Fin d) :
    TauCeti.closedForms 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (FlatTorus d) 1 :=
  torusClosedOneFormsEquiv d ⟨coordOneForm d i, coordOneForm_mem_invRange d i⟩

/-- Under `torusDeRhamOneEquiv d`, the de Rham cohomology class of `torusCoordClosedOneForm d i`
maps to the `i`-th standard basis vector `Pi.single i 1` in `Fin d → ℝ`. -/
@[simp, grind =]
theorem torusDeRhamOneEquiv_mk_torusCoordClosedOneForm (d : ℕ) (i : Fin d) :
    torusDeRhamOneEquiv d
      (TauCeti.deRhamCohomology.mk 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 1
        (torusCoordClosedOneForm d i)) = Pi.single i 1 := by
  have hmk : (invRangeQuotientEquivTorusDeRhamOne d).symm
      (TauCeti.deRhamCohomology.mk 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 1
        (torusCoordClosedOneForm d i)) =
      invRangeQuotientMk (euclidExtDerivZero d)
        ⟨coordOneForm d i, coordOneForm_mem_invRange d i⟩ :=
    (invRangeQuotientEquivTorusDeRhamOne d).injective <| by
      rw [LinearEquiv.apply_symm_apply, invRangeQuotientEquivTorusDeRhamOne_mk]; rfl
  change invRangeQuotientEquivFinFun d ((invRangeQuotientEquivTorusDeRhamOne d).symm _) = _
  rw [hmk]
  apply (invRangeQuotientEquivFinFun d).symm.injective
  rw [LinearEquiv.symm_apply_apply, invRangeQuotientEquivFinFun_symm_apply]
  congr 1; apply Subtype.ext
  change coordOneForm d i = ∑ j : Fin d, (Pi.single i (1 : ℝ) : Fin d → ℝ) j • coordOneForm d j
  simp [Pi.single_apply]

/-! ### Non-vacuity witness on the `2`-torus `𝕋² = ℝ² / ℤ²` -/

/-- Concrete non-vacuity witness on `ℝ²` and `FlatTorus 2`: `H¹_dR(𝕋²)` has dimension `2`, and
`dx_0 = coordOneForm 2 0` is closed and `ℤ²`-invariant on `ℝ²` (hence exact on `ℝ²`) yet is not
the exterior derivative of any `ℤ²`-invariant smooth `0`-form on `ℝ²`, descending to a non-exact
closed smooth `1`-form on `FlatTorus 2`. -/
theorem flatTorus_two_nonvacuous :
    Module.finrank ℝ
      (TauCeti.deRhamCohomology 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (FlatTorus 2) 1) = 2 ∧
    coordOneForm 2 0 ∈
      TauCeti.closedForms 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 1 ∧
    coordOneForm 2 0 ∈ fixedSubmodule (LatticeGroup 2) (EuclidOneForm 2) ∧
    coordOneForm 2 0 ∉
      (fixedSubmodule (LatticeGroup 2) (EuclidZeroForm 2)).map (euclidExtDerivZero 2) ∧
    (torusCoordClosedOneForm 2 0).1 ∉
      TauCeti.exactForms 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (FlatTorus 2) 1 := by
  have hclosed : coordOneForm 2 0 ∈
      TauCeti.closedForms 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [← range_euclidExtDerivZero_eq_closedForms]; exact ⟨coordZeroForm 2 0, rfl⟩
  have hinv := coordOneForm_mem_fixedSubmodule 2 0
  have hnot_map : coordOneForm 2 0 ∉
      (fixedSubmodule (LatticeGroup 2) (EuclidZeroForm 2)).map (euclidExtDerivZero 2) := by
    rintro ⟨f, hf_inv, hf_eq⟩
    obtain ⟨a, _, huniq⟩ := closed_inv_oneForm_decomp hclosed hinv
    have hz := (fixedSubmodule (LatticeGroup 2) (EuclidZeroForm 2)).zero_mem
    have ha1 : Pi.single (0 : Fin 2) (1 : ℝ) = a := huniq (Pi.single 0 1) ⟨0, hz, by
      rw [Fin.sum_univ_two, Pi.single_eq_same, Pi.single_eq_of_ne Fin.zero_ne_one.symm,
        one_smul, zero_smul, add_zero, add_zero, coordOneForm_def]⟩
    have ha0 : (0 : Fin 2 → ℝ) = a := huniq 0 ⟨f, hf_inv, by simp [hf_eq.symm]⟩
    have h10 : (1 : ℝ) = 0 := by simpa using congrFun (ha1.trans ha0.symm) 0
    exact one_ne_zero h10
  have hnot_exact : (torusCoordClosedOneForm 2 0).1 ∉
      TauCeti.exactForms 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (FlatTorus 2) 1 := by
    rw [torusCoordClosedOneForm, coe_torusClosedOneFormsEquiv_apply, descend_mem_exactForms_iff]
    exact hnot_map
  exact ⟨finrank_torusDeRhamOne 2, hclosed, hinv, hnot_map, hnot_exact⟩

end Papers.arxiv_2312_07543
