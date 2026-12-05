module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Lledó, Ignacio Sevillano,
   "Geometric and spectral analysis on weighted digraphs", arXiv:2305.16773 (v1),
   https://arxiv.org/abs/2305.16773, DOI: https://doi.org/10.1016/j.laa.2024.01.016. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_16773.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Eigenspace.Basic

import Mathlib.Analysis.Real.Sqrt

/-!
# First- and Second-Order Operators on Weighted Digraphs

First-order evaluation maps, discrete gradient, their Hilbert-space adjoints, and the associated
second-order degree, adjacency, and Laplacian operators on weighted multidigraphs, together with
their matrix representations in the canonical orthonormal basis.

## Main declarations

- First-order operators: `WeightedDigraph.dIn`, `WeightedDigraph.dOut`, `WeightedDigraph.dGrad`,
  with adjoint formulas `dIn_adjoint_apply`, `dOut_adjoint_apply`, `dGrad_adjoint_apply`, and
  `orientedFlowAt`.
- Unitary arc-reversal equivalences: `WeightedDigraph.reverseVertexEquiv`,
  `WeightedDigraph.reverseArcEquiv`, and full `+`/`-` duality intertwining laws.
- Degree operators: `WeightedDigraph.degInOp`, `WeightedDigraph.degOutOp`,
  `WeightedDigraph.degOp`.
- Adjacency operators: `WeightedDigraph.adjInOp`, `WeightedDigraph.adjOutOp`,
  `WeightedDigraph.adjOp`.
- Laplacian operators: `WeightedDigraph.lapIn`, `WeightedDigraph.lapOut`,
  `WeightedDigraph.lapTotal`, explicit formulas (`prop_lapIn_exp`, `prop_lapOut_exp`,
  `prop_lapTotal_exp`), zero-eigenvalue theorems (`zero_eigenvalue_lapIn`,
  `zero_eigenvalue_lapOut`, `zero_eigenvalue_lapTotal`), and unoriented symmetry
  (`lapIn_eq_lapOut_of_symmetric_involution`).
- Canonical orthonormal-basis matrices: `incidenceInMatrix`, `incidenceOutMatrix`,
  `incidenceMatrix`, `adjInMatrix`, `adjOutMatrix`, `adjMatrix`, `lapInMatrix`, `lapOutMatrix`,
  `lapTotalMatrix`.

## Source correspondence

- `main.tex` (Section 2.2):
  - `\label{def:eva_der}`: `dIn`, `dOut`, `dGrad`.
  - `\label{eq:adjoint-d}`, `\label{eq:div}`: `dIn_adjoint_apply`, `dOut_adjoint_apply`,
    `dGrad_adjoint_apply`, `orientedFlowAt`.
  - `\label{ex:deg_op_comb}`: `degInOp`, `degOutOp`, `degOp`, `degOp_ofCombinatorial_apply`.
  - `\label{def:adj_op}`: `adjInOp`, `adjOutOp`, `adjOp`.
  - `\label{def:lap_op}`: `lapIn`, `lapOut`, `lapTotal`.
  - `\label{prop:lap_d_exp}`: `lapIn_eq_degInOp_sub_adjInOp`, `lapOut_eq_degOutOp_sub_adjOutOp`,
    `prop_lapIn_exp`, `prop_lapOut_exp`, `zero_eigenvalue_lapIn`, `zero_eigenvalue_lapOut`.
  - `\label{cor:lap_exp}`: `prop_lapTotal_exp`, `prop_lapTotal_exp_rel`,
    `lapIn_eq_lapOut_of_symmetric_involution`.
  - `\label{rem:ONB}`: `incidenceInMatrix_apply`, `incidenceOutMatrix_apply`,
    `incidenceMatrix_apply`, `adjInMatrix_apply_ite`, `adjOutMatrix_apply_ite`,
    `adjMatrix_apply`, `lapInMatrix_apply`, `lapOutMatrix_apply`, `lapTotalMatrix_apply`.
-/

public section

namespace Papers.arxiv_2305_16773

open Finset

section WeightedL2Helpers

/-- Inner product of a canonical basis vector `δ_x` with any function `φ ∈ ℓ₂(X, m)`. -/
theorem WeightedL2.inner_delta_left {X : Type*} [Fintype X] [DecidableEq X] {m : X → ℝ}
    {hm : ∀ x : X, 0 < m x} (x : X) (φ : WeightedL2 m hm) :
    inner ℂ (WeightedL2.delta (m := m) (hm := hm) x) φ = (Real.sqrt (m x) : ℂ) * φ x := by
  rw [WeightedL2.inner_eq_sum]
  have hterm : ∀ y : X,
      starRingEnd ℂ (WeightedL2.delta (m := m) (hm := hm) x y) * φ y * (m y : ℂ) =
        if y = x then (Real.sqrt (m x) : ℂ) * φ x else 0 := fun y ↦ by
    rw [WeightedL2.delta_apply]
    split_ifs with hy
    · subst hy
      have hs : (Real.sqrt (m y) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hm y)).ne'
      have hsq : (Real.sqrt (m y) : ℂ) * (Real.sqrt (m y) : ℂ) = (m y : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt (hm y).le
      rw [map_inv₀, Complex.conj_ofReal, ← hsq]
      field_simp [hs]
    · simp
  rw [Finset.sum_congr rfl fun y _ ↦ hterm y]
  simp

/-- Matrix entry of a linear map between weighted `ℓ₂` spaces in the canonical orthonormal bases
equals `⟪δ_y, T δ_x⟫_ℂ`. -/
theorem WeightedL2.toMatrix_onb_eq_inner {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {mX : X → ℝ} {hmX : ∀ x : X, 0 < mX x}
    {mY : Y → ℝ} {hmY : ∀ y : Y, 0 < mY y}
    (T : WeightedL2 mX hmX →ₗ[ℂ] WeightedL2 mY hmY) (y : Y) (x : X) :
    LinearMap.toMatrix (WeightedL2.onb (m := mX) (hm := hmX)).toBasis
      (WeightedL2.onb (m := mY) (hm := hmY)).toBasis T y x =
      inner ℂ (WeightedL2.delta (m := mY) (hm := hmY) y)
        (T (WeightedL2.delta (m := mX) (hm := hmX) x)) := by
  rw [LinearMap.toMatrix_apply]
  have hbx : (WeightedL2.onb (m := mX) (hm := hmX)).toBasis x =
      WeightedL2.delta (m := mX) (hm := hmX) x := by
    ext z
    simp
  have hby : (WeightedL2.onb (m := mY) (hm := hmY)) y =
      WeightedL2.delta (m := mY) (hm := hmY) y := by
    ext z
    simp
  rw [hbx, OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply, hby]

/-- Matrix entry of a linear map between weighted `ℓ₂` spaces in the canonical orthonormal bases
equals `√(mY y) * (T δ_x) y`. -/
theorem WeightedL2.toMatrix_onb_apply {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] {mX : X → ℝ} {hmX : ∀ x : X, 0 < mX x}
    {mY : Y → ℝ} {hmY : ∀ y : Y, 0 < mY y}
    (T : WeightedL2 mX hmX →ₗ[ℂ] WeightedL2 mY hmY) (y : Y) (x : X) :
    LinearMap.toMatrix (WeightedL2.onb (m := mX) (hm := hmX)).toBasis
      (WeightedL2.onb (m := mY) (hm := hmY)).toBasis T y x =
      (Real.sqrt (mY y) : ℂ) * (T (WeightedL2.delta (m := mX) (hm := hmX) x)) y := by
  classical
  rw [WeightedL2.toMatrix_onb_eq_inner, WeightedL2.inner_delta_left]

end WeightedL2Helpers

namespace WeightedDigraph

section FirstOrder

variable {V A : Type*}

/-- In-evaluation map `d⁺ : ℓ₂(V, m) → ℓ₂(A, m)`, `(d⁺ φ) a = φ (∂₊ a)`. -/
def dIn (G : WeightedDigraph V A) : G.vertexSpace →ₗ[ℂ] G.arcSpace where
  toFun φ := ⟨fun a ↦ φ (G.graph.tgt a)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Out-evaluation map `d⁻ : ℓ₂(V, m) → ℓ₂(A, m)`, `(d⁻ φ) a = -φ (∂₋ a)`. -/
def dOut (G : WeightedDigraph V A) : G.vertexSpace →ₗ[ℂ] G.arcSpace where
  toFun φ := ⟨fun a ↦ -φ (G.graph.src a)⟩
  map_add' φ ψ := by ext a; simp; ring
  map_smul' c φ := by ext a; simp

/-- Discrete gradient (derivative) `d := d⁺ + d⁻ : ℓ₂(V, m) → ℓ₂(A, m)`,
`(d φ) a = φ (∂₊ a) - φ (∂₋ a)`. -/
def dGrad (G : WeightedDigraph V A) : G.vertexSpace →ₗ[ℂ] G.arcSpace :=
  G.dIn + G.dOut

theorem dGrad_eq_dIn_add_dOut (G : WeightedDigraph V A) : G.dGrad = G.dIn + G.dOut := by
  rw [dGrad]

@[simp] theorem dIn_apply (G : WeightedDigraph V A) (φ : G.vertexSpace) (a : A) :
    G.dIn φ a = φ (G.graph.tgt a) := by
  rw [dIn]; rfl

@[simp] theorem dOut_apply (G : WeightedDigraph V A) (φ : G.vertexSpace) (a : A) :
    G.dOut φ a = -φ (G.graph.src a) := by
  rw [dOut]; rfl

@[simp] theorem dGrad_apply (G : WeightedDigraph V A) (φ : G.vertexSpace) (a : A) :
    G.dGrad φ a = φ (G.graph.tgt a) - φ (G.graph.src a) := by
  rw [dGrad_eq_dIn_add_dOut, LinearMap.add_apply, WeightedL2.add_apply, dIn_apply, dOut_apply,
    sub_eq_add_neg]

@[simp] theorem dGrad_const (G : WeightedDigraph V A) (c : ℂ) :
    G.dGrad (WeightedL2.const c) = 0 := by
  ext a
  simp

theorem dGrad_eq_zero_iff (G : WeightedDigraph V A) (φ : G.vertexSpace) :
    G.dGrad φ = 0 ↔ ∀ a : A, φ (G.graph.tgt a) = φ (G.graph.src a) := by
  constructor
  · intro h a
    have ha : G.dGrad φ a = 0 := by rw [h]; rfl
    rw [dGrad_apply, sub_eq_zero] at ha
    exact ha
  · intro h
    ext a
    rw [dGrad_apply, h a, sub_self, WeightedL2.zero_apply]

theorem mem_ker_dGrad_iff (G : WeightedDigraph V A) (φ : G.vertexSpace) :
    φ ∈ LinearMap.ker G.dGrad ↔ ∀ a : A, φ (G.graph.tgt a) = φ (G.graph.src a) := by
  rw [LinearMap.mem_ker, dGrad_eq_zero_iff]

theorem const_mem_ker_dGrad (G : WeightedDigraph V A) (c : ℂ) :
    WeightedL2.const c ∈ LinearMap.ker G.dGrad := by
  rw [LinearMap.mem_ker, dGrad_const]

end FirstOrder

section ReverseEquiv

variable {V A : Type*}

/-- Canonical unitary identification `ℓ₂(V, m) ≃ₗᵢ[ℂ] ℓ₂(V, m)` between `G` and `G.reverse`. -/
noncomputable def reverseVertexEquiv [Fintype V] (G : WeightedDigraph V A) :
    G.vertexSpace ≃ₗᵢ[ℂ] G.reverse.vertexSpace where
  toFun φ := ⟨φ.toFun⟩
  invFun φ := ⟨φ.toFun⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' φ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WeightedL2.norm_sq_eq_sum,
      WeightedL2.norm_sq_eq_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    change ‖φ x‖ ^ 2 * G.reverse.mV x = ‖φ x‖ ^ 2 * G.mV x
    rw [reverse_mV]

/-- Canonical unitary identification `ℓ₂(A, m) ≃ₗᵢ[ℂ] ℓ₂(A, m)` between `G` and `G.reverse`. -/
noncomputable def reverseArcEquiv [Fintype A] (G : WeightedDigraph V A) :
    G.arcSpace ≃ₗᵢ[ℂ] G.reverse.arcSpace where
  toFun η := ⟨η.toFun⟩
  invFun η := ⟨η.toFun⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' η := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WeightedL2.norm_sq_eq_sum,
      WeightedL2.norm_sq_eq_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    change ‖η a‖ ^ 2 * G.reverse.mA a = ‖η a‖ ^ 2 * G.mA a
    rw [reverse_mA]

@[simp] theorem reverseVertexEquiv_apply [Fintype V] (G : WeightedDigraph V A)
    (φ : G.vertexSpace) (v : V) :
    G.reverseVertexEquiv φ v = φ v := by
  rw [reverseVertexEquiv]; rfl

@[simp] theorem reverseVertexEquiv_symm_apply [Fintype V] (G : WeightedDigraph V A)
    (φ : G.reverse.vertexSpace) (v : V) :
    G.reverseVertexEquiv.symm φ v = φ v := by
  rw [reverseVertexEquiv]; rfl

@[simp] theorem reverseArcEquiv_apply [Fintype A] (G : WeightedDigraph V A)
    (η : G.arcSpace) (a : A) :
    G.reverseArcEquiv η a = η a := by
  rw [reverseArcEquiv]; rfl

@[simp] theorem reverseArcEquiv_symm_apply [Fintype A] (G : WeightedDigraph V A)
    (η : G.reverse.arcSpace) (a : A) :
    G.reverseArcEquiv.symm η a = η a := by
  rw [reverseArcEquiv]; rfl

theorem dIn_reverse_apply [Fintype V] (G : WeightedDigraph V A) (φ : G.vertexSpace) (a : A) :
    G.reverse.dIn (G.reverseVertexEquiv φ) a = -G.dOut φ a := by
  simp

theorem dOut_reverse_apply [Fintype V] (G : WeightedDigraph V A) (φ : G.vertexSpace) (a : A) :
    G.reverse.dOut (G.reverseVertexEquiv φ) a = -G.dIn φ a := by
  simp

theorem dGrad_reverse_apply [Fintype V] (G : WeightedDigraph V A) (φ : G.vertexSpace) (a : A) :
    G.reverse.dGrad (G.reverseVertexEquiv φ) a = -G.dGrad φ a := by
  simp

section BothFinite

variable [Fintype V] [Fintype A]

theorem dIn_reverse_comp (G : WeightedDigraph V A) :
    G.reverse.dIn ∘ₗ G.reverseVertexEquiv.toLinearMap =
      -(G.reverseArcEquiv.toLinearMap ∘ₗ G.dOut) := by
  ext φ a
  simp

theorem dOut_reverse_comp (G : WeightedDigraph V A) :
    G.reverse.dOut ∘ₗ G.reverseVertexEquiv.toLinearMap =
      -(G.reverseArcEquiv.toLinearMap ∘ₗ G.dIn) := by
  ext φ a
  simp

theorem dGrad_reverse_comp (G : WeightedDigraph V A) :
    G.reverse.dGrad ∘ₗ G.reverseVertexEquiv.toLinearMap =
      -(G.reverseArcEquiv.toLinearMap ∘ₗ G.dGrad) := by
  ext φ a
  simp

theorem adjoint_dIn_reverse_comp (G : WeightedDigraph V A) :
    LinearMap.adjoint G.reverse.dIn ∘ₗ G.reverseArcEquiv.toLinearMap =
      -(G.reverseVertexEquiv.toLinearMap ∘ₗ LinearMap.adjoint G.dOut) := by
  refine LinearMap.ext fun η ↦ ext_inner_right ℂ fun ψ ↦ ?_
  have h1 : inner ℂ ((LinearMap.adjoint G.reverse.dIn ∘ₗ G.reverseArcEquiv.toLinearMap) η) ψ =
      inner ℂ (G.reverseArcEquiv η) (G.reverse.dIn ψ) := by
    simp [LinearMap.adjoint_inner_left]
  have h2 : G.reverse.dIn ψ = -G.reverseArcEquiv (G.dOut (G.reverseVertexEquiv.symm ψ)) := by
    ext a
    simp
  rw [h1, h2, inner_neg_right, LinearIsometryEquiv.inner_map_map, ← LinearMap.adjoint_inner_left]
  have h3 : inner ℂ (LinearMap.adjoint G.dOut η) (G.reverseVertexEquiv.symm ψ) =
      inner ℂ (G.reverseVertexEquiv (LinearMap.adjoint G.dOut η)) ψ := by
    simpa using (G.reverseVertexEquiv.inner_map_map (LinearMap.adjoint G.dOut η)
      (G.reverseVertexEquiv.symm ψ)).symm
  rw [h3, ← inner_neg_left]
  rfl

theorem adjoint_dOut_reverse_comp (G : WeightedDigraph V A) :
    LinearMap.adjoint G.reverse.dOut ∘ₗ G.reverseArcEquiv.toLinearMap =
      -(G.reverseVertexEquiv.toLinearMap ∘ₗ LinearMap.adjoint G.dIn) := by
  refine LinearMap.ext fun η ↦ ext_inner_right ℂ fun ψ ↦ ?_
  have h1 : inner ℂ ((LinearMap.adjoint G.reverse.dOut ∘ₗ G.reverseArcEquiv.toLinearMap) η) ψ =
      inner ℂ (G.reverseArcEquiv η) (G.reverse.dOut ψ) := by
    simp [LinearMap.adjoint_inner_left]
  have h2 : G.reverse.dOut ψ = -G.reverseArcEquiv (G.dIn (G.reverseVertexEquiv.symm ψ)) := by
    ext a
    simp
  rw [h1, h2, inner_neg_right, LinearIsometryEquiv.inner_map_map, ← LinearMap.adjoint_inner_left]
  have h3 : inner ℂ (LinearMap.adjoint G.dIn η) (G.reverseVertexEquiv.symm ψ) =
      inner ℂ (G.reverseVertexEquiv (LinearMap.adjoint G.dIn η)) ψ := by
    simpa using (G.reverseVertexEquiv.inner_map_map (LinearMap.adjoint G.dIn η)
      (G.reverseVertexEquiv.symm ψ)).symm
  rw [h3, ← inner_neg_left]
  rfl

theorem adjoint_dGrad_reverse_comp (G : WeightedDigraph V A) :
    LinearMap.adjoint G.reverse.dGrad ∘ₗ G.reverseArcEquiv.toLinearMap =
      -(G.reverseVertexEquiv.toLinearMap ∘ₗ LinearMap.adjoint G.dGrad) := by
  rw [dGrad_eq_dIn_add_dOut, dGrad_eq_dIn_add_dOut, map_add, map_add, LinearMap.add_comp,
    LinearMap.comp_add, adjoint_dIn_reverse_comp, adjoint_dOut_reverse_comp]
  abel

end BothFinite

end ReverseEquiv

section Adjoints

variable {V A : Type*}

/-- Oriented incidence value `η⃗_a(v)` of `η ∈ ℓ₂(A, m)` at vertex `v` along arc `a`:
`+η a` when `a` enters `v`, `-η a` when `a` leaves `v`, and `0` on loops or non-incident arcs. -/
def orientedFlowAt [DecidableEq V] (G : WeightedDigraph V A) (η : G.arcSpace) (a : A) (v : V) :
    ℂ :=
  (if G.graph.tgt a = v then η a else 0) - (if G.graph.src a = v then η a else 0)

theorem orientedFlowAt_def [DecidableEq V] (G : WeightedDigraph V A) (η : G.arcSpace)
    (a : A) (v : V) :
    G.orientedFlowAt η a v =
      (if G.graph.tgt a = v then η a else 0) - (if G.graph.src a = v then η a else 0) := by
  rw [orientedFlowAt]

variable [Fintype V] [Fintype A]

/-- Explicit formula for `(d⁺)* : ℓ₂(A, m) → ℓ₂(V, m)`. -/
theorem dIn_adjoint_apply [DecidableEq V] (G : WeightedDigraph V A) (η : G.arcSpace) (v : V) :
    (LinearMap.adjoint G.dIn η) v =
      ((G.mV v : ℂ)⁻¹) * ∑ a ∈ G.graph.inEdges v, (G.mA a : ℂ) * η a := by
  have hs : (Real.sqrt (G.mV v) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (G.mV_pos v)).ne'
  have hsq : (Real.sqrt (G.mV v) : ℂ) * (Real.sqrt (G.mV v) : ℂ) = (G.mV v : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (G.mV_pos v).le
  have hinner : (Real.sqrt (G.mV v) : ℂ) * (LinearMap.adjoint G.dIn η) v =
      ((Real.sqrt (G.mV v) : ℂ)⁻¹) * ∑ a ∈ G.graph.inEdges v, (G.mA a : ℂ) * η a := by
    rw [← WeightedL2.inner_delta_left, LinearMap.adjoint_inner_right, WeightedL2.inner_eq_sum]
    have hterm : ∀ a : A,
        starRingEnd ℂ (G.dIn (WeightedL2.delta v) a) * η a * (G.mA a : ℂ) =
          if G.graph.tgt a = v then
            ((Real.sqrt (G.mV v) : ℂ)⁻¹) * ((G.mA a : ℂ) * η a)
          else 0 := fun a ↦ by
      rw [dIn_apply, WeightedL2.delta_apply]
      split_ifs with h
      · rw [map_inv₀, Complex.conj_ofReal]
        ring
      · simp
    rw [Finset.sum_congr rfl fun a _ ↦ hterm a, ← Finset.sum_filter, ← Finset.mul_sum]
    congr 1
  apply mul_left_cancel₀ hs
  rw [hinner, ← mul_assoc, ← hsq]
  field_simp [hs]

/-- Explicit formula for `(d⁻)* : ℓ₂(A, m) → ℓ₂(V, m)`. -/
theorem dOut_adjoint_apply [DecidableEq V] (G : WeightedDigraph V A) (η : G.arcSpace) (v : V) :
    (LinearMap.adjoint G.dOut η) v =
      -((G.mV v : ℂ)⁻¹) * ∑ a ∈ G.graph.outEdges v, (G.mA a : ℂ) * η a := by
  have hrev := congrArg (fun f : G.arcSpace →ₗ[ℂ] G.reverse.vertexSpace ↦ f η v)
    G.adjoint_dIn_reverse_comp
  change (LinearMap.adjoint G.reverse.dIn (G.reverseArcEquiv η)) v =
    -((LinearMap.adjoint G.dOut η) v) at hrev
  rw [dIn_adjoint_apply] at hrev
  simp only [reverse_mV, inEdges_reverse, reverse_mA, reverseArcEquiv_apply] at hrev
  have hneg := congrArg Neg.neg hrev
  simpa [neg_mul] using hneg.symm

theorem dGrad_adjoint_eq_add (G : WeightedDigraph V A) :
    LinearMap.adjoint G.dGrad = LinearMap.adjoint G.dIn + LinearMap.adjoint G.dOut := by
  rw [dGrad_eq_dIn_add_dOut, map_add]

/-- Explicit formula for the discrete divergence `d* : ℓ₂(A, m) → ℓ₂(V, m)`. -/
theorem dGrad_adjoint_apply [DecidableEq V] (G : WeightedDigraph V A) (η : G.arcSpace) (v : V) :
    (LinearMap.adjoint G.dGrad η) v =
      ((G.mV v : ℂ)⁻¹) *
        (∑ a ∈ G.graph.inEdges v, (G.mA a : ℂ) * η a -
          ∑ a ∈ G.graph.outEdges v, (G.mA a : ℂ) * η a) := by
  rw [dGrad_adjoint_eq_add, LinearMap.add_apply, WeightedL2.add_apply, dIn_adjoint_apply,
    dOut_adjoint_apply]
  ring

/-- Discrete divergence expressed via the oriented flow value `η⃗_a(v)`. -/
theorem dGrad_adjoint_apply_orientedFlow [DecidableEq V] (G : WeightedDigraph V A)
    (η : G.arcSpace) (v : V) :
    (LinearMap.adjoint G.dGrad η) v =
      ((G.mV v : ℂ)⁻¹) * ∑ a : A, G.orientedFlowAt η a v * (G.mA a : ℂ) := by
  rw [dGrad_adjoint_apply]
  congr 1
  simp only [orientedFlowAt_def, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · have hin : G.graph.inEdges v = Finset.univ.filter (fun a ↦ G.graph.tgt a = v) := by
      ext a; simp [DirectedMultigraph.mem_inEdges]
    rw [hin, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs <;> ring
  · have hout : G.graph.outEdges v = Finset.univ.filter (fun a ↦ G.graph.src a = v) := by
      ext a; simp [DirectedMultigraph.mem_outEdges]
    rw [hout, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs <;> ring

end Adjoints

section SecondOrder

variable {V A : Type*} [Fintype V] [Fintype A]

/-! ### Degree operators -/

/-- In-degree operator `D⁺ := (d⁺)* d⁺ : ℓ₂(V, m) → ℓ₂(V, m)`. -/
noncomputable def degInOp (G : WeightedDigraph V A) : G.vertexSpace →ₗ[ℂ] G.vertexSpace :=
  LinearMap.adjoint G.dIn ∘ₗ G.dIn

/-- Out-degree operator `D⁻ := (d⁻)* d⁻ : ℓ₂(V, m) → ℓ₂(V, m)`. -/
noncomputable def degOutOp (G : WeightedDigraph V A) : G.vertexSpace →ₗ[ℂ] G.vertexSpace :=
  LinearMap.adjoint G.dOut ∘ₗ G.dOut

/-- Unoriented degree operator `D := D⁺ + D⁻ : ℓ₂(V, m) → ℓ₂(V, m)`. -/
noncomputable def degOp (G : WeightedDigraph V A) : G.vertexSpace →ₗ[ℂ] G.vertexSpace :=
  G.degInOp + G.degOutOp

theorem degInOp_def (G : WeightedDigraph V A) :
    G.degInOp = LinearMap.adjoint G.dIn ∘ₗ G.dIn := by
  rw [degInOp]

theorem degOutOp_def (G : WeightedDigraph V A) :
    G.degOutOp = LinearMap.adjoint G.dOut ∘ₗ G.dOut := by
  rw [degOutOp]

theorem degOp_def (G : WeightedDigraph V A) :
    G.degOp = G.degInOp + G.degOutOp := by
  rw [degOp]

@[simp] theorem degInOp_apply [DecidableEq V] (G : WeightedDigraph V A)
    (φ : G.vertexSpace) (v : V) :
    G.degInOp φ v = (G.relIn v : ℂ) * φ v := by
  rw [degInOp_def, LinearMap.comp_apply, dIn_adjoint_apply, relIn_def, arcMeasure_def]
  have hsum : ∑ a ∈ G.graph.inEdges v, (G.mA a : ℂ) * G.dIn φ a =
      (∑ a ∈ G.graph.inEdges v, (G.mA a : ℂ)) * φ v := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [dIn_apply, (G.graph.mem_inEdges v a).mp ha]
  rw [hsum]
  push_cast
  ring

@[simp] theorem degOutOp_apply [DecidableEq V] (G : WeightedDigraph V A)
    (φ : G.vertexSpace) (v : V) :
    G.degOutOp φ v = (G.relOut v : ℂ) * φ v := by
  rw [degOutOp_def, LinearMap.comp_apply, dOut_adjoint_apply, relOut_def, arcMeasure_def]
  have hsum : ∑ a ∈ G.graph.outEdges v, (G.mA a : ℂ) * G.dOut φ a =
      -((∑ a ∈ G.graph.outEdges v, (G.mA a : ℂ)) * φ v) := by
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [dOut_apply, (G.graph.mem_outEdges v a).mp ha]
    ring
  rw [hsum]
  push_cast
  ring

@[simp] theorem degOp_apply [DecidableEq V] (G : WeightedDigraph V A)
    (φ : G.vertexSpace) (v : V) :
    G.degOp φ v = (G.relTotal v : ℂ) * φ v := by
  rw [degOp_def, LinearMap.add_apply, WeightedL2.add_apply, degInOp_apply, degOutOp_apply,
    relTotal_def]
  push_cast
  ring

theorem degOp_ofCombinatorial_apply [DecidableEq V] (G : DirectedMultigraph V A)
    (φ : (ofCombinatorial G).vertexSpace) (v : V) :
    (ofCombinatorial G).degOp φ v = ((ofCombinatorial G).deg v : ℂ) * φ v := by
  rw [degOp_apply, relTotal_ofCombinatorial]
  simp

theorem adjoint_degInOp (G : WeightedDigraph V A) :
    LinearMap.adjoint G.degInOp = G.degInOp := by
  rw [degInOp_def, LinearMap.adjoint_comp, LinearMap.adjoint_adjoint]

theorem adjoint_degOutOp (G : WeightedDigraph V A) :
    LinearMap.adjoint G.degOutOp = G.degOutOp := by
  rw [degOutOp_def, LinearMap.adjoint_comp, LinearMap.adjoint_adjoint]

theorem adjoint_degOp (G : WeightedDigraph V A) :
    LinearMap.adjoint G.degOp = G.degOp := by
  rw [degOp_def, map_add, adjoint_degInOp, adjoint_degOutOp]

theorem isSymmetric_degInOp (G : WeightedDigraph V A) : G.degInOp.IsSymmetric :=
  fun x y ↦ by rw [← LinearMap.adjoint_inner_right, G.adjoint_degInOp]

theorem isSymmetric_degOutOp (G : WeightedDigraph V A) : G.degOutOp.IsSymmetric :=
  fun x y ↦ by rw [← LinearMap.adjoint_inner_right, G.adjoint_degOutOp]

theorem isSymmetric_degOp (G : WeightedDigraph V A) : G.degOp.IsSymmetric :=
  fun x y ↦ by rw [← LinearMap.adjoint_inner_right, G.adjoint_degOp]

theorem degInOp_reverse_comp (G : WeightedDigraph V A) :
    G.reverse.degInOp ∘ₗ G.reverseVertexEquiv.toLinearMap =
      G.reverseVertexEquiv.toLinearMap ∘ₗ G.degOutOp := by
  rw [degInOp_def, degOutOp_def, LinearMap.comp_assoc, dIn_reverse_comp, LinearMap.comp_neg,
    ← LinearMap.comp_assoc, adjoint_dIn_reverse_comp, LinearMap.neg_comp, neg_neg,
    LinearMap.comp_assoc]

theorem degOutOp_reverse_comp (G : WeightedDigraph V A) :
    G.reverse.degOutOp ∘ₗ G.reverseVertexEquiv.toLinearMap =
      G.reverseVertexEquiv.toLinearMap ∘ₗ G.degInOp := by
  rw [degOutOp_def, degInOp_def, LinearMap.comp_assoc, dOut_reverse_comp, LinearMap.comp_neg,
    ← LinearMap.comp_assoc, adjoint_dOut_reverse_comp, LinearMap.neg_comp, neg_neg,
    LinearMap.comp_assoc]

theorem degOp_reverse_comp (G : WeightedDigraph V A) :
    G.reverse.degOp ∘ₗ G.reverseVertexEquiv.toLinearMap =
      G.reverseVertexEquiv.toLinearMap ∘ₗ G.degOp := by
  rw [degOp_def, degOp_def, LinearMap.add_comp, LinearMap.comp_add, degInOp_reverse_comp,
    degOutOp_reverse_comp, add_comm]

/-! ### Adjacency operators -/

/-- In-adjacency operator `A⁺ := -(d⁺)* d⁻ : ℓ₂(V, m) → ℓ₂(V, m)`. -/
noncomputable def adjInOp (G : WeightedDigraph V A) : G.vertexSpace →ₗ[ℂ] G.vertexSpace :=
  -(LinearMap.adjoint G.dIn ∘ₗ G.dOut)

/-- Out-adjacency operator `A⁻ := -(d⁻)* d⁺ : ℓ₂(V, m) → ℓ₂(V, m)`. -/
noncomputable def adjOutOp (G : WeightedDigraph V A) : G.vertexSpace →ₗ[ℂ] G.vertexSpace :=
  -(LinearMap.adjoint G.dOut ∘ₗ G.dIn)

/-- Unoriented adjacency operator `A := A⁺ + A⁻ : ℓ₂(V, m) → ℓ₂(V, m)`. -/
noncomputable def adjOp (G : WeightedDigraph V A) : G.vertexSpace →ₗ[ℂ] G.vertexSpace :=
  G.adjInOp + G.adjOutOp

theorem adjInOp_def (G : WeightedDigraph V A) :
    G.adjInOp = -(LinearMap.adjoint G.dIn ∘ₗ G.dOut) := by
  rw [adjInOp]

theorem adjOutOp_def (G : WeightedDigraph V A) :
    G.adjOutOp = -(LinearMap.adjoint G.dOut ∘ₗ G.dIn) := by
  rw [adjOutOp]

theorem adjOp_def (G : WeightedDigraph V A) :
    G.adjOp = G.adjInOp + G.adjOutOp := by
  rw [adjOp]

theorem adjInOp_apply [DecidableEq V] (G : WeightedDigraph V A)
    (φ : G.vertexSpace) (v : V) :
    G.adjInOp φ v =
      ((G.mV v : ℂ)⁻¹) * ∑ a ∈ G.graph.inEdges v, φ (G.graph.src a) * (G.mA a : ℂ) := by
  rw [adjInOp_def, LinearMap.neg_apply, WeightedL2.neg_apply, LinearMap.comp_apply,
    dIn_adjoint_apply]
  have hsum : ∑ a ∈ G.graph.inEdges v, (G.mA a : ℂ) * G.dOut φ a =
      -∑ a ∈ G.graph.inEdges v, φ (G.graph.src a) * (G.mA a : ℂ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [dOut_apply]
    ring
  rw [hsum]
  ring

theorem adjOutOp_apply [DecidableEq V] (G : WeightedDigraph V A)
    (φ : G.vertexSpace) (v : V) :
    G.adjOutOp φ v =
      ((G.mV v : ℂ)⁻¹) * ∑ a ∈ G.graph.outEdges v, φ (G.graph.tgt a) * (G.mA a : ℂ) := by
  rw [adjOutOp_def, LinearMap.neg_apply, WeightedL2.neg_apply, LinearMap.comp_apply,
    dOut_adjoint_apply]
  have hsum : ∑ a ∈ G.graph.outEdges v, (G.mA a : ℂ) * G.dIn φ a =
      ∑ a ∈ G.graph.outEdges v, φ (G.graph.tgt a) * (G.mA a : ℂ) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [dIn_apply]
    ring
  rw [hsum]
  ring

theorem adjOp_apply [DecidableEq V] (G : WeightedDigraph V A)
    (φ : G.vertexSpace) (v : V) :
    G.adjOp φ v =
      ((G.mV v : ℂ)⁻¹) *
        (∑ a ∈ G.graph.inEdges v, φ (G.graph.src a) * (G.mA a : ℂ) +
          ∑ a ∈ G.graph.outEdges v, φ (G.graph.tgt a) * (G.mA a : ℂ)) := by
  rw [adjOp_def, LinearMap.add_apply, WeightedL2.add_apply, adjInOp_apply, adjOutOp_apply]
  ring

theorem adjoint_adjInOp (G : WeightedDigraph V A) :
    LinearMap.adjoint G.adjInOp = G.adjOutOp := by
  rw [adjInOp_def, adjOutOp_def, map_neg, LinearMap.adjoint_comp, LinearMap.adjoint_adjoint]

theorem adjoint_adjOutOp (G : WeightedDigraph V A) :
    LinearMap.adjoint G.adjOutOp = G.adjInOp := by
  rw [adjOutOp_def, adjInOp_def, map_neg, LinearMap.adjoint_comp, LinearMap.adjoint_adjoint]

theorem adjoint_adjOp (G : WeightedDigraph V A) :
    LinearMap.adjoint G.adjOp = G.adjOp := by
  rw [adjOp_def, map_add, adjoint_adjInOp, adjoint_adjOutOp, add_comm]

theorem isSymmetric_adjOp (G : WeightedDigraph V A) : G.adjOp.IsSymmetric :=
  fun x y ↦ by rw [← LinearMap.adjoint_inner_right, G.adjoint_adjOp]

theorem adjInOp_reverse_comp (G : WeightedDigraph V A) :
    G.reverse.adjInOp ∘ₗ G.reverseVertexEquiv.toLinearMap =
      G.reverseVertexEquiv.toLinearMap ∘ₗ G.adjOutOp := by
  rw [adjInOp_def, adjOutOp_def, LinearMap.neg_comp, LinearMap.comp_neg, LinearMap.comp_assoc,
    dOut_reverse_comp, LinearMap.comp_neg, ← LinearMap.comp_assoc, adjoint_dIn_reverse_comp,
    LinearMap.neg_comp, neg_neg, LinearMap.comp_assoc]

theorem adjOutOp_reverse_comp (G : WeightedDigraph V A) :
    G.reverse.adjOutOp ∘ₗ G.reverseVertexEquiv.toLinearMap =
      G.reverseVertexEquiv.toLinearMap ∘ₗ G.adjInOp := by
  rw [adjOutOp_def, adjInOp_def, LinearMap.neg_comp, LinearMap.comp_neg, LinearMap.comp_assoc,
    dIn_reverse_comp, LinearMap.comp_neg, ← LinearMap.comp_assoc, adjoint_dOut_reverse_comp,
    LinearMap.neg_comp, neg_neg, LinearMap.comp_assoc]

theorem adjOp_reverse_comp (G : WeightedDigraph V A) :
    G.reverse.adjOp ∘ₗ G.reverseVertexEquiv.toLinearMap =
      G.reverseVertexEquiv.toLinearMap ∘ₗ G.adjOp := by
  rw [adjOp_def, adjOp_def, LinearMap.add_comp, LinearMap.comp_add, adjInOp_reverse_comp,
    adjOutOp_reverse_comp, add_comm]

/-! ### Laplacian operators -/

/-- In-Laplacian `L⁺ := (d⁺)* d : ℓ₂(V, m) → ℓ₂(V, m)`. -/
noncomputable def lapIn (G : WeightedDigraph V A) : G.vertexSpace →ₗ[ℂ] G.vertexSpace :=
  LinearMap.adjoint G.dIn ∘ₗ G.dGrad

/-- Out-Laplacian `L⁻ := (d⁻)* d : ℓ₂(V, m) → ℓ₂(V, m)`. -/
noncomputable def lapOut (G : WeightedDigraph V A) : G.vertexSpace →ₗ[ℂ] G.vertexSpace :=
  LinearMap.adjoint G.dOut ∘ₗ G.dGrad

/-- Unoriented weighted Laplacian `L := L⁺ + L⁻ : ℓ₂(V, m) → ℓ₂(V, m)`. -/
noncomputable def lapTotal (G : WeightedDigraph V A) : G.vertexSpace →ₗ[ℂ] G.vertexSpace :=
  G.lapIn + G.lapOut

theorem lapIn_def (G : WeightedDigraph V A) :
    G.lapIn = LinearMap.adjoint G.dIn ∘ₗ G.dGrad := by
  rw [lapIn]

theorem lapOut_def (G : WeightedDigraph V A) :
    G.lapOut = LinearMap.adjoint G.dOut ∘ₗ G.dGrad := by
  rw [lapOut]

theorem lapTotal_def (G : WeightedDigraph V A) :
    G.lapTotal = G.lapIn + G.lapOut := by
  rw [lapTotal]

theorem lapTotal_eq_adjoint_comp_dGrad (G : WeightedDigraph V A) :
    G.lapTotal = LinearMap.adjoint G.dGrad ∘ₗ G.dGrad := by
  rw [lapTotal_def, lapIn_def, lapOut_def, dGrad_adjoint_eq_add, LinearMap.add_comp]

theorem adjoint_lapTotal (G : WeightedDigraph V A) :
    LinearMap.adjoint G.lapTotal = G.lapTotal := by
  rw [lapTotal_eq_adjoint_comp_dGrad, LinearMap.adjoint_comp, LinearMap.adjoint_adjoint]

theorem isSymmetric_lapTotal (G : WeightedDigraph V A) : G.lapTotal.IsSymmetric :=
  fun x y ↦ by rw [← LinearMap.adjoint_inner_right, G.adjoint_lapTotal]

theorem inner_lapTotal_self (G : WeightedDigraph V A) (φ : G.vertexSpace) :
    inner ℂ φ (G.lapTotal φ) = ((‖G.dGrad φ‖ ^ 2 : ℝ) : ℂ) := by
  rw [lapTotal_eq_adjoint_comp_dGrad, LinearMap.comp_apply, LinearMap.adjoint_inner_right,
    inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

theorem ker_lapTotal_eq_ker_dGrad (G : WeightedDigraph V A) :
    LinearMap.ker G.lapTotal = LinearMap.ker G.dGrad := by
  ext φ
  simp only [LinearMap.mem_ker]
  constructor
  · intro h
    have h0 := G.inner_lapTotal_self φ
    rw [h, inner_zero_right] at h0
    have hnorm : ‖G.dGrad φ‖ ^ 2 = 0 := by exact_mod_cast h0.symm
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  · intro h
    rw [lapTotal_eq_adjoint_comp_dGrad, LinearMap.comp_apply, h, map_zero]

theorem lapIn_reverse_comp (G : WeightedDigraph V A) :
    G.reverse.lapIn ∘ₗ G.reverseVertexEquiv.toLinearMap =
      G.reverseVertexEquiv.toLinearMap ∘ₗ G.lapOut := by
  rw [lapIn_def, lapOut_def, LinearMap.comp_assoc, dGrad_reverse_comp, LinearMap.comp_neg,
    ← LinearMap.comp_assoc, adjoint_dIn_reverse_comp, LinearMap.neg_comp, neg_neg,
    LinearMap.comp_assoc]

theorem lapOut_reverse_comp (G : WeightedDigraph V A) :
    G.reverse.lapOut ∘ₗ G.reverseVertexEquiv.toLinearMap =
      G.reverseVertexEquiv.toLinearMap ∘ₗ G.lapIn := by
  rw [lapOut_def, lapIn_def, LinearMap.comp_assoc, dGrad_reverse_comp, LinearMap.comp_neg,
    ← LinearMap.comp_assoc, adjoint_dOut_reverse_comp, LinearMap.neg_comp, neg_neg,
    LinearMap.comp_assoc]

theorem lapTotal_reverse_comp (G : WeightedDigraph V A) :
    G.reverse.lapTotal ∘ₗ G.reverseVertexEquiv.toLinearMap =
      G.reverseVertexEquiv.toLinearMap ∘ₗ G.lapTotal := by
  rw [lapTotal_def, lapTotal_def, LinearMap.add_comp, LinearMap.comp_add, lapIn_reverse_comp,
    lapOut_reverse_comp, add_comm]

theorem lapIn_reverse_conj (G : WeightedDigraph V A) :
    G.reverseVertexEquiv.symm.toLinearMap ∘ₗ G.reverse.lapIn ∘ₗ
        G.reverseVertexEquiv.toLinearMap = G.lapOut := by
  rw [lapIn_reverse_comp, ← LinearMap.comp_assoc]
  ext φ v
  simp

theorem lapOut_reverse_conj (G : WeightedDigraph V A) :
    G.reverseVertexEquiv.symm.toLinearMap ∘ₗ G.reverse.lapOut ∘ₗ
        G.reverseVertexEquiv.toLinearMap = G.lapIn := by
  rw [lapOut_reverse_comp, ← LinearMap.comp_assoc]
  ext φ v
  simp

/-! ### Proposition 2.8 and Corollary 2.9 -/

theorem lapIn_eq_degInOp_sub_adjInOp (G : WeightedDigraph V A) :
    G.lapIn = G.degInOp - G.adjInOp := by
  rw [lapIn_def, dGrad_eq_dIn_add_dOut, LinearMap.comp_add, degInOp_def, adjInOp_def,
    sub_neg_eq_add]

theorem lapOut_eq_degOutOp_sub_adjOutOp (G : WeightedDigraph V A) :
    G.lapOut = G.degOutOp - G.adjOutOp := by
  rw [lapOut_def, dGrad_eq_dIn_add_dOut, LinearMap.comp_add, degOutOp_def, adjOutOp_def,
    sub_neg_eq_add, add_comm]

theorem lapTotal_eq_degOp_sub_adjOp (G : WeightedDigraph V A) :
    G.lapTotal = G.degOp - G.adjOp := by
  rw [lapTotal_def, lapIn_eq_degInOp_sub_adjInOp, lapOut_eq_degOutOp_sub_adjOutOp,
    degOp_def, adjOp_def]
  abel

/-- Explicit expression for the in-Laplacian `L⁺` (Proposition 2.8). -/
theorem prop_lapIn_exp [DecidableEq V] (G : WeightedDigraph V A)
    (φ : G.vertexSpace) (v : V) :
    G.lapIn φ v =
      ((G.mV v : ℂ)⁻¹) * ∑ a ∈ G.graph.inEdges v, (φ v - φ (G.graph.src a)) * (G.mA a : ℂ) := by
  rw [lapIn_def, LinearMap.comp_apply, dIn_adjoint_apply]
  congr 1
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [dGrad_apply, (G.graph.mem_inEdges v a).mp ha]
  ring

/-- Relative-weight expansion of the in-Laplacian `L⁺` (Proposition 2.8). -/
theorem prop_lapIn_exp_rel [DecidableEq V] (G : WeightedDigraph V A)
    (φ : G.vertexSpace) (v : V) :
    G.lapIn φ v =
      (G.relIn v : ℂ) * φ v -
        ((G.mV v : ℂ)⁻¹) * ∑ a ∈ G.graph.inEdges v, φ (G.graph.src a) * (G.mA a : ℂ) := by
  rw [lapIn_eq_degInOp_sub_adjInOp, LinearMap.sub_apply, WeightedL2.sub_apply, degInOp_apply,
    adjInOp_apply]

/-- Explicit expression for the out-Laplacian `L⁻` (Proposition 2.8). -/
theorem prop_lapOut_exp [DecidableEq V] (G : WeightedDigraph V A)
    (φ : G.vertexSpace) (v : V) :
    G.lapOut φ v =
      ((G.mV v : ℂ)⁻¹) * ∑ a ∈ G.graph.outEdges v, (φ v - φ (G.graph.tgt a)) * (G.mA a : ℂ) := by
  rw [lapOut_def, LinearMap.comp_apply, dOut_adjoint_apply]
  have hsum : ∑ a ∈ G.graph.outEdges v, (G.mA a : ℂ) * G.dGrad φ a =
      -∑ a ∈ G.graph.outEdges v, (φ v - φ (G.graph.tgt a)) * (G.mA a : ℂ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [dGrad_apply, (G.graph.mem_outEdges v a).mp ha]
    ring
  rw [hsum]
  ring

/-- Relative-weight expansion of the out-Laplacian `L⁻` (Proposition 2.8). -/
theorem prop_lapOut_exp_rel [DecidableEq V] (G : WeightedDigraph V A)
    (φ : G.vertexSpace) (v : V) :
    G.lapOut φ v =
      (G.relOut v : ℂ) * φ v -
        ((G.mV v : ℂ)⁻¹) * ∑ a ∈ G.graph.outEdges v, φ (G.graph.tgt a) * (G.mA a : ℂ) := by
  rw [lapOut_eq_degOutOp_sub_adjOutOp, LinearMap.sub_apply, WeightedL2.sub_apply, degOutOp_apply,
    adjOutOp_apply]

/-- Explicit expression for the unoriented Laplacian `L = L⁺ + L⁻` (Corollary 2.9). -/
theorem prop_lapTotal_exp [DecidableEq V] (G : WeightedDigraph V A)
    (φ : G.vertexSpace) (v : V) :
    G.lapTotal φ v =
      ((G.mV v : ℂ)⁻¹) *
        (∑ a ∈ G.graph.inEdges v, (φ v - φ (G.graph.src a)) * (G.mA a : ℂ) +
          ∑ a ∈ G.graph.outEdges v, (φ v - φ (G.graph.tgt a)) * (G.mA a : ℂ)) := by
  rw [lapTotal_def, LinearMap.add_apply, WeightedL2.add_apply, prop_lapIn_exp, prop_lapOut_exp]
  ring

/-- Relative-weight expansion of the unoriented Laplacian `L` (Corollary 2.9). -/
theorem prop_lapTotal_exp_rel [DecidableEq V] (G : WeightedDigraph V A)
    (φ : G.vertexSpace) (v : V) :
    G.lapTotal φ v =
      (G.relTotal v : ℂ) * φ v -
        ((G.mV v : ℂ)⁻¹) *
          (∑ a ∈ G.graph.inEdges v, φ (G.graph.src a) * (G.mA a : ℂ) +
            ∑ a ∈ G.graph.outEdges v, φ (G.graph.tgt a) * (G.mA a : ℂ)) := by
  rw [lapTotal_eq_degOp_sub_adjOp, LinearMap.sub_apply, WeightedL2.sub_apply, degOp_apply,
    adjOp_apply]

theorem ker_dGrad_le_ker_lapIn (G : WeightedDigraph V A) :
    LinearMap.ker G.dGrad ≤ LinearMap.ker G.lapIn := by
  intro φ hφ
  rw [LinearMap.mem_ker] at hφ ⊢
  rw [lapIn_def, LinearMap.comp_apply, hφ, map_zero]

theorem ker_dGrad_le_ker_lapOut (G : WeightedDigraph V A) :
    LinearMap.ker G.dGrad ≤ LinearMap.ker G.lapOut := by
  intro φ hφ
  rw [LinearMap.mem_ker] at hφ ⊢
  rw [lapOut_def, LinearMap.comp_apply, hφ, map_zero]

@[simp] theorem lapIn_const (G : WeightedDigraph V A) (c : ℂ) :
    G.lapIn (WeightedL2.const c) = 0 :=
  (LinearMap.mem_ker.mp (G.ker_dGrad_le_ker_lapIn (G.const_mem_ker_dGrad c)))

@[simp] theorem lapOut_const (G : WeightedDigraph V A) (c : ℂ) :
    G.lapOut (WeightedL2.const c) = 0 :=
  (LinearMap.mem_ker.mp (G.ker_dGrad_le_ker_lapOut (G.const_mem_ker_dGrad c)))

@[simp] theorem lapTotal_const (G : WeightedDigraph V A) (c : ℂ) :
    G.lapTotal (WeightedL2.const c) = 0 := by
  rw [lapTotal_def, LinearMap.add_apply, lapIn_const, lapOut_const, add_zero]

/-- On a nonempty weighted digraph, `0` is an eigenvalue of `L⁺` with nonzero constant
eigenfunction `1` (Proposition 2.8). -/
theorem zero_eigenvalue_lapIn [Nonempty V] (G : WeightedDigraph V A) :
    Module.End.HasEigenvalue G.lapIn 0 := by
  rw [Module.End.hasEigenvalue_iff]
  intro hbot
  have hmem : (WeightedL2.const (m := G.mV) (hm := G.mV_pos) 1) ∈
      Module.End.eigenspace G.lapIn 0 := by
    rw [Module.End.mem_eigenspace_iff, zero_smul, lapIn_const]
  rw [hbot, Submodule.mem_bot] at hmem
  obtain ⟨v⟩ := ‹Nonempty V›
  have hv : (WeightedL2.const (m := G.mV) (hm := G.mV_pos) 1) v = 0 := by
    rw [hmem]; rfl
  simp at hv

/-- On a nonempty weighted digraph, `0` is an eigenvalue of `L⁻` with nonzero constant
eigenfunction `1` (Proposition 2.8). -/
theorem zero_eigenvalue_lapOut [Nonempty V] (G : WeightedDigraph V A) :
    Module.End.HasEigenvalue G.lapOut 0 := by
  rw [Module.End.hasEigenvalue_iff]
  intro hbot
  have hmem : (WeightedL2.const (m := G.mV) (hm := G.mV_pos) 1) ∈
      Module.End.eigenspace G.lapOut 0 := by
    rw [Module.End.mem_eigenspace_iff, zero_smul, lapOut_const]
  rw [hbot, Submodule.mem_bot] at hmem
  obtain ⟨v⟩ := ‹Nonempty V›
  have hv : (WeightedL2.const (m := G.mV) (hm := G.mV_pos) 1) v = 0 := by
    rw [hmem]; rfl
  simp at hv

/-- On a nonempty weighted digraph, `0` is an eigenvalue of `L` with nonzero constant
eigenfunction `1`. -/
theorem zero_eigenvalue_lapTotal [Nonempty V] (G : WeightedDigraph V A) :
    Module.End.HasEigenvalue G.lapTotal 0 := by
  rw [Module.End.hasEigenvalue_iff]
  intro hbot
  have hmem : (WeightedL2.const (m := G.mV) (hm := G.mV_pos) 1) ∈
      Module.End.eigenspace G.lapTotal 0 := by
    rw [Module.End.mem_eigenspace_iff, zero_smul, lapTotal_const]
  rw [hbot, Submodule.mem_bot] at hmem
  obtain ⟨v⟩ := ‹Nonempty V›
  have hv : (WeightedL2.const (m := G.mV) (hm := G.mV_pos) 1) v = 0 := by
    rw [hmem]; rfl
  simp at hv

/-- Unoriented specialization: if `G` admits an arc-reversing bijection preserving arc weights,
then `L⁺ = L⁻ = (1/2) L`. -/
theorem lapIn_eq_lapOut_of_symmetric_involution (G : WeightedDigraph V A) (rev : A ≃ A)
    (hsrc : ∀ a : A, G.graph.src (rev a) = G.graph.tgt a)
    (htgt : ∀ a : A, G.graph.tgt (rev a) = G.graph.src a)
    (hmA : ∀ a : A, G.mA (rev a) = G.mA a) :
    G.lapIn = G.lapOut ∧ G.lapIn = (2⁻¹ : ℂ) • G.lapTotal ∧
      G.lapOut = (2⁻¹ : ℂ) • G.lapTotal := by
  classical
  have heq : G.lapIn = G.lapOut := by
    ext φ v
    rw [prop_lapIn_exp, prop_lapOut_exp]
    congr 1
    refine Finset.sum_equiv rev ?_ ?_
    · intro a
      simp [DirectedMultigraph.mem_inEdges, DirectedMultigraph.mem_outEdges, hsrc]
    · intro a _
      rw [htgt, hmA]
  have hhalf : G.lapIn = (2⁻¹ : ℂ) • G.lapTotal := by
    rw [lapTotal_def, ← heq, ← two_smul ℂ G.lapIn, smul_smul]
    norm_num
  exact ⟨heq, hhalf, heq ▸ hhalf⟩

end SecondOrder

section ONBMatrices

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V]

/-- In-incidence matrix `B⁺` in the canonical orthonormal bases `{δ_v}` and `{δ_a}`. -/
noncomputable def incidenceInMatrix (G : WeightedDigraph V A) : Matrix A V ℂ :=
  LinearMap.toMatrix (WeightedL2.onb (m := G.mV) (hm := G.mV_pos)).toBasis
    (WeightedL2.onb (m := G.mA) (hm := G.mA_pos)).toBasis G.dIn

/-- Out-incidence matrix `B⁻` in the canonical orthonormal bases `{δ_v}` and `{δ_a}`. -/
noncomputable def incidenceOutMatrix (G : WeightedDigraph V A) : Matrix A V ℂ :=
  LinearMap.toMatrix (WeightedL2.onb (m := G.mV) (hm := G.mV_pos)).toBasis
    (WeightedL2.onb (m := G.mA) (hm := G.mA_pos)).toBasis G.dOut

/-- Unoriented incidence matrix `B` in the canonical orthonormal bases `{δ_v}` and `{δ_a}`. -/
noncomputable def incidenceMatrix (G : WeightedDigraph V A) : Matrix A V ℂ :=
  LinearMap.toMatrix (WeightedL2.onb (m := G.mV) (hm := G.mV_pos)).toBasis
    (WeightedL2.onb (m := G.mA) (hm := G.mA_pos)).toBasis G.dGrad

/-- In-adjacency matrix `A⁺` in the canonical orthonormal basis `{δ_v}`. -/
noncomputable def adjInMatrix (G : WeightedDigraph V A) : Matrix V V ℂ :=
  LinearMap.toMatrix (WeightedL2.onb (m := G.mV) (hm := G.mV_pos)).toBasis
    (WeightedL2.onb (m := G.mV) (hm := G.mV_pos)).toBasis G.adjInOp

/-- Out-adjacency matrix `A⁻` in the canonical orthonormal basis `{δ_v}`. -/
noncomputable def adjOutMatrix (G : WeightedDigraph V A) : Matrix V V ℂ :=
  LinearMap.toMatrix (WeightedL2.onb (m := G.mV) (hm := G.mV_pos)).toBasis
    (WeightedL2.onb (m := G.mV) (hm := G.mV_pos)).toBasis G.adjOutOp

/-- Unoriented adjacency matrix `A` in the canonical orthonormal basis `{δ_v}`. -/
noncomputable def adjMatrix (G : WeightedDigraph V A) : Matrix V V ℂ :=
  LinearMap.toMatrix (WeightedL2.onb (m := G.mV) (hm := G.mV_pos)).toBasis
    (WeightedL2.onb (m := G.mV) (hm := G.mV_pos)).toBasis G.adjOp

/-- In-Laplacian matrix `L⁺` in the canonical orthonormal basis `{δ_v}`. -/
noncomputable def lapInMatrix (G : WeightedDigraph V A) : Matrix V V ℂ :=
  LinearMap.toMatrix (WeightedL2.onb (m := G.mV) (hm := G.mV_pos)).toBasis
    (WeightedL2.onb (m := G.mV) (hm := G.mV_pos)).toBasis G.lapIn

/-- Out-Laplacian matrix `L⁻` in the canonical orthonormal basis `{δ_v}`. -/
noncomputable def lapOutMatrix (G : WeightedDigraph V A) : Matrix V V ℂ :=
  LinearMap.toMatrix (WeightedL2.onb (m := G.mV) (hm := G.mV_pos)).toBasis
    (WeightedL2.onb (m := G.mV) (hm := G.mV_pos)).toBasis G.lapOut

/-- Unoriented Laplacian matrix `L` in the canonical orthonormal basis `{δ_v}`. -/
noncomputable def lapTotalMatrix (G : WeightedDigraph V A) : Matrix V V ℂ :=
  LinearMap.toMatrix (WeightedL2.onb (m := G.mV) (hm := G.mV_pos)).toBasis
    (WeightedL2.onb (m := G.mV) (hm := G.mV_pos)).toBasis G.lapTotal

theorem incidenceInMatrix_def (G : WeightedDigraph V A) :
    G.incidenceInMatrix =
      LinearMap.toMatrix (WeightedL2.onb (m := G.mV) (hm := G.mV_pos)).toBasis
        (WeightedL2.onb (m := G.mA) (hm := G.mA_pos)).toBasis G.dIn := by
  rw [incidenceInMatrix]

theorem incidenceOutMatrix_def (G : WeightedDigraph V A) :
    G.incidenceOutMatrix =
      LinearMap.toMatrix (WeightedL2.onb (m := G.mV) (hm := G.mV_pos)).toBasis
        (WeightedL2.onb (m := G.mA) (hm := G.mA_pos)).toBasis G.dOut := by
  rw [incidenceOutMatrix]

theorem incidenceMatrix_def (G : WeightedDigraph V A) :
    G.incidenceMatrix =
      LinearMap.toMatrix (WeightedL2.onb (m := G.mV) (hm := G.mV_pos)).toBasis
        (WeightedL2.onb (m := G.mA) (hm := G.mA_pos)).toBasis G.dGrad := by
  rw [incidenceMatrix]

theorem adjInMatrix_def (G : WeightedDigraph V A) :
    G.adjInMatrix =
      LinearMap.toMatrix (WeightedL2.onb (m := G.mV) (hm := G.mV_pos)).toBasis
        (WeightedL2.onb (m := G.mV) (hm := G.mV_pos)).toBasis G.adjInOp := by
  rw [adjInMatrix]

theorem adjOutMatrix_def (G : WeightedDigraph V A) :
    G.adjOutMatrix =
      LinearMap.toMatrix (WeightedL2.onb (m := G.mV) (hm := G.mV_pos)).toBasis
        (WeightedL2.onb (m := G.mV) (hm := G.mV_pos)).toBasis G.adjOutOp := by
  rw [adjOutMatrix]

theorem adjMatrix_def (G : WeightedDigraph V A) :
    G.adjMatrix =
      LinearMap.toMatrix (WeightedL2.onb (m := G.mV) (hm := G.mV_pos)).toBasis
        (WeightedL2.onb (m := G.mV) (hm := G.mV_pos)).toBasis G.adjOp := by
  rw [adjMatrix]

theorem lapInMatrix_def (G : WeightedDigraph V A) :
    G.lapInMatrix =
      LinearMap.toMatrix (WeightedL2.onb (m := G.mV) (hm := G.mV_pos)).toBasis
        (WeightedL2.onb (m := G.mV) (hm := G.mV_pos)).toBasis G.lapIn := by
  rw [lapInMatrix]

theorem lapOutMatrix_def (G : WeightedDigraph V A) :
    G.lapOutMatrix =
      LinearMap.toMatrix (WeightedL2.onb (m := G.mV) (hm := G.mV_pos)).toBasis
        (WeightedL2.onb (m := G.mV) (hm := G.mV_pos)).toBasis G.lapOut := by
  rw [lapOutMatrix]

theorem lapTotalMatrix_def (G : WeightedDigraph V A) :
    G.lapTotalMatrix =
      LinearMap.toMatrix (WeightedL2.onb (m := G.mV) (hm := G.mV_pos)).toBasis
        (WeightedL2.onb (m := G.mV) (hm := G.mV_pos)).toBasis G.lapTotal := by
  rw [lapTotalMatrix]

theorem incidenceMatrix_eq_add (G : WeightedDigraph V A) :
    G.incidenceMatrix = G.incidenceInMatrix + G.incidenceOutMatrix := by
  rw [incidenceMatrix_def, incidenceInMatrix_def, incidenceOutMatrix_def, dGrad_eq_dIn_add_dOut,
    map_add]

theorem adjMatrix_eq_add (G : WeightedDigraph V A) :
    G.adjMatrix = G.adjInMatrix + G.adjOutMatrix := by
  rw [adjMatrix_def, adjInMatrix_def, adjOutMatrix_def, adjOp_def, map_add]

theorem lapTotalMatrix_eq_add (G : WeightedDigraph V A) :
    G.lapTotalMatrix = G.lapInMatrix + G.lapOutMatrix := by
  rw [lapTotalMatrix_def, lapInMatrix_def, lapOutMatrix_def, lapTotal_def, map_add]

/-- Entries of the in-incidence matrix `B⁺` (Remark 2.10). -/
theorem incidenceInMatrix_apply (G : WeightedDigraph V A) (a : A) (w : V) :
    G.incidenceInMatrix a w =
      if G.graph.tgt a = w then (Real.sqrt (G.mA a / G.mV w) : ℂ) else 0 := by
  rw [incidenceInMatrix_def, WeightedL2.toMatrix_onb_apply, dIn_apply, WeightedL2.delta_apply]
  split_ifs with h
  · rw [Real.sqrt_div (G.mA_pos a).le, div_eq_mul_inv]
    push_cast
    rfl
  · simp

/-- Entries of the out-incidence matrix `B⁻` (Remark 2.10). -/
theorem incidenceOutMatrix_apply (G : WeightedDigraph V A) (a : A) (w : V) :
    G.incidenceOutMatrix a w =
      if G.graph.src a = w then -(Real.sqrt (G.mA a / G.mV w) : ℂ) else 0 := by
  rw [incidenceOutMatrix_def, WeightedL2.toMatrix_onb_apply, dOut_apply, WeightedL2.delta_apply]
  split_ifs with h
  · rw [Real.sqrt_div (G.mA_pos a).le, div_eq_mul_inv]
    push_cast
    ring
  · simp

/-- Entries of the unoriented incidence matrix `B = B⁺ + B⁻` (Remark 2.10). Self-loops at `w`
contribute `0`. -/
theorem incidenceMatrix_apply (G : WeightedDigraph V A) (a : A) (w : V) :
    G.incidenceMatrix a w =
      (if G.graph.tgt a = w then (Real.sqrt (G.mA a / G.mV w) : ℂ) else 0) -
        (if G.graph.src a = w then (Real.sqrt (G.mA a / G.mV w) : ℂ) else 0) := by
  rw [incidenceMatrix_eq_add, Matrix.add_apply, incidenceInMatrix_apply, incidenceOutMatrix_apply]
  split_ifs <;> ring

/-- Piecewise form of the entries of the unoriented incidence matrix `B` (Remark 2.10). -/
theorem incidenceMatrix_apply_cases (G : WeightedDigraph V A) (a : A) (w : V) :
    G.incidenceMatrix a w =
      if G.graph.tgt a = w ∧ G.graph.src a ≠ w then (Real.sqrt (G.mA a / G.mV w) : ℂ)
      else if G.graph.src a = w ∧ G.graph.tgt a ≠ w then -(Real.sqrt (G.mA a / G.mV w) : ℂ)
      else 0 := by
  rw [incidenceMatrix_apply]
  by_cases ht : G.graph.tgt a = w <;> by_cases hs : G.graph.src a = w <;> simp [ht, hs]

omit [Fintype V] [Fintype A] [DecidableEq V] in
private theorem sqrt_mul_inv_mV (G : WeightedDigraph V A) (v w : V) :
    (Real.sqrt (G.mV v) : ℂ) * ((G.mV v : ℂ)⁻¹) * ((Real.sqrt (G.mV w) : ℂ)⁻¹) =
      ((Real.sqrt (G.mV v * G.mV w) : ℂ)⁻¹) := by
  have hv : (Real.sqrt (G.mV v) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (G.mV_pos v)).ne'
  have hw : (Real.sqrt (G.mV w) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (G.mV_pos w)).ne'
  have hsq : (Real.sqrt (G.mV v) : ℂ) * (Real.sqrt (G.mV v) : ℂ) = (G.mV v : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (G.mV_pos v).le
  have hmul : (Real.sqrt (G.mV v * G.mV w) : ℂ) =
      (Real.sqrt (G.mV v) : ℂ) * (Real.sqrt (G.mV w) : ℂ) := by
    exact_mod_cast Real.sqrt_mul (G.mV_pos v).le (G.mV w)
  rw [hmul, ← hsq]
  field_simp [hv, hw]

/-- Unified entry formula for the in-adjacency matrix `A⁺` (Remark 2.10). -/
theorem adjInMatrix_apply (G : WeightedDigraph V A) (v w : V) :
    G.adjInMatrix v w =
      (G.arcMeasure (G.inArcs {w} {v}) : ℂ) / (Real.sqrt (G.mV v * G.mV w) : ℂ) := by
  rw [adjInMatrix_def, WeightedL2.toMatrix_onb_apply, adjInOp_apply, arcMeasure_def]
  have hsum : ∑ a ∈ G.graph.inEdges v,
        WeightedL2.delta (m := G.mV) (hm := G.mV_pos) w (G.graph.src a) * (G.mA a : ℂ) =
      ((Real.sqrt (G.mV w) : ℂ)⁻¹) * ∑ a ∈ G.inArcs {w} {v}, (G.mA a : ℂ) := by
    have hfilt : G.inArcs {w} {v} =
        (G.graph.inEdges v).filter (fun a ↦ G.graph.src a = w) := by
      ext a
      simp [DirectedMultigraph.mem_inEdges, and_comm]
    rw [hfilt, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [WeightedL2.delta_apply]
    split_ifs <;> simp
  rw [hsum]
  calc
    (Real.sqrt (G.mV v) : ℂ) *
        ((G.mV v : ℂ)⁻¹ *
          (((Real.sqrt (G.mV w) : ℂ)⁻¹) * ∑ a ∈ G.inArcs {w} {v}, (G.mA a : ℂ)))
      = ((Real.sqrt (G.mV v) : ℂ) * ((G.mV v : ℂ)⁻¹) * ((Real.sqrt (G.mV w) : ℂ)⁻¹)) *
          ∑ a ∈ G.inArcs {w} {v}, (G.mA a : ℂ) := by ring
    _ = ((Real.sqrt (G.mV v * G.mV w) : ℂ)⁻¹) * ∑ a ∈ G.inArcs {w} {v}, (G.mA a : ℂ) := by
          rw [sqrt_mul_inv_mV]
    _ = ((∑ a ∈ G.inArcs {w} {v}, G.mA a : ℝ) : ℂ) / (Real.sqrt (G.mV v * G.mV w) : ℂ) := by
          rw [div_eq_mul_inv, mul_comm, Complex.ofReal_sum]

/-- Piecewise entry formula for the in-adjacency matrix `A⁺` (Remark 2.10). -/
theorem adjInMatrix_apply_ite (G : WeightedDigraph V A) (v w : V) :
    G.adjInMatrix v w =
      if v = w then (G.arcMeasure (G.inArcs {v} {v}) : ℂ) / (G.mV v : ℂ)
      else (G.arcMeasure (G.inArcs {w} {v}) : ℂ) / (Real.sqrt (G.mV v * G.mV w) : ℂ) := by
  rw [adjInMatrix_apply]
  split_ifs with h
  · subst h
    rw [Real.sqrt_mul_self (G.mV_pos v).le]
  · rfl

/-- Unified entry formula for the out-adjacency matrix `A⁻` (Remark 2.10). -/
theorem adjOutMatrix_apply (G : WeightedDigraph V A) (v w : V) :
    G.adjOutMatrix v w =
      (G.arcMeasure (G.outArcs {w} {v}) : ℂ) / (Real.sqrt (G.mV v * G.mV w) : ℂ) := by
  rw [adjOutMatrix_def, WeightedL2.toMatrix_onb_apply, adjOutOp_apply, arcMeasure_def]
  have hsum : ∑ a ∈ G.graph.outEdges v,
        WeightedL2.delta (m := G.mV) (hm := G.mV_pos) w (G.graph.tgt a) * (G.mA a : ℂ) =
      ((Real.sqrt (G.mV w) : ℂ)⁻¹) * ∑ a ∈ G.outArcs {w} {v}, (G.mA a : ℂ) := by
    have hfilt : G.outArcs {w} {v} =
        (G.graph.outEdges v).filter (fun a ↦ G.graph.tgt a = w) := by
      ext a
      simp [DirectedMultigraph.mem_outEdges, and_comm]
    rw [hfilt, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [WeightedL2.delta_apply]
    split_ifs <;> simp
  rw [hsum]
  calc
    (Real.sqrt (G.mV v) : ℂ) *
        ((G.mV v : ℂ)⁻¹ *
          (((Real.sqrt (G.mV w) : ℂ)⁻¹) * ∑ a ∈ G.outArcs {w} {v}, (G.mA a : ℂ)))
      = ((Real.sqrt (G.mV v) : ℂ) * ((G.mV v : ℂ)⁻¹) * ((Real.sqrt (G.mV w) : ℂ)⁻¹)) *
          ∑ a ∈ G.outArcs {w} {v}, (G.mA a : ℂ) := by ring
    _ = ((Real.sqrt (G.mV v * G.mV w) : ℂ)⁻¹) * ∑ a ∈ G.outArcs {w} {v}, (G.mA a : ℂ) := by
          rw [sqrt_mul_inv_mV]
    _ = ((∑ a ∈ G.outArcs {w} {v}, G.mA a : ℝ) : ℂ) / (Real.sqrt (G.mV v * G.mV w) : ℂ) := by
          rw [div_eq_mul_inv, mul_comm, Complex.ofReal_sum]

/-- Piecewise entry formula for the out-adjacency matrix `A⁻` (Remark 2.10). -/
theorem adjOutMatrix_apply_ite (G : WeightedDigraph V A) (v w : V) :
    G.adjOutMatrix v w =
      if v = w then (G.arcMeasure (G.outArcs {v} {v}) : ℂ) / (G.mV v : ℂ)
      else (G.arcMeasure (G.outArcs {w} {v}) : ℂ) / (Real.sqrt (G.mV v * G.mV w) : ℂ) := by
  rw [adjOutMatrix_apply]
  split_ifs with h
  · subst h
    rw [Real.sqrt_mul_self (G.mV_pos v).le]
  · rfl

omit [Fintype V] [DecidableEq V] in
private theorem inArcs_self_eq_arcsBetween (G : WeightedDigraph V A) (v : V) :
    G.inArcs {v} {v} = G.arcsBetween {v} {v} := by
  ext a
  simp [and_comm]

omit [Fintype V] [DecidableEq V] in
private theorem outArcs_self_eq_arcsBetween (G : WeightedDigraph V A) (v : V) :
    G.outArcs {v} {v} = G.arcsBetween {v} {v} := by
  ext a
  simp [and_comm]

omit [Fintype V] [DecidableEq V] in
private theorem arcMeasure_arcsBetween_of_ne (G : WeightedDigraph V A) {v w : V} (h : v ≠ w) :
    G.arcMeasure (G.arcsBetween {w} {v}) =
      G.arcMeasure (G.inArcs {w} {v}) + G.arcMeasure (G.outArcs {w} {v}) := by
  classical
  have hunion : G.arcsBetween {w} {v} = G.inArcs {w} {v} ∪ G.outArcs {w} {v} := by
    ext a
    simp
  have hdisj : Disjoint (G.inArcs {w} {v}) (G.outArcs {w} {v}) := by
    rw [Finset.disjoint_left]
    intro a hin hout
    rw [mem_inArcs, Set.mem_singleton_iff, Set.mem_singleton_iff] at hin
    rw [mem_outArcs, Set.mem_singleton_iff, Set.mem_singleton_iff] at hout
    exact h (hin.2.symm.trans hout.1)
  rw [arcMeasure_def, arcMeasure_def, arcMeasure_def, hunion, Finset.sum_union hdisj]

/-- Entries of the unoriented adjacency matrix `A = A⁺ + A⁻` (Remark 2.10). -/
theorem adjMatrix_apply (G : WeightedDigraph V A) (v w : V) :
    G.adjMatrix v w =
      if v = w then (2 * G.arcMeasure (G.arcsBetween {v} {v}) : ℂ) / (G.mV v : ℂ)
      else (G.arcMeasure (G.arcsBetween {w} {v}) : ℂ) / (Real.sqrt (G.mV v * G.mV w) : ℂ) := by
  rw [adjMatrix_eq_add, Matrix.add_apply, adjInMatrix_apply_ite, adjOutMatrix_apply_ite]
  split_ifs with h
  · subst h
    rw [inArcs_self_eq_arcsBetween, outArcs_self_eq_arcsBetween]
    ring
  · rw [arcMeasure_arcsBetween_of_ne G h]
    push_cast
    ring

/-- Entries of the in-Laplacian matrix `L⁺` (Remark 2.10). -/
theorem lapInMatrix_apply (G : WeightedDigraph V A) (v w : V) :
    G.lapInMatrix v w =
      if v = w then
        ((G.arcMeasure (G.graph.inEdges v) - G.arcMeasure (G.inArcs {v} {v})) : ℂ) / (G.mV v : ℂ)
      else
        -((G.arcMeasure (G.inArcs {w} {v}) : ℂ) / (Real.sqrt (G.mV v * G.mV w) : ℂ)) := by
  have hsub : G.lapInMatrix =
      LinearMap.toMatrix (WeightedL2.onb (m := G.mV) (hm := G.mV_pos)).toBasis
        (WeightedL2.onb (m := G.mV) (hm := G.mV_pos)).toBasis G.degInOp - G.adjInMatrix := by
    rw [lapInMatrix_def, adjInMatrix_def, lapIn_eq_degInOp_sub_adjInOp, map_sub]
  rw [hsub, Matrix.sub_apply, WeightedL2.toMatrix_onb_apply, degInOp_apply,
    WeightedL2.delta_apply, adjInMatrix_apply_ite]
  split_ifs with h
  · subst h
    have hv : (Real.sqrt (G.mV v) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (G.mV_pos v)).ne'
    rw [relIn_def]
    push_cast
    field_simp [hv]
  · simp

/-- Entries of the out-Laplacian matrix `L⁻` (Remark 2.10). -/
theorem lapOutMatrix_apply (G : WeightedDigraph V A) (v w : V) :
    G.lapOutMatrix v w =
      if v = w then
        ((G.arcMeasure (G.graph.outEdges v) - G.arcMeasure (G.outArcs {v} {v})) : ℂ) /
          (G.mV v : ℂ)
      else
        -((G.arcMeasure (G.outArcs {w} {v}) : ℂ) / (Real.sqrt (G.mV v * G.mV w) : ℂ)) := by
  have hsub : G.lapOutMatrix =
      LinearMap.toMatrix (WeightedL2.onb (m := G.mV) (hm := G.mV_pos)).toBasis
        (WeightedL2.onb (m := G.mV) (hm := G.mV_pos)).toBasis G.degOutOp - G.adjOutMatrix := by
    rw [lapOutMatrix_def, adjOutMatrix_def, lapOut_eq_degOutOp_sub_adjOutOp, map_sub]
  rw [hsub, Matrix.sub_apply, WeightedL2.toMatrix_onb_apply, degOutOp_apply,
    WeightedL2.delta_apply, adjOutMatrix_apply_ite]
  split_ifs with h
  · subst h
    have hv : (Real.sqrt (G.mV v) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (G.mV_pos v)).ne'
    rw [relOut_def]
    push_cast
    field_simp [hv]
  · simp

/-- Entries of the unoriented Laplacian matrix `L = L⁺ + L⁻` (Remark 2.10). -/
theorem lapTotalMatrix_apply (G : WeightedDigraph V A) (v w : V) :
    G.lapTotalMatrix v w =
      if v = w then
        ((G.arcMeasure (G.graph.inEdges v) + G.arcMeasure (G.graph.outEdges v) -
            2 * G.arcMeasure (G.arcsBetween {v} {v})) : ℂ) / (G.mV v : ℂ)
      else
        -((G.arcMeasure (G.arcsBetween {w} {v}) : ℂ) / (Real.sqrt (G.mV v * G.mV w) : ℂ)) := by
  rw [lapTotalMatrix_eq_add, Matrix.add_apply, lapInMatrix_apply, lapOutMatrix_apply]
  split_ifs with h
  · subst h
    rw [inArcs_self_eq_arcsBetween, outArcs_self_eq_arcsBetween]
    ring
  · rw [arcMeasure_arcsBetween_of_ne G h]
    push_cast
    ring

@[simp] theorem adjInMatrix_reverse (G : WeightedDigraph V A) :
    G.reverse.adjInMatrix = G.adjOutMatrix := by
  ext v w
  simp [adjInMatrix_apply, adjOutMatrix_apply]

@[simp] theorem adjOutMatrix_reverse (G : WeightedDigraph V A) :
    G.reverse.adjOutMatrix = G.adjInMatrix := by
  ext v w
  simp [adjInMatrix_apply, adjOutMatrix_apply]

@[simp] theorem adjMatrix_reverse (G : WeightedDigraph V A) :
    G.reverse.adjMatrix = G.adjMatrix := by
  rw [adjMatrix_eq_add, adjMatrix_eq_add, adjInMatrix_reverse, adjOutMatrix_reverse, add_comm]

@[simp] theorem lapInMatrix_reverse (G : WeightedDigraph V A) :
    G.reverse.lapInMatrix = G.lapOutMatrix := by
  ext v w
  simp [lapInMatrix_apply, lapOutMatrix_apply]

@[simp] theorem lapOutMatrix_reverse (G : WeightedDigraph V A) :
    G.reverse.lapOutMatrix = G.lapInMatrix := by
  ext v w
  simp [lapInMatrix_apply, lapOutMatrix_apply]

@[simp] theorem lapTotalMatrix_reverse (G : WeightedDigraph V A) :
    G.reverse.lapTotalMatrix = G.lapTotalMatrix := by
  rw [lapTotalMatrix_eq_add, lapTotalMatrix_eq_add, lapInMatrix_reverse, lapOutMatrix_reverse,
    add_comm]

end ONBMatrices

end WeightedDigraph

end Papers.arxiv_2305_16773
