module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sören von der Gracht, Eddie Nijholt, Bob
   Rink, "Higher order interactions lead to "reluctant" synchrony breaking", arXiv:2311.17186,
   https://arxiv.org/abs/2311.17186, DOI: https://doi.org/10.1098/rspa.2023.0945. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Hypernetwork Carriers, Admissible Vector Fields, and Polysynchrony

Formalization of hypernetwork carriers, vertex/hyperedge type consistency, multi-dimensional and
one-dimensional scalar phase spaces, bijection-symmetric response functions, admissible vector
fields, and robust polysynchrony subspaces from Section 3 of Sören von der Gracht, Eddie Nijholt,
and Bob Rink, *Higher order interactions lead to "reluctant" synchrony breaking*
(`arXiv:2311.17186v2`).

## Main declarations

- **Hypernetwork carrier and type consistency**: `Hypernetwork`, `Hypernetwork.maxOrder`,
  `Hypernetwork.order_le_maxOrder`, `Hypernetwork.maxOrder_pos`, `Hypernetwork.IncomingEdge`,
  `Hypernetwork.IsTypeConsistent`.
- **Multi-dimensional phase space and bijection symmetry**: `Hypernetwork.IsTypeInvariantDim`,
  `Hypernetwork.NodeSpace`, `Hypernetwork.nodeSpaceCongr`, `Hypernetwork.TotalSpace`,
  `Hypernetwork.EdgeSourceSpace`, `Hypernetwork.edgeSourceState`, `Hypernetwork.NodeInputSpace`,
  `Hypernetwork.ResponseFamily`, `Hypernetwork.pullbackNodeInput`,
  `Hypernetwork.IsSymmetricResponseFamily`,
  `Hypernetwork.IsSymmetricResponseFamily.bijection_symmetry`,
  `Hypernetwork.IsSymmetricResponseFamily.bijection_symmetry_const`,
  `Hypernetwork.admissibleField`, `Hypernetwork.totalSpaceOneEquiv`.
- **Scalar phase space, parametric families, and polysynchrony**: `Hypernetwork.scalarEdgeState`,
  `Hypernetwork.ScalarInput`, `Hypernetwork.ScalarResponseFamily`,
  `Hypernetwork.pullbackScalarInput`, `Hypernetwork.IsScalarSymmetricResponse`,
  `Hypernetwork.scalarField`, `Hypernetwork.IsSmoothScalarResponse`,
  `Hypernetwork.IsAdmissibleScalarField`, `Hypernetwork.ScalarParamResponseFamily`,
  `Hypernetwork.paramScalarField`, `Hypernetwork.IsParamScalarSymmetricResponse`,
  `Hypernetwork.IsSmoothParamScalarResponse`, `Hypernetwork.IsAdmissibleParamScalarField`,
  `Hypernetwork.polysynchronySubspace`, `Hypernetwork.IsRobustSynchrony`,
  `Hypernetwork.isRobustSynchrony_of_incoming_equiv`.

## Source correspondence

- Section `\label{Preliminaries}` (lines 344–388): `Hypernetwork`, `Hypernetwork.maxOrder`,
  `Hypernetwork.IncomingEdge`, `Hypernetwork.IsTypeConsistent`, `Hypernetwork.IsTypeInvariantDim`,
  `Hypernetwork.IsSymmetricResponseFamily`,
  `Hypernetwork.IsSymmetricResponseFamily.bijection_symmetry`,
  `Hypernetwork.admissibleField`, `Hypernetwork.IsAdmissibleScalarField`,
  `Hypernetwork.IsAdmissibleParamScalarField`, `Hypernetwork.polysynchronySubspace`,
  `Hypernetwork.IsRobustSynchrony`, `Hypernetwork.isRobustSynchrony_of_incoming_equiv`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ContDiff

namespace Papers.arxiv_2311_17186

/-- A hypernetwork `N = (V, H, s, t)` on vertex carrier `V` and hyperedge carrier `H`, assigning to
each hyperedge `h : H` a positive order `order h > 0`, source tuple `source h : Fin (order h) → V`,
and target vertex `target h : V`. -/
@[ext]
structure Hypernetwork (V H : Type*) where
  /-- Order $k_h$ of each hyperedge $h \in H$. -/
  order : H → ℕ
  /-- Every hyperedge has strictly positive order $k_h > 0$. -/
  order_pos : ∀ h : H, 0 < order h
  /-- Ordered tuple $s(h) = (s_1(h), \dots, s_{k_h}(h))$ of source vertices of $h$. -/
  source : ∀ h : H, Fin (order h) → V
  /-- Target vertex $t(h) \in V$ of $h$. -/
  target : H → V

namespace Hypernetwork

/-! ### Hypernetwork order, incoming hyperedges, and type consistency -/

section Carrier

variable {V H : Type*}

/-- Maximum hyperedge order of a hypernetwork over a finite hyperedge carrier `H`. -/
def maxOrder [Fintype H] (N : Hypernetwork V H) : ℕ := Finset.univ.sup N.order

theorem maxOrder_def [Fintype H] (N : Hypernetwork V H) :
    N.maxOrder = Finset.univ.sup N.order := by rfl

/-- Every hyperedge order in `N` is bounded above by `N.maxOrder`. -/
theorem order_le_maxOrder [Fintype H] (N : Hypernetwork V H) (h : H) :
    N.order h ≤ N.maxOrder := Finset.le_sup (Finset.mem_univ h)

/-- Over a nonempty finite hyperedge carrier `H`, `N.maxOrder` is strictly positive. -/
theorem maxOrder_pos [Fintype H] [Nonempty H] (N : Hypernetwork V H) : 0 < N.maxOrder := by
  obtain ⟨h₀⟩ := ‹Nonempty H›; exact (N.order_pos h₀).trans_le (N.order_le_maxOrder h₀)

/-- Hyperedges of `N` targeting vertex `v`, modeling the incoming fiber $t^{-1}(v)$. -/
abbrev IncomingEdge (N : Hypernetwork V H) (v : V) : Type _ := {h : H // N.target h = v}

/-- Compatibility of vertex-type equivalence `vRel` and hyperedge-type equivalence `hRel` with `N`:
same-type vertices admit a hyperedge-type-preserving bijection between incoming hyperedges, and
same-type hyperedges have equal order and slotwise same-type source vertices. -/
structure IsTypeConsistent (N : Hypernetwork V H) (vRel : Setoid V) (hRel : Setoid H) : Prop where
  /-- Same-type vertices have hyperedge-type-equivalent incoming hyperedge fibers. -/
  incoming_equiv : ∀ ⦃v₀ v₁ : V⦄, vRel v₀ v₁ →
    ∃ α : N.IncomingEdge v₀ ≃ N.IncomingEdge v₁, ∀ h, hRel h.1 (α h).1
  /-- Same-type hyperedges have equal order. -/
  order_eq : ∀ ⦃h₀ h₁ : H⦄, hRel h₀ h₁ → N.order h₀ = N.order h₁
  /-- Same-type hyperedges have same-type source vertices at every slot. -/
  source_rel : ∀ ⦃h₀ h₁ : H⦄ (hh : hRel h₀ h₁) (i : Fin (N.order h₀)),
    vRel (N.source h₀ i) (N.source h₁ (i.cast (order_eq hh)))

end Carrier

/-! ### Multi-dimensional phase space, bijection symmetry, and admissible fields -/

section MultiDim

variable {V H : Type*}

/-- Internal node dimensions `dim : V → ℕ` constant on `vRel`-equivalence classes. -/
def IsTypeInvariantDim (vRel : Setoid V) (dim : V → ℕ) : Prop :=
  ∀ ⦃v w : V⦄, vRel v w → dim v = dim w
theorem isTypeInvariantDim_def (vRel : Setoid V) (dim : V → ℕ) :
    IsTypeInvariantDim vRel dim = ∀ ⦃v w : V⦄, vRel v w → dim v = dim w := by rfl
@[simp, grind =] theorem isTypeInvariantDim_iff {vRel : Setoid V} {dim : V → ℕ} :
    IsTypeInvariantDim vRel dim ↔ ∀ ⦃v w : V⦄, vRel v w → dim v = dim w := Iff.rfl

/-- Constant internal dimension `fun _ ↦ d` is invariant under any vertex-type relation. -/
theorem isTypeInvariantDim_const (vRel : Setoid V) (d : ℕ) :
    IsTypeInvariantDim vRel (fun _ : V ↦ d) := fun _ _ _ ↦ rfl

/-- Internal Euclidean phase space $\mathbb{R}^{n_v}$ of vertex `v`. -/
abbrev NodeSpace (dim : V → ℕ) (v : V) : Type := EuclideanSpace ℝ (Fin (dim v))

/-- Canonical linear isometry identifying internal node spaces of equal dimension via `finCongr`. -/
noncomputable def nodeSpaceCongr {dim : V → ℕ} {u u' : V} (h : dim u = dim u') :
    NodeSpace dim u ≃ₗᵢ[ℝ] NodeSpace dim u' :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr h)
@[simp, grind =] theorem nodeSpaceCongr_apply {dim : V → ℕ} {u u' : V} (h : dim u = dim u')
    (z : NodeSpace dim u) (i : Fin (dim u')) : nodeSpaceCongr h z i = z (i.cast h.symm) := by rfl
@[simp, grind =] theorem nodeSpaceCongr_symm {dim : V → ℕ} {u u' : V} (h : dim u = dim u') :
    (nodeSpaceCongr h).symm = nodeSpaceCongr h.symm := by ext z i; rfl
@[simp, grind =] theorem nodeSpaceCongr_rfl {dim : V → ℕ} {u : V} (z : NodeSpace dim u) :
    nodeSpaceCongr (rfl : dim u = dim u) z = z := by ext i; rfl

/-- Total phase space $\bigoplus_{v \in V} \mathbb{R}^{n_v}$ of a hypernetwork system. -/
abbrev TotalSpace (dim : V → ℕ) : Type _ := ∀ v : V, NodeSpace dim v

/-- Source-variable space $\bigoplus_{i = 1}^{k_h} \mathbb{R}^{n_{s_i(h)}}$ of hyperedge `h`. -/
abbrev EdgeSourceSpace (N : Hypernetwork V H) (dim : V → ℕ) (h : H) : Type :=
  ∀ i : Fin (N.order h), NodeSpace dim (N.source h i)

/-- Source-variable tuple $\mathbf{x}_{s(h)}$ along hyperedge `h` for state `x`. -/
def edgeSourceState (N : Hypernetwork V H) {dim : V → ℕ} (x : TotalSpace dim) (h : H) :
    N.EdgeSourceSpace dim h := fun i ↦ x (N.source h i)
theorem edgeSourceState_def (N : Hypernetwork V H) {dim : V → ℕ} (x : TotalSpace dim) (h : H) :
    N.edgeSourceState x h = fun i ↦ x (N.source h i) := by rfl
@[simp, grind =] theorem edgeSourceState_apply (N : Hypernetwork V H) {dim : V → ℕ}
    (x : TotalSpace dim) (h : H) (i : Fin (N.order h)) :
    N.edgeSourceState x h i = x (N.source h i) := by rfl

/-- Domain $\bigoplus_{t(h) = v} \bigoplus_{i = 1}^{k_h} \mathbb{R}^{n_{s_i(h)}}$ at vertex `v`. -/
abbrev NodeInputSpace (N : Hypernetwork V H) (dim : V → ℕ) (v : V) : Type _ :=
  ∀ h : N.IncomingEdge v, N.EdgeSourceSpace dim h.1

/-- Family of multi-dimensional node response functions. -/
abbrev ResponseFamily (N : Hypernetwork V H) (dim : V → ℕ) : Type _ :=
  ∀ v : V, N.NodeInputSpace dim v → NodeSpace dim v

/-- Pullback of a node input at `w` to `v` along a hyperedge-type-preserving bijection `α`. -/
noncomputable def pullbackNodeInput {N : Hypernetwork V H} {vRel : Setoid V} {hRel : Setoid H}
    {dim : V → ℕ} (hcons : N.IsTypeConsistent vRel hRel) (hdim : IsTypeInvariantDim vRel dim)
    {v w : V} (α : N.IncomingEdge v ≃ N.IncomingEdge w) (hα : ∀ h, hRel h.1 (α h).1)
    (U : N.NodeInputSpace dim w) : N.NodeInputSpace dim v :=
  fun h i ↦ nodeSpaceCongr (hdim (hcons.source_rel (hα h) i)).symm
    (U (α h) (i.cast (hcons.order_eq (hα h))))
theorem pullbackNodeInput_def {N : Hypernetwork V H} {vRel : Setoid V} {hRel : Setoid H}
    {dim : V → ℕ} (hcons : N.IsTypeConsistent vRel hRel) (hdim : IsTypeInvariantDim vRel dim)
    {v w : V} (α : N.IncomingEdge v ≃ N.IncomingEdge w) (hα : ∀ h, hRel h.1 (α h).1)
    (U : N.NodeInputSpace dim w) :
    pullbackNodeInput hcons hdim α hα U =
      fun h i ↦ nodeSpaceCongr (hdim (hcons.source_rel (hα h) i)).symm
        (U (α h) (i.cast (hcons.order_eq (hα h)))) := by rfl
@[simp, grind =] theorem pullbackNodeInput_apply {N : Hypernetwork V H} {vRel : Setoid V}
    {hRel : Setoid H} {dim : V → ℕ} (hcons : N.IsTypeConsistent vRel hRel)
    (hdim : IsTypeInvariantDim vRel dim) {v w : V} (α : N.IncomingEdge v ≃ N.IncomingEdge w)
    (hα : ∀ h, hRel h.1 (α h).1) (U : N.NodeInputSpace dim w) (h : N.IncomingEdge v)
    (i : Fin (N.order h.1)) :
    pullbackNodeInput hcons hdim α hα U h i =
      nodeSpaceCongr (hdim (hcons.source_rel (hα h) i)).symm
        (U (α h) (i.cast (hcons.order_eq (hα h)))) := by rfl

/-- Bijection symmetry of a multi-dimensional response family `F` across all `hRel`-preserving
incoming-edge bijections between same-type vertices. -/
def IsSymmetricResponseFamily (N : Hypernetwork V H) (vRel : Setoid V) (hRel : Setoid H)
    {dim : V → ℕ} (hcons : N.IsTypeConsistent vRel hRel) (hdim : IsTypeInvariantDim vRel dim)
    (F : N.ResponseFamily dim) : Prop :=
  ∀ ⦃v w : V⦄ (hvw : vRel v w) (α : N.IncomingEdge v ≃ N.IncomingEdge w)
    (hα : ∀ h, hRel h.1 (α h).1) (U : N.NodeInputSpace dim w),
    F w U = nodeSpaceCongr (hdim hvw) (F v (pullbackNodeInput hcons hdim α hα U))
theorem isSymmetricResponseFamily_def (N : Hypernetwork V H) (vRel : Setoid V) (hRel : Setoid H)
    {dim : V → ℕ} (hcons : N.IsTypeConsistent vRel hRel) (hdim : IsTypeInvariantDim vRel dim)
    (F : N.ResponseFamily dim) :
    N.IsSymmetricResponseFamily vRel hRel hcons hdim F =
      ∀ ⦃v w : V⦄ (hvw : vRel v w) (α : N.IncomingEdge v ≃ N.IncomingEdge w)
        (hα : ∀ h, hRel h.1 (α h).1) (U : N.NodeInputSpace dim w),
        F w U = nodeSpaceCongr (hdim hvw) (F v (pullbackNodeInput hcons hdim α hα U)) := by rfl
@[simp, grind =] theorem isSymmetricResponseFamily_iff {N : Hypernetwork V H} {vRel : Setoid V}
    {hRel : Setoid H} {dim : V → ℕ} {hcons : N.IsTypeConsistent vRel hRel}
    {hdim : IsTypeInvariantDim vRel dim} {F : N.ResponseFamily dim} :
    N.IsSymmetricResponseFamily vRel hRel hcons hdim F ↔
      ∀ ⦃v w : V⦄ (hvw : vRel v w) (α : N.IncomingEdge v ≃ N.IncomingEdge w)
        (hα : ∀ h, hRel h.1 (α h).1) (U : N.NodeInputSpace dim w),
        F w U = nodeSpaceCongr (hdim hvw) (F v (pullbackNodeInput hcons hdim α hα U)) := by rfl

/-- Bijection-symmetry identity on total phase-space states `x : TotalSpace dim`. -/
theorem IsSymmetricResponseFamily.bijection_symmetry {N : Hypernetwork V H} {vRel : Setoid V}
    {hRel : Setoid H} {dim : V → ℕ} {hcons : N.IsTypeConsistent vRel hRel}
    {hdim : IsTypeInvariantDim vRel dim} {F : N.ResponseFamily dim}
    (hF : N.IsSymmetricResponseFamily vRel hRel hcons hdim F) {v w : V} (hvw : vRel v w)
    (α : N.IncomingEdge v ≃ N.IncomingEdge w) (hα : ∀ h, hRel h.1 (α h).1)
    (x : TotalSpace dim) :
    F w (fun h₂ ↦ N.edgeSourceState x h₂.1) =
      nodeSpaceCongr (hdim hvw)
        (F v (fun h₁ i ↦ nodeSpaceCongr (hdim (hcons.source_rel (hα h₁) i)).symm
          (N.edgeSourceState x (α h₁).1 (i.cast (hcons.order_eq (hα h₁)))))) :=
  hF hvw α hα (fun h₂ ↦ N.edgeSourceState x h₂.1)

/-- Uniform-dimension specialization of bijection symmetry (`dim = fun _ ↦ d`). -/
theorem IsSymmetricResponseFamily.bijection_symmetry_const {N : Hypernetwork V H}
    {vRel : Setoid V} {hRel : Setoid H} {d : ℕ} {hcons : N.IsTypeConsistent vRel hRel}
    {F : N.ResponseFamily (fun _ : V ↦ d)}
    (hF : N.IsSymmetricResponseFamily vRel hRel hcons (isTypeInvariantDim_const vRel d) F)
    {v w : V} (hvw : vRel v w) (α : N.IncomingEdge v ≃ N.IncomingEdge w)
    (hα : ∀ h, hRel h.1 (α h).1) (x : TotalSpace (fun _ : V ↦ d)) :
    F w (fun h₂ ↦ N.edgeSourceState x h₂.1) =
      F v (fun h₁ i ↦ N.edgeSourceState x (α h₁).1 (i.cast (hcons.order_eq (hα h₁)))) := by
  have heq := hF hvw α hα (fun h₂ ↦ N.edgeSourceState x h₂.1)
  have hpull : pullbackNodeInput hcons (isTypeInvariantDim_const vRel d) α hα
      (fun h₂ ↦ N.edgeSourceState x h₂.1) =
      fun h₁ i ↦ N.edgeSourceState x (α h₁).1 (i.cast (hcons.order_eq (hα h₁))) := by
    funext h₁ i; exact (EuclideanSpace.equiv (Fin d) ℝ).injective (funext fun _ ↦ rfl)
  rw [hpull] at heq
  exact heq.trans ((EuclideanSpace.equiv (Fin d) ℝ).injective (funext fun _ ↦ rfl))

/-- Hypernetwork admissible vector field $f^{\mathbf{N}}$ on `TotalSpace dim`. -/
def admissibleField (N : Hypernetwork V H) {dim : V → ℕ} (F : N.ResponseFamily dim)
    (x : TotalSpace dim) : TotalSpace dim := fun v ↦ F v (fun h ↦ N.edgeSourceState x h.1)

theorem admissibleField_def (N : Hypernetwork V H) {dim : V → ℕ} (F : N.ResponseFamily dim)
    (x : TotalSpace dim) :
    N.admissibleField F x = fun v ↦ F v (fun h ↦ N.edgeSourceState x h.1) := by rfl

@[simp, grind =] theorem admissibleField_apply (N : Hypernetwork V H) {dim : V → ℕ}
    (F : N.ResponseFamily dim) (x : TotalSpace dim) (v : V) :
    N.admissibleField F x v = F v (fun h ↦ N.edgeSourceState x h.1) := by rfl

/-- Continuous linear equivalence identifying `TotalSpace (fun _ : V ↦ 1)` with `V → ℝ`. -/
noncomputable def totalSpaceOneEquiv (V : Type*) : TotalSpace (fun _ : V ↦ 1) ≃L[ℝ] (V → ℝ) :=
  ContinuousLinearEquiv.piCongrRight fun _ : V ↦
    (EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)

@[simp, grind =] theorem totalSpaceOneEquiv_apply {V : Type*}
    (x : TotalSpace (fun _ : V ↦ 1)) (v : V) : totalSpaceOneEquiv V x v = x v 0 := by rfl

@[simp, grind =] theorem totalSpaceOneEquiv_symm_apply {V : Type*} (x : V → ℝ) (v : V)
    (i : Fin 1) : (totalSpaceOneEquiv V).symm x v i = x v := by rfl

end MultiDim

/-! ### One-dimensional scalar phase space and parametric families -/

section Scalar

variable {V H : Type*}

/-- Scalar source-variable tuple $(x_{s_1(h)}, \dots, x_{s_{k_h}(h)}) \in \mathbb{R}^{k_h}$. -/
def scalarEdgeState (N : Hypernetwork V H) (x : V → ℝ) (h : H) : Fin (N.order h) → ℝ :=
  fun i ↦ x (N.source h i)
theorem scalarEdgeState_def (N : Hypernetwork V H) (x : V → ℝ) (h : H) :
    N.scalarEdgeState x h = fun i ↦ x (N.source h i) := by rfl
@[simp, grind =] theorem scalarEdgeState_apply (N : Hypernetwork V H) (x : V → ℝ) (h : H)
    (i : Fin (N.order h)) : N.scalarEdgeState x h i = x (N.source h i) := by rfl

/-- Scalar input space $\bigoplus_{t(h) = v} \mathbb{R}^{k_h}$ at vertex `v`. -/
abbrev ScalarInput (N : Hypernetwork V H) (v : V) : Type _ :=
  ∀ h : N.IncomingEdge v, Fin (N.order h.1) → ℝ

/-- Family of scalar node response functions $F_v : \mathrm{ScalarInput}(v) \to \mathbb{R}$. -/
abbrev ScalarResponseFamily (N : Hypernetwork V H) : Type _ := ∀ v : V, N.ScalarInput v → ℝ

/-- Pullback of a scalar input at `w` to `v` along an `hRel`-preserving bijection `α`. -/
def pullbackScalarInput {N : Hypernetwork V H} {vRel : Setoid V} {hRel : Setoid H}
    (hcons : N.IsTypeConsistent vRel hRel) {v w : V}
    (α : N.IncomingEdge v ≃ N.IncomingEdge w) (hα : ∀ h, hRel h.1 (α h).1)
    (U : N.ScalarInput w) : N.ScalarInput v :=
  fun h i ↦ U (α h) (i.cast (hcons.order_eq (hα h)))
theorem pullbackScalarInput_def {N : Hypernetwork V H} {vRel : Setoid V} {hRel : Setoid H}
    (hcons : N.IsTypeConsistent vRel hRel) {v w : V}
    (α : N.IncomingEdge v ≃ N.IncomingEdge w) (hα : ∀ h, hRel h.1 (α h).1)
    (U : N.ScalarInput w) :
    pullbackScalarInput hcons α hα U =
      fun h i ↦ U (α h) (i.cast (hcons.order_eq (hα h))) := by rfl
@[simp, grind =] theorem pullbackScalarInput_apply {N : Hypernetwork V H} {vRel : Setoid V}
    {hRel : Setoid H} (hcons : N.IsTypeConsistent vRel hRel) {v w : V}
    (α : N.IncomingEdge v ≃ N.IncomingEdge w) (hα : ∀ h, hRel h.1 (α h).1)
    (U : N.ScalarInput w) (h : N.IncomingEdge v) (i : Fin (N.order h.1)) :
    pullbackScalarInput hcons α hα U h i = U (α h) (i.cast (hcons.order_eq (hα h))) := by rfl

/-- Bijection symmetry of a scalar response family `F`. -/
def IsScalarSymmetricResponse (N : Hypernetwork V H) (vRel : Setoid V) (hRel : Setoid H)
    (hcons : N.IsTypeConsistent vRel hRel) (F : N.ScalarResponseFamily) : Prop :=
  ∀ ⦃v w : V⦄, vRel v w → ∀ (α : N.IncomingEdge v ≃ N.IncomingEdge w)
    (hα : ∀ h, hRel h.1 (α h).1) (U : N.ScalarInput w),
    F w U = F v (pullbackScalarInput hcons α hα U)
theorem isScalarSymmetricResponse_def (N : Hypernetwork V H) (vRel : Setoid V) (hRel : Setoid H)
    (hcons : N.IsTypeConsistent vRel hRel) (F : N.ScalarResponseFamily) :
    N.IsScalarSymmetricResponse vRel hRel hcons F =
      ∀ ⦃v w : V⦄, vRel v w → ∀ (α : N.IncomingEdge v ≃ N.IncomingEdge w)
        (hα : ∀ h, hRel h.1 (α h).1) (U : N.ScalarInput w),
        F w U = F v (pullbackScalarInput hcons α hα U) := by rfl
@[simp, grind =] theorem isScalarSymmetricResponse_iff {N : Hypernetwork V H} {vRel : Setoid V}
    {hRel : Setoid H} {hcons : N.IsTypeConsistent vRel hRel} {F : N.ScalarResponseFamily} :
    N.IsScalarSymmetricResponse vRel hRel hcons F ↔
      ∀ ⦃v w : V⦄, vRel v w → ∀ (α : N.IncomingEdge v ≃ N.IncomingEdge w)
        (hα : ∀ h, hRel h.1 (α h).1) (U : N.ScalarInput w),
        F w U = F v (pullbackScalarInput hcons α hα U) := by rfl

/-- Scalar bijection-symmetry identity on state vectors `x : V → ℝ`. -/
theorem IsScalarSymmetricResponse.bijection_symmetry {N : Hypernetwork V H} {vRel : Setoid V}
    {hRel : Setoid H} {hcons : N.IsTypeConsistent vRel hRel} {F : N.ScalarResponseFamily}
    (hF : N.IsScalarSymmetricResponse vRel hRel hcons F) {v w : V} (hvw : vRel v w)
    (α : N.IncomingEdge v ≃ N.IncomingEdge w) (hα : ∀ h, hRel h.1 (α h).1) (x : V → ℝ) :
    F w (fun h₂ ↦ N.scalarEdgeState x h₂.1) =
      F v (fun h₁ i ↦ N.scalarEdgeState x (α h₁).1 (i.cast (hcons.order_eq (hα h₁)))) :=
  hF hvw α hα (fun h₂ ↦ N.scalarEdgeState x h₂.1)

/-- Scalar hypernetwork vector field $f^{\mathbf{N}}$ on `V → ℝ`. -/
def scalarField (N : Hypernetwork V H) (F : N.ScalarResponseFamily) (x : V → ℝ) : V → ℝ :=
  fun v ↦ F v (fun h ↦ N.scalarEdgeState x h.1)
theorem scalarField_def (N : Hypernetwork V H) (F : N.ScalarResponseFamily) (x : V → ℝ) :
    N.scalarField F x = fun v ↦ F v (fun h ↦ N.scalarEdgeState x h.1) := by rfl
@[simp, grind =] theorem scalarField_apply (N : Hypernetwork V H) (F : N.ScalarResponseFamily)
    (x : V → ℝ) (v : V) : N.scalarField F x v = F v (fun h ↦ N.scalarEdgeState x h.1) := by rfl

/-- Smoothness (`ContDiff ℝ ∞`) of every scalar node response function `F v`. -/
def IsSmoothScalarResponse [Fintype H] (N : Hypernetwork V H)
    (F : N.ScalarResponseFamily) : Prop := by classical exact ∀ v : V, ContDiff ℝ ∞ (F v)
@[simp, grind =] theorem isSmoothScalarResponse_iff [Fintype H] {N : Hypernetwork V H}
    [∀ v : V, Fintype (N.IncomingEdge v)] {F : N.ScalarResponseFamily} :
    N.IsSmoothScalarResponse F ↔ ∀ v : V, ContDiff ℝ ∞ (F v) := by
  unfold IsSmoothScalarResponse; refine forall_congr' fun v ↦ ?_; convert Iff.rfl

/-- Componentwise `ContDiff ℝ ∞` regularity extracted from `IsSmoothScalarResponse`. -/
theorem IsSmoothScalarResponse.contDiff [Fintype H] {N : Hypernetwork V H}
    [∀ v : V, Fintype (N.IncomingEdge v)] {F : N.ScalarResponseFamily}
    (hF : N.IsSmoothScalarResponse F) (v : V) : ContDiff ℝ ∞ (F v) :=
  isSmoothScalarResponse_iff.mp hF v

/-- Every smooth scalar response family on a finite hypernetwork induces a `ContDiff ℝ ∞` vector
field on `V → ℝ`. -/
theorem IsSmoothScalarResponse.contDiff_scalarField [Fintype V] [Fintype H]
    {N : Hypernetwork V H} {F : N.ScalarResponseFamily} (hF : N.IsSmoothScalarResponse F) :
    ContDiff ℝ ∞ (N.scalarField F) := by
  classical
  refine contDiff_pi.mpr fun v ↦ (hF.contDiff v).comp ?_
  exact contDiff_pi.mpr fun h ↦ contDiff_pi.mpr fun i ↦
    contDiff_apply ℝ (fun _ : V ↦ ℝ) (N.source h.1 i)

/-- Predicate that `f : (V → ℝ) → (V → ℝ)` is a smooth bijection-symmetric scalar admissible vector
field on `(N, vRel, hRel)`. -/
def IsAdmissibleScalarField [Fintype H] (N : Hypernetwork V H) (vRel : Setoid V)
    (hRel : Setoid H) (hcons : N.IsTypeConsistent vRel hRel) (f : (V → ℝ) → (V → ℝ)) : Prop :=
  ∃ F : N.ScalarResponseFamily,
    N.IsScalarSymmetricResponse vRel hRel hcons F ∧
      N.IsSmoothScalarResponse F ∧ f = N.scalarField F
theorem isAdmissibleScalarField_def [Fintype H] (N : Hypernetwork V H) (vRel : Setoid V)
    (hRel : Setoid H) (hcons : N.IsTypeConsistent vRel hRel) (f : (V → ℝ) → (V → ℝ)) :
    N.IsAdmissibleScalarField vRel hRel hcons f =
      ∃ F : N.ScalarResponseFamily,
        N.IsScalarSymmetricResponse vRel hRel hcons F ∧
          N.IsSmoothScalarResponse F ∧ f = N.scalarField F := by rfl
@[simp, grind =] theorem isAdmissibleScalarField_iff [Fintype H] {N : Hypernetwork V H}
    {vRel : Setoid V} {hRel : Setoid H} {hcons : N.IsTypeConsistent vRel hRel}
    {f : (V → ℝ) → (V → ℝ)} :
    N.IsAdmissibleScalarField vRel hRel hcons f ↔
      ∃ F : N.ScalarResponseFamily,
        N.IsScalarSymmetricResponse vRel hRel hcons F ∧
          N.IsSmoothScalarResponse F ∧ f = N.scalarField F := by rfl

/-- Every admissible scalar vector field on a finite hypernetwork satisfies `ContDiff ℝ ∞`. -/
theorem IsAdmissibleScalarField.contDiff [Fintype V] [Fintype H] {N : Hypernetwork V H}
    {vRel : Setoid V} {hRel : Setoid H} {hcons : N.IsTypeConsistent vRel hRel}
    {f : (V → ℝ) → (V → ℝ)} (hf : N.IsAdmissibleScalarField vRel hRel hcons f) :
    ContDiff ℝ ∞ f := by
  rcases hf with ⟨F, _, hsmooth, rfl⟩; exact hsmooth.contDiff_scalarField

/-- One-parameter family of scalar node response functions indexed by `λ : ℝ`. -/
abbrev ScalarParamResponseFamily (N : Hypernetwork V H) : Type _ :=
  ∀ v : V, N.ScalarInput v × ℝ → ℝ

/-- One-parameter family of scalar hypernetwork vector fields $f^{\mathbf{N}}(x; \lambda)$. -/
def paramScalarField (N : Hypernetwork V H) (G : N.ScalarParamResponseFamily)
    (x : V → ℝ) (lam : ℝ) : V → ℝ := fun v ↦ G v (fun h ↦ N.scalarEdgeState x h.1, lam)
theorem paramScalarField_def (N : Hypernetwork V H) (G : N.ScalarParamResponseFamily)
    (x : V → ℝ) (lam : ℝ) :
    N.paramScalarField G x lam = fun v ↦ G v (fun h ↦ N.scalarEdgeState x h.1, lam) := by rfl
@[simp, grind =] theorem paramScalarField_apply (N : Hypernetwork V H)
    (G : N.ScalarParamResponseFamily) (x : V → ℝ) (lam : ℝ) (v : V) :
    N.paramScalarField G x lam v = G v (fun h ↦ N.scalarEdgeState x h.1, lam) := by rfl

/-- Bijection symmetry of a parametric scalar response family `G` at every parameter `lam : ℝ`. -/
def IsParamScalarSymmetricResponse (N : Hypernetwork V H) (vRel : Setoid V) (hRel : Setoid H)
    (hcons : N.IsTypeConsistent vRel hRel) (G : N.ScalarParamResponseFamily) : Prop :=
  ∀ lam : ℝ, N.IsScalarSymmetricResponse vRel hRel hcons (fun v U ↦ G v (U, lam))
theorem isParamScalarSymmetricResponse_def (N : Hypernetwork V H) (vRel : Setoid V)
    (hRel : Setoid H) (hcons : N.IsTypeConsistent vRel hRel) (G : N.ScalarParamResponseFamily) :
    N.IsParamScalarSymmetricResponse vRel hRel hcons G =
      ∀ lam : ℝ, N.IsScalarSymmetricResponse vRel hRel hcons (fun v U ↦ G v (U, lam)) := by rfl
@[simp, grind =] theorem isParamScalarSymmetricResponse_iff {N : Hypernetwork V H}
    {vRel : Setoid V} {hRel : Setoid H} {hcons : N.IsTypeConsistent vRel hRel}
    {G : N.ScalarParamResponseFamily} :
    N.IsParamScalarSymmetricResponse vRel hRel hcons G ↔
      ∀ ⦃v w : V⦄, vRel v w → ∀ (α : N.IncomingEdge v ≃ N.IncomingEdge w)
        (hα : ∀ h, hRel h.1 (α h).1) (U : N.ScalarInput w) (lam : ℝ),
        G w (U, lam) = G v (pullbackScalarInput hcons α hα U, lam) :=
  ⟨fun h _ _ hvw α hα U lam ↦ h lam hvw α hα U, fun h lam _ _ hvw α hα U ↦ h hvw α hα U lam⟩

/-- Joint smoothness (`ContDiff ℝ ∞`) of a parametric scalar response family `G`. -/
def IsSmoothParamScalarResponse [Fintype H] (N : Hypernetwork V H)
    (G : N.ScalarParamResponseFamily) : Prop := by
  classical exact ∀ v : V, ContDiff ℝ ∞ (G v)
@[simp, grind =] theorem isSmoothParamScalarResponse_iff [Fintype H] {N : Hypernetwork V H}
    [∀ v : V, Fintype (N.IncomingEdge v)] {G : N.ScalarParamResponseFamily} :
    N.IsSmoothParamScalarResponse G ↔ ∀ v : V, ContDiff ℝ ∞ (G v) := by
  unfold IsSmoothParamScalarResponse; refine forall_congr' fun v ↦ ?_; convert Iff.rfl

/-- Componentwise joint `ContDiff ℝ ∞` regularity extracted from `IsSmoothParamScalarResponse`. -/
theorem IsSmoothParamScalarResponse.contDiff [Fintype H] {N : Hypernetwork V H}
    [∀ v : V, Fintype (N.IncomingEdge v)] {G : N.ScalarParamResponseFamily}
    (hG : N.IsSmoothParamScalarResponse G) (v : V) : ContDiff ℝ ∞ (G v) :=
  isSmoothParamScalarResponse_iff.mp hG v

/-- Freezing `lam : ℝ` in a smooth parametric response family gives a smooth response family. -/
theorem IsSmoothParamScalarResponse.slice [Fintype H] {N : Hypernetwork V H}
    {G : N.ScalarParamResponseFamily} (hG : N.IsSmoothParamScalarResponse G) (lam : ℝ) :
    N.IsSmoothScalarResponse (fun v U ↦ G v (U, lam)) := by
  classical
  exact isSmoothScalarResponse_iff.mpr fun v ↦ (hG.contDiff v).comp (contDiff_prodMk_left lam)

/-- Every smooth parametric scalar response family induces a jointly `ContDiff ℝ ∞` vector field. -/
theorem IsSmoothParamScalarResponse.contDiff_paramScalarField [Fintype V] [Fintype H]
    {N : Hypernetwork V H} {G : N.ScalarParamResponseFamily}
    (hG : N.IsSmoothParamScalarResponse G) :
    ContDiff ℝ ∞ (Function.uncurry (N.paramScalarField G)) := by
  classical
  refine contDiff_pi.mpr fun v ↦ (hG.contDiff v).comp (ContDiff.prodMk ?_ contDiff_snd)
  exact contDiff_pi.mpr fun h ↦ contDiff_pi.mpr fun i ↦
    (contDiff_apply ℝ (fun _ : V ↦ ℝ) (N.source h.1 i)).comp contDiff_fst

/-- Predicate that `f : (V → ℝ) → ℝ → (V → ℝ)` is a jointly smooth one-parameter family of
bijection-symmetric scalar admissible vector fields on `(N, vRel, hRel)`. -/
def IsAdmissibleParamScalarField [Fintype H] (N : Hypernetwork V H) (vRel : Setoid V)
    (hRel : Setoid H) (hcons : N.IsTypeConsistent vRel hRel)
    (f : (V → ℝ) → ℝ → (V → ℝ)) : Prop :=
  ∃ G : N.ScalarParamResponseFamily,
    N.IsParamScalarSymmetricResponse vRel hRel hcons G ∧
      N.IsSmoothParamScalarResponse G ∧ f = N.paramScalarField G
theorem isAdmissibleParamScalarField_def [Fintype H] (N : Hypernetwork V H) (vRel : Setoid V)
    (hRel : Setoid H) (hcons : N.IsTypeConsistent vRel hRel) (f : (V → ℝ) → ℝ → (V → ℝ)) :
    N.IsAdmissibleParamScalarField vRel hRel hcons f =
      ∃ G : N.ScalarParamResponseFamily,
        N.IsParamScalarSymmetricResponse vRel hRel hcons G ∧
          N.IsSmoothParamScalarResponse G ∧ f = N.paramScalarField G := by rfl
@[simp, grind =] theorem isAdmissibleParamScalarField_iff [Fintype H] {N : Hypernetwork V H}
    {vRel : Setoid V} {hRel : Setoid H} {hcons : N.IsTypeConsistent vRel hRel}
    {f : (V → ℝ) → ℝ → (V → ℝ)} :
    N.IsAdmissibleParamScalarField vRel hRel hcons f ↔
      ∃ G : N.ScalarParamResponseFamily,
        N.IsParamScalarSymmetricResponse vRel hRel hcons G ∧
          N.IsSmoothParamScalarResponse G ∧ f = N.paramScalarField G := by rfl

/-- Evaluating an admissible parametric scalar vector field at `lam : ℝ` yields an admissible
scalar vector field. -/
theorem IsAdmissibleParamScalarField.slice [Fintype H] {N : Hypernetwork V H} {vRel : Setoid V}
    {hRel : Setoid H} {hcons : N.IsTypeConsistent vRel hRel} {f : (V → ℝ) → ℝ → (V → ℝ)}
    (hf : N.IsAdmissibleParamScalarField vRel hRel hcons f) (lam : ℝ) :
    N.IsAdmissibleScalarField vRel hRel hcons (fun x ↦ f x lam) := by
  rcases hf with ⟨G, hsym, hsmooth, rfl⟩
  exact ⟨fun v U ↦ G v (U, lam), hsym lam, hsmooth.slice lam, rfl⟩

/-- Every admissible parametric scalar vector field on a finite hypernetwork is jointly
`ContDiff ℝ ∞` on `(V → ℝ) × ℝ`. -/
theorem IsAdmissibleParamScalarField.contDiff [Fintype V] [Fintype H] {N : Hypernetwork V H}
    {vRel : Setoid V} {hRel : Setoid H} {hcons : N.IsTypeConsistent vRel hRel}
    {f : (V → ℝ) → ℝ → (V → ℝ)} (hf : N.IsAdmissibleParamScalarField vRel hRel hcons f) :
    ContDiff ℝ ∞ (Function.uncurry f) := by
  rcases hf with ⟨G, _, hsmooth, rfl⟩; exact hsmooth.contDiff_paramScalarField

end Scalar

/-! ### Polysynchrony subspaces and robust synchrony -/

section Polysynchrony
variable {V H : Type*}

/-- Polysynchrony subspace $\mathrm{Syn}_P = \{x \in \mathbb{R}^V \mid v \sim_P w \implies
x_v = x_w\}$ determined by vertex partition `pRel : Setoid V`. -/
def polysynchronySubspace (V : Type*) (pRel : Setoid V) : Submodule ℝ (V → ℝ) where
  carrier := {x : V → ℝ | ∀ ⦃v w : V⦄, pRel v w → x v = x w}
  add_mem' hx hy _ _ hvw := by simp [hx hvw, hy hvw]
  zero_mem' _ _ _ := rfl
  smul_mem' c _ hx _ _ hvw := by simp [hx hvw]
@[simp, grind =] theorem mem_polysynchronySubspace_iff {pRel : Setoid V} {x : V → ℝ} :
    x ∈ polysynchronySubspace V pRel ↔ ∀ ⦃v w : V⦄, pRel v w → x v = x w := by rfl

/-- Robust synchrony of a partition `pRel` refining vertex types `vRel`: `pRel ≤ vRel` and
`polysynchronySubspace V pRel` is invariant under every smooth admissible scalar vector field. -/
def IsRobustSynchrony [Fintype H] (N : Hypernetwork V H) (vRel : Setoid V) (hRel : Setoid H)
    (hcons : N.IsTypeConsistent vRel hRel) (pRel : Setoid V) : Prop :=
  pRel ≤ vRel ∧
    ∀ f, N.IsAdmissibleScalarField vRel hRel hcons f →
      ∀ x ∈ polysynchronySubspace V pRel, f x ∈ polysynchronySubspace V pRel
theorem isRobustSynchrony_def [Fintype H] (N : Hypernetwork V H) (vRel : Setoid V)
    (hRel : Setoid H) (hcons : N.IsTypeConsistent vRel hRel) (pRel : Setoid V) :
    N.IsRobustSynchrony vRel hRel hcons pRel =
      (pRel ≤ vRel ∧
        ∀ f, N.IsAdmissibleScalarField vRel hRel hcons f →
          ∀ x ∈ polysynchronySubspace V pRel, f x ∈ polysynchronySubspace V pRel) := by rfl
@[simp, grind =] theorem isRobustSynchrony_iff [Fintype H] {N : Hypernetwork V H}
    {vRel : Setoid V} {hRel : Setoid H} {hcons : N.IsTypeConsistent vRel hRel}
    {pRel : Setoid V} :
    N.IsRobustSynchrony vRel hRel hcons pRel ↔
      pRel ≤ vRel ∧
        ∀ f, N.IsAdmissibleScalarField vRel hRel hcons f →
          ∀ x ∈ polysynchronySubspace V pRel, f x ∈ polysynchronySubspace V pRel := by rfl

/-- Any bijection-symmetric scalar response family preserves `polysynchronySubspace V pRel` under
balanced incoming-hyperedge bijections. -/
theorem scalarField_mem_polysynchronySubspace_of_incoming_equiv {N : Hypernetwork V H}
    {vRel : Setoid V} {hRel : Setoid H} {hcons : N.IsTypeConsistent vRel hRel} {pRel : Setoid V}
    (hpv : pRel ≤ vRel)
    (hbal : ∀ ⦃v w : V⦄, pRel v w →
      ∃ (α : N.IncomingEdge v ≃ N.IncomingEdge w) (hα : ∀ h, hRel h.1 (α h).1),
        ∀ (h : N.IncomingEdge v) (i : Fin (N.order h.1)),
          pRel (N.source h.1 i) (N.source (α h).1 (i.cast (hcons.order_eq (hα h)))))
    {F : N.ScalarResponseFamily} (hF : N.IsScalarSymmetricResponse vRel hRel hcons F)
    {x : V → ℝ} (hx : x ∈ polysynchronySubspace V pRel) :
    N.scalarField F x ∈ polysynchronySubspace V pRel := by
  rw [mem_polysynchronySubspace_iff] at hx ⊢
  intro v w hpvw; rcases hbal hpvw with ⟨α, hα, hsrc⟩
  rw [scalarField_apply, scalarField_apply, hF (hpv hpvw) α hα]
  congr 1; ext h i; exact hx (hsrc h i)

/-- Sufficient balanced-input criterion for robust synchrony of `pRel`. -/
theorem isRobustSynchrony_of_incoming_equiv [Fintype H] {N : Hypernetwork V H} {vRel : Setoid V}
    {hRel : Setoid H} {hcons : N.IsTypeConsistent vRel hRel} {pRel : Setoid V}
    (hpv : pRel ≤ vRel)
    (hbal : ∀ ⦃v w : V⦄, pRel v w →
      ∃ (α : N.IncomingEdge v ≃ N.IncomingEdge w) (hα : ∀ h, hRel h.1 (α h).1),
        ∀ (h : N.IncomingEdge v) (i : Fin (N.order h.1)),
          pRel (N.source h.1 i) (N.source (α h).1 (i.cast (hcons.order_eq (hα h))))) :
    N.IsRobustSynchrony vRel hRel hcons pRel := by
  refine ⟨hpv, ?_⟩; rintro f ⟨F, hsym, _, rfl⟩ x hx
  exact scalarField_mem_polysynchronySubspace_of_incoming_equiv hpv hbal hsym hx

end Polysynchrony
end Hypernetwork

end Papers.arxiv_2311_17186
