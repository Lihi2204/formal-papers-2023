module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Głowacki, Leon Loveridge, James
   Waldron, "Quantum Reference Frames on Finite Homogeneous Spaces", arXiv:2302.05354 (v1),
   https://arxiv.org/abs/2302.05354. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Star.UnitaryStarAlgAut
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Basic

import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import TauCeti.Analysis.InnerProductSpace.OperatorIdentities
import TauCeti.Analysis.InnerProductSpace.Trace.Free

/-!
# Preliminaries: Finite Homogeneous Spaces, Frame Representations, and Canonical PVM

This module formalizes Section 2, Subsection 2.1 (*Setup*) of
*Quantum Reference Frames on Finite Homogeneous Spaces* (`arXiv:2302.05354v1`) by Jan Głowacki,
Leon Loveridge, and James Waldron, under standard Lean axioms.

## Main declarations

* `l2Space`, `basisVec`, `constVec`, `orthonormal_basisVec`, `finrank_l2Space`:
  the finite-dimensional Hilbert space $L^2(X)$ modeled as `EuclideanSpace ℂ X`, its standard
  orthonormal indicator basis $\delta_x$, the constant function $\mathbf{1}$, and
  $\dim L^2(X) = |X|$.
* `stabilizer_smul_eq`, `cosetEquiv`, `cosetEquiv_smul`, `card_mul_stabilizer`,
  `stabilizer_self_eq_bot`:
  stabiliser conjugation $G_{g \cdot x} = g G_x g^{-1}$, the $G$-equivariant bijection
  $G / G_x \simeq X$, the orbit-stabiliser cardinality identity $|X| \cdot |G_x| = |G|$, and
  triviality of point stabilisers in the left regular action $X = G$.
* `frameRep`, `frameRep_basisVec`, `frameRep_constVec`, `star_frameRep`, `l2SpaceCosetEquiv`,
  `l2SpaceCosetEquiv_frameRep`:
  the unitary representation $U_R : G \to \mathcal{U}(B(L^2(X)))$ given by
  $(U_R(g) f)(x) = f(g^{-1} \cdot x)$ and its $G$-equivariant isometric identification with
  $L^2(G / G_x)$.
* `ketBra`, `pureProj`, `pureProj_eq_ketBra`, `trace_ketBra`, `trace_pureProj`,
  `conj_ketBra`, `conj_pureProj`:
  rank-one operators $|\varphi\rangle\langle\psi|$, orthogonal rank-one projections $P_\varphi$,
  their traces, and unitary conjugation identities.
* `canonicalProj`, `canonicalProjSet`, `canonicalPVM`, `canonicalProj_mul_canonicalProj`,
  `sum_canonicalProj`, `trace_canonicalProj`, `covariant_canonicalProj`:
  the canonical sharp observable $P_x = |\delta_x\rangle\langle\delta_x|$, its additive extension
  to subsets of $X$ bundled as a `TauCeti.ProjValMeasure`, orthogonality, resolution of the
  identity, unit trace, and $G$-covariance $U_R(g) P_x U_R(g)^* = P_{g \cdot x}$.
* `conjAction`, `invariantSubalgebra`, `isClosed_invariantSubalgebra`:
  the conjugation action of $G$ by $*$-automorphisms of $B(K)$ and the closed fixed-point
  $C^*$-subalgebra $B(K)^H$.

## Source correspondence

* `file.tex` (`arXiv:2302.05354v1`), Section 2.1 (*Setup*):
  `l2Space` through `isClosed_invariantSubalgebra`.
-/

@[expose] public section

open scoped ComplexConjugate ComplexOrder InnerProductSpace Pointwise

namespace Papers.arxiv_2302_05354

/-! ### Subsection 2.1: Setup, Homogeneous Spaces, and the Canonical PVM -/

section L2Space

/-- The Hilbert space `L²(X)` of complex-valued functions on a finite set `X`, modeled as
`EuclideanSpace ℂ X`. -/
@[nolint unusedArguments]
abbrev l2Space (X : Type*) [Fintype X] : Type _ := EuclideanSpace ℂ X

/-- The standard basis vector `δ_x ∈ L²(X)` taking value `1` at `x` and `0` elsewhere. -/
noncomputable def basisVec {X : Type*} [Fintype X] [DecidableEq X] (x : X) : l2Space X :=
  EuclideanSpace.single x 1

theorem basisVec_def {X : Type*} [Fintype X] [DecidableEq X] (x : X) :
    basisVec x = EuclideanSpace.single x 1 := rfl

@[simp]
theorem basisVec_apply {X : Type*} [Fintype X] [DecidableEq X] (x y : X) :
    basisVec x y = if y = x then 1 else 0 := by simp [basisVec, PiLp.single_apply]

@[simp]
theorem inner_basisVec_left {X : Type*} [Fintype X] [DecidableEq X] (x : X) (f : l2Space X) :
    ⟪basisVec x, f⟫_ℂ = f x := by simp [basisVec, EuclideanSpace.inner_single_left]

@[simp]
theorem inner_basisVec_right {X : Type*} [Fintype X] [DecidableEq X] (x : X) (f : l2Space X) :
    ⟪f, basisVec x⟫_ℂ = conj (f x) := by simp [basisVec, EuclideanSpace.inner_single_right]

/-- The indicator vectors `(δ_x)_{x ∈ X}` form an orthonormal family in `L²(X)`. -/
theorem orthonormal_basisVec (X : Type*) [Fintype X] [DecidableEq X] :
    Orthonormal ℂ (basisVec (X := X)) := by
  unfold basisVec
  exact EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := X)

@[simp]
theorem norm_basisVec {X : Type*} [Fintype X] [DecidableEq X] (x : X) : ‖basisVec x‖ = 1 :=
  (orthonormal_basisVec X).1 x

@[simp]
theorem basisVec_ne_zero {X : Type*} [Fintype X] [DecidableEq X] (x : X) : basisVec x ≠ 0 :=
  (orthonormal_basisVec X).ne_zero x

theorem basisVec_injective {X : Type*} [Fintype X] [DecidableEq X] :
    Function.Injective (basisVec (X := X)) := by
  intro x y h
  have h1 : basisVec x y = basisVec y y := by rw [h]
  by_cases hxy : y = x
  · exact hxy.symm
  · simp [basisVec_apply, hxy] at h1

/-- Every vector `f ∈ L²(X)` expands in the indicator basis `(δ_x)_{x ∈ X}`. -/
theorem sum_smul_basisVec {X : Type*} [Fintype X] [DecidableEq X] (f : l2Space X) :
    ∑ x : X, f x • basisVec x = f := by ext y; simp [Finset.sum_apply, basisVec_apply]

/-- The standard orthonormal basis `(δ_x)_{x ∈ X}` of `L²(X)`. -/
noncomputable def basisVecOrthonormalBasis (X : Type*) [Fintype X] :
    OrthonormalBasis X ℂ (l2Space X) :=
  EuclideanSpace.basisFun X ℂ

@[simp]
theorem basisVecOrthonormalBasis_apply {X : Type*} [Fintype X] [DecidableEq X] (x : X) :
    basisVecOrthonormalBasis X x = basisVec x := by
  simp [basisVecOrthonormalBasis, basisVec, EuclideanSpace.basisFun_apply]

/-- The constant function `𝟏 ∈ L²(X)` taking value `1` at every point of `X`. -/
def constVec (X : Type*) [Fintype X] : l2Space X := WithLp.toLp 2 (fun _ : X => (1 : ℂ))

theorem constVec_def (X : Type*) [Fintype X] :
    constVec X = WithLp.toLp 2 (fun _ : X => (1 : ℂ)) := rfl

@[simp]
theorem constVec_apply {X : Type*} [Fintype X] (x : X) : constVec X x = 1 := rfl

theorem inner_constVec_left {X : Type*} [Fintype X] (f : l2Space X) :
    ⟪constVec X, f⟫_ℂ = ∑ x : X, f x := by simp [PiLp.inner_apply, constVec]

theorem inner_constVec_right {X : Type*} [Fintype X] (f : l2Space X) :
    ⟪f, constVec X⟫_ℂ = ∑ x : X, conj (f x) := by simp [PiLp.inner_apply, constVec]

theorem norm_sq_constVec (X : Type*) [Fintype X] : ‖constVec X‖ ^ 2 = Fintype.card X := by
  rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp [constVec]

@[simp]
theorem norm_constVec (X : Type*) [Fintype X] : ‖constVec X‖ = Real.sqrt (Fintype.card X) := by
  rw [← norm_sq_constVec X, Real.sqrt_sq (norm_nonneg _)]

theorem constVec_ne_zero (X : Type*) [Fintype X] [Nonempty X] : constVec X ≠ 0 := by
  intro h
  have h1 : constVec X (Classical.arbitrary X) = 0 := by
    simpa using congr_fun (congr_arg WithLp.ofLp h) (Classical.arbitrary X)
  simp at h1

theorem constVec_eq_sum_basisVec (X : Type*) [Fintype X] [DecidableEq X] :
    constVec X = ∑ x : X, basisVec x := by simpa using (sum_smul_basisVec (constVec X)).symm

/-- The complex dimension of `L²(X)` equals the cardinality `|X|`. -/
theorem finrank_l2Space (X : Type*) [Fintype X] :
    Module.finrank ℂ (l2Space X) = Fintype.card X := by simp [l2Space, finrank_euclideanSpace]

end L2Space

section HomogeneousSpace

variable (G : Type*) {X : Type*} [Group G] [MulAction G X]

/-- Stabiliser conjugation on a left `G`-set: `G_{g • x} = g G_x g⁻¹`. -/
theorem stabilizer_smul_eq (g : G) (x : X) :
    MulAction.stabilizer G (g • x) =
      (MulAction.stabilizer G x).map (MulAut.conj g).toMonoidHom :=
  MulAction.stabilizer_smul_eq_stabilizer_map_conj g x

variable [MulAction.IsPretransitive G X]

/-- The canonical `G`-equivariant bijection `G / G_x ≃ X`, `g G_x ↦ g • x`, for a transitive
left `G`-action. -/
noncomputable def cosetEquiv (x : X) : (G ⧸ MulAction.stabilizer G x) ≃ X :=
  Equiv.ofBijective (MulAction.ofQuotientStabilizer G x)
    ⟨MulAction.injective_ofQuotientStabilizer G x, fun y =>
      let ⟨g, hg⟩ := MulAction.exists_smul_eq G x y
      ⟨QuotientGroup.mk g, hg⟩⟩

@[simp]
theorem cosetEquiv_mk (x : X) (g : G) : cosetEquiv G x (QuotientGroup.mk g) = g • x := rfl

/-- `cosetEquiv` intertwines the left `G`-actions on `G / G_x` and `X`. -/
theorem cosetEquiv_smul (x : X) (g : G) (q : G ⧸ MulAction.stabilizer G x) :
    cosetEquiv G x (g • q) = g • cosetEquiv G x q :=
  MulAction.ofQuotientStabilizer_smul G x g q

@[simp]
theorem cosetEquiv_symm_smul (x : X) (g : G) (y : X) :
    (cosetEquiv G x).symm (g • y) = g • (cosetEquiv G x).symm y := by
  apply (cosetEquiv G x).injective; simp [cosetEquiv_smul]

/-- Orbit-stabiliser cardinality formula `|X| * |G_x| = |G|` for a finite transitive `G`-set. -/
theorem card_mul_stabilizer [Fintype G] [Fintype X] (x : X)
    [Fintype (MulAction.stabilizer G x)] :
    Fintype.card X * Fintype.card (MulAction.stabilizer G x) = Fintype.card G := by
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (MulAction.stabilizer G x)
  have h2 : Nat.card (G ⧸ MulAction.stabilizer G x) = Nat.card X :=
    Nat.card_congr (cosetEquiv G x)
  rw [h2, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h1
  exact h1.symm

/-- For the left regular action of `G` on itself (`X = G`), the stabiliser of the identity
element `1 : G` is trivial (`⊥`). -/
theorem stabilizer_self_eq_bot : MulAction.stabilizer G (1 : G) = ⊥ := by
  ext g
  simp

end HomogeneousSpace

section FrameRepresentation

/-- The unitary representation `U_R : G →* unitary (L²(X) →L[ℂ] L²(X))` defined by
`(U_R(g) f)(x) = f(g⁻¹ • x)`. -/
noncomputable def frameRep {G X : Type*} [Group G] [MulAction G X] [Fintype X] :
    G →* unitary (l2Space X →L[ℂ] l2Space X) where
  toFun g := Unitary.linearIsometryEquiv.symm
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (MulAction.toPerm g))
  map_one' := by ext f x; simp
  map_mul' g h := by ext f x; simp [mul_smul]

theorem frameRep_def {G X : Type*} [Group G] [MulAction G X] [Fintype X] (g : G) :
    frameRep (X := X) g = Unitary.linearIsometryEquiv.symm
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (MulAction.toPerm g)) := rfl

@[simp]
theorem frameRep_apply {G X : Type*} [Group G] [MulAction G X] [Fintype X]
    (g : G) (f : l2Space X) (x : X) : (frameRep g).1 f x = f (g⁻¹ • x) := rfl

/-- `U_R(g)` permutes the standard basis vectors: `U_R(g) δ_x = δ_{g • x}`. -/
@[simp]
theorem frameRep_basisVec {G X : Type*} [Group G] [MulAction G X] [Fintype X] [DecidableEq X]
    (g : G) (x : X) : (frameRep g).1 (basisVec x) = basisVec (g • x) := by
  ext y; simp only [frameRep_apply, basisVec_apply]
  by_cases h : y = g • x
  · subst h; simp
  · have h' : g⁻¹ • y ≠ x := fun h0 => h (by rw [← h0, smul_inv_smul])
    simp [h, h']

/-- The constant vector `𝟏 ∈ L²(X)` is fixed by `U_R(g)` for all `g ∈ G`. -/
@[simp]
theorem frameRep_constVec {G X : Type*} [Group G] [MulAction G X] [Fintype X] (g : G) :
    (frameRep g).1 (constVec X) = constVec X := by ext x; rfl

/-- The adjoint of `U_R(g)` is `U_R(g⁻¹)`. -/
@[simp]
theorem star_frameRep {G X : Type*} [Group G] [MulAction G X] [Fintype X] (g : G) :
    star (frameRep (X := X) g).1 = (frameRep g⁻¹).1 := by
  change ((star (frameRep (X := X) g) : unitary (l2Space X →L[ℂ] l2Space X)) :
    l2Space X →L[ℂ] l2Space X) = (frameRep g⁻¹).1
  rw [Unitary.star_eq_inv, ← map_inv]

/-- The canonical unitary equivalence `L²(X) ≃ₗᵢ[ℂ] L²(G / G_x)` induced by `cosetEquiv`. -/
noncomputable def l2SpaceCosetEquiv (G : Type*) {X : Type*} [Group G] [MulAction G X]
    [MulAction.IsPretransitive G X] [Fintype X] (x : X)
    [Fintype (G ⧸ MulAction.stabilizer G x)] :
    l2Space X ≃ₗᵢ[ℂ] l2Space (G ⧸ MulAction.stabilizer G x) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (cosetEquiv G x).symm

@[simp]
theorem l2SpaceCosetEquiv_apply (G : Type*) {X : Type*} [Group G] [MulAction G X]
    [MulAction.IsPretransitive G X] [Fintype X] (x : X)
    [Fintype (G ⧸ MulAction.stabilizer G x)]
    (f : l2Space X) (q : G ⧸ MulAction.stabilizer G x) :
    l2SpaceCosetEquiv G x f q = f (cosetEquiv G x q) := rfl

@[simp]
theorem l2SpaceCosetEquiv_symm_apply (G : Type*) {X : Type*} [Group G] [MulAction G X]
    [MulAction.IsPretransitive G X] [Fintype X] (x : X)
    [Fintype (G ⧸ MulAction.stabilizer G x)]
    (f : l2Space (G ⧸ MulAction.stabilizer G x)) (y : X) :
    (l2SpaceCosetEquiv G x).symm f y = f ((cosetEquiv G x).symm y) := by
  simp [l2SpaceCosetEquiv]

/-- `l2SpaceCosetEquiv` intertwines the unitary representations `frameRep` on `L²(X)` and
`L²(G / G_x)`. -/
theorem l2SpaceCosetEquiv_frameRep (G : Type*) {X : Type*} [Group G] [MulAction G X]
    [MulAction.IsPretransitive G X] [Fintype X] (x : X)
    [Fintype (G ⧸ MulAction.stabilizer G x)] (g : G) (f : l2Space X) :
    l2SpaceCosetEquiv G x ((frameRep g).1 f) =
      (frameRep g).1 (l2SpaceCosetEquiv G x f) := by ext q; simp [cosetEquiv_smul]

end FrameRepresentation

section RankOneAndPureProj

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The Dirac rank-one operator `|φ⟩⟨ψ| : K →L[ℂ] K` sending `v` to `⟪ψ, v⟫_ℂ • φ`. -/
noncomputable def ketBra (φ ψ : K) : K →L[ℂ] K := InnerProductSpace.rankOne ℂ φ ψ

theorem ketBra_def (φ ψ : K) : ketBra φ ψ = InnerProductSpace.rankOne ℂ φ ψ := rfl

@[simp]
theorem ketBra_apply (φ ψ v : K) : ketBra φ ψ v = ⟪ψ, v⟫_ℂ • φ := by
  simp [ketBra, InnerProductSpace.rankOne_apply]

theorem ketBra_comp_ketBra (φ₁ ψ₁ φ₂ ψ₂ : K) :
    ketBra φ₁ ψ₁ ∘L ketBra φ₂ ψ₂ = ⟪ψ₁, φ₂⟫_ℂ • ketBra φ₁ ψ₂ := by
  ext v
  simp only [ContinuousLinearMap.comp_apply, ketBra_apply, smul_apply, inner_smul_right, mul_smul]
  rw [smul_comm]

theorem ketBra_mul_ketBra (φ₁ ψ₁ φ₂ ψ₂ : K) :
    ketBra φ₁ ψ₁ * ketBra φ₂ ψ₂ = ⟪ψ₁, φ₂⟫_ℂ • ketBra φ₁ ψ₂ :=
  ketBra_comp_ketBra φ₁ ψ₁ φ₂ ψ₂

@[simp]
theorem ketBra_smul_left (c : ℂ) (φ ψ : K) : ketBra (c • φ) ψ = c • ketBra φ ψ := by
  ext v; simp [ketBra_apply, smul_smul, mul_comm]

@[simp]
theorem ketBra_smul_right (c : ℂ) (φ ψ : K) : ketBra φ (c • ψ) = conj c • ketBra φ ψ := by
  ext v; simp [ketBra_apply, inner_smul_left, smul_smul]

@[simp]
theorem star_ketBra [CompleteSpace K] (φ ψ : K) : star (ketBra φ ψ) = ketBra ψ φ := by
  ext v; apply ext_inner_left ℂ; intro u
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  simp [ketBra_apply, inner_smul_left, inner_smul_right, inner_conj_symm, mul_comm]

/-- Trace of a rank-one operator: `tr(|φ⟩⟨ψ|) = ⟪ψ, φ⟫`. -/
@[simp]
theorem trace_ketBra [FiniteDimensional ℂ K] (φ ψ : K) :
    LinearMap.trace ℂ K (ketBra φ ψ).toLinearMap = ⟪ψ, φ⟫_ℂ := by
  simpa [ketBra] using (InnerProductSpace.trace_rankOne φ ψ)

/-- Trace of `T ∘L |φ⟩⟨ψ|`: `tr(T |φ⟩⟨ψ|) = ⟪ψ, T φ⟫`. -/
theorem trace_mul_ketBra [FiniteDimensional ℂ K] (T : K →L[ℂ] K) (φ ψ : K) :
    LinearMap.trace ℂ K (T ∘L ketBra φ ψ).toLinearMap = ⟪ψ, T φ⟫_ℂ := by
  rw [← ContinuousLinearMap.mul_def, ContinuousLinearMap.toLinearMap_mul, ketBra_def]
  exact InnerProductSpace.trace_mul_rankOne T φ ψ

/-- Unitary conjugation of a rank-one operator: `U |φ⟩⟨ψ| U* = |U φ⟩⟨U ψ|`. -/
theorem conj_ketBra [CompleteSpace K] (u : unitary (K →L[ℂ] K)) (φ ψ : K) :
    u.1 ∘L ketBra φ ψ ∘L star u.1 = ketBra (u.1 φ) (u.1 ψ) := by
  ext v
  have hadj : ⟪ψ, (star u.1) v⟫_ℂ = ⟪u.1 ψ, v⟫_ℂ := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  simp [ketBra_apply, hadj]

/-- The orthogonal rank-one projection `P_φ` onto the line `ℂ ∙ φ`. -/
noncomputable def pureProj (φ : K) : K →L[ℂ] K :=
  Submodule.starProjection (ℂ ∙ φ)

theorem pureProj_def (φ : K) :
    pureProj φ = Submodule.starProjection (ℂ ∙ φ) := by unfold pureProj; rfl

theorem pureProj_apply (φ v : K) :
    pureProj φ v = (⟪φ, v⟫_ℂ / ((‖φ‖ ^ 2 : ℝ) : ℂ)) • φ :=
  Submodule.starProjection_singleton ℂ v

theorem pureProj_eq_smul_ketBra (φ : K) :
    pureProj φ = (((‖φ‖ ^ 2 : ℝ) : ℂ)⁻¹) • ketBra φ φ := by
  ext v; rw [pureProj_apply, smul_apply, ketBra_apply, smul_smul, div_eq_inv_mul]

/-- For a unit vector `φ` (`‖φ‖ = 1`), `P_φ = |φ⟩⟨φ|`. -/
theorem pureProj_eq_ketBra {φ : K} (hφ : ‖φ‖ = 1) :
    pureProj φ = ketBra φ φ := by rw [pureProj_eq_smul_ketBra, hφ]; simp

theorem isStarProjection_pureProj [CompleteSpace K] (φ : K) : IsStarProjection (pureProj φ) :=
  isStarProjection_starProjection

theorem isSelfAdjoint_pureProj [CompleteSpace K] (φ : K) : IsSelfAdjoint (pureProj φ) :=
  (isStarProjection_pureProj φ).isSelfAdjoint

theorem isPositive_pureProj [CompleteSpace K] (φ : K) : (pureProj φ).IsPositive :=
  .of_isStarProjection (isStarProjection_pureProj φ)

theorem pureProj_nonneg [CompleteSpace K] (φ : K) : 0 ≤ pureProj φ :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr (isPositive_pureProj φ)

@[simp]
theorem pureProj_idem [CompleteSpace K] (φ : K) : pureProj φ * pureProj φ = pureProj φ :=
  (isStarProjection_pureProj φ).isIdempotentElem

@[simp]
theorem pureProj_apply_self (φ : K) : pureProj φ φ = φ :=
  Submodule.starProjection_eq_self_iff.mpr (Submodule.mem_span_singleton_self φ)

@[simp]
theorem pureProj_smul {φ : K} {c : ℂ} (hc : c ≠ 0) :
    pureProj (c • φ) = pureProj φ := by
  simp only [pureProj, Submodule.span_singleton_smul_eq hc.isUnit]

/-- Trace of a nonzero rank-one projection: `tr(P_φ) = 1` for `φ ≠ 0`. -/
@[simp]
theorem trace_pureProj [FiniteDimensional ℂ K] {φ : K} (hφ : φ ≠ 0) :
    LinearMap.trace ℂ K (pureProj φ).toLinearMap = 1 := by
  rw [pureProj_eq_smul_ketBra, ContinuousLinearMap.toLinearMap_smul, map_smul, trace_ketBra,
    inner_self_eq_norm_sq_to_K, smul_eq_mul, Complex.ofReal_pow]
  exact inv_mul_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hφ)))

theorem trace_mul_pureProj [FiniteDimensional ℂ K]
    (T : K →L[ℂ] K) {φ : K} (hφ : ‖φ‖ = 1) :
    LinearMap.trace ℂ K (T ∘L pureProj φ).toLinearMap = ⟪φ, T φ⟫_ℂ := by
  rw [pureProj_eq_ketBra hφ, trace_mul_ketBra]

/-- Unitary conjugation of a rank-one projection: `U P_φ U* = P_{U φ}`. -/
theorem conj_pureProj [CompleteSpace K] (u : unitary (K →L[ℂ] K)) (φ : K) :
    u.1 ∘L pureProj φ ∘L star u.1 = pureProj (u.1 φ) := by
  rw [pureProj_eq_smul_ketBra, pureProj_eq_smul_ketBra, ← conj_ketBra u φ φ,
    Unitary.norm_map u φ]
  ext v; simp

end RankOneAndPureProj

section CanonicalPVM

variable {X : Type*} [Fintype X]

/-- The canonical rank-one projection `P_x = |δ_x⟩⟨δ_x|` on `L²(X)` for `x ∈ X`. -/
noncomputable def canonicalProj [DecidableEq X] (x : X) : l2Space X →L[ℂ] l2Space X :=
  pureProj (basisVec x)

theorem canonicalProj_def [DecidableEq X] (x : X) :
    canonicalProj x = pureProj (basisVec x) := by unfold canonicalProj; rfl

theorem canonicalProj_eq_ketBra [DecidableEq X] (x : X) :
    canonicalProj x = ketBra (basisVec x) (basisVec x) :=
  pureProj_eq_ketBra (norm_basisVec x)

@[simp]
theorem canonicalProj_apply [DecidableEq X] (x : X) (f : l2Space X) :
    canonicalProj x f = f x • basisVec x := by
  rw [canonicalProj_eq_ketBra, ketBra_apply, inner_basisVec_left]

theorem canonicalProj_apply_apply [DecidableEq X] (x y : X) (f : l2Space X) :
    canonicalProj x f y = if y = x then f x else 0 := by
  simp [canonicalProj_apply, basisVec_apply]

/-- Mutual orthogonality and idempotence of the canonical projections:
`P_x P_y = δ_{x, y} P_x`. -/
theorem canonicalProj_mul_canonicalProj [DecidableEq X] (x y : X) :
    canonicalProj x * canonicalProj y = if x = y then canonicalProj x else 0 := by
  rw [canonicalProj_eq_ketBra x, canonicalProj_eq_ketBra y, ketBra_mul_ketBra,
    inner_basisVec_left, basisVec_apply]
  split_ifs with hxy
  · subst hxy; exact one_smul ℂ _
  · simp

theorem canonicalProj_mul_of_ne [DecidableEq X] {x y : X} (h : x ≠ y) :
    canonicalProj x * canonicalProj y = 0 := by simp [canonicalProj_mul_canonicalProj, h]

@[simp]
theorem canonicalProj_idem [DecidableEq X] (x : X) :
    canonicalProj x * canonicalProj x = canonicalProj x := pureProj_idem (basisVec x)

variable (X) in
/-- Resolution of the identity for the canonical PVM: `∑_{x ∈ X} P_x = 1`. -/
@[simp]
theorem sum_canonicalProj [DecidableEq X] :
    ∑ x : X, canonicalProj x = 1 := by ext f y; simp [canonicalProj_apply, sum_smul_basisVec]

/-- Each canonical projection `P_x` has unit trace. -/
@[simp]
theorem trace_canonicalProj [DecidableEq X] (x : X) :
    LinearMap.trace ℂ (l2Space X) (canonicalProj x).toLinearMap = 1 :=
  trace_pureProj (basisVec_ne_zero x)

/-- `G`-covariance of the canonical projections: `U_R(g) P_x U_R(g)* = P_{g • x}`. -/
theorem covariant_canonicalProj [DecidableEq X] {G : Type*} [Group G] [MulAction G X]
    (g : G) (x : X) :
    (frameRep g).1 ∘L canonicalProj x ∘L star (frameRep g).1 = canonicalProj (g • x) := by
  rw [canonicalProj_def, conj_pureProj, frameRep_basisVec, canonicalProj_def]

/-- Additive extension of the canonical PVM to arbitrary subsets `S ⊆ X`, acting as indicator
multiplication `f ↦ 𝟏_S · f`. -/
noncomputable def canonicalProjSet (S : Set X) : l2Space X →L[ℂ] l2Space X :=
  LinearMap.mkContinuous
    { toFun := fun f => WithLp.toLp 2 (S.indicator (WithLp.ofLp f))
      map_add' := fun f g => by ext y; by_cases hy : y ∈ S <;> simp [hy]
      map_smul' := fun c f => by ext y; by_cases hy : y ∈ S <;> simp [hy] }
    1
    fun f => by
      rw [one_mul, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun y _ => ?_)
      by_cases hy : y ∈ S <;> simp [hy]

@[simp]
theorem canonicalProjSet_apply (S : Set X) (f : l2Space X) (y : X) :
    canonicalProjSet S f y = S.indicator (WithLp.ofLp f) y := by unfold canonicalProjSet; rfl

@[simp]
theorem canonicalProjSet_empty : canonicalProjSet (∅ : Set X) = 0 := by ext f y; simp

@[simp]
theorem canonicalProjSet_univ : canonicalProjSet (Set.univ : Set X) = 1 := by ext f y; simp

@[simp]
theorem canonicalProjSet_singleton [DecidableEq X] (x : X) :
    canonicalProjSet ({x} : Set X) = canonicalProj x := by
  ext f y
  rw [canonicalProjSet_apply, canonicalProj_apply_apply]
  by_cases h : y = x
  · subst h; simp
  · simp [h]

theorem canonicalProjSet_apply_of_mem {S : Set X} {y : X} (hy : y ∈ S) (f : l2Space X) :
    canonicalProjSet S f y = f y := Set.indicator_of_mem hy _

theorem canonicalProjSet_apply_of_notMem {S : Set X} {y : X} (hy : y ∉ S) (f : l2Space X) :
    canonicalProjSet S f y = 0 := Set.indicator_of_notMem hy _

theorem canonicalProjSet_inter (S T : Set X) :
    canonicalProjSet S * canonicalProjSet T = canonicalProjSet (S ∩ T) := by
  ext f y
  change S.indicator (T.indicator (WithLp.ofLp f)) y = (S ∩ T).indicator (WithLp.ofLp f) y
  exact congr_fun (Set.indicator_indicator S T (WithLp.ofLp f)) y

theorem canonicalProjSet_union {S T : Set X} (h : Disjoint S T) :
    canonicalProjSet (S ∪ T) = canonicalProjSet S + canonicalProjSet T := by
  ext f y
  change (S ∪ T).indicator (WithLp.ofLp f) y =
    S.indicator (WithLp.ofLp f) y + T.indicator (WithLp.ofLp f) y
  exact congr_fun (Set.indicator_union_of_disjoint h (WithLp.ofLp f)) y

theorem canonicalProjSet_eq_sum [DecidableEq X] (S : Set X) :
    canonicalProjSet S = by classical exact ∑ x ∈ Finset.univ.filter (· ∈ S), canonicalProj x := by
  classical
  ext f y
  simp only [canonicalProjSet_apply, sum_apply, WithLp.ofLp_sum, Finset.sum_apply,
    canonicalProj_apply_apply]
  by_cases hy : y ∈ S
  · rw [Set.indicator_of_mem hy, Finset.sum_eq_single y]
    · simp
    · intro b _ hby; simp [Ne.symm hby]
    · intro hy'; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩) hy'
  · rw [Set.indicator_of_notMem hy]
    refine (Finset.sum_eq_zero fun b hb => ?_).symm
    have hby : y ≠ b := fun h => hy (h ▸ (Finset.mem_filter.mp hb).2)
    simp [hby]

theorem covariant_canonicalProjSet {G : Type*} [Group G] [MulAction G X] (g : G) (S : Set X) :
    (frameRep g).1 ∘L canonicalProjSet S ∘L star (frameRep g).1 = canonicalProjSet (g • S) := by
  ext f y
  simp only [ContinuousLinearMap.comp_apply, star_frameRep, frameRep_apply,
    canonicalProjSet_apply]
  by_cases hy : g⁻¹ • y ∈ S
  · have hgy : y ∈ g • S := ⟨g⁻¹ • y, hy, smul_inv_smul g y⟩
    rw [Set.indicator_of_mem hy, Set.indicator_of_mem hgy]
    simp only [frameRep_apply, inv_inv, smul_inv_smul]
  · have hgy : y ∉ g • S := by rintro ⟨z, hz, rfl⟩; exact hy (by simpa using hz)
    rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hgy]

/-- Diagonal scalar measure `f ↦ ∑_x ‖f(x)‖² δ_x` for the canonical PVM on `L²(X)`. -/
noncomputable def canonicalDiag [MeasurableSpace X] (f : l2Space X) :
    MeasureTheory.Measure X :=
  MeasureTheory.Measure.sum
    (fun x : X => ENNReal.ofReal (‖f x‖ ^ 2) • MeasureTheory.Measure.dirac x)

private lemma canonicalDiag_apply [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (f : l2Space X) (B : Set X) :
    canonicalDiag f B =
      by classical exact ∑ x ∈ Finset.univ.filter (· ∈ B), ENNReal.ofReal (‖f x‖ ^ 2) := by
  classical
  have hterm : ∀ x : X,
      (ENNReal.ofReal (‖f x‖ ^ 2) • MeasureTheory.Measure.dirac x) B =
        if x ∈ B then ENNReal.ofReal (‖f x‖ ^ 2) else 0 := by
    intro x
    by_cases hx : x ∈ B
    · simp [MeasureTheory.Measure.dirac_apply' x MeasurableSet.of_discrete, hx]
    · simp [MeasureTheory.Measure.dirac_apply' x MeasurableSet.of_discrete, hx]
  simp only [canonicalDiag, MeasureTheory.Measure.sum_apply _ MeasurableSet.of_discrete,
    tsum_fintype, hterm, ← Finset.sum_filter]

/-- The canonical projection-valued measure `P` on a discrete measurable space `(X, 𝓕)` acting in
`L²(X)`. -/
noncomputable def canonicalPVMOfDiscrete [MeasurableSpace X] [DiscreteMeasurableSpace X] :
    TauCeti.ProjValMeasure X (l2Space X) where
  proj B _ := canonicalProjSet B
  diag := canonicalDiag
  diag_finite f := by
    classical
    refine ⟨?_⟩
    rw [canonicalDiag_apply]
    exact ENNReal.sum_lt_top.mpr fun x _ => ENNReal.ofReal_lt_top
  inner_proj B _ f := by
    classical
    rw [canonicalDiag_apply, ENNReal.toReal_sum (fun x _ => ENNReal.ofReal_ne_top)]
    simp only [ENNReal.toReal_ofReal (sq_nonneg _), Complex.ofReal_sum]
    have hinner : ⟪f, canonicalProjSet B f⟫_ℂ =
        ∑ x ∈ Finset.univ.filter (· ∈ B), ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
      simp only [PiLp.inner_apply, canonicalProjSet_apply]
      have hterm : ∀ x : X, ⟪f x, B.indicator (WithLp.ofLp f) x⟫_ℂ =
          if x ∈ B then ((‖f x‖ ^ 2 : ℝ) : ℂ) else 0 := by
        intro x
        by_cases hx : x ∈ B
        · simp [hx]
        · simp [hx]
      simp_rw [hterm, ← Finset.sum_filter]
    exact hinner
  proj_univ := canonicalProjSet_univ
  proj_inter B₁ B₂ _ _ := canonicalProjSet_inter B₁ B₂

/-- The canonical projection-valued measure `P` on `(X, ⊤)` acting in `L²(X)`. -/
noncomputable def canonicalPVM :
    @TauCeti.ProjValMeasure X ⊤ (l2Space X) _ _ _ :=
  @canonicalPVMOfDiscrete X _ ⊤ inferInstance

@[simp]
theorem canonicalPVM_proj (B : Set X) (hB : @MeasurableSet X (⊤ : MeasurableSpace X) B) :
    @TauCeti.ProjValMeasure.proj X ⊤ (l2Space X) _ _ _ (canonicalPVM (X := X)) B hB =
      canonicalProjSet B := rfl

theorem canonicalPVM_proj_singleton [DecidableEq X] (x : X) :
    @TauCeti.ProjValMeasure.proj X ⊤ (l2Space X) _ _ _ (canonicalPVM (X := X)) {x} trivial =
      canonicalProj x :=
  canonicalProjSet_singleton x

end CanonicalPVM

section ConjActionAndInvariants

variable {G K : Type*} [Group G] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The conjugation action of `G` by `⋆`-automorphisms of `B(K)` induced by a unitary
representation `U : G →* unitary (K →L[ℂ] K)`. -/
noncomputable def conjAction (U : G →* unitary (K →L[ℂ] K)) :
    G →* ((K →L[ℂ] K) ≃⋆ₐ[ℂ] (K →L[ℂ] K)) :=
  (Unitary.conjStarAlgAut ℂ (K →L[ℂ] K)).comp U

theorem conjAction_def (U : G →* unitary (K →L[ℂ] K)) :
    conjAction U = (Unitary.conjStarAlgAut ℂ (K →L[ℂ] K)).comp U := by unfold conjAction; rfl

@[simp]
theorem conjAction_apply (U : G →* unitary (K →L[ℂ] K)) (g : G) (A : K →L[ℂ] K) :
    conjAction U g A = (U g).1 * A * star (U g).1 := by unfold conjAction; rfl

theorem conjAction_apply_comp (U : G →* unitary (K →L[ℂ] K)) (g : G) (A : K →L[ℂ] K) :
    conjAction U g A = (U g).1 ∘L A ∘L star (U g).1 := by unfold conjAction; rfl

/-- The fixed-point `⋆`-subalgebra `B(K)^H` of operators invariant under `conjAction U h` for all
`h ∈ H`. -/
noncomputable def invariantSubalgebra (U : G →* unitary (K →L[ℂ] K)) (H : Subgroup G) :
    StarSubalgebra ℂ (K →L[ℂ] K) where
  carrier := { A | ∀ h ∈ H, conjAction U h A = A }
  mul_mem' {A B} hA hB h hh := by rw [map_mul, hA h hh, hB h hh]
  one_mem' _ _ := map_one _
  add_mem' {A B} hA hB h hh := by rw [map_add, hA h hh, hB h hh]
  zero_mem' _ _ := map_zero _
  algebraMap_mem' c _ _ := by rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one]
  star_mem' {A} hA h hh := by rw [map_star, hA h hh]

@[simp]
theorem mem_invariantSubalgebra_iff {U : G →* unitary (K →L[ℂ] K)} {H : Subgroup G}
    {A : K →L[ℂ] K} :
    A ∈ invariantSubalgebra U H ↔ ∀ h ∈ H, conjAction U h A = A := Iff.rfl

theorem mem_invariantSubalgebra_iff_commute {U : G →* unitary (K →L[ℂ] K)} {H : Subgroup G}
    {A : K →L[ℂ] K} :
    A ∈ invariantSubalgebra U H ↔ ∀ h ∈ H, Commute (U h).1 A := by
  simp only [mem_invariantSubalgebra_iff, conjAction_apply, Commute, SemiconjBy]
  refine forall₂_congr fun h _ => ⟨fun hconj => ?_, fun hcomm => ?_⟩
  · calc
      (U h).1 * A = (U h).1 * A * (star (U h).1 * (U h).1) := by
        rw [Unitary.coe_star_mul_self, mul_one]
      _ = ((U h).1 * A * star (U h).1) * (U h).1 := by simp only [mul_assoc]
      _ = A * (U h).1 := by rw [hconj]
  · calc
      (U h).1 * A * star (U h).1 = A * (U h).1 * star (U h).1 := by rw [hcomm]
      _ = A * ((U h).1 * star (U h).1) := by simp only [mul_assoc]
      _ = A := by rw [← Unitary.coe_star, Unitary.coe_mul_star_self, mul_one]

/-- `invariantSubalgebra U H` is norm-closed in `B(K)`, hence automatically a `CStarAlgebra` via
`StarSubalgebra.cstarAlgebra`. -/
instance isClosed_invariantSubalgebra (U : G →* unitary (K →L[ℂ] K)) (H : Subgroup G) :
    IsClosed (invariantSubalgebra U H : Set (K →L[ℂ] K)) := by
  have hset : (invariantSubalgebra U H : Set (K →L[ℂ] K)) =
      ⋂ h : H, { A : K →L[ℂ] K | (U h.1).1 * A * star (U h.1).1 = A } := by
    ext A; simp [Set.mem_iInter, mem_invariantSubalgebra_iff]
  rw [hset]
  refine isClosed_iInter fun h => isClosed_eq ?_ continuous_id
  exact ((continuous_const.mul continuous_id).mul continuous_const)

end ConjActionAndInvariants


end Papers.arxiv_2302_05354
