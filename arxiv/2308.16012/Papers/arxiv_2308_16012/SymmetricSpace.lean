module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans Munthe-Kaas, "Geometric integration on
   symmetric spaces", arXiv:2308.16012 (v1), https://arxiv.org/abs/2308.16012. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.NhdsWithin
public import PaperLib.Algebra.Lie.YangBaxter

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Symmetric Spaces, Quadratic Representation, Geodesics, and Lie Triple Systems

This module formalizes Section 2.2 of Hans Munthe-Kaas, *Geometric integration on symmetric spaces*
(`arXiv:2308.16012v1`):

1. **Symmetric spaces and symmetries (Definition 2.1)**: `SymmetricSpace`, symmetries
   $\sigma_x(y) = x \cdot y$, `SymAut M` ($\mathrm{Aut}(\mathcal{M})$), and the normal subgroup of
   displacements $G(\mathcal{M}) \trianglelefteq \mathrm{Aut}(\mathcal{M})$ (`displacementGroup`).
2. **Pointed symmetric spaces and the quadratic representation**: `PointedSymmetricSpace`,
   $Q_x = \sigma_x \sigma_o \in G(\mathcal{M})$, the homomorphism property
   $Q_{x \cdot y} = Q_x Q_y^{-1} Q_x$, and the real line $(\mathbb{R}, \cdot, 0)$ with
   $s \cdot t = 2s - t$.
3. **Infinitesimal generator, geodesic exponential, and Proposition 2.3**: $\xi_V(y)$,
   `GeodesicExpModel`, uniqueness of $\mathrm{Exp}$ as a pointed symmetric space homomorphism
   $(\mathbb{R}, \cdot, 0) \to (\mathcal{M}, \cdot, o)$ with derivative $V$ at $0$, and
   $\mathrm{Exp}(V) = Q_{\mathrm{Exp}(\frac{1}{2} V)} o$.
4. **Parallel transport, canonical connection, and Lie triple systems (Definitions 2.3–2.5)**:
   $\Gamma_V W = TQ_{\mathrm{Exp}(\frac{1}{2} V)}(W)$, the canonical torsion-free connection
   $\nabla_F G(o) = \left.\frac{d}{dt}\right|_{t=0} \Gamma_{tF(o)}^{-1} G(\mathrm{Exp}(tF(o)))$,
   the triple bracket $[V, W, Z] = [[\xi_V, \xi_W]_J, \xi_Z]_J(o)$, `adSq`, and the Lie triple
   system axioms (`LinearMap.IsLieTripleSystem`).
-/

@[expose] public section

namespace Papers.arxiv_2308_16012

/-! ### 1. Symmetric Spaces, Symmetries, Automorphisms, and Displacement Group (Definition 2.1) -/

/-- Definition 2.1 (`def:symspace`): A symmetric space is a topological space `M` equipped with a
binary symmetric product `symMul` satisfying idempotence `x ⋆ x = x`, left involutivity
`x ⋆ (x ⋆ y) = y`, left self-distributivity `x ⋆ (y ⋆ z) = (x ⋆ y) ⋆ (x ⋆ z)`, and having each `x`
as an isolated fixed point of `y ↦ x ⋆ y`. -/
class SymmetricSpace (M : Type*) [TopologicalSpace M] where
  /-- The symmetric product `x · y` on `M`. -/
  symMul : M → M → M
  /-- Idempotence: `x · x = x`. -/
  symMul_self : ∀ x : M, symMul x x = x
  /-- Left involutivity: `x · (x · y) = y`. -/
  symMul_left_involutive : ∀ x y : M, symMul x (symMul x y) = y
  /-- Left self-distributivity: `x · (y · z) = (x · y) · (x · z)`. -/
  symMul_left_distrib : ∀ x y z : M, symMul x (symMul y z) = symMul (symMul x y) (symMul x z)
  /-- Isolated fixed point: every `x` has a neighborhood `U` where `x · y = y` implies `y = x`. -/
  exists_nhds_eq_of_symMul_eq : ∀ x : M, ∃ U ∈ nhds x, ∀ y ∈ U, symMul x y = y → y = x

/-- Scoped infix notation `x ⋆ y` for the symmetric product `SymmetricSpace.symMul x y`. -/
scoped infixl:70 " ⋆ " => SymmetricSpace.symMul

section SymmetricSpaceBasic

variable {M : Type*} [TopologicalSpace M] [SymmetricSpace M]

/-- The symmetry $\sigma_x : \mathcal{M} \to \mathcal{M}$ around `x`, defined by
$\sigma_x(y) = x \cdot y$. -/
noncomputable def symmetry (x : M) : M ≃ M where
  toFun y := x ⋆ y
  invFun y := x ⋆ y
  left_inv y := SymmetricSpace.symMul_left_involutive x y
  right_inv y := SymmetricSpace.symMul_left_involutive x y

@[simp] theorem symmetry_apply (x y : M) : symmetry x y = x ⋆ y := rfl

@[simp] theorem symmetry_symm (x : M) : (symmetry x).symm = symmetry x := rfl

theorem symmetry_self (x : M) : symmetry x x = x :=
  SymmetricSpace.symMul_self x

theorem symmetry_involutive (x y : M) : symmetry x (symmetry x y) = y :=
  SymmetricSpace.symMul_left_involutive x y

/-- A map `τ : M → M` is a symmetric space endomorphism if `τ (x ⋆ y) = τ x ⋆ τ y`. -/
def IsSymHom {N : Type*} [TopologicalSpace N] [SymmetricSpace N] (τ : M → N) : Prop :=
  ∀ x y : M, τ (x ⋆ y) = τ x ⋆ τ y

end SymmetricSpaceBasic

/-- The group $\mathrm{Aut}(\mathcal{M})$ of bijective symmetric space automorphisms of `M`. -/
structure SymAut (M : Type*) [TopologicalSpace M] [SymmetricSpace M] where
  /-- Underlying bijection `M ≃ M`. -/
  toEquiv : M ≃ M
  /-- Preservation of the symmetric product `x ⋆ y`. -/
  map_symMul' : ∀ x y : M, toEquiv (x ⋆ y) = toEquiv x ⋆ toEquiv y

section SymmetricSpaceBasic

variable {M : Type*} [TopologicalSpace M] [SymmetricSpace M]

instance : CoeFun (SymAut M) (fun _ ↦ M → M) where
  coe τ := τ.toEquiv

@[ext] theorem SymAut.ext {τ₁ τ₂ : SymAut M} (h : ∀ x : M, τ₁ x = τ₂ x) : τ₁ = τ₂ := by
  cases τ₁ with
  | mk e₁ m₁ =>
    cases τ₂ with
    | mk e₂ m₂ =>
      have he : e₁ = e₂ := Equiv.ext h
      subst he
      rfl

theorem SymAut.map_symMul (τ : SymAut M) (x y : M) : τ (x ⋆ y) = τ x ⋆ τ y :=
  τ.map_symMul' x y

instance : Group (SymAut M) where
  mul τ₁ τ₂ :=
    { toEquiv := τ₂.toEquiv.trans τ₁.toEquiv
      map_symMul' := fun x y ↦ by
        simp only [Equiv.trans_apply]
        exact (τ₂.map_symMul x y).symm ▸ τ₁.map_symMul (τ₂ x) (τ₂ y) }
  one :=
    { toEquiv := Equiv.refl M
      map_symMul' := fun _ _ ↦ rfl }
  inv τ :=
    { toEquiv := τ.toEquiv.symm
      map_symMul' := fun x y ↦ by
        apply τ.toEquiv.injective
        simp only [Equiv.apply_symm_apply]
        rw [τ.map_symMul]
        simp only [Equiv.apply_symm_apply] }
  mul_assoc _ _ _ := SymAut.ext fun _ ↦ rfl
  one_mul _ := SymAut.ext fun _ ↦ rfl
  mul_one _ := SymAut.ext fun _ ↦ rfl
  inv_mul_cancel τ := SymAut.ext fun x ↦ τ.toEquiv.symm_apply_apply x

@[simp] theorem SymAut.one_apply (x : M) : (1 : SymAut M) x = x := rfl

@[simp] theorem SymAut.mul_apply (τ₁ τ₂ : SymAut M) (x : M) : (τ₁ * τ₂) x = τ₁ (τ₂ x) := rfl

@[simp] theorem SymAut.inv_apply (τ : SymAut M) (x : M) : (τ⁻¹) x = τ.toEquiv.symm x := rfl

theorem SymAut.apply_inv_apply (τ : SymAut M) (x : M) : τ (τ⁻¹ x) = x :=
  τ.toEquiv.apply_symm_apply x

theorem SymAut.inv_apply_apply (τ : SymAut M) (x : M) : τ⁻¹ (τ x) = x :=
  τ.toEquiv.symm_apply_apply x

/-- Each symmetry $\sigma_x$ is an involutive element of $\mathrm{Aut}(\mathcal{M})$. -/
noncomputable def symmetryAut (x : M) : SymAut M where
  toEquiv := symmetry x
  map_symMul' y z := SymmetricSpace.symMul_left_distrib x y z

@[simp] theorem symmetryAut_apply (x y : M) : symmetryAut x y = x ⋆ y := rfl

@[simp] theorem symmetryAut_mul_self (x : M) : symmetryAut x * symmetryAut x = 1 :=
  SymAut.ext fun y ↦ SymmetricSpace.symMul_left_involutive x y

@[simp] theorem symmetryAut_inv (x : M) : (symmetryAut x)⁻¹ = symmetryAut x :=
  inv_eq_of_mul_eq_one_right (symmetryAut_mul_self x)

/-- Conjugation of symmetries: $\sigma_{x \cdot y} = \sigma_x \sigma_y \sigma_x$. -/
theorem symmetryAut_symMul (x y : M) :
    symmetryAut (x ⋆ y) = symmetryAut x * symmetryAut y * symmetryAut x := by
  ext z
  simp only [SymAut.mul_apply, symmetryAut_apply]
  have h1 := SymmetricSpace.symMul_left_distrib x y (x ⋆ z)
  rw [SymmetricSpace.symMul_left_involutive x z] at h1
  exact h1.symm

/-- Equivariance of symmetries under automorphisms: $\tau \sigma_x \tau^{-1} = \sigma_{\tau(x)}$. -/
theorem symAut_conj_symmetryAut (τ : SymAut M) (x : M) :
    τ * symmetryAut x * τ⁻¹ = symmetryAut (τ x) := by
  ext y
  change τ (x ⋆ τ⁻¹ y) = τ x ⋆ y
  rw [τ.map_symMul, SymAut.apply_inv_apply]

end SymmetricSpaceBasic

/-- The group of displacements $G(\mathcal{M}) \le \mathrm{Aut}(\mathcal{M})$, generated by all
products $\sigma_x \sigma_y$ of two reflections. -/
def displacementGroup (M : Type*) [TopologicalSpace M] [SymmetricSpace M] : Subgroup (SymAut M) :=
  Subgroup.closure { g : SymAut M | ∃ x y : M, g = symmetryAut x * symmetryAut y }

section SymmetricSpaceBasic

variable {M : Type*} [TopologicalSpace M] [SymmetricSpace M]

theorem symmetryAut_mul_mem_displacementGroup (x y : M) :
    symmetryAut x * symmetryAut y ∈ displacementGroup M :=
  Subgroup.subset_closure ⟨x, y, rfl⟩

/-- The displacement group $G(\mathcal{M})$ is a normal subgroup of $\mathrm{Aut}(\mathcal{M})$. -/
instance displacementGroup_normal : (displacementGroup M).Normal where
  conj_mem g hg τ := by
    refine Subgroup.closure_induction
      (p := fun h _ ↦ τ * h * τ⁻¹ ∈ displacementGroup M) ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨x, y, rfl⟩
      have hconj : τ * (symmetryAut x * symmetryAut y) * τ⁻¹ =
          symmetryAut (τ x) * symmetryAut (τ y) := by
        calc τ * (symmetryAut x * symmetryAut y) * τ⁻¹
            = (τ * symmetryAut x * τ⁻¹) * (τ * symmetryAut y * τ⁻¹) := by group
          _ = symmetryAut (τ x) * symmetryAut (τ y) := by
            rw [symAut_conj_symmetryAut, symAut_conj_symmetryAut]
      rw [hconj]
      exact symmetryAut_mul_mem_displacementGroup (τ x) (τ y)
    · simp
    · intro a b _ _ ha hb
      have hmul : τ * (a * b) * τ⁻¹ = (τ * a * τ⁻¹) * (τ * b * τ⁻¹) := by group
      rw [hmul]
      exact Subgroup.mul_mem _ ha hb
    · intro a _ ha
      have hinv : τ * a⁻¹ * τ⁻¹ = (τ * a * τ⁻¹)⁻¹ := by group
      rw [hinv]
      exact Subgroup.inv_mem _ ha

end SymmetricSpaceBasic

/-! ### 2. Pointed Symmetric Spaces and the Quadratic Representation -/

/-- A pointed symmetric space $(\mathcal{M}, \cdot, o)$ is a symmetric space equipped with a
chosen base point `basepoint : M`. -/
class PointedSymmetricSpace (M : Type*) [TopologicalSpace M] extends SymmetricSpace M where
  /-- The base point `o ∈ M`. -/
  basepoint : M

/-- Pointed symmetric space homomorphism: a symmetric space homomorphism preserving basepoints. -/
def IsPointedSymHom {M N : Type*} [TopologicalSpace M] [PointedSymmetricSpace M]
    [TopologicalSpace N] [PointedSymmetricSpace N] (φ : M → N) : Prop :=
  IsSymHom φ ∧ φ PointedSymmetricSpace.basepoint = PointedSymmetricSpace.basepoint

section PointedBasic

variable {M : Type*} [TopologicalSpace M] [PointedSymmetricSpace M]

/-- The quadratic representation $Q : \mathcal{M} \to G(\mathcal{M})$, defined by
$Q_x = \sigma_x \sigma_o$. -/
noncomputable def quadRep (x : M) : SymAut M :=
  symmetryAut x * symmetryAut PointedSymmetricSpace.basepoint

theorem quadRep_def (x : M) :
    quadRep x = symmetryAut x * symmetryAut PointedSymmetricSpace.basepoint := rfl

@[simp] theorem quadRep_apply (x y : M) :
    quadRep x y = x ⋆ (PointedSymmetricSpace.basepoint ⋆ y) := rfl

theorem quadRep_mem_displacementGroup (x : M) :
    quadRep x ∈ displacementGroup M :=
  symmetryAut_mul_mem_displacementGroup x PointedSymmetricSpace.basepoint

/-- $Q_o = e \in G(\mathcal{M})$. -/
@[simp] theorem quadRep_basepoint :
    quadRep (PointedSymmetricSpace.basepoint : M) = 1 :=
  symmetryAut_mul_self PointedSymmetricSpace.basepoint

/-- Action of $Q_x$ on the base point: $Q_x o = x \cdot o$. -/
theorem quadRep_apply_basepoint (x : M) :
    quadRep x PointedSymmetricSpace.basepoint = x ⋆ PointedSymmetricSpace.basepoint := by
  simp only [quadRep_apply, SymmetricSpace.symMul_self]

/-- Quadratic representation homomorphism property (Section 2.2):
$Q_{x \cdot y} = Q_x Q_y^{-1} Q_x$. -/
theorem quadRep_symMul (x y : M) :
    quadRep (x ⋆ y) = quadRep x * (quadRep y)⁻¹ * quadRep x := by
  let o : M := PointedSymmetricSpace.basepoint
  change symmetryAut (x ⋆ y) * symmetryAut o =
    (symmetryAut x * symmetryAut o) * (symmetryAut y * symmetryAut o)⁻¹ *
      (symmetryAut x * symmetryAut o)
  rw [symmetryAut_symMul, mul_inv_rev, symmetryAut_inv]
  calc symmetryAut x * symmetryAut y * symmetryAut x * symmetryAut o
      = symmetryAut x * 1 * symmetryAut y * (symmetryAut x * symmetryAut o) := by
        simp only [mul_one, mul_assoc]
    _ = symmetryAut x * (symmetryAut o * symmetryAut o) * symmetryAut y *
          (symmetryAut x * symmetryAut o) := by
        rw [symmetryAut_mul_self]
    _ = (symmetryAut x * symmetryAut o) * (symmetryAut o * symmetryAut y) *
          (symmetryAut x * symmetryAut o) := by simp only [mul_assoc]

end PointedBasic

/-! ### 3. The Real Line $(\mathbb{R}, \cdot, 0)$ as a Pointed Symmetric Space -/

/-- The real line $(\mathbb{R}, \cdot, 0)$ with symmetric product $s \cdot t = 2s - t$
(Section 2.2, Proposition 2.3). -/
instance realPointedSymmetricSpace : PointedSymmetricSpace ℝ where
  symMul s t := 2 * s - t
  symMul_self s := by ring
  symMul_left_involutive s t := by ring
  symMul_left_distrib s t u := by ring
  exists_nhds_eq_of_symMul_eq s := ⟨Set.univ, Filter.univ_mem, fun t _ h ↦ by linarith⟩
  basepoint := 0

@[simp] theorem real_symMul_eq (s t : ℝ) : (s ⋆ t : ℝ) = 2 * s - t := rfl

@[simp] theorem real_basepoint_eq : (PointedSymmetricSpace.basepoint : ℝ) = 0 := rfl

/-! ### 4. Infinitesimal Generator, Geodesic Exponential, and Proposition 2.3 -/

section GeodesicExponential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Infinitesimal generator $\xi_V(y) = \left.\frac{d}{dt}\right|_{t=0} Q_{\gamma(t)}(y)$ of the
quadratic representation action, where $\gamma(0) = o$ and $\gamma'(0) = \frac{1}{2} V$
(Eq. `eq:Exp1`). -/
def IsInfinitesimalGen (Q : E → E → E) (γ : ℝ → E) (V : E) (ξ : E → E) : Prop :=
  HasDerivAt γ ((2 : ℝ)⁻¹ • V) 0 ∧ ∀ y : E, HasDerivAt (fun t ↦ Q (γ t) y) (ξ y) 0

/-- At the base point `o`, if $Q_{\gamma(t)}(o) = 2 \gamma(t)$ and $\gamma'(0) = \frac{1}{2} V$,
then $\xi_V(o) = V$ (Section 2.2). -/
theorem infinitesimalGen_basepoint {Q : E → E → E} {γ : ℝ → E} {V : E} {ξ : E → E}
    (hξ : IsInfinitesimalGen Q γ V ξ) (hQo : ∀ t, Q (γ t) 0 = (2 : ℝ) • γ t) : ξ 0 = V := by
  have h1 : HasDerivAt (fun t ↦ Q (γ t) 0) (ξ 0) 0 := hξ.2 0
  have h2 : HasDerivAt (fun t ↦ (2 : ℝ) • γ t) ((2 : ℝ) • ((2 : ℝ)⁻¹ • V)) 0 :=
    hξ.1.const_smul (2 : ℝ)
  have h2' : HasDerivAt (fun t ↦ Q (γ t) 0) V 0 := by
    have hsmul : (2 : ℝ) • ((2 : ℝ)⁻¹ • V) = V := by
      rw [smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]
    rw [hsmul] at h2
    exact h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ hQo t)
  exact h1.unique h2'

end GeodesicExponential

/-- Definition 2.2: A geodesic exponential map $\mathrm{Exp} : \mathfrak{m} \to \mathcal{M}$
sends $V \in \mathfrak{m}$ to $y_V(1)$, where $y_V'(t) = \xi_V(y_V(t))$, $y_V(0) = o$, and
$\left.\frac{d}{dt}\right|_{t=0} \mathrm{Exp}(t V) = V$ (Eq. `eq:Exp2`, Proposition 2.3). -/
structure GeodesicExpModel (M : Type*) [TopologicalSpace M] [PointedSymmetricSpace M]
    (m : Type*) [NormedAddCommGroup m] [NormedSpace ℝ m]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (toAmbient : M → E) (vel : m → E) where
  /-- The geodesic exponential map $\mathrm{Exp} : \mathfrak{m} \to \mathcal{M}$. -/
  expMap : m → M
  /-- `Exp 0 = o`. -/
  exp_zero : expMap 0 = PointedSymmetricSpace.basepoint
  /-- `t ↦ Exp (t • V)` is a pointed symmetric space homomorphism from $(\mathbb{R}, \cdot, 0)$
  to $(\mathcal{M}, \cdot, o)$. -/
  ray_isPointedSymHom : ∀ V : m, IsPointedSymHom (fun t : ℝ ↦ expMap (t • V))
  /-- Initial velocity $\left.\frac{d}{dt}\right|_{t=0} \mathrm{Exp}(t V) = V$. -/
  ray_hasDerivAt_zero : ∀ V : m, HasDerivAt (fun t : ℝ ↦ toAmbient (expMap (t • V))) (vel V) 0

/-- Proposition 2.3 (Part 1): For any `GeodesicExpModel` and $V \in \mathfrak{m}$, the geodesic
ray $t \mapsto \mathrm{Exp}(t V)$ is a pointed symmetric space homomorphism from
$(\mathbb{R}, \cdot, 0)$ to $(\mathcal{M}, \cdot, o)$, i.e.
$\mathrm{Exp}((2s - t) V) = \mathrm{Exp}(s V) \cdot \mathrm{Exp}(t V)$. -/
theorem GeodesicExpModel.exp_real_symMul {M : Type*} [TopologicalSpace M] [PointedSymmetricSpace M]
    {m : Type*} [NormedAddCommGroup m] [NormedSpace ℝ m]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {toAmbient : M → E} {vel : m → E}
    (G : GeodesicExpModel M m toAmbient vel) (V : m) (s t : ℝ) :
    G.expMap ((s ⋆ t) • V) = G.expMap (s • V) ⋆ G.expMap (t • V) :=
  (G.ray_isPointedSymHom V).1 s t

/-- Proposition 2.3 (Part 2): $\mathrm{Exp}(V) = Q_{\mathrm{Exp}(\frac{1}{2} V)} o$. -/
theorem GeodesicExpModel.exp_eq_quadRep_half {M : Type*} [TopologicalSpace M]
    [PointedSymmetricSpace M] {m : Type*} [NormedAddCommGroup m] [NormedSpace ℝ m]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {toAmbient : M → E} {vel : m → E}
    (G : GeodesicExpModel M m toAmbient vel) (V : m) :
    G.expMap V = quadRep (G.expMap ((2 : ℝ)⁻¹ • V)) PointedSymmetricSpace.basepoint := by
  have h1 : ((2 : ℝ)⁻¹ ⋆ (0 : ℝ)) • V = V := by
    rw [real_symMul_eq]
    norm_num
  have hhom := G.exp_real_symMul V (2 : ℝ)⁻¹ 0
  rw [h1, zero_smul, G.exp_zero] at hhom
  rw [quadRep_apply_basepoint]
  exact hhom

/-- Proposition 2.3 (Part 3 — Uniqueness on $(\mathbb{R}, \cdot, 0)$): In $(\mathbb{R}, \cdot, 0)$,
the unique pointed symmetric space homomorphism
$\gamma : (\mathbb{R}, \cdot, 0) \to (\mathbb{R}, \cdot, 0)$ with derivative $v \in \mathbb{R}$
at $0$ is $\gamma(t) = t v$. -/
theorem unique_real_pointedSymHom_of_deriv {γ : ℝ → ℝ} {v : ℝ}
    (hhom : IsPointedSymHom γ) (hderiv : HasDerivAt γ v 0) :
    ∀ t : ℝ, γ t = t * v := by
  have h0 : γ 0 = 0 := hhom.2
  have hmid : ∀ s : ℝ, γ (2 * s) = 2 * γ s := fun s ↦ by
    have h := hhom.1 s 0
    rw [real_symMul_eq, sub_zero, real_symMul_eq, h0, sub_zero] at h
    exact h
  have hhalf : ∀ k : ℕ, ∀ t : ℝ, γ t = (2 : ℝ) ^ k * γ (t / (2 : ℝ) ^ k) := by
    intro k
    induction k with
    | zero => intro t; simp
    | succ k ih =>
      intro t
      rw [ih t]
      have h2 := hmid (t / (2 : ℝ) ^ (k + 1))
      have hdiv : 2 * (t / (2 : ℝ) ^ (k + 1)) = t / (2 : ℝ) ^ k := by
        rw [pow_succ']
        field_simp
      rw [hdiv] at h2
      rw [h2, pow_succ]
      ring
  intro t
  by_cases ht : t = 0
  · subst ht; simp [h0]
  · have hlim : Filter.Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k * γ (t / (2 : ℝ) ^ k)) Filter.atTop
        (nhds (t * v)) := by
      have hslope := hderiv.tendsto_slope_zero
      have hseq : Filter.Tendsto (fun k : ℕ ↦ t / (2 : ℝ) ^ k) Filter.atTop
          (nhdsWithin 0 {0}ᶜ) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Filter.Eventually.of_forall fun k ↦ div_ne_zero ht (pow_ne_zero k two_ne_zero)⟩
        simpa using tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
      have hcomp := hslope.comp hseq
      have hmul := Filter.Tendsto.const_mul t hcomp
      refine hmul.congr fun k ↦ ?_
      simp only [Function.comp_apply, zero_add, h0, sub_zero, smul_eq_mul]
      have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
      field_simp
    have hconst : (fun k : ℕ ↦ (2 : ℝ) ^ k * γ (t / (2 : ℝ) ^ k)) = fun _ ↦ γ t :=
      funext fun k ↦ (hhalf k t).symm
    rw [hconst] at hlim
    exact tendsto_nhds_unique tendsto_const_nhds hlim

/-- Concrete `GeodesicExpModel` on $(\mathbb{R}, \cdot, 0)$ given by $\mathrm{Exp}(v) = v$. -/
def realGeodesicExpModel : GeodesicExpModel ℝ ℝ id id where
  expMap v := v
  exp_zero := rfl
  ray_isPointedSymHom v :=
    ⟨fun s t ↦ by simp only [real_symMul_eq, smul_eq_mul]; ring, by simp⟩
  ray_hasDerivAt_zero v := by
    simpa [id, smul_eq_mul] using (hasDerivAt_id (0 : ℝ)).mul_const v

/-! ### 5. Parallel Transport, Canonical Connection, and Lie Triple Systems (Defs. 2.3–2.5) -/

section ParallelTransportAndLTS

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Definition 2.3 (`def:parallel`): Parallel transport along the geodesic of $V \in \mathfrak{m}$,
given by $\Gamma_V W = TQ_{\mathrm{Exp}(\frac{1}{2} V)}(W)$, where `TQ y` denotes the tangent
linear equivalence of $Q_y$ from $T_o \mathcal{M}$ to $T_{Q_y o} \mathcal{M}$. -/
def parallelTransport (expHalf : E → E) (TQ : E → E ≃ₗ[ℝ] E) (V : E) : E ≃ₗ[ℝ] E :=
  TQ (expHalf V)

@[simp] theorem parallelTransport_apply (expHalf : E → E) (TQ : E → E ≃ₗ[ℝ] E) (V W : E) :
    parallelTransport expHalf TQ V W = TQ (expHalf V) W := rfl

@[simp] theorem parallelTransport_symm_apply (expHalf : E → E) (TQ : E → E ≃ₗ[ℝ] E) (V W : E) :
    (parallelTransport expHalf TQ V).symm W = (TQ (expHalf V)).symm W := rfl

/-- Canonical torsion-free connection at the base point `o` (Section 2.2):
$\nabla_F G(o) = \left.\frac{d}{dt}\right|_{t=0} \Gamma_{tF(o)}^{-1} G(\mathrm{Exp}(tF(o)))$. -/
def IsCanonicalConnectionAtBase (o : E) (Exp : E → E) (Γ : E → E ≃ₗ[ℝ] E)
    (F G : E → E) (gradFGo : E) : Prop :=
  HasDerivAt (fun t : ℝ ↦ (Γ (t • F o)).symm (G (Exp (t • F o)))) gradFGo 0

@[simp] theorem isCanonicalConnectionAtBase_iff (o : E) (Exp : E → E) (Γ : E → E ≃ₗ[ℝ] E)
    (F G : E → E) (gradFGo : E) :
    IsCanonicalConnectionAtBase o Exp Γ F G gradFGo ↔
      HasDerivAt (fun t : ℝ ↦ (Γ (t • F o)).symm (G (Exp (t • F o)))) gradFGo 0 := Iff.rfl

/-- Double adjoint operator $\mathrm{ad}^2_V W := [W, V, V]$ on a triple system
(Eq. `eq:1` / Proposition 2.1). -/
def adSq {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (T : A →ₗ[R] A →ₗ[R] A →ₗ[R] A) (V : A) : A →ₗ[R] A where
  toFun W := T W V V
  map_add' W₁ W₂ := by simp
  map_smul' r W := by simp

@[simp] theorem adSq_apply {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (T : A →ₗ[R] A →ₗ[R] A →ₗ[R] A) (V W : A) :
    adSq T V W = T W V V := rfl

/-- Definition 2.5: A Lie triple system $(\mathcal{A}, [\cdot, \cdot, \cdot])$ over a commutative
ring `R` is an `R`-module equipped with a trilinear bracket `T` satisfying
`LinearMap.IsLieTripleSystem T` (Eqs. `eq:lts1`–`eq:lts3`). -/
abbrev IsLieTripleSystem {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (T : A →ₗ[R] A →ₗ[R] A →ₗ[R] A) : Prop :=
  LinearMap.IsLieTripleSystem T

/-- In a Lie triple system, `[V, V, W] = 0` (`eq:lts1`), `[U, V, W] = -[V, U, W]` (skew-symmetry),
`[U, V, W] + [V, W, U] + [W, U, V] = 0` (`eq:lts2`), and `[U, V, ·]` is a derivation of `[·, ·, ·]`
(`eq:lts3`). -/
theorem lts_axioms_summary {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    {T : A →ₗ[R] A →ₗ[R] A →ₗ[R] A} (hT : IsLieTripleSystem T) :
    (∀ x z : A, T x x z = 0) ∧
    (∀ x y z : A, T y x z = -T x y z) ∧
    (∀ x y z : A, T x y z + T y z x + T z x y = 0) ∧
    (∀ u v x y z : A, T u v (T x y z) = T (T u v x) y z + T x (T u v y) z + T x y (T u v z)) :=
  ⟨hT.1, hT.swap_left, hT.2.1, hT.2.2⟩

/-- Symmetric decompositions of Lie algebras canonically induce Lie triple systems on the odd
subspace `P` via `[x, y, z] = ⁅⁅x, y⁆, z⁆` (Section 3.1.1). -/
theorem symmetricDecomposition_isLieTripleSystem {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] {K : LieSubalgebra R L} {P : Submodule R L}
    (h : LieAlgebra.IsSymmetricDecomposition K P) :
    IsLieTripleSystem h.lieTriple :=
  h.isLieTripleSystem_lieTriple

end ParallelTransportAndLTS

end Papers.arxiv_2308_16012
