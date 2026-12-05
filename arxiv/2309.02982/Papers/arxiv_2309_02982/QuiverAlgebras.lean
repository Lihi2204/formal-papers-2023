module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Makonzi, "Deformations and
   Simultaneous Resolution of Determinantal Surfaces", arXiv:2309.02982,
   https://arxiv.org/abs/2309.02982, DOI: https://doi.org/10.1093/qmath/haaf044. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Ring.Action.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Basic
public import TauCeti.RepresentationTheory.Quiver.Representation.AsModule
public import TauCeti.RepresentationTheory.Quiver.Representation.Basic
public import TauCeti.RepresentationTheory.Quiver.Representation.DimensionVector
public import TauCeti.RepresentationTheory.Quiver.Symmetrify
public import TauCeti.RingTheory.TwoSidedIdeal.Quotient

import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Star-Shaped Quiver Algebras, Deformation Space, and Torus Action

Formalizes the 3-arm star quiver `Q'` and doubled quiver `Q`, Ringel canonical and reconstruction
algebras, deformed reconstruction algebras `Λ_γ`, deformation subspace `Δ`, representation
coordinate rings, emptiness off `Δ`, and vertex torus action with `ℤ`-character grading
(`arXiv:2309.02982`) under standard Lean axioms (`\label{Preliminaries}`,
`\label{ReconAlgebraQuiver}`, `\label{reconalgebradefn}`, `\label{Generalities}`, `\label{eqnRep}`,
`\label{Deformed}`, `\label{DeformedReconAlgbera}`, `\label{Notationrel}`, `\label{gammainDelta}`).
Multiplication in `TauCeti.pathAlgebra` is later-factor-first (`ofPath q * ofPath p =
ofPath (p.comp q)`), so `ab` is `b * a`. Source discrepancies: None.
-/

@[expose] public section
namespace Papers.arxiv_2309_02982

/-! ### Star-Shaped Quiver and Doubled Quiver -/
section StarQuiver
/-- Vertices of the extended 3-arm star-shaped quiver with arm lengths `p 0, p 1, p 2`. -/
inductive StarVertex (p : Fin 3 → ℕ) : Type
  | top | bot | arm (k : Fin 3) (i : Fin (p k - 1)) : StarVertex p
  deriving DecidableEq
section StarDefs
variable (p : Fin 3 → ℕ)
/-- Finite-type instance on `StarVertex p`. -/
instance instFintypeStarVertex : Fintype (StarVertex p) := Fintype.ofEquiv
  (Unit ⊕ Unit ⊕ (Σ k : Fin 3, Fin (p k - 1)))
  ⟨fun | .inl () => .top | .inr (.inl ()) => .bot | .inr (.inr ⟨k, i⟩) => .arm k i,
   fun | .top => .inl () | .bot => .inr (.inl ()) | .arm k i => .inr (.inr ⟨k, i⟩),
   by rintro (⟨⟩ | ⟨⟩ | ⟨k, i⟩) <;> rfl, by rintro (_ | _ | ⟨k, i⟩) <;> rfl⟩
/-- The `m`-th vertex along arm `k` from `.top` (`m = 0`) to `.bot` (`m = p k`). -/
def armVertex (k : Fin 3) (m : ℕ) : StarVertex p :=
  if h0 : m = 0 then .top else if h1 : m < p k then .arm k ⟨m - 1, by omega⟩ else .bot
/-- Top endpoint of arm `k`. -/
@[simp] theorem armVertex_zero (k : Fin 3) : armVertex p k 0 = .top := by simp [armVertex]
/-- Bottom endpoint of arm `k` at `m = p k` when `0 < p k`. -/
@[simp] theorem armVertex_self (k : Fin 3) (hk : 0 < p k) : armVertex p k (p k) = .bot := by
  simp [armVertex, Nat.ne_of_gt hk]
/-- Arrows of the extended star-shaped quiver: `p k` downward arrows along each arm `k`. -/
abbrev StarArrow : Type := Σ k : Fin 3, Fin (p k)
/-- Source vertex of the `j`-th downward arrow on arm `k`. -/
def arrowSource (k : Fin 3) (j : Fin (p k)) : StarVertex p :=
  if hj : 0 < j.1 then .arm k ⟨j.1 - 1, by omega⟩ else .top
/-- Target vertex of the `j`-th downward arrow on arm `k`. -/
def arrowTarget (k : Fin 3) (j : Fin (p k)) : StarVertex p :=
  if hj : j.1 + 1 < p k then .arm k ⟨j.1, by omega⟩ else .bot
/-- Source vertex expressed via `armVertex`. -/
theorem arrowSource_eq_armVertex (k : Fin 3) (j : Fin (p k)) :
    arrowSource p k j = armVertex p k j.1 := by
  by_cases h0 : 0 < j.1; · simp [arrowSource, armVertex, Nat.ne_of_gt h0, h0, j.isLt]
  simp [arrowSource, armVertex, show j.1 = 0 by omega]
/-- Target vertex expressed via `armVertex`. -/
theorem arrowTarget_eq_armVertex (k : Fin 3) (j : Fin (p k)) :
    arrowTarget p k j = armVertex p k (j.1 + 1) := by
  by_cases h1 : j.1 + 1 < p k <;> simp [arrowTarget, armVertex, h1]
/-- First downward arrow on arm `k` starts at `.top`. -/
@[simp] theorem arrowSource_zero (k : Fin 3) (hk : 0 < p k) :
    arrowSource p k ⟨0, hk⟩ = .top := by simp [arrowSource]
/-- Last downward arrow on arm `k` ends at `.bot`. -/
@[simp] theorem arrowTarget_last (k : Fin 3) (hk : 0 < p k) :
    arrowTarget p k ⟨p k - 1, Nat.sub_lt hk one_pos⟩ = .bot := by
  simp [arrowTarget, show ¬ (p k - 1 + 1 < p k) by omega]
/-- Quiver structure on `StarVertex p` with downward arrows along the three arms. -/
instance instQuiverStarVertex : Quiver (StarVertex p) where
  Hom u v := { a : StarArrow p // arrowSource p a.1 a.2 = u ∧ arrowTarget p a.1 a.2 = v }
/-- Finite hom-sets on `StarVertex p`. -/
instance instFintypeStarHom (u v : StarVertex p) : Fintype (u ⟶ v) := inferInstanceAs
  (Fintype { a : StarArrow p // arrowSource p a.1 a.2 = u ∧ arrowTarget p a.1 a.2 = v })
/-- Downward arrow `d_{k,j}` as a morphism in `StarVertex p`. -/
def starHom (k : Fin 3) (j : Fin (p k)) : arrowSource p k j ⟶ arrowTarget p k j :=
  ⟨⟨k, j⟩, rfl, rfl⟩
/-- The doubled star-shaped quiver via `Quiver.Symmetrify`. -/
abbrev DoubledStarQuiver : Type := Quiver.Symmetrify (StarVertex p)
/-- Sum type indexing downward (`Sum.inl`) and upward (`Sum.inr`) arrows of the doubled quiver. -/
abbrev DoubledArrow : Type := StarArrow p ⊕ StarArrow p
/-- Tail vertex of an arrow in `DoubledArrow p`. -/
def doubledArrowTail : DoubledArrow p → StarVertex p
  | .inl a => arrowSource p a.1 a.2 | .inr a => arrowTarget p a.1 a.2
/-- Head vertex of an arrow in `DoubledArrow p`. -/
def doubledArrowHead : DoubledArrow p → StarVertex p
  | .inl a => arrowTarget p a.1 a.2 | .inr a => arrowSource p a.1 a.2
/-- Downward arrow `d_{k,j}` as a morphism in `DoubledStarQuiver p`. -/
def downHom (k : Fin 3) (j : Fin (p k)) :
    (Quiver.Symmetrify.of.obj (arrowSource p k j) : DoubledStarQuiver p) ⟶
      Quiver.Symmetrify.of.obj (arrowTarget p k j) := Quiver.Symmetrify.of.map (starHom p k j)
/-- Upward arrow `u_{k,j}` as a morphism in `DoubledStarQuiver p`. -/
def upHom (k : Fin 3) (j : Fin (p k)) :
    (Quiver.Symmetrify.of.obj (arrowTarget p k j) : DoubledStarQuiver p) ⟶
      Quiver.Symmetrify.of.obj (arrowSource p k j) := Quiver.reverse (downHom p k j)
/-- Equivalence between `DoubledArrow p` and the total arrow type of `DoubledStarQuiver p`. -/
def doubledArrowEquiv : DoubledArrow p ≃ Σ u v : DoubledStarQuiver p, u ⟶ v where
  toFun | .inl a => ⟨_, _, downHom p a.1 a.2⟩ | .inr a => ⟨_, _, upHom p a.1 a.2⟩
  invFun | ⟨_, _, .inl a⟩ => .inl a.1 | ⟨_, _, .inr a⟩ => .inr a.1
  left_inv | .inl _ => rfl | .inr _ => rfl
  right_inv | ⟨_, _, .inl ⟨_, rfl, rfl⟩⟩ => rfl | ⟨_, _, .inr ⟨_, rfl, rfl⟩⟩ => rfl
/-- Initial downward path segment of length `n ≤ p k` along arm `k` in `StarVertex p`. -/
def downSegPath (k : Fin 3) :
    (n : ℕ) → n ≤ p k → Quiver.Path (.top : StarVertex p) (armVertex p k n)
  | 0, _ => .nil
  | n + 1, hn => (downSegPath k n (Nat.le_of_succ_le hn)).cons (Quiver.homOfEq
    (starHom p k ⟨n, hn⟩) (arrowSource_eq_armVertex p k ⟨n, hn⟩)
    (arrowTarget_eq_armVertex p k ⟨n, hn⟩))
/-- Full downward path `D_k` from `.top` to `.bot` along arm `k` in `StarVertex p`. -/
def downPath (k : Fin 3) (hk : 0 < p k) : Quiver.Path (.top : StarVertex p) .bot :=
  (downSegPath p k (p k) le_rfl).cast rfl (armVertex_self p k hk)
/-- Full downward path `D_k` in `DoubledStarQuiver p`. -/
def downPathDoubled (k : Fin 3) (hk : 0 < p k) :
    Quiver.Path (Quiver.Symmetrify.of.obj (.top : StarVertex p)) (Quiver.Symmetrify.of.obj .bot) :=
  Quiver.Symmetrify.of.mapPath (downPath p k hk)
/-- Full upward path `U_k` from `.bot` to `.top` along arm `k` in `DoubledStarQuiver p`. -/
def upPathDoubled (k : Fin 3) (hk : 0 < p k) :
    Quiver.Path (Quiver.Symmetrify.of.obj (.bot : StarVertex p)) (Quiver.Symmetrify.of.obj .top) :=
  (downPathDoubled p k hk).reverse
end StarDefs
section PathAlgElts
open TauCeti TauCeti.PathAlgebra
variable (k : Type*) [Semiring k] {p : Fin 3 → ℕ}
/-- Basis element of the undoubled path algebra for `downPath p s hs`. -/
noncomputable def downPathAlg' (s : Fin 3) (hs : 0 < p s) : pathAlgebra k (StarVertex p) :=
  ofPath ⟨.top, .bot, downPath p s hs⟩
/-- Basis element of the doubled path algebra for the downward arrow `d_{s,j}`. -/
noncomputable def dAlg (s : Fin 3) (j : Fin (p s)) : pathAlgebra k (DoubledStarQuiver p) :=
  ofArrow (downHom p s j)
/-- Basis element of the doubled path algebra for the upward arrow `u_{s,j}`. -/
noncomputable def uAlg (s : Fin 3) (j : Fin (p s)) : pathAlgebra k (DoubledStarQuiver p) :=
  ofArrow (upHom p s j)
/-- Basis element of the doubled path algebra for `D_s`. -/
noncomputable def downPathAlg (s : Fin 3) (hs : 0 < p s) :
    pathAlgebra k (DoubledStarQuiver p) := ofPath ⟨_, _, downPathDoubled p s hs⟩
/-- Basis element of the doubled path algebra for `U_s`. -/
noncomputable def upPathAlg (s : Fin 3) (hs : 0 < p s) :
    pathAlgebra k (DoubledStarQuiver p) := ofPath ⟨_, _, upPathDoubled p s hs⟩
/-- Vertex idempotent at `v` inside the path algebra of `DoubledStarQuiver p`. -/
noncomputable def doubledVertexIdem (v : StarVertex p) :
    pathAlgebra k (DoubledStarQuiver p) := vertexIdempotent k (Quiver.Symmetrify.of.obj v)
end PathAlgElts
end StarQuiver

/-! ### Deformation Parameter Space -/
section DeformationSpace
open MvPolynomial
/-- Deformation parameter tuple `(γ₁, γ₂, γ₃, A, B, a, b)` for the reconstruction algebra. -/
@[ext] structure DeformParams (k : Type*) (p : Fin 3 → ℕ) where
  /-- Interior arm deformation scalars `γ_{s,i}`. -/ arm : (s : Fin 3) → Fin (p s - 1) → k
  /-- Bottom relation scalar for arm 1 vs arm 2. -/ A : k
  /-- Bottom relation scalar for arm 3 vs arm 2. -/ B : k
  /-- Top relation scalar for arm 2 vs arm 1. -/ a : k
  /-- Top relation scalar for arm 2 vs arm 3. -/ b : k
instance instZeroDeformParams {k : Type*} [Zero k] (p : Fin 3 → ℕ) :
    Zero (DeformParams k p) := ⟨⟨0, 0, 0, 0, 0⟩⟩
instance instAddDeformParams {k : Type*} [Add k] (p : Fin 3 → ℕ) : Add (DeformParams k p) :=
  ⟨fun x y => ⟨x.arm + y.arm, x.A + y.A, x.B + y.B, x.a + y.a, x.b + y.b⟩⟩
instance instNegDeformParams {k : Type*} [Neg k] (p : Fin 3 → ℕ) : Neg (DeformParams k p) :=
  ⟨fun x => ⟨-x.arm, -x.A, -x.B, -x.a, -x.b⟩⟩
instance instSubDeformParams {k : Type*} [Sub k] (p : Fin 3 → ℕ) : Sub (DeformParams k p) :=
  ⟨fun x y => ⟨x.arm - y.arm, x.A - y.A, x.B - y.B, x.a - y.a, x.b - y.b⟩⟩
instance instSMulDeformParams {R k : Type*} [SMul R k] (p : Fin 3 → ℕ) :
    SMul R (DeformParams k p) := ⟨fun r x => ⟨r • x.arm, r • x.A, r • x.B, r • x.a, r • x.b⟩⟩
instance instAddCommGroupDeformParams {k : Type*} [AddCommGroup k] (p : Fin 3 → ℕ) :
    AddCommGroup (DeformParams k p) :=
  { nsmul := nsmulRec, zsmul := zsmulRec,
    add_assoc _ _ _ := by ext <;> exact _root_.add_assoc _ _ _,
    zero_add _ := by ext <;> apply _root_.zero_add, add_zero _ := by ext <;> apply _root_.add_zero,
    neg_add_cancel _ := by ext <;> exact _root_.neg_add_cancel _,
    add_comm _ _ := by ext <;> exact _root_.add_comm _ _,
    sub_eq_add_neg _ _ := by ext <;> exact _root_.sub_eq_add_neg _ _ }
instance instModuleDeformParams {R k : Type*} [Semiring R] [AddCommGroup k] [Module R k]
    (p : Fin 3 → ℕ) : Module R (DeformParams k p) :=
  { one_smul _ := by ext <;> apply _root_.one_smul, mul_smul _ _ _ := by ext <;> apply mul_smul,
    smul_zero _ := by ext <;> apply _root_.smul_zero,
    smul_add _ _ _ := by ext <;> exact _root_.smul_add _ _ _,
    add_smul _ _ _ := by ext <;> exact _root_.add_smul _ _ _,
    zero_smul _ := by ext <;> apply _root_.zero_smul }
/-- Independent coordinate labels for the affine space `Δ`: interior arm parameters plus `a, b`. -/
inductive DeltaFreeVar (p : Fin 3 → ℕ) : Type
  | arm (s : Fin 3) (i : Fin (p s - 1)) | a | b : DeltaFreeVar p
  deriving DecidableEq
/-- Finite-type instance on `DeltaFreeVar p`. -/
instance instFintypeDeltaFreeVar (p : Fin 3 → ℕ) : Fintype (DeltaFreeVar p) := Fintype.ofEquiv
  ((Σ s : Fin 3, Fin (p s - 1)) ⊕ Unit ⊕ Unit)
  ⟨fun | .inl ⟨s, i⟩ => .arm s i | .inr (.inl ()) => .a | .inr (.inr ()) => .b,
   fun | .arm s i => .inl ⟨s, i⟩ | .a => .inr (.inl ()) | .b => .inr (.inr ()),
   by rintro (⟨s, i⟩ | ⟨⟩ | ⟨⟩) <;> rfl, by rintro (⟨s, i⟩ | _ | _) <;> rfl⟩
section DeltaRing
variable (k : Type*) [CommRing k] (p : Fin 3 → ℕ)
/-- First linear defining functional of `Δ`: `∑ γ₁ - ∑ γ₂ + A + a`. -/
def deltaEqOne : DeformParams k p →ₗ[k] k where
  toFun γ := ∑ i : Fin (p 0 - 1), γ.arm 0 i - ∑ i : Fin (p 1 - 1), γ.arm 1 i + γ.A + γ.a
  map_add' x y := by
    change ∑ i, (x.arm 0 i + y.arm 0 i) - ∑ i, (x.arm 1 i + y.arm 1 i) + (x.A + y.A) +
      (x.a + y.a) = _; simp only [Finset.sum_add_distrib]; ring
  map_smul' r x := by
    change ∑ i, r * x.arm 0 i - ∑ i, r * x.arm 1 i + r * x.A + r * x.a = _
    simp only [← Finset.mul_sum, RingHom.id_apply, smul_eq_mul]; ring
/-- Pointwise evaluation formula for `deltaEqOne`. -/
theorem deltaEqOne_apply (γ : DeformParams k p) :
    deltaEqOne k p γ =
      ∑ i : Fin (p 0 - 1), γ.arm 0 i - ∑ i : Fin (p 1 - 1), γ.arm 1 i + γ.A + γ.a := rfl
/-- Second linear defining functional of `Δ`: `∑ γ₃ - ∑ γ₂ + B + b`. -/
def deltaEqTwo : DeformParams k p →ₗ[k] k where
  toFun γ := ∑ i : Fin (p 2 - 1), γ.arm 2 i - ∑ i : Fin (p 1 - 1), γ.arm 1 i + γ.B + γ.b
  map_add' x y := by
    change ∑ i, (x.arm 2 i + y.arm 2 i) - ∑ i, (x.arm 1 i + y.arm 1 i) + (x.B + y.B) +
      (x.b + y.b) = _; simp only [Finset.sum_add_distrib]; ring
  map_smul' r x := by
    change ∑ i, r * x.arm 2 i - ∑ i, r * x.arm 1 i + r * x.B + r * x.b = _
    simp only [← Finset.mul_sum, RingHom.id_apply, smul_eq_mul]; ring
/-- Pointwise evaluation formula for `deltaEqTwo`. -/
theorem deltaEqTwo_apply (γ : DeformParams k p) :
    deltaEqTwo k p γ =
      ∑ i : Fin (p 2 - 1), γ.arm 2 i - ∑ i : Fin (p 1 - 1), γ.arm 1 i + γ.B + γ.b := rfl
/-- Linear subspace `Δ` of valid deformation parameters for dimension vector `(1, …, 1)`. -/
def deltaSubspace : Submodule k (DeformParams k p) :=
  LinearMap.ker (deltaEqOne k p) ⊓ LinearMap.ker (deltaEqTwo k p)
/-- Membership characterization for `deltaSubspace`. -/
@[simp] theorem mem_deltaSubspace_iff (γ : DeformParams k p) :
    γ ∈ deltaSubspace k p ↔ deltaEqOne k p γ = 0 ∧ deltaEqTwo k p γ = 0 := Iff.rfl
/-- Third linear compatibility relation satisfied on `Δ`. -/
theorem lemma_delta_third_relation {γ : DeformParams k p} (hγ : γ ∈ deltaSubspace k p) :
    ∑ i : Fin (p 0 - 1), γ.arm 0 i - ∑ i : Fin (p 2 - 1), γ.arm 2 i +
      (γ.A - γ.B) + (γ.a - γ.b) = 0 := by
  obtain ⟨h1, h2⟩ := (mem_deltaSubspace_iff k p γ).mp hγ
  simp only [deltaEqOne, deltaEqTwo, LinearMap.coe_mk, AddHom.coe_mk] at h1 h2
  linear_combination h1 - h2
/-- Polynomial coordinate ring of the deformation subspace `Δ`. -/
abbrev DeltaCoordRing : Type _ := MvPolynomial (DeltaFreeVar p) k
/-- Universal deformation parameter tuple over `DeltaCoordRing k p`. -/
noncomputable def deltaUniversalParams : DeformParams (DeltaCoordRing k p) p where
  arm s i := X (.arm s i); a := X .a; b := X .b
  A := ∑ i : Fin (p 1 - 1), X (.arm 1 i) - ∑ i : Fin (p 0 - 1), X (.arm 0 i) - X .a
  B := ∑ i : Fin (p 1 - 1), X (.arm 1 i) - ∑ i : Fin (p 2 - 1), X (.arm 2 i) - X .b
/-- Interior arm coordinate of `deltaUniversalParams`. -/
@[simp] theorem deltaUniversalParams_arm (s : Fin 3) (i : Fin (p s - 1)) :
    (deltaUniversalParams k p).arm s i = X (.arm s i) := rfl
/-- Top `a` coordinate of `deltaUniversalParams`. -/
@[simp] theorem deltaUniversalParams_a : (deltaUniversalParams k p).a = X .a := rfl
/-- Top `b` coordinate of `deltaUniversalParams`. -/
@[simp] theorem deltaUniversalParams_b : (deltaUniversalParams k p).b = X .b := rfl
/-- The universal deformation parameter tuple lies in `deltaSubspace`. -/
theorem deltaUniversalParams_mem_deltaSubspace :
    deltaUniversalParams k p ∈ deltaSubspace (DeltaCoordRing k p) p := by
  simp only [mem_deltaSubspace_iff, deltaEqOne, deltaEqTwo, deltaUniversalParams,
    LinearMap.coe_mk, AddHom.coe_mk]; constructor <;> ring
/-- Linear isomorphism identifying `deltaSubspace k p` with functions `DeltaFreeVar p → k`. -/
def deltaCoordEquiv : deltaSubspace k p ≃ₗ[k] (DeltaFreeVar p → k) where
  toFun x | .arm s i => x.1.arm s i | .a => x.1.a | .b => x.1.b
  invFun f := ⟨⟨fun s i => f (.arm s i), ∑ i, f (.arm 1 i) - ∑ i, f (.arm 0 i) - f .a,
    ∑ i, f (.arm 1 i) - ∑ i, f (.arm 2 i) - f .b, f .a, f .b⟩, by
    simp only [mem_deltaSubspace_iff, deltaEqOne, deltaEqTwo, LinearMap.coe_mk,
      AddHom.coe_mk]; constructor <;> ring⟩
  map_add' _ _ := by funext v; cases v <;> rfl
  map_smul' _ _ := by funext v; cases v <;> rfl
  left_inv x := by
    obtain ⟨γ, hγ⟩ := x; rw [mem_deltaSubspace_iff] at hγ
    simp only [deltaEqOne, deltaEqTwo, LinearMap.coe_mk, AddHom.coe_mk] at hγ
    ext <;> first | rfl | linear_combination -hγ.1 | linear_combination -hγ.2
  right_inv f := by funext v; cases v <;> rfl
end DeltaRing
/-- Evaluation `k`-algebra homomorphism from `DeltaCoordRing k p` at a parameter tuple `γ`. -/
noncomputable def deltaEvalHom (k : Type*) [CommRing k] {p : Fin 3 → ℕ} (γ : DeformParams k p) :
    DeltaCoordRing k p →ₐ[k] k := aeval fun | .arm s i => γ.arm s i | .a => γ.a | .b => γ.b
/-- `deltaEvalHom` evaluates the universal `A` coordinate to `γ.A` for `γ ∈ Δ`. -/
theorem deltaEvalHom_A {k : Type*} [CommRing k] {p : Fin 3 → ℕ} {γ : DeformParams k p}
    (hγ : γ ∈ deltaSubspace k p) : deltaEvalHom k γ (deltaUniversalParams k p).A = γ.A := by
  have h1 := ((mem_deltaSubspace_iff k p γ).mp hγ).1
  simp only [deltaEqOne, deltaEvalHom, deltaUniversalParams, LinearMap.coe_mk, AddHom.coe_mk,
    map_sub, map_sum, aeval_X] at h1 ⊢; linear_combination -h1
/-- `deltaEvalHom` evaluates the universal `B` coordinate to `γ.B` for `γ ∈ Δ`. -/
theorem deltaEvalHom_B {k : Type*} [CommRing k] {p : Fin 3 → ℕ} {γ : DeformParams k p}
    (hγ : γ ∈ deltaSubspace k p) : deltaEvalHom k γ (deltaUniversalParams k p).B = γ.B := by
  have h2 := ((mem_deltaSubspace_iff k p γ).mp hγ).2
  simp only [deltaEqTwo, deltaEvalHom, deltaUniversalParams, LinearMap.coe_mk, AddHom.coe_mk,
    map_sub, map_sum, aeval_X] at h2 ⊢; linear_combination -h2
end DeformationSpace

/-! ### Canonical and Reconstruction Algebras -/
section QuiverAlgebras
open TauCeti
variable (k : Type*) [CommRing k]
/-- Two-sided ideal generated by `D₁ - D₂ + D₃` in the path algebra of `StarVertex p`. -/
noncomputable def canonicalIdeal (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i) :
    TwoSidedIdeal (pathAlgebra k (StarVertex p)) :=
  TwoSidedIdeal.span {downPathAlg' k 0 (hp 0) - downPathAlg' k 1 (hp 1) + downPathAlg' k 2 (hp 2)}
/-- The Ringel canonical algebra of the extended 3-arm star quiver. -/
abbrev canonicalAlgebra (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i) : Type _ :=
  pathAlgebra k (StarVertex p) ⧸ canonicalIdeal k p hp
/-- Interior arm relator `u_{s,i+1} d_{s,i+1} - d_{s,i+2} u_{s,i+2} - γ_{s,i+1} e`. -/
noncomputable def deformedArmRel {p : Fin 3 → ℕ} (γ : DeformParams k p) (s : Fin 3)
    (i : Fin (p s - 1)) : pathAlgebra k (DoubledStarQuiver p) :=
  dAlg k s ⟨i.1, by omega⟩ * uAlg k s ⟨i.1, by omega⟩ -
    uAlg k s ⟨i.1 + 1, by omega⟩ * dAlg k s ⟨i.1 + 1, by omega⟩ -
    γ.arm s i • doubledVertexIdem k (.arm s i)
/-- Full set of defining relators of the deformed reconstruction algebra `Λ_γ`. -/
noncomputable def deformedRelatorSet (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i) (γ : DeformParams k p) :
    Set (pathAlgebra k (DoubledStarQuiver p)) :=
  (Set.range fun x : Σ s : Fin 3, Fin (p s - 1) => deformedArmRel k γ x.1 x.2) ∪
    {uAlg k 1 ⟨0, hp 1⟩ * dAlg k 1 ⟨0, hp 1⟩ - uAlg k 0 ⟨0, hp 0⟩ * dAlg k 0 ⟨0, hp 0⟩ -
        γ.a • doubledVertexIdem k .top,
     uAlg k 1 ⟨0, hp 1⟩ * dAlg k 1 ⟨0, hp 1⟩ - uAlg k 2 ⟨0, hp 2⟩ * dAlg k 2 ⟨0, hp 2⟩ -
        γ.b • doubledVertexIdem k .top,
     dAlg k 0 ⟨p 0 - 1, Nat.sub_lt (hp 0) one_pos⟩ * uAlg k 0 ⟨p 0 - 1, Nat.sub_lt (hp 0) one_pos⟩
        - dAlg k 1 ⟨p 1 - 1, Nat.sub_lt (hp 1) one_pos⟩ *
          uAlg k 1 ⟨p 1 - 1, Nat.sub_lt (hp 1) one_pos⟩ - γ.A • doubledVertexIdem k .bot,
     dAlg k 2 ⟨p 2 - 1, Nat.sub_lt (hp 2) one_pos⟩ * uAlg k 2 ⟨p 2 - 1, Nat.sub_lt (hp 2) one_pos⟩
        - dAlg k 1 ⟨p 1 - 1, Nat.sub_lt (hp 1) one_pos⟩ *
          uAlg k 1 ⟨p 1 - 1, Nat.sub_lt (hp 1) one_pos⟩ - γ.B • doubledVertexIdem k .bot,
     downPathAlg k 0 (hp 0) - downPathAlg k 1 (hp 1) + downPathAlg k 2 (hp 2)}
/-- Two-sided ideal generated by `deformedRelatorSet k p hp γ`. -/
noncomputable def deformedReconIdeal (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i) (γ : DeformParams k p) :
    TwoSidedIdeal (pathAlgebra k (DoubledStarQuiver p)) :=
  TwoSidedIdeal.span (deformedRelatorSet k p hp γ)
/-- Deformed reconstruction algebra `Λ_γ`. -/
abbrev deformedReconstructionAlgebra (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i)
    (γ : DeformParams k p) : Type _ :=
  pathAlgebra k (DoubledStarQuiver p) ⧸ deformedReconIdeal k p hp γ
/-- Undeformed reconstruction algebra `Λ_0`. -/
abbrev reconstructionAlgebra (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i) : Type _ :=
  deformedReconstructionAlgebra k p hp 0
/-- Homogeneous defining relators of the undeformed reconstruction algebra. -/
noncomputable def reconRelatorSet (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i) :
    Set (pathAlgebra k (DoubledStarQuiver p)) :=
  (Set.range fun x : Σ s : Fin 3, Fin (p s - 1) =>
      dAlg k x.1 ⟨x.2.1, by omega⟩ * uAlg k x.1 ⟨x.2.1, by omega⟩ -
        uAlg k x.1 ⟨x.2.1 + 1, by omega⟩ * dAlg k x.1 ⟨x.2.1 + 1, by omega⟩) ∪
    {uAlg k 1 ⟨0, hp 1⟩ * dAlg k 1 ⟨0, hp 1⟩ - uAlg k 0 ⟨0, hp 0⟩ * dAlg k 0 ⟨0, hp 0⟩,
     uAlg k 1 ⟨0, hp 1⟩ * dAlg k 1 ⟨0, hp 1⟩ - uAlg k 2 ⟨0, hp 2⟩ * dAlg k 2 ⟨0, hp 2⟩,
     dAlg k 0 ⟨p 0 - 1, Nat.sub_lt (hp 0) one_pos⟩ * uAlg k 0 ⟨p 0 - 1, Nat.sub_lt (hp 0) one_pos⟩
        - dAlg k 1 ⟨p 1 - 1, Nat.sub_lt (hp 1) one_pos⟩ *
          uAlg k 1 ⟨p 1 - 1, Nat.sub_lt (hp 1) one_pos⟩,
     dAlg k 2 ⟨p 2 - 1, Nat.sub_lt (hp 2) one_pos⟩ * uAlg k 2 ⟨p 2 - 1, Nat.sub_lt (hp 2) one_pos⟩
        - dAlg k 1 ⟨p 1 - 1, Nat.sub_lt (hp 1) one_pos⟩ *
          uAlg k 1 ⟨p 1 - 1, Nat.sub_lt (hp 1) one_pos⟩,
     downPathAlg k 0 (hp 0) - downPathAlg k 1 (hp 1) + downPathAlg k 2 (hp 2)}
/-- At `γ = 0`, the deformed relator set equals the homogeneous reconstruction relator set. -/
@[simp] theorem reconRelatorSet_zero (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i) :
    deformedRelatorSet k p hp 0 = reconRelatorSet k p hp := by
  change deformedRelatorSet k p hp ⟨0, 0, 0, 0, 0⟩ = _
  simp [deformedRelatorSet, reconRelatorSet, deformedArmRel]
end QuiverAlgebras

/-! ### Representation Coordinate Rings and Empty Locus Off `Δ` -/
section RepCoordRings
open MvPolynomial
variable (k : Type*) [CommRing k]
/-- Commutative polynomial coordinate ring of representations of `Q` of dimension `(1, …, 1)`. -/
abbrev repCoordRing (p : Fin 3 → ℕ) : Type _ := MvPolynomial (DoubledArrow p) k
/-- Coordinate variable `d_{s,j}` in `repCoordRing k p`. -/
noncomputable def dVar {p : Fin 3 → ℕ} (s : Fin 3) (j : Fin (p s)) : repCoordRing k p :=
  X (.inl ⟨s, j⟩)
/-- Coordinate variable `u_{s,j}` in `repCoordRing k p`. -/
noncomputable def uVar {p : Fin 3 → ℕ} (s : Fin 3) (j : Fin (p s)) : repCoordRing k p :=
  X (.inr ⟨s, j⟩)
/-- Commutative 2-cycle monomial `d_{s,j} u_{s,j}` in `repCoordRing k p`. -/
noncomputable def twoCycle {p : Fin 3 → ℕ} (s : Fin 3) (j : Fin (p s)) : repCoordRing k p :=
  dVar k s j * uVar k s j
/-- Commutative arm product `D_s = ∏ j, d_{s,j}` in `repCoordRing k p`. -/
noncomputable def downPoly (p : Fin 3 → ℕ) (s : Fin 3) : repCoordRing k p :=
  ∏ j : Fin (p s), dVar k s j
/-- Commutative arm product `U_s = ∏ j, u_{s,j}` in `repCoordRing k p`. -/
noncomputable def upPoly (p : Fin 3 → ℕ) (s : Fin 3) : repCoordRing k p :=
  ∏ j : Fin (p s), uVar k s j
/-- Canonical relation polynomial `D₁ - D₂ + D₃` in `repCoordRing k p`. -/
noncomputable def canonicalRelPoly (p : Fin 3 → ℕ) : repCoordRing k p :=
  downPoly k p 0 - downPoly k p 1 + downPoly k p 2
/-- Unfolding equation for `canonicalRelPoly`. -/
theorem canonicalRelPoly_def (p : Fin 3 → ℕ) :
    canonicalRelPoly k p = downPoly k p 0 - downPoly k p 1 + downPoly k p 2 := rfl
/-- Coordinate ring `R = k[Rep(kQ, δ)] / ⟨D₁ - D₂ + D₃⟩`. -/
abbrev mathscrR (p : Fin 3 → ℕ) : Type _ := repCoordRing k p ⧸ Ideal.span {canonicalRelPoly k p}
/-- Canonical quotient `k`-algebra homomorphism `repCoordRing k p →ₐ[k] mathscrR k p`. -/
noncomputable def mathscrRMk (p : Fin 3 → ℕ) : repCoordRing k p →ₐ[k] mathscrR k p :=
  Ideal.Quotient.mkₐ k (Ideal.span {canonicalRelPoly k p})
/-- Interior 2-cycle polynomial `d_{s,i} u_{s,i} - d_{s,i+1} u_{s,i+1} - γ_{s,i}`. -/
noncomputable def deformedArmPoly {p : Fin 3 → ℕ} (γ : DeformParams k p) (s : Fin 3)
    (i : Fin (p s - 1)) : repCoordRing k p :=
  twoCycle k s ⟨i.1, by omega⟩ - twoCycle k s ⟨i.1 + 1, by omega⟩ - C (γ.arm s i)
/-- Generating set of deformed 2-cycle relations in `repCoordRing k p`. -/
noncomputable def deformedTwoCyclePolys (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i)
    (γ : DeformParams k p) : Set (repCoordRing k p) :=
  (Set.range fun x : Σ s : Fin 3, Fin (p s - 1) => deformedArmPoly k γ x.1 x.2) ∪
    {twoCycle k 1 ⟨0, hp 1⟩ - twoCycle k 0 ⟨0, hp 0⟩ - C γ.a,
     twoCycle k 1 ⟨0, hp 1⟩ - twoCycle k 2 ⟨0, hp 2⟩ - C γ.b,
     twoCycle k 0 ⟨p 0 - 1, Nat.sub_lt (hp 0) one_pos⟩ -
       twoCycle k 1 ⟨p 1 - 1, Nat.sub_lt (hp 1) one_pos⟩ - C γ.A,
     twoCycle k 2 ⟨p 2 - 1, Nat.sub_lt (hp 2) one_pos⟩ -
       twoCycle k 1 ⟨p 1 - 1, Nat.sub_lt (hp 1) one_pos⟩ - C γ.B}
/-- Ideal in `mathscrR k p` cut out by the deformed 2-cycle relations. -/
noncomputable def deformedRepIdeal (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i) (γ : DeformParams k p) :
    Ideal (mathscrR k p) := Ideal.span (mathscrRMk k p '' deformedTwoCyclePolys k p hp γ)
/-- Coordinate ring of `Rep(Λ_γ, δ)` as a quotient of `mathscrR k p`. -/
abbrev deformedRepCoordRing (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i) (γ : DeformParams k p) : Type _ :=
  mathscrR k p ⧸ deformedRepIdeal k p hp γ
/-- Combined defining ideal of `Rep(Λ_γ, δ)` inside `repCoordRing k p`. -/
noncomputable def deformedRepCoordRingTotalIdeal (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i)
    (γ : DeformParams k p) : Ideal (repCoordRing k p) :=
  Ideal.span (insert (canonicalRelPoly k p) (deformedTwoCyclePolys k p hp γ))
/-- Equivalence between `deformedRepCoordRing` and the one-step quotient of `repCoordRing`. -/
noncomputable def deformedRepCoordRingEquiv (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i)
    (γ : DeformParams k p) : deformedRepCoordRing k p hp γ ≃ₐ[k]
      (repCoordRing k p ⧸ deformedRepCoordRingTotalIdeal k p hp γ) :=
  let I := Ideal.span ({canonicalRelPoly k p} : Set (repCoordRing k p))
  let J := deformedRepIdeal k p hp γ; let T := deformedRepCoordRingTotalIdeal k p hp γ
  AlgEquiv.ofAlgHom
    (Ideal.Quotient.liftₐ J (Ideal.Quotient.liftₐ I (Ideal.Quotient.mkₐ k T) fun _ hx =>
      (Ideal.Quotient.eq_zero_iff_mem).mpr <| Ideal.span_mono (by simp) hx) fun y hy => by
      change y ∈ RingHom.ker _; refine (Ideal.span_le.mpr ?_) hy; rintro _ ⟨x, hx, rfl⟩
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span (Set.mem_insert_of_mem _ hx)))
    (Ideal.Quotient.liftₐ T ((Ideal.Quotient.mkₐ k J).comp (mathscrRMk k p)) fun x hx => by
      change x ∈ RingHom.ker _; refine (Ideal.span_le.mpr ?_) hx; rintro y (rfl | hy)
      · change Ideal.Quotient.mkₐ k J (mathscrRMk k p (canonicalRelPoly k p)) = 0
        rw [show mathscrRMk k p (canonicalRelPoly k p) = 0 from
          (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span rfl), map_zero]
      · exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span ⟨y, hy, rfl⟩))
    (by apply Ideal.Quotient.algHom_ext; ext; rfl)
    (by apply Ideal.Quotient.algHom_ext; apply Ideal.Quotient.algHom_ext; ext; rfl)
private theorem sum_fin_sub {G : Type*} [AddCommGroup G] :
    ∀ (n : ℕ) (f : ℕ → G), ∑ i : Fin n, (f i.1 - f (i.1 + 1)) = f 0 - f n
  | 0, _ => by simp
  | n + 1, f => by rw [Fin.sum_univ_castSucc]; simp [sum_fin_sub n f]
private theorem arm_diff_mem_deformedRepIdeal {p : Fin 3 → ℕ} (hp : ∀ i, 0 < p i)
    (γ : DeformParams k p) (s : Fin 3) :
    twoCycle k s ⟨0, hp s⟩ - twoCycle k s ⟨p s - 1, Nat.sub_lt (hp s) one_pos⟩ -
        C (∑ i : Fin (p s - 1), γ.arm s i) ∈ Ideal.span (deformedTwoCyclePolys k p hp γ) := by
  have hm : ∑ i : Fin (p s - 1), deformedArmPoly k γ s i ∈
      Ideal.span (deformedTwoCyclePolys k p hp γ) :=
    Ideal.sum_mem _ fun i _ => Ideal.subset_span (.inl ⟨⟨s, i⟩, rfl⟩)
  let f : ℕ → repCoordRing k p := fun j => if h : j < p s then twoCycle k s ⟨j, h⟩ else 0
  have hc : ∑ i : Fin (p s - 1), deformedArmPoly k γ s i =
      (∑ i : Fin (p s - 1), (f i.1 - f (i.1 + 1))) - ∑ i, C (γ.arm s i) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
    simp [deformedArmPoly, f, show i.1 < p s by omega, show i.1 + 1 < p s by omega]
  rw [hc, sum_fin_sub (p s - 1) f, ← map_sum] at hm
  simpa [f, hp s, Nat.sub_lt (hp s) one_pos] using hm
private theorem algebraMap_deltaEq_aux {p : Fin 3 → ℕ} (hp : ∀ i, 0 < p i) (γ : DeformParams k p)
    (s : Fin 3) {x y : repCoordRing k p} (hx : x ∈ Ideal.span (deformedTwoCyclePolys k p hp γ))
    (hy : y ∈ Ideal.span (deformedTwoCyclePolys k p hp γ)) {c : k}
    (hc : C c = -((twoCycle k s ⟨0, hp s⟩ - twoCycle k s ⟨p s - 1, Nat.sub_lt (hp s) one_pos⟩ -
        C (∑ i : Fin (p s - 1), γ.arm s i)) - (twoCycle k 1 ⟨0, hp 1⟩ -
        twoCycle k 1 ⟨p 1 - 1, Nat.sub_lt (hp 1) one_pos⟩ -
        C (∑ i : Fin (p 1 - 1), γ.arm 1 i)) + x + y)) :
    algebraMap k (deformedRepCoordRing k p hp γ) c = 0 := by
  let S := Ideal.span (deformedTwoCyclePolys k p hp γ)
  have hm' := Ideal.mem_map_of_mem (mathscrRMk k p).toRingHom <| hc ▸ S.neg_mem (S.add_mem
    (S.add_mem (S.sub_mem (arm_diff_mem_deformedRepIdeal k hp γ s)
      (arm_diff_mem_deformedRepIdeal k hp γ 1)) hx) hy)
  change algebraMap (mathscrR k p) _ (mathscrRMk k p (C c)) = 0
  rw [Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem]; rwa [Ideal.map_span] at hm'
/-- Image of `deltaEqOne k p γ` vanishes in `deformedRepCoordRing k p hp γ`. -/
theorem algebraMap_deltaEqOne_eq_zero (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i) (γ : DeformParams k p) :
    algebraMap k (deformedRepCoordRing k p hp γ) (deltaEqOne k p γ) = 0 :=
  algebraMap_deltaEq_aux k hp γ 0 (Ideal.subset_span (.inr (.inl rfl)))
    (Ideal.subset_span (.inr (.inr (.inr (.inl rfl)))))
    (by simp only [deltaEqOne, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_sub]; ring)
/-- Image of `deltaEqTwo k p γ` vanishes in `deformedRepCoordRing k p hp γ`. -/
theorem algebraMap_deltaEqTwo_eq_zero (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i) (γ : DeformParams k p) :
    algebraMap k (deformedRepCoordRing k p hp γ) (deltaEqTwo k p γ) = 0 :=
  algebraMap_deltaEq_aux k hp γ 2 (Ideal.subset_span (.inr (.inr (.inl rfl))))
    (Ideal.subset_span (.inr (.inr (.inr (.inr rfl)))))
    (by simp only [deltaEqTwo, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_sub]; ring)
end RepCoordRings

section RepTrace
/-- Over a field, the deformed representation coordinate ring is trivial whenever `γ ∉ Δ`. -/
theorem subsingleton_deformedRepCoordRing_of_notMem_deltaSubspace (k : Type*) [Field k]
    (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i) {γ : DeformParams k p} (hγ : γ ∉ deltaSubspace k p) :
    Subsingleton (deformedRepCoordRing k p hp γ) := by
  rw [mem_deltaSubspace_iff, not_and_or] at hγ; refine subsingleton_of_zero_eq_one (Eq.symm ?_)
  rcases hγ with h | h
  · have hm := congrArg (algebraMap k _ (deltaEqOne k p γ)⁻¹ * ·)
      (algebraMap_deltaEqOne_eq_zero k p hp γ); simpa [← map_mul, inv_mul_cancel₀ h] using hm
  · have hm := congrArg (algebraMap k _ (deltaEqTwo k p γ)⁻¹ * ·)
      (algebraMap_deltaEqTwo_eq_zero k p hp γ); simpa [← map_mul, inv_mul_cancel₀ h] using hm
section TraceHelpers
open TauCeti TauCeti.QuiverRep TauCeti.PathAlgebra DirectSum LinearMap
variable {k : Type*} [Field k] {p : Fin 3 → ℕ} (M : QuiverRep k (DoubledStarQuiver p))
private noncomputable def endTraceAt (v : StarVertex p)
    (T : Module.End k (DirectSum (DoubledStarQuiver p) (vertexSpace k (DoubledStarQuiver p) M))) :
    k := trace k _ ((component k _ _ (Quiver.Symmetrify.of.obj v)).comp
  (T.comp (lof k _ _ (Quiver.Symmetrify.of.obj v))))
private theorem vertexSpace_finite (hdim : dimVector M = fun _ => 1) (v : StarVertex p) :
    Module.Finite k (vertexSpace k (DoubledStarQuiver p) M (Quiver.Symmetrify.of.obj v)) :=
  Module.finite_of_finrank_pos (by
    have hfin : Module.finrank k (vertexSpace k (DoubledStarQuiver p) M
        (Quiver.Symmetrify.of.obj v)) = 1 := (dimVector_apply M _).symm.trans (congrFun hdim _)
    exact hfin ▸ one_pos)
private theorem endTraceAt_idem (hdim : dimVector M = fun _ => 1) (v : StarVertex p) :
    endTraceAt M v (toEnd k (DoubledStarQuiver p) M (doubledVertexIdem k v)) = 1 := by
  have hfin : Module.finrank k (vertexSpace k (DoubledStarQuiver p) M
      (Quiver.Symmetrify.of.obj v)) = 1 := (dimVector_apply M _).symm.trans (congrFun hdim _)
  have := vertexSpace_finite M hdim v
  have hc : (component k _ _ (Quiver.Symmetrify.of.obj v)).comp ((toEnd k _ M
      (doubledVertexIdem k v)).comp (lof k _ _ (Quiver.Symmetrify.of.obj v))) = .id := by
    ext z; simp only [comp_apply, doubledVertexIdem, vertexIdempotent_eq_ofPath,
      toEnd_ofPath_mk, mapₗ_nil, LinearMap.id_apply, component.lof_self]
  rw [endTraceAt, hc, trace_id, hfin, Nat.cast_one]
private theorem endTraceAt_d_mul_u (hdim : dimVector M = fun _ => 1)
    (s : Fin 3) (j : Fin (p s)) :
    endTraceAt M (arrowTarget p s j) (toEnd k _ M (dAlg k s j * uAlg k s j)) =
      endTraceAt M (arrowSource p s j) (toEnd k _ M (uAlg k s j * dAlg k s j)) := by
  have := vertexSpace_finite M hdim (arrowTarget p s j)
  have := vertexSpace_finite M hdim (arrowSource p s j)
  have hc {u v : StarVertex p}
      (e₁ : (Quiver.Symmetrify.of.obj u : DoubledStarQuiver p) ⟶ Quiver.Symmetrify.of.obj v)
      (e₂ : (Quiver.Symmetrify.of.obj v : DoubledStarQuiver p) ⟶ Quiver.Symmetrify.of.obj u) :
      (component k _ _ (Quiver.Symmetrify.of.obj v)).comp ((toEnd k _ M
        (ofArrow e₁ * ofArrow e₂)).comp (lof k _ _ _)) =
        (mapₗ k _ M e₁.toPath).comp (mapₗ k _ M e₂.toPath) := by
    ext z; rw [ofArrow_eq_ofPath, ofArrow_eq_ofPath, ofPath_mul_ofPath_of_comp, comp_apply,
      comp_apply, toEnd_ofPath_mk, comp_apply, comp_apply, component.lof_self, component.lof_self,
      mapₗ_comp]
  rw [endTraceAt, endTraceAt, dAlg, uAlg, hc (downHom p s j) (upHom p s j),
    hc (upHom p s j) (downHom p s j)]; exact trace_comp_comm' _ _
end TraceHelpers
/-- No `(1, …, 1)`-dimensional representation of `Q` satisfies `Λ_γ` when `γ ∉ Δ`. -/
theorem not_exists_quiverRep_one_of_notMem_deltaSubspace (k : Type*) [Field k]
    (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i) {γ : DeformParams k p} (hγ : γ ∉ deltaSubspace k p) :
    ¬ ∃ M : TauCeti.QuiverRep k (DoubledStarQuiver p), TauCeti.dimVector M = (fun _ => 1) ∧
      ∀ r ∈ deformedRelatorSet k p hp γ,
        TauCeti.QuiverRep.toEnd k (DoubledStarQuiver p) M r = 0 := by
  rintro ⟨M, hdim, hrel⟩; let φ := TauCeti.QuiverRep.toEnd k (DoubledStarQuiver p) M
  let tr s j := endTraceAt M (arrowSource p s j) (φ (uAlg k s j * dAlg k s j))
  have hsub v S T : endTraceAt M v (S - T) = endTraceAt M v S - endTraceAt M v T := by
    simp only [endTraceAt, LinearMap.comp_sub, LinearMap.sub_comp, map_sub]
  have hsmul v (c : k) T : endTraceAt M v (c • T) = c * endTraceAt M v T := by
    simp only [endTraceAt, LinearMap.comp_smul, LinearMap.smul_comp, map_smul, smul_eq_mul]
  have hrs v r (hr : r ∈ deformedRelatorSet k p hp γ) : endTraceAt M v (φ r) = 0 := by
    simp [φ, hrel r hr, endTraceAt]
  have hsum (s : Fin 3) : tr s ⟨0, hp s⟩ - tr s ⟨p s - 1, Nat.sub_lt (hp s) one_pos⟩ =
      ∑ i : Fin (p s - 1), γ.arm s i := by
    let f : ℕ → k := fun j => if h : j < p s then tr s ⟨j, h⟩ else 0
    have heq : ∑ i : Fin (p s - 1), (f i.1 - f (i.1 + 1)) = ∑ i, γ.arm s i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have h0 : endTraceAt M (.arm s i) (φ (deformedArmRel k γ s i)) = 0 :=
        hrs (.arm s i) _ (.inl ⟨⟨s, i⟩, rfl⟩)
      rw [deformedArmRel, map_sub, map_sub, map_smul, hsub, hsub, hsmul,
        endTraceAt_idem M hdim] at h0
      nth_rw 1 [show (.arm s i : StarVertex p) = arrowTarget p s ⟨i.1, by omega⟩ by
        simp [arrowTarget, show i.1 + 1 < p s by omega]] at h0
      rw [endTraceAt_d_mul_u M hdim] at h0
      nth_rw 1 [show (.arm s i : StarVertex p) = arrowSource p s ⟨i.1 + 1, by omega⟩ by
        simp [arrowSource]] at h0
      simp only [f, show i.1 < p s by omega, show i.1 + 1 < p s by omega, ↓reduceDIte]
      linear_combination h0
    rw [sum_fin_sub] at heq; simpa [f, hp s, Nat.sub_lt (hp s) one_pos] using heq
  have ha := hrs .top _ (.inr (.inl rfl)); have hb := hrs .top _ (.inr (.inr (.inl rfl)))
  have hc := hrs .bot _ (.inr (.inr (.inr (.inl rfl))))
  have hd := hrs .bot _ (.inr (.inr (.inr (.inr (.inl rfl)))))
  have htop s : endTraceAt M .top (φ (uAlg k s ⟨0, hp s⟩ * dAlg k s ⟨0, hp s⟩)) =
      tr s ⟨0, hp s⟩ := by dsimp only [tr]; rw [arrowSource_zero p s (hp s)]
  have hbot s : endTraceAt M .bot (φ (dAlg k s ⟨p s - 1, Nat.sub_lt (hp s) one_pos⟩ *
      uAlg k s ⟨p s - 1, Nat.sub_lt (hp s) one_pos⟩)) =
      tr s ⟨p s - 1, Nat.sub_lt (hp s) one_pos⟩ :=
    (arrowTarget_last p s (hp s)) ▸ endTraceAt_d_mul_u M hdim s _
  have hidem : ∀ v, endTraceAt M v (φ (doubledVertexIdem k v)) = 1 := endTraceAt_idem M hdim
  simp only [map_sub, map_smul, hsub, hsmul, hidem, htop, hbot] at ha hb hc hd
  apply hγ; simp only [mem_deltaSubspace_iff, deltaEqOne, deltaEqTwo, LinearMap.coe_mk,
    AddHom.coe_mk]
  exact ⟨by linear_combination -(hsum 0) + hsum 1 - ha - hc,
    by linear_combination -(hsum 2) + hsum 1 - hb - hd⟩
end RepTrace

/-! ### Torus Action and Character Grading -/
section TorusAndGrading
open MvPolynomial
/-- Vertex torus group `G = ∏_{v ∈ Q₀} kˣ`. -/
abbrev TorusG (k : Type*) [CommMonoid k] (p : Fin 3 → ℕ) : Type _ := StarVertex p → kˣ
/-- `ℤ`-valued torus character lattice `X*(G) = StarVertex p → ℤ`. -/
abbrev WeightMap (p : Fin 3 → ℕ) : Type := StarVertex p → ℤ
/-- Fundamental torus character `e_v` supported at vertex `v`. -/
def vertexWeight (p : Fin 3 → ℕ) (v : StarVertex p) : WeightMap p := Pi.single v 1
/-- Character weight of an arrow `e`: `head - tail`. -/
def arrowWeight (p : Fin 3 → ℕ) (e : DoubledArrow p) : WeightMap p :=
  vertexWeight p (doubledArrowHead p e) - vertexWeight p (doubledArrowTail p e)
/-- Character weight of an exponent monomial `d : DoubledArrow p →₀ ℕ`. -/
noncomputable def monomialWeight (p : Fin 3 → ℕ) (d : DoubledArrow p →₀ ℕ) : WeightMap p :=
  Finsupp.weight (arrowWeight p) d
/-- Evaluation of a torus element `μ : TorusG k p` at a character `w : WeightMap p`. -/
def torusChar (k : Type*) [CommMonoid k] {p : Fin 3 → ℕ} (μ : TorusG k p) (w : WeightMap p) : kˣ :=
  ∏ v : StarVertex p, (μ v) ^ (w v)
private theorem torusChar_add {k : Type*} [CommMonoid k] {p : Fin 3 → ℕ} (μ : TorusG k p)
    (w₁ w₂ : WeightMap p) : torusChar k μ (w₁ + w₂) = torusChar k μ w₁ * torusChar k μ w₂ := by
  simp [torusChar, zpow_add, Finset.prod_mul_distrib]
private theorem torusChar_nsmul {k : Type*} [CommMonoid k] {p : Fin 3 → ℕ} (μ : TorusG k p)
    (n : ℕ) (w : WeightMap p) : torusChar k μ (n • w) = (torusChar k μ w) ^ n := by
  simp [torusChar, mul_comm (n : ℤ), zpow_mul, zpow_natCast, Finset.prod_pow]
private theorem torusChar_sum {k : Type*} [CommMonoid k] {p : Fin 3 → ℕ} {ι : Type*}
    (μ : TorusG k p) (s : Finset ι) (g : ι → WeightMap p) :
    torusChar k μ (∑ i ∈ s, g i) = ∏ i ∈ s, torusChar k μ (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [torusChar]
  | insert _ _ hns ih => rw [Finset.sum_insert hns, torusChar_add, ih, Finset.prod_insert hns]
/-- Character evaluation at `arrowWeight p e` equals `(μ (tail e))⁻¹ * μ (head e)`. -/
theorem torusChar_arrowWeight {k : Type*} [CommMonoid k] {p : Fin 3 → ℕ} (μ : TorusG k p)
    (e : DoubledArrow p) :
    torusChar k μ (arrowWeight p e) = (μ (doubledArrowTail p e))⁻¹ * μ (doubledArrowHead p e) := by
  have hvw : ∀ u, torusChar k μ (vertexWeight p u) = μ u := fun u => by
    simp [torusChar, vertexWeight, Pi.single_apply]
  have hsub : ∀ w₁ w₂, torusChar k μ (w₁ - w₂) = torusChar k μ w₁ * (torusChar k μ w₂)⁻¹ :=
    fun _ _ => by simp [torusChar, zpow_sub, Finset.prod_mul_distrib]
  rw [arrowWeight, hsub, hvw, hvw, mul_comm]
variable (k : Type*) [CommRing k]
/-- Algebra endomorphism of `repCoordRing k p`: `μ • X e = (μ_{t(e)}⁻¹ μ_{h(e)}) X e`. -/
noncomputable def torusActionHom {p : Fin 3 → ℕ} (μ : TorusG k p) :
    repCoordRing k p →ₐ[k] repCoordRing k p := aeval fun e =>
  C (((μ (doubledArrowTail p e))⁻¹ * μ (doubledArrowHead p e) : kˣ) : k) * X e
/-- Evaluation of `torusActionHom` on a coordinate indeterminate. -/
@[simp] theorem torusActionHom_X {p : Fin 3 → ℕ} (μ : TorusG k p) (e : DoubledArrow p) :
    torusActionHom k μ (X e) =
      C (((μ (doubledArrowTail p e))⁻¹ * μ (doubledArrowHead p e) : kˣ) : k) * X e := aeval_X _ e
/-- `torusActionHom` fixes constant polynomials. -/
theorem torusActionHom_C {p : Fin 3 → ℕ} (μ : TorusG k p) (c : k) :
    torusActionHom k μ (C c) = C c := by simp [torusActionHom]
/-- `MulSemiringAction` of `TorusG k p` on `repCoordRing k p`. -/
noncomputable instance instMulSemiringActionRepCoordRing (p : Fin 3 → ℕ) :
    MulSemiringAction (TorusG k p) (repCoordRing k p) where
  smul μ := torusActionHom k μ
  one_smul f := DFunLike.congr_fun (algHom_ext fun _ => by simp : torusActionHom k 1 = .id k _) f
  mul_smul μ ν f := DFunLike.congr_fun (algHom_ext fun _ => by
    simp only [AlgHom.comp_apply, torusActionHom_X, map_mul, torusActionHom_C, Pi.mul_apply,
      mul_inv_rev, Units.val_mul]; ring :
    torusActionHom k (μ * ν) = (torusActionHom k μ).comp (torusActionHom k ν)) f
  smul_add _ := map_add _; smul_zero _ := map_zero _
  smul_one _ := map_one _; smul_mul _ := map_mul _
/-- Torus action commutes with `k`-scalar multiplication on `repCoordRing k p`. -/
instance instSMulCommClassRepCoordRing (p : Fin 3 → ℕ) :
    SMulCommClass (TorusG k p) k (repCoordRing k p) :=
  ⟨fun _ c x => show torusActionHom k _ (c • x) = _ from map_smul _ c x⟩
/-- Definitional unfolding of the torus scalar action on `repCoordRing k p`. -/
theorem torusAction_smul_def {p : Fin 3 → ℕ} (μ : TorusG k p) (f : repCoordRing k p) :
    μ • f = torusActionHom k μ f := rfl
/-- Torus action on an indeterminate `MvPolynomial.X e` in `repCoordRing k p`. -/
@[simp] theorem torusAction_X {p : Fin 3 → ℕ} (μ : TorusG k p) (e : DoubledArrow p) :
    μ • (X e : repCoordRing k p) =
      C (((μ (doubledArrowTail p e))⁻¹ * μ (doubledArrowHead p e) : kˣ) : k) * X e :=
  torusActionHom_X k μ e
/-- Torus action fixes constants `MvPolynomial.C c`. -/
@[simp] theorem torusAction_C {p : Fin 3 → ℕ} (μ : TorusG k p) (c : k) :
    μ • (C c : repCoordRing k p) = C c := torusActionHom_C k μ c
/-- Every 2-cycle monomial `d_{s,j} u_{s,j}` is invariant under `TorusG k p`. -/
@[simp] theorem torusAction_twoCycle {p : Fin 3 → ℕ} (μ : TorusG k p)
    (s : Fin 3) (j : Fin (p s)) : μ • twoCycle k s j = twoCycle k s j := by
  simp only [twoCycle, dVar, uVar, smul_mul', torusAction_X, doubledArrowTail, doubledArrowHead]
  rw [mul_mul_mul_comm, ← C_mul, ← Units.val_mul, show ((μ (arrowSource p s j))⁻¹ *
      μ (arrowTarget p s j)) * ((μ (arrowTarget p s j))⁻¹ * μ (arrowSource p s j)) = 1 by
    rw [mul_assoc, mul_inv_cancel_left, inv_mul_cancel], Units.val_one, map_one, one_mul]
private theorem prod_fin_inv_mul {G : Type*} [CommGroup G] :
    ∀ (n : ℕ) (g : ℕ → G), ∏ i : Fin n, (g i.1)⁻¹ * g (i.1 + 1) = (g 0)⁻¹ * g n
  | 0, _ => by simp
  | n + 1, g => by rw [Fin.prod_univ_castSucc]; simp [prod_fin_inv_mul n g, mul_assoc]
/-- Downward arm product `D_s` scales by `(μ .top)⁻¹ * μ .bot` under `TorusG k p`. -/
theorem torusAction_downPoly {p : Fin 3 → ℕ} (μ : TorusG k p) {s : Fin 3} (hs : 0 < p s) :
    μ • downPoly k p s = C (((μ .top)⁻¹ * μ .bot : kˣ) : k) * downPoly k p s := by
  rw [torusAction_smul_def, downPoly, map_prod]
  simp only [dVar, torusActionHom_X, doubledArrowTail, doubledArrowHead, Finset.prod_mul_distrib]
  rw [← map_prod, ← Units.coe_prod,
    Finset.prod_congr rfl fun j _ => by rw [arrowSource_eq_armVertex, arrowTarget_eq_armVertex],
    prod_fin_inv_mul (p s) (fun m => μ (armVertex p s m)), armVertex_zero, armVertex_self p s hs]
/-- Under the vertex torus action, `canonicalRelPoly` scales by `(μ .top)⁻¹ * μ .bot`. -/
theorem torusAction_canonicalRelPoly {p : Fin 3 → ℕ} (hp : ∀ i, 0 < p i) (μ : TorusG k p) :
    μ • canonicalRelPoly k p = C (((μ .top)⁻¹ * μ .bot : kˣ) : k) * canonicalRelPoly k p := by
  simp only [canonicalRelPoly, smul_add, smul_sub, torusAction_downPoly k μ (hp 0),
    torusAction_downPoly k μ (hp 1), torusAction_downPoly k μ (hp 2)]; ring
/-- Induced torus `k`-algebra automorphism on `mathscrR k p`. -/
noncomputable def torusMathscrRHom {p : Fin 3 → ℕ} (hp : ∀ i, 0 < p i) (μ : TorusG k p) :
    mathscrR k p →ₐ[k] mathscrR k p :=
  Ideal.Quotient.liftₐ _ ((mathscrRMk k p).comp (torusActionHom k μ)) fun f hf => by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hf
    change mathscrRMk k p (torusActionHom k μ (canonicalRelPoly k p * q)) = 0
    rw [map_mul, ← torusAction_smul_def, torusAction_canonicalRelPoly k hp μ, map_mul, map_mul,
      show mathscrRMk k p (canonicalRelPoly k p) = 0 from
        (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span rfl), mul_zero, zero_mul]
/-- Compatibility of `torusMathscrRHom` with `mathscrRMk`. -/
@[simp] theorem torusMathscrRHom_mk {p : Fin 3 → ℕ} (hp : ∀ i, 0 < p i) (μ : TorusG k p)
    (f : repCoordRing k p) : torusMathscrRHom k hp μ (mathscrRMk k p f) = mathscrRMk k p (μ • f) :=
  rfl
/-- `MulSemiringAction` of `TorusG k p` on `mathscrR k p`. -/
noncomputable instance instMulSemiringActionMathscrR (p : Fin 3 → ℕ) [Fact (∀ i, 0 < p i)] :
    MulSemiringAction (TorusG k p) (mathscrR k p) where
  smul μ := torusMathscrRHom k Fact.out μ
  one_smul x := Quotient.inductionOn x fun f => congrArg _ (one_smul (TorusG k p) f)
  mul_smul μ ν x := Quotient.inductionOn x fun f => congrArg _ (mul_smul μ ν f)
  smul_add _ := map_add _; smul_zero _ := map_zero _
  smul_one _ := map_one _; smul_mul _ := map_mul _
/-- Torus action commutes with `k`-scalar multiplication on `mathscrR k p`. -/
instance instSMulCommClassMathscrR (p : Fin 3 → ℕ) [Fact (∀ i, 0 < p i)] :
    SMulCommClass (TorusG k p) k (mathscrR k p) :=
  ⟨fun _ c x => show torusMathscrRHom k Fact.out _ (c • x) = _ from map_smul _ c x⟩
/-- Every deformed 2-cycle generator in `deformedTwoCyclePolys` is `TorusG`-invariant. -/
theorem torusAction_deformedTwoCyclePolys {p : Fin 3 → ℕ} {hp : ∀ i, 0 < p i}
    {γ : DeformParams k p} (μ : TorusG k p) {f : repCoordRing k p}
    (hf : f ∈ deformedTwoCyclePolys k p hp γ) : μ • f = f := by
  rcases hf with ⟨⟨s, i⟩, rfl⟩ | rfl | rfl | rfl | rfl <;> simp [deformedArmPoly, smul_sub]
/-- Induced torus `k`-algebra automorphism on `deformedRepCoordRing k p hp γ`. -/
noncomputable def torusDeformedRepHom {p : Fin 3 → ℕ} (hp : ∀ i, 0 < p i) (γ : DeformParams k p)
    (μ : TorusG k p) : deformedRepCoordRing k p hp γ →ₐ[k] deformedRepCoordRing k p hp γ :=
  Ideal.Quotient.liftₐ (deformedRepIdeal k p hp γ)
    ((Ideal.Quotient.mkₐ k (deformedRepIdeal k p hp γ)).comp (torusMathscrRHom k hp μ))
    fun y hy => by
      change y ∈ RingHom.ker _; refine (Ideal.span_le.mpr ?_) hy; rintro _ ⟨f, hf, rfl⟩
      change Ideal.Quotient.mkₐ k _ (torusMathscrRHom k hp μ (mathscrRMk k p f)) = 0
      rw [torusMathscrRHom_mk, torusAction_deformedTwoCyclePolys k μ hf]
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span ⟨f, hf, rfl⟩)
/-- Compatibility of `torusDeformedRepHom` with quotient projection. -/
@[simp] theorem torusDeformedRepHom_mk {p : Fin 3 → ℕ} (hp : ∀ i, 0 < p i)
    (γ : DeformParams k p) (μ : TorusG k p) (y : mathscrR k p) :
    torusDeformedRepHom k hp γ μ (Ideal.Quotient.mk (deformedRepIdeal k p hp γ) y) =
      Ideal.Quotient.mk (deformedRepIdeal k p hp γ) (torusMathscrRHom k hp μ y) := rfl
/-- `MulSemiringAction` of `TorusG k p` on `deformedRepCoordRing k p hp γ`. -/
noncomputable instance instMulSemiringActionDeformedRepCoordRing (p : Fin 3 → ℕ)
    {hp : ∀ i, 0 < p i} (γ : DeformParams k p) :
    MulSemiringAction (TorusG k p) (deformedRepCoordRing k p hp γ) where
  smul μ := torusDeformedRepHom k hp γ μ
  one_smul x := Quotient.inductionOn x fun y => Quotient.inductionOn y fun f =>
    congrArg (fun z : repCoordRing k p => (⟦⟦z⟧⟧ : _)) (one_smul (TorusG k p) f)
  mul_smul μ ν x := Quotient.inductionOn x fun y => Quotient.inductionOn y fun f =>
    congrArg (fun z : repCoordRing k p => (⟦⟦z⟧⟧ : _)) (mul_smul μ ν f)
  smul_add _ := map_add _; smul_zero _ := map_zero _
  smul_one _ := map_one _; smul_mul _ := map_mul _
/-- Torus action commutes with `k`-scalar multiplication on `deformedRepCoordRing k p hp γ`. -/
instance instSMulCommClassDeformedRepCoordRing (p : Fin 3 → ℕ) {hp : ∀ i, 0 < p i}
    (γ : DeformParams k p) : SMulCommClass (TorusG k p) k (deformedRepCoordRing k p hp γ) :=
  ⟨fun _ c x => show torusDeformedRepHom k hp γ _ (c • x) = _ from map_smul _ c x⟩
/-- `downPoly k p s` is weighted homogeneous of character `bot - top`. -/
theorem downPoly_isWeightedHomogeneous {p : Fin 3 → ℕ} {s : Fin 3} (hs : 0 < p s) :
    (downPoly k p s).IsWeightedHomogeneous (arrowWeight p)
      (vertexWeight p .bot - vertexWeight p .top) := by
  have hc : ∑ j : Fin (p s), arrowWeight p (.inl ⟨s, j⟩) = -(∑ j : Fin (p s),
      (vertexWeight p (armVertex p s j.1) - vertexWeight p (armVertex p s (j.1 + 1)))) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by
      simp [arrowWeight, doubledArrowHead, doubledArrowTail, arrowSource_eq_armVertex,
        arrowTarget_eq_armVertex]
  rw [← neg_sub (vertexWeight p .top) (vertexWeight p .bot), ← armVertex_zero p s,
    ← armVertex_self p s hs, ← sum_fin_sub (p s) (fun m => vertexWeight p (armVertex p s m)), ← hc]
  exact IsWeightedHomogeneous.prod Finset.univ _ _ fun j _ => isWeightedHomogeneous_X _ _ _
/-- `canonicalRelPoly k p` is weighted homogeneous of character `bot - top`. -/
theorem canonicalRelPoly_isWeightedHomogeneous {p : Fin 3 → ℕ} (hp : ∀ i, 0 < p i) :
    (canonicalRelPoly k p).IsWeightedHomogeneous (arrowWeight p)
      (vertexWeight p .bot - vertexWeight p .top) :=
  ((downPoly_isWeightedHomogeneous k (hp 0)).sub (downPoly_isWeightedHomogeneous k (hp 1))).add
    (downPoly_isWeightedHomogeneous k (hp 2))
/-- Each 2-cycle `d_{s,j} u_{s,j}` is weighted homogeneous of weight `0`. -/
theorem twoCycle_isWeightedHomogeneous {p : Fin 3 → ℕ} (s : Fin 3) (j : Fin (p s)) :
    (twoCycle k s j).IsWeightedHomogeneous (arrowWeight p) 0 := by
  have h : arrowWeight p (.inl ⟨s, j⟩) + arrowWeight p (.inr ⟨s, j⟩) = 0 := by
    simp only [arrowWeight, doubledArrowHead, doubledArrowTail]; abel
  rw [twoCycle, ← h]; exact (isWeightedHomogeneous_X _ _ _).mul (isWeightedHomogeneous_X _ _ _)
/-- Every deformed 2-cycle polynomial in `deformedTwoCyclePolys` has weight `0`. -/
theorem deformedTwoCyclePolys_isWeightedHomogeneous {p : Fin 3 → ℕ} (hp : ∀ i, 0 < p i)
    (γ : DeformParams k p) {f : repCoordRing k p} (hf : f ∈ deformedTwoCyclePolys k p hp γ) :
    f.IsWeightedHomogeneous (arrowWeight p) 0 := by
  rcases hf with ⟨⟨s, i⟩, rfl⟩ | rfl | rfl | rfl | rfl <;>
    exact ((twoCycle_isWeightedHomogeneous k _ _).sub
      (twoCycle_isWeightedHomogeneous k _ _)).sub (isWeightedHomogeneous_C _ _)
/-- A weighted homogeneous polynomial of character `w` scales under `μ` by `torusChar k μ w`. -/
theorem torusAction_of_isWeightedHomogeneous {p : Fin 3 → ℕ} (μ : TorusG k p) {w : WeightMap p}
    {f : repCoordRing k p} (hf : f.IsWeightedHomogeneous (arrowWeight p) w) :
    μ • f = C ((torusChar k μ w : kˣ) : k) * f := by
  induction hf using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add _ _ _ _ ihp ihq => simp [smul_add, ihp, ihq, mul_add]
  | monomial d r hd =>
    have hchar : ∏ e ∈ d.support, torusChar k μ (arrowWeight p e) ^ d e = torusChar k μ w := by
      rw [← hd, Finsupp.weight_apply, Finsupp.sum, torusChar_sum]
      exact Finset.prod_congr rfl fun e _ => (torusChar_nsmul μ (d e) _).symm
    have hprod : ∏ e ∈ d.support, torusActionHom k μ (X e ^ d e) =
        C ((torusChar k μ w : kˣ) : k) * ∏ e ∈ d.support, (X e : repCoordRing k p) ^ d e := by
      rw [Finset.prod_congr rfl fun e _ => by rw [map_pow, torusActionHom_X, mul_pow,
          ← torusChar_arrowWeight, ← map_pow, ← Units.val_pow_eq_pow_val],
        Finset.prod_mul_distrib, ← map_prod, ← Units.coe_prod, hchar]
    rw [monomial_eq, C_mul', Algebra.smul_def, algebraMap_eq, Finsupp.prod,
      torusAction_smul_def, map_mul, map_prod, hprod, torusActionHom_C]; ring
/-- The defining ideal `Ideal.span {canonicalRelPoly k p}` is homogeneous for `arrowWeight p`. -/
theorem canonicalRelIdeal_isHomogeneous {p : Fin 3 → ℕ} (hp : ∀ i, 0 < p i) :
    let _ := weightedGradedAlgebra k (arrowWeight p)
    (Ideal.span {canonicalRelPoly k p} : Ideal (repCoordRing k p)).IsHomogeneous
      (weightedHomogeneousSubmodule k (arrowWeight p)) :=
  let _ := weightedGradedAlgebra k (arrowWeight p)
  Ideal.homogeneous_span _ _ fun _ hf =>
    (Set.mem_singleton_iff.mp hf) ▸ ⟨_, canonicalRelPoly_isWeightedHomogeneous k hp⟩
end TorusAndGrading
end Papers.arxiv_2309_02982
