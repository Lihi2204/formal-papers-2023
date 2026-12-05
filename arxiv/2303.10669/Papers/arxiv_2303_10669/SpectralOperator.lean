module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ravshan Ashurov and Oqila Mukhiddinova, "Inverse problem of determining the order of the
fractional derivative in the Rayleigh-Stokes equation", arXiv:2303.10669 (v1),
https://arxiv.org/abs/2303.10669. Original paper copyright (c) 2023 Ravshan Ashurov and Oqila
Mukhiddinova, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.UnboundedOperator.HarmonicOscillator1D
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Order.Northcott
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Compact

import Mathlib.Analysis.PSeries
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SpectralCutoff
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
import TauCeti.Order.Northcott.Enumeration

/-!
# Positive Self-Adjoint Operators with Compact Inverse and Spectral Functional Calculus

This module formalizes the abstract elliptic operator framework and concrete model operators of
Ravshan Ashurov and Oqila Mukhiddinova, *"Inverse problem of determining the order of the
fractional derivative in the Rayleigh-Stokes equation"* (`arXiv:2303.10669v1`, Section 2 and
Section 7).

Let $H$ be a Hilbert space over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ and let
$A : D(A) \subseteq H \to H$ be a self-adjoint partial linear map (`LinearPMap`) that is strictly
positive on nonzero vectors in $D(A)$ and admits a compact resolvent at $0$. Diagonalizing the
injective compact self-adjoint inverse $K = -R(0, A) = A^{-1}$ yields a complete orthonormal
eigenbasis $\{v_i\}$ with strictly positive eigenvalues $\{\lambda_i\}$ satisfying the Northcott
finiteness property, characterizes $D(A)$ by square-summability of
$(\lambda_i \langle v_i, u \rangle)$, identifies the canonical least eigenvalue
$\lambda_1 = \|R(0, A)\|^{-1}$, and enumerates the spectrum in nondecreasing order
$0 < \lambda_0 \le \lambda_1 \le \cdots \to +\infty$ whenever $A$ is unbounded. We also construct
the basis-independent spectral functional calculus $\Phi(A)$ of Section 7.3 and instantiate the
theory on:
1. an infinite-dimensional Sturm--Liouville diagonal operator on $\ell^2(\mathbb{N}, \mathbb{R})$,
2. the one-dimensional quantum harmonic oscillator $-\frac{d^2}{dx^2} + x^2$ on
   $L^2(\mathbb{R}, \mathbb{C})$, and
3. positive-definite symmetric matrices on $\mathbb{R}^N$ (`EuclideanSpace ℝ (Fin N)`).

## Main declarations

- `IsPositiveCompactInv LinearPMap`: predicate that `A : H →ₗ.[𝕜] H` is self-adjoint, strictly
  positive on nonzero domain vectors, invertible at `0`, and has compact resolvent at `0`.
- `IsUnbounded LinearPMap`: predicate that `A` admits no uniform operator norm bound on `A.domain`.
- `firstEigenvalue LinearPMap`: the canonical least eigenvalue `(‖A.resolvent 0‖)⁻¹` of `A`, with
  positivity `IsPositiveCompactInv.firstEigenvalue_pos`, lower bound
  `IsPositiveCompactInv.firstEigenvalue_le`, and attainment
  `IsPositiveCompactInv.exists_eq_firstEigenvalue`.
- `IsEigenbasisOf LinearPMap`: complete orthonormal eigenbasis with strictly positive Northcott
  eigenvalues, with existence `IsPositiveCompactInv.exists_isEigenbasisOf`, domain characterization
  `IsPositiveCompactInv.mem_domain_iff_summable`, spectral expansion
  `IsPositiveCompactInv.hasSum_apply`, unboundedness criterion
  `IsPositiveCompactInv.isUnbounded_iff_infinite`, and nondecreasing `ℕ`-enumeration
  `IsPositiveCompactInv.exists_nat_eigenbasis`.
- `spectralMap LinearPMap`: basis-independent spectral functional calculus $\Phi(A)$ for
  `Φ : ℝ → ℝ`, with `mem_spectralMap_domain_iff`, `repr_spectralMap_apply`,
  `hasSum_spectralMap_apply`, `norm_sq_spectralMap_apply`, `spectralMap_const_one_domain`,
  `spectralMap_const_one_apply`, and `spectralMap_id`.
- `harmonicDiagOp`: unbounded positive self-adjoint operator on
  `lp (fun _ : ℕ ↦ ℝ) 2` with eigenvalues `n + 1`, proved to satisfy `IsPositiveCompactInv` and
  `IsUnbounded` with `firstEigenvalue = 1`.
- `isPositiveCompactInv_harmonicOscillator1D`,
  `isUnbounded_harmonicOscillator1D`,
  `firstEigenvalue_harmonicOscillator1D`: instantiation for the 1D quantum harmonic
  oscillator `TauCeti.harmonicOscillator1D` on `L²(ℝ, ℂ)`.
- `matrixRayleighOp`, `isPositiveCompactInv_matrixRayleighOp`:
  finite-dimensional positive-definite symmetric matrix instantiation on `EuclideanSpace ℝ (Fin N)`.

## Source correspondence

- **Section 2, spectral problem `\label{spectral}` and abstract operator `A`** (lines 170--192):
  `IsPositiveCompactInv LinearPMap`, `IsUnbounded LinearPMap`, `firstEigenvalue LinearPMap`,
  `IsEigenbasisOf LinearPMap`, `IsPositiveCompactInv LinearPMap.exists_isEigenbasisOf`,
  `IsPositiveCompactInv LinearPMap.hasSum_apply`,
  `IsPositiveCompactInv LinearPMap.exists_nat_eigenbasis`.
- **Section 7.1, differential and oscillator examples** (lines 699--701):
  `harmonicDiagOp`, `isPositiveCompactInv_harmonicDiagOp`,
  `isPositiveCompactInv_harmonicOscillator1D`,
  `firstEigenvalue_harmonicOscillator1D`.
- **Section 7.2, finite-dimensional symmetric matrix system** (line 703):
  `matrixRayleighOp`, `isPositiveCompactInv_matrixRayleighOp`.
- **Section 7.3, spectral functional observable `\label{ex}`** (lines 706--725):
  `spectralMap LinearPMap`, `spectralMap_const_one_domain`,
  `spectralMap_const_one_apply`, `spectralMap_id`,
  `not_spectralMap_const_one_domain_le_domain_harmonicDiagOp`.

## Formalization Notes

- **Section 7.3, lines 706--723 (`arXiv:2303.10669v1`, around `\label{ex}`)**: line 711 states a
  domain condition $D(\Phi(A)) \subseteq D(A)$ and lines 720--723 specialize this discussion to
  $\Phi(\lambda) \equiv 1$. For $\Phi(\lambda) \equiv 1$, one has $\Phi(A) = I$ with maximal domain
  $D(\Phi(A)) = H$ (`spectralMap_const_one_domain`), whereas for any unbounded operator
  $A$ under the standing assumptions of Section 2, $D(A) \subsetneq H$; in particular
  $D(\Phi(A)) \not\subseteq D(A)$ on `harmonicDiagOp`
  (`not_spectralMap_const_one_domain_le_domain_harmonicDiagOp`). Evaluating
  $\|\Phi(A) u(t_0)\|^2$ for a solution with $u(t_0) \in D(A)$ instead uses the reverse inclusion
  $D(A) \subseteq D(\Phi(A))$ (or direct membership $u(t_0) \in D(\Phi(A))$), which holds for both
  $\Phi(\lambda) \equiv 1$ and $\Phi(\lambda) = \lambda$.
-/

@[expose] public section

open Filter MeasureTheory Set LinearPMap
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap Topology

universe u

namespace Papers.arxiv_2303_10669

/-! ### 1. Core Operator Predicates and Canonical First Eigenvalue -/

section CorePredicates

variable {𝕜 : Type*} {H : Type u} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- A partial linear operator `A` on a Hilbert space `H` is unbounded if no real constant `C`
satisfies `‖A x‖ ≤ C * ‖(x : H)‖` for all `x : A.domain`. -/
def IsUnbounded (A : H →ₗ.[𝕜] H) : Prop :=
  ¬ ∃ C : ℝ, ∀ x : A.domain, ‖A x‖ ≤ C * ‖(x : H)‖

theorem isUnbounded_def (A : H →ₗ.[𝕜] H) :
    IsUnbounded A = ¬ ∃ C : ℝ, ∀ x : A.domain, ‖A x‖ ≤ C * ‖(x : H)‖ := rfl

@[simp, grind =]
theorem isUnbounded_iff (A : H →ₗ.[𝕜] H) :
    IsUnbounded A ↔ ¬ ∃ C : ℝ, ∀ x : A.domain, ‖A x‖ ≤ C * ‖(x : H)‖ := Iff.rfl

/-- The canonical first (least) eigenvalue `(‖A.resolvent 0‖)⁻¹` of a positive self-adjoint
operator `A` invertible at `0`. -/
noncomputable def firstEigenvalue (A : H →ₗ.[𝕜] H) : ℝ :=
  (‖A.resolvent 0‖)⁻¹

theorem firstEigenvalue_def (A : H →ₗ.[𝕜] H) :
    firstEigenvalue A = (‖A.resolvent 0‖)⁻¹ := rfl

/-- A Hilbert basis `b` of `H` with real family `lam` is an eigenbasis of `A` if every eigenvalue
`lam i` is strictly positive, `lam` satisfies the Northcott finiteness property, and every basis
vector `b i` lies in `A.domain` with `A (b i) = (lam i : 𝕜) • b i`. -/
def IsEigenbasisOf (A : H →ₗ.[𝕜] H) {ι : Type*} (b : HilbertBasis ι 𝕜 H) (lam : ι → ℝ) : Prop :=
  (∀ i, 0 < lam i) ∧ Northcott lam ∧
    (∀ i, ∃ hi : b i ∈ A.domain, A ⟨b i, hi⟩ = (lam i : 𝕜) • b i)

theorem isEigenbasisOf_def (A : H →ₗ.[𝕜] H) {ι : Type*} (b : HilbertBasis ι 𝕜 H)
    (lam : ι → ℝ) :
    IsEigenbasisOf A b lam =
      ((∀ i, 0 < lam i) ∧ Northcott lam ∧
        (∀ i, ∃ hi : b i ∈ A.domain, A ⟨b i, hi⟩ = (lam i : 𝕜) • b i)) := rfl

@[simp, grind =]
theorem isEigenbasisOf_iff (A : H →ₗ.[𝕜] H) {ι : Type*} (b : HilbertBasis ι 𝕜 H)
    (lam : ι → ℝ) :
    IsEigenbasisOf A b lam ↔
      (∀ i, 0 < lam i) ∧ Northcott lam ∧
        (∀ i, ∃ hi : b i ∈ A.domain, A ⟨b i, hi⟩ = (lam i : 𝕜) • b i) := Iff.rfl

/-- Every eigenvalue of an eigenbasis of `A` is strictly positive. -/
theorem IsEigenbasisOf.pos {A : H →ₗ.[𝕜] H} {ι : Type*} {b : HilbertBasis ι 𝕜 H} {lam : ι → ℝ}
    (hb : IsEigenbasisOf A b lam) (i : ι) : 0 < lam i := hb.1 i

/-- The eigenvalue family of an eigenbasis of `A` satisfies the Northcott property. -/
theorem IsEigenbasisOf.northcott {A : H →ₗ.[𝕜] H} {ι : Type*} {b : HilbertBasis ι 𝕜 H}
    {lam : ι → ℝ} (hb : IsEigenbasisOf A b lam) : Northcott lam := hb.2.1

/-- Every basis vector of an eigenbasis of `A` belongs to `A.domain`. -/
theorem IsEigenbasisOf.mem_domain {A : H →ₗ.[𝕜] H} {ι : Type*} {b : HilbertBasis ι 𝕜 H}
    {lam : ι → ℝ} (hb : IsEigenbasisOf A b lam) (i : ι) : b i ∈ A.domain := (hb.2.2 i).choose

/-- Eigenvalue equation `A (b i) = (lam i : 𝕜) • b i` on an eigenbasis of `A`. -/
theorem IsEigenbasisOf.apply_basis {A : H →ₗ.[𝕜] H} {ι : Type*} {b : HilbertBasis ι 𝕜 H}
    {lam : ι → ℝ} (hb : IsEigenbasisOf A b lam) (i : ι) :
    A ⟨b i, hb.mem_domain i⟩ = (lam i : 𝕜) • b i := (hb.2.2 i).choose_spec

private theorem nonempty_index_of_nontrivial [Nontrivial H] {ι : Type*} (b : HilbertBasis ι 𝕜 H) :
    Nonempty ι := by
  by_contra hempty
  rw [not_nonempty_iff] at hempty
  obtain ⟨x, y, hxy⟩ := exists_pair_ne H
  exact hxy (b.repr.injective (lp.ext (funext fun i ↦ hempty.elim i)))

private theorem finiteDimensional_iff_finite_of_hilbertBasis {ι : Type*}
    (b : HilbertBasis ι 𝕜 H) :
    FiniteDimensional 𝕜 H ↔ Finite ι :=
  ⟨fun _ ↦ b.orthonormal.linearIndependent.finite, fun hfin ↦ by
    let _ : Fintype ι := Fintype.ofFinite ι
    exact Module.Finite.of_basis b.toOrthonormalBasis.toBasis⟩

/-- The maximal domain of the diagonal spectral operator associated with a Hilbert basis `b`,
eigenvalue family `lam`, and real symbol `Φ : ℝ → ℝ`. -/
noncomputable def eigenbasisMapDomain {ι : Type*} (b : HilbertBasis ι 𝕜 H) (lam : ι → ℝ)
    (Φ : ℝ → ℝ) : Submodule 𝕜 H where
  carrier := {u : H | Memℓp (fun i ↦ (Φ (lam i) : 𝕜) * b.repr u i) 2}
  zero_mem' := by
    rw [Set.mem_ofPred_eq]
    have h0 : (fun i ↦ (Φ (lam i) : 𝕜) * b.repr (0 : H) i) =
        ((0 : lp (fun _ : ι ↦ 𝕜) 2) : ι → 𝕜) := funext fun i ↦ by simp
    rw [h0]; exact lp.memℓp 0
  add_mem' {u v} hu hv := by
    rw [Set.mem_ofPred_eq] at hu hv ⊢
    have hadd : (fun i ↦ (Φ (lam i) : 𝕜) * b.repr (u + v) i) =
        (fun i ↦ (Φ (lam i) : 𝕜) * b.repr u i) + fun i ↦ (Φ (lam i) : 𝕜) * b.repr v i :=
      funext fun i ↦ by
        rw [Pi.add_apply, b.repr_apply_apply, inner_add_right, ← b.repr_apply_apply,
          ← b.repr_apply_apply, mul_add]
    rw [hadd]; exact hu.add hv
  smul_mem' c {u} hu := by
    rw [Set.mem_ofPred_eq] at hu ⊢
    have hsmul : (fun i ↦ (Φ (lam i) : 𝕜) * b.repr (c • u) i) =
        fun i ↦ c • ((Φ (lam i) : 𝕜) * b.repr u i) :=
      funext fun i ↦ by
        rw [b.repr_apply_apply, inner_smul_right, ← b.repr_apply_apply, smul_eq_mul, mul_left_comm]
    rw [hsmul]; exact hu.const_smul c

/-- The diagonal partial linear operator sending `u` to `∑' i, (Φ (lam i) * b.repr u i) • b i`. -/
noncomputable def eigenbasisMap {ι : Type*} (b : HilbertBasis ι 𝕜 H) (lam : ι → ℝ)
    (Φ : ℝ → ℝ) : H →ₗ.[𝕜] H where
  domain := eigenbasisMapDomain b lam Φ
  toFun :=
    { toFun := fun u ↦ b.repr.symm ⟨fun i ↦ (Φ (lam i) : 𝕜) * b.repr (u : H) i, u.2⟩
      map_add' := fun u v ↦ b.repr.injective <| lp.ext <| funext fun i ↦ by
        rw [b.repr.apply_symm_apply, LinearIsometryEquiv.map_add, b.repr.apply_symm_apply,
          b.repr.apply_symm_apply, lp.coeFn_add, Pi.add_apply]
        change (Φ (lam i) : 𝕜) * b.repr ((u : H) + (v : H)) i =
          (Φ (lam i) : 𝕜) * b.repr (u : H) i + (Φ (lam i) : 𝕜) * b.repr (v : H) i
        rw [b.repr_apply_apply, inner_add_right, ← b.repr_apply_apply, ← b.repr_apply_apply,
          mul_add]
      map_smul' := fun c u ↦ b.repr.injective <| lp.ext <| funext fun i ↦ by
        rw [RingHom.id_apply, b.repr.apply_symm_apply, LinearIsometryEquiv.map_smul,
          b.repr.apply_symm_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        change (Φ (lam i) : 𝕜) * b.repr (c • (u : H)) i =
          c * ((Φ (lam i) : 𝕜) * b.repr (u : H) i)
        rw [b.repr_apply_apply, inner_smul_right, ← b.repr_apply_apply, mul_left_comm] }

private theorem mem_eigenbasisMapDomain_iff_summable {ι : Type*} (b : HilbertBasis ι 𝕜 H)
    (lam : ι → ℝ) (Φ : ℝ → ℝ) (u : H) :
    u ∈ eigenbasisMapDomain b lam Φ ↔ Summable (fun i ↦ (Φ (lam i) * ‖b.repr u i‖) ^ 2) := by
  change Memℓp (fun i ↦ (Φ (lam i) : 𝕜) * b.repr u i) 2 ↔ _
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  refine summable_congr fun i ↦ ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, RCLike.norm_ofReal, mul_pow, sq_abs]

private theorem repr_eigenbasisMap_apply {ι : Type*} (b : HilbertBasis ι 𝕜 H) (lam : ι → ℝ)
    (Φ : ℝ → ℝ) {u : H} (hu : u ∈ eigenbasisMapDomain b lam Φ) (i : ι) :
    b.repr (eigenbasisMap b lam Φ ⟨u, hu⟩) i = (Φ (lam i) : 𝕜) * b.repr u i := by
  change b.repr (b.repr.symm ⟨fun j ↦ (Φ (lam j) : 𝕜) * b.repr u j, hu⟩) i = _
  simp

end CorePredicates

section IsPositiveCompactInv

variable {𝕜 : Type*} {H : Type u} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- A partial linear operator `A` on a Hilbert space `H` is positive, self-adjoint, and has a
compact inverse if it is self-adjoint, strictly positive on nonzero domain vectors, invertible at
`0` with bounded inverse, and its resolvent at `0` is a compact operator. -/
def IsPositiveCompactInv (A : H →ₗ.[𝕜] H) : Prop :=
  IsSelfAdjoint A ∧
    (∀ x : A.domain, (x : H) ≠ 0 → 0 < RCLike.re ⟪(x : H), A x⟫_𝕜) ∧
    (0 : 𝕜) ∈ A.resolventSet ∧
    IsCompactOperator (A.resolvent 0)

theorem isPositiveCompactInv_def (A : H →ₗ.[𝕜] H) :
    IsPositiveCompactInv A =
      (IsSelfAdjoint A ∧
        (∀ x : A.domain, (x : H) ≠ 0 → 0 < RCLike.re ⟪(x : H), A x⟫_𝕜) ∧
        (0 : 𝕜) ∈ A.resolventSet ∧
        IsCompactOperator (A.resolvent 0)) := rfl

@[simp, grind =]
theorem isPositiveCompactInv_iff (A : H →ₗ.[𝕜] H) :
    IsPositiveCompactInv A ↔
      IsSelfAdjoint A ∧
        (∀ x : A.domain, (x : H) ≠ 0 → 0 < RCLike.re ⟪(x : H), A x⟫_𝕜) ∧
        (0 : 𝕜) ∈ A.resolventSet ∧
        IsCompactOperator (A.resolvent 0) := Iff.rfl

/-- Self-adjointness projection from `IsPositiveCompactInv`. -/
theorem IsPositiveCompactInv.isSelfAdjoint {A : H →ₗ.[𝕜] H} (hA : IsPositiveCompactInv A) :
    IsSelfAdjoint A := hA.1

/-- Strict positivity `0 < re ⟪x, A x⟫` on nonzero domain vectors from `IsPositiveCompactInv`. -/
theorem IsPositiveCompactInv.re_inner_pos {A : H →ₗ.[𝕜] H} (hA : IsPositiveCompactInv A)
    (x : A.domain) (hx : (x : H) ≠ 0) :
    0 < RCLike.re ⟪(x : H), A x⟫_𝕜 := hA.2.1 x hx

/-- Membership `(0 : 𝕜) ∈ A.resolventSet` from `IsPositiveCompactInv`. -/
theorem IsPositiveCompactInv.zero_mem_resolventSet {A : H →ₗ.[𝕜] H}
    (hA : IsPositiveCompactInv A) :
    (0 : 𝕜) ∈ A.resolventSet := hA.2.2.1

/-- Compactness of `A.resolvent 0` from `IsPositiveCompactInv`. -/
theorem IsPositiveCompactInv.isCompactOperator_resolvent_zero {A : H →ₗ.[𝕜] H}
    (hA : IsPositiveCompactInv A) :
    IsCompactOperator (A.resolvent 0) := hA.2.2.2

/-- Every operator satisfying `IsPositiveCompactInv` has compact resolvent. -/
theorem IsPositiveCompactInv.hasCompactResolvent {A : H →ₗ.[𝕜] H}
    (hA : IsPositiveCompactInv A) :
    A.HasCompactResolvent :=
  HasCompactResolvent.of_isCompactOperator_resolvent hA.zero_mem_resolventSet
    hA.isCompactOperator_resolvent_zero

/-! ### 2. Compact Inverse, Spectral Diagonalization, and Sorted `ℕ`-Eigenbasis -/

/-- The bounded inverse `K = -A.resolvent 0` maps every vector of `H` into `A.domain`. -/
theorem IsPositiveCompactInv.neg_resolvent_zero_mem_domain {A : H →ₗ.[𝕜] H}
    (hA : IsPositiveCompactInv A) (y : H) :
    (-A.resolvent 0) y ∈ A.domain := by
  rw [_root_.neg_apply]
  exact Submodule.neg_mem _ (resolvent_mem_domain hA.zero_mem_resolventSet y)

/-- Right-inverse law `A (-A.resolvent 0 y) = y` for all `y : H`. -/
theorem IsPositiveCompactInv.apply_neg_resolvent_zero {A : H →ₗ.[𝕜] H}
    (hA : IsPositiveCompactInv A) (y : H) :
    A ⟨(-A.resolvent 0) y, hA.neg_resolvent_zero_mem_domain y⟩ = y := by
  have hsub : (⟨(-A.resolvent 0) y, hA.neg_resolvent_zero_mem_domain y⟩ : A.domain) =
      -⟨A.resolvent 0 y, resolvent_mem_domain hA.zero_mem_resolventSet y⟩ :=
    Subtype.ext (_root_.neg_apply _ y)
  rw [hsub, LinearPMap.map_neg, apply_resolvent hA.zero_mem_resolventSet y, zero_smul, zero_sub,
    neg_neg]

/-- Left-inverse law `(-A.resolvent 0) (A x) = x` for all `x : A.domain`. -/
theorem IsPositiveCompactInv.neg_resolvent_zero_apply {A : H →ₗ.[𝕜] H}
    (hA : IsPositiveCompactInv A) (x : A.domain) :
    (-A.resolvent 0) (A x) = (x : H) := by
  have h := resolvent_smul_sub_apply hA.zero_mem_resolventSet x
  rw [zero_smul, zero_sub, ContinuousLinearMap.map_neg, neg_eq_iff_eq_neg] at h
  rw [_root_.neg_apply, h, neg_neg]

/-- The bounded inverse `-A.resolvent 0` is a compact operator. -/
theorem IsPositiveCompactInv.isCompactOperator_neg_resolvent_zero {A : H →ₗ.[𝕜] H}
    (hA : IsPositiveCompactInv A) :
    IsCompactOperator (-A.resolvent 0) :=
  hA.isCompactOperator_resolvent_zero.neg

/-- The bounded inverse `-A.resolvent 0` is self-adjoint. -/
theorem IsPositiveCompactInv.isSelfAdjoint_neg_resolvent_zero {A : H →ₗ.[𝕜] H}
    (hA : IsPositiveCompactInv A) :
    IsSelfAdjoint (-A.resolvent 0) :=
  (hA.isSelfAdjoint.isSelfAdjoint_resolvent hA.zero_mem_resolventSet (by simp)).neg

/-- The bounded inverse `-A.resolvent 0` is injective (`ker (-A.resolvent 0) = ⊥`). -/
theorem IsPositiveCompactInv.ker_neg_resolvent_zero {A : H →ₗ.[𝕜] H}
    (hA : IsPositiveCompactInv A) :
    LinearMap.ker (-A.resolvent 0 : H →ₗ[𝕜] H) = ⊥ := by
  refine LinearMap.ker_eq_bot'.mpr fun y hy ↦ ?_
  have hy' : (-A.resolvent 0) y = 0 := hy
  have h0 : (⟨(-A.resolvent 0) y, hA.neg_resolvent_zero_mem_domain y⟩ : A.domain) = 0 :=
    Subtype.ext hy'
  calc
    y = A ⟨(-A.resolvent 0) y, hA.neg_resolvent_zero_mem_domain y⟩ :=
      (hA.apply_neg_resolvent_zero y).symm
    _ = 0 := by rw [h0, LinearPMap.map_zero]

/-- **Spectral diagonalization of a positive self-adjoint operator with compact inverse.** Every
`A : H →ₗ.[𝕜] H` satisfying `IsPositiveCompactInv` admits a complete orthonormal eigenbasis with
strictly positive Northcott eigenvalues. -/
theorem IsPositiveCompactInv.exists_isEigenbasisOf {A : H →ₗ.[𝕜] H}
    (hA : IsPositiveCompactInv A) :
    ∃ (κ : Type u) (b : HilbertBasis κ 𝕜 H) (lam : κ → ℝ), IsEigenbasisOf A b lam := by
  have hK_sym : ((-A.resolvent 0 : H →L[𝕜] H) : H →ₗ[𝕜] H).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hA.isSelfAdjoint_neg_resolvent_zero
  obtain ⟨s, b, nu, hb_coe, hnu_ne, hev⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector_ne_zero
      hA.isCompactOperator_neg_resolvent_zero hK_sym hA.ker_neg_resolvent_zero
  have hKb (i : s) : (-A.resolvent 0) (b i) = nu i • b i := by
    have h : (-A.resolvent 0) (i : H) = nu i • (i : H) := (hev i).apply_eq_smul
    rwa [← congrFun hb_coe i] at h
  have hmem (i : s) : b i ∈ A.domain := by
    have hbi : b i = (nu i)⁻¹ • (-A.resolvent 0) (b i) := by
      rw [hKb i, inv_smul_smul₀ (hnu_ne i)]
    rw [hbi]
    exact Submodule.smul_mem _ _ (hA.neg_resolvent_zero_mem_domain (b i))
  have hAbi_K (i : s) : A ⟨b i, hmem i⟩ = (nu i)⁻¹ • b i := by
    have hsub : (⟨b i, hmem i⟩ : A.domain) =
        (nu i)⁻¹ • ⟨(-A.resolvent 0) (b i), hA.neg_resolvent_zero_mem_domain (b i)⟩ := by
      apply Subtype.ext
      simp only [SetLike.val_smul]
      rw [hKb i, inv_smul_smul₀ (hnu_ne i)]
    rw [hsub, LinearPMap.map_smul, hA.apply_neg_resolvent_zero]
  set lam : s → ℝ := fun i ↦ RCLike.re ((nu i)⁻¹)
  have hinner_bi (i : s) : ⟪b i, A ⟨b i, hmem i⟩⟫_𝕜 = (nu i)⁻¹ := by
    rw [hAbi_K i, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
    simp
  have hlam_eq (i : s) : ((lam i : ℝ) : 𝕜) = (nu i)⁻¹ := by
    have him : RCLike.im ((nu i)⁻¹) = 0 := by
      rw [← hinner_bi i]
      exact hA.isSelfAdjoint.isFormalAdjoint.im_inner_self_apply ⟨b i, hmem i⟩
    exact RCLike.ext (RCLike.ofReal_re _) ((RCLike.ofReal_im _).trans him.symm)
  have hlam_pos (i : s) : 0 < lam i := by
    change 0 < RCLike.re ((nu i)⁻¹)
    rw [← hinner_bi i]
    exact hA.re_inner_pos ⟨b i, hmem i⟩ (b.orthonormal.ne_zero i)
  have hAbi (i : s) : ∃ hi : b i ∈ A.domain, A ⟨b i, hi⟩ = (lam i : 𝕜) • b i :=
    ⟨hmem i, by rw [hlam_eq i, hAbi_K i]⟩
  have hnorth_norm : Northcott (fun i : s ↦ ‖(lam i : 𝕜)‖) :=
    hA.hasCompactResolvent.northcott_norm_of_orthonormal b.orthonormal hAbi
  have hnorm_eq : (fun i : s ↦ ‖(lam i : 𝕜)‖) = lam :=
    funext fun i ↦ by rw [RCLike.norm_ofReal, abs_of_pos (hlam_pos i)]
  rw [hnorm_eq] at hnorth_norm
  exact ⟨s, b, lam, hlam_pos, hnorth_norm, hAbi⟩

private theorem neg_resolvent_zero_apply_basis {A : H →ₗ.[𝕜] H} (hA : IsPositiveCompactInv A)
    {ι : Type*} {b : HilbertBasis ι 𝕜 H} {lam : ι → ℝ} (hb : IsEigenbasisOf A b lam) (i : ι) :
    (-A.resolvent 0) (b i) = ((lam i)⁻¹ : 𝕜) • b i := by
  have hres := resolvent_apply_of_apply_eq_smul hA.zero_mem_resolventSet
    ⟨b i, hb.mem_domain i⟩ (hb.apply_basis i)
  rw [zero_sub, inv_neg, neg_smul] at hres
  rw [_root_.neg_apply, hres, neg_neg]

private theorem repr_neg_resolvent_zero_apply {A : H →ₗ.[𝕜] H} (hA : IsPositiveCompactInv A)
    {ι : Type*} {b : HilbertBasis ι 𝕜 H} {lam : ι → ℝ} (hb : IsEigenbasisOf A b lam)
    (y : H) (i : ι) :
    b.repr ((-A.resolvent 0) y) i = ((lam i)⁻¹ : 𝕜) * b.repr y i := by
  have hsym : ⟪(-A.resolvent 0) (b i), y⟫_𝕜 = ⟪b i, (-A.resolvent 0) y⟫_𝕜 :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hA.isSelfAdjoint_neg_resolvent_zero
      (b i) y
  rw [b.repr_apply_apply, b.repr_apply_apply, ← hsym,
    neg_resolvent_zero_apply_basis hA hb i, inner_smul_left, ← RCLike.ofReal_inv,
    RCLike.conj_ofReal]

/-- Eigenbasis coordinate formula for `A`: `b.repr (A u) i = (lam i : 𝕜) * b.repr u i`. -/
theorem IsPositiveCompactInv.repr_apply_eq {A : H →ₗ.[𝕜] H} (hA : IsPositiveCompactInv A)
    {ι : Type*} {b : HilbertBasis ι 𝕜 H} {lam : ι → ℝ} (hb : IsEigenbasisOf A b lam)
    (u : A.domain) (i : ι) :
    b.repr (A u) i = (lam i : 𝕜) * b.repr (u : H) i := by
  rw [b.repr_apply_apply, b.repr_apply_apply,
    ← hA.isSelfAdjoint.isFormalAdjoint ⟨b i, hb.mem_domain i⟩ u,
    hb.apply_basis i, inner_smul_left, RCLike.conj_ofReal]

/-- **Spectral expansion of `A u` in any eigenbasis `(b, lam)`**:
`A u = ∑' i, ((lam i : 𝕜) * b.repr u i) • b i` as an unconditional `HasSum`. -/
theorem IsPositiveCompactInv.hasSum_apply {A : H →ₗ.[𝕜] H} (hA : IsPositiveCompactInv A)
    {ι : Type*} {b : HilbertBasis ι 𝕜 H} {lam : ι → ℝ} (hb : IsEigenbasisOf A b lam)
    (u : A.domain) :
    HasSum (fun i ↦ ((lam i : 𝕜) * b.repr (u : H) i) • b i) (A u) := by
  simpa only [hA.repr_apply_eq hb u] using b.hasSum_repr (A u)

/-- **Domain characterization in any eigenbasis `(b, lam)`**: a vector `u : H` belongs to
`A.domain` if and only if `∑ᵢ (lam i * ‖b.repr u i‖)² < ∞`. -/
theorem IsPositiveCompactInv.mem_domain_iff_summable {A : H →ₗ.[𝕜] H}
    (hA : IsPositiveCompactInv A) {ι : Type*} {b : HilbertBasis ι 𝕜 H} {lam : ι → ℝ}
    (hb : IsEigenbasisOf A b lam) (u : H) :
    u ∈ A.domain ↔ Summable (fun i ↦ (lam i * ‖b.repr u i‖) ^ 2) := by
  constructor
  · intro hu
    refine (b.summable_norm_sq_inner (A ⟨u, hu⟩)).congr fun i ↦ ?_
    rw [← b.repr_apply_apply, hA.repr_apply_eq hb ⟨u, hu⟩ i, norm_mul, RCLike.norm_ofReal,
      abs_of_pos (hb.pos i)]
  · intro hsum
    have hmem_lp : Memℓp (fun i ↦ (lam i : 𝕜) * b.repr u i) 2 := by
      rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
      refine hsum.congr fun i ↦ ?_
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, RCLike.norm_ofReal,
        abs_of_pos (hb.pos i)]
    set y : H := b.repr.symm ⟨fun i ↦ (lam i : 𝕜) * b.repr u i, hmem_lp⟩
    have hKy_eq : (-A.resolvent 0) y = u := by
      apply b.repr.injective; ext i
      have hne : (lam i : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (hb.pos i).ne'
      have hyi : b.repr y i = (lam i : 𝕜) * b.repr u i := by simp [y]
      rw [repr_neg_resolvent_zero_apply hA hb y i, hyi, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    rw [← hKy_eq]
    exact hA.neg_resolvent_zero_mem_domain y

private theorem exists_min_eigenvalue_eq_firstEigenvalue [Nontrivial H] {A : H →ₗ.[𝕜] H}
    (hA : IsPositiveCompactInv A) {ι : Type*} {b : HilbertBasis ι 𝕜 H} {lam : ι → ℝ}
    (hb : IsEigenbasisOf A b lam) :
    ∃ i₀ : ι, (∀ i : ι, lam i₀ ≤ lam i) ∧ lam i₀ = firstEigenvalue A := by
  have : Nonempty ι := nonempty_index_of_nontrivial b
  have : Northcott lam := hb.northcott
  obtain ⟨i₀, -, hmin⟩ := Northcott.exists_min_image lam Set.univ Set.univ_nonempty
  refine ⟨i₀, fun i ↦ hmin i (Set.mem_univ i), ?_⟩
  set K : H →L[𝕜] H := -A.resolvent 0
  have hK_le : ‖K‖ ≤ (lam i₀)⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound K (inv_nonneg.mpr (hb.pos i₀).le) fun y ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (inv_nonneg.mpr (hb.pos i₀).le) (norm_nonneg y))).mp ?_
    rw [mul_pow]
    refine hasSum_le (fun i ↦ ?_) (b.hasSum_norm_sq_inner (K y))
      ((b.hasSum_norm_sq_inner y).mul_left (((lam i₀)⁻¹) ^ 2))
    rw [← b.repr_apply_apply, ← b.repr_apply_apply, repr_neg_resolvent_zero_apply hA hb y i,
      norm_mul, ← RCLike.ofReal_inv, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr (hb.pos i)),
      mul_pow]
    have hinv_le : (lam i)⁻¹ ≤ (lam i₀)⁻¹ := inv_anti₀ (hb.pos i₀) (hmin i (Set.mem_univ i))
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (inv_nonneg.mpr (hb.pos i).le) hinv_le 2) (sq_nonneg _)
  have hle_K : (lam i₀)⁻¹ ≤ ‖K‖ := by
    have h1 : ‖K (b i₀)‖ = (lam i₀)⁻¹ := by
      rw [neg_resolvent_zero_apply_basis hA hb i₀, norm_smul, ← RCLike.ofReal_inv,
        RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr (hb.pos i₀)), b.orthonormal.1 i₀, mul_one]
    have h2 : ‖K (b i₀)‖ ≤ ‖K‖ * ‖b i₀‖ := K.le_opNorm (b i₀)
    rwa [h1, b.orthonormal.1 i₀, mul_one] at h2
  have hnorm_R : ‖A.resolvent 0‖ = (lam i₀)⁻¹ := by
    rw [← norm_neg]
    exact le_antisymm hK_le hle_K
  rw [firstEigenvalue_def, hnorm_R, inv_inv]

/-- On a nontrivial Hilbert space, the canonical first eigenvalue `firstEigenvalue A` is strictly
positive. -/
theorem IsPositiveCompactInv.firstEigenvalue_pos [Nontrivial H] {A : H →ₗ.[𝕜] H}
    (hA : IsPositiveCompactInv A) :
    0 < firstEigenvalue A := by
  obtain ⟨κ, b, lam, hb⟩ := hA.exists_isEigenbasisOf
  obtain ⟨i₀, -, hi₀⟩ := exists_min_eigenvalue_eq_firstEigenvalue hA hb
  exact hi₀ ▸ hb.pos i₀

/-- On a nontrivial Hilbert space, `firstEigenvalue A` bounds every eigenvalue of any eigenbasis
of `A` from below. -/
theorem IsPositiveCompactInv.firstEigenvalue_le [Nontrivial H] {A : H →ₗ.[𝕜] H}
    (hA : IsPositiveCompactInv A) {ι : Type*} {b : HilbertBasis ι 𝕜 H} {lam : ι → ℝ}
    (hb : IsEigenbasisOf A b lam) (i : ι) :
    firstEigenvalue A ≤ lam i := by
  obtain ⟨i₀, hmin, hi₀⟩ := exists_min_eigenvalue_eq_firstEigenvalue hA hb
  exact hi₀ ▸ hmin i

/-- On a nontrivial Hilbert space, `firstEigenvalue A` is attained as an eigenvalue in every
eigenbasis of `A`. -/
theorem IsPositiveCompactInv.exists_eq_firstEigenvalue [Nontrivial H] {A : H →ₗ.[𝕜] H}
    (hA : IsPositiveCompactInv A) {ι : Type*} {b : HilbertBasis ι 𝕜 H} {lam : ι → ℝ}
    (hb : IsEigenbasisOf A b lam) :
    ∃ i : ι, lam i = firstEigenvalue A := by
  obtain ⟨i₀, -, hi₀⟩ := exists_min_eigenvalue_eq_firstEigenvalue hA hb
  exact ⟨i₀, hi₀⟩

/-- A positive self-adjoint operator with compact inverse is unbounded if and only if the ambient
Hilbert space is infinite-dimensional. -/
theorem IsPositiveCompactInv.isUnbounded_iff_infinite {A : H →ₗ.[𝕜] H}
    (hA : IsPositiveCompactInv A) :
    IsUnbounded A ↔ ¬ FiniteDimensional 𝕜 H := by
  obtain ⟨κ, b, lam, hb⟩ := hA.exists_isEigenbasisOf
  rw [isUnbounded_iff, finiteDimensional_iff_finite_of_hilbertBasis b]
  constructor
  · intro hunb hfin
    apply hunb
    let _ : Fintype κ := Fintype.ofFinite κ
    refine ⟨∑ i : κ, lam i, fun x ↦ ?_⟩
    have hC_nn : 0 ≤ ∑ i : κ, lam i := Finset.sum_nonneg fun i _ ↦ (hb.pos i).le
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC_nn (norm_nonneg _))).mp ?_
    rw [mul_pow]
    refine hasSum_le (fun i ↦ ?_) (b.hasSum_norm_sq_inner (A x))
      ((b.hasSum_norm_sq_inner (x : H)).mul_left ((∑ j : κ, lam j) ^ 2))
    rw [← b.repr_apply_apply, ← b.repr_apply_apply, hA.repr_apply_eq hb x i, norm_mul,
      RCLike.norm_ofReal, abs_of_pos (hb.pos i), mul_pow]
    have hle : lam i ≤ ∑ j : κ, lam j :=
      Finset.single_le_sum (fun j _ ↦ (hb.pos j).le) (Finset.mem_univ i)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hb.pos i).le hle 2) (sq_nonneg _)
  · rintro hinf ⟨C, hC⟩
    have : Infinite κ := not_finite_iff_infinite.mp hinf
    obtain ⟨i, -, hi⟩ := (Set.infinite_univ.sdiff (hb.northcott.finite_le C)).nonempty
    have hbound := hC ⟨b i, hb.mem_domain i⟩
    rw [hb.apply_basis i, norm_smul, RCLike.norm_ofReal, abs_of_pos (hb.pos i),
      b.orthonormal.1 i, mul_one, mul_one] at hbound
    exact (not_le.mp hi).not_ge hbound

/-- **Nondecreasing `ℕ`-indexed eigenbasis of an unbounded positive self-adjoint operator with
compact inverse.** Every unbounded `A` satisfying `IsPositiveCompactInv` admits a Hilbert basis
`b : HilbertBasis ℕ 𝕜 H` and eigenvalues `lam : ℕ → ℝ` with `lam 0 = firstEigenvalue A`,
`Monotone lam`, and `lam n → +∞`. -/
theorem IsPositiveCompactInv.exists_nat_eigenbasis {A : H →ₗ.[𝕜] H}
    (hA : IsPositiveCompactInv A) (hunb : IsUnbounded A) :
    ∃ (b : HilbertBasis ℕ 𝕜 H) (lam : ℕ → ℝ),
      IsEigenbasisOf A b lam ∧ lam 0 = firstEigenvalue A ∧
        Monotone lam ∧ Tendsto lam atTop atTop := by
  obtain ⟨κ, b₀, lam₀, hb₀⟩ := hA.exists_isEigenbasisOf
  have hnot_fd : ¬ FiniteDimensional 𝕜 H := hA.isUnbounded_iff_infinite.mp hunb
  have : Infinite κ := not_finite_iff_infinite.mp fun hfin ↦
    hnot_fd ((finiteDimensional_iff_finite_of_hilbertBasis b₀).mpr hfin)
  obtain ⟨e, hmono⟩ :=
    TauCeti.exists_equiv_monotone_comp_of_finite_setOf_le lam₀ hb₀.northcott.finite_le
  have htend : Tendsto (lam₀ ∘ e) atTop atTop :=
    TauCeti.tendsto_comp_atTop_of_finite_setOf_le hb₀.northcott.finite_le e.injective
  have hv_ortho : Orthonormal 𝕜 (b₀ ∘ e) := b₀.orthonormal.comp e e.injective
  have hv_span : ⊤ ≤ (Submodule.span 𝕜 (Set.range (b₀ ∘ e))).topologicalClosure := by
    rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ, b₀.dense_span]
  set b : HilbertBasis ℕ 𝕜 H := HilbertBasis.mk hv_ortho hv_span
  have hb_coe (n : ℕ) : b n = b₀ (e n) := by
    change (HilbertBasis.mk hv_ortho hv_span : ℕ → H) n = (b₀ ∘ e) n
    rw [HilbertBasis.coe_mk]
  set lam : ℕ → ℝ := lam₀ ∘ e
  have hb : IsEigenbasisOf A b lam := by
    refine ⟨fun n ↦ hb₀.pos (e n), ⟨fun R ↦ ?_⟩, fun n ↦ ?_⟩
    · exact ((hb₀.northcott.finite_le R).preimage e.injective.injOn).subset fun n hn ↦ hn
    · refine ⟨hb_coe n ▸ hb₀.mem_domain (e n), ?_⟩
      have hsub : (⟨b n, hb_coe n ▸ hb₀.mem_domain (e n)⟩ : A.domain) =
          ⟨b₀ (e n), hb₀.mem_domain (e n)⟩ := Subtype.ext (hb_coe n)
      rw [hsub, hb₀.apply_basis (e n), ← hb_coe n]; rfl
  have : Nontrivial H := ⟨⟨0, b 0, (b.orthonormal.ne_zero 0).symm⟩⟩
  obtain ⟨n₀, hn₀⟩ := hA.exists_eq_firstEigenvalue hb
  exact ⟨b, lam, hb, le_antisymm (hn₀ ▸ hmono (Nat.zero_le n₀)) (hA.firstEigenvalue_le hb 0),
    hmono, htend⟩

/-! ### 3. Basis-Independent Spectral Functional Calculus `spectralMap` -/

private theorem eq_eigenvalue_of_inner_ne_zero {A : H →ₗ.[𝕜] H} (hA : IsPositiveCompactInv A)
    {ι₁ ι₂ : Type*} {b₁ : HilbertBasis ι₁ 𝕜 H} {lam₁ : ι₁ → ℝ}
    {b₂ : HilbertBasis ι₂ 𝕜 H} {lam₂ : ι₂ → ℝ}
    (hb₁ : IsEigenbasisOf A b₁ lam₁) (hb₂ : IsEigenbasisOf A b₂ lam₂)
    {i : ι₁} {j : ι₂} (hij : ⟪b₂ j, b₁ i⟫_𝕜 ≠ 0) :
    lam₁ i = lam₂ j := by
  have hsym := hA.isSelfAdjoint.isFormalAdjoint ⟨b₂ j, hb₂.mem_domain j⟩ ⟨b₁ i, hb₁.mem_domain i⟩
  rw [hb₂.apply_basis j, hb₁.apply_basis i, inner_smul_left, RCLike.conj_ofReal,
    inner_smul_right] at hsym
  exact RCLike.ofReal_injective (mul_right_cancel₀ hij hsym.symm)

private theorem repr_eigenbasisMap_other_basis {A : H →ₗ.[𝕜] H} (hA : IsPositiveCompactInv A)
    {ι₁ ι₂ : Type*} {b₁ : HilbertBasis ι₁ 𝕜 H} {lam₁ : ι₁ → ℝ}
    {b₂ : HilbertBasis ι₂ 𝕜 H} {lam₂ : ι₂ → ℝ}
    (hb₁ : IsEigenbasisOf A b₁ lam₁) (hb₂ : IsEigenbasisOf A b₂ lam₂)
    (Φ : ℝ → ℝ) {u : H} (hu : u ∈ eigenbasisMapDomain b₁ lam₁ Φ) (j : ι₂) :
    b₂.repr (eigenbasisMap b₁ lam₁ Φ ⟨u, hu⟩) j = (Φ (lam₂ j) : 𝕜) * b₂.repr u j := by
  set v : H := eigenbasisMap b₁ lam₁ Φ ⟨u, hu⟩
  rw [b₂.repr_apply_apply, b₂.repr_apply_apply]
  have h1 := b₁.hasSum_inner_mul_inner (b₂ j) v
  have h2 := (b₁.hasSum_inner_mul_inner (b₂ j) u).mul_left (Φ (lam₂ j) : 𝕜)
  refine h1.unique (h2.congr_fun fun i ↦ ?_)
  have hv_coord : ⟪b₁ i, v⟫_𝕜 = (Φ (lam₁ i) : 𝕜) * ⟪b₁ i, u⟫_𝕜 := by
    rw [← b₁.repr_apply_apply, ← b₁.repr_apply_apply]
    exact repr_eigenbasisMap_apply b₁ lam₁ Φ hu i
  rw [hv_coord]
  rcases eq_or_ne ⟪b₂ j, b₁ i⟫_𝕜 0 with h0 | hne
  · simp [h0]
  · rw [eq_eigenvalue_of_inner_ne_zero hA hb₁ hb₂ hne]; ring

private theorem eigenbasisMap_eq_of_isEigenbasisOf {A : H →ₗ.[𝕜] H} (hA : IsPositiveCompactInv A)
    {ι₁ ι₂ : Type*} {b₁ : HilbertBasis ι₁ 𝕜 H} {lam₁ : ι₁ → ℝ}
    {b₂ : HilbertBasis ι₂ 𝕜 H} {lam₂ : ι₂ → ℝ}
    (hb₁ : IsEigenbasisOf A b₁ lam₁) (hb₂ : IsEigenbasisOf A b₂ lam₂) (Φ : ℝ → ℝ) :
    eigenbasisMap b₁ lam₁ Φ = eigenbasisMap b₂ lam₂ Φ := by
  have hdom : (eigenbasisMap b₁ lam₁ Φ).domain = (eigenbasisMap b₂ lam₂ Φ).domain := by
    ext u
    change u ∈ eigenbasisMapDomain b₁ lam₁ Φ ↔ u ∈ eigenbasisMapDomain b₂ lam₂ Φ
    constructor
    · intro hu
      rw [mem_eigenbasisMapDomain_iff_summable]
      refine (b₂.summable_norm_sq_inner (eigenbasisMap b₁ lam₁ Φ ⟨u, hu⟩)).congr fun j ↦ ?_
      rw [← b₂.repr_apply_apply, repr_eigenbasisMap_other_basis hA hb₁ hb₂ Φ hu j,
        norm_mul, RCLike.norm_ofReal, mul_pow, sq_abs, mul_pow]
    · intro hu
      rw [mem_eigenbasisMapDomain_iff_summable]
      refine (b₁.summable_norm_sq_inner (eigenbasisMap b₂ lam₂ Φ ⟨u, hu⟩)).congr fun i ↦ ?_
      rw [← b₁.repr_apply_apply, repr_eigenbasisMap_other_basis hA hb₂ hb₁ Φ hu i,
        norm_mul, RCLike.norm_ofReal, mul_pow, sq_abs, mul_pow]
  refine LinearPMap.ext hdom fun u hu₁ hu₂ ↦ b₂.repr.injective <| lp.ext <| funext fun j ↦ ?_
  rw [repr_eigenbasisMap_other_basis hA hb₁ hb₂ Φ hu₁ j, repr_eigenbasisMap_apply b₂ lam₂ Φ hu₂ j]

/-- **Spectral functional calculus `Φ(A)`** of a positive self-adjoint operator `A` with compact
inverse and symbol `Φ : ℝ → ℝ`, sending `u` in its maximal square-summable domain to
`∑ᵢ (Φ (λᵢ) * ⟪vᵢ, u⟫) • vᵢ`. This partial linear operator is independent of the chosen
orthonormal eigenbasis `(v, λ)` of `A`. -/
noncomputable def spectralMap (A : H →ₗ.[𝕜] H) (hA : IsPositiveCompactInv A) (Φ : ℝ → ℝ) :
    H →ₗ.[𝕜] H :=
  eigenbasisMap hA.exists_isEigenbasisOf.choose_spec.choose
    hA.exists_isEigenbasisOf.choose_spec.choose_spec.choose Φ

theorem spectralMap_def (A : H →ₗ.[𝕜] H) (hA : IsPositiveCompactInv A) (Φ : ℝ → ℝ) :
    spectralMap A hA Φ =
      eigenbasisMap hA.exists_isEigenbasisOf.choose_spec.choose
        hA.exists_isEigenbasisOf.choose_spec.choose_spec.choose Φ := rfl

/-- `spectralMap A hA Φ` coincides with `eigenbasisMap b lam Φ` for every eigenbasis `(b, lam)` of
`A`. -/
theorem spectralMap_eq_eigenbasisMap {A : H →ₗ.[𝕜] H} (hA : IsPositiveCompactInv A)
    {ι : Type*} {b : HilbertBasis ι 𝕜 H} {lam : ι → ℝ} (hb : IsEigenbasisOf A b lam)
    (Φ : ℝ → ℝ) :
    spectralMap A hA Φ = eigenbasisMap b lam Φ :=
  eigenbasisMap_eq_of_isEigenbasisOf hA
    hA.exists_isEigenbasisOf.choose_spec.choose_spec.choose_spec hb Φ

/-- **Domain characterization of `spectralMap A hA Φ` in any eigenbasis `(b, lam)` of `A`:**
`u ∈ D(Φ(A)) ↔ ∑ᵢ (Φ(λᵢ) * ‖b.repr u i‖)² < ∞`. -/
theorem mem_spectralMap_domain_iff {A : H →ₗ.[𝕜] H} (hA : IsPositiveCompactInv A)
    {ι : Type*} {b : HilbertBasis ι 𝕜 H} {lam : ι → ℝ} (hb : IsEigenbasisOf A b lam)
    (Φ : ℝ → ℝ) (u : H) :
    u ∈ (spectralMap A hA Φ).domain ↔ Summable (fun i ↦ (Φ (lam i) * ‖b.repr u i‖) ^ 2) := by
  rw [spectralMap_eq_eigenbasisMap hA hb Φ]
  exact mem_eigenbasisMapDomain_iff_summable b lam Φ u

/-- **Eigenbasis coordinate formula for `spectralMap A hA Φ`:** in any eigenbasis `(b, lam)` of
`A`, `b.repr (Φ(A) u) i = (Φ (lam i) : 𝕜) * b.repr u i`. -/
theorem repr_spectralMap_apply {A : H →ₗ.[𝕜] H} (hA : IsPositiveCompactInv A)
    {ι : Type*} {b : HilbertBasis ι 𝕜 H} {lam : ι → ℝ} (hb : IsEigenbasisOf A b lam)
    {Φ : ℝ → ℝ} {u : H} (hu : u ∈ (spectralMap A hA Φ).domain) (i : ι) :
    b.repr ((spectralMap A hA Φ) ⟨u, hu⟩) i = (Φ (lam i) : 𝕜) * b.repr u i :=
  repr_eigenbasisMap_other_basis hA
    hA.exists_isEigenbasisOf.choose_spec.choose_spec.choose_spec hb Φ hu i

/-- **Spectral series expansion of `spectralMap A hA Φ`:** in any eigenbasis `(b, lam)` of `A`,
`Φ(A) u = ∑' i, ((Φ (lam i) : 𝕜) * b.repr u i) • b i` as an unconditional `HasSum`. -/
theorem hasSum_spectralMap_apply {A : H →ₗ.[𝕜] H} (hA : IsPositiveCompactInv A)
    {ι : Type*} {b : HilbertBasis ι 𝕜 H} {lam : ι → ℝ} (hb : IsEigenbasisOf A b lam)
    {Φ : ℝ → ℝ} {u : H} (hu : u ∈ (spectralMap A hA Φ).domain) :
    HasSum (fun i ↦ ((Φ (lam i) : 𝕜) * b.repr u i) • b i) ((spectralMap A hA Φ) ⟨u, hu⟩) := by
  simpa only [repr_spectralMap_apply hA hb hu] using b.hasSum_repr ((spectralMap A hA Φ) ⟨u, hu⟩)

/-- **Parseval norm-square identity for `spectralMap A hA Φ`:** in any eigenbasis `(b, lam)` of `A`,
`‖Φ(A) u‖² = ∑' i, Φ (lam i)² * ‖b.repr u i‖²`. -/
theorem norm_sq_spectralMap_apply {A : H →ₗ.[𝕜] H} (hA : IsPositiveCompactInv A)
    {ι : Type*} {b : HilbertBasis ι 𝕜 H} {lam : ι → ℝ} (hb : IsEigenbasisOf A b lam)
    {Φ : ℝ → ℝ} {u : H} (hu : u ∈ (spectralMap A hA Φ).domain) :
    ‖(spectralMap A hA Φ) ⟨u, hu⟩‖ ^ 2 = ∑' i, Φ (lam i) ^ 2 * ‖b.repr u i‖ ^ 2 := by
  rw [← b.tsum_norm_sq_inner ((spectralMap A hA Φ) ⟨u, hu⟩)]
  refine tsum_congr fun i ↦ ?_
  rw [← b.repr_apply_apply, repr_spectralMap_apply hA hb hu i, norm_mul, RCLike.norm_ofReal,
    mul_pow, sq_abs]

/-- Every vector `u : H` belongs to the domain of `spectralMap A hA (fun _ ↦ 1)`. -/
theorem mem_spectralMap_const_one_domain {A : H →ₗ.[𝕜] H} (hA : IsPositiveCompactInv A) (u : H) :
    u ∈ (spectralMap A hA (fun _ ↦ 1)).domain := by
  obtain ⟨κ, b, lam, hb⟩ := hA.exists_isEigenbasisOf
  rw [mem_spectralMap_domain_iff hA hb]
  refine (b.summable_norm_sq_inner u).congr fun i ↦ ?_
  rw [← b.repr_apply_apply, one_mul]

/-- For the constant symbol `Φ ≡ 1`, the domain of `spectralMap A hA (fun _ ↦ 1)` is `⊤`. -/
@[simp, grind =]
theorem spectralMap_const_one_domain {A : H →ₗ.[𝕜] H} (hA : IsPositiveCompactInv A) :
    (spectralMap A hA (fun _ ↦ 1)).domain = ⊤ := by
  ext u; simp only [Submodule.mem_top, iff_true]; exact mem_spectralMap_const_one_domain hA u

/-- For the constant symbol `Φ ≡ 1`, `spectralMap A hA (fun _ ↦ 1)` acts as the identity on `H`. -/
@[simp, grind =]
theorem spectralMap_const_one_apply {A : H →ₗ.[𝕜] H} (hA : IsPositiveCompactInv A) (u : H)
    (hu : u ∈ (spectralMap A hA (fun _ ↦ 1)).domain := mem_spectralMap_const_one_domain hA u) :
    (spectralMap A hA (fun _ ↦ 1)) ⟨u, hu⟩ = u := by
  obtain ⟨κ, b, lam, hb⟩ := hA.exists_isEigenbasisOf
  apply b.repr.injective; ext i
  rw [repr_spectralMap_apply hA hb hu i, RCLike.ofReal_one, one_mul]

/-- For the identity symbol `Φ = id`, `spectralMap A hA id` recovers `A` with its exact domain. -/
@[simp, grind =]
theorem spectralMap_id {A : H →ₗ.[𝕜] H} (hA : IsPositiveCompactInv A) :
    spectralMap A hA id = A := by
  obtain ⟨κ, b, lam, hb⟩ := hA.exists_isEigenbasisOf
  have hdom : (spectralMap A hA id).domain = A.domain := by
    ext u; rw [mem_spectralMap_domain_iff hA hb id u, hA.mem_domain_iff_summable hb u]; rfl
  refine LinearPMap.ext hdom fun u hu₁ hu₂ ↦ b.repr.injective <| lp.ext <| funext fun i ↦ ?_
  rw [repr_spectralMap_apply hA hb hu₁ i, hA.repr_apply_eq hb ⟨u, hu₂⟩ i]; rfl

end IsPositiveCompactInv

/-! ### 4. Concrete Operator Instantiations and Domain Inclusion Counterexample -/

/-! #### 4(a). Infinite-Dimensional Diagonal Sturm--Liouville Operator on `ℓ²(ℕ, ℝ)` -/

section HarmonicDiagOp

/-- Maximal domain `{x ∈ ℓ²(ℕ, ℝ) | ((n + 1) xₙ) ∈ ℓ²(ℕ, ℝ)}` of `harmonicDiagOp`. -/
def harmonicDiagDomain : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2) where
  carrier := {x : lp (fun _ : ℕ ↦ ℝ) 2 | Memℓp (fun n : ℕ ↦ ((n : ℝ) + 1) * x n) 2}
  zero_mem' := by
    rw [Set.mem_ofPred_eq]
    have h0 : (fun n : ℕ ↦ ((n : ℝ) + 1) * (0 : lp (fun _ : ℕ ↦ ℝ) 2) n) =
        ((0 : lp (fun _ : ℕ ↦ ℝ) 2) : ℕ → ℝ) := funext fun n ↦ by simp
    rw [h0]; exact lp.memℓp 0
  add_mem' {x y} hx hy := by
    rw [Set.mem_ofPred_eq] at hx hy ⊢
    have hadd : (fun n : ℕ ↦ ((n : ℝ) + 1) * (x + y) n) =
        (fun n : ℕ ↦ ((n : ℝ) + 1) * x n) + fun n : ℕ ↦ ((n : ℝ) + 1) * y n :=
      funext fun n ↦ by simp [mul_add]
    rw [hadd]; exact hx.add hy
  smul_mem' c {x} hx := by
    rw [Set.mem_ofPred_eq] at hx ⊢
    have hsmul : (fun n : ℕ ↦ ((n : ℝ) + 1) * (c • x) n) =
        fun n : ℕ ↦ c • (((n : ℝ) + 1) * x n) :=
      funext fun n ↦ by simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring
    rw [hsmul]; exact hx.const_smul c

theorem harmonicDiagDomain_def :
    (harmonicDiagDomain : Set (lp (fun _ : ℕ ↦ ℝ) 2)) =
      {x : lp (fun _ : ℕ ↦ ℝ) 2 | Memℓp (fun n : ℕ ↦ ((n : ℝ) + 1) * x n) 2} := rfl

@[simp, grind =]
theorem mem_harmonicDiagDomain_iff (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    x ∈ harmonicDiagDomain ↔ Memℓp (fun n : ℕ ↦ ((n : ℝ) + 1) * x n) 2 := Iff.rfl

/-- Unbounded Sturm--Liouville-type diagonal operator on `lp (fun _ : ℕ ↦ ℝ) 2` multiplying the
`n`-th coordinate by `(n : ℝ) + 1`. -/
def harmonicDiagOp : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ.[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 where
  domain := harmonicDiagDomain
  toFun :=
    { toFun := fun x ↦ ⟨fun n : ℕ ↦ ((n : ℝ) + 1) * (x : lp (fun _ : ℕ ↦ ℝ) 2) n, x.2⟩
      map_add' := fun x y ↦ lp.ext <| funext fun n ↦ by
        change ((n : ℝ) + 1) * ((x : lp (fun _ : ℕ ↦ ℝ) 2) n + (y : lp (fun _ : ℕ ↦ ℝ) 2) n) =
          ((n : ℝ) + 1) * (x : lp (fun _ : ℕ ↦ ℝ) 2) n +
            ((n : ℝ) + 1) * (y : lp (fun _ : ℕ ↦ ℝ) 2) n
        rw [mul_add]
      map_smul' := fun c x ↦ lp.ext <| funext fun n ↦ by
        change ((n : ℝ) + 1) * (c * (x : lp (fun _ : ℕ ↦ ℝ) 2) n) =
          c * (((n : ℝ) + 1) * (x : lp (fun _ : ℕ ↦ ℝ) 2) n)
        ring }

theorem harmonicDiagOp_def :
    harmonicDiagOp.domain = harmonicDiagDomain ∧
      ∀ (x : harmonicDiagOp.domain) (n : ℕ),
        harmonicDiagOp x n = ((n : ℝ) + 1) * (x : lp (fun _ : ℕ ↦ ℝ) 2) n :=
  ⟨rfl, fun _ _ ↦ rfl⟩

@[simp, grind =]
theorem harmonicDiagOp_domain : harmonicDiagOp.domain = harmonicDiagDomain := rfl

@[simp, grind =]
theorem harmonicDiagOp_apply (x : harmonicDiagOp.domain) (n : ℕ) :
    harmonicDiagOp x n = ((n : ℝ) + 1) * (x : lp (fun _ : ℕ ↦ ℝ) 2) n := rfl

/-- The standard coordinate Hilbert basis of `lp (fun _ : ℕ ↦ ℝ) 2`. -/
noncomputable def lpStdBasis : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ (lp (fun _ : ℕ ↦ ℝ) 2))

theorem lpStdBasis_def :
    lpStdBasis = HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) := rfl

@[simp, grind =]
theorem lpStdBasis_repr :
    lpStdBasis.repr = LinearIsometryEquiv.refl ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := rfl

@[simp, grind =]
theorem lpStdBasis_apply (n : ℕ) :
    lpStdBasis n = lp.single (E := fun _ : ℕ ↦ ℝ) 2 n 1 := by
  rw [← lpStdBasis.repr_symm_single n, lpStdBasis_repr]; rfl

/-- Every coordinate basis vector `lp.single 2 n a` belongs to `harmonicDiagOp.domain`. -/
theorem single_mem_harmonicDiagOp_domain (n : ℕ) (a : ℝ) :
    lp.single (E := fun _ : ℕ ↦ ℝ) 2 n a ∈ harmonicDiagOp.domain := by
  rw [harmonicDiagOp_domain, mem_harmonicDiagDomain_iff]
  have heq : (fun k : ℕ ↦ ((k : ℝ) + 1) * lp.single (E := fun _ : ℕ ↦ ℝ) 2 n a k) =
      (lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (((n : ℝ) + 1) * a) : ℕ → ℝ) := by
    ext k; by_cases hk : k = n <;> simp [lp.single_apply, hk]
  rw [heq]; exact lp.memℓp _

/-- Action of `harmonicDiagOp` on `lp.single 2 n a`. -/
@[simp, grind =]
theorem harmonicDiagOp_single (n : ℕ) (a : ℝ) :
    harmonicDiagOp ⟨lp.single (E := fun _ : ℕ ↦ ℝ) 2 n a, single_mem_harmonicDiagOp_domain n a⟩ =
      ((n : ℝ) + 1) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 n a := by
  ext k; rw [harmonicDiagOp_apply]; by_cases hk : k = n <;> simp [lp.single_apply, hk]

private theorem isSelfAdjoint_harmonicDiagOp : IsSelfAdjoint harmonicDiagOp := by
  have hdense : Dense (harmonicDiagOp.domain : Set (lp (fun _ : ℕ ↦ ℝ) 2)) := fun f ↦
    mem_closure_of_tendsto (lp.hasSum_single (by simp : (2 : ℝ≥0∞) ≠ ∞) f)
      (Eventually.of_forall fun s ↦
        Submodule.sum_mem _ fun n _ ↦ single_mem_harmonicDiagOp_domain n (f n))
  have hsym : harmonicDiagOp.IsFormalAdjoint harmonicDiagOp := fun x y ↦ by
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun n ↦ ?_
    simp only [harmonicDiagOp_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial]
    ring
  rw [LinearPMap.isSelfAdjoint_def]
  refine le_antisymm ?_ (hsym.le_adjoint hdense)
  refine LinearPMap.le_of_eqLocus_ge fun g hg ↦ ?_
  set h : lp (fun _ : ℕ ↦ ℝ) 2 := harmonicDiagOp† ⟨g, hg⟩
  have hcoord (n : ℕ) : h n = ((n : ℝ) + 1) * g n := by
    have hpair := LinearPMap.adjoint_isFormalAdjoint hdense ⟨g, hg⟩
      ⟨lp.single 2 n 1, single_mem_harmonicDiagOp_domain n 1⟩
    rw [harmonicDiagOp_single n 1, inner_smul_right, lp.inner_single_right,
      lp.inner_single_right, RCLike.inner_apply, RCLike.inner_apply] at hpair
    simpa using hpair
  have hg_dom : g ∈ harmonicDiagOp.domain := by
    rw [harmonicDiagOp_domain, mem_harmonicDiagDomain_iff]
    have heq : (fun n : ℕ ↦ ((n : ℝ) + 1) * g n) = (h : ℕ → ℝ) := funext fun n ↦ (hcoord n).symm
    rw [heq]; exact lp.memℓp h
  exact ⟨hg, hg_dom, lp.ext (funext fun n ↦ hcoord n)⟩

private noncomputable def harmonicDiagInvSeq : lp (fun _ : ℕ ↦ ℝ) ∞ :=
  ⟨fun n : ℕ ↦ -(((n : ℝ) + 1)⁻¹), memℓp_infty ⟨1, by
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr (by positivity))]
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩⟩

private theorem isResolventAt_harmonicDiagOp_zero :
    harmonicDiagOp.IsResolventAt 0 (lp.diagonalCLM (p := 2) harmonicDiagInvSeq) := by
  set R := lp.diagonalCLM (p := 2) harmonicDiagInvSeq
  have hmem (y : lp (fun _ : ℕ ↦ ℝ) 2) : R y ∈ harmonicDiagOp.domain := by
    rw [harmonicDiagOp_domain, mem_harmonicDiagDomain_iff]
    have heq : (fun n : ℕ ↦ ((n : ℝ) + 1) * R y n) =
        ((-y : lp (fun _ : ℕ ↦ ℝ) 2) : ℕ → ℝ) := by
      ext n
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      simp only [R, lp.diagonalCLM_apply, harmonicDiagInvSeq, lp.coeFn_neg, Pi.neg_apply]
      field_simp [hn]
    rw [heq]; exact lp.memℓp (-y)
  refine ⟨hmem, fun y ↦ lp.ext <| funext fun n ↦ ?_, fun x ↦ lp.ext <| funext fun n ↦ ?_⟩
  · have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    simp only [zero_smul, zero_sub, lp.coeFn_neg, Pi.neg_apply, harmonicDiagOp_apply, R,
      lp.diagonalCLM_apply, harmonicDiagInvSeq]
    field_simp [hn]
  · have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    simp only [R, lp.diagonalCLM_apply, harmonicDiagInvSeq, zero_smul, zero_sub, lp.coeFn_neg,
      Pi.neg_apply, harmonicDiagOp_apply]
    field_simp [hn]

/-- `harmonicDiagOp` is a positive self-adjoint operator on `ℓ²(ℕ, ℝ)` with compact inverse. -/
theorem isPositiveCompactInv_harmonicDiagOp : IsPositiveCompactInv harmonicDiagOp := by
  refine ⟨isSelfAdjoint_harmonicDiagOp, fun x hx ↦ ?_,
    isResolventAt_harmonicDiagOp_zero.mem_resolventSet, ?_⟩
  · set u : lp (fun _ : ℕ ↦ ℝ) 2 := (x : lp (fun _ : ℕ ↦ ℝ) 2)
    have hle : ‖u‖ ^ 2 ≤ ⟪u, harmonicDiagOp x⟫_ℝ := by
      have hxx : HasSum (fun n : ℕ ↦ ⟪u n, u n⟫_ℝ) (‖u‖ ^ 2) := by
        simpa [real_inner_self_eq_norm_sq] using lp.hasSum_inner (𝕜 := ℝ) u u
      refine hasSum_le (fun n ↦ ?_) hxx (lp.hasSum_inner (𝕜 := ℝ) u (harmonicDiagOp x))
      simp only [harmonicDiagOp_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial]
      nlinarith [mul_self_nonneg (u n), Nat.cast_nonneg (α := ℝ) n]
    simpa only [RCLike.re_to_real] using (pow_pos (norm_pos_iff.mpr hx) 2).trans_le hle
  · rw [LinearPMap.resolvent_eq_of_isResolventAt isResolventAt_harmonicDiagOp_zero]
    refine lp.isCompactOperator_diagonalCLM harmonicDiagInvSeq ?_
    rw [Nat.cofinite_eq_atTop]
    have heq : (fun n : ℕ ↦ ‖harmonicDiagInvSeq n‖) = fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ :=
      funext fun n ↦ by
        simp only [harmonicDiagInvSeq, Real.norm_eq_abs, abs_neg]
        exact abs_of_pos (inv_pos.mpr (by positivity))
    rw [heq]
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- The standard coordinate Hilbert basis `lpStdBasis` is an eigenbasis of `harmonicDiagOp` with
eigenvalues `n ↦ (n : ℝ) + 1`. -/
theorem isEigenbasisOf_harmonicDiagOp :
    IsEigenbasisOf harmonicDiagOp lpStdBasis (fun n : ℕ ↦ (n : ℝ) + 1) := by
  refine ⟨fun n ↦ by positivity, ⟨fun B ↦ ?_⟩, fun n ↦ ?_⟩
  · exact (Set.finite_Iic ⌊B⌋₊).subset fun n (hn : (n : ℝ) + 1 ≤ B) ↦
      Nat.le_floor (by linarith)
  · rw [lpStdBasis_apply]
    exact ⟨single_mem_harmonicDiagOp_domain n 1, harmonicDiagOp_single n 1⟩

/-- `harmonicDiagOp` is an unbounded operator on `ℓ²(ℕ, ℝ)`. -/
theorem isUnbounded_harmonicDiagOp : IsUnbounded harmonicDiagOp := by
  rw [isPositiveCompactInv_harmonicDiagOp.isUnbounded_iff_infinite]
  intro hfd
  exact (not_finite_iff_infinite.mpr (inferInstance : Infinite ℕ))
    lpStdBasis.orthonormal.linearIndependent.finite

/-- The first eigenvalue of `harmonicDiagOp` is `1`. -/
@[simp, grind =]
theorem firstEigenvalue_harmonicDiagOp : firstEigenvalue harmonicDiagOp = 1 := by
  have : Nontrivial (lp (fun _ : ℕ ↦ ℝ) 2) :=
    ⟨⟨0, lpStdBasis 0, (lpStdBasis.orthonormal.ne_zero 0).symm⟩⟩
  have hle : firstEigenvalue harmonicDiagOp ≤ 1 := by
    simpa using
      isPositiveCompactInv_harmonicDiagOp.firstEigenvalue_le isEigenbasisOf_harmonicDiagOp 0
  obtain ⟨n, hn⟩ :=
    isPositiveCompactInv_harmonicDiagOp.exists_eq_firstEigenvalue isEigenbasisOf_harmonicDiagOp
  exact le_antisymm hle (by rw [← hn]; linarith [Nat.cast_nonneg (α := ℝ) n])

/-- **Domain inclusion counterexample:** for the unbounded positive self-adjoint operator
`harmonicDiagOp` with compact inverse and constant symbol `Φ ≡ 1`, the spectral-calculus domain
`D(Φ(A)) = ⊤` is **not** contained in `D(A)`. -/
theorem not_spectralMap_const_one_domain_le_domain_harmonicDiagOp :
    ¬ (spectralMap harmonicDiagOp isPositiveCompactInv_harmonicDiagOp (fun _ ↦ 1)).domain ≤
      harmonicDiagOp.domain := by
  intro hle
  rw [spectralMap_const_one_domain] at hle
  have hx_mem : Memℓp (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) 2 := by
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    refine ((Real.summable_nat_pow_inv.mpr one_lt_two).comp_injective Nat.succ_injective).congr
      fun n ↦ ?_
    simp only [Function.comp_apply, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one,
      ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, inv_pow]
  let x : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹, hx_mem⟩
  have hx_dom : x ∈ harmonicDiagOp.domain := hle Submodule.mem_top
  rw [harmonicDiagOp_domain, mem_harmonicDiagDomain_iff] at hx_dom
  have hconst : (fun n : ℕ ↦ ((n : ℝ) + 1) * x n) = fun _ : ℕ ↦ (1 : ℝ) :=
    funext fun n ↦ mul_inv_cancel₀ (by positivity)
  rw [hconst, memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)] at hx_dom
  have htend := hx_dom.tendsto_atTop_zero
  simp only [ENNReal.toReal_ofNat, norm_one, Real.one_rpow] at htend
  exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) htend)

end HarmonicDiagOp

/-! #### 4(b). One-Dimensional Quantum Harmonic Oscillator on `L²(ℝ, ℂ)` -/

section HarmonicOscillator1D

private theorem hermite_repr_eq_inner (v : Lp ℂ 2 (volume : Measure ℝ)) (j : ℕ) :
    (TauCeti.hermiteHilbertBasis ℂ).repr v j = ⟪TauCeti.hermiteFunctionLp ℂ j, v⟫_ℂ := by
  rw [(TauCeti.hermiteHilbertBasis ℂ).repr_apply_apply,
    congrFun (TauCeti.coe_hermiteHilbertBasis ℂ) j]

/-- The Hermite Hilbert basis `TauCeti.hermiteHilbertBasis ℂ` is an eigenbasis of the 1D quantum
harmonic oscillator `TauCeti.harmonicOscillator1D` with eigenvalues `j ↦ 2 * j + 1`. -/
theorem isEigenbasisOf_harmonicOscillator1D :
    IsEigenbasisOf TauCeti.harmonicOscillator1D (TauCeti.hermiteHilbertBasis ℂ)
      (fun j : ℕ ↦ (2 * j + 1 : ℝ)) := by
  refine ⟨fun j ↦ by positivity, ⟨fun B ↦ ?_⟩, fun j ↦ ?_⟩
  · exact (Set.finite_Iic ⌊B⌋₊).subset fun j (hj : (2 * j + 1 : ℝ) ≤ B) ↦
      Nat.le_floor (by linarith [Nat.cast_nonneg (α := ℝ) j])
  · rw [TauCeti.coe_hermiteHilbertBasis]
    exact ⟨TauCeti.hermiteFunctionLp_mem_harmonicOscillator1D_domain j,
      TauCeti.harmonicOscillator1D_hermiteFunctionLp j⟩

private noncomputable def oscInvSeq : lp (fun _ : ℕ ↦ ℂ) ∞ :=
  ⟨fun j : ℕ ↦ -(((2 * (j : ℝ) + 1)⁻¹ : ℝ) : ℂ), memℓp_infty ⟨1, by
    rintro _ ⟨j, rfl⟩
    dsimp only
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) j])⟩⟩

private theorem isResolventAt_harmonicOscillator1D_zero :
    let U := (TauCeti.hermiteHilbertBasis ℂ).repr
    TauCeti.harmonicOscillator1D.IsResolventAt 0
      (U.symm.toLinearIsometry.toContinuousLinearMap ∘L lp.diagonalCLM (p := 2) oscInvSeq ∘L
        U.toLinearIsometry.toContinuousLinearMap) := by
  intro U
  set D := lp.diagonalCLM (p := 2) oscInvSeq
  set R := U.symm.toLinearIsometry.toContinuousLinearMap ∘L D ∘L
    U.toLinearIsometry.toContinuousLinearMap
  have hUR (y : Lp ℂ 2 (volume : Measure ℝ)) (j : ℕ) :
      U (R y) j = -(((2 * (j : ℝ) + 1)⁻¹ : ℝ) : ℂ) * U y j := by
    change U (U.symm (D (U y))) j = _
    rw [U.apply_symm_apply, lp.diagonalCLM_apply]; rfl
  have hmem (y : Lp ℂ 2 (volume : Measure ℝ)) : R y ∈ TauCeti.harmonicOscillator1D.domain := by
    rw [TauCeti.mem_harmonicOscillator1D_domain_iff_summable]
    refine ((TauCeti.hermiteHilbertBasis ℂ).summable_norm_sq_inner y).congr fun j ↦ ?_
    have hj_pos : 0 < 2 * (j : ℝ) + 1 := by positivity
    rw [← hermite_repr_eq_inner (R y) j, ← (TauCeti.hermiteHilbertBasis ℂ).repr_apply_apply y j,
      hUR y j, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hj_pos.le), mul_pow, ← mul_assoc, inv_pow,
      mul_inv_cancel₀ (pow_ne_zero 2 hj_pos.ne'), one_mul]
  refine ⟨hmem, fun y ↦ U.injective <| lp.ext <| funext fun j ↦ ?_,
    fun x ↦ U.injective <| lp.ext <| funext fun j ↦ ?_⟩
  · have hj_ne : ((2 * (j : ℝ) + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    rw [zero_smul, zero_sub, _root_.map_neg, lp.coeFn_neg, Pi.neg_apply,
      hermite_repr_eq_inner _ j, TauCeti.inner_hermiteFunctionLp_harmonicOscillator1D ⟨R y, _⟩ j,
      ← hermite_repr_eq_inner (R y) j, hUR y j, Complex.ofReal_inv]
    field_simp [hj_ne]
  · have hj_ne : ((2 * (j : ℝ) + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    rw [hUR, zero_smul, zero_sub, _root_.map_neg, lp.coeFn_neg, Pi.neg_apply,
      hermite_repr_eq_inner _ j, TauCeti.inner_hermiteFunctionLp_harmonicOscillator1D x j,
      ← hermite_repr_eq_inner (x : Lp ℂ 2 (volume : Measure ℝ)) j, Complex.ofReal_inv]
    have hUx : (TauCeti.hermiteHilbertBasis ℂ).repr (x : Lp ℂ 2 (volume : Measure ℝ)) =
        U (x : Lp ℂ 2 (volume : Measure ℝ)) := rfl
    rw [hUx]
    field_simp [hj_ne]

/-- The 1D quantum harmonic oscillator `TauCeti.harmonicOscillator1D` on `L²(ℝ, ℂ)` is a positive
self-adjoint operator with compact inverse. -/
theorem isPositiveCompactInv_harmonicOscillator1D :
    IsPositiveCompactInv TauCeti.harmonicOscillator1D := by
  refine ⟨TauCeti.isSelfAdjoint_harmonicOscillator1D, fun f hf ↦ ?_,
    isResolventAt_harmonicOscillator1D_zero.mem_resolventSet, ?_⟩
  · have hsym := TauCeti.isSelfAdjoint_harmonicOscillator1D.isFormalAdjoint
    have hgap := hsym.mul_norm_sq_le_re_inner_of_hilbertBasis (TauCeti.hermiteHilbertBasis ℂ)
      isEigenbasisOf_harmonicOscillator1D.2.2 (c := 1) f fun j hj ↦
        absurd hj (not_lt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) j]))
    rw [hsym f f, one_mul] at hgap
    exact (pow_pos (norm_pos_iff.mpr hf) 2).trans_le hgap
  · rw [LinearPMap.resolvent_eq_of_isResolventAt isResolventAt_harmonicOscillator1D_zero]
    have hD_compact : IsCompactOperator (lp.diagonalCLM (p := 2) oscInvSeq) := by
      refine lp.isCompactOperator_diagonalCLM oscInvSeq ?_
      rw [Nat.cofinite_eq_atTop]
      have heq : (fun j : ℕ ↦ ‖oscInvSeq j‖) = fun j : ℕ ↦ (2 * (j : ℝ) + 1)⁻¹ :=
        funext fun j ↦ by
          simp only [oscInvSeq, norm_neg, Complex.norm_real]
          exact Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))
      rw [heq]
      have hatTop : Tendsto (fun j : ℕ ↦ 2 * (j : ℝ) + 1) atTop atTop :=
        tendsto_atTop_mono (fun j : ℕ ↦ by linarith [Nat.cast_nonneg (α := ℝ) j])
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      exact tendsto_inv_atTop_zero.comp hatTop
    exact (hD_compact.comp_clm
      (TauCeti.hermiteHilbertBasis ℂ).repr.toLinearIsometry.toContinuousLinearMap).clm_comp
      (TauCeti.hermiteHilbertBasis ℂ).repr.symm.toLinearIsometry.toContinuousLinearMap

/-- The 1D quantum harmonic oscillator `TauCeti.harmonicOscillator1D` is unbounded on
`L²(ℝ, ℂ)`. -/
theorem isUnbounded_harmonicOscillator1D : IsUnbounded TauCeti.harmonicOscillator1D := by
  rw [isPositiveCompactInv_harmonicOscillator1D.isUnbounded_iff_infinite]
  intro hfd
  exact (not_finite_iff_infinite.mpr (inferInstance : Infinite ℕ))
    (TauCeti.hermiteHilbertBasis ℂ).orthonormal.linearIndependent.finite

/-- The canonical first eigenvalue of `TauCeti.harmonicOscillator1D` is `1`. -/
@[simp, grind =]
theorem firstEigenvalue_harmonicOscillator1D :
    firstEigenvalue TauCeti.harmonicOscillator1D = 1 := by
  have : Nontrivial (Lp ℂ 2 (volume : Measure ℝ)) :=
    ⟨⟨0, TauCeti.hermiteHilbertBasis ℂ 0,
      ((TauCeti.hermiteHilbertBasis ℂ).orthonormal.ne_zero 0).symm⟩⟩
  have hle : firstEigenvalue TauCeti.harmonicOscillator1D ≤ 1 := by
    simpa using isPositiveCompactInv_harmonicOscillator1D.firstEigenvalue_le
      isEigenbasisOf_harmonicOscillator1D 0
  obtain ⟨j, hj⟩ := isPositiveCompactInv_harmonicOscillator1D.exists_eq_firstEigenvalue
    isEigenbasisOf_harmonicOscillator1D
  exact le_antisymm hle (by rw [← hj]; linarith [Nat.cast_nonneg (α := ℝ) j])

end HarmonicOscillator1D

/-! #### 4(c). Finite-Dimensional Positive-Definite Symmetric Matrix on `ℝ^N` -/

section MatrixRayleighOp

/-- The everywhere-defined partial linear operator on `EuclideanSpace ℝ (Fin N)` induced by a real
`N × N` matrix `M`. -/
noncomputable def matrixRayleighOp {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    EuclideanSpace ℝ (Fin N) →ₗ.[ℝ] EuclideanSpace ℝ (Fin N) :=
  (Matrix.toEuclideanLin M).toPMap ⊤

theorem matrixRayleighOp_def {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    matrixRayleighOp M = (Matrix.toEuclideanLin M).toPMap ⊤ := rfl

@[simp, grind =]
theorem matrixRayleighOp_domain {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    (matrixRayleighOp M).domain = ⊤ := rfl

@[simp, grind =]
theorem matrixRayleighOp_apply {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (x : (matrixRayleighOp M).domain) :
    matrixRayleighOp M x = Matrix.toEuclideanLin M (x : EuclideanSpace ℝ (Fin N)) := rfl

private theorem isResolventAt_matrixRayleighOp_zero {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.PosDef) :
    (matrixRayleighOp M).IsResolventAt 0
      (-(Matrix.toEuclideanLin M⁻¹).toContinuousLinearMap) := by
  have hdet : IsUnit M.det := isUnit_iff_ne_zero.mpr hM.det_pos.ne'
  refine ⟨fun _ ↦ Submodule.mem_top, fun y ↦ ?_, fun x ↦ ?_⟩
  · rw [zero_smul, zero_sub, matrixRayleighOp_apply, _root_.neg_apply, _root_.map_neg, neg_neg]
    change WithLp.toLp 2 (M.mulVec (M⁻¹.mulVec y.ofLp)) = y
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec, WithLp.toLp_ofLp]
  · rw [zero_smul, zero_sub, matrixRayleighOp_apply, _root_.map_neg, _root_.neg_apply, neg_neg]
    change WithLp.toLp 2 (M⁻¹.mulVec (M.mulVec (x : EuclideanSpace ℝ (Fin N)).ofLp)) =
      (x : EuclideanSpace ℝ (Fin N))
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec, WithLp.toLp_ofLp]

/-- Every positive-definite symmetric `N × N` real matrix `M` defines an operator
`matrixRayleighOp M` on `EuclideanSpace ℝ (Fin N)` satisfying `IsPositiveCompactInv`. -/
theorem isPositiveCompactInv_matrixRayleighOp {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.PosDef) :
    IsPositiveCompactInv (matrixRayleighOp M) := by
  set T : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    (Matrix.toEuclideanLin M).toContinuousLinearMap
  have hT_eq : matrixRayleighOp M = (T : _ →ₗ[ℝ] _).toPMap ⊤ := rfl
  have hT_sa : IsSelfAdjoint T :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM.isHermitian)
  refine ⟨hT_eq ▸ LinearPMap.isSelfAdjoint_toPMap_top hT_sa, fun x hx ↦ ?_,
    (isResolventAt_matrixRayleighOp_zero hM).mem_resolventSet, ?_⟩
  · have hx_lp : (x : EuclideanSpace ℝ (Fin N)).ofLp ≠ 0 := fun h0 ↦
      hx (WithLp.ofLp_injective 2 h0)
    rw [RCLike.re_to_real, matrixRayleighOp_apply, Matrix.toLpLin_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    simpa only [RCLike.re_to_real] using hM.re_dotProduct_pos hx_lp
  · exact LinearMap.HasFiniteRange.isCompactOperator (Module.Finite.iff_fg.mp inferInstance)

/-- The orthonormal eigenvector basis of a positive-definite real matrix `M` forms an eigenbasis of
`matrixRayleighOp M`. -/
theorem isEigenbasisOf_matrixRayleighOp {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.PosDef) :
    IsEigenbasisOf (matrixRayleighOp M) hM.isHermitian.eigenvectorBasis.toHilbertBasis
      hM.isHermitian.eigenvalues := by
  refine ⟨hM.eigenvalues_pos, ⟨fun _ ↦ Set.toFinite _⟩, fun i ↦ ⟨Submodule.mem_top, ?_⟩⟩
  rw [OrthonormalBasis.coe_toHilbertBasis, matrixRayleighOp_apply]
  refine PiLp.ext fun j ↦ ?_
  have h := congrFun (hM.isHermitian.mulVec_eigenvectorBasis i) j
  simpa [Matrix.toLpLin_apply] using h

/-- For `N ≠ 0`, a positive-definite `N × N` real matrix has strictly positive first eigenvalue. -/
theorem firstEigenvalue_matrixRayleighOp_pos {N : ℕ} [NeZero N] {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.PosDef) :
    0 < firstEigenvalue (matrixRayleighOp M) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := by infer_instance
  exact (isPositiveCompactInv_matrixRayleighOp hM).firstEigenvalue_pos

/-- The finite-dimensional operator `matrixRayleighOp M` on `EuclideanSpace ℝ (Fin N)` is bounded
(not unbounded). -/
theorem not_isUnbounded_matrixRayleighOp {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    ¬ IsUnbounded (matrixRayleighOp M) := by
  rw [isUnbounded_iff, not_not]
  set T := (Matrix.toEuclideanLin M).toContinuousLinearMap
  exact ⟨‖T‖, fun x ↦ T.le_opNorm (x : EuclideanSpace ℝ (Fin N))⟩

end MatrixRayleighOp

end Papers.arxiv_2303_10669
