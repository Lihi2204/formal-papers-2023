module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tigran Hakobyan, "Dunkl symplectic algebra
   in generalized Calogero models", arXiv:2306.17677 (v1), https://arxiv.org/abs/2306.17677,
   DOI: https://doi.org/10.1088/1751-8121/adaf85. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Distribution.SmoothMap
public import PaperLib.Combinatorics.SymmetricFunction.Jack.Cherednik
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Topology.Sets.Opens

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# Configuration Space and Smooth Differential-Difference Operators

This module defines the `N`-particle distinguishable Calogero configuration space `U_N` (the
hyperplane complement `{x : Fin N → ℝ | Function.Injective x}`), aliases `SmoothConfigFun N K` to
the canonical `C^∞` function algebra `SmoothMap (configOpens N) K` for `[NormedField K]`
`[NormedAlgebra ℝ K]`, and develops the operator algebra `ConfigOp N K := Module.End K`
`(SmoothConfigFun N K)` carrying multiplication, partial derivatives (`SmoothMap.lineDerivCLM`),
particle permutations (`SmoothMap.compCLM`), and canonical polynomial embeddings.

## Main declarations

- `Papers.arxiv_2306_17677.configSpace`: hyperplane complement `{x | Function.Injective x}`.
- `Papers.arxiv_2306_17677.configOpens`: open-set wrapper for `configSpace N`.
- `Papers.arxiv_2306_17677.SmoothConfigFun`: alias for `SmoothMap (configOpens N) K`.
- `Papers.arxiv_2306_17677.ConfigOp`: `K`-linear operators on `SmoothConfigFun N K`.
- `Papers.arxiv_2306_17677.mulOp`, `Papers.arxiv_2306_17677.coordMulOp`,
  `Papers.arxiv_2306_17677.invDiffMulOp`: pointwise multiplication operators.
- `Papers.arxiv_2306_17677.partialDerivOp`: coordinate partial derivative `∂_i`.
- `Papers.arxiv_2306_17677.permOp`, `Papers.arxiv_2306_17677.swapOp`: permutation & swap.
- `Papers.arxiv_2306_17677.polyToSmooth`: canonical embedding `MvPolynomial (Fin N) K →ₐ[K] ...`.

## Source correspondence

- `main.tex`, Section II.A (L241–290).

## Formalization notes

None.
-/

noncomputable section

public section

namespace Papers.arxiv_2306_17677

section ConfigDomain

/-- The `N`-particle configuration space `U_N = {x : Fin N → ℝ | Function.Injective x}`, removing
all pairwise collision hyperplanes `x_i = x_j` (`i ≠ j`). -/
@[expose] def configSpace (N : ℕ) : Set (Fin N → ℝ) :=
  {x | Function.Injective x}

theorem mem_configSpace_iff {N : ℕ} {x : Fin N → ℝ} :
    x ∈ configSpace N ↔ Function.Injective x := by
  rfl

/-- `configSpace N` is an open subset of `Fin N → ℝ`. -/
theorem isOpen_configSpace (N : ℕ) : IsOpen (configSpace N) := by
  have heq : configSpace N = ⋂ i : Fin N, ⋂ j : Fin N,
      if i ≠ j then {x : Fin N → ℝ | x i ≠ x j} else Set.univ := by
    ext x
    simp only [mem_configSpace_iff, Function.Injective, Set.mem_iInter]
    constructor
    · intro hx i j
      split_ifs with hij
      · exact fun hEq ↦ hij (hx hEq)
      · exact Set.mem_univ x
    · intro hx i j hEq
      by_contra hij
      have h := hx i j
      split_ifs at h with hne
      · exact h hEq
      · exact hne hij
  rw [heq]
  refine isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦ ?_
  split_ifs
  · exact isOpen_ne_fun (continuous_apply i) (continuous_apply j)
  · exact isOpen_univ

/-- Open subset carrier for `configSpace N`, compatible with `SmoothMap` and `TestFunction`. -/
@[expose] def configOpens (N : ℕ) : TopologicalSpace.Opens (Fin N → ℝ) :=
  ⟨configSpace N, isOpen_configSpace N⟩

@[simp]
theorem coe_configOpens (N : ℕ) : (configOpens N : Set (Fin N → ℝ)) = configSpace N := by
  rfl

/-- Distinct coordinates of any configuration point have nonzero difference. -/
theorem sub_ne_zero_of_mem_configSpace {N : ℕ} {x : Fin N → ℝ} (hx : x ∈ configSpace N)
    {i j : Fin N} (hij : i ≠ j) : x i - x j ≠ 0 :=
  sub_ne_zero.mpr (fun h ↦ hij (hx h))

/-- Particle permutations preserve the hyperplane complement `configSpace N`. -/
theorem configSpace_perm_mem {N : ℕ} {x : Fin N → ℝ} (hx : x ∈ configSpace N)
    (σ : Equiv.Perm (Fin N)) : x ∘ σ ∈ configSpace N :=
  hx.comp σ.injective

end ConfigDomain

/-- Smooth `K`-valued functions on `configOpens N`, using `SmoothMap (configOpens N) K`. -/
abbrev SmoothConfigFun (N : ℕ) (K : Type*) [NormedField K] [NormedAlgebra ℝ K] : Type _ :=
  SmoothMap (configOpens N) K

/-- The associative `K`-algebra of `K`-linear operators on `SmoothConfigFun N K`. -/
abbrev ConfigOp (N : ℕ) (K : Type*) [NormedField K] [NormedAlgebra ℝ K] : Type _ :=
  Module.End K (SmoothConfigFun N K)

section OperatorAlgebra

variable {N : ℕ} {K : Type*} [NormedField K] [NormedAlgebra ℝ K]

/-- Left multiplication operator `φ · -` on `SmoothConfigFun N K`, via `SmoothMap.mulLeftCLM`. -/
def mulOp (φ : SmoothConfigFun N K) : ConfigOp N K :=
  (SmoothMap.mulLeftCLM φ).toLinearMap

@[simp]
theorem mulOp_apply (φ f : SmoothConfigFun N K) : mulOp φ f = φ * f := by
  ext x; simp [mulOp, smul_eq_mul]

/-- Multiplication by `1` is the identity operator. -/
theorem mulOp_one : mulOp (1 : SmoothConfigFun N K) = 1 := by
  ext f x; simp

/-- `mulOp` sends pointwise multiplication to operator composition. -/
theorem mulOp_mul (φ ψ : SmoothConfigFun N K) : mulOp (φ * ψ) = mulOp φ * mulOp ψ := by
  ext f x; simp [mul_assoc]

/-- Pointwise multiplication operators commute in `ConfigOp N K`. -/
theorem mulOp_comm (φ ψ : SmoothConfigFun N K) : mulOp φ * mulOp ψ = mulOp ψ * mulOp φ := by
  rw [← mulOp_mul, ← mulOp_mul, mul_comm]

/-- `mulOp` preserves addition of smooth functions. -/
theorem mulOp_add (φ ψ : SmoothConfigFun N K) : mulOp (φ + ψ) = mulOp φ + mulOp ψ := by
  ext f x; simp [add_mul]

/-- `mulOp` is `K`-linear in the multiplier. -/
theorem mulOp_smul (c : K) (φ : SmoothConfigFun N K) : mulOp (c • φ) = c • mulOp φ := by
  ext f x
  simp only [mulOp_apply, LinearMap.smul_apply, smul_apply, mul_apply]
  ring

@[simp]
theorem mulOp_algebraMap (c : K) :
    mulOp (algebraMap K (SmoothConfigFun N K) c) = c • (1 : ConfigOp N K) := by
  ext f x; simp

end OperatorAlgebra

section CoordinatesAndDifferences

variable {N : ℕ} (K : Type*) [NormedField K] [NormedAlgebra ℝ K]

private def realToKCLM : ℝ →L[ℝ] K :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (1 : K)

private lemma realToKCLM_apply (r : ℝ) : realToKCLM K r = algebraMap ℝ K r := by
  simp [realToKCLM, Algebra.smul_def]

private lemma contDiff_coord_global (i : Fin N) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : Fin N → ℝ ↦ algebraMap ℝ K (x i)) := by
  have heq : (fun x : Fin N → ℝ ↦ algebraMap ℝ K (x i)) =
      (realToKCLM K).comp (ContinuousLinearMap.proj (R := ℝ) i) := by
    ext x; simp [realToKCLM_apply]
  rw [heq]
  exact ContinuousLinearMap.contDiff _

/-- Smooth `i`-th coordinate function `x_i` on `configSpace N`. -/
def coordFun (i : Fin N) : SmoothConfigFun N K :=
  SmoothMap.ofContDiff (fun x : Fin N → ℝ ↦ algebraMap ℝ K (x i)) (contDiff_coord_global K i)

@[simp]
theorem coordFun_apply (i : Fin N) (x : configOpens N) :
    coordFun K i x = algebraMap ℝ K (x.1 i) := by
  rfl

/-- Coordinate multiplication operator `x_i` on `SmoothConfigFun N K`. -/
def coordMulOp (i : Fin N) : ConfigOp N K :=
  mulOp (coordFun K i)

@[simp]
theorem coordMulOp_apply (i : Fin N) (f : SmoothConfigFun N K) :
    coordMulOp K i f = coordFun K i * f := by
  simp [coordMulOp]

/-- Coordinate multiplication operators commute. -/
theorem coordMulOp_comm (i j : Fin N) :
    coordMulOp K i * coordMulOp K j = coordMulOp K j * coordMulOp K i :=
  mulOp_comm _ _

/-- Smooth inverse-difference function `(x_i - x_j)⁻¹` on `configSpace N` (`0` if `i = j`). -/
def invDiffFun (i j : Fin N) : SmoothConfigFun N K :=
  if hij : i = j then 0
  else
    SmoothMap.ofContDiffOn (fun x : Fin N → ℝ ↦ (algebraMap ℝ K (x i - x j))⁻¹)
      (by
        intro x hx
        refine ContDiffAt.contDiffWithinAt ?_
        have hdiff : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
            (fun y : Fin N → ℝ ↦ algebraMap ℝ K (y i - y j)) x :=
          ((contDiff_coord_global K i).sub
            (contDiff_coord_global K j)).contDiffAt.congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun y ↦ by simp [map_sub])
        have hne : algebraMap ℝ K (x i - x j) ≠ 0 := by
          intro h0
          have hx0 : x i - x j = 0 :=
            (RingHom.injective (algebraMap ℝ K)) (by simpa using h0)
          exact sub_ne_zero_of_mem_configSpace hx hij hx0
        exact hdiff.inv hne)

@[simp]
theorem invDiffFun_self (i : Fin N) : invDiffFun K i i = 0 := by
  simp [invDiffFun]

theorem invDiffFun_apply_of_ne {i j : Fin N} (hij : i ≠ j) (x : configOpens N) :
    invDiffFun K i j x = (algebraMap ℝ K (x.1 i - x.1 j))⁻¹ := by
  simp [invDiffFun, hij, map_sub]

/-- Antisymmetry `(x_j - x_i)⁻¹ = -(x_i - x_j)⁻¹` of inverse-difference functions. -/
theorem invDiffFun_swap (i j : Fin N) : invDiffFun K j i = -invDiffFun K i j := by
  by_cases hij : i = j
  · subst hij; simp
  · ext x
    have hji : j ≠ i := Ne.symm hij
    simp only [invDiffFun_apply_of_ne K hji, invDiffFun_apply_of_ne K hij, neg_apply]
    rw [← inv_neg, ← map_neg, neg_sub]

/-- Cancellation `(x_i - x_j) * (x_i - x_j)⁻¹ = 1` on `configSpace N` for `i ≠ j`. -/
theorem coord_sub_mul_invDiffFun {i j : Fin N} (hij : i ≠ j) :
    (coordFun K i - coordFun K j) * invDiffFun K i j = 1 := by
  ext x
  simp only [mul_apply, sub_apply, coordFun_apply, invDiffFun_apply_of_ne K hij, one_apply,
    ← map_sub]
  have hne : algebraMap ℝ K (x.1 i - x.1 j) ≠ 0 := by
    intro h0
    have hx0 : x.1 i - x.1 j = 0 :=
      (RingHom.injective (algebraMap ℝ K)) (by simpa using h0)
    exact sub_ne_zero_of_mem_configSpace x.2 hij hx0
  exact mul_inv_cancel₀ hne

/-- Multiplication operator `(x_i - x_j)⁻¹` on `SmoothConfigFun N K`. -/
def invDiffMulOp (i j : Fin N) : ConfigOp N K :=
  mulOp (invDiffFun K i j)

@[simp]
theorem invDiffMulOp_apply (i j : Fin N) (f : SmoothConfigFun N K) :
    invDiffMulOp K i j f = invDiffFun K i j * f := by
  simp [invDiffMulOp]

@[simp]
theorem invDiffMulOp_self (i : Fin N) : invDiffMulOp K i i = 0 := by
  ext f x; simp [invDiffMulOp_apply]

/-- Antisymmetry of inverse-difference multiplication operators. -/
theorem invDiffMulOp_swap (i j : Fin N) : invDiffMulOp K j i = -invDiffMulOp K i j := by
  ext f x
  rw [LinearMap.neg_apply, invDiffMulOp_apply, invDiffMulOp_apply, invDiffFun_swap, neg_mul]

end CoordinatesAndDifferences

section PartialDerivatives

variable {N : ℕ} {K : Type*} [NormedField K] [NormedAlgebra ℝ K]

/-- Partial derivative operator `∂_i` in `ConfigOp N K`, via `SmoothMap.lineDerivCLM`. -/
def partialDerivOp (i : Fin N) : ConfigOp N K :=
  (SmoothMap.lineDerivCLM K (Pi.single i (1 : ℝ))).toLinearMap

theorem partialDerivOp_apply (i : Fin N) (f : SmoothConfigFun N K) (x : configOpens N) :
    partialDerivOp i f x = fderiv ℝ f.extend x.1 (Pi.single i 1) :=
  SmoothMap.lineDerivCLM_apply_eq_fderiv K (Pi.single i 1) f x

/-- Leibniz product rule for `∂_i` on `SmoothConfigFun N K`. -/
theorem partialDerivOp_mul (i : Fin N) (f g : SmoothConfigFun N K) :
    partialDerivOp i (f * g) = partialDerivOp i f * g + f * partialDerivOp i g := by
  have hfg : f * g = SmoothMap.mulLeftCLM f g := by
    ext x; simp [smul_eq_mul]
  have hlin := SmoothMap.lineDerivCLM_mulLeftCLM (𝕜 := K) (Pi.single i (1 : ℝ)) f g
  have h1 : SmoothMap.mulLeftCLM (SmoothMap.lineDerivCLM K (Pi.single i (1 : ℝ)) f) g =
      partialDerivOp i f * g := by
    ext x; simp [partialDerivOp, smul_eq_mul]
  have h2 : SmoothMap.mulLeftCLM f (SmoothMap.lineDerivCLM K (Pi.single i (1 : ℝ)) g) =
      f * partialDerivOp i g := by
    ext x; simp [partialDerivOp, smul_eq_mul]
  calc
    partialDerivOp i (f * g) = SmoothMap.lineDerivCLM K (Pi.single i (1 : ℝ))
        (SmoothMap.mulLeftCLM f g) := by rw [← hfg]; rfl
    _ = partialDerivOp i f * g + f * partialDerivOp i g := by rw [hlin, h1, h2]

/-- Schwarz symmetry of coordinate partial derivatives applied to a smooth function. -/
theorem partialDerivOp_comm_apply (i j : Fin N) (f : SmoothConfigFun N K) :
    partialDerivOp i (partialDerivOp j f) = partialDerivOp j (partialDerivOp i f) := by
  dsimp [partialDerivOp]
  exact SmoothMap.lineDerivCLM_comm K (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ)) f

/-- Commutativity `[∂_i, ∂_j] = 0` in `ConfigOp N K`. -/
theorem partialDerivOp_comm (i j : Fin N) :
    partialDerivOp (K := K) i * partialDerivOp j = partialDerivOp j * partialDerivOp i := by
  ext f x
  rw [mul_apply_eq_comp, mul_apply_eq_comp, partialDerivOp_comm_apply]

/-- Constant functions have zero partial derivatives. -/
theorem partialDerivOp_const (c : K) (i : Fin N) :
    partialDerivOp i (algebraMap K (SmoothConfigFun N K) c) = 0 := by
  dsimp [partialDerivOp]
  exact SmoothMap.lineDerivCLM_const (E := Fin N → ℝ) K (Pi.single i (1 : ℝ)) c

/-- Partial derivative `∂_i x_j = δ_{ij}` on `configSpace N`. -/
theorem partialDerivOp_coordFun (i j : Fin N) :
    partialDerivOp i (coordFun K j) = if i = j then 1 else 0 := by
  ext x
  have hcd := SmoothMap.lineDerivCLM_ofContDiff_eq_fderiv K (Pi.single i (1 : ℝ))
    (fun y : Fin N → ℝ ↦ algebraMap ℝ K (y j)) (contDiff_coord_global K j) x
  change partialDerivOp i (coordFun K j) x = _ at hcd
  rw [hcd]
  let φ : (Fin N → ℝ) →L[ℝ] K :=
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (1 : K)).comp (ContinuousLinearMap.proj (R := ℝ) j)
  have hlin : (fun y : Fin N → ℝ ↦ algebraMap ℝ K (y j)) = φ := by
    ext y; simp [φ, Algebra.smul_def]
  rw [hlin, ContinuousLinearMap.fderiv]
  by_cases hij : i = j
  · subst hij; simp [φ, Algebra.smul_def]
  · simp [φ, hij]

/-- Quotient rule for `∂_k (x_i - x_j)⁻¹` on `configSpace N` (`i ≠ j`). -/
theorem partialDerivOp_invDiffFun (k i j : Fin N) (hij : i ≠ j) :
    partialDerivOp k (invDiffFun K i j) =
      (if k = i then -1 else if k = j then 1 else 0) • (invDiffFun K i j) ^ 2 := by
  have hprod := congrArg (partialDerivOp k) (coord_sub_mul_invDiffFun K hij)
  have h1 : partialDerivOp k (1 : SmoothConfigFun N K) = 0 := by
    simpa using partialDerivOp_const (N := N) (1 : K) k
  rw [h1, partialDerivOp_mul] at hprod
  have hc : partialDerivOp k (coordFun K i - coordFun K j) =
      if k = i then 1 else if k = j then -1 else 0 := by
    rw [map_sub, partialDerivOp_coordFun, partialDerivOp_coordFun]
    by_cases hki : k = i
    · simp [hki, hij]
    · by_cases hkj : k = j
      · simp [hkj, hij.symm]
      · simp [hki, hkj]
  rw [hc] at hprod
  have h0 : (coordFun K i - coordFun K j) * partialDerivOp k (invDiffFun K i j) =
      -((if k = i then 1 else if k = j then -1 else 0) * invDiffFun K i j) :=
    eq_neg_of_add_eq_zero_right hprod
  have hmul : invDiffFun K i j * ((coordFun K i - coordFun K j) *
      partialDerivOp k (invDiffFun K i j)) =
      invDiffFun K i j * (-((if k = i then 1 else if k = j then -1 else 0) *
        invDiffFun K i j)) := by
    rw [h0]
  rw [← mul_assoc, mul_comm (invDiffFun K i j) (coordFun K i - coordFun K j),
    coord_sub_mul_invDiffFun K hij, one_mul] at hmul
  rw [hmul]
  ext x
  by_cases hki : k = i
  · simp [hki, pow_two]
  · by_cases hkj : k = j
    · simp [hkj, hij.symm, pow_two]
    · simp [hki, hkj]

end PartialDerivatives

section Permutations

variable {N : ℕ} (K : Type*) [NormedField K] [NormedAlgebra ℝ K]

private def permCLM (σ : Equiv.Perm (Fin N)) : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (R := ℝ) (σ i)

private lemma permCLM_apply (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ) :
    permCLM σ x = x ∘ σ := by
  rfl

private lemma permCLM_single (σ : Equiv.Perm (Fin N)) (k : Fin N) :
    permCLM σ (Pi.single (σ k) (1 : ℝ)) = Pi.single k 1 := by
  ext m
  simp only [permCLM_apply, Function.comp_apply]
  by_cases hm : m = k
  · subst hm; simp
  · simp [Pi.single_eq_of_ne (σ.injective.ne hm), Pi.single_eq_of_ne hm]

/-- Particle permutation operator `(s_σ f)(x) = f(x ∘ σ)` via `SmoothMap.compCLM`. -/
def permOp (σ : Equiv.Perm (Fin N)) : ConfigOp N K :=
  (SmoothMap.compCLM K (permCLM σ) (permCLM σ).contDiff.contDiffOn
    (fun _ hx ↦ coe_configOpens N ▸
      configSpace_perm_mem (coe_configOpens N ▸ hx) σ)).toLinearMap

@[simp]
theorem permOp_apply (σ : Equiv.Perm (Fin N)) (f : SmoothConfigFun N K) (x : configOpens N) :
    permOp K σ f x = f ⟨x.1 ∘ σ, configSpace_perm_mem x.2 σ⟩ := by
  dsimp [permOp]
  exact SmoothMap.compCLM_apply K (permCLM σ) (permCLM σ).contDiff.contDiffOn _ f x

theorem permOp_one : permOp K (1 : Equiv.Perm (Fin N)) = 1 := by
  ext f x; simp

theorem permOp_mul (σ τ : Equiv.Perm (Fin N)) :
    permOp K (σ * τ) = permOp K σ * permOp K τ := by
  ext f x; rw [mul_apply_eq_comp]; simp [permOp_apply]; rfl

theorem permOp_mul_apply (σ : Equiv.Perm (Fin N)) (f g : SmoothConfigFun N K) :
    permOp K σ (f * g) = permOp K σ f * permOp K σ g := by
  ext x; simp

theorem permOp_one_apply (σ : Equiv.Perm (Fin N)) :
    permOp K σ (1 : SmoothConfigFun N K) = 1 := by
  ext x; simp

theorem permOp_coordFun (σ : Equiv.Perm (Fin N)) (k : Fin N) :
    permOp K σ (coordFun K k) = coordFun K (σ k) := by
  ext x; simp

theorem permOp_invDiffFun (σ : Equiv.Perm (Fin N)) (i j : Fin N) :
    permOp K σ (invDiffFun K i j) = invDiffFun K (σ i) (σ j) := by
  by_cases hij : i = j
  · subst hij; simp
  · have hσ : σ i ≠ σ j := σ.injective.ne hij
    ext x
    simp [permOp_apply, invDiffFun_apply_of_ne K hij, invDiffFun_apply_of_ne K hσ]

/-- Equivariance `s_σ ∂_k = ∂_{σ k} s_σ` between permutations and partial derivatives. -/
theorem permOp_mul_partialDerivOp (σ : Equiv.Perm (Fin N)) (k : Fin N) :
    permOp K σ * partialDerivOp k = partialDerivOp (σ k) * permOp K σ := by
  ext f x
  rw [mul_apply_eq_comp, mul_apply_eq_comp, permOp_apply, partialDerivOp_apply,
    partialDerivOp_apply]
  have hfd : fderiv ℝ (permOp K σ f).extend x.1 = fderiv ℝ (f.extend ∘ permCLM σ) x.1 := by
    rw [← SmoothMap.fderivWithin_extend_eq_fderiv (permOp K σ f) x.2,
      SmoothMap.fderivWithin_extend_eq_of_eqOn (permOp K σ f) (g := f.extend ∘ permCLM σ)
        (fun y ↦ by simp [permOp_apply, Function.comp_apply, permCLM_apply,
          f.extend_apply_of_mem (configSpace_perm_mem y.2 σ)]) x.2,
      fderivWithin_of_isOpen (configOpens N).isOpen x.2]
  have hdf : DifferentiableAt ℝ f.extend (permCLM σ x.1) := by
    rw [permCLM_apply]
    exact (f.contDiffAt_extend (configSpace_perm_mem x.2 σ)).differentiableAt (by simp)
  have hcomp : fderiv ℝ (f.extend ∘ permCLM σ) x.1 =
      (fderiv ℝ f.extend (permCLM σ x.1)).comp (permCLM σ) :=
    (hdf.hasFDerivAt.comp x.1 (permCLM σ).hasFDerivAt).fderiv
  rw [hfd, hcomp, ContinuousLinearMap.comp_apply, permCLM_single, permCLM_apply]

/-- Particle transposition operator `s_{ij}` swapping coordinates `i` and `j`. -/
def swapOp (i j : Fin N) : ConfigOp N K :=
  permOp K (Equiv.swap i j)

@[simp]
theorem swapOp_apply (i j : Fin N) (f : SmoothConfigFun N K) (x : configOpens N) :
    swapOp K i j f x = f ⟨x.1 ∘ Equiv.swap i j, configSpace_perm_mem x.2 _⟩ :=
  permOp_apply K (Equiv.swap i j) f x

@[simp]
theorem swapOp_self (i : Fin N) : swapOp K i i = 1 := by
  rw [swapOp, Equiv.swap_self]
  exact permOp_one K

theorem swapOp_comm (i j : Fin N) : swapOp K i j = swapOp K j i := by
  simp [swapOp, Equiv.swap_comm]

@[simp]
theorem swapOp_sq (i j : Fin N) : swapOp K i j * swapOp K i j = 1 := by
  rw [swapOp, ← permOp_mul, Equiv.swap_mul_self, permOp_one]

theorem swapOp_mul_apply (i j : Fin N) (f g : SmoothConfigFun N K) :
    swapOp K i j (f * g) = swapOp K i j f * swapOp K i j g :=
  permOp_mul_apply K (Equiv.swap i j) f g

theorem swapOp_coordFun (i j k : Fin N) :
    swapOp K i j (coordFun K k) = coordFun K (Equiv.swap i j k) :=
  permOp_coordFun K (Equiv.swap i j) k

theorem swapOp_invDiffFun (i j a b : Fin N) :
    swapOp K i j (invDiffFun K a b) = invDiffFun K (Equiv.swap i j a) (Equiv.swap i j b) :=
  permOp_invDiffFun K (Equiv.swap i j) a b

/-- Equivariance `s_{ij} ∂_k = ∂_{s_{ij}(k)} s_{ij}` of coordinate derivatives under swaps. -/
theorem swapOp_mul_partialDerivOp (i j k : Fin N) :
    swapOp K i j * partialDerivOp k = partialDerivOp (Equiv.swap i j k) * swapOp K i j :=
  permOp_mul_partialDerivOp K (Equiv.swap i j) k

end Permutations

section PolynomialEmbedding

variable {N : ℕ} (K : Type*) [NormedField K] [NormedAlgebra ℝ K]

/-- Canonical embedding of multivariate polynomials into `SmoothConfigFun N K`. -/
def polyToSmooth : MvPolynomial (Fin N) K →ₐ[K] SmoothConfigFun N K :=
  MvPolynomial.aeval (coordFun K)

@[simp]
theorem polyToSmooth_X (i : Fin N) :
    polyToSmooth K (MvPolynomial.X i) = coordFun K i :=
  MvPolynomial.aeval_X _ i

theorem polyToSmooth_C (c : K) :
    polyToSmooth K (MvPolynomial.C c) = algebraMap K (SmoothConfigFun N K) c :=
  AlgHom.commutes _ c

theorem polyToSmooth_apply (p : MvPolynomial (Fin N) K) (x : configOpens N) :
    polyToSmooth K p x = MvPolynomial.eval (fun i ↦ algebraMap ℝ K (x.1 i)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- Intertwining of smooth and formal polynomial partial derivatives via `polyToSmooth`. -/
theorem partialDerivOp_polyToSmooth (i : Fin N) (p : MvPolynomial (Fin N) K) :
    partialDerivOp i (polyToSmooth K p) = polyToSmooth K (MvPolynomial.pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [polyToSmooth_C, partialDerivOp_const, MvPolynomial.pderiv_C, map_zero]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, polyToSmooth_X, partialDerivOp_mul, hp, partialDerivOp_coordFun,
      MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply]
    by_cases hji : j = i
    · subst hji; simp [mul_comm]
    · have hij : i ≠ j := fun h ↦ hji h.symm
      simp [hij, hji]

/-- Intertwining of particle permutations via `polyToSmooth`. -/
theorem permOp_polyToSmooth (σ : Equiv.Perm (Fin N)) (p : MvPolynomial (Fin N) K) :
    permOp K σ (polyToSmooth K p) = polyToSmooth K (MvPolynomial.rename σ p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.rename_C, polyToSmooth_C]
    ext x; simp [permOp_apply]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [permOp_mul_apply, hp, permOp_coordFun]

/-- Intertwining of particle transpositions via `polyToSmooth`. -/
theorem swapOp_polyToSmooth (i j : Fin N) (p : MvPolynomial (Fin N) K) :
    swapOp K i j (polyToSmooth K p) = polyToSmooth K (MvPolynomial.swapVar i j p) := by
  rw [swapOp, permOp_polyToSmooth, MvPolynomial.swapVar_apply]

/-- Divided-difference identity `(x_i - x_j)⁻¹ (p - s_{ij} p) = ∂_{ij}^div p` on `configSpace N`.
-/
theorem invDiff_mul_sub_swap_polyToSmooth {i j : Fin N} (hij : i ≠ j)
    (p : MvPolynomial (Fin N) K) :
    invDiffFun K i j * (polyToSmooth K p - swapOp K i j (polyToSmooth K p)) =
      polyToSmooth K (MvPolynomial.divDiff i j p) := by
  have hdiv := congrArg (polyToSmooth K) (MvPolynomial.mul_divDiff i j p)
  simp only [map_mul, map_sub, polyToSmooth_X, swapOp_polyToSmooth] at hdiv ⊢
  calc
    invDiffFun K i j * (polyToSmooth K p - polyToSmooth K (MvPolynomial.swapVar i j p))
        = invDiffFun K i j * ((coordFun K i - coordFun K j) *
            polyToSmooth K (MvPolynomial.divDiff i j p)) := by rw [← hdiv]
    _ = ((coordFun K i - coordFun K j) * invDiffFun K i j) *
            polyToSmooth K (MvPolynomial.divDiff i j p) := by ring
    _ = polyToSmooth K (MvPolynomial.divDiff i j p) := by
      rw [coord_sub_mul_invDiffFun K hij, one_mul]

end PolynomialEmbedding

end Papers.arxiv_2306_17677
