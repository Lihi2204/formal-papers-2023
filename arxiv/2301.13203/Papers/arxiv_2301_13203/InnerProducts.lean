module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqi Chen, Saiyu Wang, Hui Zhang, "The
   moment map for the variety of Leibniz algebras", arXiv:2301.13203,
   https://arxiv.org/abs/2301.13203, DOI: https://doi.org/10.1142/s0219199723500438. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Trace
public import Papers.arxiv_2301_13203.MetricOrbit
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Invariant Inner Products on `AlgSpace` and Hermitian Endomorphisms

Formalization of the $\mathrm{U}(n)$-invariant Hermitian inner product on $V_n$,
the $\mathrm{Ad}(\mathrm{U}(n))$-invariant trace inner product on $\mathfrak{gl}(n, \mathbb{C})$,
and the real Hilbert space $\mathrm{i}\mathfrak{u}(n) = \mathrm{HermitianEnd}$ from Section 3 of
Zhiqi Chen, Saiyu Wang, and Hui Zhang, *The moment map for the variety of Leibniz algebras*
(`arXiv:2301.13203v1`), proved in Lean with standard axioms.

## Main declarations

- `instInnerProductSpaceComplexAlgSpace`, `algSpace_inner_def`,
  `inner_algSpace_eq_sum_orthonormalBasis`, `inner_algSpace_eq_sum_inner`,
  `inner_gl_smul_of_mem_unitarySubgroup`, `inner_lieAct_left`:
  the $\mathrm{U}(n)$-invariant Hermitian inner product on $V_n$ and its adjoint formula for
  `lieAct`.
- `endInner`, `endInner_eq_sum_orthonormalBasis`, `endInner_conj_of_mem_unitarySubgroup`:
  the $\mathrm{Ad}(\mathrm{U}(n))$-invariant trace inner product $(A, B) = \mathrm{tr}(AB^*)$.
- `HermitianEnd`, `instInnerProductSpaceRealHermitianEnd`, `instCompleteSpaceHermitianEnd`,
  `trace_hermitianEnd_mul_eq_inner`, `adUnitaryHerm`, `inner_adUnitaryHerm`:
  the real Hilbert space $\mathrm{i}\mathfrak{u}(n)$ with its $\mathrm{Ad}(\mathrm{U}(n))$-action.

## Source correspondence

- `main.tex` (`\label{section3}`, lines 281--290):
  - `\label{metric}`: `algSpace_inner_def`, `inner_algSpace_eq_sum_orthonormalBasis`,
    `inner_gl_smul_of_mem_unitarySubgroup`.
  - `\label{product}`: `endInner`, `HermitianEnd`, `hermitianEnd_inner_def`, `adUnitaryHerm`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_2301_13203

noncomputable section

section InnerProducts

variable {n : ℕ}

/-- Orthonormal-basis expression for the Hermitian inner product on $V_n$. -/
def algSpaceInnerCoreFun (b : OrthonormalBasis (Fin n) ℂ (Cn n))
    (μ ν : AlgSpace n) : ℂ :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
    ⟪μ (b i) (b j), b k⟫_ℂ * starRingEnd ℂ ⟪ν (b i) (b j), b k⟫_ℂ

/-- Changing the orthonormal basis leaves `algSpaceInnerCoreFun` unchanged. -/
private theorem algSpaceInnerCoreFun_eq (b₁ b₂ : OrthonormalBasis (Fin n) ℂ (Cn n))
    (μ ν : AlgSpace n) :
    algSpaceInnerCoreFun b₁ μ ν = algSpaceInnerCoreFun b₂ μ ν := by
  have step_k (x y : Cn n) :
      ∑ k : Fin n, ⟪μ x y, b₁ k⟫_ℂ * starRingEnd ℂ ⟪ν x y, b₁ k⟫_ℂ = ⟪μ x y, ν x y⟫_ℂ := by
    calc
      ∑ k : Fin n, ⟪μ x y, b₁ k⟫_ℂ * starRingEnd ℂ ⟪ν x y, b₁ k⟫_ℂ
          = ∑ k : Fin n, ⟪μ x y, b₁ k⟫_ℂ * ⟪b₁ k, ν x y⟫_ℂ := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [inner_conj_symm]
      _ = ⟪μ x y, ν x y⟫_ℂ := b₁.sum_inner_mul_inner (μ x y) (ν x y)
  have step_k2 (x y : Cn n) :
      ∑ k : Fin n, ⟪μ x y, b₂ k⟫_ℂ * starRingEnd ℂ ⟪ν x y, b₂ k⟫_ℂ = ⟪μ x y, ν x y⟫_ℂ := by
    calc
      ∑ k : Fin n, ⟪μ x y, b₂ k⟫_ℂ * starRingEnd ℂ ⟪ν x y, b₂ k⟫_ℂ
          = ∑ k : Fin n, ⟪μ x y, b₂ k⟫_ℂ * ⟪b₂ k, ν x y⟫_ℂ := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [inner_conj_symm]
      _ = ⟪μ x y, ν x y⟫_ℂ := b₂.sum_inner_mul_inner (μ x y) (ν x y)
  have step_j (x : Cn n) :
      ∑ j : Fin n, ⟪μ x (b₁ j), ν x (b₁ j)⟫_ℂ = ∑ j : Fin n, ⟪μ x (b₂ j), ν x (b₂ j)⟫_ℂ := by
    have h1 (j : Fin n) : ⟪μ x (b₁ j), ν x (b₁ j)⟫_ℂ =
        ⟪b₁ j, ((μ.toBilin x).adjoint * ν.toBilin x) (b₁ j)⟫_ℂ := by
      rw [Module.End.mul_eq_comp, LinearMap.comp_apply, LinearMap.adjoint_inner_right]
    have h2 (j : Fin n) : ⟪μ x (b₂ j), ν x (b₂ j)⟫_ℂ =
        ⟪b₂ j, ((μ.toBilin x).adjoint * ν.toBilin x) (b₂ j)⟫_ℂ := by
      rw [Module.End.mul_eq_comp, LinearMap.comp_apply, LinearMap.adjoint_inner_right]
    simp_rw [h1, h2]
    rw [← LinearMap.trace_eq_sum_inner _ b₁, ← LinearMap.trace_eq_sum_inner _ b₂]
  have step_i (j : Fin n) :
      ∑ i : Fin n, ⟪μ (b₁ i) (b₂ j), ν (b₁ i) (b₂ j)⟫_ℂ =
        ∑ i : Fin n, ⟪μ (b₂ i) (b₂ j), ν (b₂ i) (b₂ j)⟫_ℂ := by
    have h1 (i : Fin n) : ⟪μ (b₁ i) (b₂ j), ν (b₁ i) (b₂ j)⟫_ℂ =
        ⟪b₁ i, ((μ.toBilin.flip (b₂ j)).adjoint * ν.toBilin.flip (b₂ j)) (b₁ i)⟫_ℂ := by
      rw [Module.End.mul_eq_comp, LinearMap.comp_apply, LinearMap.adjoint_inner_right]
      rfl
    have h2 (i : Fin n) : ⟪μ (b₂ i) (b₂ j), ν (b₂ i) (b₂ j)⟫_ℂ =
        ⟪b₂ i, ((μ.toBilin.flip (b₂ j)).adjoint * ν.toBilin.flip (b₂ j)) (b₂ i)⟫_ℂ := by
      rw [Module.End.mul_eq_comp, LinearMap.comp_apply, LinearMap.adjoint_inner_right]
      rfl
    simp_rw [h1, h2]
    rw [← LinearMap.trace_eq_sum_inner _ b₁, ← LinearMap.trace_eq_sum_inner _ b₂]
  calc
    algSpaceInnerCoreFun b₁ μ ν
        = ∑ i : Fin n, ∑ j : Fin n, ⟪μ (b₁ i) (b₁ j), ν (b₁ i) (b₁ j)⟫_ℂ := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ step_k (b₁ i) (b₁ j)
    _ = ∑ i : Fin n, ∑ j : Fin n, ⟪μ (b₁ i) (b₂ j), ν (b₁ i) (b₂ j)⟫_ℂ := by
          refine Finset.sum_congr rfl fun i _ ↦ step_j (b₁ i)
    _ = ∑ j : Fin n, ∑ i : Fin n, ⟪μ (b₁ i) (b₂ j), ν (b₁ i) (b₂ j)⟫_ℂ := Finset.sum_comm
    _ = ∑ j : Fin n, ∑ i : Fin n, ⟪μ (b₂ i) (b₂ j), ν (b₂ i) (b₂ j)⟫_ℂ := by
          refine Finset.sum_congr rfl fun j _ ↦ step_i j
    _ = ∑ i : Fin n, ∑ j : Fin n, ⟪μ (b₂ i) (b₂ j), ν (b₂ i) (b₂ j)⟫_ℂ := Finset.sum_comm
    _ = algSpaceInnerCoreFun b₂ μ ν := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            (step_k2 (b₂ i) (b₂ j)).symm

/-- Core Hermitian inner product data on `AlgSpace n`. -/
@[instance_reducible]
def algSpaceInnerCore (n : ℕ) : InnerProductSpace.Core ℂ (AlgSpace n) where
  inner μ ν := algSpaceInnerCoreFun (stdBasis n) μ ν
  conj_inner_symm μ ν := by
    simp only [algSpaceInnerCoreFun, map_sum, map_mul, starRingEnd_self_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  re_inner_nonneg μ := by
    change 0 ≤ (algSpaceInnerCoreFun (stdBasis n) μ μ).re
    simp only [algSpaceInnerCoreFun, Complex.mul_conj', Complex.re_sum, ← Complex.ofReal_pow,
      Complex.ofReal_re]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  definite μ hμ := by
    have hre : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        ‖⟪μ (stdBasis n i) (stdBasis n j), stdBasis n k⟫_ℂ‖ ^ 2) = 0 := by
      have h0 := congrArg Complex.re hμ
      simp only [algSpaceInnerCoreFun, Complex.mul_conj', Complex.re_sum, ← Complex.ofReal_pow,
        Complex.ofReal_re] at h0
      exact h0
    have h0 (i j k : Fin n) : ⟪μ (stdBasis n i) (stdBasis n j), stdBasis n k⟫_ℂ = 0 := by
      have hi : (∑ j : Fin n, ∑ k : Fin n,
          ‖⟪μ (stdBasis n i) (stdBasis n j), stdBasis n k⟫_ℂ‖ ^ 2) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
          Finset.sum_nonneg fun b _ ↦ Finset.sum_nonneg fun c _ ↦ sq_nonneg _).mp hre
          i (Finset.mem_univ i)
      have hj : (∑ k : Fin n,
          ‖⟪μ (stdBasis n i) (stdBasis n j), stdBasis n k⟫_ℂ‖ ^ 2) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
          Finset.sum_nonneg fun c _ ↦ sq_nonneg _).mp hi j (Finset.mem_univ j)
      have hk : ‖⟪μ (stdBasis n i) (stdBasis n j), stdBasis n k⟫_ℂ‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun c _ ↦ sq_nonneg _).mp hj k (Finset.mem_univ k)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hk)
    refine AlgSpace.ext fun x y ↦ ?_
    have hx : x = ∑ i : Fin n, ⟪stdBasis n i, x⟫_ℂ • stdBasis n i :=
      ((stdBasis n).sum_repr' x).symm
    have hy : y = ∑ j : Fin n, ⟪stdBasis n j, y⟫_ℂ • stdBasis n j :=
      ((stdBasis n).sum_repr' y).symm
    have h_rhs : (0 : AlgSpace n) x y = 0 := rfl
    rw [h_rhs, hx, hy]
    simp only [AlgSpace.map_smul_left, AlgSpace.map_smul_right, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    have hji : (μ.toBilin (stdBasis n j)) (stdBasis n i) = 0 := by
      change μ (stdBasis n j) (stdBasis n i) = 0
      rw [← (stdBasis n).sum_repr' (μ (stdBasis n j) (stdBasis n i))]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [← inner_conj_symm, h0 j i k, map_zero, zero_smul]
    rw [hji, smul_zero, smul_zero]
  add_left μ₁ μ₂ ν := by
    simp only [algSpaceInnerCoreFun, AlgSpace.add_apply, inner_add_left, add_mul,
      Finset.sum_add_distrib]
  smul_left μ ν c := by
    simp only [algSpaceInnerCoreFun, AlgSpace.smul_complex_apply, inner_smul_left, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ ?_
    ring

/-- Normed additive commutative group structure on $V_n$ induced by the Hermitian inner product
`\label{metric}`. -/
instance instNormedAddCommGroupAlgSpace : NormedAddCommGroup (AlgSpace n) :=
  (algSpaceInnerCore n).toNormedAddCommGroup

/-- Hermitian inner product space structure on $V_n$. -/
instance instInnerProductSpaceComplexAlgSpace : InnerProductSpace ℂ (AlgSpace n) :=
  InnerProductSpace.ofCore (algSpaceInnerCore n).toCore

/-- Real normed space structure on $V_n$ (restricting scalars from $\mathbb{C}$). -/
instance instNormedSpaceRealAlgSpace : NormedSpace ℝ (AlgSpace n) :=
  NormedSpace.restrictScalars ℝ ℂ (AlgSpace n)

/-- Formula for the complex inner product on $V_n$ in terms of the standard orthonormal basis:
note `⟪μ, ν⟫_ℂ` is conjugate-linear in `μ` and $\mathbb{C}$-linear in `ν`, matching Mathlib's
convention. -/
theorem algSpace_inner_def (μ ν : AlgSpace n) :
    ⟪μ, ν⟫_ℂ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      ⟪μ (stdBasis n i) (stdBasis n j), stdBasis n k⟫_ℂ *
        starRingEnd ℂ ⟪ν (stdBasis n i) (stdBasis n j), stdBasis n k⟫_ℂ :=
  rfl

/-- Independence of orthonormal basis for the inner product on $V_n$: for any orthonormal basis $b$,
$\langle \mu, \nu \rangle_{\mathbb{C}} =
\sum_{i,j,k} \langle \mu(b_i, b_j), b_k \rangle \overline{\langle \nu(b_i, b_j), b_k \rangle}$. -/
theorem inner_algSpace_eq_sum_orthonormalBasis (b : OrthonormalBasis (Fin n) ℂ (Cn n))
    (μ ν : AlgSpace n) :
    ⟪μ, ν⟫_ℂ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      ⟪μ (b i) (b j), b k⟫_ℂ * starRingEnd ℂ ⟪ν (b i) (b j), b k⟫_ℂ :=
  algSpaceInnerCoreFun_eq (stdBasis n) b μ ν

/-- Alternate trace-sum identity $\langle \mu, \nu \rangle_{\mathbb{C}} =
\sum_{i,j} \langle \mu(b_i, b_j), \nu(b_i, b_j) \rangle_{\mathbb{C}}$. -/
theorem inner_algSpace_eq_sum_inner (b : OrthonormalBasis (Fin n) ℂ (Cn n))
    (μ ν : AlgSpace n) :
    ⟪μ, ν⟫_ℂ = ∑ i : Fin n, ∑ j : Fin n, ⟪μ (b i) (b j), ν (b i) (b j)⟫_ℂ := by
  rw [inner_algSpace_eq_sum_orthonormalBasis b μ ν]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 (k : Fin n) :
      ⟪μ (b i) (b j), b k⟫_ℂ * starRingEnd ℂ ⟪ν (b i) (b j), b k⟫_ℂ =
        ⟪μ (b i) (b j), b k⟫_ℂ * ⟪b k, ν (b i) (b j)⟫_ℂ := by
    rw [inner_conj_symm]
  simp_rw [h1]
  exact b.sum_inner_mul_inner (μ (b i) (b j)) (ν (b i) (b j))

/-- The Hermitian inner product on $V_n$ is $\mathrm{U}(n)$-invariant:
$\langle k \cdot \mu, k \cdot \nu \rangle = \langle \mu, \nu \rangle$ for all $k \in \mathrm{U}(n)$.
-/
theorem inner_gl_smul_of_mem_unitarySubgroup {k : LinearMap.GeneralLinearGroup ℂ (Cn n)}
    (hk : k ∈ UnitarySubgroup n) (μ ν : AlgSpace n) :
    ⟪k • μ, k • ν⟫_ℂ = ⟪μ, ν⟫_ℂ := by
  let U : Cn n ≃ₗᵢ[ℂ] Cn n :=
    { k.toLinearEquiv with
      norm_map' := fun x ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← inner_self_eq_norm_sq (𝕜 := ℂ),
          ← inner_self_eq_norm_sq (𝕜 := ℂ)]
        exact congrArg Complex.re (inner_apply_of_mem_unitarySubgroup hk x x) }
  let b := (stdBasis n).map U
  rw [inner_algSpace_eq_sum_inner b (k • μ) (k • ν),
    inner_algSpace_eq_sum_inner (stdBasis n) μ ν]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hb (m : Fin n) : b m = k.toLinearEquiv (stdBasis n m) := rfl
  simp only [hb, gl_smul_algSpace_apply, gl_inv_apply_apply]
  exact inner_apply_of_mem_unitarySubgroup hk _ _

/-- Norm invariance under $\mathrm{U}(n)$: $\|k \cdot \mu\| = \|\mu\|$ for $k \in \mathrm{U}(n)$.
-/
theorem norm_gl_smul_of_mem_unitarySubgroup {k : LinearMap.GeneralLinearGroup ℂ (Cn n)}
    (hk : k ∈ UnitarySubgroup n) (μ : AlgSpace n) :
    ‖k • μ‖ = ‖μ‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← inner_self_eq_norm_sq (𝕜 := ℂ),
    ← inner_self_eq_norm_sq (𝕜 := ℂ)]
  exact congrArg Complex.re (inner_gl_smul_of_mem_unitarySubgroup hk μ μ)

/-- Adjoint identity for the infinitesimal $\mathfrak{gl}(n, \mathbb{C})$ action on $V_n$:
$\langle B \cdot \nu, \mu \rangle = \langle \nu, B^* \cdot \mu \rangle$. -/
theorem inner_lieAct_left (B : Module.End ℂ (Cn n)) (ν μ : AlgSpace n) :
    ⟪lieAct B ν, μ⟫_ℂ = ⟪ν, lieAct (LinearMap.adjoint B) μ⟫_ℂ := by
  let b := stdBasis n
  rw [inner_algSpace_eq_sum_inner b, inner_algSpace_eq_sum_inner b]
  have h1 :
      ∑ i : Fin n, ∑ j : Fin n, ⟪lieAct B ν (b i) (b j), μ (b i) (b j)⟫_ℂ =
        ∑ i : Fin n, ∑ j : Fin n,
          (⟪B (ν (b i) (b j)), μ (b i) (b j)⟫_ℂ -
            ⟪ν (B (b i)) (b j), μ (b i) (b j)⟫_ℂ -
            ⟪ν (b i) (B (b j)), μ (b i) (b j)⟫_ℂ) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [lieAct_apply, inner_sub_left]
  have h2 :
      ∑ i : Fin n, ∑ j : Fin n, ⟪ν (b i) (b j), lieAct (LinearMap.adjoint B) μ (b i) (b j)⟫_ℂ =
        ∑ i : Fin n, ∑ j : Fin n,
          (⟪ν (b i) (b j), LinearMap.adjoint B (μ (b i) (b j))⟫_ℂ -
            ⟪ν (b i) (b j), μ (LinearMap.adjoint B (b i)) (b j)⟫_ℂ -
            ⟪ν (b i) (b j), μ (b i) (LinearMap.adjoint B (b j))⟫_ℂ) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [lieAct_apply, inner_sub_right]
  rw [h1, h2]
  simp only [Finset.sum_sub_distrib]
  have t1 :
      ∑ i : Fin n, ∑ j : Fin n, ⟪B (ν (b i) (b j)), μ (b i) (b j)⟫_ℂ =
        ∑ i : Fin n, ∑ j : Fin n, ⟪ν (b i) (b j), LinearMap.adjoint B (μ (b i) (b j))⟫_ℂ := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    exact (LinearMap.adjoint_inner_right B _ _).symm
  have t2 :
      ∑ i : Fin n, ∑ j : Fin n, ⟪ν (B (b i)) (b j), μ (b i) (b j)⟫_ℂ =
        ∑ i : Fin n, ∑ j : Fin n, ⟪ν (b i) (b j), μ (LinearMap.adjoint B (b i)) (b j)⟫_ℂ := by
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hB (i : Fin n) : B (b i) = ∑ m : Fin n, ⟪b m, B (b i)⟫_ℂ • b m :=
      (b.sum_repr' (B (b i))).symm
    have hBstar (m : Fin n) :
        LinearMap.adjoint B (b m) = ∑ i : Fin n, ⟪b i, LinearMap.adjoint B (b m)⟫_ℂ • b i :=
      (b.sum_repr' (LinearMap.adjoint B (b m))).symm
    calc
      ∑ i : Fin n, ⟪ν (B (b i)) (b j), μ (b i) (b j)⟫_ℂ
          = ∑ i : Fin n, ∑ m : Fin n,
              starRingEnd ℂ ⟪b m, B (b i)⟫_ℂ * ⟪ν (b m) (b j), μ (b i) (b j)⟫_ℂ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            conv_lhs => rw [hB i]
            simp only [AlgSpace.coe_apply]
            have hlin : (ν.toBilin (∑ m : Fin n, ⟪b m, B (b i)⟫_ℂ • b m)) (b j) =
                ∑ m : Fin n, ⟪b m, B (b i)⟫_ℂ • ν (b m) (b j) := by
              rw [map_sum, LinearMap.sum_apply]
              exact Finset.sum_congr rfl fun m _ ↦ by
                rw [map_smul, LinearMap.smul_apply]
            rw [hlin, sum_inner]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [inner_smul_left]
      _ = ∑ m : Fin n, ∑ i : Fin n,
              ⟪b i, LinearMap.adjoint B (b m)⟫_ℂ * ⟪ν (b m) (b j), μ (b i) (b j)⟫_ℂ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            rw [LinearMap.adjoint_inner_right, inner_conj_symm]
      _ = ∑ m : Fin n, ⟪ν (b m) (b j), μ (LinearMap.adjoint B (b m)) (b j)⟫_ℂ := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            conv_rhs => rw [hBstar m]
            simp only [AlgSpace.coe_apply]
            have hlin : (μ.toBilin (∑ i : Fin n, ⟪b i, LinearMap.adjoint B (b m)⟫_ℂ • b i)) (b j) =
                ∑ i : Fin n, ⟪b i, LinearMap.adjoint B (b m)⟫_ℂ • μ (b i) (b j) := by
              rw [map_sum, LinearMap.sum_apply]
              exact Finset.sum_congr rfl fun i _ ↦ by
                rw [map_smul, LinearMap.smul_apply]
            rw [hlin, inner_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [inner_smul_right]
  have t3 :
      ∑ i : Fin n, ∑ j : Fin n, ⟪ν (b i) (B (b j)), μ (b i) (b j)⟫_ℂ =
        ∑ i : Fin n, ∑ j : Fin n, ⟪ν (b i) (b j), μ (b i) (LinearMap.adjoint B (b j))⟫_ℂ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hB (j : Fin n) : B (b j) = ∑ m : Fin n, ⟪b m, B (b j)⟫_ℂ • b m :=
      (b.sum_repr' (B (b j))).symm
    have hBstar (m : Fin n) :
        LinearMap.adjoint B (b m) = ∑ j : Fin n, ⟪b j, LinearMap.adjoint B (b m)⟫_ℂ • b j :=
      (b.sum_repr' (LinearMap.adjoint B (b m))).symm
    calc
      ∑ j : Fin n, ⟪ν (b i) (B (b j)), μ (b i) (b j)⟫_ℂ
          = ∑ j : Fin n, ∑ m : Fin n,
              starRingEnd ℂ ⟪b m, B (b j)⟫_ℂ * ⟪ν (b i) (b m), μ (b i) (b j)⟫_ℂ := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            conv_lhs => rw [hB j]
            simp only [AlgSpace.coe_apply]
            have hlin : (ν.toBilin (b i)) (∑ m : Fin n, ⟪b m, B (b j)⟫_ℂ • b m) =
                ∑ m : Fin n, ⟪b m, B (b j)⟫_ℂ • ν (b i) (b m) := by
              rw [map_sum]
              exact Finset.sum_congr rfl fun m _ ↦ by rw [map_smul]
            rw [hlin, sum_inner]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [inner_smul_left]
      _ = ∑ m : Fin n, ∑ j : Fin n,
              ⟪b j, LinearMap.adjoint B (b m)⟫_ℂ * ⟪ν (b i) (b m), μ (b i) (b j)⟫_ℂ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [LinearMap.adjoint_inner_right, inner_conj_symm]
      _ = ∑ m : Fin n, ⟪ν (b i) (b m), μ (b i) (LinearMap.adjoint B (b m))⟫_ℂ := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            conv_rhs => rw [hBstar m]
            simp only [AlgSpace.coe_apply]
            have hlin : (μ.toBilin (b i)) (∑ j : Fin n, ⟪b j, LinearMap.adjoint B (b m)⟫_ℂ • b j) =
                ∑ j : Fin n, ⟪b j, LinearMap.adjoint B (b m)⟫_ℂ • μ (b i) (b j) := by
              rw [map_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul]
            rw [hlin, inner_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [inner_smul_right]
  rw [t1, t2, t3]

/-- The $\mathrm{Ad}(\mathrm{U}(n))$-invariant complex inner product on
$\mathfrak{gl}(n, \mathbb{C})$: $(A, B) = \mathrm{tr}(AB^*)$. -/
def endInner (A B : Module.End ℂ (Cn n)) : ℂ :=
  LinearMap.trace ℂ (Cn n) (A * LinearMap.adjoint B)

theorem endInner_def (A B : Module.End ℂ (Cn n)) :
    endInner A B = LinearMap.trace ℂ (Cn n) (A * LinearMap.adjoint B) := rfl

@[simp, grind =]
theorem endInner_zero_left (B : Module.End ℂ (Cn n)) : endInner 0 B = 0 := by
  simp [endInner]

@[simp, grind =]
theorem endInner_zero_right (A : Module.End ℂ (Cn n)) : endInner A 0 = 0 := by
  simp [endInner]

theorem endInner_add_left (A₁ A₂ B : Module.End ℂ (Cn n)) :
    endInner (A₁ + A₂) B = endInner A₁ B + endInner A₂ B := by
  simp [endInner, add_mul, map_add]

theorem endInner_add_right (A B₁ B₂ : Module.End ℂ (Cn n)) :
    endInner A (B₁ + B₂) = endInner A B₁ + endInner A B₂ := by
  simp [endInner, mul_add, map_add]

theorem endInner_smul_left (c : ℂ) (A B : Module.End ℂ (Cn n)) :
    endInner (c • A) B = c * endInner A B := by
  simp [endInner]

theorem endInner_smul_right (c : ℂ) (A B : Module.End ℂ (Cn n)) :
    endInner A (c • B) = starRingEnd ℂ c * endInner A B := by
  simp [endInner, map_smulₛₗ]

/-- Trace inner product formula $(A, B) = \sum_i \langle B e_i, A e_i \rangle$ in any orthonormal
basis $b$. -/
theorem endInner_eq_sum_orthonormalBasis (b : OrthonormalBasis (Fin n) ℂ (Cn n))
    (A B : Module.End ℂ (Cn n)) :
    endInner A B = ∑ i : Fin n, ⟪B (b i), A (b i)⟫_ℂ := by
  rw [endInner_def, LinearMap.trace_mul_comm, LinearMap.trace_eq_sum_inner _ b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Module.End.mul_eq_comp, LinearMap.comp_apply, LinearMap.adjoint_inner_right]

/-- $\mathrm{Ad}(\mathrm{U}(n))$-invariance of `endInner`:
$(k A k^{-1}, k B k^{-1}) = (A, B)$ for all $k \in \mathrm{U}(n)$. -/
theorem endInner_conj_of_mem_unitarySubgroup {k : LinearMap.GeneralLinearGroup ℂ (Cn n)}
    (hk : k ∈ UnitarySubgroup n) (A B : Module.End ℂ (Cn n)) :
    endInner (k.1 * A * (k⁻¹ : LinearMap.GeneralLinearGroup ℂ (Cn n)).1)
        (k.1 * B * (k⁻¹ : LinearMap.GeneralLinearGroup ℂ (Cn n)).1) =
      endInner A B := by
  have hk1 : LinearMap.adjoint k.1 = (k⁻¹ : LinearMap.GeneralLinearGroup ℂ (Cn n)).1 :=
    adjoint_eq_inv_of_mem_unitarySubgroup hk
  have hk2 : LinearMap.adjoint (k⁻¹ : LinearMap.GeneralLinearGroup ℂ (Cn n)).1 = k.1 := by
    rw [← hk1, LinearMap.adjoint_adjoint]
  have hinv_val : (k⁻¹ : LinearMap.GeneralLinearGroup ℂ (Cn n)).1 * k.1 = 1 := k.inv_val
  have hadjB :
      LinearMap.adjoint (k.1 * B * (k⁻¹ : LinearMap.GeneralLinearGroup ℂ (Cn n)).1) =
        k.1 * LinearMap.adjoint B * (k⁻¹ : LinearMap.GeneralLinearGroup ℂ (Cn n)).1 := by
    rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.adjoint_comp,
      LinearMap.adjoint_comp, hk2, hk1, ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp,
      mul_assoc]
  rw [endInner_def, hadjB]
  calc
    LinearMap.trace ℂ (Cn n)
        ((k.1 * A * (k⁻¹ : LinearMap.GeneralLinearGroup ℂ (Cn n)).1) *
          (k.1 * LinearMap.adjoint B * (k⁻¹ : LinearMap.GeneralLinearGroup ℂ (Cn n)).1))
        = LinearMap.trace ℂ (Cn n)
            (k.1 * (A * ((k⁻¹ : LinearMap.GeneralLinearGroup ℂ (Cn n)).1 * k.1) *
              LinearMap.adjoint B) * (k⁻¹ : LinearMap.GeneralLinearGroup ℂ (Cn n)).1) := by
          noncomm_ring
    _ = LinearMap.trace ℂ (Cn n)
          (k.1 * (A * LinearMap.adjoint B) *
            (k⁻¹ : LinearMap.GeneralLinearGroup ℂ (Cn n)).1) := by
          rw [hinv_val, mul_one]
    _ = LinearMap.trace ℂ (Cn n)
          ((k⁻¹ : LinearMap.GeneralLinearGroup ℂ (Cn n)).1 *
            (k.1 * (A * LinearMap.adjoint B))) :=
          LinearMap.trace_mul_comm (R := ℂ) (M := Cn n)
            (k.1 * (A * LinearMap.adjoint B))
            (k⁻¹ : LinearMap.GeneralLinearGroup ℂ (Cn n)).1
    _ = LinearMap.trace ℂ (Cn n)
          (((k⁻¹ : LinearMap.GeneralLinearGroup ℂ (Cn n)).1 * k.1) *
            (A * LinearMap.adjoint B)) := by
          rw [← mul_assoc]
    _ = endInner A B := by rw [hinv_val, one_mul]; rfl

/-- The real subspace $\mathrm{i}\mathfrak{u}(n) = \{ A \in \mathfrak{gl}(n, \mathbb{C}) \mid
A^* = A \}$ of Hermitian endomorphisms of $\mathbb{C}^n$. -/
@[ext]
structure HermitianEnd (n : ℕ) where
  /-- Underlying $\mathbb{C}$-linear endomorphism of $\mathbb{C}^n$. -/
  val : Module.End ℂ (Cn n)
  /-- Hermiticity condition $A^* = A$. -/
  adjoint_eq : LinearMap.adjoint val = val

/-- Zero Hermitian endomorphism. -/
instance instZeroHermitianEnd : Zero (HermitianEnd n) :=
  ⟨⟨0, map_zero LinearMap.adjoint⟩⟩

/-- Sum of Hermitian endomorphisms. -/
instance instAddHermitianEnd : Add (HermitianEnd n) :=
  ⟨fun A B ↦ ⟨A.1 + B.1, by rw [map_add, A.2, B.2]⟩⟩

/-- Negation of a Hermitian endomorphism. -/
instance instNegHermitianEnd : Neg (HermitianEnd n) :=
  ⟨fun A ↦ ⟨-A.1, by rw [map_neg, A.2]⟩⟩

/-- Difference of Hermitian endomorphisms. -/
instance instSubHermitianEnd : Sub (HermitianEnd n) :=
  ⟨fun A B ↦ ⟨A.1 - B.1, by rw [map_sub, A.2, B.2]⟩⟩

/-- Natural-number scalar multiplication on `HermitianEnd n`. -/
instance instNSMulHermitianEnd : SMul ℕ (HermitianEnd n) :=
  ⟨fun k A ↦ ⟨k • A.1, by
    rw [← Nat.cast_smul_eq_nsmul ℂ k A.1, map_smulₛₗ, starRingEnd_apply, star_natCast, A.2]⟩⟩

/-- Integer scalar multiplication on `HermitianEnd n`. -/
instance instZSMulHermitianEnd : SMul ℤ (HermitianEnd n) :=
  ⟨fun k A ↦ ⟨k • A.1, by
    rw [← Int.cast_smul_eq_zsmul ℂ k A.1, map_smulₛₗ, starRingEnd_apply, star_intCast, A.2]⟩⟩

/-- Real scalar multiplication on `HermitianEnd n`. -/
instance instSMulRealHermitianEnd : SMul ℝ (HermitianEnd n) :=
  ⟨fun r A ↦ ⟨(r : ℂ) • A.1, by
    rw [map_smulₛₗ, starRingEnd_apply, Complex.star_def, Complex.conj_ofReal, A.2]⟩⟩

@[simp, grind =]
theorem HermitianEnd.zero_val : (0 : HermitianEnd n).1 = 0 := rfl

@[simp, grind =]
theorem HermitianEnd.add_val (A B : HermitianEnd n) : (A + B).1 = A.1 + B.1 := rfl

@[simp, grind =]
theorem HermitianEnd.neg_val (A : HermitianEnd n) : (-A).1 = -A.1 := rfl

@[simp, grind =]
theorem HermitianEnd.sub_val (A B : HermitianEnd n) : (A - B).1 = A.1 - B.1 := rfl

@[simp, grind =]
theorem HermitianEnd.smul_val (r : ℝ) (A : HermitianEnd n) :
    (r • A).1 = (r : ℂ) • A.1 := rfl

/-- Additive commutative group structure on $\mathrm{i}\mathfrak{u}(n)$. -/
instance instAddCommGroupHermitianEnd : AddCommGroup (HermitianEnd n) :=
  Function.Injective.addCommGroup HermitianEnd.val
    (fun A B h ↦ by cases A; cases B; cases h; rfl)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real vector space structure on $\mathrm{i}\mathfrak{u}(n)$. -/
instance instModuleRealHermitianEnd : Module ℝ (HermitianEnd n) :=
  Function.Injective.module ℝ
    { toFun := HermitianEnd.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun A B h ↦ by cases A; cases B; cases h; rfl) (fun r A ↦ by
      ext x; rfl)

private def hermitianEndToLinearMap : HermitianEnd n →ₗ[ℝ] Module.End ℂ (Cn n) where
  toFun := HermitianEnd.val
  map_add' _ _ := rfl
  map_smul' r A := by ext x; rfl

/-- $\mathrm{i}\mathfrak{u}(n)$ is finite-dimensional over $\mathbb{R}$. -/
instance instFiniteDimensionalRealHermitianEnd : FiniteDimensional ℝ (HermitianEnd n) :=
  Module.Finite.of_injective hermitianEndToLinearMap
    (fun A B h ↦ by cases A; cases B; cases h; rfl)

/-- Core real inner product data on `HermitianEnd n`. -/
@[instance_reducible]
def hermitianEndInnerCore (n : ℕ) : InnerProductSpace.Core ℝ (HermitianEnd n) where
  inner A B := (LinearMap.trace ℂ (Cn n) (A.1 * B.1)).re
  conj_inner_symm A B := by
    simp only [starRingEnd_apply, star_trivial, LinearMap.trace_mul_comm]
  re_inner_nonneg A := by
    have htr : LinearMap.trace ℂ (Cn n) (A.1 * A.1) =
        ∑ i : Fin n, ⟪A.1 (stdBasis n i), A.1 (stdBasis n i)⟫_ℂ := by
      calc
        LinearMap.trace ℂ (Cn n) (A.1 * A.1)
            = endInner A.1 A.1 := by rw [endInner_def, A.2]
        _ = ∑ i : Fin n, ⟪A.1 (stdBasis n i), A.1 (stdBasis n i)⟫_ℂ :=
              endInner_eq_sum_orthonormalBasis (stdBasis n) A.1 A.1
    have hinner (z : Cn n) : (⟪z, z⟫_ℂ).re = ‖z‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) z
    change 0 ≤ (LinearMap.trace ℂ (Cn n) (A.1 * A.1)).re
    rw [htr, Complex.re_sum]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [hinner]
    positivity
  definite A hA := by
    have htr : LinearMap.trace ℂ (Cn n) (A.1 * A.1) =
        ∑ i : Fin n, ⟪A.1 (stdBasis n i), A.1 (stdBasis n i)⟫_ℂ := by
      calc
        LinearMap.trace ℂ (Cn n) (A.1 * A.1)
            = endInner A.1 A.1 := by rw [endInner_def, A.2]
        _ = ∑ i : Fin n, ⟪A.1 (stdBasis n i), A.1 (stdBasis n i)⟫_ℂ :=
              endInner_eq_sum_orthonormalBasis (stdBasis n) A.1 A.1
    have hinner (z : Cn n) : (⟪z, z⟫_ℂ).re = ‖z‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) z
    have hsum : ∑ i : Fin n, ‖A.1 (stdBasis n i)‖ ^ 2 = 0 := by
      have h0 : (LinearMap.trace ℂ (Cn n) (A.1 * A.1)).re = 0 := hA
      rw [htr, Complex.re_sum] at h0
      simp only [hinner] at h0
      exact h0
    have hi (i : Fin n) : A.1 (stdBasis n i) = 0 := by
      have hsq : ‖A.1 (stdBasis n i)‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hsum i (Finset.mem_univ i)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    ext x
    have hx : x = ∑ i : Fin n, ⟪stdBasis n i, x⟫_ℂ • stdBasis n i :=
      ((stdBasis n).sum_repr' x).symm
    rw [hx, map_sum]
    simp [hi]
  add_left A₁ A₂ B := by
    simp [add_mul, map_add]
  smul_left A B r := by
    have h1 : (r • A).1 * B.1 = (r : ℂ) • (A.1 * B.1) := by
      ext x; simp [HermitianEnd.smul_val]
    rw [h1, map_smul, smul_eq_mul, Complex.re_ofReal_mul]
    rfl

/-- Normed additive commutative group structure on $\mathrm{i}\mathfrak{u}(n)$. -/
instance instNormedAddCommGroupHermitianEnd : NormedAddCommGroup (HermitianEnd n) :=
  (hermitianEndInnerCore n).toNormedAddCommGroup

/-- Real inner product space structure on $\mathrm{i}\mathfrak{u}(n)$ given by
$(A, B) = \mathrm{Re}\,\mathrm{tr}(AB)$. -/
instance instInnerProductSpaceRealHermitianEnd : InnerProductSpace ℝ (HermitianEnd n) :=
  InnerProductSpace.ofCore (hermitianEndInnerCore n).toCore

/-- Completeness of the finite-dimensional real inner product space $\mathrm{i}\mathfrak{u}(n)$.
-/
instance instCompleteSpaceHermitianEnd : CompleteSpace (HermitianEnd n) :=
  FiniteDimensional.completeSpace ℝ (HermitianEnd n)

/-- Real inner product formula on $\mathrm{i}\mathfrak{u}(n)$:
$\langle A, B \rangle_{\mathbb{R}} = \mathrm{Re}\,\mathrm{tr}(AB)$. -/
theorem hermitianEnd_inner_def (A B : HermitianEnd n) :
    ⟪A, B⟫_ℝ = (LinearMap.trace ℂ (Cn n) (A.1 * B.1)).re := rfl

theorem hermitianEnd_inner_eq_endInner_re (A B : HermitianEnd n) :
    ⟪A, B⟫_ℝ = (endInner A.1 B.1).re := by
  rw [hermitianEnd_inner_def, endInner_def, B.2]

theorem trace_hermitianEnd_mul_im (A B : HermitianEnd n) :
    (LinearMap.trace ℂ (Cn n) (A.1 * B.1)).im = 0 := by
  have htr : LinearMap.trace ℂ (Cn n) (A.1 * B.1) =
      ∑ i : Fin n, ⟪B.1 (stdBasis n i), A.1 (stdBasis n i)⟫_ℂ := by
    calc
      LinearMap.trace ℂ (Cn n) (A.1 * B.1) = endInner A.1 B.1 := by rw [endInner_def, B.2]
      _ = ∑ i : Fin n, ⟪B.1 (stdBasis n i), A.1 (stdBasis n i)⟫_ℂ :=
            endInner_eq_sum_orthonormalBasis (stdBasis n) A.1 B.1
  have hconj : starRingEnd ℂ (LinearMap.trace ℂ (Cn n) (A.1 * B.1)) =
      LinearMap.trace ℂ (Cn n) (A.1 * B.1) := by
    calc
      starRingEnd ℂ (LinearMap.trace ℂ (Cn n) (A.1 * B.1))
          = ∑ i : Fin n, starRingEnd ℂ ⟪B.1 (stdBasis n i), A.1 (stdBasis n i)⟫_ℂ := by
            rw [htr, map_sum]
      _ = ∑ i : Fin n, ⟪A.1 (stdBasis n i), B.1 (stdBasis n i)⟫_ℂ := by
            refine Finset.sum_congr rfl fun i _ ↦ inner_conj_symm _ _
      _ = endInner B.1 A.1 := (endInner_eq_sum_orthonormalBasis (stdBasis n) B.1 A.1).symm
      _ = LinearMap.trace ℂ (Cn n) (B.1 * A.1) := by rw [endInner_def, A.2]
      _ = LinearMap.trace ℂ (Cn n) (A.1 * B.1) := LinearMap.trace_mul_comm (R := ℂ) B.1 A.1
  exact Complex.conj_eq_iff_im.mp hconj

theorem trace_hermitianEnd_mul_eq_inner (A B : HermitianEnd n) :
    LinearMap.trace ℂ (Cn n) (A.1 * B.1) = (⟪A, B⟫_ℝ : ℂ) := by
  apply Complex.ext
  · simp [hermitianEnd_inner_def]
  · simp [trace_hermitianEnd_mul_im A B]

/-- $\mathrm{Ad}(\mathrm{U}(n))$-conjugation action on $\mathrm{i}\mathfrak{u}(n)$:
$k \cdot A = k A k^{-1}$. -/
def adUnitaryHerm (k : UnitarySubgroup n) (A : HermitianEnd n) : HermitianEnd n where
  val := k.1.1 * A.1 * (k.1⁻¹ : LinearMap.GeneralLinearGroup ℂ (Cn n)).1
  adjoint_eq := by
    have hk1 : LinearMap.adjoint k.1.1 =
        (k.1⁻¹ : LinearMap.GeneralLinearGroup ℂ (Cn n)).1 :=
      adjoint_eq_inv_of_mem_unitarySubgroup k.2
    have hk2 : LinearMap.adjoint (k.1⁻¹ : LinearMap.GeneralLinearGroup ℂ (Cn n)).1 = k.1.1 := by
      rw [← hk1, LinearMap.adjoint_adjoint]
    conv_lhs =>
      rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.adjoint_comp,
        LinearMap.adjoint_comp, hk2, A.2, hk1, ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp,
        ← mul_assoc]

@[simp, grind =]
theorem adUnitaryHerm_val (k : UnitarySubgroup n) (A : HermitianEnd n) :
    (adUnitaryHerm k A).1 =
      k.1.1 * A.1 * (k.1⁻¹ : LinearMap.GeneralLinearGroup ℂ (Cn n)).1 := rfl

theorem inner_adUnitaryHerm (k : UnitarySubgroup n) (A B : HermitianEnd n) :
    ⟪adUnitaryHerm k A, adUnitaryHerm k B⟫_ℝ = ⟪A, B⟫_ℝ := by
  rw [hermitianEnd_inner_eq_endInner_re, hermitianEnd_inner_eq_endInner_re,
    adUnitaryHerm_val, adUnitaryHerm_val, endInner_conj_of_mem_unitarySubgroup k.2]

end InnerProducts

end

end Papers.arxiv_2301_13203
