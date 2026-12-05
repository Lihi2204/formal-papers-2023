module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih-Yu Chang, "Algebraic Connectivity
   Characterization of Ensemble Random Hypergraphs", arXiv:2310.08700,
   https://arxiv.org/abs/2310.08700. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Interlacing
public import Papers.arxiv_2310_08700.TensorOps

import Mathlib.Data.Fintype.CardEmbedding
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Tensor Moments, Uniform Hypergraph Laplacians, and Algebraic Connectivity

This module formalizes Section 2.2 (`\label{subsec: Tensor Moments and Cumulants}`) and Section 3
(`\label{sec: Algebraic Connectivity of A Hypergraph}`) of Shih-Yu Chang,
*Algebraic Connectivity Characterization of Ensemble Random Hypergraphs*
(`TenConHypergraph_v2.tex`, `arXiv:2310.08700`).

## Main declarations

- **Tensor moments and cumulants (`\label{subsec: Tensor Moments and Cumulants}`)**:
  `tensorExpVal`, `tensorExpVal_def`, `loewner_mono_tensorExpVal`, `operator_jensen_sq`,
  `tensorMGF`, `tensorMGF_def`, `tensorCGF`, `tensorCGF_def`, `tensorCumulant1`,
  `tensorCumulant2`.
- **Weighted symmetric `2M`-uniform hypergraphs (`\label{subsec: Random Hypergraph}`)**:
  `WeightedUniformHypergraph`, `adjacencyTensor`, `degreeTensor`, `laplacianTensor`,
  `isSymm_adjacencyTensor`, `isSymm_degreeTensor`, `isSymm_laplacianTensor`,
  `posSemidef_laplacianTensor`, `laplacianTensor_mulVec_ones`,
  `laplacianTensor_mulVec_single_of_not_injective`, `ensembleLaplacian`.
- **`M`-connectivity and algebraic connectivity (`\label{subsec: Algebraic Connectivity}`)**:
  `IsMPath`, `IsMConnected`, `zeroEigenSubspace`, `card_injective_uniformIndex`,
  `finrank_zeroEigenSubspace`, `finrank_zeroEigenSubspace_orthogonal`,
  `algebraicConnectivity`, `algebraicConnectivity_nonneg`,
  `algebraicConnectivity_le_kthEigenvalue`, `algebraicConnectivity_eq_kthEigenvalue`.

## Source correspondence

All references are to `TenConHypergraph_v2.tex`:
- Section 2.2 (`\label{subsec: Tensor Moments and Cumulants}`, Equations (19)–(23)):
  `tensorExpVal`, `loewner_mono_tensorExpVal`, `operator_jensen_sq`, `tensorMGF`, `tensorCGF`,
  `tensorCumulant1`, `tensorCumulant2`.
- Section 3.1 (`\label{subsec: Random Hypergraph}`, Definitions `\label{def:Adj tensor}`,
  `\label{def:Deg tensor}`, `\label{def:Lap tensor}`, Equations (24)–(26)) and Equation (2)
  (`\label{eq:def:ensemble Laplacian}`): `WeightedUniformHypergraph`, `adjacencyTensor`,
  `degreeTensor`, `laplacianTensor`, `posSemidef_laplacianTensor`, `ensembleLaplacian`.
- Section 3.2 (`\label{subsec: Algebraic Connectivity}`, Equations (27)–(30)):
  `IsMPath`, `IsMConnected`, `zeroEigenSubspace`, `algebraicConnectivity`,
  `algebraicConnectivity_nonneg`, `algebraicConnectivity_eq_kthEigenvalue`.

See `README.md#formalization-notes` for formalization notes on Equation (25).
-/

public section

noncomputable section

open Finset MeasureTheory Module NormedSpace
open scoped InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2310_08700

/-! ### 1. Tensor Moments, Operator Jensen, and Cumulant-Generating Functions -/

section Moments

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]

/-- Expectation `𝔼(𝒳) = ∫ ω, X ω ∂μ` of a random square tensor. -/
def tensorExpVal (μ : Measure Ω) (X : Ω → Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  ∫ ω, X ω ∂μ

/-- Definitional unfolding of `tensorExpVal`. -/
lemma tensorExpVal_def (μ : Measure Ω) (X : Ω → Matrix ι ι ℝ) :
    tensorExpVal μ X = ∫ ω, X ω ∂μ := by rfl

/-- Expectation preserves the Loewner positive-semidefinite order on integrable random symmetric
tensors (`\label{subsec: Tensor Moments and Cumulants}`). -/
theorem loewner_mono_tensorExpVal {μ : Measure Ω} {X Y : Ω → Matrix ι ι ℝ}
    (hX : Integrable X μ) (hY : Integrable Y μ)
    (hYs : ∀ᵐ ω ∂μ, (Y ω - X ω).IsSymm) (hXY : ∀ᵐ ω ∂μ, X ω ≤ Y ω) :
    tensorExpVal μ X ≤ tensorExpVal μ Y := by
  rw [tensorExpVal_def, tensorExpVal_def, Matrix.le_iff, ← integral_sub hY hX]
  have hpsd : ∀ᵐ ω ∂μ, (Y ω - X ω).PosSemidef := by
    filter_upwards [hXY] with ω hω; exact Matrix.le_iff.mp hω
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (by
      let T : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ := LinearMap.toContinuousLinearMap
        { toFun := Matrix.transpose, map_add' := Matrix.transpose_add,
          map_smul' := Matrix.transpose_smul }
      have hT : Matrix.transpose (∫ ω, (Y ω - X ω) ∂μ) =
          ∫ ω, Matrix.transpose (Y ω - X ω) ∂μ :=
        (T.integral_comp_comm (hY.sub hX)).symm
      change Matrix.transpose (∫ ω, (Y ω - X ω) ∂μ) = ∫ ω, (Y ω - X ω) ∂μ
      rw [hT]; exact integral_congr_ae hYs)) fun v ↦ ?_
  let L : Matrix ι ι ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ star v ⬝ᵥ M *ᵥ v
      map_add' := fun M N ↦ by simp [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun c M ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] }
  have hL : star v ⬝ᵥ (∫ ω, (Y ω - X ω) ∂μ) *ᵥ v = ∫ ω, (star v ⬝ᵥ (Y ω - X ω) *ᵥ v) ∂μ :=
    (L.integral_comp_comm (hY.sub hX)).symm
  rw [hL]
  exact integral_nonneg_of_ae (by filter_upwards [hpsd] with ω hω; exact hω.re_dotProduct_nonneg v)

/-- Operator Jensen inequality for squares (`\label{subsec: Tensor Moments and Cumulants}`):
`(𝔼 𝒳)² ⪯ 𝔼(𝒳²)` for a bounded symmetric random tensor `𝒳` over a probability space. -/
theorem operator_jensen_sq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → Matrix ι ι ℝ} (hXm : AEMeasurable X μ)
    (hXs : ∀ᵐ ω ∂μ, (X ω).IsSymm) {b : ℝ} (hXb : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ b) :
    (tensorExpVal μ X) ^ 2 ≤ tensorExpVal μ (fun ω ↦ X ω ^ 2) := by
  set E : Matrix ι ι ℝ := tensorExpVal μ X
  have hXint : Integrable X μ := Integrable.of_bound hXm.aestronglyMeasurable b hXb
  have hX2int : Integrable (fun ω ↦ X ω ^ 2) μ := Integrable.of_bound
    ((hXm.pow_const 2).aestronglyMeasurable) (b ^ 2) (by
      filter_upwards [hXb] with ω hω
      exact (norm_pow_le' _ (by omega)).trans (pow_le_pow_left₀ (norm_nonneg _) hω 2))
  have hEs : E.IsSymm := by
    let T : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ := LinearMap.toContinuousLinearMap
      { toFun := Matrix.transpose, map_add' := Matrix.transpose_add,
        map_smul' := Matrix.transpose_smul }
    have hT : Matrix.transpose (∫ ω, X ω ∂μ) = ∫ ω, Matrix.transpose (X ω) ∂μ :=
      (T.integral_comp_comm hXint).symm
    change Matrix.transpose (∫ ω, X ω ∂μ) = ∫ ω, X ω ∂μ; rw [hT]; exact integral_congr_ae hXs
  have hsq_eq : (fun ω ↦ (X ω - E) ^ 2) =
      fun ω ↦ X ω ^ 2 - X ω * E - E * X ω + E ^ 2 := by
    ext ω i j
    simp only [sq, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply,
      Finset.sum_sub_distrib, sub_mul, mul_sub]
    ring
  have hsq_int : Integrable (fun ω ↦ (X ω - E) ^ 2) μ := by
    rw [hsq_eq]
    exact ((hX2int.sub (hXint.mul_const E)).sub (hXint.const_mul E)).add (integrable_const _)
  have hdiff_nonneg : 0 ≤ tensorExpVal μ (fun ω ↦ (X ω - E) ^ 2) := by
    rw [← integral_zero Ω (Matrix ι ι ℝ) (μ := μ)]
    refine loewner_mono_tensorExpVal (integrable_zero _ _ _) hsq_int ?_ ?_
    · filter_upwards [hXs] with ω hω
      rw [sub_zero, sq, Matrix.IsSymm, Matrix.transpose_mul, hω.sub hEs]
    · filter_upwards [hXs] with ω hω
      rw [Matrix.le_iff, sub_zero, sq]
      have hsym : (X ω - E).IsSymm := hω.sub hEs
      have hsq : (X ω - E) * (X ω - E) = (X ω - E)ᴴ * (X ω - E) := by
        rw [Matrix.conjTranspose_eq_transpose_of_trivial, hsym.eq]
      rw [hsq]
      exact Matrix.posSemidef_conjTranspose_mul_self (X ω - E)
  have hint_id : tensorExpVal μ (fun ω ↦ (X ω - E) ^ 2) =
      tensorExpVal μ (fun ω ↦ X ω ^ 2) - E ^ 2 := by
    rw [tensorExpVal_def, hsq_eq]
    have h1 : Integrable (fun ω ↦ X ω ^ 2 - X ω * E) μ := hX2int.sub (hXint.mul_const E)
    have h2 : Integrable (fun ω ↦ X ω ^ 2 - X ω * E - E * X ω) μ := h1.sub (hXint.const_mul E)
    have hmulR : ∫ ω, X ω * E ∂μ = (∫ ω, X ω ∂μ) * E := by
      simpa using (LinearMap.mulRight ℝ E).toContinuousLinearMap.integral_comp_comm hXint
    have hmulL : ∫ ω, E * X ω ∂μ = E * (∫ ω, X ω ∂μ) := by
      simpa using (LinearMap.mulLeft ℝ E).toContinuousLinearMap.integral_comp_comm hXint
    rw [integral_add h2 (integrable_const _), integral_sub h1 (hXint.const_mul E),
      integral_sub hX2int (hXint.mul_const E),
      hmulR, hmulL, integral_const, probReal_univ, one_smul]
    change (∫ ω, X ω ^ 2 ∂μ) - E * E - E * E + E ^ 2 = tensorExpVal μ (fun ω ↦ X ω ^ 2) - E ^ 2
    rw [← sq, tensorExpVal_def]; abel
  rw [hint_id, Matrix.le_iff, sub_zero] at hdiff_nonneg
  exact Matrix.le_iff.mpr hdiff_nonneg

/-- Tensor moment-generating function `𝕄_𝒳(t) = 𝔼 e^{t𝒳}` (`\label{eq:def mgf and cgf}`). -/
def tensorMGF (μ : Measure Ω) (X : Ω → Matrix ι ι ℝ) (t : ℝ) : Matrix ι ι ℝ :=
  tensorExpVal μ (fun ω ↦ tensorExp (t • X ω))

/-- Definitional unfolding of `tensorMGF`. -/
lemma tensorMGF_def (μ : Measure Ω) (X : Ω → Matrix ι ι ℝ) (t : ℝ) :
    tensorMGF μ X t = tensorExpVal μ (fun ω ↦ tensorExp (t • X ω)) := by rfl

/-- Tensor cumulant-generating function `𝕂_𝒳(t) = log 𝔼 e^{t𝒳}` (`\label{eq:def mgf and cgf}`). -/
def tensorCGF (μ : Measure Ω) (X : Ω → Matrix ι ι ℝ) (t : ℝ) : Matrix ι ι ℝ :=
  tensorLog (tensorMGF μ X t)

/-- Definitional unfolding of `tensorCGF`. -/
lemma tensorCGF_def (μ : Measure Ω) (X : Ω → Matrix ι ι ℝ) (t : ℝ) :
    tensorCGF μ X t = tensorLog (tensorMGF μ X t) := by rfl

/-- First tensor cumulant `ψ₁ = 𝔼(𝒳)` (`\label{eq:cumulant mean and var}`). -/
def tensorCumulant1 (μ : Measure Ω) (X : Ω → Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  tensorExpVal μ X

/-- Second tensor cumulant `ψ₂ = 𝔼(𝒳²) - (𝔼(𝒳))²` (`\label{eq:cumulant mean and var}`). -/
def tensorCumulant2 (μ : Measure Ω) (X : Ω → Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  tensorExpVal μ (fun ω ↦ X ω ^ 2) - (tensorExpVal μ X) ^ 2

end Moments

/-! ### 2. Weighted Symmetric `2M`-Uniform Hypergraphs and Laplacian Tensors -/

section Hypergraph

/-- Weighted symmetric `2M`-uniform hypergraph on `m` vertices
(`\label{subsec: Random Hypergraph}`). Each hyperedge partitions `2M` distinct vertices into a
source `M`-tuple `i` and a disjoint destination `M`-tuple `j`, carrying symmetric real weight
`weight i j = weight j i` invariant under within-part vertex permutations and vanishing on
duplicate or overlapping tuples. -/
@[ext]
structure WeightedUniformHypergraph (M m : ℕ) where
  /-- Edge weight between ordered source tuple `i` and destination tuple `j`. -/
  weight : (Fin M → Fin m) → (Fin M → Fin m) → ℝ
  /-- Symmetry under swapping source and destination vertex tuples. -/
  weight_symm : ∀ i j, weight i j = weight j i
  /-- Zero weight when source tuple has duplicate vertices. -/
  weight_eq_zero_of_not_injective_left : ∀ i j, ¬ Function.Injective i → weight i j = 0
  /-- Zero weight when destination tuple has duplicate vertices. -/
  weight_eq_zero_of_not_injective_right : ∀ i j, ¬ Function.Injective j → weight i j = 0
  /-- Zero weight when source and destination vertex sets overlap (`Sᵢ ∩ Dᵢ = ∅`). -/
  weight_eq_zero_of_overlap : ∀ i j, (∃ r s, i r = j s) → weight i j = 0
  /-- Invariance under permutations within source and destination vertex sets. -/
  weight_perm : ∀ (i j : Fin M → Fin m) (σ τ : Equiv.Perm (Fin M)),
    weight (i ∘ σ) (j ∘ τ) = weight i j

/-- Adjacency tensor `𝒜_𝒢 ∈ ℝ^{m^{2M}}` (`\label{def:Adj tensor}`, Equation (24)). -/
def adjacencyTensor {M m : ℕ} (G : WeightedUniformHypergraph M m) : UniformTensor M m ℝ :=
  Matrix.of G.weight

/-- Entrywise evaluation of `adjacencyTensor`. -/
@[simp]
lemma adjacencyTensor_apply {M m : ℕ} (G : WeightedUniformHypergraph M m)
    (i j : Fin M → Fin m) :
    adjacencyTensor G i j = G.weight i j := by rfl

/-- Diagonal degree tensor `𝒟_𝒢 ∈ ℝ^{m^{2M}}` (`\label{def:Deg tensor}`, Equation (25) with
canonical diagonal Kronecker delta). -/
def degreeTensor {M m : ℕ} (G : WeightedUniformHypergraph M m) : UniformTensor M m ℝ :=
  Matrix.diagonal fun i ↦ ∑ j : Fin M → Fin m, G.weight i j

/-- Diagonal entry of `degreeTensor`. -/
@[simp]
lemma degreeTensor_apply_eq {M m : ℕ} (G : WeightedUniformHypergraph M m)
    (i : Fin M → Fin m) :
    degreeTensor G i i = ∑ j : Fin M → Fin m, G.weight i j :=
  Matrix.diagonal_apply_eq _ i

/-- Off-diagonal entry of `degreeTensor`. -/
@[simp]
lemma degreeTensor_apply_ne {M m : ℕ} (G : WeightedUniformHypergraph M m)
    {i j : Fin M → Fin m} (hij : i ≠ j) :
    degreeTensor G i j = 0 :=
  Matrix.diagonal_apply_ne _ hij

/-- Laplacian tensor `ℒ_𝒢 = 𝒟_𝒢 - 𝒜_𝒢 ∈ ℝ^{m^{2M}}` (`\label{def:Lap tensor}`, Equation (26)). -/
def laplacianTensor {M m : ℕ} (G : WeightedUniformHypergraph M m) : UniformTensor M m ℝ :=
  degreeTensor G - adjacencyTensor G

/-- Definitional unfolding of `laplacianTensor`. -/
lemma laplacianTensor_def {M m : ℕ} (G : WeightedUniformHypergraph M m) :
    laplacianTensor G = degreeTensor G - adjacencyTensor G := by rfl

/-- The adjacency tensor of a weighted symmetric `2M`-uniform hypergraph is symmetric. -/
lemma isSymm_adjacencyTensor {M m : ℕ} (G : WeightedUniformHypergraph M m) :
    (adjacencyTensor G).IsSymm := by
  ext i j; simp [G.weight_symm]

/-- The degree tensor of a weighted symmetric `2M`-uniform hypergraph is symmetric. -/
lemma isSymm_degreeTensor {M m : ℕ} (G : WeightedUniformHypergraph M m) :
    (degreeTensor G).IsSymm :=
  Matrix.isSymm_diagonal _

/-- The Laplacian tensor of a weighted symmetric `2M`-uniform hypergraph is symmetric. -/
lemma isSymm_laplacianTensor {M m : ℕ} (G : WeightedUniformHypergraph M m) :
    (laplacianTensor G).IsSymm :=
  (isSymm_degreeTensor G).sub (isSymm_adjacencyTensor G)

/-- Quadratic form expansion `xᵀ ℒ_𝒢 x = (1 / 2) ∑_{i, j} w_{i, j} (x_i - x_j)²`. -/
lemma dotProduct_mulVec_laplacianTensor {M m : ℕ} (G : WeightedUniformHypergraph M m)
    (x : (Fin M → Fin m) → ℝ) :
    x ⬝ᵥ laplacianTensor G *ᵥ x =
      (1 / 2 : ℝ) * ∑ i : Fin M → Fin m, ∑ j : Fin M → Fin m,
        G.weight i j * (x i - x j) ^ 2 := by
  have hquad : x ⬝ᵥ laplacianTensor G *ᵥ x =
      ∑ i : Fin M → Fin m, ∑ j : Fin M → Fin m, G.weight i j * (x i ^ 2 - x i * x j) := by
    calc x ⬝ᵥ laplacianTensor G *ᵥ x
        = ∑ i : Fin M → Fin m, x i *
            ((∑ j : Fin M → Fin m, G.weight i j) * x i -
              ∑ j : Fin M → Fin m, G.weight i j * x j) := by
          simp only [laplacianTensor_def, dotProduct, Matrix.mulVec, Matrix.sub_apply,
            degreeTensor, Matrix.diagonal_apply, adjacencyTensor_apply, sub_mul,
            Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
            Finset.mem_univ, ↓reduceIte]
      _ = ∑ i : Fin M → Fin m, ∑ j : Fin M → Fin m, G.weight i j * (x i ^ 2 - x i * x j) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul, mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
  have hswap : ∑ i : Fin M → Fin m, ∑ j : Fin M → Fin m, G.weight i j * x i ^ 2 =
      ∑ i : Fin M → Fin m, ∑ j : Fin M → Fin m, G.weight i j * x j ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [G.weight_symm]
  have htwice : 2 * (x ⬝ᵥ laplacianTensor G *ᵥ x) =
      ∑ i : Fin M → Fin m, ∑ j : Fin M → Fin m, G.weight i j * (x i - x j) ^ 2 := by
    rw [hquad, two_mul]
    have hsplit : (∑ i : Fin M → Fin m, ∑ j : Fin M → Fin m, G.weight i j * (x i ^ 2 - x i * x j)) =
        (∑ i : Fin M → Fin m, ∑ j : Fin M → Fin m, G.weight i j * x i ^ 2) -
          ∑ i : Fin M → Fin m, ∑ j : Fin M → Fin m, G.weight i j * (x i * x j) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
    rw [hsplit]
    conv_lhs => lhs; lhs; rw [hswap]
    rw [sub_add_sub_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  linarith

/-- The Laplacian tensor of a nonnegative-weight symmetric `2M`-uniform hypergraph is positive
semidefinite. -/
theorem posSemidef_laplacianTensor {M m : ℕ} (G : WeightedUniformHypergraph M m)
    (hw : ∀ i j, 0 ≤ G.weight i j) :
    (laplacianTensor G).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_laplacianTensor G)) fun x ↦ ?_
  rw [star_trivial, dotProduct_mulVec_laplacianTensor]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
  exact mul_nonneg (hw i j) (sq_nonneg _)

/-- The all-ones tensor lies in the kernel of `laplacianTensor G`
(`\label{subsec: Algebraic Connectivity}`). -/
lemma laplacianTensor_mulVec_ones {M m : ℕ} (G : WeightedUniformHypergraph M m) :
    laplacianTensor G *ᵥ (fun _ : Fin M → Fin m ↦ (1 : ℝ)) = 0 := by
  ext i
  simp [laplacianTensor_def, Matrix.mulVec, dotProduct, degreeTensor, Matrix.diagonal_apply]

/-- Standard basis vectors indexed by tuples with duplicate vertices lie in the kernel of
`laplacianTensor G` (`\label{subsec: Algebraic Connectivity}`). -/
lemma laplacianTensor_mulVec_single_of_not_injective {M m : ℕ} (G : WeightedUniformHypergraph M m)
    {i : Fin M → Fin m} (hi : ¬ Function.Injective i) :
    laplacianTensor G *ᵥ Pi.single i (1 : ℝ) = 0 := by
  ext j
  simp only [Pi.zero_apply, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single i]
  · simp only [Pi.single_eq_same, mul_one, laplacianTensor_def, Matrix.sub_apply,
      degreeTensor, Matrix.diagonal_apply, adjacencyTensor_apply]
    by_cases hji : j = i
    · subst hji; simp [G.weight_eq_zero_of_not_injective_left _ _ hi]
    · simp [hji, G.weight_eq_zero_of_not_injective_right _ _ hi]
  · intro x _ hxi
    simp [Pi.single_eq_of_ne hxi]
  · intro hi_mem; exact False.elim (hi_mem (Finset.mem_univ i))

/-- Ensemble Laplacian tensor `ℒ_{\overline{𝒢}} = ∑_{i=1}^N ℒ_{𝒢_i}`
(`\label{eq:def:ensemble Laplacian}`, Equation (2)). -/
def ensembleLaplacian {N M m : ℕ} (L : Fin N → UniformTensor M m ℝ) : UniformTensor M m ℝ :=
  ∑ i : Fin N, L i

/-- Definitional unfolding of `ensembleLaplacian`. -/
lemma ensembleLaplacian_def {N M m : ℕ} (L : Fin N → UniformTensor M m ℝ) :
    ensembleLaplacian L = ∑ i : Fin N, L i := by rfl

/-! ### 3. `M`-Connectivity, Zero-Eigenvalue Subspace, and Algebraic Connectivity -/

/-- Support hyperedge predicate: `E` is a `2M`-subset of vertices formed by disjoint source and
destination `M`-tuples with nonzero weight in `G`. -/
def IsHyperedge {M m : ℕ} (G : WeightedUniformHypergraph M m) (E : Finset (Fin m)) : Prop :=
  E.card = 2 * M ∧ ∃ i j : Fin M → Fin m, G.weight i j ≠ 0 ∧
    E = Finset.univ.image i ∪ Finset.univ.image j

/-- An `M`-path `(E₁, …, E_n)` in `G` (`\label{subsec: Algebraic Connectivity}`,
Equations (27)–(28)): adjacent edges overlap in `M` vertices and consecutive triples have empty
triple intersection. -/
def IsMPath {M m : ℕ} (G : WeightedUniformHypergraph M m) (edges : List (Finset (Fin m))) : Prop :=
  (∀ E ∈ edges, IsHyperedge G E) ∧
  (∀ (r : ℕ) (hr : r + 1 < edges.length),
    (edges[r] ∩ edges[r + 1]).card = M) ∧
  (∀ (r : ℕ) (hr : r + 2 < edges.length),
    edges[r] ∩ edges[r + 1] ∩ edges[r + 2] = ∅)

/-- `G` is `M`-connected (`\label{subsec: Algebraic Connectivity}`) if every two `M`-subsets of
vertices are joined by a nonempty `M`-path. -/
def IsMConnected {M m : ℕ} (G : WeightedUniformHypergraph M m) : Prop :=
  ∀ S T : Finset (Fin m), S.card = M → T.card = M →
    ∃ edges : List (Finset (Fin m)), edges ≠ [] ∧ IsMPath G edges ∧
      ∀ E₀ ∈ edges.head?, ∀ E₁ ∈ edges.getLast?, S ⊆ E₀ ∧ T ⊆ E₁

/-- Subspace `ℰ ⊆ ℝ^{m^M}` spanned by the all-ones tensor and standard basis vectors indexed by
tuples with duplicate entries (`\label{eq:alg def}`). -/
def zeroEigenSubspace (M m : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin M → Fin m)) :=
  Submodule.span ℝ {WithLp.toLp 2 (fun _ : Fin M → Fin m ↦ (1 : ℝ))} ⊔
    Submodule.span ℝ (Set.range fun i : {i : Fin M → Fin m // ¬ Function.Injective i} ↦
      WithLp.toLp 2 (Pi.single i.1 (1 : ℝ)))

/-- The all-ones vector belongs to `zeroEigenSubspace M m`. -/
lemma mem_zeroEigenSubspace_ones (M m : ℕ) :
    WithLp.toLp 2 (fun _ : Fin M → Fin m ↦ (1 : ℝ)) ∈ zeroEigenSubspace M m :=
  Submodule.mem_sup_left (Submodule.subset_span rfl)

/-- Any standard basis vector `Pi.single i 1` with non-injective `i` belongs to
`zeroEigenSubspace M m`. -/
lemma single_mem_zeroEigenSubspace_of_not_injective {M m : ℕ}
    {i : Fin M → Fin m} (hi : ¬ Function.Injective i) :
    WithLp.toLp 2 (Pi.single i (1 : ℝ)) ∈ zeroEigenSubspace M m :=
  Submodule.mem_sup_right (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)

/-- Every Laplacian tensor `laplacianTensor G` annihilates `zeroEigenSubspace M m`. -/
lemma laplacianTensor_mulVec_eq_zero_of_mem_zeroEigenSubspace {M m : ℕ}
    (G : WeightedUniformHypergraph M m) {v : EuclideanSpace ℝ (Fin M → Fin m)}
    (hv : v ∈ zeroEigenSubspace M m) :
    Matrix.mulVec (laplacianTensor G) v.ofLp = 0 := by
  have hle : zeroEigenSubspace M m ≤ LinearMap.ker (laplacianTensor G).toEuclideanLin := by
    refine sup_le ?_ ?_
    · refine Submodule.span_le.mpr ?_
      rintro _ rfl
      ext j
      exact congrFun (laplacianTensor_mulVec_ones G) j
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      ext j
      exact congrFun (laplacianTensor_mulVec_single_of_not_injective G i.2) j
  have h0 := hle hv
  rw [LinearMap.mem_ker] at h0
  exact congrArg WithLp.ofLp h0

/-- The number of injective multi-indices `Fin M → Fin m` equals `m! / (m - M)!` for `M ≤ m`. -/
lemma card_injective_uniformIndex {M m : ℕ} (hMm : M ≤ m) :
    Fintype.card {i : Fin M → Fin m // Function.Injective i} =
      Nat.factorial m / Nat.factorial (m - M) := by
  have heq : Fintype.card {i : Fin M → Fin m // Function.Injective i} =
      Fintype.card (Fin M ↪ Fin m) :=
    Fintype.card_congr ⟨fun f ↦ ⟨f.1, f.2⟩, fun f ↦ ⟨f.1, f.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [heq, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
    Nat.descFactorial_eq_div hMm]

private def dupSubspace (M m : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin M → Fin m)) :=
  Submodule.span ℝ (Set.range fun i : {i : Fin M → Fin m // ¬ Function.Injective i} ↦
    WithLp.toLp 2 (Pi.single i.1 (1 : ℝ)))

private lemma finrank_dupSubspace {M m : ℕ} (hMm : M ≤ m) :
    Module.finrank ℝ (dupSubspace M m) = m ^ M - Nat.factorial m / Nat.factorial (m - M) := by
  let e : EuclideanSpace ℝ (Fin M → Fin m) ≃ₗ[ℝ] ((Fin M → Fin m) → ℝ) :=
    WithLp.linearEquiv 2 ℝ ((Fin M → Fin m) → ℝ)
  have hli : LinearIndependent ℝ
      (fun i : {i : Fin M → Fin m // ¬ Function.Injective i} ↦
        WithLp.toLp 2 (Pi.single (M := fun _ : Fin M → Fin m ↦ ℝ) i.1 (1 : ℝ))) := by
    have hli0 : LinearIndependent ℝ
        (fun i : {i : Fin M → Fin m // ¬ Function.Injective i} ↦
          Pi.single (M := fun _ : Fin M → Fin m ↦ ℝ) i.1 (1 : ℝ)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have h0 := congrFun hg i.1
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h0
      rw [Finset.sum_eq_single i] at h0
      · simpa using h0
      · intro j _ hji
        have hne : i.1 ≠ j.1 := fun h ↦ hji (Subtype.ext h.symm)
        simp [Pi.single_eq_of_ne hne]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    exact (LinearMap.linearIndependent_iff e.symm.toLinearMap (LinearEquiv.ker e.symm)).mpr hli0
  rw [dupSubspace, finrank_span_eq_card hli]
  have hsum := Fintype.card_subtype_compl (fun i : Fin M → Fin m ↦ Function.Injective i)
  rw [card_injective_uniformIndex hMm, card_uniformIndex] at hsum
  omega

private lemma mem_dupSubspace_iff {M m : ℕ} (v : EuclideanSpace ℝ (Fin M → Fin m)) :
    v ∈ dupSubspace M m ↔ ∀ i : Fin M → Fin m, Function.Injective i → v.ofLp i = 0 := by
  refine ⟨fun hv i hi ↦ ?_, fun hv ↦ ?_⟩
  · have hmem : ∀ w ∈ dupSubspace M m, ∀ k, Function.Injective k → w.ofLp k = 0 := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem _ h =>
        rcases h with ⟨j, rfl⟩
        intro k hk
        have hne : k ≠ j.1 := fun h ↦ j.2 (h ▸ hk)
        exact Pi.single_eq_of_ne hne 1
      | zero => intro k _; rfl
      | add _ _ _ _ h1 h2 => intro k hk; simp [h1 k hk, h2 k hk]
      | smul c _ _ h1 => intro k hk; simp [h1 k hk]
    exact hmem v hv i hi
  · have hdecomp : v = ∑ i : {i : Fin M → Fin m // ¬ Function.Injective i},
        v.ofLp i.1 • WithLp.toLp 2 (Pi.single i.1 (1 : ℝ)) := by
      ext j
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      by_cases hj : Function.Injective j
      · rw [hv j hj]
        symm
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hne : j ≠ i.1 := fun h ↦ i.2 (h ▸ hj)
        simp [Pi.single_eq_of_ne hne]
      · rw [Finset.sum_eq_single ⟨j, hj⟩]
        · simp
        · intro i _ hne
          have hne' : j ≠ i.1 := fun h ↦ hne (Subtype.ext h.symm)
          simp [Pi.single_eq_of_ne hne']
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    rw [hdecomp]
    refine sum_mem fun i _ ↦ Submodule.smul_mem (dupSubspace M m) _ ?_
    exact Submodule.subset_span ⟨i, rfl⟩

/-- For `M < m`, `zeroEigenSubspace M m` has dimension `m ^ M - m! / (m - M)! + 1`. -/
theorem finrank_zeroEigenSubspace {M m : ℕ} (hMm : M < m) :
    Module.finrank ℝ (zeroEigenSubspace M m) =
      m ^ M - Nat.factorial m / Nat.factorial (m - M) + 1 := by
  set onesVec : EuclideanSpace ℝ (Fin M → Fin m) :=
    WithLp.toLp 2 (fun _ : Fin M → Fin m ↦ (1 : ℝ))
  have hones0 : onesVec ≠ 0 := by
    intro h0
    have hval := congrFun (congrArg WithLp.ofLp h0) (Fin.castLE (Nat.le_of_lt hMm))
    simp [onesVec] at hval
  have hnotmem : onesVec ∉ dupSubspace M m := by
    rw [mem_dupSubspace_iff]
    push Not
    refine ⟨Fin.castLE (Nat.le_of_lt hMm), fun a b hab ↦ ?_, by simp [onesVec]⟩
    exact Fin.ext (Fin.mk.inj hab)
  have hdisj : Disjoint (Submodule.span ℝ {onesVec}) (dupSubspace M m) := by
    rw [disjoint_comm, Submodule.disjoint_span_singleton']
    · exact hnotmem
    · exact hones0
  have hdim1 : Module.finrank ℝ (Submodule.span ℝ {onesVec}) = 1 :=
    finrank_span_singleton hones0
  have hsup :=
    Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℝ {onesVec}) (dupSubspace M m)
  rw [hdisj.eq_bot, finrank_bot, add_zero, hdim1, finrank_dupSubspace hMm.le] at hsup
  change Module.finrank ℝ
    (Submodule.span ℝ {onesVec} ⊔ dupSubspace M m :
      Submodule ℝ (EuclideanSpace ℝ (Fin M → Fin m))) = _
  omega

/-- For `M < m`, the orthogonal complement `(zeroEigenSubspace M m)ᗮ` has dimension
`m! / (m - M)! - 1`. -/
theorem finrank_zeroEigenSubspace_orthogonal {M m : ℕ} (hMm : M < m) :
    Module.finrank ℝ (zeroEigenSubspace M m)ᗮ =
      Nat.factorial m / Nat.factorial (m - M) - 1 := by
  have htot := Submodule.finrank_add_finrank_orthogonal (zeroEigenSubspace M m)
  rw [finrank_zeroEigenSubspace hMm, finrank_euclideanSpace, card_uniformIndex] at htot
  have hpos : 0 < Nat.factorial m / Nat.factorial (m - M) :=
    Nat.div_pos (Nat.factorial_le (Nat.sub_le m M)) (Nat.factorial_pos _)
  have hle : Nat.factorial m / Nat.factorial (m - M) ≤ m ^ M := by
    rw [← card_injective_uniformIndex hMm.le, ← card_uniformIndex]
    exact Fintype.card_subtype_le _
  omega

/-- Algebraic connectivity `α(ℒ)` of a tensor `ℒ ∈ ℝ^{m^{2M}}` (`\label{eq:alg def}`,
Equation (29)), defined as the minimum Rayleigh quotient over nonzero vectors orthogonal to
`zeroEigenSubspace M m`. -/
def algebraicConnectivity {M m : ℕ} (L : UniformTensor M m ℝ) : ℝ :=
  Matrix.subspaceInfNonZero (Matrix.rayleighQuotient L)
    ((zeroEigenSubspace M m)ᗮ.map (WithLp.linearEquiv 2 ℝ ((Fin M → Fin m) → ℝ)).toLinearMap)

/-- Definitional unfolding of `algebraicConnectivity`. -/
lemma algebraicConnectivity_def {M m : ℕ} (L : UniformTensor M m ℝ) :
    algebraicConnectivity L =
      Matrix.subspaceInfNonZero (Matrix.rayleighQuotient L)
        ((zeroEigenSubspace M m)ᗮ.map
          (WithLp.linearEquiv 2 ℝ ((Fin M → Fin m) → ℝ)).toLinearMap) := by rfl

/-- For any positive-semidefinite tensor `ℒ`, `α(ℒ) ≥ 0`
(`\label{eq: alg con connect cond}`, Equation (30)). -/
theorem algebraicConnectivity_nonneg {M m : ℕ} {L : UniformTensor M m ℝ} (hL : L.PosSemidef) :
    0 ≤ algebraicConnectivity L := by
  rw [algebraicConnectivity_def, Matrix.subspaceInfNonZero_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨x, _, hx0, rfl⟩
  rw [Matrix.rayleighQuotient_def]
  refine div_nonneg ?_ (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i))
  simpa only [RCLike.re_to_real, star_trivial] using hL.re_dotProduct_nonneg x

private lemma two_le_card_injective_uniformIndex {M m : ℕ} (hM : 1 ≤ M) (hMm : M < m) :
    2 ≤ Nat.factorial m / Nat.factorial (m - M) := by
  rw [← card_injective_uniformIndex hMm.le, Fintype.card_subtype]
  let f₀ : Fin M → Fin m := fun r ↦ ⟨r.1, by omega⟩
  let f₁ : Fin M → Fin m := fun r ↦ if r.1 = 0 then ⟨M, hMm⟩ else ⟨r.1, by omega⟩
  have hf₀ : Function.Injective f₀ := fun a b hab ↦ Fin.ext (Fin.mk.inj hab)
  have hf₁ : Function.Injective f₁ := by
    intro a b hab
    by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
    · exact Fin.ext (ha.trans hb.symm)
    · simp only [f₁, ha, ↓reduceIte, hb, Fin.mk.injEq] at hab; omega
    · simp only [f₁, ha, ↓reduceIte, hb, Fin.mk.injEq] at hab; omega
    · simp only [f₁, ha, ↓reduceIte, hb, Fin.mk.injEq] at hab; exact Fin.ext hab
  have hne : f₀ ≠ f₁ := by
    intro h
    have h0 := congrFun h ⟨0, by omega⟩
    simp only [f₀, f₁, ↓reduceIte, Fin.mk.injEq] at h0
    omega
  have hsub : ({f₀, f₁} : Finset (Fin M → Fin m)) ⊆
      Finset.univ.filter Function.Injective := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [hf₀, hf₁]
  calc 2 = ({f₀, f₁} : Finset (Fin M → Fin m)).card := (Finset.card_pair hne).symm
    _ ≤ (Finset.univ.filter Function.Injective).card := Finset.card_le_card hsub

/-- For any symmetric tensor `ℒ` with `1 ≤ M < m`, `α(ℒ)` is at most the
`(m! / (m - M)! - 1)`-th largest eigenvalue of `ℒ`. -/
theorem algebraicConnectivity_le_kthEigenvalue {M m : ℕ} (hM : 1 ≤ M) (hMm : M < m)
    {L : UniformTensor M m ℝ} (hL : L.IsSymm) :
    algebraicConnectivity L ≤
      kthEigenvalue L (Nat.factorial m / Nat.factorial (m - M) - 1) := by
  set k : ℕ := Nat.factorial m / Nat.factorial (m - M) - 1
  have hdesc : 2 ≤ Nat.factorial m / Nat.factorial (m - M) :=
    two_le_card_injective_uniformIndex hM hMm
  have hk1 : 1 ≤ k := by omega
  have hle_card : Nat.factorial m / Nat.factorial (m - M) ≤ m ^ M := by
    rw [← card_injective_uniformIndex hMm.le, ← card_uniformIndex]
    exact Fintype.card_subtype_le _
  have hk2 : k ≤ Fintype.card (Fin M → Fin m) := by
    rw [card_uniformIndex]; omega
  have hH : L.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hL
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  have hVdim : Module.finrank ℝ (zeroEigenSubspace M m)ᗮ = (k - 1) + 1 := by
    rw [finrank_zeroEigenSubspace_orthogonal hMm]; omega
  obtain ⟨u, huV, hu1, hule⟩ :=
    hT.exists_unit_vector_re_inner_le_eigenvalue finrank_euclideanSpace ⟨k - 1, by omega⟩
      (zeroEigenSubspace M m)ᗮ hVdim
  have hu0 : u ≠ 0 := by intro h0; subst h0; simp at hu1
  have hx0 : u.ofLp ≠ 0 := fun h0 ↦ hu0 (WithLp.ofLp_injective (p := 2) h0)
  have hxE : u.ofLp ∈
      (zeroEigenSubspace M m)ᗮ.map (WithLp.linearEquiv 2 ℝ ((Fin M → Fin m) → ℝ)).toLinearMap :=
    Submodule.mem_map.mpr ⟨u, huV, rfl⟩
  have hray : Matrix.rayleighQuotient L u.ofLp = ⟪L.toEuclideanLin u, u⟫_ℝ :=
    Matrix.rayleighQuotient_eq_inner_of_norm_eq_one L hu1
  rw [kthEigenvalue_of_isHermitian hH hk1 hk2, algebraicConnectivity_def,
    Matrix.subspaceInfNonZero_def]
  refine (csInf_le (hH.bddBelow_rayleighQuotient _) ⟨u.ofLp, hxE, hx0, rfl⟩).trans ?_
  rw [hray, ← RCLike.re_to_real (x := ⟪L.toEuclideanLin u, u⟫_ℝ)]
  exact hule

/-- Exact eigenvalue characterization of algebraic connectivity (Gu–Wei 2023, Lemma 3.1,
Equation (31)): for `1 ≤ M < m` and any positive-semidefinite tensor `ℒ` annihilating
`zeroEigenSubspace M m`, `α(ℒ) = λ_{m! / (m - M)! - 1}(ℒ)`. -/
theorem algebraicConnectivity_eq_kthEigenvalue {M m : ℕ} (hM : 1 ≤ M) (hMm : M < m)
    {L : UniformTensor M m ℝ} (hL : L.PosSemidef)
    (hker : ∀ v ∈ zeroEigenSubspace M m, Matrix.mulVec L v.ofLp = 0) :
    algebraicConnectivity L =
      kthEigenvalue L (Nat.factorial m / Nat.factorial (m - M) - 1) := by
  refine le_antisymm (algebraicConnectivity_le_kthEigenvalue hM hMm
    (Matrix.isHermitian_iff_isSymm.mp hL.isHermitian)) ?_
  set k : ℕ := Nat.factorial m / Nat.factorial (m - M) - 1
  have hdesc : 2 ≤ Nat.factorial m / Nat.factorial (m - M) :=
    two_le_card_injective_uniformIndex hM hMm
  have hk1 : 1 ≤ k := by omega
  have hle_card : Nat.factorial m / Nat.factorial (m - M) ≤ m ^ M := by
    rw [← card_injective_uniformIndex hMm.le, ← card_uniformIndex]
    exact Fintype.card_subtype_le _
  have hk2 : k ≤ Fintype.card (Fin M → Fin m) := by
    rw [card_uniformIndex]; omega
  have hH := hL.isHermitian
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  set Wtop : Submodule ℝ (EuclideanSpace ℝ (Fin M → Fin m)) :=
    b.spanIndices ↑(Finset.Iic (⟨k - 1, by omega⟩ : Fin (Fintype.card (Fin M → Fin m))))
  set Wbot : Submodule ℝ (EuclideanSpace ℝ (Fin M → Fin m)) :=
    b.spanIndices ↑(Finset.Ioi (⟨k - 1, by omega⟩ : Fin (Fintype.card (Fin M → Fin m))))
  have hWtop_dim : Module.finrank ℝ Wtop = k := by
    dsimp only [Wtop]
    rw [b.finrank_spanIndices, Fin.card_Iic]
    dsimp only
    omega
  have hWbot_dim : Module.finrank ℝ Wbot = m ^ M - k := by
    dsimp only [Wbot]
    rw [b.finrank_spanIndices, Fin.card_Ioi]
    dsimp only
    have hc := card_uniformIndex M m
    omega
  have hE_dim : Module.finrank ℝ (zeroEigenSubspace M m) = m ^ M - k := by
    rw [finrank_zeroEigenSubspace hMm]; omega
  by_cases h0k : hH.eigenvalues₀ ⟨k - 1, by omega⟩ = 0
  · rw [kthEigenvalue_of_isHermitian hH hk1 hk2, h0k]
    exact algebraicConnectivity_nonneg hL
  · have hpos_k : 0 < hH.eigenvalues₀ ⟨k - 1, by omega⟩ :=
      lt_of_le_of_ne (hL.eigenvalues₀_nonneg _) (Ne.symm h0k)
    have hE_le_Wbot : zeroEigenSubspace M m ≤ Wbot := by
      intro u hu
      have hLu : Matrix.mulVec L u.ofLp = 0 := hker u hu
      have hTu : L.toEuclideanLin u = 0 := by
        ext j; exact congrFun hLu j
      dsimp only [Wbot]
      rw [b.mem_spanIndices_iff]
      intro i hi
      simp only [Finset.mem_coe, Finset.mem_Ioi, not_lt] at hi
      have hinner : ⟪b i, L.toEuclideanLin u⟫_ℝ = 0 := by rw [hTu, inner_zero_right]
      rw [← hT, hT.apply_eigenvectorBasis finrank_euclideanSpace i, inner_smul_left,
        conj_trivial, mul_eq_zero] at hinner
      rw [b.repr_apply_apply]
      refine hinner.resolve_left fun heig ↦ ?_
      have heig0 : hT.eigenvalues finrank_euclideanSpace i = 0 := RCLike.ofReal_eq_zero.mp heig
      have hanti : hT.eigenvalues finrank_euclideanSpace ⟨k - 1, by omega⟩ ≤
          hT.eigenvalues finrank_euclideanSpace i :=
        hT.eigenvalues_antitone finrank_euclideanSpace hi
      have heq_eig : hT.eigenvalues finrank_euclideanSpace ⟨k - 1, by omega⟩ =
          hH.eigenvalues₀ ⟨k - 1, by omega⟩ := rfl
      linarith
    have hE_eq_Wbot : zeroEigenSubspace M m = Wbot :=
      Submodule.eq_of_le_of_finrank_eq hE_le_Wbot (by rw [hE_dim, hWbot_dim])
    rw [kthEigenvalue_of_isHermitian hH hk1 hk2, algebraicConnectivity_def,
      Matrix.subspaceInfNonZero_def]
    have hne_orth : ({r : ℝ | ∃ x ∈ (zeroEigenSubspace M m)ᗮ.map
        (WithLp.linearEquiv 2 ℝ ((Fin M → Fin m) → ℝ)).toLinearMap,
        x ≠ 0 ∧ Matrix.rayleighQuotient L x = r}).Nonempty := by
      have hdim_pos : 0 < Module.finrank ℝ (zeroEigenSubspace M m)ᗮ := by
        rw [finrank_zeroEigenSubspace_orthogonal hMm]; omega
      have hne_bot : (zeroEigenSubspace M m)ᗮ ≠ ⊥ := fun hbot ↦ by
        rw [hbot, finrank_bot] at hdim_pos; omega
      obtain ⟨u, huE, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
      exact ⟨Matrix.rayleighQuotient L u.ofLp, u.ofLp,
        Submodule.mem_map.mpr ⟨u, huE, rfl⟩,
        fun h0 ↦ hu0 (WithLp.ofLp_injective (p := 2) h0), rfl⟩
    refine le_csInf hne_orth ?_
    rintro _ ⟨x, hxE, hx0, rfl⟩
    obtain ⟨u, huE, rfl⟩ := Submodule.mem_map.mp hxE
    have hu_orth_bot : u ∈ Wbotᗮ := by rwa [← hE_eq_Wbot]
    have hu_top : u ∈ Wtop := by
      dsimp only [Wtop]
      rw [b.mem_spanIndices_iff]
      intro i hi
      simp only [Finset.mem_coe, Finset.mem_Iic, not_le] at hi
      have hbi : b i ∈ Wbot := by
        dsimp only [Wbot]
        rw [OrthonormalBasis.spanIndices_eq_span]
        exact Submodule.subset_span ⟨i, Finset.mem_coe.mpr (Finset.mem_Ioi.mpr hi), rfl⟩
      have h0 := (Submodule.mem_orthogonal _ _).mp hu_orth_bot (b i) hbi
      rw [b.repr_apply_apply]
      exact h0
    have hu0 : u ≠ 0 := fun h0 ↦ hx0 (by simp [h0])
    have hnu : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu0
    set u₁ : EuclideanSpace ℝ (Fin M → Fin m) := ‖u‖⁻¹ • u
    have hu₁_norm : ‖u₁‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnu]
    have hray : Matrix.rayleighQuotient L u.ofLp = ⟪L.toEuclideanLin u₁, u₁⟫_ℝ := by
      rw [← Matrix.rayleighQuotient_eq_inner_of_norm_eq_one L hu₁_norm]
      exact (Matrix.rayleighQuotient_smul L (inv_ne_zero hnu) u.ofLp).symm
    have hgoal : hH.eigenvalues₀ ⟨k - 1, by omega⟩ ≤ Matrix.rayleighQuotient L u.ofLp := by
      rw [hray, ← RCLike.re_to_real (x := ⟪L.toEuclideanLin u₁, u₁⟫_ℝ)]
      have hlow := hT.le_re_inner_apply_self_of_mem_spanIndices finrank_euclideanSpace
        (fun _ hik ↦ hT.eigenvalues_antitone finrank_euclideanSpace
          (Finset.mem_Iic.mp (Finset.mem_coe.mp hik)))
        (Wtop.smul_mem ‖u‖⁻¹ hu_top)
      rw [hu₁_norm, one_pow, mul_one] at hlow
      exact hlow
    exact hgoal

end Hypergraph

end Papers.arxiv_2310_08700
