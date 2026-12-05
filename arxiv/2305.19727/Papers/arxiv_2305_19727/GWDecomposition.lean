module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meyer Scetbon, Michal Klein, Giovanni
   Palla, Marco Cuturi, "Unbalanced Low-rank Optimal Transport Solvers", arXiv:2305.19727 (v1),
   https://arxiv.org/abs/2305.19727v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19727.Formulations
public import TauCeti.MeasureTheory.OptimalTransport.GromovWasserstein.Finite

/-!
# Gromov–Wasserstein Decomposition and Unbalanced Low-Rank GW Reparameterization

This module formalizes the Gromov–Wasserstein quadratic distortion energy `\label{eq-obj-GW}`
(with its `TauCeti.gromovWassersteinDistortion` bridge and matrix decomposition), balanced
low-rank GW `\label{eq-GW}` with `bddBelow_lowRankGW`, and the unbalanced low-rank GW
reparameterization `\label{eq-unbalanced-lgw}` (`ulgwPrimal_eq_ulgwReformulated` and
`bddBelow_ulgw`) from Sections 2 and 3.3 of *Unbalanced Low-rank Optimal Transport Solvers*
(`arXiv:2305.19727v1`).

## Source correspondence

- `sections/background.tex`:
  - Gromov–Wasserstein energy and matrix decomposition `\label{eq-obj-GW}` (lines 37–42):
    `gwQuadEnergy`, `gwMatrixDecomp`, `gwQuadEnergy_eq_of_transpose`,
    `gwQuadEnergy_eq_gwMatrixDecomp`, `ofReal_gwQuadEnergy_eq_gromovWassersteinDistortion_sq`,
    `ofReal_gwQuadEnergy_transportMatrixOfMem`.
- `sections/contrib.tex`:
  - Balanced low-rank GW `\label{eq-GW}` and marginal simplification (lines 176–183):
    `lowRankGW`, `bddBelow_lowRankGW`, `gwMarginals_eq_of_mem_transportPolytope`,
    `gwMatrixDecomp_eq_of_mem_transportPolytope`.
  - Unbalanced low-rank GW `\label{eq-unbalanced-lgw}` (lines 184–197):
    `gwFactoredEnergy`, `ugwObj`, `ulgwFactoredObj`, `ulgwPrimal`, `ulgwReformulated`,
    `ulgwPrimal_eq_ulgwReformulated`, `bddBelow_ulgw`.

## Formalization Notes

None (see `Papers/arxiv_2305_19727/GromovWasserstein.lean` for ULGW gradient/kernel repairs).
-/

public section

noncomputable section

open Real Set MeasureTheory
open scoped BigOperators Matrix ENNReal InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2305_19727

/-! ### 1. Gromov–Wasserstein Quadratic Energy, `TauCeti` Bridge, and Decomposition -/

section GromovWassersteinDecomposition

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The 4-way Gromov–Wasserstein quadratic distortion energy
`𝒬_{A, B}(P) = ∑ i, ∑ j, ∑ i', ∑ j', (A_{i, i'} - B_{j, j'})² P_{i, j} P_{i', j'}`. -/
def gwQuadEnergy (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) (P : Matrix ι κ ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ i', ∑ j', (A i i' - B j j') ^ 2 * P i j * P i' j'

theorem gwQuadEnergy_def (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) (P : Matrix ι κ ℝ) :
    gwQuadEnergy A B P = ∑ i, ∑ j, ∑ i', ∑ j', (A i i' - B j j') ^ 2 * P i j * P i' j' := (rfl)

/-- Nonnegativity of the Gromov–Wasserstein quadratic distortion energy for any nonnegative
coupling matrix `P`. -/
theorem gwQuadEnergy_nonneg (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) {P : Matrix ι κ ℝ}
    (hP : IsNonnegMat P) : 0 ≤ gwQuadEnergy A B P :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    Finset.sum_nonneg fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦
      mul_nonneg (mul_nonneg (sq_nonneg _) (isNonnegMat_iff.mp hP i j))
        (isNonnegMat_iff.mp hP i' j')

/-- Bridge to `TauCeti`'s canonical `TauCeti.gromovWassersteinDistortion` (`p = 2`): for any
nonnegative matrix `P` and measure `μ` on `ι × κ` with `μ {(i, j)} = ENNReal.ofReal (P i j)`,
`ENNReal.ofReal (gwQuadEnergy A B P) =
  (TauCeti.gromovWassersteinDistortion 2 (fun q ↦ A q.1 q.2) (fun q ↦ B q.1 q.2) μ) ^ 2`. -/
theorem ofReal_gwQuadEnergy_eq_gromovWassersteinDistortion_sq
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) {P : Matrix ι κ ℝ} (hP : IsNonnegMat P)
    (μ : Measure (ι × κ))
    (hμ : ∀ i j, μ {(i, j)} = ENNReal.ofReal (P i j)) :
    ENNReal.ofReal (gwQuadEnergy A B P) =
      (TauCeti.gromovWassersteinDistortion 2 (fun q : ι × ι ↦ A q.1 q.2)
        (fun q : κ × κ ↦ B q.1 q.2) μ) ^ 2 := by
  have hp0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have hp_top : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have hp_real : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [TauCeti.gromovWassersteinDistortion_def, ← ENNReal.rpow_two, ← hp_real,
    TauCeti.eLpNorm_rpow_eq_lintegral hp0 hp_top (measurable_of_countable _).aemeasurable,
    hp_real, lintegral_fintype]
  have hP_nn : ∀ i j, 0 ≤ P i j := isNonnegMat_iff.mp hP
  have hprod : ∀ i j i' j', (μ.prod μ) {((i, j), (i', j'))} =
      ENNReal.ofReal (P i j * P i' j') := fun i j i' j' ↦ by
    rw [← Set.singleton_prod_singleton, Measure.prod_prod, hμ i j, hμ i' j',
      ENNReal.ofReal_mul (hP_nn i j)]
  have hed : ∀ i j i' j',
      edist (A i i') (B j j') ^ (2 : ℝ) = ENNReal.ofReal ((A i i' - B j j') ^ 2) :=
    fun i j i' j' ↦ by
      rw [edist_dist, Real.dist_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
        Real.rpow_two, sq_abs]
  have hterm : ∀ i j i' j',
      edist (A i i') (B j j') ^ (2 : ℝ) * (μ.prod μ) {((i, j), (i', j'))} =
        ENNReal.ofReal ((A i i' - B j j') ^ 2 * P i j * P i' j') := fun i j i' j' ↦ by
    rw [hed i j i' j', hprod i j i' j', ← ENNReal.ofReal_mul (sq_nonneg _), mul_assoc]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, hterm]
  rw [gwQuadEnergy_def, ENNReal.ofReal_sum_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    Finset.sum_nonneg fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦
      mul_nonneg (mul_nonneg (sq_nonneg _) (hP_nn i j)) (hP_nn i' j')]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ Finset.sum_nonneg fun i' _ ↦
    Finset.sum_nonneg fun j' _ ↦ mul_nonneg (mul_nonneg (sq_nonneg _) (hP_nn i j)) (hP_nn i' j')]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦
    mul_nonneg (mul_nonneg (sq_nonneg _) (hP_nn i j)) (hP_nn i' j')]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun j' _ ↦
    mul_nonneg (mul_nonneg (sq_nonneg _) (hP_nn i j)) (hP_nn i' j')]

/-- Bridge from `gwQuadEnergy` at a balanced transport matrix `P ∈ Π_{a, b}` to
`TauCeti.gromovWassersteinDistortion` of the induced `TauCeti.TransportMatrix.toPMF.toMeasure`. -/
theorem ofReal_gwQuadEnergy_transportMatrixOfMem
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    {a : ι → ℝ} {b : κ → ℝ} (ha0 : IsNonnegVec a) (ha1 : ∑ i, a i = 1)
    (hb0 : IsNonnegVec b) (hb1 : ∑ j, b j = 1) {P : Matrix ι κ ℝ}
    (hP : P ∈ Matrix.transportPolytope a b) :
    ENNReal.ofReal (gwQuadEnergy A B P) =
      (TauCeti.gromovWassersteinDistortion 2 (fun q : ι × ι ↦ A q.1 q.2)
        (fun q : κ × κ ↦ B q.1 q.2) (transportMatrixOfMem ha0 ha1 hb0 hb1 hP).toPMF.toMeasure) ^
        2 := by
  classical
  have hP_nn := (mem_transportPolytope_iff.mp hP).1
  let tm := transportMatrixOfMem ha0 ha1 hb0 hb1 hP
  refine ofReal_gwQuadEnergy_eq_gromovWassersteinDistortion_sq A B hP_nn _ fun i j ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    TauCeti.TransportMatrix.toPMF_apply]
  let C : Matrix ι κ ℝ := Matrix.of fun i' j' ↦ if i' = i ∧ j' = j then (1 : ℝ) else 0
  have hc := cost_transportMatrixOfMem ha0 ha1 hb0 hb1 C hP
  change tm.cost (fun q ↦ C q.1 q.2) = ⟪C, P⟫_ℝ at hc
  rw [TauCeti.TransportMatrix.cost_def, Fintype.sum_prod_type] at hc
  have hl : (∑ x : ι, ∑ y : κ, C x y * tm.toRealFun (x, y)) = tm.toRealFun (i, j) := by
    simp [C, ite_and]
  have hr : ⟪C, P⟫_ℝ = P i j := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul]
    simp [C, ite_and]
  rw [hl, hr, TauCeti.TransportMatrix.toRealFun_apply] at hc
  rw [← ENNReal.ofReal_toReal (tm.apply_ne_top i j), hc]

/-- The decomposed matrix form of the Gromov–Wasserstein quadratic energy:
`⟨A^{⊙ 2} P 1_m, P 1_m⟩ + ⟨B^{⊙ 2} Pᵀ 1_n, Pᵀ 1_n⟩ - 2 ⟨A P B, P⟩`. -/
def gwMatrixDecomp (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) (P : Matrix ι κ ℝ) : ℝ :=
  (Matrix.hadamard A A *ᵥ P.rowSum) ⬝ᵥ P.rowSum +
    (Matrix.hadamard B B *ᵥ P.colSum) ⬝ᵥ P.colSum -
    2 * ⟪A * P * B, P⟫_ℝ

theorem gwMatrixDecomp_def (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) (P : Matrix ι κ ℝ) :
    gwMatrixDecomp A B P =
      (Matrix.hadamard A A *ᵥ P.rowSum) ⬝ᵥ P.rowSum +
        (Matrix.hadamard B B *ᵥ P.colSum) ⬝ᵥ P.colSum -
        2 * ⟪A * P * B, P⟫_ℝ := (rfl)

private lemma hadamardSq_rowSum_eq (A : Matrix ι ι ℝ) (P : Matrix ι κ ℝ) :
    (Matrix.hadamard A A *ᵥ P.rowSum) ⬝ᵥ P.rowSum =
      ∑ i, ∑ j, ∑ i', ∑ j', A i i' ^ 2 * P i j * P i' j' := by
  simp only [Matrix.mulVec, dotProduct, Matrix.hadamard_apply, Matrix.rowSum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j' _ ↦ by ring

private lemma hadamardSq_colSum_eq (B : Matrix κ κ ℝ) (P : Matrix ι κ ℝ) :
    (Matrix.hadamard B B *ᵥ P.colSum) ⬝ᵥ P.colSum =
      ∑ i, ∑ j, ∑ i', ∑ j', B j j' ^ 2 * P i j * P i' j' := by
  simp only [Matrix.mulVec, dotProduct, Matrix.hadamard_apply, Matrix.colSum_apply]
  have h1 :
      (∑ j, (∑ j', B j j' * B j j' * ∑ i', P i' j') * ∑ i, P i j) =
        ∑ j, ∑ i, (∑ j', B j j' * B j j' * ∑ i', P i' j') * P i j :=
    Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul]
  have h2 :
      (∑ j', B j j' * B j j' * (∑ i', P i' j') * P i j) =
        ∑ j', ∑ i', B j j' ^ 2 * P i j * P i' j' := by
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i' _ ↦ by ring
  rw [h2, Finset.sum_comm]

private lemma inner_mul_transpose_eq (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) (P : Matrix ι κ ℝ) :
    ⟪A * P * Bᵀ, P⟫_ℝ =
      ∑ i, ∑ j, ∑ i', ∑ j', A i i' * B j j' * P i j * P i' j' := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul]
  have h1 :
      (∑ j', (∑ i', A i i' * P i' j') * B j j' * P i j) =
        ∑ j', ∑ i', A i i' * B j j' * P i j * P i' j' := by
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i' _ ↦ by ring
  rw [h1, Finset.sum_comm]

/-- **Gromov–Wasserstein Matrix Decomposition Theorem (General Form)**:
For arbitrary square matrices `A` and `B` and any coupling matrix `P`,
`𝒬_{A, B}(P) = ⟨A^{⊙ 2} P 1_m, P 1_m⟩ + ⟨B^{⊙ 2} Pᵀ 1_n, Pᵀ 1_n⟩ - 2 ⟨A P Bᵀ, P⟩`. -/
theorem gwQuadEnergy_eq_of_transpose (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) (P : Matrix ι κ ℝ) :
    gwQuadEnergy A B P =
      (Matrix.hadamard A A *ᵥ P.rowSum) ⬝ᵥ P.rowSum +
        (Matrix.hadamard B B *ᵥ P.colSum) ⬝ᵥ P.colSum -
        2 * ⟪A * P * Bᵀ, P⟫_ℝ := by
  rw [gwQuadEnergy_def, hadamardSq_rowSum_eq, hadamardSq_colSum_eq,
    inner_mul_transpose_eq, Finset.mul_sum]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ by ring

/-- **Gromov–Wasserstein Matrix Decomposition Theorem (Symmetric Target Cost)**:
When `B` is symmetric (`Bᵀ = B`), the 4-way Gromov–Wasserstein quadratic energy equals
`gwMatrixDecomp A B P`. -/
theorem gwQuadEnergy_eq_gwMatrixDecomp (A : Matrix ι ι ℝ) {B : Matrix κ κ ℝ} (hB : Bᵀ = B)
    (P : Matrix ι κ ℝ) :
    gwQuadEnergy A B P = gwMatrixDecomp A B P := by
  rw [gwQuadEnergy_eq_of_transpose, gwMatrixDecomp_def, hB]

/-- For any pairwise intra-domain cost matrix `B = intraCostMatrix q y` on a pseudometric space,
the 4-way Gromov–Wasserstein energy coincides unconditionally with `gwMatrixDecomp`. -/
theorem gwQuadEnergy_intraCostMatrix_eq_gwMatrixDecomp {Y : Type*} [PseudoMetricSpace Y]
    (A : Matrix ι ι ℝ) (q : ℝ) (y : κ → Y) (P : Matrix ι κ ℝ) :
    gwQuadEnergy A (intraCostMatrix q y) P = gwMatrixDecomp A (intraCostMatrix q y) P :=
  gwQuadEnergy_eq_gwMatrixDecomp A (intraCostMatrix_transpose q y) P

/-- When `P ∈ Π_{a, b}` satisfies the balanced marginal constraints `P 1_m = a` and `Pᵀ 1_n = b`,
the marginal quadratic terms simplify to the constant `aᵀ A^{⊙ 2} a + bᵀ B^{⊙ 2} b`. -/
theorem gwMarginals_eq_of_mem_transportPolytope (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    {a : ι → ℝ} {b : κ → ℝ} {P : Matrix ι κ ℝ} (hP : P ∈ Matrix.transportPolytope a b) :
    (Matrix.hadamard A A *ᵥ P.rowSum) ⬝ᵥ P.rowSum +
        (Matrix.hadamard B B *ᵥ P.colSum) ⬝ᵥ P.colSum =
      (Matrix.hadamard A A *ᵥ a) ⬝ᵥ a + (Matrix.hadamard B B *ᵥ b) ⬝ᵥ b := by
  rw [mem_transportPolytope_iff] at hP
  rw [hP.2.1, hP.2.2]

/-- For a balanced coupling `P ∈ Π_{a, b}`, `gwMatrixDecomp A B P` simplifies to
`⟨A^{⊙ 2} a, a⟩ + ⟨B^{⊙ 2} b, b⟩ - 2 ⟨A P B, P⟩`. -/
theorem gwMatrixDecomp_eq_of_mem_transportPolytope (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    {a : ι → ℝ} {b : κ → ℝ} {P : Matrix ι κ ℝ} (hP : P ∈ Matrix.transportPolytope a b) :
    gwMatrixDecomp A B P =
      (Matrix.hadamard A A *ᵥ a) ⬝ᵥ a + (Matrix.hadamard B B *ᵥ b) ⬝ᵥ b -
        2 * ⟪A * P * B, P⟫_ℝ := by
  rw [gwMatrixDecomp_def, gwMarginals_eq_of_mem_transportPolytope A B hP]

/-- For a balanced coupling `P ∈ Π_{a, b}` and symmetric `B` (`Bᵀ = B`), `gwQuadEnergy A B P`
simplifies to `⟨A^{⊙ 2} a, a⟩ + ⟨B^{⊙ 2} b, b⟩ - 2 ⟨A P B, P⟩`. -/
theorem gwQuadEnergy_eq_of_mem_transportPolytope (A : Matrix ι ι ℝ) {B : Matrix κ κ ℝ}
    (hB : Bᵀ = B) {a : ι → ℝ} {b : κ → ℝ} {P : Matrix ι κ ℝ}
    (hP : P ∈ Matrix.transportPolytope a b) :
    gwQuadEnergy A B P =
      (Matrix.hadamard A A *ᵥ a) ⬝ᵥ a + (Matrix.hadamard B B *ᵥ b) ⬝ᵥ b -
        2 * ⟪A * P * B, P⟫_ℝ := by
  rw [gwQuadEnergy_eq_gwMatrixDecomp A hB P, gwMatrixDecomp_eq_of_mem_transportPolytope A B hP]

end GromovWassersteinDecomposition

/-! ### 2. Unbalanced Low-Rank Gromov–Wasserstein (ULGW) and Reparameterization -/

section UnbalancedLowRankGW

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Balanced Low-Rank Gromov–Wasserstein value
`LGW_r((a, A), (b, B)) = inf_{P ∈ Π_{a, b}(r)} 𝒬_{A, B}(P)`. -/
def lowRankGW (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (ρ : Type*) [Fintype ρ] : ℝ :=
  sInf (gwQuadEnergy A B '' lowRankBalancedSet a b ρ)

theorem lowRankGW_def (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (ρ : Type*) [Fintype ρ] :
    lowRankGW A B a b ρ = sInf (gwQuadEnergy A B '' lowRankBalancedSet a b ρ) := (rfl)

/-- Nonnegativity, `BddBelow`, and nonemptiness guard for `lowRankGW`. -/
theorem bddBelow_lowRankGW (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) (ρ : Type*) [Fintype ρ]
    [Nonempty ρ] {a : ι → ℝ} {b : κ → ℝ} (ha : IsNonnegVec a) (ha1 : ∑ i, a i = 1)
    (hb : IsNonnegVec b) (hb1 : ∑ j, b j = 1) :
    (∀ P ∈ lowRankBalancedSet a b ρ, 0 ≤ gwQuadEnergy A B P) ∧
      BddBelow (gwQuadEnergy A B '' lowRankBalancedSet a b ρ) ∧
      (gwQuadEnergy A B '' lowRankBalancedSet a b ρ).Nonempty ∧
      0 ≤ lowRankGW A B a b ρ := by
  have hnn : ∀ P ∈ lowRankBalancedSet a b ρ, 0 ≤ gwQuadEnergy A B P := fun P hP ↦
    gwQuadEnergy_nonneg A B
      (mem_transportPolytope_iff.mp (lowRankBalancedSet_subset_transportPolytope a b hP)).1
  have hbdd : BddBelow (gwQuadEnergy A B '' lowRankBalancedSet a b ρ) :=
    ⟨0, fun _ ⟨P, hP, h⟩ ↦ h ▸ hnn P hP⟩
  have hne : (gwQuadEnergy A B '' lowRankBalancedSet a b ρ).Nonempty :=
    (nonempty_lowRankBalancedSet ha ha1 hb hb1).image _
  have hge : 0 ≤ lowRankGW A B a b ρ := by
    rw [lowRankGW_def]
    exact le_csInf hne fun _ ⟨P, hP, h⟩ ↦ h ▸ hnn P hP
  exact ⟨hnn, hbdd, hne, hge⟩

/-- Primal Unbalanced Gromov–Wasserstein objective
`𝒬_{A, B}(P) + τ₁ KL(P 1_m | a) + τ₂ KL(Pᵀ 1_n | b)`. -/
def ugwObj (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) (a : ι → ℝ) (b : κ → ℝ) (τ₁ τ₂ : ℝ)
    (P : Matrix ι κ ℝ) : ℝ :=
  gwQuadEnergy A B P + τ₁ * klDivVec P.rowSum a + τ₂ * klDivVec P.colSum b

theorem ugwObj_def (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) (a : ι → ℝ) (b : κ → ℝ) (τ₁ τ₂ : ℝ)
    (P : Matrix ι κ ℝ) :
    ugwObj A B a b τ₁ τ₂ P =
      gwQuadEnergy A B P + τ₁ * klDivVec P.rowSum a + τ₂ * klDivVec P.colSum b := (rfl)

/-- Primal Unbalanced Low-Rank Gromov–Wasserstein value over `{P | rk₊(P) ≤ r}`. -/
def ulgwPrimal (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) (a : ι → ℝ) (b : κ → ℝ) (τ₁ τ₂ : ℝ)
    (ρ : Type*) [Fintype ρ] : ℝ :=
  sInf (ugwObj A B a b τ₁ τ₂ '' {P | HasNonnegRankLe ρ P})

theorem ulgwPrimal_def (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) (a : ι → ℝ) (b : κ → ℝ) (τ₁ τ₂ : ℝ)
    (ρ : Type*) [Fintype ρ] :
    ulgwPrimal A B a b τ₁ τ₂ ρ = sInf (ugwObj A B a b τ₁ τ₂ '' {P | HasNonnegRankLe ρ P}) := (rfl)

section FactoredULGW

variable {ρ : Type*} [Fintype ρ]

/-- Factored Gromov–Wasserstein quadratic energy on `(Q, R, g) ∈ Π_r`:
`⟨A^{⊙ 2} Q 1_r, Q 1_r⟩ + ⟨B^{⊙ 2} R 1_r, R 1_r⟩ - 2 ⟨A Q diag(1 / g) Rᵀ B, Q diag(1 / g) Rᵀ⟩`. -/
def gwFactoredEnergy (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) : ℝ :=
  (Matrix.hadamard A A *ᵥ Q.rowSum) ⬝ᵥ Q.rowSum +
    (Matrix.hadamard B B *ᵥ R.rowSum) ⬝ᵥ R.rowSum -
    2 * ⟪A * factoredCoupling Q R g * B, factoredCoupling Q R g⟫_ℝ

theorem gwFactoredEnergy_def (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) :
    gwFactoredEnergy A B Q R g =
      (Matrix.hadamard A A *ᵥ Q.rowSum) ⬝ᵥ Q.rowSum +
        (Matrix.hadamard B B *ᵥ R.rowSum) ⬝ᵥ R.rowSum -
        2 * ⟪A * factoredCoupling Q R g * B, factoredCoupling Q R g⟫_ℝ := (rfl)

/-- For `(Q, R, g) ∈ Π_r`, `gwMatrixDecomp A B (factoredCoupling Q R g)` equals
`gwFactoredEnergy A B Q R g`. -/
theorem gwMatrixDecomp_factoredCoupling_eq_gwFactoredEnergy (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    {Q : Matrix ι ρ ℝ} {R : Matrix κ ρ ℝ} {g : ρ → ℝ} (hζ : (Q, R, g) ∈ lowRankFactorSet ι κ ρ) :
    gwMatrixDecomp A B (factoredCoupling Q R g) = gwFactoredEnergy A B Q R g := by
  simp only [gwMatrixDecomp_def, gwFactoredEnergy_def, rowSum_factoredCoupling hζ,
    colSum_factoredCoupling hζ]

/-- For `(Q, R, g) ∈ Π_r` and symmetric `B` (`Bᵀ = B`), the 4-way Gromov–Wasserstein energy at
`P = Q diag(1 / g) Rᵀ` equals `gwFactoredEnergy A B Q R g`. -/
theorem gwQuadEnergy_factoredCoupling_eq_gwFactoredEnergy (A : Matrix ι ι ℝ) {B : Matrix κ κ ℝ}
    (hB : Bᵀ = B) {Q : Matrix ι ρ ℝ} {R : Matrix κ ρ ℝ} {g : ρ → ℝ}
    (hζ : (Q, R, g) ∈ lowRankFactorSet ι κ ρ) :
    gwQuadEnergy A B (factoredCoupling Q R g) = gwFactoredEnergy A B Q R g := by
  rw [gwQuadEnergy_eq_gwMatrixDecomp A hB,
    gwMatrixDecomp_factoredCoupling_eq_gwFactoredEnergy A B hζ]

/-- Factored Unbalanced Low-Rank Gromov–Wasserstein objective on `Π_r`:
`gwFactoredEnergy A B Q R g + τ₁ KL(Q 1_r | a) + τ₂ KL(R 1_r | b)`. -/
def ulgwFactoredObj (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) (a : ι → ℝ) (b : κ → ℝ) (τ₁ τ₂ : ℝ)
    (ζ : Matrix ι ρ ℝ × Matrix κ ρ ℝ × (ρ → ℝ)) : ℝ :=
  gwFactoredEnergy A B ζ.1 ζ.2.1 ζ.2.2 + marginalPenalty τ₁ τ₂ a b ζ.1 ζ.2.1

theorem ulgwFactoredObj_def (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (τ₁ τ₂ : ℝ) (ζ : Matrix ι ρ ℝ × Matrix κ ρ ℝ × (ρ → ℝ)) :
    ulgwFactoredObj A B a b τ₁ τ₂ ζ =
      gwFactoredEnergy A B ζ.1 ζ.2.1 ζ.2.2 + marginalPenalty τ₁ τ₂ a b ζ.1 ζ.2.1 := (rfl)

/-- For `(Q, R, g) ∈ Π_r` and symmetric `B` (`Bᵀ = B`), the primal UGW objective at
`P = Q diag(1 / g) Rᵀ` equals the factored ULGW objective at `(Q, R, g)`. -/
theorem ugwObj_factoredCoupling_eq_ulgwFactoredObj (A : Matrix ι ι ℝ) {B : Matrix κ κ ℝ}
    (hB : Bᵀ = B) (a : ι → ℝ) (b : κ → ℝ) (τ₁ τ₂ : ℝ)
    {Q : Matrix ι ρ ℝ} {R : Matrix κ ρ ℝ} {g : ρ → ℝ}
    (hζ : (Q, R, g) ∈ lowRankFactorSet ι κ ρ) :
    ugwObj A B a b τ₁ τ₂ (factoredCoupling Q R g) = ulgwFactoredObj A B a b τ₁ τ₂ (Q, R, g) := by
  simp only [ugwObj_def, ulgwFactoredObj_def, marginalPenalty_def, klPenalty_def,
    gwQuadEnergy_factoredCoupling_eq_gwFactoredEnergy A hB hζ,
    rowSum_factoredCoupling hζ, colSum_factoredCoupling hζ, add_assoc]

/-- When `Bᵀ = B`, the image of `{P | rk₊(P) ≤ r}` under `ugwObj` coincides with the image of
`Π_r` under `ulgwFactoredObj`. -/
theorem image_ugwObj_hasNonnegRankLe_eq_image_ulgwFactoredObj (A : Matrix ι ι ℝ) {B : Matrix κ κ ℝ}
    (hB : Bᵀ = B) (a : ι → ℝ) (b : κ → ℝ) (τ₁ τ₂ : ℝ) :
    ugwObj A B a b τ₁ τ₂ '' {P | HasNonnegRankLe ρ P} =
      ulgwFactoredObj A B a b τ₁ τ₂ '' lowRankFactorSet ι κ ρ := by
  ext v
  simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.exists]
  constructor
  · rintro ⟨P, hP, rfl⟩
    rcases (hasNonnegRankLe_iff_exists_mem_lowRankFactorSet P).mp hP with ⟨Q, R, g, hζ, rfl⟩
    exact ⟨Q, R, g, hζ, (ugwObj_factoredCoupling_eq_ulgwFactoredObj A hB a b τ₁ τ₂ hζ).symm⟩
  · rintro ⟨Q, R, g, hζ, rfl⟩
    refine ⟨factoredCoupling Q R g, ?_,
      ugwObj_factoredCoupling_eq_ulgwFactoredObj A hB a b τ₁ τ₂ hζ⟩
    rw [hasNonnegRankLe_iff_exists_mem_lowRankFactorSet]
    exact ⟨Q, R, g, hζ, rfl⟩

end FactoredULGW

/-- Factored Unbalanced Low-Rank Gromov–Wasserstein value over `(Q, R, g) ∈ Π_r`. -/
def ulgwReformulated (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) (a : ι → ℝ) (b : κ → ℝ) (τ₁ τ₂ : ℝ)
    (ρ : Type*) [Fintype ρ] : ℝ :=
  sInf (ulgwFactoredObj A B a b τ₁ τ₂ '' lowRankFactorSet ι κ ρ)

theorem ulgwReformulated_def (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (τ₁ τ₂ : ℝ) (ρ : Type*) [Fintype ρ] :
    ulgwReformulated A B a b τ₁ τ₂ ρ =
      sInf (ulgwFactoredObj A B a b τ₁ τ₂ '' lowRankFactorSet ι κ ρ) := (rfl)

/-- **Reparameterization Theorem for ULGW**:
When `Bᵀ = B`, the primal ULGW value over `{P | rk₊(P) ≤ r}` equals the factored ULGW value
over `(Q, R, g) ∈ Π_r`. -/
theorem ulgwPrimal_eq_ulgwReformulated (A : Matrix ι ι ℝ) {B : Matrix κ κ ℝ} (hB : Bᵀ = B)
    (a : ι → ℝ) (b : κ → ℝ) (τ₁ τ₂ : ℝ) (ρ : Type*) [Fintype ρ] :
    ulgwPrimal A B a b τ₁ τ₂ ρ = ulgwReformulated A B a b τ₁ τ₂ ρ := by
  rw [ulgwPrimal_def, ulgwReformulated_def,
    image_ugwObj_hasNonnegRankLe_eq_image_ulgwFactoredObj A hB]

/-- Nonnegativity and bounded-below guard for `ugwObj`, `ulgwPrimal`, and `ulgwReformulated`. -/
theorem bddBelow_ulgw (ρ : Type*) [Fintype ρ] (A : Matrix ι ι ℝ) {B : Matrix κ κ ℝ} (hB : Bᵀ = B)
    {a : ι → ℝ} {b : κ → ℝ} (ha : IsPosVec a) (hb : IsPosVec b)
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) :
    (∀ P, IsNonnegMat P → 0 ≤ ugwObj A B a b τ₁ τ₂ P) ∧
      BddBelow (ulgwFactoredObj A B a b τ₁ τ₂ '' lowRankFactorSet ι κ ρ) ∧
      (ulgwFactoredObj A B a b τ₁ τ₂ '' lowRankFactorSet ι κ ρ).Nonempty ∧
      0 ≤ ulgwReformulated A B a b τ₁ τ₂ ρ := by
  have hnn : ∀ P, IsNonnegMat P → 0 ≤ ugwObj A B a b τ₁ τ₂ P := fun P hP ↦ by
    rw [ugwObj_def]
    exact add_nonneg
      (add_nonneg (gwQuadEnergy_nonneg A B hP)
        (mul_nonneg hτ₁ (klDivVec_nonneg (isNonnegVec_rowSum hP) ha)))
      (mul_nonneg hτ₂ (klDivVec_nonneg (isNonnegVec_colSum hP) hb))
  have hbdd : BddBelow (ulgwFactoredObj A B a b τ₁ τ₂ '' lowRankFactorSet ι κ ρ) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨⟨Q, R, g⟩, hζ, rfl⟩
    rw [← ugwObj_factoredCoupling_eq_ulgwFactoredObj A hB a b τ₁ τ₂ hζ]
    rcases mem_lowRankFactorSet_iff.mp hζ with ⟨hQ, hR, hg, _, _⟩
    exact hnn _ (isNonnegMat_factoredCoupling hQ hR hg)
  have hne : (ulgwFactoredObj A B a b τ₁ τ₂ '' lowRankFactorSet ι κ ρ).Nonempty :=
    ⟨_, ⟨(0, 0, 0), mem_lowRankFactorSet_iff.mpr
      ⟨isNonnegMat_iff.mpr fun _ _ ↦ le_rfl, isNonnegMat_iff.mpr fun _ _ ↦ le_rfl,
        isNonnegVec_iff.mpr fun _ ↦ le_rfl,
        by funext _; simp [Matrix.colSum_apply],
        by funext _; simp [Matrix.colSum_apply]⟩, rfl⟩⟩
  have hge : 0 ≤ ulgwReformulated A B a b τ₁ τ₂ ρ := by
    rw [ulgwReformulated_def]
    refine le_csInf hne ?_
    rintro _ ⟨⟨Q, R, g⟩, hζ, rfl⟩
    rw [← ugwObj_factoredCoupling_eq_ulgwFactoredObj A hB a b τ₁ τ₂ hζ]
    rcases mem_lowRankFactorSet_iff.mp hζ with ⟨hQ, hR, hg, _, _⟩
    exact hnn _ (isNonnegMat_factoredCoupling hQ hR hg)
  exact ⟨hnn, hbdd, hne, hge⟩

end UnbalancedLowRankGW

end Papers.arxiv_2305_19727
