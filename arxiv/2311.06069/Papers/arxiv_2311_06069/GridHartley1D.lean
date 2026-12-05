module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérémy Briant, Paul Mycek, Mayeul
   Destouches, Olivier Goux, Serge Gratton, Selime Gürol, Ehouarn Simon, Anthony T. Weaver, "A
   filtered multilevel Monte Carlo method for estimating the expectation of cell-centered
   discretized random fields", arXiv:2311.06069, https://arxiv.org/abs/2311.06069, DOI:
   https://doi.org/10.1615/Int.J.UncertaintyQuantification.2025057754. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_06069.WeightedSpaces
public import PaperLib.LinearAlgebra.Matrix.Hartley
public import Mathlib.Data.Matrix.Block

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 1D Uniform Grid Transfer, $\mathbb{P}^0$ Spaces, and Cell-Centered Hartley Analysis

Uniform 1D cell-centered Gram matrices `uniformGramMatrix`, two-level and multi-level piecewise
constant grid transfer operators, $\mathbb{P}^0$ cell spaces on $[0, 1)$, cell-centered Hartley
vectors, damping coefficients, and coupling block matrices for Briant et al. (`arXiv:2311.06069`).

## Main declarations
- **Gram & transfer**: `uniformGramMatrix`, `uniformGramFactor`, `instFactPosDefUniformGramMatrix`,
  `gridProlongation1D`, `gridRestriction1D`, `gridProlongation1D_gram_preserving`,
  `norm_matrixCLM_gridProlongation1D`, `composedGridProlongation1D`, `composedGridRestriction1D`.
- **$\mathbb{P}^0$ spaces**: `uniformCell1D`, `piecewiseConstSpace1D`, `piecewiseConstEval`,
  `linearIndependent_uniformCell1D_indicator`, `piecewiseConstEval_prolongation`,
  `piecewiseConstSpace1D_le_refined`.
- **Hartley & coupling**: `cellHartleyVector`, `hartleyDampingCoeff`, `hartleyBlockCoupling`,
  `rowDiagPair`, `finTwoMulEquivSum`, `rowDiagPair_submatrix_diagonal`,
  `rowDiagPair_transpose_mul_diagonal_mul_eq_fromBlocks`, `prolong_mul_cellHartleyMatrix`,
  `restrict_mul_cellHartleyMatrix`.

## Source correspondence
- `{body-final,appendices}.tex`:
  - Sec. 2.5: `uniformCell1D`, `piecewiseConstSpace1D`,
    `piecewiseConstEval`, `piecewiseConstEval_mem_piecewiseConstSpace1D`,
    `linearIndependent_uniformCell1D_indicator`, `piecewiseConstSpace1D_le_refined`,
    `composedGridProlongation1D`, `composedGridRestriction1D`,
    `composedGridProlongation1D_gram_preserving`, `composedGridRestriction1D_gram_preserving`,
    `composedGridRestriction1D_mul_composedGridProlongation1D`.
  - Sec. 3.2: `uniformGramMatrix`, `uniformGramFactor`,
    `uniformGramFactor_mul_transpose`, `posDef_uniformGramMatrix`,
    `instFactPosDefUniformGramMatrix`, `gridProlongation1D`, `gridRestriction1D`,
    `gridRestriction1D_mul_gridProlongation1D`, `gridProlongation1D_gram_preserving`,
    `weightedVecNormSq_gridProlongation1D`, `norm_matrixCLM_gridProlongation1D`,
    `piecewiseConstEval_prolongation`.
  - Sec. 3.3, App. B–C: `cellHartleyVector`,
    `cellHartleyMatrix_mul_uniformGramMatrix_mul_transpose`, `hartleyDampingCoeff`,
    `cellHartleyMatrix_transpose_mul_uniformGramMatrix_mul`, `hartleyDampingCoeff_strictAnti`,
    `neg_one_lt_hartleyDampingCoeff`, `hartleyDampingCoeff_add_self`,
    `hartleyDampingCoeff_sq_add_add_sq`, `gridProlongation1D_mulVec_cellHartleyVector`,
    `gridRestriction1D_mulVec_cellHartleyVector_lower`, `hartleyBlockCoupling`,
    `gridRestriction1D_mulVec_cellHartleyVector_upper`, `rowDiagPair`,
    `prolong_mul_cellHartleyMatrix`, `restrict_mul_cellHartleyMatrix`,
    `transpose_cellHartleyMatrix_mul_prolong`, `transpose_cellHartleyMatrix_mul_restrict`.
  - Sec. 3.4: `hartleyDampingCoeff_sub_self`,
    `hartleyDampingCoeff_self_sub`, `hartleyDampingCoeff_two_mul_sub`, `lowerHalfIdx`,
    `upperHalfIdx`, `finTwoMulEquivSum`, `rowDiagPair_mul_diagonal_mul_transpose`,
    `rowDiagPair_submatrix_diagonal`, `rowDiagPair_transpose_mul_diagonal_mul_eq_fromBlocks`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2311_06069

open scoped Matrix

/-! ### 1D Uniform Grid Transfer Operators and $\mathbb{P}^0$ Injection -/

section UniformGrid1D

/-- Uniform cell-centered Gram matrix $\mathbf{W}_n = n^{-1} \mathbf{I}_n$ on `Fin n`. -/
noncomputable def uniformGramMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (n : ℝ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)
theorem uniformGramMatrix_def (n : ℕ) :
    uniformGramMatrix n = (n : ℝ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := rfl
@[simp, grind =] theorem uniformGramMatrix_apply (n : ℕ) (i j : Fin n) :
    uniformGramMatrix n i j = if i = j then (n : ℝ)⁻¹ else 0 := by
  rw [uniformGramMatrix_def, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]; split_ifs <;> simp
/-- Symmetric square-root Gram factor $\mathbf{V}_n = (\sqrt{n})^{-1} \mathbf{I}_n$. -/
noncomputable def uniformGramFactor (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (Real.sqrt n)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)
/-- Factorization $\mathbf{V}_n \mathbf{V}_n^\top = \mathbf{W}_n$ for `uniformGramMatrix`. -/
theorem uniformGramFactor_mul_transpose (n : ℕ) :
    uniformGramFactor n * (uniformGramFactor n)ᵀ = uniformGramMatrix n := by
  rw [uniformGramFactor, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, smul_smul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n),
    uniformGramMatrix_def]
/-- Positive definiteness of `uniformGramMatrix n` whenever `n ≠ 0`. -/
theorem posDef_uniformGramMatrix (n : ℕ) [NeZero n] : (uniformGramMatrix n).PosDef :=
  Matrix.PosDef.one.smul (inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n)))
/-- Typeclass instance witnessing `Fact (uniformGramMatrix n).PosDef` for `n ≠ 0`. -/
instance instFactPosDefUniformGramMatrix (n : ℕ) [NeZero n] : Fact (uniformGramMatrix n).PosDef :=
  ⟨posDef_uniformGramMatrix n⟩

/-- Piecewise-constant 1D prolongation $\mathbf{P} \in \mathbb{R}^{2 n_0 \times n_0}$ sending
coarse cell `j` to fine cells `2j` and `2j + 1`. -/
def gridProlongation1D (n₀ : ℕ) : Matrix (Fin (2 * n₀)) (Fin n₀) ℝ :=
  Matrix.of fun (i : Fin (2 * n₀)) (j : Fin n₀) ↦ if (i : ℕ) / 2 = (j : ℕ) then 1 else 0
@[simp, grind =] theorem gridProlongation1D_apply (n₀ : ℕ) (i : Fin (2 * n₀)) (j : Fin n₀) :
    gridProlongation1D n₀ i j = if (i : ℕ) / 2 = (j : ℕ) then 1 else 0 := rfl
/-- 1D restriction operator $\mathbf{R} = \mathbf{P}^\top \in \mathbb{R}^{n_0 \times 2 n_0}$. -/
def gridRestriction1D (n₀ : ℕ) : Matrix (Fin n₀) (Fin (2 * n₀)) ℝ := (gridProlongation1D n₀)ᵀ
@[simp, grind =] theorem gridRestriction1D_apply (n₀ : ℕ) (j : Fin n₀) (i : Fin (2 * n₀)) :
    gridRestriction1D n₀ j i = if (i : ℕ) / 2 = (j : ℕ) then 1 else 0 := rfl
theorem transpose_gridProlongation1D (n₀ : ℕ) : (gridProlongation1D n₀)ᵀ = gridRestriction1D n₀ :=
  rfl
theorem transpose_gridRestriction1D (n₀ : ℕ) : (gridRestriction1D n₀)ᵀ = gridProlongation1D n₀ :=
  Matrix.transpose_transpose _
theorem gridProlongation1D_apply_even (n₀ : ℕ) (j k : Fin n₀) :
    gridProlongation1D n₀ ⟨2 * j.1, by omega⟩ k = if j = k then 1 else 0 := by
  simp only [gridProlongation1D_apply, show (2 * j.1) / 2 = j.1 by omega, Fin.ext_iff]
theorem gridProlongation1D_apply_odd (n₀ : ℕ) (j k : Fin n₀) :
    gridProlongation1D n₀ ⟨2 * j.1 + 1, by omega⟩ k = if j = k then 1 else 0 := by
  simp only [gridProlongation1D_apply, show (2 * j.1 + 1) / 2 = j.1 by omega, Fin.ext_iff]
theorem gridProlongation1D_mulVec (n₀ : ℕ) (x : Fin n₀ → ℝ) (i : Fin (2 * n₀)) :
    (gridProlongation1D n₀ *ᵥ x) i = x ⟨i.1 / 2, by omega⟩ := by
  rw [Matrix.mulVec, dotProduct]
  have hite (j : Fin n₀) : gridProlongation1D n₀ i j * x j =
      if (⟨i.1 / 2, by omega⟩ : Fin n₀) = j then x j else 0 := by
    rw [gridProlongation1D_apply]; split_ifs with h1 h2 h2 <;> first
      | exact one_mul _ | exact False.elim (h2 (Fin.ext h1))
      | exact False.elim (h1 (congrArg Fin.val h2)) | exact zero_mul _
  simp_rw [hite]; simp [Finset.sum_ite_eq]
/-- Pairing consecutive even and odd indices in a finite sum over `Fin (2 * n₀)`. -/
theorem sum_fin_two_mul_eq {α : Type*} [AddCommMonoid α] {n₀ : ℕ} (f : Fin (2 * n₀) → α) :
    ∑ i : Fin (2 * n₀), f i =
      ∑ k : Fin n₀, (f ⟨2 * k.1, by omega⟩ + f ⟨2 * k.1 + 1, by omega⟩) := by
  let e : Fin n₀ × Fin 2 ≃ Fin (2 * n₀) :=
    ⟨fun ⟨k, b⟩ ↦ ⟨2 * k.1 + b.1, by omega⟩,
      fun i ↦ (⟨i.1 / 2, by omega⟩, ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩),
      fun ⟨k, b⟩ ↦ by ext <;> dsimp <;> omega, fun i ↦ by ext; dsimp; omega⟩
  rw [(Fintype.sum_equiv e (fun p ↦ f (e p)) f (fun _ ↦ rfl)).symm, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Fin.sum_univ_two]; rfl
theorem gridRestriction1D_mulVec (n₀ : ℕ) (y : Fin (2 * n₀) → ℝ) (j : Fin n₀) :
    (gridRestriction1D n₀ *ᵥ y) j = y ⟨2 * j.1, by omega⟩ + y ⟨2 * j.1 + 1, by omega⟩ := by
  rw [Matrix.mulVec, dotProduct, sum_fin_two_mul_eq, Finset.sum_add_distrib]
  have h0 (k : Fin n₀) : (2 * k.1) / 2 = k.1 := by omega
  have h1 (k : Fin n₀) : (2 * k.1 + 1) / 2 = k.1 := by omega
  simp only [gridRestriction1D_apply, h0, h1, ← Fin.ext_iff, ite_mul, zero_mul, one_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
/-- Orthogonality of 1D grid transfer: $\mathbf{R} \mathbf{P} = 2 \mathbf{I}_{n_0}$. -/
theorem gridRestriction1D_mul_gridProlongation1D (n₀ : ℕ) :
    gridRestriction1D n₀ * gridProlongation1D n₀ = (2 : ℝ) • (1 : Matrix (Fin n₀) (Fin n₀) ℝ) := by
  ext j k; rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  change (gridRestriction1D n₀ *ᵥ (fun i ↦ gridProlongation1D n₀ i k)) j = _
  rw [gridRestriction1D_mulVec, gridProlongation1D_apply_even, gridProlongation1D_apply_odd]
  split_ifs <;> ring
/-- Gram preservation: $\mathbf{P}^\top \mathbf{W}_{2 n_0} \mathbf{P} = \mathbf{W}_{n_0}$. -/
theorem gridProlongation1D_gram_preserving (n₀ : ℕ) :
    (gridProlongation1D n₀)ᵀ * uniformGramMatrix (2 * n₀) * gridProlongation1D n₀ =
      uniformGramMatrix n₀ := by
  rcases Nat.eq_zero_or_pos n₀ with rfl | hn₀
  · ext i; exact i.elim0
  · have hn₀' : (n₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₀.ne'
    rw [transpose_gridProlongation1D, uniformGramMatrix_def, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, gridRestriction1D_mul_gridProlongation1D, smul_smul, uniformGramMatrix_def]
    congr 1; push_cast; field_simp [hn₀']
/-- Squared norm preservation for `gridProlongation1D` under `uniformGramMatrix`. -/
theorem weightedVecNormSq_gridProlongation1D (n₀ : ℕ) (x : Fin n₀ → ℝ) :
    weightedVecNormSq (uniformGramMatrix (2 * n₀)) (gridProlongation1D n₀ *ᵥ x) =
      weightedVecNormSq (uniformGramMatrix n₀) x := by
  rw [weightedVecNormSq_mulVec_eq, gridProlongation1D_gram_preserving]
/-- Hilbert-space norm preservation of `gridProlongation1D` as a `WeightedVec.matrixCLM`. -/
theorem norm_matrixCLM_gridProlongation1D (n₀ : ℕ) [NeZero n₀]
    (u : WeightedVec (uniformGramMatrix n₀)) :
    ‖WeightedVec.matrixCLM (W₀ := uniformGramMatrix n₀)
        (W₁ := uniformGramMatrix (2 * n₀)) (gridProlongation1D n₀) u‖ = ‖u‖ :=
  WeightedVec.norm_matrixCLM_eq_of_transpose_mul_mul (gridProlongation1D_gram_preserving n₀) u

/-- Recursive multi-level prolongation operator across `k` dyadic refinement steps from `n₀`. -/
def composedGridProlongation1D (n₀ : ℕ) : (k : ℕ) → Matrix (Fin (2 ^ k * n₀)) (Fin n₀) ℝ
  | 0 => (Matrix.reindex (Fin.castOrderIso (show n₀ = 2 ^ 0 * n₀ by ring)).toEquiv (Equiv.refl _)) 1
  | k + 1 =>
      (Matrix.reindex (Fin.castOrderIso (show 2 * (2 ^ k * n₀) = 2 ^ (k + 1) * n₀ by
        ring)).toEquiv (Equiv.refl _))
        (gridProlongation1D (2 ^ k * n₀) * composedGridProlongation1D n₀ k)
/-- Recursive multi-level restriction operator $(\mathbf{P}_0^k)^\top$. -/
def composedGridRestriction1D (n₀ k : ℕ) : Matrix (Fin n₀) (Fin (2 ^ k * n₀)) ℝ :=
  (composedGridProlongation1D n₀ k)ᵀ
theorem composedGridRestriction1D_def (n₀ k : ℕ) :
    composedGridRestriction1D n₀ k = (composedGridProlongation1D n₀ k)ᵀ := rfl
/-- Weighted Gram preservation:
$(\mathbf{P}_0^k)^\top \mathbf{W}_{2^k n_0} \mathbf{P}_0^k = \mathbf{W}_{n_0}$. -/
theorem composedGridProlongation1D_gram_preserving (n₀ k : ℕ) :
    (composedGridProlongation1D n₀ k)ᵀ * uniformGramMatrix (2 ^ k * n₀) *
        composedGridProlongation1D n₀ k = uniformGramMatrix n₀ := by
  have hcast : ∀ {a b : ℕ} (hab : a = b) (M : Matrix (Fin a) (Fin n₀) ℝ),
      (Matrix.reindex (Fin.castOrderIso hab).toEquiv (Equiv.refl _) M)ᵀ * uniformGramMatrix b *
        Matrix.reindex (Fin.castOrderIso hab).toEquiv (Equiv.refl _) M =
          Mᵀ * uniformGramMatrix a * M := by
    intro a b hab M; subst hab
    rw [show (Fin.castOrderIso rfl).toEquiv = Equiv.refl _ from Equiv.ext fun _ ↦ rfl]; rfl
  induction k with
  | zero => rw [composedGridProlongation1D, hcast (show n₀ = 2 ^ 0 * n₀ by ring)]; simp
  | succ k ih =>
      rw [composedGridProlongation1D, hcast (show 2 * (2 ^ k * n₀) = 2 ^ (k + 1) * n₀ by ring),
        Matrix.transpose_mul]
      calc _ = (composedGridProlongation1D n₀ k)ᵀ * ((gridProlongation1D (2 ^ k * n₀))ᵀ *
              uniformGramMatrix (2 * (2 ^ k * n₀)) * gridProlongation1D (2 ^ k * n₀)) *
              composedGridProlongation1D n₀ k := by simp only [Matrix.mul_assoc]
        _ = uniformGramMatrix n₀ := by rw [gridProlongation1D_gram_preserving, ih]
/-- Composed transfer orthogonality: $\mathbf{R}_k^0 \mathbf{P}_0^k = 2^k \mathbf{I}$. -/
theorem composedGridRestriction1D_mul_composedGridProlongation1D (n₀ k : ℕ) :
    composedGridRestriction1D n₀ k * composedGridProlongation1D n₀ k =
      (2 ^ k : ℝ) • (1 : Matrix (Fin n₀) (Fin n₀) ℝ) := by
  rcases Nat.eq_zero_or_pos n₀ with rfl | hn₀
  · ext i; exact i.elim0
  · have hgram := congrArg (fun M ↦ ((2 ^ k * n₀ : ℕ) : ℝ) • M)
      (composedGridProlongation1D_gram_preserving n₀ k)
    rw [uniformGramMatrix_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul,
      mul_inv_cancel₀ (by positivity), one_smul, uniformGramMatrix_def, smul_smul,
      ← composedGridRestriction1D_def] at hgram
    refine hgram.trans ?_; congr 1; push_cast; field_simp [Nat.cast_ne_zero.mpr hn₀.ne']
/-- Weighted Gram preservation for composed restriction:
$\mathbf{R}_k^0 \mathbf{W}_{2^k n_0} (\mathbf{R}_k^0)^\top = \mathbf{W}_{n_0}$. -/
theorem composedGridRestriction1D_gram_preserving (n₀ k : ℕ) :
    composedGridRestriction1D n₀ k * uniformGramMatrix (2 ^ k * n₀) *
        (composedGridRestriction1D n₀ k)ᵀ = uniformGramMatrix n₀ := by
  rw [composedGridRestriction1D_def, Matrix.transpose_transpose]
  exact composedGridProlongation1D_gram_preserving n₀ k

/-- Cell $T_{n, i} = [i / n, (i + 1) / n)$ of the uniform 1D tessellation of $[0, 1)$. -/
noncomputable def uniformCell1D (n : ℕ) (i : Fin n) : Set ℝ :=
  Set.Ico ((i : ℝ) / (n : ℝ)) (((i : ℝ) + 1) / (n : ℝ))
theorem uniformCell1D_def (n : ℕ) (i : Fin n) :
    uniformCell1D n i = Set.Ico ((i : ℝ) / (n : ℝ)) (((i : ℝ) + 1) / (n : ℝ)) := rfl
theorem uniformCell1D_pairwise_disjoint (n : ℕ) :
    Pairwise (fun i j ↦ Disjoint (uniformCell1D n i) (uniformCell1D n j)) := by
  intro i j hij; rw [Set.disjoint_left]; intro t hti htj
  have haux {a b : Fin n} (hab : a < b) (ha : t ∈ uniformCell1D n a) :
      t ∉ uniformCell1D n b := fun hb ↦ (lt_of_lt_of_le ha.2 (div_le_div_of_nonneg_right
    (by exact_mod_cast Nat.succ_le_of_lt (Fin.lt_def.mp hab)) (Nat.cast_nonneg n))).not_ge hb.1
  rcases lt_or_gt_of_ne hij with hlt | hlt; exacts [haux hlt hti htj, haux hlt htj hti]
theorem iUnion_uniformCell1D_eq_Ico {n : ℕ} (hn : 0 < n) :
    (⋃ i : Fin n, uniformCell1D n i) = Set.Ico (0 : ℝ) 1 := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  ext t; simp only [Set.mem_iUnion, uniformCell1D_def, Set.mem_Ico]
  refine ⟨fun ⟨i, hi₁, hi₂⟩ ↦ ⟨le_trans (by positivity) hi₁,
    lt_of_lt_of_le hi₂ ((div_le_one hnR).mpr (by exact_mod_cast Nat.succ_le_of_lt i.isLt))⟩,
    fun ⟨ht0, ht1⟩ ↦ ?_⟩
  have htn : 0 ≤ t * (n : ℝ) ∧ t * (n : ℝ) < (n : ℝ) :=
    ⟨mul_nonneg ht0 hnR.le, (mul_lt_iff_lt_one_left hnR).mpr ht1⟩
  exact ⟨⟨Nat.floor (t * (n : ℝ)), (Nat.floor_lt htn.1).mpr htn.2⟩,
    (div_le_iff₀ hnR).mpr (Nat.floor_le htn.1), (lt_div_iff₀ hnR).mpr (Nat.lt_floor_add_one _)⟩
theorem uniformCell1D_eq_union_two {n₀ : ℕ} (hn₀ : 0 < n₀) (j : Fin n₀) :
    uniformCell1D n₀ j = uniformCell1D (2 * n₀) ⟨2 * j.1, by omega⟩ ∪
      uniformCell1D (2 * n₀) ⟨2 * j.1 + 1, by omega⟩ := by
  have hn₀R : (n₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₀.ne'
  ext t; simp only [uniformCell1D_def, Set.mem_union, Set.mem_Ico, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_add, Nat.cast_one]
  rw [show (j : ℝ) / (n₀ : ℝ) = (2 * (j : ℝ)) / (2 * (n₀ : ℝ)) by field_simp [hn₀R],
    show ((j : ℝ) + 1) / (n₀ : ℝ) = ((2 * (j : ℝ) + 1) + 1) / (2 * (n₀ : ℝ)) by
      field_simp [hn₀R]; ring]
  refine ⟨fun ⟨ht1, ht2⟩ ↦ (lt_or_ge t ((2 * (j : ℝ) + 1) / (2 * (n₀ : ℝ)))).imp
    (fun h ↦ ⟨ht1, h⟩) (fun h ↦ ⟨h, ht2⟩), ?_⟩
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact ⟨h1, lt_of_lt_of_le h2 (div_le_div_of_nonneg_right (by linarith) (by positivity))⟩
  · exact ⟨le_trans (div_le_div_of_nonneg_right (by linarith) (by positivity)) h1, h2⟩
/-- Piecewise-constant space $\mathbb{P}^0_n$ spanned by cell indicators on $[0, 1)$. -/
noncomputable def piecewiseConstSpace1D (n : ℕ) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ (Set.range fun i : Fin n ↦ Set.indicator (uniformCell1D n i) (fun _ ↦ (1 : ℝ)))
/-- Evaluation of a piecewise-constant field $u(t) = \sum_i x_i \mathbf{1}_{T_{n,i}}(t)$. -/
noncomputable def piecewiseConstEval (n : ℕ) (x : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin n, x i * Set.indicator (uniformCell1D n i) (fun _ ↦ (1 : ℝ)) t
@[simp, grind =] theorem piecewiseConstEval_def (n : ℕ) (x : Fin n → ℝ) (t : ℝ) :
    piecewiseConstEval n x t =
      ∑ i : Fin n, x i * Set.indicator (uniformCell1D n i) (fun _ ↦ (1 : ℝ)) t := rfl
/-- Any evaluated piecewise-constant vector belongs to `piecewiseConstSpace1D n`. -/
theorem piecewiseConstEval_mem_piecewiseConstSpace1D (n : ℕ) (x : Fin n → ℝ) :
    piecewiseConstEval n x ∈ piecewiseConstSpace1D n := by
  rw [show piecewiseConstEval n x =
      ∑ i : Fin n, x i • Set.indicator (uniformCell1D n i) (fun _ ↦ (1 : ℝ)) from by
    ext t; simp only [piecewiseConstEval_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
/-- Linear independence of the cell indicator basis of `piecewiseConstSpace1D n` (`0 < n`). -/
theorem linearIndependent_uniformCell1D_indicator {n : ℕ} (hn : 0 < n) :
    LinearIndependent ℝ (fun i : Fin n ↦ Set.indicator (uniformCell1D n i) (fun _ ↦ (1 : ℝ))) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
  have hm : ((i : ℝ) + 1 / 2) / (n : ℝ) ∈ uniformCell1D n i :=
    ⟨div_le_div_of_nonneg_right (by linarith) hnR.le, div_lt_div_of_pos_right (by linarith) hnR⟩
  have h0 := congrFun hc (((i : ℝ) + 1 / 2) / (n : ℝ))
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
  rw [Finset.sum_eq_single i] at h0
  · rw [Set.indicator_of_mem hm, mul_one] at h0; exact h0
  · intro j _ hji; rw [Set.indicator_of_notMem
      ((uniformCell1D_pairwise_disjoint n hji.symm).notMem_of_mem_left hm), mul_zero]
  · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))
/-- Prolongation induces $\mathbb{P}^0_{n_0} \hookrightarrow \mathbb{P}^0_{2n_0}$. -/
theorem piecewiseConstEval_prolongation (n₀ : ℕ) (x : Fin n₀ → ℝ) (t : ℝ) :
    piecewiseConstEval (2 * n₀) (gridProlongation1D n₀ *ᵥ x) t = piecewiseConstEval n₀ x t := by
  rcases Nat.eq_zero_or_pos n₀ with rfl | hn₀
  · simp [piecewiseConstEval_def]
  · rw [piecewiseConstEval_def, piecewiseConstEval_def, sum_fin_two_mul_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hdisj : Disjoint (uniformCell1D (2 * n₀) ⟨2 * j.1, by omega⟩)
        (uniformCell1D (2 * n₀) ⟨2 * j.1 + 1, by omega⟩) :=
      uniformCell1D_pairwise_disjoint (2 * n₀) (by simp [Fin.ext_iff])
    have h20 : (gridProlongation1D n₀ *ᵥ x) ⟨2 * j.1, by omega⟩ = x j := by
      rw [gridProlongation1D_mulVec]; congr 1; exact Fin.ext (by dsimp; omega)
    have h21 : (gridProlongation1D n₀ *ᵥ x) ⟨2 * j.1 + 1, by omega⟩ = x j := by
      rw [gridProlongation1D_mulVec]; congr 1; exact Fin.ext (by dsimp; omega)
    rw [h20, h21, ← mul_add, uniformCell1D_eq_union_two hn₀ j,
      Set.indicator_union_of_disjoint hdisj]
/-- Nestedness: `piecewiseConstSpace1D n₀ ≤ piecewiseConstSpace1D (2 * n₀)`. -/
theorem piecewiseConstSpace1D_le_refined (n₀ : ℕ) :
    piecewiseConstSpace1D n₀ ≤ piecewiseConstSpace1D (2 * n₀) := by
  rw [piecewiseConstSpace1D, Submodule.span_le]; rintro _ ⟨j, rfl⟩
  let eⱼ : Fin n₀ → ℝ := Pi.single j 1
  have heq : Set.indicator (uniformCell1D n₀ j) (fun _ ↦ (1 : ℝ)) = piecewiseConstEval n₀ eⱼ := by
    ext t; simp [piecewiseConstEval_def, eⱼ, Pi.single_apply]
  change Set.indicator (uniformCell1D n₀ j) (fun _ ↦ (1 : ℝ)) ∈ piecewiseConstSpace1D (2 * n₀)
  rw [heq, show piecewiseConstEval n₀ eⱼ =
      piecewiseConstEval (2 * n₀) (gridProlongation1D n₀ *ᵥ eⱼ) from
    funext fun t ↦ (piecewiseConstEval_prolongation n₀ eⱼ t).symm]
  exact piecewiseConstEval_mem_piecewiseConstSpace1D (2 * n₀) _

end UniformGrid1D

/-! ### Cell-Centered Hartley Basis, Damping Coefficients, and Block Coupling -/

section HartleyTransfer

/-- The `k`-th cell-centered Hartley basis vector (column `k` of `Matrix.cellHartleyMatrix n`). -/
noncomputable def cellHartleyVector (n : ℕ) (k : Fin n) : Fin n → ℝ :=
  fun j ↦ Matrix.cellHartleyMatrix n j k
theorem cellHartleyVector_def (n : ℕ) (k : Fin n) :
    cellHartleyVector n k = fun j ↦ Matrix.cellHartleyMatrix n j k := rfl
@[simp, grind =] theorem cellHartleyVector_apply (n : ℕ) (k j : Fin n) :
    cellHartleyVector n k j = Real.cos ((2 * (j : ℝ) + 1) * (k : ℝ) * Real.pi / (n : ℝ)) +
      Real.sin ((2 * (j : ℝ) + 1) * (k : ℝ) * Real.pi / (n : ℝ)) :=
  Matrix.cellHartleyMatrix_apply n j k
/-- Weighted row orthogonality: $\mathbf{H}_n \mathbf{W}_n \mathbf{H}_n^\top = \mathbf{I}_n$. -/
theorem cellHartleyMatrix_mul_uniformGramMatrix_mul_transpose (n : ℕ) [NeZero n] :
    Matrix.cellHartleyMatrix n * uniformGramMatrix n * (Matrix.cellHartleyMatrix n)ᵀ = 1 := by
  rw [uniformGramMatrix_def, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.cellHartleyMatrix_mul_transpose, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n)), one_smul]
/-- Weighted column orthogonality: $\mathbf{H}_n^\top \mathbf{W}_n \mathbf{H}_n = \mathbf{I}_n$. -/
theorem cellHartleyMatrix_transpose_mul_uniformGramMatrix_mul (n : ℕ) [NeZero n] :
    (Matrix.cellHartleyMatrix n)ᵀ * uniformGramMatrix n * Matrix.cellHartleyMatrix n = 1 := by
  rw [uniformGramMatrix_def, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.cellHartleyMatrix_transpose_mul, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n)), one_smul]

/-- Hartley transfer damping coefficient $c_k = \cos(k \pi / (2 n_0))$. -/
noncomputable def hartleyDampingCoeff (n₀ k : ℕ) : ℝ :=
  Real.cos ((k : ℝ) * Real.pi / (2 * (n₀ : ℝ)))
theorem hartleyDampingCoeff_def (n₀ k : ℕ) :
    hartleyDampingCoeff n₀ k = Real.cos ((k : ℝ) * Real.pi / (2 * (n₀ : ℝ))) := rfl
@[simp] theorem hartleyDampingCoeff_zero (n₀ : ℕ) : hartleyDampingCoeff n₀ 0 = 1 := by
  simp [hartleyDampingCoeff_def]
@[simp] theorem hartleyDampingCoeff_self {n₀ : ℕ} (hn₀ : 0 < n₀) :
    hartleyDampingCoeff n₀ n₀ = 0 := by
  rw [hartleyDampingCoeff_def, show (n₀ : ℝ) * Real.pi / (2 * (n₀ : ℝ)) = Real.pi / 2 by
    field_simp [Nat.cast_ne_zero.mpr hn₀.ne'], Real.cos_pi_div_two]
theorem abs_hartleyDampingCoeff_le_one (n₀ k : ℕ) : |hartleyDampingCoeff n₀ k| ≤ 1 :=
  Real.abs_cos_le_one _
/-- Strict decreasing monotonicity of $k \mapsto c_k$ on $\{0, \dots, 2 n_0\}$. -/
theorem hartleyDampingCoeff_strictAnti {n₀ : ℕ} (hn₀ : 0 < n₀) :
    StrictAntiOn (fun k : ℕ ↦ hartleyDampingCoeff n₀ k) {k : ℕ | k ≤ 2 * n₀} := by
  have hn₀R : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr hn₀
  intro k₁ hk₁ k₂ hk₂ hlt
  have hIcc : ∀ k ≤ 2 * n₀, (k : ℝ) * Real.pi / (2 * (n₀ : ℝ)) ∈ Set.Icc 0 Real.pi := fun k hk ↦
    ⟨by positivity, (div_le_iff₀ (by positivity)).mpr
      ((mul_le_mul_of_nonneg_right (show (k : ℝ) ≤ 2 * (n₀ : ℝ) by exact_mod_cast hk)
        Real.pi_pos.le).trans_eq (mul_comm _ _))⟩
  exact Real.strictAntiOn_cos (hIcc k₁ hk₁) (hIcc k₂ hk₂) (div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hlt) Real.pi_pos) (by positivity))
/-- Strict lower bound $-1 < c_k$ for $k < 2 n_0$. -/
theorem neg_one_lt_hartleyDampingCoeff {n₀ k : ℕ} (hn₀ : 0 < n₀) (hk : k < 2 * n₀) :
    -1 < hartleyDampingCoeff n₀ k := by
  have hn₀R : (n₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₀.ne'
  rw [← show hartleyDampingCoeff n₀ (2 * n₀) = -1 by
    rw [hartleyDampingCoeff_def, Nat.cast_mul, Nat.cast_ofNat,
      show 2 * (n₀ : ℝ) * Real.pi / (2 * (n₀ : ℝ)) = Real.pi by field_simp [hn₀R], Real.cos_pi]]
  exact hartleyDampingCoeff_strictAnti hn₀ hk.le (le_refl (2 * n₀)) hk
/-- Half-period shift identity $c_{n_0 + k} = -\sin(k \pi / (2 n_0))$ for `0 < n₀`. -/
theorem hartleyDampingCoeff_add_self {n₀ : ℕ} (hn₀ : 0 < n₀) (k : ℕ) :
    hartleyDampingCoeff n₀ (n₀ + k) = -Real.sin ((k : ℝ) * Real.pi / (2 * (n₀ : ℝ))) := by
  rw [hartleyDampingCoeff_def, Nat.cast_add, show ((n₀ : ℝ) + (k : ℝ)) * Real.pi / (2 * (n₀ : ℝ)) =
      (k : ℝ) * Real.pi / (2 * (n₀ : ℝ)) + Real.pi / 2 by
    field_simp [Nat.cast_ne_zero.mpr hn₀.ne']; ring, Real.cos_add_pi_div_two]
/-- Period-shift sign flip $c_{k - n_0} = -c_{n_0 + k}$ for `0 < n₀` and `n₀ ≤ k`. -/
theorem hartleyDampingCoeff_sub_self {n₀ k : ℕ} (hn₀ : 0 < n₀) (hk : n₀ ≤ k) :
    hartleyDampingCoeff n₀ (k - n₀) = -hartleyDampingCoeff n₀ (n₀ + k) := by
  have hn₀R : (n₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₀.ne'
  rw [hartleyDampingCoeff_def, hartleyDampingCoeff_def, Nat.cast_sub hk, Nat.cast_add,
    show ((n₀ : ℝ) + (k : ℝ)) * Real.pi / (2 * (n₀ : ℝ)) =
      ((k : ℝ) - (n₀ : ℝ)) * Real.pi / (2 * (n₀ : ℝ)) + Real.pi by
      field_simp [hn₀R]; ring, Real.cos_add_pi, neg_neg]
/-- Complementary index identity $c_{n_0 - k} = -c_{n_0 + k}$ for `0 < n₀` and `k ≤ n₀`. -/
theorem hartleyDampingCoeff_self_sub {n₀ k : ℕ} (hn₀ : 0 < n₀) (hk : k ≤ n₀) :
    hartleyDampingCoeff n₀ (n₀ - k) = -hartleyDampingCoeff n₀ (n₀ + k) := by
  rw [hartleyDampingCoeff_add_self hn₀, neg_neg, hartleyDampingCoeff_def, Nat.cast_sub hk,
    show ((n₀ : ℝ) - (k : ℝ)) * Real.pi / (2 * (n₀ : ℝ)) = Real.pi / 2 -
      (k : ℝ) * Real.pi / (2 * (n₀ : ℝ)) by field_simp [Nat.cast_ne_zero.mpr hn₀.ne'],
    Real.cos_pi_div_two_sub]
/-- Reflection sign flip $c_{2 n_0 - k} = -c_k$ for `0 < n₀` and `k ≤ 2 * n₀`. -/
theorem hartleyDampingCoeff_two_mul_sub {n₀ k : ℕ} (hn₀ : 0 < n₀) (hk : k ≤ 2 * n₀) :
    hartleyDampingCoeff n₀ (2 * n₀ - k) = -hartleyDampingCoeff n₀ k := by
  rw [hartleyDampingCoeff_def, hartleyDampingCoeff_def, Nat.cast_sub hk, Nat.cast_mul,
    Nat.cast_ofNat, show (2 * (n₀ : ℝ) - (k : ℝ)) * Real.pi / (2 * (n₀ : ℝ)) = Real.pi -
      (k : ℝ) * Real.pi / (2 * (n₀ : ℝ)) by field_simp [Nat.cast_ne_zero.mpr hn₀.ne'],
    Real.cos_pi_sub]
/-- Pythagorean complementarity $c_k^2 + c_{n_0 + k}^2 = 1$ for `0 < n₀`. -/
theorem hartleyDampingCoeff_sq_add_add_sq {n₀ : ℕ} (hn₀ : 0 < n₀) (k : ℕ) :
    hartleyDampingCoeff n₀ k ^ 2 + hartleyDampingCoeff n₀ (n₀ + k) ^ 2 = 1 := by
  rw [hartleyDampingCoeff_add_self hn₀, neg_sq, hartleyDampingCoeff_def, Real.cos_sq_add_sin_sq]

/-- Prolongation on Hartley vectors:
$\mathbf{P} \mathbf{h}_k^0 = c_k \mathbf{h}_k^1 - c_{n_0 + k} \mathbf{h}_{n_0 + k}^1$. -/
theorem gridProlongation1D_mulVec_cellHartleyVector {n₀ : ℕ} (hn₀ : 0 < n₀) (k : Fin n₀) :
    gridProlongation1D n₀ *ᵥ cellHartleyVector n₀ k =
      hartleyDampingCoeff n₀ k.1 • cellHartleyVector (2 * n₀) ⟨k.1, by omega⟩ -
        hartleyDampingCoeff n₀ (n₀ + k.1) • cellHartleyVector (2 * n₀) ⟨n₀ + k.1, by omega⟩ := by
  have hn₀R : (n₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₀.ne'
  ext i; rw [gridProlongation1D_mulVec, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul, cellHartleyVector_apply, cellHartleyVector_apply, cellHartleyVector_apply]
  set j : ℕ := i.1 / 2; set δ : ℝ := (k : ℝ) * Real.pi / (2 * (n₀ : ℝ))
  set θ : ℝ := (2 * (i : ℝ) + 1) * (k : ℝ) * Real.pi / ((2 * n₀ : ℕ) : ℝ)
  have hs := hartleyDampingCoeff_add_self hn₀ k.1
  rcases Nat.even_or_odd' i.1 with ⟨m, hm | hm⟩
  · have hiR : (i : ℝ) = 2 * (j : ℝ) := by exact_mod_cast (by dsimp [j]; omega : i.1 = 2 * j)
    rw [show (2 * (j : ℝ) + 1) * (k : ℝ) * Real.pi / (n₀ : ℝ) = θ + δ by
        simp only [θ, δ, hiR, Nat.cast_mul, Nat.cast_ofNat]; field_simp [hn₀R]; ring,
      Real.cos_add, Real.sin_add]
    rw [show (2 * (i : ℝ) + 1) * ((n₀ + k.1 : ℕ) : ℝ) * Real.pi / ((2 * n₀ : ℕ) : ℝ) =
        θ + Real.pi / 2 + (j : ℕ) * (2 * Real.pi) by
        simp only [θ, hiR, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; field_simp [hn₀R]; ring,
      Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi, Real.cos_add_pi_div_two,
      Real.sin_add_pi_div_two, hs, hartleyDampingCoeff_def]; ring
  · have hiR : (i : ℝ) = 2 * (j : ℝ) + 1 := by
      exact_mod_cast (by dsimp [j]; omega : i.1 = 2 * j + 1)
    rw [show (2 * (j : ℝ) + 1) * (k : ℝ) * Real.pi / (n₀ : ℝ) = θ - δ by
        simp only [θ, δ, hiR, Nat.cast_mul, Nat.cast_ofNat]; field_simp [hn₀R]; ring,
      Real.cos_sub, Real.sin_sub]
    rw [show (2 * (i : ℝ) + 1) * ((n₀ + k.1 : ℕ) : ℝ) * Real.pi / ((2 * n₀ : ℕ) : ℝ) =
        θ + Real.pi / 2 + Real.pi + (j : ℕ) * (2 * Real.pi) by
        simp only [θ, hiR, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; field_simp [hn₀R]; ring,
      Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi, Real.cos_add_pi, Real.sin_add_pi,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, hs, hartleyDampingCoeff_def]; ring
private lemma gridRestriction1D_mulVec_cellHartleyVector_general {n₀ : ℕ} (hn₀ : 0 < n₀)
    (m : Fin (2 * n₀)) (j : Fin n₀) :
    (gridRestriction1D n₀ *ᵥ cellHartleyVector (2 * n₀) m) j =
      2 * hartleyDampingCoeff n₀ m.1 *
        (Real.cos ((2 * (j : ℝ) + 1) * (m : ℝ) * Real.pi / (n₀ : ℝ)) +
          Real.sin ((2 * (j : ℝ) + 1) * (m : ℝ) * Real.pi / (n₀ : ℝ))) := by
  have hn₀R : (n₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₀.ne'
  rw [gridRestriction1D_mulVec, cellHartleyVector_apply, cellHartleyVector_apply,
    hartleyDampingCoeff_def]
  set γ : ℝ := (2 * (j : ℝ) + 1) * (m : ℝ) * Real.pi / (n₀ : ℝ)
  set δ : ℝ := (m : ℝ) * Real.pi / (2 * (n₀ : ℝ))
  have h1 : (2 * ((⟨2 * j.1, by omega⟩ : Fin (2 * n₀)) : ℝ) + 1) * (m : ℝ) * Real.pi /
      ((2 * n₀ : ℕ) : ℝ) = γ - δ := by
    simp only [γ, δ, Nat.cast_mul, Nat.cast_ofNat]; field_simp [hn₀R]; ring
  have h2 : (2 * ((⟨2 * j.1 + 1, by omega⟩ : Fin (2 * n₀)) : ℝ) + 1) * (m : ℝ) * Real.pi /
      ((2 * n₀ : ℕ) : ℝ) = γ + δ := by
    simp only [γ, δ, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]; field_simp [hn₀R]
  rw [h1, h2, Real.cos_sub, Real.cos_add, Real.sin_sub, Real.sin_add]; ring
/-- Lower-frequency restriction: $\mathbf{R} \mathbf{h}_k^1 = 2 c_k \mathbf{h}_k^0$. -/
theorem gridRestriction1D_mulVec_cellHartleyVector_lower {n₀ : ℕ} (hn₀ : 0 < n₀) (k : Fin n₀) :
    gridRestriction1D n₀ *ᵥ cellHartleyVector (2 * n₀) ⟨k.1, by omega⟩ =
      (2 * hartleyDampingCoeff n₀ k.1) • cellHartleyVector n₀ k := by
  ext j; rw [gridRestriction1D_mulVec_cellHartleyVector_general hn₀, Pi.smul_apply, smul_eq_mul,
    cellHartleyVector_apply]
/-- Upper-frequency restriction: $\mathbf{R}\mathbf{h}_{n_0+k}^1 = -2 c_{n_0+k}\mathbf{h}_k^0$. -/
theorem gridRestriction1D_mulVec_cellHartleyVector_upper {n₀ : ℕ} (hn₀ : 0 < n₀) (k : Fin n₀) :
    gridRestriction1D n₀ *ᵥ cellHartleyVector (2 * n₀) ⟨n₀ + k.1, by omega⟩ =
      (-2 * hartleyDampingCoeff n₀ (n₀ + k.1)) • cellHartleyVector n₀ k := by
  ext j; rw [gridRestriction1D_mulVec_cellHartleyVector_general hn₀, Pi.smul_apply, smul_eq_mul,
    cellHartleyVector_apply, show (2 * (j : ℝ) + 1) * ((⟨n₀ + k.1, by omega⟩ : Fin (2 * n₀)) : ℝ) *
      Real.pi / (n₀ : ℝ) = (2 * (j : ℝ) + 1) * (k : ℝ) * Real.pi / (n₀ : ℝ) + Real.pi +
        (j : ℕ) * (2 * Real.pi) by
      simp only [Nat.cast_add]; field_simp [Nat.cast_ne_zero.mpr hn₀.ne']; ring,
    Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi, Real.cos_add_pi, Real.sin_add_pi]
  ring

/-- Horizontal pair of diagonal matrices $[\mathrm{Diag}(d_1), \mathrm{Diag}(d_2)]$. -/
def rowDiagPair (n₀ : ℕ) (d₁ d₂ : Fin n₀ → ℝ) : Matrix (Fin n₀) (Fin (2 * n₀)) ℝ :=
  Matrix.of fun (i : Fin n₀) (j : Fin (2 * n₀)) ↦
    if (j : ℕ) = i.1 then d₁ i else if (j : ℕ) = n₀ + i.1 then d₂ i else 0
@[simp, grind =] theorem rowDiagPair_apply (n₀ : ℕ) (d₁ d₂ : Fin n₀ → ℝ)
    (i : Fin n₀) (j : Fin (2 * n₀)) : rowDiagPair n₀ d₁ d₂ i j =
      if (j : ℕ) = i.1 then d₁ i else if (j : ℕ) = n₀ + i.1 then d₂ i else 0 := rfl
theorem rowDiagPair_apply_lower (n₀ : ℕ) (d₁ d₂ : Fin n₀ → ℝ) (i k : Fin n₀) :
    rowDiagPair n₀ d₁ d₂ i ⟨k.1, by omega⟩ = if k = i then d₁ i else 0 := by
  rw [rowDiagPair_apply]; have hne : k.1 ≠ n₀ + i.1 := by omega
  simp only [hne, ↓reduceIte, Fin.ext_iff]
theorem rowDiagPair_apply_upper (n₀ : ℕ) (d₁ d₂ : Fin n₀ → ℝ) (i k : Fin n₀) :
    rowDiagPair n₀ d₁ d₂ i ⟨n₀ + k.1, by omega⟩ = if k = i then d₂ i else 0 := by
  rw [rowDiagPair_apply]; have hne : n₀ + k.1 ≠ i.1 := by omega
  simp only [hne, ↓reduceIte, Nat.add_left_cancel_iff, Fin.ext_iff]
/-- Lower-half index embedding `Fin n₀ ↪ Fin (2 * n₀)`. -/
def lowerHalfIdx (n₀ : ℕ) : Fin n₀ ↪ Fin (2 * n₀) :=
  ⟨fun i ↦ ⟨i.1, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
/-- Upper-half index embedding `Fin n₀ ↪ Fin (2 * n₀)`. -/
def upperHalfIdx (n₀ : ℕ) : Fin n₀ ↪ Fin (2 * n₀) :=
  ⟨fun i ↦ ⟨n₀ + i.1, by omega⟩,
    fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
@[simp] theorem lowerHalfIdx_apply (n₀ : ℕ) (i : Fin n₀) :
    lowerHalfIdx n₀ i = ⟨i.1, by omega⟩ := rfl
@[simp] theorem upperHalfIdx_apply (n₀ : ℕ) (i : Fin n₀) :
    upperHalfIdx n₀ i = ⟨n₀ + i.1, by omega⟩ := rfl
/-- Block index equivalence `Fin (2 * n₀) ≃ Fin n₀ ⊕ Fin n₀`. -/
def finTwoMulEquivSum (n₀ : ℕ) : Fin (2 * n₀) ≃ Fin n₀ ⊕ Fin n₀ where
  toFun i := if h : (i : ℕ) < n₀ then Sum.inl ⟨i.1, h⟩ else Sum.inr ⟨i.1 - n₀, by omega⟩
  invFun := Sum.elim (fun i ↦ ⟨i.1, by omega⟩) (fun i ↦ ⟨n₀ + i.1, by omega⟩)
  left_inv i := by
    rcases i with ⟨i, hi⟩; dsimp
    split_ifs <;> simp only [Sum.elim_inl, Sum.elim_inr, Fin.ext_iff]; omega
  right_inv s := by
    rcases s with ⟨i, hi⟩ | ⟨i, hi⟩ <;> dsimp
    · simp [hi]
    · simp [show ¬ (n₀ + i < n₀) by omega]
/-- Splitting a finite sum over `Fin (2 * n₀)` into lower and upper halves `Fin n₀ ⊕ Fin n₀`. -/
theorem sum_fin_two_mul_split_eq {α : Type*} [AddCommMonoid α] {n₀ : ℕ} (f : Fin (2 * n₀) → α) :
    ∑ j : Fin (2 * n₀), f j = ∑ r : Fin n₀, (f ⟨r.1, by omega⟩ + f ⟨n₀ + r.1, by omega⟩) := by
  rw [(Fintype.sum_equiv (finTwoMulEquivSum n₀).symm
    (fun s ↦ f ((finTwoMulEquivSum n₀).symm s)) f (fun _ ↦ rfl)).symm, Fintype.sum_sum_type,
    ← Finset.sum_add_distrib]; rfl
/-- Diagonal contraction `rowDiagPair * diag μ * (rowDiagPair)ᵀ` yields a diagonal matrix. -/
theorem rowDiagPair_mul_diagonal_mul_transpose (n₀ : ℕ) (d₁ d₂ : Fin n₀ → ℝ)
    (μ : Fin (2 * n₀) → ℝ) :
    rowDiagPair n₀ d₁ d₂ * Matrix.diagonal μ * (rowDiagPair n₀ d₁ d₂)ᵀ = Matrix.diagonal
      fun k ↦ d₁ k ^ 2 * μ (lowerHalfIdx n₀ k) + d₂ k ^ 2 * μ (upperHalfIdx n₀ k) := by
  ext i k; rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.diagonal_apply, sum_fin_two_mul_split_eq]
  simp only [Matrix.diagonal_mul, Matrix.transpose_apply, rowDiagPair_apply_lower,
    rowDiagPair_apply_upper, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_add_distrib,
    lowerHalfIdx_apply, upperHalfIdx_apply]
  rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
  · by_cases hik : i = k <;> simp [hik]; ring
  all_goals first | (exact fun _ _ hr ↦ by simp [hr]) | exact fun hi ↦ False.elim (hi (by simp))
/-- Submatrix block extraction of `(rowDiagPair)ᵀ * diag lam₀ * rowDiagPair`. -/
theorem rowDiagPair_submatrix_diagonal (n₀ : ℕ) (d₁ d₂ lam₀ : Fin n₀ → ℝ)
    (e₁ e₂ : Fin n₀ ↪ Fin (2 * n₀)) (f₁ f₂ : Fin n₀ → ℝ)
    (h₁ : ∀ i j : Fin n₀, rowDiagPair n₀ d₁ d₂ j (e₁ i) = if i = j then f₁ j else 0)
    (h₂ : ∀ i j : Fin n₀, rowDiagPair n₀ d₁ d₂ j (e₂ i) = if i = j then f₂ j else 0) :
    ((rowDiagPair n₀ d₁ d₂)ᵀ * Matrix.diagonal lam₀ * rowDiagPair n₀ d₁ d₂).submatrix e₁ e₂ =
      Matrix.diagonal fun k ↦ f₁ k * f₂ k * lam₀ k := by
  ext i k; rw [Matrix.submatrix_apply, Matrix.mul_assoc, Matrix.mul_apply, Matrix.diagonal_apply]
  simp only [Matrix.transpose_apply, Matrix.diagonal_mul, mul_assoc, h₁, h₂]
  rw [Finset.sum_eq_single i]
  · rcases eq_or_ne i k with rfl | hik
    · simp only [↓reduceIte]; ring
    · simp [hik, hik.symm]
  · exact fun _ _ hji ↦ by simp [Ne.symm hji]
  · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))
/-- Block decomposition of `(rowDiagPair)ᵀ * diag lam₀ * rowDiagPair` under `finTwoMulEquivSum`. -/
theorem rowDiagPair_transpose_mul_diagonal_mul_eq_fromBlocks (n₀ : ℕ) (d₁ d₂ lam₀ : Fin n₀ → ℝ) :
    Matrix.reindex (finTwoMulEquivSum n₀) (finTwoMulEquivSum n₀)
        ((rowDiagPair n₀ d₁ d₂)ᵀ * Matrix.diagonal lam₀ * rowDiagPair n₀ d₁ d₂) =
      Matrix.fromBlocks (Matrix.diagonal fun k ↦ d₁ k ^ 2 * lam₀ k)
        (Matrix.diagonal fun k ↦ d₁ k * d₂ k * lam₀ k)
        (Matrix.diagonal fun k ↦ d₁ k * d₂ k * lam₀ k)
        (Matrix.diagonal fun k ↦ d₂ k ^ 2 * lam₀ k) := by
  have hl : ∀ i j, rowDiagPair n₀ d₁ d₂ j (lowerHalfIdx n₀ i) = if i = j then d₁ j else 0 :=
    fun i j ↦ by simp only [lowerHalfIdx_apply, rowDiagPair_apply_lower]
  have hu : ∀ i j, rowDiagPair n₀ d₁ d₂ j (upperHalfIdx n₀ i) = if i = j then d₂ j else 0 :=
    fun i j ↦ by simp only [upperHalfIdx_apply, rowDiagPair_apply_upper]
  set M := (rowDiagPair n₀ d₁ d₂)ᵀ * Matrix.diagonal lam₀ * rowDiagPair n₀ d₁ d₂
  ext s t; rcases s with i | i <;> rcases t with j | j
  · change M.submatrix (lowerHalfIdx n₀) (lowerHalfIdx n₀) i j = _
    rw [rowDiagPair_submatrix_diagonal n₀ d₁ d₂ lam₀ _ _ d₁ d₁ hl hl]; simp [sq]
  · change M.submatrix (lowerHalfIdx n₀) (upperHalfIdx n₀) i j = _
    rw [rowDiagPair_submatrix_diagonal n₀ d₁ d₂ lam₀ _ _ d₁ d₂ hl hu]; simp
  · change M.submatrix (upperHalfIdx n₀) (lowerHalfIdx n₀) i j = _
    rw [rowDiagPair_submatrix_diagonal n₀ d₁ d₂ lam₀ _ _ d₂ d₁ hu hl]; simp [mul_comm]
  · change M.submatrix (upperHalfIdx n₀) (upperHalfIdx n₀) i j = _
    rw [rowDiagPair_submatrix_diagonal n₀ d₁ d₂ lam₀ _ _ d₂ d₂ hu hu]; simp [sq]

/-- Hartley coupling matrix $\mathbf{C} = [\mathrm{Diag}(c_k), \mathrm{Diag}(-c_{n_0+k})]$. -/
noncomputable def hartleyBlockCoupling (n₀ : ℕ) : Matrix (Fin n₀) (Fin (2 * n₀)) ℝ :=
  rowDiagPair n₀ (fun k ↦ hartleyDampingCoeff n₀ k.1) (fun k ↦ -hartleyDampingCoeff n₀ (n₀ + k.1))
theorem hartleyBlockCoupling_def (n₀ : ℕ) :
    hartleyBlockCoupling n₀ = rowDiagPair n₀ (fun k ↦ hartleyDampingCoeff n₀ k.1)
      (fun k ↦ -hartleyDampingCoeff n₀ (n₀ + k.1)) := rfl
private lemma mul_rowDiagPair_transpose_col (n₀ : ℕ) (H : Matrix (Fin (2 * n₀)) (Fin (2 * n₀)) ℝ)
    (d₁ d₂ : Fin n₀ → ℝ) (i : Fin (2 * n₀)) (k : Fin n₀) :
    (H * (rowDiagPair n₀ d₁ d₂)ᵀ) i k =
      d₁ k * H i ⟨k.1, by omega⟩ + d₂ k * H i ⟨n₀ + k.1, by omega⟩ := by
  rw [Matrix.mul_apply, sum_fin_two_mul_split_eq]
  simp only [Matrix.transpose_apply, rowDiagPair_apply_lower, rowDiagPair_apply_upper,
    mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring
/-- Matrix identity $\mathbf{P} \mathbf{H}_0 = \mathbf{H}_1 \mathbf{C}^\top$. -/
theorem prolong_mul_cellHartleyMatrix (n₀ : ℕ) :
    gridProlongation1D n₀ * Matrix.cellHartleyMatrix n₀ =
      Matrix.cellHartleyMatrix (2 * n₀) * (hartleyBlockCoupling n₀)ᵀ := by
  rcases Nat.eq_zero_or_pos n₀ with rfl | hn₀
  · ext i; exact i.elim0
  · ext i k; change (gridProlongation1D n₀ *ᵥ cellHartleyVector n₀ k) i = _
    rw [gridProlongation1D_mulVec_cellHartleyVector hn₀ k, hartleyBlockCoupling_def,
      mul_rowDiagPair_transpose_col]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, cellHartleyVector_def]; ring
/-- Matrix identity $\mathbf{R} \mathbf{H}_1 = 2 \mathbf{H}_0 \mathbf{C}$. -/
theorem restrict_mul_cellHartleyMatrix (n₀ : ℕ) :
    gridRestriction1D n₀ * Matrix.cellHartleyMatrix (2 * n₀) =
      (2 : ℝ) • (Matrix.cellHartleyMatrix n₀ * hartleyBlockCoupling n₀) := by
  rcases Nat.eq_zero_or_pos n₀ with rfl | hn₀
  · ext i; exact i.elim0
  · ext j m; rw [Matrix.smul_apply, smul_eq_mul, hartleyBlockCoupling_def]
    change (gridRestriction1D n₀ *ᵥ cellHartleyVector (2 * n₀) m) j = _
    conv_rhs => rw [Matrix.mul_apply]
    rcases lt_or_ge (m : ℕ) n₀ with hm | hm
    · set k : Fin n₀ := ⟨m.1, hm⟩
      rw [show m = ⟨k.1, by omega⟩ from Fin.ext rfl,
        gridRestriction1D_mulVec_cellHartleyVector_lower hn₀ k, Pi.smul_apply, smul_eq_mul]
      simp only [rowDiagPair_apply_lower, cellHartleyVector_def, mul_ite, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring
    · set k : Fin n₀ := ⟨m.1 - n₀, by omega⟩
      rw [show m = ⟨n₀ + k.1, by omega⟩ from Fin.ext (by dsimp [k]; omega),
        gridRestriction1D_mulVec_cellHartleyVector_upper hn₀ k, Pi.smul_apply, smul_eq_mul]
      simp only [rowDiagPair_apply_upper, cellHartleyVector_def, mul_ite, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring
/-- Matrix identity $\mathbf{H}_1^\top \mathbf{P} = 2 \mathbf{C}^\top \mathbf{H}_0^\top$. -/
theorem transpose_cellHartleyMatrix_mul_prolong (n₀ : ℕ) :
    (Matrix.cellHartleyMatrix (2 * n₀))ᵀ * gridProlongation1D n₀ =
      (2 : ℝ) • ((hartleyBlockCoupling n₀)ᵀ * (Matrix.cellHartleyMatrix n₀)ᵀ) := by
  have h := congrArg Matrix.transpose (restrict_mul_cellHartleyMatrix n₀)
  simpa only [Matrix.transpose_mul, Matrix.transpose_smul, transpose_gridRestriction1D] using h
/-- Matrix identity $\mathbf{H}_0^\top \mathbf{R} = \mathbf{C} \mathbf{H}_1^\top$. -/
theorem transpose_cellHartleyMatrix_mul_restrict (n₀ : ℕ) :
    (Matrix.cellHartleyMatrix n₀)ᵀ * gridRestriction1D n₀ =
      hartleyBlockCoupling n₀ * (Matrix.cellHartleyMatrix (2 * n₀))ᵀ := by
  have h := congrArg Matrix.transpose (prolong_mul_cellHartleyMatrix n₀)
  simpa only [Matrix.transpose_mul, transpose_gridProlongation1D,
    Matrix.transpose_transpose] using h

end HartleyTransfer

end Papers.arxiv_2311_06069
