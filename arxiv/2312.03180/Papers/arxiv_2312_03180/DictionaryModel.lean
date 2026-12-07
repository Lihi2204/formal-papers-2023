module
/- Source paper attribution (adapted work):
Title: Image reconstructions using sparse dictionary representations and implicit, non-negative
mappings
Authors: Elizabeth Newman, Jack Michael Solomon, Matthias Chung
Source: arXiv:2312.03180 (v1), https://arxiv.org/abs/2312.03180
Copyright: Copyright (c) 2023 Elizabeth Newman, Jack Michael Solomon, Matthias Chung
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.Optimization.Conic.NonnegativeLeastSquares
public import PaperLib.Optimization.FirstOrder.GroupSparse

/-!
# Variational Inverse Problems, Sparse Dictionary Synthesis, and Patch Dictionary Learning

This module formalizes the mathematical models of Sections 1 and 2.2 of *Image reconstructions
using sparse dictionary representations and implicit, non-negative mappings* by Elizabeth Newman,
Jack Michael Solomon, and Matthias Chung (`arXiv:2312.03180v1`):

1. **Variational linear inverse problems and total variation regularization**: the regularized
   least-squares objective $\frac{1}{2}\|C y - b\|_2^2 + \mu \mathcal{R}(y)$ (`variationalObj`) and
   discrete $\ell^p$ gradient-norm regularizer $\mathcal{R}(y) = \|L y\|_p$ (`tvRegularizer`).
2. **Non-negative dictionary synthesis, overcompleteness, $\ell_0$ sparsity, and non-negative
   LASSO**: synthesis $y = G x$ (`dictSynthesize`), non-negativity preservation, non-uniqueness in
   the overcomplete regime $K > n$ (including on the positive orthant), support cardinality
   $\|x\|_0$ (`nnzVec`) and failure of positive homogeneity, $\ell_0$-constrained sparse
   reconstruction (`sparseReconFeasible`, `IsSparseReconOptimal`, `exists_isSparseReconOptimal`),
   and the non-negative LASSO relaxation (`nnLassoObj`, `IsNNLassoOptimal`, unconditional global
   minimizer attainment `exists_isNNLassoOptimal` for $\lambda > 0$, and exact KKT optimality
   conditions `isNNLassoOptimal_iff_kkt`).
3. **Reversible image patchification and Kronecker global dictionary factorization**: the reversible
   linear equivalence `patchify` partitioning an $(m_p p) \times (n_q q)$ image into $m_p n_q$
   column-vectorized $p \times q$ patches, the orthogonal pixel-reordering permutation matrix
   `patchPermMatrix`, and the global dictionary $G = P (I \otimes D)$ (`globalPatchDict`) satisfying
   $\mathrm{vec}(Y) = P\,\mathrm{vec}(D X) = G\,\mathrm{vec}(X)$ whenever
   $\mathrm{patchify}(Y) = D X$.
4. **Patch dictionary learning and two-block ADMM indicator splitting**: the box-constrained
   dictionary set `dictBoxSet`, non-negative coefficient matrix cone `nonnegMatrixSet`, non-negative
   sparse dictionary learning objective `dictLearnObj` (`IsDictLearnOptimal`), separate convexity
   in $D$ and $X$, joint non-convexity counterexample `not_convexOn_dictLearnObj_joint`, global
   minimizer attainment `exists_isDictLearnOptimal` for $\beta > 0$, extended-real indicator
   splitting `dictLearnAdmmObj` and exact equivalence `isDictLearnOptimal_iff_admm`, and concrete
   `Fin 2` witnesses.

## Main declarations

- Variational & TV models: `Papers.arxiv_2312_03180.variationalObj`,
  `Papers.arxiv_2312_03180.convexOn_variationalObj`,
  `Papers.arxiv_2312_03180.tvRegularizer`,
  `Papers.arxiv_2312_03180.convexOn_tvRegularizer`.
- Dictionary synthesis, $\ell_0$ count & non-negative LASSO:
  `Papers.arxiv_2312_03180.dictSynthesize`,
  `Papers.arxiv_2312_03180.dictSynthesize_mem_nonnegOrthant`,
  `Papers.arxiv_2312_03180.exists_ne_zero_dictSynthesize_eq_zero`,
  `Papers.arxiv_2312_03180.exists_nonnegOrthant_ne_dictSynthesize_eq_of_card_lt`,
  `Papers.arxiv_2312_03180.nnzVec`,
  `Papers.arxiv_2312_03180.nnzVec_smul_ne_abs_mul`,
  `Papers.arxiv_2312_03180.sparseReconFeasible`,
  `Papers.arxiv_2312_03180.IsSparseReconOptimal`,
  `Papers.arxiv_2312_03180.exists_isSparseReconOptimal`,
  `Papers.arxiv_2312_03180.nnLassoObj`,
  `Papers.arxiv_2312_03180.IsNNLassoOptimal`,
  `Papers.arxiv_2312_03180.exists_isNNLassoOptimal`,
  `Papers.arxiv_2312_03180.isNNLassoOptimal_iff_kkt`.
- Patchification & Kronecker dictionary:
  `Papers.arxiv_2312_03180.patchify`,
  `Papers.arxiv_2312_03180.patchVecEquiv`,
  `Papers.arxiv_2312_03180.patchPermMatrix`,
  `Papers.arxiv_2312_03180.patchPermMatrix_mulVec_vec_patchify`,
  `Papers.arxiv_2312_03180.globalPatchDict`,
  `Papers.arxiv_2312_03180.patchPermMatrix_mulVec_vec_mul`,
  `Papers.arxiv_2312_03180.vec_eq_globalPatchDict_mulVec_of_patchify_eq`.
- Dictionary learning & ADMM splitting:
  `Papers.arxiv_2312_03180.dictBoxSet`,
  `Papers.arxiv_2312_03180.isCompact_dictBoxSet`,
  `Papers.arxiv_2312_03180.nonnegMatrixSet`,
  `Papers.arxiv_2312_03180.dictLearnObj`,
  `Papers.arxiv_2312_03180.IsDictLearnOptimal`,
  `Papers.arxiv_2312_03180.convexOn_dictLearnObj_left`,
  `Papers.arxiv_2312_03180.convexOn_dictLearnObj_right`,
  `Papers.arxiv_2312_03180.not_convexOn_dictLearnObj_joint`,
  `Papers.arxiv_2312_03180.exists_isDictLearnOptimal`,
  `Papers.arxiv_2312_03180.charIndicator`,
  `Papers.arxiv_2312_03180.dictLearnRegBlock`,
  `Papers.arxiv_2312_03180.dictLearnFitBlock`,
  `Papers.arxiv_2312_03180.dictLearnAdmmObj`,
  `Papers.arxiv_2312_03180.isDictLearnOptimal_iff_admm`.

## Source correspondence

- Section 1:
  `variationalObj`, `variationalObj_zero_mu`, `convexOn_variationalObj`, `tvRegularizer`,
  `convexOn_tvRegularizer`.
- Section 1: `dictSynthesize`,
  `dictSynthesize_mem_nonnegOrthant`, `exists_ne_zero_dictSynthesize_eq_zero`,
  `exists_nonnegOrthant_ne_dictSynthesize_eq_of_card_lt`, `nnzVec`, `nnzVec_smul_ne_abs_mul`,
  `sparseReconFeasible`, `IsSparseReconOptimal`, `exists_isSparseReconOptimal`, `nnLassoObj`,
  `IsNNLassoOptimal`, `exists_isNNLassoOptimal`, `isNNLassoOptimal_iff_kkt`.
- Section 2.2 (Dictionary Learning, and the global-patch Kronecker
  relation $\mathrm{vec}(Y_i) = P\,\mathrm{vec}(D X_i) = P(I \otimes D)\,\mathrm{vec}(X_i)$ for
  $D \in \mathbb{R}_+^{pq \times s}$ and $X_i \in \mathbb{R}_+^{s \times r}$):
  `patchify`, `patchVecEquiv`, `patchPermMatrix`, `patchPermMatrix_mulVec_vec_patchify`,
  `globalPatchDict`, `patchPermMatrix_mulVec_vec_mul`,
  `vec_eq_globalPatchDict_mulVec_of_patchify_eq`, `globalPatchDict_nonneg`.
- Section 2.2 (Eq. (11), summing the
  columnwise $\ell_1$ penalty over all patch columns $j$):
  `dictBoxSet`, `isCompact_dictBoxSet`, `nonnegMatrixSet`, `dictLearnObj`, `IsDictLearnOptimal`,
  `convexOn_dictLearnObj_left`, `convexOn_dictLearnObj_right`, `not_convexOn_dictLearnObj_joint`,
  `exists_isDictLearnOptimal`, `charIndicator`, `dictLearnRegBlock`, `dictLearnFitBlock`,
  `dictLearnAdmmObj`, `isDictLearnOptimal_iff_admm`.

## Formalization Notes

None.
-/

public section

open scoped ENNReal Kronecker Matrix RealInnerProductSpace

namespace Papers.arxiv_2312_03180

private lemma convexOn_univ_primalObj {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) :
    ConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ n)) (NNLS.primalObj A b) :=
  (NNLS.strongConvexOn_primalObj_minSingularValSq A b).convexOn fun r ↦
    mul_nonneg (div_nonneg (NNLS.minSingularValSq_nonneg A) zero_le_two) (sq_nonneg r)

/-! ### 1. Variational inverse problem and total variation regularizer -/

section VariationalAndTV

variable {m n ℓ : Type*}

/-- Variational linear inverse problem objective
$\frac{1}{2}\|C y - b\|_2^2 + \mu\,\mathrm{reg}(y)$ on `EuclideanSpace ℝ n`. -/
noncomputable def variationalObj [Fintype m] [Fintype n] (C : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) (reg : EuclideanSpace ℝ n → ℝ) (μ : ℝ)
    (y : EuclideanSpace ℝ n) : ℝ :=
  NNLS.primalObj C b y + μ * reg y

lemma variationalObj_def [Fintype m] [Fintype n] (C : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) (reg : EuclideanSpace ℝ n → ℝ) (μ : ℝ)
    (y : EuclideanSpace ℝ n) :
    variationalObj C b reg μ y = NNLS.primalObj C b y + μ * reg y := by rfl

/-- At regularization weight $\mu = 0$, `variationalObj` reduces to the unregularized Gaussian
least-squares fidelity objective `NNLS.primalObj C b y`. -/
@[simp, grind =]
lemma variationalObj_zero_mu [Fintype m] [Fintype n] (C : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) (reg : EuclideanSpace ℝ n → ℝ) (y : EuclideanSpace ℝ n) :
    variationalObj C b reg 0 y = NNLS.primalObj C b y := by
  simp [variationalObj_def]

/-- Convexity of `variationalObj C b reg μ` on `Y` whenever `0 ≤ μ` and `reg` is convex on `Y`. -/
theorem convexOn_variationalObj [Fintype m] [Fintype n] (C : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) {reg : EuclideanSpace ℝ n → ℝ} {Y : Set (EuclideanSpace ℝ n)}
    {μ : ℝ} (hμ : 0 ≤ μ) (hreg : ConvexOn ℝ Y reg) :
    ConvexOn ℝ Y (variationalObj C b reg μ) := by
  have hfid := convexOn_univ_primalObj C b
  refine ⟨hreg.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h1 := hfid.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  have h2 := mul_le_mul_of_nonneg_left (hreg.2 hx hy ha hb hab) hμ
  simp only [variationalObj_def, smul_eq_mul] at h1 h2 ⊢
  linarith

/-- Discrete total variation / gradient $\ell^p$-norm regularizer
$\mathcal{R}(y) = \|L y\|_p$ on `EuclideanSpace ℝ n`. -/
noncomputable def tvRegularizer [Fintype ℓ] [Fintype n] (L : Matrix ℓ n ℝ) (p : ℝ≥0∞)
    (y : EuclideanSpace ℝ n) : ℝ :=
  ‖WithLp.toLp p (L *ᵥ y.ofLp)‖

lemma tvRegularizer_def [Fintype ℓ] [Fintype n] (L : Matrix ℓ n ℝ) (p : ℝ≥0∞)
    (y : EuclideanSpace ℝ n) :
    tvRegularizer L p y = ‖WithLp.toLp p (L *ᵥ y.ofLp)‖ := by rfl

@[simp, grind =]
lemma tvRegularizer_zero [Fintype ℓ] [Fintype n] (L : Matrix ℓ n ℝ) (p : ℝ≥0∞) :
    tvRegularizer L p 0 = 0 := by
  rw [tvRegularizer_def]
  simp only [WithLp.ofLp_zero, Matrix.mulVec_zero, WithLp.toLp_zero]
  rcases p.trichotomy with rfl | rfl | h
  · simp [PiLp.norm_eq_card]
  · simp
  · simp only [PiLp.norm_eq_sum h, WithLp.ofLp_zero, Pi.zero_apply, norm_zero,
      Real.zero_rpow h.ne', Finset.sum_const_zero, one_div]
    exact Real.zero_rpow (inv_pos.mpr h).ne'

/-- Non-negativity of `tvRegularizer L p y` for all $p \in [0, \infty]$. -/
lemma tvRegularizer_nonneg [Fintype ℓ] [Fintype n] (L : Matrix ℓ n ℝ) (p : ℝ≥0∞)
    (y : EuclideanSpace ℝ n) : 0 ≤ tvRegularizer L p y := by
  rw [tvRegularizer_def]
  rcases p.trichotomy with rfl | rfl | h
  · rw [PiLp.norm_eq_card]; positivity
  · rw [PiLp.norm_eq_ciSup]; exact Real.iSup_nonneg fun _ ↦ norm_nonneg _
  · rw [PiLp.norm_eq_sum h]
    exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _

/-- Positive homogeneity of `tvRegularizer` for $1 \le p$:
`tvRegularizer L p (c • y) = |c| * tvRegularizer L p y`. -/
theorem tvRegularizer_smul [Fintype ℓ] [Fintype n] (L : Matrix ℓ n ℝ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (c : ℝ) (y : EuclideanSpace ℝ n) :
    tvRegularizer L p (c • y) = |c| * tvRegularizer L p y := by
  rw [tvRegularizer_def, tvRegularizer_def]
  have hsc : WithLp.toLp p (L *ᵥ (c • y).ofLp) = c • WithLp.toLp p (L *ᵥ y.ofLp) := by
    ext i; simp [Matrix.mulVec_smul]
  rw [hsc, norm_smul, Real.norm_eq_abs]

/-- Convexity of `tvRegularizer L p` on any convex subset `Y` when $1 \le p$. -/
theorem convexOn_tvRegularizer [Fintype ℓ] [Fintype n] (L : Matrix ℓ n ℝ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {Y : Set (EuclideanSpace ℝ n)} (hY : Convex ℝ Y) :
    ConvexOn ℝ Y (tvRegularizer L p) := by
  refine ⟨hY, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [tvRegularizer_def, smul_eq_mul]
  have hlin : WithLp.toLp p (L *ᵥ (a • x + b • y).ofLp) =
      a • WithLp.toLp p (L *ᵥ x.ofLp) + b • WithLp.toLp p (L *ᵥ y.ofLp) := by
    ext i; simp [Matrix.mulVec_add, Matrix.mulVec_smul]
  rw [hlin]
  calc
    ‖a • WithLp.toLp p (L *ᵥ x.ofLp) + b • WithLp.toLp p (L *ᵥ y.ofLp)‖
        ≤ ‖a • WithLp.toLp p (L *ᵥ x.ofLp)‖ + ‖b • WithLp.toLp p (L *ᵥ y.ofLp)‖ :=
      norm_add_le _ _
    _ = a * ‖WithLp.toLp p (L *ᵥ x.ofLp)‖ + b * ‖WithLp.toLp p (L *ᵥ y.ofLp)‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]

end VariationalAndTV

/-! ### 2. Dictionary synthesis, overcompleteness, $\ell_0$ sparsity, and non-negative LASSO -/

section DictSynthesis

variable {n K : Type*} [Fintype K]

/-- Linear synthesis map $x \mapsto G x$ mapping dictionary coefficients
`x : EuclideanSpace ℝ K` to the reconstructed image vector `EuclideanSpace ℝ n`. -/
def dictSynthesize (G : Matrix n K ℝ) (x : EuclideanSpace ℝ K) : EuclideanSpace ℝ n :=
  WithLp.toLp 2 (G *ᵥ x.ofLp)

lemma dictSynthesize_def (G : Matrix n K ℝ) (x : EuclideanSpace ℝ K) :
    dictSynthesize G x = WithLp.toLp 2 (G *ᵥ x.ofLp) := by rfl

@[simp, grind =]
lemma dictSynthesize_apply (G : Matrix n K ℝ) (x : EuclideanSpace ℝ K) (i : n) :
    (dictSynthesize G x).ofLp i = (G *ᵥ x.ofLp) i := by rfl

@[simp, grind =]
lemma dictSynthesize_zero (G : Matrix n K ℝ) : dictSynthesize G 0 = 0 := by
  ext i; simp

/-- Additivity of `dictSynthesize`. -/
theorem dictSynthesize_add (G : Matrix n K ℝ) (x y : EuclideanSpace ℝ K) :
    dictSynthesize G (x + y) = dictSynthesize G x + dictSynthesize G y := by
  ext i; simp [Matrix.mulVec_add]

/-- Scalar homogeneity of `dictSynthesize`. -/
theorem dictSynthesize_smul (G : Matrix n K ℝ) (c : ℝ) (x : EuclideanSpace ℝ K) :
    dictSynthesize G (c • x) = c • dictSynthesize G x := by
  ext i; simp [Matrix.mulVec_smul]

/-- Entrywise non-negative dictionary atoms preserve the non-negative orthant: if $G \ge 0$ and
$x \ge 0$, then $G x \ge 0$. -/
theorem dictSynthesize_mem_nonnegOrthant {G : Matrix n K ℝ} {x : EuclideanSpace ℝ K}
    (hG : ∀ i k, 0 ≤ G i k) (hx : x ∈ ProperCone.nonnegOrthant K) :
    dictSynthesize G x ∈ ProperCone.nonnegOrthant n := by
  rw [ProperCone.mem_nonnegOrthant_iff] at hx ⊢
  exact fun i ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg (hG i k) (hx k)

/-- **Overcomplete kernel non-triviality**: when the number of dictionary atoms exceeds the image
dimension (`Fintype.card n < Fintype.card K`), `dictSynthesize G` has a non-zero null vector. -/
theorem exists_ne_zero_dictSynthesize_eq_zero [Fintype n] (G : Matrix n K ℝ)
    (hKn : Fintype.card n < Fintype.card K) :
    ∃ d : EuclideanSpace ℝ K, d ≠ 0 ∧ dictSynthesize G d = 0 := by
  classical
  have hnot_inj : ¬ Function.Injective G.toEuclideanLin := fun hinj ↦ by
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [finrank_euclideanSpace, finrank_euclideanSpace] at hle
    omega
  rw [injective_iff_map_eq_zero] at hnot_inj
  push Not at hnot_inj
  obtain ⟨d, hd0, hd_ne⟩ := hnot_inj
  exact ⟨d, hd_ne, hd0⟩

/-- **Overcomplete non-uniqueness on the non-negative orthant**: when
`Fintype.card n < Fintype.card K`, every strictly positive coefficient vector
`x : EuclideanSpace ℝ K` admits a distinct non-negative coefficient vector
`x' ∈ ProperCone.nonnegOrthant K` synthesizing the exact same image `G x' = G x`. -/
theorem exists_nonnegOrthant_ne_dictSynthesize_eq_of_card_lt [Fintype n] (G : Matrix n K ℝ)
    (hKn : Fintype.card n < Fintype.card K) {x : EuclideanSpace ℝ K} (hx : ∀ k, 0 < x k) :
    ∃ x' ∈ ProperCone.nonnegOrthant K, x' ≠ x ∧ dictSynthesize G x' = dictSynthesize G x := by
  obtain ⟨d, hd_ne, hd0⟩ := exists_ne_zero_dictSynthesize_eq_zero G hKn
  have hK_ne : Nonempty K := Fintype.card_pos_iff.mp (Nat.zero_le _ |>.trans_lt hKn)
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty fun k ↦ x k
  have hm_pos : 0 < m := (Finset.lt_inf'_iff _).mpr fun k _ ↦ hx k
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
  let t : ℝ := m / (2 * ‖d‖)
  have ht_pos : 0 < t := div_pos hm_pos (by positivity)
  refine ⟨x + t • d, ?_, fun heq ↦ ?_, ?_⟩
  · rw [ProperCone.mem_nonnegOrthant_iff]
    intro k
    have hmk : m ≤ x k := Finset.inf'_le (fun j ↦ x j) (Finset.mem_univ k)
    have hdk : |d k| ≤ ‖d‖ := PiLp.norm_apply_le d k
    have h1 : t * (-‖d‖) ≤ t * d k :=
      mul_le_mul_of_nonneg_left ((neg_le_neg hdk).trans (neg_abs_le (d k))) ht_pos.le
    have h2 : t * (-‖d‖) = -(m / 2) := by dsimp only [t]; field_simp [hd_pos.ne']
    simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    change 0 ≤ x k + t * d k
    linarith
  · exact (smul_eq_zero.mp (add_eq_left.mp heq)).elim ht_pos.ne' hd_ne
  · rw [dictSynthesize_add, dictSynthesize_smul, hd0, smul_zero, add_zero]

end DictSynthesis

section SparsityCount

variable {K : Type*} [Fintype K]

/-- The $\ell_0$ sparsity count $\|x\|_0$, defined as the number of non-zero coordinates of
`x : K → ℝ`. -/
@[expose] noncomputable def nnzVec (x : K → ℝ) : ℕ := by
  classical exact (Finset.univ.filter fun k ↦ x k ≠ 0).card

private lemma nnzVec_eq_card_filter [DecidableEq ℝ] (x : K → ℝ) :
    nnzVec x = (Finset.univ.filter fun k ↦ x k ≠ 0).card := by
  unfold nnzVec
  exact congrArg Finset.card (Finset.filter_congr_decidable Finset.univ (fun k ↦ x k ≠ 0) _)

@[simp, grind =]
lemma nnzVec_zero : nnzVec (0 : K → ℝ) = 0 := by
  classical rw [nnzVec_eq_card_filter]; simp

@[simp, grind =]
lemma nnzVec_eq_zero_iff {x : K → ℝ} : nnzVec x = 0 ↔ x = 0 := by
  classical
  rw [nnzVec_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp [funext_iff]

/-- `0 < nnzVec x` if and only if `x ≠ 0`. -/
lemma nnzVec_pos_iff {x : K → ℝ} : 0 < nnzVec x ↔ x ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, not_iff_not, nnzVec_eq_zero_iff]

@[simp, grind =]
lemma nnzVec_neg (x : K → ℝ) : nnzVec (-x) = nnzVec x := by
  classical simp only [nnzVec_eq_card_filter, Pi.neg_apply, neg_ne_zero]

/-- The $\ell_0$ count never exceeds the ambient dimension `Fintype.card K`. -/
lemma nnzVec_le_card (x : K → ℝ) : nnzVec x ≤ Fintype.card K := by
  classical rw [nnzVec_eq_card_filter]; exact Finset.card_filter_le _ _

/-- Support monotonicity of `nnzVec`: if the support of `x` is contained in that of `y`, then
`nnzVec x ≤ nnzVec y`. -/
theorem nnzVec_mono_support {x y : K → ℝ} (hsupp : ∀ k, x k ≠ 0 → y k ≠ 0) :
    nnzVec x ≤ nnzVec y := by
  classical
  rw [nnzVec_eq_card_filter, nnzVec_eq_card_filter]
  exact Finset.card_le_card fun k hk ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1, hsupp k (Finset.mem_filter.mp hk).2⟩

/-- Equal support implies equal `nnzVec`. -/
theorem nnzVec_eq_of_support_iff {x y : K → ℝ} (hsupp : ∀ k, x k ≠ 0 ↔ y k ≠ 0) :
    nnzVec x = nnzVec y :=
  le_antisymm (nnzVec_mono_support fun k ↦ (hsupp k).mp)
    (nnzVec_mono_support fun k ↦ (hsupp k).mpr)

/-- Subadditivity of `nnzVec`: `nnzVec (x + y) ≤ nnzVec x + nnzVec y`. -/
theorem nnzVec_add_le (x y : K → ℝ) : nnzVec (x + y) ≤ nnzVec x + nnzVec y := by
  classical
  simp only [nnzVec_eq_card_filter]
  refine (Finset.card_le_card fun k hk ↦ ?_).trans (Finset.card_union_le _ _)
  rw [Finset.mem_filter] at hk
  rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
  by_contra hzero
  push Not at hzero
  exact hk.2 (by simp [Pi.add_apply, hzero.1 hk.1, hzero.2 hk.1])

/-- Scaling by any non-zero scalar leaves `nnzVec` invariant. -/
theorem nnzVec_smul_of_ne_zero {c : ℝ} (hc : c ≠ 0) (x : K → ℝ) :
    nnzVec (c • x) = nnzVec x :=
  nnzVec_eq_of_support_iff fun _ ↦ mul_ne_zero_iff_left hc

/-- **Failure of positive homogeneity for $\|x\|_0$**: `nnzVec` is not a proper norm because for
every non-zero vector `x` and non-zero scalar `c` with `|c| ≠ 1`,
`(nnzVec (c • x) : ℝ) ≠ |c| * (nnzVec x : ℝ)`. -/
theorem nnzVec_smul_ne_abs_mul {x : K → ℝ} (hx : x ≠ 0) {c : ℝ} (hc₀ : c ≠ 0)
    (hc₁ : |c| ≠ 1) : (nnzVec (c • x) : ℝ) ≠ |c| * (nnzVec x : ℝ) := by
  rw [nnzVec_smul_of_ne_zero hc₀]
  have hpos : (0 : ℝ) < (nnzVec x : ℝ) := Nat.cast_pos.mpr (nnzVec_pos_iff.mpr hx)
  exact fun heq ↦ hc₁ (mul_right_cancel₀ hpos.ne' (by linarith)).symm

end SparsityCount

section SparseReconAndLasso

variable {m n K : Type*} [Fintype m] [Fintype n] [Fintype K]

/-- Evaluating `NNLS.primalObj` on the composite forward-dictionary matrix `C * G` equals
evaluating `NNLS.primalObj C b` on the synthesized image `dictSynthesize G x`. -/
theorem primalObj_mul_eq_dictSynthesize (C : Matrix m n ℝ) (G : Matrix n K ℝ)
    (b : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ K) :
    NNLS.primalObj (C * G) b x = NNLS.primalObj C b (dictSynthesize G x) := by
  rw [NNLS.primalObj_def, NNLS.primalObj_def, dictSynthesize_def]
  congr 3; ext i; simp [Matrix.mulVec_mulVec]

/-- Feasible set $\{x \ge 0 \mid \frac{1}{2}\|C G x - b\|_2^2 \le \delta^2\}$ of the
$\ell_0$-constrained non-negative sparse reconstruction problem. -/
def sparseReconFeasible (C : Matrix m n ℝ) (G : Matrix n K ℝ) (b : EuclideanSpace ℝ m)
    (δ : ℝ) : Set (EuclideanSpace ℝ K) :=
  {x | x ∈ ProperCone.nonnegOrthant K ∧ NNLS.primalObj (C * G) b x ≤ δ ^ 2}

lemma sparseReconFeasible_def (C : Matrix m n ℝ) (G : Matrix n K ℝ) (b : EuclideanSpace ℝ m)
    (δ : ℝ) :
    sparseReconFeasible C G b δ =
      {x | x ∈ ProperCone.nonnegOrthant K ∧ NNLS.primalObj (C * G) b x ≤ δ ^ 2} := by rfl

@[simp, grind =]
lemma mem_sparseReconFeasible_iff {C : Matrix m n ℝ} {G : Matrix n K ℝ}
    {b : EuclideanSpace ℝ m} {δ : ℝ} {x : EuclideanSpace ℝ K} :
    x ∈ sparseReconFeasible C G b δ ↔
      x ∈ ProperCone.nonnegOrthant K ∧ NNLS.primalObj (C * G) b x ≤ δ ^ 2 := by rfl

/-- Topological closedness of `sparseReconFeasible C G b δ`. -/
theorem isClosed_sparseReconFeasible (C : Matrix m n ℝ) (G : Matrix n K ℝ)
    (b : EuclideanSpace ℝ m) (δ : ℝ) : IsClosed (sparseReconFeasible C G b δ) :=
  (ProperCone.nonnegOrthant K).isClosed.inter <|
    isClosed_le (continuous_iff_continuousAt.mpr fun x ↦
      (NNLS.hasFDerivAt_primalObj (C * G) b x).continuousAt) continuous_const

/-- Global optimality predicate for the $\ell_0$-constrained sparse reconstruction problem:
`x` is feasible and minimizes `nnzVec` over all feasible coefficient vectors. -/
def IsSparseReconOptimal (C : Matrix m n ℝ) (G : Matrix n K ℝ) (b : EuclideanSpace ℝ m)
    (δ : ℝ) (x : EuclideanSpace ℝ K) : Prop :=
  x ∈ sparseReconFeasible C G b δ ∧
    ∀ y ∈ sparseReconFeasible C G b δ, nnzVec (fun k ↦ x k) ≤ nnzVec (fun k ↦ y k)

lemma isSparseReconOptimal_def (C : Matrix m n ℝ) (G : Matrix n K ℝ) (b : EuclideanSpace ℝ m)
    (δ : ℝ) (x : EuclideanSpace ℝ K) :
    IsSparseReconOptimal C G b δ x =
      (x ∈ sparseReconFeasible C G b δ ∧
        ∀ y ∈ sparseReconFeasible C G b δ, nnzVec (fun k ↦ x k) ≤ nnzVec (fun k ↦ y k)) := by rfl

@[simp, grind =]
lemma isSparseReconOptimal_iff {C : Matrix m n ℝ} {G : Matrix n K ℝ} {b : EuclideanSpace ℝ m}
    {δ : ℝ} {x : EuclideanSpace ℝ K} :
    IsSparseReconOptimal C G b δ x ↔
      x ∈ sparseReconFeasible C G b δ ∧
        ∀ y ∈ sparseReconFeasible C G b δ, nnzVec (fun k ↦ x k) ≤ nnzVec (fun k ↦ y k) := by rfl

/-- **Unconditional attainment for $\ell_0$ sparse reconstruction**: whenever
`sparseReconFeasible C G b δ` is nonempty, an $\ell_0$-minimal feasible solution exists. -/
theorem exists_isSparseReconOptimal {C : Matrix m n ℝ} {G : Matrix n K ℝ}
    {b : EuclideanSpace ℝ m} {δ : ℝ} (hne : (sparseReconFeasible C G b δ).Nonempty) :
    ∃ x : EuclideanSpace ℝ K, IsSparseReconOptimal C G b δ x := by
  let f : EuclideanSpace ℝ K → ℕ := fun y ↦ nnzVec (fun k ↦ y k)
  obtain ⟨x, hx_feas, hx_eq⟩ := Nat.sInf_mem (hne.image f)
  refine ⟨x, hx_feas, fun y hy ↦ ?_⟩
  change f x ≤ f y
  rw [hx_eq]
  exact Nat.sInf_le ⟨y, hy, rfl⟩

/-- Non-negative LASSO objective $\frac{1}{2}\|A x - b\|_2^2 + \lambda \|x\|_1$ on
`EuclideanSpace ℝ K`. -/
noncomputable def nnLassoObj (A : Matrix m K ℝ) (b : EuclideanSpace ℝ m) (lam : ℝ)
    (x : EuclideanSpace ℝ K) : ℝ :=
  NNLS.primalObj A b x + Optimization.weightedL1 lam x

lemma nnLassoObj_def (A : Matrix m K ℝ) (b : EuclideanSpace ℝ m) (lam : ℝ)
    (x : EuclideanSpace ℝ K) :
    nnLassoObj A b lam x = NNLS.primalObj A b x + Optimization.weightedL1 lam x := by rfl

@[simp, grind =]
lemma nnLassoObj_zero_lam (A : Matrix m K ℝ) (b : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ K) : nnLassoObj A b 0 x = NNLS.primalObj A b x := by
  simp [nnLassoObj_def]

@[simp, grind =]
lemma nnLassoObj_zero_vec (A : Matrix m K ℝ) (b : EuclideanSpace ℝ m) (lam : ℝ) :
    nnLassoObj A b lam 0 = NNLS.primalObj A b 0 := by
  simp [nnLassoObj_def]

/-- Non-negativity of `nnLassoObj A b lam x` when `0 ≤ lam`. -/
lemma nnLassoObj_nonneg (A : Matrix m K ℝ) (b : EuclideanSpace ℝ m) {lam : ℝ}
    (hlam : 0 ≤ lam) (x : EuclideanSpace ℝ K) : 0 ≤ nnLassoObj A b lam x :=
  add_nonneg (NNLS.primalObj_nonneg A b x) (Optimization.weightedL1_nonneg hlam x)

/-- Continuity of `nnLassoObj A b lam` on `EuclideanSpace ℝ K`. -/
theorem continuous_nnLassoObj (A : Matrix m K ℝ) (b : EuclideanSpace ℝ m) (lam : ℝ) :
    Continuous (nnLassoObj A b lam) := by
  rw [show nnLassoObj A b lam = fun x ↦ NNLS.primalObj A b x + Optimization.weightedL1 lam x from
    funext (nnLassoObj_def A b lam)]
  exact (continuous_iff_continuousAt.mpr fun x ↦
    (NNLS.hasFDerivAt_primalObj A b x).continuousAt).add (Optimization.continuous_weightedL1 lam)

/-- On the non-negative orthant `ProperCone.nonnegOrthant K`, the $\ell_1$ penalty is linear:
`nnLassoObj A b lam x = NNLS.primalObj A b x + lam * ∑ k : K, x k`. -/
theorem nnLassoObj_eq_of_mem_nonnegOrthant (A : Matrix m K ℝ) (b : EuclideanSpace ℝ m)
    (lam : ℝ) {x : EuclideanSpace ℝ K} (hx : x ∈ ProperCone.nonnegOrthant K) :
    nnLassoObj A b lam x = NNLS.primalObj A b x + lam * ∑ k : K, x k := by
  rw [ProperCone.mem_nonnegOrthant_iff] at hx
  rw [nnLassoObj_def, Optimization.weightedL1_def]
  congr 2
  exact Finset.sum_congr rfl fun k _ ↦ abs_of_nonneg (hx k)

/-- Global convexity of `nnLassoObj A b lam` on `Set.univ` whenever `0 ≤ lam`. -/
theorem convexOn_nnLassoObj (A : Matrix m K ℝ) (b : EuclideanSpace ℝ m) {lam : ℝ}
    (hlam : 0 ≤ lam) : ConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ K)) (nnLassoObj A b lam) :=
  (convexOn_univ_primalObj A b).add (Optimization.convexOn_weightedL1 hlam)

/-- Global optimality predicate for the non-negative LASSO problem over
`ProperCone.nonnegOrthant K`. -/
def IsNNLassoOptimal (A : Matrix m K ℝ) (b : EuclideanSpace ℝ m) (lam : ℝ)
    (x : EuclideanSpace ℝ K) : Prop :=
  x ∈ ProperCone.nonnegOrthant K ∧
    ∀ y ∈ ProperCone.nonnegOrthant K, nnLassoObj A b lam x ≤ nnLassoObj A b lam y

lemma isNNLassoOptimal_def (A : Matrix m K ℝ) (b : EuclideanSpace ℝ m) (lam : ℝ)
    (x : EuclideanSpace ℝ K) :
    IsNNLassoOptimal A b lam x =
      (x ∈ ProperCone.nonnegOrthant K ∧
        ∀ y ∈ ProperCone.nonnegOrthant K, nnLassoObj A b lam x ≤ nnLassoObj A b lam y) := by rfl

@[simp, grind =]
lemma isNNLassoOptimal_iff {A : Matrix m K ℝ} {b : EuclideanSpace ℝ m} {lam : ℝ}
    {x : EuclideanSpace ℝ K} :
    IsNNLassoOptimal A b lam x ↔
      x ∈ ProperCone.nonnegOrthant K ∧
        ∀ y ∈ ProperCone.nonnegOrthant K, nnLassoObj A b lam x ≤ nnLassoObj A b lam y := by rfl

private lemma norm_le_sum_abs (x : EuclideanSpace ℝ K) : ‖x‖ ≤ ∑ k : K, |x k| := by
  refine (sq_le_sq₀ (norm_nonneg x) (Finset.sum_nonneg fun k _ ↦ abs_nonneg (x k))).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [← sq_abs, sq]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ k)) (abs_nonneg (x k))

/-- **Coercivity lower bound**: for `0 ≤ lam`, `lam * ‖x‖` is bounded above by
`nnLassoObj A b lam x`. -/
theorem mul_norm_le_nnLassoObj (A : Matrix m K ℝ) (b : EuclideanSpace ℝ m) {lam : ℝ}
    (hlam : 0 ≤ lam) (x : EuclideanSpace ℝ K) :
    lam * ‖x‖ ≤ nnLassoObj A b lam x := by
  calc
    lam * ‖x‖ ≤ lam * ∑ k : K, |x k| := mul_le_mul_of_nonneg_left (norm_le_sum_abs x) hlam
    _ = Optimization.weightedL1 lam x := (Optimization.weightedL1_def lam x).symm
    _ ≤ NNLS.primalObj A b x + Optimization.weightedL1 lam x :=
      le_add_of_nonneg_left (NNLS.primalObj_nonneg A b x)
    _ = nnLassoObj A b lam x := (nnLassoObj_def A b lam x).symm

/-- **Unconditional global minimizer attainment for non-negative LASSO**: for every forward matrix
`A`, measurement vector `b`, and regularization parameter `0 < lam`, `nnLassoObj A b lam` attains a
global minimum on `ProperCone.nonnegOrthant K`. -/
theorem exists_isNNLassoOptimal (A : Matrix m K ℝ) (b : EuclideanSpace ℝ m) {lam : ℝ}
    (hlam : 0 < lam) : ∃ x : EuclideanSpace ℝ K, IsNNLassoOptimal A b lam x := by
  let M : ℝ := nnLassoObj A b lam 0
  let S : Set (EuclideanSpace ℝ K) :=
    (ProperCone.nonnegOrthant K : Set (EuclideanSpace ℝ K)) ∩ {x | nnLassoObj A b lam x ≤ M}
  have h0S : (0 : EuclideanSpace ℝ K) ∈ S :=
    ⟨(ProperCone.nonnegOrthant K).zero_mem, show nnLassoObj A b lam 0 ≤ M from le_rfl⟩
  have hcont := continuous_nnLassoObj A b lam
  have hclosed : IsClosed S :=
    (ProperCone.nonnegOrthant K).isClosed.inter (isClosed_le hcont continuous_const)
  have hsub : S ⊆ Metric.closedBall (0 : EuclideanSpace ℝ K) (M / lam) := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ hlam, mul_comm]
    exact (mul_norm_le_nnLassoObj A b hlam.le x).trans hx.2
  have hcompact : IsCompact S :=
    Metric.isCompact_of_isClosed_isBounded hclosed (Metric.isBounded_closedBall.subset hsub)
  obtain ⟨xStar, hxStar_S, hxStar_min⟩ := hcompact.exists_isMinOn ⟨0, h0S⟩ hcont.continuousOn
  refine ⟨xStar, hxStar_S.1, fun y hy ↦ ?_⟩
  by_cases hle : nnLassoObj A b lam y ≤ M
  · exact hxStar_min ⟨hy, hle⟩
  · exact (hxStar_min h0S).trans (lt_of_not_ge hle).le

private lemma nnLassoObj_sub_of_mem_nonnegOrthant (A : Matrix m K ℝ) (b : EuclideanSpace ℝ m)
    (lam : ℝ) {x y : EuclideanSpace ℝ K} (hx : x ∈ ProperCone.nonnegOrthant K)
    (hy : y ∈ ProperCone.nonnegOrthant K) :
    nnLassoObj A b lam y - nnLassoObj A b lam x =
      (∑ k : K, ((NNLS.primalGrad A b x) k + lam) * (y k - x k)) +
        (1 / 2 : ℝ) * ‖WithLp.toLp 2 (A *ᵥ (y - x).ofLp)‖ ^ 2 := by
  rw [nnLassoObj_eq_of_mem_nonnegOrthant A b lam hy,
    nnLassoObj_eq_of_mem_nonnegOrthant A b lam hx]
  have hquad := NNLS.primalObj_sub_primalObj A b x y
  have hlin : ⟪NNLS.primalGrad A b x, y - x⟫ + (lam * ∑ k : K, y k - lam * ∑ k : K, x k) =
      ∑ k : K, ((NNLS.primalGrad A b x) k + lam) * (y k - x k) := by
    rw [PiLp.inner_apply, ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, WithLp.ofLp_sub, Pi.sub_apply]
    change (y k - x k) * (NNLS.primalGrad A b x) k + lam * (y k - x k) =
      ((NNLS.primalGrad A b x) k + lam) * (y k - x k)
    ring
  linarith

/-- **Exact KKT optimality characterization for non-negative LASSO**: `x` is globally optimal for
`nnLassoObj A b lam` on `ProperCone.nonnegOrthant K` if and only if `x ≥ 0`,
`0 ≤ (Aᵀ(A x - b))_k + lam` for all `k`, and `x_k * ((Aᵀ(A x - b))_k + lam) = 0` for all `k`. -/
theorem isNNLassoOptimal_iff_kkt (A : Matrix m K ℝ) (b : EuclideanSpace ℝ m) (lam : ℝ)
    (x : EuclideanSpace ℝ K) :
    IsNNLassoOptimal A b lam x ↔
      x ∈ ProperCone.nonnegOrthant K ∧
        (∀ k : K, 0 ≤ (NNLS.primalGrad A b x) k + lam) ∧
        (∀ k : K, x k * ((NNLS.primalGrad A b x) k + lam) = 0) := by
  classical
  constructor
  · rintro ⟨hx, hmin⟩
    have hpert : ∀ (k : K) (s : ℝ), 0 ≤ x k + s →
        0 ≤ s * ((NNLS.primalGrad A b x) k + lam) +
          (1 / 2 : ℝ) * (s ^ 2 * ‖WithLp.toLp 2 (fun i ↦ A i k)‖ ^ 2) := fun k s hs ↦ by
      let y : EuclideanSpace ℝ K := x + s • EuclideanSpace.single k (1 : ℝ)
      have hy : y ∈ ProperCone.nonnegOrthant K := by
        rw [ProperCone.mem_nonnegOrthant_iff]; intro j
        have hxj : 0 ≤ x j := ProperCone.mem_nonnegOrthant_iff.mp hx j
        simp only [y, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
          EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply]
        split_ifs with hjk <;> [subst hjk; skip] <;> linarith
      have hd := nnLassoObj_sub_of_mem_nonnegOrthant A b lam hx hy
      have hsum : ∑ j : K, ((NNLS.primalGrad A b x) j + lam) * (y j - x j) =
          s * ((NNLS.primalGrad A b x) k + lam) := by
        rw [Finset.sum_eq_single k]
        · simp only [y, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
            EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply, ↓reduceIte, mul_one]
          change ((NNLS.primalGrad A b x) k + lam) * (x k + s - x k) = _; ring
        · intro j _ hjk
          simp only [y, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
            EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply, hjk, ↓reduceIte, mul_zero]
          change ((NNLS.primalGrad A b x) j + lam) * (x j + 0 - x j) = 0; ring
        · intro hk; exact absurd (Finset.mem_univ k) hk
      have hcol : WithLp.toLp 2 (A *ᵥ (y - x).ofLp) =
          s • WithLp.toLp 2 (fun i ↦ A i k) := by
        ext i; simp only [y, add_sub_cancel_left, Matrix.mulVec, dotProduct, WithLp.ofLp_smul,
          Pi.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
      rw [hsum, hcol, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hd
      linarith [hmin y hy]
    have hdual : ∀ k : K, 0 ≤ (NNLS.primalGrad A b x) k + lam := fun k ↦ by
      by_contra hlt; push Not at hlt
      let g := (NNLS.primalGrad A b x) k + lam
      let a := WithLp.toLp 2 (fun i ↦ A i k)
      have hxk : 0 ≤ x k := ProperCone.mem_nonnegOrthant_iff.mp hx k
      have htd : -g / (‖a‖ ^ 2 + 1) * (‖a‖ ^ 2 + 1) = -g := div_mul_cancel₀ _ (by positivity)
      have ht_pos : 0 < -g / (‖a‖ ^ 2 + 1) := div_pos (neg_pos.mpr hlt) (by positivity)
      nlinarith [hpert k (-g / (‖a‖ ^ 2 + 1)) (by linarith), sq_nonneg ‖a‖]
    refine ⟨hx, hdual, fun k ↦ ?_⟩
    by_cases hxk0 : x k = 0
    · rw [hxk0, zero_mul]
    · suffices h0 : (NNLS.primalGrad A b x) k + lam = 0 by rw [h0, mul_zero]
      refine le_antisymm ?_ (hdual k)
      by_contra hgt; push Not at hgt
      let g := (NNLS.primalGrad A b x) k + lam
      let a := WithLp.toLp 2 (fun i ↦ A i k)
      let t := min (x k) (g / (‖a‖ ^ 2 + 1))
      have hxk : 0 ≤ x k := ProperCone.mem_nonnegOrthant_iff.mp hx k
      have ht_pos : 0 < t :=
        lt_min (lt_of_le_of_ne hxk (Ne.symm hxk0)) (div_pos hgt (by positivity))
      have htq : t * (‖a‖ ^ 2 + 1) ≤ g := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
      nlinarith [hpert k (-t) (by linarith [min_le_left (x k) (g / (‖a‖ ^ 2 + 1))]),
        sq_nonneg ‖a‖]
  · rintro ⟨hx, hdual, hcs⟩
    refine ⟨hx, fun y hy ↦ ?_⟩
    have hd := nnLassoObj_sub_of_mem_nonnegOrthant A b lam hx hy
    have hsum : 0 ≤ ∑ k : K, ((NNLS.primalGrad A b x) k + lam) * (y k - x k) :=
      Finset.sum_nonneg fun k _ ↦ by
        have hyk : 0 ≤ y k := ProperCone.mem_nonnegOrthant_iff.mp hy k
        have hterm : ((NNLS.primalGrad A b x) k + lam) * (y k - x k) =
            ((NNLS.primalGrad A b x) k + lam) * y k -
              x k * ((NNLS.primalGrad A b x) k + lam) := by ring
        rw [hterm, hcs k, sub_zero]
        exact mul_nonneg (hdual k) hyk
    have hsq : 0 ≤ (1 / 2 : ℝ) * ‖WithLp.toLp 2 (A *ᵥ (y - x).ofLp)‖ ^ 2 := by positivity
    linarith

end SparseReconAndLasso

/-! ### 3. Reversible image patchification and Kronecker global dictionary identity -/

section PatchifyAndKronecker

/-- Reversible linear equivalence partitioning an image
`Y : Matrix (Fin mp × Fin p) (Fin nq × Fin q) ℝ` of $m_p \times n_q$ non-overlapping $p \times q$
blocks into a patch matrix `Matrix (Fin q × Fin p) (Fin nq × Fin mp) ℝ` whose columns are the
column-major vectorized patches ordered column-wise across the image. -/
def patchify (mp p nq q : ℕ) :
    Matrix (Fin mp × Fin p) (Fin nq × Fin q) ℝ ≃ₗ[ℝ]
      Matrix (Fin q × Fin p) (Fin nq × Fin mp) ℝ where
  toFun Y := Matrix.of fun u v ↦ Y (v.2, u.2) (v.1, u.1)
  invFun Z := Matrix.of fun r c ↦ Z (c.2, r.2) (c.1, r.1)
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

lemma patchify_def (mp p nq q : ℕ) :
    patchify mp p nq q =
      { toFun := fun Y ↦ Matrix.of fun u v ↦ Y (v.2, u.2) (v.1, u.1),
        invFun := fun Z ↦ Matrix.of fun r c ↦ Z (c.2, r.2) (c.1, r.1),
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } := by rfl

@[simp, grind =]
lemma patchify_apply (mp p nq q : ℕ) (Y : Matrix (Fin mp × Fin p) (Fin nq × Fin q) ℝ)
    (u : Fin q × Fin p) (v : Fin nq × Fin mp) :
    patchify mp p nq q Y u v = Y (v.2, u.2) (v.1, u.1) := by rfl

@[simp, grind =]
lemma patchify_symm_apply (mp p nq q : ℕ) (Z : Matrix (Fin q × Fin p) (Fin nq × Fin mp) ℝ)
    (r : Fin mp × Fin p) (c : Fin nq × Fin q) :
    (patchify mp p nq q).symm Z r c = Z (c.2, r.2) (c.1, r.1) := by rfl

/-- `patchify` preserves the squared Frobenius norm (sum of squared entries). -/
theorem sum_sq_patchify (mp p nq q : ℕ) (Y : Matrix (Fin mp × Fin p) (Fin nq × Fin q) ℝ) :
    (∑ u : Fin q × Fin p, ∑ v : Fin nq × Fin mp, (patchify mp p nq q Y u v) ^ 2) =
      ∑ r : Fin mp × Fin p, ∑ c : Fin nq × Fin q, (Y r c) ^ 2 := by
  simp only [patchify_apply]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  let e : (Fin q × Fin p) × (Fin nq × Fin mp) ≃ (Fin mp × Fin p) × (Fin nq × Fin q) :=
    { toFun := fun x ↦ ((x.2.2, x.1.2), (x.2.1, x.1.1))
      invFun := fun y ↦ ((y.2.2, y.1.2), (y.2.1, y.1.1))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact Equiv.sum_comp e fun y ↦ (Y y.1 y.2) ^ 2

/-- Entrywise non-negativity of `Y` is equivalent to entrywise non-negativity of
`patchify mp p nq q Y`. -/
theorem forall_nonneg_patchify_iff (mp p nq q : ℕ)
    (Y : Matrix (Fin mp × Fin p) (Fin nq × Fin q) ℝ) :
    (∀ r c, 0 ≤ Y r c) ↔ (∀ u v, 0 ≤ patchify mp p nq q Y u v) :=
  ⟨fun h u v ↦ h (v.2, u.2) (v.1, u.1), fun h r c ↦ h (c.2, r.2) (c.1, r.1)⟩

/-- Coordinate bijection mapping stacked patch indices
`((b₂, b₁), (i₂, i₁)) : (Fin nq × Fin mp) × (Fin q × Fin p)` to column-major image indices
`((b₂, i₂), (b₁, i₁)) : (Fin nq × Fin q) × (Fin mp × Fin p)`. -/
def patchVecEquiv (mp p nq q : ℕ) :
    ((Fin nq × Fin mp) × (Fin q × Fin p)) ≃ ((Fin nq × Fin q) × (Fin mp × Fin p)) where
  toFun x := ((x.1.1, x.2.1), (x.1.2, x.2.2))
  invFun y := ((y.1.1, y.2.1), (y.1.2, y.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

lemma patchVecEquiv_def (mp p nq q : ℕ) :
    patchVecEquiv mp p nq q =
      { toFun := fun x ↦ ((x.1.1, x.2.1), (x.1.2, x.2.2)),
        invFun := fun y ↦ ((y.1.1, y.2.1), (y.1.2, y.2.2)),
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } := by rfl

@[simp, grind =]
lemma patchVecEquiv_apply (mp p nq q : ℕ)
    (x : (Fin nq × Fin mp) × (Fin q × Fin p)) :
    patchVecEquiv mp p nq q x = ((x.1.1, x.2.1), (x.1.2, x.2.2)) := by rfl

@[simp, grind =]
lemma patchVecEquiv_symm_apply (mp p nq q : ℕ)
    (y : (Fin nq × Fin q) × (Fin mp × Fin p)) :
    (patchVecEquiv mp p nq q).symm y = ((y.1.1, y.2.1), (y.1.2, y.2.2)) := by rfl

/-- The pixel-reordering permutation matrix $P$ mapping stacked patch vectorizations to the
column-major vectorization of the full image. -/
def patchPermMatrix (mp p nq q : ℕ) :
    Matrix ((Fin nq × Fin q) × (Fin mp × Fin p))
      ((Fin nq × Fin mp) × (Fin q × Fin p)) ℝ :=
  (1 : Matrix ((Fin nq × Fin mp) × (Fin q × Fin p))
    ((Fin nq × Fin mp) × (Fin q × Fin p)) ℝ).submatrix (patchVecEquiv mp p nq q).symm id

lemma patchPermMatrix_def (mp p nq q : ℕ) :
    patchPermMatrix mp p nq q =
      (1 : Matrix ((Fin nq × Fin mp) × (Fin q × Fin p))
        ((Fin nq × Fin mp) × (Fin q × Fin p)) ℝ).submatrix
          (patchVecEquiv mp p nq q).symm id := by rfl

@[simp, grind =]
lemma patchPermMatrix_apply (mp p nq q : ℕ)
    (i : (Fin nq × Fin q) × (Fin mp × Fin p))
    (j : (Fin nq × Fin mp) × (Fin q × Fin p)) :
    patchPermMatrix mp p nq q i j = if (patchVecEquiv mp p nq q).symm i = j then 1 else 0 := by
  simp [patchPermMatrix_def, Matrix.one_apply]

/-- Every entry of `patchPermMatrix` is non-negative. -/
lemma patchPermMatrix_nonneg (mp p nq q : ℕ)
    (i : (Fin nq × Fin q) × (Fin mp × Fin p))
    (j : (Fin nq × Fin mp) × (Fin q × Fin p)) :
    0 ≤ patchPermMatrix mp p nq q i j := by
  rw [patchPermMatrix_apply]
  split_ifs <;> norm_num

/-- Column orthogonality of `patchPermMatrix`: $P^\top P = I$. -/
@[simp, grind =]
theorem transpose_mul_patchPermMatrix (mp p nq q : ℕ) :
    (patchPermMatrix mp p nq q)ᵀ * patchPermMatrix mp p nq q = 1 := by
  let e := patchVecEquiv mp p nq q
  ext j₁ j₂
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (e j₁)]
  · rw [Matrix.transpose_apply, patchPermMatrix_apply, patchPermMatrix_apply,
      e.symm_apply_apply, ite_eq_left rfl, one_mul]
  · intro i _ hi
    rw [Matrix.transpose_apply, patchPermMatrix_apply]
    have hne : e.symm i ≠ j₁ := fun h ↦ hi (e.apply_symm_apply i ▸ congrArg e h)
    rw [ite_eq_right hne, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Row orthogonality of `patchPermMatrix`: $P P^\top = I$. -/
@[simp, grind =]
theorem patchPermMatrix_mul_transpose (mp p nq q : ℕ) :
    patchPermMatrix mp p nq q * (patchPermMatrix mp p nq q)ᵀ = 1 := by
  ext i₁ i₂
  rw [Matrix.mul_apply, Matrix.one_apply,
    Finset.sum_eq_single ((patchVecEquiv mp p nq q).symm i₁)]
  · rw [Matrix.transpose_apply, patchPermMatrix_apply, patchPermMatrix_apply,
      ite_eq_left rfl, one_mul]
    by_cases h : i₁ = i₂
    · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right (fun heq ↦ h ((patchVecEquiv mp p nq q).symm.injective heq.symm)),
        ite_eq_right h]
  · intro j _ hj
    rw [patchPermMatrix_apply, ite_eq_right hj.symm, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Action of `patchPermMatrix` on an arbitrary vector reindexes along `(patchVecEquiv).symm`. -/
theorem patchPermMatrix_mulVec (mp p nq q : ℕ)
    (v : (Fin nq × Fin mp) × (Fin q × Fin p) → ℝ) :
    patchPermMatrix mp p nq q *ᵥ v = v ∘ (patchVecEquiv mp p nq q).symm := by
  ext i
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ((patchVecEquiv mp p nq q).symm i)]
  · rw [patchPermMatrix_apply, ite_eq_left rfl, one_mul]; rfl
  · intro j _ hj; rw [patchPermMatrix_apply, ite_eq_right hj.symm, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Reversible patch-to-image vectorization identity**: multiplying `(patchify mp p nq q Y).vec`
by `patchPermMatrix mp p nq q` recovers the column-major vectorization `Y.vec`. -/
@[simp, grind =]
theorem patchPermMatrix_mulVec_vec_patchify (mp p nq q : ℕ)
    (Y : Matrix (Fin mp × Fin p) (Fin nq × Fin q) ℝ) :
    patchPermMatrix mp p nq q *ᵥ (patchify mp p nq q Y).vec = Y.vec := by
  rw [patchPermMatrix_mulVec]
  ext ⟨⟨b₂, i₂⟩, ⟨b₁, i₁⟩⟩
  rfl

/-- Equivalent `Matrix.vecLinearEquiv` formulation of `patchPermMatrix_mulVec_vec_patchify`. -/
theorem patchPermMatrix_mulVec_vecLinearEquiv_patchify (mp p nq q : ℕ)
    (Y : Matrix (Fin mp × Fin p) (Fin nq × Fin q) ℝ) :
    patchPermMatrix mp p nq q *ᵥ
        Matrix.vecLinearEquiv ℝ (Fin q × Fin p) (Fin nq × Fin mp) (patchify mp p nq q Y) =
      Matrix.vecLinearEquiv ℝ (Fin mp × Fin p) (Fin nq × Fin q) Y := by
  rw [Matrix.coe_vecLinearEquiv, Matrix.coe_vecLinearEquiv, patchPermMatrix_mulVec_vec_patchify]

/-- Global image dictionary $G = P (I \otimes D)$ assembled from a single patch dictionary
`D : Matrix (Fin q × Fin p) (Fin s) ℝ` across an $m_p \times n_q$ grid of non-overlapping patches.
-/
def globalPatchDict (mp nq : ℕ) {p q s : ℕ} (D : Matrix (Fin q × Fin p) (Fin s) ℝ) :
    Matrix ((Fin nq × Fin q) × (Fin mp × Fin p)) ((Fin nq × Fin mp) × (Fin s)) ℝ :=
  patchPermMatrix mp p nq q * ((1 : Matrix (Fin nq × Fin mp) (Fin nq × Fin mp) ℝ) ⊗ₖ D)

lemma globalPatchDict_def (mp nq : ℕ) {p q s : ℕ} (D : Matrix (Fin q × Fin p) (Fin s) ℝ) :
    globalPatchDict mp nq D =
      patchPermMatrix mp p nq q *
        ((1 : Matrix (Fin nq × Fin mp) (Fin nq × Fin mp) ℝ) ⊗ₖ D) := by rfl

/-- **Global-patch Kronecker factorization identity**: for any patch dictionary `D` and patch
coefficient matrix `X`, $P\,\mathrm{vec}(D X) = (P(I \otimes D))\,\mathrm{vec}(X)$. -/
theorem patchPermMatrix_mulVec_vec_mul (mp nq : ℕ) {p q s : ℕ}
    (D : Matrix (Fin q × Fin p) (Fin s) ℝ) (X : Matrix (Fin s) (Fin nq × Fin mp) ℝ) :
    patchPermMatrix mp p nq q *ᵥ (D * X).vec = globalPatchDict mp nq D *ᵥ X.vec := by
  rw [globalPatchDict_def, ← Matrix.mulVec_mulVec]
  congr 1
  rw [Matrix.kronecker_mulVec_vec, Matrix.transpose_one, Matrix.mul_one]

/-- **Vectorized global dictionary synthesis from patch synthesis**: if a partitioned image `Y`
satisfies `patchify mp p nq q Y = D * X`, then `Y.vec = globalPatchDict mp nq D *ᵥ X.vec`. -/
theorem vec_eq_globalPatchDict_mulVec_of_patchify_eq {mp p nq q s : ℕ}
    {Y : Matrix (Fin mp × Fin p) (Fin nq × Fin q) ℝ}
    {D : Matrix (Fin q × Fin p) (Fin s) ℝ} {X : Matrix (Fin s) (Fin nq × Fin mp) ℝ}
    (hY : patchify mp p nq q Y = D * X) :
    Y.vec = globalPatchDict mp nq D *ᵥ X.vec := by
  rw [← patchPermMatrix_mulVec_vec_patchify mp p nq q Y, hY, patchPermMatrix_mulVec_vec_mul]

/-- Entrywise non-negativity of the patch dictionary `D` implies entrywise non-negativity of the
global dictionary `globalPatchDict mp nq D`. -/
theorem globalPatchDict_nonneg (mp nq : ℕ) {p q s : ℕ} {D : Matrix (Fin q × Fin p) (Fin s) ℝ}
    (hD : ∀ u k, 0 ≤ D u k)
    (i : (Fin nq × Fin q) × (Fin mp × Fin p)) (j : (Fin nq × Fin mp) × (Fin s)) :
    0 ≤ globalPatchDict mp nq D i j := by
  rw [globalPatchDict_def, Matrix.mul_apply]
  refine Finset.sum_nonneg fun w _ ↦ mul_nonneg (patchPermMatrix_nonneg mp p nq q i w) ?_
  rw [Matrix.kroneckerMap_apply]
  refine mul_nonneg ?_ (hD w.2 j.2)
  rw [Matrix.one_apply]
  split_ifs <;> norm_num

end PatchifyAndKronecker

/-! ### 4. Patch dictionary learning and two-block ADMM indicator splitting -/

section DictLearningSets

variable {pq s r : Type*}

/-- Box constraint set $\mathcal{D} = \{D \in \mathbb{R}^{pq \times s} \mid 0 \le D_{ij} \le 1\}$
for patch dictionary atoms. -/
def dictBoxSet (pq s : Type*) : Set (Matrix pq s ℝ) :=
  {D | ∀ i j, 0 ≤ D i j ∧ D i j ≤ 1}

lemma dictBoxSet_def (pq s : Type*) :
    dictBoxSet pq s = {D | ∀ i j, 0 ≤ D i j ∧ D i j ≤ 1} := by rfl

@[simp, grind =]
lemma mem_dictBoxSet_iff {D : Matrix pq s ℝ} :
    D ∈ dictBoxSet pq s ↔ ∀ i j, 0 ≤ D i j ∧ D i j ≤ 1 := by rfl

/-- The zero matrix lies in `dictBoxSet pq s`. -/
lemma zero_mem_dictBoxSet : (0 : Matrix pq s ℝ) ∈ dictBoxSet pq s :=
  fun _ _ ↦ ⟨le_rfl, zero_le_one⟩

/-- Nonemptiness of `dictBoxSet pq s`. -/
theorem dictBoxSet_nonempty : (dictBoxSet pq s).Nonempty :=
  ⟨0, zero_mem_dictBoxSet⟩

/-- Convexity of `dictBoxSet pq s`. -/
theorem convex_dictBoxSet : Convex ℝ (dictBoxSet pq s) := by
  intro D₁ hD₁ D₂ hD₂ a b ha hb hab i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact ⟨add_nonneg (mul_nonneg ha (hD₁ i j).1) (mul_nonneg hb (hD₂ i j).1),
    (add_le_add (mul_le_mul_of_nonneg_left (hD₁ i j).2 ha)
      (mul_le_mul_of_nonneg_left (hD₂ i j).2 hb)).trans_eq (by linarith)⟩

private lemma isCompact_matrix_Icc {α β : Type*} (a b : ℝ) :
    IsCompact {M : Matrix α β ℝ | ∀ i j, a ≤ M i j ∧ M i j ≤ b} := by
  change IsCompact {M : α → β → ℝ | ∀ i, M i ∈ {row : β → ℝ | ∀ j, row j ∈ Set.Icc a b}}
  exact isCompact_pi_infinite fun _ ↦ isCompact_pi_infinite fun _ ↦ isCompact_Icc

/-- Compactness of the unit box `dictBoxSet pq s` in `Matrix pq s ℝ`. -/
theorem isCompact_dictBoxSet (pq s : Type*) : IsCompact (dictBoxSet pq s) :=
  isCompact_matrix_Icc 0 1

/-- Topological closedness of `dictBoxSet pq s`. -/
theorem isClosed_dictBoxSet : IsClosed (dictBoxSet pq s) :=
  (isCompact_dictBoxSet pq s).isClosed

/-- Cone of entrywise non-negative coefficient matrices
$\mathbb{R}_+^{s \times r} = \{X \in \mathbb{R}^{s \times r} \mid 0 \le X_{kj}\}$. -/
def nonnegMatrixSet (s r : Type*) : Set (Matrix s r ℝ) :=
  {X | ∀ k j, 0 ≤ X k j}

lemma nonnegMatrixSet_def (s r : Type*) :
    nonnegMatrixSet s r = {X | ∀ k j, 0 ≤ X k j} := by rfl

@[simp, grind =]
lemma mem_nonnegMatrixSet_iff {X : Matrix s r ℝ} :
    X ∈ nonnegMatrixSet s r ↔ ∀ k j, 0 ≤ X k j := by rfl

/-- The zero matrix lies in `nonnegMatrixSet s r`. -/
lemma zero_mem_nonnegMatrixSet : (0 : Matrix s r ℝ) ∈ nonnegMatrixSet s r :=
  fun _ _ ↦ le_rfl

/-- Nonemptiness of `nonnegMatrixSet s r`. -/
theorem nonnegMatrixSet_nonempty : (nonnegMatrixSet s r).Nonempty :=
  ⟨0, zero_mem_nonnegMatrixSet⟩

/-- Convexity of `nonnegMatrixSet s r`. -/
theorem convex_nonnegMatrixSet : Convex ℝ (nonnegMatrixSet s r) := by
  intro X₁ hX₁ X₂ hX₂ a b ha hb _ k j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hX₁ k j)) (mul_nonneg hb (hX₂ k j))

/-- Topological closedness of `nonnegMatrixSet s r`. -/
theorem isClosed_nonnegMatrixSet : IsClosed (nonnegMatrixSet s r) := by
  have heq : nonnegMatrixSet s r =
      ⋂ (k : s) (j : r), {X : Matrix s r ℝ | 0 ≤ X k j} := by
    ext X; simp [nonnegMatrixSet_def]
  rw [heq]
  refine isClosed_iInter fun k ↦ isClosed_iInter fun j ↦ ?_
  have hc : Continuous (fun X : Matrix s r ℝ ↦ X k j) :=
    (continuous_apply j).comp (continuous_apply k)
  exact isClosed_Ici.preimage hc

end DictLearningSets

section DictLearningOptimization

variable {pq s r : Type*} [Fintype pq] [Fintype s] [Fintype r]

/-- Patch dictionary learning objective
$\frac{1}{2}\|Y - D X\|_F^2 + \beta \sum_{j=1}^r \|x_j\|_1$. -/
noncomputable def dictLearnObj (Y : Matrix pq r ℝ) (β : ℝ) (D : Matrix pq s ℝ)
    (X : Matrix s r ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∑ i : pq, ∑ j : r, (Y i j - (D * X) i j) ^ 2) +
    β * ∑ j : r, ∑ k : s, |X k j|

lemma dictLearnObj_def (Y : Matrix pq r ℝ) (β : ℝ) (D : Matrix pq s ℝ) (X : Matrix s r ℝ) :
    dictLearnObj Y β D X =
      (1 / 2 : ℝ) * (∑ i : pq, ∑ j : r, (Y i j - (D * X) i j) ^ 2) +
        β * ∑ j : r, ∑ k : s, |X k j| := by rfl

@[simp, grind =]
lemma dictLearnObj_zero_right (Y : Matrix pq r ℝ) (β : ℝ) (D : Matrix pq s ℝ) :
    dictLearnObj Y β D 0 = (1 / 2 : ℝ) * ∑ i : pq, ∑ j : r, (Y i j) ^ 2 := by
  simp [dictLearnObj_def]

/-- Non-negativity of `dictLearnObj Y β D X` when `0 ≤ β`. -/
lemma dictLearnObj_nonneg (Y : Matrix pq r ℝ) {β : ℝ} (hβ : 0 ≤ β) (D : Matrix pq s ℝ)
    (X : Matrix s r ℝ) : 0 ≤ dictLearnObj Y β D X := by
  rw [dictLearnObj_def]
  refine add_nonneg (mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (mul_nonneg hβ (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))

/-- Columnwise decomposition of `dictLearnObj` as a sum of `nnLassoObj` problems over patches
$j \in r$. -/
theorem dictLearnObj_eq_sum_nnLassoObj (Y : Matrix pq r ℝ) (β : ℝ) (D : Matrix pq s ℝ)
    (X : Matrix s r ℝ) :
    dictLearnObj Y β D X =
      ∑ j : r, nnLassoObj D (WithLp.toLp 2 fun i ↦ Y i j) β (WithLp.toLp 2 fun k ↦ X k j) := by
  simp only [dictLearnObj_def, nnLassoObj_def, NNLS.primalObj_def, Optimization.weightedL1_def,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 2
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [WithLp.ofLp_sub, Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  change (Y i j - ∑ k : s, D i k * X k j) ^ 2 = ((∑ k : s, D i k * X k j) - Y i j) ^ 2
  ring

/-- Joint continuity of `p ↦ dictLearnObj Y β p.1 p.2` on `Matrix pq s ℝ × Matrix s r ℝ`. -/
theorem continuous_dictLearnObj (Y : Matrix pq r ℝ) (β : ℝ) :
    Continuous (fun p : Matrix pq s ℝ × Matrix s r ℝ ↦ dictLearnObj Y β p.1 p.2) := by
  have hfit : ∀ (i : pq) (j : r),
      Continuous (fun p : Matrix pq s ℝ × Matrix s r ℝ ↦ (Y i j - (p.1 * p.2) i j) ^ 2) :=
    fun i j ↦ by
      simp only [Matrix.mul_apply]
      have hD : ∀ k : s, Continuous (fun p : Matrix pq s ℝ × Matrix s r ℝ ↦ p.1 i k) := fun k ↦
        (continuous_apply k).comp ((continuous_apply i).comp continuous_fst)
      have hX : ∀ k : s, Continuous (fun p : Matrix pq s ℝ × Matrix s r ℝ ↦ p.2 k j) := fun k ↦
        (continuous_apply j).comp ((continuous_apply k).comp continuous_snd)
      fun_prop
  have hreg : ∀ (j : r) (k : s),
      Continuous (fun p : Matrix pq s ℝ × Matrix s r ℝ ↦ |p.2 k j|) := fun j k ↦
    continuous_abs.comp ((continuous_apply j).comp ((continuous_apply k).comp continuous_snd))
  simp only [dictLearnObj_def]
  fun_prop

private lemma sq_convex_comb_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (u v : ℝ) : (a * u + b * v) ^ 2 ≤ a * u ^ 2 + b * v ^ 2 := by
  have hdiff : a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
    have hb' : b = 1 - a := by linarith
    subst hb'; ring
  linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u - v))]

/-- **Separate convexity in the dictionary variable $D$**: for fixed `X`, `D ↦ dictLearnObj Y β D X`
is convex on `dictBoxSet pq s`. -/
theorem convexOn_dictLearnObj_left (Y : Matrix pq r ℝ) (β : ℝ) (X : Matrix s r ℝ) :
    ConvexOn ℝ (dictBoxSet pq s) (fun D ↦ dictLearnObj Y β D X) := by
  refine ⟨convex_dictBoxSet, fun D₁ _ D₂ _ a b ha hb hab ↦ ?_⟩
  simp only [dictLearnObj_def, smul_eq_mul]
  have hb' : b = 1 - a := by linarith
  have hsq : (∑ i : pq, ∑ j : r, (Y i j - ((a • D₁ + b • D₂) * X) i j) ^ 2) ≤
      a * (∑ i : pq, ∑ j : r, (Y i j - (D₁ * X) i j) ^ 2) +
        b * (∑ i : pq, ∑ j : r, (Y i j - (D₂ * X) i j) ^ 2) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have haff : Y i j - ((a • D₁ + b • D₂) * X) i j =
        a * (Y i j - (D₁ * X) i j) + b * (Y i j - (D₂ * X) i j) := by
      rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply,
        Matrix.smul_apply, smul_eq_mul, smul_eq_mul, hb']
      ring
    rw [haff]
    exact sq_convex_comb_le ha hb hab _ _
  have hconst : β * (∑ j : r, ∑ k : s, |X k j|) =
      a * (β * ∑ j : r, ∑ k : s, |X k j|) + b * (β * ∑ j : r, ∑ k : s, |X k j|) := by
    rw [hb']; ring
  linarith

/-- **Separate convexity in the sparse code variable $X$**: for `0 ≤ β` and fixed `D`,
`X ↦ dictLearnObj Y β D X` is convex on `nonnegMatrixSet s r`. -/
theorem convexOn_dictLearnObj_right (Y : Matrix pq r ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (D : Matrix pq s ℝ) : ConvexOn ℝ (nonnegMatrixSet s r) (fun X ↦ dictLearnObj Y β D X) := by
  refine ⟨convex_nonnegMatrixSet, fun X₁ _ X₂ _ a b ha hb hab ↦ ?_⟩
  simp only [dictLearnObj_def, smul_eq_mul]
  have hb' : b = 1 - a := by linarith
  have hsq : (∑ i : pq, ∑ j : r, (Y i j - (D * (a • X₁ + b • X₂)) i j) ^ 2) ≤
      a * (∑ i : pq, ∑ j : r, (Y i j - (D * X₁) i j) ^ 2) +
        b * (∑ i : pq, ∑ j : r, (Y i j - (D * X₂) i j) ^ 2) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have haff : Y i j - (D * (a • X₁ + b • X₂)) i j =
        a * (Y i j - (D * X₁) i j) + b * (Y i j - (D * X₂) i j) := by
      rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply,
        Matrix.smul_apply, smul_eq_mul, smul_eq_mul, hb']
      ring
    rw [haff]
    exact sq_convex_comb_le ha hb hab _ _
  have hl1 : (∑ j : r, ∑ k : s, |(a • X₁ + b • X₂) k j|) ≤
      a * (∑ j : r, ∑ k : s, |X₁ k j|) + b * (∑ j : r, ∑ k : s, |X₂ k j|) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  linarith [mul_le_mul_of_nonneg_left hl1 hβ]

/-- **Joint non-convexity of dictionary learning**: on any nonempty finite index types `pq`, `s`,
`r` and for every `β : ℝ`, there exists an entrywise non-negative target matrix `Y` such that
`(D, X) ↦ dictLearnObj Y β D X` is not jointly convex on
`dictBoxSet pq s ×ˢ nonnegMatrixSet s r`. -/
theorem not_convexOn_dictLearnObj_joint [Nonempty pq] [Nonempty s] [Nonempty r] (β : ℝ) :
    ∃ Y : Matrix pq r ℝ, (∀ i j, 0 ≤ Y i j) ∧
      ¬ ConvexOn ℝ (dictBoxSet pq s ×ˢ nonnegMatrixSet s r)
        (fun p ↦ dictLearnObj Y β p.1 p.2) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty pq›; obtain ⟨k₀⟩ := ‹Nonempty s›; obtain ⟨j₀⟩ := ‹Nonempty r›
  let Y : Matrix pq r ℝ := Matrix.of fun i j ↦ if i = i₀ ∧ j = j₀ then 1 else 0
  let D₁ : Matrix pq s ℝ := Matrix.of fun i k ↦ if i = i₀ ∧ k = k₀ then 1 else 0
  let X₁ : Matrix s r ℝ := Matrix.of fun k j ↦ if k = k₀ ∧ j = j₀ then 1 else 0
  refine ⟨Y, fun i j ↦ by simp only [Y, Matrix.of_apply]; split_ifs <;> norm_num, fun hconv ↦ ?_⟩
  have hD₁ : D₁ ∈ dictBoxSet pq s := fun i k ↦ by
    simp only [D₁, Matrix.of_apply]; split_ifs <;> constructor <;> norm_num
  have hX₁ : X₁ ∈ nonnegMatrixSet s r := fun k j ↦ by
    simp only [X₁, Matrix.of_apply]; split_ifs <;> norm_num
  have hmul : D₁ * X₁ = Y := by
    ext i j; rw [Matrix.mul_apply, Finset.sum_eq_single k₀]
    · simp only [D₁, X₁, Y, Matrix.of_apply]
      by_cases hi : i = i₀ <;> by_cases hj : j = j₀ <;> simp [hi, hj]
    · intro k _ hk; simp [D₁, hk]
    · intro hk; exact absurd (Finset.mem_univ k₀) hk
  have hsumY : ∀ c : ℝ, (∑ i : pq, ∑ j : r, (c * Y i j) ^ 2) = c ^ 2 := fun c ↦ by
    rw [Finset.sum_eq_single i₀]
    · rw [Finset.sum_eq_single j₀]
      · simp [Y]
      · intro j _ hj; simp [Y, hj]
      · intro hj; exact absurd (Finset.mem_univ j₀) hj
    · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [Y, hi]
    · intro hi; exact absurd (Finset.mem_univ i₀) hi
  have hsumX₁ : ∀ c : ℝ, 0 ≤ c → (∑ j : r, ∑ k : s, |c * X₁ k j|) = c := fun c hc ↦ by
    rw [Finset.sum_eq_single j₀]
    · rw [Finset.sum_eq_single k₀]
      · simp [X₁, abs_of_nonneg hc]
      · intro k _ hk; simp [X₁, hk]
      · intro hk; exact absurd (Finset.mem_univ k₀) hk
    · intro j _ hj; exact Finset.sum_eq_zero fun k _ ↦ by simp [X₁, hj]
    · intro hj; exact absurd (Finset.mem_univ j₀) hj
  have hval₁ : dictLearnObj Y β D₁ X₁ = β := by
    have h1 := hsumX₁ 1 zero_le_one; simp only [one_mul] at h1
    simp [dictLearnObj_def, hmul, h1]
  have hval₀ : dictLearnObj Y β (0 : Matrix pq s ℝ) 0 = 1 / 2 := by
    have h0 := hsumY 1; simp only [one_mul, one_pow] at h0
    rw [dictLearnObj_zero_right, h0, mul_one]
  have hval_mid : dictLearnObj Y β ((1 / 2 : ℝ) • D₁) ((1 / 2 : ℝ) • X₁) = 9 / 32 + β / 2 := by
    have hprod : ((1 / 2 : ℝ) • D₁) * ((1 / 2 : ℝ) • X₁) = (1 / 4 : ℝ) • Y := by
      rw [Matrix.smul_mul, Matrix.mul_smul, hmul, smul_smul]; norm_num
    have hsub : ∀ i j, Y i j - ((1 / 4 : ℝ) • Y) i j = (3 / 4 : ℝ) * Y i j := fun i j ↦ by
      simp only [Matrix.smul_apply, smul_eq_mul]; ring
    rw [dictLearnObj_def, hprod]; simp_rw [hsub]; rw [hsumY (3 / 4)]
    have hl1 : (∑ j : r, ∑ k : s, |((1 / 2 : ℝ) • X₁) k j|) = 1 / 2 :=
      hsumX₁ (1 / 2) (by norm_num)
    rw [hl1]; ring
  have hineq := hconv.2 (x := (D₁, X₁)) ⟨hD₁, hX₁⟩
    (y := ((0 : Matrix pq s ℝ), (0 : Matrix s r ℝ)))
    ⟨zero_mem_dictBoxSet, zero_mem_nonnegMatrixSet⟩
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, smul_eq_mul, hval_mid, hval₁,
    hval₀] at hineq
  linarith

/-- Global optimality predicate for the non-negative patch dictionary learning problem over
`dictBoxSet pq s` and `nonnegMatrixSet s r`. -/
def IsDictLearnOptimal (Y : Matrix pq r ℝ) (β : ℝ) (D : Matrix pq s ℝ)
    (X : Matrix s r ℝ) : Prop :=
  D ∈ dictBoxSet pq s ∧ X ∈ nonnegMatrixSet s r ∧
    ∀ D' ∈ dictBoxSet pq s, ∀ X' ∈ nonnegMatrixSet s r,
      dictLearnObj Y β D X ≤ dictLearnObj Y β D' X'

lemma isDictLearnOptimal_def (Y : Matrix pq r ℝ) (β : ℝ) (D : Matrix pq s ℝ)
    (X : Matrix s r ℝ) :
    IsDictLearnOptimal Y β D X =
      (D ∈ dictBoxSet pq s ∧ X ∈ nonnegMatrixSet s r ∧
        ∀ D' ∈ dictBoxSet pq s, ∀ X' ∈ nonnegMatrixSet s r,
          dictLearnObj Y β D X ≤ dictLearnObj Y β D' X') := by rfl

@[simp, grind =]
lemma isDictLearnOptimal_iff {Y : Matrix pq r ℝ} {β : ℝ} {D : Matrix pq s ℝ}
    {X : Matrix s r ℝ} :
    IsDictLearnOptimal Y β D X ↔
      D ∈ dictBoxSet pq s ∧ X ∈ nonnegMatrixSet s r ∧
        ∀ D' ∈ dictBoxSet pq s, ∀ X' ∈ nonnegMatrixSet s r,
          dictLearnObj Y β D X ≤ dictLearnObj Y β D' X' := by rfl

/-- **Global minimizer attainment for patch dictionary learning**: for every training patch matrix
`Y` and regularization parameter `0 < β`, `dictLearnObj Y β` attains a global minimum over
`dictBoxSet pq s ×ˢ nonnegMatrixSet s r`. -/
theorem exists_isDictLearnOptimal (Y : Matrix pq r ℝ) {β : ℝ} (hβ : 0 < β) :
    ∃ (D : Matrix pq s ℝ) (X : Matrix s r ℝ), IsDictLearnOptimal Y β D X := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, dictLearnObj Y β (0 : Matrix pq s ℝ) (0 : Matrix s r ℝ) = M := ⟨_, rfl⟩
  let S : Set (Matrix pq s ℝ × Matrix s r ℝ) :=
    {p | p.1 ∈ dictBoxSet pq s ∧ p.2 ∈ nonnegMatrixSet s r ∧ dictLearnObj Y β p.1 p.2 ≤ M}
  have h0S : ((0 : Matrix pq s ℝ), (0 : Matrix s r ℝ)) ∈ S :=
    ⟨zero_mem_dictBoxSet, zero_mem_nonnegMatrixSet, hM.le⟩
  have hcont := continuous_dictLearnObj (s := s) Y β
  have hclosed : IsClosed S :=
    (isClosed_dictBoxSet.preimage continuous_fst).inter
      ((isClosed_nonnegMatrixSet.preimage continuous_snd).inter
        (isClosed_le hcont continuous_const))
  let B₂ : Set (Matrix s r ℝ) := {X : Matrix s r ℝ | ∀ k j, 0 ≤ X k j ∧ X k j ≤ M / β}
  have hB₂_compact : IsCompact B₂ := isCompact_matrix_Icc 0 (M / β)
  have hsub : S ⊆ dictBoxSet pq s ×ˢ B₂ := by
    rintro ⟨D, X⟩ ⟨hD, hX, hle⟩
    dsimp only at hD hX hle
    refine ⟨hD, fun k j ↦ ⟨hX k j, (le_div_iff₀ hβ).mpr ?_⟩⟩
    have hkj : |X k j| ≤ ∑ j' : r, ∑ k' : s, |X k' j'| :=
      (Finset.single_le_sum (fun k' _ ↦ abs_nonneg (X k' j)) (Finset.mem_univ k)).trans
        (Finset.single_le_sum (fun j' _ ↦ Finset.sum_nonneg fun k' _ ↦ abs_nonneg (X k' j'))
          (Finset.mem_univ j))
    have hfit_nn : 0 ≤ (1 / 2 : ℝ) * ∑ i : pq, ∑ j' : r, (Y i j' - (D * X) i j') ^ 2 :=
      mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hXK : X k j ≥ 0 := hX k j
    have hmul : X k j * β ≤ β * ∑ j' : r, ∑ k' : s, |X k' j'| := by
      rw [mul_comm, ← abs_of_nonneg hXK]
      exact mul_le_mul_of_nonneg_left hkj hβ.le
    rw [dictLearnObj_def] at hle
    linarith
  have hcompact : IsCompact S :=
    ((isCompact_dictBoxSet pq s).prod hB₂_compact).of_isClosed_subset hclosed hsub
  obtain ⟨⟨DStar, XStar⟩, hStar_S, hStar_min⟩ :=
    hcompact.exists_isMinOn ⟨((0 : Matrix pq s ℝ), (0 : Matrix s r ℝ)), h0S⟩ hcont.continuousOn
  rw [isMinOn_iff] at hStar_min
  refine ⟨DStar, XStar, hStar_S.1, hStar_S.2.1, fun D' hD' X' hX' ↦ ?_⟩
  by_cases hle : dictLearnObj Y β D' X' ≤ M
  · exact hStar_min (D', X') ⟨hD', hX', hle⟩
  · exact (hStar_min ((0 : Matrix pq s ℝ), (0 : Matrix s r ℝ)) h0S).trans
      (hM.trans_le (lt_of_not_ge hle).le)

end DictLearningOptimization

section AdmmReformulation

/-- Extended-real convex characteristic indicator $\chi_S(z)$ equal to `0` for `z ∈ S` and `⊤`
(`+∞`) for `z ∉ S`. -/
noncomputable def charIndicator {α : Type*} (S : Set α) (z : α) : EReal := by
  classical exact if z ∈ S then 0 else ⊤

lemma charIndicator_of_mem {α : Type*} {S : Set α} {z : α} (hz : z ∈ S) :
    charIndicator S z = 0 := by
  unfold charIndicator; simp [hz]

lemma charIndicator_of_notMem {α : Type*} {S : Set α} {z : α} (hz : z ∉ S) :
    charIndicator S z = ⊤ := by
  unfold charIndicator; simp [hz]

@[simp, grind =]
lemma charIndicator_eq_zero_iff {α : Type*} {S : Set α} {z : α} :
    charIndicator S z = 0 ↔ z ∈ S := by
  by_cases hz : z ∈ S <;> simp [charIndicator_of_mem, charIndicator_of_notMem, hz]

@[simp, grind =]
lemma charIndicator_eq_top_iff {α : Type*} {S : Set α} {z : α} :
    charIndicator S z = ⊤ ↔ z ∉ S := by
  by_cases hz : z ∈ S <;> simp [charIndicator_of_mem, charIndicator_of_notMem, hz]

lemma charIndicator_ne_bot {α : Type*} (S : Set α) (z : α) : charIndicator S z ≠ ⊥ := by
  by_cases hz : z ∈ S <;> simp [charIndicator_of_mem, charIndicator_of_notMem, hz]

variable {pq s r : Type*} [Fintype s] [Fintype r]

/-- Separable regularization and constraint indicator block
$\beta \sum_{j=1}^r \|x_j\|_1 + \chi_{\mathcal{D}}(D) + \chi_{\mathbb{R}_+^{s \times r}}(X)$ in the
ADMM dictionary learning splitting. -/
noncomputable def dictLearnRegBlock (β : ℝ) (D : Matrix pq s ℝ) (X : Matrix s r ℝ) : EReal :=
  ((β * ∑ j : r, ∑ k : s, |X k j| : ℝ) : EReal) +
    charIndicator (dictBoxSet pq s) D + charIndicator (nonnegMatrixSet s r) X

lemma dictLearnRegBlock_def (β : ℝ) (D : Matrix pq s ℝ) (X : Matrix s r ℝ) :
    dictLearnRegBlock β D X =
      ((β * ∑ j : r, ∑ k : s, |X k j| : ℝ) : EReal) +
        charIndicator (dictBoxSet pq s) D + charIndicator (nonnegMatrixSet s r) X := by rfl

variable [Fintype pq]

/-- Auxiliary data-fidelity block $\frac{1}{2}\|Y - U V\|_F^2$ in the ADMM dictionary learning
splitting. -/
noncomputable def dictLearnFitBlock (Y : Matrix pq r ℝ) (U : Matrix pq s ℝ)
    (V : Matrix s r ℝ) : EReal :=
  (((1 / 2 : ℝ) * ∑ i : pq, ∑ j : r, (Y i j - (U * V) i j) ^ 2 : ℝ) : EReal)

lemma dictLearnFitBlock_def (Y : Matrix pq r ℝ) (U : Matrix pq s ℝ) (V : Matrix s r ℝ) :
    dictLearnFitBlock Y U V =
      (((1 / 2 : ℝ) * ∑ i : pq, ∑ j : r, (Y i j - (U * V) i j) ^ 2 : ℝ) : EReal) := by rfl

/-- Full separable ADMM objective
$\frac{1}{2}\|Y - U V\|_F^2 + \beta \sum_{j=1}^r \|x_j\|_1 + \chi_{\mathcal{D}}(D) +
\chi_{\mathbb{R}_+^{s \times r}}(X)$ over $(D, X, U, V)$. -/
noncomputable def dictLearnAdmmObj (Y : Matrix pq r ℝ) (β : ℝ) (D : Matrix pq s ℝ)
    (X : Matrix s r ℝ) (U : Matrix pq s ℝ) (V : Matrix s r ℝ) : EReal :=
  dictLearnFitBlock Y U V + dictLearnRegBlock β D X

lemma dictLearnAdmmObj_def (Y : Matrix pq r ℝ) (β : ℝ) (D : Matrix pq s ℝ)
    (X : Matrix s r ℝ) (U : Matrix pq s ℝ) (V : Matrix s r ℝ) :
    dictLearnAdmmObj Y β D X U V = dictLearnFitBlock Y U V + dictLearnRegBlock β D X := by rfl

/-- On feasible pairs `(D, X) ∈ dictBoxSet pq s ×ˢ nonnegMatrixSet s r` with consensus `U = D` and
`V = X`, `dictLearnAdmmObj` agrees with `(dictLearnObj Y β D X : EReal)`. -/
theorem dictLearnAdmmObj_of_mem (Y : Matrix pq r ℝ) (β : ℝ) {D : Matrix pq s ℝ}
    {X : Matrix s r ℝ} (hD : D ∈ dictBoxSet pq s) (hX : X ∈ nonnegMatrixSet s r) :
    dictLearnAdmmObj Y β D X D X = (dictLearnObj Y β D X : EReal) := by
  rw [dictLearnAdmmObj_def, dictLearnFitBlock_def, dictLearnRegBlock_def,
    charIndicator_of_mem hD, charIndicator_of_mem hX, add_zero, add_zero, ← EReal.coe_add,
    ← dictLearnObj_def]

/-- Whenever `D ∉ dictBoxSet pq s` or `X ∉ nonnegMatrixSet s r`, `dictLearnAdmmObj Y β D X U V = ⊤`.
-/
theorem dictLearnAdmmObj_eq_top_of_notMem (Y : Matrix pq r ℝ) (β : ℝ) {D : Matrix pq s ℝ}
    {X : Matrix s r ℝ} (U : Matrix pq s ℝ) (V : Matrix s r ℝ)
    (hnot : ¬ (D ∈ dictBoxSet pq s ∧ X ∈ nonnegMatrixSet s r)) :
    dictLearnAdmmObj Y β D X U V = ⊤ := by
  rw [dictLearnAdmmObj_def, dictLearnFitBlock_def, dictLearnRegBlock_def]
  by_cases hD : D ∈ dictBoxSet pq s
  · have hX : X ∉ nonnegMatrixSet s r := fun hX ↦ hnot ⟨hD, hX⟩
    rw [charIndicator_of_mem hD, charIndicator_of_notMem hX, add_zero,
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
  · rw [charIndicator_of_notMem hD, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
      EReal.top_add_of_ne_bot (charIndicator_ne_bot _ _),
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]

/-- **Exact equivalence between constrained patch dictionary learning and two-block ADMM
splitting**: `(DStar, XStar)` satisfies `IsDictLearnOptimal Y β DStar XStar` if and only if
`(DStar, XStar, DStar, XStar)` globally minimizes `dictLearnAdmmObj Y β` over all quadruples
`(D, X, U, V)` satisfying the consensus constraints `D = U ∧ X = V`. -/
theorem isDictLearnOptimal_iff_admm (Y : Matrix pq r ℝ) (β : ℝ)
    (DStar : Matrix pq s ℝ) (XStar : Matrix s r ℝ) :
    IsDictLearnOptimal Y β DStar XStar ↔
      ∀ (D : Matrix pq s ℝ) (X : Matrix s r ℝ) (U : Matrix pq s ℝ) (V : Matrix s r ℝ),
        D = U ∧ X = V →
          dictLearnAdmmObj Y β DStar XStar DStar XStar ≤ dictLearnAdmmObj Y β D X U V := by
  constructor
  · rintro ⟨hDStar, hXStar, hmin⟩ D X _ _ ⟨rfl, rfl⟩
    rw [dictLearnAdmmObj_of_mem Y β hDStar hXStar]
    by_cases hfeas : D ∈ dictBoxSet pq s ∧ X ∈ nonnegMatrixSet s r
    · rw [dictLearnAdmmObj_of_mem Y β hfeas.1 hfeas.2, EReal.coe_le_coe_iff]
      exact hmin D hfeas.1 X hfeas.2
    · rw [dictLearnAdmmObj_eq_top_of_notMem Y β D X hfeas]
      exact le_top
  · intro hmin
    have hfeasStar : DStar ∈ dictBoxSet pq s ∧ XStar ∈ nonnegMatrixSet s r := by
      by_contra hnot
      have hle0 := hmin 0 0 0 0 ⟨rfl, rfl⟩
      rw [dictLearnAdmmObj_eq_top_of_notMem Y β DStar XStar hnot,
        dictLearnAdmmObj_of_mem Y β zero_mem_dictBoxSet zero_mem_nonnegMatrixSet] at hle0
      exact EReal.coe_ne_top _ (top_unique hle0)
    refine ⟨hfeasStar.1, hfeasStar.2, fun D hD X hX ↦ ?_⟩
    have hle := hmin D X D X ⟨rfl, rfl⟩
    rwa [dictLearnAdmmObj_of_mem Y β hfeasStar.1 hfeasStar.2,
      dictLearnAdmmObj_of_mem Y β hD hX, EReal.coe_le_coe_iff] at hle

end AdmmReformulation

/-! ### 5. Concrete `Fin 2` non-vacuity witnesses -/

section FinTwoWitnesses

/-- Concrete sparse non-negative LASSO witness on `Fin 2`: for $A = I_2$,
$b = (3, \tfrac{1}{2})^\top$, and $\lambda = 1$, the sparse vector $x^* = (2, 0)^\top$ with
$\|x^*\|_0 = 1$ is globally optimal for `nnLassoObj` and has objective value $\frac{21}{8}$. -/
theorem isNNLassoOptimal_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let b : EuclideanSpace ℝ (Fin 2) := !₂[3, (1 / 2 : ℝ)]
    let xStar : EuclideanSpace ℝ (Fin 2) := !₂[2, 0]
    IsNNLassoOptimal A b 1 xStar ∧ nnzVec (fun k ↦ xStar k) = 1 ∧
      nnLassoObj A b 1 xStar = 21 / 8 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [isNNLassoOptimal_iff_kkt]
    refine ⟨?_, ?_, ?_⟩
    · rw [ProperCone.mem_nonnegOrthant_iff]
      intro k; fin_cases k <;> norm_num
    · intro k
      fin_cases k <;>
        · rw [show (NNLS.primalGrad (1 : Matrix (Fin 2) (Fin 2) ℝ) !₂[3, (1 / 2 : ℝ)] !₂[2, 0]) _ =
            (NNLS.primalGrad (1 : Matrix (Fin 2) (Fin 2) ℝ) !₂[3, (1 / 2 : ℝ)] !₂[2, 0]).ofLp _ from
            rfl, NNLS.primalGrad_apply]
          simp [PiLp.inner_apply, Matrix.one_apply]
          norm_num
    · intro k
      fin_cases k
      · dsimp only
        rw [NNLS.primalGrad_apply]
        simp [PiLp.inner_apply, Matrix.one_apply]
        norm_num
      · simp
  · classical
    rw [nnzVec_eq_card_filter]
    have hfilt : (Finset.univ.filter fun k : Fin 2 ↦ (!₂[2, 0] : EuclideanSpace ℝ (Fin 2)) k ≠ 0) =
        {0} := by
      ext k; fin_cases k <;> simp
    rw [hfilt, Finset.card_singleton]
  · rw [nnLassoObj_eq_of_mem_nonnegOrthant _ _ _
      (by rw [ProperCone.mem_nonnegOrthant_iff]; intro k; fin_cases k <;> norm_num),
      NNLS.primalObj_def, EuclideanSpace.real_norm_sq_eq]
    simp [Fin.sum_univ_two]
    norm_num

/-- Concrete $4 \times 4$ partitioned image (`mp = 2, p = 2, nq = 2, q = 2`) and $2$-atom patch
dictionary witness instantiating `patchify`, `globalPatchDict`, `dictBoxSet`, `nonnegMatrixSet`,
and `dictLearnObj`. -/
theorem patch_dictionary_fin_two_witness :
    ∃ (D : Matrix (Fin 2 × Fin 2) (Fin 2) ℝ)
      (X : Matrix (Fin 2) (Fin 2 × Fin 2) ℝ)
      (Y : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ),
      D ∈ dictBoxSet (Fin 2 × Fin 2) (Fin 2) ∧
      X ∈ nonnegMatrixSet (Fin 2) (Fin 2 × Fin 2) ∧
      Y ≠ 0 ∧
      patchify 2 2 2 2 Y = D * X ∧
      Y.vec = globalPatchDict 2 2 D *ᵥ X.vec ∧
      dictLearnObj (patchify 2 2 2 2 Y) 1 D X = 3 := by
  let D : Matrix (Fin 2 × Fin 2) (Fin 2) ℝ :=
    Matrix.of fun u k ↦ if (k = 0 ∧ u.2 = 0) ∨ (k = 1 ∧ u.2 = 1) then 1 else 0
  let X : Matrix (Fin 2) (Fin 2 × Fin 2) ℝ :=
    Matrix.of fun k v ↦ if k = 0 ∧ v = (0, 0) then 2 else if k = 1 ∧ v = (1, 1) then 1 else 0
  let Y : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := (patchify 2 2 2 2).symm (D * X)
  have hpatch : patchify 2 2 2 2 Y = D * X := LinearEquiv.apply_symm_apply _ _
  refine ⟨D, X, Y, ?_, ?_, ?_, hpatch, vec_eq_globalPatchDict_mulVec_of_patchify_eq hpatch, ?_⟩
  · intro u k
    simp only [D, Matrix.of_apply]
    split_ifs <;> constructor <;> norm_num
  · intro k v
    simp only [X, Matrix.of_apply]
    split_ifs <;> norm_num
  · intro hY0
    have hentry : Y (0, 0) (0, 0) = 2 := by
      simp [Y, D, X, Matrix.mul_apply]
    rw [hY0, Matrix.zero_apply] at hentry
    norm_num at hentry
  · rw [dictLearnObj_def, hpatch]
    simp_rw [sub_self]
    have hfit : (∑ i : Fin 2 × Fin 2, ∑ j : Fin 2 × Fin 2, (0 : ℝ) ^ 2) = 0 := by simp
    have hl1 : (∑ v : Fin 2 × Fin 2, ∑ k : Fin 2, |X k v|) = 3 := by
      rw [Fintype.sum_prod_type]
      simp [X, Fin.sum_univ_two]
      norm_num
    rw [hfit, hl1]
    norm_num

end FinTwoWitnesses

end Papers.arxiv_2312_03180
