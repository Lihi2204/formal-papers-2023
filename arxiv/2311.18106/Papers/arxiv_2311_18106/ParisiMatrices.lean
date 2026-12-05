module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Generic proving of
   replica symmetry breaking", arXiv:2311.18106 (v1), https://arxiv.org/abs/2311.18106. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_18106.BilinearModel

/-!
# Parisi Hierarchical Block Matrices, Eigenvalue Spectra, and Overlap Trace Limits

Formalizes the $1$-RSB, $2$-RSB, and general $r$-RSB hierarchical Parisi block matrices, their
eigenspaces and eigenvalue spectra, exact spectral trace formulas, $n_r \to 0$ overlap trace limits
$I_{Q, P}^{(1)}$, $I_{Q, P}^{(2)}$, and $I_{Q, P}^{(r)}$, and block-sum quadratic form
decompositions $g_{\mathrm{tot}}$ from Sections 2.2.1, 2.2.2, and 2.2.3 of Mihailo Stojnic,
*Generic proving of replica symmetry breaking*, `arXiv:2311.18106v1`.

All results are proved under standard Lean axioms.

## Main declarations

- `blockReplicaOverlap`: replica overlap Gram matrix
  $Q_{a, b} = \langle \mathbf{y}^{(I_2(a))}, \mathbf{y}^{(I_2(b))} \rangle$ on any index type `ι`.
- `parisiMatrix1RSB`, `parisiEig1_1`, `parisiEig1_2`, `parisiEig1_3`,
  `mulVec_parisiMatrix1RSB_ones`, `mulVec_parisiMatrix1RSB_blockConst`,
  `mulVec_parisiMatrix1RSB_withinBlock`, `trace_parisiMatrix1RSB_mul`, `parisiTraceSum1RSB`,
  `parisiIqp1`, `tendsto_parisiIqp1_nr_zero`, `quadForm_parisiMatrix1RSB_eq`:
  $1$-RSB hierarchical matrix on `Fin k₁ × Fin m₁`, eigenspaces, trace product, $n_r \to 0$ limit
  $I_{Q, P}^{(1)}$, and block-sum quadratic form $g_{\mathrm{tot}}^{(1)}$.
- `parisiMatrix2RSB`, `parisiEig2_1`, `parisiEig2_2`, `parisiEig2_3`, `parisiEig2_4`,
  `mulVec_parisiMatrix2RSB_ones`, `mulVec_parisiMatrix2RSB_ones_ne_printedBeta`,
  `mulVec_parisiMatrix2RSB_level1BlockConst`, `mulVec_parisiMatrix2RSB_level2BlockConst`,
  `mulVec_parisiMatrix2RSB_withinLevel2Block`, `trace_parisiMatrix2RSB_mul`, `parisiTraceSum2RSB`,
  `parisiIqp2`, `tendsto_parisiIqp2_nr_zero`, `quadForm_parisiMatrix2RSB_eq`:
  $2$-RSB hierarchical matrix on `Fin k₁ × Fin k₂ × Fin m₂`, four eigenspaces, top-eigenvalue
  errata counterexample, trace product, $n_r \to 0$ limit $I_{Q, P}^{(2)}$, and block-sum
  quadratic form $g_{\mathrm{tot}}^{(2)}$.
- `parisiTraceLimitCore`, `parisiIqpR`, `parisiEigLevel`, `parisiEigTop`, `parisiEigR`,
  `parisiMultLevel`, `parisiTraceSumRRSB`, `parisiTraceSumRRSB_div_nr`,
  `tendsto_parisiIqpR_nr_zero`:
  general $r$-RSB eigenvalue spectrum, summation-by-parts trace division by $n_r$, and $n_r \to 0$
  limit $I_{Q, P}^{(r)}$.
- `ParisiTree`, `parisiTreeEquivFin`, `parisiNatBlockSizes`, `parisiMatrixR`, `parisiMatrixRFin`,
  `parisiMatrixR_one_eq_parisiMatrix1RSB`, `parisiMatrixR_two_eq_parisiMatrix2RSB`,
  `trace_parisiMatrixR_mul_eq_parisiTraceSumRRSB`:
  general $r$-RSB hierarchical replica tree, integer block-size hierarchy, finite $n_r \times n_r$
  hierarchical matrix $P^{(r)}$, specializations at $r = 1, 2$, exact trace product identity, and
  inductive block-sum quadratic form reduction.

## Source correspondence

- Section 2.2.1: `\label{eq:Qsaddle1rsbsqrt}`, `\label{eq:g3totsqrt}`.
- Section 2.2.2: `\label{eq:2rsbQsaddle2rsbsqrt}`, `\label{eq:2rsbg3totsqrt}`.
- Section 2.2.3: `\label{eq:rrsbQsaddle2rsbsqrt}`, `\label{eq:2rsbg3tot1sqrt}`.

## Formalization Notes

In `genprovrsb.tex` (`arXiv:2311.18106v1`), lines 1134, 1141, 1468,
and 1477 print $n_r \beta p_0$ (or
$n_r \beta \bar{q}_0$) in the top eigenvalue; lines 880 and 1169 use the true $n_r p_0$ (and
$n_r \bar{q}_0$), witnessed by `mulVec_parisiMatrix2RSB_ones` and
`mulVec_parisiMatrix2RSB_ones_ne_printedBeta`.
-/

@[expose] public section

open Filter Finset Matrix Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2311_18106

/-! ### 1. Indexed Replica Overlap Matrices and Block Sum Helpers -/

/-- Replica overlap Gram matrix $Q = Y^T Y \in \mathbb{R}^{\iota \times \iota}$ indexed by `ι`. -/
def blockReplicaOverlap {ι : Type*} {m l : ℕ} (y : Fin l → Fin m → ℝ) (I₂ : ι → Fin l) :
    Matrix ι ι ℝ := Matrix.of fun a b ↦ vecDot (y (I₂ a)) (y (I₂ b))
/-- Definitional expansion of `blockReplicaOverlap`. -/
theorem blockReplicaOverlap_def {ι : Type*} {m l : ℕ} (y : Fin l → Fin m → ℝ) (I₂ : ι → Fin l) :
    blockReplicaOverlap y I₂ = Matrix.of fun a b ↦ vecDot (y (I₂ a)) (y (I₂ b)) := rfl
/-- Entrywise evaluation of `blockReplicaOverlap`. -/
@[simp, grind =] theorem blockReplicaOverlap_apply {ι : Type*} {m l : ℕ} (y : Fin l → Fin m → ℝ)
    (I₂ : ι → Fin l) (a b : ι) : blockReplicaOverlap y I₂ a b = vecDot (y (I₂ a)) (y (I₂ b)) := rfl
/-- The indexed replica overlap matrix `blockReplicaOverlap y I₂` is symmetric. -/
theorem blockReplicaOverlap_isSymm {ι : Type*} {m l : ℕ} (y : Fin l → Fin m → ℝ)
    (I₂ : ι → Fin l) : (blockReplicaOverlap y I₂).IsSymm := by
  ext a b; simp [blockReplicaOverlap, vecDot_comm]
/-- For a unit-norm family `y`, every diagonal entry of `blockReplicaOverlap y I₂` equals `1`. -/
theorem blockReplicaOverlap_diag_of_unitNorm {ι : Type*} {m l : ℕ} {y : Fin l → Fin m → ℝ}
    (hy : IsUnitNormFamily y) (I₂ : ι → Fin l) (a : ι) : blockReplicaOverlap y I₂ a a = 1 := by
  rw [blockReplicaOverlap_apply, vecDot_self_eq_vecNormSq]
  exact isUnitNormVec_iff_vecNormSq.mp (hy (I₂ a))
/-- On `Fin n_r`, `blockReplicaOverlap` coincides definitionally with `replicaOverlapQ`. -/
theorem blockReplicaOverlap_eq_replicaOverlapQ {m l n_r : ℕ} (y : Fin l → Fin m → ℝ)
    (I₂ : Fin n_r → Fin l) : blockReplicaOverlap y I₂ = replicaOverlapQ y I₂ := rfl
/-- On `Fin n_r`, `blockReplicaOverlap` coincides definitionally with `replicaOverlapP`. -/
theorem blockReplicaOverlap_eq_replicaOverlapP {n l n_r : ℕ} (x : Fin l → Fin n → ℝ)
    (I₁ : Fin n_r → Fin l) : blockReplicaOverlap x I₁ = replicaOverlapP x I₁ := rfl

private lemma sum_ite_eq_const {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι) (c : ℝ) :
    (∑ b : ι, if a = b then c else 0) = c := by simp

private lemma sum_ite_eq_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι) (c : ℝ) (v : ι → ℝ) : (∑ b : ι, (if a = b then c else 0) * v b) = c * v a := by
  have h : (∑ b : ι, (if a = b then c else 0) * v b) = ∑ b : ι, if a = b then c * v b else 0 :=
    Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> ring
  rw [h]; simp

private lemma sum_ite_fst_mul_fst {κ τ : Type*} [Fintype κ] [DecidableEq κ] [Fintype τ]
    (a : κ × τ) (c : ℝ) (v : κ → ℝ) :
    (∑ b : κ × τ, (if a.1 = b.1 then c else 0) * v b.1) = (Fintype.card τ : ℝ) * c * v a.1 := by
  rw [Fintype.sum_prod_type]
  have h : (∑ i : κ, ∑ _ : τ, (if a.1 = i then c else 0) * v i) =
      ∑ i : κ, if a.1 = i then (Fintype.card τ : ℝ) * c * v i else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; split_ifs <;> ring
  rw [h, Finset.sum_ite_eq, ite_eq_left_iff.mpr fun h' ↦ absurd (Finset.mem_univ a.1) h']

private lemma sum_ite_fst_const {κ τ : Type*} [Fintype κ] [DecidableEq κ] [Fintype τ]
    (a : κ × τ) (c : ℝ) : (∑ b : κ × τ, if a.1 = b.1 then c else 0) = (Fintype.card τ : ℝ) * c := by
  simpa only [mul_one] using sum_ite_fst_mul_fst a c (fun _ ↦ 1)

private lemma sum_ite_fst_mul_zero {κ τ : Type*} [Fintype κ] [DecidableEq κ] [Fintype τ]
    (a : κ × τ) (c : ℝ) {w : κ × τ → ℝ} (hw : ∀ i : κ, ∑ j : τ, w (i, j) = 0) :
    (∑ b : κ × τ, (if a.1 = b.1 then c else 0) * w b) = 0 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hi : a.1 = i <;> simp [hi, ← Finset.mul_sum, hw i]

private lemma sum_ite_eq_vecDot_of_unitNorm {ι : Type*} [Fintype ι] [DecidableEq ι] {m l : ℕ}
    (c : ℝ) {y : Fin l → Fin m → ℝ} (hy : IsUnitNormFamily y) (I₂ : ι → Fin l) :
    (∑ a : ι, ∑ b : ι, (if a = b then c else 0) * vecDot (y (I₂ b)) (y (I₂ a))) =
      (Fintype.card ι : ℝ) * c := by
  have hinner : ∀ a : ι,
      (∑ b : ι, (if a = b then c else 0) * vecDot (y (I₂ b)) (y (I₂ a))) = c := fun a ↦ by
    rw [sum_ite_eq_mul, vecDot_self_eq_vecNormSq,
      isUnitNormVec_iff_vecNormSq.mp (hy (I₂ a)), mul_one]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma sum_all_vecDot_eq_vecNormSq {ι : Type*} [Fintype ι] {m l : ℕ}
    (c : ℝ) (y : Fin l → Fin m → ℝ) (I₂ : ι → Fin l) :
    (∑ a : ι, ∑ b : ι, c * vecDot (y (I₂ b)) (y (I₂ a))) =
      c * vecNormSq (fun i : Fin m ↦ ∑ a : ι, y (I₂ a) i) := by
  simp_rw [← Finset.mul_sum, vecDot_def, vecNormSq_def, sq, Fintype.sum_mul_sum]; congr 1
  rw [eq_comm, Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma sum_fst_eq_vecDot_eq_sum_vecNormSq {κ τ : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype τ] {m l : ℕ} (c : ℝ) (y : Fin l → Fin m → ℝ) (I₂ : κ × τ → Fin l) :
    (∑ a : κ × τ, ∑ b : κ × τ, (if a.1 = b.1 then c else 0) * vecDot (y (I₂ b)) (y (I₂ a))) =
      c * ∑ u : κ, vecNormSq (fun i : Fin m ↦ ∑ v : τ, y (I₂ (u, v)) i) := by
  simp_rw [Fintype.sum_prod_type]
  have hswap :
      (∑ u₁ : κ, ∑ v₁ : τ, ∑ u₂ : κ, ∑ v₂ : τ,
          (if u₁ = u₂ then c else 0) * vecDot (y (I₂ (u₂, v₂))) (y (I₂ (u₁, v₁)))) =
        ∑ u₁ : κ, ∑ u₂ : κ, (if u₁ = u₂ then
          ∑ v₁ : τ, ∑ v₂ : τ, c * vecDot (y (I₂ (u₂, v₂))) (y (I₂ (u₁, v₁))) else 0) := by
    refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u₂ _ ↦ by split_ifs <;> simp
  rw [hswap]; simp_rw [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ ↦ sum_all_vecDot_eq_vecNormSq c y (fun v : τ ↦ I₂ (u, v))

/-! ### 2. $1$-RSB Parisi Hierarchical Matrix, Spectrum, Trace Limit, and Quadratic Form -/

/-- The $1$-RSB Parisi hierarchical block matrix indexed by `Fin k₁ × Fin m₁` ($n_r = k_1 m_1$). -/
def parisiMatrix1RSB (k₁ m₁ : ℕ) (p₁ p₀ : ℝ) : Matrix (Fin k₁ × Fin m₁) (Fin k₁ × Fin m₁) ℝ :=
  Matrix.of fun a b ↦ (if a = b then 1 - p₁ else 0) + (if a.1 = b.1 then p₁ - p₀ else 0) + p₀
/-- Definitional expansion of `parisiMatrix1RSB`. -/
theorem parisiMatrix1RSB_def (k₁ m₁ : ℕ) (p₁ p₀ : ℝ) :
    parisiMatrix1RSB k₁ m₁ p₁ p₀ = Matrix.of fun a b ↦
      (if a = b then 1 - p₁ else 0) + (if a.1 = b.1 then p₁ - p₀ else 0) + p₀ := rfl
/-- Entrywise evaluation of `parisiMatrix1RSB`. -/
@[simp, grind =] theorem parisiMatrix1RSB_apply (k₁ m₁ : ℕ) (p₁ p₀ : ℝ) (a b : Fin k₁ × Fin m₁) :
    parisiMatrix1RSB k₁ m₁ p₁ p₀ a b =
      (if a = b then 1 - p₁ else 0) + (if a.1 = b.1 then p₁ - p₀ else 0) + p₀ := rfl
/-- The $1$-RSB Parisi matrix `parisiMatrix1RSB k₁ m₁ p₁ p₀` is symmetric. -/
theorem parisiMatrix1RSB_isSymm (k₁ m₁ : ℕ) (p₁ p₀ : ℝ) :
    (parisiMatrix1RSB k₁ m₁ p₁ p₀).IsSymm := by
  ext a b; simp only [Matrix.transpose_apply, parisiMatrix1RSB_apply, eq_comm]
/-- Every diagonal entry of `parisiMatrix1RSB k₁ m₁ p₁ p₀` equals `1`. -/
theorem parisiMatrix1RSB_diag (k₁ m₁ : ℕ) (p₁ p₀ : ℝ) (a : Fin k₁ × Fin m₁) :
    parisiMatrix1RSB k₁ m₁ p₁ p₀ a a = 1 := by simp only [parisiMatrix1RSB_apply, ite_true]; ring

/-- First $1$-RSB eigenvalue $\lambda_1^{(1)} = 1 - p_1$ (multiplicity $n_r - n_r / m_1$). -/
def parisiEig1_1 (p₁ : ℝ) : ℝ := 1 - p₁
/-- Definitional expansion of `parisiEig1_1`. -/
theorem parisiEig1_1_def (p₁ : ℝ) : parisiEig1_1 p₁ = 1 - p₁ := rfl
/-- Second $1$-RSB eigenvalue $\lambda_2^{(1)} = (1 - p_1) + m_1 (p_1 - p_0)$. -/
def parisiEig1_2 (m₁ p₁ p₀ : ℝ) : ℝ := (1 - p₁) + m₁ * (p₁ - p₀)
/-- Definitional expansion of `parisiEig1_2`. -/
theorem parisiEig1_2_def (m₁ p₁ p₀ : ℝ) : parisiEig1_2 m₁ p₁ p₀ = (1 - p₁) + m₁ * (p₁ - p₀) := rfl
/-- Third $1$-RSB eigenvalue $\lambda_3^{(1)} = (1 - p_1) + m_1 (p_1 - p_0) + n_r p_0$. -/
def parisiEig1_3 (n_r m₁ p₁ p₀ : ℝ) : ℝ := (1 - p₁) + m₁ * (p₁ - p₀) + n_r * p₀
/-- Definitional expansion of `parisiEig1_3`. -/
theorem parisiEig1_3_def (n_r m₁ p₁ p₀ : ℝ) :
    parisiEig1_3 n_r m₁ p₁ p₀ = (1 - p₁) + m₁ * (p₁ - p₀) + n_r * p₀ := rfl

/-- The all-ones vector on `Fin k₁ × Fin m₁` is an eigenvector of `parisiMatrix1RSB k₁ m₁ p₁ p₀`
with eigenvalue `parisiEig1_3 (k₁ * m₁ : ℝ) (m₁ : ℝ) p₁ p₀`. -/
theorem mulVec_parisiMatrix1RSB_ones (k₁ m₁ : ℕ) (p₁ p₀ : ℝ) :
    (parisiMatrix1RSB k₁ m₁ p₁ p₀).mulVec (fun _ ↦ 1) =
      parisiEig1_3 ((k₁ : ℝ) * (m₁ : ℝ)) (m₁ : ℝ) p₁ p₀ • (fun _ ↦ 1) := by
  ext a
  simp only [mulVec, dotProduct, parisiMatrix1RSB_apply, Pi.smul_apply, smul_eq_mul, mul_one,
    Finset.sum_add_distrib, sum_ite_eq_const a (1 - p₁), sum_ite_fst_const a (p₁ - p₀),
    Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul, parisiEig1_3]

/-- Every block-constant zero-sum vector `a ↦ v a.1` (with $\sum_{i=1}^{k_1} v_i = 0$) is an
eigenvector of `parisiMatrix1RSB k₁ m₁ p₁ p₀` with eigenvalue `parisiEig1_2 (m₁ : ℝ) p₁ p₀`. -/
theorem mulVec_parisiMatrix1RSB_blockConst (k₁ m₁ : ℕ) (p₁ p₀ : ℝ) {v : Fin k₁ → ℝ}
    (hv : ∑ i : Fin k₁, v i = 0) :
    (parisiMatrix1RSB k₁ m₁ p₁ p₀).mulVec (fun a ↦ v a.1) =
      parisiEig1_2 (m₁ : ℝ) p₁ p₀ • (fun a ↦ v a.1) := by
  ext a
  simp only [mulVec, dotProduct, parisiMatrix1RSB_apply, Pi.smul_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib, sum_ite_eq_mul a (1 - p₁) (fun b ↦ v b.1),
    sum_ite_fst_mul_fst a (p₁ - p₀) v, Fintype.card_fin, parisiEig1_2]
  have hall : (∑ b : Fin k₁ × Fin m₁, p₀ * v b.1) = 0 := by
    rw [Fintype.sum_prod_type]
    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, ← Finset.mul_sum, hv, mul_zero]
  rw [hall]; ring

/-- Every within-block zero-sum vector `w : Fin k₁ × Fin m₁ → ℝ` (satisfying
$\sum_{j=1}^{m_1} w_{i, j} = 0$ for all $i \in \mathrm{Fin}\,k_1$) is an eigenvector of
`parisiMatrix1RSB k₁ m₁ p₁ p₀` with eigenvalue `parisiEig1_1 p₁`. -/
theorem mulVec_parisiMatrix1RSB_withinBlock (k₁ m₁ : ℕ) (p₁ p₀ : ℝ)
    {w : Fin k₁ × Fin m₁ → ℝ} (hw : ∀ i : Fin k₁, ∑ j : Fin m₁, w (i, j) = 0) :
    (parisiMatrix1RSB k₁ m₁ p₁ p₀).mulVec w = parisiEig1_1 p₁ • w := by
  ext a
  simp only [mulVec, dotProduct, parisiMatrix1RSB_apply, Pi.smul_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib, sum_ite_eq_mul a (1 - p₁) w, sum_ite_fst_mul_zero a (p₁ - p₀) hw,
    parisiEig1_1]
  have hall : (∑ b : Fin k₁ × Fin m₁, p₀ * w b) = 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun i _ ↦ by rw [← Finset.mul_sum, hw i, mul_zero]
  rw [hall]; ring

/-- Exact spectral trace formula for the product of two $1$-RSB Parisi matrices
`parisiMatrix1RSB k₁ m₁ q₁ q₀` and `parisiMatrix1RSB k₁ m₁ p₁ p₀`. -/
theorem trace_parisiMatrix1RSB_mul (k₁ m₁ : ℕ) (q₁ q₀ p₁ p₀ : ℝ) :
    Matrix.trace (parisiMatrix1RSB k₁ m₁ q₁ q₀ * parisiMatrix1RSB k₁ m₁ p₁ p₀) =
      ((k₁ * m₁ : ℝ) - (k₁ : ℝ)) * (parisiEig1_1 q₁ * parisiEig1_1 p₁) +
        ((k₁ : ℝ) - 1) * (parisiEig1_2 (m₁ : ℝ) q₁ q₀ * parisiEig1_2 (m₁ : ℝ) p₁ p₀) +
        parisiEig1_3 (k₁ * m₁ : ℝ) (m₁ : ℝ) q₁ q₀ *
          parisiEig1_3 (k₁ * m₁ : ℝ) (m₁ : ℝ) p₁ p₀ := by
  let A : ℝ := (1 - q₁) * (1 - p₁) + (1 - q₁) * (p₁ - p₀) + (q₁ - q₀) * (1 - p₁) +
    (1 - q₁) * p₀ + q₀ * (1 - p₁)
  let B : ℝ := (q₁ - q₀) * (p₁ - p₀) + (q₁ - q₀) * p₀ + q₀ * (p₁ - p₀)
  have hrow : ∀ a : Fin k₁ × Fin m₁,
      (parisiMatrix1RSB k₁ m₁ q₁ q₀ * parisiMatrix1RSB k₁ m₁ p₁ p₀) a a =
        A + (m₁ : ℝ) * B + (k₁ : ℝ) * (m₁ : ℝ) * (q₀ * p₀) := fun a ↦ by
    rw [Matrix.mul_apply]
    have hpoint : ∀ b : Fin k₁ × Fin m₁,
        parisiMatrix1RSB k₁ m₁ q₁ q₀ a b * parisiMatrix1RSB k₁ m₁ p₁ p₀ b a =
          (if a = b then A else 0) + (if a.1 = b.1 then B else 0) + q₀ * p₀ := by
      rintro ⟨b₁, b₂⟩; rcases a with ⟨a₁, a₂⟩
      simp only [parisiMatrix1RSB_apply, Prod.mk.injEq, A, B]
      by_cases h1 : a₁ = b₁
      · subst h1
        by_cases h2 : a₂ = b₂
        · subst h2; simp; ring
        · have h2' : b₂ ≠ a₂ := Ne.symm h2
          simp [h2, h2']; ring
      · have h1' : b₁ ≠ a₁ := Ne.symm h1
        simp [h1, h1']
    simp_rw [hpoint, Finset.sum_add_distrib, sum_ite_eq_const a A, sum_ite_fst_const a B,
      Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_mul]
  rw [Matrix.trace]
  simp_rw [Matrix.diag_apply, hrow, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, parisiEig1_1, parisiEig1_2, parisiEig1_3, A, B]
  ring

/-- Analytic continuation of the $1$-RSB spectral trace sum to real replica parameters
`n_r, m₁ : ℝ`. -/
noncomputable def parisiTraceSum1RSB (n_r m₁ q₁ q₀ p₁ p₀ : ℝ) : ℝ :=
  (n_r - n_r / m₁) * (parisiEig1_1 q₁ * parisiEig1_1 p₁) +
    (n_r / m₁ - 1) * (parisiEig1_2 m₁ q₁ q₀ * parisiEig1_2 m₁ p₁ p₀) +
    parisiEig1_3 n_r m₁ q₁ q₀ * parisiEig1_3 n_r m₁ p₁ p₀
/-- Definitional expansion of `parisiTraceSum1RSB`. -/
theorem parisiTraceSum1RSB_def (n_r m₁ q₁ q₀ p₁ p₀ : ℝ) :
    parisiTraceSum1RSB n_r m₁ q₁ q₀ p₁ p₀ =
      (n_r - n_r / m₁) * (parisiEig1_1 q₁ * parisiEig1_1 p₁) +
        (n_r / m₁ - 1) * (parisiEig1_2 m₁ q₁ q₀ * parisiEig1_2 m₁ p₁ p₀) +
        parisiEig1_3 n_r m₁ q₁ q₀ * parisiEig1_3 n_r m₁ p₁ p₀ := rfl

/-- When $m_1 > 0$, the finite-matrix trace of the product of two $1$-RSB Parisi matrices on
`Fin k₁ × Fin m₁` coincides with `parisiTraceSum1RSB (k₁ * m₁ : ℝ) (m₁ : ℝ) q₁ q₀ p₁ p₀`. -/
theorem trace_parisiMatrix1RSB_mul_eq_parisiTraceSum1RSB (k₁ : ℕ) {m₁ : ℕ} (hm₁ : 0 < m₁)
    (q₁ q₀ p₁ p₀ : ℝ) :
    Matrix.trace (parisiMatrix1RSB k₁ m₁ q₁ q₀ * parisiMatrix1RSB k₁ m₁ p₁ p₀) =
      parisiTraceSum1RSB ((k₁ : ℝ) * (m₁ : ℝ)) (m₁ : ℝ) q₁ q₀ p₁ p₀ := by
  have hm₁_ne : (m₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm₁.ne'
  rw [trace_parisiMatrix1RSB_mul, parisiTraceSum1RSB, mul_div_cancel_right₀ (k₁ : ℝ) hm₁_ne]

/-- The $1$-RSB overlap trace contribution $I_{Q, P}^{(1)}$ at system size $n$:
$-\frac{\beta^2}{2n} (1 - \bar{q}_1 p_1 + m_1 (\bar{q}_1 p_1 - \bar{q}_0 p_0))$. -/
noncomputable def parisiIqp1 (n : ℕ) (β m₁ q₁ q₀ p₁ p₀ : ℝ) : ℝ :=
  -(β ^ 2 / (2 * (n : ℝ))) * (1 - q₁ * p₁ + m₁ * (q₁ * p₁ - q₀ * p₀))
/-- Definitional expansion of `parisiIqp1`. -/
theorem parisiIqp1_def (n : ℕ) (β m₁ q₁ q₀ p₁ p₀ : ℝ) :
    parisiIqp1 n β m₁ q₁ q₀ p₁ p₀ =
      -(β ^ 2 / (2 * (n : ℝ))) * (1 - q₁ * p₁ + m₁ * (q₁ * p₁ - q₀ * p₀)) := rfl

/-- Exact algebraic simplification of `parisiTraceSum1RSB n_r m₁ q₁ q₀ p₁ p₀ / n_r` for
$n_r \ne 0$ and $m_1 \ne 0$. -/
theorem parisiTraceSum1RSB_div_nr {n_r m₁ : ℝ} (hn_r : n_r ≠ 0) (hm₁ : m₁ ≠ 0)
    (q₁ q₀ p₁ p₀ : ℝ) :
    parisiTraceSum1RSB n_r m₁ q₁ q₀ p₁ p₀ / n_r =
      1 - q₁ * p₁ + m₁ * (q₁ * p₁ - q₀ * p₀) + n_r * q₀ * p₀ := by
  unfold parisiTraceSum1RSB parisiEig1_1 parisiEig1_2 parisiEig1_3
  field_simp [hn_r, hm₁]; ring

/-- Replica limit $n_r \to 0$ of the normalized $1$-RSB spectral trace action
$-\frac{\beta^2}{2 n n_r} \mathrm{tr}(Q^{(1)} P^{(1)}) \to I_{Q, P}^{(1)}$. -/
theorem tendsto_parisiIqp1_nr_zero (n : ℕ) (β : ℝ) {m₁ : ℝ} (hm₁ : m₁ ≠ 0)
    (q₁ q₀ p₁ p₀ : ℝ) :
    Tendsto
      (fun n_r : ℝ ↦ -(β ^ 2 / (2 * (n : ℝ) * n_r)) * parisiTraceSum1RSB n_r m₁ q₁ q₀ p₁ p₀)
      (𝓝[≠] 0) (𝓝 (parisiIqp1 n β m₁ q₁ q₀ p₁ p₀)) := by
  have hcont : Continuous
      (fun n_r : ℝ ↦ -(β ^ 2 / (2 * (n : ℝ))) *
        (1 - q₁ * p₁ + m₁ * (q₁ * p₁ - q₀ * p₀) + n_r * q₀ * p₀)) := by fun_prop
  have hlim : Tendsto
      (fun n_r : ℝ ↦ -(β ^ 2 / (2 * (n : ℝ))) *
        (1 - q₁ * p₁ + m₁ * (q₁ * p₁ - q₀ * p₀) + n_r * q₀ * p₀))
      (𝓝[≠] 0) (𝓝 (parisiIqp1 n β m₁ q₁ q₀ p₁ p₀)) := by
    have h0 := hcont.tendsto 0; simp only [zero_mul, add_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with n_r hn_r
  rw [← parisiTraceSum1RSB_div_nr hn_r hm₁ q₁ q₀ p₁ p₀]; ring

/-- Block-sum quadratic form decomposition of
$g_{\mathrm{tot}}^{(1)} = \frac{\beta^2}{2} \mathrm{tr}(P^{(1)} Y^T Y)$ for a unit-norm
configuration family `y : Fin l → Fin m → ℝ` and $1$-RSB replica assignment
`I₂ : Fin k₁ × Fin m₁ → Fin l`. -/
theorem quadForm_parisiMatrix1RSB_eq {m l k₁ m₁ : ℕ} (β p₁ p₀ : ℝ)
    {y : Fin l → Fin m → ℝ} (hy : IsUnitNormFamily y) (I₂ : Fin k₁ × Fin m₁ → Fin l) :
    (β ^ 2 / 2) * Matrix.trace (parisiMatrix1RSB k₁ m₁ p₁ p₀ * blockReplicaOverlap y I₂) =
      (((k₁ : ℝ) * (m₁ : ℝ)) * β ^ 2 * (1 - p₁)) / 2 +
        (β ^ 2 * (p₁ - p₀) *
          ∑ b : Fin k₁, vecNormSq (fun i : Fin m ↦ ∑ j : Fin m₁, y (I₂ (b, j)) i)) / 2 +
        (β ^ 2 * p₀ *
          vecNormSq (fun i : Fin m ↦ ∑ a : Fin k₁ × Fin m₁, y (I₂ a) i)) / 2 := by
  have htr : Matrix.trace (parisiMatrix1RSB k₁ m₁ p₁ p₀ * blockReplicaOverlap y I₂) =
      (∑ a : Fin k₁ × Fin m₁, ∑ b : Fin k₁ × Fin m₁,
        (if a = b then 1 - p₁ else 0) * vecDot (y (I₂ b)) (y (I₂ a))) +
      (∑ a : Fin k₁ × Fin m₁, ∑ b : Fin k₁ × Fin m₁,
        (if a.1 = b.1 then p₁ - p₀ else 0) * vecDot (y (I₂ b)) (y (I₂ a))) +
      (∑ a : Fin k₁ × Fin m₁, ∑ b : Fin k₁ × Fin m₁,
        p₀ * vecDot (y (I₂ b)) (y (I₂ a))) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, parisiMatrix1RSB_apply,
      blockReplicaOverlap_apply, add_mul, Finset.sum_add_distrib]
  rw [htr, sum_ite_eq_vecDot_of_unitNorm (1 - p₁) hy I₂,
    sum_fst_eq_vecDot_eq_sum_vecNormSq (p₁ - p₀) y I₂,
    sum_all_vecDot_eq_vecNormSq p₀ y I₂,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]
  ring

/-- Reindexed form of `quadForm_parisiMatrix1RSB_eq` directly against `replicaOverlapQ` on
`Fin (k₁ * m₁)` via `finProdFinEquiv : Fin k₁ × Fin m₁ ≃ Fin (k₁ * m₁)`. -/
theorem quadForm_parisiMatrix1RSB_reindex_eq {m l k₁ m₁ : ℕ} (β p₁ p₀ : ℝ)
    {y : Fin l → Fin m → ℝ} (hy : IsUnitNormFamily y) (I₂ : Fin (k₁ * m₁) → Fin l) :
    (β ^ 2 / 2) *
        Matrix.trace
          ((parisiMatrix1RSB k₁ m₁ p₁ p₀).reindex finProdFinEquiv finProdFinEquiv *
            replicaOverlapQ y I₂) =
      (((k₁ : ℝ) * (m₁ : ℝ)) * β ^ 2 * (1 - p₁)) / 2 +
        (β ^ 2 * (p₁ - p₀) *
          ∑ b : Fin k₁,
            vecNormSq (fun i : Fin m ↦ ∑ j : Fin m₁, y (I₂ (finProdFinEquiv (b, j))) i)) / 2 +
        (β ^ 2 * p₀ *
          vecNormSq
            (fun i : Fin m ↦ ∑ a : Fin k₁ × Fin m₁, y (I₂ (finProdFinEquiv a)) i)) / 2 := by
  rw [← quadForm_parisiMatrix1RSB_eq β p₁ p₀ hy (fun a ↦ I₂ (finProdFinEquiv a))]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, replicaOverlapQ_apply, blockReplicaOverlap_apply]
  rw [← finProdFinEquiv.sum_comp]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← finProdFinEquiv.sum_comp]
  refine Finset.sum_congr rfl fun b _ ↦ by simp

/-! ### 3. $2$-RSB Parisi Hierarchical Matrix, Spectrum, Trace Limit, and Quadratic Form -/

/-- The $2$-RSB Parisi hierarchical block matrix
$P^{(2)} = (1 - p_2) I_{n_r} + I_{n_r / m_2} \otimes (p_2 - p_1) U_{m_2 \times m_2} +
I_{n_r / m_1} \otimes (p_1 - p_0) U_{m_1 \times m_1} + p_0 U_{n_r \times n_r}$ indexed by
`Fin k₁ × Fin k₂ × Fin m₂` ($m_1 = k_2 m_2$, $n_r = k_1 k_2 m_2$). -/
def parisiMatrix2RSB (k₁ k₂ m₂ : ℕ) (p₂ p₁ p₀ : ℝ) :
    Matrix (Fin k₁ × Fin k₂ × Fin m₂) (Fin k₁ × Fin k₂ × Fin m₂) ℝ :=
  Matrix.of fun a b ↦
    (if a = b then 1 - p₂ else 0) +
      (if a.1 = b.1 ∧ a.2.1 = b.2.1 then p₂ - p₁ else 0) +
      (if a.1 = b.1 then p₁ - p₀ else 0) + p₀
/-- Definitional expansion of `parisiMatrix2RSB`. -/
theorem parisiMatrix2RSB_def (k₁ k₂ m₂ : ℕ) (p₂ p₁ p₀ : ℝ) :
    parisiMatrix2RSB k₁ k₂ m₂ p₂ p₁ p₀ =
      Matrix.of fun a b ↦
        (if a = b then 1 - p₂ else 0) +
          (if a.1 = b.1 ∧ a.2.1 = b.2.1 then p₂ - p₁ else 0) +
          (if a.1 = b.1 then p₁ - p₀ else 0) + p₀ := rfl
/-- Entrywise evaluation of `parisiMatrix2RSB`. -/
@[simp, grind =]
theorem parisiMatrix2RSB_apply (k₁ k₂ m₂ : ℕ) (p₂ p₁ p₀ : ℝ)
    (a b : Fin k₁ × Fin k₂ × Fin m₂) :
    parisiMatrix2RSB k₁ k₂ m₂ p₂ p₁ p₀ a b =
      (if a = b then 1 - p₂ else 0) +
        (if a.1 = b.1 ∧ a.2.1 = b.2.1 then p₂ - p₁ else 0) +
        (if a.1 = b.1 then p₁ - p₀ else 0) + p₀ := rfl
/-- The $2$-RSB Parisi matrix `parisiMatrix2RSB k₁ k₂ m₂ p₂ p₁ p₀` is symmetric. -/
theorem parisiMatrix2RSB_isSymm (k₁ k₂ m₂ : ℕ) (p₂ p₁ p₀ : ℝ) :
    (parisiMatrix2RSB k₁ k₂ m₂ p₂ p₁ p₀).IsSymm := by
  ext a b; simp only [Matrix.transpose_apply, parisiMatrix2RSB_apply, eq_comm]
/-- Every diagonal entry of `parisiMatrix2RSB k₁ k₂ m₂ p₂ p₁ p₀` equals `1`. -/
theorem parisiMatrix2RSB_diag (k₁ k₂ m₂ : ℕ) (p₂ p₁ p₀ : ℝ)
    (a : Fin k₁ × Fin k₂ × Fin m₂) :
    parisiMatrix2RSB k₁ k₂ m₂ p₂ p₁ p₀ a a = 1 := by
  simp only [parisiMatrix2RSB_apply, and_self, ite_true]; ring

/-- First $2$-RSB eigenvalue $\lambda_1^{(2)} = 1 - p_2$ (multiplicity $n_r - n_r / m_2$). -/
def parisiEig2_1 (p₂ : ℝ) : ℝ := 1 - p₂
/-- Definitional expansion of `parisiEig2_1`. -/
theorem parisiEig2_1_def (p₂ : ℝ) : parisiEig2_1 p₂ = 1 - p₂ := rfl
/-- Second $2$-RSB eigenvalue $\lambda_2^{(2)} = (1 - p_2) + m_2 (p_2 - p_1)$ (multiplicity
$n_r / m_2 - n_r / m_1$). -/
def parisiEig2_2 (m₂ p₂ p₁ : ℝ) : ℝ := (1 - p₂) + m₂ * (p₂ - p₁)
/-- Definitional expansion of `parisiEig2_2`. -/
theorem parisiEig2_2_def (m₂ p₂ p₁ : ℝ) :
    parisiEig2_2 m₂ p₂ p₁ = (1 - p₂) + m₂ * (p₂ - p₁) := rfl
/-- Third $2$-RSB eigenvalue
$\lambda_3^{(2)} = (1 - p_2) + m_2 (p_2 - p_1) + m_1 (p_1 - p_0)$ (multiplicity
$n_r / m_1 - 1$). -/
def parisiEig2_3 (m₂ m₁ p₂ p₁ p₀ : ℝ) : ℝ := (1 - p₂) + m₂ * (p₂ - p₁) + m₁ * (p₁ - p₀)
/-- Definitional expansion of `parisiEig2_3`. -/
theorem parisiEig2_3_def (m₂ m₁ p₂ p₁ p₀ : ℝ) :
    parisiEig2_3 m₂ m₁ p₂ p₁ p₀ = (1 - p₂) + m₂ * (p₂ - p₁) + m₁ * (p₁ - p₀) := rfl
/-- Fourth $2$-RSB eigenvalue
$\lambda_4^{(2)} = (1 - p_2) + m_2 (p_2 - p_1) + m_1 (p_1 - p_0) + n_r p_0$ (multiplicity $1$). -/
def parisiEig2_4 (n_r m₂ m₁ p₂ p₁ p₀ : ℝ) : ℝ :=
  (1 - p₂) + m₂ * (p₂ - p₁) + m₁ * (p₁ - p₀) + n_r * p₀
/-- Definitional expansion of `parisiEig2_4`. -/
theorem parisiEig2_4_def (n_r m₂ m₁ p₂ p₁ p₀ : ℝ) :
    parisiEig2_4 n_r m₂ m₁ p₂ p₁ p₀ =
      (1 - p₂) + m₂ * (p₂ - p₁) + m₁ * (p₁ - p₀) + n_r * p₀ := rfl

private lemma sum_ite_lvl2_mul_lvl2 {k₁ k₂ m₂ : ℕ}
    (a : Fin k₁ × Fin k₂ × Fin m₂) (c : ℝ) (u : Fin k₁ × Fin k₂ → ℝ) :
    (∑ b : Fin k₁ × Fin k₂ × Fin m₂,
        (if a.1 = b.1 ∧ a.2.1 = b.2.1 then c else 0) * u (b.1, b.2.1)) =
      (m₂ : ℝ) * c * u (a.1, a.2.1) := by
  let e : (Fin k₁ × Fin k₂) × Fin m₂ ≃ Fin k₁ × Fin k₂ × Fin m₂ := Equiv.prodAssoc _ _ _
  rw [← e.sum_comp]
  have h : (∑ b : (Fin k₁ × Fin k₂) × Fin m₂,
      (if a.1 = (e b).1 ∧ a.2.1 = (e b).2.1 then c else 0) * u ((e b).1, (e b).2.1)) =
      ∑ b : (Fin k₁ × Fin k₂) × Fin m₂, (if (a.1, a.2.1) = b.1 then c else 0) * u b.1 :=
    Finset.sum_congr rfl fun b _ ↦ by simp [e, Equiv.prodAssoc, Prod.ext_iff]
  rw [h, sum_ite_fst_mul_fst ((a.1, a.2.1), a.2.2) c u, Fintype.card_fin]

private lemma sum_ite_lvl2_const {k₁ k₂ m₂ : ℕ}
    (a : Fin k₁ × Fin k₂ × Fin m₂) (c : ℝ) :
    (∑ b : Fin k₁ × Fin k₂ × Fin m₂, if a.1 = b.1 ∧ a.2.1 = b.2.1 then c else 0) =
      (m₂ : ℝ) * c := by
  simpa only [mul_one] using sum_ite_lvl2_mul_lvl2 a c (fun _ ↦ 1)

/-- The all-ones vector on `Fin k₁ × Fin k₂ × Fin m₂` is an eigenvector of
`parisiMatrix2RSB k₁ k₂ m₂ p₂ p₁ p₀` with eigenvalue
`parisiEig2_4 ((k₁ : ℝ) * (k₂ : ℝ) * (m₂ : ℝ)) (m₂ : ℝ) ((k₂ : ℝ) * (m₂ : ℝ)) p₂ p₁ p₀`. -/
theorem mulVec_parisiMatrix2RSB_ones (k₁ k₂ m₂ : ℕ) (p₂ p₁ p₀ : ℝ) :
    (parisiMatrix2RSB k₁ k₂ m₂ p₂ p₁ p₀).mulVec (fun _ ↦ 1) =
      parisiEig2_4 ((k₁ : ℝ) * (k₂ : ℝ) * (m₂ : ℝ)) (m₂ : ℝ) ((k₂ : ℝ) * (m₂ : ℝ))
        p₂ p₁ p₀ • (fun _ ↦ 1) := by
  ext a
  simp only [mulVec, dotProduct, parisiMatrix2RSB_apply, Pi.smul_apply, smul_eq_mul, mul_one,
    Finset.sum_add_distrib, sum_ite_eq_const a (1 - p₂), sum_ite_lvl2_const a (p₂ - p₁),
    sum_ite_fst_const a (p₁ - p₀), Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, parisiEig2_4]
  ring

/-- Counterexample witnessing that the printed top $2$-RSB eigenvalue formula containing the extra
factor $\beta$ ($n_r \beta p_0$ in place of $n_r p_0$) fails at $k_1 = k_2 = m_2 = 1$,
$p_2 = p_1 = p_0 = 1$, and $\beta = 2$. -/
theorem mulVec_parisiMatrix2RSB_ones_ne_printedBeta :
    (parisiMatrix2RSB 1 1 1 1 1 1).mulVec (fun _ ↦ 1) ≠
      ((1 - 1) + 1 * (1 - 1) + 1 * (1 - 1) + 1 * 2 * 1 : ℝ) • (fun _ ↦ 1) := by
  intro h
  have htrue := mulVec_parisiMatrix2RSB_ones 1 1 1 1 1 1
  rw [h] at htrue
  have heval := congr_fun htrue ((0 : Fin 1), (0 : Fin 1), (0 : Fin 1))
  norm_num [parisiEig2_4] at heval

/-- Every level-1 block-constant zero-sum vector `a ↦ v a.1` (with $\sum_{i=1}^{k_1} v_i = 0$) is
an eigenvector of `parisiMatrix2RSB k₁ k₂ m₂ p₂ p₁ p₀` with eigenvalue
`parisiEig2_3 (m₂ : ℝ) ((k₂ : ℝ) * (m₂ : ℝ)) p₂ p₁ p₀`. -/
theorem mulVec_parisiMatrix2RSB_level1BlockConst (k₁ k₂ m₂ : ℕ) (p₂ p₁ p₀ : ℝ)
    {v : Fin k₁ → ℝ} (hv : ∑ i : Fin k₁, v i = 0) :
    (parisiMatrix2RSB k₁ k₂ m₂ p₂ p₁ p₀).mulVec (fun a ↦ v a.1) =
      parisiEig2_3 (m₂ : ℝ) ((k₂ : ℝ) * (m₂ : ℝ)) p₂ p₁ p₀ • (fun a ↦ v a.1) := by
  ext a
  simp only [mulVec, dotProduct, parisiMatrix2RSB_apply, Pi.smul_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib, sum_ite_eq_mul a (1 - p₂) (fun b ↦ v b.1),
    sum_ite_lvl2_mul_lvl2 a (p₂ - p₁) (fun p ↦ v p.1), sum_ite_fst_mul_fst a (p₁ - p₀) v,
    Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, parisiEig2_3]
  have hall : (∑ b : Fin k₁ × Fin k₂ × Fin m₂, p₀ * v b.1) = 0 := by
    rw [Fintype.sum_prod_type]
    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, ← mul_assoc, ← Finset.mul_sum, hv, mul_zero]
  rw [hall]; ring

/-- Every level-2 block-constant vector `a ↦ u (a.1, a.2.1)` whose sum vanishes within each
level-1 block ($\sum_{j=1}^{k_2} u_{i, j} = 0$ for all $i \in \mathrm{Fin}\,k_1$) is an
eigenvector of `parisiMatrix2RSB k₁ k₂ m₂ p₂ p₁ p₀` with eigenvalue
`parisiEig2_2 (m₂ : ℝ) p₂ p₁`. -/
theorem mulVec_parisiMatrix2RSB_level2BlockConst (k₁ k₂ m₂ : ℕ) (p₂ p₁ p₀ : ℝ)
    {u : Fin k₁ × Fin k₂ → ℝ} (hu : ∀ i : Fin k₁, ∑ j : Fin k₂, u (i, j) = 0) :
    (parisiMatrix2RSB k₁ k₂ m₂ p₂ p₁ p₀).mulVec (fun a ↦ u (a.1, a.2.1)) =
      parisiEig2_2 (m₂ : ℝ) p₂ p₁ • (fun a ↦ u (a.1, a.2.1)) := by
  ext a
  have hzero : ∀ i : Fin k₁, ∑ x : Fin k₂ × Fin m₂, u (i, x.1) = 0 := fun i ↦ by
    rw [Fintype.sum_prod_type]
    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, hu i, mul_zero]
  simp only [mulVec, dotProduct, parisiMatrix2RSB_apply, Pi.smul_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib, sum_ite_eq_mul a (1 - p₂) (fun b ↦ u (b.1, b.2.1)),
    sum_ite_lvl2_mul_lvl2 a (p₂ - p₁) u,
    sum_ite_fst_mul_zero a (p₁ - p₀) (w := fun b : Fin k₁ × Fin k₂ × Fin m₂ ↦ u (b.1, b.2.1))
      hzero, parisiEig2_2]
  have hall : (∑ b : Fin k₁ × Fin k₂ × Fin m₂, p₀ * u (b.1, b.2.1)) = 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun i _ ↦ by rw [← Finset.mul_sum, hzero i, mul_zero]
  rw [hall]; ring

/-- Every vector `w : Fin k₁ × Fin k₂ × Fin m₂ → ℝ` whose sum vanishes within each level-2 block
($\sum_{s=1}^{m_2} w_{i, j, s} = 0$ for all $i, j$) is an eigenvector of
`parisiMatrix2RSB k₁ k₂ m₂ p₂ p₁ p₀` with eigenvalue `parisiEig2_1 p₂`. -/
theorem mulVec_parisiMatrix2RSB_withinLevel2Block (k₁ k₂ m₂ : ℕ) (p₂ p₁ p₀ : ℝ)
    {w : Fin k₁ × Fin k₂ × Fin m₂ → ℝ}
    (hw : ∀ (i : Fin k₁) (j : Fin k₂), ∑ s : Fin m₂, w (i, j, s) = 0) :
    (parisiMatrix2RSB k₁ k₂ m₂ p₂ p₁ p₀).mulVec w = parisiEig2_1 p₂ • w := by
  ext a
  have h1 : ∀ i : Fin k₁, ∑ x : Fin k₂ × Fin m₂, w (i, x) = 0 := fun i ↦ by
    rw [Fintype.sum_prod_type]; exact Finset.sum_eq_zero fun j _ ↦ hw i j
  simp only [mulVec, dotProduct, parisiMatrix2RSB_apply, Pi.smul_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib, sum_ite_eq_mul a (1 - p₂) w, sum_ite_fst_mul_zero a (p₁ - p₀) h1,
    parisiEig2_1]
  have hblk2 : (∑ b : Fin k₁ × Fin k₂ × Fin m₂,
      (if a.1 = b.1 ∧ a.2.1 = b.2.1 then p₂ - p₁ else 0) * w b) = 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hij : a.1 = i ∧ a.2.1 = j <;> simp [hij, ← Finset.mul_sum, hw i j]
  have hall : (∑ b : Fin k₁ × Fin k₂ × Fin m₂, p₀ * w b) = 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun i _ ↦ by rw [← Finset.mul_sum, h1 i, mul_zero]
  rw [hblk2, hall]; ring

/-- Exact spectral trace formula for the product of two $2$-RSB Parisi matrices
`parisiMatrix2RSB k₁ k₂ m₂ q₂ q₁ q₀` and `parisiMatrix2RSB k₁ k₂ m₂ p₂ p₁ p₀`. -/
theorem trace_parisiMatrix2RSB_mul (k₁ k₂ m₂ : ℕ) (q₂ q₁ q₀ p₂ p₁ p₀ : ℝ) :
    Matrix.trace
        (parisiMatrix2RSB k₁ k₂ m₂ q₂ q₁ q₀ * parisiMatrix2RSB k₁ k₂ m₂ p₂ p₁ p₀) =
      (((k₁ : ℝ) * (k₂ : ℝ) * (m₂ : ℝ)) - ((k₁ : ℝ) * (k₂ : ℝ))) *
          (parisiEig2_1 q₂ * parisiEig2_1 p₂) +
        (((k₁ : ℝ) * (k₂ : ℝ)) - (k₁ : ℝ)) *
          (parisiEig2_2 (m₂ : ℝ) q₂ q₁ * parisiEig2_2 (m₂ : ℝ) p₂ p₁) +
        ((k₁ : ℝ) - 1) *
          (parisiEig2_3 (m₂ : ℝ) ((k₂ : ℝ) * (m₂ : ℝ)) q₂ q₁ q₀ *
            parisiEig2_3 (m₂ : ℝ) ((k₂ : ℝ) * (m₂ : ℝ)) p₂ p₁ p₀) +
        parisiEig2_4 ((k₁ : ℝ) * (k₂ : ℝ) * (m₂ : ℝ)) (m₂ : ℝ) ((k₂ : ℝ) * (m₂ : ℝ)) q₂ q₁ q₀ *
          parisiEig2_4 ((k₁ : ℝ) * (k₂ : ℝ) * (m₂ : ℝ)) (m₂ : ℝ) ((k₂ : ℝ) * (m₂ : ℝ))
            p₂ p₁ p₀ := by
  let A : ℝ := (1 - q₂) * (1 - p₂) + (1 - q₂) * ((p₂ - p₁) + (p₁ - p₀) + p₀) +
    ((q₂ - q₁) + (q₁ - q₀) + q₀) * (1 - p₂)
  let B : ℝ := (q₂ - q₁) * (p₂ - p₁) + (q₂ - q₁) * ((p₁ - p₀) + p₀) +
    ((q₁ - q₀) + q₀) * (p₂ - p₁)
  let C : ℝ := (q₁ - q₀) * (p₁ - p₀) + (q₁ - q₀) * p₀ + q₀ * (p₁ - p₀)
  have hrow : ∀ a : Fin k₁ × Fin k₂ × Fin m₂,
      (parisiMatrix2RSB k₁ k₂ m₂ q₂ q₁ q₀ * parisiMatrix2RSB k₁ k₂ m₂ p₂ p₁ p₀) a a =
        A + (m₂ : ℝ) * B + ((k₂ : ℝ) * (m₂ : ℝ)) * C +
          ((k₁ : ℝ) * (k₂ : ℝ) * (m₂ : ℝ)) * (q₀ * p₀) := fun a ↦ by
    rw [Matrix.mul_apply]
    have hpoint : ∀ b : Fin k₁ × Fin k₂ × Fin m₂,
        parisiMatrix2RSB k₁ k₂ m₂ q₂ q₁ q₀ a b *
            parisiMatrix2RSB k₁ k₂ m₂ p₂ p₁ p₀ b a =
          (if a = b then A else 0) +
          (if a.1 = b.1 ∧ a.2.1 = b.2.1 then B else 0) +
          (if a.1 = b.1 then C else 0) + q₀ * p₀ := by
      rintro ⟨b₁, b₂, b₃⟩; rcases a with ⟨a₁, a₂, a₃⟩
      simp only [parisiMatrix2RSB_apply, Prod.mk.injEq, A, B, C]
      by_cases h1 : a₁ = b₁
      · subst h1
        by_cases h2 : a₂ = b₂
        · subst h2
          by_cases h3 : a₃ = b₃
          · subst h3; simp; ring
          · have h3' : b₃ ≠ a₃ := Ne.symm h3
            simp [h3, h3']; ring
        · have h2' : b₂ ≠ a₂ := Ne.symm h2
          simp [h2, h2']; ring
      · have h1' : b₁ ≠ a₁ := Ne.symm h1
        simp [h1, h1']
    simp_rw [hpoint, Finset.sum_add_distrib, sum_ite_eq_const a A, sum_ite_lvl2_const a B,
      sum_ite_fst_const a C, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  rw [Matrix.trace]
  simp_rw [Matrix.diag_apply, hrow, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul, parisiEig2_1, parisiEig2_2, parisiEig2_3, parisiEig2_4,
    A, B, C]
  push_cast; ring

/-- Analytic continuation of the $2$-RSB spectral trace sum to `n_r, m₂, m₁ : ℝ`. -/
noncomputable def parisiTraceSum2RSB (n_r m₂ m₁ q₂ q₁ q₀ p₂ p₁ p₀ : ℝ) : ℝ :=
  (n_r - n_r / m₂) * (parisiEig2_1 q₂ * parisiEig2_1 p₂) +
    (n_r / m₂ - n_r / m₁) * (parisiEig2_2 m₂ q₂ q₁ * parisiEig2_2 m₂ p₂ p₁) +
    (n_r / m₁ - 1) * (parisiEig2_3 m₂ m₁ q₂ q₁ q₀ * parisiEig2_3 m₂ m₁ p₂ p₁ p₀) +
    parisiEig2_4 n_r m₂ m₁ q₂ q₁ q₀ * parisiEig2_4 n_r m₂ m₁ p₂ p₁ p₀
/-- Definitional expansion of `parisiTraceSum2RSB`. -/
theorem parisiTraceSum2RSB_def (n_r m₂ m₁ q₂ q₁ q₀ p₂ p₁ p₀ : ℝ) :
    parisiTraceSum2RSB n_r m₂ m₁ q₂ q₁ q₀ p₂ p₁ p₀ =
      (n_r - n_r / m₂) * (parisiEig2_1 q₂ * parisiEig2_1 p₂) +
        (n_r / m₂ - n_r / m₁) * (parisiEig2_2 m₂ q₂ q₁ * parisiEig2_2 m₂ p₂ p₁) +
        (n_r / m₁ - 1) * (parisiEig2_3 m₂ m₁ q₂ q₁ q₀ * parisiEig2_3 m₂ m₁ p₂ p₁ p₀) +
        parisiEig2_4 n_r m₂ m₁ q₂ q₁ q₀ * parisiEig2_4 n_r m₂ m₁ p₂ p₁ p₀ := rfl

/-- When $k_2 > 0$ and $m_2 > 0$, the finite-matrix trace of the product of two $2$-RSB Parisi
matrices coincides with `parisiTraceSum2RSB` at $n_r = k_1 k_2 m_2$ and $m_1 = k_2 m_2$. -/
theorem trace_parisiMatrix2RSB_mul_eq_parisiTraceSum2RSB (k₁ : ℕ) {k₂ m₂ : ℕ}
    (hk₂ : 0 < k₂) (hm₂ : 0 < m₂) (q₂ q₁ q₀ p₂ p₁ p₀ : ℝ) :
    Matrix.trace (parisiMatrix2RSB k₁ k₂ m₂ q₂ q₁ q₀ * parisiMatrix2RSB k₁ k₂ m₂ p₂ p₁ p₀) =
      parisiTraceSum2RSB ((k₁ : ℝ) * (k₂ : ℝ) * (m₂ : ℝ)) (m₂ : ℝ) ((k₂ : ℝ) * (m₂ : ℝ))
        q₂ q₁ q₀ p₂ p₁ p₀ := by
  have hk₂_ne : (k₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk₂.ne'
  have hm₂_ne : (m₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm₂.ne'
  have hm₁_ne : (k₂ : ℝ) * (m₂ : ℝ) ≠ 0 := mul_ne_zero hk₂_ne hm₂_ne
  rw [trace_parisiMatrix2RSB_mul, parisiTraceSum2RSB,
    mul_div_cancel_right₀ ((k₁ : ℝ) * (k₂ : ℝ)) hm₂_ne,
    show (k₁ : ℝ) * (k₂ : ℝ) * (m₂ : ℝ) / ((k₂ : ℝ) * (m₂ : ℝ)) = (k₁ : ℝ) by
      rw [mul_assoc, mul_div_cancel_right₀ (k₁ : ℝ) hm₁_ne]]

/-- The $2$-RSB overlap trace contribution $I_{Q, P}^{(2)}$ at system size $n$. -/
noncomputable def parisiIqp2 (n : ℕ) (β m₂ m₁ q₂ q₁ q₀ p₂ p₁ p₀ : ℝ) : ℝ :=
  -(β ^ 2 / (2 * (n : ℝ))) *
    (1 - q₂ * p₂ + m₂ * (q₂ * p₂ - q₁ * p₁) + m₁ * (q₁ * p₁ - q₀ * p₀))
/-- Definitional expansion of `parisiIqp2`. -/
theorem parisiIqp2_def (n : ℕ) (β m₂ m₁ q₂ q₁ q₀ p₂ p₁ p₀ : ℝ) :
    parisiIqp2 n β m₂ m₁ q₂ q₁ q₀ p₂ p₁ p₀ =
      -(β ^ 2 / (2 * (n : ℝ))) *
        (1 - q₂ * p₂ + m₂ * (q₂ * p₂ - q₁ * p₁) + m₁ * (q₁ * p₁ - q₀ * p₀)) := rfl

/-- Exact algebraic simplification of `parisiTraceSum2RSB / n_r` for $n_r, m_2, m_1 \ne 0$. -/
theorem parisiTraceSum2RSB_div_nr {n_r m₂ m₁ : ℝ} (hn_r : n_r ≠ 0) (hm₂ : m₂ ≠ 0)
    (hm₁ : m₁ ≠ 0) (q₂ q₁ q₀ p₂ p₁ p₀ : ℝ) :
    parisiTraceSum2RSB n_r m₂ m₁ q₂ q₁ q₀ p₂ p₁ p₀ / n_r =
      1 - q₂ * p₂ + m₂ * (q₂ * p₂ - q₁ * p₁) + m₁ * (q₁ * p₁ - q₀ * p₀) + n_r * q₀ * p₀ := by
  unfold parisiTraceSum2RSB parisiEig2_1 parisiEig2_2 parisiEig2_3 parisiEig2_4
  field_simp [hn_r, hm₂, hm₁]; ring

/-- Replica limit $n_r \to 0$ of the normalized $2$-RSB spectral trace action. -/
theorem tendsto_parisiIqp2_nr_zero (n : ℕ) (β : ℝ) {m₂ m₁ : ℝ} (hm₂ : m₂ ≠ 0)
    (hm₁ : m₁ ≠ 0) (q₂ q₁ q₀ p₂ p₁ p₀ : ℝ) :
    Tendsto
      (fun n_r : ℝ ↦
        -(β ^ 2 / (2 * (n : ℝ) * n_r)) * parisiTraceSum2RSB n_r m₂ m₁ q₂ q₁ q₀ p₂ p₁ p₀)
      (𝓝[≠] 0) (𝓝 (parisiIqp2 n β m₂ m₁ q₂ q₁ q₀ p₂ p₁ p₀)) := by
  have hcont : Continuous
      (fun n_r : ℝ ↦ -(β ^ 2 / (2 * (n : ℝ))) *
        (1 - q₂ * p₂ + m₂ * (q₂ * p₂ - q₁ * p₁) + m₁ * (q₁ * p₁ - q₀ * p₀) +
          n_r * q₀ * p₀)) := by fun_prop
  have hlim : Tendsto
      (fun n_r : ℝ ↦ -(β ^ 2 / (2 * (n : ℝ))) *
        (1 - q₂ * p₂ + m₂ * (q₂ * p₂ - q₁ * p₁) + m₁ * (q₁ * p₁ - q₀ * p₀) +
          n_r * q₀ * p₀))
      (𝓝[≠] 0) (𝓝 (parisiIqp2 n β m₂ m₁ q₂ q₁ q₀ p₂ p₁ p₀)) := by
    have h0 := hcont.tendsto 0; simp only [zero_mul, add_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with n_r hn_r
  rw [← parisiTraceSum2RSB_div_nr hn_r hm₂ hm₁ q₂ q₁ q₀ p₂ p₁ p₀]; ring

/-- Block-sum quadratic form decomposition of
$g_{\mathrm{tot}}^{(2)} = \frac{\beta^2}{2} \mathrm{tr}(P^{(2)} Y^T Y)$. -/
theorem quadForm_parisiMatrix2RSB_eq {m l k₁ k₂ m₂ : ℕ} (β p₂ p₁ p₀ : ℝ)
    {y : Fin l → Fin m → ℝ} (hy : IsUnitNormFamily y)
    (I₂ : Fin k₁ × Fin k₂ × Fin m₂ → Fin l) :
    (β ^ 2 / 2) * Matrix.trace (parisiMatrix2RSB k₁ k₂ m₂ p₂ p₁ p₀ * blockReplicaOverlap y I₂) =
      (((k₁ : ℝ) * (k₂ : ℝ) * (m₂ : ℝ)) * β ^ 2 * (1 - p₂)) / 2 +
        (β ^ 2 * (p₂ - p₁) *
          ∑ b : Fin k₁ × Fin k₂,
            vecNormSq (fun i : Fin m ↦ ∑ s : Fin m₂, y (I₂ (b.1, b.2, s)) i)) / 2 +
        (β ^ 2 * (p₁ - p₀) *
          ∑ b₁ : Fin k₁,
            vecNormSq (fun i : Fin m ↦ ∑ b₂ : Fin k₂ × Fin m₂, y (I₂ (b₁, b₂)) i)) / 2 +
        (β ^ 2 * p₀ *
          vecNormSq (fun i : Fin m ↦ ∑ a : Fin k₁ × Fin k₂ × Fin m₂, y (I₂ a) i)) / 2 := by
  have htr : Matrix.trace (parisiMatrix2RSB k₁ k₂ m₂ p₂ p₁ p₀ * blockReplicaOverlap y I₂) =
      (∑ a : Fin k₁ × Fin k₂ × Fin m₂, ∑ b : Fin k₁ × Fin k₂ × Fin m₂,
        (if a = b then 1 - p₂ else 0) * vecDot (y (I₂ b)) (y (I₂ a))) +
      (∑ a : Fin k₁ × Fin k₂ × Fin m₂, ∑ b : Fin k₁ × Fin k₂ × Fin m₂,
        (if a.1 = b.1 ∧ a.2.1 = b.2.1 then p₂ - p₁ else 0) * vecDot (y (I₂ b)) (y (I₂ a))) +
      (∑ a : Fin k₁ × Fin k₂ × Fin m₂, ∑ b : Fin k₁ × Fin k₂ × Fin m₂,
        (if a.1 = b.1 then p₁ - p₀ else 0) * vecDot (y (I₂ b)) (y (I₂ a))) +
      (∑ a : Fin k₁ × Fin k₂ × Fin m₂, ∑ b : Fin k₁ × Fin k₂ × Fin m₂,
        p₀ * vecDot (y (I₂ b)) (y (I₂ a))) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, parisiMatrix2RSB_apply,
      blockReplicaOverlap_apply, add_mul, Finset.sum_add_distrib]
  have hblk2 :
      (∑ a : Fin k₁ × Fin k₂ × Fin m₂, ∑ b : Fin k₁ × Fin k₂ × Fin m₂,
        (if a.1 = b.1 ∧ a.2.1 = b.2.1 then p₂ - p₁ else 0) * vecDot (y (I₂ b)) (y (I₂ a))) =
      (p₂ - p₁) * ∑ b : Fin k₁ × Fin k₂,
        vecNormSq (fun i : Fin m ↦ ∑ s : Fin m₂, y (I₂ (b.1, b.2, s)) i) := by
    let e : (Fin k₁ × Fin k₂) × Fin m₂ ≃ Fin k₁ × Fin k₂ × Fin m₂ := Equiv.prodAssoc _ _ _
    rw [← e.sum_comp]
    have hinner : ∀ a : (Fin k₁ × Fin k₂) × Fin m₂,
        (∑ b : Fin k₁ × Fin k₂ × Fin m₂,
          (if (e a).1 = b.1 ∧ (e a).2.1 = b.2.1 then p₂ - p₁ else 0) *
            vecDot (y (I₂ b)) (y (I₂ (e a)))) =
        ∑ b : (Fin k₁ × Fin k₂) × Fin m₂,
          (if a.1 = b.1 then p₂ - p₁ else 0) * vecDot (y (I₂ (e b))) (y (I₂ (e a))) := fun a ↦ by
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun b _ ↦ by simp [e, Equiv.prodAssoc, Prod.ext_iff]
    simp_rw [hinner]
    exact sum_fst_eq_vecDot_eq_sum_vecNormSq (p₂ - p₁) y (I₂ ∘ e)
  rw [htr, sum_ite_eq_vecDot_of_unitNorm (1 - p₂) hy I₂, hblk2,
    sum_fst_eq_vecDot_eq_sum_vecNormSq (p₁ - p₀) y I₂,
    sum_all_vecDot_eq_vecNormSq p₀ y I₂,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  push_cast; ring

/-! ### 4. General $r$-RSB Eigenvalue Spectrum, Hierarchical Matrix, and $I_{Q, P}^{(r)}$ Limit -/

/-- Core $r$-RSB overlap trace limit factor
$(1 - \bar{q}_r p_r) + \sum_{k=1}^r m_k (\bar{q}_k p_k - \bar{q}_{k-1} p_{k-1})$. -/
def parisiTraceLimitCore (r : ℕ) (m : Fin r → ℝ) (q p : Fin (r + 1) → ℝ) : ℝ :=
  (1 - q (Fin.last r) * p (Fin.last r)) +
    ∑ k : Fin r, m k * (q k.succ * p k.succ - q k.castSucc * p k.castSucc)
/-- Definitional expansion of `parisiTraceLimitCore`. -/
theorem parisiTraceLimitCore_def (r : ℕ) (m : Fin r → ℝ) (q p : Fin (r + 1) → ℝ) :
    parisiTraceLimitCore r m q p = (1 - q (Fin.last r) * p (Fin.last r)) +
      ∑ k : Fin r, m k * (q k.succ * p k.succ - q k.castSucc * p k.castSucc) := rfl
/-- Telescoping representation of `parisiTraceLimitCore`. -/
theorem parisiTraceLimitCore_eq_sum_succ (r : ℕ) (m : Fin r → ℝ) (q p : Fin (r + 1) → ℝ) :
    parisiTraceLimitCore r m q p = (1 - q (Fin.last r) * p (Fin.last r)) +
      ∑ k : Fin r, m k * (q k.succ * p k.succ - q k.castSucc * p k.castSucc) := rfl
/-- At hierarchy depth $r = 0$, `parisiTraceLimitCore 0 m q p` equals $1 - \bar{q}_0 p_0$. -/
@[simp, grind =] theorem parisiTraceLimitCore_zero (m : Fin 0 → ℝ) (q p : Fin 1 → ℝ) :
    parisiTraceLimitCore 0 m q p = 1 - q 0 * p 0 := by simp [parisiTraceLimitCore]

/-- Recursive step for `parisiTraceLimitCore (r + 1)` peeling off the outermost level $k = 0$. -/
theorem parisiTraceLimitCore_succ (r : ℕ) (m : Fin (r + 1) → ℝ) (q p : Fin (r + 2) → ℝ) :
    parisiTraceLimitCore (r + 1) m q p =
      parisiTraceLimitCore r (fun i ↦ m i.succ) (fun i ↦ q i.succ) (fun i ↦ p i.succ) +
        m 0 * (q 1 * p 1 - q 0 * p 0) := by
  simp only [parisiTraceLimitCore, Fin.last]; rw [Fin.sum_univ_succ]
  have hlast : (⟨r + 1, Nat.lt_succ_self (r + 1)⟩ : Fin (r + 2)) =
      (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)).succ := rfl
  have h1 : (0 : Fin (r + 1)).succ = (1 : Fin (r + 2)) := rfl
  have h0 : (0 : Fin (r + 1)).castSucc = (0 : Fin (r + 2)) := rfl
  have hsum :
      (∑ x : Fin r,
          m x.succ * (q x.succ.succ * p x.succ.succ - q x.succ.castSucc * p x.succ.castSucc)) =
        ∑ x : Fin r,
          m x.succ * (q x.succ.succ * p x.succ.succ - q x.castSucc.succ * p x.castSucc.succ) :=
    Finset.sum_congr rfl fun x _ ↦ by rfl
  rw [hlast, h1, h0, hsum]; ring

/-- At $r = 1$, `parisiTraceLimitCore 1` recovers $1 - \bar{q}_1 p_1 + m_1 (\bar{q}_1 p_1 -
\bar{q}_0 p_0)$. -/
theorem parisiTraceLimitCore_one (m₁ q₁ q₀ p₁ p₀ : ℝ) :
    parisiTraceLimitCore 1 ![m₁] ![q₀, q₁] ![p₀, p₁] = 1 - q₁ * p₁ + m₁ * (q₁ * p₁ - q₀ * p₀) := by
  rw [parisiTraceLimitCore_succ, parisiTraceLimitCore_zero]; simp
/-- At $r = 2$, `parisiTraceLimitCore 2` recovers the $2$-RSB trace core. -/
theorem parisiTraceLimitCore_two (m₂ m₁ q₂ q₁ q₀ p₂ p₁ p₀ : ℝ) :
    parisiTraceLimitCore 2 ![m₁, m₂] ![q₀, q₁, q₂] ![p₀, p₁, p₂] =
      1 - q₂ * p₂ + m₂ * (q₂ * p₂ - q₁ * p₁) + m₁ * (q₁ * p₁ - q₀ * p₀) := by
  rw [parisiTraceLimitCore_succ, parisiTraceLimitCore_succ, parisiTraceLimitCore_zero]; simp

/-- The general $r$-RSB overlap trace contribution $I_{Q, P}^{(r)}$. -/
noncomputable def parisiIqpR (n r : ℕ) (β : ℝ) (m : Fin r → ℝ) (q p : Fin (r + 1) → ℝ) : ℝ :=
  -(β ^ 2 / (2 * (n : ℝ))) * parisiTraceLimitCore r m q p
/-- Definitional expansion of `parisiIqpR`. -/
theorem parisiIqpR_def (n r : ℕ) (β : ℝ) (m : Fin r → ℝ) (q p : Fin (r + 1) → ℝ) :
    parisiIqpR n r β m q p = -(β ^ 2 / (2 * (n : ℝ))) * parisiTraceLimitCore r m q p := rfl
/-- Specialization of `parisiIqpR` at $r = 1$ to `parisiIqp1`. -/
theorem parisiIqpR_one_eq_parisiIqp1 (n : ℕ) (β m₁ q₁ q₀ p₁ p₀ : ℝ) :
    parisiIqpR n 1 β ![m₁] ![q₀, q₁] ![p₀, p₁] = parisiIqp1 n β m₁ q₁ q₀ p₁ p₀ := by
  rw [parisiIqpR, parisiTraceLimitCore_one, parisiIqp1]
/-- Specialization of `parisiIqpR` at $r = 2$ to `parisiIqp2`. -/
theorem parisiIqpR_two_eq_parisiIqp2 (n : ℕ) (β m₂ m₁ q₂ q₁ q₀ p₂ p₁ p₀ : ℝ) :
    parisiIqpR n 2 β ![m₁, m₂] ![q₀, q₁, q₂] ![p₀, p₁, p₂] =
      parisiIqp2 n β m₂ m₁ q₂ q₁ q₀ p₂ p₁ p₀ := by
  rw [parisiIqpR, parisiTraceLimitCore_two, parisiIqp2]

/-- The $s$-th interior $r$-RSB eigenvalue
$\Lambda_s^{(r)} = (1 - p_r) + \sum_{k=s+1}^r m_k (p_k - p_{k-1})$. -/
def parisiEigLevel (r : ℕ) (m : Fin r → ℝ) (p : Fin (r + 1) → ℝ) (s : Fin (r + 1)) : ℝ :=
  (1 - p (Fin.last r)) +
    ∑ k : Fin r, if s.val ≤ k.val then m k * (p k.succ - p k.castSucc) else 0
/-- Definitional expansion of `parisiEigLevel`. -/
theorem parisiEigLevel_def (r : ℕ) (m : Fin r → ℝ) (p : Fin (r + 1) → ℝ) (s : Fin (r + 1)) :
    parisiEigLevel r m p s = (1 - p (Fin.last r)) +
      ∑ k : Fin r, if s.val ≤ k.val then m k * (p k.succ - p k.castSucc) else 0 := rfl
/-- At $s = \mathrm{Fin.last}\,r$, `parisiEigLevel r m p (Fin.last r)` equals $1 - p_r$. -/
@[simp, grind =] theorem parisiEigLevel_last (r : ℕ) (m : Fin r → ℝ) (p : Fin (r + 1) → ℝ) :
    parisiEigLevel r m p (Fin.last r) = 1 - p (Fin.last r) := by
  rw [parisiEigLevel]
  have h0 : (∑ k : Fin r,
      if (Fin.last r).val ≤ k.val then m k * (p k.succ - p k.castSucc) else 0) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt k.isLt)
  rw [h0, add_zero]

/-- Step relation between adjacent eigenvalues in the $r$-RSB spectrum:
$\Lambda_k^{(r)} = \Lambda_{k+1}^{(r)} + m_{k+1} (p_{k+1} - p_k)$ for $k \in \mathrm{Fin}\,r$. -/
theorem parisiEigLevel_castSucc (r : ℕ) (m : Fin r → ℝ) (p : Fin (r + 1) → ℝ) (k : Fin r) :
    parisiEigLevel r m p k.castSucc =
      parisiEigLevel r m p k.succ + m k * (p k.succ - p k.castSucc) := by
  simp only [parisiEigLevel]
  have hpoint : ∀ j : Fin r,
      (if k.castSucc.val ≤ j.val then m j * (p j.succ - p j.castSucc) else 0) =
        (if k.succ.val ≤ j.val then m j * (p j.succ - p j.castSucc) else 0) +
        (if k = j then m j * (p j.succ - p j.castSucc) else 0) := fun j ↦ by
    simp only [Fin.val_castSucc, Fin.val_succ]
    by_cases hkj : k = j
    · subst hkj; simp [Nat.not_succ_le_self k.val]
    · have hne : k.val ≠ j.val := fun h ↦ hkj (Fin.ext h)
      by_cases hle : k.val ≤ j.val
      · simp [hle, Nat.succ_le_of_lt (lt_of_le_of_ne hle hne), hkj]
      · have hnot : ¬ (k.val + 1 ≤ j.val) := fun h ↦ hle (Nat.le_of_succ_le h)
        simp [hle, hnot, hkj]
  simp_rw [hpoint, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]; ring

/-- Top $r$-RSB eigenvalue
$\lambda_{r+2}^{(r)} = (1 - p_r) + \sum_{k=1}^r m_k (p_k - p_{k-1}) + n_r p_0$. -/
def parisiEigTop (r : ℕ) (n_r : ℝ) (m : Fin r → ℝ) (p : Fin (r + 1) → ℝ) : ℝ :=
  parisiEigLevel r m p 0 + n_r * p 0
/-- Definitional expansion of `parisiEigTop`. -/
theorem parisiEigTop_def (r : ℕ) (n_r : ℝ) (m : Fin r → ℝ) (p : Fin (r + 1) → ℝ) :
    parisiEigTop r n_r m p = parisiEigLevel r m p 0 + n_r * p 0 := rfl

/-- Complete sequence of all $r + 2$ distinct $r$-RSB eigenvalues indexed by `Fin (r + 2)`. -/
def parisiEigR (r : ℕ) (n_r : ℝ) (m : Fin r → ℝ) (p : Fin (r + 1) → ℝ) (idx : Fin (r + 2)) : ℝ :=
  if h : idx.val ≤ r then parisiEigLevel r m p ⟨r - idx.val, by omega⟩ else parisiEigTop r n_r m p
/-- Definitional expansion of `parisiEigR`. -/
theorem parisiEigR_def (r : ℕ) (n_r : ℝ) (m : Fin r → ℝ) (p : Fin (r + 1) → ℝ)
    (idx : Fin (r + 2)) :
    parisiEigR r n_r m p idx =
      if h : idx.val ≤ r then parisiEigLevel r m p ⟨r - idx.val, by omega⟩
      else parisiEigTop r n_r m p := rfl

/-- Multiplicity $n_r / m_{s+1} - n_r / m_s$ of `parisiEigLevel r m p s`. -/
noncomputable def parisiMultLevel (r : ℕ) (n_r : ℝ) (m : Fin r → ℝ) (s : Fin (r + 1)) : ℝ :=
  (if h : s.val < r then n_r / m ⟨s.val, h⟩ else n_r) -
    (if h0 : s.val = 0 then 1 else n_r / m ⟨s.val - 1, by omega⟩)
/-- Definitional expansion of `parisiMultLevel`. -/
theorem parisiMultLevel_def (r : ℕ) (n_r : ℝ) (m : Fin r → ℝ) (s : Fin (r + 1)) :
    parisiMultLevel r n_r m s =
      (if h : s.val < r then n_r / m ⟨s.val, h⟩ else n_r) -
        (if h0 : s.val = 0 then 1 else n_r / m ⟨s.val - 1, by omega⟩) := rfl

/-- General $r$-RSB spectral trace sum $\mathrm{tr}(Q^{(r)} P^{(r)})$. -/
noncomputable def parisiTraceSumRRSB (r : ℕ) (n_r : ℝ) (m : Fin r → ℝ)
    (q p : Fin (r + 1) → ℝ) : ℝ :=
  (∑ s : Fin (r + 1),
      parisiMultLevel r n_r m s * (parisiEigLevel r m q s * parisiEigLevel r m p s)) +
    parisiEigTop r n_r m q * parisiEigTop r n_r m p
/-- Definitional expansion of `parisiTraceSumRRSB`. -/
theorem parisiTraceSumRRSB_def (r : ℕ) (n_r : ℝ) (m : Fin r → ℝ) (q p : Fin (r + 1) → ℝ) :
    parisiTraceSumRRSB r n_r m q p =
      (∑ s : Fin (r + 1),
          parisiMultLevel r n_r m s * (parisiEigLevel r m q s * parisiEigLevel r m p s)) +
        parisiEigTop r n_r m q * parisiEigTop r n_r m p := rfl

private noncomputable def invBlockUpper (r : ℕ) (m : Fin r → ℝ) (s : Fin (r + 1)) : ℝ :=
  if h : s.val < r then (m ⟨s.val, h⟩)⁻¹ else 1
private lemma invBlockUpper_castSucc (r : ℕ) (m : Fin r → ℝ) (k : Fin r) :
    invBlockUpper r m k.castSucc = (m k)⁻¹ := by simp [invBlockUpper, k.isLt]
private lemma invBlockUpper_last (r : ℕ) (m : Fin r → ℝ) :
    invBlockUpper r m (Fin.last r) = 1 := by simp [invBlockUpper]
private lemma parisiMultLevel_zero (r : ℕ) (n_r : ℝ) (m : Fin r → ℝ) :
    parisiMultLevel r n_r m 0 = n_r * invBlockUpper r m 0 - 1 := by
  by_cases hr : 0 < r <;> simp [parisiMultLevel, invBlockUpper, hr, div_eq_mul_inv]
private lemma parisiMultLevel_succ (r : ℕ) (n_r : ℝ) (m : Fin r → ℝ) (k : Fin r) :
    parisiMultLevel r n_r m k.succ = n_r * (invBlockUpper r m k.succ - (m k)⁻¹) := by
  by_cases hr : k.val + 1 < r <;> simp [parisiMultLevel, invBlockUpper, hr] <;> ring

/-- Exact summation-by-parts identity for the $r$-RSB spectral trace sum divided by $n_r$. -/
theorem parisiTraceSumRRSB_div_nr (r : ℕ) {n_r : ℝ} (hn_r : n_r ≠ 0) {m : Fin r → ℝ}
    (hm : ∀ k : Fin r, m k ≠ 0) (q p : Fin (r + 1) → ℝ) :
    parisiTraceSumRRSB r n_r m q p / n_r = parisiTraceLimitCore r m q p + n_r * q 0 * p 0 := by
  let F : Fin (r + 1) → ℝ := fun s ↦ parisiEigLevel r m q s * parisiEigLevel r m p s
  let G : Fin (r + 1) → ℝ := fun s ↦ q s * parisiEigLevel r m p s + p s * parisiEigLevel r m q s
  have hsum_mult :
      (∑ s : Fin (r + 1), parisiMultLevel r n_r m s * F s) =
        -F 0 + n_r * (F (Fin.last r) + ∑ k : Fin r, (m k)⁻¹ * (F k.castSucc - F k.succ)) := by
    rw [Fin.sum_univ_succ, parisiMultLevel_zero]
    have hsucc : (∑ k : Fin r, parisiMultLevel r n_r m k.succ * F k.succ) =
        n_r * ∑ k : Fin r, (invBlockUpper r m k.succ - (m k)⁻¹) * F k.succ := by
      simp_rw [parisiMultLevel_succ, mul_assoc, ← Finset.mul_sum]
    rw [hsucc]
    have habel : invBlockUpper r m 0 * F 0 +
        (∑ k : Fin r, (invBlockUpper r m k.succ - (m k)⁻¹) * F k.succ) =
        F (Fin.last r) + ∑ k : Fin r, (m k)⁻¹ * (F k.castSucc - F k.succ) := by
      have hS1 : (∑ s : Fin (r + 1), invBlockUpper r m s * F s) =
          invBlockUpper r m 0 * F 0 + ∑ k : Fin r, invBlockUpper r m k.succ * F k.succ :=
        Fin.sum_univ_succ _
      have hS2 : (∑ s : Fin (r + 1), invBlockUpper r m s * F s) =
          (∑ k : Fin r, (m k)⁻¹ * F k.castSucc) + F (Fin.last r) := by
        rw [Fin.sum_univ_castSucc, invBlockUpper_last, one_mul]; congr 1
        exact Finset.sum_congr rfl fun k _ ↦ by rw [invBlockUpper_castSucc]
      have hsub1 : (∑ k : Fin r, (invBlockUpper r m k.succ - (m k)⁻¹) * F k.succ) =
          (∑ k : Fin r, invBlockUpper r m k.succ * F k.succ) -
            ∑ k : Fin r, (m k)⁻¹ * F k.succ := by simp_rw [sub_mul, Finset.sum_sub_distrib]
      have hsub2 : (∑ k : Fin r, (m k)⁻¹ * (F k.castSucc - F k.succ)) =
          (∑ k : Fin r, (m k)⁻¹ * F k.castSucc) - ∑ k : Fin r, (m k)⁻¹ * F k.succ := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
      linarith
    linarith [congrArg (n_r * ·) habel]
  have hstep : ∀ k : Fin r,
      (m k)⁻¹ * (F k.castSucc - F k.succ) =
        m k * (q k.succ * p k.succ - q k.castSucc * p k.castSucc) +
          (G k.succ - G k.castSucc) := fun k ↦ by
    dsimp only [F, G]; rw [parisiEigLevel_castSucc r m q k, parisiEigLevel_castSucc r m p k]
    have hmk := hm k; field_simp [hmk]; ring
  have hG_tel : (∑ k : Fin r, (G k.succ - G k.castSucc)) = G (Fin.last r) - G 0 := by
    rw [Finset.sum_sub_distrib]; linarith [Fin.sum_univ_succ G, Fin.sum_univ_castSucc G]
  have hsum_step : (∑ k : Fin r, (m k)⁻¹ * (F k.castSucc - F k.succ)) =
      (∑ k : Fin r, m k * (q k.succ * p k.succ - q k.castSucc * p k.castSucc)) +
        (G (Fin.last r) - G 0) := by simp_rw [hstep, Finset.sum_add_distrib, hG_tel]
  have htop : parisiEigTop r n_r m q * parisiEigTop r n_r m p =
      F 0 + n_r * G 0 + n_r ^ 2 * q 0 * p 0 := by dsimp only [parisiEigTop, F, G]; ring
  have hlast : F (Fin.last r) + G (Fin.last r) = 1 - q (Fin.last r) * p (Fin.last r) := by
    dsimp only [F, G]; rw [parisiEigLevel_last, parisiEigLevel_last]; ring
  have htot : parisiTraceSumRRSB r n_r m q p =
      n_r * (parisiTraceLimitCore r m q p + n_r * q 0 * p 0) := by
    change (∑ s : Fin (r + 1), parisiMultLevel r n_r m s * F s) +
        parisiEigTop r n_r m q * parisiEigTop r n_r m p =
      n_r * (parisiTraceLimitCore r m q p + n_r * q 0 * p 0)
    rw [hsum_mult, hsum_step, htop, parisiTraceLimitCore]
    linarith [congrArg (n_r * ·) hlast]
  rw [htot, mul_div_cancel_left₀ _ hn_r]

/-- Replica limit $n_r \to 0$ of the normalized $r$-RSB spectral trace action. -/
theorem tendsto_parisiIqpR_nr_zero (n r : ℕ) (β : ℝ) {m : Fin r → ℝ}
    (hm : ∀ k : Fin r, m k ≠ 0) (q p : Fin (r + 1) → ℝ) :
    Tendsto (fun n_r : ℝ ↦ -(β ^ 2 / (2 * (n : ℝ) * n_r)) * parisiTraceSumRRSB r n_r m q p)
      (𝓝[≠] 0) (𝓝 (parisiIqpR n r β m q p)) := by
  have hcont : Continuous (fun n_r : ℝ ↦
      -(β ^ 2 / (2 * (n : ℝ))) * (parisiTraceLimitCore r m q p + n_r * q 0 * p 0)) := by fun_prop
  have hlim : Tendsto (fun n_r : ℝ ↦
      -(β ^ 2 / (2 * (n : ℝ))) * (parisiTraceLimitCore r m q p + n_r * q 0 * p 0))
      (𝓝[≠] 0) (𝓝 (parisiIqpR n r β m q p)) := by
    have h0 := hcont.tendsto 0; simp only [zero_mul, add_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with n_r hn_r
  rw [← parisiTraceSumRRSB_div_nr r hn_r hm q p]; ring

/-! ### 5. General $r$-RSB Hierarchical Replica Tree and Finite Block Matrix -/

/-- Hierarchical replica index tree $\prod_{j=0}^r \mathrm{Fin}\,k_j$ of depth $r$ with branching
sizes `k : Fin (r + 1) → ℕ` (so $n_r = \prod_{j=0}^r k_j$). -/
@[reducible]
def ParisiTree : (r : ℕ) → (Fin (r + 1) → ℕ) → Type
  | 0, k => Fin (k 0)
  | r + 1, k => Fin (k 0) × ParisiTree r (fun i ↦ k i.succ)

/-- Finite-type instance on `ParisiTree r k`, definitionally matching product `Fintype` instances
at fixed depths. -/
instance instFintypeParisiTree : (r : ℕ) → (k : Fin (r + 1) → ℕ) → Fintype (ParisiTree r k)
  | 0, k => inferInstanceAs (Fintype (Fin (k 0)))
  | r + 1, k =>
      @instFintypeProd (Fin (k 0)) (ParisiTree r (fun i ↦ k i.succ))
        inferInstance (instFintypeParisiTree r (fun i ↦ k i.succ))

/-- Decidable equality instance on `ParisiTree r k`, definitionally matching product `DecidableEq`
instances at fixed depths. -/
instance instDecidableEqParisiTree :
    (r : ℕ) → (k : Fin (r + 1) → ℕ) → DecidableEq (ParisiTree r k)
  | 0, k => inferInstanceAs (DecidableEq (Fin (k 0)))
  | r + 1, k =>
      @instDecidableEqProd (Fin (k 0)) (ParisiTree r (fun i ↦ k i.succ))
        inferInstance (instDecidableEqParisiTree r (fun i ↦ k i.succ))

/-- Cardinality of `ParisiTree r k`: `Fintype.card (ParisiTree r k) = ∏ i : Fin (r + 1), k i`. -/
theorem card_parisiTree (r : ℕ) (k : Fin (r + 1) → ℕ) :
    Fintype.card (ParisiTree r k) = ∏ i : Fin (r + 1), k i := by
  induction r with
  | zero =>
      rw [Fintype.card_fin, Fin.prod_univ_one]
  | succ r ih =>
      rw [Fintype.card_prod, Fintype.card_fin, ih (fun i ↦ k i.succ), ← Fin.prod_univ_succ]

/-- Canonical constructive equivalence `ParisiTree r k ≃ Fin (∏ i : Fin (r + 1), k i)`. -/
def parisiTreeEquivFin :
    (r : ℕ) → (k : Fin (r + 1) → ℕ) → ParisiTree r k ≃ Fin (∏ i : Fin (r + 1), k i)
  | 0, k => finCongr (Fin.prod_univ_one k).symm
  | r + 1, k =>
      (Equiv.prodCongr (Equiv.refl (Fin (k 0)))
        (parisiTreeEquivFin r (fun i ↦ k i.succ))).trans
        (finProdFinEquiv.trans (finCongr (Fin.prod_univ_succ k).symm))

/-- Block size sequence $m_{s+1} = \prod_{j > s} k_j$ associated with an integer branching tuple
`k : Fin (r + 1) → ℕ`. -/
def parisiNatBlockSizes (r : ℕ) (k : Fin (r + 1) → ℕ) (s : Fin r) : ℝ :=
  ∏ j : Fin (r + 1), if s.val < j.val then (k j : ℝ) else 1

/-- Definitional expansion of `parisiNatBlockSizes`. -/
theorem parisiNatBlockSizes_def (r : ℕ) (k : Fin (r + 1) → ℕ) (s : Fin r) :
    parisiNatBlockSizes r k s = ∏ j : Fin (r + 1), if s.val < j.val then (k j : ℝ) else 1 := rfl

/-- Outermost block size $m_1 = \prod_{i=0}^r k_{i+1}$ of `parisiNatBlockSizes (r + 1) k` at index
`0`. -/
theorem parisiNatBlockSizes_zero (r : ℕ) (k : Fin (r + 2) → ℕ) :
    parisiNatBlockSizes (r + 1) k 0 = ∏ i : Fin (r + 1), (k i.succ : ℝ) := by
  simp only [parisiNatBlockSizes, Fin.val_zero]
  rw [Fin.prod_univ_succ]
  simp

/-- Shift identity `parisiNatBlockSizes (r + 1) k s.succ = parisiNatBlockSizes r (k ∘ succ) s`. -/
theorem parisiNatBlockSizes_succ (r : ℕ) (k : Fin (r + 2) → ℕ) (s : Fin r) :
    parisiNatBlockSizes (r + 1) k s.succ = parisiNatBlockSizes r (fun i ↦ k i.succ) s := by
  simp only [parisiNatBlockSizes]
  rw [Fin.prod_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, not_lt_zero, ↓reduceIte, one_mul, Nat.succ_lt_succ_iff]

/-- Strict positivity of `parisiNatBlockSizes r k s` whenever `∀ j, 0 < k j`. -/
theorem parisiNatBlockSizes_pos {r : ℕ} {k : Fin (r + 1) → ℕ}
    (hk : ∀ j : Fin (r + 1), 0 < k j) (s : Fin r) :
    0 < parisiNatBlockSizes r k s := by
  rw [parisiNatBlockSizes]
  refine Finset.prod_pos fun j _ ↦ ?_
  split_ifs
  · exact Nat.cast_pos.mpr (hk j)
  · exact zero_lt_one

/-- Nonvanishing of `parisiNatBlockSizes r k s` whenever `∀ j, 0 < k j`. -/
theorem parisiNatBlockSizes_ne_zero {r : ℕ} {k : Fin (r + 1) → ℕ}
    (hk : ∀ j : Fin (r + 1), 0 < k j) (s : Fin r) :
    parisiNatBlockSizes r k s ≠ 0 :=
  (parisiNatBlockSizes_pos hk s).ne'

/-- Recursive $r$-RSB hierarchical block matrix $P^{(r)}$ indexed by `ParisiTree r k`. -/
def parisiMatrixR :
    (r : ℕ) → (k : Fin (r + 1) → ℕ) → (Fin (r + 1) → ℝ) →
      Matrix (ParisiTree r k) (ParisiTree r k) ℝ
  | 0, k, p => Matrix.of fun (a b : Fin (k 0)) ↦ (if a = b then 1 - p 0 else 0) + p 0
  | r + 1, k, p => Matrix.of fun a b ↦
      (if a.1 = b.1 then
        parisiMatrixR r (fun i ↦ k i.succ) (fun i ↦ p i.succ) a.2 b.2 - p 0
      else 0) + p 0

/-- Entrywise evaluation of `parisiMatrixR 0 k p`. -/
@[simp, grind =]
theorem parisiMatrixR_zero_apply (k : Fin 1 → ℕ) (p : Fin 1 → ℝ) (a b : ParisiTree 0 k) :
    parisiMatrixR 0 k p a b = (if a = b then 1 - p 0 else 0) + p 0 := rfl

/-- Entrywise evaluation of `parisiMatrixR (r + 1) k p`. -/
@[simp, grind =]
theorem parisiMatrixR_succ_apply (r : ℕ) (k : Fin (r + 2) → ℕ) (p : Fin (r + 2) → ℝ)
    (a b : ParisiTree (r + 1) k) :
    parisiMatrixR (r + 1) k p a b =
      (if a.1 = b.1 then
        parisiMatrixR r (fun i ↦ k i.succ) (fun i ↦ p i.succ) a.2 b.2 - p 0
      else 0) + p 0 := rfl

/-- The general $r$-RSB hierarchical matrix `parisiMatrixR r k p` is symmetric. -/
theorem parisiMatrixR_isSymm (r : ℕ) (k : Fin (r + 1) → ℕ) (p : Fin (r + 1) → ℝ) :
    (parisiMatrixR r k p).IsSymm := by
  induction r with
  | zero =>
      ext a b
      simp only [Matrix.transpose_apply, parisiMatrixR_zero_apply, eq_comm]
  | succ r ih =>
      ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
      simp only [Matrix.transpose_apply, parisiMatrixR_succ_apply]
      have hsub := congr_fun (congr_fun (ih (fun i ↦ k i.succ) (fun i ↦ p i.succ)) a₂) b₂
      simp only [Matrix.transpose_apply] at hsub
      by_cases h1 : a₁ = b₁
      · subst h1; simp [hsub]
      · have h1' : b₁ ≠ a₁ := Ne.symm h1
        simp [h1, h1']

/-- Every diagonal entry of `parisiMatrixR r k p` equals `1`. -/
theorem parisiMatrixR_diag (r : ℕ) (k : Fin (r + 1) → ℕ) (p : Fin (r + 1) → ℝ)
    (a : ParisiTree r k) :
    parisiMatrixR r k p a a = 1 := by
  induction r with
  | zero =>
      simp only [parisiMatrixR_zero_apply, ↓reduceIte]
      ring
  | succ r ih =>
      simp only [parisiMatrixR_succ_apply, ↓reduceIte,
        ih (fun i ↦ k i.succ) (fun i ↦ p i.succ) a.2]
      ring

/-- At depth $r = 1$, `parisiMatrixR 1 ![k₁, m₁] ![p₀, p₁]` coincides with `parisiMatrix1RSB`. -/
theorem parisiMatrixR_one_eq_parisiMatrix1RSB (k₁ m₁ : ℕ) (p₁ p₀ : ℝ) :
    parisiMatrixR 1 ![k₁, m₁] ![p₀, p₁] = parisiMatrix1RSB k₁ m₁ p₁ p₀ := by
  ext (a : Fin k₁ × Fin m₁) (b : Fin k₁ × Fin m₁)
  rcases a with ⟨a₁, a₂⟩; rcases b with ⟨b₁, b₂⟩
  change (if a₁ = b₁ then ((if a₂ = b₂ then 1 - p₁ else 0) + p₁) - p₀ else 0) + p₀ =
    parisiMatrix1RSB k₁ m₁ p₁ p₀ (a₁, a₂) (b₁, b₂)
  rw [parisiMatrix1RSB_apply]
  by_cases h1 : a₁ = b₁ <;> by_cases h2 : a₂ = b₂ <;> simp [h1, h2]

/-- At depth $r = 2$, `parisiMatrixR 2 ![k₁, k₂, m₂] ![p₀, p₁, p₂]` coincides with
`parisiMatrix2RSB`. -/
theorem parisiMatrixR_two_eq_parisiMatrix2RSB (k₁ k₂ m₂ : ℕ) (p₂ p₁ p₀ : ℝ) :
    parisiMatrixR 2 ![k₁, k₂, m₂] ![p₀, p₁, p₂] = parisiMatrix2RSB k₁ k₂ m₂ p₂ p₁ p₀ := by
  ext (a : Fin k₁ × Fin k₂ × Fin m₂) (b : Fin k₁ × Fin k₂ × Fin m₂)
  rcases a with ⟨a₁, a₂, a₃⟩; rcases b with ⟨b₁, b₂, b₃⟩
  change (if a₁ = b₁ then
      ((if a₂ = b₂ then ((if a₃ = b₃ then 1 - p₂ else 0) + p₂) - p₁ else 0) + p₁) - p₀
    else 0) + p₀ = parisiMatrix2RSB k₁ k₂ m₂ p₂ p₁ p₀ (a₁, a₂, a₃) (b₁, b₂, b₃)
  rw [parisiMatrix2RSB_apply]
  by_cases h1 : a₁ = b₁ <;> by_cases h2 : a₂ = b₂ <;> by_cases h3 : a₃ = b₃ <;> simp [h1, h2, h3]

private lemma diag_parisiMatrixR_mul (r : ℕ) (k : Fin (r + 1) → ℕ) (q p : Fin (r + 1) → ℝ)
    (a : ParisiTree r k) :
    (parisiMatrixR r k q * parisiMatrixR r k p) a a =
      parisiTraceLimitCore r (parisiNatBlockSizes r k) q p +
        (∏ j : Fin (r + 1), (k j : ℝ)) * q 0 * p 0 := by
  induction r with
  | zero =>
      rw [Matrix.mul_apply, parisiTraceLimitCore_zero, Fin.prod_univ_one]
      have hpoint : ∀ b : ParisiTree 0 k,
          parisiMatrixR 0 k q a b * parisiMatrixR 0 k p b a =
            (if a = b then 1 - q 0 * p 0 else 0) + q 0 * p 0 := fun b ↦ by
        simp only [parisiMatrixR_zero_apply]
        by_cases hab : a = b
        · subst hab; simp
        · have hba : b ≠ a := Ne.symm hab
          simp [hab, hba]
      simp_rw [hpoint, Finset.sum_add_distrib, sum_ite_eq_const a (1 - q 0 * p 0),
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
  | succ r ih =>
      let k' : Fin (r + 1) → ℕ := fun i ↦ k i.succ
      let q' : Fin (r + 1) → ℝ := fun i ↦ q i.succ
      let p' : Fin (r + 1) → ℝ := fun i ↦ p i.succ
      rw [Matrix.mul_apply]
      rcases a with ⟨a₁, a₂⟩
      have hpoint : ∀ b : Fin (k 0) × ParisiTree r k',
          parisiMatrixR (r + 1) k q (a₁, a₂) b * parisiMatrixR (r + 1) k p b (a₁, a₂) =
            (if a₁ = b.1 then
              parisiMatrixR r k' q' a₂ b.2 * parisiMatrixR r k' p' b.2 a₂ - q 0 * p 0
            else 0) + q 0 * p 0 := by
        rintro ⟨b₁, b₂⟩
        by_cases h1 : a₁ = b₁
        · subst h1
          simp only [parisiMatrixR_succ_apply, ↓reduceIte, k', q', p']
          ring
        · have h1' : b₁ ≠ a₁ := Ne.symm h1
          simp only [parisiMatrixR_succ_apply, h1, h1', ↓reduceIte]
          ring
      simp_rw [hpoint, Finset.sum_add_distrib, Fintype.sum_prod_type]
      have hfst :
          (∑ b₁ : Fin (k 0), ∑ b₂ : ParisiTree r k',
              if a₁ = b₁ then
                parisiMatrixR r k' q' a₂ b₂ * parisiMatrixR r k' p' b₂ a₂ - q 0 * p 0
              else 0) =
            ∑ b₂ : ParisiTree r k',
              (parisiMatrixR r k' q' a₂ b₂ * parisiMatrixR r k' p' b₂ a₂ - q 0 * p 0) := by
        have hinner : ∀ b₁ : Fin (k 0),
            (∑ b₂ : ParisiTree r k',
                if a₁ = b₁ then
                  parisiMatrixR r k' q' a₂ b₂ * parisiMatrixR r k' p' b₂ a₂ - q 0 * p 0
                else 0) =
              if a₁ = b₁ then
                ∑ b₂ : ParisiTree r k',
                  (parisiMatrixR r k' q' a₂ b₂ * parisiMatrixR r k' p' b₂ a₂ - q 0 * p 0)
              else 0 := fun b₁ ↦ by split_ifs <;> simp
        simp_rw [hinner, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [hfst, Finset.sum_sub_distrib, ← Matrix.mul_apply, ih k' q' p' a₂]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, card_parisiTree,
        nsmul_eq_mul, Nat.cast_prod]
      have hm_succ : (fun i : Fin r ↦ parisiNatBlockSizes (r + 1) k i.succ) =
          parisiNatBlockSizes r k' := funext (parisiNatBlockSizes_succ r k)
      have h01 : (0 : Fin (r + 1)).succ = (1 : Fin (r + 2)) := rfl
      rw [parisiTraceLimitCore_succ, hm_succ, parisiNatBlockSizes_zero,
        Fin.prod_univ_succ (fun j : Fin (r + 2) ↦ (k j : ℝ))]
      dsimp only [k', q', p']
      rw [h01]
      ring

/-- Exact trace of the product of two $r$-RSB hierarchical matrices `parisiMatrixR r k q` and
`parisiMatrixR r k p`. -/
theorem trace_parisiMatrixR_mul (r : ℕ) (k : Fin (r + 1) → ℕ) (q p : Fin (r + 1) → ℝ) :
    Matrix.trace (parisiMatrixR r k q * parisiMatrixR r k p) =
      (∏ j : Fin (r + 1), (k j : ℝ)) *
        (parisiTraceLimitCore r (parisiNatBlockSizes r k) q p +
          (∏ j : Fin (r + 1), (k j : ℝ)) * q 0 * p 0) := by
  rw [Matrix.trace]
  simp_rw [Matrix.diag_apply, diag_parisiMatrixR_mul, Finset.sum_const, Finset.card_univ,
    card_parisiTree, nsmul_eq_mul, Nat.cast_prod]

/-- When every branching factor $k_j$ is positive, the finite-matrix trace of
`parisiMatrixR r k q * parisiMatrixR r k p` equals `parisiTraceSumRRSB` evaluated at
$n_r = \prod_{j=0}^r k_j$ and `parisiNatBlockSizes r k`. -/
theorem trace_parisiMatrixR_mul_eq_parisiTraceSumRRSB (r : ℕ)
    {k : Fin (r + 1) → ℕ} (hk : ∀ j : Fin (r + 1), 0 < k j) (q p : Fin (r + 1) → ℝ) :
    Matrix.trace (parisiMatrixR r k q * parisiMatrixR r k p) =
      parisiTraceSumRRSB r (∏ j : Fin (r + 1), (k j : ℝ)) (parisiNatBlockSizes r k) q p := by
  have hn_r : (∏ j : Fin (r + 1), (k j : ℝ)) ≠ 0 :=
    (Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (hk j)).ne'
  have hm : ∀ s : Fin r, parisiNatBlockSizes r k s ≠ 0 := parisiNatBlockSizes_ne_zero hk
  have hdiv := parisiTraceSumRRSB_div_nr r hn_r hm q p
  rw [trace_parisiMatrixR_mul, ← hdiv, mul_div_cancel₀ _ hn_r]

/-- Base-level ($r = 0$) quadratic form identity for `parisiMatrixR 0 k p` against
`blockReplicaOverlap y I₂`. -/
theorem trace_parisiMatrixR_zero_mul_blockReplicaOverlap {m l : ℕ} (k : Fin 1 → ℕ)
    (p : Fin 1 → ℝ) {y : Fin l → Fin m → ℝ} (hy : IsUnitNormFamily y)
    (I₂ : ParisiTree 0 k → Fin l) :
    Matrix.trace (parisiMatrixR 0 k p * blockReplicaOverlap y I₂) =
      (k 0 : ℝ) * (1 - p 0) +
        p 0 * vecNormSq (fun j : Fin m ↦ ∑ a : ParisiTree 0 k, y (I₂ a) j) := by
  have htr : Matrix.trace (parisiMatrixR 0 k p * blockReplicaOverlap y I₂) =
      (∑ a : ParisiTree 0 k, ∑ b : ParisiTree 0 k,
        (if a = b then 1 - p 0 else 0) * vecDot (y (I₂ b)) (y (I₂ a))) +
      (∑ a : ParisiTree 0 k, ∑ b : ParisiTree 0 k,
        p 0 * vecDot (y (I₂ b)) (y (I₂ a))) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, parisiMatrixR_zero_apply,
      blockReplicaOverlap_apply, add_mul, Finset.sum_add_distrib]
  rw [htr, sum_ite_eq_vecDot_of_unitNorm (1 - p 0) hy I₂, sum_all_vecDot_eq_vecNormSq (p 0) y I₂,
    Fintype.card_fin]

/-- Recursive ($r + 1$) quadratic form identity peeling off the outermost replica block sum of
`parisiMatrixR (r + 1) k p * blockReplicaOverlap y I₂`. -/
theorem trace_parisiMatrixR_succ_mul_blockReplicaOverlap {m l : ℕ} (r : ℕ)
    (k : Fin (r + 2) → ℕ) (p : Fin (r + 2) → ℝ) (y : Fin l → Fin m → ℝ)
    (I₂ : ParisiTree (r + 1) k → Fin l) :
    Matrix.trace (parisiMatrixR (r + 1) k p * blockReplicaOverlap y I₂) =
      (∑ u : Fin (k 0),
        (Matrix.trace
          (parisiMatrixR r (fun i ↦ k i.succ) (fun i ↦ p i.succ) *
            blockReplicaOverlap y (fun a₂ ↦ I₂ (u, a₂))) -
          p 0 * vecNormSq
            (fun j : Fin m ↦ ∑ a₂ : ParisiTree r (fun i ↦ k i.succ), y (I₂ (u, a₂)) j))) +
        p 0 * vecNormSq (fun j : Fin m ↦ ∑ a : ParisiTree (r + 1) k, y (I₂ a) j) := by
  let P' := parisiMatrixR r (fun i ↦ k i.succ) (fun i ↦ p i.succ)
  have htr : Matrix.trace (parisiMatrixR (r + 1) k p * blockReplicaOverlap y I₂) =
      (∑ a : ParisiTree (r + 1) k, ∑ b : ParisiTree (r + 1) k,
        (if a.1 = b.1 then P' a.2 b.2 - p 0 else 0) * vecDot (y (I₂ b)) (y (I₂ a))) +
      (∑ a : ParisiTree (r + 1) k, ∑ b : ParisiTree (r + 1) k,
        p 0 * vecDot (y (I₂ b)) (y (I₂ a))) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, parisiMatrixR_succ_apply,
      blockReplicaOverlap_apply, add_mul, Finset.sum_add_distrib, P']
  rw [htr, sum_all_vecDot_eq_vecNormSq (p 0) y I₂]
  congr 1
  simp_rw [Fintype.sum_prod_type]
  have hswap :
      (∑ u₁ : Fin (k 0), ∑ a₂ : ParisiTree r (fun i ↦ k i.succ),
          ∑ u₂ : Fin (k 0), ∑ b₂ : ParisiTree r (fun i ↦ k i.succ),
            (if u₁ = u₂ then P' a₂ b₂ - p 0 else 0) * vecDot (y (I₂ (u₂, b₂))) (y (I₂ (u₁, a₂)))) =
        ∑ u₁ : Fin (k 0), ∑ u₂ : Fin (k 0),
          if u₁ = u₂ then
            ∑ a₂ : ParisiTree r (fun i ↦ k i.succ), ∑ b₂ : ParisiTree r (fun i ↦ k i.succ),
              (P' a₂ b₂ - p 0) * vecDot (y (I₂ (u₂, b₂))) (y (I₂ (u₁, a₂)))
          else 0 := by
    refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u₂ _ ↦ by split_ifs <;> simp
  rw [hswap]
  simp_rw [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  rw [sum_all_vecDot_eq_vecNormSq (p 0) y (fun a₂ ↦ I₂ (u, a₂))]
  rfl

/-- Reindexed $r$-RSB hierarchical matrix on `Fin (∏ j : Fin (r + 1), k j)` via
`parisiTreeEquivFin r k`, directly compatible with `BilinearModel.saddleAction`. -/
def parisiMatrixRFin (r : ℕ) (k : Fin (r + 1) → ℕ) (p : Fin (r + 1) → ℝ) :
    Matrix (Fin (∏ j : Fin (r + 1), k j)) (Fin (∏ j : Fin (r + 1), k j)) ℝ :=
  (parisiMatrixR r k p).reindex (parisiTreeEquivFin r k) (parisiTreeEquivFin r k)

/-- Definitional expansion of `parisiMatrixRFin`. -/
theorem parisiMatrixRFin_def (r : ℕ) (k : Fin (r + 1) → ℕ) (p : Fin (r + 1) → ℝ) :
    parisiMatrixRFin r k p =
      (parisiMatrixR r k p).reindex (parisiTreeEquivFin r k) (parisiTreeEquivFin r k) := rfl

/-- Trace invariance of `parisiMatrixRFin` multiplication under `parisiTreeEquivFin`. -/
theorem trace_parisiMatrixRFin_mul (r : ℕ) (k : Fin (r + 1) → ℕ) (q p : Fin (r + 1) → ℝ) :
    Matrix.trace (parisiMatrixRFin r k q * parisiMatrixRFin r k p) =
      Matrix.trace (parisiMatrixR r k q * parisiMatrixR r k p) := by
  let e := parisiTreeEquivFin r k
  simp only [parisiMatrixRFin, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun b _ ↦ by simp [e]

/-- Replica-assignment sum invariance between `parisiMatrixRFin` against `replicaOverlapQ` and
`parisiMatrixR` against `blockReplicaOverlap`. -/
theorem sum_exp_trace_parisiMatrixRFin_mul_replicaOverlapQ {m l : ℕ} (r : ℕ)
    (k : Fin (r + 1) → ℕ) (p : Fin (r + 1) → ℝ) (c : ℝ) (y : Fin l → Fin m → ℝ) :
    (∑ I₂ : Fin (∏ j : Fin (r + 1), k j) → Fin l,
        Real.exp (c * Matrix.trace (parisiMatrixRFin r k p * replicaOverlapQ y I₂))) =
      ∑ I₂ : ParisiTree r k → Fin l,
        Real.exp (c * Matrix.trace (parisiMatrixR r k p * blockReplicaOverlap y I₂)) := by
  let e := parisiTreeEquivFin r k
  let eI : (ParisiTree r k → Fin l) ≃ (Fin (∏ j : Fin (r + 1), k j) → Fin l) :=
    Equiv.arrowCongr e (Equiv.refl (Fin l))
  rw [← eI.sum_comp]
  refine Finset.sum_congr rfl fun I₂ _ ↦ ?_
  congr 2
  simp only [parisiMatrixRFin, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply, replicaOverlapQ_apply, blockReplicaOverlap_apply]
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun b _ ↦ by simp [e, eI]

end Papers.arxiv_2311_18106
