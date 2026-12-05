module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arian Eamaz, Farhang Yeganegi, Deanna
   Needell, Mojtaba Soltanalian, "One-Bit Quadratic Compressed Sensing: From Sample Abundance to
   Linear Feasibility", arXiv:2303.09594 (v1), https://arxiv.org/abs/2303.09594. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.WaveletMRA.ShannonSampling
public import PaperLib.Optimization.LinearProgramming.RobustDuality
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quadratic Compressed Sensing and One-Bit Linear Feasibility Polyhedron

This module formalizes the quadratic compressed sensing (QCS) matrix-lifting formulation and its
reformulation as an overdetermined linear feasibility problem under one-bit quantization with
time-varying thresholds.

## Main declarations

* `Papers.arxiv_2303_09594.trace_mul_eq_dotProduct_vecRow`: trace-inner-product identity
  $\mathrm{Tr}(\mathbf{A}\mathbf{X}) =
  \mathrm{vec}(\mathbf{A}^\top)^\top \mathrm{vec}(\mathbf{X})$ using canonical `Matrix.vecRow`.
* `Papers.arxiv_2303_09594.outerSelf`: rank-one Hermitian outer product
  $\mathbf{x}\mathbf{x}^{\mathrm{H}}$, proved Hermitian (`outerSelf_hermitian`), positive
  semidefinite (`outerSelf_posSemidef`), rank at most one (`outerSelf_rank_le_one`, equal to
  one when `x ≠ 0`), and satisfying the quadratic lifting identity
  $\mathbf{x}^{\mathrm{H}}\mathbf{A}\mathbf{x}
  = \mathrm{Tr}(\mathbf{A}\mathbf{x}\mathbf{x}^{\mathrm{H}})
  = \mathrm{vec}(\mathbf{A}^\top)^\top \mathrm{vec}(\mathbf{x}\mathbf{x}^{\mathrm{H}})$
  (`qcs_lifting_identity`).
* `Papers.arxiv_2303_09594.l0Norm`, `Papers.arxiv_2303_09594.rowL21Norm`: the $\ell^0$
  support cardinality, row-sparsity preservation under outer products (`outerSelf_row_sparsity`),
  and the mixed $\ell_{2,1}$ norm identity `rowL21Norm_outerSelf`.
* `Papers.arxiv_2303_09594.qcsRankOneFeasibleSet`,
  `Papers.arxiv_2303_09594.qcsSdpFeasibleSet`: rank-one and relaxed SDP feasible sets of QCS,
  with inclusion `qcsRankOneFeasibleSet_subset_sdpFeasibleSet` and lifting membership
  `qcs_lifting_mem_rankOneFeasibleSet`, `qcs_lifting_mem_sdpFeasibleSet`.
* `Papers.arxiv_2303_09594.whittaker_shannon_sampling`: bandlimited signal reconstruction
  from uniform samples at rate `1 / T ≥ Ω / π`.
* `Papers.arxiv_2303_09594.stackedSignDiag`: diagonal sign-margin equivalences for `Real.sign`
  (`oneBitFeasible_iff_diag_mulVec`, `multiOneBitFeasible_iff_stacked`), and the stacked
  diagonal sign matrix $\tilde{\boldsymbol{\Omega}}$.
* `Papers.arxiv_2303_09594.sensingMatrix`, `Papers.arxiv_2303_09594.oneBitQcsMatrix`,
  `Papers.arxiv_2303_09594.oneBitQcsPolyhedron`: the vectorized sensing matrix $\mathbf{V}$,
  combined one-bit QCS matrix $\mathbf{P} = \tilde{\boldsymbol{\Omega}}\mathbf{V}$, and one-bit
  QCS polyhedron $\mathcal{P}$, including its standard matrix-inequality characterization
  (`mem_oneBitQcsPolyhedron_iff`), convexity (`convex_oneBitQcsPolyhedron`), consistency for
  one-bit quantized measurements (`mem_oneBitQcsPolyhedron_of_quantized`), and monotonicity under
  additional threshold experiments (`oneBitQcsPolyhedron_anti_experiments`).

## Source correspondence

Formalizes Section II (`\label{QCS}`, `\eqref{NEG1}`–`\eqref{neg4}`) and Section III
(`\label{ONEBITQCS}`, `\eqref{eq:1}`, `\eqref{eq:5}`–`\eqref{eq:9}`, `\eqref{St_5}`,
`\eqref{eq:800n}`–`\eqref{eq:8n}`) of `ISIT2023_version.tex`
(`arXiv:2303.09594v1`).

## Formalization Notes

None (minor typographic superscript index $\boldsymbol{\Omega}^{(m)}$ in `\eqref{eq:9}` stands
for $\boldsymbol{\Omega}^{(m_1)}$ matching $\ell \in \{1, \dots, m_1\}$ and dimension
$m_1 m \times m$).
-/

public section

namespace Papers.arxiv_2303_09594

open scoped BigOperators ComplexOrder Matrix

/-! ### Matrix vectorization trace identity and Hermitian outer product -/

/-- Trace-inner-product identity $\mathrm{Tr}(\mathbf{A}\mathbf{X}) =
\mathrm{vec}(\mathbf{A}^\top)^\top \mathrm{vec}(\mathbf{X})$ over any semiring. -/
theorem trace_mul_eq_dotProduct_vecRow {m n : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin m) (Fin n) R) (X : Matrix (Fin n) (Fin m) R) :
    (A * X).trace = (Matrix.vecRow Aᵀ) ⬝ᵥ (Matrix.vecRow X) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, dotProduct,
    Fintype.sum_prod_type, Matrix.vecRow_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

/-- Rank-one Hermitian outer product $\mathbf{x}\mathbf{x}^{\mathrm{H}}$ for
$\mathbf{x} \in \mathbb{C}^n$. -/
def outerSelf {n : ℕ} (x : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.vecMulVec x (star x)

theorem outerSelf_def {n : ℕ} (x : Fin n → ℂ) :
    outerSelf x = Matrix.vecMulVec x (star x) := by
  rw [outerSelf]

@[simp]
theorem outerSelf_apply {n : ℕ} (x : Fin n → ℂ) (r s : Fin n) :
    outerSelf x r s = x r * star (x s) := by
  rw [outerSelf, Matrix.vecMulVec_apply, Pi.star_apply]

@[simp]
theorem outerSelf_zero {n : ℕ} :
    outerSelf (0 : Fin n → ℂ) = 0 := by
  ext r s
  simp

/-- The rank-one outer product $\mathbf{x}\mathbf{x}^{\mathrm{H}}$ is Hermitian. -/
theorem outerSelf_hermitian {n : ℕ} (x : Fin n → ℂ) :
    (outerSelf x).IsHermitian := by
  refine Matrix.IsHermitian.ext fun r s ↦ ?_
  simp [mul_comm]

/-- The rank-one outer product $\mathbf{x}\mathbf{x}^{\mathrm{H}}$ is positive semidefinite. -/
theorem outerSelf_posSemidef {n : ℕ} (x : Fin n → ℂ) :
    (outerSelf x).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (outerSelf_hermitian x) fun v ↦ ?_
  have hmul : outerSelf x *ᵥ v = MulOpposite.op (star x ⬝ᵥ v) • x :=
    Matrix.vecMulVec_mulVec x (star x) v
  have hdot : star v ⬝ᵥ (outerSelf x *ᵥ v) = star (star v ⬝ᵥ x) * (star v ⬝ᵥ x) := by
    rw [hmul, dotProduct_smul, op_smul_eq_mul, mul_comm]
    congr 1
    simp [dotProduct, mul_comm]
  rw [hdot]
  exact star_mul_self_nonneg _

/-- The outer product $\mathbf{x}\mathbf{x}^{\mathrm{H}}$ has rank at most `1`. -/
theorem outerSelf_rank_le_one {n : ℕ} (x : Fin n → ℂ) :
    (outerSelf x).rank ≤ 1 := by
  rw [outerSelf_def]
  exact Matrix.rank_vecMulVec_le x (star x)

/-- Any nonzero vector $\mathbf{x} \in \mathbb{C}^n$ satisfies
$\mathrm{rank}(\mathbf{x}\mathbf{x}^{\mathrm{H}}) = 1$. -/
theorem outerSelf_rank_eq_one {n : ℕ} {x : Fin n → ℂ} (hx : x ≠ 0) :
    (outerSelf x).rank = 1 := by
  refine le_antisymm (outerSelf_rank_le_one x) ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hmem : outerSelf x *ᵥ Pi.single i (1 : ℂ) ≠ 0 := by
    intro h0
    have hdiag := congrFun h0 i
    simp only [Matrix.mulVec, dotProduct, outerSelf_apply, RCLike.star_def, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Complex.mul_conj', ← Complex.ofReal_pow, Pi.zero_apply] at hdiag
    exact hi (norm_eq_zero.mp (sq_eq_zero_iff.mp (Complex.ofReal_eq_zero.mp hdiag)))
  rw [Matrix.rank, Nat.succ_le_iff]
  exact Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨outerSelf x *ᵥ Pi.single i 1, ⟨Pi.single i 1, rfl⟩⟩, by simpa using hmem⟩

/-- Trace of the outer product $\mathbf{x}\mathbf{x}^{\mathrm{H}}$ equals $\|\mathbf{x}\|_2^2$. -/
theorem trace_outerSelf {n : ℕ} (x : Fin n → ℂ) :
    (outerSelf x).trace = ((∑ r : Fin n, Complex.normSq (x r) : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, outerSelf_apply, RCLike.star_def,
    Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_sum, ← Complex.sq_norm]

/-- Quadratic form equals the trace inner product with the lifted outer product:
$\mathbf{x}^{\mathrm{H}}\mathbf{A}\mathbf{x}
= \mathrm{Tr}(\mathbf{A}\mathbf{x}\mathbf{x}^{\mathrm{H}})$. -/
theorem dotProduct_mulVec_eq_trace_mul_outerSelf {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) :
    star x ⬝ᵥ (A *ᵥ x) = (A * outerSelf x).trace := by
  simp only [dotProduct, Matrix.mulVec, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    outerSelf_apply, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  ring

/-- Quadratic compressed sensing matrix lifting identity:
$\mathbf{x}^{\mathrm{H}}\mathbf{A}\mathbf{x}
= \mathrm{Tr}(\mathbf{A}\mathbf{x}\mathbf{x}^{\mathrm{H}})
= \mathrm{vec}(\mathbf{A}^\top)^\top \mathrm{vec}(\mathbf{x}\mathbf{x}^{\mathrm{H}})$. -/
theorem qcs_lifting_identity {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) :
    star x ⬝ᵥ (A *ᵥ x) = (A * outerSelf x).trace ∧
      (A * outerSelf x).trace = (Matrix.vecRow Aᵀ) ⬝ᵥ (Matrix.vecRow (outerSelf x)) :=
  ⟨dotProduct_mulVec_eq_trace_mul_outerSelf A x,
    trace_mul_eq_dotProduct_vecRow A (outerSelf x)⟩

/-! ### Row-sparsity, mixed $\ell_{2,1}$ norm, and SDP relaxation -/

/-- The $\ell^0$-norm $\|\mathbf{x}\|_0$, counting the number of nonzero entries of a vector. -/
def l0Norm {n : ℕ} {R : Type*} [Zero R] [DecidableEq R] (x : Fin n → R) : ℕ :=
  (Finset.univ.filter fun i ↦ x i ≠ 0).card

theorem l0Norm_def {n : ℕ} {R : Type*} [Zero R] [DecidableEq R] (x : Fin n → R) :
    l0Norm x = (Finset.univ.filter fun i ↦ x i ≠ 0).card := by
  rw [l0Norm]

@[simp]
theorem l0Norm_zero {n : ℕ} {R : Type*} [Zero R] [DecidableEq R] :
    l0Norm (0 : Fin n → R) = 0 := by
  simp [l0Norm]

/-- The $\ell^0$-norm of an `n`-vector is at most `n`. -/
theorem l0Norm_le_card {n : ℕ} {R : Type*} [Zero R] [DecidableEq R] (x : Fin n → R) :
    l0Norm x ≤ n := by
  calc
    l0Norm x ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := Fintype.card_fin n

/-- If $\mathbf{x} \in \mathbb{C}^n$ has at most $k$ nonzero entries, then
$\mathbf{x}\mathbf{x}^{\mathrm{H}}$ has at most $k$ nonzero rows and each row has at most $k$
nonzero entries. -/
theorem outerSelf_row_sparsity {n k : ℕ} {x : Fin n → ℂ} (hx : l0Norm x ≤ k) :
    {r : Fin n | outerSelf x r ≠ 0}.ncard ≤ k ∧
      ∀ r : Fin n, l0Norm (outerSelf x r) ≤ k := by
  refine ⟨?_, fun r ↦ ?_⟩
  · have hsub : {r : Fin n | outerSelf x r ≠ 0} ⊆
        (Finset.univ.filter fun r : Fin n ↦ x r ≠ 0 : Finset (Fin n)) := by
      intro r hr
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hr ⊢
      intro hxr
      apply hr
      ext s
      simp [hxr]
    calc
      {r : Fin n | outerSelf x r ≠ 0}.ncard
        ≤ ((Finset.univ.filter fun r : Fin n ↦ x r ≠ 0 : Finset (Fin n)) : Set (Fin n)).ncard :=
          Set.ncard_le_ncard hsub
      _ = l0Norm x := Set.ncard_coe_finset _
      _ ≤ k := hx
  · have hsub :
        (Finset.univ.filter fun s : Fin n ↦ outerSelf x r s ≠ 0) ⊆
          Finset.univ.filter fun s : Fin n ↦ x s ≠ 0 := by
      intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      intro hxs
      apply hs
      simp [hxs]
    exact (Finset.card_le_card hsub).trans hx

/-- Mixed $\ell_{2,1}$ row norm $\sum_r (\sum_s |\mathbf{X}_{rs}|^2)^{1/2}$ of a complex matrix
$\mathbf{X} \in \mathbb{C}^{n \times n}$. -/
noncomputable def rowL21Norm {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ∑ r : Fin n, Real.sqrt (∑ s : Fin n, Complex.normSq (X r s))

theorem rowL21Norm_def {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    rowL21Norm X = ∑ r : Fin n, Real.sqrt (∑ s : Fin n, Complex.normSq (X r s)) := by
  rw [rowL21Norm]

/-- The mixed $\ell_{2,1}$ row norm is always nonnegative. -/
theorem rowL21Norm_nonneg {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ rowL21Norm X := by
  rw [rowL21Norm]
  exact Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _

/-- Factorization of the mixed $\ell_{2,1}$ norm on rank-one outer products:
$\|\mathbf{x}\mathbf{x}^{\mathrm{H}}\|_{2,1} = \|\mathbf{x}\|_1 \|\mathbf{x}\|_2$. -/
theorem rowL21Norm_outerSelf {n : ℕ} (x : Fin n → ℂ) :
    rowL21Norm (outerSelf x) =
      (∑ r : Fin n, ‖x r‖) * Real.sqrt (∑ s : Fin n, Complex.normSq (x s)) := by
  simp only [rowL21Norm, outerSelf_apply, Complex.normSq_mul, RCLike.star_def,
    Complex.normSq_conj]
  have hrow : ∀ r : Fin n,
      Real.sqrt (∑ s : Fin n, Complex.normSq (x r) * Complex.normSq (x s)) =
        ‖x r‖ * Real.sqrt (∑ s : Fin n, Complex.normSq (x s)) := by
    intro r
    rw [← Finset.mul_sum, Real.sqrt_mul (Complex.normSq_nonneg _), ← Complex.sq_norm,
      Real.sqrt_sq (norm_nonneg _)]
  simp_rw [hrow, ← Finset.sum_mul]

/-- Feasible set of the lifted rank-one QCS reformulation: positive semidefinite rank-one
matrices $\mathbf{X} \in \mathbb{C}^{n \times n}$ satisfying $\mathrm{Tr}(\mathbf{A}_j \mathbf{X})
= y_j$ and the strict mixed $\ell_{2,1}$ bound $\|\mathbf{X}\|_{2,1} < \eta$. -/
def qcsRankOneFeasibleSet {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (y : Fin m → ℂ)
    (η : ℝ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {X | (∀ j : Fin m, (A j * X).trace = y j) ∧ rowL21Norm X < η ∧ X.rank = 1 ∧ X.PosSemidef}

theorem qcsRankOneFeasibleSet_def {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (y : Fin m → ℂ) (η : ℝ) :
    qcsRankOneFeasibleSet A y η =
      {X | (∀ j : Fin m, (A j * X).trace = y j) ∧ rowL21Norm X < η ∧ X.rank = 1 ∧
        X.PosSemidef} := by
  rw [qcsRankOneFeasibleSet]

@[simp]
theorem mem_qcsRankOneFeasibleSet_iff {m n : ℕ} {A : Fin m → Matrix (Fin n) (Fin n) ℂ}
    {y : Fin m → ℂ} {η : ℝ} {X : Matrix (Fin n) (Fin n) ℂ} :
    X ∈ qcsRankOneFeasibleSet A y η ↔
      (∀ j : Fin m, (A j * X).trace = y j) ∧ rowL21Norm X < η ∧ X.rank = 1 ∧ X.PosSemidef := by
  rw [qcsRankOneFeasibleSet, Set.mem_ofPred_eq]

/-- Feasible set $\mathcal{F}_{\mathbf{X}}$ of the lifted semidefinite relaxation of quadratic
compressed sensing: positive semidefinite matrices $\mathbf{X} \in \mathbb{C}^{n \times n}$
satisfying $\mathrm{Tr}(\mathbf{A}_j \mathbf{X}) = y_j$ and the strict mixed $\ell_{2,1}$
row-sparsity bound $\sum_r (\sum_s |\mathbf{X}_{rs}|^2)^{1/2} < \eta$. -/
def qcsSdpFeasibleSet {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (y : Fin m → ℂ)
    (η : ℝ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {X | (∀ j : Fin m, (A j * X).trace = y j) ∧ rowL21Norm X < η ∧ X.PosSemidef}

theorem qcsSdpFeasibleSet_def {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (y : Fin m → ℂ) (η : ℝ) :
    qcsSdpFeasibleSet A y η =
      {X | (∀ j : Fin m, (A j * X).trace = y j) ∧ rowL21Norm X < η ∧ X.PosSemidef} := by
  rw [qcsSdpFeasibleSet]

@[simp]
theorem mem_qcsSdpFeasibleSet_iff {m n : ℕ} {A : Fin m → Matrix (Fin n) (Fin n) ℂ}
    {y : Fin m → ℂ} {η : ℝ} {X : Matrix (Fin n) (Fin n) ℂ} :
    X ∈ qcsSdpFeasibleSet A y η ↔
      (∀ j : Fin m, (A j * X).trace = y j) ∧ rowL21Norm X < η ∧ X.PosSemidef := by
  rw [qcsSdpFeasibleSet, Set.mem_ofPred_eq]

/-- Relaxing the rank-one constraint preserves feasibility in $\mathcal{F}_{\mathbf{X}}$. -/
theorem qcsRankOneFeasibleSet_subset_sdpFeasibleSet {m n : ℕ}
    (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (y : Fin m → ℂ) (η : ℝ) :
    qcsRankOneFeasibleSet A y η ⊆ qcsSdpFeasibleSet A y η := by
  intro X hX
  rw [mem_qcsRankOneFeasibleSet_iff] at hX
  rw [mem_qcsSdpFeasibleSet_iff]
  exact ⟨hX.1, hX.2.1, hX.2.2.2⟩

/-- Any nonzero signal $\mathbf{x} \in \mathbb{C}^n$ satisfying the quadratic measurements and
the lifted $\ell_{2,1}$ bound lifts into the rank-one QCS feasible set. -/
theorem qcs_lifting_mem_rankOneFeasibleSet {m n : ℕ}
    {A : Fin m → Matrix (Fin n) (Fin n) ℂ} {y : Fin m → ℂ} {η : ℝ} {x : Fin n → ℂ}
    (hx : x ≠ 0) (hmeas : ∀ j : Fin m, star x ⬝ᵥ (A j *ᵥ x) = y j)
    (hnorm : rowL21Norm (outerSelf x) < η) :
    outerSelf x ∈ qcsRankOneFeasibleSet A y η := by
  rw [mem_qcsRankOneFeasibleSet_iff]
  exact ⟨fun j ↦ (dotProduct_mulVec_eq_trace_mul_outerSelf (A j) x).symm.trans (hmeas j),
    hnorm, outerSelf_rank_eq_one hx, outerSelf_posSemidef x⟩

/-- Any signal $\mathbf{x} \in \mathbb{C}^n$ satisfying the quadratic measurements
$\mathbf{x}^{\mathrm{H}}\mathbf{A}_j\mathbf{x} = y_j$ and the lifted $\ell_{2,1}$ bound
$\|\mathbf{x}\mathbf{x}^{\mathrm{H}}\|_{2,1} < \eta$ lifts to a point
$\mathbf{x}\mathbf{x}^{\mathrm{H}} \in \mathcal{F}_{\mathbf{X}}$ of the SDP feasible set. -/
theorem qcs_lifting_mem_sdpFeasibleSet {m n : ℕ}
    {A : Fin m → Matrix (Fin n) (Fin n) ℂ} {y : Fin m → ℂ} {η : ℝ} {x : Fin n → ℂ}
    (hmeas : ∀ j : Fin m, star x ⬝ᵥ (A j *ᵥ x) = y j)
    (hnorm : rowL21Norm (outerSelf x) < η) :
    outerSelf x ∈ qcsSdpFeasibleSet A y η := by
  rw [mem_qcsSdpFeasibleSet_iff]
  exact ⟨fun j ↦ (dotProduct_mulVec_eq_trace_mul_outerSelf (A j) x).symm.trans (hmeas j),
    hnorm, outerSelf_posSemidef x⟩

/-! ### One-bit sampling with time-varying thresholds -/

/-- Whittaker–Shannon–Kotelnikov sampling reconstruction: any continuous `Ω`-bandlimited
signal `y : ℝ → ℂ` sampled at interval `0 < T ≤ π / Ω` satisfies
`y(t) = ∑' k : ℤ, y(k * T) * sinc(π * (t / T - k))`. -/
theorem whittaker_shannon_sampling {Ω T : ℝ} (hΩ : 0 < Ω) (hT : 0 < T) (hNyq : T ≤ Real.pi / Ω)
    {y : ℝ → ℂ} (hy_cont : Continuous y) (hy_bl : MeasureTheory.IsBandLimited Ω y) (t : ℝ) :
    y t = ∑' k : ℤ,
      y ((k : ℝ) * T) * ((Real.sinc (Real.pi * (t / T - (k : ℝ))) : ℝ) : ℂ) := by
  have hbw : Ω ≤ Real.pi / T := by
    rw [le_div_iff₀ hT, mul_comm]
    exact (le_div_iff₀ hΩ).mp hNyq
  have hbl' : MeasureTheory.IsBandLimited (Real.pi / T) y := hy_bl.mono hbw
  have hpiT : 0 < Real.pi / T := div_pos Real.pi_pos hT
  have htsum := hbl'.eq_tsum_shannon hpiT hy_cont t
  refine htsum.trans (tsum_congr fun k ↦ ?_)
  have harg1 : (k : ℝ) * Real.pi / (Real.pi / T) = (k : ℝ) * T := by
    field_simp [Real.pi_ne_zero, hT.ne']
  have harg2 : (Real.pi / T) * t - (k : ℝ) * Real.pi = Real.pi * (t / T - (k : ℝ)) := by
    field_simp [hT.ne']
  rw [harg1, harg2]

/-- Equivalence between componentwise one-bit sign-margin inequalities
$\mathbf{r} \odot (\mathbf{y} - \boldsymbol{\tau}) \ge \mathbf{0}$ and the diagonal-matrix form
$\boldsymbol{\Omega}\mathbf{y} \succeq \mathbf{r} \odot \boldsymbol{\tau}$ with
$\boldsymbol{\Omega} = \mathrm{diag}(\mathbf{r})$. -/
theorem oneBitFeasible_iff_diag_mulVec {m : ℕ} (r y τ : Fin m → ℝ) :
    (∀ k : Fin m, 0 ≤ r k * (y k - τ k)) ↔
      ∀ k : Fin m, (Matrix.diagonal r *ᵥ y) k ≥ r k * τ k := by
  refine forall_congr' fun k ↦ ?_
  rw [ge_iff_le, Matrix.mulVec_diagonal, mul_sub, sub_nonneg]

/-- Stacked diagonal sign matrix
$\tilde{\boldsymbol{\Omega}} = [\boldsymbol{\Omega}^{(1)} \mid \cdots \mid
\boldsymbol{\Omega}^{(m_1)}]^\top \in \mathbb{R}^{m_1 m \times m}$
built from the $m \times m_1$ sign matrix $\mathbf{R}$ whose columns are
$\mathbf{r}^{(\ell)}$. -/
def stackedSignDiag {m m₁ : ℕ} (R : Matrix (Fin m) (Fin m₁) ℝ) :
    Matrix (Fin m₁ × Fin m) (Fin m) ℝ :=
  Matrix.of fun p k ↦ if p.2 = k then R k p.1 else 0

theorem stackedSignDiag_def {m m₁ : ℕ} (R : Matrix (Fin m) (Fin m₁) ℝ) :
    stackedSignDiag R = Matrix.of fun p k ↦ if p.2 = k then R k p.1 else 0 := by
  rw [stackedSignDiag]

@[simp]
theorem stackedSignDiag_apply {m m₁ : ℕ} (R : Matrix (Fin m) (Fin m₁) ℝ)
    (p : Fin m₁ × Fin m) (k : Fin m) :
    stackedSignDiag R p k = if p.2 = k then R k p.1 else 0 := by
  rw [stackedSignDiag, Matrix.of_apply]

@[simp]
theorem stackedSignDiag_mulVec_apply {m m₁ : ℕ} (R : Matrix (Fin m) (Fin m₁) ℝ)
    (y : Fin m → ℝ) (p : Fin m₁ × Fin m) :
    (stackedSignDiag R *ᵥ y) p = R p.2 p.1 * y p.2 := by
  simp [Matrix.mulVec, dotProduct, stackedSignDiag]

/-- Equivalence between the $m_1$ separate diagonal one-bit linear systems
$\boldsymbol{\Omega}^{(\ell)}\mathbf{y} \succeq \mathbf{r}^{(\ell)} \odot
\boldsymbol{\tau}^{(\ell)}$ and the stacked linear inequality system
$\tilde{\boldsymbol{\Omega}}\mathbf{y} \succeq \mathrm{vec}(\mathbf{R}) \odot
\mathrm{vec}(\boldsymbol{\Gamma})$. -/
theorem multiOneBitFeasible_iff_stacked {m m₁ : ℕ} (R Γ : Matrix (Fin m) (Fin m₁) ℝ)
    (y : Fin m → ℝ) :
    (∀ (ℓ : Fin m₁) (j : Fin m),
        (Matrix.diagonal (fun k ↦ R k ℓ) *ᵥ y) j ≥ R j ℓ * Γ j ℓ) ↔
      ∀ p : Fin m₁ × Fin m, (stackedSignDiag R *ᵥ y) p ≥ R p.2 p.1 * Γ p.2 p.1 := by
  simp only [Matrix.mulVec_diagonal, stackedSignDiag_mulVec_apply]
  exact ⟨fun h p ↦ h p.1 p.2, fun h ℓ j ↦ h (ℓ, j)⟩

/-! ### One-Bit QCS polyhedron -/

/-- Sensing matrix $\mathbf{V} \in \mathbb{R}^{m \times n^2}$ whose $j$-th row is
$\mathrm{vec}(\mathbf{A}_j^\top)$, satisfying
$\mathbf{V}\mathrm{vec}(\mathbf{X}) = (\mathrm{Tr}(\mathbf{A}_j \mathbf{X}))_{j=1}^m$. -/
def sensingMatrix {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n × Fin n) ℝ :=
  Matrix.of fun j p ↦ (A j)ᵀ p.1 p.2

theorem sensingMatrix_def {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    sensingMatrix A = Matrix.of fun j p ↦ (A j)ᵀ p.1 p.2 := by
  rw [sensingMatrix]

@[simp]
theorem sensingMatrix_apply {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (j : Fin m) (p : Fin n × Fin n) :
    sensingMatrix A j p = (A j)ᵀ p.1 p.2 := by
  rw [sensingMatrix, Matrix.of_apply]

/-- Applying the sensing matrix $\mathbf{V}$ to $\mathrm{vec}(\mathbf{X})$ computes the trace
measurements $\mathrm{Tr}(\mathbf{A}_j \mathbf{X})$. -/
theorem sensingMatrix_mulVec_vecRow {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    sensingMatrix A *ᵥ Matrix.vecRow X = fun j ↦ (A j * X).trace := by
  ext j
  rw [trace_mul_eq_dotProduct_vecRow]
  simp [Matrix.mulVec, dotProduct, sensingMatrix, Matrix.vecRow_apply]

@[simp]
theorem sensingMatrix_mulVec_vecRow_apply {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) (j : Fin m) :
    (sensingMatrix A *ᵥ Matrix.vecRow X) j = (A j * X).trace :=
  congrFun (sensingMatrix_mulVec_vecRow A X) j

/-- Combined one-bit sensing matrix
$\mathbf{P} = \tilde{\boldsymbol{\Omega}}\mathbf{V} \in \mathbb{R}^{m_1 m \times n^2}$
for the one-bit QCS linear feasibility system. -/
def oneBitQcsMatrix {m m₁ n : ℕ} (R : Matrix (Fin m) (Fin m₁) ℝ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin m₁ × Fin m) (Fin n × Fin n) ℝ :=
  stackedSignDiag R * sensingMatrix A

theorem oneBitQcsMatrix_def {m m₁ n : ℕ} (R : Matrix (Fin m) (Fin m₁) ℝ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    oneBitQcsMatrix R A = stackedSignDiag R * sensingMatrix A := by
  rw [oneBitQcsMatrix]

@[simp]
theorem oneBitQcsMatrix_mulVec_vecRow_apply {m m₁ n : ℕ} (R : Matrix (Fin m) (Fin m₁) ℝ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin n) ℝ)
    (p : Fin m₁ × Fin m) :
    (oneBitQcsMatrix R A *ᵥ Matrix.vecRow X) p = R p.2 p.1 * (A p.2 * X).trace := by
  rw [oneBitQcsMatrix, ← Matrix.mulVec_mulVec, stackedSignDiag_mulVec_apply,
    sensingMatrix_mulVec_vecRow_apply]

/-- The one-bit QCS polyhedron
$\mathcal{P} = \{\mathbf{X} \in \mathbb{R}^{n \times n} \mid
r^{(\ell)}_j \mathrm{vec}(\mathbf{A}_j^\top)^\top \mathrm{vec}(\mathbf{X})
\ge r^{(\ell)}_j \tau^{(\ell)}_j,\ \ell \in \mathcal{L},\ j \in \mathcal{J}\}$. -/
def oneBitQcsPolyhedron {m m₁ n : ℕ} (R Γ : Matrix (Fin m) (Fin m₁) ℝ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℝ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {X | ∀ (ℓ : Fin m₁) (j : Fin m),
    R j ℓ * ((Matrix.vecRow (A j)ᵀ) ⬝ᵥ (Matrix.vecRow X)) ≥ R j ℓ * Γ j ℓ}

theorem oneBitQcsPolyhedron_def {m m₁ n : ℕ} (R Γ : Matrix (Fin m) (Fin m₁) ℝ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    oneBitQcsPolyhedron R Γ A =
      {X | ∀ (ℓ : Fin m₁) (j : Fin m),
        R j ℓ * ((Matrix.vecRow (A j)ᵀ) ⬝ᵥ (Matrix.vecRow X)) ≥ R j ℓ * Γ j ℓ} := by
  rw [oneBitQcsPolyhedron]

/-- Trace-form characterization of membership in the one-bit QCS polyhedron $\mathcal{P}$. -/
theorem mem_oneBitQcsPolyhedron_trace_iff {m m₁ n : ℕ} {R Γ : Matrix (Fin m) (Fin m₁) ℝ}
    {A : Fin m → Matrix (Fin n) (Fin n) ℝ} {X : Matrix (Fin n) (Fin n) ℝ} :
    X ∈ oneBitQcsPolyhedron R Γ A ↔
      ∀ (ℓ : Fin m₁) (j : Fin m), R j ℓ * (A j * X).trace ≥ R j ℓ * Γ j ℓ := by
  simp only [oneBitQcsPolyhedron, Set.mem_ofPred_eq, trace_mul_eq_dotProduct_vecRow]

/-- Equivalence between the componentwise one-bit QCS polyhedron and its standard matrix
inequality form $\mathbf{P}\mathrm{vec}(\mathbf{X})
\succeq \mathrm{vec}(\mathbf{R}) \odot \mathrm{vec}(\boldsymbol{\Gamma})$. -/
theorem mem_oneBitQcsPolyhedron_iff {m m₁ n : ℕ} {R Γ : Matrix (Fin m) (Fin m₁) ℝ}
    {A : Fin m → Matrix (Fin n) (Fin n) ℝ} {X : Matrix (Fin n) (Fin n) ℝ} :
    X ∈ oneBitQcsPolyhedron R Γ A ↔
      ∀ p : Fin m₁ × Fin m,
        (oneBitQcsMatrix R A *ᵥ Matrix.vecRow X) p ≥ R p.2 p.1 * Γ p.2 p.1 := by
  simp only [mem_oneBitQcsPolyhedron_trace_iff, oneBitQcsMatrix_mulVec_vecRow_apply]
  exact ⟨fun h p ↦ h p.1 p.2, fun h ℓ j ↦ h (ℓ, j)⟩

/-- The one-bit QCS polyhedron $\mathcal{P}$ is convex in $\mathbb{R}^{n \times n}$. -/
theorem convex_oneBitQcsPolyhedron {m m₁ n : ℕ} (R Γ : Matrix (Fin m) (Fin m₁) ℝ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    Convex ℝ (oneBitQcsPolyhedron R Γ A) := by
  rw [convex_iff_forall_pos]
  intro X hX Y hY a b ha hb hab
  rw [mem_oneBitQcsPolyhedron_trace_iff] at hX hY ⊢
  intro ℓ j
  have htr : (A j * (a • X + b • Y)).trace = a * (A j * X).trace + b * (A j * Y).trace := by
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  have h1 : a * (R j ℓ * Γ j ℓ) ≤ a * (R j ℓ * (A j * X).trace) :=
    mul_le_mul_of_nonneg_left (hX ℓ j) ha.le
  have h2 : b * (R j ℓ * Γ j ℓ) ≤ b * (R j ℓ * (A j * Y).trace) :=
    mul_le_mul_of_nonneg_left (hY ℓ j) hb.le
  rw [ge_iff_le, htr]
  calc
    R j ℓ * Γ j ℓ = 1 * (R j ℓ * Γ j ℓ) := (one_mul _).symm
    _ = (a + b) * (R j ℓ * Γ j ℓ) := by rw [hab]
    _ = a * (R j ℓ * Γ j ℓ) + b * (R j ℓ * Γ j ℓ) := by ring
    _ ≤ a * (R j ℓ * (A j * X).trace) + b * (R j ℓ * (A j * Y).trace) := add_le_add h1 h2
    _ = R j ℓ * (a * (A j * X).trace + b * (A j * Y).trace) := by ring

/-- Any target matrix $\mathbf{X}^\star$ whose linear measurements
$y_j = \mathrm{Tr}(\mathbf{A}_j \mathbf{X}^\star)$ are quantized via
$R_{j,\ell} = \mathrm{sgn}(y_j - \Gamma_{j,\ell})$ belongs to the one-bit QCS polyhedron
$\mathcal{P}$. -/
theorem mem_oneBitQcsPolyhedron_of_quantized {m m₁ n : ℕ}
    {A : Fin m → Matrix (Fin n) (Fin n) ℝ} {X_star : Matrix (Fin n) (Fin n) ℝ}
    {y : Fin m → ℝ} {R Γ : Matrix (Fin m) (Fin m₁) ℝ}
    (hmeas : ∀ j : Fin m, (A j * X_star).trace = y j)
    (hquant : ∀ (j : Fin m) (ℓ : Fin m₁), R j ℓ = Real.sign (y j - Γ j ℓ)) :
    X_star ∈ oneBitQcsPolyhedron R Γ A := by
  rw [mem_oneBitQcsPolyhedron_trace_iff]
  intro ℓ j
  have hsign : 0 ≤ Real.sign (y j - Γ j ℓ) * (y j - Γ j ℓ) :=
    Real.sign_mul_nonneg (y j - Γ j ℓ)
  rw [ge_iff_le, hmeas j, hquant j ℓ]
  linarith

/-- Adding more one-bit threshold experiments shrinks (or preserves) the one-bit QCS
polyhedron: restricting from $m_1'$ experiments to $m_1$ experiments via an embedding
$f : \mathrm{Fin}\, m_1 \hookrightarrow \mathrm{Fin}\, m_1'$ yields a superset polyhedron. -/
theorem oneBitQcsPolyhedron_anti_experiments {m m₁ m₁' n : ℕ}
    (R : Matrix (Fin m) (Fin m₁') ℝ) (Γ : Matrix (Fin m) (Fin m₁') ℝ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℝ) (f : Fin m₁ ↪ Fin m₁') :
    oneBitQcsPolyhedron R Γ A ⊆
      oneBitQcsPolyhedron (R.submatrix id f) (Γ.submatrix id f) A := by
  intro X hX ℓ j
  simpa [oneBitQcsPolyhedron] using hX (f ℓ) j

end Papers.arxiv_2303_09594

end
