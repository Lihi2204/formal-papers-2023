module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Greenstein, Nadav Hallak, "An Augmented
   Lagrangian Approach to Composite Problems with a Random Linear Operator", arXiv:2305.01055 (v2),
   https://arxiv.org/abs/2305.01055. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2305_01055.Defs
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Linear Map Extension, Full-Rank Reduction, and Empirical Lipschitz Bound

This module formalizes rank characterizations of Euclidean matrix operators, uniform sphere nullity
of proper subspaces, almost-sure full-rank square extension of a surjective random linear operator,
equivalence of the extended composite problem, positive minimum Gram eigenvalue characterizations,
and the global Lipschitz bound on the empirical Lipschitz constant from `arXiv:2305.01055v2` under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2305.01055».surjective_toEuclideanLin_iff_rank_eq`,
  `Papers.«arxiv-2305.01055».injective_toEuclideanLin_iff_rank_eq`,
  `Papers.«arxiv-2305.01055».not_injective_toEuclideanLin_of_lt`,
  `Papers.«arxiv-2305.01055».not_surjective_toEuclideanLin_of_lt`.
- `Papers.«arxiv-2305.01055».uniformSphereMeasure_submodule_eq_zero`,
  `Papers.«arxiv-2305.01055».extendMatrixRows`, `Papers.«arxiv-2305.01055».extendMatrixSquare`,
  `Papers.«arxiv-2305.01055».expectedMatrix_extendMatrixRows_rank_ae`,
  `Papers.«arxiv-2305.01055».expectedMatrix_extendMatrixSquare_fullRank_ae`,
  `Papers.«arxiv-2305.01055».expectedMatrix_extendMatrixSquare_fullRank_ae_pi`.
- `Papers.«arxiv-2305.01055».firstCoordsProj`, `Papers.«arxiv-2305.01055».extendNonsmoothObj`,
  `Papers.«arxiv-2305.01055».compositeObj_extendMatrixSquare_eq`,
  `Papers.«arxiv-2305.01055».criticalSet_compositeObj_extendMatrixSquare_eq`,
  `Papers.«arxiv-2305.01055».hasFullRankExpectation_iff_bijective`,
  `Papers.«arxiv-2305.01055».eEmpiricalLipschitz_le_eGlobalLipschitz`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2305.01055v2`):
- `\label{sec:Properties of the linear map}`: unlabelled Definition, row-concatenation
  procedure and `\label{lemma_matrix_extension}`, extended nonsmooth objective
  equivalence, and `\label{corollary:1}`.
- `\label{sec:Lipschitz and Empirical Lipschitz Constants}`:
  `\label{lemma_empirical_lipschitz_bounded_by_lipschitz}`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal NNReal Pointwise Topology InnerProductSpace Matrix

namespace Papers.arxiv_2305_01055

/-! ### 1. Surjectivity, Injectivity, and Rank of Euclidean Matrix Maps -/

/-- `A.toEuclideanLin` is surjective if and only if $\mathrm{rank}(A) = m$. -/
theorem surjective_toEuclideanLin_iff_rank_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Function.Surjective A.toEuclideanLin ↔ A.rank = m := by
  rw [← LinearMap.range_eq_top, Matrix.rank_eq_finrank_range_toEuclideanLin]
  refine ⟨fun h ↦ by rw [h, finrank_top, finrank_euclideanSpace_fin], fun h ↦ ?_⟩
  apply Submodule.eq_top_of_finrank_eq; rwa [finrank_euclideanSpace_fin]

/-- `A.toEuclideanLin` is injective if and only if $\mathrm{rank}(A) = n$. -/
theorem injective_toEuclideanLin_iff_rank_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Function.Injective A.toEuclideanLin ↔ A.rank = n := by
  have hrn := LinearMap.finrank_range_add_finrank_ker A.toEuclideanLin
  rw [finrank_euclideanSpace_fin, ← Matrix.rank_eq_finrank_range_toEuclideanLin] at hrn
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]; omega

/-- For $A \in \mathbb{R}^{n \times n}$, `A.toEuclideanLin` is bijective iff $\mathrm{rank}(A) = n$.
-/
theorem bijective_toEuclideanLin_iff_rank_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Function.Bijective A.toEuclideanLin ↔ A.rank = n := by
  rw [Function.Bijective, injective_toEuclideanLin_iff_rank_eq,
    surjective_toEuclideanLin_iff_rank_eq, and_self]

private lemma rank_le_rows {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : A.rank ≤ m := by
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
  exact (Submodule.finrank_le _).trans_eq (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m))

private lemma rank_le_cols {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : A.rank ≤ n := by
  have hrn := LinearMap.finrank_range_add_finrank_ker A.toEuclideanLin
  rw [finrank_euclideanSpace_fin, ← Matrix.rank_eq_finrank_range_toEuclideanLin] at hrn; omega

/-- When $m < n$, no linear map $A : \mathbb{R}^n \to \mathbb{R}^m$ can be injective. -/
theorem not_injective_toEuclideanLin_of_lt {m n : ℕ} (hmn : m < n) (A : Matrix (Fin m) (Fin n) ℝ) :
    ¬ Function.Injective A.toEuclideanLin := by
  rw [injective_toEuclideanLin_iff_rank_eq]; have := rank_le_rows A; omega

/-- When $m < n$, no linear map $G : \mathbb{R}^m \to \mathbb{R}^n$ can be surjective. -/
theorem not_surjective_toEuclideanLin_of_lt {m n : ℕ} (hmn : m < n) (G : Matrix (Fin n) (Fin m) ℝ) :
    ¬ Function.Surjective G.toEuclideanLin := by
  rw [surjective_toEuclideanLin_iff_rank_eq]; have := rank_le_cols G; omega

/-- $\lambda_{\min}(A^T A) > 0$ is equivalent to injectivity of `A.toEuclideanLin`. -/
theorem gramMinEig_pos_iff_injective {m n : ℕ} [NeZero n] {A : Matrix (Fin m) (Fin n) ℝ} :
    0 < gramMinEig A ↔ Function.Injective A.toEuclideanLin := by
  constructor
  · intro hpos; rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro v hv
    have hle := (gramMinEig_mul_norm_sq_le A v).1
    rw [LinearMap.mem_ker.mp hv, norm_zero] at hle
    have hnorm0 : ‖v‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right (by simpa using hle) hpos
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm0 (sq_nonneg _)))
  · intro hinj; obtain ⟨u, hu_norm, hu_eq⟩ := exists_unit_norm_sq_eq_gramMinEig A
    have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu_norm
    rw [← hu_eq]; exact sq_pos_of_pos (norm_pos_iff.mpr fun hAu ↦ hu_ne (hinj (by simpa using hAu)))

/-- $\lambda_{\min}(A^T A) > 0$ is equivalent to $\mathrm{rank}(A) = n$. -/
theorem gramMinEig_pos_iff_rank_eq {m n : ℕ} [NeZero n] {A : Matrix (Fin m) (Fin n) ℝ} :
    0 < gramMinEig A ↔ A.rank = n :=
  gramMinEig_pos_iff_injective.trans (injective_toEuclideanLin_iff_rank_eq A)

/-- For $A \in \mathbb{R}^{n \times n}$, $\lambda_{\min}(A^T A) > 0$ iff `A.toEuclideanLin` is
bijective. -/
theorem gramMinEig_pos_iff_bijective {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} :
    0 < gramMinEig A ↔ Function.Bijective A.toEuclideanLin :=
  gramMinEig_pos_iff_rank_eq.trans (bijective_toEuclideanLin_iff_rank_eq A).symm

/-- For $A \in \mathbb{R}^{n \times n}$, $\lambda_{\min}(A^T A) > 0$ iff `A.toEuclideanLin` is
surjective. -/
theorem gramMinEig_pos_iff_surjective {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} :
    0 < gramMinEig A ↔ Function.Surjective A.toEuclideanLin :=
  gramMinEig_pos_iff_rank_eq.trans (surjective_toEuclideanLin_iff_rank_eq A).symm

/-! ### 2. Uniform Sphere Measure of Proper Subspaces -/

/-- Every proper linear subspace $W \subsetneq \mathbb{R}^n$ intersects the unit sphere in a set of
zero uniform sphere measure. -/
theorem uniformSphereMeasure_submodule_eq_zero {n : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (hW : W ≠ ⊤) :
    TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
      {u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
        (u : EuclideanSpace ℝ (Fin n)) ∈ W} = 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  let s : Set (sphere (0 : E) 1) := {u : sphere (0 : E) 1 | (u : E) ∈ W}
  have hs_closed : IsClosed s :=
    (Submodule.isClosed_of_finiteDimensional W).preimage continuous_subtype_val
  have hsub : Set.Ioo (0 : ℝ) 1 • (((↑) : sphere (0 : E) 1 → E) '' s) ⊆ (W : Set E) := by
    rintro _ ⟨r, -, _, ⟨u, hu, rfl⟩, rfl⟩; exact W.smul_mem r hu
  have hcone : (volume : Measure E)
      (Set.Ioo (0 : ℝ) 1 • (((↑) : sphere (0 : E) 1 → E) '' s)) = 0 :=
    measure_mono_null hsub (Measure.addHaar_submodule (volume : Measure E) W hW)
  have htoSphere : (volume : Measure E).toSphere s = 0 := by
    rw [(volume : Measure E).toSphere_apply' hs_closed.measurableSet, hcone, mul_zero]
  rw [TauCeti.Probability.uniformSphereMeasure_def, _root_.smul_apply, htoSphere, smul_zero]

/-- Any subspace $W \le \mathbb{R}^n$ with $\dim_{\mathbb{R}} W < n$ has zero uniform sphere
measure on the unit sphere. -/
theorem uniformSphereMeasure_submodule_eq_zero_of_finrank_lt {n : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (hfin : Module.finrank ℝ W < n) :
    TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
      {u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
        (u : EuclideanSpace ℝ (Fin n)) ∈ W} = 0 := by
  refine uniformSphereMeasure_submodule_eq_zero W fun htop ↦ ?_
  rw [htop, finrank_top, finrank_euclideanSpace_fin] at hfin; exact lt_irrefl n hfin

/-! ### 3. Row-Concatenation Construction and Almost-Sure Full-Rank Extension -/

/-- Concatenation of $k$ unit-sphere row vectors onto the bottom of $A \in \mathbb{R}^{m \times n}$.
-/
def extendMatrixRows {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin k → sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : Matrix (Fin (m + k)) (Fin n) ℝ :=
  Matrix.of fun (r : Fin (m + k)) (c : Fin n) ↦
    if h : (r : ℕ) < m then A ⟨r, h⟩ c
    else (v ⟨(r : ℕ) - m, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp h) r.2⟩ :
      EuclideanSpace ℝ (Fin n)).ofLp c

theorem extendMatrixRows_def {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin k → sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    extendMatrixRows A v = Matrix.of fun (r : Fin (m + k)) (c : Fin n) ↦
      if h : (r : ℕ) < m then A ⟨r, h⟩ c
      else (v ⟨(r : ℕ) - m, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp h) r.2⟩ :
        EuclideanSpace ℝ (Fin n)).ofLp c := by rfl

@[simp, grind =]
theorem extendMatrixRows_apply {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin k → sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (r : Fin (m + k)) (c : Fin n) :
    extendMatrixRows A v r c =
      if h : (r : ℕ) < m then A ⟨r, h⟩ c
      else (v ⟨(r : ℕ) - m, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp h) r.2⟩ :
        EuclideanSpace ℝ (Fin n)).ofLp c := by rfl

/-- The first $m$ rows of `extendMatrixRows A v` coincide with the rows of $A$. -/
theorem extendMatrixRows_castAdd {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin k → sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (i : Fin m) (c : Fin n) :
    extendMatrixRows A v (Fin.castAdd k i) c = A i c := by simp [i.2]

/-- The last $k$ rows of `extendMatrixRows A v` are the appended unit vectors $v_j$. -/
theorem extendMatrixRows_natAdd {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin k → sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (j : Fin k) (c : Fin n) :
    extendMatrixRows A v (Fin.natAdd m j) c = (v j : EuclideanSpace ℝ (Fin n)).ofLp c := by
  have hnotlt : ¬ (m + (j : ℕ) < m) := by omega
  simp [hnotlt]

/-- Square $n \times n$ extension of $A \in \mathbb{R}^{m \times n}$ ($m \le n$) obtained by
concatenating $n - m$ unit-sphere vectors as the last $n - m$ rows. -/
def extendMatrixSquare {m n : ℕ} (hmn : m ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin (n - m) → sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : Matrix (Fin n) (Fin n) ℝ :=
  (extendMatrixRows A v).submatrix (Fin.cast (Nat.add_sub_of_le hmn).symm) id

theorem extendMatrixSquare_def {m n : ℕ} (hmn : m ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin (n - m) → sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    extendMatrixSquare hmn A v =
      (extendMatrixRows A v).submatrix (Fin.cast (Nat.add_sub_of_le hmn).symm) id := by rfl

@[simp, grind =]
theorem extendMatrixSquare_apply {m n : ℕ} (hmn : m ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin (n - m) → sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (r c : Fin n) :
    extendMatrixSquare hmn A v r c =
      if h : (r : ℕ) < m then A ⟨r, h⟩ c
      else (v ⟨(r : ℕ) - m, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp h) (by omega)⟩ :
        EuclideanSpace ℝ (Fin n)).ofLp c := by simp [extendMatrixSquare_def]

/-- Action of `extendMatrixSquare hmn A v` agrees with $A x$ on the first $m$ coordinates. -/
theorem toEuclideanLin_extendMatrixSquare_ofLp_lt {m n : ℕ} (hmn : m ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin (n - m) → sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (x : EuclideanSpace ℝ (Fin n)) {i : ℕ} (hi : i < m) :
    ((extendMatrixSquare hmn A v).toEuclideanLin x).ofLp ⟨i, lt_of_lt_of_le hi hmn⟩ =
      (A.toEuclideanLin x).ofLp ⟨i, hi⟩ := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, hi]

/-- Entrywise integrability of `extendMatrixRows (M ω) v` on a probability space. -/
theorem integrable_extendMatrixRows_entry {Ω : Type*} [MeasurableSpace Ω] {m n k : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hM_int : ∀ r c, Integrable (fun ω ↦ M ω r c) μ)
    (v : Fin k → sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (r : Fin (m + k)) (c : Fin n) :
    Integrable (fun ω ↦ extendMatrixRows (M ω) v r c) μ := by
  by_cases hr : (r : ℕ) < m; · simpa [hr] using hM_int ⟨r, hr⟩ c
  · simp [hr]

/-- Expectation commutes with row concatenation of fixed vectors $v$. -/
theorem expectedMatrix_extendMatrixRows {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ} (k : ℕ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : Ω → Matrix (Fin m) (Fin n) ℝ)
    (v : Fin k → sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    expectedMatrix μ (fun ω ↦ extendMatrixRows (M ω) v) =
      extendMatrixRows (expectedMatrix μ M) v := by
  ext r c; by_cases hr : (r : ℕ) < m <;> simp [hr]

/-- Entrywise integrability of `extendMatrixSquare hmn (M ω) v` on a probability space. -/
theorem integrable_extendMatrixSquare_entry {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    (hmn : m ≤ n) {μ : Measure Ω} [IsProbabilityMeasure μ] {M : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hM_int : ∀ r c, Integrable (fun ω ↦ M ω r c) μ)
    (v : Fin (n - m) → sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (r c : Fin n) :
    Integrable (fun ω ↦ extendMatrixSquare hmn (M ω) v r c) μ := by
  by_cases hr : (r : ℕ) < m; · simpa [hr] using hM_int ⟨r, hr⟩ c
  · simp [hr]

/-- Expectation commutes with the square row extension. -/
theorem expectedMatrix_extendMatrixSquare {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ} (hmn : m ≤ n)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : Ω → Matrix (Fin m) (Fin n) ℝ)
    (v : Fin (n - m) → sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    expectedMatrix μ (fun ω ↦ extendMatrixSquare hmn (M ω) v) =
      extendMatrixSquare hmn (expectedMatrix μ M) v := by
  ext r c; by_cases hr : (r : ℕ) < m <;> simp [hr]

private abbrev Sph (n : ℕ) : Type := sphere (0 : EuclideanSpace ℝ (Fin n)) 1

private def rowSpanEucl {r n : ℕ} (B : Matrix (Fin r) (Fin n) ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℝ (Set.range fun i : Fin r ↦ WithLp.toLp 2 (B.row i))

private lemma rank_eq_finrank_rowSpanEucl {r n : ℕ} (B : Matrix (Fin r) (Fin n) ℝ) :
    B.rank = Module.finrank ℝ (rowSpanEucl B) := by
  rw [Matrix.rank_eq_finrank_span_row]
  let e : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] (Fin n → ℝ) := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
  have hmap : Submodule.map e.toLinearMap (rowSpanEucl B) = Submodule.span ℝ (Set.range B.row) := by
    rw [rowSpanEucl, LinearMap.map_span]; congr 1; ext x; simp [e]
  rw [← hmap]; exact e.finrank_map_eq (rowSpanEucl B)

private lemma rowSpanEucl_appendOne {r n : ℕ} (B : Matrix (Fin r) (Fin n) ℝ) (u : Sph n) :
    rowSpanEucl (extendMatrixRows B (fun _ : Fin 1 ↦ u)) =
      (ℝ ∙ (u : EuclideanSpace ℝ (Fin n))) ⊔ rowSpanEucl B := by
  rw [rowSpanEucl, rowSpanEucl, ← Submodule.span_insert]; congr 1; ext x; constructor
  · rintro ⟨k, rfl⟩; by_cases hk : (k : ℕ) < r
    · exact Or.inr ⟨⟨k, hk⟩, by ext c; simp [Matrix.row, hk]⟩
    · exact Or.inl (by ext c; simp [Matrix.row, hk])
  · rintro (rfl | ⟨i, rfl⟩)
    · exact ⟨Fin.natAdd r 0, by ext c; simp [Matrix.row]⟩
    · exact ⟨Fin.castAdd 1 i, by ext c; simp [Matrix.row, i.2]⟩

private lemma rank_appendOne_of_notMem {r n : ℕ} (B : Matrix (Fin r) (Fin n) ℝ) {u : Sph n}
    (hu : (u : EuclideanSpace ℝ (Fin n)) ∉ rowSpanEucl B) :
    (extendMatrixRows B (fun _ : Fin 1 ↦ u)).rank = B.rank + 1 := by
  rw [rank_eq_finrank_rowSpanEucl, rank_eq_finrank_rowSpanEucl, rowSpanEucl_appendOne]
  have hu0 : (u : EuclideanSpace ℝ (Fin n)) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_eq_of_mem_sphere u]; exact one_ne_zero)
  have hinf : (ℝ ∙ (u : EuclideanSpace ℝ (Fin n))) ⊓ rowSpanEucl B = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro y hy; rcases Submodule.mem_span_singleton.mp hy.1 with ⟨c, rfl⟩
    by_cases hc : c = 0; · simp [hc]
    · exact False.elim (hu (by simpa [hc] using (rowSpanEucl B).smul_mem c⁻¹ hy.2))
  have hsup :=
    Submodule.finrank_sup_add_finrank_inf_eq (ℝ ∙ (u : EuclideanSpace ℝ (Fin n))) (rowSpanEucl B)
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton hu0] at hsup; linarith

private lemma extendMatrixRows_snoc_rank {m n i : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (w : Fin i → Sph n) (u : Sph n) :
    (extendMatrixRows A (Fin.snoc (α := fun _ ↦ Sph n) w u)).rank =
      (extendMatrixRows (extendMatrixRows A w) (fun _ : Fin 1 ↦ u)).rank := by
  let e : Fin ((m + i) + 1) ≃ Fin (m + (i + 1)) :=
    (Fin.castOrderIso (Nat.add_assoc m i 1)).toEquiv
  have hsub : (extendMatrixRows A (Fin.snoc (α := fun _ ↦ Sph n) w u)).submatrix e (Equiv.refl _) =
      extendMatrixRows (extendMatrixRows A w) (fun _ : Fin 1 ↦ u) := by
    ext r c; have her : (e r : ℕ) = (r : ℕ) := rfl
    simp only [Matrix.submatrix_apply, Equiv.refl_apply, extendMatrixRows_apply]
    by_cases hri : (r : ℕ) < m + i
    · by_cases hrm : (r : ℕ) < m; · simp [hri, hrm, her]
      · have hlt_i : (r : ℕ) - m < i := by omega
        have hsnoc : Fin.snoc (α := fun _ ↦ Sph n) w u ⟨(r : ℕ) - m, by omega⟩ =
            w ⟨(r : ℕ) - m, hlt_i⟩ := by
          rw [show (⟨(r : ℕ) - m, by omega⟩ : Fin (i + 1)) =
            (⟨(r : ℕ) - m, hlt_i⟩ : Fin i).castSucc by ext; rfl, Fin.snoc_castSucc]
        simp [hri, hrm, her, hsnoc]
    · have hrm' : ¬ ((r : ℕ) < m) := by omega
      have hsnoc : Fin.snoc (α := fun _ ↦ Sph n) w u ⟨(r : ℕ) - m, by omega⟩ = u := by
        rw [show (⟨(r : ℕ) - m, by omega⟩ : Fin (i + 1)) = Fin.last i by
          ext; change (r : ℕ) - m = i; omega, Fin.snoc_last]
      simp [hri, hrm', her, hsnoc]
  rw [← hsub, Matrix.rank_submatrix]

private lemma rank_eq_rows_iff_det_mul_transpose_ne_zero {r n : ℕ} (B : Matrix (Fin r) (Fin n) ℝ) :
    B.rank = r ↔ (B * Bᵀ).det ≠ 0 := by
  have hrank : (B * Bᵀ).rank = B.rank := by
    calc (B * Bᵀ).rank = (Bᵀᵀ * Bᵀ).rank := by rw [Matrix.transpose_transpose]
      _ = Bᵀ.rank := Matrix.rank_transpose_mul_self Bᵀ
      _ = B.rank := Matrix.rank_transpose B
  rw [← hrank]; let C : Matrix (Fin r) (Fin r) ℝ := B * Bᵀ; change C.rank = r ↔ C.det ≠ 0
  constructor
  · intro hr hdet0; obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hinj := (injective_toEuclideanLin_iff_rank_eq C).mpr hr
    have hCv : C.toEuclideanLin (WithLp.toLp 2 v) = 0 := by
      ext k; simpa [Matrix.toLpLin_apply] using congrFun hv0 k
    exact hv_ne (congrArg WithLp.ofLp (hinj (by simpa using hCv)))
  · intro hdet
    refine (surjective_toEuclideanLin_iff_rank_eq C).mp fun y ↦ ⟨(C.toEuclideanCLE hdet).symm y, ?_⟩
    rw [← C.toEuclideanCLE_apply hdet, ContinuousLinearEquiv.apply_symm_apply]

private lemma continuous_extendMatrixRows {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Continuous (fun w : Fin k → Sph n ↦ extendMatrixRows A w) := by
  refine continuous_matrix fun r c ↦ ?_
  by_cases hr : (r : ℕ) < m; · simpa [hr] using continuous_const
  · simp only [extendMatrixRows_apply, hr, ↓reduceDIte]
    exact (continuous_apply c).comp
      ((PiLp.continuous_ofLp 2 _).comp (continuous_subtype_val.comp (continuous_apply _)))

private lemma measurableSet_extendMatrixRows_fullRank {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    MeasurableSet {w : Fin k → Sph n | (extendMatrixRows A w).rank = m + k} := by
  have heq : {w : Fin k → Sph n | (extendMatrixRows A w).rank = m + k} =
      {w | (extendMatrixRows A w * (extendMatrixRows A w)ᵀ).det ≠ 0} := by
    ext w; exact rank_eq_rows_iff_det_mul_transpose_ne_zero (extendMatrixRows A w)
  rw [heq]
  exact (isOpen_ne.preimage (((continuous_extendMatrixRows (k := k) A).matrix_mul
    (continuous_extendMatrixRows (k := k) A).matrix_transpose).matrix_det)).measurableSet

private lemma indepFun_prefix_next {Ωv α : Type*} [MeasurableSpace Ωv] [MeasurableSpace α]
    {d i : ℕ} (hi : i + 1 ≤ d) {ν : Measure Ωv} {v : Fin d → Ωv → α}
    (hindep : iIndepFun v ν) (hmeas : ∀ j : Fin d, AEMeasurable (v j) ν) :
    IndepFun (fun ωv (j : Fin i) ↦ v ⟨j.1, by omega⟩ ωv) (v ⟨i, by omega⟩) ν := by
  classical
  let idx : Fin i → Fin d := fun j ↦ ⟨j.1, by omega⟩
  let S : Finset (Fin d) := Finset.univ.image idx
  let idxLast : Fin d := ⟨i, by omega⟩
  have hdisj : Disjoint S {idxLast} := by
    rw [Finset.disjoint_singleton_right]; intro hmem
    rcases Finset.mem_image.mp hmem with ⟨j, -, hj⟩
    have hval : j.1 = i := congrArg Fin.val hj; omega
  let φ : (S → α) → (Fin i → α) := fun f j ↦
    f ⟨idx j, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩
  let ψ : (({idxLast} : Finset (Fin d)) → α) → α :=
    fun g ↦ g ⟨idxLast, Finset.mem_singleton_self idxLast⟩
  exact (hindep.indepFun_finset₀ S {idxLast} hdisj hmeas).comp
    (φ := φ) (ψ := ψ) (Measurable.of_eval fun _ ↦ measurable_pi_apply _) (measurable_pi_apply _)

private lemma extendMatrixRows_rank_ae_of_surjective {Ωv : Type*} [MeasurableSpace Ωv]
    {m n : ℕ} (hmn : m ≤ n) {A : Matrix (Fin m) (Fin n) ℝ}
    (hsurj : Function.Surjective A.toEuclideanLin) {ν : Measure Ωv} [IsProbabilityMeasure ν]
    {v : Fin (n - m) → Ωv → Sph n} (hindep : iIndepFun v ν)
    (hlaw : ∀ j, HasLaw (v j)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) ν) :
    ∀ i : ℕ, ∀ hi : i ≤ n - m, ∀ᵐ ωv ∂ν,
      (extendMatrixRows A (fun j : Fin i ↦ v ⟨j.1, lt_of_lt_of_le j.2 hi⟩ ωv)).rank = m + i := by
  intro i; induction i with
  | zero =>
    intro _; refine Filter.Eventually.of_forall fun ωv ↦ ?_
    let e : Fin m ≃ Fin (m + 0) := (Fin.castOrderIso (Nat.add_zero m)).toEquiv
    have hsub : (extendMatrixRows A (fun j : Fin 0 ↦ v ⟨j.1, by omega⟩ ωv)).submatrix
        e (Equiv.refl _) = A := by ext r c; simp [e, r.2]
    rw [← Matrix.rank_submatrix _ e (Equiv.refl _), hsub,
      (surjective_toEuclideanLin_iff_rank_eq A).mp hsurj, Nat.add_zero]
  | succ i ih =>
    intro hi
    let σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
    let Vprev : Ωv → (Fin i → Sph n) := fun ωv j ↦ v ⟨j.1, by omega⟩ ωv
    let Vlast : Ωv → Sph n := v ⟨i, by omega⟩
    have hVprev_meas : AEMeasurable Vprev ν :=
      AEMeasurable.of_eval fun j ↦ (hlaw ⟨j.1, by omega⟩).aemeasurable
    have hVlast_meas : AEMeasurable Vlast ν := (hlaw ⟨i, by omega⟩).aemeasurable
    have hprod_map : ν.map (fun ωv ↦ (Vprev ωv, Vlast ωv)) = (ν.map Vprev).prod σ := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map hVprev_meas hVlast_meas).mp
        (indepFun_prefix_next hi hindep fun j ↦ (hlaw j).aemeasurable), (hlaw ⟨i, by omega⟩).map_eq]
    have hprev_map : ∀ᵐ w ∂(ν.map Vprev), (extendMatrixRows A w).rank = m + i :=
      (ae_map_iff hVprev_meas (measurableSet_extendMatrixRows_fullRank A)).mpr
        (ih (Nat.le_of_succ_le hi))
    let G : Set ((Fin i → Sph n) × Sph n) :=
      {p | (extendMatrixRows A (Fin.snoc (α := fun _ ↦ Sph n) p.1 p.2)).rank = m + (i + 1)}
    have hcont_snoc : Continuous (fun p : (Fin i → Sph n) × Sph n ↦
        Fin.snoc (α := fun _ ↦ Sph n) p.1 p.2) := by
      refine continuous_pi fun j ↦ Fin.lastCases ?_ ?_ j
      · simp only [Fin.snoc_last]; exact continuous_snd
      · intro k; simp only [Fin.snoc_castSucc]; exact (continuous_apply k).comp continuous_fst
    have hmeas_G : MeasurableSet G :=
      (measurableSet_extendMatrixRows_fullRank A).preimage hcont_snoc.measurable
    have hslice : ∀ᵐ w ∂(ν.map Vprev), ∀ᵐ u ∂σ, (w, u) ∈ G := by
      filter_upwards [hprev_map] with w hw
      have hfin_lt : Module.finrank ℝ (rowSpanEucl (extendMatrixRows A w)) < n := by
        rw [← rank_eq_finrank_rowSpanEucl, hw]; omega
      filter_upwards [compl_mem_ae_iff.mpr
        (uniformSphereMeasure_submodule_eq_zero_of_finrank_lt _ hfin_lt)] with u hu
      change (extendMatrixRows A (Fin.snoc (α := fun _ ↦ Sph n) w u)).rank = m + (i + 1)
      rw [extendMatrixRows_snoc_rank, rank_appendOne_of_notMem _ hu, hw]; omega
    have hprod_ae : ∀ᵐ p ∂((ν.map Vprev).prod σ), p ∈ G :=
      (Measure.ae_prod_iff_ae_ae hmeas_G).mpr hslice
    rw [← hprod_map] at hprod_ae
    filter_upwards [(ae_map_iff (hVprev_meas.prodMk hVlast_meas) hmeas_G).mp hprod_ae] with ωv hω
    have hsnoc_eq : Fin.snoc (α := fun _ ↦ Sph n) (Vprev ωv) (Vlast ωv) =
        fun j : Fin (i + 1) ↦ v ⟨j.1, lt_of_lt_of_le j.2 hi⟩ ωv := by
      ext j; exact Fin.lastCases (by simp [Vlast]) (fun k ↦ by simp [Vprev]) j
    simpa [G, hsnoc_eq] using hω

/-- Inductive row-rank theorem: when $\mathbb{E}[M]$ is surjective and $v_1, \dots, v_{n-m}$ are
i.i.d. uniform on $S^{n-1}$, for every $i \le n - m$ the expected $i$-row extension almost surely
has row rank $m + i$. -/
theorem expectedMatrix_extendMatrixRows_rank_ae {Ω Ωv : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ωv] {m n : ℕ} (hmn : m ≤ n)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hsurj : Function.Surjective (expectedMatrix μ M).toEuclideanLin)
    {ν : Measure Ωv} [IsProbabilityMeasure ν]
    {v : Fin (n - m) → Ωv → sphere (0 : EuclideanSpace ℝ (Fin n)) 1} (hindep : iIndepFun v ν)
    (hlaw : ∀ j, HasLaw (v j)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) ν)
    (i : ℕ) (hi : i ≤ n - m) :
    ∀ᵐ ωv ∂ν,
      (expectedMatrix μ (fun ω ↦ extendMatrixRows (M ω)
        (fun j : Fin i ↦ v ⟨j.1, lt_of_lt_of_le j.2 hi⟩ ωv))).rank = m + i ∧
      (extendMatrixRows (expectedMatrix μ M)
        (fun j : Fin i ↦ v ⟨j.1, lt_of_lt_of_le j.2 hi⟩ ωv)).rank = m + i := by
  filter_upwards [extendMatrixRows_rank_ae_of_surjective hmn hsurj hindep hlaw i hi] with ωv hω
  rw [expectedMatrix_extendMatrixRows]; exact ⟨hω, hω⟩

/-- Almost-sure full rank of the square extended random linear operator: $M'$ is entrywise
integrable and $\mathbb{E}[M']$ almost surely has rank $n$, bijective action on $\mathbb{R}^n$, and
$\lambda_{\min}(\mathbb{E}[M']^T \mathbb{E}[M']) > 0$. -/
theorem expectedMatrix_extendMatrixSquare_fullRank_ae {Ω Ωv : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ωv] {m n : ℕ} [NeZero n] (hmn : m ≤ n)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hM_int : ∀ r c, Integrable (fun ω ↦ M ω r c) μ)
    (hsurj : Function.Surjective (expectedMatrix μ M).toEuclideanLin)
    {ν : Measure Ωv} [IsProbabilityMeasure ν]
    {v : Fin (n - m) → Ωv → sphere (0 : EuclideanSpace ℝ (Fin n)) 1} (hindep : iIndepFun v ν)
    (hlaw : ∀ j, HasLaw (v j)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) ν) :
    (∀ ωv r c, Integrable (fun ω ↦ extendMatrixSquare hmn (M ω) (fun j ↦ v j ωv) r c) μ) ∧
    ∀ᵐ ωv ∂ν,
      (expectedMatrix μ (fun ω ↦ extendMatrixSquare hmn (M ω) (fun j ↦ v j ωv))).rank = n ∧
      Function.Bijective
        (expectedMatrix μ (fun ω ↦ extendMatrixSquare hmn (M ω) (fun j ↦ v j ωv))).toEuclideanLin ∧
      0 < gramMinEig
        (expectedMatrix μ (fun ω ↦ extendMatrixSquare hmn (M ω) (fun j ↦ v j ωv))) := by
  refine ⟨fun ωv r c ↦ integrable_extendMatrixSquare_entry hmn hM_int (fun j ↦ v j ωv) r c, ?_⟩
  filter_upwards [extendMatrixRows_rank_ae_of_surjective hmn hsurj hindep hlaw (n - m) le_rfl]
    with ωv hω
  let A' := expectedMatrix μ (fun ω ↦ extendMatrixSquare hmn (M ω) (fun j ↦ v j ωv))
  have hrank : A'.rank = n := by
    rw [show A' = extendMatrixSquare hmn (expectedMatrix μ M) (fun j ↦ v j ωv) from
      expectedMatrix_extendMatrixSquare hmn μ M _, extendMatrixSquare_def]
    let e : Fin n ≃ Fin (m + (n - m)) := (Fin.castOrderIso (Nat.add_sub_of_le hmn).symm).toEquiv
    change ((extendMatrixRows (expectedMatrix μ M) (fun j ↦ v j ωv)).submatrix e
      (Equiv.refl (Fin n))).rank = n
    rw [Matrix.rank_submatrix]
    have hω' : (extendMatrixRows (expectedMatrix μ M) (fun j ↦ v j ωv)).rank = m + (n - m) := by
      simpa using hω
    rw [hω', Nat.add_sub_of_le hmn]
  exact ⟨hrank, (bijective_toEuclideanLin_iff_rank_eq A').mpr hrank,
    gramMinEig_pos_iff_rank_eq.mpr hrank⟩

private lemma nontrivial_euclideanSpace_of_neZero (n : ℕ) [NeZero n] :
    Nontrivial (EuclideanSpace ℝ (Fin n)) := by
  let i0 : Fin n := ⟨0, NeZero.pos n⟩
  refine ⟨0, EuclideanSpace.single i0 (1 : ℝ), fun h ↦ ?_⟩
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp i0) h; simp [i0] at h0

/-- Canonical product-measure instantiation of the almost-sure full-rank square extension on
$\bigotimes_{j=1}^{n-m} \mathrm{Unif}(S^{n-1})$. -/
theorem expectedMatrix_extendMatrixSquare_fullRank_ae_pi {Ω : Type*} [MeasurableSpace Ω]
    {m n : ℕ} [NeZero n] (hmn : m ≤ n) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : Ω → Matrix (Fin m) (Fin n) ℝ} (hM_int : ∀ r c, Integrable (fun ω ↦ M ω r c) μ)
    (hsurj : Function.Surjective (expectedMatrix μ M).toEuclideanLin) :
    ∀ᵐ v ∂Measure.pi (fun _ : Fin (n - m) ↦
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))),
      (expectedMatrix μ (fun ω ↦ extendMatrixSquare hmn (M ω) v)).rank = n ∧
      Function.Bijective
        (expectedMatrix μ (fun ω ↦ extendMatrixSquare hmn (M ω) v)).toEuclideanLin ∧
      0 < gramMinEig (expectedMatrix μ (fun ω ↦ extendMatrixSquare hmn (M ω) v)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_neZero n
  let σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  let P := Measure.pi (fun _ : Fin (n - m) ↦ σ)
  let vCoord : Fin (n - m) → (Fin (n - m) → Sph n) → Sph n := fun j w ↦ w j
  have hindep : iIndepFun vCoord P := iIndepFun_pi (X := fun _ u ↦ u) (fun _ ↦ aemeasurable_id)
  have hlaw : ∀ j : Fin (n - m), HasLaw (vCoord j) σ P :=
    fun j ↦ (measurePreserving_eval (fun _ : Fin (n - m) ↦ σ) j).hasLaw
  exact (expectedMatrix_extendMatrixSquare_fullRank_ae hmn hM_int hsurj hindep hlaw).2

/-- Deterministic existence of unit-sphere rows extending a `HasSurjectiveBoundedVar` random matrix
to a square random matrix satisfying both `HasFullRankExpectation` and `HasSurjectiveBoundedVar`. -/
theorem exists_extendMatrixSquare_hasFullRankExpectation {Ω : Type*} [MeasurableSpace Ω]
    {m n : ℕ} [NeZero n] (hmn : m ≤ n) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : Ω → Matrix (Fin m) (Fin n) ℝ} (hM : HasSurjectiveBoundedVar μ M) :
    ∃ v : Fin (n - m) → sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      HasFullRankExpectation μ (fun ω ↦ extendMatrixSquare hmn (M ω) v) ∧
      HasSurjectiveBoundedVar μ (fun ω ↦ extendMatrixSquare hmn (M ω) v) := by
  rw [hasSurjectiveBoundedVar_iff] at hM
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_neZero n
  have hM_int : ∀ r c, Integrable (fun ω ↦ M ω r c) μ := fun r c ↦ (hM.2 r c).integrable one_le_two
  obtain ⟨v, -, hv_bij, hv_eig⟩ :=
    (expectedMatrix_extendMatrixSquare_fullRank_ae_pi hmn hM_int hM.1).exists
  refine ⟨v, hasFullRankExpectation_iff.mpr hv_eig, hasSurjectiveBoundedVar_iff.mpr ⟨hv_bij.2, ?_⟩⟩
  intro r c; by_cases hr : (r : ℕ) < m; · simpa [hr] using hM.2 ⟨r, hr⟩ c
  · simpa [hr] using memLp_const _

/-! ### 4. Extended Nonsmooth Objective Equivalence and Full-Rank Assumption -/

/-- Continuous linear projection $\mathbb{R}^n \to \mathbb{R}^m$ onto the first $m$ coordinates. -/
def firstCoordsProj {m n : ℕ} (hmn : m ≤ n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin m ↦ (ContinuousLinearMap.proj (Fin.castLE hmn i)).comp
      (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap)

theorem firstCoordsProj_def {m n : ℕ} (hmn : m ≤ n) :
    firstCoordsProj hmn = (EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin m ↦ (ContinuousLinearMap.proj (Fin.castLE hmn i)).comp
        (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap) := by rfl

@[simp, grind =]
theorem firstCoordsProj_ofLp_apply {m n : ℕ} (hmn : m ≤ n)
    (u : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    (firstCoordsProj hmn u).ofLp i = u.ofLp (Fin.castLE hmn i) := by rfl

/-- Projecting `(extendMatrixSquare hmn A v) x` onto its first $m$ coordinates recovers $A x$. -/
@[simp]
theorem firstCoordsProj_toEuclideanLin_extendMatrixSquare {m n : ℕ} (hmn : m ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin (n - m) → sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    firstCoordsProj hmn ((extendMatrixSquare hmn A v).toEuclideanLin x) = A.toEuclideanLin x := by
  ext i; exact toEuclideanLin_extendMatrixSquare_ofLp_lt hmn A v x i.2

/-- Extension $P' : \mathbb{R}^n \to \overline{\mathbb{R}}$ of $P : \mathbb{R}^m \to
\overline{\mathbb{R}}$ ($m \le n$) ignoring the last $n - m$ coordinates. -/
def extendNonsmoothObj {m n : ℕ} (hmn : m ≤ n)
    (P : EuclideanSpace ℝ (Fin m) → EReal) (u : EuclideanSpace ℝ (Fin n)) : EReal :=
  P (firstCoordsProj hmn u)

theorem extendNonsmoothObj_def {m n : ℕ} (hmn : m ≤ n) (P : EuclideanSpace ℝ (Fin m) → EReal) :
    extendNonsmoothObj hmn P = fun u ↦ P (firstCoordsProj hmn u) := by rfl

@[simp, grind =]
theorem extendNonsmoothObj_apply {m n : ℕ} (hmn : m ≤ n)
    (P : EuclideanSpace ℝ (Fin m) → EReal) (u : EuclideanSpace ℝ (Fin n)) :
    extendNonsmoothObj hmn P u = P (firstCoordsProj hmn u) := by rfl

private def padZerosEucl {m n : ℕ} (y : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun r : Fin n ↦ if hr : (r : ℕ) < m then y.ofLp ⟨r, hr⟩ else 0

private lemma firstCoordsProj_padZerosEucl {m n : ℕ} (hmn : m ≤ n) (y : EuclideanSpace ℝ (Fin m)) :
    firstCoordsProj hmn (padZerosEucl y) = y := by ext i; simp [padZerosEucl, i.2]

/-- `extendNonsmoothObj hmn P` is proper if and only if $P$ is proper. -/
theorem isProperEReal_extendNonsmoothObj_iff {m n : ℕ} (hmn : m ≤ n)
    {P : EuclideanSpace ℝ (Fin m) → EReal} :
    IsProperEReal (extendNonsmoothObj hmn P) ↔ IsProperEReal P := by
  simp only [isProperEReal_iff, extendNonsmoothObj_apply]; constructor
  · rintro ⟨hbot, u, htop⟩; refine ⟨fun y ↦ ?_, firstCoordsProj hmn u, htop⟩
    simpa [firstCoordsProj_padZerosEucl hmn y] using hbot (padZerosEucl y)
  · rintro ⟨hbot, y, htop⟩; refine ⟨fun u ↦ hbot (firstCoordsProj hmn u), padZerosEucl y, ?_⟩
    simpa [firstCoordsProj_padZerosEucl hmn y] using htop

/-- Lower semicontinuity is preserved under `extendNonsmoothObj`. -/
theorem lowerSemicontinuous_extendNonsmoothObj {m n : ℕ} (hmn : m ≤ n)
    {P : EuclideanSpace ℝ (Fin m) → EReal} (hP : LowerSemicontinuous P) :
    LowerSemicontinuous (extendNonsmoothObj hmn P) := by
  rw [extendNonsmoothObj_def]; exact hP.comp (firstCoordsProj hmn).continuous

/-- Pointwise equivalence $h(x) + P(A x) = h(x) + P'(A' x)$ for every choice of $v$ and $x$. -/
theorem compositeObj_extendMatrixSquare_eq {m n : ℕ} (hmn : m ≤ n)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (P : EuclideanSpace ℝ (Fin m) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin (n - m) → sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    compositeObj h P A x =
      compositeObj h (extendNonsmoothObj hmn P) (extendMatrixSquare hmn A v) x := by simp

/-- Pointwise equivalence $h(x) + P(\mathbb{E}[M] x) = h(x) + P'(\mathbb{E}[M'] x)$. -/
theorem compositeObj_expectedMatrix_extendMatrixSquare_eq {Ω : Type*} [MeasurableSpace Ω]
    {m n : ℕ} (hmn : m ≤ n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (P : EuclideanSpace ℝ (Fin m) → EReal)
    (M : Ω → Matrix (Fin m) (Fin n) ℝ) (v : Fin (n - m) → sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    compositeObj h P (expectedMatrix μ M) x =
      compositeObj h (extendNonsmoothObj hmn P)
        (expectedMatrix μ (fun ω ↦ extendMatrixSquare hmn (M ω) v)) x := by
  rw [expectedMatrix_extendMatrixSquare, compositeObj_extendMatrixSquare_eq]

/-- Equality of limiting critical sets between the original and square-extended composite problems.
-/
theorem criticalSet_compositeObj_extendMatrixSquare_eq {m n : ℕ} (hmn : m ≤ n)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (P : EuclideanSpace ℝ (Fin m) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin (n - m) → sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    criticalSet (compositeObj h P A) =
      criticalSet (compositeObj h (extendNonsmoothObj hmn P) (extendMatrixSquare hmn A v)) := by
  congr 1; ext x; exact compositeObj_extendMatrixSquare_eq hmn h P A v x

/-- `HasFullRankExpectation μ M` holds iff $\mathbb{E}[M]$ is bijective on $\mathbb{R}^n$. -/
theorem hasFullRankExpectation_iff_bijective {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} [NeZero n]
    {μ : Measure Ω} {M : Ω → Matrix (Fin n) (Fin n) ℝ} :
    HasFullRankExpectation μ M ↔ Function.Bijective (expectedMatrix μ M).toEuclideanLin :=
  hasFullRankExpectation_iff.trans gramMinEig_pos_iff_bijective

/-- `HasFullRankExpectation μ M` holds iff $\mathbb{E}[M]$ is surjective on $\mathbb{R}^n$. -/
theorem hasFullRankExpectation_iff_surjective {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} [NeZero n]
    {μ : Measure Ω} {M : Ω → Matrix (Fin n) (Fin n) ℝ} :
    HasFullRankExpectation μ M ↔ Function.Surjective (expectedMatrix μ M).toEuclideanLin :=
  hasFullRankExpectation_iff.trans gramMinEig_pos_iff_surjective

/-- `HasFullRankExpectation μ M` holds iff $\mathrm{rank}(\mathbb{E}[M]) = n$. -/
theorem hasFullRankExpectation_iff_rank_eq {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} [NeZero n]
    {μ : Measure Ω} {M : Ω → Matrix (Fin n) (Fin n) ℝ} :
    HasFullRankExpectation μ M ↔ (expectedMatrix μ M).rank = n :=
  hasFullRankExpectation_iff.trans gramMinEig_pos_iff_rank_eq

/-! ### 5. Empirical Lipschitz Constant Bounded by Global Lipschitz Constant -/

/-- For every map $F : E \to G$ and sequence $\{x_t\}_{t \ge 0}$, $L^e_F(\{x_t\}_{t \ge 0}) \le L_F$
in $\mathbb{R}_{\ge 0}^\infty$. -/
theorem eEmpiricalLipschitz_le_eGlobalLipschitz {E G : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup G] (F : E → G) (x : ℕ → E) :
    eEmpiricalLipschitz F x ≤ eGlobalLipschitz F := by
  rw [eEmpiricalLipschitz_def, eGlobalLipschitz_def]
  exact iSup₂_le fun t hne ↦ le_iSup₂_of_le (x (t + 1)) (x t)
    (le_iSup (fun _ : x (t + 1) ≠ x t ↦
      ENNReal.ofReal (‖F (x (t + 1)) - F (x t)‖ / ‖x (t + 1) - x t‖)) hne)

/-- When `eGlobalLipschitz F ≠ ⊤`, the real empirical Lipschitz constant satisfies
$L^e_F(\{x_t\}_{t \ge 0}) \le L_F$. -/
theorem empiricalLipschitz_le_globalLipschitz {E G : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup G] {F : E → G} (x : ℕ → E)
    (hfin : eGlobalLipschitz F ≠ ⊤) :
    empiricalLipschitz F x ≤ (eGlobalLipschitz F).toReal := by
  rw [empiricalLipschitz_def]
  exact ENNReal.toReal_mono hfin (eEmpiricalLipschitz_le_eGlobalLipschitz F x)

/-- If $F$ is $K$-Lipschitz, then `eGlobalLipschitz F ≤ K`. -/
theorem eGlobalLipschitz_le_of_lipschitzWith {E G : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup G] {F : E → G} {K : ℝ≥0}
    (hF : LipschitzWith K F) : eGlobalLipschitz F ≤ (K : ℝ≥0∞) := by
  rw [eGlobalLipschitz_def, ← ENNReal.ofReal_coe_nnreal]
  refine iSup₂_le fun u v ↦ iSup_le fun _ ↦ ENNReal.ofReal_le_ofReal ?_
  rcases eq_or_lt_of_le (norm_nonneg (u - v)) with h0 | hpos
  · rw [← h0, div_zero]; exact NNReal.coe_nonneg K
  · rw [div_le_iff₀ hpos]; have hd := hF.dist_le_mul u v; rwa [dist_eq_norm, dist_eq_norm] at hd

/-- If $F$ is $K$-Lipschitz, then the real empirical Lipschitz constant along any sequence is at
most $K$. -/
theorem empiricalLipschitz_le_of_lipschitzWith {E G : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup G] {F : E → G} {K : ℝ≥0}
    (hF : LipschitzWith K F) (x : ℕ → E) : empiricalLipschitz F x ≤ (K : ℝ) := by
  have hglob := eGlobalLipschitz_le_of_lipschitzWith hF
  have hfin : eGlobalLipschitz F ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hglob
  calc empiricalLipschitz F x ≤ (eGlobalLipschitz F).toReal :=
        empiricalLipschitz_le_globalLipschitz x hfin
    _ ≤ ((K : ℝ≥0∞)).toReal := ENNReal.toReal_mono ENNReal.coe_ne_top hglob
    _ = (K : ℝ) := ENNReal.coe_toReal K

end Papers.arxiv_2305_01055
