module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong-Min Shin, Won-Yong Shin, "Propagate &
   Distill: Towards Effective Graph Learners Using Propagation-Embracing MLPs", arXiv:2311.17781
   (v1), https://arxiv.org/abs/2311.17781v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_17781.Propagation

/-!
# Graph Signal Denoising of Personalized PageRank (`arXiv:2311.17781v1`)

This module formalizes the connection between Personalized PageRank propagation (`PPNP`) and Graph
Signal Denoising (`GSD`) from Appendix D of Yong-Min Shin and Won-Yong Shin, *Propagate & Distill:
Towards Effective Graph Learners Using Propagation-Embracing MLPs* (`arXiv:2311.17781v1`), proved
under standard Lean axioms:

1. **Frobenius norm & trace identities**: trace identity `F.frobNorm ^ 2 = Matrix.trace (Fᵀ * F)`
   and squared-norm expansion around a reference matrix `FStar`.
2. **Positive semidefiniteness of propagation Laplacians & regularizer nonnegativity**:
   `Matrix.PosSemidef` of `propLapMatrix` and unconditional nonnegativity of `gsdRegularizer` for
   `G.symNormAdjMatrix`, `symmNormAdjSelfLoopMatrix G`, and `G.normSymmAdjMatrix` on arbitrary
   finite simple graphs (including graphs with isolated vertices).
3. **Unconditional invertibility of `pprKernel`**: whenever `(propLapMatrix A_tilde).PosSemidef` and
   `γ ∈ [0, 1)`, the kernel `pprKernel γ A_tilde` is invertible without extra nonsingularity
   hypotheses.
4. **Global optimality, uniqueness, and non-vacuity**: first-order stationarity, exact quadratic
   completion of `gsdObjective`, unique global minimization by `pprMatrix γ A_tilde * S` (including
   set-valued `IsMinOn` `argmin` characterization), specializations to canonical graph normalized
   adjacencies, and a concrete strict denoising witness on `⊤ : SimpleGraph (Fin 3)`.

## Main declarations

* `Papers.arxiv_2311_17781.frobNorm_sq_eq_trace`:
  trace representation `F.frobNorm ^ 2 = Matrix.trace (Fᵀ * F)`.
* `Papers.arxiv_2311_17781.posSemidef_propLapMatrix_symNormAdjMatrix`,
  `Papers.arxiv_2311_17781.posSemidef_propLapMatrix_symmNormAdjSelfLoopMatrix`,
  `Papers.arxiv_2311_17781.posSemidef_propLapMatrix_normSymmAdjMatrix`,
  `Papers.arxiv_2311_17781.gsdRegularizer_symNormAdjMatrix_nonneg`,
  `Papers.arxiv_2311_17781.gsdRegularizer_symmNormAdjSelfLoopMatrix_nonneg`,
  `Papers.arxiv_2311_17781.gsdRegularizer_normSymmAdjMatrix_nonneg`:
  positive semidefiniteness of propagation Laplacians and nonnegativity of `gsdRegularizer`.
* `Papers.arxiv_2311_17781.isUnit_pprKernel_of_posSemidef`,
  `Papers.arxiv_2311_17781.isUnit_pprKernel_symNormAdjMatrix`,
  `Papers.arxiv_2311_17781.isUnit_pprKernel_symmNormAdjSelfLoopMatrix`,
  `Papers.arxiv_2311_17781.isUnit_pprKernel_normSymmAdjMatrix`:
  unconditional invertibility of $I - \gamma \tilde{A}$ for $\gamma \in [0, 1)$.
* `Papers.arxiv_2311_17781.gsdObjective_sub_eq`,
  `Papers.arxiv_2311_17781.theorem_original_graph_signal_denoising`,
  `Papers.arxiv_2311_17781.theorem_original_graph_signal_denoising_pprMatrix`,
  `Papers.arxiv_2311_17781.argmin_gsdObjective_eq_singleton`,
  `Papers.arxiv_2311_17781.theorem_original_graph_signal_denoising_symNormAdjMatrix`,
  `Papers.arxiv_2311_17781.theorem_original_graph_signal_denoising_symmNormAdjSelfLoopMatrix`,
  `Papers.arxiv_2311_17781.theorem_original_graph_signal_denoising_normSymmAdjMatrix`,
  `Papers.arxiv_2311_17781.argmin_gsdObjective_symNormAdjMatrix`,
  `Papers.arxiv_2311_17781.argmin_gsdObjective_symmNormAdjSelfLoopMatrix`,
  `Papers.arxiv_2311_17781.gsdObjective_pprMatrix_lt_self_top_fin_three`:
  Graph Signal Denoising optimality, uniqueness, `argmin` characterizations, and strict denoising
  witness.

## Source correspondence

* Appendix D, Theorem D.1 and Equation (6).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_17781

open Finset Matrix SimpleGraph

noncomputable section

variable {V Y : Type*}

/-! ### 1. Frobenius Norm and Trace Identities -/

/-- The squared Frobenius norm `F.frobNorm ^ 2` equals `Matrix.trace (Fᵀ * F)`. -/
theorem frobNorm_sq_eq_trace [Fintype V] [Fintype Y] (F : Matrix V Y ℝ) :
    PaperLib.Matrix.frobNorm F ^ 2 = Matrix.trace (Fᵀ * F) := by
  rw [PaperLib.Matrix.frobNorm_sq_eq_sum_sq, Matrix.trace, sum_comm]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun c _ ↦ ?_
  simp [sq]

attribute [local instance] Matrix.frobeniusNormedAddCommGroup in
/-- The squared Frobenius norm `F.frobNorm ^ 2` coincides with the square of Mathlib's scoped
Frobenius matrix norm `‖F‖ ^ 2`. -/
theorem frobNorm_sq_eq_frobenius_norm_sq [Fintype V] [Fintype Y] (F : Matrix V Y ℝ) :
    PaperLib.Matrix.frobNorm F ^ 2 = ‖F‖ ^ 2 := by
  rw [PaperLib.Matrix.frobNorm_eq_frobenius_norm]

private theorem frobNorm_sq_eq_zero_iff [Fintype V] [Fintype Y] (F : Matrix V Y ℝ) :
    PaperLib.Matrix.frobNorm F ^ 2 = 0 ↔ F = 0 := by
  rw [sq_eq_zero_iff]
  constructor
  · intro h
    by_contra hne
    have hpos := (PaperLib.Matrix.frobNorm_pos_iff F).mpr hne
    linarith
  · rintro rfl
    simp [PaperLib.Matrix.frobNorm_def]

/-! ### 2. Positive Semidefiniteness of Propagation Laplacians and Regularizer Nonnegativity -/

/-- The Laplacian smoothing regularizer vanishes at the zero matrix. -/
@[simp]
theorem gsdRegularizer_zero [Fintype V] [DecidableEq V] [Fintype Y] (A_tilde : Matrix V V ℝ) :
    gsdRegularizer A_tilde (0 : Matrix V Y ℝ) = 0 := by
  simp [gsdRegularizer_def]

/-- Column-wise quadratic-form decomposition of `gsdRegularizer`:
$\mathrm{tr}(F^\top L F) = \sum_{c \in Y} F_{:, c}^\top L F_{:, c}$. -/
theorem gsdRegularizer_eq_sum_dotProduct [Fintype V] [DecidableEq V] [Fintype Y]
    (A_tilde : Matrix V V ℝ) (F : Matrix V Y ℝ) :
    gsdRegularizer A_tilde F =
      ∑ c : Y, (fun i ↦ F i c) ⬝ᵥ (propLapMatrix A_tilde *ᵥ fun j ↦ F j c) := by
  rw [gsdRegularizer_def, Matrix.trace]
  refine sum_congr rfl fun c _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_assoc, Matrix.mul_apply, Matrix.transpose_apply,
    dotProduct, Matrix.mulVec]

private theorem dotProduct_lapMatrix_mulVec_nonneg (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] [DecidableEq V] (x : V → ℝ) :
    0 ≤ x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) := by
  rw [G.dotProduct_lapMatrix_mulVec_eq_half_sum]
  refine mul_nonneg (by norm_num) (sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ ?_)
  split_ifs <;> positivity

/-- For any finite simple graph `G` (including graphs with isolated vertices), the propagation
Laplacian `propLapMatrix G.symNormAdjMatrix` is positive semidefinite. -/
theorem posSemidef_propLapMatrix_symNormAdjMatrix (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] :
    (propLapMatrix G.symNormAdjMatrix).PosSemidef := by
  rw [propLapMatrix_def]
  exact G.posSemidef_one_sub_symNormAdjMatrix

/-- For any finite simple graph `G` and vector `x : V → ℝ`, the quadratic form of the self-loop
propagation Laplacian `propLapMatrix (symmNormAdjSelfLoopMatrix G)` is nonnegative. -/
theorem dotProduct_propLapMatrix_symmNormAdjSelfLoopMatrix_nonneg (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] [DecidableEq V] (x : V → ℝ) :
    0 ≤ x ⬝ᵥ (propLapMatrix (symmNormAdjSelfLoopMatrix G) *ᵥ x) := by
  let w : V → ℝ := fun i ↦ (Real.sqrt ((G.degree i : ℝ) + 1))⁻¹ * x i
  have hlap : 0 ≤ w ⬝ᵥ (G.lapMatrix ℝ *ᵥ w) := dotProduct_lapMatrix_mulVec_nonneg G w
  have hlap_eq :
      w ⬝ᵥ (G.lapMatrix ℝ *ᵥ w) =
        w ⬝ᵥ (G.degMatrix ℝ *ᵥ w) - w ⬝ᵥ (G.adjMatrix ℝ *ᵥ w) := by
    rw [SimpleGraph.lapMatrix, Matrix.sub_mulVec, dotProduct_sub]
  have hadj_eq :
      x ⬝ᵥ (symmNormAdjSelfLoopMatrix G *ᵥ x) =
        w ⬝ᵥ (G.adjMatrix ℝ *ᵥ w) + w ⬝ᵥ w := by
    have h1 :
        x ⬝ᵥ (symmNormAdjSelfLoopMatrix G *ᵥ x) =
          w ⬝ᵥ ((G.adjMatrix ℝ + 1) *ᵥ w) := by
      simp only [dotProduct, Matrix.mulVec, symmNormAdjSelfLoopMatrix_apply, Matrix.add_apply,
        mul_sum, w]
      refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
      ring
    rw [h1, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]
  have hdeg_eq : x ⬝ᵥ x = w ⬝ᵥ (G.degMatrix ℝ *ᵥ w) + w ⬝ᵥ w := by
    rw [G.dotProduct_mulVec_degMatrix w]
    simp only [dotProduct, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    dsimp [w]
    have hpos : 0 < (G.degree i : ℝ) + 1 := by positivity
    have hsqrt :
        (Real.sqrt ((G.degree i : ℝ) + 1))⁻¹ * (Real.sqrt ((G.degree i : ℝ) + 1))⁻¹ =
          ((G.degree i : ℝ) + 1)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hpos.le]
    calc
      x i * x i
        = (((G.degree i : ℝ) + 1) * ((G.degree i : ℝ) + 1)⁻¹) * (x i * x i) := by
            rw [mul_inv_cancel₀ hpos.ne', one_mul]
      _ = (((G.degree i : ℝ) + 1) *
            ((Real.sqrt ((G.degree i : ℝ) + 1))⁻¹ * (Real.sqrt ((G.degree i : ℝ) + 1))⁻¹)) *
            (x i * x i) := by rw [hsqrt]
      _ = (G.degree i : ℝ) * ((Real.sqrt ((G.degree i : ℝ) + 1))⁻¹ * x i) *
            ((Real.sqrt ((G.degree i : ℝ) + 1))⁻¹ * x i) +
          ((Real.sqrt ((G.degree i : ℝ) + 1))⁻¹ * x i) *
            ((Real.sqrt ((G.degree i : ℝ) + 1))⁻¹ * x i) := by ring
  have hnorm_eq :
      x ⬝ᵥ (propLapMatrix (symmNormAdjSelfLoopMatrix G) *ᵥ x) =
        x ⬝ᵥ x - x ⬝ᵥ (symmNormAdjSelfLoopMatrix G *ᵥ x) := by
    rw [propLapMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
  linarith

/-- For any finite simple graph `G`, the self-loop propagation Laplacian
`propLapMatrix (symmNormAdjSelfLoopMatrix G)` is positive semidefinite. -/
theorem posSemidef_propLapMatrix_symmNormAdjSelfLoopMatrix (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] [DecidableEq V] :
    (propLapMatrix (symmNormAdjSelfLoopMatrix G)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [propLapMatrix_def]
    exact Matrix.isHermitian_one.sub (isHermitian_symmNormAdjSelfLoopMatrix G)
  · rw [star_trivial]
    exact dotProduct_propLapMatrix_symmNormAdjSelfLoopMatrix_nonneg G x

/-- For any finite simple graph `G`, `propLapMatrix G.normSymmAdjMatrix` is positive semidefinite
via `G.posSemidef_normLapMatrix`. -/
theorem posSemidef_propLapMatrix_normSymmAdjMatrix (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] [DecidableEq V] :
    (propLapMatrix G.normSymmAdjMatrix).PosSemidef := by
  rw [propLapMatrix_normSymmAdjMatrix]
  exact G.posSemidef_normLapMatrix

/-- Whenever `(propLapMatrix A_tilde).PosSemidef`, the smoothing regularizer
`gsdRegularizer A_tilde F` is nonnegative for every signal matrix `F`. -/
theorem gsdRegularizer_nonneg_of_posSemidef [Fintype V] [DecidableEq V] [Fintype Y]
    {A_tilde : Matrix V V ℝ} (hPSD : (propLapMatrix A_tilde).PosSemidef) (F : Matrix V Y ℝ) :
    0 ≤ gsdRegularizer A_tilde F := by
  rw [gsdRegularizer_eq_sum_dotProduct]
  refine sum_nonneg fun c _ ↦ ?_
  simpa using hPSD.dotProduct_mulVec_nonneg fun j ↦ F j c

/-- Nonnegativity of `gsdRegularizer G.symNormAdjMatrix F` on any finite simple graph `G`. -/
theorem gsdRegularizer_symNormAdjMatrix_nonneg (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] [Fintype Y] (F : Matrix V Y ℝ) :
    0 ≤ gsdRegularizer G.symNormAdjMatrix F :=
  gsdRegularizer_nonneg_of_posSemidef (posSemidef_propLapMatrix_symNormAdjMatrix G) F

/-- Nonnegativity of `gsdRegularizer (symmNormAdjSelfLoopMatrix G) F` on any finite simple graph
`G`. -/
theorem gsdRegularizer_symmNormAdjSelfLoopMatrix_nonneg (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] [DecidableEq V] [Fintype Y] (F : Matrix V Y ℝ) :
    0 ≤ gsdRegularizer (symmNormAdjSelfLoopMatrix G) F :=
  gsdRegularizer_nonneg_of_posSemidef (posSemidef_propLapMatrix_symmNormAdjSelfLoopMatrix G) F

/-- Nonnegativity of `gsdRegularizer G.normSymmAdjMatrix F` on any finite simple graph `G`. -/
theorem gsdRegularizer_normSymmAdjMatrix_nonneg (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] [DecidableEq V] [Fintype Y] (F : Matrix V Y ℝ) :
    0 ≤ gsdRegularizer G.normSymmAdjMatrix F :=
  gsdRegularizer_nonneg_of_posSemidef (posSemidef_propLapMatrix_normSymmAdjMatrix G) F

/-! ### 3. Unconditional Invertibility of the Personalized PageRank Kernel -/

/-- Whenever `propLapMatrix A_tilde` is positive semidefinite and `γ ∈ [0, 1)`, the Personalized
PageRank kernel `pprKernel γ A_tilde` is invertible. -/
theorem isUnit_pprKernel_of_posSemidef [Fintype V] [DecidableEq V]
    {A_tilde : Matrix V V ℝ} (hPSD : (propLapMatrix A_tilde).PosSemidef)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    IsUnit (pprKernel γ A_tilde) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  let z : V → ℝ := x - y
  have hz0 : pprKernel γ A_tilde *ᵥ z = 0 := by
    rw [Matrix.mulVec_sub, hxy, sub_self]
  have hdot :
      0 = (1 - γ) * (z ⬝ᵥ z) + γ * (z ⬝ᵥ (propLapMatrix A_tilde *ᵥ z)) := by
    calc
      (0 : ℝ) = z ⬝ᵥ (pprKernel γ A_tilde *ᵥ z) := by rw [hz0, dotProduct_zero]
      _ = z ⬝ᵥ (((1 - γ) • (1 : Matrix V V ℝ) + γ • propLapMatrix A_tilde) *ᵥ z) := by
            rw [pprKernel_eq_add_propLapMatrix]
      _ = (1 - γ) * (z ⬝ᵥ z) + γ * (z ⬝ᵥ (propLapMatrix A_tilde *ᵥ z)) := by
            rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
              dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hzz_nn : 0 ≤ z ⬝ᵥ z := sum_nonneg fun i _ ↦ mul_self_nonneg (z i)
  have hlap_nn : 0 ≤ z ⬝ᵥ (propLapMatrix A_tilde *ᵥ z) := by
    simpa using hPSD.dotProduct_mulVec_nonneg z
  have hzz0 : z ⬝ᵥ z = 0 := by nlinarith
  have hcoord : ∀ i ∈ (univ : Finset V), z i * z i = 0 :=
    (sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg (z i)).mp hzz0
  ext i
  exact sub_eq_zero.mp (mul_self_eq_zero.mp (hcoord i (mem_univ i)))

/-- For any finite simple graph `G` and `γ ∈ [0, 1)`, `pprKernel γ G.symNormAdjMatrix` is
invertible. -/
theorem isUnit_pprKernel_symNormAdjMatrix (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    IsUnit (pprKernel γ G.symNormAdjMatrix) :=
  isUnit_pprKernel_of_posSemidef (posSemidef_propLapMatrix_symNormAdjMatrix G) hγ₀ hγ₁

/-- For any finite simple graph `G` and `γ ∈ [0, 1)`, `pprKernel γ (symmNormAdjSelfLoopMatrix G)`
is invertible. -/
theorem isUnit_pprKernel_symmNormAdjSelfLoopMatrix (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] [DecidableEq V] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    IsUnit (pprKernel γ (symmNormAdjSelfLoopMatrix G)) :=
  isUnit_pprKernel_of_posSemidef (posSemidef_propLapMatrix_symmNormAdjSelfLoopMatrix G) hγ₀ hγ₁

/-- For any finite simple graph `G` and `γ ∈ [0, 1)`, `pprKernel γ G.normSymmAdjMatrix` is
invertible. -/
theorem isUnit_pprKernel_normSymmAdjMatrix (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] [DecidableEq V] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    IsUnit (pprKernel γ G.normSymmAdjMatrix) :=
  isUnit_pprKernel_of_posSemidef (posSemidef_propLapMatrix_normSymmAdjMatrix G) hγ₀ hγ₁

/-! ### 4. Graph Signal Denoising Optimality, Uniqueness, and Non-Vacuity -/

/-- Algebraic relation connecting `propLapMatrix` and `pprKernel` for `γ ≠ 1`:
$I + ((1 - \gamma)^{-1} - 1) L = (1 - \gamma)^{-1} (I - \gamma \tilde{A})$. -/
theorem one_add_smul_propLapMatrix_eq_inv_smul_pprKernel [DecidableEq V]
    {γ : ℝ} (hγ : γ ≠ 1) (A_tilde : Matrix V V ℝ) :
    (1 : Matrix V V ℝ) + (1 / (1 - γ) - 1) • propLapMatrix A_tilde =
      (1 - γ)⁻¹ • pprKernel γ A_tilde := by
  have h1γ : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ.symm
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, propLapMatrix_apply, pprKernel_apply,
    smul_eq_mul]
  field_simp [h1γ]
  ring

/-- First-order stationarity identity for `gsdObjective`: if
$(I - \gamma \tilde{A}) F^* = (1 - \gamma) S$ and $\gamma \ne 1$, then
$(F^* - S) + ((1 - \gamma)^{-1} - 1) L F^* = 0$. -/
theorem gsd_stationarity_of_pprKernel_mul_eq [Fintype V] [DecidableEq V] {γ : ℝ} (hγ : γ ≠ 1)
    {A_tilde : Matrix V V ℝ} {S FStar : Matrix V Y ℝ}
    (hFStar : pprKernel γ A_tilde * FStar = (1 - γ) • S) :
    (FStar - S) + (1 / (1 - γ) - 1) • (propLapMatrix A_tilde * FStar) = 0 := by
  have h1γ : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ.symm
  have hkey :
      ((1 : Matrix V V ℝ) + (1 / (1 - γ) - 1) • propLapMatrix A_tilde) * FStar = S := by
    rw [one_add_smul_propLapMatrix_eq_inv_smul_pprKernel hγ, Matrix.smul_mul, hFStar,
      smul_smul, inv_mul_cancel₀ h1γ, one_smul]
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul] at hkey
  rw [sub_add_eq_add_sub, hkey, sub_self]

private theorem frobNorm_sq_sub_eq [Fintype V] [Fintype Y] (S FStar F : Matrix V Y ℝ) :
    PaperLib.Matrix.frobNorm (F - S) ^ 2 - PaperLib.Matrix.frobNorm (FStar - S) ^ 2 =
      PaperLib.Matrix.frobNorm (F - FStar) ^ 2 +
        2 * Matrix.trace ((F - FStar)ᵀ * (FStar - S)) := by
  let A := FStar - S
  let Δ := F - FStar
  have hFS : F - S = A + Δ := by simp [A, Δ]
  have htr : Matrix.trace (Aᵀ * Δ) = Matrix.trace (Δᵀ * A) := by
    rw [← Matrix.trace_transpose (Aᵀ * Δ), Matrix.transpose_mul, Matrix.transpose_transpose]
  calc
    PaperLib.Matrix.frobNorm (F - S) ^ 2 - PaperLib.Matrix.frobNorm (FStar - S) ^ 2
      = Matrix.trace ((A + Δ)ᵀ * (A + Δ)) - Matrix.trace (Aᵀ * A) := by
          rw [frobNorm_sq_eq_trace, frobNorm_sq_eq_trace, hFS]
    _ = Matrix.trace (Δᵀ * Δ) + (Matrix.trace (Aᵀ * Δ) + Matrix.trace (Δᵀ * A)) := by
          simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add]
          ring
    _ = PaperLib.Matrix.frobNorm (F - FStar) ^ 2 +
          2 * Matrix.trace ((F - FStar)ᵀ * (FStar - S)) := by
          rw [← frobNorm_sq_eq_trace, htr, two_mul]

private theorem gsdRegularizer_sub_eq [Fintype V] [DecidableEq V] [Fintype Y]
    {A_tilde : Matrix V V ℝ} (hSymmL : (propLapMatrix A_tilde).IsSymm) (FStar F : Matrix V Y ℝ) :
    gsdRegularizer A_tilde F - gsdRegularizer A_tilde FStar =
      gsdRegularizer A_tilde (F - FStar) +
        2 * Matrix.trace ((F - FStar)ᵀ * (propLapMatrix A_tilde * FStar)) := by
  let L := propLapMatrix A_tilde
  let Δ := F - FStar
  have hF : F = FStar + Δ := (add_sub_cancel FStar F).symm
  have hL : Lᵀ = L := hSymmL
  have htr : Matrix.trace (FStarᵀ * L * Δ) = Matrix.trace (Δᵀ * (L * FStar)) := by
    calc
      Matrix.trace (FStarᵀ * L * Δ)
        = Matrix.trace ((FStarᵀ * L * Δ)ᵀ) := (Matrix.trace_transpose _).symm
      _ = Matrix.trace (Δᵀ * (Lᵀ * FStar)) := by
            simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Matrix.trace (Δᵀ * (L * FStar)) := by rw [hL]
  calc
    gsdRegularizer A_tilde F - gsdRegularizer A_tilde FStar
      = Matrix.trace ((FStar + Δ)ᵀ * L * (FStar + Δ)) - Matrix.trace (FStarᵀ * L * FStar) := by
          rw [gsdRegularizer_def, gsdRegularizer_def]
          dsimp [L]
          rw [← hF]
    _ = Matrix.trace (Δᵀ * L * Δ) +
          (Matrix.trace (FStarᵀ * L * Δ) + Matrix.trace (Δᵀ * (L * FStar))) := by
          simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add,
            Matrix.mul_assoc]
          ring
    _ = gsdRegularizer A_tilde (F - FStar) +
          2 * Matrix.trace ((F - FStar)ᵀ * (propLapMatrix A_tilde * FStar)) := by
          rw [htr, two_mul, gsdRegularizer_def]

/-- Exact quadratic completion of `gsdObjective` around a stationary point `FStar` satisfying
$(I - \gamma \tilde{A}) F^* = (1 - \gamma) S$ for symmetric `A_tilde` and `γ ≠ 1`:
$\mathcal{L}_{\mathrm{GSD}}(F) - \mathcal{L}_{\mathrm{GSD}}(F^*) =
\|F - F^*\|_F^2 + ((1 - \gamma)^{-1} - 1)\mathrm{tr}((F - F^*)^\top L (F - F^*))$. -/
theorem gsdObjective_sub_eq [Fintype V] [DecidableEq V] [Fintype Y]
    {A_tilde : Matrix V V ℝ} (hSymm : A_tilde.IsSymm) {γ : ℝ} (hγ : γ ≠ 1)
    {S FStar : Matrix V Y ℝ} (hFStar : pprKernel γ A_tilde * FStar = (1 - γ) • S)
    (F : Matrix V Y ℝ) :
    gsdObjective γ A_tilde S F - gsdObjective γ A_tilde S FStar =
      PaperLib.Matrix.frobNorm (F - FStar) ^ 2 +
        (1 / (1 - γ) - 1) * gsdRegularizer A_tilde (F - FStar) := by
  let c := 1 / (1 - γ) - 1
  have hstat := gsd_stationarity_of_pprKernel_mul_eq hγ hFStar
  have h1 := frobNorm_sq_sub_eq S FStar F
  have h2 := gsdRegularizer_sub_eq (isSymm_propLapMatrix hSymm) FStar F
  have hcross :
      Matrix.trace ((F - FStar)ᵀ * (FStar - S)) +
          c * Matrix.trace ((F - FStar)ᵀ * (propLapMatrix A_tilde * FStar)) = 0 := by
    rw [← smul_eq_mul, ← Matrix.trace_smul, ← Matrix.mul_smul, ← Matrix.trace_add,
      ← Matrix.mul_add]
    dsimp [c]
    rw [hstat, Matrix.mul_zero, Matrix.trace_zero]
  calc
    gsdObjective γ A_tilde S F - gsdObjective γ A_tilde S FStar
      = (PaperLib.Matrix.frobNorm (F - S) ^ 2 - PaperLib.Matrix.frobNorm (FStar - S) ^ 2) +
          c * (gsdRegularizer A_tilde F - gsdRegularizer A_tilde FStar) := by
          rw [gsdObjective_def, gsdObjective_def]
          dsimp [c]
          ring
    _ = PaperLib.Matrix.frobNorm (F - FStar) ^ 2 + c * gsdRegularizer A_tilde (F - FStar) +
          2 * (Matrix.trace ((F - FStar)ᵀ * (FStar - S)) +
            c * Matrix.trace ((F - FStar)ᵀ * (propLapMatrix A_tilde * FStar))) := by
          rw [h1, h2]
          ring
    _ = PaperLib.Matrix.frobNorm (F - FStar) ^ 2 + c * gsdRegularizer A_tilde (F - FStar) := by
          rw [hcross, mul_zero, add_zero]

/-- **Graph Signal Denoising of PPNP (stationary-point form)**: when `(propLapMatrix A_tilde)` is
positive semidefinite and `γ ∈ [0, 1)`, any signal `FStar` satisfying
$(I - \gamma \tilde{A}) F^* = (1 - \gamma) S$ is the unique global minimizer of
`gsdObjective γ A_tilde S`. -/
theorem theorem_original_graph_signal_denoising [Fintype V] [DecidableEq V] [Fintype Y]
    {A_tilde : Matrix V V ℝ} (hPSD : (propLapMatrix A_tilde).PosSemidef)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {S FStar : Matrix V Y ℝ}
    (hFStar : pprKernel γ A_tilde * FStar = (1 - γ) • S) :
    (∀ F : Matrix V Y ℝ, gsdObjective γ A_tilde S FStar ≤ gsdObjective γ A_tilde S F) ∧
      (∀ F : Matrix V Y ℝ,
        gsdObjective γ A_tilde S F = gsdObjective γ A_tilde S FStar ↔ F = FStar) := by
  have hSymmL : (propLapMatrix A_tilde).IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp hPSD.isHermitian
  have hSymm : A_tilde.IsSymm := by
    have hEq : A_tilde = 1 - propLapMatrix A_tilde := by
      rw [propLapMatrix_def, sub_sub_cancel]
    rw [hEq]
    exact Matrix.isSymm_one.sub hSymmL
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hc : 0 ≤ 1 / (1 - γ) - 1 := by
    have hnum : 1 / (1 - γ) - 1 = γ / (1 - γ) := by
      rw [div_sub_one h1γ.ne']
      ring
    rw [hnum]
    exact div_nonneg hγ₀ h1γ.le
  constructor
  · intro F
    rw [← sub_nonneg, gsdObjective_sub_eq hSymm hγ₁.ne hFStar F]
    exact add_nonneg (sq_nonneg _) (mul_nonneg hc (gsdRegularizer_nonneg_of_posSemidef hPSD _))
  · intro F
    rw [← sub_eq_zero, gsdObjective_sub_eq hSymm hγ₁.ne hFStar F]
    constructor
    · intro h
      have h_frob_nonneg : 0 ≤ PaperLib.Matrix.frobNorm (F - FStar) ^ 2 := sq_nonneg _
      have h_reg_nonneg := mul_nonneg hc (gsdRegularizer_nonneg_of_posSemidef hPSD (F - FStar))
      have hfrob : PaperLib.Matrix.frobNorm (F - FStar) ^ 2 = 0 := by linarith
      exact sub_eq_zero.mp ((frobNorm_sq_eq_zero_iff (F - FStar)).mp hfrob)
    · rintro rfl
      simp

/-- **Graph Signal Denoising of PPNP (explicit `pprMatrix` form)**: when `(propLapMatrix A_tilde)`
is positive semidefinite, `γ ∈ [0, 1)`, and `S` is any noisy signal matrix, the Personalized
PageRank output `pprMatrix γ A_tilde * S` is unconditionally well-defined and is the unique global
minimizer of `gsdObjective γ A_tilde S`. -/
theorem theorem_original_graph_signal_denoising_pprMatrix [Fintype V] [DecidableEq V] [Fintype Y]
    {A_tilde : Matrix V V ℝ} (hPSD : (propLapMatrix A_tilde).PosSemidef)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (S : Matrix V Y ℝ) :
    (∀ F : Matrix V Y ℝ,
      gsdObjective γ A_tilde S (pprMatrix γ A_tilde * S) ≤ gsdObjective γ A_tilde S F) ∧
      (∀ F : Matrix V Y ℝ,
        gsdObjective γ A_tilde S F = gsdObjective γ A_tilde S (pprMatrix γ A_tilde * S) ↔
          F = pprMatrix γ A_tilde * S) := by
  have hU : IsUnit (pprKernel γ A_tilde) := isUnit_pprKernel_of_posSemidef hPSD hγ₀ hγ₁
  refine theorem_original_graph_signal_denoising hPSD hγ₀ hγ₁ ?_
  rw [← Matrix.mul_assoc, pprKernel_mul_pprMatrix γ A_tilde hU, Matrix.smul_mul, Matrix.one_mul]

/-- Set-valued `argmin` characterization of Graph Signal Denoising: when `(propLapMatrix A_tilde)`
is positive semidefinite and `γ ∈ [0, 1)`, the set of global minimizers of
`gsdObjective γ A_tilde S` on `Set.univ` is the singleton `{pprMatrix γ A_tilde * S}`. -/
theorem argmin_gsdObjective_eq_singleton [Fintype V] [DecidableEq V] [Fintype Y]
    {A_tilde : Matrix V V ℝ} (hPSD : (propLapMatrix A_tilde).PosSemidef)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (S : Matrix V Y ℝ) :
    {F : Matrix V Y ℝ | IsMinOn (gsdObjective γ A_tilde S) Set.univ F} =
      {pprMatrix γ A_tilde * S} := by
  obtain ⟨hmin, huniq⟩ := theorem_original_graph_signal_denoising_pprMatrix hPSD hγ₀ hγ₁ S
  ext F
  simp only [Set.mem_ofPred_eq, isMinOn_univ_iff, Set.mem_singleton_iff]
  refine ⟨fun hF ↦ (huniq F).mp (le_antisymm (hF _) (hmin F)), ?_⟩
  rintro rfl
  exact hmin

/-- Specialization of Graph Signal Denoising to `G.symNormAdjMatrix` on any finite simple graph `G`
for `γ ∈ [0, 1)`. -/
theorem theorem_original_graph_signal_denoising_symNormAdjMatrix (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] [Fintype Y]
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (S : Matrix V Y ℝ) :
    (∀ F : Matrix V Y ℝ,
      gsdObjective γ G.symNormAdjMatrix S (pprMatrix γ G.symNormAdjMatrix * S) ≤
        gsdObjective γ G.symNormAdjMatrix S F) ∧
      (∀ F : Matrix V Y ℝ,
        gsdObjective γ G.symNormAdjMatrix S F =
          gsdObjective γ G.symNormAdjMatrix S (pprMatrix γ G.symNormAdjMatrix * S) ↔
          F = pprMatrix γ G.symNormAdjMatrix * S) :=
  theorem_original_graph_signal_denoising_pprMatrix
    (posSemidef_propLapMatrix_symNormAdjMatrix G) hγ₀ hγ₁ S

/-- Specialization of Graph Signal Denoising to the self-loop normalized adjacency matrix
`symmNormAdjSelfLoopMatrix G` on any finite simple graph `G` for `γ ∈ [0, 1)`. -/
theorem theorem_original_graph_signal_denoising_symmNormAdjSelfLoopMatrix (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj] [DecidableEq V] [Fintype Y]
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (S : Matrix V Y ℝ) :
    (∀ F : Matrix V Y ℝ,
      gsdObjective γ (symmNormAdjSelfLoopMatrix G) S
        (pprMatrix γ (symmNormAdjSelfLoopMatrix G) * S) ≤
        gsdObjective γ (symmNormAdjSelfLoopMatrix G) S F) ∧
      (∀ F : Matrix V Y ℝ,
        gsdObjective γ (symmNormAdjSelfLoopMatrix G) S F =
          gsdObjective γ (symmNormAdjSelfLoopMatrix G) S
            (pprMatrix γ (symmNormAdjSelfLoopMatrix G) * S) ↔
          F = pprMatrix γ (symmNormAdjSelfLoopMatrix G) * S) :=
  theorem_original_graph_signal_denoising_pprMatrix
    (posSemidef_propLapMatrix_symmNormAdjSelfLoopMatrix G) hγ₀ hγ₁ S

/-- Specialization of Graph Signal Denoising to Fan Chung's symmetric normalized adjacency matrix
`G.normSymmAdjMatrix` on any finite simple graph `G` for `γ ∈ [0, 1)`. -/
theorem theorem_original_graph_signal_denoising_normSymmAdjMatrix (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] [DecidableEq V] [Fintype Y]
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (S : Matrix V Y ℝ) :
    (∀ F : Matrix V Y ℝ,
      gsdObjective γ G.normSymmAdjMatrix S (pprMatrix γ G.normSymmAdjMatrix * S) ≤
        gsdObjective γ G.normSymmAdjMatrix S F) ∧
      (∀ F : Matrix V Y ℝ,
        gsdObjective γ G.normSymmAdjMatrix S F =
          gsdObjective γ G.normSymmAdjMatrix S (pprMatrix γ G.normSymmAdjMatrix * S) ↔
          F = pprMatrix γ G.normSymmAdjMatrix * S) :=
  theorem_original_graph_signal_denoising_pprMatrix
    (posSemidef_propLapMatrix_normSymmAdjMatrix G) hγ₀ hγ₁ S

/-- Graph-level `argmin` characterization of Graph Signal Denoising for `G.symNormAdjMatrix` on any
finite simple graph `G` and `γ ∈ [0, 1)`. -/
theorem argmin_gsdObjective_symNormAdjMatrix (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [Fintype Y] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (S : Matrix V Y ℝ) :
    {F : Matrix V Y ℝ | IsMinOn (gsdObjective γ G.symNormAdjMatrix S) Set.univ F} =
      {pprMatrix γ G.symNormAdjMatrix * S} :=
  argmin_gsdObjective_eq_singleton (posSemidef_propLapMatrix_symNormAdjMatrix G) hγ₀ hγ₁ S

/-- Graph-level `argmin` characterization of Graph Signal Denoising for
`symmNormAdjSelfLoopMatrix G` on any finite simple graph `G` and `γ ∈ [0, 1)`. -/
theorem argmin_gsdObjective_symmNormAdjSelfLoopMatrix (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] [DecidableEq V] [Fintype Y] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (S : Matrix V Y ℝ) :
    {F : Matrix V Y ℝ | IsMinOn (gsdObjective γ (symmNormAdjSelfLoopMatrix G) S) Set.univ F} =
      {pprMatrix γ (symmNormAdjSelfLoopMatrix G) * S} :=
  argmin_gsdObjective_eq_singleton (posSemidef_propLapMatrix_symmNormAdjSelfLoopMatrix G) hγ₀ hγ₁ S

/-- Concrete intended-domain non-vacuity witness on the complete graph `⊤ : SimpleGraph (Fin 3)`
with binary class space `Fin 2` and propagation strength `γ = 1 / 2`: for a localized seed signal
`S`, Personalized PageRank strictly reduces the Graph Signal Denoising energy below the unsmoothed
energy `gsdObjective (1 / 2) A_self S S`. -/
theorem gsdObjective_pprMatrix_lt_self_top_fin_three :
    let G : SimpleGraph (Fin 3) := ⊤
    let S : Matrix (Fin 3) (Fin 2) ℝ :=
      Matrix.of fun i c ↦ if (i : ℕ) = 0 ∧ (c : ℕ) = 0 then 1 else 0
    gsdObjective (1 / 2) (symmNormAdjSelfLoopMatrix G) S
      (pprMatrix (1 / 2) (symmNormAdjSelfLoopMatrix G) * S) <
      gsdObjective (1 / 2) (symmNormAdjSelfLoopMatrix G) S S := by
  intro G S
  have hγ₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hγ₁ : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨hmin, huniq⟩ :=
    theorem_original_graph_signal_denoising_symmNormAdjSelfLoopMatrix G hγ₀ hγ₁ S
  refine lt_of_le_of_ne (hmin S) fun heq ↦ ?_
  have hS_eq : S = pprMatrix (1 / 2) (symmNormAdjSelfLoopMatrix G) * S := (huniq S).mp heq.symm
  have hU := isUnit_pprKernel_symmNormAdjSelfLoopMatrix G hγ₀ hγ₁
  have hker :
      pprKernel (1 / 2) (symmNormAdjSelfLoopMatrix G) * S = (1 - (1 / 2 : ℝ)) • S := by
    calc
      pprKernel (1 / 2) (symmNormAdjSelfLoopMatrix G) * S
        = pprKernel (1 / 2) (symmNormAdjSelfLoopMatrix G) *
            (pprMatrix (1 / 2) (symmNormAdjSelfLoopMatrix G) * S) := by
              conv_lhs => rw [hS_eq]
      _ = (pprKernel (1 / 2) (symmNormAdjSelfLoopMatrix G) *
            pprMatrix (1 / 2) (symmNormAdjSelfLoopMatrix G)) * S :=
            (Matrix.mul_assoc _ _ _).symm
      _ = (1 - (1 / 2 : ℝ)) • S := by
            rw [pprKernel_mul_pprMatrix _ _ hU, Matrix.smul_mul, Matrix.one_mul]
  have hentry := congr_fun (congr_fun hker 1) 0
  have hrhs : ((1 - (1 / 2 : ℝ)) • S) 1 0 = 0 := by
    simp [S]
  rw [hrhs] at hentry
  have hdeg : ∀ i : Fin 3, G.degree i = 2 := fun i ↦ IsRegularOfDegree.top.degree_eq i
  have hA10 : 0 < symmNormAdjSelfLoopMatrix G 1 0 := by
    rw [symmNormAdjSelfLoopMatrix_apply, hdeg 1, hdeg 0]
    have hadj : G.Adj 1 0 := by decide
    have hone : (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 0 = 0 := by simp
    simp only [SimpleGraph.adjMatrix_apply, hadj, ↓reduceIte, hone, add_zero]
    positivity
  have hlhs :
      (pprKernel (1 / 2) (symmNormAdjSelfLoopMatrix G) * S) 1 0 =
        -(1 / 2 : ℝ) * symmNormAdjSelfLoopMatrix G 1 0 := by
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    have hS0 : S 0 0 = 1 := by simp [S]
    have hS1 : S 1 0 = 0 := by simp [S]
    have hS2 : S 2 0 = 0 := by simp [S]
    have hone : (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 0 = 0 := by simp
    rw [hS0, hS1, hS2, mul_one, mul_zero, mul_zero, add_zero, add_zero, pprKernel_apply, hone]
    ring
  rw [hlhs] at hentry
  linarith

end

end Papers.arxiv_2311_17781
