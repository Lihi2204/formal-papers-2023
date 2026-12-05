module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yakov Medvedovsky, Eran Treister, Tirza
   Routtenberg, "Efficient Graph Laplacian Estimation by Proximal Newton", arXiv:2302.06434
   (v3), https://arxiv.org/abs/2302.06434. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.WeightedLaplacian.AlgebraicConnectivity
public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Papers.arxiv_2302_06434.Defs

import PaperLib.Combinatorics.Digraph.WeightedLaplacian
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.PosDef

/-!
# Equivalence of Laplacian-Constrained MLE Formulations (Theorem 1 & Appendix A)

Formalization of Theorem 1 and its proof in Appendix A
of Medvedovsky–Treister–Routtenberg (`arXiv:2302.06434v3`), establishing that minimizing the
regularized Gaussian log-likelihood over the connected graph Laplacian cone `\mathcal{L}`
(`\eqref{minimization_problem_3}`) with pseudo-determinant `|L|_+` is equivalent to minimizing
the regular determinant objective `\mathrm{Tr}(L S) - \log |L + J| + \rho(L; \lambda)` over the
convex polyhedral cone `\mathcal{F}` (`\eqref{minimization problem 4}`).

## Main declarations

- `feasibleLaplacianSet_isRowDiagDominant`, `feasibleLaplacianSet_posSemidef`: weak row diagonal
  dominance and positive semidefiniteness of every `L ∈ feasibleLaplacianSet p`
  (`paper_AISTATS2024_CameraReady_476.tex:758`).
- `rank_add_Jmat_of_mem_feasible`: spectral rank shift `(L + Jmat p).rank = L.rank + 1` for
  `1 ≤ p` and `L ∈ feasibleLaplacianSet p` (`paper_AISTATS2024_CameraReady_476.tex:760-769`).
- `det_add_Jmat_eq_pseudoDet`: determinant–pseudo-determinant identity
  `(L + Jmat p).det = Matrix.pseudoDet L` on `connectedLaplacianSet p` (`\eqref{pseudoL}`).
- `posDef_add_Jmat_iff_mem_connected`: positive definiteness characterization
  `(L + Jmat p).PosDef ↔ L ∈ connectedLaplacianSet p` for `L ∈ feasibleLaplacianSet p`.
- `completeGraphLaplacian`, `completeGraphLaplacian_mem_connectedLaplacianSet`,
  `top_simpleGraph_lapMatrix_eq_completeGraphLaplacian`,
  `top_simpleGraph_lapMatrix_mem_connectedLaplacianSet`: canonical non-empty witness in
  `connectedLaplacianSet p` for `2 ≤ p` and identification with Mathlib's `SimpleGraph.lapMatrix`.
- `feasibleLaplacianSet_iff_exists_weightedGraph_laplacian`,
  `connectedLaplacianSet_iff_exists_connected_weightedGraph_laplacian`: canonical characterization
  of `feasibleLaplacianSet p` and `connectedLaplacianSet p` (`1 ≤ p`) via
  `SimpleGraph.WeightedGraph.laplacian` and graph connectedness.
- `regularizedObj_eq_pseudoDetObj`, `mcpObj_eq_pseudoDetObj`: objective agreement on
  `connectedLaplacianSet p`.
- `theorem1_finite_minimizer_iff`, `theorem1_minimizer_iff`, `theorem1_mle_minimizer_iff`,
  `theorem1_mcp_minimizer_iff`: Theorem 1 (`\label{Th1}`,
  `paper_AISTATS2024_CameraReady_476.tex:235-256, 735-775`) in finite positive-definite,
  extended-real barrier, unregularized MLE (`\eqref{ML}`), and MCP-regularized
  (`\eqref{minimization problem final}`) forms.

## Source correspondence

Corresponds to Theorem 1 (`\label{Th1}`, lines 235–256), `\eqref{pseudoL}` (lines 220–222),
and Appendix A (`\label{sec:ProofThm1}`, lines 730–775) of
`paper_AISTATS2024_CameraReady_476.tex` (`arXiv:2302.06434v3`).

## Formalization notes

None. See `## Formalization Notes` in `Papers/arxiv_2302_06434/README.md`.
-/

public section

noncomputable section

namespace SimpleGraph

/-- Compatibility alias for `PaperLib.SimpleGraph.WeightedGraph`. -/
abbrev WeightedGraph := PaperLib.SimpleGraph.WeightedGraph

end SimpleGraph

namespace Papers.arxiv_2302_06434

open scoped Matrix BigOperators

/-! ### 1. Diagonal Dominance and Positive Semidefiniteness on `\mathcal{F}` -/

section FeasiblePSD

private lemma feasibleLaplacianSet_diag_eq {p : ℕ} {L : Matrix (Fin p) (Fin p) ℝ}
    (hL : L ∈ feasibleLaplacianSet p) (i : Fin p) :
    L i i = ∑ j ∈ Finset.univ.erase i, -L i j := by
  have hrow : ∑ j : Fin p, L i j = 0 := by
    simpa [Matrix.mulVec, dotProduct] using congrFun hL.2.2 i
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ L i j) (Finset.mem_univ i)] at hrow
  rw [Finset.sum_neg_distrib]
  linarith

private lemma feasibleLaplacianSet_diag_nonneg {p : ℕ} {L : Matrix (Fin p) (Fin p) ℝ}
    (hL : L ∈ feasibleLaplacianSet p) (i : Fin p) :
    0 ≤ L i i := by
  rw [feasibleLaplacianSet_diag_eq hL i]
  refine Finset.sum_nonneg fun j hj ↦ ?_
  have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
  linarith [hL.2.1 i j hne]

/-- Every matrix `L ∈ feasibleLaplacianSet p` has zero row sums and nonpositive off-diagonal
entries, hence is weakly row diagonally dominant
(`paper_AISTATS2024_CameraReady_476.tex:758`). -/
lemma feasibleLaplacianSet_isRowDiagDominant {p : ℕ} {L : Matrix (Fin p) (Fin p) ℝ}
    (hL : L ∈ feasibleLaplacianSet p) : L.IsRowDiagDominant := by
  intro i
  rw [Matrix.offDiagRowSum_def, Real.norm_eq_abs,
    abs_of_nonneg (feasibleLaplacianSet_diag_nonneg hL i), feasibleLaplacianSet_diag_eq hL i]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
  rw [Real.norm_eq_abs, abs_of_nonpos (hL.2.1 i j hne)]

/-- Every matrix `L ∈ feasibleLaplacianSet p` is symmetric and weakly row diagonally dominant with
nonnegative diagonal, hence positive semidefinite
(`paper_AISTATS2024_CameraReady_476.tex:758`). -/
theorem feasibleLaplacianSet_posSemidef {p : ℕ} {L : Matrix (Fin p) (Fin p) ℝ}
    (hL : L ∈ feasibleLaplacianSet p) : L.PosSemidef := by
  have hHerm : L.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hL.1
  refine hHerm.posSemidef_of_isRowDiagDominant (fun i ↦ ?_)
    (feasibleLaplacianSet_isRowDiagDominant hL)
  simpa using feasibleLaplacianSet_diag_nonneg hL i

end FeasiblePSD

/-! ### 2. Spectral Shift `L + J`, Rank Shift, and Pseudo-Determinant Identity -/

section SpectralShift

private lemma mulVec_Jmat_eq_smul_one (p : ℕ) (x : Fin p → ℝ) :
    Jmat p *ᵥ x = ((p : ℝ)⁻¹ * ∑ j : Fin p, x j) • (1 : Fin p → ℝ) := by
  ext i
  simp [Matrix.mulVec, dotProduct, Jmat_apply, ← Finset.mul_sum]

private lemma mul_Jmat_of_mulVec_one_eq_zero {p : ℕ} {L : Matrix (Fin p) (Fin p) ℝ}
    (hLone : L *ᵥ 1 = 0) : L * Jmat p = 0 := by
  ext i j
  have hrow : ∑ k : Fin p, L i k = 0 := by
    simpa [Matrix.mulVec, dotProduct] using congrFun hLone i
  simp [Matrix.mul_apply, Jmat_apply, ← Finset.sum_mul, hrow]

private lemma ker_add_Jmat_eq_inf {p : ℕ} (hp : 1 ≤ p) {L : Matrix (Fin p) (Fin p) ℝ}
    (hL : L ∈ feasibleLaplacianSet p) :
    LinearMap.ker (L + Jmat p).mulVecLin =
      LinearMap.ker L.mulVecLin ⊓ LinearMap.ker (Jmat p).mulVecLin := by
  ext x
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_inf, Matrix.add_mulVec]
  refine ⟨fun hsum ↦ ?_, fun ⟨hLx, hJx⟩ ↦ by rw [hLx, hJx, add_zero]⟩
  have hdot0 : (1 : Fin p → ℝ) ⬝ᵥ (L *ᵥ x + Jmat p *ᵥ x) = 0 := by
    rw [hsum, dotProduct_zero]
  rw [dotProduct_add] at hdot0
  have hLdot : (1 : Fin p → ℝ) ⬝ᵥ (L *ᵥ x) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.IsSymm.eq hL.1, hL.2.2,
      zero_dotProduct]
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hJdot : (1 : Fin p → ℝ) ⬝ᵥ (Jmat p *ᵥ x) = (1 : Fin p → ℝ) ⬝ᵥ x := by
    rw [mulVec_Jmat_eq_smul_one]
    simp [dotProduct, Finset.sum_const, hp0]
  rw [hLdot, zero_add, hJdot] at hdot0
  have hJx : Jmat p *ᵥ x = 0 := Jmat_mulVec_of_dotProduct_zero p hdot0
  have hLx : L *ᵥ x = 0 := by simpa [hJx] using hsum
  exact ⟨hLx, hJx⟩

private lemma ker_eq_ker_add_Jmat_sup_span_one {p : ℕ} (hp : 1 ≤ p)
    {L : Matrix (Fin p) (Fin p) ℝ} (hL : L ∈ feasibleLaplacianSet p) :
    LinearMap.ker L.mulVecLin =
      LinearMap.ker (L + Jmat p).mulVecLin ⊔ Submodule.span ℝ {(1 : Fin p → ℝ)} := by
  apply le_antisymm
  · intro x hx
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
    have hdecomp : x = (x - Jmat p *ᵥ x) + Jmat p *ᵥ x := (sub_add_cancel x _).symm
    rw [hdecomp]
    refine Submodule.add_mem_sup ?_ ?_
    · rw [ker_add_Jmat_eq_inf hp hL, Submodule.mem_inf]
      refine ⟨?_, ?_⟩
      · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, hx, zero_sub,
          neg_eq_zero, Matrix.mulVec_mulVec,
          mul_Jmat_of_mulVec_one_eq_zero hL.2.2, Matrix.zero_mulVec]
      · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub,
          Matrix.mulVec_mulVec, Jmat_mul_self p (by omega), sub_self]
    · rw [mulVec_Jmat_eq_smul_one]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · refine sup_le ?_ ?_
    · rw [ker_add_Jmat_eq_inf hp hL]
      exact inf_le_left
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, Matrix.mulVecLin_apply]
      exact hL.2.2

private lemma disjoint_ker_add_Jmat_span_one {p : ℕ} (hp : 1 ≤ p)
    {L : Matrix (Fin p) (Fin p) ℝ} (hL : L ∈ feasibleLaplacianSet p) :
    Disjoint (LinearMap.ker (L + Jmat p).mulVecLin) (Submodule.span ℝ {(1 : Fin p → ℝ)}) := by
  rw [Submodule.disjoint_def]
  intro x hxKer hxSpan
  rw [ker_add_Jmat_eq_inf hp hL, Submodule.mem_inf, LinearMap.mem_ker,
    Matrix.mulVecLin_apply] at hxKer
  rcases Submodule.mem_span_singleton.mp hxSpan with ⟨c, rfl⟩
  have hJ : Jmat p *ᵥ (c • (1 : Fin p → ℝ)) = 0 := hxKer.2
  rwa [Matrix.mulVec_smul, Jmat_mulVec_one p (by omega)] at hJ

/-- Adding `Jmat p = (1/p) 1 1ᵀ` to any matrix `L ∈ feasibleLaplacianSet p` (`1 ≤ p`) increases
the matrix rank by `1` (`paper_AISTATS2024_CameraReady_476.tex:760-769`). -/
theorem rank_add_Jmat_of_mem_feasible {p : ℕ} (hp : 1 ≤ p)
    {L : Matrix (Fin p) (Fin p) ℝ} (hL : L ∈ feasibleLaplacianSet p) :
    (L + Jmat p).rank = L.rank + 1 := by
  have h1ne : (1 : Fin p → ℝ) ≠ 0 := by
    intro h0
    have hval := congrFun h0 ⟨0, hp⟩
    simp at hval
  have hspan_dim : Module.finrank ℝ (Submodule.span ℝ {(1 : Fin p → ℝ)}) = 1 :=
    finrank_span_singleton h1ne
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.ker (L + Jmat p).mulVecLin) (Submodule.span ℝ {(1 : Fin p → ℝ)})
  rw [← ker_eq_ker_add_Jmat_sup_span_one hp hL,
    (disjoint_ker_add_Jmat_span_one hp hL).eq_bot, finrank_bot, add_zero, hspan_dim] at hsup
  have hrk1 := LinearMap.finrank_range_add_finrank_ker L.mulVecLin
  have hrk2 := LinearMap.finrank_range_add_finrank_ker (L + Jmat p).mulVecLin
  change L.rank + _ = _ at hrk1
  change (L + Jmat p).rank + _ = _ at hrk2
  omega

/-- For any connected graph Laplacian `L ∈ connectedLaplacianSet p` (`1 ≤ p`), the determinant of
`L + Jmat p` equals the pseudo-determinant `Matrix.pseudoDet L` (`\eqref{pseudoL}`,
`paper_AISTATS2024_CameraReady_476.tex:220-222, 760-769`). -/
theorem det_add_Jmat_eq_pseudoDet {p : ℕ} (hp : 1 ≤ p)
    {L : Matrix (Fin p) (Fin p) ℝ} (hL : L ∈ connectedLaplacianSet p) :
    (L + Jmat p).det = Matrix.pseudoDet L := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hHerm : L.IsHermitian := hL.1.isHermitian
  let U : Matrix (Fin p) (Fin p) ℝ := (hHerm.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)
  let d : Fin p → ℝ := hHerm.eigenvalues
  have hU_star_mul : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hHerm.eigenvectorUnitary
  have hU_mul_star : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hHerm.eigenvectorUnitary
  have hspec : L = U * Matrix.diagonal d * Uᵀ := by
    have hst := hHerm.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hst
    simpa [U, d, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using hst
  have hULU : Uᵀ * L * U = Matrix.diagonal d := by
    calc
      Uᵀ * L * U = (Uᵀ * U) * Matrix.diagonal d * (Uᵀ * U) := by
        rw [hspec]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal d := by rw [hU_star_mul, Matrix.one_mul, Matrix.mul_one]
  let u : Fin p → ℝ := Uᵀ *ᵥ (1 : Fin p → ℝ)
  have hUJU : ∀ i j : Fin p, (Uᵀ * Jmat p * U) i j = (p : ℝ)⁻¹ * (u i * u j) := by
    intro i j
    calc
      (Uᵀ * Jmat p * U) i j
          = ∑ k : Fin p, (∑ l : Fin p, U l i * (p : ℝ)⁻¹) * U k j := by
            simp [Matrix.mul_apply, Matrix.transpose_apply, Jmat_apply]
      _ = ∑ k : Fin p, ((∑ l : Fin p, U l i) * (p : ℝ)⁻¹) * U k j := by
            simp_rw [← Finset.sum_mul]
      _ = (p : ℝ)⁻¹ * ∑ k : Fin p, (∑ l : Fin p, U l i) * U k j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = (p : ℝ)⁻¹ * ((∑ l : Fin p, U l i) * (∑ k : Fin p, U k j)) := by
            rw [← Finset.mul_sum]
      _ = (p : ℝ)⁻¹ * (u i * u j) := by
            simp [u, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  have hu_norm : ∑ i : Fin p, u i ^ 2 = (p : ℝ) := by
    have hdot : u ⬝ᵥ u = (p : ℝ) := by
      calc
        u ⬝ᵥ u = (1 : Fin p → ℝ) ⬝ᵥ (U *ᵥ (Uᵀ *ᵥ (1 : Fin p → ℝ))) := by
          simp only [u, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
            Matrix.transpose_transpose]
        _ = (1 : Fin p → ℝ) ⬝ᵥ ((U * Uᵀ) *ᵥ (1 : Fin p → ℝ)) := by
          rw [← Matrix.mulVec_mulVec]
        _ = (1 : Fin p → ℝ) ⬝ᵥ (1 : Fin p → ℝ) := by
          rw [hU_mul_star, Matrix.one_mulVec]
        _ = (p : ℝ) := by simp [dotProduct, Finset.sum_const]
    simpa [dotProduct, sq] using hdot
  have hdu : ∀ i : Fin p, d i * u i = 0 := by
    have hvec : Matrix.diagonal d *ᵥ u = 0 := by
      calc
        Matrix.diagonal d *ᵥ u = (Uᵀ * L * U) *ᵥ (Uᵀ *ᵥ (1 : Fin p → ℝ)) := by rw [hULU]
        _ = Uᵀ *ᵥ (L *ᵥ ((U * Uᵀ) *ᵥ (1 : Fin p → ℝ))) := by
          simp only [← Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = Uᵀ *ᵥ (L *ᵥ (1 : Fin p → ℝ)) := by rw [hU_mul_star, Matrix.one_mulVec]
        _ = 0 := by rw [hL.2.2.1, Matrix.mulVec_zero]
    intro i
    simpa [Matrix.mulVec_diagonal] using congrFun hvec i
  have hcard_nz : (Finset.univ.filter fun i : Fin p ↦ d i ≠ 0).card = p - 1 := by
    have hrk := hHerm.rank_eq_card_non_zero_eigs
    rw [Fintype.card_subtype] at hrk
    simpa [d, hL.2.2.2] using hrk.symm
  have hcard_z : (Finset.univ.filter fun i : Fin p ↦ d i = 0).card = 1 := by
    have hunion :
        (Finset.univ.filter fun i : Fin p ↦ d i ≠ 0) ∪
          (Finset.univ.filter fun i : Fin p ↦ d i = 0) = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact (Classical.em (d i = 0)).symm
    have hdisj :
        Disjoint (Finset.univ.filter fun i : Fin p ↦ d i ≠ 0)
          (Finset.univ.filter fun i : Fin p ↦ d i = 0) := by
      rw [Finset.disjoint_filter]
      intro i _ hne heq
      exact hne heq
    have hsum := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin] at hsum
    omega
  obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp hcard_z
  have hdi₀ : d i₀ = 0 := by
    have hmem : i₀ ∈ Finset.univ.filter (fun i : Fin p ↦ d i = 0) := by simp [hi₀_eq]
    exact (Finset.mem_filter.mp hmem).2
  have hd_ne : ∀ i : Fin p, i ≠ i₀ → d i ≠ 0 := by
    intro i hne hzero
    have hmem : i ∈ Finset.univ.filter (fun i : Fin p ↦ d i = 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hzero⟩
    rw [hi₀_eq, Finset.mem_singleton] at hmem
    exact hne hmem
  have hu_ne : ∀ i : Fin p, i ≠ i₀ → u i = 0 := by
    intro i hne
    rcases mul_eq_zero.mp (hdu i) with hdi | hui
    · exact absurd hdi (hd_ne i hne)
    · exact hui
  have hui₀_sq : u i₀ ^ 2 = (p : ℝ) := by
    have hsingle : ∑ i : Fin p, u i ^ 2 = u i₀ ^ 2 :=
      Finset.sum_eq_single i₀ (fun i _ hne ↦ by simp [hu_ne i hne])
        (fun h ↦ absurd (Finset.mem_univ _) h)
    linarith
  have hconj_eq : Uᵀ * (L + Jmat p) * U = Matrix.diagonal (Function.update d i₀ 1) := by
    ext i j
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, hULU, hUJU]
    by_cases hi : i = i₀
    · rw [hi]
      by_cases hj : j = i₀
      · rw [hj]
        simp [hdi₀, ← sq, hui₀_sq, inv_mul_cancel₀ hp0]
      · simp [Matrix.diagonal, Ne.symm hj, hu_ne j hj]
    · simp [Matrix.diagonal, Function.update_of_ne hi, hu_ne i hi]
  have hdet_conj : (Uᵀ * (L + Jmat p) * U).det = (L + Jmat p).det := by
    rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hU_star_mul,
      Matrix.det_one, one_mul]
  have hfilter_eq : Finset.univ.filter (fun i : Fin p ↦ d i ≠ 0) = Finset.univ.erase i₀ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, and_true]
    refine ⟨fun hdi hEq ↦ ?_, hd_ne i⟩
    rw [hEq] at hdi
    exact hdi hdi₀
  rw [← hdet_conj, hconj_eq, Matrix.det_diagonal,
    Matrix.IsHermitian.pseudoDet_eq_prod_eigenvalues hHerm,
    hfilter_eq, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), Function.update_self,
    one_mul]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  exact Function.update_of_ne (Finset.ne_of_mem_erase hi) 1 d

/-- For any `L ∈ feasibleLaplacianSet p` (`1 ≤ p`), `L + Jmat p` is positive definite if and only
if `L ∈ connectedLaplacianSet p` (`paper_AISTATS2024_CameraReady_476.tex:769-774`). -/
theorem posDef_add_Jmat_iff_mem_connected {p : ℕ} (hp : 1 ≤ p)
    {L : Matrix (Fin p) (Fin p) ℝ} (hL : L ∈ feasibleLaplacianSet p) :
    (L + Jmat p).PosDef ↔ L ∈ connectedLaplacianSet p := by
  have hL_psd : L.PosSemidef := feasibleLaplacianSet_posSemidef hL
  have hLJ_psd : (L + Jmat p).PosSemidef := hL_psd.add (posSemidef_Jmat p)
  rw [hLJ_psd.posDef_iff_det_ne_zero, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_surjective_iff_isUnit, Matrix.mulVec_surjective_iff_rank_eq_card,
    Fintype.card_fin, rank_add_Jmat_of_mem_feasible hp hL, mem_connectedLaplacianSet_iff]
  refine ⟨fun hrk ↦ ⟨hL_psd, hL.2.1, hL.2.2, by omega⟩, fun hconn ↦ ?_⟩
  have h := hconn.2.2.2
  omega

end SpectralShift

/-! ### 3. Complete-Graph Witness and Objective Equality -/

section ObjectiveAndWitness

/-- The unweighted complete-graph Laplacian `p I - 1 1ᵀ = p (I - J)` on `Fin p`. -/
def completeGraphLaplacian (p : ℕ) : Matrix (Fin p) (Fin p) ℝ :=
  (p : ℝ) • (1 - Jmat p)

lemma completeGraphLaplacian_def (p : ℕ) :
    completeGraphLaplacian p = (p : ℝ) • (1 - Jmat p) := by
  unfold completeGraphLaplacian
  rfl

@[simp]
lemma completeGraphLaplacian_apply (p : ℕ) (i j : Fin p) :
    completeGraphLaplacian p i j =
      if i = j then (p : ℝ) * (1 - (p : ℝ)⁻¹) else -((p : ℝ) * (p : ℝ)⁻¹) := by
  by_cases hij : i = j
  · subst hij; simp [completeGraphLaplacian_def, Jmat_apply]
  · simp [completeGraphLaplacian_def, hij, Jmat_apply]

/-- For `2 ≤ p`, `completeGraphLaplacian p` belongs to `connectedLaplacianSet p`, showing that
`connectedLaplacianSet p` is nonempty. -/
theorem completeGraphLaplacian_mem_connectedLaplacianSet {p : ℕ} (hp : 2 ≤ p) :
    completeGraphLaplacian p ∈ connectedLaplacianSet p := by
  have hp1 : 1 ≤ p := by omega
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfeas : completeGraphLaplacian p ∈ feasibleLaplacianSet p := by
    refine ⟨?_, fun i j hij ↦ ?_, ?_⟩
    · ext i j
      simp [Matrix.transpose_apply, eq_comm]
    · simp only [completeGraphLaplacian_apply, hij, ↓reduceIte, Left.neg_nonpos_iff]
      positivity
    · rw [completeGraphLaplacian_def, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
        Jmat_mulVec_one p (by omega), sub_self, smul_zero]
  refine (posDef_add_Jmat_iff_mem_connected hp1 hfeas).mp ?_
  have hsymm : (completeGraphLaplacian p + Jmat p).IsSymm := by
    ext i j
    simp [Matrix.transpose_apply, eq_comm]
  have hHerm : (completeGraphLaplacian p + Jmat p).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr hsymm
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  have hdecomp : completeGraphLaplacian p + Jmat p =
      ((p : ℝ) - 1) • (1 - Jmat p) + 1 := by
    rw [completeGraphLaplacian_def]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
      Jmat_apply, smul_eq_mul]
    split_ifs <;> ring
  have hquad_center : x ⬝ᵥ ((1 - Jmat p) *ᵥ x) =
      ∑ i : Fin p, (x i - (p : ℝ)⁻¹ * ∑ j : Fin p, x j) ^ 2 := by
    have h1 : x ⬝ᵥ ((1 - Jmat p) *ᵥ x) =
        (∑ i : Fin p, x i ^ 2) - (p : ℝ)⁻¹ * (∑ i : Fin p, x i) ^ 2 := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, mulVec_Jmat_eq_smul_one,
        dotProduct_smul]
      simp only [dotProduct, smul_eq_mul, Pi.one_apply, mul_one, sq]
      ring
    have h2 : ∑ i : Fin p, (x i - (p : ℝ)⁻¹ * ∑ j : Fin p, x j) ^ 2 =
        (∑ i : Fin p, x i ^ 2) - (p : ℝ)⁻¹ * (∑ i : Fin p, x i) ^ 2 := by
      have hmid : ∑ i : Fin p, 2 * x i * ((p : ℝ)⁻¹ * ∑ j : Fin p, x j) =
          (∑ i : Fin p, x i) * (2 * ((p : ℝ)⁻¹ * ∑ j : Fin p, x j)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [hmid, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hsq : ((p : ℝ)⁻¹ * ∑ j : Fin p, x j) ^ 2 =
          (p : ℝ)⁻¹ ^ 2 * (∑ j : Fin p, x j) ^ 2 := by ring
      rw [hsq]
      have hcancel : (p : ℝ) * ((p : ℝ)⁻¹ ^ 2 * (∑ j : Fin p, x j) ^ 2) =
          (p : ℝ)⁻¹ * (∑ j : Fin p, x j) ^ 2 := by
        calc
          (p : ℝ) * ((p : ℝ)⁻¹ ^ 2 * (∑ j : Fin p, x j) ^ 2) =
              ((p : ℝ) * (p : ℝ)⁻¹) * ((p : ℝ)⁻¹ * (∑ j : Fin p, x j) ^ 2) := by ring
          _ = (p : ℝ)⁻¹ * (∑ j : Fin p, x j) ^ 2 := by rw [mul_inv_cancel₀ hp0, one_mul]
      rw [hcancel]
      ring
    linarith
  have hp_sub : (0 : ℝ) ≤ (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hp
    linarith
  have hxx_pos : 0 < x ⬝ᵥ x := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
    have hterm : 0 < x i₀ ^ 2 := sq_pos_of_ne_zero hi₀
    have hle : x i₀ ^ 2 ≤ ∑ i : Fin p, x i ^ 2 :=
      Finset.single_le_sum (fun i _ ↦ sq_nonneg (x i)) (Finset.mem_univ i₀)
    have hdot_eq : x ⬝ᵥ x = ∑ i : Fin p, x i ^ 2 := by simp [dotProduct, ← sq]
    linarith
  simp only [star_trivial]
  rw [hdecomp, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul, hquad_center]
  have hnonneg :
      0 ≤ ((p : ℝ) - 1) * ∑ i : Fin p, (x i - (p : ℝ)⁻¹ * ∑ j : Fin p, x j) ^ 2 :=
    mul_nonneg hp_sub (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  linarith

/-- For `1 ≤ p`, Mathlib's combinatorial graph Laplacian `(⊤ : SimpleGraph (Fin p)).lapMatrix ℝ`
of the complete graph coincides with `completeGraphLaplacian p`. -/
theorem top_simpleGraph_lapMatrix_eq_completeGraphLaplacian {p : ℕ} (hp : 1 ≤ p) :
    ((⊤ : SimpleGraph (Fin p)).lapMatrix ℝ) = completeGraphLaplacian p := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [SimpleGraph.lapMatrix_top, Fintype.card_fin]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [Matrix.natCast_apply, completeGraphLaplacian_apply, mul_sub, mul_inv_cancel₀ hp0]
  · simp [Matrix.natCast_apply, completeGraphLaplacian_apply, hij, mul_inv_cancel₀ hp0]

/-- For `2 ≤ p`, Mathlib's combinatorial graph Laplacian `(⊤ : SimpleGraph (Fin p)).lapMatrix ℝ`
belongs to `connectedLaplacianSet p`. -/
theorem top_simpleGraph_lapMatrix_mem_connectedLaplacianSet {p : ℕ} (hp : 2 ≤ p) :
    ((⊤ : SimpleGraph (Fin p)).lapMatrix ℝ) ∈ connectedLaplacianSet p := by
  rw [top_simpleGraph_lapMatrix_eq_completeGraphLaplacian (by omega)]
  exact completeGraphLaplacian_mem_connectedLaplacianSet hp

/-- Canonical weighted-graph characterization of the relaxed feasible cone `\mathcal{F}`:
a `p × p` matrix `L` belongs to `feasibleLaplacianSet p` if and only if `L = X.laplacian` for
some `X : SimpleGraph.WeightedGraph (Fin p)`. -/
theorem feasibleLaplacianSet_iff_exists_weightedGraph_laplacian (p : ℕ)
    (L : Matrix (Fin p) (Fin p) ℝ) :
    L ∈ feasibleLaplacianSet p ↔ ∃ X : SimpleGraph.WeightedGraph (Fin p), X.laplacian = L := by
  constructor
  · intro hL
    refine ⟨{
      graph := {
        Adj := fun i j ↦ i ≠ j ∧ L i j < 0
        symm := ⟨fun i j ⟨hne, hlt⟩ ↦ ⟨hne.symm, by rwa [hL.1.apply]⟩⟩
        loopless := ⟨fun i ⟨hne, _⟩ ↦ hne rfl⟩
      }
      weight := fun i j ↦ if i = j then 0 else -L i j
      weight_symm := fun i j ↦ by
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Ne.symm hij, hL.1.apply]
      weight_pos_of_adj := fun {i j} ⟨hij, hlt⟩ ↦ by simp [hij, neg_pos.mpr hlt]
      weight_eq_zero_of_not_adj := fun {i j} hnot ↦ by
        by_cases hij : i = j
        · simp [hij]
        · have hle : L i j ≤ 0 := hL.2.1 i j hij
          have hge : 0 ≤ L i j := not_lt.mp fun hlt ↦ hnot ⟨hij, hlt⟩
          simp [hij, le_antisymm hle hge]
    }, ?_⟩
    ext i j
    rw [PaperLib.SimpleGraph.WeightedGraph.laplacian_def]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.outLaplacian_diag, Matrix.outWeight_def]
      simp only [PaperLib.SimpleGraph.WeightedGraph.weightMatrix_apply, ↓reduceIte, sub_zero]
      have hdiag0 : (if i = i then (0 : ℝ) else -L i i) = 0 := by simp
      rw [feasibleLaplacianSet_diag_eq hL i,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hdiag0, zero_add]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hik : i ≠ k := (Finset.ne_of_mem_erase hk).symm
      simp [hik]
    · rw [Matrix.outLaplacian_apply_of_ne _ hij,
        PaperLib.SimpleGraph.WeightedGraph.weightMatrix_apply]
      simp [hij]
  · rintro ⟨X, rfl⟩
    refine ⟨X.isSymm_laplacian, fun i j hij ↦ ?_, X.laplacian_mulVec_one⟩
    rw [X.laplacian_def, Matrix.outLaplacian_apply_of_ne _ hij, X.weightMatrix_apply, neg_nonpos]
    exact X.weight_nonneg i j

/-- Canonical connected weighted-graph characterization of `\mathcal{L}` (`\eqref{Lc}`) for
`1 ≤ p`: `L ∈ connectedLaplacianSet p` if and only if `L = X.laplacian` for some weighted
graph `X : SimpleGraph.WeightedGraph (Fin p)` with `X.graph.Connected`. -/
theorem connectedLaplacianSet_iff_exists_connected_weightedGraph_laplacian {p : ℕ} (hp : 1 ≤ p)
    (L : Matrix (Fin p) (Fin p) ℝ) :
    L ∈ connectedLaplacianSet p ↔
      ∃ X : SimpleGraph.WeightedGraph (Fin p), X.graph.Connected ∧ X.laplacian = L := by
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  constructor
  · intro hL
    obtain ⟨X, hXL⟩ :=
      (feasibleLaplacianSet_iff_exists_weightedGraph_laplacian p L).mp
        (connectedLaplacianSet_subset_feasibleLaplacianSet p hL)
    refine ⟨X, ?_, hXL⟩
    by_contra hnot
    have hnot_sc : ¬ X.weightMatrix.IsStronglyConnected :=
      mt X.isStronglyConnected_weightMatrix_iff_connected.mp hnot
    rw [Matrix.isStronglyConnected_iff_no_cut (A := X.weightMatrix)
      fun i j _ ↦ by rw [X.weightMatrix_apply]; exact X.weight_nonneg i j] at hnot_sc
    push Not at hnot_sc
    obtain ⟨s, hs_ne, hs_univ, hs_cut⟩ := hnot_sc
    classical
    let v : Fin p → ℝ := fun i ↦ if i ∈ s then 1 else 0
    have hv_mul : X.laplacian *ᵥ v = 0 := by
      ext i
      rw [X.laplacian_mulVec_apply_univ, Pi.zero_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hi : i ∈ s <;> by_cases hj : j ∈ s
      · simp [v, hi, hj]
      · have hw0 : X.weight i j = 0 := by simpa using hs_cut i hi j hj
        simp [hw0]
      · have hw0 : X.weight i j = 0 := by
          rw [X.weight_symm]
          simpa using hs_cut j hj i hi
        simp [hw0]
      · simp [v, hi, hj]
    have hv_ker : v ∈ LinearMap.ker L.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← hXL, hv_mul]
    have h1_ker : (1 : Fin p → ℝ) ∈ LinearMap.ker L.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      exact hL.2.2.1
    obtain ⟨i₀, hi₀⟩ := hs_ne
    have hi₁_ex : ∃ i₁ : Fin p, i₁ ∉ s := by
      by_contra hall
      push Not at hall
      exact hs_univ (Set.ext fun i ↦ iff_of_true (hall i) trivial)
    obtain ⟨i₁, hi₁⟩ := hi₁_ex
    let f : Fin 2 → LinearMap.ker L.mulVecLin := ![⟨v, hv_ker⟩, ⟨1, h1_ker⟩]
    have hf_indep : LinearIndependent ℝ f := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hc_fun := congr_arg Subtype.val hc
      rw [Fin.sum_univ_two] at hc_fun
      have hval1 : c 0 * v i₁ + c 1 * 1 = 0 := by
        simpa [f] using congr_fun hc_fun i₁
      have hv1 : v i₁ = 0 := by simp [v, hi₁]
      have hc1 : c 1 = 0 := by simpa [hv1] using hval1
      have hval0 : c 0 * v i₀ + c 1 * 1 = 0 := by
        simpa [f] using congr_fun hc_fun i₀
      have hv0 : v i₀ = 1 := by simp [v, hi₀]
      have hc0 : c 0 = 0 := by simpa [hv0, hc1] using hval0
      intro k
      fin_cases k
      · exact hc0
      · exact hc1
    have hdim_le : 2 ≤ Module.finrank ℝ (LinearMap.ker L.mulVecLin) := by
      simpa using hf_indep.fintype_card_le_finrank
    have hrk := LinearMap.finrank_range_add_finrank_ker L.mulVecLin
    change L.rank + Module.finrank ℝ (LinearMap.ker L.mulVecLin) =
      Module.finrank ℝ (Fin p → ℝ) at hrk
    rw [Module.finrank_pi, Fintype.card_fin, hL.2.2.2] at hrk
    omega
  · rintro ⟨X, hconn, rfl⟩
    have hfeas : X.laplacian ∈ feasibleLaplacianSet p :=
      (feasibleLaplacianSet_iff_exists_weightedGraph_laplacian p X.laplacian).mpr ⟨X, rfl⟩
    refine ⟨X.posSemidef_laplacian, hfeas.2.1, X.laplacian_mulVec_one, ?_⟩
    have hker : Module.finrank ℝ (LinearMap.ker X.laplacian.toLin') = 1 :=
      X.finrank_ker_toLin'_laplacian_eq_one hconn
    have hrk := LinearMap.finrank_range_add_finrank_ker X.laplacian.toLin'
    have hreq : X.laplacian.rank = Module.finrank ℝ (LinearMap.range X.laplacian.toLin') := by
      rw [Matrix.rank_eq_finrank_range_toLin X.laplacian (Pi.basisFun ℝ (Fin p))
        (Pi.basisFun ℝ (Fin p)), Matrix.toLin_eq_toLin']
    rw [← hreq, hker, Module.finrank_pi, Fintype.card_fin] at hrk
    omega

/-- On `connectedLaplacianSet p` (`1 ≤ p`), the determinant-shifted objective
`regularizedObj p S rho L` agrees identically with the pseudo-determinant objective
`pseudoDetObj p S rho L` (`\eqref{pseudoL}`,
`paper_AISTATS2024_CameraReady_476.tex:224, 756`). -/
theorem regularizedObj_eq_pseudoDetObj {p : ℕ} (hp : 1 ≤ p) (S : Matrix (Fin p) (Fin p) ℝ)
    (rho : Matrix (Fin p) (Fin p) ℝ → ℝ) {L : Matrix (Fin p) (Fin p) ℝ}
    (hL : L ∈ connectedLaplacianSet p) :
    regularizedObj p S rho L = pseudoDetObj p S rho L := by
  rw [regularizedObj_def, pseudoDetObj_def, det_add_Jmat_eq_pseudoDet hp hL]

/-- Specialization of `regularizedObj_eq_pseudoDetObj` to the MCP penalty `mcpMatrixPenalty γ lam`.
-/
theorem mcpObj_eq_pseudoDetObj {p : ℕ} (hp : 1 ≤ p) (S : Matrix (Fin p) (Fin p) ℝ) (γ lam : ℝ)
    {L : Matrix (Fin p) (Fin p) ℝ} (hL : L ∈ connectedLaplacianSet p) :
    mcpObj p S γ lam L = pseudoDetObj p S (mcpMatrixPenalty γ lam) L :=
  regularizedObj_eq_pseudoDetObj hp S (mcpMatrixPenalty γ lam) hL

end ObjectiveAndWitness

/-! ### 4. Theorem 1: Equivalence of Optimization Problems `\eqref{minimization_problem_3}` and
`\eqref{minimization problem 4}` -/

section MainTheorem1

/-- **Theorem 1 (finite positive-definite form,
`paper_AISTATS2024_CameraReady_476.tex:235-256`)**: for `1 ≤ p`, minimizing `regularizedObj p S rho`
over `{L ∈ feasibleLaplacianSet p | (L + Jmat p).PosDef}` is equivalent to minimizing
`pseudoDetObj p S rho` over `connectedLaplacianSet p`. -/
theorem theorem1_finite_minimizer_iff {p : ℕ} (hp : 1 ≤ p) (S : Matrix (Fin p) (Fin p) ℝ)
    (rho : Matrix (Fin p) (Fin p) ℝ → ℝ) (L : Matrix (Fin p) (Fin p) ℝ) :
    (L ∈ feasibleLaplacianSet p ∧ (L + Jmat p).PosDef ∧
      ∀ L' ∈ feasibleLaplacianSet p, (L' + Jmat p).PosDef →
        regularizedObj p S rho L ≤ regularizedObj p S rho L') ↔
    (L ∈ connectedLaplacianSet p ∧
      ∀ L' ∈ connectedLaplacianSet p, pseudoDetObj p S rho L ≤ pseudoDetObj p S rho L') := by
  refine ⟨fun ⟨hL_feas, hL_pd, hmin⟩ ↦ ?_, fun ⟨hL_conn, hmin⟩ ↦ ?_⟩
  · have hL_conn : L ∈ connectedLaplacianSet p :=
      (posDef_add_Jmat_iff_mem_connected hp hL_feas).mp hL_pd
    refine ⟨hL_conn, fun L' hL'_conn ↦ ?_⟩
    have hL'_feas : L' ∈ feasibleLaplacianSet p :=
      connectedLaplacianSet_subset_feasibleLaplacianSet p hL'_conn
    have hL'_pd : (L' + Jmat p).PosDef :=
      (posDef_add_Jmat_iff_mem_connected hp hL'_feas).mpr hL'_conn
    rw [← regularizedObj_eq_pseudoDetObj hp S rho hL_conn,
      ← regularizedObj_eq_pseudoDetObj hp S rho hL'_conn]
    exact hmin L' hL'_feas hL'_pd
  · have hL_feas : L ∈ feasibleLaplacianSet p :=
      connectedLaplacianSet_subset_feasibleLaplacianSet p hL_conn
    have hL_pd : (L + Jmat p).PosDef :=
      (posDef_add_Jmat_iff_mem_connected hp hL_feas).mpr hL_conn
    refine ⟨hL_feas, hL_pd, fun L' hL'_feas hL'_pd ↦ ?_⟩
    have hL'_conn : L' ∈ connectedLaplacianSet p :=
      (posDef_add_Jmat_iff_mem_connected hp hL'_feas).mp hL'_pd
    rw [regularizedObj_eq_pseudoDetObj hp S rho hL_conn,
      regularizedObj_eq_pseudoDetObj hp S rho hL'_conn]
    exact hmin L' hL'_conn

/-- **Theorem 1 (`\label{Th1}`, `paper_AISTATS2024_CameraReady_476.tex:235-256, 735-775`)**: for
`2 ≤ p`, minimizing the extended-real barrier objective `regularizedObjEReal p S rho` (`⊤` when
`L + Jmat p` is singular) over `feasibleLaplacianSet p` (`\eqref{minimization problem 4}`) is
equivalent to minimizing `pseudoDetObj p S rho` over `connectedLaplacianSet p`
(`\eqref{minimization_problem_3}`). -/
theorem theorem1_minimizer_iff {p : ℕ} (hp : 2 ≤ p) (S : Matrix (Fin p) (Fin p) ℝ)
    (rho : Matrix (Fin p) (Fin p) ℝ → ℝ) (L : Matrix (Fin p) (Fin p) ℝ) :
    (L ∈ feasibleLaplacianSet p ∧
      ∀ L' ∈ feasibleLaplacianSet p,
        regularizedObjEReal p S rho L ≤ regularizedObjEReal p S rho L') ↔
    (L ∈ connectedLaplacianSet p ∧
      ∀ L' ∈ connectedLaplacianSet p, pseudoDetObj p S rho L ≤ pseudoDetObj p S rho L') := by
  have hp1 : 1 ≤ p := by omega
  have hL₀_conn : completeGraphLaplacian p ∈ connectedLaplacianSet p :=
    completeGraphLaplacian_mem_connectedLaplacianSet hp
  have hL₀_feas : completeGraphLaplacian p ∈ feasibleLaplacianSet p :=
    connectedLaplacianSet_subset_feasibleLaplacianSet p hL₀_conn
  have hL₀_pd : (completeGraphLaplacian p + Jmat p).PosDef :=
    (posDef_add_Jmat_iff_mem_connected hp1 hL₀_feas).mpr hL₀_conn
  refine ⟨fun ⟨hL_feas, hmin⟩ ↦ ?_, fun ⟨hL_conn, hmin⟩ ↦ ?_⟩
  · have hL_pd : (L + Jmat p).PosDef := by
      by_contra hnpd
      have hbound := hmin (completeGraphLaplacian p) hL₀_feas
      rw [regularizedObjEReal_of_not_posDef S rho hnpd,
        regularizedObjEReal_of_posDef S rho hL₀_pd] at hbound
      exact absurd (le_antisymm le_top hbound) (EReal.coe_ne_top _)
    have hL_conn : L ∈ connectedLaplacianSet p :=
      (posDef_add_Jmat_iff_mem_connected hp1 hL_feas).mp hL_pd
    refine ⟨hL_conn, fun L' hL'_conn ↦ ?_⟩
    have hL'_feas : L' ∈ feasibleLaplacianSet p :=
      connectedLaplacianSet_subset_feasibleLaplacianSet p hL'_conn
    have hL'_pd : (L' + Jmat p).PosDef :=
      (posDef_add_Jmat_iff_mem_connected hp1 hL'_feas).mpr hL'_conn
    have hle := hmin L' hL'_feas
    rw [regularizedObjEReal_of_posDef S rho hL_pd, regularizedObjEReal_of_posDef S rho hL'_pd,
      EReal.coe_le_coe_iff, regularizedObj_eq_pseudoDetObj hp1 S rho hL_conn,
      regularizedObj_eq_pseudoDetObj hp1 S rho hL'_conn] at hle
    exact hle
  · have hL_feas : L ∈ feasibleLaplacianSet p :=
      connectedLaplacianSet_subset_feasibleLaplacianSet p hL_conn
    have hL_pd : (L + Jmat p).PosDef :=
      (posDef_add_Jmat_iff_mem_connected hp1 hL_feas).mpr hL_conn
    refine ⟨hL_feas, fun L' hL'_feas ↦ ?_⟩
    by_cases hL'_pd : (L' + Jmat p).PosDef
    · have hL'_conn : L' ∈ connectedLaplacianSet p :=
        (posDef_add_Jmat_iff_mem_connected hp1 hL'_feas).mp hL'_pd
      rw [regularizedObjEReal_of_posDef S rho hL_pd, regularizedObjEReal_of_posDef S rho hL'_pd,
        EReal.coe_le_coe_iff, regularizedObj_eq_pseudoDetObj hp1 S rho hL_conn,
        regularizedObj_eq_pseudoDetObj hp1 S rho hL'_conn]
      exact hmin L' hL'_conn
    · rw [regularizedObjEReal_of_not_posDef S rho hL'_pd]
      exact le_top

/-- **Theorem 1 specialized to the unregularized constrained MLE (`\label{Th1}` + `\eqref{ML}`)**:
for `2 ≤ p`, minimizing the extended-real barrier Gaussian negative log-likelihood
`regularizedObjEReal p S (fun _ ↦ 0)` over `feasibleLaplacianSet p` is equivalent to minimizing
`pseudoDetObj p S (fun _ ↦ 0)` over `connectedLaplacianSet p`. -/
theorem theorem1_mle_minimizer_iff {p : ℕ} (hp : 2 ≤ p) (S : Matrix (Fin p) (Fin p) ℝ)
    (L : Matrix (Fin p) (Fin p) ℝ) :
    (L ∈ feasibleLaplacianSet p ∧
      ∀ L' ∈ feasibleLaplacianSet p,
        regularizedObjEReal p S (fun _ ↦ 0) L ≤ regularizedObjEReal p S (fun _ ↦ 0) L') ↔
    (L ∈ connectedLaplacianSet p ∧
      ∀ L' ∈ connectedLaplacianSet p,
        pseudoDetObj p S (fun _ ↦ 0) L ≤ pseudoDetObj p S (fun _ ↦ 0) L') :=
  theorem1_minimizer_iff hp S (fun _ ↦ 0) L

/-- **Theorem 1 specialized to the MCP penalty
(`\label{Th1}` + `\eqref{minimization problem final}`)**: for `2 ≤ p`, minimizing
`mcpObjEReal p S γ lam` over `feasibleLaplacianSet p` is equivalent to minimizing
`pseudoDetObj p S (mcpMatrixPenalty γ lam)` over `connectedLaplacianSet p`. -/
theorem theorem1_mcp_minimizer_iff {p : ℕ} (hp : 2 ≤ p) (S : Matrix (Fin p) (Fin p) ℝ)
    (γ lam : ℝ) (L : Matrix (Fin p) (Fin p) ℝ) :
    (L ∈ feasibleLaplacianSet p ∧
      ∀ L' ∈ feasibleLaplacianSet p,
        mcpObjEReal p S γ lam L ≤ mcpObjEReal p S γ lam L') ↔
    (L ∈ connectedLaplacianSet p ∧
      ∀ L' ∈ connectedLaplacianSet p,
        pseudoDetObj p S (mcpMatrixPenalty γ lam) L ≤
          pseudoDetObj p S (mcpMatrixPenalty γ lam) L') := by
  simpa only [mcpObjEReal_def] using theorem1_minimizer_iff hp S (mcpMatrixPenalty γ lam) L

end MainTheorem1

end Papers.arxiv_2302_06434
