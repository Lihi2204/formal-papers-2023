module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yutian Tao, Eftychios Sifakis, "A Symmetric
   Multigrid-Preconditioned Krylov Subspace Solver for Stokes Equations", arXiv:2312.10615,
   https://arxiv.org/abs/2312.10615, DOI: https://doi.org/10.1016/j.camwa.2024.08.018. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_10615.MultigridPreconditioner
import Mathlib.Tactic.NormNum

/-!
# Concrete Counterexamples for Source Typographical Discrepancies

This module provides explicit finite-dimensional matrix counterexamples illustrating the five
minor typographical discrepancies in `MGPSQMR.tex`
(`arXiv:2312.10615`) documented in `README.md#formalization-notes`.

## Main declarations

- `erratum1_rhs_vs_zero_init`: refutes `x^{(n)} = C *ᵥ 0` for `n = 1` on a `1 × 1` symmetric
  system (`\label{theorem1}`–`\label{theorem4}`).
- `erratum2_binomial_exponent`: refutes replacing `(-P * L) ^ j * P` by `(-P * L) ^ i * P` in the
  binomial expansion of `(1 - P * L) ^ i * P` (`\label{sec:pDGS}`–`\label{sec:pVDV}`).
- `erratum3_single_sweep_vanka_not_symm`: shows that omitting the intermediate state `x^{(k+1/2)}`
  in `\label{eq:SMV}` reduces to a single multiplicative Vanka sweep
  `multVankaSweepOp` that fails to be symmetric on a `2 × 2` SPD matrix.
- `erratum4_unmatched_boundary_sweeps_not_symm`: shows that omitting the matching post-smoothing
  Vanka step on `V₁` in `\label{sec:pVDV}` breaks symmetry of the composite smoother on a `2 × 2`
  symmetric block matrix, whereas `integratedSmoothOp` restores symmetry.
- `erratum5_dgs_lower_vs_upper_triangular`: shows that forward-order `dgsSweep`
  inverts the lower-triangular part of `L * M` rather than the upper-triangular
  part.

## Source correspondence

- `MGPSQMR.tex` (`arXiv:2312.10615`):
  - `\label{theorem1}`–`\label{theorem4}` (lines 705, 738, 755, 802): `erratum1_rhs_vs_zero_init`.
  - `\label{sec:pDGS}`–`\label{sec:pVDV}` (lines 731, 748, 788, 835, 868):
    `erratum2_binomial_exponent`.
  - `\label{eq:SMV}` (line 768): `erratum3_single_sweep_vanka_not_symm`.
  - `\label{sec:pVDV}` (lines 837, 846, 858, 868): `erratum4_unmatched_boundary_sweeps_not_symm`.
  - `\label{sec:smoother}` (line 363) vs. `\label{sec:pDGS}` (line 713):
    `erratum5_dgs_lower_vs_upper_triangular`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2312_10615

open scoped Matrix

/-- Counterexample to printing `x^{(n)} = C x^{(0)}` (with `x^{(0)} = 0`) instead of
`x^{(n)} = C b` in `\label{theorem1}`–`\label{theorem4}`: on `L = !![2]`, `P = !![1 / 2]`,
and `b = ![4]`, one step from `0` yields `![2]`, whereas `C *ᵥ 0 = 0`. -/
theorem erratum1_rhs_vs_zero_init :
    let L : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![2]]
    let P : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1 / 2]]
    let b : Fin 1 → ℝ := ![4]
    let C := neumannPrecondOp P L 1
    affineIter (1 - P * L) (P *ᵥ b) 0 1 = C *ᵥ b ∧
      affineIter (1 - P * L) (P *ᵥ b) 0 1 ≠ C *ᵥ 0 := by
  intro L P b C
  have h1 : affineIter (1 - P * L) (P *ᵥ b) 0 1 = C *ᵥ b :=
    affineIter_residualStep_zero_init L P b 1
  refine ⟨h1, ?_⟩
  rw [h1, Matrix.mulVec_zero]
  intro heq
  have h0 := congr_fun heq 0
  simp [C, neumannPrecondOp_apply, L, P, b] at h0

/-- Counterexample to printing `(-P L)^i P` instead of `(-P L)^j P` inside the binomial sum
`∑ j ∈ range (i + 1), choose i j • (-P L)^j P` in `\label{sec:pDGS}`–`\label{sec:pVDV}`:
for `i = 1`, `L = !![1]`, and `P = !![2]`, `(1 - P * L)^1 * P = !![-2]`, whereas summing
`(-P * L)^1 * P` twice gives `!![-4]`. -/
theorem erratum2_binomial_exponent :
    let L : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
    let P : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![2]]
    (1 - P * L) ^ 1 * P ≠
      ∑ j ∈ Finset.range 2, (Nat.choose 1 j : ℝ) • ((-(P * L)) ^ 1 * P) := by
  intro L P heq
  have h00 := congr_fun (congr_fun heq 0) 0
  simp [Finset.sum_range_succ, Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply,
    L, P] at h00
  norm_num at h00

/-- Counterexample to replacing `x^{(k+1/2)}` by `x^{(k)}` in the second half-step of
`\label{eq:SMV}` (line 768): a single reverse multiplicative Vanka sweep on the `2 × 2` SPD
matrix `L = !![2, 1; 1, 2]` with coordinate selectors `C₁ = !![1, 0]` and `C₂ = !![0, 1]`
produces `multVankaSweepOp L [K₂, K₁]`, whose `(0, 1)` entry is `-1 / 4` while its `(1, 0)`
entry is `0`. -/
theorem erratum3_single_sweep_vanka_not_symm :
    let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
    let K₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 2, 0], ![0, 0]]
    let K₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![0, 1 / 2]]
    L.IsSymm ∧ K₁.IsSymm ∧ K₂.IsSymm ∧ ¬ (multVankaSweepOp L [K₂, K₁]).IsSymm := by
  intro L K₁ K₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [L]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [K₁]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [K₂]
  · intro hsym
    have h01 := congr_fun (congr_fun hsym.eq 0) 1
    simp [multVankaSweepOp_cons, multVankaSweepOp_nil, symmetrizedOperator_apply,
      L, K₁, K₂] at h01

/-- Counterexample showing why matching pre- and post-smoothing Vanka steps on `V₁` are required
in `\label{alg:smoothing}` and `\label{sec:pVDV}`: on `L = !![2, 1; 1, 2]` (`I₁ = I₂ = Fin 1`),
applying `blockSmooth1` (`P₁ = !![1 / 4]`, `n₁ = 1`) followed by `blockSmooth2` (`P₂ = !![1 / 4]`,
`n₂ = 1`) without the second `blockSmooth1` pass yields a non-symmetric operator, whereas
`integratedSmoothOp` is symmetric. -/
theorem erratum4_unmatched_boundary_sweeps_not_symm :
    let L₁₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![2]]
    let L₁₂ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
    let L₂₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
    let L₂₂ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![2]]
    let P₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1 / 4]]
    let P₂ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1 / 4]]
    let b : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim ![1] ![0]
    (blockSmooth2 L₂₁ L₂₂ P₂ 1 b (blockSmooth1 L₁₁ L₁₂ P₁ 1 b 0)) (.inr 0) ≠
      (blockSmooth2 L₂₁ L₂₂ P₂ 1 (Sum.elim ![0] ![1])
        (blockSmooth1 L₁₁ L₁₂ P₁ 1 (Sum.elim ![0] ![1]) 0)) (.inl 0) ∧
    (integratedSmoothOp L₁₁ L₁₂ L₂₁ L₂₂ P₁ 1 P₂ 1).IsSymm := by
  intro L₁₁ L₁₂ L₂₁ L₂₂ P₁ P₂ b
  refine ⟨?_, ?_⟩
  · simp [b, affineIter_succ, Matrix.mulVec_zero, dotProduct, L₁₁, L₁₂, L₂₁, L₂₂, P₁, P₂]
  · refine isSymm_integratedSmoothOp ?_ ?_ 1 ?_ 1
    · ext i j
      rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
        simp [L₁₁, L₁₂, L₂₁, L₂₂]
    · ext i j; fin_cases i; fin_cases j; simp [P₁]
    · ext i j; fin_cases i; fin_cases j; simp [P₂]

/-- Counterexample clarifying line 363 vs. line 713: on `L = !![2, 0; 1, 2]`
and `M = 1`, forward sweep `dgsSweep` solves with the lower-triangular matrix `L` rather than
its upper-triangular part `!![2, 0; 0, 2]`. -/
theorem erratum5_dgs_lower_vs_upper_triangular :
    let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![1, 2]]
    let M : Matrix (Fin 2) (Fin 2) ℝ := 1
    let d : Fin 2 → ℝ := fun j ↦ (L * M) j j
    let b : Fin 2 → ℝ := ![1, 1]
    dgsSweep L M d b 0 1 = (1 / 4 : ℝ) ∧ dgsSweep L M d b 0 1 ≠ (1 / 2 : ℝ) := by
  intro L M d b
  have hval : dgsSweep L M d b 0 1 = (1 / 4 : ℝ) := by
    simp [dgsSweep_apply, List.finRange, dgsPointUpdate_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, d, L, M, b]
    norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

end Papers.arxiv_2312_10615
