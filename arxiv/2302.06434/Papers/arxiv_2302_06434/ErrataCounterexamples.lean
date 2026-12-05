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

public import Papers.arxiv_2302_06434.ConvergenceBounds
public import Papers.arxiv_2302_06434.FixedPoint

import PaperLib.Analysis.Matrix.HermitianInverse
import PaperLib.LinearAlgebra.Matrix.DiagDominant
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Source Discrepancy Counterexamples (`arXiv:2302.06434v3`)

Self-contained two-dimensional (`p = 2`) counterexamples on canonical Laplacian cones demonstrating
five mathematical discrepancies in Appendix D of Medvedovsky–Treister–Routtenberg
(`arXiv:2302.06434v3`).

## Main declarations

- `erratum1_thm2_missing_curvature_lower_bound`: failure of backtracking linesearch (`\forall
  \alpha > 0`, strict increase in `F`) when `0 < \lambda_{\min}^M \le \gamma^{-1}` (omitted
  hypothesis `\gamma^{-1} < \lambda_{\min}^M` in `\begin{theorem}\label{Thm2}`,
  `paper_AISTATS2024_CameraReady_476.tex:387-389, 1161-1162`).
- `erratum2_lemma2_stationary_not_minimizer`: a fixed point `\Delta^{(t)} = 0` of
  `\eqref{eq:minimization problem G}` is KKT stationary (`StationaryPoint`), not a local or
  global minimizer of the nonconvex MCP objective (`\label{lem:fixed_point}`,
  `paper_AISTATS2024_CameraReady_476.tex:1039-1053`).
- `erratum3_sub_zero_F_sign_and_coupling`: sign reversal `L_{ij} \ge 0` and omitted adjoint
  coupling `\mathcal{P}^*` in `\eqref{eq:sub_zero_F}`
  (`paper_AISTATS2024_CameraReady_476.tex:975-982`).
- `erratum4_lemma4_negative_semidefinite_M`: unboundedness below of `\eqref{eq:minimization
  problem G}` under `\lambda_{\max}^M I \preceq M^{(t)} \preceq \lambda_{\min}^M I \preceq 0`
  (`\label{lem:subseries}`, `paper_AISTATS2024_CameraReady_476.tex:1150-1152`).
- `erratum5_lemma1_noncompact_when_S_zero`: non-compactness of the sublevel set `\mathcal{R}`
  when `\eqref{eq:assumption}` (`[\mathcal{P}^*(S)]_k > 0`) is omitted (`\label{lem:bounds}`,
  `paper_AISTATS2024_CameraReady_476.tex:997-1032`).

## Source correspondence

Corresponds to Theorem 2 (`\label{Thm2}`, lines 387–390, 1161–1166) and Appendix D
(lines 975–1166) of `paper_AISTATS2024_CameraReady_476.tex`
(`arXiv:2302.06434v3`).

## Formalization notes

Each theorem in this module provides a compiling counterexample witness for the corresponding
item in `## Formalization Notes` in `Papers/arxiv_2302_06434/README.md`.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_06434

open scoped Matrix BigOperators Kronecker

/-! ### 1. Exact `2 × 2` Laplacian Parameterization Helpers -/

section TwoByTwoHelpers

private def lap2 (w : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  laplacianParam 2 (fun _ ↦ w)

private lemma lap2_entries (w : ℝ) :
    lap2 w 0 0 = w ∧ lap2 w 0 1 = -w ∧ lap2 w 1 0 = -w ∧ lap2 w 1 1 = w := by
  have h10 : (0 : Fin 2) < 1 := Nat.zero_lt_one
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lap2, laplacianParam_diag, Fin.sum_univ_two]
    simp [h10]
  · rw [lap2, laplacianParam_apply_of_lt _ h10]
  · rw [lap2, laplacianParam_apply_of_gt _ h10]
  · rw [lap2, laplacianParam_diag, Fin.sum_univ_two]
    simp [h10]

private lemma lap2_mem_feasibleLaplacianSet {w : ℝ} (hw : 0 ≤ w) :
    lap2 w ∈ feasibleLaplacianSet 2 := by
  obtain ⟨h00, h01, h10, h11⟩ := lap2_entries w
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h00, h01, h10, h11]

private lemma exists_lap2_of_add_mem_feasible {c : ℝ} {Δ : Matrix (Fin 2) (Fin 2) ℝ}
    (hfeas : lap2 c + Δ ∈ feasibleLaplacianSet 2) :
    ∃ w : ℝ, 0 ≤ w ∧ Δ = lap2 (w - c) ∧ lap2 c + Δ = lap2 w := by
  set L := lap2 c + Δ
  have h01 : L 0 1 ≤ 0 := hfeas.2.1 0 1 Fin.zero_ne_one
  have hsym : L 1 0 = L 0 1 := (hfeas.1.apply 1 0).symm
  have hrow0 : L 0 0 + L 0 1 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hfeas.2.2 0
  have hrow1 : L 1 0 + L 1 1 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hfeas.2.2 1
  set w : ℝ := -L 0 1
  have hw : 0 ≤ w := neg_nonneg.mpr h01
  obtain ⟨hw00, hw01, hw10, hw11⟩ := lap2_entries w
  have hL01 : L 0 1 = -w := by simp [w]
  have hL10 : L 1 0 = -w := by rw [hsym]; simp [w]
  have hL00 : L 0 0 = w := by linarith
  have hL11 : L 1 1 = w := by linarith
  have hLw : L = lap2 w := by
    refine Matrix.ext (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
      Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩)
    · exact hL00.trans hw00.symm
    · exact hL01.trans hw01.symm
    · exact hL10.trans hw10.symm
    · exact hL11.trans hw11.symm
  obtain ⟨_, _, _, _⟩ := lap2_entries c
  obtain ⟨hd00, hd01, hd10, hd11⟩ := lap2_entries (w - c)
  have hΔ00 : Δ 0 0 = w - c := by
    have h := congr_fun (congr_fun hLw 0) 0
    simp only [L, Matrix.add_apply] at h
    linarith
  have hΔ01 : Δ 0 1 = -(w - c) := by
    have h := congr_fun (congr_fun hLw 0) 1
    simp only [L, Matrix.add_apply] at h
    linarith
  have hΔ10 : Δ 1 0 = -(w - c) := by
    have h := congr_fun (congr_fun hLw 1) 0
    simp only [L, Matrix.add_apply] at h
    linarith
  have hΔ11 : Δ 1 1 = w - c := by
    have h := congr_fun (congr_fun hLw 1) 1
    simp only [L, Matrix.add_apply] at h
    linarith
  have hΔ : Δ = lap2 (w - c) := by
    refine Matrix.ext (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
      Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩)
    · exact hΔ00.trans hd00.symm
    · exact hΔ01.trans hd01.symm
    · exact hΔ10.trans hd10.symm
    · exact hΔ11.trans hd11.symm
  exact ⟨w, hw, hΔ, hLw⟩

private lemma lap2_add_Jmat_posDef {w : ℝ} (hw : 0 < w) :
    (lap2 w + Jmat 2).PosDef := by
  obtain ⟨h00, h01, h10, h11⟩ := lap2_entries w
  have hH : (lap2 w + Jmat 2).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    refine Matrix.ext (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
      Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩) <;> simp [h00, h01, h10, h11]
  have hdiag : ∀ i : Fin 2, 0 ≤ RCLike.re ((lap2 w + Jmat 2) i i) := by
    intro i
    fin_cases i <;> simp [h00, h11] <;> linarith
  have hdom : (lap2 w + Jmat 2).IsStrictlyRowDiagDominant := by
    rw [Matrix.isStrictlyRowDiagDominant_iff, Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · rw [Matrix.offDiagRowSum_def]
      have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
      rw [herase, Finset.sum_singleton]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, Matrix.add_apply, Matrix.add_apply,
        Jmat_apply, Jmat_apply, Nat.cast_ofNat, h01, h00]
      rw [abs_of_pos (by linarith : 0 < w + (2 : ℝ)⁻¹), abs_lt]
      constructor <;> linarith
    · rw [Matrix.offDiagRowSum_def]
      have herase : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
      rw [herase, Finset.sum_singleton]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, Matrix.add_apply, Matrix.add_apply,
        Jmat_apply, Jmat_apply, Nat.cast_ofNat, h10, h11]
      rw [abs_of_pos (by linarith : 0 < w + (2 : ℝ)⁻¹), abs_lt]
      constructor <;> linarith
  exact hH.posDef_of_isStrictlyRowDiagDominant hdiag hdom

private lemma lap2_mem_connectedLaplacianSet {w : ℝ} (hw : 0 < w) :
    lap2 w ∈ connectedLaplacianSet 2 :=
  (posDef_add_Jmat_iff_mem_connected (by omega) (lap2_mem_feasibleLaplacianSet hw.le)).mp
    (lap2_add_Jmat_posDef hw)

private lemma lap2_add_Jmat_det (w : ℝ) :
    (lap2 w + Jmat 2).det = 2 * w := by
  obtain ⟨h00, h01, h10, h11⟩ := lap2_entries w
  rw [Matrix.det_fin_two]
  simp only [Matrix.add_apply, Jmat_apply, Nat.cast_ofNat, h00, h01, h10, h11]
  ring

private lemma lap2_add_Jmat_inv {w : ℝ} (hw : w ≠ 0) :
    (lap2 w + Jmat 2)⁻¹ =
      Matrix.of ![![1 / 2 + (4 * w)⁻¹, 1 / 2 - (4 * w)⁻¹],
        ![1 / 2 - (4 * w)⁻¹, 1 / 2 + (4 * w)⁻¹]] := by
  obtain ⟨h00, h01, h10, h11⟩ := lap2_entries w
  refine Matrix.inv_eq_right_inv ?_
  refine Matrix.ext (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
    Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩) <;>
    simp only [Matrix.mul_apply, Matrix.add_apply, Jmat_apply, Nat.cast_ofNat,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply,
      Fin.sum_univ_two]
  · rw [h00, h01]; norm_num; field_simp [hw]; ring
  · rw [h00, h01]; simp; field_simp [hw]; ring
  · rw [h10, h11]; simp; field_simp [hw]; ring
  · rw [h10, h11]; norm_num; field_simp [hw]; ring

private lemma mcpMatrixPenalty_lap2 {γ lam w : ℝ} :
    mcpMatrixPenalty (n := Fin 2) γ lam (lap2 w) = 2 * mcpScalar γ lam w := by
  obtain ⟨_, h01, h10, _⟩ := lap2_entries w
  rw [mcpMatrixPenalty_def]
  simp_rw [Fin.sum_univ_two]
  simp [h01, h10]
  ring

private lemma lap2_trace_mul_smul_one (d s : ℝ) :
    ((lap2 d) * (s • (1 : Matrix (Fin 2) (Fin 2) ℝ))).trace = 2 * s * d := by
  obtain ⟨h00, _, _, h11⟩ := lap2_entries d
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two]
  have h01' : ¬ ((0 : Fin 2) = 1) := by decide
  have h10' : ¬ ((1 : Fin 2) = 0) := by decide
  simp only [↓reduceIte, h01', h10', mul_zero, add_zero, zero_add, mul_one, h00, h11]
  ring

private lemma lap2_trace_mul_inv_add_Jmat {c : ℝ} (hc : c ≠ 0) (d : ℝ) :
    ((lap2 d) * (lap2 c + Jmat 2)⁻¹).trace = d / c := by
  obtain ⟨h00, h01, h10, h11⟩ := lap2_entries d
  rw [lap2_add_Jmat_inv hc]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, h00, h01, h10, h11]
  field_simp [hc]
  ring

private lemma lap2_quad_smul_one (m d : ℝ) :
    (1 / 2 : ℝ) *
        ((lap2 d).vec ⬝ᵥ (m • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)) *ᵥ
          (lap2 d).vec) = 2 * m * d ^ 2 := by
  obtain ⟨h00, h01, h10, h11⟩ := lap2_entries d
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.vec,
    h00, h01, h10, h11]
  ring

private lemma laplacianParamAdjoint_two_smul_one (s : ℝ) :
    laplacianParamAdjoint 2 (s • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 = 2 * s := by
  have hne : ((lowerTriEquiv 2).symm 0).1.1 ≠ ((lowerTriEquiv 2).symm 0).1.2 :=
    ((lowerTriEquiv 2).symm 0).2.ne'
  rw [map_smul, Pi.smul_apply, smul_eq_mul, laplacianParamAdjoint_apply]
  simp only [Matrix.one_apply, ↓reduceIte, hne, hne.symm, sub_zero]
  ring

end TwoByTwoHelpers

/-! ### 2. Erratum 1: Theorem 2 Requires `\gamma^{-1} < \lambda_{\min}^M` -/

section Erratum1

private lemma hasDerivAt_log_two_mul {w : ℝ} (hw : 0 < w) :
    HasDerivAt (fun t : ℝ ↦ Real.log (2 * t)) w⁻¹ w := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 w := by
    simpa using (hasDerivAt_id w).const_mul (2 : ℝ)
  have h2 := h1.log (by linarith)
  refine h2.congr_deriv ?_
  field_simp [hw.ne']

/-- Counterexample showing that without `\gamma^{-1} < \lambda_{\min}^M` (in
`arXiv:2302.06434v3`, `paper_AISTATS2024_CameraReady_476.tex:390` adds `\lambda_{\min}^M >
\gamma^{-1}` in the prose following Theorem 2, while `\begin{theorem}\label{Thm2}` at lines
387–389 and 1161–1162 still omits it), a positive-definite quadratic approximation
`M = \frac{1}{8} I` with `\gamma = 1`, `\lambda = 1` at a non-stationary `L_0 \in \mathcal{L}`
(`[\mathcal{P}^*(S)]_0 > 0`) produces a unique nonzero subproblem minimizer `\Delta^*` at which
**every** step size `\alpha > 0` (including arbitrarily small backtracking step sizes) strictly
increases `F`. -/
theorem erratum1_thm2_missing_curvature_lower_bound :
    let S : Matrix (Fin 2) (Fin 2) ℝ := ((1 / 2 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
      ((1 / 8 : ℝ)) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
    let L₀ : Matrix (Fin 2) (Fin 2) ℝ := laplacianParam 2 (fun _ ↦ 11 / 20)
    let Δstar : Matrix (Fin 2) (Fin 2) ℝ := laplacianParam 2 (fun _ ↦ 18 / 11)
    (∀ k : Fin 1, 0 < laplacianParamAdjoint 2 S k) ∧
      (((1 / 8 : ℝ)) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)).PosDef ∧
      (M - ((1 / 8 : ℝ)) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)).PosSemidef ∧
      (((1 / 8 : ℝ)) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) - M).PosSemidef ∧
      L₀ ∈ connectedLaplacianSet 2 ∧
      ¬ StationaryPoint 2 S 1 1 L₀ ∧
      Δstar ≠ 0 ∧
      L₀ + Δstar ∈ feasibleLaplacianSet 2 ∧
      (∀ Δ : Matrix (Fin 2) (Fin 2) ℝ, L₀ + Δ ∈ feasibleLaplacianSet 2 →
        proxSubproblemObj 2 S L₀ M 1 1 Δstar ≤ proxSubproblemObj 2 S L₀ M 1 1 Δ ∧
          (proxSubproblemObj 2 S L₀ M 1 1 Δ = proxSubproblemObj 2 S L₀ M 1 1 Δstar →
            Δ = Δstar)) ∧
      (∀ α : ℝ, 0 < α →
        mcpObjEReal 2 S 1 1 L₀ < mcpObjEReal 2 S 1 1 (L₀ + α • Δstar)) := by
  intro S M L₀ Δstar
  have hadj : ∀ k : Fin 1, 0 < laplacianParamAdjoint 2 S k := by
    intro k
    fin_cases k
    dsimp
    rw [laplacianParamAdjoint_two_smul_one]
    norm_num
  have hMpd : (((1 / 8 : ℝ)) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by norm_num)
  have hL₀conn : L₀ ∈ connectedLaplacianSet 2 := lap2_mem_connectedLaplacianSet (by norm_num)
  have hnot_stat : ¬ StationaryPoint 2 S 1 1 L₀ := by
    rintro ⟨_, _, g, hg, hstat⟩
    have h0_pair := (hstat 0)
    have hpair0 : ((lowerTriEquiv 2).symm 0).1 = (1, 0) := by
      rcases ((lowerTriEquiv 2).symm 0) with ⟨⟨a, b⟩, hab⟩
      fin_cases a <;> fin_cases b <;> simp at hab ⊢
    have hfst : ((lowerTriEquiv 2).symm 0).1.1 = 1 := congrArg Prod.fst hpair0
    have hsnd : ((lowerTriEquiv 2).symm 0).1.2 = 0 := congrArg Prod.snd hpair0
    have hL10 : L₀ 1 0 = -(11 / 20) := (lap2_entries (11 / 20)).2.2.1
    have hL10_neg : L₀ ((lowerTriEquiv 2).symm 0).1.1 ((lowerTriEquiv 2).symm 0).1.2 < 0 := by
      rw [hfst, hsnd, hL10]
      norm_num
    have hzero := h0_pair.2 hL10_neg
    have hg0 := hg 0
    rw [hfst, hsnd, hL10, neg_neg, mcpSubdiff_def] at hg0
    simp only [show (11 / 20 : ℝ) = 0 ↔ False by norm_num, ↓reduceIte,
      show |(11 / 20 : ℝ)| ≤ 1 * 1 by norm_num,
      show (0 : ℝ) < 11 / 20 ↔ True by norm_num, Set.mem_singleton_iff] at hg0
    have hinv0 : laplacianParamAdjoint 2 (L₀ + Jmat 2)⁻¹ 0 = 20 / 11 := by
      change laplacianParamAdjoint 2 (lap2 (11 / 20) + Jmat 2)⁻¹ 0 = 20 / 11
      rw [lap2_add_Jmat_inv (by norm_num), laplacianParamAdjoint_apply, hfst, hsnd]
      norm_num
    have hS0 : laplacianParamAdjoint 2 S 0 = 1 := by
      rw [laplacianParamAdjoint_two_smul_one]
      norm_num
    have hsub_adj :
        laplacianParamAdjoint 2 (S - (L₀ + Jmat 2)⁻¹) 0 =
          laplacianParamAdjoint 2 S 0 - laplacianParamAdjoint 2 (L₀ + Jmat 2)⁻¹ 0 := by
      rw [map_sub]
      rfl
    rw [hsub_adj, hS0, hinv0, hg0] at hzero
    norm_num at hzero
  have hΔne : Δstar ≠ 0 := by
    intro h0
    have hval : Δstar 0 0 = 0 := congr_fun (congr_fun h0 0) 0
    have h00 := (lap2_entries (18 / 11 : ℝ)).1
    change lap2 (18 / 11) 0 0 = 0 at hval
    linarith
  have hL₀Δ_eq : L₀ + Δstar = lap2 (481 / 220) := by
    change lap2 (11 / 20) + lap2 (18 / 11) = lap2 (481 / 220)
    simp only [lap2, ← map_add]
    congr 1
    ext k
    simp only [Pi.add_apply]
    norm_num
  have hL₀Δ_feas : L₀ + Δstar ∈ feasibleLaplacianSet 2 := by
    rw [hL₀Δ_eq]
    exact lap2_mem_feasibleLaplacianSet (by norm_num)
  have hG_formula : ∀ w : ℝ,
      proxSubproblemObj 2 S L₀ M 1 1 (lap2 (w - 11 / 20)) =
        smoothObj 2 S L₀ - (9 / 11 : ℝ) * (w - 11 / 20) + (1 / 4 : ℝ) * (w - 11 / 20) ^ 2 +
          2 * mcpScalar 1 1 w := by
    intro w
    rw [proxSubproblemObj_def, Matrix.mul_sub, Matrix.trace_sub]
    have htrS : ((lap2 (w - 11 / 20)) * S).trace = w - 11 / 20 := by
      rw [lap2_trace_mul_smul_one]; ring
    have htrQ : ((lap2 (w - 11 / 20)) * (L₀ + Jmat 2)⁻¹).trace =
        (20 / 11 : ℝ) * (w - 11 / 20) := by
      change ((lap2 (w - 11 / 20)) * (lap2 (11 / 20) + Jmat 2)⁻¹).trace = _
      rw [lap2_trace_mul_inv_add_Jmat (by norm_num)]
      ring
    have hquad : (1 / 2 : ℝ) * ((lap2 (w - 11 / 20)).vec ⬝ᵥ M *ᵥ (lap2 (w - 11 / 20)).vec) =
        (1 / 4 : ℝ) * (w - 11 / 20) ^ 2 := by
      rw [lap2_quad_smul_one]; ring
    have hadd : L₀ + lap2 (w - 11 / 20) = lap2 w := by
      change lap2 (11 / 20) + lap2 (w - 11 / 20) = lap2 w
      simp only [lap2, ← map_add]
      congr 1; ext k; simp
    rw [htrS, htrQ, hquad, hadd, mcpMatrixPenalty_lap2]
    ring
  have hG_star : proxSubproblemObj 2 S L₀ M 1 1 Δstar = smoothObj 2 S L₀ + 40 / 121 := by
    have h0 : Δstar = lap2 (481 / 220 - 11 / 20) := by
      change lap2 (18 / 11) = lap2 (481 / 220 - 11 / 20)
      ring_nf
    rw [h0, hG_formula (481 / 220), mcpScalar_of_gt (by norm_num)]
    ring
  refine ⟨hadj, hMpd, by rw [sub_self]; exact Matrix.PosSemidef.zero,
    by rw [sub_self]; exact Matrix.PosSemidef.zero,
    hL₀conn, hnot_stat, hΔne, hL₀Δ_feas, ?_, ?_⟩
  · intro Δ hΔ
    obtain ⟨w, hw, rfl, _⟩ := exists_lap2_of_add_mem_feasible hΔ
    rw [hG_formula w, hG_star]
    by_cases hw1 : w ≤ 1
    · have habs : |w| ≤ 1 * 1 := by rw [abs_of_nonneg hw]; linarith
      rw [mcpScalar_of_le habs, abs_of_nonneg hw]
      have hdiff : smoothObj 2 S L₀ - (9 / 11 : ℝ) * (w - 11 / 20) +
          (1 / 4 : ℝ) * (w - 11 / 20) ^ 2 + 2 * (1 * w - w ^ 2 / (2 * 1)) -
          (smoothObj 2 S L₀ + 40 / 121) =
          (3 / 4 : ℝ) * w * (1 - w) +
            (1 - w) * (37761 / 193600 : ℝ) + w * (68121 / 193600 : ℝ) := by ring
      have hpos : 0 < (3 / 4 : ℝ) * w * (1 - w) +
          (1 - w) * (37761 / 193600 : ℝ) + w * (68121 / 193600 : ℝ) := by
        nlinarith [mul_nonneg hw (sub_nonneg.mpr hw1)]
      refine ⟨by linarith, fun heq ↦ by exfalso; linarith⟩
    · push Not at hw1
      have habs : 1 * 1 < |w| := by rw [abs_of_nonneg hw]; linarith
      rw [mcpScalar_of_gt habs]
      have hsq : smoothObj 2 S L₀ - (9 / 11 : ℝ) * (w - 11 / 20) +
          (1 / 4 : ℝ) * (w - 11 / 20) ^ 2 + 2 * (1 / 2 * 1 * 1 ^ 2) -
          (smoothObj 2 S L₀ + 40 / 121) = (1 / 4 : ℝ) * (w - 481 / 220) ^ 2 := by ring
      refine ⟨by nlinarith [sq_nonneg (w - 481 / 220)], fun heq ↦ ?_⟩
      have hw_eq : w = 481 / 220 := by nlinarith [sq_nonneg (w - 481 / 220)]
      subst hw_eq
      change lap2 (481 / 220 - 11 / 20) = lap2 (18 / 11)
      ring_nf
  · intro α hα
    set wα : ℝ := 11 / 20 + α * (18 / 11)
    have hwα_gt : (11 / 20 : ℝ) < wα := by
      dsimp only [wα]
      nlinarith
    have hwα_pos : 0 < wα := by linarith
    have hL₀pd : (L₀ + Jmat 2).PosDef := lap2_add_Jmat_posDef (by norm_num)
    have hstep_eq : L₀ + α • Δstar = lap2 wα := by
      change lap2 (11 / 20) + α • lap2 (18 / 11) = lap2 wα
      simp only [lap2, ← map_smul, ← map_add]
      congr 1
    have hstep_pd : (L₀ + α • Δstar + Jmat 2).PosDef := by
      rw [hstep_eq]
      exact lap2_add_Jmat_posDef hwα_pos
    rw [mcpObjEReal_def, regularizedObjEReal_of_posDef S _ hL₀pd, mcpObjEReal_def,
      regularizedObjEReal_of_posDef S _ hstep_pd, EReal.coe_lt_coe_iff]
    have hF_eval : ∀ w : ℝ,
        mcpObj 2 S 1 1 (lap2 w) = w - Real.log (2 * w) + 2 * mcpScalar 1 1 w := by
      intro w
      rw [mcpObj_def, smoothObj_def, lap2_trace_mul_smul_one, lap2_add_Jmat_det,
        mcpMatrixPenalty_lap2]
      ring
    change mcpObj 2 S 1 1 (lap2 (11 / 20)) < mcpObj 2 S 1 1 (L₀ + α • Δstar)
    rw [hstep_eq, hF_eval (11 / 20), hF_eval wα]
    let f₁ : ℝ → ℝ := fun t ↦ 3 * t - t ^ 2 - Real.log (2 * t)
    let f₂ : ℝ → ℝ := fun t ↦ t + 1 - Real.log (2 * t)
    have hf₁_mono : StrictMonoOn f₁ (Set.Icc (11 / 20 : ℝ) 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
      · intro t ht
        refine Continuous.continuousWithinAt ?_ |>.sub ?_
        · fun_prop
        · exact ((Real.continuousAt_log (by simp; linarith [ht.1])).comp
            (continuous_const.mul continuous_id).continuousAt).continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have ht_pos : 0 < t := by linarith [ht.1]
        have hd1 : HasDerivAt (fun x : ℝ ↦ 3 * x - x ^ 2) (3 - 2 * t) t := by
          have hlin : HasDerivAt (fun x : ℝ ↦ 3 * x) 3 t := by
            simpa using (hasDerivAt_id t).const_mul (3 : ℝ)
          have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by
            simpa using hasDerivAt_pow 2 t
          exact hlin.sub hsq
        have hderiv : HasDerivAt f₁ (3 - 2 * t - t⁻¹) t := hd1.sub (hasDerivAt_log_two_mul ht_pos)
        rw [hderiv.deriv]
        have hpos_num : 0 < -(2 * t - 1) * (t - 1) := by nlinarith [ht.1, ht.2]
        have hid : 3 - 2 * t - t⁻¹ = (-(2 * t - 1) * (t - 1)) / t := by
          field_simp [ht_pos.ne']
          ring
        rw [hid]
        exact div_pos hpos_num ht_pos
    have hf₂_mono : StrictMonoOn f₂ (Set.Ici (1 : ℝ)) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici _) ?_ ?_
      · intro t ht
        have hlog : ContinuousAt (fun x : ℝ ↦ Real.log (2 * x)) t :=
          (Real.continuousAt_log (by simp; linarith [Set.mem_Ici.mp ht])).comp
            (continuous_const.mul continuous_id).continuousAt
        exact ((continuous_id.add continuous_const).continuousAt.sub hlog).continuousWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        have ht_pos : 0 < t := by linarith [Set.mem_Ioi.mp ht]
        have hd1 : HasDerivAt (fun x : ℝ ↦ x + 1) 1 t := (hasDerivAt_id t).add_const 1
        have hderiv : HasDerivAt f₂ (1 - t⁻¹) t := hd1.sub (hasDerivAt_log_two_mul ht_pos)
        rw [hderiv.deriv]
        have hid : 1 - t⁻¹ = (t - 1) / t := by
          field_simp [ht_pos.ne']
        rw [hid]
        exact div_pos (by linarith [Set.mem_Ioi.mp ht]) ht_pos
    have h_eq_f₁ : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        t - Real.log (2 * t) + 2 * mcpScalar 1 1 t = f₁ t := by
      intro t ht0 ht1
      rw [mcpScalar_of_le (by rw [abs_of_nonneg ht0]; linarith), abs_of_nonneg ht0]
      dsimp only [f₁]
      ring
    have h_eq_f₂ : ∀ t : ℝ, 1 < t →
        t - Real.log (2 * t) + 2 * mcpScalar 1 1 t = f₂ t := by
      intro t ht1
      rw [mcpScalar_of_gt (by rw [abs_of_pos (by linarith)]; linarith)]
      dsimp only [f₂]
      ring
    have hf₁_1_eq : f₁ 1 = f₂ 1 := by
      dsimp only [f₁, f₂]
      ring
    by_cases hwα1 : wα ≤ 1
    · rw [h_eq_f₁ (11 / 20) (by norm_num) (by norm_num), h_eq_f₁ wα hwα_pos.le hwα1]
      exact hf₁_mono ⟨by norm_num, by norm_num⟩ ⟨hwα_gt.le, hwα1⟩ hwα_gt
    · push Not at hwα1
      rw [h_eq_f₁ (11 / 20) (by norm_num) (by norm_num), h_eq_f₂ wα hwα1]
      have h1 : f₁ (11 / 20) < f₁ 1 :=
        hf₁_mono ⟨by norm_num, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
      have h2 : f₂ 1 < f₂ wα := hf₂_mono (by simp : (1 : ℝ) ∈ Set.Ici 1) hwα1.le hwα1
      linarith

end Erratum1

/-! ### 3. Erratum 2: Lemma 2 Fixed Point Is Stationary, Not a Minimizer -/

section Erratum2

private lemma log_two_gt_seventeen_div_thirtytwo : (17 / 32 : ℝ) < Real.log 2 := by
  rw [div_lt_iff₀ (by norm_num), mul_comm,
    show (32 : ℝ) = ((32 : ℕ) : ℝ) by norm_num, ← Real.log_pow]
  refine (Real.lt_log_iff_exp_lt (by norm_num)).mpr ?_
  have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  calc Real.exp 17 = (Real.exp 1) ^ 17 := by rw [← Real.exp_nat_mul]; norm_num
    _ < 3 ^ 17 := pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by norm_num)
    _ < (2 : ℝ) ^ 32 := by norm_num

/-- Counterexample to Lemma 2 (`\label{lem:fixed_point}`,
`paper_AISTATS2024_CameraReady_476.tex:1039-1053`): `\Delta = 0` is the unique global minimizer of
the proximal subproblem at `L_0 = \mathcal{P}(1)` and `L_0` is KKT stationary (`StationaryPoint`),
yet `L_0` is neither a global nor even a local minimizer of the nonconvex MCP objective `F`. -/
theorem erratum2_lemma2_stationary_not_minimizer :
    let S : Matrix (Fin 2) (Fin 2) ℝ := ((1 / 4 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
      (10 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
    let L₀ : Matrix (Fin 2) (Fin 2) ℝ := laplacianParam 2 (fun _ ↦ 1)
    let L₁ : Matrix (Fin 2) (Fin 2) ℝ := laplacianParam 2 (fun _ ↦ 2)
    L₀ ∈ connectedLaplacianSet 2 ∧
      L₁ ∈ connectedLaplacianSet 2 ∧
      (∀ Δ : Matrix (Fin 2) (Fin 2) ℝ, L₀ + Δ ∈ feasibleLaplacianSet 2 →
        proxSubproblemObj 2 S L₀ M (1 / 2) (9 / 4) 0 ≤
          proxSubproblemObj 2 S L₀ M (1 / 2) (9 / 4) Δ ∧
          (proxSubproblemObj 2 S L₀ M (1 / 2) (9 / 4) Δ =
            proxSubproblemObj 2 S L₀ M (1 / 2) (9 / 4) 0 → Δ = 0)) ∧
      StationaryPoint 2 S (1 / 2) (9 / 4) L₀ ∧
      mcpObj 2 S (1 / 2) (9 / 4) L₁ < mcpObj 2 S (1 / 2) (9 / 4) L₀ ∧
      (∀ t : ℝ, t ∈ Set.Ioc (0 : ℝ) (1 / 8) →
        laplacianParam 2 (fun _ ↦ 1 + t) ∈ connectedLaplacianSet 2 ∧
          mcpObj 2 S (1 / 2) (9 / 4) (laplacianParam 2 (fun _ ↦ 1 + t)) <
            mcpObj 2 S (1 / 2) (9 / 4) L₀) := by
  intro S M L₀ L₁
  have hL₀conn : L₀ ∈ connectedLaplacianSet 2 := lap2_mem_connectedLaplacianSet zero_lt_one
  have hL₁conn : L₁ ∈ connectedLaplacianSet 2 := lap2_mem_connectedLaplacianSet zero_lt_two
  have hL₀feas : L₀ ∈ feasibleLaplacianSet 2 :=
    connectedLaplacianSet_subset_feasibleLaplacianSet 2 hL₀conn
  have hL₀pd : (L₀ + Jmat 2).PosDef := lap2_add_Jmat_posDef zero_lt_one
  have hG_formula : ∀ w : ℝ,
      proxSubproblemObj 2 S L₀ M (1 / 2) (9 / 4) (lap2 (w - 1)) =
        smoothObj 2 S L₀ - (1 / 2 : ℝ) * (w - 1) + 20 * (w - 1) ^ 2 +
          2 * mcpScalar (1 / 2) (9 / 4) w := by
    intro w
    rw [proxSubproblemObj_def, Matrix.mul_sub, Matrix.trace_sub]
    have htrS : ((lap2 (w - 1)) * S).trace = (1 / 2 : ℝ) * (w - 1) := by
      rw [lap2_trace_mul_smul_one]; ring
    have htrQ : ((lap2 (w - 1)) * (L₀ + Jmat 2)⁻¹).trace = w - 1 := by
      change ((lap2 (w - 1)) * (lap2 1 + Jmat 2)⁻¹).trace = _
      rw [lap2_trace_mul_inv_add_Jmat one_ne_zero]; ring
    have hquad : (1 / 2 : ℝ) * ((lap2 (w - 1)).vec ⬝ᵥ M *ᵥ (lap2 (w - 1)).vec) =
        20 * (w - 1) ^ 2 := by
      rw [lap2_quad_smul_one]; ring
    have hadd : L₀ + lap2 (w - 1) = lap2 w := by
      change lap2 1 + lap2 (w - 1) = lap2 w
      simp only [lap2, ← map_add]
      congr 1; ext k; simp
    rw [htrS, htrQ, hquad, hadd, mcpMatrixPenalty_lap2]
    ring
  have hG_zero : proxSubproblemObj 2 S L₀ M (1 / 2) (9 / 4) 0 = smoothObj 2 S L₀ + 5 / 2 := by
    have h0 : (0 : Matrix (Fin 2) (Fin 2) ℝ) = lap2 (1 - 1) := by
      rw [sub_self, lap2]
      change 0 = laplacianParam 2 0
      exact (map_zero _).symm
    rw [h0, hG_formula 1, mcpScalar_of_le (by norm_num)]
    norm_num
  have hmin0 : ∀ Δ : Matrix (Fin 2) (Fin 2) ℝ, L₀ + Δ ∈ feasibleLaplacianSet 2 →
      proxSubproblemObj 2 S L₀ M (1 / 2) (9 / 4) 0 ≤
        proxSubproblemObj 2 S L₀ M (1 / 2) (9 / 4) Δ ∧
        (proxSubproblemObj 2 S L₀ M (1 / 2) (9 / 4) Δ =
          proxSubproblemObj 2 S L₀ M (1 / 2) (9 / 4) 0 → Δ = 0) := by
    intro Δ hΔ
    obtain ⟨w, hw, rfl, _⟩ := exists_lap2_of_add_mem_feasible hΔ
    rw [hG_formula w, hG_zero]
    by_cases hw98 : w ≤ 9 / 8
    · rw [mcpScalar_of_le (by rw [abs_of_nonneg hw]; linarith), abs_of_nonneg hw]
      have hdiff : smoothObj 2 S L₀ - (1 / 2 : ℝ) * (w - 1) + 20 * (w - 1) ^ 2 +
          2 * ((9 / 4 : ℝ) * w - w ^ 2 / (2 * (1 / 2))) - (smoothObj 2 S L₀ + 5 / 2) =
          18 * (w - 1) ^ 2 := by ring
      refine ⟨by nlinarith [sq_nonneg (w - 1)], fun heq ↦ ?_⟩
      have hw1 : w = 1 := by nlinarith [sq_nonneg (w - 1)]
      subst hw1
      rw [sub_self, lap2]
      change laplacianParam 2 0 = 0
      exact map_zero _
    · push Not at hw98
      rw [mcpScalar_of_gt (by rw [abs_of_nonneg hw]; linarith)]
      refine ⟨by nlinarith, fun heq ↦ by exfalso; nlinarith⟩
  have hstat : StationaryPoint 2 S (1 / 2) (9 / 4) L₀ :=
    lemma2_fixed_point_stationary hL₀feas hL₀pd (by norm_num) (by norm_num)
      fun Δ hΔ ↦ (hmin0 Δ hΔ).1
  have hF_L₀ : mcpObj 2 S (1 / 2) (9 / 4) L₀ = 3 - Real.log 2 := by
    rw [mcpObj_def, smoothObj_def]
    change (lap2 1 * S).trace - Real.log (lap2 1 + Jmat 2).det +
      mcpMatrixPenalty (1 / 2) (9 / 4) (lap2 1) = _
    rw [lap2_trace_mul_smul_one, lap2_add_Jmat_det, mcpMatrixPenalty_lap2,
      mcpScalar_of_le (by norm_num)]
    norm_num
    ring
  have hF_L₁ : mcpObj 2 S (1 / 2) (9 / 4) L₁ = 113 / 32 - 2 * Real.log 2 := by
    rw [mcpObj_def, smoothObj_def]
    change (lap2 2 * S).trace - Real.log (lap2 2 + Jmat 2).det +
      mcpMatrixPenalty (1 / 2) (9 / 4) (lap2 2) = _
    rw [lap2_trace_mul_smul_one, lap2_add_Jmat_det, mcpMatrixPenalty_lap2,
      mcpScalar_of_gt (by norm_num), show (2 * 2 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
    ring
  refine ⟨hL₀conn, hL₁conn, hmin0, hstat, ?_, ?_⟩
  · rw [hF_L₀, hF_L₁]
    linarith [log_two_gt_seventeen_div_thirtytwo]
  · intro t ht
    refine ⟨lap2_mem_connectedLaplacianSet (by linarith [ht.1]), ?_⟩
    rw [mcpObj_def, smoothObj_def]
    change (lap2 (1 + t) * S).trace - Real.log (lap2 (1 + t) + Jmat 2).det +
      mcpMatrixPenalty (1 / 2) (9 / 4) (lap2 (1 + t)) < _
    rw [lap2_trace_mul_smul_one, lap2_add_Jmat_det,
      mcpMatrixPenalty_lap2,
      mcpScalar_of_le (by rw [abs_of_pos (by linarith [ht.1])]; linarith [ht.2]),
      abs_of_pos (by linarith [ht.1]), hF_L₀]
    have hlog2 : Real.log (2 * (1 + t)) = Real.log 2 + Real.log (1 + t) :=
      Real.log_mul two_ne_zero (by linarith [ht.1])
    have hlog_lb : t - t ^ 2 ≤ Real.log (1 + t) := by
      have h1 := Real.one_sub_inv_le_log_of_pos (by linarith [ht.1] : 0 < 1 + t)
      have h2 : t - t ^ 2 ≤ 1 - (1 + t)⁻¹ := by
        rw [← sub_nonneg]
        have hid : (1 - (1 + t)⁻¹) - (t - t ^ 2) = t ^ 3 / (1 + t) := by
          field_simp [show 1 + t ≠ 0 by linarith [ht.1]]
          ring
        rw [hid]
        exact div_nonneg (pow_nonneg ht.1.le 3) (by linarith [ht.1])
      linarith
    rw [hlog2]
    nlinarith [ht.1, sq_pos_of_pos ht.1]

end Erratum2

/-! ### 4. Erratum 3: Sign Reversal and `\mathcal{P}^*` Coupling in `\eqref{eq:sub_zero_F}` -/

section Erratum3

/-- Counterexample to `\eqref{eq:sub_zero_F}` (`paper_AISTATS2024_CameraReady_476.tex:975-982`):
(1) the sign condition `L_{ij} \ge 0` is incompatible with `L \in \mathcal{L}` for every
connected `2 \times 2` Laplacian; (2) even after correcting `L_{ij} \le 0`, ignoring the diagonal
coupling `\mathcal{P}^*` violates KKT complementary slackness at the true stationary point
`L^* = \mathcal{P}(1/2)`. -/
theorem erratum3_sub_zero_F_sign_and_coupling :
    (∀ S : Matrix (Fin 2) (Fin 2) ℝ, ∀ L ∈ connectedLaplacianSet 2,
      ¬ paperSubZeroF 2 S 1 1 L) ∧
      (let S : Matrix (Fin 2) (Fin 2) ℝ := ((1 / 2 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
       let Lstar : Matrix (Fin 2) (Fin 2) ℝ := laplacianParam 2 (fun _ ↦ 1 / 2)
       Lstar ∈ connectedLaplacianSet 2 ∧
         StationaryPoint 2 S 1 1 Lstar ∧
         ¬ ∃ g ∈ mcpSubdiff 1 1 (Lstar 1 0), ∃ mu : ℝ,
           (S - (Lstar + Jmat 2)⁻¹) 1 0 + g + mu = 0 ∧ mu * Lstar 1 0 = 0) := by
  refine ⟨?_, ?_⟩
  · intro S L hL hsub
    have hle : L 0 1 ≤ 0 := hL.2.1 0 1 Fin.zero_ne_one
    have hge : 0 ≤ L 0 1 := (hsub.2.1 0 1 Fin.zero_ne_one).2
    have h01 : L 0 1 = 0 := le_antisymm hle hge
    have h10 : L 1 0 = 0 := (hsub.2.1 0 1 Fin.zero_ne_one).1.trans h01
    have h00 : L 0 0 = 0 := by
      have hrow := congr_fun hL.2.2.1 0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.one_apply, mul_one,
        Pi.zero_apply, h01] at hrow
      linarith
    have h11 : L 1 1 = 0 := by
      have hrow := congr_fun hL.2.2.1 1
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.one_apply, mul_one,
        Pi.zero_apply, h10] at hrow
      linarith
    have hL0 : L = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
    have hrank := hL.2.2.2
    rw [hL0, Matrix.rank_zero] at hrank
    norm_num at hrank
  · intro S Lstar
    have hconn : Lstar ∈ connectedLaplacianSet 2 := lap2_mem_connectedLaplacianSet (by norm_num)
    have hfeas : Lstar ∈ feasibleLaplacianSet 2 :=
      connectedLaplacianSet_subset_feasibleLaplacianSet 2 hconn
    have hpd : (Lstar + Jmat 2).PosDef := lap2_add_Jmat_posDef (by norm_num)
    have hinv : (Lstar + Jmat 2)⁻¹ = 1 := by
      change (lap2 (1 / 2) + Jmat 2)⁻¹ = 1
      rw [lap2_add_Jmat_inv (by norm_num)]
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num
    have hL10 : Lstar 1 0 = -(1 / 2) := (lap2_entries (1 / 2)).2.2.1
    refine ⟨hconn, ?_, ?_⟩
    · refine ⟨hfeas, hpd, fun _ ↦ 1 / 2, ?_, ?_⟩
      · intro k
        fin_cases k
        dsimp
        have hlt : ((lowerTriEquiv 2).symm 0).1.2 < ((lowerTriEquiv 2).symm 0).1.1 :=
          ((lowerTriEquiv 2).symm 0).2
        have hpair : ((lowerTriEquiv 2).symm 0).1 = (1, 0) := by
          rcases ((lowerTriEquiv 2).symm 0) with ⟨⟨a, b⟩, hab⟩
          fin_cases a <;> fin_cases b <;> simp at hab ⊢
        have hfst : ((lowerTriEquiv 2).symm 0).1.1 = 1 := congrArg Prod.fst hpair
        have hsnd : ((lowerTriEquiv 2).symm 0).1.2 = 0 := congrArg Prod.snd hpair
        rw [hfst, hsnd, hL10, neg_neg, mcpSubdiff_def]
        norm_num
      · intro k
        fin_cases k
        dsimp
        rw [hinv, map_sub, Pi.sub_apply, laplacianParamAdjoint_two_smul_one,
          show (1 : Matrix (Fin 2) (Fin 2) ℝ) = (1 : ℝ) • 1 from (one_smul ℝ _).symm,
          laplacianParamAdjoint_two_smul_one]
        norm_num
    · rintro ⟨g, hg, mu, heq, hcomp⟩
      rw [hL10, mcpSubdiff_def] at hg
      rw [hinv] at heq
      rw [hL10] at hcomp
      simp only [show (-(1 / 2 : ℝ) = 0) ↔ False by norm_num, ↓reduceIte,
        show |-(1 / 2 : ℝ)| ≤ 1 * 1 by norm_num,
        show (0 < -(1 / 2 : ℝ)) ↔ False by norm_num, Set.mem_singleton_iff] at hg
      have hS10 : (S - (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 0 = 0 := by simp [S]
      rw [hS10, hg] at heq
      have hmu : mu = 1 / 2 := by linarith
      rw [hmu] at hcomp
      norm_num at hcomp

end Erratum3

/-! ### 5. Erratum 4: Negative Semidefinite `M` in Lemma 4 (lines 1150–1152) -/

section Erratum4

/-- Counterexample to the reversed Loewner inequality `\lambda_{\max}^M I \preceq M^{(t)} \preceq
\lambda_{\min}^M I \preceq 0` written in Lemma 4 (`\label{lem:subseries}`,
`paper_AISTATS2024_CameraReady_476.tex:1150-1152`): for `M = -I \preceq 0`, the subproblem
objective `\eqref{eq:minimization problem G}` is unbounded below on `\mathcal{F}` and admits no
minimizer `\Delta^{(t)}`. -/
theorem erratum4_lemma4_negative_semidefinite_M :
    let S : Matrix (Fin 2) (Fin 2) ℝ := (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let L₀ : Matrix (Fin 2) (Fin 2) ℝ := laplacianParam 2 (fun _ ↦ 1)
    let M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
      (-1 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
    ((-1 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) - M).PosSemidef ∧
      (M - (-1 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)).PosSemidef ∧
      ((0 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) - M).PosSemidef ∧
      L₀ ∈ connectedLaplacianSet 2 ∧
      ∀ B : ℝ, ∃ Δ : Matrix (Fin 2) (Fin 2) ℝ,
        L₀ + Δ ∈ feasibleLaplacianSet 2 ∧ proxSubproblemObj 2 S L₀ M 1 1 Δ < B := by
  intro S L₀ M
  have h0M : ((0 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) - M).PosSemidef := by
    have heq : (0 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) - M = 1 := by
      ext a b; simp [M]
    rw [heq]
    exact Matrix.PosSemidef.one
  refine ⟨by rw [sub_self]; exact Matrix.PosSemidef.zero,
    by rw [sub_self]; exact Matrix.PosSemidef.zero, h0M,
    lap2_mem_connectedLaplacianSet zero_lt_one, ?_⟩
  intro B
  set d : ℝ := max 1 (|smoothObj 2 S L₀| + |B| + 2)
  have hd1 : 1 ≤ d := le_max_left _ _
  have hdB : |smoothObj 2 S L₀| + |B| + 2 ≤ d := le_max_right _ _
  refine ⟨lap2 d, ?_, ?_⟩
  · have hadd : L₀ + lap2 d = lap2 (1 + d) := by
      change lap2 1 + lap2 d = lap2 (1 + d)
      simp only [lap2, ← map_add]
      congr 1
    rw [hadd]
    exact lap2_mem_feasibleLaplacianSet (by linarith)
  · rw [proxSubproblemObj_def, Matrix.mul_sub, Matrix.trace_sub]
    have htrS : (lap2 d * S).trace = 2 * d := by
      have hS1 : S = (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by simp [S]
      rw [hS1, lap2_trace_mul_smul_one]; ring
    have htrQ : (lap2 d * (L₀ + Jmat 2)⁻¹).trace = d := by
      change (lap2 d * (lap2 1 + Jmat 2)⁻¹).trace = d
      rw [lap2_trace_mul_inv_add_Jmat one_ne_zero]; ring
    have hquad : (1 / 2 : ℝ) * ((lap2 d).vec ⬝ᵥ M *ᵥ (lap2 d).vec) = -2 * d ^ 2 := by
      rw [lap2_quad_smul_one]; ring
    have hadd : L₀ + lap2 d = lap2 (1 + d) := by
      change lap2 1 + lap2 d = lap2 (1 + d)
      simp only [lap2, ← map_add]
      congr 1
    rw [htrS, htrQ, hquad, hadd, mcpMatrixPenalty_lap2,
      mcpScalar_of_gt (by rw [abs_of_pos (by linarith)]; linarith)]
    have hsm := le_abs_self (smoothObj 2 S L₀)
    have hB := neg_abs_le B
    have hd_sq : 2 * d - 1 ≤ d ^ 2 := by nlinarith [sq_nonneg (d - 1)]
    have hsm_nn : 0 ≤ |smoothObj 2 S L₀| := abs_nonneg _
    have hB_nn : 0 ≤ |B| := abs_nonneg _
    linarith

end Erratum4

/-! ### 6. Erratum 5: Sublevel Set Non-Compactness Without `\eqref{eq:assumption}` -/

section Erratum5

/-- Counterexample showing that without the standing positivity assumption `\eqref{eq:assumption}`
(`[\mathcal{P}^*(S)]_k > 0`, `paper_AISTATS2024_CameraReady_476.tex:1003-1005`), the sublevel set
`\mathcal{R}` of Lemma 1 (`\label{lem:bounds}`,
`paper_AISTATS2024_CameraReady_476.tex:1030-1032`) can be unbounded and non-compact (`S = 0`). -/
theorem erratum5_lemma1_noncompact_when_S_zero :
    let S : Matrix (Fin 2) (Fin 2) ℝ := 0
    let L₀ : Matrix (Fin 2) (Fin 2) ℝ := laplacianParam 2 (fun _ ↦ 1)
    laplacianParamAdjoint 2 S = 0 ∧
      L₀ ∈ connectedLaplacianSet 2 ∧
      (∀ w : ℝ, 1 ≤ w → laplacianParam 2 (fun _ ↦ w) ∈ sublevelSet 2 S 1 0 L₀) ∧
      ¬ IsCompact (sublevelSet 2 S 1 0 L₀) := by
  intro S L₀
  have hsub : ∀ w : ℝ, 1 ≤ w → lap2 w ∈ sublevelSet 2 S 1 0 L₀ := by
    intro w hw
    have hw_pos : 0 < w := lt_of_lt_of_le zero_lt_one hw
    rw [mem_sublevelSet_iff]
    refine ⟨lap2_mem_feasibleLaplacianSet hw_pos.le, ?_⟩
    dsimp only [L₀]
    change mcpObjEReal 2 S 1 0 (lap2 w) ≤ mcpObjEReal 2 S 1 0 (lap2 1)
    rw [mcpObjEReal_def, regularizedObjEReal_of_posDef S _ (lap2_add_Jmat_posDef hw_pos),
      mcpObjEReal_def, regularizedObjEReal_of_posDef S _ (lap2_add_Jmat_posDef zero_lt_one),
      EReal.coe_le_coe_iff, regularizedObj_def, regularizedObj_def]
    change (lap2 w * 0).trace - Real.log (lap2 w + Jmat 2).det +
        mcpMatrixPenalty 1 0 (lap2 w) ≤
      (lap2 1 * 0).trace - Real.log (lap2 1 + Jmat 2).det +
        mcpMatrixPenalty 1 0 (lap2 1)
    simp_rw [Matrix.mul_zero, Matrix.trace_zero]
    rw [lap2_add_Jmat_det, lap2_add_Jmat_det,
      mcpMatrixPenalty_lap2, mcpMatrixPenalty_lap2,
      mcpScalar_of_gt (by rw [abs_of_pos hw_pos]; linarith),
      mcpScalar_of_gt (by norm_num : (1 : ℝ) * 0 < |(1 : ℝ)|)]
    norm_num
    have hlog : Real.log 2 ≤ Real.log (2 * w) := Real.log_le_log (by norm_num) (by linarith)
    linarith
  refine ⟨by simp [S], lap2_mem_connectedLaplacianSet zero_lt_one, hsub, ?_⟩
  intro hcomp
  have hf_cont : Continuous (fun L : Matrix (Fin 2) (Fin 2) ℝ ↦ L 0 0) :=
    (continuous_apply 0).comp (continuous_apply 0)
  obtain ⟨B, hB⟩ := (hcomp.image hf_cont).bddAbove
  set w : ℝ := max 1 (B + 1)
  have hmem : lap2 w ∈ sublevelSet 2 S 1 0 L₀ := hsub w (le_max_left _ _)
  have hle : lap2 w 0 0 ≤ B := hB ⟨lap2 w, hmem, rfl⟩
  have h00 : lap2 w 0 0 = w := (lap2_entries w).1
  have hwB : B + 1 ≤ w := le_max_right _ _
  linarith

end Erratum5

end Papers.arxiv_2302_06434
