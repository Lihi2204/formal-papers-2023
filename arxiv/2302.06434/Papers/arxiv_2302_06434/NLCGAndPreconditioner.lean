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

public import Papers.arxiv_2302_06434.NewtonParameterization

import PaperLib.Analysis.Matrix.HermitianInverse
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Vec

/-!
# Smooth Derivatives, Diagonal Preconditioner, and Dai–Yuan NLCG (`arXiv:2302.06434v3`)

First- and second-order Fréchet/directional derivatives of the Gaussian MLE smooth objective
(`\eqref{grad and h}`), Fréchet and directional gradient of the parameterized Newton subproblem
(`\eqref{grad by delta}`), Appendix C diagonal Hessian preconditioner (`\eqref{Hkk 3}`),
Euclidean box projection (`\eqref{proj}`), free-set restriction (`\eqref{free set}`), projected
Dai–Yuan NLCG inner iteration (Algorithm 2), and NewGLE outer step (Algorithm 1) for
Medvedovsky–Treister–Routtenberg (`arXiv:2302.06434v3`).

## Main declarations

- `smoothObjFDeriv`, `hasFDerivAt_smoothObj`, `fderiv_smoothObj_apply`,
  `fderiv_smoothObj_eq_frobenius_inner`, `fderiv_smoothObj_laplacianParam_apply`: Fréchet
  derivative `\nabla_L f(L) = S - Q` (`\eqref{grad and h}`, `\eqref{eq:adjoint P}`).
- `hasDerivAt_inv_add_smul`, `hasDerivAt_smoothObj_line`, `hasDerivAt_smoothObj_line_deriv`,
  `hessian_smoothObj_line_eq_kronecker`: directional first and second derivatives along `L + t Δ`,
  verifying the Kronecker Hessian `\nabla_L^2 f(L) = Q \otimes Q` (`\eqref{grad and h}`).
- `vec_laplacianParam_single_dotProduct_kronecker`, `hessian_quad_diag_eq`,
  `hessian_diag_eq_precondDiag`, `precondDiag_pos_of_posDef`: Appendix C diagonal Hessian
  preconditioner (`\eqref{eq:Dkk}`, `\eqref{eq:diagonal_of_H}`, `\eqref{Hkk 3}`).
- `nlcgProj_mem_box`, `nlcgProj_variational`, `nlcgProj_minimizes_distSq`,
  `mcpDeriv_mem_mcpSubdiff`, `hasDerivAt_mcpScalar`, `hasDerivWithinAt_mcpScalar_zero`,
  `paramNewtonGrad`, `paramNewtonObjFDeriv`, `hasFDerivAt_paramNewtonObj`,
  `fderiv_paramNewtonObj_apply`, `hasDerivWithinAt_paramNewtonObj_line`, `daiYuanBeta`,
  `nlcgDirection`, `nlcgDirection_dotProduct_nonpos`, `nlcgDirection_dotProduct_nonpos_of_prev`,
  `precondFreeGrad`, `nlcgInnerStep`, `nlcgInnerStep_eq_zero_of_not_mem_freeSet`,
  `nlcgInnerLoop_invariants`, `nlcgInnerLoop_descent`, `newgleOuterStep`: box projection
  `\eqref{proj}`, `\eqref{grad by delta}` gradient identity for `paramNewtonObj`, free-set
  preconditioned gradient, Dai–Yuan NLCG step (`\eqref{d CG}`, `\eqref{beta DY}`, Algorithm 2),
  unconditional descent invariant, non-free coordinate invariance across all inner iterations, and
  NewGLE outer iteration (Algorithm 1).

## Source correspondence

Corresponds to Subsections 3.1, 3.3–3.4 and Appendix C of
`paper_AISTATS2024_CameraReady_476.tex` (`arXiv:2302.06434v3`,
lines 340–488 and 839–945).

## Formalization notes

In Algorithm 2 (`paper_AISTATS2024_CameraReady_476.tex:938`), the printed line
`g_k \leftarrow 0 \;\forall k \in \mathrm{Free}(L^{(t)})` is a typographical reversal of zeroing
non-free indices `k \notin \mathrm{Free}(L^{(t)})`
(`paper_AISTATS2024_CameraReady_476.tex:449`). See `## Formalization Notes` in
`Papers/arxiv_2302_06434/README.md`.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_06434

open scoped Matrix BigOperators Kronecker Topology

/-! ### 1. First and Second Derivatives of the Smooth Objective (`\eqref{grad and h}`) -/

section SmoothDerivatives

section OperatorNormBridge

open scoped Matrix.Norms.Operator NNReal

private lemma log_det_add_sub_trace_bound_of_posDef {p : ℕ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosDef) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ H : Matrix (Fin p) (Fin p) ℝ,
      (∀ i j : Fin p, |H i j| < δ) →
        |Real.log (A + H).det - Real.log A.det - (A⁻¹ * H).trace| ≤
          ε * ∑ i : Fin p, ∑ j : Fin p, |H i j| := by
  have hf := Matrix.hasFDerivAt_log_det_of_posDef hA
  have hbound := hf.isLittleO.bound hε
  rw [Metric.eventually_nhds_iff] at hbound
  obtain ⟨r, hr_pos, hr⟩ := hbound
  refine ⟨r / (p + 1 : ℝ), div_pos hr_pos (by positivity), fun H hH ↦ ?_⟩
  have hsup_le_sum : ‖H‖ ≤ ∑ i : Fin p, ∑ j : Fin p, |H i j| := by
    rw [Matrix.linfty_opNorm_def]
    have hnn : (Finset.univ : Finset (Fin p)).sup (fun i ↦ ∑ j : Fin p, ‖H i j‖₊) ≤
        ∑ i : Fin p, ∑ j : Fin p, ‖H i j‖₊ :=
      Finset.sup_le fun i _ ↦
        Finset.single_le_sum (f := fun k ↦ ∑ j : Fin p, ‖H k j‖₊)
          (fun _ _ ↦ bot_le) (Finset.mem_univ i)
    have hcoe :
        (((Finset.univ : Finset (Fin p)).sup (fun i ↦ ∑ j : Fin p, ‖H i j‖₊) : ℝ≥0) : ℝ) ≤
          ((∑ i : Fin p, ∑ j : Fin p, ‖H i j‖₊ : ℝ≥0) : ℝ) := by
      exact_mod_cast hnn
    simpa [Real.norm_eq_abs] using hcoe
  have hnorm_lt : ‖H‖ < r := by
    rw [Matrix.linfty_opNorm_def]
    have hlt_nn : (Finset.univ : Finset (Fin p)).sup (fun i ↦ ∑ j : Fin p, ‖H i j‖₊) <
        ⟨r, hr_pos.le⟩ := by
      rw [Finset.sup_lt_iff (show (0 : ℝ≥0) < ⟨r, hr_pos.le⟩ from hr_pos)]
      intro i _
      have hcoe : (∑ j : Fin p, ‖H i j‖₊ : ℝ) < r := by
        push_cast
        have hsum_le : ∑ j : Fin p, |H i j| ≤ (p : ℝ) * (r / (p + 1 : ℝ)) := by
          calc ∑ j : Fin p, |H i j|
              ≤ ∑ _j : Fin p, (r / (p + 1 : ℝ)) :=
                Finset.sum_le_sum fun j _ ↦ (hH i j).le
            _ = (p : ℝ) * (r / (p + 1 : ℝ)) := by simp
        have hlt_r : (p : ℝ) * (r / (p + 1 : ℝ)) < r := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith
        exact hsum_le.trans_lt hlt_r
      exact_mod_cast hcoe
    exact_mod_cast hlt_nn
  have hdist : dist (A + H) A < r := by
    simpa [dist_eq_norm, add_sub_cancel_left] using hnorm_lt
  have hres := hr hdist
  simp only [add_sub_cancel_left, Real.norm_eq_abs] at hres
  have hres' : |Real.log (A + H).det - Real.log A.det - (A⁻¹ * H).trace| ≤ ε * ‖H‖ := hres
  exact hres'.trans (mul_le_mul_of_nonneg_left hsup_le_sum hε.le)

end OperatorNormBridge

section SmoothFDeriv

open scoped Matrix.Norms.Frobenius InnerProductSpace

private def traceMulLeftLin (p : ℕ) (M : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin p) (Fin p) ℝ →ₗ[ℝ] ℝ where
  toFun H := (M * H).trace
  map_add' A B := by rw [Matrix.mul_add, Matrix.trace_add]
  map_smul' c A := by rw [Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply]

@[simp]
private lemma traceMulLeftLin_apply (p : ℕ) (M H : Matrix (Fin p) (Fin p) ℝ) :
    traceMulLeftLin p M H = (M * H).trace := rfl

private def traceMulRightLin (p : ℕ) (M : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin p) (Fin p) ℝ →ₗ[ℝ] ℝ where
  toFun H := (H * M).trace
  map_add' A B := by rw [Matrix.add_mul, Matrix.trace_add]
  map_smul' c A := by rw [Matrix.smul_mul, Matrix.trace_smul, RingHom.id_apply]

@[simp]
private lemma traceMulRightLin_apply (p : ℕ) (M H : Matrix (Fin p) (Fin p) ℝ) :
    traceMulRightLin p M H = (H * M).trace := rfl

/-- Continuous linear map representing the Fréchet derivative of `L ↦ smoothObj p S L` at `L`:
`H ↦ \mathrm{Tr}((S - (L + J)^{-1}) H)` (`\eqref{grad and h}`). -/
def smoothObjFDeriv (p : ℕ) (S L : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin p) (Fin p) ℝ →L[ℝ] ℝ :=
  (traceMulLeftLin p (S - (L + Jmat p)⁻¹)).toContinuousLinearMap

@[simp]
lemma smoothObjFDeriv_apply (p : ℕ) (S L H : Matrix (Fin p) (Fin p) ℝ) :
    smoothObjFDeriv p S L H = ((S - (L + Jmat p)⁻¹) * H).trace := by
  simp only [smoothObjFDeriv, LinearMap.coe_toContinuousLinearMap', traceMulLeftLin_apply]

private lemma hasFDerivAt_log_det_of_posDef_frobenius {p : ℕ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosDef) :
    HasFDerivAt (fun M : Matrix (Fin p) (Fin p) ℝ ↦ Real.log M.det)
      (traceMulLeftLin p A⁻¹).toContinuousLinearMap A := by
  refine hasFDerivAt_iff_isLittleO_nhds_zero.mpr (Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_)
  have hden_pos : 0 < (p : ℝ) ^ 2 + 1 := by positivity
  have hε : 0 < c / ((p : ℝ) ^ 2 + 1) := div_pos hc hden_pos
  obtain ⟨δ, hδ_pos, hδ⟩ := log_det_add_sub_trace_bound_of_posDef hA hε
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, hδ_pos, fun H hH ↦ ?_⟩
  rw [dist_zero_right] at hH
  have hH_entry : ∀ i j : Fin p, |H i j| < δ := fun i j ↦
    (Matrix.norm_apply_le_frobenius_norm H i j).trans_lt hH
  have hbound := hδ H hH_entry
  have hsum_le : ∑ i : Fin p, ∑ j : Fin p, |H i j| ≤ (p : ℝ) ^ 2 * ‖H‖ := by
    calc ∑ i : Fin p, ∑ j : Fin p, |H i j|
        ≤ ∑ _i : Fin p, ∑ _j : Fin p, ‖H‖ :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            Matrix.norm_apply_le_frobenius_norm H i j
      _ = (p : ℝ) ^ 2 * ‖H‖ := by simp [sq, mul_assoc]
  have hmul_le : (c / ((p : ℝ) ^ 2 + 1)) * ∑ i : Fin p, ∑ j : Fin p, |H i j| ≤ c * ‖H‖ := by
    calc (c / ((p : ℝ) ^ 2 + 1)) * ∑ i : Fin p, ∑ j : Fin p, |H i j|
        ≤ (c / ((p : ℝ) ^ 2 + 1)) * ((p : ℝ) ^ 2 * ‖H‖) :=
          mul_le_mul_of_nonneg_left hsum_le hε.le
      _ = c * ((p : ℝ) ^ 2 / ((p : ℝ) ^ 2 + 1)) * ‖H‖ := by ring
      _ ≤ c * 1 * ‖H‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg H)
          refine mul_le_mul_of_nonneg_left ?_ hc.le
          exact (div_le_one hden_pos).mpr (by linarith)
      _ = c * ‖H‖ := by ring
  rw [Real.norm_eq_abs]
  change |Real.log (A + H).det - Real.log A.det - (A⁻¹ * H).trace| ≤ c * ‖H‖
  exact hbound.trans hmul_le

/-- Fréchet derivative of `f(L) = \mathrm{Tr}(L S) - \log |L + J|` at any `L` with
`L + J \succ 0` (`\eqref{grad and h}`, `paper_AISTATS2024_CameraReady_476.tex:351-356`). -/
theorem hasFDerivAt_smoothObj (p : ℕ) (S : Matrix (Fin p) (Fin p) ℝ)
    {L : Matrix (Fin p) (Fin p) ℝ} (hpd : (L + Jmat p).PosDef) :
    HasFDerivAt (smoothObj p S) (smoothObjFDeriv p S L) L := by
  have hlin : HasFDerivAt (fun M : Matrix (Fin p) (Fin p) ℝ ↦ (M * S).trace)
      (traceMulRightLin p S).toContinuousLinearMap L :=
    (traceMulRightLin p S).toContinuousLinearMap.hasFDerivAt
  have hadd : HasFDerivAt (fun M : Matrix (Fin p) (Fin p) ℝ ↦ M + Jmat p)
      (ContinuousLinearMap.id ℝ (Matrix (Fin p) (Fin p) ℝ)) L :=
    ((hasFDerivAt_id (𝕜 := ℝ) L).fun_add (hasFDerivAt_const (𝕜 := ℝ) (Jmat p) L)).congr_fderiv
      (add_zero _)
  have hlog := (hasFDerivAt_log_det_of_posDef_frobenius hpd).comp L hadd
  refine (hlin.fun_sub hlog).congr_fderiv ?_
  ext H
  change (traceMulRightLin p S).toContinuousLinearMap H -
      ((traceMulLeftLin p (L + Jmat p)⁻¹).toContinuousLinearMap.comp
        (ContinuousLinearMap.id ℝ (Matrix (Fin p) (Fin p) ℝ))) H =
    smoothObjFDeriv p S L H
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    LinearMap.coe_toContinuousLinearMap', traceMulRightLin_apply, traceMulLeftLin_apply,
    smoothObjFDeriv_apply]
  rw [Matrix.trace_mul_comm H S, Matrix.sub_mul, Matrix.trace_sub]

/-- Explicit directional derivative `Df(L)[H] = \mathrm{Tr}((S - (L + J)^{-1}) H)`
(`\eqref{grad and h}`). -/
theorem fderiv_smoothObj_apply (p : ℕ) (S : Matrix (Fin p) (Fin p) ℝ)
    {L : Matrix (Fin p) (Fin p) ℝ} (hpd : (L + Jmat p).PosDef)
    (H : Matrix (Fin p) (Fin p) ℝ) :
    fderiv ℝ (smoothObj p S) L H = ((S - (L + Jmat p)⁻¹) * H).trace := by
  rw [(hasFDerivAt_smoothObj p S hpd).fderiv, smoothObjFDeriv_apply]

/-- For symmetric `S`, the Fréchet derivative of `smoothObj p S` at `L` is the Frobenius inner
product with `\nabla_L f(L) = S - (L + J)^{-1}` (`\eqref{grad and h}`). -/
theorem fderiv_smoothObj_eq_frobenius_inner (p : ℕ) {S L : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.IsSymm) (hpd : (L + Jmat p).PosDef) (H : Matrix (Fin p) (Fin p) ℝ) :
    fderiv ℝ (smoothObj p S) L H = ⟪S - (L + Jmat p)⁻¹, H⟫_ℝ := by
  have hQsymm : (L + Jmat p)⁻¹.IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp hpd.inv.isHermitian
  have hgradSymm : (S - (L + Jmat p)⁻¹).IsSymm := by
    ext i j
    simp [hS.apply i j, hQsymm.apply i j]
  rw [fderiv_smoothObj_apply p S hpd H, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, hgradSymm.eq]

/-- Chain-rule derivative of `w ↦ smoothObj p S (\mathcal{P}(w))` along `\delta` equals
`\langle \delta, \mathcal{P}^*(S - Q) \rangle` (`\eqref{grad and h}`, `\eqref{eq:adjoint P}`,
`paper_AISTATS2024_CameraReady_476.tex:353-355, 870-880`). -/
theorem fderiv_smoothObj_laplacianParam_apply (p : ℕ) (S : Matrix (Fin p) (Fin p) ℝ)
    {w : Fin (p * (p - 1) / 2) → ℝ} (hpd : (laplacianParam p w + Jmat p).PosDef)
    (delta : Fin (p * (p - 1) / 2) → ℝ) :
    fderiv ℝ (fun u ↦ smoothObj p S (laplacianParam p u)) w delta =
      delta ⬝ᵥ laplacianParamAdjoint p (S - (laplacianParam p w + Jmat p)⁻¹) := by
  have hf : HasFDerivAt (fun u ↦ smoothObj p S (laplacianParam p u))
      ((smoothObjFDeriv p S (laplacianParam p w)).comp
        (laplacianParam p).toContinuousLinearMap) w :=
    (hasFDerivAt_smoothObj p S hpd).comp w
      (laplacianParam p).toContinuousLinearMap.hasFDerivAt
  rw [hf.fderiv, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    smoothObjFDeriv_apply, Matrix.trace_mul_comm, trace_laplacianParam_mul_eq_dotProduct]

end SmoothFDeriv

private lemma hasDerivAt_inv_add_smul_entry {p : ℕ} (A B : Matrix (Fin p) (Fin p) ℝ) {t : ℝ}
    (ht : (A + t • B).det ≠ 0) (i j : Fin p) :
    HasDerivAt (fun s : ℝ ↦ (A + s • B)⁻¹ i j)
      (-((A + t • B)⁻¹ * B * (A + t • B)⁻¹) i j) t := by
  have hcontLine : Continuous (fun s : ℝ ↦ A + s • B) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hcontDet : Continuous (fun s : ℝ ↦ (A + s • B).det) :=
    hcontLine.matrix_det
  have hcontInv : ContinuousAt (fun s : ℝ ↦ (A + s • B)⁻¹) t := by
    have hinv_eq : (fun s : ℝ ↦ (A + s • B)⁻¹) =
        fun s ↦ ((A + s • B).det)⁻¹ • (A + s • B).adjugate := by
      funext s
      simp [Matrix.inv_def, Ring.inverse_eq_inv]
    rw [hinv_eq]
    exact ((hcontDet.continuousAt).inv₀ ht).smul (hcontLine.matrix_adjugate.continuousAt)
  have hopen : {s : ℝ | (A + s • B).det ≠ 0} ∈ nhds t :=
    isOpen_ne.preimage hcontDet |>.mem_nhds ht
  rw [hasDerivAt_iff_tendsto_slope]
  have hcont_entry : ContinuousAt (fun s : ℝ ↦ -((A + s • B)⁻¹ * B * (A + t • B)⁻¹) i j) t :=
    (continuousAt_apply j _).comp ((continuousAt_apply i _).comp
      (((hcontInv.mul continuousAt_const).mul continuousAt_const).neg))
  have hlim : Filter.Tendsto (fun s : ℝ ↦ -((A + s • B)⁻¹ * B * (A + t • B)⁻¹) i j)
      (nhdsWithin t {t}ᶜ) (𝓝 (-((A + t • B)⁻¹ * B * (A + t • B)⁻¹) i j)) :=
    hcont_entry.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [nhdsWithin_le_nhds hopen, self_mem_nhdsWithin] with s hs hne
  have hs_ne : s - t ≠ 0 := sub_ne_zero.mpr hne
  have hsub_eq : (A + t • B) - (A + s • B) = (-(s - t)) • B := by
    ext a b
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hunit_t : IsUnit (A + t • B) :=
    (Matrix.isUnit_iff_isUnit_det (A + t • B)).mpr (isUnit_iff_ne_zero.mpr ht)
  have hunit_s : IsUnit (A + s • B) :=
    (Matrix.isUnit_iff_isUnit_det (A + s • B)).mpr (isUnit_iff_ne_zero.mpr hs)
  have hdiff : (A + s • B)⁻¹ - (A + t • B)⁻¹ =
      (-(s - t)) • ((A + s • B)⁻¹ * B * (A + t • B)⁻¹) := by
    rw [Matrix.inv_sub_inv_eq hunit_t hunit_s, hsub_eq, Matrix.mul_smul, Matrix.smul_mul]
  rw [slope_def_field, show ((A + s • B)⁻¹ i j - (A + t • B)⁻¹ i j) =
      ((A + s • B)⁻¹ - (A + t • B)⁻¹) i j from rfl, hdiff, Matrix.smul_apply, smul_eq_mul,
    neg_mul, neg_div, mul_div_cancel_left₀ _ hs_ne]

/-- Derivative of the matrix-inverse curve `s ↦ (A + s B)^{-1}` at an invertible point
`(A + t B).\mathrm{det} \ne 0`: `\frac{d}{ds}(A + s B)^{-1}|_{s=t} = -(A+tB)^{-1} B (A+tB)^{-1}`.
-/
theorem hasDerivAt_inv_add_smul {p : ℕ} (A B : Matrix (Fin p) (Fin p) ℝ) {t : ℝ}
    (ht : (A + t • B).det ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ (A + s • B)⁻¹) (-((A + t • B)⁻¹ * B * (A + t • B)⁻¹)) t := by
  let : NormedAddCommGroup (Matrix (Fin p) (Fin p) ℝ) := Matrix.normedAddCommGroup
  let : NormedSpace ℝ (Matrix (Fin p) (Fin p) ℝ) := Matrix.normedSpace
  have hdecomp : ∀ M : Matrix (Fin p) (Fin p) ℝ,
      ∑ i : Fin p, ∑ j : Fin p, M i j • Matrix.single i j (1 : ℝ) = M := by
    intro M
    ext a b
    simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  have hfun : (fun s : ℝ ↦ (A + s • B)⁻¹) =
      fun s ↦ ∑ i : Fin p, ∑ j : Fin p, ((A + s • B)⁻¹ i j) • Matrix.single i j (1 : ℝ) :=
    funext fun s ↦ (hdecomp _).symm
  have hderiv_sum :
      HasDerivAt
        (fun s ↦ ∑ i : Fin p, ∑ j : Fin p, ((A + s • B)⁻¹ i j) • Matrix.single i j (1 : ℝ))
        (∑ i : Fin p, ∑ j : Fin p,
          (-((A + t • B)⁻¹ * B * (A + t • B)⁻¹) i j) • Matrix.single i j (1 : ℝ)) t :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
      (hasDerivAt_inv_add_smul_entry A B ht i j).smul_const (Matrix.single i j (1 : ℝ))
  rw [← hfun] at hderiv_sum
  convert hderiv_sum
  exact (hdecomp _).symm

/-- First directional derivative along the line `s ↦ smoothObj p S (L + s Δ)` whenever
`L + t Δ + J \succ 0`. -/
theorem hasDerivAt_smoothObj_line {p : ℕ} (S L Δ : Matrix (Fin p) (Fin p) ℝ) {t : ℝ}
    (ht : (L + t • Δ + Jmat p).PosDef) :
    HasDerivAt (fun s : ℝ ↦ smoothObj p S (L + s • Δ))
      (((S - (L + t • Δ + Jmat p)⁻¹) * Δ).trace) t := by
  have htr : HasDerivAt (fun s : ℝ ↦ ((L + s • Δ) * S).trace) ((Δ * S).trace) t := by
    have heq : (fun s : ℝ ↦ ((L + s • Δ) * S).trace) =
        fun s ↦ (L * S).trace + s * (Δ * S).trace := by
      ext s
      rw [Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    rw [heq]
    simpa using ((hasDerivAt_id t).mul_const (Δ * S).trace).const_add (L * S).trace
  have hadd_pt : ∀ s : ℝ, L + s • Δ + Jmat p = (L + Jmat p) + s • Δ :=
    fun s ↦ add_right_comm L (s • Δ) (Jmat p)
  have hpd' : ((L + Jmat p) + t • Δ).PosDef := by
    rwa [← hadd_pt t]
  have hlog := Matrix.hasDerivAt_log_det_add_smul_at (A := L + Jmat p) (B := Δ) hpd'
  simp_rw [← hadd_pt] at hlog
  refine (htr.sub hlog).congr_deriv ?_
  rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_mul_comm Δ S]

/-- Second directional derivative along the line `s ↦ smoothObj p S (L + s Δ)` whenever
`L + t Δ + J \succ 0` (`\eqref{grad and h}`). -/
theorem hasDerivAt_smoothObj_line_deriv {p : ℕ} (S L Δ : Matrix (Fin p) (Fin p) ℝ) {t : ℝ}
    (ht : (L + t • Δ + Jmat p).PosDef) :
    HasDerivAt (fun s : ℝ ↦ ((S - (L + s • Δ + Jmat p)⁻¹) * Δ).trace)
      (((L + t • Δ + Jmat p)⁻¹ * Δ * (L + t • Δ + Jmat p)⁻¹ * Δ).trace) t := by
  have hadd_pt : ∀ s : ℝ, L + s • Δ + Jmat p = (L + Jmat p) + s • Δ :=
    fun s ↦ add_right_comm L (s • Δ) (Jmat p)
  have hdet : ((L + Jmat p) + t • Δ).det ≠ 0 := by
    have hpd' : ((L + Jmat p) + t • Δ).PosDef := by
      rwa [← hadd_pt t]
    exact hpd'.det_pos.ne'
  have heq_grad : (fun s : ℝ ↦ ((S - (L + s • Δ + Jmat p)⁻¹) * Δ).trace) =
      fun s ↦ (S * Δ).trace -
        ∑ i : Fin p, ∑ j : Fin p, ((L + Jmat p + s • Δ)⁻¹ i j) * Δ j i := by
    ext s
    rw [Matrix.sub_mul, Matrix.trace_sub, hadd_pt s]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [heq_grad]
  have hsum :
      HasDerivAt (fun s : ℝ ↦ ∑ i : Fin p, ∑ j : Fin p, ((L + Jmat p + s • Δ)⁻¹ i j) * Δ j i)
        (∑ i : Fin p, ∑ j : Fin p,
          (-(((L + Jmat p + t • Δ)⁻¹ * Δ * (L + Jmat p + t • Δ)⁻¹) i j)) * Δ j i) t :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
      (hasDerivAt_inv_add_smul_entry (L + Jmat p) Δ hdet i j).mul_const (Δ j i)
  have hsub := (hasDerivAt_const t (S * Δ).trace).fun_sub hsum
  refine hsub.congr_deriv ?_
  simp only [zero_sub, neg_mul, Finset.sum_neg_distrib, neg_neg, hadd_pt t, Matrix.trace,
    Matrix.diag_apply, Matrix.mul_apply]

/-- For symmetric `Δ` and `Q = (L + t Δ + J)^{-1}`, the second directional derivative equals the
Kronecker Hessian quadratic form `\mathrm{vec}(\Delta)^T (Q \otimes Q) \mathrm{vec}(\Delta)`
(`\eqref{grad and h}`, `paper_AISTATS2024_CameraReady_476.tex:353-355`). -/
theorem hessian_smoothObj_line_eq_kronecker {p : ℕ} {L Δ : Matrix (Fin p) (Fin p) ℝ}
    (hΔ : Δ.IsSymm) {t : ℝ} (ht : (L + t • Δ + Jmat p).PosDef) :
    let Q := (L + t • Δ + Jmat p)⁻¹
    (Q * Δ * Q * Δ).trace = Δ.vec ⬝ᵥ (Q ⊗ₖ Q) *ᵥ Δ.vec := by
  dsimp only
  set Q := (L + t • Δ + Jmat p)⁻¹
  have hQsymm : Q.IsSymm := Matrix.isHermitian_iff_isSymm.mp ht.inv.isHermitian
  rw [hQsymm.vec_dotProduct_kronecker_mulVec_vec Δ Q Δ, hΔ.eq]
  calc (Q * Δ * Q * Δ).trace = (Q * (Δ * Q * Δ)).trace := by simp only [Matrix.mul_assoc]
    _ = ((Δ * Q * Δ) * Q).trace := Matrix.trace_mul_comm Q (Δ * Q * Δ)
    _ = (Δ * Q * Δ * Q).trace := by simp only [Matrix.mul_assoc]

end SmoothDerivatives

/-! ### 2. Diagonal Preconditioner, Box Projection, and Dai–Yuan NLCG (Appendix C) -/

section PreconditionerAndNLCG

private lemma laplacianParam_single_mul_apply (p : ℕ) (k : Fin (p * (p - 1) / 2))
    (Q : Matrix (Fin p) (Fin p) ℝ) (a b : Fin p) :
    let ij := (lowerTriEquiv p).symm k
    (laplacianParam p (Pi.single k 1) * Q) a b =
      (if a = ij.1.1 then Q ij.1.1 b - Q ij.1.2 b else 0) +
      (if a = ij.1.2 then Q ij.1.2 b - Q ij.1.1 b else 0) := by
  dsimp only
  set ij := (lowerTriEquiv p).symm k
  have hne : ij.1.1 ≠ ij.1.2 := ij.2.ne'
  rw [Matrix.mul_apply]
  have hterm : ∀ l : Fin p,
      laplacianParam p (Pi.single k 1) a l * Q l b =
        (if a = ij.1.1 ∧ l = ij.1.1 then Q l b else 0) +
        (if a = ij.1.2 ∧ l = ij.1.2 then Q l b else 0) -
        (if a = ij.1.1 ∧ l = ij.1.2 then Q l b else 0) -
        (if a = ij.1.2 ∧ l = ij.1.1 then Q l b else 0) := by
    intro l
    have h := laplacianParam_single_apply p k a l
    dsimp only at h
    rw [h]
    split_ifs <;> ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hsum_l : ∀ x y : Fin p,
      (∑ l : Fin p, if a = x ∧ l = y then Q l b else 0) = if a = x then Q y b else 0 := by
    intro x y
    by_cases hax : a = x
    · subst hax
      simp
    · simp [hax]
  rw [hsum_l ij.1.1 ij.1.1, hsum_l ij.1.2 ij.1.2, hsum_l ij.1.1 ij.1.2, hsum_l ij.1.2 ij.1.1]
  by_cases hai : a = ij.1.1
  · subst hai
    simp [hne]
  · by_cases haj : a = ij.1.2
    · subst haj
      simp [hne.symm]
    · simp [hai, haj]

/-- Quadratic-form bridge between the vectorized Kronecker Hessian entry `\eqref{eq:Dkk}` and
the matrix trace form `\eqref{eq:diagonal_of_H}` (`paper_AISTATS2024_CameraReady_476.tex:895-902`).
-/
theorem vec_laplacianParam_single_dotProduct_kronecker (p : ℕ)
    {Q : Matrix (Fin p) (Fin p) ℝ} (hQ : Q.IsSymm) (k : Fin (p * (p - 1) / 2)) :
    (laplacianParam p (Pi.single k 1)).vec ⬝ᵥ (Q ⊗ₖ Q) *ᵥ
        (laplacianParam p (Pi.single k 1)).vec =
      ((laplacianParam p (Pi.single k 1)) * Q *
        (laplacianParam p (Pi.single k 1)) * Q).trace := by
  rw [hQ.vec_dotProduct_kronecker_mulVec_vec _ Q _, (laplacianParam_isSymm p (Pi.single k 1)).eq]

/-- Diagonal entry of the quadratic Hessian `\mathcal{P}^T (Q \otimes Q) \mathcal{P}` equals
`(Q_{i,i} + Q_{j,j} - 2 Q_{i,j})^2` for symmetric `Q` (`\eqref{eq:diagonal_of_H}`,
`\eqref{Hkk 3}`, `paper_AISTATS2024_CameraReady_476.tex:890-920`). -/
theorem hessian_quad_diag_eq (p : ℕ) {Q : Matrix (Fin p) (Fin p) ℝ} (hQ : Q.IsSymm)
    (k : Fin (p * (p - 1) / 2)) :
    let ij := (lowerTriEquiv p).symm k
    ((laplacianParam p (Pi.single k 1)) * Q * (laplacianParam p (Pi.single k 1)) * Q).trace =
      (Q ij.1.1 ij.1.1 + Q ij.1.2 ij.1.2 - 2 * Q ij.1.1 ij.1.2) ^ 2 := by
  dsimp only
  set ij := (lowerTriEquiv p).symm k
  set A := laplacianParam p (Pi.single k 1) * Q
  have hne : ij.1.1 ≠ ij.1.2 := ij.2.ne'
  have hmul :
      (laplacianParam p (Pi.single k 1)) * Q * (laplacianParam p (Pi.single k 1)) * Q = A * A := by
    simp only [A, Matrix.mul_assoc]
  rw [hmul, Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply]
  have hA : ∀ a b : Fin p,
      A a b =
        (if a = ij.1.1 then Q ij.1.1 b - Q ij.1.2 b else 0) +
        (if a = ij.1.2 then Q ij.1.2 b - Q ij.1.1 b else 0) :=
    laplacianParam_single_mul_apply p k Q
  have hterm : ∀ a b : Fin p,
      A a b * A b a =
        (if a = ij.1.1 ∧ b = ij.1.1 then (Q ij.1.1 ij.1.1 - Q ij.1.2 ij.1.1) ^ 2 else 0) +
        (if a = ij.1.1 ∧ b = ij.1.2 then
          (Q ij.1.1 ij.1.2 - Q ij.1.2 ij.1.2) * (Q ij.1.2 ij.1.1 - Q ij.1.1 ij.1.1) else 0) +
        (if a = ij.1.2 ∧ b = ij.1.1 then
          (Q ij.1.2 ij.1.1 - Q ij.1.1 ij.1.1) * (Q ij.1.1 ij.1.2 - Q ij.1.2 ij.1.2) else 0) +
        (if a = ij.1.2 ∧ b = ij.1.2 then (Q ij.1.2 ij.1.2 - Q ij.1.1 ij.1.2) ^ 2 else 0) := by
    intro a b
    rw [hA a b, hA b a]
    by_cases hai : a = ij.1.1 <;> by_cases haj : a = ij.1.2 <;>
      by_cases hbi : b = ij.1.1 <;> by_cases hbj : b = ij.1.2 <;>
      simp [hai, haj, hbi, hbj, hne, hne.symm] <;> ring
  simp_rw [hterm, Finset.sum_add_distrib]
  have hsum_pair : ∀ x y : Fin p, ∀ c : ℝ,
      (∑ a : Fin p, ∑ b : Fin p, if a = x ∧ b = y then c else 0) = c := by
    intro x y c
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single y]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      simp [ha]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hsum_pair ij.1.1 ij.1.1 _, hsum_pair ij.1.1 ij.1.2 _, hsum_pair ij.1.2 ij.1.1 _,
    hsum_pair ij.1.2 ij.1.2 _, hQ.apply ij.1.1 ij.1.2]
  ring

/-- Preconditioner diagonal identity `[\mathcal{P}^T(Q \otimes Q)\mathcal{P}]_{k,k} +
\tilde{\varepsilon}_k^2 = D_{k,k}` (`\eqref{Hkk 3}`,
`paper_AISTATS2024_CameraReady_476.tex:484-486, 912-919`). -/
theorem hessian_diag_eq_precondDiag (p : ℕ) {Q : Matrix (Fin p) (Fin p) ℝ} (hQ : Q.IsSymm)
    (epsTilde : Fin (p * (p - 1) / 2) → ℝ) (k : Fin (p * (p - 1) / 2)) :
    ((laplacianParam p (Pi.single k 1)) * Q * (laplacianParam p (Pi.single k 1)) * Q).trace +
        (epsTilde k) ^ 2 =
      precondDiag p Q epsTilde k := by
  rw [hessian_quad_diag_eq p hQ k, precondDiag_def]

/-- Every diagonal preconditioner entry `D_{k,k}` is strictly positive whenever `Q \succ 0`. -/
theorem precondDiag_pos_of_posDef (p : ℕ) {Q : Matrix (Fin p) (Fin p) ℝ} (hQ : Q.PosDef)
    (epsTilde : Fin (p * (p - 1) / 2) → ℝ) (k : Fin (p * (p - 1) / 2)) :
    0 < precondDiag p Q epsTilde k := by
  rw [precondDiag_def]
  set ij := (lowerTriEquiv p).symm k
  have hne : ij.1.1 ≠ ij.1.2 := ij.2.ne'
  have hQsymm : Q.IsSymm := Matrix.isHermitian_iff_isSymm.mp hQ.isHermitian
  let e₁ : Fin p → ℝ := Pi.single ij.1.1 1
  let e₂ : Fin p → ℝ := Pi.single ij.1.2 1
  let v : Fin p → ℝ := e₁ - e₂
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hvi := congrFun hv0 ij.1.1
    simp [v, e₁, e₂, hne] at hvi
  have hquad : 0 < star v ⬝ᵥ Q *ᵥ v := hQ.dotProduct_mulVec_pos hv_ne
  have hquad_eq :
      star v ⬝ᵥ Q *ᵥ v = Q ij.1.1 ij.1.1 + Q ij.1.2 ij.1.2 - 2 * Q ij.1.1 ij.1.2 := by
    simp only [v, dotProduct, Matrix.mulVec, Pi.sub_apply, star_trivial]
    have hsum_row : ∀ a : Fin p,
        (∑ b : Fin p, Q a b * (e₁ b - e₂ b)) = Q a ij.1.1 - Q a ij.1.2 := by
      intro a
      simp [e₁, e₂, mul_sub, Finset.sum_sub_distrib, Pi.single_apply]
    simp_rw [hsum_row]
    simp [e₁, e₂, sub_mul, Finset.sum_sub_distrib, Pi.single_apply,
      hQsymm.apply ij.1.1 ij.1.2]
    ring
  rw [hquad_eq] at hquad
  have hsq : 0 < (Q ij.1.1 ij.1.1 + Q ij.1.2 ij.1.2 - 2 * Q ij.1.1 ij.1.2) ^ 2 :=
    sq_pos_of_pos hquad
  linarith [sq_nonneg (epsTilde k)]

/-- The Euclidean projection `\Pi_{v+w \ge 0}(v) = \max(v, -w)` maps into the shifted nonnegative
orthant `\{x : x + w \ge 0\}` (`\eqref{proj}`, `paper_AISTATS2024_CameraReady_476.tex:846-849`).
-/
theorem nlcgProj_mem_box {κ : Type*} (w v : κ → ℝ) (k : κ) : 0 ≤ nlcgProj w v k + w k := by
  simp only [nlcgProj_apply]
  linarith [le_max_right (v k) (-w k)]

/-- Variational inequality characterizing the Euclidean box projection `\Pi_{v+w \ge 0}(v)`
(`\eqref{proj}`, `paper_AISTATS2024_CameraReady_476.tex:845-849`). -/
theorem nlcgProj_variational {κ : Type*} [Fintype κ] (w v x : κ → ℝ)
    (hx : ∀ k, 0 ≤ x k + w k) :
    ∑ k, (v k - nlcgProj w v k) * (x k - nlcgProj w v k) ≤ 0 := by
  refine Finset.sum_nonpos fun k _ ↦ ?_
  simp only [nlcgProj_apply]
  rcases le_total (v k) (-w k) with h | h
  · rw [max_eq_right h]
    have h1 : v k - -w k ≤ 0 := by linarith
    have h2 : 0 ≤ x k - -w k := by linarith [hx k]
    exact mul_nonpos_of_nonpos_of_nonneg h1 h2
  · rw [max_eq_left h]
    simp

/-- `\Pi_{v+w \ge 0}(v) = \arg\min_{x + w \ge 0} \|x - v\|_2^2` (`\eqref{proj}`,
`paper_AISTATS2024_CameraReady_476.tex:845-849`). -/
theorem nlcgProj_minimizes_distSq {κ : Type*} [Fintype κ] (w v x : κ → ℝ)
    (hx : ∀ k, 0 ≤ x k + w k) :
    ∑ k, (nlcgProj w v k - v k) ^ 2 ≤ ∑ k, (x k - v k) ^ 2 := by
  have hvar := nlcgProj_variational w v x hx
  have hid :
      ∑ k, ((x k - v k) ^ 2 - (nlcgProj w v k - v k) ^ 2) =
        (∑ k, (x k - nlcgProj w v k) ^ 2) -
          2 * ∑ k, (v k - nlcgProj w v k) * (x k - nlcgProj w v k) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hnonneg : 0 ≤ ∑ k, ((x k - v k) ^ 2 - (nlcgProj w v k - v k) ^ 2) := by
    rw [hid]
    have hsq : 0 ≤ ∑ k, (x k - nlcgProj w v k) ^ 2 := Finset.sum_nonneg fun k _ ↦ sq_nonneg _
    linarith
  rw [Finset.sum_sub_distrib] at hnonneg
  linarith

/-- Smooth-plus-MCP active gradient `\nabla_\delta f_N(\delta)` of `\eqref{Newton Problem 2}`
(`\eqref{grad by delta}`, `paper_AISTATS2024_CameraReady_476.tex:870-876`). -/
def paramNewtonGrad (p : ℕ) (S Q : Matrix (Fin p) (Fin p) ℝ)
    (epsTilde w : Fin (p * (p - 1) / 2) → ℝ) (γ lam : ℝ)
    (delta : Fin (p * (p - 1) / 2) → ℝ) : Fin (p * (p - 1) / 2) → ℝ :=
  fun k ↦
    laplacianParamAdjoint p (S - Q + Q * laplacianParam p delta * Q) k +
      2 * (epsTilde k) ^ 2 * delta k + 2 * mcpDeriv γ lam (w k + delta k)

lemma paramNewtonGrad_def (p : ℕ) (S Q : Matrix (Fin p) (Fin p) ℝ)
    (epsTilde w : Fin (p * (p - 1) / 2) → ℝ) (γ lam : ℝ)
    (delta : Fin (p * (p - 1) / 2) → ℝ) :
    paramNewtonGrad p S Q epsTilde w γ lam delta =
      fun k ↦
        laplacianParamAdjoint p (S - Q + Q * laplacianParam p delta * Q) k +
          2 * (epsTilde k) ^ 2 * delta k + 2 * mcpDeriv γ lam (w k + delta k) := by
  unfold paramNewtonGrad
  rfl

/-- At every nonnegative weight `x \ge 0`, `mcpDeriv \gamma \lambda x` belongs to the MCP
subdifferential `mcpSubdiff \gamma \lambda x` (`\eqref{gMCP}`). -/
theorem mcpDeriv_mem_mcpSubdiff {γ lam x : ℝ} (hγ : 0 < γ) (hlam : 0 ≤ lam) (hx : 0 ≤ x) :
    mcpDeriv γ lam x ∈ mcpSubdiff γ lam x := by
  rw [mcpDeriv_def, mcpSubdiff_def]
  by_cases hx0 : x = 0
  · subst hx0
    have hgl : (0 : ℝ) ≤ γ * lam := mul_nonneg hγ.le hlam
    simp [hgl, hlam]
  · have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    have habs : |x| = x := abs_of_pos hx_pos
    by_cases hle : x ≤ γ * lam
    · simp [hx0, hx_pos, habs, hle]
    · simp [hx0, habs, hle]

/-- Differentiability of `mcpScalar \gamma \lambda` on `(0, \infty)`, including the `C^1` transition
point `x = \gamma \lambda`, with derivative `mcpDeriv \gamma \lambda x`. -/
theorem hasDerivAt_mcpScalar {γ lam x : ℝ} (hγ : 0 < γ) (hlam : 0 ≤ lam) (hx : 0 < x) :
    HasDerivAt (mcpScalar γ lam) (mcpDeriv γ lam x) x := by
  by_cases hlt : x < γ * lam
  · have hmem : Set.Ioo (0 : ℝ) (γ * lam) ∈ nhds x := Ioo_mem_nhds hx hlt
    have hev : mcpScalar γ lam =ᶠ[nhds x] fun y : ℝ ↦ lam * y - y ^ 2 / (2 * γ) := by
      filter_upwards [hmem] with y hy
      have habs : |y| ≤ γ * lam := by rw [abs_of_pos hy.1]; exact hy.2.le
      rw [mcpScalar_of_le habs, abs_of_pos hy.1]
    have hd : HasDerivAt (fun y : ℝ ↦ lam * y - y ^ 2 / (2 * γ)) (lam - x / γ) x := by
      have h1 : HasDerivAt (fun y : ℝ ↦ lam * y) lam x := by
        simpa using (hasDerivAt_id x).const_mul lam
      have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / (2 * γ)) (x / γ) x := by
        have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (x * 1 + 1 * x) x := by
          simpa [sq] using (hasDerivAt_id x).fun_mul (hasDerivAt_id x)
        refine (hsq.div_const (2 * γ)).congr_deriv ?_
        ring
      exact h1.fun_sub h2
    rw [mcpDeriv_of_le hlt.le]
    exact hd.congr_of_eventuallyEq hev
  · by_cases hgt : γ * lam < x
    · have hmem : Set.Ioi (γ * lam) ∈ nhds x := Ioi_mem_nhds hgt
      have hev : mcpScalar γ lam =ᶠ[nhds x] fun _ : ℝ ↦ (1 / 2 : ℝ) * γ * lam ^ 2 := by
        filter_upwards [hmem] with y hy
        have hylt : γ * lam < |y| := by
          have hy_pos : 0 < y := lt_of_le_of_lt (mul_nonneg hγ.le hlam) hy
          rwa [abs_of_pos hy_pos]
        exact mcpScalar_of_gt hylt
      rw [mcpDeriv_of_gt hgt]
      exact (hasDerivAt_const x ((1 / 2 : ℝ) * γ * lam ^ 2)).congr_of_eventuallyEq hev
    · have heq : x = γ * lam := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      subst heq
      have hderiv0 : mcpDeriv γ lam (γ * lam) = 0 := by
        rw [mcpDeriv_of_le le_rfl]
        field_simp [hγ.ne']
        ring
      rw [hderiv0, hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
      intro c hc
      rw [Metric.eventually_nhds_iff]
      refine ⟨min (γ * lam) (c * (2 * γ)), lt_min hx (by positivity), fun t ht ↦ ?_⟩
      rw [dist_zero_right, Real.norm_eq_abs, lt_min_iff] at ht
      have hy_pos : 0 < γ * lam + t := by
        linarith [(abs_lt.mp ht.1).1]
      have hval0 : mcpScalar γ lam (γ * lam) = (1 / 2 : ℝ) * γ * lam ^ 2 := by
        rw [mcpScalar_of_le (by rw [abs_of_pos hx]), abs_of_pos hx]
        field_simp [hγ.ne']
        ring
      have hdiff : ‖mcpScalar γ lam (γ * lam + t) - mcpScalar γ lam (γ * lam) - t • (0 : ℝ)‖ ≤
          t ^ 2 / (2 * γ) := by
        simp only [smul_zero, sub_zero, Real.norm_eq_abs]
        by_cases hle : γ * lam + t ≤ γ * lam
        · rw [mcpScalar_of_le (by rw [abs_of_pos hy_pos]; exact hle), abs_of_pos hy_pos, hval0]
          have hid :
              lam * (γ * lam + t) - (γ * lam + t) ^ 2 / (2 * γ) -
                  (1 / 2 : ℝ) * γ * lam ^ 2 = -(t ^ 2 / (2 * γ)) := by
            field_simp [hγ.ne']
            ring
          rw [hid, abs_neg, abs_of_nonneg (by positivity)]
        · rw [mcpScalar_of_gt (by rw [abs_of_pos hy_pos]; exact not_le.mp hle), hval0,
            sub_self, abs_zero]
          positivity
      have hmul : t ^ 2 / (2 * γ) ≤ c * ‖t‖ := by
        have ht_le : |t| ≤ c * (2 * γ) := ht.2.le
        have h1 : t ^ 2 = |t| * |t| := by rw [← sq_abs, sq]
        rw [h1, Real.norm_eq_abs]
        calc |t| * |t| / (2 * γ)
            ≤ (c * (2 * γ)) * |t| / (2 * γ) := by
              refine div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right ht_le (abs_nonneg t)) (by positivity)
          _ = c * |t| := by field_simp [hγ.ne']
      exact hdiff.trans hmul

/-- Right-hand derivative of `mcpScalar \gamma \lambda` at `0` along `[0, \infty)` equals
`mcpDeriv \gamma \lambda 0 = \lambda`. -/
theorem hasDerivWithinAt_mcpScalar_zero {γ lam : ℝ} (hγ : 0 < γ) (hlam : 0 ≤ lam) :
    HasDerivWithinAt (mcpScalar γ lam) (mcpDeriv γ lam 0) (Set.Ici 0) 0 := by
  have hgl : (0 : ℝ) ≤ γ * lam := mul_nonneg hγ.le hlam
  rw [mcpDeriv_of_le hgl, zero_div, sub_zero]
  by_cases hlam0 : lam = 0
  · subst hlam0
    have hev : mcpScalar γ 0 =ᶠ[nhdsWithin 0 (Set.Ici 0)] fun _ : ℝ ↦ (0 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      by_cases hy0 : y = 0
      · subst hy0; exact mcpScalar_zero γ 0 hγ.le le_rfl
      · have hy_pos : 0 < y := lt_of_le_of_ne (Set.mem_Ici.mp hy) (Ne.symm hy0)
        rw [mcpScalar_of_gt (by rw [mul_zero, abs_of_pos hy_pos]; exact hy_pos)]
        ring
    exact (hasDerivWithinAt_const 0 (Set.Ici 0) (0 : ℝ)).congr_of_eventuallyEq hev
      (mcpScalar_zero γ 0 hγ.le le_rfl)
  · have hlam_pos : 0 < lam := lt_of_le_of_ne hlam (Ne.symm hlam0)
    have hmem : Set.Ico (0 : ℝ) (γ * lam) ∈ nhdsWithin (0 : ℝ) (Set.Ici 0) :=
      Ico_mem_nhdsGE (mul_pos hγ hlam_pos)
    have hev : mcpScalar γ lam =ᶠ[nhdsWithin 0 (Set.Ici 0)]
        fun y : ℝ ↦ lam * y - y ^ 2 / (2 * γ) := by
      filter_upwards [hmem] with y hy
      have habs : |y| ≤ γ * lam := by rw [abs_of_nonneg hy.1]; exact hy.2.le
      rw [mcpScalar_of_le habs, abs_of_nonneg hy.1]
    have hd : HasDerivAt (fun y : ℝ ↦ lam * y - y ^ 2 / (2 * γ)) lam 0 := by
      have h1 : HasDerivAt (fun y : ℝ ↦ lam * y) lam 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul lam
      have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / (2 * γ)) 0 0 := by
        have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (0 * 1 + 1 * 0) 0 := by
          simpa [sq] using (hasDerivAt_id (0 : ℝ)).fun_mul (hasDerivAt_id (0 : ℝ))
        simpa using hsq.div_const (2 * γ)
      simpa using h1.fun_sub h2
    exact hd.hasDerivWithinAt.congr_of_eventuallyEq hev (by simp [mcpScalar_zero γ lam hγ.le hlam])

/-- Continuous linear map `h ↦ h ⬝ᵥ paramNewtonGrad p S Q epsTilde w \gamma \lambda \delta`
representing the Fréchet derivative of `paramNewtonObj` (`\eqref{grad by delta}`). -/
def paramNewtonObjFDeriv (p : ℕ) (S Q : Matrix (Fin p) (Fin p) ℝ)
    (epsTilde w : Fin (p * (p - 1) / 2) → ℝ) (γ lam : ℝ)
    (delta : Fin (p * (p - 1) / 2) → ℝ) : (Fin (p * (p - 1) / 2) → ℝ) →L[ℝ] ℝ :=
  ({ toFun := fun h ↦ h ⬝ᵥ paramNewtonGrad p S Q epsTilde w γ lam delta
     map_add' := fun a b ↦ add_dotProduct a b _
     map_smul' := fun c a ↦ smul_dotProduct c a _ } :
    (Fin (p * (p - 1) / 2) → ℝ) →ₗ[ℝ] ℝ).toContinuousLinearMap

@[simp]
lemma paramNewtonObjFDeriv_apply (p : ℕ) (S Q : Matrix (Fin p) (Fin p) ℝ)
    (epsTilde w : Fin (p * (p - 1) / 2) → ℝ) (γ lam : ℝ)
    (delta h : Fin (p * (p - 1) / 2) → ℝ) :
    paramNewtonObjFDeriv p S Q epsTilde w γ lam delta h =
      h ⬝ᵥ paramNewtonGrad p S Q epsTilde w γ lam delta := by
  simp [paramNewtonObjFDeriv]

private def quadParamBil (p : ℕ) (Q : Matrix (Fin p) (Fin p) ℝ) :
    (Fin (p * (p - 1) / 2) → ℝ) →L[ℝ] (Fin (p * (p - 1) / 2) → ℝ) →L[ℝ] ℝ :=
  ({ toFun := fun u ↦
       ({ toFun := fun v ↦ ((laplacianParam p u) * Q * (laplacianParam p v) * Q).trace
          map_add' := fun a b ↦ by
            simp only [map_add, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
          map_smul' := fun c a ↦ by
            simp only [map_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
              smul_eq_mul, RingHom.id_apply] } :
         (Fin (p * (p - 1) / 2) → ℝ) →ₗ[ℝ] ℝ).toContinuousLinearMap
     map_add' := fun a b ↦ by
       ext v
       simp only [add_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
         AddHom.coe_mk, map_add, Matrix.add_mul, Matrix.trace_add]
     map_smul' := fun c a ↦ by
       ext v
       simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
         LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
         map_smul, Matrix.smul_mul, Matrix.trace_smul, RingHom.id_apply] } :
    (Fin (p * (p - 1) / 2) → ℝ) →ₗ[ℝ]
      ((Fin (p * (p - 1) / 2) → ℝ) →L[ℝ] ℝ)).toContinuousLinearMap

private lemma quadParamBil_apply (p : ℕ) (Q : Matrix (Fin p) (Fin p) ℝ)
    (u v : Fin (p * (p - 1) / 2) → ℝ) :
    quadParamBil p Q u v = ((laplacianParam p u) * Q * (laplacianParam p v) * Q).trace := rfl

private lemma quadParamBil_symm (p : ℕ) (Q : Matrix (Fin p) (Fin p) ℝ)
    (u v : Fin (p * (p - 1) / 2) → ℝ) :
    quadParamBil p Q u v = quadParamBil p Q v u := by
  simp only [quadParamBil_apply]
  calc (laplacianParam p u * Q * laplacianParam p v * Q).trace
      = ((laplacianParam p u * Q) * (laplacianParam p v * Q)).trace := by
        simp only [Matrix.mul_assoc]
    _ = ((laplacianParam p v * Q) * (laplacianParam p u * Q)).trace :=
        Matrix.trace_mul_comm _ _
    _ = (laplacianParam p v * Q * laplacianParam p u * Q).trace := by
        simp only [Matrix.mul_assoc]

private lemma hasFDerivAt_quadParam (p : ℕ) (Q : Matrix (Fin p) (Fin p) ℝ)
    (delta : Fin (p * (p - 1) / 2) → ℝ) :
    HasFDerivAt (fun u ↦ (1 / 2 : ℝ) * quadParamBil p Q u u) (quadParamBil p Q delta) delta := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  rw [Metric.eventually_nhds_iff]
  set C : ℝ := (1 / 2 : ℝ) * ‖quadParamBil p Q‖ + 1
  have hC : 0 < C := by positivity
  refine ⟨c / C, div_pos hc hC, fun h hh ↦ ?_⟩
  rw [dist_zero_right] at hh
  have hdiff :
      (1 / 2 : ℝ) * quadParamBil p Q (delta + h) (delta + h) -
          (1 / 2 : ℝ) * quadParamBil p Q delta delta - quadParamBil p Q delta h =
        (1 / 2 : ℝ) * quadParamBil p Q h h := by
    have he1 : quadParamBil p Q (delta + h) (delta + h) =
        quadParamBil p Q delta delta + quadParamBil p Q delta h +
          quadParamBil p Q h delta + quadParamBil p Q h h := by
      simp only [map_add, add_apply]
      ring
    rw [he1, ← quadParamBil_symm p Q h delta]
    ring
  rw [hdiff, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hnorm : |quadParamBil p Q h h| ≤ ‖quadParamBil p Q‖ * ‖h‖ * ‖h‖ := by
    have h1 : ‖quadParamBil p Q h h‖ ≤ ‖quadParamBil p Q h‖ * ‖h‖ :=
      (quadParamBil p Q h).le_opNorm h
    have h2 : ‖quadParamBil p Q h‖ ≤ ‖quadParamBil p Q‖ * ‖h‖ :=
      (quadParamBil p Q).le_opNorm h
    have h3 : ‖quadParamBil p Q h‖ * ‖h‖ ≤ (‖quadParamBil p Q‖ * ‖h‖) * ‖h‖ :=
      mul_le_mul_of_nonneg_right h2 (norm_nonneg h)
    simpa [Real.norm_eq_abs, mul_assoc] using h1.trans h3
  calc (1 / 2 : ℝ) * |quadParamBil p Q h h|
      ≤ (1 / 2 : ℝ) * (‖quadParamBil p Q‖ * ‖h‖ * ‖h‖) :=
        mul_le_mul_of_nonneg_left hnorm (by norm_num)
    _ = ((1 / 2 : ℝ) * ‖quadParamBil p Q‖ * ‖h‖) * ‖h‖ := by ring
    _ ≤ (C * (c / C)) * ‖h‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg h)
        have hC_ge : (1 / 2 : ℝ) * ‖quadParamBil p Q‖ ≤ C := by dsimp only [C]; linarith
        exact mul_le_mul hC_ge hh.le (norm_nonneg h) hC.le
    _ = c * ‖h‖ := by
        rw [mul_div_cancel₀ _ hC.ne']

private lemma hasFDerivAt_paramNewtonObjSmooth (p : ℕ) (S Q : Matrix (Fin p) (Fin p) ℝ)
    (epsTilde delta : Fin (p * (p - 1) / 2) → ℝ) :
    HasFDerivAt
      (fun u ↦
        ((laplacianParam p u) * (S - Q)).trace +
          (∑ k : Fin (p * (p - 1) / 2), (epsTilde k * u k) ^ 2) +
          (1 / 2 : ℝ) * ((laplacianParam p u) * Q * (laplacianParam p u) * Q).trace)
      ({ toFun := fun h ↦
           h ⬝ᵥ (fun k ↦ laplacianParamAdjoint p (S - Q + Q * laplacianParam p delta * Q) k +
             2 * (epsTilde k) ^ 2 * delta k)
         map_add' := fun a b ↦ add_dotProduct a b _
         map_smul' := fun c a ↦ smul_dotProduct c a _ } :
        (Fin (p * (p - 1) / 2) → ℝ) →ₗ[ℝ] ℝ).toContinuousLinearMap
      delta := by
  let L₁ : (Fin (p * (p - 1) / 2) → ℝ) →L[ℝ] ℝ :=
    ({ toFun := fun u ↦ ((laplacianParam p u) * (S - Q)).trace
       map_add' := fun a b ↦ by rw [map_add, Matrix.add_mul, Matrix.trace_add]
       map_smul' := fun c a ↦ by
         simp only [map_smul, Matrix.smul_mul, Matrix.trace_smul, RingHom.id_apply] } :
      (Fin (p * (p - 1) / 2) → ℝ) →ₗ[ℝ] ℝ).toContinuousLinearMap
  have hL₁ : HasFDerivAt (fun u ↦ ((laplacianParam p u) * (S - Q)).trace) L₁ delta :=
    L₁.hasFDerivAt
  have hsq : ∀ k : Fin (p * (p - 1) / 2),
      HasFDerivAt (fun u : Fin (p * (p - 1) / 2) → ℝ ↦ (epsTilde k * u k) ^ 2)
        ((2 * (epsTilde k) ^ 2 * delta k) •
          ContinuousLinearMap.proj (R := ℝ) (ι := Fin (p * (p - 1) / 2))
            (φ := fun _ ↦ ℝ) k) delta := by
    intro k
    have hproj : HasFDerivAt
        (fun u : Fin (p * (p - 1) / 2) → ℝ ↦ u k)
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin (p * (p - 1) / 2)) (φ := fun _ ↦ ℝ) k)
        delta :=
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin (p * (p - 1) / 2))
        (φ := fun _ ↦ ℝ) k).hasFDerivAt
    have hmul : HasDerivAt (fun t : ℝ ↦ (epsTilde k * t) ^ 2)
        (2 * (epsTilde k) ^ 2 * delta k) (delta k) := by
      have hlin : HasDerivAt (fun t : ℝ ↦ epsTilde k * t) (epsTilde k) (delta k) := by
        simpa using (hasDerivAt_id (delta k)).const_mul (epsTilde k)
      have hsq' : (fun t : ℝ ↦ epsTilde k * t * (epsTilde k * t)) =
          fun t : ℝ ↦ (epsTilde k * t) ^ 2 := by
        ext t
        ring
      rw [← hsq']
      exact (hlin.fun_mul hlin).congr_deriv (by ring)
    exact hmul.comp_hasFDerivAt delta hproj
  have hsum := HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦ hsq k
  have hbil := hasFDerivAt_quadParam p Q delta
  change HasFDerivAt
      (fun u ↦ (1 / 2 : ℝ) * ((laplacianParam p u) * Q * (laplacianParam p u) * Q).trace)
      (quadParamBil p Q delta) delta at hbil
  refine ((hL₁.fun_add hsum).fun_add hbil).congr_fderiv ?_
  ext h
  simp only [add_apply, FunLike.coe_smul, sum_apply, Pi.smul_apply, smul_eq_mul,
    ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, L₁]
  rw [← quadParamBil_symm p Q h delta, quadParamBil_apply]
  have hquad_tr : ((laplacianParam p h) * Q * (laplacianParam p delta) * Q).trace =
      h ⬝ᵥ laplacianParamAdjoint p (Q * laplacianParam p delta * Q) := by
    rw [← trace_laplacianParam_mul_eq_dotProduct]
    simp only [Matrix.mul_assoc]
  rw [trace_laplacianParam_mul_eq_dotProduct, hquad_tr]
  simp only [dotProduct, map_add, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Exact Fréchet derivative `\nabla_\delta f_N(\delta)` of the parameterized Newton subproblem
`\eqref{Newton Problem 2}` on the strict positive interior `w + \delta > 0`
(`\eqref{grad by delta}`, `paper_AISTATS2024_CameraReady_476.tex:870-876`). -/
theorem hasFDerivAt_paramNewtonObj (p : ℕ) (S Q : Matrix (Fin p) (Fin p) ℝ)
    (epsTilde w : Fin (p * (p - 1) / 2) → ℝ) {γ lam : ℝ} (hγ : 0 < γ) (hlam : 0 ≤ lam)
    {delta : Fin (p * (p - 1) / 2) → ℝ} (hpos : ∀ k, 0 < w k + delta k) :
    HasFDerivAt (paramNewtonObj p S Q epsTilde w γ lam)
      (paramNewtonObjFDeriv p S Q epsTilde w γ lam delta) delta := by
  have hsmooth := hasFDerivAt_paramNewtonObjSmooth p S Q epsTilde delta
  have hmcp : ∀ k : Fin (p * (p - 1) / 2),
      HasFDerivAt (fun u : Fin (p * (p - 1) / 2) → ℝ ↦ mcpScalar γ lam (w k + u k))
        ((mcpDeriv γ lam (w k + delta k)) •
          ContinuousLinearMap.proj (R := ℝ) (ι := Fin (p * (p - 1) / 2)) (φ := fun _ ↦ ℝ) k)
        delta := by
    intro k
    have hlin : HasFDerivAt (fun u : Fin (p * (p - 1) / 2) → ℝ ↦ w k + u k)
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin (p * (p - 1) / 2)) (φ := fun _ ↦ ℝ) k)
        delta := by
      have hproj := (ContinuousLinearMap.proj (R := ℝ) (ι := Fin (p * (p - 1) / 2))
        (φ := fun _ ↦ ℝ) k).hasFDerivAt (x := delta)
      simpa using (hasFDerivAt_const (w k) delta).fun_add hproj
    exact (hasDerivAt_mcpScalar hγ hlam (hpos k)).comp_hasFDerivAt delta hlin
  have hpen : HasFDerivAt (fun u ↦ 2 * mcpVecPenalty γ lam (w + u))
      ((2 : ℝ) • ∑ k : Fin (p * (p - 1) / 2), (mcpDeriv γ lam (w k + delta k)) •
        ContinuousLinearMap.proj (R := ℝ) (ι := Fin (p * (p - 1) / 2)) (φ := fun _ ↦ ℝ) k)
      delta := by
    have heq : (fun u ↦ 2 * mcpVecPenalty γ lam (w + u)) =
        fun u ↦ 2 * ∑ k : Fin (p * (p - 1) / 2), mcpScalar γ lam (w k + u k) := by
      ext u
      rw [mcpVecPenalty_eq_sum]
      rfl
    rw [heq]
    exact (HasFDerivAt.fun_sum fun k _ ↦ hmcp k).const_mul (2 : ℝ)
  have hobj : paramNewtonObj p S Q epsTilde w γ lam = fun u ↦
      (((laplacianParam p u) * (S - Q)).trace +
        (∑ k : Fin (p * (p - 1) / 2), (epsTilde k * u k) ^ 2) +
        (1 / 2 : ℝ) * ((laplacianParam p u) * Q * (laplacianParam p u) * Q).trace) +
      2 * mcpVecPenalty γ lam (w + u) := rfl
  rw [hobj]
  refine (hsmooth.fun_add hpen).congr_fderiv ?_
  ext h
  rw [paramNewtonObjFDeriv_apply, paramNewtonGrad_def]
  simp only [add_apply, FunLike.coe_smul, sum_apply, Pi.smul_apply, smul_eq_mul,
    ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, dotProduct]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Directional evaluation of `fderiv ℝ (paramNewtonObj ...) delta` equals
`h ⬝ᵥ paramNewtonGrad ...` on the strict interior `w + \delta > 0` (`\eqref{grad by delta}`). -/
theorem fderiv_paramNewtonObj_apply (p : ℕ) (S Q : Matrix (Fin p) (Fin p) ℝ)
    (epsTilde w : Fin (p * (p - 1) / 2) → ℝ) {γ lam : ℝ} (hγ : 0 < γ) (hlam : 0 ≤ lam)
    {delta : Fin (p * (p - 1) / 2) → ℝ} (hpos : ∀ k, 0 < w k + delta k)
    (h : Fin (p * (p - 1) / 2) → ℝ) :
    fderiv ℝ (paramNewtonObj p S Q epsTilde w γ lam) delta h =
      h ⬝ᵥ paramNewtonGrad p S Q epsTilde w γ lam delta := by
  rw [(hasFDerivAt_paramNewtonObj p S Q epsTilde w hγ hlam hpos).fderiv,
    paramNewtonObjFDeriv_apply]

/-- Feasible-ray directional derivative at every feasible point `w + \delta \ge 0` (including
boundary coordinates `w_k + \delta_k = 0`): for any direction `h` keeping `w + \delta + t h \ge 0`
for `t \ge 0`, the right-hand directional derivative of `paramNewtonObj` at `t = 0` equals
`h ⬝ᵥ paramNewtonGrad` (`\eqref{grad by delta}`). -/
theorem hasDerivWithinAt_paramNewtonObj_line (p : ℕ) (S Q : Matrix (Fin p) (Fin p) ℝ)
    (epsTilde w : Fin (p * (p - 1) / 2) → ℝ) {γ lam : ℝ} (hγ : 0 < γ) (hlam : 0 ≤ lam)
    {delta h : Fin (p * (p - 1) / 2) → ℝ}
    (hfeas : ∀ k, 0 ≤ w k + delta k) (hdir : ∀ k, w k + delta k = 0 → 0 ≤ h k) :
    HasDerivWithinAt (fun t : ℝ ↦ paramNewtonObj p S Q epsTilde w γ lam (delta + t • h))
      (h ⬝ᵥ paramNewtonGrad p S Q epsTilde w γ lam delta) (Set.Ici 0) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ delta + t • h) h 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) delta).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const h)
  have hsmooth : HasDerivWithinAt
      (fun t : ℝ ↦
        ((laplacianParam p (delta + t • h)) * (S - Q)).trace +
          (∑ k : Fin (p * (p - 1) / 2), (epsTilde k * (delta + t • h) k) ^ 2) +
          (1 / 2 : ℝ) * ((laplacianParam p (delta + t • h)) * Q *
            (laplacianParam p (delta + t • h)) * Q).trace)
      (h ⬝ᵥ fun k ↦
        laplacianParamAdjoint p (S - Q + Q * laplacianParam p delta * Q) k +
          2 * (epsTilde k) ^ 2 * delta k) (Set.Ici 0) 0 := by
    have h0 : delta + (0 : ℝ) • h = delta := by simp
    have hsf : HasFDerivAt
        (fun u ↦
          ((laplacianParam p u) * (S - Q)).trace +
            (∑ k : Fin (p * (p - 1) / 2), (epsTilde k * u k) ^ 2) +
            (1 / 2 : ℝ) * ((laplacianParam p u) * Q * (laplacianParam p u) * Q).trace)
        ({ toFun := fun v ↦
             v ⬝ᵥ (fun k ↦
               laplacianParamAdjoint p (S - Q + Q * laplacianParam p delta * Q) k +
                 2 * (epsTilde k) ^ 2 * delta k)
           map_add' := fun a b ↦ add_dotProduct a b _
           map_smul' := fun c a ↦ smul_dotProduct c a _ } :
          (Fin (p * (p - 1) / 2) → ℝ) →ₗ[ℝ] ℝ).toContinuousLinearMap
        (delta + (0 : ℝ) • h) := by
      rw [h0]
      exact hasFDerivAt_paramNewtonObjSmooth p S Q epsTilde delta
    exact (hsf.comp_hasDerivWithinAt (0 : ℝ) hline.hasDerivWithinAt).congr_deriv rfl
  have hmcp : ∀ k : Fin (p * (p - 1) / 2),
      HasDerivWithinAt (fun t : ℝ ↦ mcpScalar γ lam (w k + (delta k + t * h k)))
        (h k * mcpDeriv γ lam (w k + delta k)) (Set.Ici 0) 0 := by
    intro k
    have ht_lin : HasDerivAt (fun t : ℝ ↦ w k + (delta k + t * h k)) (h k) 0 := by
      have hm : HasDerivAt (fun t : ℝ ↦ t * h k) (h k) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const (h k)
      simpa using (hasDerivAt_const (0 : ℝ) (w k)).fun_add
        ((hasDerivAt_const (0 : ℝ) (delta k)).fun_add hm)
    by_cases hk0 : w k + delta k = 0
    · have hmaps : Set.MapsTo (fun t : ℝ ↦ w k + (delta k + t * h k)) (Set.Ici 0) (Set.Ici 0) :=
        fun t ht ↦ by
          change 0 ≤ w k + (delta k + t * h k)
          nlinarith [Set.mem_Ici.mp ht, hdir k hk0]
      have h0 : w k + (delta k + (0 : ℝ) * h k) = 0 := by linarith
      have hsub : HasDerivWithinAt (mcpScalar γ lam) (mcpDeriv γ lam 0) (Set.Ici 0)
          (w k + (delta k + (0 : ℝ) * h k)) := by
        rw [h0]
        exact hasDerivWithinAt_mcpScalar_zero hγ hlam
      have hcomp := hsub.comp (0 : ℝ) ht_lin.hasDerivWithinAt hmaps
      exact hcomp.congr_deriv (by rw [hk0, mul_comm])
    · have hk_pos : 0 < w k + delta k := lt_of_le_of_ne (hfeas k) (Ne.symm hk0)
      have h0 : w k + (delta k + (0 : ℝ) * h k) = w k + delta k := by simp
      have hsub : HasDerivAt (mcpScalar γ lam) (mcpDeriv γ lam (w k + delta k))
          (w k + (delta k + (0 : ℝ) * h k)) := by
        rw [h0]
        exact hasDerivAt_mcpScalar hγ hlam hk_pos
      have hcomp := hsub.comp (0 : ℝ) ht_lin
      exact hcomp.hasDerivWithinAt.congr_deriv (mul_comm _ _)
  have hpen : HasDerivWithinAt
      (fun t : ℝ ↦ 2 * mcpVecPenalty γ lam (w + (delta + t • h)))
      (2 * ∑ k : Fin (p * (p - 1) / 2), h k * mcpDeriv γ lam (w k + delta k)) (Set.Ici 0) 0 := by
    have heq : (fun t : ℝ ↦ 2 * mcpVecPenalty γ lam (w + (delta + t • h))) =
        fun t ↦ 2 * ∑ k : Fin (p * (p - 1) / 2), mcpScalar γ lam (w k + (delta k + t * h k)) := by
      ext t
      rw [mcpVecPenalty_eq_sum]
      rfl
    rw [heq]
    exact (HasDerivWithinAt.fun_sum fun k _ ↦ hmcp k).const_mul (2 : ℝ)
  have hobj : (fun t : ℝ ↦ paramNewtonObj p S Q epsTilde w γ lam (delta + t • h)) =
      fun t : ℝ ↦
        (((laplacianParam p (delta + t • h)) * (S - Q)).trace +
          (∑ k : Fin (p * (p - 1) / 2), (epsTilde k * (delta + t • h) k) ^ 2) +
          (1 / 2 : ℝ) * ((laplacianParam p (delta + t • h)) * Q *
            (laplacianParam p (delta + t • h)) * Q).trace) +
        2 * mcpVecPenalty γ lam (w + (delta + t • h)) := rfl
  rw [hobj]
  refine (hsmooth.fun_add hpen).congr_deriv ?_
  rw [paramNewtonGrad_def]
  simp only [dotProduct]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Dai–Yuan conjugate gradient scalar `\beta_t^{DY} = \max\left(0,
\frac{\|g^{(t)}\|_2^2}{(g^{(t)} - g^{(t-1)})^T d^{(t-1)}}\right)` (`\eqref{beta DY}`,
`paper_AISTATS2024_CameraReady_476.tex:862-865`). -/
def daiYuanBeta {κ : Type*} [Fintype κ] (gPrev gCurr dPrev : κ → ℝ) : ℝ :=
  max 0 ((∑ k : κ, (gCurr k) ^ 2) / ((gCurr - gPrev) ⬝ᵥ dPrev))

lemma daiYuanBeta_def {κ : Type*} [Fintype κ] (gPrev gCurr dPrev : κ → ℝ) :
    daiYuanBeta gPrev gCurr dPrev =
      max 0 ((∑ k : κ, (gCurr k) ^ 2) / ((gCurr - gPrev) ⬝ᵥ dPrev)) := by
  simp [daiYuanBeta]

lemma daiYuanBeta_nonneg {κ : Type*} [Fintype κ] (gPrev gCurr dPrev : κ → ℝ) :
    0 ≤ daiYuanBeta gPrev gCurr dPrev := by
  rw [daiYuanBeta_def]
  exact le_max_left 0 _

/-- Dai–Yuan NLCG search direction `d^{(t)}` (`\eqref{d CG}`,
`paper_AISTATS2024_CameraReady_476.tex:853-859`, Algorithm 2). -/
def nlcgDirection {κ : Type*} [Fintype κ] (t : ℕ) (gPrev gCurr dPrev : κ → ℝ) : κ → ℝ :=
  if t = 0 then -gCurr else -gCurr + daiYuanBeta gPrev gCurr dPrev • dPrev

lemma nlcgDirection_def {κ : Type*} [Fintype κ] (t : ℕ) (gPrev gCurr dPrev : κ → ℝ) :
    nlcgDirection t gPrev gCurr dPrev =
      if t = 0 then -gCurr else -gCurr + daiYuanBeta gPrev gCurr dPrev • dPrev := by
  simp [nlcgDirection]

lemma nlcgDirection_zero {κ : Type*} [Fintype κ] (gPrev gCurr dPrev : κ → ℝ) :
    nlcgDirection 0 gPrev gCurr dPrev = -gCurr := by
  simp [nlcgDirection]

lemma nlcgDirection_succ {κ : Type*} [Fintype κ] (t : ℕ) (gPrev gCurr dPrev : κ → ℝ) :
    nlcgDirection (t + 1) gPrev gCurr dPrev =
      -gCurr + daiYuanBeta gPrev gCurr dPrev • dPrev := by
  simp [nlcgDirection]

/-- Dai–Yuan descent property (`paper_AISTATS2024_CameraReady_476.tex:867`, Dai–Yuan 1999): if
`d^{(t-1)}` is a descent direction at `g^{(t-1)}` (`g^{(t-1)} \cdot d^{(t-1)} \le 0`) and
`(g^{(t)} - g^{(t-1)}) \cdot d^{(t-1)} > 0`, then `d^{(t)}` is a descent direction at `g^{(t)}`.
-/
theorem nlcgDirection_dotProduct_nonpos {κ : Type*} [Fintype κ] (t : ℕ)
    (gPrev gCurr dPrev : κ → ℝ)
    (hprev : gPrev ⬝ᵥ dPrev ≤ 0)
    (hsec : 0 < (gCurr - gPrev) ⬝ᵥ dPrev) :
    gCurr ⬝ᵥ nlcgDirection t gPrev gCurr dPrev ≤ 0 := by
  have hnorm : 0 ≤ ∑ k : κ, (gCurr k) ^ 2 := Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  have hself : gCurr ⬝ᵥ gCurr = ∑ k : κ, (gCurr k) ^ 2 := by
    simp only [dotProduct, sq]
  by_cases ht : t = 0
  · rw [nlcgDirection_def, ite_eq_left_iff.mpr (fun h ↦ (h ht).elim), dotProduct_neg, hself]
    linarith
  · rw [nlcgDirection_def, ite_eq_right_iff.mpr (fun h ↦ (ht h).elim), dotProduct_add,
      dotProduct_neg, dotProduct_smul, smul_eq_mul, hself, daiYuanBeta_def,
      max_eq_right (div_nonneg hnorm hsec.le)]
    have hdiff : (gCurr - gPrev) ⬝ᵥ dPrev = gCurr ⬝ᵥ dPrev - gPrev ⬝ᵥ dPrev := by
      simp only [dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    have hnum : (∑ k : κ, (gCurr k) ^ 2) * (gPrev ⬝ᵥ dPrev) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hnorm hprev
    have hid :
        -(∑ k : κ, (gCurr k) ^ 2) +
            (∑ k : κ, (gCurr k) ^ 2) / ((gCurr - gPrev) ⬝ᵥ dPrev) * (gCurr ⬝ᵥ dPrev) =
          (∑ k : κ, (gCurr k) ^ 2) * (gPrev ⬝ᵥ dPrev) / ((gCurr - gPrev) ⬝ᵥ dPrev) := by
      have hne : (gCurr - gPrev) ⬝ᵥ dPrev ≠ 0 := hsec.ne'
      field_simp [hne]
      rw [hdiff]
      ring
    rw [hid]
    exact div_nonpos_of_nonpos_of_nonneg hnum hsec.le

/-- Unconditional Dai–Yuan descent property (`paper_AISTATS2024_CameraReady_476.tex:867`,
Dai–Yuan 1999): if `t = 0` or `g^{(t-1)} \cdot d^{(t-1)} \le 0`, then
`g^{(t)} \cdot d^{(t)} \le 0` under the nonzero secant denominator guard
`(g^{(t)} - g^{(t-1)}) \cdot d^{(t-1)} \ne 0` ensuring well-defined division in `\eqref{beta DY}`,
without requiring `(g^{(t)} - g^{(t-1)}) \cdot d^{(t-1)} > 0`, since `\beta^{DY}_t = 0` whenever
`(g^{(t)} - g^{(t-1)}) \cdot d^{(t-1)} < 0`. -/
theorem nlcgDirection_dotProduct_nonpos_of_prev {κ : Type*} [Fintype κ] (t : ℕ)
    (gPrev gCurr dPrev : κ → ℝ) (hprev : t = 0 ∨ gPrev ⬝ᵥ dPrev ≤ 0)
    (hsec_ne : t ≠ 0 → (gCurr - gPrev) ⬝ᵥ dPrev ≠ 0) :
    gCurr ⬝ᵥ nlcgDirection t gPrev gCurr dPrev ≤ 0 := by
  have hnorm : 0 ≤ ∑ k : κ, (gCurr k) ^ 2 := Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  have hself : gCurr ⬝ᵥ gCurr = ∑ k : κ, (gCurr k) ^ 2 := by
    simp only [dotProduct, sq]
  by_cases ht : t = 0
  · subst ht
    rw [nlcgDirection_zero, dotProduct_neg, hself]
    linarith
  · have hp : gPrev ⬝ᵥ dPrev ≤ 0 := hprev.resolve_left ht
    by_cases hsec : 0 < (gCurr - gPrev) ⬝ᵥ dPrev
    · exact nlcgDirection_dotProduct_nonpos t gPrev gCurr dPrev hp hsec
    · have hsec_neg : (gCurr - gPrev) ⬝ᵥ dPrev < 0 :=
        lt_of_le_of_ne (not_lt.mp hsec) (hsec_ne ht)
      have hbeta : daiYuanBeta gPrev gCurr dPrev = 0 := by
        rw [daiYuanBeta_def]
        exact max_eq_left (div_nonpos_of_nonneg_of_nonpos hnorm hsec_neg.le)
      rw [nlcgDirection_def, ite_eq_right_iff.mpr (fun h ↦ (ht h).elim), hbeta, zero_smul,
        add_zero, dotProduct_neg, hself]
      linarith

/-- Preconditioned gradient `D^{-1} \nabla_\delta f_N` restricted to the active free set
`\mathbf{Free}(L)` (`paper_AISTATS2024_CameraReady_476.tex:449`, Algorithm 2 lines 935–938,
correcting the printed `k \in \mathbf{Free}(L^{(t)})` typo in line 938 to zero out
`k \notin \mathbf{Free}(L^{(t)})`). -/
def precondFreeGrad (p : ℕ) (S L Q : Matrix (Fin p) (Fin p) ℝ)
    (epsTilde w : Fin (p * (p - 1) / 2) → ℝ) (γ lam : ℝ)
    (delta : Fin (p * (p - 1) / 2) → ℝ) : Fin (p * (p - 1) / 2) → ℝ := by
  classical
  exact fun k ↦
    if k ∈ freeSet p S L Q lam then
      paramNewtonGrad p S Q epsTilde w γ lam delta k / precondDiag p Q epsTilde k
    else 0

lemma precondFreeGrad_apply (p : ℕ) (S L Q : Matrix (Fin p) (Fin p) ℝ)
    (epsTilde w : Fin (p * (p - 1) / 2) → ℝ) (γ lam : ℝ)
    (delta : Fin (p * (p - 1) / 2) → ℝ) (k : Fin (p * (p - 1) / 2))
    [Decidable (k ∈ freeSet p S L Q lam)] :
    precondFreeGrad p S L Q epsTilde w γ lam delta k =
      if k ∈ freeSet p S L Q lam then
        paramNewtonGrad p S Q epsTilde w γ lam delta k / precondDiag p Q epsTilde k
      else 0 := by
  unfold precondFreeGrad
  split_ifs <;> rfl

lemma precondFreeGrad_eq_zero_of_not_mem_freeSet (p : ℕ) (S L Q : Matrix (Fin p) (Fin p) ℝ)
    (epsTilde w : Fin (p * (p - 1) / 2) → ℝ) (γ lam : ℝ)
    (delta : Fin (p * (p - 1) / 2) → ℝ) {k : Fin (p * (p - 1) / 2)}
    (hk : k ∉ freeSet p S L Q lam) :
    precondFreeGrad p S L Q epsTilde w γ lam delta k = 0 := by
  simp [precondFreeGrad, hk]

/-- Single projected NLCG inner iteration `\delta^{(t+1)} = \max(\delta^{(t)} + \zeta d, -w)`
(`\eqref{CG}`, `paper_AISTATS2024_CameraReady_476.tex:841-844`, Algorithm 2 line 940). -/
def nlcgInnerStep {κ : Type*} (w delta d : κ → ℝ) (zeta : ℝ) : κ → ℝ :=
  nlcgProj w (delta + zeta • d)

lemma nlcgInnerStep_def {κ : Type*} (w delta d : κ → ℝ) (zeta : ℝ) :
    nlcgInnerStep w delta d zeta = nlcgProj w (delta + zeta • d) := by
  simp [nlcgInnerStep]

/-- Every projected NLCG inner iterate satisfies `\delta^{(t+1)} + w \ge 0` (Algorithm 2). -/
theorem nlcgInnerStep_mem_box {κ : Type*} (w delta d : κ → ℝ) (zeta : ℝ) (k : κ) :
    0 ≤ nlcgInnerStep w delta d zeta k + w k := by
  rw [nlcgInnerStep_def]
  exact nlcgProj_mem_box w (delta + zeta • d) k

/-- Non-free coordinate invariance in the inner Dai–Yuan NLCG loop (Subsection 3.3,
`paper_AISTATS2024_CameraReady_476.tex:449`, Algorithm 2 lines 938–940): for
`k \notin \mathbf{Free}(L)`, if `w_k \ge 0`, `\delta^{(t)}_k = 0`, and `d^{(t-1)}_k = 0`, then
both the search direction `d^{(t)}_k` and the projected update `\delta^{(t+1)}_k` vanish. -/
theorem nlcgInnerStep_eq_zero_of_not_mem_freeSet (p : ℕ) (S L Q : Matrix (Fin p) (Fin p) ℝ)
    (epsTilde w : Fin (p * (p - 1) / 2) → ℝ) (γ lam : ℝ)
    (delta : Fin (p * (p - 1) / 2) → ℝ) (t : ℕ)
    (gPrev dPrev : Fin (p * (p - 1) / 2) → ℝ) (zeta : ℝ)
    {k : Fin (p * (p - 1) / 2)} (hk : k ∉ freeSet p S L Q lam)
    (hw : 0 ≤ w k) (hdelta : delta k = 0) (hdPrev : dPrev k = 0) :
    nlcgDirection t gPrev (precondFreeGrad p S L Q epsTilde w γ lam delta) dPrev k = 0 ∧
      nlcgInnerStep w delta
        (nlcgDirection t gPrev (precondFreeGrad p S L Q epsTilde w γ lam delta) dPrev) zeta k =
          0 := by
  set gCurr := precondFreeGrad p S L Q epsTilde w γ lam delta
  have hgCurr : gCurr k = 0 :=
    precondFreeGrad_eq_zero_of_not_mem_freeSet p S L Q epsTilde w γ lam delta hk
  have hd : nlcgDirection t gPrev gCurr dPrev k = 0 := by
    rw [nlcgDirection_def]
    split_ifs <;> simp [hgCurr, hdPrev]
  refine ⟨hd, ?_⟩
  rw [nlcgInnerStep_def, nlcgProj_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    hdelta, hd, mul_zero, add_zero]
  exact max_eq_left (neg_nonpos.mpr hw)

/-- Trajectory invariants of the projected & preconditioned Dai–Yuan NLCG inner loop
(Algorithm 2, `paper_AISTATS2024_CameraReady_476.tex:923-944`): initialized at `\delta^{(0)} = 0`
with `w \ge 0`, every iterate `\delta^{(t)}` remains feasible (`w + \delta^{(t)} \ge 0`) and both
`d^{(t)}_k = 0` and `\delta^{(t)}_k = 0` hold for every non-free index
`k \notin \mathbf{Free}(L)`. -/
theorem nlcgInnerLoop_invariants (p : ℕ) (S L Q : Matrix (Fin p) (Fin p) ℝ)
    (epsTilde w : Fin (p * (p - 1) / 2) → ℝ) (γ lam : ℝ)
    (hw : ∀ k, 0 ≤ w k)
    (deltaSeq dSeq : ℕ → Fin (p * (p - 1) / 2) → ℝ) (zetaSeq : ℕ → ℝ)
    (hdelta0 : deltaSeq 0 = 0)
    (hd_step : ∀ t, dSeq t =
      nlcgDirection t
        (precondFreeGrad p S L Q epsTilde w γ lam (deltaSeq (t - 1)))
        (precondFreeGrad p S L Q epsTilde w γ lam (deltaSeq t))
        (dSeq (t - 1)))
    (hdelta_step : ∀ t, deltaSeq (t + 1) =
      nlcgInnerStep w (deltaSeq t) (dSeq t) (zetaSeq t)) :
    ∀ t : ℕ,
      (∀ k, 0 ≤ w k + deltaSeq t k) ∧
        (∀ k ∉ freeSet p S L Q lam, deltaSeq t k = 0 ∧ dSeq t k = 0) := by
  have hmain : ∀ t : ℕ,
      (∀ k, 0 ≤ w k + deltaSeq t k) ∧
        (∀ k ∉ freeSet p S L Q lam, deltaSeq t k = 0) ∧
        (∀ k ∉ freeSet p S L Q lam, dSeq t k = 0) := by
    intro t
    induction t with
    | zero =>
      have hfeas0 : ∀ k, 0 ≤ w k + deltaSeq 0 k := fun k ↦ by
        simp [hdelta0, hw k]
      have hsupp0 : ∀ k ∉ freeSet p S L Q lam, deltaSeq 0 k = 0 := fun k _ ↦ by
        simp [hdelta0]
      refine ⟨hfeas0, hsupp0, fun k hk ↦ ?_⟩
      rw [hd_step 0, nlcgDirection_zero, Pi.neg_apply,
        precondFreeGrad_eq_zero_of_not_mem_freeSet p S L Q epsTilde w γ lam (deltaSeq 0) hk,
        neg_zero]
    | succ t ih =>
      obtain ⟨_, hsupp_t, hd_t⟩ := ih
      have hfeas_succ : ∀ k, 0 ≤ w k + deltaSeq (t + 1) k := fun k ↦ by
        rw [hdelta_step t, add_comm]
        exact nlcgInnerStep_mem_box w (deltaSeq t) (dSeq t) (zetaSeq t) k
      have hsupp_succ : ∀ k ∉ freeSet p S L Q lam, deltaSeq (t + 1) k = 0 := by
        intro k hk
        rw [hdelta_step t, nlcgInnerStep_def, nlcgProj_apply, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, hsupp_t k hk, hd_t k hk, mul_zero, add_zero]
        exact max_eq_left (neg_nonpos.mpr (hw k))
      refine ⟨hfeas_succ, hsupp_succ, fun k hk ↦ ?_⟩
      rw [hd_step (t + 1), Nat.add_sub_cancel, nlcgDirection_succ, Pi.add_apply, Pi.neg_apply,
        Pi.smul_apply, smul_eq_mul,
        precondFreeGrad_eq_zero_of_not_mem_freeSet p S L Q epsTilde w γ lam (deltaSeq (t + 1)) hk,
        hd_t k hk, mul_zero, neg_zero, add_zero]
  exact fun t ↦ ⟨(hmain t).1, fun k hk ↦ ⟨(hmain t).2.1 k hk, (hmain t).2.2 k hk⟩⟩

/-- Every iterate of the Dai–Yuan NLCG direction sequence `d^{(t)}` is a descent direction at
`g^{(t)}` (`g^{(t)} \cdot d^{(t)} \le 0` for all `t`,
`paper_AISTATS2024_CameraReady_476.tex:867`), under the nonvanishing secant denominator guard
`(g^{(t+1)} - g^{(t)}) \cdot d^{(t)} \ne 0` ensuring well-defined division in `\eqref{beta DY}`. -/
theorem nlcgInnerLoop_descent {κ : Type*} [Fintype κ] (gSeq dSeq : ℕ → κ → ℝ)
    (hd_step : ∀ t, dSeq t = nlcgDirection t (gSeq (t - 1)) (gSeq t) (dSeq (t - 1)))
    (hsec_ne : ∀ t, (gSeq (t + 1) - gSeq t) ⬝ᵥ dSeq t ≠ 0) :
    ∀ t : ℕ, gSeq t ⬝ᵥ dSeq t ≤ 0 := by
  intro t
  induction t with
  | zero =>
    rw [hd_step 0]
    exact nlcgDirection_dotProduct_nonpos_of_prev 0 (gSeq (0 - 1)) (gSeq 0) (dSeq (0 - 1))
      (Or.inl rfl) (fun h ↦ (h rfl).elim)
  | succ t ih =>
    rw [hd_step (t + 1), Nat.add_sub_cancel]
    exact nlcgDirection_dotProduct_nonpos_of_prev (t + 1) (gSeq t) (gSeq (t + 1)) (dSeq t)
      (Or.inr ih) (fun _ ↦ hsec_ne t)

/-- Single NewGLE outer iteration `L^{(t+1)} = L^{(t)} + \alpha \mathcal{P}(\delta^{(t)})`
(`\eqref{eq:linesearch}`, `paper_AISTATS2024_CameraReady_476.tex:382-385`, Algorithm 1 line 470).
-/
def newgleOuterStep (p : ℕ) (L : Matrix (Fin p) (Fin p) ℝ)
    (delta : Fin (p * (p - 1) / 2) → ℝ) (alpha : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  L + alpha • laplacianParam p delta

lemma newgleOuterStep_def (p : ℕ) (L : Matrix (Fin p) (Fin p) ℝ)
    (delta : Fin (p * (p - 1) / 2) → ℝ) (alpha : ℝ) :
    newgleOuterStep p L delta alpha = L + alpha • laplacianParam p delta := by
  simp [newgleOuterStep]

/-- Damped Newton updates `L^{(t)} + \alpha \mathcal{P}(\delta)` with `\alpha \in [0, 1]` and
`\delta \ge -w` remain in `\mathcal{F}`
(`paper_AISTATS2024_CameraReady_476.tex:382-385`, Algorithm 1 line 470). -/
theorem newgleOuterStep_mem_feasible (p : ℕ) {w delta : Fin (p * (p - 1) / 2) → ℝ}
    (hw : ∀ k, 0 ≤ w k) (hdelta : ∀ k, -w k ≤ delta k)
    {alpha : ℝ} (halpha0 : 0 ≤ alpha) (halpha1 : alpha ≤ 1) :
    newgleOuterStep p (laplacianParam p w) delta alpha ∈ feasibleLaplacianSet p := by
  rw [newgleOuterStep_def, ← map_smul (laplacianParam p) alpha delta,
    ← map_add (laplacianParam p) w (alpha • delta), laplacianParam_mem_feasible_iff]
  intro k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : 0 ≤ (1 - alpha) * w k := mul_nonneg (sub_nonneg.mpr halpha1) (hw k)
  have h2 : 0 ≤ alpha * (w k + delta k) := mul_nonneg halpha0 (by linarith [hdelta k])
  linarith

end PreconditionerAndNLCG

end Papers.arxiv_2302_06434
