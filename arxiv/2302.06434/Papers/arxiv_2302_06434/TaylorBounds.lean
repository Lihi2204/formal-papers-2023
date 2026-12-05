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

import PaperLib.Analysis.Matrix.HermitianInverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Papers.arxiv_2302_06434.NLCGAndPreconditioner
import TauCeti.Analysis.Matrix.Frobenius

/-!
# MCP Segment Inequality and Second-Order Smooth Taylor Bounds (`arXiv:2302.06434v3`)

Exact segment concavity bound for the scalar and matrix MCP penalties (`\eqref{eq:OmegaAdvantage}`),
uniform Frobenius norm bound on subproblem steps achieving `G(\Delta) \le G(0)`, positive
definiteness along small feasible rays, and the exact second-order Taylor upper bound along
feasible directions for Medvedovsky–Treister–Routtenberg (`arXiv:2302.06434v3`).

## Main declarations

- `mcpScalar_segment_le`, `mcpMatrixPenalty_segment_le`: exact segment concavity bound for the
  scalar and matrix MCP penalties (`\eqref{eq:OmegaAdvantage}`).
- `mul_frobenius_sq_le_of_posSemidef_sub`,
  `dotProduct_mulVec_le_mul_frobenius_sq_of_sub_posSemidef`: Loewner quadratic-form bounds on
  vectorized matrices.
- `subproblemNormBound`, `subproblem_minimizer_norm_le`: uniform Frobenius norm bound on
  subproblem steps achieving `G(\Delta) \le G(0)`.
- `posDef_add_smul_of_norm_le`, `smoothObj_add_smul_le`: spectral stability and exact second-order
  Taylor upper bound on the smooth Gaussian MLE objective along feasible segments.

## Source correspondence

Corresponds to Subsection D.4 (`\label{sec10:decrease}`, `\eqref{eq:OmegaAdvantage}`,
`\eqref{eq:Temp50}`, `paper_AISTATS2024_CameraReady_476.tex:1059-1138`) of
`paper_AISTATS2024_CameraReady_476.tex` (`arXiv:2302.06434v3`).
-/

public section

noncomputable section

namespace Papers.arxiv_2302_06434

open scoped Matrix BigOperators Kronecker Matrix.Norms.Frobenius InnerProductSpace

/-! ### MCP Segment Bound and Smooth Second-Order Taylor Estimate -/

section SegmentAndTaylorBounds

private lemma mcpScalar_add_sq_div {γ lam t : ℝ} (hγ : 0 < γ) (ht : 0 ≤ t) :
    mcpScalar γ lam t + t ^ 2 / (2 * γ) =
      lam * t + (max (t - γ * lam) 0) ^ 2 / (2 * γ) := by
  by_cases hle : t ≤ γ * lam
  · have habs : |t| ≤ γ * lam := by rw [abs_of_nonneg ht]; exact hle
    rw [mcpScalar_of_le habs, abs_of_nonneg ht, max_eq_right (sub_nonpos.mpr hle)]
    ring
  · push Not at hle
    have habs : γ * lam < |t| := by rw [abs_of_nonneg ht]; exact hle
    rw [mcpScalar_of_gt habs, max_eq_left (sub_nonneg.mpr hle.le)]
    field_simp [hγ.ne']
    ring

/-- Segment convexity residual bound for the scalar MCP penalty: for `0 < \gamma`,
`\lambda \in \mathbb{R}`, `x, y \ge 0`, and `\alpha \in [0, 1]`,
`MCP((1 - \alpha) x + \alpha y) \le (1 - \alpha) MCP(x) + \alpha MCP(y) +
\frac{\alpha (1 - \alpha)}{2\gamma} (y - x)^2`. -/
theorem mcpScalar_segment_le {γ lam x y α : ℝ} (hγ : 0 < γ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    mcpScalar γ lam ((1 - α) * x + α * y) ≤
      (1 - α) * mcpScalar γ lam x + α * mcpScalar γ lam y +
        (α * (1 - α) / (2 * γ)) * (y - x) ^ 2 := by
  set z : ℝ := (1 - α) * x + α * y
  have hz : 0 ≤ z := add_nonneg (mul_nonneg (sub_nonneg.mpr hα1) hx) (mul_nonneg hα0 hy)
  set a : ℝ := max (x - γ * lam) 0
  set b : ℝ := max (y - γ * lam) 0
  set c : ℝ := max (z - γ * lam) 0
  have ha0 : 0 ≤ a := le_max_right _ _
  have hb0 : 0 ≤ b := le_max_right _ _
  have hc0 : 0 ≤ c := le_max_right _ _
  have hc_le : c ≤ (1 - α) * a + α * b := by
    refine max_le ?_ (add_nonneg (mul_nonneg (sub_nonneg.mpr hα1) ha0) (mul_nonneg hα0 hb0))
    have h1 : x - γ * lam ≤ a := le_max_left _ _
    have h2 : y - γ * lam ≤ b := le_max_left _ _
    have hz_eq : z - γ * lam = (1 - α) * (x - γ * lam) + α * (y - γ * lam) := by
      dsimp only [z]; ring
    rw [hz_eq]
    exact add_le_add (mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hα1))
      (mul_le_mul_of_nonneg_left h2 hα0)
  have hsq1 : c ^ 2 ≤ ((1 - α) * a + α * b) ^ 2 := by nlinarith
  have hsq2 : ((1 - α) * a + α * b) ^ 2 ≤ (1 - α) * a ^ 2 + α * b ^ 2 := by
    have hdiff : (1 - α) * a ^ 2 + α * b ^ 2 - ((1 - α) * a + α * b) ^ 2 =
        α * (1 - α) * (a - b) ^ 2 := by ring
    have hnn : 0 ≤ α * (1 - α) * (a - b) ^ 2 :=
      mul_nonneg (mul_nonneg hα0 (sub_nonneg.mpr hα1)) (sq_nonneg _)
    linarith
  have hsq : c ^ 2 ≤ (1 - α) * a ^ 2 + α * b ^ 2 := hsq1.trans hsq2
  have hz_id := mcpScalar_add_sq_div (lam := lam) hγ hz
  have hx_id := mcpScalar_add_sq_div (lam := lam) hγ hx
  have hy_id := mcpScalar_add_sq_div (lam := lam) hγ hy
  have hquad_div : c ^ 2 / (2 * γ) ≤
      (1 - α) * (a ^ 2 / (2 * γ)) + α * (b ^ 2 / (2 * γ)) := by
    rw [show (1 - α) * (a ^ 2 / (2 * γ)) + α * (b ^ 2 / (2 * γ)) =
        ((1 - α) * a ^ 2 + α * b ^ 2) / (2 * γ) by ring]
    exact div_le_div_of_nonneg_right hsq (by positivity)
  have hlin_eq : lam * z = (1 - α) * (lam * x) + α * (lam * y) := by
    dsimp only [z]; ring
  have hmcp_conv : mcpScalar γ lam z + z ^ 2 / (2 * γ) ≤
      (1 - α) * (mcpScalar γ lam x + x ^ 2 / (2 * γ)) +
        α * (mcpScalar γ lam y + y ^ 2 / (2 * γ)) := by
    rw [hz_id, hx_id, hy_id]
    dsimp only [a, b, c] at hquad_div
    linarith
  have hsq_id : (1 - α) * (x ^ 2 / (2 * γ)) + α * (y ^ 2 / (2 * γ)) - z ^ 2 / (2 * γ) =
      (α * (1 - α) / (2 * γ)) * (y - x) ^ 2 := by
    dsimp only [z]
    field_simp [hγ.ne']
    ring
  rw [mul_add, mul_add] at hmcp_conv
  linarith

/-- Matrix MCP segment inequality (`\eqref{eq:OmegaAdvantage}`,
`paper_AISTATS2024_CameraReady_476.tex:1115-1122`): for `L, L + \Delta \in \mathcal{F}`,
`\gamma > 0`, `\lambda \in \mathbb{R}`, and `0 \le \alpha \le 1`,
`\rho_{MCP}(L + \alpha \Delta) \le (1 - \alpha) \rho_{MCP}(L) + \alpha \rho_{MCP}(L + \Delta) +
\frac{\alpha (1 - \alpha)}{2\gamma} \|\Delta\|_F^2`, and for `\alpha < 1`,
`-\frac{\alpha}{1-\alpha}(\rho_{MCP}(L+\Delta)-\rho_{MCP}(L+\alpha\Delta)) +
\rho_{MCP}(L+\alpha\Delta) - \rho_{MCP}(L) \le \frac{\alpha}{2\gamma}\|\Delta\|_F^2`. -/
theorem mcpMatrixPenalty_segment_le {p : ℕ} {γ lam α : ℝ}
    {L Δ : Matrix (Fin p) (Fin p) ℝ} (hγ : 0 < γ)
    (hL : L ∈ feasibleLaplacianSet p) (hLΔ : L + Δ ∈ feasibleLaplacianSet p)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    mcpMatrixPenalty γ lam (L + α • Δ) ≤
        (1 - α) * mcpMatrixPenalty γ lam L + α * mcpMatrixPenalty γ lam (L + Δ) +
          (α * (1 - α) / (2 * γ)) * ‖Δ‖ ^ 2 ∧
      (α < 1 →
        -(α / (1 - α)) * (mcpMatrixPenalty γ lam (L + Δ) - mcpMatrixPenalty γ lam (L + α • Δ)) +
            mcpMatrixPenalty γ lam (L + α • Δ) - mcpMatrixPenalty γ lam L ≤
          (α / (2 * γ)) * ‖Δ‖ ^ 2) := by
  have hmain : mcpMatrixPenalty γ lam (L + α • Δ) ≤
      (1 - α) * mcpMatrixPenalty γ lam L + α * mcpMatrixPenalty γ lam (L + Δ) +
        (α * (1 - α) / (2 * γ)) * ‖Δ‖ ^ 2 := by
    rw [mcpMatrixPenalty_def, mcpMatrixPenalty_def, mcpMatrixPenalty_def,
      frobenius_norm_sq_eq_vec_dotProduct]
    have hnorm_ge :
        ∑ i : Fin p, ∑ j : Fin p, (if i ≠ j then (Δ i j) ^ 2 else 0) ≤ Δ.vec ⬝ᵥ Δ.vec := by
      simp only [dotProduct, Matrix.vec, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      split_ifs
      · simp [sq]
      · exact mul_self_nonneg _
    have hterm : ∀ i j : Fin p,
        (if i ≠ j then mcpScalar γ lam ((L + α • Δ) i j) else 0) ≤
          (1 - α) * (if i ≠ j then mcpScalar γ lam (L i j) else 0) +
          α * (if i ≠ j then mcpScalar γ lam ((L + Δ) i j) else 0) +
          (α * (1 - α) / (2 * γ)) * (if i ≠ j then (Δ i j) ^ 2 else 0) := by
      intro i j
      split_ifs with hij
      · have hx : 0 ≤ -L i j := neg_nonneg.mpr (hL.2.1 i j hij)
        have hy : 0 ≤ -(L + Δ) i j := neg_nonneg.mpr (hLΔ.2.1 i j hij)
        have hcomb : -((L + α • Δ) i j) = (1 - α) * (-L i j) + α * (-(L + Δ) i j) := by
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          ring
        have hdiff_sq : (-(L + Δ) i j - -L i j) ^ 2 = (Δ i j) ^ 2 := by
          simp only [Matrix.add_apply]
          ring
        have hseg := mcpScalar_segment_le (lam := lam) hγ hx hy hα0 hα1
        rw [← hcomb, mcpScalar_neg, hdiff_sq] at hseg
        rw [← mcpScalar_neg γ lam (L i j), ← mcpScalar_neg γ lam ((L + Δ) i j)]
        exact hseg
      · norm_num
    calc ∑ i : Fin p, ∑ j : Fin p, (if i ≠ j then mcpScalar γ lam ((L + α • Δ) i j) else 0)
        ≤ ∑ i : Fin p, ∑ j : Fin p,
            ((1 - α) * (if i ≠ j then mcpScalar γ lam (L i j) else 0) +
             α * (if i ≠ j then mcpScalar γ lam ((L + Δ) i j) else 0) +
             (α * (1 - α) / (2 * γ)) * (if i ≠ j then (Δ i j) ^ 2 else 0)) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
      _ = (1 - α) * ∑ i : Fin p, ∑ j : Fin p, (if i ≠ j then mcpScalar γ lam (L i j) else 0) +
          α * ∑ i : Fin p, ∑ j : Fin p, (if i ≠ j then mcpScalar γ lam ((L + Δ) i j) else 0) +
          (α * (1 - α) / (2 * γ)) *
            ∑ i : Fin p, ∑ j : Fin p, (if i ≠ j then (Δ i j) ^ 2 else 0) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (1 - α) * ∑ i : Fin p, ∑ j : Fin p, (if i ≠ j then mcpScalar γ lam (L i j) else 0) +
          α * ∑ i : Fin p, ∑ j : Fin p, (if i ≠ j then mcpScalar γ lam ((L + Δ) i j) else 0) +
          (α * (1 - α) / (2 * γ)) * (Δ.vec ⬝ᵥ Δ.vec) := by
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_left hnorm_ge ?_)
          exact div_nonneg (mul_nonneg hα0 (sub_nonneg.mpr hα1)) (by positivity)
  refine ⟨hmain, fun hα_lt ↦ ?_⟩
  have h1α : 0 < 1 - α := sub_pos.mpr hα_lt
  have hid :
      -(α / (1 - α)) * (mcpMatrixPenalty γ lam (L + Δ) - mcpMatrixPenalty γ lam (L + α • Δ)) +
          mcpMatrixPenalty γ lam (L + α • Δ) - mcpMatrixPenalty γ lam L =
        (mcpMatrixPenalty γ lam (L + α • Δ) -
          ((1 - α) * mcpMatrixPenalty γ lam L + α * mcpMatrixPenalty γ lam (L + Δ))) /
          (1 - α) := by
    field_simp [h1α.ne']
    ring
  rw [hid, div_le_iff₀ h1α]
  have hrhs : (α / (2 * γ)) * ‖Δ‖ ^ 2 * (1 - α) = (α * (1 - α) / (2 * γ)) * ‖Δ‖ ^ 2 := by ring
  linarith

private lemma abs_trace_mul_le_frobenius {p : ℕ} (A B : Matrix (Fin p) (Fin p) ℝ) :
    |(A * B).trace| ≤ ‖A‖ * ‖B‖ := by
  have htr : (A * B).trace = ⟪Aᵀ, B⟫_ℝ := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
  have hnorm_t : ‖Aᵀ‖ = ‖A‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), frobenius_norm_sq_eq_vec_dotProduct,
      frobenius_norm_sq_eq_vec_dotProduct]
    simp only [dotProduct, Matrix.vec, Fintype.sum_prod_type, Matrix.transpose_apply]
    exact Finset.sum_comm
  rw [htr, ← hnorm_t]
  exact abs_real_inner_le_norm Aᵀ B

private lemma frobenius_norm_inv_posDef_le {p : ℕ} [Nonempty (Fin p)]
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosDef) {β₁ : ℝ} (hβ₁ : 0 < β₁)
    (hmin : β₁ ≤ hA.isHermitian.minEigenvalue) :
    ‖A⁻¹‖ ≤ (p : ℝ) * β₁⁻¹ := by
  set Q : Matrix (Fin p) (Fin p) ℝ := A⁻¹
  have hQpd : Q.PosDef := hA.inv
  have hQsymm : Q.IsSymm := Matrix.isHermitian_iff_isSymm.mp hQpd.isHermitian
  have hQ_max : hQpd.isHermitian.maxEigenvalue ≤ β₁⁻¹ := by
    rw [hA.maxEigenvalue_inv]
    exact inv_anti₀ hβ₁ hmin
  have hdiag : ∀ i : Fin p, Q i i ≤ β₁⁻¹ := by
    intro i
    have hq := Matrix.IsHermitian.dotProduct_le_maxEigenvalue_mul hQpd.isHermitian (Pi.single i 1)
    have h1 : (Pi.single i (1 : ℝ)) ⬝ᵥ Q *ᵥ (Pi.single i 1) = Q i i := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    have h2 : (Pi.single i (1 : ℝ)) ⬝ᵥ (Pi.single i 1) = 1 := by
      simp [dotProduct, Pi.single_apply]
    rw [h1, h2, mul_one] at hq
    exact hq.trans hQ_max
  have hentry : ∀ i j : Fin p, |Q i j| ≤ β₁⁻¹ := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have hpos : 0 ≤ Q i i := by
        simpa [dotProduct, Matrix.mulVec, Pi.single_apply, star_trivial] using
          hQpd.posSemidef.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ))
      rw [abs_of_nonneg hpos]
      exact hdiag i
    · set u : Fin p → ℝ := Pi.single i 1 + Pi.single j 1
      set v : Fin p → ℝ := Pi.single i 1 - Pi.single j 1
      have hu : 0 ≤ u ⬝ᵥ Q *ᵥ u := by
        simpa only [star_trivial] using hQpd.posSemidef.dotProduct_mulVec_nonneg u
      have hv : 0 ≤ v ⬝ᵥ Q *ᵥ v := by
        simpa only [star_trivial] using hQpd.posSemidef.dotProduct_mulVec_nonneg v
      have hu_eq : u ⬝ᵥ Q *ᵥ u = Q i i + Q j j + 2 * Q i j := by
        simp only [u, dotProduct, Matrix.mulVec, Pi.add_apply, Pi.single_apply]
        have hcol : ∀ a : Fin p,
            ∑ b : Fin p, Q a b * ((if b = i then (1 : ℝ) else 0) +
              (if b = j then 1 else 0)) = Q a i + Q a j := by
          intro a
          simp [mul_add, Finset.sum_add_distrib]
        simp_rw [hcol]
        simp [add_mul, Finset.sum_add_distrib, hQsymm.apply i j]
        ring
      have hv_eq : v ⬝ᵥ Q *ᵥ v = Q i i + Q j j - 2 * Q i j := by
        simp only [v, dotProduct, Matrix.mulVec, Pi.sub_apply, Pi.single_apply]
        have hcol : ∀ a : Fin p,
            ∑ b : Fin p, Q a b * ((if b = i then (1 : ℝ) else 0) -
              (if b = j then 1 else 0)) = Q a i - Q a j := by
          intro a
          simp [mul_sub, Finset.sum_sub_distrib]
        simp_rw [hcol]
        simp [sub_mul, Finset.sum_sub_distrib, hQsymm.apply i j]
        ring
      rw [abs_le]
      exact ⟨by linarith [hdiag i, hdiag j], by linarith [hdiag i, hdiag j]⟩
  have hsq : ‖Q‖ ^ 2 ≤ ((p : ℝ) * β₁⁻¹) ^ 2 := by
    rw [frobenius_norm_sq_eq_vec_dotProduct]
    simp only [dotProduct, Matrix.vec, Fintype.sum_prod_type]
    calc ∑ _j : Fin p, ∑ _i : Fin p, _
        ≤ ∑ _j : Fin p, ∑ _i : Fin p, (β₁⁻¹) ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
          rw [← sq, ← sq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg (Q i j), hentry i j]) (hentry i j)
      _ = ((p : ℝ) * β₁⁻¹) ^ 2 := by simp; ring
  have hrhs_nn : 0 ≤ (p : ℝ) * β₁⁻¹ := by positivity
  nlinarith [norm_nonneg Q]

/-- Lower Loewner bound `c I \preceq M` expressed in terms of the squared Frobenius norm. -/
lemma mul_frobenius_sq_le_of_posSemidef_sub {p : ℕ}
    {M : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ} {c : ℝ}
    (hM : (M - c • (1 : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ)).PosSemidef)
    (Δ : Matrix (Fin p) (Fin p) ℝ) :
    c * ‖Δ‖ ^ 2 ≤ Δ.vec ⬝ᵥ M *ᵥ Δ.vec := by
  have hnn : 0 ≤ Δ.vec ⬝ᵥ (M - c • (1 : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ)) *ᵥ Δ.vec := by
    simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg Δ.vec
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, ← frobenius_norm_sq_eq_vec_dotProduct] at hnn
  linarith

/-- Upper Loewner bound `M \preceq c I` expressed in terms of the squared Frobenius norm. -/
lemma dotProduct_mulVec_le_mul_frobenius_sq_of_sub_posSemidef {p : ℕ}
    {M : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ} {c : ℝ}
    (hM : (c • (1 : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ) - M).PosSemidef)
    (Δ : Matrix (Fin p) (Fin p) ℝ) :
    Δ.vec ⬝ᵥ M *ᵥ Δ.vec ≤ c * ‖Δ‖ ^ 2 := by
  have hnn : 0 ≤ Δ.vec ⬝ᵥ (c • (1 : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ) - M) *ᵥ Δ.vec := by
    simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg Δ.vec
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, ← frobenius_norm_sq_eq_vec_dotProduct] at hnn
  linarith

/-- Explicit uniform upper bound `R_\Delta` for the Frobenius norm of any proximal subproblem step
`\Delta` achieving `G(\Delta) \le G(0)` on the sublevel set. -/
def subproblemNormBound (p : ℕ) (S : Matrix (Fin p) (Fin p) ℝ)
    (γ lam β₁ lamMinM : ℝ) : ℝ :=
  2 * (‖S‖ + (p : ℝ) * β₁⁻¹) / lamMinM +
    2 * ((p : ℝ) ^ 2 * ((1 / 2 : ℝ) * γ * lam ^ 2)) / lamMinM + 1

lemma subproblemNormBound_def (p : ℕ) (S : Matrix (Fin p) (Fin p) ℝ)
    (γ lam β₁ lamMinM : ℝ) :
    subproblemNormBound p S γ lam β₁ lamMinM =
      2 * (‖S‖ + (p : ℝ) * β₁⁻¹) / lamMinM +
        2 * ((p : ℝ) ^ 2 * ((1 / 2 : ℝ) * γ * lam ^ 2)) / lamMinM + 1 := by
  unfold subproblemNormBound
  rfl

lemma subproblemNormBound_pos (p : ℕ) (S : Matrix (Fin p) (Fin p) ℝ)
    {γ lam β₁ lamMinM : ℝ} (hγ : 0 < γ) (hβ₁ : 0 < β₁) (hM : 0 < lamMinM) :
    0 < subproblemNormBound p S γ lam β₁ lamMinM := by
  rw [subproblemNormBound_def]
  have h1 : 0 ≤ 2 * (‖S‖ + (p : ℝ) * β₁⁻¹) / lamMinM := by positivity
  have h2 : 0 ≤ 2 * ((p : ℝ) ^ 2 * ((1 / 2 : ℝ) * γ * lam ^ 2)) / lamMinM := by positivity
  linarith

private lemma mcpScalar_le_cap {γ lam x : ℝ} (hγ : 0 < γ) :
    mcpScalar γ lam x ≤ (1 / 2 : ℝ) * γ * lam ^ 2 := by
  by_cases hx : |x| ≤ γ * lam
  · rw [mcpScalar_of_le hx]
    have hsq : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    have hdiff : (1 / 2 : ℝ) * γ * lam ^ 2 - (lam * |x| - |x| ^ 2 / (2 * γ)) =
        (|x| - γ * lam) ^ 2 / (2 * γ) := by
      field_simp [hγ.ne']
      ring
    have hnn : 0 ≤ (|x| - γ * lam) ^ 2 / (2 * γ) := by positivity
    rw [hsq]
    linarith
  · rw [mcpScalar_of_gt (not_le.mp hx)]

/-- Any step `\Delta` satisfying `G(\Delta) \le G(0)` at a point `L` with `\beta_1 \le
\lambda_{\min}(L + J)` obeys `\|\Delta\|_F \le subproblemNormBound p S \gamma \lambda \beta_1
\lambda_{\min}^M`. -/
theorem subproblem_minimizer_norm_le {p : ℕ} [Nonempty (Fin p)]
    {S L Δ : Matrix (Fin p) (Fin p) ℝ} {M : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ}
    {γ lam β₁ lamMinM : ℝ} (hγ : 0 < γ) (hlam : 0 ≤ lam) (hβ₁ : 0 < β₁)
    (hLpd : (L + Jmat p).PosDef) (hmin_eig : β₁ ≤ hLpd.isHermitian.minEigenvalue)
    (hlamMinM : 0 < lamMinM)
    (hM_lo : (M - lamMinM • (1 : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ)).PosSemidef)
    (hG : proxSubproblemObj p S L M γ lam Δ ≤ proxSubproblemObj p S L M γ lam 0) :
    ‖Δ‖ ≤ subproblemNormBound p S γ lam β₁ lamMinM := by
  set Q := (L + Jmat p)⁻¹
  have hQ_norm : ‖Q‖ ≤ (p : ℝ) * β₁⁻¹ := frobenius_norm_inv_posDef_le hLpd hβ₁ hmin_eig
  have hSQ_norm : ‖S - Q‖ ≤ ‖S‖ + (p : ℝ) * β₁⁻¹ :=
    (norm_sub_le S Q).trans (add_le_add le_rfl hQ_norm)
  have htr : |(Δ * (S - Q)).trace| ≤ (‖S‖ + (p : ℝ) * β₁⁻¹) * ‖Δ‖ :=
    (abs_trace_mul_le_frobenius Δ (S - Q)).trans
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hSQ_norm (norm_nonneg Δ))
  have hpen_nn : 0 ≤ mcpMatrixPenalty γ lam (L + Δ) := by
    rw [mcpMatrixPenalty_def]
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
    split_ifs
    · exact mcpScalar_nonneg hγ hlam
    · exact le_rfl
  have hpen_ub : mcpMatrixPenalty γ lam L ≤ (p : ℝ) ^ 2 * ((1 / 2 : ℝ) * γ * lam ^ 2) := by
    rw [mcpMatrixPenalty_def]
    calc ∑ i : Fin p, ∑ j : Fin p, (if i ≠ j then mcpScalar γ lam (L i j) else 0)
        ≤ ∑ _i : Fin p, ∑ _j : Fin p, ((1 / 2 : ℝ) * γ * lam ^ 2) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          split_ifs
          · exact mcpScalar_le_cap hγ
          · positivity
      _ = (p : ℝ) ^ 2 * ((1 / 2 : ℝ) * γ * lam ^ 2) := by simp [sq, mul_assoc]
  have hquad := mul_frobenius_sq_le_of_posSemidef_sub hM_lo Δ
  rw [proxSubproblemObj_def, proxSubproblemObj_def, Matrix.zero_mul, Matrix.trace_zero,
    Matrix.vec_zero, Matrix.mulVec_zero, dotProduct_zero, mul_zero, add_zero, add_zero,
    add_zero] at hG
  have htr_lb : -(‖S‖ + (p : ℝ) * β₁⁻¹) * ‖Δ‖ ≤ (Δ * (S - Q)).trace := by
    linarith [(abs_le.mp htr).1]
  have hquad_ineq : (1 / 2 : ℝ) * lamMinM * ‖Δ‖ ^ 2 ≤
      (‖S‖ + (p : ℝ) * β₁⁻¹) * ‖Δ‖ + (p : ℝ) ^ 2 * ((1 / 2 : ℝ) * γ * lam ^ 2) := by
    nlinarith
  set A : ℝ := 2 * (‖S‖ + (p : ℝ) * β₁⁻¹) / lamMinM
  set B : ℝ := 2 * ((p : ℝ) ^ 2 * ((1 / 2 : ℝ) * γ * lam ^ 2)) / lamMinM
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  have hquad2 : ‖Δ‖ ^ 2 ≤ A * ‖Δ‖ + B := by
    have hmul := mul_le_mul_of_nonneg_left hquad_ineq (div_nonneg zero_le_two hlamMinM.le)
    have hlhs : (2 / lamMinM) * ((1 / 2 : ℝ) * lamMinM * ‖Δ‖ ^ 2) = ‖Δ‖ ^ 2 := by
      field_simp [hlamMinM.ne']
    have hrhs : (2 / lamMinM) *
        ((‖S‖ + (p : ℝ) * β₁⁻¹) * ‖Δ‖ + (p : ℝ) ^ 2 * ((1 / 2 : ℝ) * γ * lam ^ 2)) =
        A * ‖Δ‖ + B := by
      dsimp only [A, B]
      field_simp [hlamMinM.ne']
    linarith
  by_contra hlt
  push Not at hlt
  rw [subproblemNormBound_def] at hlt
  have h1 : 1 < ‖Δ‖ := by linarith
  have hB_le : B ≤ B * ‖Δ‖ := le_mul_of_one_le_right hB h1.le
  have hsum_lt : A + B < ‖Δ‖ := by linarith
  have hprod : (A + B) * ‖Δ‖ < ‖Δ‖ ^ 2 := by nlinarith
  nlinarith

private lemma abs_dotProduct_mulVec_le_frobenius {p : ℕ}
    (Δ : Matrix (Fin p) (Fin p) ℝ) (x : Fin p → ℝ) :
    |x ⬝ᵥ Δ *ᵥ x| ≤ ‖Δ‖ * (x ⬝ᵥ x) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin p × Fin p))
    (fun ij ↦ Δ ij.1 ij.2) (fun ij ↦ x ij.1 * x ij.2)
  have hlhs : ∑ ij : Fin p × Fin p, Δ ij.1 ij.2 * (x ij.1 * x ij.2) = x ⬝ᵥ Δ *ᵥ x := by
    rw [Fintype.sum_prod_type]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hsum_Δ : ∑ ij : Fin p × Fin p, (Δ ij.1 ij.2) ^ 2 = ‖Δ‖ ^ 2 := by
    calc ∑ ij : Fin p × Fin p, (Δ ij.1 ij.2) ^ 2
        = ∑ i : Fin p, ∑ j : Fin p, (Δ i j) ^ 2 := Fintype.sum_prod_type _
      _ = ∑ j : Fin p, ∑ i : Fin p, Δ i j * Δ i j := by
          rw [Finset.sum_comm]
          simp only [sq]
      _ = ‖Δ‖ ^ 2 := by
          rw [frobenius_norm_sq_eq_vec_dotProduct, dotProduct, Fintype.sum_prod_type]
          rfl
  have hsum_x : ∑ ij : Fin p × Fin p, (x ij.1 * x ij.2) ^ 2 = (x ⬝ᵥ x) ^ 2 := by
    rw [Fintype.sum_prod_type]
    have h1 : ∑ i : Fin p, ∑ j : Fin p, (x i * x j) ^ 2 =
        (∑ i : Fin p, x i ^ 2) * (∑ j : Fin p, x j ^ 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hdot : x ⬝ᵥ x = ∑ i : Fin p, x i ^ 2 := by simp [dotProduct, sq]
    rw [h1, ← hdot, sq]
  rw [hlhs, hsum_Δ, hsum_x, ← mul_pow] at hcs
  have hrhs_nn : 0 ≤ ‖Δ‖ * (x ⬝ᵥ x) :=
    mul_nonneg (norm_nonneg Δ) (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i))
  exact abs_le.mpr (abs_le_of_sq_le_sq' hcs hrhs_nn)

/-- Spectral positive-definiteness stability along bounded steps: if `L + J \succ 0` with
`\lambda_{\min}(L + J) \ge \beta_1 > 0` and `‖\Delta‖_F \le R`, then `L + s \Delta + J \succ 0`
with `\lambda_{\min}(L + s \Delta + J) \ge \beta_1 / 2` for `0 \le s \le \beta_1 / (2(R + 1))`.
-/
lemma posDef_add_smul_of_norm_le {p : ℕ} [Nonempty (Fin p)]
    {L Δ : Matrix (Fin p) (Fin p) ℝ} {β₁ R s : ℝ}
    (hL : L.IsSymm) (hΔ : Δ.IsSymm) (hLpd : (L + Jmat p).PosDef)
    (hβ₁ : 0 < β₁) (hmin : β₁ ≤ hLpd.isHermitian.minEigenvalue)
    (hR : 0 ≤ R) (hΔ_norm : ‖Δ‖ ≤ R)
    (hs0 : 0 ≤ s) (hs1 : s ≤ β₁ / (2 * (R + 1))) :
    ∃ hpd : (L + s • Δ + Jmat p).PosDef, β₁ / 2 ≤ hpd.isHermitian.minEigenvalue := by
  have hH : (L + s • Δ + Jmat p).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hL.apply i j, hΔ.apply i j, (isSymm_Jmat p).apply i j]
  have hquad_lb : ∀ x : Fin p → ℝ, (β₁ / 2) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (L + s • Δ + Jmat p) *ᵥ x := by
    intro x
    have hx_nn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
    have hL_lb : β₁ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (L + Jmat p) *ᵥ x :=
      (mul_le_mul_of_nonneg_right hmin hx_nn).trans
        (hLpd.isHermitian.minEigenvalue_mul_dotProduct_le x)
    have hΔ_bd := abs_dotProduct_mulVec_le_frobenius Δ x
    have hΔ_lb : -R * (x ⬝ᵥ x) ≤ x ⬝ᵥ Δ *ᵥ x := by
      have h1 : -(‖Δ‖ * (x ⬝ᵥ x)) ≤ x ⬝ᵥ Δ *ᵥ x := (abs_le.mp hΔ_bd).1
      have h2 : ‖Δ‖ * (x ⬝ᵥ x) ≤ R * (x ⬝ᵥ x) := mul_le_mul_of_nonneg_right hΔ_norm hx_nn
      linarith
    have hs_bd : s * R ≤ β₁ / 2 := by
      have hmul := mul_le_mul_of_nonneg_right hs1 (show 0 ≤ R + 1 by linarith)
      have heq : β₁ / (2 * (R + 1)) * (R + 1) = β₁ / 2 := by
        field_simp [show R + 1 ≠ 0 by linarith]
      have hsr : s * R ≤ s * (R + 1) := mul_le_mul_of_nonneg_left (by linarith) hs0
      linarith
    have hadd_eq : x ⬝ᵥ (L + s • Δ + Jmat p) *ᵥ x =
        x ⬝ᵥ (L + Jmat p) *ᵥ x + s * (x ⬝ᵥ Δ *ᵥ x) := by
      have hmat : L + s • Δ + Jmat p = (L + Jmat p) + s • Δ := add_right_comm L (s • Δ) (Jmat p)
      rw [hmat, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul]
    rw [hadd_eq]
    have hs_neg : -(β₁ / 2) * (x ⬝ᵥ x) ≤ s * (x ⬝ᵥ Δ *ᵥ x) := by
      calc -(β₁ / 2) * (x ⬝ᵥ x)
          ≤ -(s * R) * (x ⬝ᵥ x) := by nlinarith
        _ = s * (-R * (x ⬝ᵥ x)) := by ring
        _ ≤ s * (x ⬝ᵥ Δ *ᵥ x) := mul_le_mul_of_nonneg_left hΔ_lb hs0
    linarith
  have hpd : (L + s • Δ + Jmat p).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun x hx ↦ ?_
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
    have hxx : 0 < x ⬝ᵥ x := by
      have hle : x i₀ ^ 2 ≤ ∑ i : Fin p, x i ^ 2 :=
        Finset.single_le_sum (fun i _ ↦ sq_nonneg (x i)) (Finset.mem_univ i₀)
      have hdot : x ⬝ᵥ x = ∑ i : Fin p, x i ^ 2 := by simp [dotProduct, sq]
      nlinarith [sq_pos_of_ne_zero hi₀]
    simpa only [star_trivial] using (mul_pos (half_pos hβ₁) hxx).trans_le (hquad_lb x)
  refine ⟨hpd, ?_⟩
  obtain ⟨i₀, hi₀⟩ := (Matrix.IsHermitian.isLeast_range_eigenvalues_minEigenvalue hH).1
  set v : Fin p → ℝ := (hH.eigenvectorBasis i₀).ofLp
  have hv_norm : v ⬝ᵥ v = 1 := by
    have hn := hH.eigenvectorBasis.norm_eq_one i₀
    have hsq : ‖hH.eigenvectorBasis i₀‖ ^ 2 = v ⬝ᵥ v := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [v, dotProduct, Real.norm_eq_abs, sq]
    linarith [sq_eq_one_iff.mpr (Or.inl hn)]
  have heig : hH.eigenvalues i₀ = v ⬝ᵥ (L + s • Δ + Jmat p) *ᵥ v := by
    have hv := hH.mulVec_eigenvectorBasis i₀
    have hdot : v ⬝ᵥ ((L + s • Δ + Jmat p) *ᵥ v) =
        v ⬝ᵥ ((hH.eigenvalues i₀ : ℝ) • v) := by
      change v ⬝ᵥ ((L + s • Δ + Jmat p) *ᵥ (hH.eigenvectorBasis i₀).ofLp) = _
      rw [hv]
    rw [hdot, dotProduct_smul, hv_norm, smul_eq_mul, mul_one]
  have hres := hquad_lb v
  rw [hv_norm, mul_one, ← heig, hi₀] at hres
  exact hres

/-- Exact second-order Taylor upper bound on the smooth Gaussian MLE objective along the
half-segment `[0, \min 1 (\beta_1 / (2 (R + 1)))]` with curvature constant `4 / \beta_1^2`. -/
theorem smoothObj_add_smul_le {p : ℕ} [Nonempty (Fin p)]
    (S : Matrix (Fin p) (Fin p) ℝ) {L Δ : Matrix (Fin p) (Fin p) ℝ}
    {β₁ R α : ℝ} (hL : L.IsSymm) (hΔ : Δ.IsSymm) (hLpd : (L + Jmat p).PosDef)
    (hβ₁ : 0 < β₁) (hmin : β₁ ≤ hLpd.isHermitian.minEigenvalue)
    (hR : 0 ≤ R) (hΔ_norm : ‖Δ‖ ≤ R)
    (hα0 : 0 ≤ α) (hα1 : α ≤ β₁ / (2 * (R + 1))) :
    smoothObj p S (L + α • Δ) - smoothObj p S L ≤
      α * ((S - (L + Jmat p)⁻¹) * Δ).trace + (α ^ 2 / 2) * (4 / β₁ ^ 2) * ‖Δ‖ ^ 2 := by
  have hseg : ∀ s ∈ Set.Icc (0 : ℝ) α,
      ∃ hpd : (L + s • Δ + Jmat p).PosDef, β₁ / 2 ≤ hpd.isHermitian.minEigenvalue :=
    fun s hs ↦ posDef_add_smul_of_norm_le hL hΔ hLpd hβ₁ hmin hR hΔ_norm hs.1 (hs.2.trans hα1)
  set C₂ : ℝ := 4 / β₁ ^ 2
  set φ : ℝ → ℝ := fun s ↦ smoothObj p S (L + s • Δ)
  set φ' : ℝ → ℝ := fun s ↦ ((S - (L + s • Δ + Jmat p)⁻¹) * Δ).trace
  have hφ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) α, HasDerivAt φ (φ' s) s :=
    fun s hs ↦ hasDerivAt_smoothObj_line S L Δ (hseg s hs).1
  have hφ'_deriv : ∀ s ∈ Set.Icc (0 : ℝ) α,
      HasDerivAt φ' (((L + s • Δ + Jmat p)⁻¹ * Δ * (L + s • Δ + Jmat p)⁻¹ * Δ).trace) s :=
    fun s hs ↦ hasDerivAt_smoothObj_line_deriv S L Δ (hseg s hs).1
  have hφ''_le : ∀ s ∈ Set.Icc (0 : ℝ) α,
      ((L + s • Δ + Jmat p)⁻¹ * Δ * (L + s • Δ + Jmat p)⁻¹ * Δ).trace ≤ C₂ * ‖Δ‖ ^ 2 := by
    intro s hs
    obtain ⟨hpd_s, hmin_s⟩ := hseg s hs
    rw [hessian_smoothObj_line_eq_kronecker hΔ hpd_s]
    have hQ_max : hpd_s.inv.isHermitian.maxEigenvalue ≤ (β₁ / 2)⁻¹ := by
      rw [hpd_s.maxEigenvalue_inv]
      exact inv_anti₀ (half_pos hβ₁) hmin_s
    have hkb := (kronecker_quadratic_bound hpd_s.inv (inv_nonneg.mpr (half_pos hβ₁).le)
      fun {_} ↦ hQ_max).2 Δ
    have hC₂_eq : ((β₁ / 2)⁻¹) ^ 2 = C₂ := by
      dsimp only [C₂]
      field_simp [hβ₁.ne']
      norm_num
    rwa [hC₂_eq] at hkb
  have hφ'_le : ∀ s ∈ Set.Icc (0 : ℝ) α, φ' s - φ' 0 ≤ C₂ * ‖Δ‖ ^ 2 * s := by
    intro s hs
    have hconv : Convex ℝ (Set.Icc (0 : ℝ) α) := convex_Icc 0 α
    have hcont : ContinuousOn φ' (Set.Icc (0 : ℝ) α) :=
      fun t ht ↦ (hφ'_deriv t ht).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ φ' (interior (Set.Icc (0 : ℝ) α)) := fun t ht ↦
      (hφ'_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    have hle : ∀ t ∈ interior (Set.Icc (0 : ℝ) α), deriv φ' t ≤ C₂ * ‖Δ‖ ^ 2 := by
      intro t ht
      rw [(hφ'_deriv t (interior_subset ht)).deriv]
      exact hφ''_le t (interior_subset ht)
    simpa only [sub_zero] using
      hconv.image_sub_le_mul_sub_of_deriv_le hcont hdiff hle 0 ⟨le_rfl, hα0⟩ s hs hs.1
  set g : ℝ → ℝ := fun s ↦ φ s - φ 0 - s * φ' 0 - (1 / 2 : ℝ) * (C₂ * ‖Δ‖ ^ 2) * s ^ 2
  have hg_deriv : ∀ s ∈ Set.Icc (0 : ℝ) α,
      HasDerivAt g (φ' s - φ' 0 - C₂ * ‖Δ‖ ^ 2 * s) s := by
    intro s hs
    have h1 : HasDerivAt (fun t : ℝ ↦ φ t - φ 0) (φ' s) s := (hφ_deriv s hs).sub_const (φ 0)
    have h2 : HasDerivAt (fun t : ℝ ↦ t * φ' 0) (φ' 0) s := by
      simpa using (hasDerivAt_id s).mul_const (φ' 0)
    have h3 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (C₂ * ‖Δ‖ ^ 2) * t ^ 2)
        (C₂ * ‖Δ‖ ^ 2 * s) s := by
      have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s) s := by
        have hmul := (hasDerivAt_id s).mul (hasDerivAt_id s)
        simp only [id_eq, one_mul, mul_one] at hmul
        rw [show s + s = 2 * s by ring] at hmul
        simpa [sq, Pi.mul_def] using hmul
      refine (hpow.const_mul ((1 / 2 : ℝ) * (C₂ * ‖Δ‖ ^ 2))).congr_deriv ?_
      ring
    exact (h1.sub h2).sub h3
  have hg_anti : AntitoneOn g (Set.Icc (0 : ℝ) α) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 α) ?_ ?_ ?_
    · exact fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht ↦
        (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hg_deriv t (interior_subset ht)).deriv, sub_nonpos]
      exact hφ'_le t (interior_subset ht)
  have hg_le : g α ≤ g 0 := hg_anti ⟨le_rfl, hα0⟩ ⟨hα0, le_rfl⟩ hα0
  have hg0 : g 0 = 0 := by simp [g]
  have hφ0 : φ 0 = smoothObj p S L := by simp [φ]
  have hφ'0 : φ' 0 = ((S - (L + Jmat p)⁻¹) * Δ).trace := by simp [φ']
  rw [hg0] at hg_le
  dsimp only [g] at hg_le
  rw [hφ0, hφ'0] at hg_le
  dsimp only [φ] at hg_le
  have heq : (α ^ 2 / 2) * (4 / β₁ ^ 2) * ‖Δ‖ ^ 2 = (1 / 2 : ℝ) * (C₂ * ‖Δ‖ ^ 2) * α ^ 2 := by
    dsimp only [C₂]; ring
  linarith

end SegmentAndTaylorBounds

end Papers.arxiv_2302_06434
