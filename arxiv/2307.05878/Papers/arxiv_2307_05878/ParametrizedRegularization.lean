module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir V. Kryzhniy,
   "Exponential relaxation data analysis by parametrized regularization of
   severely ill-posed Fredholm integral equations of the first kind",
   arXiv:2307.05878 (v3), https://arxiv.org/abs/2307.05878v3.
   Original paper copyright (c) 2023 Vladimir V. Kryzhniy, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5 of CC BY 4.0; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author or licensor is implied.
   See README.md. -/

public import PaperLib.NumericalAnalysis.FiniteDifference.Stencil
public import PaperLib.NumericalAnalysis.LinearAlgebra.TikhonovInfluence
public import Papers.arxiv_2307_05878.FredholmOperators

/-!
# Parametrized Semilogarithmic Discretization, Second-Difference Stabilization, and GCV

Semilogarithmic quadrature discretization on $(t_{\mathrm{min}}, t_{\mathrm{max}})$, parametrized
Laplace and NMR kernel matrices, second divided-difference stabilizing operators $L_2$,
unconditional trivial joint kernel theorems (both for the canonical midpoint/$L_2$ instantiation and
for general strictly increasing positive quadratures and affine-kernel stabilizers), four-parameter
generalized cross-validation (GCV) minimization with necessity proofs for its regularity
hypotheses, and underdetermined non-exactness from Sections 3 and 4 of Vladimir V. Kryzhniy,
*Exponential relaxation data analysis by parametrized regularization of severely ill-posed Fredholm
integral equations of the first kind* (`arXiv:2307.05878v3`). Overdetermined nonzero-data
injective non-exactness theorems are proved in `OverdeterminedNonExactness.lean`.

## Main declarations

* `semilogNode`, `semilogWeight`,
  `semilogNode_mem_Ioo`, `strictMono_semilogNode`,
  `log_semilogNode_succ_sub`,
  `tendsto_sum_semilogWeight_mul_intervalIntegral`: semilogarithmic nodes/weights.
* `paramLaplaceMatrix`, `paramNmrMatrix`,
  `continuousOn_paramLaplaceMatrix`,
  `continuousOn_paramNmrMatrix`,
  `tendsto_paramLaplaceMatrix_mulVec`,
  `tendsto_paramNmrMatrix_mulVec`: parametrized Laplace and NMR matrices.
* `secondDivDiffMatrix`, `secondDivDiffMatrix_mulVec_eq_zero_iff_affine`,
  `finrank_ker_secondDivDiffMatrix_le_two`, `semilogSecondDiff`,
  `ker_fornbergDiffMatrix_two_eq_ker_secondDivDiffMatrix`,
  `hasJointTrivialKernel_of_strictMono_ratio_of_ker_affine`,
  `hasJointTrivialKernel_laplaceQuadMatrix_of_ker_affine`,
  `hasJointTrivialKernel_nmrQuadMatrix_of_ker_affine`,
  `hasJointTrivialKernel_laplaceQuadMatrix_fornberg`,
  `hasJointTrivialKernel_nmrQuadMatrix_fornberg`,
  `hasJointTrivialKernel_paramLaplaceMatrix_semilogSecondDiff`,
  `hasJointTrivialKernel_paramNmrMatrix_semilogSecondDiff`,
  `not_hasJointTrivialKernel_paramLaplaceMatrix_semilogSecondDiff_of_const`,
  `not_hasJointTrivialKernel_paramNmrMatrix_semilogSecondDiff_of_const`: $L_2$ stabilizer,
  general/canonical trivial joint kernel theorems, and necessity of non-constant $s$.
* `paramTikhonovIdSol`, `paramTikhonovL2Sol`,
  `laplaceParamGcvId`, `laplaceParamGcvL2`,
  `nmrParamGcvId`, `nmrParamGcvL2`,
  `residualDoF_laplaceQuadMatrix_pos_of_ker_affine`,
  `residualDoF_nmrQuadMatrix_pos_of_ker_affine`,
  `residualDoF_paramLaplaceMatrix_semilogSecondDiff_eq_zero_of_card_le_two`,
  `residualDoF_paramNmrMatrix_semilogSecondDiff_eq_zero_of_card_le_two`,
  `exists_isMinOn_laplaceParamGcvId`,
  `exists_isMinOn_laplaceParamGcvL2`,
  `exists_isMinOn_nmrParamGcvId`,
  `exists_isMinOn_nmrParamGcvL2`: Tikhonov solutions, DoF positivity/necessity, and 4-parameter GCV.
* `exists_underdetermined_tikhonov_far_from_exact`,
  `exists_laplace_close_regularized_far_from_exact`,
  `paramLaplace_nmr_fin_three_witness`: underdetermined non-exactness and $m = 3, n = 3$ witness.

## Source correspondence

* Section 3 (`kryzhniy_ArXiv_v3.tex`, lines 115--117): `semilogNode`, `semilogWeight`,
  `semilogNode_pos`, `tMin_lt_semilogNode`, `semilogNode_lt_tMax`, `semilogNode_mem_Ioo`,
  `strictMono_semilogNode`, `injective_semilogNode`, `log_semilogNode_succ_sub`,
  `semilogNode_mul_left`, `semilogWeight_mul_left`, `semilogWeight_pos`,
  `tendsto_sum_semilogWeight_mul_intervalIntegral`, `paramLaplaceMatrix`, `paramNmrMatrix`,
  `paramLaplaceMatrix_pos`, `paramNmrMatrix_pos`, `continuousOn_paramLaplaceMatrix`,
  `continuousOn_paramNmrMatrix`, `tendsto_paramLaplaceMatrix_mulVec`,
  `tendsto_paramNmrMatrix_mulVec`.
* Section 3, Eq. (9) (lines 118--126) and Section 4 (lines 145--147): `secondDivDiffMatrix`,
  `secondDivDiffMatrix_mulVec`, `secondDivDiffMatrix_mulVec_quadratic`,
  `secondDivDiffMatrix_mulVec_uniform`, `secondDivDiffMatrix_mulVec_eq_zero_iff_affine`,
  `finrank_ker_secondDivDiffMatrix_le_two`, `secondDivDiffMatrix_mul_left`, `semilogSecondDiff`,
  `semilogSecondDiff_mul_left`, `semilogSecondDiff_mul_left_ne_self`,
  `ker_fornbergDiffMatrix_two_eq_ker_secondDivDiffMatrix`,
  `hasJointTrivialKernel_of_strictMono_ratio_of_ker_affine`,
  `hasJointTrivialKernel_laplaceQuadMatrix_of_ker_affine`,
  `hasJointTrivialKernel_nmrQuadMatrix_of_ker_affine`,
  `hasJointTrivialKernel_laplaceQuadMatrix_fornberg`,
  `hasJointTrivialKernel_nmrQuadMatrix_fornberg`,
  `hasJointTrivialKernel_paramLaplaceMatrix_semilogSecondDiff`,
  `hasJointTrivialKernel_paramNmrMatrix_semilogSecondDiff`,
  `not_hasJointTrivialKernel_paramLaplaceMatrix_semilogSecondDiff_of_const`,
  `not_hasJointTrivialKernel_paramNmrMatrix_semilogSecondDiff_of_const`, `paramTikhonovIdSol`,
  `paramTikhonovL2Sol`, `isMinOn_tikhonovPenalty_iff_eq_paramTikhonovIdSol`,
  `existsUnique_isMinOn_paramTikhonovId`, `isMinOn_laplace_l2Penalty_iff_eq_paramTikhonovL2Sol`,
  `existsUnique_isMinOn_laplace_l2Penalty`, `isMinOn_nmr_l2Penalty_iff_eq_paramTikhonovL2Sol`,
  `existsUnique_isMinOn_nmr_l2Penalty`.
* Section 3, Eq. (10) (lines 127--141): `laplaceParamGcvId`, `laplaceParamGcvL2`,
  `nmrParamGcvId`, `nmrParamGcvL2`, `laplaceParamGcvId_eq_div`, `laplaceParamGcvL2_eq_div`,
  `nmrParamGcvId_eq_div`, `nmrParamGcvL2_eq_div`, `residualDoF_paramLaplaceMatrix_one_pos`,
  `residualDoF_paramNmrMatrix_one_pos`, `residualDoF_laplaceQuadMatrix_pos_of_ker_affine`,
  `residualDoF_nmrQuadMatrix_pos_of_ker_affine`,
  `residualDoF_paramLaplaceMatrix_semilogSecondDiff_pos`,
  `residualDoF_paramNmrMatrix_semilogSecondDiff_pos`,
  `residualDoF_paramLaplaceMatrix_semilogSecondDiff_eq_zero_of_card_le_two`,
  `residualDoF_paramNmrMatrix_semilogSecondDiff_eq_zero_of_card_le_two`,
  `continuousOn_laplaceParamGcvId`,
  `continuousOn_laplaceParamGcvL2`, `continuousOn_nmrParamGcvId`, `continuousOn_nmrParamGcvL2`,
  `exists_isMinOn_laplaceParamGcvId`, `exists_isMinOn_laplaceParamGcvL2`,
  `exists_isMinOn_nmrParamGcvId`, `exists_isMinOn_nmrParamGcvL2`.
* Section 4 (lines 210--211): `exists_underdetermined_tikhonov_far_from_exact`,
  `exists_laplace_close_regularized_far_from_exact`, `paramLaplace_nmr_fin_three_witness`.

## Formalization Notes

* Section 3 (`kryzhniy_ArXiv_v3.tex`, lines 115--117) and Section 4 (line 146) leave the exact
  semilogarithmic quadrature rule and discrete second-derivative matrix $L_2$ unspecified. This
  module instantiates midpoint semilogarithmic quadrature (`semilogNode`, `semilogWeight`) and the
  three-point second divided-difference stencil (`secondDivDiffMatrix`, `semilogSecondDiff`), and
  also proves quadrature- and stencil-general trivial joint kernel and residual-DoF positivity
  theorems for arbitrary strictly increasing positive grids and affine-kernel stabilizers (including
  `fornbergDiffMatrix t 2`).
* Section 3, Eq. (10) (`kryzhniy_ArXiv_v3.tex`, lines 129--136) states the 4-parameter GCV
  minimization without specifying parameter bounds; global minimizer existence is proved over a
  nonempty finite candidate grid-size set `ns` and a nonempty compact domain
  `P ⊆ {0 < α ∧ 0 < tMin < tMax}`, with the mathematically necessary hypotheses `2 < |m|` and
  non-constant `s` for $\Omega = L_2$.
* Section 4 (`kryzhniy_ArXiv_v3.tex`, lines 209--211) observes that agreement of $f_r^{(I)}$ and
  $f_r^{(L)}$ does not guarantee proximity to the exact solution; this module proves the
  underdetermined nullspace witness, while `OverdeterminedNonExactness.lean` proves overdetermined
  full-column-rank nonzero-data NMR and general injective-operator theorems.
-/

public section

open Filter Matrix MeasureTheory NumericalAnalysis PaperLib Set
open scoped Matrix Polynomial Topology

namespace Papers.arxiv_2307_05878

/-! ### 1. Semilogarithmic Discretization on `(tMin, tMax)` -/

section SemilogDiscretization

/-- Semilogarithmic midpoint node
$t_j = t_{\mathrm{min}} (t_{\mathrm{max}} / t_{\mathrm{min}})^{(j + 1/2)/n}$. -/
@[expose] noncomputable def semilogNode (n : ℕ) (tMin tMax : ℝ) (j : Fin n) : ℝ :=
  tMin * (tMax / tMin) ^ (((j : ℝ) + 1 / 2) / (n : ℝ))
theorem semilogNode_def (n : ℕ) (tMin tMax : ℝ) (j : Fin n) :
    semilogNode n tMin tMax j = tMin * (tMax / tMin) ^ (((j : ℝ) + 1 / 2) / (n : ℝ)) := rfl

/-- Semilogarithmic midpoint quadrature weight
$w_j = t_j \log(t_{\mathrm{max}} / t_{\mathrm{min}}) / n$. -/
@[expose] noncomputable def semilogWeight (n : ℕ) (tMin tMax : ℝ) (j : Fin n) : ℝ :=
  semilogNode n tMin tMax j * (Real.log (tMax / tMin) / (n : ℝ))
theorem semilogWeight_def (n : ℕ) (tMin tMax : ℝ) (j : Fin n) : semilogWeight n tMin tMax j =
    semilogNode n tMin tMax j * (Real.log (tMax / tMin) / (n : ℝ)) := rfl

/-- Positive scaling equivariance of `semilogNode` for $c > 0$. -/
theorem semilogNode_mul_left (n : ℕ) (tMin tMax : ℝ) {c : ℝ} (hc : 0 < c) (j : Fin n) :
    semilogNode n (c * tMin) (c * tMax) j = c * semilogNode n tMin tMax j := by
  rw [semilogNode_def, semilogNode_def, mul_div_mul_left tMax tMin hc.ne', mul_assoc]
/-- Positive scaling equivariance of `semilogWeight` for $c > 0$. -/
theorem semilogWeight_mul_left (n : ℕ) (tMin tMax : ℝ) {c : ℝ} (hc : 0 < c) (j : Fin n) :
    semilogWeight n (c * tMin) (c * tMax) j = c * semilogWeight n tMin tMax j := by
  rw [semilogWeight_def, semilogWeight_def, semilogNode_mul_left n tMin tMax hc j,
    mul_div_mul_left tMax tMin hc.ne', mul_assoc]

private lemma semilog_frac_bounds {n : ℕ} (j : Fin n) :
    0 < ((j : ℝ) + 1 / 2) / (n : ℝ) ∧ ((j : ℝ) + 1 / 2) / (n : ℝ) < 1 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.2)
  have hj1 : ((j.1 + 1 : ℕ) : ℝ) ≤ n := Nat.cast_le.mpr j.2; push_cast at hj1
  exact ⟨div_pos (by linarith [Nat.cast_nonneg (α := ℝ) j.1]) hn, (div_lt_one hn).mpr (by linarith)⟩

private lemma semilogNode_eq_exp_log {n : ℕ} {tMin tMax : ℝ} (htMin : 0 < tMin) (htMax : 0 < tMax)
    (j : Fin n) : semilogNode n tMin tMax j = Real.exp (Real.log tMin +
      (((j : ℝ) + 1 / 2) / (n : ℝ)) * (Real.log tMax - Real.log tMin)) := by
  rw [semilogNode_def, Real.rpow_def_of_pos (div_pos htMax htMin), Real.log_div htMax.ne' htMin.ne']
  nth_rw 1 [← Real.exp_log htMin]; rw [← Real.exp_add]; congr 1; ring

section OrderedInterval

variable {n : ℕ} {tMin tMax : ℝ}

/-- Strict positivity of `semilogNode` for $0 < t_{\mathrm{min}} < t_{\mathrm{max}}$. -/
theorem semilogNode_pos (htMin : 0 < tMin) (htMax : tMin < tMax) (j : Fin n) :
    0 < semilogNode n tMin tMax j :=
  mul_pos htMin (Real.rpow_pos_of_pos (div_pos (htMin.trans htMax) htMin) _)
/-- Lower interval bound $t_{\mathrm{min}} < t_j$ for $0 < t_{\mathrm{min}} < t_{\mathrm{max}}$. -/
theorem tMin_lt_semilogNode (htMin : 0 < tMin) (htMax : tMin < tMax) (j : Fin n) :
    tMin < semilogNode n tMin tMax j := by
  simpa only [semilogNode_def, mul_one] using mul_lt_mul_of_pos_left
    (Real.one_lt_rpow ((one_lt_div htMin).mpr htMax) (semilog_frac_bounds j).1) htMin
/-- Upper interval bound $t_j < t_{\mathrm{max}}$ for $0 < t_{\mathrm{min}} < t_{\mathrm{max}}$. -/
theorem semilogNode_lt_tMax (htMin : 0 < tMin) (htMax : tMin < tMax) (j : Fin n) :
    semilogNode n tMin tMax j < tMax := by
  have hpow : (tMax / tMin) ^ (((j : ℝ) + 1 / 2) / (n : ℝ)) < tMax / tMin := by
    simpa only [Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_lt ((one_lt_div htMin).mpr htMax) (semilog_frac_bounds j).2
  exact (mul_lt_mul_of_pos_left hpow htMin).trans_eq (mul_div_cancel₀ tMax htMin.ne')
/-- Every semilogarithmic node lies strictly inside $(t_{\mathrm{min}}, t_{\mathrm{max}})$. -/
theorem semilogNode_mem_Ioo (htMin : 0 < tMin) (htMax : tMin < tMax) (j : Fin n) :
    semilogNode n tMin tMax j ∈ Set.Ioo tMin tMax :=
  ⟨tMin_lt_semilogNode htMin htMax j, semilogNode_lt_tMax htMin htMax j⟩
/-- Strict monotonicity of `semilogNode` for $0 < t_{\mathrm{min}} < t_{\mathrm{max}}$. -/
theorem strictMono_semilogNode (htMin : 0 < tMin) (htMax : tMin < tMax) :
    StrictMono (semilogNode n tMin tMax) := fun i j hij ↦ by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.2)
  have hij_cast : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_exponent_lt ((one_lt_div htMin).mpr htMax)
    (div_lt_div_of_pos_right (by linarith) hn)) htMin
/-- Injectivity of `semilogNode n tMin tMax` for $0 < t_{\mathrm{min}} < t_{\mathrm{max}}$. -/
theorem injective_semilogNode (htMin : 0 < tMin) (htMax : tMin < tMax) :
    Function.Injective (semilogNode n tMin tMax) := (strictMono_semilogNode htMin htMax).injective
/-- Constant logarithmic spacing between consecutive semilogarithmic nodes. -/
theorem log_semilogNode_succ_sub (htMin : 0 < tMin) (htMax : tMin < tMax) (j : Fin n)
    (hj : j.1 + 1 < n) : Real.log (semilogNode n tMin tMax ⟨j.1 + 1, hj⟩) -
      Real.log (semilogNode n tMin tMax j) = Real.log (tMax / tMin) / (n : ℝ) := by
  have htMax_pos : 0 < tMax := htMin.trans htMax
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [semilogNode_eq_exp_log htMin htMax_pos ⟨j.1 + 1, hj⟩,
    semilogNode_eq_exp_log htMin htMax_pos j, Real.log_exp, Real.log_exp,
    Real.log_div htMax_pos.ne' htMin.ne']; dsimp only; push_cast; field_simp [hn0]; ring
/-- Strict positivity of `semilogWeight` when $0 < t_{\mathrm{min}} < t_{\mathrm{max}}$. -/
theorem semilogWeight_pos (htMin : 0 < tMin) (htMax : tMin < tMax) (j : Fin n) :
    0 < semilogWeight n tMin tMax j :=
  mul_pos (semilogNode_pos htMin htMax j) (div_pos (Real.log_pos ((one_lt_div htMin).mpr htMax))
    (Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.2)))

end OrderedInterval

private lemma tendsto_midpoint_riemann_sum {a b : ℝ} (hab : a < b) {ψ : ℝ → ℝ}
    (hψ : ContinuousOn ψ (Set.Icc a b)) :
    Tendsto (fun n : ℕ ↦ ∑ j : Fin n, ((b - a) / (n : ℝ)) *
        ψ (a + (((j : ℝ) + 1 / 2) / (n : ℝ)) * (b - a))) atTop (𝓝 (∫ u in a..b, ψ u)) := by
  rw [Metric.tendsto_atTop]; intro ε hε; have hba : 0 < b - a := sub_pos.mpr hab
  rcases Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous hψ)
    (ε / (2 * (b - a))) (div_pos hε (by positivity)) with ⟨δ, hδ, hmod⟩
  rcases exists_nat_gt ((b - a) / δ) with ⟨N₀, hN₀⟩; refine ⟨max N₀ 1, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one
    (le_trans (le_max_right N₀ 1) hn))
  have hstep_pos : 0 < (b - a) / (n : ℝ) := div_pos hba hn_pos
  have hstep_lt : (b - a) / (n : ℝ) < δ := (div_lt_iff₀ hn_pos).mpr (by
    nlinarith [(div_lt_iff₀ hδ).mp hN₀, (Nat.cast_le.mpr (le_trans (le_max_left N₀ 1) hn) :
      (N₀ : ℝ) ≤ n)])
  let x : ℕ → ℝ := fun k ↦ a + (k : ℝ) * ((b - a) / (n : ℝ))
  let m : ℕ → ℝ := fun k ↦ a + (((k : ℝ) + 1 / 2) / (n : ℝ)) * (b - a)
  have hp : ∀ k < n, a ≤ x k ∧ x k ≤ x (k + 1) ∧ x (k + 1) ≤ b := fun k hk ↦ by
    have hm1 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk : ((k + 1 : ℕ) : ℝ) ≤ n) hstep_pos.le
    rw [mul_div_cancel₀ _ hn_pos.ne'] at hm1; dsimp only [x]
    exact ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) k], by push_cast; nlinarith, by linarith⟩
  have hsum_int : ∑ k ∈ Finset.range n, ∫ u in x k..x (k + 1), ψ u = ∫ u in a..b, ψ u := by
    simpa only [x, Nat.cast_zero, zero_mul, add_zero, mul_div_cancel₀ (b - a) hn_pos.ne',
      add_sub_cancel] using intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (a := x) (n := n) fun k hk ↦ (hψ.mono (by
        obtain ⟨h1, h2, h3⟩ := hp k hk; rw [Set.uIcc_of_le h2]; exact Set.Icc_subset_Icc h1 h3)
      ).intervalIntegrable
  rw [Real.dist_eq, Fin.sum_univ_eq_sum_range (fun k ↦ ((b - a) / (n : ℝ)) * ψ (m k)) n,
    ← hsum_int, ← Finset.sum_sub_distrib]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (g := fun _ ↦
      (ε / (2 * (b - a))) * ((b - a) / (n : ℝ))) fun k hk ↦ ?_)).trans_lt ?_
  · obtain ⟨hx1, hx2, hx3⟩ := hp k (Finset.mem_range.mp hk)
    have hwidth : x (k + 1) - x k = (b - a) / (n : ℝ) := by simp only [x]; push_cast; ring
    have hconst : ∫ _u in x k..x (k + 1), ψ (m k) = ((b - a) / (n : ℝ)) * ψ (m k) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hwidth]
    have hint : IntervalIntegrable ψ volume (x k) (x (k + 1)) :=
      (hψ.mono (by rw [Set.uIcc_of_le hx2]; exact Set.Icc_subset_Icc hx1 hx3)).intervalIntegrable
    have hm_eq : m k = (x k + x (k + 1)) / 2 := by simp only [m, x]; push_cast; ring
    rw [← hconst, ← intervalIntegral.integral_sub intervalIntegrable_const hint, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ ?_).trans_eq
      (by rw [hwidth, abs_of_pos hstep_pos])
    rw [Set.uIoc_of_le hx2] at hu; rw [Real.norm_eq_abs, abs_sub_comm]
    refine (hmod u ⟨hx1.trans hu.1.le, hu.2.trans hx3⟩ (m k) ⟨by linarith, by linarith⟩ ?_).le
    rw [Real.dist_eq]; exact lt_of_le_of_lt (abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩)
      hstep_lt
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact (show (n : ℝ) * (ε / (2 * (b - a)) * ((b - a) / (n : ℝ))) = ε / 2 by
      field_simp [hn_pos.ne', hba.ne']).trans_lt (half_lt_self hε)

/-- **Semilogarithmic quadrature convergence** to $\int_{t_{\mathrm{min}}}^{t_{\mathrm{max}}}
\varphi(t)\,\mathrm{d}t$ as $n \to \infty$ for $\varphi$ continuous on
$[t_{\mathrm{min}}, t_{\mathrm{max}}]$. -/
theorem tendsto_sum_semilogWeight_mul_intervalIntegral {tMin tMax : ℝ} (htMin : 0 < tMin)
    (htMax : tMin < tMax) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Set.Icc tMin tMax)) :
    Tendsto (fun n : ℕ ↦ ∑ j : Fin n, semilogWeight n tMin tMax j * φ (semilogNode n tMin tMax j))
      atTop (𝓝 (∫ t in tMin..tMax, φ t)) := by
  have htMax_pos : 0 < tMax := htMin.trans htMax
  set a := Real.log tMin; set b := Real.log tMax
  let ψ : ℝ → ℝ := fun u ↦ Real.exp u * φ (Real.exp u)
  have hmaps : Set.MapsTo Real.exp (Set.Icc a b) (Set.Icc tMin tMax) := fun u hu ↦
    ⟨by simpa only [a, Real.exp_log htMin] using Real.exp_le_exp.mpr hu.1,
      by simpa only [b, Real.exp_log htMax_pos] using Real.exp_le_exp.mpr hu.2⟩
  have hψ : ContinuousOn ψ (Set.Icc a b) :=
    Real.continuous_exp.continuousOn.mul (hφ.comp Real.continuous_exp.continuousOn hmaps)
  have hcov : ∫ u in a..b, ψ u = ∫ t in tMin..tMax, φ t := by
    simpa only [ψ, a, b, Real.exp_log htMin, Real.exp_log htMax_pos, smul_eq_mul,
      Function.comp_apply] using intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
        (a := a) (b := b) (f := Real.exp) (f' := Real.exp) (g := φ) Real.continuous_exp.continuousOn
        (fun u _ ↦ Real.hasDerivAt_exp u) (fun u _ ↦ (Real.exp_pos u).le)
  rw [← hcov]; refine (tendsto_midpoint_riemann_sum (Real.log_lt_log htMin htMax) hψ).congr
    fun n ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [semilogWeight_def, semilogNode_eq_exp_log htMin htMax_pos j,
    Real.log_div htMax_pos.ne' htMin.ne']; simp only [ψ]; ring

end SemilogDiscretization

/-! ### 2. Parametrized Fredholm Kernel Matrices -/

section ParametrizedKernelMatrices

private lemma continuousOn_semilogNode (n : ℕ) (j : Fin n) :
    ContinuousOn (fun p : ℝ × ℝ ↦ semilogNode n p.1 p.2 j) {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2} := by
  have hlog1 : ContinuousOn (fun p : ℝ × ℝ ↦ Real.log p.1) {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2} :=
    Real.continuousOn_log.comp continuousOn_fst fun _ hp ↦ hp.1.ne'
  have hlog2 : ContinuousOn (fun p : ℝ × ℝ ↦ Real.log p.2) {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2} :=
    Real.continuousOn_log.comp continuousOn_snd fun _ hp ↦ (hp.1.trans hp.2).ne'
  have hexp : ContinuousOn (fun p : ℝ × ℝ ↦ Real.exp (Real.log p.1 +
      (((j : ℝ) + 1 / 2) / (n : ℝ)) * (Real.log p.2 - Real.log p.1)))
      {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2} :=
    Real.continuous_exp.comp_continuousOn (hlog1.add (continuousOn_const.mul (hlog2.sub hlog1)))
  exact hexp.congr fun _ hp ↦ semilogNode_eq_exp_log hp.1 (hp.1.trans hp.2) j

private lemma continuousOn_semilogWeight (n : ℕ) (j : Fin n) :
    ContinuousOn (fun p : ℝ × ℝ ↦ semilogWeight n p.1 p.2 j)
      {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2} := by
  have hdiv : ContinuousOn (fun p : ℝ × ℝ ↦ p.2 / p.1) {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2} :=
    continuousOn_snd.div continuousOn_fst fun _ hp ↦ hp.1.ne'
  exact (continuousOn_semilogNode n j).mul ((Real.continuousOn_log.comp hdiv
    fun _ hp ↦ (div_pos (hp.1.trans hp.2) hp.1).ne').div_const (n : ℝ))

private lemma continuousOn_matrix {X α β : Type*} [TopologicalSpace X] {U : Set X}
    {F : X → Matrix α β ℝ} (h : ∀ i j, ContinuousOn (fun x ↦ F x i j) U) : ContinuousOn F U :=
  continuousOn_iff_continuous_domRestrict.mpr
    (continuous_matrix fun i j ↦ continuousOn_iff_continuous_domRestrict.mp (h i j))

variable {m : Type*} (s : m → ℝ)

/-- Parametrized Laplace Fredholm kernel matrix on the $n$-point semilogarithmic grid. -/
@[expose] noncomputable def paramLaplaceMatrix (n : ℕ) (tMin tMax : ℝ) : Matrix m (Fin n) ℝ :=
  laplaceQuadMatrix s (semilogNode n tMin tMax) (semilogWeight n tMin tMax)
theorem paramLaplaceMatrix_def (n : ℕ) (tMin tMax : ℝ) : paramLaplaceMatrix s n tMin tMax =
    laplaceQuadMatrix s (semilogNode n tMin tMax) (semilogWeight n tMin tMax) := rfl
@[simp, grind =] theorem paramLaplaceMatrix_apply (n : ℕ) (tMin tMax : ℝ) (i : m) (j : Fin n) :
    paramLaplaceMatrix s n tMin tMax i j =
      semilogWeight n tMin tMax j * Real.exp (-s i * semilogNode n tMin tMax j) := rfl

/-- Parametrized NMR relaxometry Fredholm kernel matrix on the $n$-point semilogarithmic grid. -/
@[expose] noncomputable def paramNmrMatrix (n : ℕ) (tMin tMax : ℝ) : Matrix m (Fin n) ℝ :=
  nmrQuadMatrix s (semilogNode n tMin tMax) (semilogWeight n tMin tMax)
theorem paramNmrMatrix_def (n : ℕ) (tMin tMax : ℝ) : paramNmrMatrix s n tMin tMax =
    nmrQuadMatrix s (semilogNode n tMin tMax) (semilogWeight n tMin tMax) := rfl
@[simp, grind =] theorem paramNmrMatrix_apply (n : ℕ) (tMin tMax : ℝ) (i : m) (j : Fin n) :
    paramNmrMatrix s n tMin tMax i j =
      semilogWeight n tMin tMax j * Real.exp (-s i / semilogNode n tMin tMax j) := rfl

/-- Entrywise positivity of `paramLaplaceMatrix` for $0 < t_{\mathrm{min}} < t_{\mathrm{max}}$. -/
theorem paramLaplaceMatrix_pos {n : ℕ} {tMin tMax : ℝ} (htMin : 0 < tMin) (htMax : tMin < tMax)
    (i : m) (j : Fin n) : 0 < paramLaplaceMatrix s n tMin tMax i j :=
  mul_pos (semilogWeight_pos htMin htMax j) (Real.exp_pos _)
/-- Entrywise positivity of `paramNmrMatrix` for $0 < t_{\mathrm{min}} < t_{\mathrm{max}}$. -/
theorem paramNmrMatrix_pos {n : ℕ} {tMin tMax : ℝ} (htMin : 0 < tMin) (htMax : tMin < tMax)
    (i : m) (j : Fin n) : 0 < paramNmrMatrix s n tMin tMax i j :=
  mul_pos (semilogWeight_pos htMin htMax j) (Real.exp_pos _)

/-- Continuity of `paramLaplaceMatrix s n` on $\{p \mid 0 < p.1 < p.2\}$. -/
theorem continuousOn_paramLaplaceMatrix (n : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ paramLaplaceMatrix s n p.1 p.2)
      {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2} :=
  continuousOn_matrix fun i j ↦ (continuousOn_semilogWeight n j).mul
    (Real.continuous_exp.comp_continuousOn
      ((continuousOn_const (c := -s i)).mul (continuousOn_semilogNode n j)))
/-- Continuity of `paramNmrMatrix s n` on $\{p \mid 0 < p.1 < p.2\}$. -/
theorem continuousOn_paramNmrMatrix (n : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ paramNmrMatrix s n p.1 p.2)
      {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2} :=
  continuousOn_matrix fun i j ↦ (continuousOn_semilogWeight n j).mul
    (Real.continuous_exp.comp_continuousOn
      ((continuousOn_const (c := -s i)).div (continuousOn_semilogNode n j)
        fun _ hp ↦ (semilogNode_pos hp.1 hp.2 j).ne'))

/-- Quadrature convergence of `paramLaplaceMatrix` as $n \to \infty$ for continuous $f$. -/
theorem tendsto_paramLaplaceMatrix_mulVec {tMin tMax : ℝ} (htMin : 0 < tMin) (htMax : tMin < tMax)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc tMin tMax)) (i : m) :
    Tendsto (fun n : ℕ ↦ (paramLaplaceMatrix s n tMin tMax *ᵥ (f ∘ semilogNode n tMin tMax)) i)
      atTop (𝓝 (∫ t in tMin..tMax, Real.exp (-s i * t) * f t)) := by
  have hcont : ContinuousOn (fun t ↦ Real.exp (-s i * t) * f t) (Set.Icc tMin tMax) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hf
  refine (tendsto_sum_semilogWeight_mul_intervalIntegral htMin htMax hcont).congr fun _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct, paramLaplaceMatrix_apply, Function.comp_apply, mul_assoc]
/-- Quadrature convergence of `paramNmrMatrix` as $n \to \infty$ for continuous $f$. -/
theorem tendsto_paramNmrMatrix_mulVec {tMin tMax : ℝ} (htMin : 0 < tMin) (htMax : tMin < tMax)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc tMin tMax)) (i : m) :
    Tendsto (fun n : ℕ ↦ (paramNmrMatrix s n tMin tMax *ᵥ (f ∘ semilogNode n tMin tMax)) i)
      atTop (𝓝 (∫ t in tMin..tMax, Real.exp (-s i / t) * f t)) := by
  have hdiv : ContinuousOn (fun t : ℝ ↦ -s i / t) (Set.Icc tMin tMax) :=
    (continuousOn_const (c := -s i)).div continuousOn_id
      fun _ ht ↦ (lt_of_lt_of_le htMin (Set.mem_Icc.mp ht).1).ne'
  refine (tendsto_sum_semilogWeight_mul_intervalIntegral htMin htMax
    ((Real.continuous_exp.comp_continuousOn hdiv).mul hf)).congr fun _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct, paramNmrMatrix_apply, Function.comp_apply, Pi.mul_apply,
    mul_assoc]

end ParametrizedKernelMatrices

/-! ### 3. Second Divided-Difference Matrix `L_2` and Unconditional Joint Trivial Kernel -/

section SecondDivDiffMatrix

/-- Three-point second divided-difference matrix $L_2 \in \mathbb{R}^{(n - 2) \times n}$ on an
arbitrary grid $x : \mathrm{Fin}\, n \to \mathbb{R}$. -/
@[expose]
noncomputable def secondDivDiffMatrix {n : ℕ} (x : Fin n → ℝ) : Matrix (Fin (n - 2)) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    let x₀ := x ⟨i.1, by omega⟩; let x₁ := x ⟨i.1 + 1, by omega⟩; let x₂ := x ⟨i.1 + 2, by omega⟩
    if j = ⟨i.1, by omega⟩ then 2 / ((x₂ - x₀) * (x₁ - x₀))
    else if j = ⟨i.1 + 1, by omega⟩ then
      -(2 / ((x₂ - x₀) * (x₂ - x₁)) + 2 / ((x₂ - x₀) * (x₁ - x₀)))
    else if j = ⟨i.1 + 2, by omega⟩ then 2 / ((x₂ - x₀) * (x₂ - x₁)) else 0
theorem secondDivDiffMatrix_def {n : ℕ} (x : Fin n → ℝ) : secondDivDiffMatrix x =
    Matrix.of fun i j ↦
      let x₀ := x ⟨i.1, by omega⟩; let x₁ := x ⟨i.1 + 1, by omega⟩; let x₂ := x ⟨i.1 + 2, by omega⟩
      if j = ⟨i.1, by omega⟩ then 2 / ((x₂ - x₀) * (x₁ - x₀))
      else if j = ⟨i.1 + 1, by omega⟩ then
        -(2 / ((x₂ - x₀) * (x₂ - x₁)) + 2 / ((x₂ - x₀) * (x₁ - x₀)))
      else if j = ⟨i.1 + 2, by omega⟩ then 2 / ((x₂ - x₀) * (x₂ - x₁)) else 0 := rfl
@[simp, grind =] theorem secondDivDiffMatrix_apply {n : ℕ} (x : Fin n → ℝ)
    (i : Fin (n - 2)) (j : Fin n) : secondDivDiffMatrix x i j =
      if j = ⟨i.1, by omega⟩ then
        2 / ((x ⟨i.1 + 2, by omega⟩ - x ⟨i.1, by omega⟩) *
          (x ⟨i.1 + 1, by omega⟩ - x ⟨i.1, by omega⟩))
      else if j = ⟨i.1 + 1, by omega⟩ then
        -(2 / ((x ⟨i.1 + 2, by omega⟩ - x ⟨i.1, by omega⟩) *
            (x ⟨i.1 + 2, by omega⟩ - x ⟨i.1 + 1, by omega⟩)) +
          2 / ((x ⟨i.1 + 2, by omega⟩ - x ⟨i.1, by omega⟩) *
            (x ⟨i.1 + 1, by omega⟩ - x ⟨i.1, by omega⟩)))
      else if j = ⟨i.1 + 2, by omega⟩ then
        2 / ((x ⟨i.1 + 2, by omega⟩ - x ⟨i.1, by omega⟩) *
          (x ⟨i.1 + 2, by omega⟩ - x ⟨i.1 + 1, by omega⟩)) else 0 := rfl

/-- Explicit three-point second divided-difference action of `secondDivDiffMatrix`. -/
theorem secondDivDiffMatrix_mulVec {n : ℕ} (x f : Fin n → ℝ) (i : Fin (n - 2)) :
    (secondDivDiffMatrix x *ᵥ f) i = 2 / (x ⟨i.1 + 2, by omega⟩ - x ⟨i.1, by omega⟩) *
      ((f ⟨i.1 + 2, by omega⟩ - f ⟨i.1 + 1, by omega⟩) /
          (x ⟨i.1 + 2, by omega⟩ - x ⟨i.1 + 1, by omega⟩) -
        (f ⟨i.1 + 1, by omega⟩ - f ⟨i.1, by omega⟩) /
          (x ⟨i.1 + 1, by omega⟩ - x ⟨i.1, by omega⟩)) := by
  let j₀ : Fin n := ⟨i.1, by omega⟩; let j₁ : Fin n := ⟨i.1 + 1, by omega⟩
  let j₂ : Fin n := ⟨i.1 + 2, by omega⟩
  have h01 : j₀ ≠ j₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [j₀, j₁] at this; omega
  have h02 : j₀ ≠ j₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [j₀, j₂] at this; omega
  have h12 : j₁ ≠ j₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [j₁, j₂] at this; omega
  let c₀ := 2 / ((x j₂ - x j₀) * (x j₁ - x j₀)); let c₂ := 2 / ((x j₂ - x j₀) * (x j₂ - x j₁))
  have hentry : ∀ j : Fin n, secondDivDiffMatrix x i j * f j =
      (if j = j₀ then c₀ * f j₀ else 0) + (if j = j₁ then -(c₂ + c₀) * f j₁ else 0) +
        (if j = j₂ then c₂ * f j₂ else 0) := fun j ↦ by
    rw [secondDivDiffMatrix_apply]
    change (if j = j₀ then c₀ else if j = j₁ then -(c₂ + c₀) else if j = j₂ then c₂ else 0) *
      f j = _
    by_cases hj0 : j = j₀
    · subst hj0; simp [h01, h02]
    · by_cases hj1 : j = j₁
      · subst hj1; simp [Ne.symm h01, h12]
      · by_cases hj2 : j = j₂; · subst hj2; simp [Ne.symm h02, Ne.symm h12]
        · simp [hj0, hj1, hj2]
  rw [Matrix.mulVec, dotProduct]
  simp only [hentry, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    c₀, c₂, j₀, j₁, j₂, ← div_div]; ring

/-- Quadratic exactness on any strictly increasing grid: $L_2 (c_0 + c_1 x + c_2 x^2) = 2 c_2$. -/
theorem secondDivDiffMatrix_mulVec_quadratic {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x)
    (c₀ c₁ c₂ : ℝ) (i : Fin (n - 2)) :
    (secondDivDiffMatrix x *ᵥ fun j ↦ c₀ + c₁ * x j + c₂ * (x j) ^ 2) i = 2 * c₂ := by
  have h10 := sub_ne_zero.mpr (hx (show (⟨i.1, by omega⟩ : Fin n) < ⟨i.1 + 1, by omega⟩ by
    change i.1 < i.1 + 1; omega)).ne'
  have h21 := sub_ne_zero.mpr (hx (show (⟨i.1 + 1, by omega⟩ : Fin n) < ⟨i.1 + 2, by omega⟩ by
    change i.1 + 1 < i.1 + 2; omega)).ne'
  have h20 := sub_ne_zero.mpr (hx (show (⟨i.1, by omega⟩ : Fin n) < ⟨i.1 + 2, by omega⟩ by
    change i.1 < i.1 + 2; omega)).ne'
  rw [secondDivDiffMatrix_mulVec]; field_simp [h10, h21, h20]; ring

/-- Uniform-grid specialization: on $x_j = x_0 + j h$ ($h > 0$),
$(L_2 f)_i = (f_{i+2} - 2 f_{i+1} + f_i) / h^2$. -/
theorem secondDivDiffMatrix_mulVec_uniform {n : ℕ} (x₀ : ℝ) {h : ℝ} (hh : 0 < h)
    (f : Fin n → ℝ) (i : Fin (n - 2)) :
    (secondDivDiffMatrix (fun j : Fin n ↦ x₀ + (j : ℝ) * h) *ᵥ f) i =
      (f ⟨i.1 + 2, by omega⟩ - 2 * f ⟨i.1 + 1, by omega⟩ + f ⟨i.1, by omega⟩) / h ^ 2 := by
  have hd20 : (x₀ + ((i.1 + 2 : ℕ) : ℝ) * h) - (x₀ + (i.1 : ℝ) * h) = 2 * h := by push_cast; ring
  have hd21 : (x₀ + ((i.1 + 2 : ℕ) : ℝ) * h) - (x₀ + ((i.1 + 1 : ℕ) : ℝ) * h) = h := by
    push_cast; ring
  have hd10 : (x₀ + ((i.1 + 1 : ℕ) : ℝ) * h) - (x₀ + (i.1 : ℝ) * h) = h := by push_cast; ring
  rw [secondDivDiffMatrix_mulVec]; dsimp only; rw [hd20, hd21, hd10]; field_simp [hh.ne']; ring

/-- **Affine kernel characterization**: on any strictly increasing grid $x$, $L_2 f = 0$ iff
$f_j = c_0 + c_1 x_j$ for some $c_0, c_1 \in \mathbb{R}$. -/
theorem secondDivDiffMatrix_mulVec_eq_zero_iff_affine {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x)
    (f : Fin n → ℝ) :
    secondDivDiffMatrix x *ᵥ f = 0 ↔ ∃ c₀ c₁ : ℝ, ∀ j : Fin n, f j = c₀ + c₁ * x j := by
  refine ⟨fun hf ↦ ?_, fun ⟨c₀, c₁, haff⟩ ↦ ?_⟩
  · rcases Nat.lt_or_ge n 2 with hn2 | hn2
    · interval_cases n
      · exact ⟨0, 0, fun j ↦ Fin.elim0 j⟩
      · exact ⟨f ⟨0, by omega⟩, 0, fun j ↦ by rw [Subsingleton.elim j ⟨0, by omega⟩]; ring⟩
    · let j₀ : Fin n := ⟨0, by omega⟩; let j₁ : Fin n := ⟨1, by omega⟩
      let c₁ := (f j₁ - f j₀) / (x j₁ - x j₀); let c₀ := f j₀ - c₁ * x j₀
      have hslope : ∀ k : ℕ, (hk : k + 1 < n) →
          (f ⟨k + 1, hk⟩ - f ⟨k, by omega⟩) / (x ⟨k + 1, hk⟩ - x ⟨k, by omega⟩) = c₁ := by
        intro k; induction k with
        | zero => intro _; rfl
        | succ k ih =>
            intro hk
            have hrow : (secondDivDiffMatrix x *ᵥ f) ⟨k, by omega⟩ = 0 := congrFun hf ⟨k, by omega⟩
            rw [secondDivDiffMatrix_mulVec] at hrow
            have h20 := sub_ne_zero.mpr (hx (show (⟨k, by omega⟩ : Fin n) < ⟨k + 2, by omega⟩ by
              change k < k + 2; omega)).ne'
            exact (sub_eq_zero.mp ((mul_eq_zero.mp hrow).resolve_left
              (div_ne_zero two_ne_zero h20))).trans (ih (by omega))
      have hval : ∀ k : ℕ, (hk : k < n) → f ⟨k, hk⟩ = c₀ + c₁ * x ⟨k, hk⟩ := by
        intro k; induction k with
        | zero => intro _; change f j₀ = (f j₀ - c₁ * x j₀) + c₁ * x j₀; ring
        | succ k ih =>
            intro hk
            have hdx := sub_ne_zero.mpr (hx (show (⟨k, by omega⟩ : Fin n) < ⟨k + 1, hk⟩ by
              change k < k + 1; omega)).ne'
            linarith [(div_eq_iff hdx).mp (hslope k hk), ih (by omega)]
      exact ⟨c₀, c₁, fun j ↦ hval j.1 j.2⟩
  · ext i; rw [show f = fun j ↦ c₀ + c₁ * x j + 0 * (x j) ^ 2 by ext j; rw [haff j]; ring,
      secondDivDiffMatrix_mulVec_quadratic hx c₀ c₁ 0 i, mul_zero, Pi.zero_apply]

/-- **Kernel dimension bound**: on any strictly increasing grid $x$,
$\dim_{\mathbb{R}}(\ker L_2) \le 2$. -/
theorem finrank_ker_secondDivDiffMatrix_le_two {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x) :
    Module.finrank ℝ (LinearMap.ker (secondDivDiffMatrix x).mulVecLin) ≤ 2 := by
  let L : (ℝ × ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun p j ↦ p.1 + p.2 * x j, map_add' := fun _ _ ↦ by ext; simp; ring
      map_smul' := fun _ _ ↦ by ext; simp; ring }
  have hmem : ∀ p : ℝ × ℝ, L p ∈ LinearMap.ker (secondDivDiffMatrix x).mulVecLin := fun p ↦
    LinearMap.mem_ker.mpr
      ((secondDivDiffMatrix_mulVec_eq_zero_iff_affine hx (L p)).mpr ⟨p.1, p.2, fun _ ↦ rfl⟩)
  have hsurj : Function.Surjective (L.codRestrict _ hmem) := fun ⟨f, hf⟩ ↦ by
    rcases (secondDivDiffMatrix_mulVec_eq_zero_iff_affine hx f).mp (LinearMap.mem_ker.mp hf) with
      ⟨c₀, c₁, haff⟩
    exact ⟨(c₀, c₁), Subtype.ext (funext fun j ↦ (haff j).symm)⟩
  exact (LinearMap.finrank_le_finrank_of_surjective hsurj).trans_eq
    (by rw [Module.finrank_prod, Module.finrank_self])

/-- Scaling covariance of `secondDivDiffMatrix`: scaling $x$ by $c$ scales $L_2$ by
$c^{-2}$. -/
theorem secondDivDiffMatrix_mul_left {n : ℕ} (x : Fin n → ℝ) (c : ℝ) :
    secondDivDiffMatrix (fun j ↦ c * x j) = (c⁻¹ ^ 2) • secondDivDiffMatrix x := by
  have hscale : ∀ u v : ℝ, 2 / ((c * u) * (c * v)) = c⁻¹ ^ 2 * (2 / (u * v)) := fun u v ↦ by
    rw [show (c * u) * (c * v) = c ^ 2 * (u * v) by ring, div_mul_eq_div_div, div_eq_inv_mul,
      inv_pow]; ring
  ext i j; simp only [secondDivDiffMatrix_apply, Matrix.smul_apply, smul_eq_mul, ← mul_sub]
  split_ifs; exacts [hscale _ _, by rw [hscale, hscale]; ring, hscale _ _, by ring]

end SecondDivDiffMatrix


section SemilogSecondDiffAndJointKernel

/-- Second divided-difference stabilizing matrix $L_2$ on `semilogNode n tMin tMax`. -/
@[expose]
noncomputable def semilogSecondDiff (n : ℕ) (tMin tMax : ℝ) : Matrix (Fin (n - 2)) (Fin n) ℝ :=
  secondDivDiffMatrix (semilogNode n tMin tMax)
theorem semilogSecondDiff_def (n : ℕ) (tMin tMax : ℝ) :
    semilogSecondDiff n tMin tMax = secondDivDiffMatrix (semilogNode n tMin tMax) := rfl

/-- Scaling dependence of `semilogSecondDiff` for $c > 0$. -/
theorem semilogSecondDiff_mul_left (n : ℕ) (tMin tMax : ℝ) {c : ℝ} (hc : 0 < c) :
    semilogSecondDiff n (c * tMin) (c * tMax) = (c⁻¹ ^ 2) • semilogSecondDiff n tMin tMax := by
  rw [semilogSecondDiff_def, semilogSecondDiff_def,
    show semilogNode n (c * tMin) (c * tMax) = fun j ↦ c * semilogNode n tMin tMax j from
      funext (semilogNode_mul_left n tMin tMax hc), secondDivDiffMatrix_mul_left]

/-- Nontrivial discretization-parameter dependence of `semilogSecondDiff` for $n \ge 3$ and
$0 < c \ne 1$. -/
theorem semilogSecondDiff_mul_left_ne_self {n : ℕ} (hn : 3 ≤ n) {tMin tMax c : ℝ}
    (htMin : 0 < tMin) (htMax : tMin < tMax) (hc : 0 < c) (hc1 : c ≠ 1) :
    semilogSecondDiff n (c * tMin) (c * tMax) ≠ semilogSecondDiff n tMin tMax := by
  intro heq; rw [semilogSecondDiff_mul_left n tMin tMax hc] at heq
  let i₀ : Fin (n - 2) := ⟨0, by omega⟩
  let q : Fin n → ℝ := fun j ↦ (semilogNode n tMin tMax j) ^ 2
  have hact := congrFun (congrArg (fun M ↦ M *ᵥ q) heq) i₀
  have hquad : (semilogSecondDiff n tMin tMax *ᵥ q) i₀ = 2 := by
    simpa only [semilogSecondDiff_def, zero_add, zero_mul, one_mul, mul_one, q] using
      secondDivDiffMatrix_mulVec_quadratic (strictMono_semilogNode htMin htMax) 0 0 1 i₀
  rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, hquad] at hact
  exact hc1 (inv_eq_one.mp (by nlinarith [inv_pos.mpr hc]))

/-- **Fornberg spectral differentiation kernel bridge**: on any strictly increasing stencil $x$,
`fornbergDiffMatrix x 2` and `secondDivDiffMatrix x` have identical affine kernels. -/
theorem ker_fornbergDiffMatrix_two_eq_ker_secondDivDiffMatrix {n : ℕ} {x : Fin n → ℝ}
    (hx : StrictMono x) : LinearMap.ker (fornbergDiffMatrix x 2).mulVecLin =
      LinearMap.ker (secondDivDiffMatrix x).mulVecLin := by
  ext f; rw [LinearMap.mem_ker, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
    secondDivDiffMatrix_mulVec_eq_zero_iff_affine hx]
  refine ⟨fun hf ↦ ?_, fun ⟨c₀, c₁, haff⟩ ↦ ?_⟩
  · let u := lagrangeInterpLinearMap x f
    have hp_d2 : Polynomial.derivative^[2] u.1 = 0 := by
      rw [← polyEvalLinearMap_lagrangeInterp hx.injective f,
        fornbergDiffMatrix_mulVec_polyEval hx.injective 2 u] at hf
      have hker := congrArg (polyEvalLinearEquiv x hx.injective).symm hf
      rw [← polyEvalLinearEquiv_toLinearMap x hx.injective, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply, map_zero] at hker
      simpa only [polyDerivLinearMap_pow_apply, ZeroMemClass.coe_zero] using
        congrArg Subtype.val hker
    rw [Function.iterate_succ_apply', Function.iterate_one] at hp_d2
    let c₁ := u.1.derivative.coeff 0
    have hp0 : (u.1 - Polynomial.C c₁ * Polynomial.X).derivative = 0 := by
      rw [Polynomial.derivative_sub, Polynomial.eq_C_of_derivative_eq_zero hp_d2,
        Polynomial.derivative_C_mul, Polynomial.derivative_X, mul_one, sub_self]
    refine ⟨(u.1 - Polynomial.C c₁ * Polynomial.X).coeff 0, c₁, fun j ↦ ?_⟩
    rw [← lagrangeInterpLinearMap_eval_node hx.injective f j,
      show (lagrangeInterpLinearMap x f).1 = u.1 from rfl,
      ← sub_add_cancel u.1 (Polynomial.C c₁ * Polynomial.X),
      Polynomial.eq_C_of_derivative_eq_zero hp0]; simp
  · rcases Nat.lt_or_ge n 2 with hn2 | hn2
    · rw [fornbergDiffMatrix_eq_zero_of_card_le hx.injective (by simp; omega), Matrix.zero_mulVec]
    · let q : ℝ[X] := Polynomial.C c₀ + Polynomial.C c₁ * Polynomial.X
      have hq_deg : q.degree < Fintype.card (Fin n) := by
        rw [Fintype.card_fin]
        exact lt_of_le_of_lt (Polynomial.degree_add_le _ _)
          (max_lt (lt_of_le_of_lt Polynomial.degree_C_le
              (WithBot.coe_lt_coe.mpr (show 0 < n by omega)))
            (lt_of_le_of_lt (Polynomial.degree_C_mul_X_le c₁) (WithBot.coe_lt_coe.mpr hn2)))
      ext i; rw [show f = fun j ↦ q.eval (x j) by ext j; simp [q, haff j],
        fornbergDiffMatrix_mulVec_eval hx.injective 2 q hq_deg i]
      simp [q, Function.iterate_succ_apply']

private lemma affine_zero_of_orthog_strictMono {n : ℕ} (hn : 2 ≤ n) {x p q : Fin n → ℝ}
    (hx : StrictMono x) (hp : ∀ j : Fin n, 0 < p j) (hq : StrictMono q) {c₀ c₁ : ℝ}
    (h1 : ∑ j : Fin n, p j * (c₀ + c₁ * x j) = 0)
    (h2 : ∑ j : Fin n, p j * q j * (c₀ + c₁ * x j) = 0) : c₀ = 0 ∧ c₁ = 0 := by
  let A₀ := ∑ j : Fin n, p j; let A₁ := ∑ j : Fin n, p j * x j
  let B₀ := ∑ j : Fin n, p j * q j; let B₁ := ∑ j : Fin n, p j * q j * x j
  have hlin1 : A₀ * c₀ + A₁ * c₁ = 0 := by
    rw [← h1]; simp_rw [A₀, A₁, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hlin2 : B₀ * c₀ + B₁ * c₁ = 0 := by
    rw [← h2]; simp_rw [B₀, B₁, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  let T : Fin n → Fin n → ℝ := fun j k ↦ p j * p k * (x j - x k) * (q j - q k)
  have hT_lt : ∀ {j k : Fin n}, j < k → 0 < T j k := fun {j k} hjk ↦
    (mul_pos (mul_pos (hp j) (hp k)) (mul_pos_of_neg_of_neg (sub_neg.mpr (hx hjk))
      (sub_neg.mpr (hq hjk)))).trans_eq (by dsimp [T]; ring)
  have hT_nn : ∀ j k : Fin n, 0 ≤ T j k := fun j k ↦ by
    rcases lt_trichotomy j k with hjk | rfl | hkj
    · exact (hT_lt hjk).le
    · simp [T]
    · exact (hT_lt hkj).le.trans_eq (by dsimp [T]; ring)
  let j₀ : Fin n := ⟨0, by omega⟩; let j₁ : Fin n := ⟨1, by omega⟩
  have hcheb : ∑ j : Fin n, ∑ k : Fin n, T j k = 2 * (A₀ * B₁ - A₁ * B₀) := by
    have hexp : ∀ j k : Fin n, T j k = (p j * q j * x j) * p k - (p j * x j) * (p k * q k) -
        (p j * q j) * (p k * x k) + p j * (p k * q k * x k) := fun _ _ ↦ by dsimp [T]; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]; dsimp [A₀, A₁, B₀, B₁]; ring
  have hsum_pos : 0 < ∑ j : Fin n, ∑ k : Fin n, T j k :=
    lt_of_lt_of_le (hT_lt (show j₀ < j₁ by change 0 < 1; omega))
      ((Finset.single_le_sum (fun k _ ↦ hT_nn j₀ k) (Finset.mem_univ j₁)).trans
        (Finset.single_le_sum (fun j _ ↦ Finset.sum_nonneg fun k _ ↦ hT_nn j k)
          (Finset.mem_univ j₀)))
  have hdet_ne : A₀ * B₁ - A₁ * B₀ ≠ 0 := by linarith
  have hc0_mul : (A₀ * B₁ - A₁ * B₀) * c₀ = 0 := by linear_combination B₁ * hlin1 - A₁ * hlin2
  have hc1_mul : (A₀ * B₁ - A₁ * B₀) * c₁ = 0 := by linear_combination A₀ * hlin2 - B₀ * hlin1
  exact ⟨(mul_eq_zero.mp hc0_mul).resolve_left hdet_ne,
    (mul_eq_zero.mp hc1_mul).resolve_left hdet_ne⟩

/-- **General trivial joint kernel criterion**: if `t : Fin n → ℝ` is strictly increasing, every
vector in $\ker \Omega$ is affine on `t`, and some pair of rows $r_1, r_2$ of $K$ satisfies
$K_{r_2, j} = K_{r_1, j} q_j$ with $K_{r_1, j} > 0$ and `StrictMono q`, then $K$ and $\Omega$
have trivial joint kernel. -/
theorem hasJointTrivialKernel_of_strictMono_ratio_of_ker_affine {m p : Type*} {n : ℕ}
    (t : Fin n → ℝ) (ht : StrictMono t) (K : Matrix m (Fin n) ℝ) (Ω : Matrix p (Fin n) ℝ)
    (hΩ : ∀ f : Fin n → ℝ, Ω *ᵥ f = 0 → ∃ c₀ c₁ : ℝ, ∀ j : Fin n, f j = c₀ + c₁ * t j)
    (r₁ r₂ : m) (q : Fin n → ℝ) (hpos : ∀ j : Fin n, 0 < K r₁ j) (hq : StrictMono q)
    (hratio : ∀ j : Fin n, K r₂ j = K r₁ j * q j) :
    Matrix.HasJointTrivialKernel K Ω := by
  rw [Matrix.hasJointTrivialKernel_iff]; intro f hK hΩf
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · interval_cases n
    · ext j; exact Fin.elim0 j
    · have hrow := congrFun hK r₁
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Pi.zero_apply] at hrow
      ext j; simpa only [Subsingleton.elim j 0, Pi.zero_apply] using
        (mul_eq_zero.mp hrow).resolve_left (hpos 0).ne'
  · rcases hΩ f hΩf with ⟨c₀, c₁, haff⟩
    have hrow1 : ∑ j : Fin n, K r₁ j * (c₀ + c₁ * t j) = 0 := by
      simpa only [Matrix.mulVec, dotProduct, haff, Pi.zero_apply] using congrFun hK r₁
    have hrow2 : ∑ j : Fin n, K r₁ j * q j * (c₀ + c₁ * t j) = 0 := by
      simpa only [Matrix.mulVec, dotProduct, hratio, haff, Pi.zero_apply] using congrFun hK r₂
    obtain ⟨rfl, rfl⟩ := affine_zero_of_orthog_strictMono hn2 ht hpos hq hrow1 hrow2
    ext j; simp [haff j]

/-- **Quadrature- and stencil-general trivial joint kernel for `laplaceQuadMatrix`**: holds for
arbitrary strictly increasing nodes `t`, positive weights `w`, non-constant `s`, and any stabilizer
$\Omega$ whose kernel is affine on `t`. -/
theorem hasJointTrivialKernel_laplaceQuadMatrix_of_ker_affine {m p : Type*} {s : m → ℝ}
    (hs : ∃ i₁ i₂ : m, s i₁ ≠ s i₂) {n : ℕ} {t w : Fin n → ℝ} (ht : StrictMono t)
    (hw : ∀ j : Fin n, 0 < w j) (Ω : Matrix p (Fin n) ℝ)
    (hΩ : ∀ f : Fin n → ℝ, Ω *ᵥ f = 0 → ∃ c₀ c₁ : ℝ, ∀ j : Fin n, f j = c₀ + c₁ * t j) :
    Matrix.HasJointTrivialKernel (laplaceQuadMatrix s t w) Ω := by
  have hlt : ∀ {i₁ i₂ : m}, s i₁ < s i₂ →
      Matrix.HasJointTrivialKernel (laplaceQuadMatrix s t w) Ω := fun {i₁ i₂} hsi ↦
    hasJointTrivialKernel_of_strictMono_ratio_of_ker_affine t ht _ Ω hΩ i₂ i₁
      (fun j ↦ Real.exp ((s i₂ - s i₁) * t j)) (fun j ↦ mul_pos (hw j) (Real.exp_pos _))
      (fun _ _ hab ↦ Real.exp_strictMono (mul_lt_mul_of_pos_left (ht hab) (sub_pos.mpr hsi)))
      fun j ↦ by simp only [laplaceQuadMatrix_apply, mul_assoc, ← Real.exp_add]; congr 2; ring
  rcases hs with ⟨i₁, i₂, hne⟩; rcases lt_or_gt_of_ne hne with h | h <;> exact hlt h

/-- **Quadrature- and stencil-general trivial joint kernel for `nmrQuadMatrix`**: holds for
arbitrary positive strictly increasing nodes `t`, positive weights `w`, non-constant `s`, and any
stabilizer $\Omega$ whose kernel is affine on `t`. -/
theorem hasJointTrivialKernel_nmrQuadMatrix_of_ker_affine {m p : Type*} {s : m → ℝ}
    (hs : ∃ i₁ i₂ : m, s i₁ ≠ s i₂) {n : ℕ} {t w : Fin n → ℝ} (ht_pos : ∀ j : Fin n, 0 < t j)
    (ht : StrictMono t) (hw : ∀ j : Fin n, 0 < w j) (Ω : Matrix p (Fin n) ℝ)
    (hΩ : ∀ f : Fin n → ℝ, Ω *ᵥ f = 0 → ∃ c₀ c₁ : ℝ, ∀ j : Fin n, f j = c₀ + c₁ * t j) :
    Matrix.HasJointTrivialKernel (nmrQuadMatrix s t w) Ω := by
  have hlt : ∀ {i₁ i₂ : m}, s i₁ < s i₂ →
      Matrix.HasJointTrivialKernel (nmrQuadMatrix s t w) Ω := fun {i₁ i₂} hsi ↦
    hasJointTrivialKernel_of_strictMono_ratio_of_ker_affine t ht _ Ω hΩ i₁ i₂
      (fun j ↦ Real.exp (-(s i₂ - s i₁) / t j)) (fun j ↦ mul_pos (hw j) (Real.exp_pos _))
      (fun a _ hab ↦ Real.exp_strictMono (by
        simpa only [neg_div] using neg_lt_neg (div_lt_div_of_pos_left (sub_pos.mpr hsi)
          (ht_pos a) (ht hab))))
      fun j ↦ by simp only [nmrQuadMatrix_apply, mul_assoc, ← Real.exp_add]; congr 2; ring
  rcases hs with ⟨i₁, i₂, hne⟩; rcases lt_or_gt_of_ne hne with h | h <;> exact hlt h

/-- **Fornberg-stencil trivial joint kernel for `laplaceQuadMatrix`** on any strictly increasing
grid `t` with positive weights `w` and non-constant `s`. -/
theorem hasJointTrivialKernel_laplaceQuadMatrix_fornberg {m : Type*} {s : m → ℝ}
    (hs : ∃ i₁ i₂ : m, s i₁ ≠ s i₂) {n : ℕ} {t w : Fin n → ℝ} (ht : StrictMono t)
    (hw : ∀ j : Fin n, 0 < w j) :
    Matrix.HasJointTrivialKernel (laplaceQuadMatrix s t w) (fornbergDiffMatrix t 2) :=
  hasJointTrivialKernel_laplaceQuadMatrix_of_ker_affine hs ht hw (fornbergDiffMatrix t 2)
    fun f hf ↦ (secondDivDiffMatrix_mulVec_eq_zero_iff_affine ht f).mp <| by
      rw [← Matrix.mulVecLin_apply, ← LinearMap.mem_ker,
        ← ker_fornbergDiffMatrix_two_eq_ker_secondDivDiffMatrix ht]
      exact LinearMap.mem_ker.mpr hf

/-- **Fornberg-stencil trivial joint kernel for `nmrQuadMatrix`** on any positive strictly
increasing grid `t` with positive weights `w` and non-constant `s`. -/
theorem hasJointTrivialKernel_nmrQuadMatrix_fornberg {m : Type*} {s : m → ℝ}
    (hs : ∃ i₁ i₂ : m, s i₁ ≠ s i₂) {n : ℕ} {t w : Fin n → ℝ} (ht_pos : ∀ j : Fin n, 0 < t j)
    (ht : StrictMono t) (hw : ∀ j : Fin n, 0 < w j) :
    Matrix.HasJointTrivialKernel (nmrQuadMatrix s t w) (fornbergDiffMatrix t 2) :=
  hasJointTrivialKernel_nmrQuadMatrix_of_ker_affine hs ht_pos ht hw (fornbergDiffMatrix t 2)
    fun f hf ↦ (secondDivDiffMatrix_mulVec_eq_zero_iff_affine ht f).mp <| by
      rw [← Matrix.mulVecLin_apply, ← LinearMap.mem_ker,
        ← ker_fornbergDiffMatrix_two_eq_ker_secondDivDiffMatrix ht]
      exact LinearMap.mem_ker.mpr hf

/-- **Unconditional trivial joint kernel for `paramLaplaceMatrix` and `semilogSecondDiff`** when
$s_{i_1} \ne s_{i_2}$ and $0 < t_{\mathrm{min}} < t_{\mathrm{max}}$. -/
theorem hasJointTrivialKernel_paramLaplaceMatrix_semilogSecondDiff {m : Type*} {s : m → ℝ}
    (hs : ∃ i₁ i₂ : m, s i₁ ≠ s i₂) (n : ℕ) {tMin tMax : ℝ}
    (htMin : 0 < tMin) (htMax : tMin < tMax) :
    Matrix.HasJointTrivialKernel (paramLaplaceMatrix s n tMin tMax)
      (semilogSecondDiff n tMin tMax) :=
  hasJointTrivialKernel_laplaceQuadMatrix_of_ker_affine hs (strictMono_semilogNode htMin htMax)
    (semilogWeight_pos htMin htMax) (semilogSecondDiff n tMin tMax)
    fun f hf ↦ (secondDivDiffMatrix_mulVec_eq_zero_iff_affine
      (strictMono_semilogNode htMin htMax) f).mp hf

/-- **Unconditional trivial joint kernel for `paramNmrMatrix` and `semilogSecondDiff`** when
$s_{i_1} \ne s_{i_2}$ and $0 < t_{\mathrm{min}} < t_{\mathrm{max}}$. -/
theorem hasJointTrivialKernel_paramNmrMatrix_semilogSecondDiff {m : Type*} {s : m → ℝ}
    (hs : ∃ i₁ i₂ : m, s i₁ ≠ s i₂) (n : ℕ) {tMin tMax : ℝ}
    (htMin : 0 < tMin) (htMax : tMin < tMax) :
    Matrix.HasJointTrivialKernel (paramNmrMatrix s n tMin tMax)
      (semilogSecondDiff n tMin tMax) :=
  hasJointTrivialKernel_nmrQuadMatrix_of_ker_affine hs (semilogNode_pos htMin htMax)
    (strictMono_semilogNode htMin htMax) (semilogWeight_pos htMin htMax)
    (semilogSecondDiff n tMin tMax) fun f hf ↦ (secondDivDiffMatrix_mulVec_eq_zero_iff_affine
      (strictMono_semilogNode htMin htMax) f).mp hf

private lemma not_hasJointTrivialKernel_of_const_rows {m : Type*} {n : ℕ} {t : Fin n → ℝ}
    (hn : 2 ≤ n) (ht : StrictMono t) (K : Matrix m (Fin n) ℝ)
    (hconst : ∀ i₁ i₂ : m, K i₁ = K i₂) :
    ¬ Matrix.HasJointTrivialKernel K (secondDivDiffMatrix t) := by
  intro hker; rw [Matrix.hasJointTrivialKernel_iff] at hker
  rcases isEmpty_or_nonempty m with hm | hne
  · have hzero := hker (fun _ ↦ 1) (by ext i; exact hm.elim i)
      ((secondDivDiffMatrix_mulVec_eq_zero_iff_affine ht _).mpr ⟨1, 0, fun _ ↦ by ring⟩)
    have h0 := congrFun hzero ⟨0, by omega⟩; norm_num at h0
  · obtain ⟨i₀⟩ := hne
    let A₀ : ℝ := ∑ j : Fin n, K i₀ j
    let A₁ : ℝ := ∑ j : Fin n, K i₀ j * t j
    let f : Fin n → ℝ := fun j ↦ A₀ * t j - A₁
    have hKf : K *ᵥ f = 0 := by
      ext i; rw [Matrix.mulVec, dotProduct, Pi.zero_apply, hconst i i₀]
      simp only [f, mul_sub, Finset.sum_sub_distrib]
      have h1 : ∑ j : Fin n, K i₀ j * (A₀ * t j) = A₀ * A₁ := by
        simp only [A₁, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have h2 : ∑ j : Fin n, K i₀ j * A₁ = A₀ * A₁ := by
        rw [← Finset.sum_mul]
      rw [h1, h2, sub_self]
    have hLf : secondDivDiffMatrix t *ᵥ f = 0 :=
      (secondDivDiffMatrix_mulVec_eq_zero_iff_affine ht f).mpr
        ⟨-A₁, A₀, fun j ↦ by simp only [f]; ring⟩
    have hf0 := hker f hKf hLf
    let j₀ : Fin n := ⟨0, by omega⟩; let j₁ : Fin n := ⟨1, by omega⟩
    have hf0_diff : f j₁ - f j₀ = 0 := by rw [hf0]; simp
    have hA₀ : A₀ = 0 := by
      have hmul : A₀ * (t j₁ - t j₀) = 0 := by
        simpa only [f, sub_sub_sub_cancel_right, ← mul_sub] using hf0_diff
      exact (mul_eq_zero.mp hmul).resolve_right
        (sub_ne_zero.mpr (ht (show j₀ < j₁ by change 0 < 1; omega)).ne')
    have hA₁ : A₁ = 0 := by
      have hf0_j₀ : A₀ * t j₀ - A₁ = 0 := congrFun hf0 j₀
      rwa [hA₀, zero_mul, zero_sub, neg_eq_zero] at hf0_j₀
    have hKf_const : K *ᵥ (fun _ ↦ 1) = 0 := by
      ext i; rw [Matrix.mulVec, dotProduct, Pi.zero_apply, hconst i i₀]
      simpa only [mul_one] using hA₀
    have hLf_const : secondDivDiffMatrix t *ᵥ (fun _ ↦ 1) = 0 :=
      (secondDivDiffMatrix_mulVec_eq_zero_iff_affine ht _).mpr ⟨1, 0, fun _ ↦ by ring⟩
    have h1 := congrFun (hker (fun _ ↦ 1) hKf_const hLf_const) j₀; norm_num at h1

/-- **Necessity of non-constant $s$ for Laplace $L_2$ Tikhonov uniqueness**: if $s$ is constant and
$n \ge 2$, then `paramLaplaceMatrix s n tMin tMax` and `semilogSecondDiff n tMin tMax` share a
nontrivial joint kernel vector. -/
theorem not_hasJointTrivialKernel_paramLaplaceMatrix_semilogSecondDiff_of_const {m : Type*}
    {s : m → ℝ} (hconst : ∀ i₁ i₂ : m, s i₁ = s i₂) {n : ℕ} (hn : 2 ≤ n) {tMin tMax : ℝ}
    (htMin : 0 < tMin) (htMax : tMin < tMax) :
    ¬ Matrix.HasJointTrivialKernel (paramLaplaceMatrix s n tMin tMax)
      (semilogSecondDiff n tMin tMax) :=
  not_hasJointTrivialKernel_of_const_rows hn (strictMono_semilogNode htMin htMax) _
    fun i₁ i₂ ↦ by ext j; simp [paramLaplaceMatrix_apply, hconst i₁ i₂]

/-- **Necessity of non-constant $s$ for NMR $L_2$ Tikhonov uniqueness**: if $s$ is constant and
$n \ge 2$, then `paramNmrMatrix s n tMin tMax` and `semilogSecondDiff n tMin tMax` share a
nontrivial joint kernel vector. -/
theorem not_hasJointTrivialKernel_paramNmrMatrix_semilogSecondDiff_of_const {m : Type*}
    {s : m → ℝ} (hconst : ∀ i₁ i₂ : m, s i₁ = s i₂) {n : ℕ} (hn : 2 ≤ n) {tMin tMax : ℝ}
    (htMin : 0 < tMin) (htMax : tMin < tMax) :
    ¬ Matrix.HasJointTrivialKernel (paramNmrMatrix s n tMin tMax)
      (semilogSecondDiff n tMin tMax) :=
  not_hasJointTrivialKernel_of_const_rows hn (strictMono_semilogNode htMin htMax) _
    fun i₁ i₂ ↦ by ext j; simp [paramNmrMatrix_apply, hconst i₁ i₂]

end SemilogSecondDiffAndJointKernel

/-! ### 4. Parametrized Tikhonov Reconstructions, Four-Parameter GCV, and Non-Exactness -/

section ParametrizedTikhonovSolutions

variable {m : Type*} [Fintype m]

/-- Standard ($\Omega = I$) parametrized Tikhonov regularized solution
$f_r^{(I)} = (K^\top K + \alpha I)^{-1} K^\top g$. -/
@[expose]
noncomputable def paramTikhonovIdSol {n : ℕ} (K : Matrix m (Fin n) ℝ) (g : m → ℝ) (α : ℝ) :
    Fin n → ℝ := Matrix.genTikhonovRegMatrix K (1 : Matrix (Fin n) (Fin n) ℝ) α *ᵥ g
theorem paramTikhonovIdSol_def {n : ℕ} (K : Matrix m (Fin n) ℝ) (g : m → ℝ) (α : ℝ) :
    paramTikhonovIdSol K g α =
      Matrix.genTikhonovRegMatrix K (1 : Matrix (Fin n) (Fin n) ℝ) α *ᵥ g := rfl
@[simp, grind =] theorem paramTikhonovIdSol_zero_data {n : ℕ} (K : Matrix m (Fin n) ℝ) (α : ℝ) :
    paramTikhonovIdSol K 0 α = 0 := by rw [paramTikhonovIdSol_def, Matrix.mulVec_zero]
@[simp, grind =] theorem paramTikhonovIdSol_smul_data {n : ℕ} (K : Matrix m (Fin n) ℝ)
    (c : ℝ) (g : m → ℝ) (α : ℝ) :
    paramTikhonovIdSol K (c • g) α = c • paramTikhonovIdSol K g α := Matrix.mulVec_smul _ c g

/-- Second-derivative ($\Omega = L_2$) parametrized Tikhonov regularized solution
$f_r^{(L)} = (K^\top K + \alpha L_2^\top L_2)^{-1} K^\top g$. -/
@[expose] noncomputable def paramTikhonovL2Sol {n : ℕ} (K : Matrix m (Fin n) ℝ) (g : m → ℝ)
    (α tMin tMax : ℝ) : Fin n → ℝ :=
  Matrix.genTikhonovRegMatrix K (semilogSecondDiff n tMin tMax) α *ᵥ g
theorem paramTikhonovL2Sol_def {n : ℕ} (K : Matrix m (Fin n) ℝ) (g : m → ℝ) (α tMin tMax : ℝ) :
    paramTikhonovL2Sol K g α tMin tMax =
      Matrix.genTikhonovRegMatrix K (semilogSecondDiff n tMin tMax) α *ᵥ g := rfl
@[simp, grind =] theorem paramTikhonovL2Sol_zero_data {n : ℕ} (K : Matrix m (Fin n) ℝ)
    (α tMin tMax : ℝ) : paramTikhonovL2Sol K 0 α tMin tMax = 0 := by
  rw [paramTikhonovL2Sol_def, Matrix.mulVec_zero]
@[simp, grind =] theorem paramTikhonovL2Sol_smul_data {n : ℕ} (K : Matrix m (Fin n) ℝ)
    (c : ℝ) (g : m → ℝ) (α tMin tMax : ℝ) :
    paramTikhonovL2Sol K (c • g) α tMin tMax = c • paramTikhonovL2Sol K g α tMin tMax :=
  Matrix.mulVec_smul _ c g

/-- **Variational characterization for $\Omega = I$** when $\alpha > 0$. -/
theorem isMinOn_tikhonovPenalty_iff_eq_paramTikhonovIdSol {n : ℕ} (K : Matrix m (Fin n) ℝ)
    {α : ℝ} (hα : 0 < α) (g : m → ℝ) (f : Fin n → ℝ) :
    IsMinOn (fun x : Fin n → ℝ ↦ Matrix.vecL2NormSq (K *ᵥ x - g) + α * Matrix.vecL2NormSq x)
        Set.univ f ↔ f = paramTikhonovIdSol K g α := by
  simpa only [Matrix.one_mulVec, paramTikhonovIdSol_def] using
    Matrix.isMinOn_tikhonovPenalty_iff_eq_genTikhonovRegMatrix_mulVec
      (Matrix.hasJointTrivialKernel_one_right K) hα g f
/-- Unique global standard Tikhonov minimizer ($\Omega = I$) for $\alpha > 0$. -/
theorem existsUnique_isMinOn_paramTikhonovId {n : ℕ} (K : Matrix m (Fin n) ℝ) {α : ℝ} (hα : 0 < α)
    (g : m → ℝ) : ∃! f : Fin n → ℝ,
      IsMinOn (fun x : Fin n → ℝ ↦ Matrix.vecL2NormSq (K *ᵥ x - g) + α * Matrix.vecL2NormSq x)
        Set.univ f := by
  simpa only [Matrix.one_mulVec] using
    Matrix.existsUnique_isMinOn_tikhonovPenalty (Matrix.hasJointTrivialKernel_one_right K) hα g

/-- **Unconditional variational characterization for Laplace regularization ($\Omega = L_2$)**. -/
theorem isMinOn_laplace_l2Penalty_iff_eq_paramTikhonovL2Sol {s : m → ℝ}
    (hs : ∃ i₁ i₂ : m, s i₁ ≠ s i₂) (n : ℕ) {α tMin tMax : ℝ} (hα : 0 < α) (htMin : 0 < tMin)
    (htMax : tMin < tMax) (g : m → ℝ) (f : Fin n → ℝ) :
    IsMinOn (fun x : Fin n → ℝ ↦ Matrix.vecL2NormSq (paramLaplaceMatrix s n tMin tMax *ᵥ x - g) +
        α * Matrix.vecL2NormSq (semilogSecondDiff n tMin tMax *ᵥ x)) Set.univ f ↔
      f = paramTikhonovL2Sol (paramLaplaceMatrix s n tMin tMax) g α tMin tMax :=
  Matrix.isMinOn_tikhonovPenalty_iff_eq_genTikhonovRegMatrix_mulVec
    (hasJointTrivialKernel_paramLaplaceMatrix_semilogSecondDiff hs n htMin htMax) hα g f
/-- Unique global Laplace $L_2$-Tikhonov minimizer when $s_{i_1} \ne s_{i_2}$ and $\alpha > 0$. -/
theorem existsUnique_isMinOn_laplace_l2Penalty {s : m → ℝ} (hs : ∃ i₁ i₂ : m, s i₁ ≠ s i₂) (n : ℕ)
    {α tMin tMax : ℝ} (hα : 0 < α) (htMin : 0 < tMin) (htMax : tMin < tMax) (g : m → ℝ) :
    ∃! f : Fin n → ℝ, IsMinOn (fun x : Fin n → ℝ ↦
      Matrix.vecL2NormSq (paramLaplaceMatrix s n tMin tMax *ᵥ x - g) +
        α * Matrix.vecL2NormSq (semilogSecondDiff n tMin tMax *ᵥ x)) Set.univ f :=
  Matrix.existsUnique_isMinOn_tikhonovPenalty
    (hasJointTrivialKernel_paramLaplaceMatrix_semilogSecondDiff hs n htMin htMax) hα g

/-- **Unconditional variational characterization for NMR regularization ($\Omega = L_2$)**. -/
theorem isMinOn_nmr_l2Penalty_iff_eq_paramTikhonovL2Sol {s : m → ℝ} (hs : ∃ i₁ i₂ : m, s i₁ ≠ s i₂)
    (n : ℕ) {α tMin tMax : ℝ} (hα : 0 < α) (htMin : 0 < tMin) (htMax : tMin < tMax) (g : m → ℝ)
    (f : Fin n → ℝ) :
    IsMinOn (fun x : Fin n → ℝ ↦ Matrix.vecL2NormSq (paramNmrMatrix s n tMin tMax *ᵥ x - g) +
        α * Matrix.vecL2NormSq (semilogSecondDiff n tMin tMax *ᵥ x)) Set.univ f ↔
      f = paramTikhonovL2Sol (paramNmrMatrix s n tMin tMax) g α tMin tMax :=
  Matrix.isMinOn_tikhonovPenalty_iff_eq_genTikhonovRegMatrix_mulVec
    (hasJointTrivialKernel_paramNmrMatrix_semilogSecondDiff hs n htMin htMax) hα g f
/-- Unique global NMR $L_2$-Tikhonov minimizer when $s_{i_1} \ne s_{i_2}$ and $\alpha > 0$. -/
theorem existsUnique_isMinOn_nmr_l2Penalty {s : m → ℝ} (hs : ∃ i₁ i₂ : m, s i₁ ≠ s i₂) (n : ℕ)
    {α tMin tMax : ℝ} (hα : 0 < α) (htMin : 0 < tMin) (htMax : tMin < tMax) (g : m → ℝ) :
    ∃! f : Fin n → ℝ, IsMinOn (fun x : Fin n → ℝ ↦
      Matrix.vecL2NormSq (paramNmrMatrix s n tMin tMax *ᵥ x - g) +
        α * Matrix.vecL2NormSq (semilogSecondDiff n tMin tMax *ᵥ x)) Set.univ f :=
  Matrix.existsUnique_isMinOn_tikhonovPenalty
    (hasJointTrivialKernel_paramNmrMatrix_semilogSecondDiff hs n htMin htMax) hα g

/-- **Rank-deficiency non-exactness of agreeing regularized solutions** whenever $|m| < n$. -/
theorem exists_underdetermined_tikhonov_far_from_exact {n : ℕ} (hmn : Fintype.card m < n)
    (K : Matrix m (Fin n) ℝ) (α tMin tMax : ℝ) {M : ℝ} (hM : 0 < M) :
    ∃ fExact : Fin n → ℝ, K *ᵥ fExact = 0 ∧
      paramTikhonovIdSol K (K *ᵥ fExact) α = paramTikhonovL2Sol K (K *ᵥ fExact) α tMin tMax ∧
      M < Matrix.vecL2NormSq (paramTikhonovIdSol K (K *ᵥ fExact) α - fExact) := by
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker K.mulVecLin) := by
    have hsum := LinearMap.finrank_range_add_finrank_ker K.mulVecLin
    have hdom : Module.finrank ℝ (Fin n → ℝ) = n := by rw [Module.finrank_pi ℝ, Fintype.card_fin]
    have hran := (Submodule.finrank_le (LinearMap.range K.mulVecLin)).trans_eq (Module.finrank_pi ℝ)
    omega
  have hker_ne : LinearMap.ker K.mulVecLin ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hker_pos; exact lt_irrefl 0 hker_pos
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hker_ne with ⟨v, hv_ker, hv_ne⟩
  have hv0 : K *ᵥ v = 0 := LinearMap.mem_ker.mp hv_ker
  have hv_norm : 0 < Matrix.vecL2NormSq v := Matrix.vecL2NormSq_pos_iff.mpr hv_ne
  let R := Real.sqrt ((M + 1) / Matrix.vecL2NormSq v)
  have hg0 : K *ᵥ (R • v) = 0 := by rw [Matrix.mulVec_smul, hv0, smul_zero]
  refine ⟨R • v, hg0, by rw [hg0, paramTikhonovIdSol_zero_data, paramTikhonovL2Sol_zero_data], ?_⟩
  rw [hg0, paramTikhonovIdSol_zero_data, zero_sub, Matrix.vecL2NormSq_neg, Matrix.vecL2NormSq_smul]
  dsimp [R]; rw [Real.sq_sqrt (div_pos (by linarith) hv_norm).le, div_mul_cancel₀ _ hv_norm.ne']
  linarith

end ParametrizedTikhonovSolutions

section ParametrizedGCV

private lemma continuousOn_secondDivDiffMatrix (n : ℕ) :
    ContinuousOn (secondDivDiffMatrix : (Fin n → ℝ) → Matrix (Fin (n - 2)) (Fin n) ℝ)
      {x : Fin n → ℝ | StrictMono x} :=
  continuousOn_matrix fun i j ↦ by
    let j₀ : Fin n := ⟨i.1, by omega⟩; let j₁ : Fin n := ⟨i.1 + 1, by omega⟩
    let j₂ : Fin n := ⟨i.1 + 2, by omega⟩
    have hc : ∀ {a b : Fin n}, a < b → ContinuousOn (fun x : Fin n → ℝ ↦ x b - x a)
        {x | StrictMono x} ∧ ∀ x ∈ {x : Fin n → ℝ | StrictMono x}, x b - x a ≠ 0 := fun hab ↦
      ⟨(continuous_apply _).continuousOn.sub (continuous_apply _).continuousOn,
        fun _ hx ↦ sub_ne_zero.mpr (hx hab).ne'⟩
    obtain ⟨hc20, hne20⟩ := hc (show j₀ < j₂ by change i.1 < i.1 + 2; omega)
    obtain ⟨hc10, hne10⟩ := hc (show j₀ < j₁ by change i.1 < i.1 + 1; omega)
    obtain ⟨hc21, hne21⟩ := hc (show j₁ < j₂ by change i.1 + 1 < i.1 + 2; omega)
    have hd1 := (continuousOn_const (c := (2 : ℝ))).div (hc20.mul hc10) fun x hx ↦
      mul_ne_zero (hne20 x hx) (hne10 x hx)
    have hd2 := (continuousOn_const (c := (2 : ℝ))).div (hc20.mul hc21) fun x hx ↦
      mul_ne_zero (hne20 x hx) (hne21 x hx)
    simp only [secondDivDiffMatrix_apply]
    change ContinuousOn (fun x : Fin n → ℝ ↦ if j = j₀ then 2 / ((x j₂ - x j₀) * (x j₁ - x j₀))
      else if j = j₁ then -(2 / ((x j₂ - x j₀) * (x j₂ - x j₁)) +
        2 / ((x j₂ - x j₀) * (x j₁ - x j₀)))
      else if j = j₂ then 2 / ((x j₂ - x j₀) * (x j₂ - x j₁)) else 0) _
    split_ifs; exacts [hd1, (hd2.add hd1).neg, hd2, continuousOn_const]

private lemma continuousOn_semilogSecondDiff (n : ℕ) :
    ContinuousOn (fun q : ℝ × ℝ ↦ semilogSecondDiff n q.1 q.2)
      {q : ℝ × ℝ | 0 < q.1 ∧ q.1 < q.2} :=
  (continuousOn_secondDivDiffMatrix n).comp (continuousOn_pi.mpr (continuousOn_semilogNode n))
    fun _ hq ↦ strictMono_semilogNode hq.1 hq.2

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Four-parameter GCV objective for the Laplace relaxation equation with $\Omega = I$. -/
@[expose] noncomputable def laplaceParamGcvId (s g : m → ℝ) (α : ℝ) (n : ℕ) (tMin tMax : ℝ) : ℝ :=
  Matrix.gcvScore (paramLaplaceMatrix s n tMin tMax)
    (Matrix.genTikhonovRegMatrix (paramLaplaceMatrix s n tMin tMax)
      (1 : Matrix (Fin n) (Fin n) ℝ) α) g
theorem laplaceParamGcvId_def (s g : m → ℝ) (α : ℝ) (n : ℕ) (tMin tMax : ℝ) :
    laplaceParamGcvId s g α n tMin tMax = Matrix.gcvScore (paramLaplaceMatrix s n tMin tMax)
      (Matrix.genTikhonovRegMatrix (paramLaplaceMatrix s n tMin tMax)
        (1 : Matrix (Fin n) (Fin n) ℝ) α) g := rfl
/-- Four-parameter GCV objective for the Laplace relaxation equation with $\Omega = L_2$. -/
@[expose] noncomputable def laplaceParamGcvL2 (s g : m → ℝ) (α : ℝ) (n : ℕ) (tMin tMax : ℝ) : ℝ :=
  Matrix.gcvScore (paramLaplaceMatrix s n tMin tMax) (Matrix.genTikhonovRegMatrix
    (paramLaplaceMatrix s n tMin tMax) (semilogSecondDiff n tMin tMax) α) g
theorem laplaceParamGcvL2_def (s g : m → ℝ) (α : ℝ) (n : ℕ) (tMin tMax : ℝ) :
    laplaceParamGcvL2 s g α n tMin tMax = Matrix.gcvScore (paramLaplaceMatrix s n tMin tMax)
      (Matrix.genTikhonovRegMatrix (paramLaplaceMatrix s n tMin tMax)
        (semilogSecondDiff n tMin tMax) α) g := rfl
/-- Four-parameter GCV objective for the NMR relaxometry equation with $\Omega = I$. -/
@[expose] noncomputable def nmrParamGcvId (s g : m → ℝ) (α : ℝ) (n : ℕ) (tMin tMax : ℝ) : ℝ :=
  Matrix.gcvScore (paramNmrMatrix s n tMin tMax)
    (Matrix.genTikhonovRegMatrix (paramNmrMatrix s n tMin tMax)
      (1 : Matrix (Fin n) (Fin n) ℝ) α) g
theorem nmrParamGcvId_def (s g : m → ℝ) (α : ℝ) (n : ℕ) (tMin tMax : ℝ) :
    nmrParamGcvId s g α n tMin tMax = Matrix.gcvScore (paramNmrMatrix s n tMin tMax)
      (Matrix.genTikhonovRegMatrix (paramNmrMatrix s n tMin tMax)
        (1 : Matrix (Fin n) (Fin n) ℝ) α) g := rfl
/-- Four-parameter GCV objective for the NMR relaxometry equation with $\Omega = L_2$. -/
@[expose] noncomputable def nmrParamGcvL2 (s g : m → ℝ) (α : ℝ) (n : ℕ) (tMin tMax : ℝ) : ℝ :=
  Matrix.gcvScore (paramNmrMatrix s n tMin tMax) (Matrix.genTikhonovRegMatrix
    (paramNmrMatrix s n tMin tMax) (semilogSecondDiff n tMin tMax) α) g
theorem nmrParamGcvL2_def (s g : m → ℝ) (α : ℝ) (n : ℕ) (tMin tMax : ℝ) :
    nmrParamGcvL2 s g α n tMin tMax = Matrix.gcvScore (paramNmrMatrix s n tMin tMax)
      (Matrix.genTikhonovRegMatrix (paramNmrMatrix s n tMin tMax)
        (semilogSecondDiff n tMin tMax) α) g := rfl

/-- Quotient form $\|K f_r^{(I)} - g\|_2^2 / \mathrm{trace}(I - K K^\sharp)^2$ of
`laplaceParamGcvId`. -/
theorem laplaceParamGcvId_eq_div (s g : m → ℝ) (α : ℝ) (n : ℕ) (tMin tMax : ℝ) :
    laplaceParamGcvId s g α n tMin tMax = Matrix.vecL2NormSq (paramLaplaceMatrix s n tMin tMax *ᵥ
          paramTikhonovIdSol (paramLaplaceMatrix s n tMin tMax) g α - g) /
        (Matrix.residualDoF (paramLaplaceMatrix s n tMin tMax)
          (Matrix.genTikhonovRegMatrix (paramLaplaceMatrix s n tMin tMax)
            (1 : Matrix (Fin n) (Fin n) ℝ) α)) ^ 2 := rfl
/-- Quotient form $\|K f_r^{(L)} - g\|_2^2 / \mathrm{trace}(I - K K^\sharp)^2$ of
`laplaceParamGcvL2`. -/
theorem laplaceParamGcvL2_eq_div (s g : m → ℝ) (α : ℝ) (n : ℕ) (tMin tMax : ℝ) :
    laplaceParamGcvL2 s g α n tMin tMax = Matrix.vecL2NormSq (paramLaplaceMatrix s n tMin tMax *ᵥ
          paramTikhonovL2Sol (paramLaplaceMatrix s n tMin tMax) g α tMin tMax - g) /
        (Matrix.residualDoF (paramLaplaceMatrix s n tMin tMax)
          (Matrix.genTikhonovRegMatrix (paramLaplaceMatrix s n tMin tMax)
            (semilogSecondDiff n tMin tMax) α)) ^ 2 := rfl
/-- Quotient form $\|K f_r^{(I)} - g\|_2^2 / \mathrm{trace}(I - K K^\sharp)^2$ of
`nmrParamGcvId`. -/
theorem nmrParamGcvId_eq_div (s g : m → ℝ) (α : ℝ) (n : ℕ) (tMin tMax : ℝ) :
    nmrParamGcvId s g α n tMin tMax = Matrix.vecL2NormSq (paramNmrMatrix s n tMin tMax *ᵥ
          paramTikhonovIdSol (paramNmrMatrix s n tMin tMax) g α - g) /
        (Matrix.residualDoF (paramNmrMatrix s n tMin tMax)
          (Matrix.genTikhonovRegMatrix (paramNmrMatrix s n tMin tMax)
            (1 : Matrix (Fin n) (Fin n) ℝ) α)) ^ 2 := rfl
/-- Quotient form $\|K f_r^{(L)} - g\|_2^2 / \mathrm{trace}(I - K K^\sharp)^2$ of
`nmrParamGcvL2`. -/
theorem nmrParamGcvL2_eq_div (s g : m → ℝ) (α : ℝ) (n : ℕ) (tMin tMax : ℝ) :
    nmrParamGcvL2 s g α n tMin tMax = Matrix.vecL2NormSq (paramNmrMatrix s n tMin tMax *ᵥ
          paramTikhonovL2Sol (paramNmrMatrix s n tMin tMax) g α tMin tMax - g) /
        (Matrix.residualDoF (paramNmrMatrix s n tMin tMax)
          (Matrix.genTikhonovRegMatrix (paramNmrMatrix s n tMin tMax)
            (semilogSecondDiff n tMin tMax) α)) ^ 2 := rfl

/-- Strict positivity of the GCV residual DoF for `paramLaplaceMatrix` ($\Omega = I$, $\alpha > 0$).
-/
theorem residualDoF_paramLaplaceMatrix_one_pos [Nonempty m] (s : m → ℝ) (n : ℕ) (tMin tMax : ℝ)
    {α : ℝ} (hα : 0 < α) : 0 < Matrix.residualDoF (paramLaplaceMatrix s n tMin tMax)
      (Matrix.genTikhonovRegMatrix (paramLaplaceMatrix s n tMin tMax)
        (1 : Matrix (Fin n) (Fin n) ℝ) α) :=
  Matrix.residualDoF_genTikhonovRegMatrix_one_pos (paramLaplaceMatrix s n tMin tMax) hα
/-- Strict positivity of the GCV residual DoF for `paramNmrMatrix` ($\Omega = I$, $\alpha > 0$). -/
theorem residualDoF_paramNmrMatrix_one_pos [Nonempty m] (s : m → ℝ) (n : ℕ) (tMin tMax : ℝ)
    {α : ℝ} (hα : 0 < α) : 0 < Matrix.residualDoF (paramNmrMatrix s n tMin tMax)
      (Matrix.genTikhonovRegMatrix (paramNmrMatrix s n tMin tMax)
        (1 : Matrix (Fin n) (Fin n) ℝ) α) :=
  Matrix.residualDoF_genTikhonovRegMatrix_one_pos (paramNmrMatrix s n tMin tMax) hα
private lemma finrank_ker_le_two_of_ker_affine {p : Type*} {n : ℕ} (t : Fin n → ℝ)
    (Ω : Matrix p (Fin n) ℝ)
    (hΩ : ∀ f : Fin n → ℝ, Ω *ᵥ f = 0 → ∃ c₀ c₁ : ℝ, ∀ j : Fin n, f j = c₀ + c₁ * t j) :
    Module.finrank ℝ (LinearMap.ker Ω.mulVecLin) ≤ 2 := by
  let L : (ℝ × ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun q j ↦ q.1 + q.2 * t j, map_add' := fun _ _ ↦ by ext; simp; ring
      map_smul' := fun _ _ ↦ by ext; simp; ring }
  have hle : LinearMap.ker Ω.mulVecLin ≤ LinearMap.range L := fun f hf ↦ by
    rcases hΩ f (LinearMap.mem_ker.mp hf) with ⟨c₀, c₁, haff⟩
    exact ⟨(c₀, c₁), funext fun j ↦ (haff j).symm⟩
  exact (Submodule.finrank_mono hle).trans
    (L.finrank_range_le.trans_eq (by rw [Module.finrank_prod, Module.finrank_self]))

/-- **Quadrature- and stencil-general GCV denominator positivity for `laplaceQuadMatrix`** with
any affine-kernel stabilizer $\Omega$ whenever $2 < |m|$, $s$ is non-constant, and $\alpha > 0$. -/
theorem residualDoF_laplaceQuadMatrix_pos_of_ker_affine {p : Type*} [Fintype p]
    (hm : 2 < Fintype.card m) {s : m → ℝ} (hs : ∃ i₁ i₂ : m, s i₁ ≠ s i₂) {n : ℕ}
    {t w : Fin n → ℝ} (ht : StrictMono t) (hw : ∀ j : Fin n, 0 < w j) (Ω : Matrix p (Fin n) ℝ)
    (hΩ : ∀ f : Fin n → ℝ, Ω *ᵥ f = 0 → ∃ c₀ c₁ : ℝ, ∀ j : Fin n, f j = c₀ + c₁ * t j)
    {α : ℝ} (hα : 0 < α) :
    0 < Matrix.residualDoF (laplaceQuadMatrix s t w)
      (Matrix.genTikhonovRegMatrix (laplaceQuadMatrix s t w) Ω α) :=
  Matrix.residualDoF_genTikhonovRegMatrix_pos_of_finrank_ker_lt
    (hasJointTrivialKernel_laplaceQuadMatrix_of_ker_affine hs ht hw Ω hΩ) hα
    (lt_of_le_of_lt (finrank_ker_le_two_of_ker_affine t Ω hΩ) hm)

/-- **Quadrature- and stencil-general GCV denominator positivity for `nmrQuadMatrix`** with any
affine-kernel stabilizer $\Omega$ whenever $2 < |m|$, $s$ is non-constant, and $\alpha > 0$. -/
theorem residualDoF_nmrQuadMatrix_pos_of_ker_affine {p : Type*} [Fintype p]
    (hm : 2 < Fintype.card m) {s : m → ℝ} (hs : ∃ i₁ i₂ : m, s i₁ ≠ s i₂) {n : ℕ}
    {t w : Fin n → ℝ} (ht_pos : ∀ j : Fin n, 0 < t j) (ht : StrictMono t)
    (hw : ∀ j : Fin n, 0 < w j) (Ω : Matrix p (Fin n) ℝ)
    (hΩ : ∀ f : Fin n → ℝ, Ω *ᵥ f = 0 → ∃ c₀ c₁ : ℝ, ∀ j : Fin n, f j = c₀ + c₁ * t j)
    {α : ℝ} (hα : 0 < α) :
    0 < Matrix.residualDoF (nmrQuadMatrix s t w)
      (Matrix.genTikhonovRegMatrix (nmrQuadMatrix s t w) Ω α) :=
  Matrix.residualDoF_genTikhonovRegMatrix_pos_of_finrank_ker_lt
    (hasJointTrivialKernel_nmrQuadMatrix_of_ker_affine hs ht_pos ht hw Ω hΩ) hα
    (lt_of_le_of_lt (finrank_ker_le_two_of_ker_affine t Ω hΩ) hm)

/-- **Strict positivity of the GCV denominator for `paramLaplaceMatrix` ($\Omega = L_2$)**. -/
theorem residualDoF_paramLaplaceMatrix_semilogSecondDiff_pos (hm : 2 < Fintype.card m)
    {s : m → ℝ} (hs : ∃ i₁ i₂ : m, s i₁ ≠ s i₂) (n : ℕ) {α tMin tMax : ℝ}
    (hα : 0 < α) (htMin : 0 < tMin) (htMax : tMin < tMax) :
    0 < Matrix.residualDoF (paramLaplaceMatrix s n tMin tMax) (Matrix.genTikhonovRegMatrix
      (paramLaplaceMatrix s n tMin tMax) (semilogSecondDiff n tMin tMax) α) :=
  Matrix.residualDoF_genTikhonovRegMatrix_pos_of_finrank_ker_lt
    (hasJointTrivialKernel_paramLaplaceMatrix_semilogSecondDiff hs n htMin htMax) hα
    (lt_of_le_of_lt
      (finrank_ker_secondDivDiffMatrix_le_two (strictMono_semilogNode htMin htMax)) hm)
/-- **Strict positivity of the GCV denominator for `paramNmrMatrix` ($\Omega = L_2$)**. -/
theorem residualDoF_paramNmrMatrix_semilogSecondDiff_pos (hm : 2 < Fintype.card m)
    {s : m → ℝ} (hs : ∃ i₁ i₂ : m, s i₁ ≠ s i₂) (n : ℕ) {α tMin tMax : ℝ}
    (hα : 0 < α) (htMin : 0 < tMin) (htMax : tMin < tMax) :
    0 < Matrix.residualDoF (paramNmrMatrix s n tMin tMax) (Matrix.genTikhonovRegMatrix
      (paramNmrMatrix s n tMin tMax) (semilogSecondDiff n tMin tMax) α) :=
  Matrix.residualDoF_genTikhonovRegMatrix_pos_of_finrank_ker_lt
    (hasJointTrivialKernel_paramNmrMatrix_semilogSecondDiff hs n htMin htMax) hα
    (lt_of_le_of_lt
      (finrank_ker_secondDivDiffMatrix_le_two (strictMono_semilogNode htMin htMax)) hm)

private lemma residualDoF_semilogSecondDiff_eq_zero_of_card_le_two (hm : Fintype.card m ≤ 2)
    {n : ℕ} (hn : 2 ≤ n) {tMin tMax : ℝ} (htMin : 0 < tMin) (htMax : tMin < tMax)
    (K : Matrix m (Fin n) ℝ)
    (hker : Matrix.HasJointTrivialKernel K (semilogSecondDiff n tMin tMax))
    {α : ℝ} (hα : 0 < α) :
    Matrix.residualDoF K (Matrix.genTikhonovRegMatrix K (semilogSecondDiff n tMin tMax) α) = 0 := by
  have hnn := Matrix.residualDoF_genTikhonovRegMatrix_nonneg hker hα
  refine le_antisymm (le_of_not_gt fun hpos ↦ ?_) hnn
  rcases (Matrix.residualDoF_genTikhonovRegMatrix_pos_iff hker hα).mp hpos with ⟨y, hy⟩
  let S := LinearMap.ker (semilogSecondDiff n tMin tMax).mulVecLin
  let L : (ℝ × ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun q j ↦ q.1 + q.2 * semilogNode n tMin tMax j
      map_add' := fun _ _ ↦ by ext; simp; ring
      map_smul' := fun _ _ ↦ by ext; simp; ring }
  have hmem : ∀ q : ℝ × ℝ, L q ∈ S := fun q ↦ LinearMap.mem_ker.mpr
    ((secondDivDiffMatrix_mulVec_eq_zero_iff_affine (strictMono_semilogNode htMin htMax) (L q)).mpr
      ⟨q.1, q.2, fun _ ↦ rfl⟩)
  have hLinj : Function.Injective L := (injective_iff_map_eq_zero L).mpr fun q hq ↦ by
    let j₀ : Fin n := ⟨0, by omega⟩; let j₁ : Fin n := ⟨1, by omega⟩
    have h0 : q.1 + q.2 * semilogNode n tMin tMax j₀ = 0 := congrFun hq j₀
    have h1 : q.1 + q.2 * semilogNode n tMin tMax j₁ = 0 := congrFun hq j₁
    have hne : semilogNode n tMin tMax j₁ - semilogNode n tMin tMax j₀ ≠ 0 :=
      sub_ne_zero.mpr (strictMono_semilogNode htMin htMax (show j₀ < j₁ by change 0 < 1; omega)).ne'
    have hq2 : q.2 = 0 := (mul_eq_zero.mp (by linear_combination h1 - h0)).resolve_right hne
    have hq1 : q.1 = 0 := by simpa [hq2] using h0
    exact Prod.ext hq1 hq2
  have hS_ge : 2 ≤ Module.finrank ℝ S := by
    have hfin := LinearMap.finrank_le_finrank_of_injective
      (fun a b hab ↦ hLinj (congrArg Subtype.val hab))
      (f := L.codRestrict S hmem)
    simpa only [Module.finrank_prod, Module.finrank_self] using hfin
  let φ : S →ₗ[ℝ] (m → ℝ) := K.mulVecLin.domRestrict S
  have hφ_inj : Function.Injective φ := (injective_iff_map_eq_zero φ).mpr fun ⟨x, hx⟩ hKx ↦ by
    exact Subtype.ext (Matrix.hasJointTrivialKernel_iff.mp hker x hKx (LinearMap.mem_ker.mp hx))
  have hrank_le : Module.finrank ℝ (LinearMap.range φ) ≤ Module.finrank ℝ (m → ℝ) :=
    Submodule.finrank_le (LinearMap.range φ)
  have hrank_ge : 2 ≤ Module.finrank ℝ (LinearMap.range φ) := by
    rw [LinearMap.finrank_range_of_inj hφ_inj]; exact hS_ge
  have hrank_eq : Module.finrank ℝ (LinearMap.range φ) = Module.finrank ℝ (m → ℝ) := by
    have hm_rank : Module.finrank ℝ (m → ℝ) = Fintype.card m := Module.finrank_pi ℝ
    omega
  have htop : LinearMap.range φ = ⊤ :=
    Submodule.eq_top_of_finrank_eq hrank_eq
  have hy_mem : y ∈ LinearMap.range φ := htop ▸ Submodule.mem_top
  rcases hy_mem with ⟨⟨x, hx⟩, hKx⟩
  exact hy x (LinearMap.mem_ker.mp hx) hKx

/-- **Necessity of $2 < |m|$ for Laplace $\Omega = L_2$ GCV**: when $|m| \le 2$ and $n \ge 2$, the
effective residual DoF vanishes identically so the GCV denominator in Eq. (10) is zero. -/
theorem residualDoF_paramLaplaceMatrix_semilogSecondDiff_eq_zero_of_card_le_two
    (hm : Fintype.card m ≤ 2) {s : m → ℝ} (hs : ∃ i₁ i₂ : m, s i₁ ≠ s i₂) {n : ℕ}
    (hn : 2 ≤ n) {α tMin tMax : ℝ} (hα : 0 < α) (htMin : 0 < tMin) (htMax : tMin < tMax) :
    Matrix.residualDoF (paramLaplaceMatrix s n tMin tMax) (Matrix.genTikhonovRegMatrix
      (paramLaplaceMatrix s n tMin tMax) (semilogSecondDiff n tMin tMax) α) = 0 :=
  residualDoF_semilogSecondDiff_eq_zero_of_card_le_two hm hn htMin htMax _
    (hasJointTrivialKernel_paramLaplaceMatrix_semilogSecondDiff hs n htMin htMax) hα

/-- **Necessity of $2 < |m|$ for NMR $\Omega = L_2$ GCV**: when $|m| \le 2$ and $n \ge 2$, the
effective residual DoF vanishes identically so the GCV denominator in Eq. (10) is zero. -/
theorem residualDoF_paramNmrMatrix_semilogSecondDiff_eq_zero_of_card_le_two
    (hm : Fintype.card m ≤ 2) {s : m → ℝ} (hs : ∃ i₁ i₂ : m, s i₁ ≠ s i₂) {n : ℕ}
    (hn : 2 ≤ n) {α tMin tMax : ℝ} (hα : 0 < α) (htMin : 0 < tMin) (htMax : tMin < tMax) :
    Matrix.residualDoF (paramNmrMatrix s n tMin tMax) (Matrix.genTikhonovRegMatrix
      (paramNmrMatrix s n tMin tMax) (semilogSecondDiff n tMin tMax) α) = 0 :=
  residualDoF_semilogSecondDiff_eq_zero_of_card_le_two hm hn htMin htMax _
    (hasJointTrivialKernel_paramNmrMatrix_semilogSecondDiff hs n htMin htMax) hα

private lemma continuousOn_gcvScore_genTikhonovRegMatrix {X p N : Type*} [TopologicalSpace X]
    [Fintype p] [Fintype N] [DecidableEq N] {U : Set X} {K : X → Matrix m N ℝ}
    {Ω : X → Matrix p N ℝ} {α : X → ℝ} (g : m → ℝ) (hK : ContinuousOn K U) (hΩ : ContinuousOn Ω U)
    (hα : ContinuousOn α U) (hker : ∀ x ∈ U, Matrix.HasJointTrivialKernel (K x) (Ω x))
    (hα_pos : ∀ x ∈ U, 0 < α x) (hdof_pos : ∀ x ∈ U,
      0 < Matrix.residualDoF (K x) (Matrix.genTikhonovRegMatrix (K x) (Ω x) (α x))) :
    ContinuousOn
      (fun x ↦ Matrix.gcvScore (K x) (Matrix.genTikhonovRegMatrix (K x) (Ω x) (α x)) g) U := by
  rw [continuousOn_iff_continuous_domRestrict] at hK hΩ hα ⊢
  let M : U → Matrix N N ℝ := fun u ↦ (K u.1)ᵀ * K u.1 + α u.1 • ((Ω u.1)ᵀ * Ω u.1)
  have hM : Continuous M :=
    (hK.matrix_transpose.matrix_mul hK).add (hα.smul (hΩ.matrix_transpose.matrix_mul hΩ))
  have hMinv : Continuous (fun u : U ↦ (M u)⁻¹) := by
    rw [show (fun u : U ↦ (M u)⁻¹) = fun u ↦ ((M u).det)⁻¹ • (M u).adjugate from
      funext fun u ↦ by rw [Matrix.inv_def, Ring.inverse_eq_inv']]
    exact (hM.matrix_det.inv₀ fun u ↦ isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.isUnit_transpose_mul_self_add_smul (hker u.1 u.2) (hα_pos u.1 u.2)))).smul
      hM.matrix_adjugate
  let KSharp : U → Matrix N m ℝ := fun u ↦ Matrix.genTikhonovRegMatrix (K u.1) (Ω u.1) (α u.1)
  have hKSharp : Continuous KSharp := by
    rw [show KSharp = fun u ↦ (M u)⁻¹ * (K u.1)ᵀ from
      funext fun u ↦ Matrix.genTikhonovRegMatrix_def (K u.1) (Ω u.1) (α u.1)]
    exact hMinv.matrix_mul hK.matrix_transpose
  have hnum : Continuous (fun u : U ↦ Matrix.vecL2NormSq (K u.1 *ᵥ (KSharp u *ᵥ g) - g)) :=
    Matrix.continuous_vecL2NormSq.comp
      ((hK.matrix_mulVec (hKSharp.matrix_mulVec continuous_const)).sub continuous_const)
  have hdof : Continuous (fun u : U ↦ Matrix.residualDoF (K u.1) (KSharp u)) := by
    rw [show (fun u : U ↦ Matrix.residualDoF (K u.1) (KSharp u)) =
      fun u ↦ (Fintype.card m : ℝ) - (K u.1 * KSharp u).trace from
      funext fun u ↦ Matrix.residualDoF_eq_card_sub_trace (K u.1) (KSharp u)]
    exact continuous_const.sub (hK.matrix_mul hKSharp).matrix_trace
  rw [show U.domRestrict (fun x ↦ Matrix.gcvScore (K x)
        (Matrix.genTikhonovRegMatrix (K x) (Ω x) (α x)) g) =
      fun u ↦ Matrix.vecL2NormSq (K u.1 *ᵥ (KSharp u *ᵥ g) - g) /
        (Matrix.residualDoF (K u.1) (KSharp u)) ^ 2 from
    funext fun u ↦ Matrix.gcvScore_def (K u.1) (KSharp u) g]
  exact hnum.div (hdof.pow 2) fun u ↦ pow_ne_zero 2 (hdof_pos u.1 u.2).ne'

/-- Continuity of `laplaceParamGcvId` on $\{p \mid \alpha > 0 \wedge 0 < t_{\mathrm{min}} <
t_{\mathrm{max}}\}$ for nonempty $m$. -/
theorem continuousOn_laplaceParamGcvId [Nonempty m] (s g : m → ℝ) (n : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ laplaceParamGcvId s g p.1 n p.2.1 p.2.2)
      {p : ℝ × ℝ × ℝ | 0 < p.1 ∧ 0 < p.2.1 ∧ p.2.1 < p.2.2} :=
  continuousOn_gcvScore_genTikhonovRegMatrix g
    ((continuousOn_paramLaplaceMatrix s n).comp continuousOn_snd fun _ hp ↦ ⟨hp.2.1, hp.2.2⟩)
    continuousOn_const continuousOn_fst (fun _ _ ↦ Matrix.hasJointTrivialKernel_one_right _)
    (fun _ hp ↦ hp.1) (fun p hp ↦ residualDoF_paramLaplaceMatrix_one_pos s n p.2.1 p.2.2 hp.1)
/-- Continuity of `laplaceParamGcvL2` on $\{p \mid \alpha > 0 \wedge 0 < t_{\mathrm{min}} <
t_{\mathrm{max}}\}$ when $|m| > 2$ and $s_{i_1} \ne s_{i_2}$. -/
theorem continuousOn_laplaceParamGcvL2 (hm : 2 < Fintype.card m) {s : m → ℝ}
    (hs : ∃ i₁ i₂ : m, s i₁ ≠ s i₂) (g : m → ℝ) (n : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ laplaceParamGcvL2 s g p.1 n p.2.1 p.2.2)
      {p : ℝ × ℝ × ℝ | 0 < p.1 ∧ 0 < p.2.1 ∧ p.2.1 < p.2.2} :=
  continuousOn_gcvScore_genTikhonovRegMatrix g
    ((continuousOn_paramLaplaceMatrix s n).comp continuousOn_snd fun _ hp ↦ ⟨hp.2.1, hp.2.2⟩)
    ((continuousOn_semilogSecondDiff n).comp continuousOn_snd fun _ hp ↦ ⟨hp.2.1, hp.2.2⟩)
    continuousOn_fst
    (fun _ hp ↦ hasJointTrivialKernel_paramLaplaceMatrix_semilogSecondDiff hs n hp.2.1 hp.2.2)
    (fun _ hp ↦ hp.1)
    (fun _ hp ↦ residualDoF_paramLaplaceMatrix_semilogSecondDiff_pos hm hs n hp.1 hp.2.1 hp.2.2)
/-- Continuity of `nmrParamGcvId` on $\{p \mid \alpha > 0 \wedge 0 < t_{\mathrm{min}} <
t_{\mathrm{max}}\}$ for nonempty $m$. -/
theorem continuousOn_nmrParamGcvId [Nonempty m] (s g : m → ℝ) (n : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ nmrParamGcvId s g p.1 n p.2.1 p.2.2)
      {p : ℝ × ℝ × ℝ | 0 < p.1 ∧ 0 < p.2.1 ∧ p.2.1 < p.2.2} :=
  continuousOn_gcvScore_genTikhonovRegMatrix g
    ((continuousOn_paramNmrMatrix s n).comp continuousOn_snd fun _ hp ↦ ⟨hp.2.1, hp.2.2⟩)
    continuousOn_const continuousOn_fst (fun _ _ ↦ Matrix.hasJointTrivialKernel_one_right _)
    (fun _ hp ↦ hp.1) (fun p hp ↦ residualDoF_paramNmrMatrix_one_pos s n p.2.1 p.2.2 hp.1)
/-- Continuity of `nmrParamGcvL2` on $\{p \mid \alpha > 0 \wedge 0 < t_{\mathrm{min}} <
t_{\mathrm{max}}\}$ when $|m| > 2$ and $s_{i_1} \ne s_{i_2}$. -/
theorem continuousOn_nmrParamGcvL2 (hm : 2 < Fintype.card m) {s : m → ℝ}
    (hs : ∃ i₁ i₂ : m, s i₁ ≠ s i₂) (g : m → ℝ) (n : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ nmrParamGcvL2 s g p.1 n p.2.1 p.2.2)
      {p : ℝ × ℝ × ℝ | 0 < p.1 ∧ 0 < p.2.1 ∧ p.2.1 < p.2.2} :=
  continuousOn_gcvScore_genTikhonovRegMatrix g
    ((continuousOn_paramNmrMatrix s n).comp continuousOn_snd fun _ hp ↦ ⟨hp.2.1, hp.2.2⟩)
    ((continuousOn_semilogSecondDiff n).comp continuousOn_snd fun _ hp ↦ ⟨hp.2.1, hp.2.2⟩)
    continuousOn_fst
    (fun _ hp ↦ hasJointTrivialKernel_paramNmrMatrix_semilogSecondDiff hs n hp.2.1 hp.2.2)
    (fun _ hp ↦ hp.1)
    (fun _ hp ↦ residualDoF_paramNmrMatrix_semilogSecondDiff_pos hm hs n hp.1 hp.2.1 hp.2.2)

private lemma exists_isMinOn_finset_prod_compact {X : Type*} [TopologicalSpace X]
    {ns : Finset ℕ} (hns : ns.Nonempty) {P : Set X} (hP_ne : P.Nonempty) (hP_comp : IsCompact P)
    {F : ℕ → X → ℝ} (hF : ∀ n ∈ ns, ContinuousOn (F n) P) :
    ∃ q ∈ (ns : Set ℕ) ×ˢ P, IsMinOn (fun q : ℕ × X ↦ F q.1 q.2) ((ns : Set ℕ) ×ˢ P) q := by
  have hcont : ContinuousOn (fun q : ℕ × X ↦ F q.1 q.2) ((ns : Set ℕ) ×ˢ P) := fun ⟨n, p⟩ ⟨hn, hp⟩ ↦
    ((hF n hn p hp).comp continuous_snd.continuousWithinAt
      fun _ hq ↦ (Set.mem_prod.mp hq).2).congr_of_eventuallyEq
      (Filter.Eventually.mono (nhdsWithin_le_nhds (((isOpen_discrete {n}).prod isOpen_univ).mem_nhds
        ⟨Set.mem_singleton n, trivial⟩)) fun q hq ↦ by dsimp; rw [Set.mem_singleton_iff.mp hq.1])
      rfl
  exact (ns.finite_toSet.isCompact.prod hP_comp).exists_isMinOn
    ((ns.coe_nonempty.mpr hns).prod hP_ne) hcont

/-- **Existence of a quasi-optimal 4-tuple for `laplaceParamGcvId`** on `ns ×ˢ P`. -/
theorem exists_isMinOn_laplaceParamGcvId [Nonempty m] (s g : m → ℝ) {ns : Finset ℕ}
    (hns : ns.Nonempty) {P : Set (ℝ × ℝ × ℝ)} (hP_ne : P.Nonempty) (hP_comp : IsCompact P)
    (hP_sub : P ⊆ {p : ℝ × ℝ × ℝ | 0 < p.1 ∧ 0 < p.2.1 ∧ p.2.1 < p.2.2}) :
    ∃ qStar ∈ (ns : Set ℕ) ×ˢ P,
      IsMinOn (fun q : ℕ × ℝ × ℝ × ℝ ↦ laplaceParamGcvId s g q.2.1 q.1 q.2.2.1 q.2.2.2)
        ((ns : Set ℕ) ×ˢ P) qStar :=
  exists_isMinOn_finset_prod_compact hns hP_ne hP_comp fun n _ ↦
    (continuousOn_laplaceParamGcvId s g n).mono hP_sub
/-- **Existence of a quasi-optimal 4-tuple for `laplaceParamGcvL2`** on `ns ×ˢ P`. -/
theorem exists_isMinOn_laplaceParamGcvL2 (hm : 2 < Fintype.card m) {s : m → ℝ}
    (hs : ∃ i₁ i₂ : m, s i₁ ≠ s i₂) (g : m → ℝ) {ns : Finset ℕ} (hns : ns.Nonempty)
    {P : Set (ℝ × ℝ × ℝ)} (hP_ne : P.Nonempty) (hP_comp : IsCompact P)
    (hP_sub : P ⊆ {p : ℝ × ℝ × ℝ | 0 < p.1 ∧ 0 < p.2.1 ∧ p.2.1 < p.2.2}) :
    ∃ qStar ∈ (ns : Set ℕ) ×ˢ P,
      IsMinOn (fun q : ℕ × ℝ × ℝ × ℝ ↦ laplaceParamGcvL2 s g q.2.1 q.1 q.2.2.1 q.2.2.2)
        ((ns : Set ℕ) ×ˢ P) qStar :=
  exists_isMinOn_finset_prod_compact hns hP_ne hP_comp fun n _ ↦
    (continuousOn_laplaceParamGcvL2 hm hs g n).mono hP_sub
/-- **Existence of a quasi-optimal 4-tuple for `nmrParamGcvId`** on `ns ×ˢ P`. -/
theorem exists_isMinOn_nmrParamGcvId [Nonempty m] (s g : m → ℝ) {ns : Finset ℕ}
    (hns : ns.Nonempty) {P : Set (ℝ × ℝ × ℝ)} (hP_ne : P.Nonempty) (hP_comp : IsCompact P)
    (hP_sub : P ⊆ {p : ℝ × ℝ × ℝ | 0 < p.1 ∧ 0 < p.2.1 ∧ p.2.1 < p.2.2}) :
    ∃ qStar ∈ (ns : Set ℕ) ×ˢ P,
      IsMinOn (fun q : ℕ × ℝ × ℝ × ℝ ↦ nmrParamGcvId s g q.2.1 q.1 q.2.2.1 q.2.2.2)
        ((ns : Set ℕ) ×ˢ P) qStar :=
  exists_isMinOn_finset_prod_compact hns hP_ne hP_comp fun n _ ↦
    (continuousOn_nmrParamGcvId s g n).mono hP_sub
/-- **Existence of a quasi-optimal 4-tuple for `nmrParamGcvL2`** on `ns ×ˢ P`. -/
theorem exists_isMinOn_nmrParamGcvL2 (hm : 2 < Fintype.card m) {s : m → ℝ}
    (hs : ∃ i₁ i₂ : m, s i₁ ≠ s i₂) (g : m → ℝ) {ns : Finset ℕ} (hns : ns.Nonempty)
    {P : Set (ℝ × ℝ × ℝ)} (hP_ne : P.Nonempty) (hP_comp : IsCompact P)
    (hP_sub : P ⊆ {p : ℝ × ℝ × ℝ | 0 < p.1 ∧ 0 < p.2.1 ∧ p.2.1 < p.2.2}) :
    ∃ qStar ∈ (ns : Set ℕ) ×ˢ P,
      IsMinOn (fun q : ℕ × ℝ × ℝ × ℝ ↦ nmrParamGcvL2 s g q.2.1 q.1 q.2.2.1 q.2.2.2)
        ((ns : Set ℕ) ×ˢ P) qStar :=
  exists_isMinOn_finset_prod_compact hns hP_ne hP_comp fun n _ ↦
    (continuousOn_nmrParamGcvL2 hm hs g n).mono hP_sub

end ParametrizedGCV

/-! ### 5. Non-Exactness of Agreeing Reconstructions and Concrete `m = 3, n = 3` Witness -/

section ConcreteWitness

/-- **Closeness of $f_r^{(I)}$ and $f_r^{(L)}$ does not imply closeness to an exact solution**:
on `K = paramLaplaceMatrix ![1, 2] 3 1 2` ($m = 2$, $n = 3$), for every $\alpha > 0$ and $M > 0$,
there exist $f_{\mathrm{exact}}$ and $g = K f_{\mathrm{exact}}$ such that $f_r^{(I)}$ and
$f_r^{(L)}$ uniquely minimize their Tikhonov objectives and satisfy $f_r^{(I)} = f_r^{(L)}$, while
$\|f_r^{(I)} - f_{\mathrm{exact}}\|_2^2 > M$. -/
theorem exists_laplace_close_regularized_far_from_exact {α M : ℝ} (hα : 0 < α) (hM : 0 < M) :
    let K := paramLaplaceMatrix ![1, 2] 3 1 2
    ∃ fExact : Fin 3 → ℝ,
      let g := K *ᵥ fExact
      IsMinOn (fun x : Fin 3 → ℝ ↦ Matrix.vecL2NormSq (K *ᵥ x - g) + α * Matrix.vecL2NormSq x)
          Set.univ (paramTikhonovIdSol K g α) ∧
        IsMinOn (fun x : Fin 3 → ℝ ↦ Matrix.vecL2NormSq (K *ᵥ x - g) +
            α * Matrix.vecL2NormSq (semilogSecondDiff 3 1 2 *ᵥ x))
          Set.univ (paramTikhonovL2Sol K g α 1 2) ∧
        paramTikhonovIdSol K g α = paramTikhonovL2Sol K g α 1 2 ∧
        M < Matrix.vecL2NormSq (paramTikhonovIdSol K g α - fExact) := by
  intro K
  have hs : ∃ i₁ i₂ : Fin 2, (![1, 2] : Fin 2 → ℝ) i₁ ≠ (![1, 2] : Fin 2 → ℝ) i₂ :=
    ⟨0, 1, by norm_num⟩
  rcases exists_underdetermined_tikhonov_far_from_exact (by simp : Fintype.card (Fin 2) < 3)
      K α 1 2 hM with ⟨fExact, _, hEq, hfar⟩
  exact ⟨fExact,
    (isMinOn_tikhonovPenalty_iff_eq_paramTikhonovIdSol K hα (K *ᵥ fExact) _).mpr rfl,
    (isMinOn_laplace_l2Penalty_iff_eq_paramTikhonovL2Sol hs 3 hα zero_lt_one one_lt_two
      (K *ᵥ fExact) _).mpr rfl, hEq, hfar⟩

/-- Concrete $m = 3, n = 3$ non-vacuity witness on $s = [1, 2, 3]$, $(t_{\mathrm{min}},
t_{\mathrm{max}}) = (1, 2)$, $\alpha = 1$, and $g = [1, 0, 0]$, certifying interior node bounds,
nontrivial `semilogSecondDiff`, Fornberg kernel agreement, trivial joint kernels, and strictly
positive GCV scores for all four combinations of `{Laplace, NMR} × {I, L_2}`. -/
theorem paramLaplace_nmr_fin_three_witness :
    let s : Fin 3 → ℝ := ![1, 2, 3]
    let g : Fin 3 → ℝ := ![1, 0, 0]
    (∀ j : Fin 3, semilogNode 3 1 2 j ∈ Set.Ioo (1 : ℝ) 2 ∧ 0 < semilogWeight 3 1 2 j) ∧
      semilogSecondDiff 3 1 2 ≠ 0 ∧
      LinearMap.ker (fornbergDiffMatrix (semilogNode 3 1 2) 2).mulVecLin =
        LinearMap.ker (semilogSecondDiff 3 1 2).mulVecLin ∧
      Matrix.HasJointTrivialKernel (paramLaplaceMatrix s 3 1 2) (semilogSecondDiff 3 1 2) ∧
      Matrix.HasJointTrivialKernel (paramNmrMatrix s 3 1 2) (semilogSecondDiff 3 1 2) ∧
      0 < laplaceParamGcvId s g 1 3 1 2 ∧ 0 < laplaceParamGcvL2 s g 1 3 1 2 ∧
      0 < nmrParamGcvId s g 1 3 1 2 ∧ 0 < nmrParamGcvL2 s g 1 3 1 2 := by
  intro s g
  have ht1 : (0 : ℝ) < 1 := zero_lt_one; have ht2 : (1 : ℝ) < 2 := one_lt_two
  have hm : 2 < Fintype.card (Fin 3) := by simp
  have hs : ∃ i₁ i₂ : Fin 3, s i₁ ≠ s i₂ := ⟨0, 1, by simp [s]⟩
  have hs_tail : ∃ i₁ i₂ : Fin 2, (![2, 3] : Fin 2 → ℝ) i₁ ≠ (![2, 3] : Fin 2 → ℝ) i₂ :=
    ⟨0, 1, by norm_num⟩
  have hker_lap := hasJointTrivialKernel_paramLaplaceMatrix_semilogSecondDiff hs 3 ht1 ht2
  have hker_nmr := hasJointTrivialKernel_paramNmrMatrix_semilogSecondDiff hs 3 ht1 ht2
  have hL2_ne : semilogSecondDiff 3 1 2 ≠ 0 := fun h0 ↦ by
    have hq := secondDivDiffMatrix_mulVec_quadratic (strictMono_semilogNode ht1 ht2) 0 0 1
      (0 : Fin (3 - 2))
    rw [← semilogSecondDiff_def, h0, Matrix.zero_mulVec, Pi.zero_apply] at hq; norm_num at hq
  have hgcv : ∀ {k : ℕ} (K : Matrix (Fin 3) (Fin 3) ℝ) (Ω : Matrix (Fin k) (Fin 3) ℝ),
      Matrix.HasJointTrivialKernel K Ω →
      0 < Matrix.residualDoF K (Matrix.genTikhonovRegMatrix K Ω 1) →
      (∀ x : Fin 3 → ℝ, Ω *ᵥ x = 0 → K *ᵥ x = g → x = 0) →
      0 < Matrix.gcvScore K (Matrix.genTikhonovRegMatrix K Ω 1) g :=
    fun K Ω hker hdof hzero ↦ by
      rw [Matrix.gcvScore_eq_vecL2NormSq_residualMatrix_div]
      refine div_pos (Matrix.vecL2NormSq_pos_iff.mpr fun hres ↦ ?_) (sq_pos_of_pos hdof)
      rcases (Matrix.residualMatrix_genTikhonovRegMatrix_mulVec_eq_zero_iff hker zero_lt_one g).mp
        hres with ⟨x, hΩx, hKx⟩
      have hx0 := hzero x hΩx hKx; rw [hx0, Matrix.mulVec_zero] at hKx
      exact zero_ne_one (congrFun hKx 0)
  refine ⟨fun j ↦ ⟨semilogNode_mem_Ioo ht1 ht2 j, semilogWeight_pos ht1 ht2 j⟩, hL2_ne,
    ker_fornbergDiffMatrix_two_eq_ker_secondDivDiffMatrix (strictMono_semilogNode ht1 ht2),
    hker_lap, hker_nmr,
    hgcv _ 1 (Matrix.hasJointTrivialKernel_one_right _)
      (residualDoF_paramLaplaceMatrix_one_pos s 3 1 2 zero_lt_one)
      (fun _ hx _ ↦ by simpa only [Matrix.one_mulVec] using hx),
    hgcv _ _ hker_lap
      (residualDoF_paramLaplaceMatrix_semilogSecondDiff_pos hm hs 3 zero_lt_one ht1 ht2)
      (fun x hL2x hKx ↦ hasJointTrivialKernel_paramLaplaceMatrix_semilogSecondDiff hs_tail 3 ht1 ht2
        x (by ext k; fin_cases k; exacts [congrFun hKx 1, congrFun hKx 2]) hL2x),
    hgcv _ 1 (Matrix.hasJointTrivialKernel_one_right _)
      (residualDoF_paramNmrMatrix_one_pos s 3 1 2 zero_lt_one)
      (fun _ hx _ ↦ by simpa only [Matrix.one_mulVec] using hx),
    hgcv _ _ hker_nmr
      (residualDoF_paramNmrMatrix_semilogSecondDiff_pos hm hs 3 zero_lt_one ht1 ht2)
      (fun x hL2x hKx ↦ hasJointTrivialKernel_paramNmrMatrix_semilogSecondDiff hs_tail 3 ht1 ht2
        x (by ext k; fin_cases k; exacts [congrFun hKx 1, congrFun hKx 2]) hL2x)⟩

end ConcreteWitness

end Papers.arxiv_2307_05878
