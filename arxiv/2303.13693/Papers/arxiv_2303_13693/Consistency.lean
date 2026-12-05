module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Costabel, "Convergence of a simple
   discretization of the finite Hilbert transformation", arXiv:2303.13693,
   https://arxiv.org/abs/2303.13693v2, DOI: https://doi.org/10.1016/j.camwa.2023.09.004. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13693.ConstantResidual

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Consistency Error Estimates in $C^\alpha([a, b])$ (Section 3.2, Proposition 3.2)

This module formalizes Proposition 3.2 (, Eqs. `\eqref{E:consCalpha}`–
`\eqref{E:consC0alpha}`) from Section 3.2 of Martin Costabel's
*Convergence of a simple discretization of the finite Hilbert transformation*
(`arXiv:2303.13693v2`):

1. **Algebraic splitting of the consistency error**:
   - `consDiagTerm` ($c_{jj}$), `consOffDiagHolderTerm` ($c_{jk}^0$), and
     `consOffDiagKernelTerm` ($c_{jk}^1$).
   - `I_mul_pi_mul_consistencyError_eq`:
     $i\pi c_j^N[u] = c_{jj} + \sum_{k \ne j}(c_{jk}^0 + c_{jk}^1) + u(x_j) s_j$.
2. **Componentwise bounds**:
   - `norm_consDiagTerm_le`: $\|c_{jj}\| \le \frac{2}{\alpha \log 2} h^\alpha |\log h| K$.
   - `norm_sum_consOffDiagHolderTerm_le`:
     $\|\sum_{k \ne j} c_{jk}^0\| \le C_{\mathrm{osc}}(a, b) h^\alpha |\log h| K$.
   - `norm_sum_consOffDiagKernelTerm_le`:
     $\|\sum_{k \ne j} c_{jk}^1\| \le C_{\mathrm{ker}}(a, b, \alpha) h^\alpha |\log h| K$.
3. **Proposition 3.2 (`norm_consistencyError_le`, `norm_consistencyError_le_of_vanish_endpoints`)**:
   - General bound `\eqref{E:consCalpha}` for $u \in C^\alpha([a, b])$ ($0 < \alpha \le 1$,
     $N \ge 2$).
   - Improved uniform $\ell^\infty$ bound `\eqref{E:consC0alpha}` when $u(a) = u(b) = 0$.

## Main declarations

- `Papers.arxiv_2303_13693.consDiagTerm`,
  `Papers.arxiv_2303_13693.consOffDiagHolderTerm`,
  `Papers.arxiv_2303_13693.consOffDiagKernelTerm`,
  `Papers.arxiv_2303_13693.I_mul_pi_mul_consistencyError_eq`,
  `Papers.arxiv_2303_13693.norm_consDiagTerm_le`,
  `Papers.arxiv_2303_13693.norm_sum_consOffDiagHolderTerm_le`,
  `Papers.arxiv_2303_13693.norm_sum_consOffDiagKernelTerm_le`,
  `Papers.arxiv_2303_13693.norm_consistencyError_le`,
  `Papers.arxiv_2303_13693.norm_consistencyError_le_of_vanish_endpoints`,
  `Papers.arxiv_2303_13693.consistencyError_eq_finiteHilbertApply_sub_mulVec`.

## Source correspondence

- `Conv1D-v2.tex` (`arXiv:2303.13693v2`), Section 3.2
  (, Proposition 3.2 ,
  Eqs. `\eqref{E:consCalpha}`–`\eqref{E:consC0alpha}`):
  `consDiagTerm`, `consOffDiagHolderTerm`, `consOffDiagKernelTerm`,
  `I_mul_pi_mul_consistencyError_eq`, `norm_consDiagTerm_le`,
  `norm_sum_consOffDiagHolderTerm_le`, `norm_sum_consOffDiagKernelTerm_le`,
  `norm_consistencyError_le`, `norm_consistencyError_le_of_vanish_endpoints`,
  `consistencyError_eq_finiteHilbertApply_sub_mulVec`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Real
open MeasureTheory Set Filter Topology

namespace Papers.arxiv_2303_13693

/-- Diagonal panel contribution $c_{jj} = \int_{I_j} \frac{u(y) - u(x_j)}{y - x_j}\,dy$ in the
splitting of $i\pi c_j^N[u]$. -/
def consDiagTerm (a : ℝ) (N : ℕ) {M : ℕ} (u : ℝ → ℂ) (j : Fin M) : ℂ :=
  ∫ y in (midpointNode a N j - meshWidth N / 2)..(midpointNode a N j + meshWidth N / 2),
    (u y - u (midpointNode a N j)) / ((y : ℂ) - midpointNode a N j)

/-- Unfolding lemma for `consDiagTerm`. -/
theorem consDiagTerm_def (a : ℝ) (N : ℕ) {M : ℕ} (u : ℝ → ℂ) (j : Fin M) :
    consDiagTerm a N u j =
      ∫ y in (midpointNode a N j - meshWidth N / 2)..(midpointNode a N j + meshWidth N / 2),
        (u y - u (midpointNode a N j)) / ((y : ℂ) - midpointNode a N j) :=
  rfl

/-- Off-diagonal Hölder oscillation contribution
$c_{jk}^0 = \int_{I_k} \frac{u(y) - u(x_k)}{y - x_j}\,dy$ ($k \ne j$). -/
def consOffDiagHolderTerm (a : ℝ) (N : ℕ) {M : ℕ} (u : ℝ → ℂ) (j k : Fin M) : ℂ :=
  ∫ y in (midpointNode a N k - meshWidth N / 2)..(midpointNode a N k + meshWidth N / 2),
    (u y - u (midpointNode a N k)) / ((y : ℂ) - midpointNode a N j)

/-- Unfolding lemma for `consOffDiagHolderTerm`. -/
theorem consOffDiagHolderTerm_def (a : ℝ) (N : ℕ) {M : ℕ} (u : ℝ → ℂ) (j k : Fin M) :
    consOffDiagHolderTerm a N u j k =
      ∫ y in (midpointNode a N k - meshWidth N / 2)..(midpointNode a N k + meshWidth N / 2),
        (u y - u (midpointNode a N k)) / ((y : ℂ) - midpointNode a N j) :=
  rfl

/-- Off-diagonal kernel-variation contribution
$c_{jk}^1 = \int_{I_k} (u(x_k) - u(x_j))\left(\frac{1}{y - x_j} - \frac{1}{x_k - x_j}\right)dy$
($k \ne j$). -/
def consOffDiagKernelTerm (a : ℝ) (N : ℕ) {M : ℕ} (u : ℝ → ℂ) (j k : Fin M) : ℂ :=
  ∫ y in (midpointNode a N k - meshWidth N / 2)..(midpointNode a N k + meshWidth N / 2),
    (u (midpointNode a N k) - u (midpointNode a N j)) *
      (1 / ((y : ℂ) - midpointNode a N j) -
        1 / ((midpointNode a N k : ℂ) - midpointNode a N j))

/-- Unfolding lemma for `consOffDiagKernelTerm`. -/
theorem consOffDiagKernelTerm_def (a : ℝ) (N : ℕ) {M : ℕ} (u : ℝ → ℂ) (j k : Fin M) :
    consOffDiagKernelTerm a N u j k =
      ∫ y in (midpointNode a N k - meshWidth N / 2)..(midpointNode a N k + meshWidth N / 2),
        (u (midpointNode a N k) - u (midpointNode a N j)) *
          (1 / ((y : ℂ) - midpointNode a N j) -
            1 / ((midpointNode a N k : ℂ) - midpointNode a N j)) :=
  rfl

/-- Exact algebraic splitting $i\pi c_j^N[u] = c_{jj} + \sum_{k \ne j} (c_{jk}^0 + c_{jk}^1) +
u(x_j) s_j$ on a midpoint-aligned mesh for $u \in C^\alpha([a, b])$ ($0 < \alpha \le 1$). -/
theorem I_mul_pi_mul_consistencyError_eq {a b : ℝ} {N M : ℕ}
    (hmesh : MidpointMesh a b N M) {K α : ℝ≥0} {u : ℝ → ℂ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hu : HolderOnWith K α u (Icc a b)) (j : Fin M) :
    Complex.I * Real.pi * consistencyError a b N M u j =
      consDiagTerm a N u j +
        (∑ k ∈ Finset.univ.erase j,
          (consOffDiagHolderTerm a N u j k + consOffDiagKernelTerm a N u j k)) +
        u (midpointNode a N j) * (constConsistencyResidual a N M j : ℂ) := by
  have hx := midpointNode_mem_Ioo hmesh j
  have hcont : ContinuousOn u (Icc a b) := hu.continuousOn hα0
  have hint_reg := holder_diff_div_intervalIntegrable hα0 hu (Ioo_subset_Icc_self hx)
  have hipi_ne : Complex.I * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [consistencyError_def, one_div, mul_inv_cancel_left₀ hipi_ne,
    cauchyPV_holder_eq hα0 hα1 hu hx]
  have hsum_panels := sum_filter_Ico_panel_integral a N M
    (f := fun y : ℝ ↦ (u y - u (midpointNode a N j)) / ((y : ℂ) - midpointNode a N j))
    (fun _ : Fin M ↦ True) (Nat.zero_le M) le_rfl
    (fun k ↦ ⟨fun _ ↦ ⟨Nat.zero_le _, k.isLt⟩, fun _ ↦ trivial⟩) (fun k _ ↦ by
      refine hint_reg.mono_set ?_
      simp only [Set.uIcc_of_le (panelLeft_le_panelRight a hmesh.2.1 k),
        Set.uIcc_of_le (hx.1.le.trans hx.2.le)]
      exact panel_Icc_subset_Icc hmesh k)
  rcases hmesh with ⟨hab, hN1, hM1, hba⟩
  have ha0 : a + ((0 : ℕ) : ℝ) * meshWidth N = a := by simp
  have hbM : a + (M : ℝ) * meshWidth N = b := by linarith
  rw [ha0, hbM, Finset.filter_true] at hsum_panels
  have hmesh' : MidpointMesh a b N M := ⟨hab, hN1, hM1, hba⟩
  rw [← hsum_panels, ← Finset.sum_erase_add _ _ (Finset.mem_univ j), consDiagTerm_def,
    constConsistencyResidual_eq_log_sub hmesh' j, Complex.ofReal_sub, Complex.ofReal_sum]
  have hpanel_split : ∀ k ∈ Finset.univ.erase j,
      (∫ y in (panelLeft a N k)..(panelRight a N k),
        (u y - u (midpointNode a N j)) / ((y : ℂ) - midpointNode a N j)) =
      consOffDiagHolderTerm a N u j k + consOffDiagKernelTerm a N u j k +
        (meshWidth N : ℂ) * ((u (midpointNode a N k) - u (midpointNode a N j)) /
          ((midpointNode a N k : ℂ) - midpointNode a N j)) := by
    intro k hk
    have hkj : k ≠ j := Finset.ne_of_mem_erase hk
    have hsub := panel_Icc_subset_Icc hmesh' k
    have huv := panelLeft_le_panelRight a hN1 k
    have hne_y : ∀ y ∈ Icc (panelLeft a N k) (panelRight a N k),
        (y : ℂ) - midpointNode a N j ≠ 0 := by
      intro y hy
      rcases lt_or_gt_of_ne hkj with hlt | hgt
      · exact sub_ne_zero.mpr (Complex.ofReal_injective.ne
          (lt_of_le_of_lt hy.2 (panel_lt_node_of_lt a hN1 hlt)).ne)
      · exact sub_ne_zero.mpr (Complex.ofReal_injective.ne
          (lt_of_lt_of_le (node_lt_panel_of_gt a hN1 hgt) hy.1).ne')
    have hint_0 : IntervalIntegrable (fun y : ℝ ↦
        (u y - u (midpointNode a N k)) / ((y : ℂ) - midpointNode a N j)) volume
        (panelLeft a N k) (panelRight a N k) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le huv]
      exact (hcont.mono hsub).sub continuousOn_const |>.div
        (Complex.continuous_ofReal.sub continuous_const).continuousOn hne_y
    have hint_1 : IntervalIntegrable (fun y : ℝ ↦
        (u (midpointNode a N k) - u (midpointNode a N j)) *
          (1 / ((y : ℂ) - midpointNode a N j) -
            1 / ((midpointNode a N k : ℂ) - midpointNode a N j))) volume
        (panelLeft a N k) (panelRight a N k) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le huv]
      exact continuousOn_const.mul ((continuousOn_const.div
        (Complex.continuous_ofReal.sub continuous_const).continuousOn hne_y).sub
        continuousOn_const)
    rw [consOffDiagHolderTerm_def, consOffDiagKernelTerm_def]
    simp only [← panelLeft_def, ← panelRight_def]
    rw [← intervalIntegral.integral_add hint_0 hint_1]
    have hconst_int : (meshWidth N : ℂ) * ((u (midpointNode a N k) - u (midpointNode a N j)) /
        ((midpointNode a N k : ℂ) - midpointNode a N j)) =
        ∫ _ in (panelLeft a N k)..(panelRight a N k),
          (u (midpointNode a N k) - u (midpointNode a N j)) /
            ((midpointNode a N k : ℂ) - midpointNode a N j) := by
      rw [intervalIntegral.integral_const, Complex.real_smul, ← Complex.ofReal_sub,
        panelRight_sub_panelLeft]
    rw [hconst_int, ← intervalIntegral.integral_add (hint_0.add hint_1) intervalIntegrable_const]
    refine intervalIntegral.integral_congr fun _ _ ↦ ?_; ring
  simp only [← panelLeft_def, ← panelRight_def]
  rw [Finset.sum_congr rfl hpanel_split, Finset.sum_add_distrib, mul_sub, Finset.mul_sum]
  simp only [Complex.ofReal_div, Complex.ofReal_sub]
  have hsum_cancel : (∑ k ∈ Finset.univ.erase j,
      (meshWidth N : ℂ) * ((u (midpointNode a N k) - u (midpointNode a N j)) /
        ((midpointNode a N k : ℂ) - midpointNode a N j))) -
      (∑ k ∈ Finset.univ.erase j,
        (meshWidth N : ℂ) * (u (midpointNode a N k) /
          ((midpointNode a N k : ℂ) - midpointNode a N j))) =
      -(u (midpointNode a N j) * ∑ k ∈ Finset.univ.erase j,
        (meshWidth N : ℂ) / ((midpointNode a N k : ℂ) - midpointNode a N j)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; ring
  linear_combination hsum_cancel

private lemma log_two_pos : 0 < Real.log 2 :=
  Real.log_pos one_lt_two

private lemma one_le_abs_log_meshWidth_div_log_two {N : ℕ} (hN : 2 ≤ N) :
    1 ≤ |Real.log (meshWidth N)| / Real.log 2 := by
  have hh0 : 0 < meshWidth N := meshWidth_pos (by omega)
  have hh_half : meshWidth N ≤ 1 / 2 := by
    rw [meshWidth_def]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hN)
  have hlog_neg : Real.log (meshWidth N) ≤ -Real.log 2 := by
    calc Real.log (meshWidth N)
        ≤ Real.log (1 / 2) := Real.log_le_log hh0 hh_half
      _ = -Real.log 2 := by rw [one_div, Real.log_inv]
  have habs : Real.log 2 ≤ |Real.log (meshWidth N)| := by
    rw [abs_of_nonpos (by linarith [log_two_pos])]; linarith
  exact (le_div_iff₀ log_two_pos).mpr (by linarith)

/-- Diagonal panel estimate $\|c_{jj}\| \le \frac{2}{\alpha \log 2} h^\alpha |\log h| K$ for
$0 < \alpha \le 1$ and $N \ge 2$. -/
theorem norm_consDiagTerm_le {a b : ℝ} {N M : ℕ} (hmesh : MidpointMesh a b N M) (hN2 : 2 ≤ N)
    {K α : ℝ≥0} {u : ℝ → ℂ} (hα0 : 0 < α) (_ : α ≤ 1) (hu : HolderOnWith K α u (Icc a b))
    (j : Fin M) :
    ‖consDiagTerm a N u j‖ ≤
      (2 / ((α : ℝ) * Real.log 2)) *
        ((meshWidth N) ^ (α : ℝ) * |Real.log (meshWidth N)| * (K : ℝ)) := by
  have hh : 0 < meshWidth N := meshWidth_pos hmesh.2.1
  have hα_pos : (0 : ℝ) < α := hα0
  have hαr : (-1 : ℝ) < (α : ℝ) - 1 := by linarith
  have hsub := panel_Icc_subset_Icc hmesh j
  have hint_reg := holder_diff_div_intervalIntegrable hα0 hu (Ioo_subset_Icc_self
    (midpointNode_mem_Ioo hmesh j))
  have hr : 0 < meshWidth N / 2 := half_pos hh
  have hl_le : panelLeft a N j ≤ midpointNode a N j := by rw [panelLeft_def]; linarith
  have hr_le : midpointNode a N j ≤ panelRight a N j := by rw [panelRight_def]; linarith
  have hlr_le := panelLeft_le_panelRight a hmesh.2.1 j
  have hx_icc : midpointNode a N j ∈ Icc a b := hsub ⟨hl_le, hr_le⟩
  have hint_panel : IntervalIntegrable
      (fun y : ℝ ↦ (u y - u (midpointNode a N j)) / ((y : ℂ) - midpointNode a N j)) volume
      (panelLeft a N j) (panelRight a N j) := by
    refine hint_reg.mono_set ?_
    simp only [Set.uIcc_of_le hlr_le, Set.uIcc_of_le hmesh.1.le]
    exact hsub
  rw [consDiagTerm_def]
  simp only [← panelLeft_def, ← panelRight_def]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hint_panel.mono_set (by
      rw [Set.uIcc_of_le hl_le, Set.uIcc_of_le hlr_le]; exact Icc_subset_Icc_right hr_le))
    (hint_panel.mono_set (by
      rw [Set.uIcc_of_le hr_le, Set.uIcc_of_le hlr_le]; exact Icc_subset_Icc_left hl_le))]
  have hleft : ‖∫ y in (panelLeft a N j)..(midpointNode a N j),
      (u y - u (midpointNode a N j)) / ((y : ℂ) - midpointNode a N j)‖ ≤
      (K : ℝ) * ((meshWidth N / 2) ^ (α : ℝ) / (α : ℝ)) := by
    have hint_dom : IntervalIntegrable
        (fun y : ℝ ↦ (K : ℝ) * (midpointNode a N j - y) ^ ((α : ℝ) - 1))
        volume (panelLeft a N j) (midpointNode a N j) := by
      have h0 := ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := meshWidth N / 2)
        hαr).comp_sub_left (midpointNode a N j)).symm.const_mul (K : ℝ)
      rwa [sub_zero, ← panelLeft_def] at h0
    refine (intervalIntegral.norm_integral_le_of_norm_le hl_le ?_ hint_dom).trans_eq ?_
    · filter_upwards with y hy
      refine (norm_holder_diff_div_le hα0 hu hx_icc
        (hsub ⟨hy.1.le, hy.2.trans hr_le⟩)).trans_eq ?_
      rw [abs_of_nonpos (sub_nonpos.mpr hy.2), neg_sub]
    · rw [integral_sub_left_rpow _ _ hα0, panelLeft_def, sub_sub_cancel]
  have hright : ‖∫ y in (midpointNode a N j)..(panelRight a N j),
      (u y - u (midpointNode a N j)) / ((y : ℂ) - midpointNode a N j)‖ ≤
      (K : ℝ) * ((meshWidth N / 2) ^ (α : ℝ) / (α : ℝ)) := by
    have hint_dom : IntervalIntegrable
        (fun y : ℝ ↦ (K : ℝ) * (y - midpointNode a N j) ^ ((α : ℝ) - 1))
        volume (midpointNode a N j) (panelRight a N j) := by
      have h0 := ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := meshWidth N / 2)
        hαr).comp_sub_right (midpointNode a N j)).const_mul (K : ℝ)
      rwa [zero_add, add_comm (meshWidth N / 2), ← panelRight_def] at h0
    refine (intervalIntegral.norm_integral_le_of_norm_le hr_le ?_ hint_dom).trans_eq ?_
    · filter_upwards with y hy
      refine (norm_holder_diff_div_le hα0 hu hx_icc
        (hsub ⟨hl_le.trans hy.1.le, hy.2⟩)).trans_eq ?_
      rw [abs_of_pos (sub_pos.mpr hy.1)]
    · rw [integral_sub_right_rpow _ _ hα0, panelRight_def, add_sub_cancel_left]
  have hr_le_h : (meshWidth N / 2) ^ (α : ℝ) ≤ (meshWidth N) ^ (α : ℝ) :=
    Real.rpow_le_rpow hr.le (by linarith) hα_pos.le
  have hlog := one_le_abs_log_meshWidth_div_log_two hN2
  calc ‖(∫ y in (panelLeft a N j)..(midpointNode a N j),
          (u y - u (midpointNode a N j)) / ((y : ℂ) - midpointNode a N j)) +
        (∫ y in (midpointNode a N j)..(panelRight a N j),
          (u y - u (midpointNode a N j)) / ((y : ℂ) - midpointNode a N j))‖
      ≤ ‖∫ y in (panelLeft a N j)..(midpointNode a N j),
          (u y - u (midpointNode a N j)) / ((y : ℂ) - midpointNode a N j)‖ +
        ‖∫ y in (midpointNode a N j)..(panelRight a N j),
          (u y - u (midpointNode a N j)) / ((y : ℂ) - midpointNode a N j)‖ := norm_add_le _ _
    _ ≤ 2 * ((K : ℝ) * ((meshWidth N / 2) ^ (α : ℝ) / (α : ℝ))) := by linarith
    _ ≤ 2 * ((K : ℝ) * ((meshWidth N) ^ (α : ℝ) / (α : ℝ))) := by gcongr
    _ = (2 / (α : ℝ)) * ((meshWidth N) ^ (α : ℝ) * 1 * (K : ℝ)) := by ring
    _ ≤ (2 / (α : ℝ)) * ((meshWidth N) ^ (α : ℝ) *
          (|Real.log (meshWidth N)| / Real.log 2) * (K : ℝ)) := by
          have : 0 ≤ (meshWidth N) ^ (α : ℝ) := Real.rpow_nonneg hh.le _
          gcongr
    _ = (2 / ((α : ℝ) * Real.log 2)) *
          ((meshWidth N) ^ (α : ℝ) * |Real.log (meshWidth N)| * (K : ℝ)) := by ring

private lemma integral_one_div_abs_sub_left {a x r : ℝ} (hax : a < x - r) (hr : 0 < r) :
    ∫ y in a..(x - r), 1 / |y - x| = Real.log ((x - a) / r) := by
  have hderiv : ∀ y ∈ uIcc a (x - r),
      HasDerivAt (fun t : ℝ ↦ -Real.log (x - t)) (1 / |y - x|) y := by
    intro y hy
    simp only [Set.uIcc_of_le hax.le, mem_Icc] at hy
    have hxy : 0 < x - y := by linarith [hy.2]
    rw [abs_of_neg (sub_neg.mpr (by linarith [hy.2])), neg_sub]
    convert ((hasDerivAt_id' y).const_sub x).log hxy.ne' |>.neg using 1; ring
  have hint : IntervalIntegrable (fun y : ℝ ↦ 1 / |y - x|) volume a (x - r) :=
    (continuousOn_const.div ((continuous_id.sub continuous_const).abs).continuousOn
      fun y hy ↦ by
        simp only [Set.uIcc_of_le hax.le, mem_Icc] at hy
        change |y - x| ≠ 0
        exact abs_ne_zero.mpr (sub_ne_zero.mpr (by linarith [hy.2]))).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    Real.log_div (by linarith : x - a ≠ 0) hr.ne']
  simp only [sub_sub_cancel]; ring

private lemma integral_one_div_abs_sub_right {b x r : ℝ} (hxb : x + r < b) (hr : 0 < r) :
    ∫ y in (x + r)..b, 1 / |y - x| = Real.log ((b - x) / r) := by
  have hderiv : ∀ y ∈ uIcc (x + r) b,
      HasDerivAt (fun t : ℝ ↦ Real.log (t - x)) (1 / |y - x|) y := by
    intro y hy
    simp only [Set.uIcc_of_le hxb.le, mem_Icc] at hy
    have hyx : 0 < y - x := by linarith [hy.1]
    rw [abs_of_pos hyx]
    convert ((hasDerivAt_id' y).sub_const x).log hyx.ne' using 1
  have hint : IntervalIntegrable (fun y : ℝ ↦ 1 / |y - x|) volume (x + r) b :=
    (continuousOn_const.div ((continuous_id.sub continuous_const).abs).continuousOn
      fun y hy ↦ by
        simp only [Set.uIcc_of_le hxb.le, mem_Icc] at hy
        change |y - x| ≠ 0
        exact abs_ne_zero.mpr (sub_ne_zero.mpr (by linarith [hy.1]))).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    Real.log_div (by linarith : b - x ≠ 0) hr.ne']
  simp only [add_sub_cancel_left]

/-- Off-diagonal Hölder oscillation estimate
$\|\sum_{k \ne j} c_{jk}^0\| \le C_{\mathrm{osc}}(a, b) h^\alpha |\log h| K$ for
$0 < \alpha \le 1$ and $N \ge 2$. -/
theorem norm_sum_consOffDiagHolderTerm_le {a b : ℝ} {N M : ℕ} (hmesh : MidpointMesh a b N M)
    (hN2 : 2 ≤ N) {K α : ℝ≥0} {u : ℝ → ℂ} (hα0 : 0 < α) (_ : α ≤ 1)
    (hu : HolderOnWith K α u (Icc a b)) (j : Fin M) :
    ‖∑ k ∈ Finset.univ.erase j, consOffDiagHolderTerm a N u j k‖ ≤
      2 * (max (Real.log (2 * (b - a))) 0 / Real.log 2 + 1) *
        ((meshWidth N) ^ (α : ℝ) * |Real.log (meshWidth N)| * (K : ℝ)) := by
  have hx := midpointNode_mem_Ioo hmesh j
  have hh : 0 < meshWidth N := meshWidth_pos hmesh.2.1
  have hα_pos : (0 : ℝ) < α := hα0
  have hpanel_bound : ∀ k ∈ Finset.univ.erase j,
      ‖consOffDiagHolderTerm a N u j k‖ ≤
        (K : ℝ) * (meshWidth N) ^ (α : ℝ) *
          ∫ y in (panelLeft a N k)..(panelRight a N k), 1 / |y - midpointNode a N j| := by
    intro k hk
    have hkj : k ≠ j := Finset.ne_of_mem_erase hk
    have hsub := panel_Icc_subset_Icc hmesh k
    have huv := panelLeft_le_panelRight a hmesh.2.1 k
    have hne : ∀ y ∈ Icc (panelLeft a N k) (panelRight a N k), y - midpointNode a N j ≠ 0 := by
      intro y hy
      rcases lt_or_gt_of_ne hkj with hlt | hgt
      · exact sub_ne_zero.mpr (lt_of_le_of_lt hy.2 (panel_lt_node_of_lt a hmesh.2.1 hlt)).ne
      · exact sub_ne_zero.mpr (lt_of_lt_of_le (node_lt_panel_of_gt a hmesh.2.1 hgt) hy.1).ne'
    have hint_abs : IntervalIntegrable (fun y : ℝ ↦ 1 / |y - midpointNode a N j|) volume
        (panelLeft a N k) (panelRight a N k) :=
      (continuousOn_const.div ((continuous_id.sub continuous_const).abs).continuousOn
        fun y hy ↦ by
          simp only [Set.uIcc_of_le huv] at hy
          change |y - midpointNode a N j| ≠ 0
          exact abs_ne_zero.mpr (hne y hy)).intervalIntegrable
    rw [consOffDiagHolderTerm_def]
    refine (intervalIntegral.norm_integral_le_of_norm_le huv ?_
      (hint_abs.const_mul ((K : ℝ) * (meshWidth N) ^ (α : ℝ)))).trans_eq ?_
    · filter_upwards with y hy
      have hy_icc : y ∈ Icc a b := hsub (Ioc_subset_Icc_self hy)
      have hk_icc : midpointNode a N k ∈ Icc a b :=
        hsub ⟨by rw [panelLeft_def]; linarith, by rw [panelRight_def]; linarith⟩
      have hdist : ‖u y - u (midpointNode a N k)‖ ≤
          (K : ℝ) * |y - midpointNode a N k| ^ (α : ℝ) := by
        simpa [Real.dist_eq, Complex.dist_eq] using hu.dist_le hy_icc hk_icc
      have hyk_le : |y - midpointNode a N k| ≤ meshWidth N := by
        rw [abs_le]; constructor <;> linarith [hy.1, hy.2, show panelLeft a N k =
          midpointNode a N k - meshWidth N / 2 from rfl, show panelRight a N k =
          midpointNode a N k + meshWidth N / 2 from rfl]
      have hrpow_le : |y - midpointNode a N k| ^ (α : ℝ) ≤ (meshWidth N) ^ (α : ℝ) :=
        Real.rpow_le_rpow (abs_nonneg _) hyk_le hα_pos.le
      rw [norm_div, show ‖(y : ℂ) - midpointNode a N j‖ = |y - midpointNode a N j| by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]]
      calc ‖u y - u (midpointNode a N k)‖ / |y - midpointNode a N j|
          ≤ ((K : ℝ) * (meshWidth N) ^ (α : ℝ)) / |y - midpointNode a N j| :=
            div_le_div_of_nonneg_right
              (hdist.trans (mul_le_mul_of_nonneg_left hrpow_le K.coe_nonneg)) (abs_nonneg _)
        _ = (K : ℝ) * (meshWidth N) ^ (α : ℝ) * (1 / |y - midpointNode a N j|) := by ring
    · rw [intervalIntegral.integral_const_mul]
  have hsum_left_ico := sum_filter_Ico_panel_integral a N M
    (f := fun y : ℝ ↦ 1 / |y - midpointNode a N j|)
    (fun k : Fin M ↦ (k : ℕ) < (j : ℕ)) (Nat.zero_le _) j.isLt.le
    (fun _ ↦ ⟨fun h ↦ ⟨Nat.zero_le _, h⟩, fun h ↦ h.2⟩) (fun k hk ↦ by
      refine (continuousOn_const.div ((continuous_id.sub continuous_const).abs).continuousOn
        fun y hy ↦ ?_).intervalIntegrable
      simp only [Set.uIcc_of_le (panelLeft_le_panelRight a hmesh.2.1 k), mem_Icc] at hy
      change |y - midpointNode a N j| ≠ 0
      exact abs_ne_zero.mpr (sub_ne_zero.mpr
        (lt_of_le_of_lt hy.2 (panel_lt_node_of_lt a hmesh.2.1 hk)).ne))
  have hsum_right_ico := sum_filter_Ico_panel_integral a N M
    (f := fun y : ℝ ↦ 1 / |y - midpointNode a N j|)
    (fun k : Fin M ↦ (j : ℕ) < (k : ℕ)) j.isLt le_rfl
    (fun k ↦ ⟨fun h ↦ ⟨h, k.isLt⟩, fun h ↦ h.1⟩) (fun k hk ↦ by
      refine (continuousOn_const.div ((continuous_id.sub continuous_const).abs).continuousOn
        fun y hy ↦ ?_).intervalIntegrable
      simp only [Set.uIcc_of_le (panelLeft_le_panelRight a hmesh.2.1 k), mem_Icc] at hy
      change |y - midpointNode a N j| ≠ 0
      exact abs_ne_zero.mpr (sub_ne_zero.mpr
        (lt_of_lt_of_le (node_lt_panel_of_gt a hmesh.2.1 hk) hy.1).ne'))
  rcases hmesh with ⟨hab, _, _, hba⟩
  have ha0 : a + ((0 : ℕ) : ℝ) * meshWidth N = a := by simp
  have hxj_l : a + ((j : ℕ) : ℝ) * meshWidth N = midpointNode a N j - meshWidth N / 2 := by
    rw [← panelLeft_eq, panelLeft_def]
  have hxj_r : a + (((j : ℕ) + 1 : ℕ) : ℝ) * meshWidth N =
      midpointNode a N j + meshWidth N / 2 := by
    push_cast; rw [← panelRight_eq, panelRight_def]
  have hbM : a + (M : ℝ) * meshWidth N = b := by linarith
  rw [ha0, hxj_l] at hsum_left_ico; rw [hxj_r, hbM] at hsum_right_ico
  have ha_le_l : a ≤ midpointNode a N j - meshWidth N / 2 := by
    rw [midpointNode_def]; nlinarith [Nat.cast_nonneg (α := ℝ) (j : ℕ)]
  have hr_le_b : midpointNode a N j + meshWidth N / 2 ≤ b := by
    have hjM : ((j : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast j.isLt
    rw [midpointNode_def]; nlinarith
  have hsum_left_val : (∫ y in a..(midpointNode a N j - meshWidth N / 2),
      1 / |y - midpointNode a N j|) =
      Real.log ((midpointNode a N j - a) / (meshWidth N / 2)) := by
    rcases lt_or_eq_of_le ha_le_l with hax_lt | hax_eq
    · exact integral_one_div_abs_sub_left hax_lt (half_pos hh)
    · rw [← hax_eq, intervalIntegral.integral_same]
      have hx_eq : midpointNode a N j - a = meshWidth N / 2 := by linarith
      rw [hx_eq, div_self (half_pos hh).ne', Real.log_one]
  have hsum_right_val : (∫ y in (midpointNode a N j + meshWidth N / 2)..b,
      1 / |y - midpointNode a N j|) =
      Real.log ((b - midpointNode a N j) / (meshWidth N / 2)) := by
    rcases lt_or_eq_of_le hr_le_b with hxb_lt | hxb_eq
    · exact integral_one_div_abs_sub_right hxb_lt (half_pos hh)
    · rw [hxb_eq, intervalIntegral.integral_same]
      have hx_eq : b - midpointNode a N j = meshWidth N / 2 := by linarith
      rw [hx_eq, div_self (half_pos hh).ne', Real.log_one]
  have hlog_bound : Real.log ((midpointNode a N j - a) / (meshWidth N / 2)) +
      Real.log ((b - midpointNode a N j) / (meshWidth N / 2)) ≤
      2 * (max (Real.log (2 * (b - a))) 0 / Real.log 2 + 1) * |Real.log (meshWidth N)| := by
    have h1 : Real.log ((midpointNode a N j - a) / (meshWidth N / 2)) ≤
        Real.log ((b - a) / (meshWidth N / 2)) :=
      Real.log_le_log (div_pos (sub_pos.mpr hx.1) (half_pos hh))
        (div_le_div_of_nonneg_right (by linarith) (half_pos hh).le)
    have h2 : Real.log ((b - midpointNode a N j) / (meshWidth N / 2)) ≤
        Real.log ((b - a) / (meshWidth N / 2)) :=
      Real.log_le_log (div_pos (sub_pos.mpr hx.2) (half_pos hh))
        (div_le_div_of_nonneg_right (by linarith) (half_pos hh).le)
    have h3 : Real.log ((b - a) / (meshWidth N / 2)) =
        Real.log (2 * (b - a)) + |Real.log (meshWidth N)| := by
      have hh_half : meshWidth N ≤ 1 / 2 := by
        rw [meshWidth_def]
        exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hN2)
      have hlog_neg : Real.log (meshWidth N) ≤ 0 :=
        (Real.log_le_log hh (hh_half.trans (by norm_num))).trans_eq Real.log_one
      rw [show (b - a) / (meshWidth N / 2) = (2 * (b - a)) / meshWidth N by ring,
        Real.log_div (by linarith) hh.ne', abs_of_nonpos hlog_neg]; ring
    have hlog_one := one_le_abs_log_meshWidth_div_log_two hN2
    have hmax_nonneg : 0 ≤ max (Real.log (2 * (b - a))) 0 := le_max_right _ _
    have h4 : Real.log (2 * (b - a)) ≤
        (max (Real.log (2 * (b - a))) 0 / Real.log 2) * |Real.log (meshWidth N)| := by
      calc Real.log (2 * (b - a))
          ≤ max (Real.log (2 * (b - a))) 0 * 1 := by rw [mul_one]; exact le_max_left _ _
        _ ≤ max (Real.log (2 * (b - a))) 0 * (|Real.log (meshWidth N)| / Real.log 2) :=
            mul_le_mul_of_nonneg_left hlog_one hmax_nonneg
        _ = (max (Real.log (2 * (b - a))) 0 / Real.log 2) * |Real.log (meshWidth N)| := by ring
    linarith
  calc ‖∑ k ∈ Finset.univ.erase j, consOffDiagHolderTerm a N u j k‖
      ≤ ∑ k ∈ Finset.univ.erase j, ‖consOffDiagHolderTerm a N u j k‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.univ.erase j,
          (K : ℝ) * (meshWidth N) ^ (α : ℝ) *
            ∫ y in (panelLeft a N k)..(panelRight a N k), 1 / |y - midpointNode a N j| :=
        Finset.sum_le_sum hpanel_bound
    _ = (K : ℝ) * (meshWidth N) ^ (α : ℝ) *
          (Real.log ((midpointNode a N j - a) / (meshWidth N / 2)) +
            Real.log ((b - midpointNode a N j) / (meshWidth N / 2))) := by
          rw [← Finset.mul_sum, erase_eq_filter_lt_union_filter_gt j,
            Finset.sum_union (disjoint_filter_lt_filter_gt j), hsum_left_ico, hsum_right_ico,
            hsum_left_val, hsum_right_val]
    _ ≤ (K : ℝ) * (meshWidth N) ^ (α : ℝ) *
          (2 * (max (Real.log (2 * (b - a))) 0 / Real.log 2 + 1) * |Real.log (meshWidth N)|) :=
          mul_le_mul_of_nonneg_left hlog_bound (by positivity)
    _ = 2 * (max (Real.log (2 * (b - a))) 0 / Real.log 2 + 1) *
          ((meshWidth N) ^ (α : ℝ) * |Real.log (meshWidth N)| * (K : ℝ)) := by ring

private lemma sum_nat_rpow_sub_two_le {a b : ℝ} {N M : ℕ} (hmesh : MidpointMesh a b N M)
    (hN2 : 2 ≤ N) {α : ℝ≥0} (_ : 0 < α) (hα1 : α ≤ 1) :
    (∑ m ∈ Finset.Icc 1 M, (m : ℝ) ^ ((α : ℝ) - 2)) ≤
      (1 / Real.log 2 +
        (if α < 1 then 1 / ((1 - (α : ℝ)) * Real.log 2)
         else Real.log (max (b - a) 1) / Real.log 2 + 1)) * |Real.log (meshWidth N)| := by
  have hlog_one := one_le_abs_log_meshWidth_div_log_two hN2
  have hexp_neg : (α : ℝ) - 2 < 0 := by linarith [show (α : ℝ) ≤ 1 from hα1]
  have hM1 : 1 ≤ M := hmesh.2.2.1
  have hsum_split : ∑ m ∈ Finset.Icc 1 M, (m : ℝ) ^ ((α : ℝ) - 2) =
      1 + ∑ m ∈ Finset.Ico 2 (M + 1), (m : ℝ) ^ ((α : ℝ) - 2) := by
    have h1 : Finset.Icc 1 M = insert 1 (Finset.Ico 2 (M + 1)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [h1, Finset.sum_insert (by simp)]; simp
  have h_integral_comp : (∑ m ∈ Finset.Ico 2 (M + 1), (m : ℝ) ^ ((α : ℝ) - 2)) ≤
      ∫ t in (1 : ℝ)..(M : ℝ), t ^ ((α : ℝ) - 2) := by
    have hstep : ∀ m ∈ Finset.Ico 2 (M + 1),
        (m : ℝ) ^ ((α : ℝ) - 2) ≤ ∫ t in ((m - 1 : ℕ) : ℝ)..(m : ℝ), t ^ ((α : ℝ) - 2) := by
      intro m hm
      have hm2 : 2 ≤ m := (Finset.mem_Ico.mp hm).1
      have hm_sub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hm_sub]
      have hint : IntervalIntegrable (fun t : ℝ ↦ t ^ ((α : ℝ) - 2)) volume ((m : ℝ) - 1) m := by
        refine (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ ?_).intervalIntegrable
        simp only [Set.uIcc_of_le (show (m : ℝ) - 1 ≤ (m : ℝ) by linarith), mem_Icc] at ht
        have hm2' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
        exact Or.inl (show id t ≠ 0 by dsimp; linarith [ht.1])
      calc (m : ℝ) ^ ((α : ℝ) - 2)
          = ∫ _ in ((m : ℝ) - 1)..(m : ℝ), (m : ℝ) ^ ((α : ℝ) - 2) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        _ ≤ ∫ t in ((m : ℝ) - 1)..(m : ℝ), t ^ ((α : ℝ) - 2) := by
              refine intervalIntegral.integral_mono_on (show (m : ℝ) - 1 ≤ (m : ℝ) by linarith)
                intervalIntegrable_const hint fun t ht ↦ ?_
              have hm2' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
              exact Real.rpow_le_rpow_of_nonpos (by linarith [ht.1]) ht.2 hexp_neg.le
    calc (∑ m ∈ Finset.Ico 2 (M + 1), (m : ℝ) ^ ((α : ℝ) - 2))
        ≤ ∑ m ∈ Finset.Ico 2 (M + 1), ∫ t in ((m - 1 : ℕ) : ℝ)..(m : ℝ), t ^ ((α : ℝ) - 2) :=
          Finset.sum_le_sum hstep
      _ = ∫ t in (1 : ℝ)..(M : ℝ), t ^ ((α : ℝ) - 2) := by
          have hshift : (∑ m ∈ Finset.Ico 2 (M + 1),
              ∫ t in ((m - 1 : ℕ) : ℝ)..(m : ℝ), t ^ ((α : ℝ) - 2)) =
              ∑ k ∈ Finset.range (M - 1),
                ∫ t in ((1 + k : ℕ) : ℝ)..((1 + (k + 1) : ℕ) : ℝ), t ^ ((α : ℝ) - 2) := by
            refine Finset.sum_nbij (fun m : ℕ ↦ m - 2) ?_ ?_ ?_ ?_
            · intro m hm
              rcases Finset.mem_Ico.mp hm with ⟨h1, h2⟩; exact Finset.mem_range.mpr (by omega)
            · intro m₁ hm₁ m₂ hm₂ h
              have h1 := (Finset.mem_Ico.mp hm₁).1; have h2 := (Finset.mem_Ico.mp hm₂).1
              dsimp only at h; omega
            · intro k hk
              have hk' := Finset.mem_range.mp hk
              refine ⟨k + 2, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
            · intro m hm
              have hm2 := (Finset.mem_Ico.mp hm).1
              refine congrArg₂ (fun x y : ℝ ↦ ∫ t in x..y, t ^ ((α : ℝ) - 2)) ?_ ?_ <;>
                exact congrArg Nat.cast (by omega)
          rw [hshift, intervalIntegral.sum_integral_adjacent_intervals (fun k _ ↦ by
            refine (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ ?_).intervalIntegrable
            have hle_k : ((1 + k : ℕ) : ℝ) ≤ ((1 + (k + 1) : ℕ) : ℝ) := by
              exact_mod_cast Nat.le_succ (1 + k)
            rw [Set.uIcc_of_le hle_k] at ht
            have hk1 : (1 : ℝ) ≤ ((1 + k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right 1 k
            exact Or.inl (show id t ≠ 0 by dsimp; linarith [ht.1]))]
          have h1 : ((1 + 0 : ℕ) : ℝ) = 1 := by norm_num
          have h2 : ((1 + (M - 1) : ℕ) : ℝ) = (M : ℝ) := by rw [Nat.add_sub_of_le hM1]
          rw [h1, h2]
  rw [hsum_split]
  have h1_le : 1 ≤ (1 / Real.log 2) * |Real.log (meshWidth N)| := by
    have := (le_div_iff₀ log_two_pos).mp hlog_one
    linarith [show (1 / Real.log 2) * |Real.log (meshWidth N)| =
      |Real.log (meshWidth N)| / Real.log 2 by ring]
  split_ifs with hlt
  · have hα1_lt : (α : ℝ) < 1 := hlt
    have hint_val : ∫ t in (1 : ℝ)..(M : ℝ), t ^ ((α : ℝ) - 2) ≤ 1 / (1 - (α : ℝ)) := by
      have hne : (α : ℝ) - 2 ≠ -1 := by linarith
      have h0_not_mem : (0 : ℝ) ∉ uIcc (1 : ℝ) (M : ℝ) := by
        simp only [Set.uIcc_of_le (show (1 : ℝ) ≤ (M : ℝ) by exact_mod_cast hM1), mem_Icc,
          not_and_or]
        exact Or.inl (by norm_num)
      rw [integral_rpow (Or.inr ⟨hne, h0_not_mem⟩), Real.one_rpow]
      have hM_nn : 0 ≤ (M : ℝ) ^ ((α : ℝ) - 2 + 1) :=
        Real.rpow_nonneg (Nat.cast_nonneg M) _
      have hden_pos : 0 < 1 - (α : ℝ) := by linarith
      have hne0 : (α : ℝ) - 2 + 1 ≠ 0 := by linarith
      have hdiv_eq : ((M : ℝ) ^ ((α : ℝ) - 2 + 1) - 1) / ((α : ℝ) - 2 + 1) =
          (1 - (M : ℝ) ^ ((α : ℝ) - 2 + 1)) / (1 - (α : ℝ)) := by
        field_simp [hne0, hden_pos.ne']
        ring
      rw [hdiv_eq]
      exact div_le_div_of_nonneg_right (by linarith) hden_pos.le
    have h2_le : 1 / (1 - (α : ℝ)) ≤
        (1 / ((1 - (α : ℝ)) * Real.log 2)) * |Real.log (meshWidth N)| := by
      calc 1 / (1 - (α : ℝ))
          = (1 / (1 - (α : ℝ))) * 1 := by ring
        _ ≤ (1 / (1 - (α : ℝ))) * (|Real.log (meshWidth N)| / Real.log 2) :=
            mul_le_mul_of_nonneg_left hlog_one (by positivity)
        _ = (1 / ((1 - (α : ℝ)) * Real.log 2)) * |Real.log (meshWidth N)| := by
            have h1 : 1 - (α : ℝ) ≠ 0 := by linarith
            have h2 : Real.log 2 ≠ 0 := log_two_pos.ne'
            field_simp [h1, h2]
    linarith
  · have hα_eq : (α : ℝ) = 1 := le_antisymm hα1 (not_lt.mp hlt)
    have hint_val : ∫ t in (1 : ℝ)..(M : ℝ), t ^ ((α : ℝ) - 2) = Real.log (M : ℝ) := by
      have hsub : (fun t : ℝ ↦ t ^ ((α : ℝ) - 2)) = fun t : ℝ ↦ t⁻¹ := by
        ext t; rw [hα_eq, show (1 : ℝ) - 2 = -1 by ring, Real.rpow_neg_one]
      rw [hsub, integral_inv_of_pos zero_lt_one (Nat.cast_pos.mpr (by omega)), div_one]
    have hM_le : (M : ℝ) ≤ max (b - a) 1 * (N : ℝ) := by
      rcases hmesh with ⟨_, hN1, _, hba⟩
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hMeq : (M : ℝ) = (b - a) * (N : ℝ) := by
        rw [meshWidth_def] at hba
        calc (M : ℝ) = (M : ℝ) * (1 / (N : ℝ)) * (N : ℝ) := by field_simp [hN0]
          _ = (b - a) * (N : ℝ) := by rw [← hba]
      rw [hMeq]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg N)
    have hlogM : Real.log (M : ℝ) ≤
        (Real.log (max (b - a) 1) / Real.log 2 + 1) * |Real.log (meshWidth N)| := by
      have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
      have hmax_ge1 : 1 ≤ max (b - a) 1 := le_max_right _ _
      have hlog_max_nonneg : 0 ≤ Real.log (max (b - a) 1) := Real.log_nonneg hmax_ge1
      have hlogN_eq : Real.log (N : ℝ) = |Real.log (meshWidth N)| := by
        rw [meshWidth_def, one_div, Real.log_inv, abs_neg,
          abs_of_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N)))]
      calc Real.log (M : ℝ)
          ≤ Real.log (max (b - a) 1 * (N : ℝ)) := Real.log_le_log hMpos hM_le
        _ = Real.log (max (b - a) 1) + Real.log (N : ℝ) :=
            Real.log_mul (by positivity) hNpos.ne'
        _ ≤ Real.log (max (b - a) 1) * (|Real.log (meshWidth N)| / Real.log 2) +
              |Real.log (meshWidth N)| := by
            rw [hlogN_eq]; linarith [mul_le_mul_of_nonneg_left hlog_one hlog_max_nonneg]
        _ = (Real.log (max (b - a) 1) / Real.log 2 + 1) * |Real.log (meshWidth N)| := by ring
    linarith

/-- Off-diagonal kernel-variation estimate
$\|\sum_{k \ne j} c_{jk}^1\| \le C_{\mathrm{ker}}(a, b, \alpha) h^\alpha |\log h| K$ for
$0 < \alpha \le 1$ and $N \ge 2$. -/
theorem norm_sum_consOffDiagKernelTerm_le {a b : ℝ} {N M : ℕ} (hmesh : MidpointMesh a b N M)
    (hN2 : 2 ≤ N) {K α : ℝ≥0} {u : ℝ → ℂ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hu : HolderOnWith K α u (Icc a b)) (j : Fin M) :
    ‖∑ k ∈ Finset.univ.erase j, consOffDiagKernelTerm a N u j k‖ ≤
      2 * (1 / Real.log 2 +
        (if α < 1 then 1 / ((1 - (α : ℝ)) * Real.log 2)
         else Real.log (max (b - a) 1) / Real.log 2 + 1)) *
        ((meshWidth N) ^ (α : ℝ) * |Real.log (meshWidth N)| * (K : ℝ)) := by
  have hh : 0 < meshWidth N := meshWidth_pos hmesh.2.1
  have hpanel_bound : ∀ k ∈ Finset.univ.erase j,
      ‖consOffDiagKernelTerm a N u j k‖ ≤
        (K : ℝ) * (meshWidth N) ^ (α : ℝ) *
          (|(k : ℝ) - (j : ℝ)|) ^ ((α : ℝ) - 2) := by
    intro k hk
    have hkj : k ≠ j := Finset.ne_of_mem_erase hk
    have hkj_val : (k : ℤ) ≠ (j : ℤ) := Int.ofNat_inj.ne.mpr (Fin.val_ne_of_ne hkj)
    have hsub := panel_Icc_subset_Icc hmesh k
    have huv := panelLeft_le_panelRight a hmesh.2.1 k
    have hxk_xj_abs : |midpointNode a N k - midpointNode a N j| =
        |(k : ℝ) - (j : ℝ)| * meshWidth N := by
      rw [midpointNode_sub_midpointNode, abs_mul, abs_of_pos hh]
    have hxk_xj_pos : 0 < |midpointNode a N k - midpointNode a N j| := by
      rw [hxk_xj_abs]
      have : (0 : ℝ) < |(k : ℝ) - (j : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr (by
        exact_mod_cast hkj_val))
      positivity
    have hy_xj_lower : ∀ y ∈ Icc (panelLeft a N k) (panelRight a N k),
        |midpointNode a N k - midpointNode a N j| / 2 ≤ |y - midpointNode a N j| := by
      intro y hy
      have hyk : |y - midpointNode a N k| ≤ meshWidth N / 2 := by
        rw [abs_le]; constructor <;> linarith [hy.1, hy.2, show panelLeft a N k =
          midpointNode a N k - meshWidth N / 2 from rfl, show panelRight a N k =
          midpointNode a N k + meshWidth N / 2 from rfl]
      have htri : |midpointNode a N k - midpointNode a N j| ≤
          |y - midpointNode a N j| + |y - midpointNode a N k| := by
        calc |midpointNode a N k - midpointNode a N j|
            = |(y - midpointNode a N j) - (y - midpointNode a N k)| := by ring_nf
          _ ≤ |y - midpointNode a N j| + |y - midpointNode a N k| := abs_sub _ _
      have h1_le : (1 : ℝ) ≤ |(k : ℝ) - (j : ℝ)| := by
        have hnat : (k : ℕ) < (j : ℕ) ∨ (j : ℕ) < (k : ℕ) :=
          Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hkj)
        rcases hnat with hlt | hgt
        · rw [abs_of_neg (sub_neg.mpr (by exact_mod_cast hlt)), neg_sub]
          have : (k : ℕ) + 1 ≤ (j : ℕ) := hlt
          have : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast this
          linarith
        · rw [abs_of_pos (sub_pos.mpr (by exact_mod_cast hgt))]
          have : (j : ℕ) + 1 ≤ (k : ℕ) := hgt
          have : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast this
          linarith
      have hmh : meshWidth N ≤ |midpointNode a N k - midpointNode a N j| := by
        rw [hxk_xj_abs]; nlinarith
      linarith
    have hdist_u : ‖u (midpointNode a N k) - u (midpointNode a N j)‖ ≤
        (K : ℝ) * |midpointNode a N k - midpointNode a N j| ^ (α : ℝ) := by
      have hk_icc : midpointNode a N k ∈ Icc a b :=
        hsub ⟨by rw [panelLeft_def]; linarith, by rw [panelRight_def]; linarith⟩
      have hj_icc : midpointNode a N j ∈ Icc a b :=
        Ioo_subset_Icc_self (midpointNode_mem_Ioo hmesh j)
      simpa [Real.dist_eq, Complex.dist_eq] using hu.dist_le hk_icc hj_icc
    rw [consOffDiagKernelTerm_def]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := (K : ℝ) * (meshWidth N) ^ (α : ℝ) *
        (|(k : ℝ) - (j : ℝ)|) ^ ((α : ℝ) - 2) * (1 / meshWidth N)) fun y hy ↦ ?_).trans_eq ?_
    · simp only [← panelLeft_def, ← panelRight_def, Set.uIoc_of_le huv] at hy
      have hy_icc : y ∈ Icc (panelLeft a N k) (panelRight a N k) := Ioc_subset_Icc_self hy
      have hyx_pos : 0 < |y - midpointNode a N j| :=
        lt_of_lt_of_le (half_pos hxk_xj_pos) (hy_xj_lower y hy_icc)
      have hfrac_id : (1 / ((y : ℂ) - midpointNode a N j) -
          1 / ((midpointNode a N k : ℂ) - midpointNode a N j)) =
          ((midpointNode a N k : ℂ) - (y : ℂ)) /
            (((y : ℂ) - midpointNode a N j) *
              ((midpointNode a N k : ℂ) - midpointNode a N j)) := by
        have h1 : (y : ℂ) - midpointNode a N j ≠ 0 := by
          intro h0; rw [← Complex.ofReal_sub, Complex.ofReal_eq_zero] at h0
          simp [h0] at hyx_pos
        have h2 : (midpointNode a N k : ℂ) - midpointNode a N j ≠ 0 := by
          intro h0; rw [← Complex.ofReal_sub, Complex.ofReal_eq_zero] at h0
          simp [h0] at hxk_xj_pos
        field_simp [h1, h2]; ring
      rw [norm_mul, hfrac_id, norm_div, norm_mul,
        show ‖(midpointNode a N k : ℂ) - (y : ℂ)‖ = |midpointNode a N k - y| by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs],
        show ‖(y : ℂ) - midpointNode a N j‖ = |y - midpointNode a N j| by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs],
        show ‖(midpointNode a N k : ℂ) - midpointNode a N j‖ =
            |midpointNode a N k - midpointNode a N j| by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]]
      have hnum : |midpointNode a N k - y| ≤ meshWidth N / 2 := by
        rw [abs_le]; constructor <;> linarith [hy.1, hy.2, show panelLeft a N k =
          midpointNode a N k - meshWidth N / 2 from rfl, show panelRight a N k =
          midpointNode a N k + meshWidth N / 2 from rfl]
      have hden : |midpointNode a N k - midpointNode a N j| ^ 2 / 2 ≤
          |y - midpointNode a N j| * |midpointNode a N k - midpointNode a N j| := by
        nlinarith [hy_xj_lower y hy_icc]
      have hdiv_le : |midpointNode a N k - y| /
          (|y - midpointNode a N j| * |midpointNode a N k - midpointNode a N j|) ≤
          meshWidth N / |midpointNode a N k - midpointNode a N j| ^ 2 := by
        rw [div_le_div_iff₀ (mul_pos hyx_pos hxk_xj_pos) (sq_pos_of_pos hxk_xj_pos)]
        nlinarith
      calc ‖u (midpointNode a N k) - u (midpointNode a N j)‖ *
              (|midpointNode a N k - y| /
                (|y - midpointNode a N j| * |midpointNode a N k - midpointNode a N j|))
          ≤ ((K : ℝ) * |midpointNode a N k - midpointNode a N j| ^ (α : ℝ)) *
              (meshWidth N / |midpointNode a N k - midpointNode a N j| ^ 2) :=
            mul_le_mul hdist_u hdiv_le (by positivity) (by positivity)
        _ = (K : ℝ) * meshWidth N *
              (|midpointNode a N k - midpointNode a N j| ^ (α : ℝ) /
                |midpointNode a N k - midpointNode a N j| ^ (2 : ℝ)) := by norm_num; ring
        _ = (K : ℝ) * meshWidth N *
              |midpointNode a N k - midpointNode a N j| ^ ((α : ℝ) - 2) := by
            rw [← Real.rpow_sub hxk_xj_pos]
        _ = (K : ℝ) * (meshWidth N) ^ (α : ℝ) *
              (|(k : ℝ) - (j : ℝ)|) ^ ((α : ℝ) - 2) * (1 / meshWidth N) := by
            rw [hxk_xj_abs, Real.mul_rpow (abs_nonneg _) hh.le,
              Real.rpow_sub hh, Real.rpow_two]
            have hh_ne : meshWidth N ≠ 0 := hh.ne'
            calc (K : ℝ) * meshWidth N *
                  ((|(k : ℝ) - (j : ℝ)|) ^ ((α : ℝ) - 2) *
                    ((meshWidth N) ^ (α : ℝ) / (meshWidth N) ^ 2))
                = (K : ℝ) * (meshWidth N) ^ (α : ℝ) *
                    (|(k : ℝ) - (j : ℝ)|) ^ ((α : ℝ) - 2) *
                    (meshWidth N / (meshWidth N) ^ 2) := by ring
              _ = (K : ℝ) * (meshWidth N) ^ (α : ℝ) *
                    (|(k : ℝ) - (j : ℝ)|) ^ ((α : ℝ) - 2) * (1 / meshWidth N) := by
                  field_simp [hh_ne]
    · simp only [← panelLeft_def, ← panelRight_def, panelRight_sub_panelLeft, abs_of_pos hh]
      field_simp [hh.ne']
  have hsum_left : (∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ (k : ℕ) < (j : ℕ)),
      (|(k : ℝ) - (j : ℝ)|) ^ ((α : ℝ) - 2)) ≤
      ∑ m ∈ Finset.Icc (1 : ℕ) M, (m : ℝ) ^ ((α : ℝ) - 2) := by
    refine Finset.sum_le_sum_of_injOn (fun k : Fin M ↦ ((j : ℕ) - (k : ℕ) : ℕ)) ?_ ?_ ?_ ?_
    · intro k₁ hk₁ k₂ hk₂ h
      have h1 : (k₁ : ℕ) < (j : ℕ) := (Finset.mem_filter.mp (Finset.mem_coe.mp hk₁)).2
      have h2 : (k₂ : ℕ) < (j : ℕ) := (Finset.mem_filter.mp (Finset.mem_coe.mp hk₂)).2
      dsimp only at h; exact Fin.ext (by omega)
    · intro m hm
      rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
      have hkj : (k : ℕ) < (j : ℕ) := (Finset.mem_filter.mp hk).2
      have hjM : (j : ℕ) < M := j.isLt
      have hlo : 1 ≤ (j : ℕ) - (k : ℕ) := by omega
      have hhi : (j : ℕ) - (k : ℕ) ≤ M := by omega
      exact Finset.mem_Icc.mpr ⟨hlo, hhi⟩
    · intro k hk
      have hkj : (k : ℕ) < (j : ℕ) := (Finset.mem_filter.mp hk).2
      have habs : |(k : ℝ) - (j : ℝ)| = (((j : ℕ) - (k : ℕ) : ℕ) : ℝ) := by
        rw [Nat.cast_sub hkj.le, abs_of_neg (sub_neg.mpr (by exact_mod_cast hkj)), neg_sub]
      rw [habs]
    · intro m _ _; exact Real.rpow_nonneg (Nat.cast_nonneg m) _
  have hsum_right : (∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ (j : ℕ) < (k : ℕ)),
      (|(k : ℝ) - (j : ℝ)|) ^ ((α : ℝ) - 2)) ≤
      ∑ m ∈ Finset.Icc (1 : ℕ) M, (m : ℝ) ^ ((α : ℝ) - 2) := by
    refine Finset.sum_le_sum_of_injOn (fun k : Fin M ↦ ((k : ℕ) - (j : ℕ) : ℕ)) ?_ ?_ ?_ ?_
    · intro k₁ hk₁ k₂ hk₂ h
      have h1 : (j : ℕ) < (k₁ : ℕ) := (Finset.mem_filter.mp (Finset.mem_coe.mp hk₁)).2
      have h2 : (j : ℕ) < (k₂ : ℕ) := (Finset.mem_filter.mp (Finset.mem_coe.mp hk₂)).2
      dsimp only at h; exact Fin.ext (by omega)
    · intro m hm
      rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
      have hjk : (j : ℕ) < (k : ℕ) := (Finset.mem_filter.mp hk).2
      have hkM : (k : ℕ) < M := k.isLt
      have hlo : 1 ≤ (k : ℕ) - (j : ℕ) := by omega
      have hhi : (k : ℕ) - (j : ℕ) ≤ M := by omega
      exact Finset.mem_Icc.mpr ⟨hlo, hhi⟩
    · intro k hk
      have hjk : (j : ℕ) < (k : ℕ) := (Finset.mem_filter.mp hk).2
      have habs : |(k : ℝ) - (j : ℝ)| = (((k : ℕ) - (j : ℕ) : ℕ) : ℝ) := by
        rw [Nat.cast_sub hjk.le, abs_of_pos (sub_pos.mpr (by exact_mod_cast hjk))]
      rw [habs]
    · intro m _ _; exact Real.rpow_nonneg (Nat.cast_nonneg m) _
  calc ‖∑ k ∈ Finset.univ.erase j, consOffDiagKernelTerm a N u j k‖
      ≤ ∑ k ∈ Finset.univ.erase j, ‖consOffDiagKernelTerm a N u j k‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.univ.erase j,
          (K : ℝ) * (meshWidth N) ^ (α : ℝ) * (|(k : ℝ) - (j : ℝ)|) ^ ((α : ℝ) - 2) :=
        Finset.sum_le_sum hpanel_bound
    _ = (K : ℝ) * (meshWidth N) ^ (α : ℝ) *
          ((∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ (k : ℕ) < (j : ℕ)),
              (|(k : ℝ) - (j : ℝ)|) ^ ((α : ℝ) - 2)) +
            (∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ (j : ℕ) < (k : ℕ)),
              (|(k : ℝ) - (j : ℝ)|) ^ ((α : ℝ) - 2))) := by
        rw [← Finset.mul_sum, erase_eq_filter_lt_union_filter_gt j,
          Finset.sum_union (disjoint_filter_lt_filter_gt j)]
    _ ≤ (K : ℝ) * (meshWidth N) ^ (α : ℝ) *
          (2 * ((1 / Real.log 2 +
            (if α < 1 then 1 / ((1 - (α : ℝ)) * Real.log 2)
             else Real.log (max (b - a) 1) / Real.log 2 + 1)) * |Real.log (meshWidth N)|)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith [sum_nat_rpow_sub_two_le hmesh hN2 hα0 hα1]
    _ = 2 * (1 / Real.log 2 +
          (if α < 1 then 1 / ((1 - (α : ℝ)) * Real.log 2)
           else Real.log (max (b - a) 1) / Real.log 2 + 1)) *
          ((meshWidth N) ^ (α : ℝ) * |Real.log (meshWidth N)| * (K : ℝ)) := by ring

/-- **Proposition 3.2, Part 1** (, `\eqref{E:consCalpha}`): for $0 < \alpha \le 1$,
$u \in C^\alpha([a, b])$, and $N \ge 2$ on a midpoint-aligned mesh, the consistency error
satisfies
$\|c_j^N[u]\| \le C \left(h^\alpha |\log h| K + |u(x_j)| \frac{h^2}{(x_j - a)^2 (b - x_j)^2}\right)$
with $C > 0$ depending only on $a, b, \alpha$. -/
theorem norm_consistencyError_le {a b : ℝ} {α : ℝ≥0} (hab : a < b)
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ {N M : ℕ}, MidpointMesh a b N M → 2 ≤ N →
      ∀ {K : ℝ≥0} {u : ℝ → ℂ}, HolderOnWith K α u (Icc a b) → ∀ j : Fin M,
        ‖consistencyError a b N M u j‖ ≤
          C * ((meshWidth N) ^ (α : ℝ) * |Real.log (meshWidth N)| * (K : ℝ) +
            ‖u (midpointNode a N j)‖ *
              ((meshWidth N) ^ 2 /
                ((midpointNode a N j - a) ^ 2 * (b - midpointNode a N j) ^ 2))) := by
  set C₁ : ℝ := 2 / ((α : ℝ) * Real.log 2) +
    2 * (max (Real.log (2 * (b - a))) 0 / Real.log 2 + 1) +
    2 * (1 / Real.log 2 +
      (if α < 1 then 1 / ((1 - (α : ℝ)) * Real.log 2)
       else Real.log (max (b - a) 1) / Real.log 2 + 1))
  set C₂ : ℝ := (b - a) ^ 2 / 4
  set C : ℝ := max C₁ C₂ / Real.pi
  have hC₂_pos : 0 < C₂ := by have : 0 < b - a := sub_pos.mpr hab; positivity
  refine ⟨C, div_pos (lt_of_lt_of_le hC₂_pos (le_max_right C₁ C₂)) Real.pi_pos, ?_⟩
  intro N M hmesh hN2 K u hu j
  have hx := midpointNode_mem_Ioo hmesh j
  have hxa : 0 < midpointNode a N j - a := sub_pos.mpr hx.1
  have hbx : 0 < b - midpointNode a N j := sub_pos.mpr hx.2
  have hh : 0 < meshWidth N := meshWidth_pos hmesh.2.1
  have hsplit := I_mul_pi_mul_consistencyError_eq hmesh hα0 hα1 hu j
  have hsum_split : (∑ k ∈ Finset.univ.erase j,
      (consOffDiagHolderTerm a N u j k + consOffDiagKernelTerm a N u j k)) =
      (∑ k ∈ Finset.univ.erase j, consOffDiagHolderTerm a N u j k) +
        (∑ k ∈ Finset.univ.erase j, consOffDiagKernelTerm a N u j k) :=
    Finset.sum_add_distrib
  have hsj_bound : |constConsistencyResidual a N M j| ≤
      C₂ * ((meshWidth N) ^ 2 /
        ((midpointNode a N j - a) ^ 2 * (b - midpointNode a N j) ^ 2)) := by
    have hconst := (lemma_const hmesh j).1
    have habs_le : |1 / (midpointNode a N j - a) ^ 2 - 1 / (b - midpointNode a N j) ^ 2| ≤
        1 / (midpointNode a N j - a) ^ 2 + 1 / (b - midpointNode a N j) ^ 2 := by
      have h := abs_add_le (1 / (midpointNode a N j - a) ^ 2)
        (-(1 / (b - midpointNode a N j) ^ 2))
      rwa [← sub_eq_add_neg, abs_neg,
        abs_of_pos (by positivity : 0 < 1 / (midpointNode a N j - a) ^ 2),
        abs_of_pos (by positivity : 0 < 1 / (b - midpointNode a N j) ^ 2)] at h
    have hnum_le : (b - midpointNode a N j) ^ 2 + (midpointNode a N j - a) ^ 2 ≤
        2 * (b - a) ^ 2 := by nlinarith
    calc |constConsistencyResidual a N M j|
        ≤ (meshWidth N ^ 2 / 8) *
            (1 / (midpointNode a N j - a) ^ 2 + 1 / (b - midpointNode a N j) ^ 2) :=
          hconst.trans (mul_le_mul_of_nonneg_left habs_le (by positivity))
      _ = (meshWidth N ^ 2 / 8) *
            (((b - midpointNode a N j) ^ 2 + (midpointNode a N j - a) ^ 2) /
              ((midpointNode a N j - a) ^ 2 * (b - midpointNode a N j) ^ 2)) := by
          field_simp [hxa.ne', hbx.ne']
      _ ≤ (meshWidth N ^ 2 / 8) *
            ((2 * (b - a) ^ 2) /
              ((midpointNode a N j - a) ^ 2 * (b - midpointNode a N j) ^ 2)) := by
          gcongr
      _ = C₂ * ((meshWidth N) ^ 2 /
            ((midpointNode a N j - a) ^ 2 * (b - midpointNode a N j) ^ 2)) := by
          simp only [C₂]; ring
  have hnorm_Ipi : ‖Complex.I * Real.pi * consistencyError a b N M u j‖ =
      Real.pi * ‖consistencyError a b N M u j‖ := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  have hnorm_total : Real.pi * ‖consistencyError a b N M u j‖ ≤
      max C₁ C₂ * ((meshWidth N) ^ (α : ℝ) * |Real.log (meshWidth N)| * (K : ℝ) +
        ‖u (midpointNode a N j)‖ *
          ((meshWidth N) ^ 2 /
            ((midpointNode a N j - a) ^ 2 * (b - midpointNode a N j) ^ 2))) := by
    rw [← hnorm_Ipi, hsplit, hsum_split]
    have htri : ‖consDiagTerm a N u j +
        ((∑ k ∈ Finset.univ.erase j, consOffDiagHolderTerm a N u j k) +
          (∑ k ∈ Finset.univ.erase j, consOffDiagKernelTerm a N u j k)) +
        u (midpointNode a N j) * (constConsistencyResidual a N M j : ℂ)‖ ≤
        ‖consDiagTerm a N u j‖ +
          ‖∑ k ∈ Finset.univ.erase j, consOffDiagHolderTerm a N u j k‖ +
          ‖∑ k ∈ Finset.univ.erase j, consOffDiagKernelTerm a N u j k‖ +
          ‖u (midpointNode a N j)‖ * |constConsistencyResidual a N M j| := by
      have h1 := norm_add_le
        (consDiagTerm a N u j +
          ((∑ k ∈ Finset.univ.erase j, consOffDiagHolderTerm a N u j k) +
            (∑ k ∈ Finset.univ.erase j, consOffDiagKernelTerm a N u j k)))
        (u (midpointNode a N j) * (constConsistencyResidual a N M j : ℂ))
      have h2 := norm_add_le (consDiagTerm a N u j)
        ((∑ k ∈ Finset.univ.erase j, consOffDiagHolderTerm a N u j k) +
          (∑ k ∈ Finset.univ.erase j, consOffDiagKernelTerm a N u j k))
      have h3 := norm_add_le
        (∑ k ∈ Finset.univ.erase j, consOffDiagHolderTerm a N u j k)
        (∑ k ∈ Finset.univ.erase j, consOffDiagKernelTerm a N u j k)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h1; linarith
    have hb1 := norm_consDiagTerm_le hmesh hN2 hα0 hα1 hu j
    have hb2 := norm_sum_consOffDiagHolderTerm_le hmesh hN2 hα0 hα1 hu j
    have hb3 := norm_sum_consOffDiagKernelTerm_le hmesh hN2 hα0 hα1 hu j
    have hb4 := mul_le_mul_of_nonneg_left hsj_bound (norm_nonneg (u (midpointNode a N j)))
    have hholder_nonneg : 0 ≤ (meshWidth N) ^ (α : ℝ) * |Real.log (meshWidth N)| * (K : ℝ) := by
      positivity
    have hbnd_nonneg : 0 ≤ ‖u (midpointNode a N j)‖ *
        ((meshWidth N) ^ 2 / ((midpointNode a N j - a) ^ 2 * (b - midpointNode a N j) ^ 2)) := by
      positivity
    calc ‖consDiagTerm a N u j +
            ((∑ k ∈ Finset.univ.erase j, consOffDiagHolderTerm a N u j k) +
              (∑ k ∈ Finset.univ.erase j, consOffDiagKernelTerm a N u j k)) +
            u (midpointNode a N j) * (constConsistencyResidual a N M j : ℂ)‖
        ≤ C₁ * ((meshWidth N) ^ (α : ℝ) * |Real.log (meshWidth N)| * (K : ℝ)) +
            C₂ * (‖u (midpointNode a N j)‖ *
              ((meshWidth N) ^ 2 /
                ((midpointNode a N j - a) ^ 2 * (b - midpointNode a N j) ^ 2))) := by
          simp only [C₁]; linarith
      _ ≤ max C₁ C₂ * ((meshWidth N) ^ (α : ℝ) * |Real.log (meshWidth N)| * (K : ℝ)) +
            max C₁ C₂ * (‖u (midpointNode a N j)‖ *
              ((meshWidth N) ^ 2 /
                ((midpointNode a N j - a) ^ 2 * (b - midpointNode a N j) ^ 2))) :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hholder_nonneg)
            (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hbnd_nonneg)
      _ = max C₁ C₂ * ((meshWidth N) ^ (α : ℝ) * |Real.log (meshWidth N)| * (K : ℝ) +
            ‖u (midpointNode a N j)‖ *
              ((meshWidth N) ^ 2 /
                ((midpointNode a N j - a) ^ 2 * (b - midpointNode a N j) ^ 2))) := by ring
  calc ‖consistencyError a b N M u j‖
      = (Real.pi * ‖consistencyError a b N M u j‖) / Real.pi := by field_simp [Real.pi_ne_zero]
    _ ≤ (max C₁ C₂ * ((meshWidth N) ^ (α : ℝ) * |Real.log (meshWidth N)| * (K : ℝ) +
          ‖u (midpointNode a N j)‖ *
            ((meshWidth N) ^ 2 /
              ((midpointNode a N j - a) ^ 2 * (b - midpointNode a N j) ^ 2)))) / Real.pi :=
        div_le_div_of_nonneg_right hnorm_total Real.pi_pos.le
    _ = C * ((meshWidth N) ^ (α : ℝ) * |Real.log (meshWidth N)| * (K : ℝ) +
          ‖u (midpointNode a N j)‖ *
            ((meshWidth N) ^ 2 /
              ((midpointNode a N j - a) ^ 2 * (b - midpointNode a N j) ^ 2))) := by
        simp only [C]; ring

/-- **Proposition 3.2, Part 2** (, `\eqref{E:consC0alpha}`): when in addition
$u(a) = u(b) = 0$, the consistency error satisfies
$\|c_j^N[u]\| \le C_0 h^\alpha |\log h| K$ with $C_0 > 0$ depending only on $a, b, \alpha$. -/
theorem norm_consistencyError_le_of_vanish_endpoints {a b : ℝ} {α : ℝ≥0} (hab : a < b)
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ C₀ > 0, ∀ {N M : ℕ}, MidpointMesh a b N M → 2 ≤ N →
      ∀ {K : ℝ≥0} {u : ℝ → ℂ}, HolderOnWith K α u (Icc a b) → u a = 0 → u b = 0 → ∀ j : Fin M,
        ‖consistencyError a b N M u j‖ ≤
          C₀ * ((meshWidth N) ^ (α : ℝ) * |Real.log (meshWidth N)| * (K : ℝ)) := by
  obtain ⟨C, hC_pos, hmain⟩ := norm_consistencyError_le hab hα0 hα1
  have hba : 0 < b - a := sub_pos.mpr hab
  have hα_pos : (0 : ℝ) < α := hα0
  set K_bd : ℝ := (2 / (b - a)) ^ (α : ℝ) * (4 / (b - a)) ^ (2 - (α : ℝ)) / Real.log 2
  refine ⟨C * (1 + K_bd), mul_pos hC_pos (by positivity), ?_⟩
  intro N M hmesh hN2 K u hu hua hub j
  have hx := midpointNode_mem_Ioo hmesh j
  have hh : 0 < meshWidth N := meshWidth_pos hmesh.2.1
  have hxa : 0 < midpointNode a N j - a := sub_pos.mpr hx.1
  have hbx : 0 < b - midpointNode a N j := sub_pos.mpr hx.2
  have hxa_ge : meshWidth N / 2 ≤ midpointNode a N j - a := by
    rw [midpointNode_def]; nlinarith [Nat.cast_nonneg (α := ℝ) (j : ℕ)]
  have hbx_ge : meshWidth N / 2 ≤ b - midpointNode a N j := by
    rcases hmesh with ⟨_, _, _, hba_eq⟩
    have hjM : ((j : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast j.isLt
    rw [midpointNode_def]; nlinarith
  have hprod_ge : (b - a) * meshWidth N / 4 ≤
      (midpointNode a N j - a) * (b - midpointNode a N j) := by
    rcases le_total (midpointNode a N j - a) (b - midpointNode a N j) with hle | hge
    · have hbig : (b - a) / 2 ≤ b - midpointNode a N j := by linarith
      nlinarith
    · have hbig : (b - a) / 2 ≤ midpointNode a N j - a := by linarith
      nlinarith
  have hmin_le : min (midpointNode a N j - a) (b - midpointNode a N j) ≤
      (2 / (b - a)) * ((midpointNode a N j - a) * (b - midpointNode a N j)) := by
    rcases le_total (midpointNode a N j - a) (b - midpointNode a N j) with hle | hge
    · rw [min_eq_left hle]
      have hbig : (b - a) / 2 ≤ b - midpointNode a N j := by linarith
      have : (midpointNode a N j - a) * ((b - a) / 2) ≤
          (midpointNode a N j - a) * (b - midpointNode a N j) :=
        mul_le_mul_of_nonneg_left hbig hxa.le
      rw [div_mul_eq_mul_div, le_div_iff₀ hba]; linarith
    · rw [min_eq_right hge]
      have hbig : (b - a) / 2 ≤ midpointNode a N j - a := by linarith
      have : (b - midpointNode a N j) * ((b - a) / 2) ≤
          (midpointNode a N j - a) * (b - midpointNode a N j) := by nlinarith
      rw [div_mul_eq_mul_div, le_div_iff₀ hba]; linarith
  have hu_le_min : ‖u (midpointNode a N j)‖ ≤
      (K : ℝ) * (min (midpointNode a N j - a) (b - midpointNode a N j)) ^ (α : ℝ) := by
    rcases le_total (midpointNode a N j - a) (b - midpointNode a N j) with hle | hge
    · rw [min_eq_left hle]
      have hdist : ‖u (midpointNode a N j) - u a‖ ≤
          (K : ℝ) * |midpointNode a N j - a| ^ (α : ℝ) := by
        simpa [Real.dist_eq, Complex.dist_eq] using
          hu.dist_le (Ioo_subset_Icc_self hx) (left_mem_Icc.mpr hab.le)
      rwa [hua, sub_zero, abs_of_pos hxa] at hdist
    · rw [min_eq_right hge]
      have hdist : ‖u (midpointNode a N j) - u b‖ ≤
          (K : ℝ) * |midpointNode a N j - b| ^ (α : ℝ) := by
        simpa [Real.dist_eq, Complex.dist_eq] using
          hu.dist_le (Ioo_subset_Icc_self hx) (right_mem_Icc.mpr hab.le)
      rw [hub, sub_zero, abs_of_neg (sub_neg.mpr hx.2), neg_sub] at hdist; exact hdist
  have hu_le_prod : ‖u (midpointNode a N j)‖ ≤
      (K : ℝ) * (2 / (b - a)) ^ (α : ℝ) *
        ((midpointNode a N j - a) * (b - midpointNode a N j)) ^ (α : ℝ) := by
    refine hu_le_min.trans ?_
    have hrpow := Real.rpow_le_rpow (lt_min hxa hbx).le hmin_le hα_pos.le
    rw [Real.mul_rpow (by positivity) (by positivity)] at hrpow
    calc (K : ℝ) * (min (midpointNode a N j - a) (b - midpointNode a N j)) ^ (α : ℝ)
        ≤ (K : ℝ) * ((2 / (b - a)) ^ (α : ℝ) *
            ((midpointNode a N j - a) * (b - midpointNode a N j)) ^ (α : ℝ)) :=
          mul_le_mul_of_nonneg_left hrpow K.coe_nonneg
      _ = (K : ℝ) * (2 / (b - a)) ^ (α : ℝ) *
            ((midpointNode a N j - a) * (b - midpointNode a N j)) ^ (α : ℝ) := by ring
  set P := (midpointNode a N j - a) * (b - midpointNode a N j)
  have hP_pos : 0 < P := mul_pos hxa hbx
  have hratio_le : meshWidth N / P ≤ 4 / (b - a) := by
    rw [div_le_div_iff₀ hP_pos hba]; linarith
  have hbd_term : ‖u (midpointNode a N j)‖ *
      ((meshWidth N) ^ 2 / ((midpointNode a N j - a) ^ 2 * (b - midpointNode a N j) ^ 2)) ≤
      K_bd * ((meshWidth N) ^ (α : ℝ) * |Real.log (meshWidth N)| * (K : ℝ)) := by
    have hlog_one := one_le_abs_log_meshWidth_div_log_two hN2
    have hden_eq : (midpointNode a N j - a) ^ 2 * (b - midpointNode a N j) ^ 2 = P ^ 2 := by
      simp only [P]; ring
    rw [hden_eq]
    have hsplit_pow : (meshWidth N) ^ 2 / P ^ 2 =
        ((meshWidth N) ^ (α : ℝ) / P ^ (α : ℝ)) * (meshWidth N / P) ^ (2 - (α : ℝ)) := by
      rw [Real.div_rpow hh.le hP_pos.le, div_mul_div_comm,
        ← Real.rpow_add hh, ← Real.rpow_add hP_pos, add_sub_cancel, Real.rpow_two, Real.rpow_two]
    have hpow2α : (meshWidth N / P) ^ (2 - (α : ℝ)) ≤ (4 / (b - a)) ^ (2 - (α : ℝ)) :=
      Real.rpow_le_rpow (by positivity) hratio_le (by linarith [show (α : ℝ) ≤ 1 from hα1])
    calc ‖u (midpointNode a N j)‖ * ((meshWidth N) ^ 2 / P ^ 2)
        ≤ ((K : ℝ) * (2 / (b - a)) ^ (α : ℝ) * P ^ (α : ℝ)) *
            (((meshWidth N) ^ (α : ℝ) / P ^ (α : ℝ)) * (4 / (b - a)) ^ (2 - (α : ℝ))) := by
          rw [hsplit_pow]
          exact mul_le_mul hu_le_prod
            (mul_le_mul_of_nonneg_left hpow2α (by positivity))
            (by positivity) (by positivity)
      _ = ((2 / (b - a)) ^ (α : ℝ) * (4 / (b - a)) ^ (2 - (α : ℝ))) *
            ((meshWidth N) ^ (α : ℝ) * 1 * (K : ℝ)) := by
          have hP_ne : P ^ (α : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hP_pos _).ne'
          field_simp [hP_ne]
      _ ≤ ((2 / (b - a)) ^ (α : ℝ) * (4 / (b - a)) ^ (2 - (α : ℝ))) *
            ((meshWidth N) ^ (α : ℝ) * (|Real.log (meshWidth N)| / Real.log 2) * (K : ℝ)) := by
          have : 0 ≤ (meshWidth N) ^ (α : ℝ) := Real.rpow_nonneg hh.le _
          gcongr
      _ = K_bd * ((meshWidth N) ^ (α : ℝ) * |Real.log (meshWidth N)| * (K : ℝ)) := by
          simp only [K_bd]; ring
  calc ‖consistencyError a b N M u j‖
      ≤ C * ((meshWidth N) ^ (α : ℝ) * |Real.log (meshWidth N)| * (K : ℝ) +
          ‖u (midpointNode a N j)‖ *
            ((meshWidth N) ^ 2 /
              ((midpointNode a N j - a) ^ 2 * (b - midpointNode a N j) ^ 2))) :=
        hmain hmesh hN2 hu j
    _ ≤ C * ((meshWidth N) ^ (α : ℝ) * |Real.log (meshWidth N)| * (K : ℝ) +
          K_bd * ((meshWidth N) ^ (α : ℝ) * |Real.log (meshWidth N)| * (K : ℝ))) :=
        mul_le_mul_of_nonneg_left (add_le_add_right hbd_term _) hC_pos.le
    _ = C * (1 + K_bd) * ((meshWidth N) ^ (α : ℝ) * |Real.log (meshWidth N)| * (K : ℝ)) := by
        ring

/-- Operator form of the consistency error \eqref{E:cjN}:
$c^N[u] = (R_N A_\Omega - T^N R_N) u$ at every midpoint node $x_j^N$ when $N \ge 1$. -/
theorem consistencyError_eq_finiteHilbertApply_sub_mulVec (a b : ℝ) {N M : ℕ} (hN : 1 ≤ N)
    (u : ℝ → ℂ) (j : Fin M) :
    consistencyError a b N M u j =
      finiteHilbertApply a b u (midpointNode a N j) -
        (discreteHilbertMatrix M).mulVec (gridRestrict a N M u) j := by
  rw [consistencyError_def, finiteHilbertApply_def, mul_sub, ← quadrature_sum_eq_mulVec a hN,
    Finset.mul_sum]
  simp only [gridRestrict_def]

end Papers.arxiv_2303_13693
