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

public import PaperLib.NumericalAnalysis.Quadrature.CompositeMidpoint
public import Papers.arxiv_2303_13693.ApproxSchemes

/-!
# Constant-Density Consistency Residual and Boundary Layer (Section 3.2, Lemma 3.1)

This module formalizes Lemma 3.1 (, Eq. `\eqref{E:const}`) and the boundary-layer
thickness estimate from Section 3.2 of Martin Costabel's
*Convergence of a simple discretization of the finite Hilbert transformation*
(`arXiv:2303.13693v2`):

1. **Single-panel and total constant-density residuals**:
   - `constPanelResidual`: $s_{jk} = \int_{I_k} \frac{dy}{y - x_j} - \frac{h}{x_k - x_j}$
     for $k \ne j$.
   - `constConsistencyResidual`: $s_j = \sum_{k \ne j} s_{jk}$.
   - Antisymmetric cancellation $s_{jk} + s_{jk'} = 0$ for $k + k' = 2j$
     (`constPanelResidual_antisymm`).
   - Peano kernel representation via `Quadrature.midpoint_peano_representation`
     (`constPanelResidual_eq_peano`) and evaluation $s_j = \log\frac{b - x_j}{x_j - a} -
     \sum_{k \ne j} \frac{h}{x_k - x_j}$ (`constConsistencyResidual_eq_log_sub`).
2. **Lemma 3.1 (`lemma_const`) and boundary-layer thickness**:
   - Sharp bound $|s_j| \le \frac{h^2}{8}\left|\frac{1}{(x_j - a)^2} -
     \frac{1}{(b - x_j)^2}\right| = \left|\frac{a + b}{2} - x_j\right|(b - a)
     \left(\frac{h}{2(x_j - a)(b - x_j)}\right)^2$.
   - Boundary-layer localization: if $|s_j| > \varepsilon > 0$, then
     $\min(x_j - a, b - x_j) < h / \sqrt{2\varepsilon}$
     (`boundary_layer_thickness_of_lt_abs_constConsistencyResidual`).

## Main declarations

- `Papers.arxiv_2303_13693.constPanelResidual`,
  `Papers.arxiv_2303_13693.constConsistencyResidual`,
  `Papers.arxiv_2303_13693.constPanelResidual_antisymm`,
  `Papers.arxiv_2303_13693.constPanelResidual_eq_peano`,
  `Papers.arxiv_2303_13693.constConsistencyResidual_eq_log_sub`,
  `Papers.arxiv_2303_13693.lemma_const`,
  `Papers.arxiv_2303_13693.boundary_layer_thickness_of_lt_abs_constConsistencyResidual`.

## Source correspondence

- `Conv1D-v2.tex` (`arXiv:2303.13693v2`), Section 3.2
  (, Lemma 3.1 , Eq. `\eqref{E:const}`):
  `constPanelResidual`, `constConsistencyResidual`, `constPanelResidual_antisymm`,
  `constPanelResidual_eq_peano`, `constConsistencyResidual_eq_log_sub`, `lemma_const`,
  `boundary_layer_thickness_of_lt_abs_constConsistencyResidual`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Real
open MeasureTheory Set Filter Topology PaperLib

namespace Papers.arxiv_2303_13693

/-- Single-panel midpoint quadrature residual
$s_{jk} = \int_{I_k} \frac{dy}{y - x_j} - \frac{h}{x_k - x_j}$ for $k \ne j$. -/
def constPanelResidual (a : ℝ) (N : ℕ) {M : ℕ} (j k : Fin M) : ℝ :=
  (∫ y in (midpointNode a N k - meshWidth N / 2)..(midpointNode a N k + meshWidth N / 2),
    1 / (y - midpointNode a N j)) -
    meshWidth N / (midpointNode a N k - midpointNode a N j)

/-- Unfolding lemma for `constPanelResidual`. -/
theorem constPanelResidual_def (a : ℝ) (N : ℕ) {M : ℕ} (j k : Fin M) :
    constPanelResidual a N j k =
      (∫ y in (midpointNode a N k - meshWidth N / 2)..(midpointNode a N k + meshWidth N / 2),
        1 / (y - midpointNode a N j)) -
        meshWidth N / (midpointNode a N k - midpointNode a N j) :=
  rfl

/-- Consistency residual $s_j = \sum_{k \ne j} s_{jk}$ for the constant density $u \equiv 1$
in Lemma 3.1. -/
def constConsistencyResidual (a : ℝ) (N M : ℕ) (j : Fin M) : ℝ :=
  ∑ k ∈ Finset.univ.erase j, constPanelResidual a N j k

/-- Unfolding lemma for `constConsistencyResidual`. -/
theorem constConsistencyResidual_def (a : ℝ) (N M : ℕ) (j : Fin M) :
    constConsistencyResidual a N M j =
      ∑ k ∈ Finset.univ.erase j, constPanelResidual a N j k :=
  rfl

/-- Antisymmetry $s_{jk} + s_{jk'} = 0$ of the single-panel constant-density residuals when
$k + k' = 2j$. -/
theorem constPanelResidual_antisymm (a : ℝ) (N : ℕ) {M : ℕ} (j k k' : Fin M)
    (hkk' : (k : ℕ) + (k' : ℕ) = 2 * (j : ℕ)) :
    constPanelResidual a N j k + constPanelResidual a N j k' = 0 := by
  have hsum_cast : (k : ℝ) + (k' : ℝ) = 2 * (j : ℝ) := by exact_mod_cast hkk'
  have hnodes : midpointNode a N k + midpointNode a N k' = 2 * midpointNode a N j := by
    simp only [midpointNode_def]; linear_combination meshWidth N * hsum_cast
  have hdiff : midpointNode a N k' - midpointNode a N j =
      -(midpointNode a N k - midpointNode a N j) := by linarith
  have hint : (∫ y in (panelLeft a N k)..(panelRight a N k), 1 / (y - midpointNode a N j)) =
      -(∫ y in (panelLeft a N k')..(panelRight a N k'), 1 / (y - midpointNode a N j)) := by
    have hc := intervalIntegral.integral_comp_sub_left
      (fun t : ℝ ↦ 1 / (t - midpointNode a N j)) (2 * midpointNode a N j)
      (a := panelLeft a N k') (b := panelRight a N k')
    have h1 : 2 * midpointNode a N j - panelRight a N k' = panelLeft a N k := by
      rw [panelLeft_def, panelRight_def]; linarith
    have h2 : 2 * midpointNode a N j - panelLeft a N k' = panelRight a N k := by
      rw [panelLeft_def, panelRight_def]; linarith
    rw [h1, h2] at hc; rw [← hc]
    have hneg : (fun t : ℝ ↦ 1 / (2 * midpointNode a N j - t - midpointNode a N j)) =
        fun t : ℝ ↦ -(1 / (t - midpointNode a N j)) := by
      ext t
      have hsub : 2 * midpointNode a N j - t - midpointNode a N j = -(t - midpointNode a N j) := by
        ring
      rw [hsub, div_neg]
    rw [hneg, intervalIntegral.integral_neg]
  rw [constPanelResidual_def, constPanelResidual_def]
  simp only [← panelLeft_def, ← panelRight_def, hint, hdiff, div_neg]
  ring

/-- Peano kernel representation of the single-panel constant-density residual $s_{jk}$ for
$k \ne j$ and $N \ge 1$. -/
theorem constPanelResidual_eq_peano (a : ℝ) {N M : ℕ} (hN : 1 ≤ N) {j k : Fin M}
    (hkj : k ≠ j) :
    constPanelResidual a N j k =
      ∫ t in (midpointNode a N k - meshWidth N / 2)..(midpointNode a N k + meshWidth N / 2),
        Quadrature.midpointPeanoKernel
          (midpointNode a N k - meshWidth N / 2)
          (midpointNode a N k + meshWidth N / 2) t *
          (2 / (t - midpointNode a N j) ^ 3) := by
  have huv := panelLeft_le_panelRight a hN k
  have hmid : (panelLeft a N k + panelRight a N k) / 2 = midpointNode a N k := by
    rw [panelLeft_def, panelRight_def]; ring
  have hwid := panelRight_sub_panelLeft a N k
  have hne : ∀ t ∈ Icc (panelLeft a N k) (panelRight a N k), t - midpointNode a N j ≠ 0 := by
    intro t ht
    rcases lt_or_gt_of_ne hkj with hlt | hgt
    · exact sub_ne_zero.mpr (lt_of_le_of_lt ht.2 (panel_lt_node_of_lt a hN hlt)).ne
    · exact sub_ne_zero.mpr (lt_of_lt_of_le (node_lt_panel_of_gt a hN hgt) ht.1).ne'
  have hf : ∀ t ∈ Icc (panelLeft a N k) (panelRight a N k),
      HasDerivAt (fun y : ℝ ↦ 1 / (y - midpointNode a N j))
        (-1 / (t - midpointNode a N j) ^ 2) t := by
    intro t ht; have h0 := hne t ht
    convert (hasDerivAt_const t (1 : ℝ)).div ((hasDerivAt_id' t).sub_const _) h0 using 1
    field_simp [h0]; ring
  have hf' : ∀ t ∈ Icc (panelLeft a N k) (panelRight a N k),
      HasDerivAt (fun y : ℝ ↦ -1 / (y - midpointNode a N j) ^ 2)
        (2 / (t - midpointNode a N j) ^ 3) t := by
    intro t ht; have h0 := hne t ht
    have hsq : HasDerivAt (fun y : ℝ ↦ (y - midpointNode a N j) ^ 2)
        (2 * (t - midpointNode a N j)) t := by
      convert ((hasDerivAt_id' t).sub_const _).pow 2 using 1; ring
    convert (hasDerivAt_const t (-1 : ℝ)).div hsq (pow_ne_zero 2 h0) using 1
    field_simp [h0]; ring
  have hint'' : IntervalIntegrable (fun t : ℝ ↦ 2 / (t - midpointNode a N j) ^ 3) volume
      (panelLeft a N k) (panelRight a N k) :=
    (continuousOn_const.div ((continuous_id.sub continuous_const).pow 3).continuousOn
      fun t ht ↦ by
        simp only [Set.uIcc_of_le huv] at ht
        exact pow_ne_zero 3 (hne t ht)).intervalIntegrable
  have hrep := Quadrature.midpoint_peano_representation huv hf hf' hint''
  rw [hmid, hwid, ← div_eq_mul_one_div] at hrep; exact hrep

/-- On a midpoint-aligned mesh, $s_j$ equals $\log\frac{b - x_j}{x_j - a} -
\sum_{k \ne j} \frac{h}{x_k - x_j}$. -/
theorem constConsistencyResidual_eq_log_sub {a b : ℝ} {N M : ℕ}
    (hmesh : MidpointMesh a b N M) (j : Fin M) :
    constConsistencyResidual a N M j =
      Real.log ((b - midpointNode a N j) / (midpointNode a N j - a)) -
        ∑ k ∈ Finset.univ.erase j, meshWidth N / (midpointNode a N k - midpointNode a N j) := by
  have hx := midpointNode_mem_Ioo hmesh j
  have hh : 0 < meshWidth N := meshWidth_pos hmesh.2.1
  rw [constConsistencyResidual_def]; simp_rw [constPanelResidual_def]; rw [Finset.sum_sub_distrib]
  congr 1
  rw [erase_eq_filter_lt_union_filter_gt j, Finset.sum_union (disjoint_filter_lt_filter_gt j)]
  have hleft := sum_filter_Ico_panel_integral a N M
    (f := fun y : ℝ ↦ 1 / (y - midpointNode a N j))
    (fun k : Fin M ↦ (k : ℕ) < (j : ℕ)) (Nat.zero_le _) j.isLt.le
    (fun _ ↦ ⟨fun h ↦ ⟨Nat.zero_le _, h⟩, fun h ↦ h.2⟩) (fun k hk ↦ by
      refine (continuousOn_const.div ((continuous_id.sub continuous_const).continuousOn)
        fun y hy ↦ ?_).intervalIntegrable
      simp only [Set.uIcc_of_le (panelLeft_le_panelRight a hmesh.2.1 k)] at hy
      exact sub_ne_zero.mpr (lt_of_le_of_lt hy.2 (panel_lt_node_of_lt a hmesh.2.1 hk)).ne)
  have hright := sum_filter_Ico_panel_integral a N M
    (f := fun y : ℝ ↦ 1 / (y - midpointNode a N j))
    (fun k : Fin M ↦ (j : ℕ) < (k : ℕ)) j.isLt le_rfl
    (fun k ↦ ⟨fun h ↦ ⟨h, k.isLt⟩, fun h ↦ h.1⟩) (fun k hk ↦ by
      refine (continuousOn_const.div ((continuous_id.sub continuous_const).continuousOn)
        fun y hy ↦ ?_).intervalIntegrable
      simp only [Set.uIcc_of_le (panelLeft_le_panelRight a hmesh.2.1 k)] at hy
      exact sub_ne_zero.mpr (lt_of_lt_of_le (node_lt_panel_of_gt a hmesh.2.1 hk) hy.1).ne')
  rcases hmesh with ⟨_, _, _, hba⟩
  have ha0 : a + ((0 : ℕ) : ℝ) * meshWidth N = a := by simp
  have hxj_l : a + ((j : ℕ) : ℝ) * meshWidth N = midpointNode a N j - meshWidth N / 2 := by
    rw [← panelLeft_eq, panelLeft_def]
  have hxj_r : a + (((j : ℕ) + 1 : ℕ) : ℝ) * meshWidth N =
      midpointNode a N j + meshWidth N / 2 := by
    push_cast; rw [← panelRight_eq, panelRight_def]
  have hbM : a + (M : ℝ) * meshWidth N = b := by linarith
  simp only [← panelLeft_def, ← panelRight_def]
  rw [hleft, hright, ha0, hxj_l, hxj_r, hbM]
  have hx_lt : a < midpointNode a N j := hx.1
  have hx_gt : midpointNode a N j < b := hx.2
  have ha_le_l : a ≤ midpointNode a N j - meshWidth N / 2 := by
    rw [midpointNode_def]; nlinarith [Nat.cast_nonneg (α := ℝ) (j : ℕ)]
  have hr_le_b : midpointNode a N j + meshWidth N / 2 ≤ b := by
    have hjM : ((j : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast j.isLt
    rw [midpointNode_def]; nlinarith
  have hhalf : 0 < meshWidth N / 2 := half_pos hh
  have hxa : 0 < midpointNode a N j - a := sub_pos.mpr hx_lt
  have hbx : 0 < b - midpointNode a N j := sub_pos.mpr hx_gt
  have hI_l : (∫ y in a..(midpointNode a N j - meshWidth N / 2),
      1 / (y - midpointNode a N j)) =
      Real.log (meshWidth N / 2) - Real.log (midpointNode a N j - a) := by
    have hderiv : ∀ y ∈ uIcc a (midpointNode a N j - meshWidth N / 2),
        HasDerivAt (fun t : ℝ ↦ Real.log (midpointNode a N j - t))
          (1 / (y - midpointNode a N j)) y := by
      intro y hy
      simp only [Set.uIcc_of_le ha_le_l, mem_Icc] at hy
      have hxy : 0 < midpointNode a N j - y := by linarith [hy.2]
      convert ((hasDerivAt_id' y).const_sub (midpointNode a N j)).log hxy.ne' using 1
      field_simp [hxy.ne', (show y - midpointNode a N j ≠ 0 by linarith)]
      ring
    have hint : IntervalIntegrable (fun y : ℝ ↦ 1 / (y - midpointNode a N j)) volume
        a (midpointNode a N j - meshWidth N / 2) :=
      (continuousOn_const.div (continuous_id.sub continuous_const).continuousOn
        fun y hy ↦ by
          simp only [Set.uIcc_of_le ha_le_l, mem_Icc] at hy
          change y - midpointNode a N j ≠ 0
          linarith [hy.2]).intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, sub_sub_cancel]
  have hI_r : (∫ y in (midpointNode a N j + meshWidth N / 2)..b,
      1 / (y - midpointNode a N j)) =
      Real.log (b - midpointNode a N j) - Real.log (meshWidth N / 2) := by
    have hderiv : ∀ y ∈ uIcc (midpointNode a N j + meshWidth N / 2) b,
        HasDerivAt (fun t : ℝ ↦ Real.log (t - midpointNode a N j))
          (1 / (y - midpointNode a N j)) y := by
      intro y hy
      simp only [Set.uIcc_of_le hr_le_b, mem_Icc] at hy
      have hyx : 0 < y - midpointNode a N j := by linarith [hy.1]
      convert ((hasDerivAt_id' y).sub_const (midpointNode a N j)).log hyx.ne' using 1
    have hint : IntervalIntegrable (fun y : ℝ ↦ 1 / (y - midpointNode a N j)) volume
        (midpointNode a N j + meshWidth N / 2) b :=
      (continuousOn_const.div (continuous_id.sub continuous_const).continuousOn
        fun y hy ↦ by
          simp only [Set.uIcc_of_le hr_le_b, mem_Icc] at hy
          change y - midpointNode a N j ≠ 0
          linarith [hy.1]).intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, add_sub_cancel_left]
  rw [hI_l, hI_r, Real.log_div hbx.ne' hxa.ne']
  ring

private lemma midpointPeanoKernel_le_sq_div_eight {u v t : ℝ} (huv : u ≤ v) (ht : t ∈ Icc u v) :
    Quadrature.midpointPeanoKernel u v t ≤ (v - u) ^ 2 / 8 := by
  rw [Quadrature.midpointPeanoKernel_def]
  split_ifs with hle
  · have h1 : 0 ≤ t - u := sub_nonneg.mpr ht.1
    have h2 : t - u ≤ (v - u) / 2 := by linarith
    nlinarith [sq_nonneg ((v - u) / 2 - (t - u))]
  · have h1 : 0 ≤ v - t := sub_nonneg.mpr ht.2
    have h2 : v - t ≤ (v - u) / 2 := by linarith
    nlinarith [sq_nonneg ((v - u) / 2 - (v - t))]

private lemma integral_two_div_cube_eq {x u v : ℝ} (huv : u ≤ v) (hne : x ∉ Icc u v) :
    ∫ t in u..v, 2 / (t - x) ^ 3 = 1 / (u - x) ^ 2 - 1 / (v - x) ^ 2 := by
  have hne' : ∀ t ∈ uIcc u v, t - x ≠ 0 := by
    simp only [Set.uIcc_of_le huv]
    exact fun t ht h0 ↦ hne (sub_eq_zero.mp h0 ▸ ht)
  have hderiv : ∀ t ∈ uIcc u v,
      HasDerivAt (fun s : ℝ ↦ -1 / (s - x) ^ 2) (2 / (t - x) ^ 3) t := by
    intro t ht; have h0 := hne' t ht
    have hsq : HasDerivAt (fun s : ℝ ↦ (s - x) ^ 2) (2 * (t - x)) t := by
      convert ((hasDerivAt_id' t).sub_const x).pow 2 using 1; ring
    convert (hasDerivAt_const t (-1 : ℝ)).div hsq (pow_ne_zero 2 h0) using 1
    field_simp [h0]; ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ 2 / (t - x) ^ 3) volume u v :=
    (continuousOn_const.div ((continuous_id.sub continuous_const).pow 3).continuousOn
      fun t ht ↦ pow_ne_zero 3 (hne' t ht)).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; ring

private lemma constPanelResidual_bounds_of_gt (a : ℝ) {N M : ℕ} (hN : 1 ≤ N) {j k : Fin M}
    (hjk : (j : ℕ) < (k : ℕ)) :
    0 ≤ constPanelResidual a N j k ∧
      constPanelResidual a N j k ≤
        (meshWidth N ^ 2 / 8) *
          ∫ t in (panelLeft a N k)..(panelRight a N k), 2 / (t - midpointNode a N j) ^ 3 := by
  have hkj : k ≠ j := Fin.ne_of_val_ne (by omega)
  have huv := panelLeft_le_panelRight a hN k
  have hint_2 : IntervalIntegrable (fun t : ℝ ↦ 2 / (t - midpointNode a N j) ^ 3) volume
      (panelLeft a N k) (panelRight a N k) :=
    (continuousOn_const.div ((continuous_id.sub continuous_const).pow 3).continuousOn
      fun t ht ↦ by
        simp only [Set.uIcc_of_le huv] at ht
        exact pow_ne_zero 3 (sub_ne_zero.mpr
          (lt_of_lt_of_le (node_lt_panel_of_gt a hN hjk) ht.1).ne')).intervalIntegrable
  have hint_peano : IntervalIntegrable
      (fun t : ℝ ↦ Quadrature.midpointPeanoKernel (panelLeft a N k) (panelRight a N k) t *
        (2 / (t - midpointNode a N j) ^ 3)) volume (panelLeft a N k) (panelRight a N k) :=
    hint_2.continuousOn_mul (Quadrature.continuous_midpointPeanoKernel _ _).continuousOn
  rw [constPanelResidual_eq_peano a hN hkj]
  simp only [← panelLeft_def, ← panelRight_def]
  refine ⟨intervalIntegral.integral_nonneg huv fun t ht ↦ ?_, ?_⟩
  · have hpos : 0 < t - midpointNode a N j :=
      sub_pos.mpr (lt_of_lt_of_le (node_lt_panel_of_gt a hN hjk) ht.1)
    exact mul_nonneg (Quadrature.midpointPeanoKernel_nonneg _ _ t)
      (div_nonneg zero_le_two (pow_nonneg hpos.le 3))
  · rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on huv hint_peano (hint_2.const_mul _) fun t ht ↦ ?_
    have hpos : 0 < t - midpointNode a N j :=
      sub_pos.mpr (lt_of_lt_of_le (node_lt_panel_of_gt a hN hjk) ht.1)
    have hK := midpointPeanoKernel_le_sq_div_eight huv ht
    rw [panelRight_sub_panelLeft] at hK
    rw [mul_comm, mul_comm (meshWidth N ^ 2 / 8)]
    exact mul_le_mul_of_nonneg_left hK (div_nonneg zero_le_two (pow_nonneg hpos.le 3))

private lemma constPanelResidual_bounds_of_lt (a : ℝ) {N M : ℕ} (hN : 1 ≤ N) {j k : Fin M}
    (hkj_lt : (k : ℕ) < (j : ℕ)) :
    constPanelResidual a N j k ≤ 0 ∧
      (meshWidth N ^ 2 / 8) *
        (∫ t in (panelLeft a N k)..(panelRight a N k), 2 / (t - midpointNode a N j) ^ 3) ≤
        constPanelResidual a N j k := by
  have hkj : k ≠ j := Fin.ne_of_val_ne (by omega)
  have huv := panelLeft_le_panelRight a hN k
  have hint_2 : IntervalIntegrable (fun t : ℝ ↦ 2 / (t - midpointNode a N j) ^ 3) volume
      (panelLeft a N k) (panelRight a N k) :=
    (continuousOn_const.div ((continuous_id.sub continuous_const).pow 3).continuousOn
      fun t ht ↦ by
        simp only [Set.uIcc_of_le huv] at ht
        exact pow_ne_zero 3 (sub_ne_zero.mpr
          (lt_of_le_of_lt ht.2 (panel_lt_node_of_lt a hN hkj_lt)).ne)).intervalIntegrable
  have hint_peano : IntervalIntegrable
      (fun t : ℝ ↦ Quadrature.midpointPeanoKernel (panelLeft a N k) (panelRight a N k) t *
        (2 / (t - midpointNode a N j) ^ 3)) volume (panelLeft a N k) (panelRight a N k) :=
    hint_2.continuousOn_mul (Quadrature.continuous_midpointPeanoKernel _ _).continuousOn
  rw [constPanelResidual_eq_peano a hN hkj]
  simp only [← panelLeft_def, ← panelRight_def]
  have hneg_int : 0 ≤ -(∫ t in (panelLeft a N k)..(panelRight a N k),
      Quadrature.midpointPeanoKernel (panelLeft a N k) (panelRight a N k) t *
        (2 / (t - midpointNode a N j) ^ 3)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_nonneg huv fun t ht ↦ ?_
    have hneg : t - midpointNode a N j < 0 :=
      sub_neg.mpr (lt_of_le_of_lt ht.2 (panel_lt_node_of_lt a hN hkj_lt))
    have hle0 : Quadrature.midpointPeanoKernel (panelLeft a N k) (panelRight a N k) t *
        (2 / (t - midpointNode a N j) ^ 3) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (Quadrature.midpointPeanoKernel_nonneg _ _ t)
        (div_nonpos_of_nonneg_of_nonpos zero_le_two (Odd.pow_nonpos (by decide : Odd 3) hneg.le))
    linarith
  refine ⟨by linarith, ?_⟩
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on huv (hint_2.const_mul _) hint_peano fun t ht ↦ ?_
  have hneg : t - midpointNode a N j < 0 :=
    sub_neg.mpr (lt_of_le_of_lt ht.2 (panel_lt_node_of_lt a hN hkj_lt))
  have hK := midpointPeanoKernel_le_sq_div_eight huv ht
  rw [panelRight_sub_panelLeft] at hK
  rw [mul_comm (meshWidth N ^ 2 / 8), mul_comm (Quadrature.midpointPeanoKernel _ _ t)]
  exact mul_le_mul_of_nonpos_left hK
    (div_nonpos_of_nonneg_of_nonpos zero_le_two (Odd.pow_nonpos (by decide : Odd 3) hneg.le))

private lemma sum_symm_constPanelResidual_eq_zero (a : ℝ) (N : ℕ) {M : ℕ} (j : Fin M)
    (p : Fin M → Prop) [DecidablePred p]
    (hp_ne : ∀ k : Fin M, p k → k ≠ j)
    (hp_lt : ∀ k : Fin M, p k → 2 * (j : ℕ) - (k : ℕ) < M)
    (hp_refl : ∀ (k : Fin M) (hk : p k), p ⟨2 * (j : ℕ) - (k : ℕ), hp_lt k hk⟩)
    (hp_sum : ∀ k : Fin M, p k → (k : ℕ) ≤ 2 * (j : ℕ)) :
    ∑ k ∈ Finset.univ.filter p, constPanelResidual a N j k = 0 := by
  refine Finset.sum_involution
    (fun k (hk : k ∈ Finset.univ.filter p) ↦
      (⟨2 * (j : ℕ) - (k : ℕ), hp_lt k (Finset.mem_filter.mp hk).2⟩ : Fin M))
    ?_ ?_ ?_ ?_
  · intro k hk
    have hpk := (Finset.mem_filter.mp hk).2; have hle := hp_sum k hpk
    exact constPanelResidual_antisymm a N j k _ (by simp; omega)
  · intro k hk _ heq
    have hpk := (Finset.mem_filter.mp hk).2
    have hne := hp_ne k hpk; have hle := hp_sum k hpk
    have hval := congrArg Fin.val heq; simp only at hval
    exact hne (Fin.ext (by omega))
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hp_refl k (Finset.mem_filter.mp hk).2
  · intro k hk
    have hle := hp_sum k (Finset.mem_filter.mp hk).2
    ext; simp; omega

/-- **Lemma 3.1** (, `\eqref{E:const}`): on a midpoint-aligned mesh, the
constant-density consistency residual $s_j$ satisfies the sharp bound
$|s_j| \le \frac{h^2}{8}\left|\frac{1}{(x_j - a)^2} - \frac{1}{(b - x_j)^2}\right| =
\left|\frac{a + b}{2} - x_j\right|(b - a)\left(\frac{h}{2(x_j - a)(b - x_j)}\right)^2$. -/
theorem lemma_const {a b : ℝ} {N M : ℕ} (hmesh : MidpointMesh a b N M) (j : Fin M) :
    |constConsistencyResidual a N M j| ≤
      (meshWidth N ^ 2 / 8) *
        |1 / (midpointNode a N j - a) ^ 2 - 1 / (b - midpointNode a N j) ^ 2| ∧
      (meshWidth N ^ 2 / 8) *
        |1 / (midpointNode a N j - a) ^ 2 - 1 / (b - midpointNode a N j) ^ 2| =
        |(a + b) / 2 - midpointNode a N j| * (b - a) *
          (meshWidth N / (2 * (midpointNode a N j - a) * (b - midpointNode a N j))) ^ 2 := by
  have hx := midpointNode_mem_Ioo hmesh j
  have hxa : 0 < midpointNode a N j - a := sub_pos.mpr hx.1
  have hbx : 0 < b - midpointNode a N j := sub_pos.mpr hx.2
  have hh : 0 < meshWidth N := meshWidth_pos hmesh.2.1
  have h_alg : (meshWidth N ^ 2 / 8) *
      |1 / (midpointNode a N j - a) ^ 2 - 1 / (b - midpointNode a N j) ^ 2| =
      |(a + b) / 2 - midpointNode a N j| * (b - a) *
        (meshWidth N / (2 * (midpointNode a N j - a) * (b - midpointNode a N j))) ^ 2 := by
    have hdiff_id : 1 / (midpointNode a N j - a) ^ 2 - 1 / (b - midpointNode a N j) ^ 2 =
        (2 * (b - a) * ((a + b) / 2 - midpointNode a N j)) /
          ((midpointNode a N j - a) ^ 2 * (b - midpointNode a N j) ^ 2) := by
      field_simp [hxa.ne', hbx.ne']; ring
    rw [hdiff_id, abs_div, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2),
      abs_of_pos (sub_pos.mpr hmesh.1),
      abs_of_pos (by positivity : 0 < (midpointNode a N j - a) ^ 2 * (b - midpointNode a N j) ^ 2)]
    field_simp [hxa.ne', hbx.ne']; ring
  refine ⟨?_, h_alg⟩
  rw [constConsistencyResidual_def]
  by_cases hjM : 2 * (j : ℕ) < M
  · have hsplit : Finset.univ.erase j =
        Finset.univ.filter (fun k : Fin M ↦ k ≠ j ∧ (k : ℕ) ≤ 2 * (j : ℕ)) ∪
          Finset.univ.filter (fun k : Fin M ↦ 2 * (j : ℕ) < (k : ℕ)) := by
      ext k; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_filter, true_and]; omega
    have hdisj : Disjoint
        (Finset.univ.filter (fun k : Fin M ↦ k ≠ j ∧ (k : ℕ) ≤ 2 * (j : ℕ)))
        (Finset.univ.filter (fun k : Fin M ↦ 2 * (j : ℕ) < (k : ℕ))) := by
      rw [Finset.disjoint_filter]; intro k _ h1 h2; omega
    have hsym_zero := sum_symm_constPanelResidual_eq_zero a N j
      (fun k : Fin M ↦ k ≠ j ∧ (k : ℕ) ≤ 2 * (j : ℕ)) (fun _ h ↦ h.1)
      (fun k h ↦ by omega)
      (fun k h ↦ ⟨fun heq ↦ h.1 (Fin.ext (by
        have := congrArg Fin.val heq; simp at this; omega)), by simp⟩)
      (fun _ h ↦ h.2)
    rw [hsplit, Finset.sum_union hdisj, hsym_zero, zero_add]
    have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ 2 * (j : ℕ) < (k : ℕ)),
        constPanelResidual a N j k :=
      Finset.sum_nonneg fun k hk ↦
        (constPanelResidual_bounds_of_gt a hmesh.2.1
          (by have := (Finset.mem_filter.mp hk).2; omega)).1
    have hsum_le : (∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ 2 * (j : ℕ) < (k : ℕ)),
        constPanelResidual a N j k) ≤
        (meshWidth N ^ 2 / 8) *
          (1 / (midpointNode a N j - a) ^ 2 - 1 / (b - midpointNode a N j) ^ 2) := by
      refine (Finset.sum_le_sum fun k hk ↦
        (constPanelResidual_bounds_of_gt a hmesh.2.1
          (by have := (Finset.mem_filter.mp hk).2; omega)).2).trans_eq ?_
      rw [← Finset.mul_sum]; congr 1
      have hsum_ico := sum_filter_Ico_panel_integral a N M
        (f := fun t : ℝ ↦ 2 / (t - midpointNode a N j) ^ 3)
        (fun k : Fin M ↦ 2 * (j : ℕ) < (k : ℕ))
        (k₁ := 2 * (j : ℕ) + 1) (k₂ := M) (by omega) le_rfl
        (fun k ↦ ⟨fun h ↦ ⟨by omega, k.isLt⟩, fun h ↦ by have := h.1; omega⟩) (fun k hk ↦ by
          refine (continuousOn_const.div ((continuous_id.sub continuous_const).pow 3).continuousOn
            fun t ht ↦ ?_).intervalIntegrable
          simp only [Set.uIcc_of_le (panelLeft_le_panelRight a hmesh.2.1 k)] at ht
          exact pow_ne_zero 3 (sub_ne_zero.mpr
            (lt_of_lt_of_le (node_lt_panel_of_gt a hmesh.2.1 (by omega)) ht.1).ne'))
      rcases hmesh with ⟨_, _, _, hba⟩
      have hu_eq : a + ((2 * (j : ℕ) + 1 : ℕ) : ℝ) * meshWidth N =
          2 * midpointNode a N j - a := by push_cast; rw [midpointNode_def]; ring
      have hv_eq : a + (M : ℝ) * meshWidth N = b := by linarith
      have huv_le : 2 * midpointNode a N j - a ≤ b := by
        have h1 : 2 * (j : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast (by omega : 2 * (j : ℕ) + 1 ≤ M)
        rw [midpointNode_def]; nlinarith
      rw [hsum_ico, hu_eq, hv_eq,
        integral_two_div_cube_eq huv_le (fun hmem ↦ by linarith [hmem.1])]
      have hsym_sq : (2 * midpointNode a N j - a - midpointNode a N j) ^ 2 =
          (midpointNode a N j - a) ^ 2 := by ring
      have hsym_sq2 : (b - midpointNode a N j) ^ 2 = (midpointNode a N j - b) ^ 2 := by ring
      rw [hsym_sq, hsym_sq2]
    rw [abs_of_nonneg hsum_nonneg]
    exact hsum_le.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
  · have hsplit : Finset.univ.erase j =
        Finset.univ.filter (fun k : Fin M ↦ (k : ℕ) + M ≤ 2 * (j : ℕ)) ∪
          Finset.univ.filter (fun k : Fin M ↦ k ≠ j ∧ 2 * (j : ℕ) < (k : ℕ) + M) := by
      ext k; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_filter, true_and]; omega
    have hdisj : Disjoint
        (Finset.univ.filter (fun k : Fin M ↦ (k : ℕ) + M ≤ 2 * (j : ℕ)))
        (Finset.univ.filter (fun k : Fin M ↦ k ≠ j ∧ 2 * (j : ℕ) < (k : ℕ) + M)) := by
      rw [Finset.disjoint_filter]; intro k _ h1 h2; omega
    have hsym_zero := sum_symm_constPanelResidual_eq_zero a N j
      (fun k : Fin M ↦ k ≠ j ∧ 2 * (j : ℕ) < (k : ℕ) + M) (fun _ h ↦ h.1)
      (fun k h ↦ by omega)
      (fun k h ↦ ⟨fun heq ↦ h.1 (Fin.ext (by
        have := congrArg Fin.val heq; simp at this; omega)), by have := k.isLt; simp; omega⟩)
      (fun k _ ↦ by have := k.isLt; omega)
    rw [hsplit, Finset.sum_union hdisj, hsym_zero, add_zero]
    have hsum_nonpos : (∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ (k : ℕ) + M ≤ 2 * (j : ℕ)),
        constPanelResidual a N j k) ≤ 0 :=
      Finset.sum_nonpos fun k hk ↦
        (constPanelResidual_bounds_of_lt a hmesh.2.1
          (by have := (Finset.mem_filter.mp hk).2; have := k.isLt; omega)).1
    have hsum_ge : (meshWidth N ^ 2 / 8) *
        (1 / (midpointNode a N j - a) ^ 2 - 1 / (b - midpointNode a N j) ^ 2) ≤
        ∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ (k : ℕ) + M ≤ 2 * (j : ℕ)),
          constPanelResidual a N j k := by
      refine le_trans ?_ (Finset.sum_le_sum fun k hk ↦
        (constPanelResidual_bounds_of_lt a hmesh.2.1
          (by have := (Finset.mem_filter.mp hk).2; have := k.isLt; omega)).2)
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (by positivity)
      have hsum_ico := sum_filter_Ico_panel_integral a N M
        (f := fun t : ℝ ↦ 2 / (t - midpointNode a N j) ^ 3)
        (fun k : Fin M ↦ (k : ℕ) + M ≤ 2 * (j : ℕ))
        (k₁ := 0) (k₂ := 2 * (j : ℕ) + 1 - M) (Nat.zero_le _) (by have := j.isLt; omega)
        (fun k ↦ ⟨fun h ↦ ⟨Nat.zero_le _, by omega⟩, fun h ↦ by have := h.2; omega⟩) (fun k hk ↦ by
          refine (continuousOn_const.div ((continuous_id.sub continuous_const).pow 3).continuousOn
            fun t ht ↦ ?_).intervalIntegrable
          simp only [Set.uIcc_of_le (panelLeft_le_panelRight a hmesh.2.1 k)] at ht
          have hlt : t < midpointNode a N j :=
            lt_of_le_of_lt ht.2 (panel_lt_node_of_lt a hmesh.2.1 (by have := k.isLt; omega))
          exact pow_ne_zero 3 (sub_ne_zero.mpr hlt.ne))
      rcases hmesh with ⟨_, _, _, hba⟩
      have hu_eq : a + ((0 : ℕ) : ℝ) * meshWidth N = a := by simp
      have hv_eq : a + ((2 * (j : ℕ) + 1 - M : ℕ) : ℝ) * meshWidth N =
          2 * midpointNode a N j - b := by
        have hcast : ((2 * (j : ℕ) + 1 - M : ℕ) : ℝ) = 2 * (j : ℝ) + 1 - (M : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul]; norm_num
        rw [hcast, midpointNode_def]; linarith
      have huv_le : a ≤ 2 * midpointNode a N j - b := by
        have h1 : (M : ℝ) ≤ 2 * (j : ℝ) + 1 := by exact_mod_cast (by omega : M ≤ 2 * (j : ℕ) + 1)
        rw [midpointNode_def]; nlinarith
      rw [hsum_ico, hu_eq, hv_eq,
        integral_two_div_cube_eq huv_le (fun hmem ↦ by linarith [hmem.2])]
      have hsym_sq : (2 * midpointNode a N j - b - midpointNode a N j) ^ 2 =
          (b - midpointNode a N j) ^ 2 := by ring
      have hsym_sq2 : (a - midpointNode a N j) ^ 2 = (midpointNode a N j - a) ^ 2 := by ring
      rw [hsym_sq, hsym_sq2]
    rw [abs_of_nonpos hsum_nonpos]
    have hneg_le : -(∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ (k : ℕ) + M ≤ 2 * (j : ℕ)),
        constPanelResidual a N j k) ≤
        (meshWidth N ^ 2 / 8) *
          (-(1 / (midpointNode a N j - a) ^ 2 - 1 / (b - midpointNode a N j) ^ 2)) := by
      linarith
    exact hneg_le.trans (mul_le_mul_of_nonneg_left (neg_le_abs _) (by positivity))

/-- Boundary-layer thickness bound (Section 3.2): if $\varepsilon > 0$ and $|s_j| > \varepsilon$,
then $\min(x_j - a, b - x_j) < h / \sqrt{2\varepsilon}$. -/
theorem boundary_layer_thickness_of_lt_abs_constConsistencyResidual {a b ε : ℝ} {N M : ℕ}
    (hmesh : MidpointMesh a b N M) (j : Fin M) (hε : 0 < ε)
    (hs : ε < |constConsistencyResidual a N M j|) :
    min (midpointNode a N j - a) (b - midpointNode a N j) <
      meshWidth N / Real.sqrt (2 * ε) := by
  have hx := midpointNode_mem_Ioo hmesh j
  have hxa : 0 < midpointNode a N j - a := sub_pos.mpr hx.1
  have hbx : 0 < b - midpointNode a N j := sub_pos.mpr hx.2
  have hh : 0 < meshWidth N := meshWidth_pos hmesh.2.1
  set d := min (midpointNode a N j - a) (b - midpointNode a N j)
  have hd : 0 < d := lt_min hxa hbx
  have hda : d ≤ midpointNode a N j - a := min_le_left _ _
  have hdb : d ≤ b - midpointNode a N j := min_le_right _ _
  have habs_diff : |1 / (midpointNode a N j - a) ^ 2 - 1 / (b - midpointNode a N j) ^ 2| <
      1 / d ^ 2 := by
    rw [abs_lt]
    constructor
    · have h1 : 1 / (b - midpointNode a N j) ^ 2 ≤ 1 / d ^ 2 :=
        one_div_le_one_div_of_le (sq_pos_of_pos hd) (sq_le_sq.mpr (by
          rw [abs_of_pos hd, abs_of_pos hbx]; exact hdb))
      have h2 : 0 < 1 / (midpointNode a N j - a) ^ 2 := by positivity
      linarith
    · have h1 : 1 / (midpointNode a N j - a) ^ 2 ≤ 1 / d ^ 2 :=
        one_div_le_one_div_of_le (sq_pos_of_pos hd) (sq_le_sq.mpr (by
          rw [abs_of_pos hd, abs_of_pos hxa]; exact hda))
      have h2 : 0 < 1 / (b - midpointNode a N j) ^ 2 := by positivity
      linarith
  have hlt1 : ε < (meshWidth N ^ 2 / 8) * (1 / d ^ 2) :=
    lt_of_lt_of_le (lt_of_lt_of_le hs (lemma_const hmesh j).1)
      (mul_le_mul_of_nonneg_left habs_diff.le (by positivity))
  have hlt2 : (meshWidth N ^ 2 / 8) * (1 / d ^ 2) < meshWidth N ^ 2 / (2 * d ^ 2) := by
    have : 0 < meshWidth N ^ 2 / d ^ 2 := by positivity
    have h_eq1 : (meshWidth N ^ 2 / 8) * (1 / d ^ 2) = (1 / 8) * (meshWidth N ^ 2 / d ^ 2) := by
      ring
    have h_eq2 : meshWidth N ^ 2 / (2 * d ^ 2) = (1 / 2) * (meshWidth N ^ 2 / d ^ 2) := by ring
    linarith [h_eq1, h_eq2]
  have hlt3 : ε < meshWidth N ^ 2 / (2 * d ^ 2) := hlt1.trans hlt2
  have hsq_lt : d ^ 2 < (meshWidth N / Real.sqrt (2 * ε)) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * ε), lt_div_iff₀ (by positivity)]
    rw [lt_div_iff₀ (by positivity : 0 < 2 * d ^ 2)] at hlt3
    linarith
  have hsqrt_pos : 0 < meshWidth N / Real.sqrt (2 * ε) := by positivity
  by_contra! hge
  have : (meshWidth N / Real.sqrt (2 * ε)) ^ 2 ≤ d ^ 2 := by nlinarith
  linarith

end Papers.arxiv_2303_13693
