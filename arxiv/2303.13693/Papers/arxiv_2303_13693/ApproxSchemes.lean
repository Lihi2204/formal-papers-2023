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

public import Papers.arxiv_2303_13693.Defs

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Panel Geometry, Principal Value Splitting, and Discrete Schemes (Section 3.1)

This module formalizes Section 3.1 (, Eqs. `\eqref{E:abmesh}`–`\eqref{E:Col}`)
together with the regularized Cauchy principal value splitting for Hölder continuous functions
from Martin Costabel's *Convergence of a simple discretization of the finite Hilbert
transformation* (`arXiv:2303.13693v2`):

1. **Midpoint panel geometry and summation helpers**:
   `panelLeft`, `panelRight`, `panel_Icc_subset_Icc`, `sum_filter_Ico_panel_integral`, and
   `erase_eq_filter_lt_union_filter_gt`.
2. **Regularized Cauchy principal value representation**:
   - Vanishing of the symmetric Cauchy principal value on a single panel $I_j$
     (`cauchyPV_symm_panel_eq_zero`, `cauchyPV_panelIndicator_self_eq_zero`).
   - Decomposition of $\mathrm{p.v.}\int_a^b \frac{u(y)}{y - x}\,dy$ for $u \in C^\alpha([a, b])$
     ($0 < \alpha \le 1$) into a regularized Lebesgue integral plus $u(x)\log\frac{b - x}{x - a}$
     (`cauchyPV_holder_eq`, `cauchyPV_const_eq`).
3. **Equivalence of Nyström and piecewise constant collocation schemes**:
   - Evaluation of $u^N = \sum_j U_j \chi_j$ at $x_m$ (`piecewiseConstApprox_midpointNode`).
   - Simple pole residue and punctured limit of the Nyström interpolant `\eqref{E:Ny}` at the
     midpoint node $x_m$ (`midpointNode_sub_mul_nystromInterpolant`,
     `tendsto_nystromInterpolant_pole_residue`, `tendsto_nystromInterpolant_sub_pole`), together
     with the equivalence of the punctured Nyström nodal evaluation and punctured nodal limit to
     the discrete delta–delta linear system `\eqref{E:DDA1D}` (`nystromInterpolant_node_eq_iff`,
     `tendsto_nystromInterpolant_sub_pole_eq_iff`).
   - Equivalence of one-point midpoint quadrature of the piecewise constant collocation scheme
     `\eqref{E:Col}` to `\eqref{E:DDA1D}` (`collocation_quadrature_eq_system`).

## Main declarations

- `Papers.arxiv_2303_13693.panelLeft`, `Papers.arxiv_2303_13693.panelRight`,
  `Papers.arxiv_2303_13693.panel_Icc_subset_Icc`,
  `Papers.arxiv_2303_13693.sum_filter_Ico_panel_integral`,
  `Papers.arxiv_2303_13693.erase_eq_filter_lt_union_filter_gt`.
- `Papers.arxiv_2303_13693.cauchyPV_symm_panel_eq_zero`,
  `Papers.arxiv_2303_13693.cauchyPV_panelIndicator_self_eq_zero`,
  `Papers.arxiv_2303_13693.cauchyPV_holder_eq`,
  `Papers.arxiv_2303_13693.cauchyPV_const_eq`.
- `Papers.arxiv_2303_13693.piecewiseConstApprox_midpointNode`,
  `Papers.arxiv_2303_13693.quadrature_sum_eq_mulVec`,
  `Papers.arxiv_2303_13693.midpointNode_sub_mul_nystromInterpolant`,
  `Papers.arxiv_2303_13693.tendsto_nystromInterpolant_pole_residue`,
  `Papers.arxiv_2303_13693.tendsto_nystromInterpolant_sub_pole`,
  `Papers.arxiv_2303_13693.nystromInterpolant_node_eq_iff`,
  `Papers.arxiv_2303_13693.tendsto_nystromInterpolant_sub_pole_eq_iff`,
  `Papers.arxiv_2303_13693.collocation_quadrature_eq_system`.

## Source correspondence

- `Conv1D-v2.tex` (`arXiv:2303.13693v2`), Section 3.1
  (, Eqs. `\eqref{E:abmesh}`–`\eqref{E:Col}`):
  `cauchyPV_symm_panel_eq_zero`, `cauchyPV_panelIndicator_self_eq_zero`, `cauchyPV_holder_eq`,
  `cauchyPV_const_eq`, `piecewiseConstApprox_midpointNode`, `quadrature_sum_eq_mulVec`,
  `midpointNode_sub_mul_nystromInterpolant`, `tendsto_nystromInterpolant_pole_residue`,
  `tendsto_nystromInterpolant_sub_pole`, `nystromInterpolant_node_eq_iff`,
  `tendsto_nystromInterpolant_sub_pole_eq_iff`, `collocation_quadrature_eq_system`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Real
open MeasureTheory Set Filter Topology

namespace Papers.arxiv_2303_13693

/-! ### 1. Panel Geometry and Integrability Helpers -/

/-- Left endpoint $x_k^N - h/2$ of the $k$-th midpoint panel $I_{k+1}$. -/
def panelLeft (a : ℝ) (N : ℕ) {M : ℕ} (k : Fin M) : ℝ :=
  midpointNode a N k - meshWidth N / 2

/-- Unfolding lemma for `panelLeft`. -/
theorem panelLeft_def (a : ℝ) (N : ℕ) {M : ℕ} (k : Fin M) :
    panelLeft a N k = midpointNode a N k - meshWidth N / 2 :=
  rfl

/-- Right endpoint $x_k^N + h/2$ of the $k$-th midpoint panel $I_{k+1}$. -/
def panelRight (a : ℝ) (N : ℕ) {M : ℕ} (k : Fin M) : ℝ :=
  midpointNode a N k + meshWidth N / 2

/-- Unfolding lemma for `panelRight`. -/
theorem panelRight_def (a : ℝ) (N : ℕ) {M : ℕ} (k : Fin M) :
    panelRight a N k = midpointNode a N k + meshWidth N / 2 :=
  rfl

theorem panelLeft_eq (a : ℝ) (N : ℕ) {M : ℕ} (k : Fin M) :
    panelLeft a N k = a + (k : ℝ) * meshWidth N := by
  rw [panelLeft, midpointNode_def]; ring

theorem panelRight_eq (a : ℝ) (N : ℕ) {M : ℕ} (k : Fin M) :
    panelRight a N k = a + ((k : ℝ) + 1) * meshWidth N := by
  rw [panelRight, midpointNode_def]; ring

theorem panelRight_sub_panelLeft (a : ℝ) (N : ℕ) {M : ℕ} (k : Fin M) :
    panelRight a N k - panelLeft a N k = meshWidth N := by
  rw [panelRight, panelLeft]; ring

theorem panelLeft_le_panelRight (a : ℝ) {N M : ℕ} (hN : 1 ≤ N) (k : Fin M) :
    panelLeft a N k ≤ panelRight a N k := by
  have hh := meshWidth_pos hN
  rw [panelLeft, panelRight]; linarith

theorem midpointNode_sub_midpointNode (a : ℝ) (N : ℕ) {M : ℕ} (k j : Fin M) :
    midpointNode a N k - midpointNode a N j = ((k : ℝ) - (j : ℝ)) * meshWidth N := by
  rw [midpointNode_def, midpointNode_def]; ring

/-- Every panel $I_{k+1}$ of a midpoint-aligned mesh lies inside $[a, b]$. -/
theorem panel_Icc_subset_Icc {a b : ℝ} {N M : ℕ} (hmesh : MidpointMesh a b N M) (k : Fin M) :
    Icc (panelLeft a N k) (panelRight a N k) ⊆ Icc a b := by
  rcases hmesh with ⟨_, hN, _, hba⟩
  have hh := meshWidth_pos hN
  rw [panelLeft_eq, panelRight_eq]
  refine Icc_subset_Icc (by nlinarith [Nat.cast_nonneg (α := ℝ) (k : ℕ)]) ?_
  have hkM : ((k : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast k.isLt
  have hmul : ((k : ℝ) + 1) * meshWidth N ≤ (M : ℝ) * meshWidth N :=
    mul_le_mul_of_nonneg_right hkM hh.le
  linarith

theorem panel_le_of_lt (a : ℝ) {N M : ℕ} (hN : 1 ≤ N) {k j : Fin M} (hkj : k < j) :
    panelRight a N k ≤ panelLeft a N j := by
  have hh := meshWidth_pos hN
  have hle : ((k : ℝ) + 1) ≤ (j : ℝ) := by exact_mod_cast hkj
  rw [panelRight_eq, panelLeft_eq]; nlinarith

theorem panel_lt_node_of_lt (a : ℝ) {N M : ℕ} (hN : 1 ≤ N) {k j : Fin M} (hkj : k < j) :
    panelRight a N k < midpointNode a N j := by
  have hh := meshWidth_pos hN
  have hle := panel_le_of_lt a hN hkj
  rw [panelLeft] at hle; linarith

theorem node_lt_panel_of_gt (a : ℝ) {N M : ℕ} (hN : 1 ≤ N) {k j : Fin M} (hjk : j < k) :
    midpointNode a N j < panelLeft a N k := by
  have hh := meshWidth_pos hN
  have hle := panel_le_of_lt a hN hjk
  rw [panelRight] at hle; linarith

/-- Partition of `Finset.univ.erase j` into indices strictly below and strictly above `j`. -/
theorem erase_eq_filter_lt_union_filter_gt {M : ℕ} (j : Fin M) :
    Finset.univ.erase j =
      Finset.univ.filter (fun k : Fin M ↦ (k : ℕ) < (j : ℕ)) ∪
        Finset.univ.filter (fun k : Fin M ↦ (j : ℕ) < (k : ℕ)) := by
  ext k
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
    Finset.mem_filter, true_and]
  omega

/-- Disjointness of the lower and upper index filters in `erase_eq_filter_lt_union_filter_gt`. -/
theorem disjoint_filter_lt_filter_gt {M : ℕ} (j : Fin M) :
    Disjoint (Finset.univ.filter (fun k : Fin M ↦ (k : ℕ) < (j : ℕ)))
      (Finset.univ.filter (fun k : Fin M ↦ (j : ℕ) < (k : ℕ))) := by
  rw [Finset.disjoint_filter]
  intro k _ h1 h2
  omega

private lemma sum_Ico_panel_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (N : ℕ) {f : ℝ → E} {k₁ k₂ : ℕ} (hk₁₂ : k₁ ≤ k₂)
    (hint : ∀ k, k₁ ≤ k → k < k₂ →
      IntervalIntegrable f volume (a + (k : ℝ) * meshWidth N)
        (a + ((k : ℝ) + 1) * meshWidth N)) :
    (∑ k ∈ Finset.Ico k₁ k₂,
      ∫ y in (a + (k : ℝ) * meshWidth N)..(a + ((k : ℝ) + 1) * meshWidth N), f y) =
      ∫ y in (a + (k₁ : ℝ) * meshWidth N)..(a + (k₂ : ℝ) * meshWidth N), f y := by
  let x : ℕ → ℝ := fun m ↦ a + ((k₁ + m : ℕ) : ℝ) * meshWidth N
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := x)
    (n := k₂ - k₁) fun m hm ↦ by
      have hx_eq : x (m + 1) = a + (((k₁ + m : ℕ) : ℝ) + 1) * meshWidth N := by
        simp only [x]; push_cast; ring
      rw [hx_eq]; exact hint (k₁ + m) (Nat.le_add_right k₁ m) (by omega)
  have hx0 : x 0 = a + (k₁ : ℝ) * meshWidth N := by simp [x]
  have hxn : x (k₂ - k₁) = a + (k₂ : ℝ) * meshWidth N := by
    simp only [x, Nat.add_sub_of_le hk₁₂]
  rw [hx0, hxn] at hsum; rw [← hsum]
  refine Finset.sum_nbij (fun k : ℕ ↦ k - k₁) ?_ ?_ ?_ ?_
  · intro k hk; rcases Finset.mem_Ico.mp hk with ⟨h1, h2⟩; exact Finset.mem_range.mpr (by omega)
  · intro a₁ ha₁ a₂ ha₂ h
    have := (Finset.mem_Ico.mp ha₁).1; have := (Finset.mem_Ico.mp ha₂).1
    dsimp only at h; omega
  · intro m hm
    refine ⟨k₁ + m, Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hm; omega⟩, ?_⟩
    dsimp only; omega
  · intro k hk
    have hk1 : k₁ ≤ k := (Finset.mem_Ico.mp hk).1
    have hx_eq : x (k - k₁ + 1) = a + (((k₁ + (k - k₁) : ℕ) : ℝ) + 1) * meshWidth N := by
      simp only [x]; push_cast; ring
    simp only [x, hx_eq, Nat.add_sub_of_le hk1]

/-- Assemble panel integrals over a contiguous index range `[k₁, k₂)` into a single interval
integral. -/
theorem sum_filter_Ico_panel_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (N M : ℕ) {f : ℝ → E} (p : Fin M → Prop) [DecidablePred p]
    {k₁ k₂ : ℕ} (hk₁₂ : k₁ ≤ k₂) (hk₂ : k₂ ≤ M)
    (hp : ∀ k : Fin M, p k ↔ k₁ ≤ (k : ℕ) ∧ (k : ℕ) < k₂)
    (hint : ∀ k : Fin M, p k → IntervalIntegrable f volume (panelLeft a N k) (panelRight a N k)) :
    (∑ k ∈ Finset.univ.filter p, ∫ y in (panelLeft a N k)..(panelRight a N k), f y) =
      ∫ y in (a + (k₁ : ℝ) * meshWidth N)..(a + (k₂ : ℝ) * meshWidth N), f y := by
  have hnbij : (∑ k ∈ Finset.univ.filter p, ∫ y in (panelLeft a N k)..(panelRight a N k), f y) =
      ∑ k ∈ Finset.Ico k₁ k₂,
        ∫ y in (a + (k : ℝ) * meshWidth N)..(a + ((k : ℝ) + 1) * meshWidth N), f y := by
    refine Finset.sum_nbij (fun k : Fin M ↦ (k : ℕ)) ?_ ?_ ?_ ?_
    · intro k hk; exact Finset.mem_Ico.mpr ((hp k).mp (Finset.mem_filter.mp hk).2)
    · intro k₁' _ k₂' _ h; exact Fin.ext h
    · intro k hk
      rcases Finset.mem_Ico.mp hk with ⟨h1, h2⟩
      refine ⟨⟨k, h2.trans_le hk₂⟩, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hp ⟨k, h2.trans_le hk₂⟩).mpr ⟨h1, h2⟩⟩
    · intro k _; rw [panelLeft_eq, panelRight_eq]
  rw [hnbij, sum_Ico_panel_integral a N hk₁₂ (fun k h1 h2 ↦ by
    have hi := hint ⟨k, h2.trans_le hk₂⟩ ((hp ⟨k, h2.trans_le hk₂⟩).mpr ⟨h1, h2⟩)
    rwa [panelLeft_eq, panelRight_eq] at hi)]

/-- Pointwise bound on the Hölder difference quotient `(u y - u x) / (y - x)`. -/
theorem norm_holder_diff_div_le {a b x y : ℝ} {K α : ℝ≥0} {u : ℝ → ℂ}
    (_hα0 : 0 < α) (hu : HolderOnWith K α u (Icc a b)) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    ‖(u y - u x) / ((y : ℂ) - x)‖ ≤ (K : ℝ) * |y - x| ^ ((α : ℝ) - 1) := by
  by_cases hyx : y = x
  · subst hyx
    have : (0 : ℝ) ≤ (K : ℝ) * |y - y| ^ ((α : ℝ) - 1) := by positivity
    simpa using this
  · have hdist : ‖u y - u x‖ ≤ (K : ℝ) * |y - x| ^ (α : ℝ) := by
      simpa [Real.dist_eq, Complex.dist_eq] using hu.dist_le hy hx
    rw [norm_div, show ‖(y : ℂ) - x‖ = |y - x| by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]]
    calc ‖u y - u x‖ / |y - x|
        ≤ ((K : ℝ) * |y - x| ^ (α : ℝ)) / |y - x| :=
          div_le_div_of_nonneg_right hdist (abs_nonneg _)
      _ = (K : ℝ) * |y - x| ^ ((α : ℝ) - 1) := by
          rw [Real.rpow_sub (abs_pos.mpr (sub_ne_zero.mpr hyx)), Real.rpow_one, mul_div_assoc]

/-- Integral evaluation $\int_u^x K (x - y)^{\alpha - 1}\,dy = K (x - u)^\alpha / \alpha$. -/
theorem integral_sub_left_rpow (u x : ℝ) {K α : ℝ≥0} (hα0 : 0 < α) :
    ∫ y in u..x, (K : ℝ) * (x - y) ^ ((α : ℝ) - 1) =
      (K : ℝ) * ((x - u) ^ (α : ℝ) / (α : ℝ)) := by
  have hαr : (-1 : ℝ) < (α : ℝ) - 1 := by linarith [show (0 : ℝ) < α from hα0]
  have hexp : (α : ℝ) - 1 + 1 = (α : ℝ) := by ring
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t ^ ((α : ℝ) - 1)) x,
    sub_self, integral_rpow (Or.inl hαr), hexp,
    Real.zero_rpow (by linarith [show (0 : ℝ) < α from hα0])]
  ring

/-- Integral evaluation $\int_x^v K (y - x)^{\alpha - 1}\,dy = K (v - x)^\alpha / \alpha$. -/
theorem integral_sub_right_rpow (x v : ℝ) {K α : ℝ≥0} (hα0 : 0 < α) :
    ∫ y in x..v, (K : ℝ) * (y - x) ^ ((α : ℝ) - 1) =
      (K : ℝ) * ((v - x) ^ (α : ℝ) / (α : ℝ)) := by
  have hαr : (-1 : ℝ) < (α : ℝ) - 1 := by linarith [show (0 : ℝ) < α from hα0]
  have hexp : (α : ℝ) - 1 + 1 = (α : ℝ) := by ring
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun t : ℝ ↦ t ^ ((α : ℝ) - 1)) x,
    sub_self, integral_rpow (Or.inl hαr), hexp,
    Real.zero_rpow (by linarith [show (0 : ℝ) < α from hα0])]
  ring

/-- Interval integrability of the Hölder difference quotient `y ↦ (u y - u x) / (y - x)` on
`[a, b]`. -/
theorem holder_diff_div_intervalIntegrable {a b x : ℝ} {K α : ℝ≥0} {u : ℝ → ℂ}
    (hα0 : 0 < α) (hu : HolderOnWith K α u (Icc a b)) (hx : x ∈ Icc a b) :
    IntervalIntegrable (fun y : ℝ ↦ (u y - u x) / ((y : ℂ) - x)) volume a b := by
  have hαr : (-1 : ℝ) < (α : ℝ) - 1 := by linarith [show (0 : ℝ) < α from hα0]
  have hcont : ContinuousOn u (Icc a b) := hu.continuousOn hα0
  have hdom_l : IntervalIntegrable (fun y : ℝ ↦ (K : ℝ) * (x - y) ^ ((α : ℝ) - 1)) volume a x := by
    have h0 := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := x - a) hαr)
    have hsub := (h0.comp_sub_left x).symm.const_mul (K : ℝ)
    rwa [sub_zero, sub_sub_cancel] at hsub
  have hint_left : IntervalIntegrable (fun y : ℝ ↦ (u y - u x) / ((y : ℂ) - x)) volume a x := by
    refine hdom_l.mono_fun' ?_ ?_
    · have hmeas_u : AEStronglyMeasurable (fun y : ℝ ↦ u y - u x)
          (volume.restrict (uIoc a x)) := by
        have hsub_u : uIoc a x ⊆ Icc a b := by
          rw [Set.uIoc_of_le hx.1]
          exact Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hx.2)
        exact ((hcont.mono hsub_u).sub continuousOn_const).aestronglyMeasurable measurableSet_uIoc
      have hmeas_inv : AEStronglyMeasurable (fun y : ℝ ↦ ((y : ℂ) - x)⁻¹)
          (volume.restrict (uIoc a x)) :=
        ((Complex.continuous_ofReal.sub continuous_const).measurable.inv).aestronglyMeasurable
      have hfn : (fun y : ℝ ↦ (u y - u x) / ((y : ℂ) - x)) =
          (fun y : ℝ ↦ u y - u x) * fun y : ℝ ↦ ((y : ℂ) - x)⁻¹ :=
        funext fun _ ↦ div_eq_mul_inv _ _
      rw [hfn]
      exact hmeas_u.mul hmeas_inv
    · filter_upwards [ae_restrict_mem measurableSet_uIoc] with y hy
      rw [Set.uIoc_of_le hx.1] at hy
      refine (norm_holder_diff_div_le hα0 hu hx ⟨hy.1.le, hy.2.trans hx.2⟩).trans_eq ?_
      rw [abs_of_nonpos (sub_nonpos.mpr hy.2), neg_sub]
  have hdom_r : IntervalIntegrable (fun y : ℝ ↦ (K : ℝ) * (y - x) ^ ((α : ℝ) - 1)) volume x b := by
    have h0 := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := b - x) hαr)
    have hsub := (h0.comp_sub_right x).const_mul (K : ℝ)
    rwa [zero_add, sub_add_cancel] at hsub
  have hint_right : IntervalIntegrable (fun y : ℝ ↦ (u y - u x) / ((y : ℂ) - x)) volume x b := by
    refine hdom_r.mono_fun' ?_ ?_
    · have hmeas_u : AEStronglyMeasurable (fun y : ℝ ↦ u y - u x)
          (volume.restrict (uIoc x b)) := by
        have hsub_u : uIoc x b ⊆ Icc a b := by
          rw [Set.uIoc_of_le hx.2]
          exact Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hx.1)
        exact ((hcont.mono hsub_u).sub continuousOn_const).aestronglyMeasurable measurableSet_uIoc
      have hmeas_inv : AEStronglyMeasurable (fun y : ℝ ↦ ((y : ℂ) - x)⁻¹)
          (volume.restrict (uIoc x b)) :=
        ((Complex.continuous_ofReal.sub continuous_const).measurable.inv).aestronglyMeasurable
      have hfn : (fun y : ℝ ↦ (u y - u x) / ((y : ℂ) - x)) =
          (fun y : ℝ ↦ u y - u x) * fun y : ℝ ↦ ((y : ℂ) - x)⁻¹ :=
        funext fun _ ↦ div_eq_mul_inv _ _
      rw [hfn]
      exact hmeas_u.mul hmeas_inv
    · filter_upwards [ae_restrict_mem measurableSet_uIoc] with y hy
      rw [Set.uIoc_of_le hx.2] at hy
      refine (norm_holder_diff_div_le hα0 hu hx ⟨hx.1.trans hy.1.le, hy.2⟩).trans_eq ?_
      rw [abs_of_pos (sub_pos.mpr hy.1)]
  exact hint_left.trans hint_right

/-! ### 2. Section 3.1 Identities: Principal Value & Discrete System Equivalence -/

private lemma symm_inv_integral_eq_zero (x r ε : ℝ) :
    (∫ y in (x - r)..(x - ε), (1 : ℂ) / ((y : ℂ) - x)) +
      (∫ y in (x + ε)..(x + r), (1 : ℂ) / ((y : ℂ) - x)) = 0 := by
  have hl : (∫ y in (x - r)..(x - ε), (1 : ℂ) / ((y : ℂ) - x)) =
      -(∫ t in ε..r, (1 : ℂ) / (t : ℂ)) := by
    have hc := intervalIntegral.integral_comp_sub_left
      (fun y : ℝ ↦ (1 : ℂ) / ((y : ℂ) - x)) x (a := ε) (b := r)
    rw [← hc, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [Complex.ofReal_sub]
    ring
  have hr : (∫ y in (x + ε)..(x + r), (1 : ℂ) / ((y : ℂ) - x)) =
      ∫ t in ε..r, (1 : ℂ) / (t : ℂ) := by
    have hc := intervalIntegral.integral_comp_add_left
      (fun y : ℝ ↦ (1 : ℂ) / ((y : ℂ) - x)) x (a := ε) (b := r)
    rw [← hc]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [Complex.ofReal_add, add_sub_cancel_left]
  rw [hl, hr, neg_add_cancel]

/-- The symmetric Cauchy principal value of the constant kernel on the $j$-th panel
$I_j = [x_j - h/2, x_j + h/2]$ centered at $x_j$ vanishes identically. -/
theorem cauchyPV_symm_panel_eq_zero (a : ℝ) (N : ℕ) {M : ℕ} (j : Fin M) :
    cauchyPV (midpointNode a N j - meshWidth N / 2)
      (midpointNode a N j + meshWidth N / 2) (fun _ ↦ 1) (midpointNode a N j) = 0 := by
  rw [cauchyPV_def]
  simp_rw [symm_inv_integral_eq_zero]
  exact tendsto_const_nhds.limUnder_eq

/-- On a midpoint-aligned mesh, the Cauchy principal value of the $j$-th panel characteristic
function $\chi_j$ evaluated at its own midpoint node $x_j$ vanishes. -/
theorem cauchyPV_panelIndicator_self_eq_zero {a b : ℝ} {N M : ℕ}
    (hmesh : MidpointMesh a b N M) (j : Fin M) :
    cauchyPV a b (panelIndicator a N j) (midpointNode a N j) = 0 := by
  rw [cauchyPV_def]
  have hh : 0 < meshWidth N / 2 := half_pos (meshWidth_pos hmesh.2.1)
  have hsub := panel_Icc_subset_Icc hmesh j
  have hxr_l : a ≤ panelLeft a N j :=
    (hsub (left_mem_Icc.mpr (by rw [panelLeft, panelRight]; linarith))).1
  have hxr_r : panelRight a N j ≤ b :=
    (hsub (right_mem_Icc.mpr (by rw [panelLeft, panelRight]; linarith))).2
  have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Ioi 0),
      (∫ y in a..(midpointNode a N j - ε),
        panelIndicator a N j y / ((y : ℂ) - midpointNode a N j)) +
      (∫ y in (midpointNode a N j + ε)..b,
        panelIndicator a N j y / ((y : ℂ) - midpointNode a N j)) = 0 := by
    filter_upwards [Ioo_mem_nhdsGT hh] with ε hε
    set x := midpointNode a N j
    set r := meshWidth N / 2
    have hxr_l' : a ≤ x - r := hxr_l
    have hxr_r' : x + r ≤ b := hxr_r
    have hcont_l : ContinuousOn (fun y : ℝ ↦ (1 : ℂ) / ((y : ℂ) - x)) (Icc (x - r) (x - ε)) :=
      continuousOn_const.div ((Complex.continuous_ofReal.sub continuous_const).continuousOn)
        fun _ hy ↦ sub_ne_zero.mpr (Complex.ofReal_injective.ne (by linarith [hy.2, hε.1]))
    have hcont_r : ContinuousOn (fun y : ℝ ↦ (1 : ℂ) / ((y : ℂ) - x)) (Icc (x + ε) (x + r)) :=
      continuousOn_const.div ((Complex.continuous_ofReal.sub continuous_const).continuousOn)
        fun _ hy ↦ sub_ne_zero.mpr (Complex.ofReal_injective.ne (by linarith [hy.1, hε.1]))
    have hl_zero : ∫ y in a..(x - r), panelIndicator a N j y / ((y : ℂ) - x) = 0 := by
      rw [intervalIntegral.integral_of_le hxr_l', ← integral_Ioc_eq_integral_Ioo.symm]
      refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
      have hnot : y ∉ midpointPanel a N j := fun hmem ↦ by
        change y ∈ Icc (x - r) (x + r) at hmem
        linarith [hy.2, hmem.1]
      simp [panelIndicator_def, hnot]
    have hr_zero : ∫ y in (x + r)..b, panelIndicator a N j y / ((y : ℂ) - x) = 0 := by
      rw [intervalIntegral.integral_of_le hxr_r']
      refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
      have hnot : y ∉ midpointPanel a N j := fun hmem ↦ by
        change y ∈ Icc (x - r) (x + r) at hmem
        linarith [hy.1, hmem.2]
      simp [panelIndicator_def, hnot]
    have hint_l : IntervalIntegrable (fun y : ℝ ↦ panelIndicator a N j y / ((y : ℂ) - x))
        volume a (x - r) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hxr_l']
      refine Integrable.congr integrableOn_zero ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae (Measure.ae_ne volume (x - r))] with y hy hne
      have hnot : y ∉ midpointPanel a N j := fun hmem ↦ by
        change y ∈ Icc (x - r) (x + r) at hmem
        have hlt : y < x - r := lt_of_le_of_ne hy.2 hne
        linarith [hlt, hmem.1]
      simp [panelIndicator_def, hnot]
    have hint_l2 : IntervalIntegrable (fun y : ℝ ↦ panelIndicator a N j y / ((y : ℂ) - x))
        volume (x - r) (x - ε) :=
      (hcont_l.intervalIntegrable_of_Icc (by linarith [hε.2])).congr fun y hy ↦ by
        simp only [Set.uIoc_of_le (show x - r ≤ x - ε by linarith [hε.2]), mem_Ioc] at hy
        have hmem : y ∈ midpointPanel a N j :=
          ⟨hy.1.le, by change y ≤ x + r; linarith [hy.2, hε.1]⟩
        simp [panelIndicator_def, hmem]
    have hint_r1 : IntervalIntegrable (fun y : ℝ ↦ panelIndicator a N j y / ((y : ℂ) - x))
        volume (x + ε) (x + r) :=
      (hcont_r.intervalIntegrable_of_Icc (by linarith [hε.2])).congr fun y hy ↦ by
        simp only [Set.uIoc_of_le (show x + ε ≤ x + r by linarith [hε.2]), mem_Ioc] at hy
        have hmem : y ∈ midpointPanel a N j :=
          ⟨by change x - r ≤ y; linarith [hy.1, hε.1], hy.2⟩
        simp [panelIndicator_def, hmem]
    have hint_r2 : IntervalIntegrable (fun y : ℝ ↦ panelIndicator a N j y / ((y : ℂ) - x))
        volume (x + r) b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hxr_r']
      refine integrableOn_zero.congr_fun (fun y hy ↦ ?_) measurableSet_Ioc
      have hnot : y ∉ midpointPanel a N j := fun hmem ↦ by
        change y ∈ Icc (x - r) (x + r) at hmem
        linarith [hy.1, hmem.2]
      simp [panelIndicator_def, hnot]
    have hcongr_l : (∫ y in (x - r)..(x - ε), panelIndicator a N j y / ((y : ℂ) - x)) =
        ∫ y in (x - r)..(x - ε), (1 : ℂ) / ((y : ℂ) - x) :=
      intervalIntegral.integral_congr fun y hy ↦ by
        simp only [Set.uIcc_of_le (show x - r ≤ x - ε by linarith [hε.2]), mem_Icc] at hy
        have hmem : y ∈ midpointPanel a N j := ⟨hy.1, by change y ≤ x + r; linarith [hy.2, hε.1]⟩
        simp [panelIndicator_def, hmem]
    have hcongr_r : (∫ y in (x + ε)..(x + r), panelIndicator a N j y / ((y : ℂ) - x)) =
        ∫ y in (x + ε)..(x + r), (1 : ℂ) / ((y : ℂ) - x) :=
      intervalIntegral.integral_congr fun y hy ↦ by
        simp only [Set.uIcc_of_le (show x + ε ≤ x + r by linarith [hε.2]), mem_Icc] at hy
        have hmem : y ∈ midpointPanel a N j := ⟨by change x - r ≤ y; linarith [hy.1, hε.1], hy.2⟩
        simp [panelIndicator_def, hmem]
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_l hint_l2, hl_zero, zero_add,
      ← intervalIntegral.integral_add_adjacent_intervals hint_r1 hint_r2, hr_zero, add_zero,
      hcongr_l, hcongr_r, symm_inv_integral_eq_zero]
  exact (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)).limUnder_eq

/-- Symmetric cutoff principal value integral of `(y - x)⁻¹` on `(a, b)`. -/
theorem pv_inv_integral_eq_log {a b x ε : ℝ} (hax : a < x) (hxb : x < b) (hε0 : 0 < ε)
    (hε1 : ε < x - a) (hε2 : ε < b - x) :
    (∫ y in a..(x - ε), (1 : ℂ) / ((y : ℂ) - x)) +
      (∫ y in (x + ε)..b, (1 : ℂ) / ((y : ℂ) - x)) =
      ((Real.log ((b - x) / (x - a)) : ℝ) : ℂ) := by
  have hderiv_l : ∀ y ∈ uIcc a (x - ε),
      HasDerivAt (fun t : ℝ ↦ ((Real.log (x - t) : ℝ) : ℂ)) (1 / ((y : ℂ) - x)) y := by
    intro y hy
    simp only [Set.uIcc_of_le (show a ≤ x - ε by linarith), mem_Icc] at hy
    have hxy : 0 < x - y := by linarith [hy.2]
    have hd : HasDerivAt (fun t : ℝ ↦ Real.log (x - t)) (-1 / (x - y)) y := by
      simpa using ((hasDerivAt_id' y).const_sub x).log hxy.ne'
    convert hd.ofReal_comp using 1
    have hne : (y : ℂ) - (x : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (Complex.ofReal_injective.ne (by linarith [hy.2]))
    have hne' : (x : ℂ) - (y : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (Complex.ofReal_injective.ne (by linarith [hy.2]))
    push_cast
    field_simp [hne, hne']
    ring
  have hderiv_r : ∀ y ∈ uIcc (x + ε) b,
      HasDerivAt (fun t : ℝ ↦ ((Real.log (t - x) : ℝ) : ℂ)) (1 / ((y : ℂ) - x)) y := by
    intro y hy
    simp only [Set.uIcc_of_le (show x + ε ≤ b by linarith), mem_Icc] at hy
    have hyx : 0 < y - x := by linarith [hy.1]
    have hd : HasDerivAt (fun t : ℝ ↦ Real.log (t - x)) (1 / (y - x)) y := by
      simpa using ((hasDerivAt_id' y).sub_const x).log hyx.ne'
    convert hd.ofReal_comp using 1
    have hne : (y : ℂ) - (x : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (Complex.ofReal_injective.ne (by linarith [hy.1]))
    push_cast
    field_simp [hne]
  have hint_l : IntervalIntegrable (fun y : ℝ ↦ (1 : ℂ) / ((y : ℂ) - x)) volume a (x - ε) :=
    (continuousOn_const.div ((Complex.continuous_ofReal.sub continuous_const).continuousOn)
      fun _ hy ↦ by
        simp only [Set.uIcc_of_le (show a ≤ x - ε by linarith), mem_Icc] at hy
        exact sub_ne_zero.mpr (Complex.ofReal_injective.ne (by linarith [hy.2]))).intervalIntegrable
  have hint_r : IntervalIntegrable (fun y : ℝ ↦ (1 : ℂ) / ((y : ℂ) - x)) volume (x + ε) b :=
    (continuousOn_const.div ((Complex.continuous_ofReal.sub continuous_const).continuousOn)
      fun _ hy ↦ by
        simp only [Set.uIcc_of_le (show x + ε ≤ b by linarith), mem_Icc] at hy
        exact sub_ne_zero.mpr (Complex.ofReal_injective.ne (by linarith [hy.1]))).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_l hint_l,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_r hint_r,
    Real.log_div (sub_pos.mpr hxb).ne' (sub_pos.mpr hax).ne', Complex.ofReal_sub]
  simp only [sub_sub_cancel, add_sub_cancel_left]
  ring

private lemma tendsto_holder_diff_div_left {a b x : ℝ} {K α : ℝ≥0} {u : ℝ → ℂ}
    (hα0 : 0 < α) (hu : HolderOnWith K α u (Icc a b)) (hx : x ∈ Ioo a b) :
    Tendsto (fun ε : ℝ ↦ ∫ y in a..(x - ε), (u y - u x) / ((y : ℂ) - x))
      (nhdsWithin 0 (Ioi 0)) (𝓝 (∫ y in a..x, (u y - u x) / ((y : ℂ) - x))) := by
  have hint_reg := holder_diff_div_intervalIntegrable hα0 hu (Ioo_subset_Icc_self hx)
  have hαr : (-1 : ℝ) < (α : ℝ) - 1 := by linarith [show (0 : ℝ) < α from hα0]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim0 : Tendsto (fun ε : ℝ ↦ (K : ℝ) * (ε ^ (α : ℝ) / (α : ℝ)))
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    have hcont : ContinuousAt (fun ε : ℝ ↦ (K : ℝ) * (ε ^ (α : ℝ) / (α : ℝ))) 0 :=
      continuousAt_const.mul ((Real.continuous_rpow_const
        (le_of_lt (show (0 : ℝ) < α from hα0))).continuousAt.div_const _)
    simpa [Real.zero_rpow (show (α : ℝ) ≠ 0 by exact_mod_cast hα0.ne')] using
      hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim0
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hx.1)] with ε hε
  have hsub : ∫ y in a..x, (u y - u x) / ((y : ℂ) - x) =
      (∫ y in a..(x - ε), (u y - u x) / ((y : ℂ) - x)) +
        (∫ y in (x - ε)..x, (u y - u x) / ((y : ℂ) - x)) := by
    refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm
    · refine hint_reg.mono_set ?_
      simp only [Set.uIcc_of_le (show a ≤ x - ε by linarith [hε.2]),
        Set.uIcc_of_le (hx.1.le.trans hx.2.le)]
      exact Icc_subset_Icc_right (by linarith [hε.1, hx.2])
    · refine hint_reg.mono_set ?_
      simp only [Set.uIcc_of_le (show x - ε ≤ x by linarith [hε.1]),
        Set.uIcc_of_le (hx.1.le.trans hx.2.le)]
      exact Icc_subset_Icc (by linarith [hε.2]) hx.2.le
  rw [norm_sub_rev, hsub, add_sub_cancel_left]
  have hint_dom : IntervalIntegrable (fun y : ℝ ↦ (K : ℝ) * (x - y) ^ ((α : ℝ) - 1))
      volume (x - ε) x := by
    have hsub := ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := ε) hαr).comp_sub_left
      x).symm.const_mul (K : ℝ)
    rwa [sub_zero] at hsub
  refine (intervalIntegral.norm_integral_le_of_norm_le (show x - ε ≤ x by linarith [hε.1]) ?_
    hint_dom).trans_eq ?_
  · filter_upwards with y hy
    refine (norm_holder_diff_div_le hα0 hu (Ioo_subset_Icc_self hx)
      ⟨by linarith [hy.1, hε.2], hy.2.trans hx.2.le⟩).trans_eq ?_
    rw [abs_of_nonpos (sub_nonpos.mpr hy.2), neg_sub]
  · rw [integral_sub_left_rpow (x - ε) x hα0, sub_sub_cancel]

private lemma tendsto_holder_diff_div_right {a b x : ℝ} {K α : ℝ≥0} {u : ℝ → ℂ}
    (hα0 : 0 < α) (hu : HolderOnWith K α u (Icc a b)) (hx : x ∈ Ioo a b) :
    Tendsto (fun ε : ℝ ↦ ∫ y in (x + ε)..b, (u y - u x) / ((y : ℂ) - x))
      (nhdsWithin 0 (Ioi 0)) (𝓝 (∫ y in x..b, (u y - u x) / ((y : ℂ) - x))) := by
  have hint_reg := holder_diff_div_intervalIntegrable hα0 hu (Ioo_subset_Icc_self hx)
  have hαr : (-1 : ℝ) < (α : ℝ) - 1 := by linarith [show (0 : ℝ) < α from hα0]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim0 : Tendsto (fun ε : ℝ ↦ (K : ℝ) * (ε ^ (α : ℝ) / (α : ℝ)))
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    have hcont : ContinuousAt (fun ε : ℝ ↦ (K : ℝ) * (ε ^ (α : ℝ) / (α : ℝ))) 0 :=
      continuousAt_const.mul ((Real.continuous_rpow_const
        (le_of_lt (show (0 : ℝ) < α from hα0))).continuousAt.div_const _)
    simpa [Real.zero_rpow (show (α : ℝ) ≠ 0 by exact_mod_cast hα0.ne')] using
      hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim0
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hx.2)] with ε hε
  have hsub : ∫ y in x..b, (u y - u x) / ((y : ℂ) - x) =
      (∫ y in x..(x + ε), (u y - u x) / ((y : ℂ) - x)) +
        (∫ y in (x + ε)..b, (u y - u x) / ((y : ℂ) - x)) := by
    refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm
    · refine hint_reg.mono_set ?_
      simp only [Set.uIcc_of_le (show x ≤ x + ε by linarith [hε.1]),
        Set.uIcc_of_le (hx.1.le.trans hx.2.le)]
      exact Icc_subset_Icc hx.1.le (by linarith [hε.2])
    · refine hint_reg.mono_set ?_
      simp only [Set.uIcc_of_le (show x + ε ≤ b by linarith [hε.2]),
        Set.uIcc_of_le (hx.1.le.trans hx.2.le)]
      exact Icc_subset_Icc (by linarith [hx.1, hε.1]) le_rfl
  rw [norm_sub_rev, hsub, add_sub_cancel_right]
  have hint_dom : IntervalIntegrable (fun y : ℝ ↦ (K : ℝ) * (y - x) ^ ((α : ℝ) - 1))
      volume x (x + ε) := by
    have hsub := ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := ε) hαr).comp_sub_right
      x).const_mul (K : ℝ)
    rwa [zero_add, add_comm ε x] at hsub
  refine (intervalIntegral.norm_integral_le_of_norm_le (show x ≤ x + ε by linarith [hε.1]) ?_
    hint_dom).trans_eq ?_
  · filter_upwards with y hy
    refine (norm_holder_diff_div_le hα0 hu (Ioo_subset_Icc_self hx)
      ⟨hx.1.le.trans hy.1.le, by linarith [hy.2, hε.2]⟩).trans_eq ?_
    rw [abs_of_pos (sub_pos.mpr hy.1)]
  · rw [integral_sub_right_rpow x (x + ε) hα0, add_sub_cancel_left]

/-- For $u : \mathbb{R} \to \mathbb{C}$ Hölder continuous on $[a, b]$ with exponent
$0 < \alpha \le 1$ and $x \in (a, b)$, the symmetric Cauchy principal value splits into a
regularized Lebesgue integral and a logarithmic boundary term. -/
theorem cauchyPV_holder_eq {a b : ℝ} {K α : ℝ≥0} {u : ℝ → ℂ} {x : ℝ}
    (hα0 : 0 < α) (_ : α ≤ 1) (hu : HolderOnWith K α u (Icc a b)) (hx : x ∈ Ioo a b) :
    cauchyPV a b u x =
      (∫ y in a..b, (u y - u x) / ((y : ℂ) - x)) + u x * Real.log ((b - x) / (x - a)) := by
  rw [cauchyPV_def]
  have hint_reg := holder_diff_div_intervalIntegrable hα0 hu (Ioo_subset_Icc_self hx)
  set δ := min (x - a) (b - x)
  have hδ : 0 < δ := lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
  have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Ioi 0),
      (∫ y in a..(x - ε), u y / ((y : ℂ) - x)) + (∫ y in (x + ε)..b, u y / ((y : ℂ) - x)) =
        ((∫ y in a..(x - ε), (u y - u x) / ((y : ℂ) - x)) +
          (∫ y in (x + ε)..b, (u y - u x) / ((y : ℂ) - x))) +
          u x * Real.log ((b - x) / (x - a)) := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
    have hε1 : ε < x - a := lt_of_lt_of_le hε.2 (min_le_left _ _)
    have hε2 : ε < b - x := lt_of_lt_of_le hε.2 (min_le_right _ _)
    have hint_reg_l : IntervalIntegrable (fun y : ℝ ↦ (u y - u x) / ((y : ℂ) - x))
        volume a (x - ε) := by
      refine hint_reg.mono_set ?_
      simp only [Set.uIcc_of_le (show a ≤ x - ε by linarith),
        Set.uIcc_of_le (hx.1.le.trans hx.2.le)]
      exact Icc_subset_Icc_right (by linarith [hε.1, hx.2])
    have hint_reg_r : IntervalIntegrable (fun y : ℝ ↦ (u y - u x) / ((y : ℂ) - x))
        volume (x + ε) b := by
      refine hint_reg.mono_set ?_
      simp only [Set.uIcc_of_le (show x + ε ≤ b by linarith),
        Set.uIcc_of_le (hx.1.le.trans hx.2.le)]
      exact Icc_subset_Icc (by linarith [hx.1, hε.1]) le_rfl
    have hint_inv_l : IntervalIntegrable (fun y : ℝ ↦ (1 : ℂ) / ((y : ℂ) - x))
        volume a (x - ε) :=
      (continuousOn_const.div ((Complex.continuous_ofReal.sub continuous_const).continuousOn)
        fun _ hy ↦ by
          simp only [Set.uIcc_of_le (show a ≤ x - ε by linarith)] at hy
          exact sub_ne_zero.mpr
            (Complex.ofReal_injective.ne (by linarith [hy.2, hε.1]))).intervalIntegrable
    have hint_inv_r : IntervalIntegrable (fun y : ℝ ↦ (1 : ℂ) / ((y : ℂ) - x))
        volume (x + ε) b :=
      (continuousOn_const.div ((Complex.continuous_ofReal.sub continuous_const).continuousOn)
        fun _ hy ↦ by
          simp only [Set.uIcc_of_le (show x + ε ≤ b by linarith)] at hy
          exact sub_ne_zero.mpr
            (Complex.ofReal_injective.ne (by linarith [hy.1, hε.1]))).intervalIntegrable
    have hsplit_l : (∫ y in a..(x - ε), u y / ((y : ℂ) - x)) =
        (∫ y in a..(x - ε), (u y - u x) / ((y : ℂ) - x)) +
          u x * (∫ y in a..(x - ε), (1 : ℂ) / ((y : ℂ) - x)) := by
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add hint_reg_l (hint_inv_l.const_mul (u x))]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      ring
    have hsplit_r : (∫ y in (x + ε)..b, u y / ((y : ℂ) - x)) =
        (∫ y in (x + ε)..b, (u y - u x) / ((y : ℂ) - x)) +
          u x * (∫ y in (x + ε)..b, (1 : ℂ) / ((y : ℂ) - x)) := by
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add hint_reg_r (hint_inv_r.const_mul (u x))]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      ring
    rw [hsplit_l, hsplit_r, ← pv_inv_integral_eq_log hx.1 hx.2 hε.1 hε1 hε2]
    ring
  have hlim : Tendsto
      (fun ε : ℝ ↦ ((∫ y in a..(x - ε), (u y - u x) / ((y : ℂ) - x)) +
        (∫ y in (x + ε)..b, (u y - u x) / ((y : ℂ) - x))) +
        u x * Real.log ((b - x) / (x - a)))
      (nhdsWithin 0 (Ioi 0))
      (𝓝 ((∫ y in a..b, (u y - u x) / ((y : ℂ) - x)) + u x * Real.log ((b - x) / (x - a)))) := by
    have hsum :=
      (tendsto_holder_diff_div_left hα0 hu hx).add (tendsto_holder_diff_div_right hα0 hu hx)
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hint_reg.mono_set (by
        simp only [Set.uIcc_of_le hx.1.le, Set.uIcc_of_le (hx.1.le.trans hx.2.le)]
        exact Icc_subset_Icc_right hx.2.le))
      (hint_reg.mono_set (by
        simp only [Set.uIcc_of_le hx.2.le, Set.uIcc_of_le (hx.1.le.trans hx.2.le)]
        exact Icc_subset_Icc_left hx.1.le))] at hsum
    exact hsum.add tendsto_const_nhds
  exact (hlim.congr' (hev.mono fun _ h ↦ h.symm)).limUnder_eq

/-- Explicit Cauchy principal value $\mathrm{p.v.}\int_a^b \frac{dy}{y - x} =
\log\frac{b - x}{x - a}$ for $x \in (a, b)$. -/
theorem cauchyPV_const_eq {a b x : ℝ} (hx : x ∈ Ioo a b) :
    cauchyPV a b (fun _ ↦ 1) x = ((Real.log ((b - x) / (x - a)) : ℝ) : ℂ) := by
  have h := cauchyPV_holder_eq (K := 0) (α := 1) zero_lt_one le_rfl
    (HolderWith.const (y := (1 : ℂ)).holderOnWith (Icc a b)) hx
  simp only [Function.const_apply, sub_self, zero_div, intervalIntegral.integral_zero, zero_add,
    one_mul] at h
  exact h

/-- Evaluating the piecewise constant approximation $u^N = \sum_{j} U_j \chi_j$ at the $m$-th
midpoint node $x_m$ recovers the nodal coefficient $U_m$ whenever $N \ge 1$. -/
@[simp]
theorem piecewiseConstApprox_midpointNode (a : ℝ) {N M : ℕ} (hN : 1 ≤ N)
    (U : Fin M → ℂ) (m : Fin M) :
    piecewiseConstApprox a N U (midpointNode a N m) = U m := by
  have hh : 0 < meshWidth N := meshWidth_pos hN
  rw [piecewiseConstApprox_def, Finset.sum_eq_single m]
  · have hmem : midpointNode a N m ∈ midpointPanel a N m := by
      rw [midpointPanel_def, mem_Icc]; constructor <;> linarith
    simp [panelIndicator_def, hmem]
  · intro j _ hjm
    have hnot : midpointNode a N m ∉ midpointPanel a N j := by
      rw [midpointPanel_def, mem_Icc]; push Not; intro _
      rcases lt_or_gt_of_ne hjm with hlt | hgt
      · have h1 := panel_lt_node_of_lt a hN hlt; rw [panelRight] at h1; linarith
      · have h1 := node_lt_panel_of_gt a hN hgt; rw [panelLeft] at h1; linarith
    simp [panelIndicator_def, hnot]
  · intro hm; exact absurd (Finset.mem_univ m) hm

/-- Identification of the off-diagonal quadrature sum with `(discreteHilbertMatrix M).mulVec U`. -/
theorem quadrature_sum_eq_mulVec (a : ℝ) {N M : ℕ} (hN : 1 ≤ N)
    (U : Fin M → ℂ) (m : Fin M) :
    (1 / (Complex.I * Real.pi)) *
      (∑ n ∈ Finset.univ.erase m,
        meshWidth N * (U n / ((midpointNode a N n : ℂ) - midpointNode a N m))) =
      (discreteHilbertMatrix M).mulVec U m := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_erase_add _ _ (Finset.mem_univ m)]
  simp only [discreteHilbertMatrix_apply, discreteHilbertEntry_self, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hnm : m ≠ n := Ne.symm (Finset.ne_of_mem_erase hn)
  have hnm_int : (m : ℤ) ≠ (n : ℤ) := Int.ofNat_inj.ne.mpr (Fin.val_ne_of_ne hnm)
  have hnode_diff : (midpointNode a N n : ℂ) - midpointNode a N m =
      ((n : ℂ) - (m : ℂ)) * (meshWidth N : ℂ) := by
    exact_mod_cast midpointNode_sub_midpointNode a N n m
  rw [discreteHilbertEntry_of_ne hnm_int, hnode_diff, meshWidth_def]
  push_cast
  have hdiff : ((n : ℂ) - (m : ℂ)) ≠ 0 :=
    sub_ne_zero.mpr (Nat.cast_injective.ne (Fin.val_ne_of_ne (Ne.symm hnm)))
  field_simp [hN0, hdiff]

private lemma nystromInterpolant_split_pole (lam : ℂ) (f : ℝ → ℂ) (a : ℝ) (N : ℕ) {M : ℕ}
    (U : Fin M → ℂ) (m : Fin M) (x : ℝ) :
    nystromInterpolant lam f a N U x =
      lam⁻¹ * (f x + (1 / (Complex.I * Real.pi)) *
        ∑ n ∈ Finset.univ.erase m, meshWidth N * (U n / ((midpointNode a N n : ℂ) - x))) +
      lam⁻¹ * ((1 / (Complex.I * Real.pi)) *
        (meshWidth N * (U m / ((midpointNode a N m : ℂ) - x)))) := by
  rw [nystromInterpolant_def, ← Finset.sum_erase_add _ _ (Finset.mem_univ m)]
  ring

/-- Multiplying the Nyström interpolant \eqref{E:Ny} by $(x_m - x)$ for $x \ne x_m$ isolates the
residue of its simple pole at $x_m$ plus $(x_m - x)$ times the punctured interpolant. -/
theorem midpointNode_sub_mul_nystromInterpolant (lam : ℂ) (f : ℝ → ℂ) (a : ℝ) (N : ℕ) {M : ℕ}
    (U : Fin M → ℂ) (m : Fin M) {x : ℝ} (hx : x ≠ midpointNode a N m) :
    ((midpointNode a N m : ℂ) - x) * nystromInterpolant lam f a N U x =
      lam⁻¹ * ((1 / (Complex.I * Real.pi)) * (meshWidth N * U m)) +
      ((midpointNode a N m : ℂ) - x) * (lam⁻¹ * (f x + (1 / (Complex.I * Real.pi)) *
        ∑ n ∈ Finset.univ.erase m, meshWidth N * (U n / ((midpointNode a N n : ℂ) - x)))) := by
  have hdiff : (midpointNode a N m : ℂ) - x ≠ 0 :=
    sub_ne_zero.mpr (Complex.ofReal_injective.ne hx.symm)
  rw [nystromInterpolant_split_pole lam f a N U m x, mul_add, add_comm]
  congr 1
  calc
    ((midpointNode a N m : ℂ) - x) *
        (lam⁻¹ * ((1 / (Complex.I * Real.pi)) *
          (meshWidth N * (U m / ((midpointNode a N m : ℂ) - x)))))
      = lam⁻¹ * ((1 / (Complex.I * Real.pi)) *
          (meshWidth N * (((midpointNode a N m : ℂ) - x) *
            (U m / ((midpointNode a N m : ℂ) - x))))) := by ring
    _ = lam⁻¹ * ((1 / (Complex.I * Real.pi)) * (meshWidth N * U m)) := by
        rw [mul_div_cancel₀ _ hdiff]

private lemma continuousAt_nystromInterpolant_punctured (lam : ℂ) {f : ℝ → ℂ} (a : ℝ)
    {N M : ℕ} (hN : 1 ≤ N) (U : Fin M → ℂ) (m : Fin M)
    (hf : ContinuousAt f (midpointNode a N m)) :
    ContinuousAt (fun x : ℝ ↦ lam⁻¹ * (f x + (1 / (Complex.I * Real.pi)) *
      ∑ n ∈ Finset.univ.erase m, meshWidth N * (U n / ((midpointNode a N n : ℂ) - x))))
      (midpointNode a N m) := by
  refine continuousAt_const.mul (hf.add (continuousAt_const.mul ?_))
  refine tendsto_finsetSum (Finset.univ.erase m) fun n hn ↦ ?_
  refine continuousAt_const.mul (continuousAt_const.div ?_ ?_)
  · exact (continuous_const.sub Complex.continuous_ofReal).continuousAt
  · have hnm : n ≠ m := Finset.ne_of_mem_erase hn
    have hdiff_real : midpointNode a N n - midpointNode a N m ≠ 0 := by
      rw [midpointNode_sub_midpointNode]
      exact mul_ne_zero (sub_ne_zero.mpr (Nat.cast_injective.ne (Fin.val_ne_of_ne hnm)))
        (meshWidth_pos hN).ne'
    exact_mod_cast hdiff_real

/-- Residue limit of the Nyström interpolant \eqref{E:Ny} at its simple pole $x_m$:
$(x_m - x) u^{(N)}(x) \to \lambda^{-1} \frac{h}{i\pi} U_m$ as $x \to x_m$ ($x \ne x_m$). -/
theorem tendsto_nystromInterpolant_pole_residue (lam : ℂ) {f : ℝ → ℂ} (a : ℝ) {N M : ℕ}
    (hN : 1 ≤ N) (U : Fin M → ℂ) (m : Fin M) (hf : ContinuousAt f (midpointNode a N m)) :
    Tendsto (fun x : ℝ ↦ ((midpointNode a N m : ℂ) - x) * nystromInterpolant lam f a N U x)
      (𝓝[≠] (midpointNode a N m))
      (𝓝 (lam⁻¹ * ((1 / (Complex.I * Real.pi)) * (meshWidth N * U m)))) := by
  have hev : (fun x : ℝ ↦ ((midpointNode a N m : ℂ) - x) * nystromInterpolant lam f a N U x)
      =ᶠ[𝓝[≠] (midpointNode a N m)]
      (fun x : ℝ ↦ lam⁻¹ * ((1 / (Complex.I * Real.pi)) * (meshWidth N * U m)) +
        ((midpointNode a N m : ℂ) - x) * (lam⁻¹ * (f x + (1 / (Complex.I * Real.pi)) *
          ∑ n ∈ Finset.univ.erase m,
            meshWidth N * (U n / ((midpointNode a N n : ℂ) - x))))) :=
    eventually_nhdsWithin_of_forall fun x hx ↦
      midpointNode_sub_mul_nystromInterpolant lam f a N U m hx
  have hsub : Tendsto (fun x : ℝ ↦ (midpointNode a N m : ℂ) - x)
      (𝓝[≠] (midpointNode a N m)) (𝓝 0) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ (midpointNode a N m : ℂ) - x)
        (midpointNode a N m) :=
      (continuous_const.sub Complex.continuous_ofReal).continuousAt
    simpa [sub_self] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hpunct : Tendsto (fun x : ℝ ↦ lam⁻¹ * (f x + (1 / (Complex.I * Real.pi)) *
      ∑ n ∈ Finset.univ.erase m, meshWidth N * (U n / ((midpointNode a N n : ℂ) - x))))
      (𝓝[≠] (midpointNode a N m))
      (𝓝 (lam⁻¹ * (f (midpointNode a N m) + (1 / (Complex.I * Real.pi)) *
        ∑ n ∈ Finset.univ.erase m,
          meshWidth N * (U n / ((midpointNode a N n : ℂ) - midpointNode a N m))))) :=
    (continuousAt_nystromInterpolant_punctured lam a hN U m hf).tendsto.mono_left
      nhdsWithin_le_nhds
  have hmul : Tendsto (fun x : ℝ ↦ ((midpointNode a N m : ℂ) - x) *
      (lam⁻¹ * (f x + (1 / (Complex.I * Real.pi)) *
        ∑ n ∈ Finset.univ.erase m, meshWidth N * (U n / ((midpointNode a N n : ℂ) - x)))))
      (𝓝[≠] (midpointNode a N m)) (𝓝 0) := by
    simpa using hsub.mul hpunct
  have hlim : Tendsto (fun x : ℝ ↦ lam⁻¹ * ((1 / (Complex.I * Real.pi)) * (meshWidth N * U m)) +
      ((midpointNode a N m : ℂ) - x) * (lam⁻¹ * (f x + (1 / (Complex.I * Real.pi)) *
        ∑ n ∈ Finset.univ.erase m, meshWidth N * (U n / ((midpointNode a N n : ℂ) - x)))))
      (𝓝[≠] (midpointNode a N m))
      (𝓝 (lam⁻¹ * ((1 / (Complex.I * Real.pi)) * (meshWidth N * U m)))) := by
    simpa using tendsto_const_nhds.add hmul
  exact hlim.congr' hev.symm

/-- Subtracting the simple pole term at $x_m$ from the Nyström interpolant \eqref{E:Ny} yields
the punctured nodal value as $x \to x_m$ ($x \ne x_m$). -/
theorem tendsto_nystromInterpolant_sub_pole (lam : ℂ) {f : ℝ → ℂ} (a : ℝ) {N M : ℕ}
    (hN : 1 ≤ N) (U : Fin M → ℂ) (m : Fin M) (hf : ContinuousAt f (midpointNode a N m)) :
    Tendsto
      (fun x : ℝ ↦ nystromInterpolant lam f a N U x -
        lam⁻¹ * ((1 / (Complex.I * Real.pi)) *
          (meshWidth N * (U m / ((midpointNode a N m : ℂ) - x)))))
      (𝓝[≠] (midpointNode a N m))
      (𝓝 (lam⁻¹ * (f (midpointNode a N m) + (1 / (Complex.I * Real.pi)) *
        ∑ n ∈ Finset.univ.erase m,
          meshWidth N * (U n / ((midpointNode a N n : ℂ) - midpointNode a N m))))) := by
  have heq :
      (fun x : ℝ ↦ nystromInterpolant lam f a N U x -
        lam⁻¹ * ((1 / (Complex.I * Real.pi)) *
          (meshWidth N * (U m / ((midpointNode a N m : ℂ) - x))))) =
      fun x : ℝ ↦ lam⁻¹ * (f x + (1 / (Complex.I * Real.pi)) *
        ∑ n ∈ Finset.univ.erase m,
          meshWidth N * (U n / ((midpointNode a N n : ℂ) - x))) := by
    ext x
    rw [nystromInterpolant_split_pole lam f a N U m x, add_sub_cancel_right]
  rw [heq]
  exact (continuousAt_nystromInterpolant_punctured lam a hN U m hf).tendsto.mono_left
    nhdsWithin_le_nhds

/-- The punctured Nyström nodal value at $x_m$ ($\lambda \ne 0$, $N \ge 1$) equals $U_m$ if and
only if $U$ satisfies the $m$-th row of the discrete delta–delta system \eqref{E:DDA1D}. -/
theorem nystromInterpolant_node_eq_iff {lam : ℂ} (hlam : lam ≠ 0) (f : ℝ → ℂ) (a : ℝ)
    {N M : ℕ} (hN : 1 ≤ N) (U : Fin M → ℂ) (m : Fin M) :
    lam⁻¹ * (f (midpointNode a N m) + (1 / (Complex.I * Real.pi)) *
      ∑ n ∈ Finset.univ.erase m,
        meshWidth N * (U n / ((midpointNode a N n : ℂ) - midpointNode a N m))) = U m ↔
      lam * U m - (discreteHilbertMatrix M).mulVec U m = f (midpointNode a N m) := by
  rw [quadrature_sum_eq_mulVec a hN U m]
  constructor
  · intro h
    have h1 := congrArg (lam * ·) h
    rw [mul_inv_cancel_left₀ hlam] at h1
    linear_combination -h1
  · intro h
    have h1 : f (midpointNode a N m) + (discreteHilbertMatrix M).mulVec U m = lam * U m := by
      linear_combination -h
    rw [h1, inv_mul_cancel_left₀ hlam]

/-- The punctured limit of the Nyström interpolant \eqref{E:Ny} minus its simple pole at $x_m$
($\lambda \ne 0$, $N \ge 1$) equals $U_m$ if and only if $U$ satisfies the $m$-th row of the
discrete delta–delta system \eqref{E:DDA1D}. -/
theorem tendsto_nystromInterpolant_sub_pole_eq_iff {lam : ℂ} (hlam : lam ≠ 0) {f : ℝ → ℂ}
    (a : ℝ) {N M : ℕ} (hN : 1 ≤ N) (U : Fin M → ℂ) (m : Fin M)
    (hf : ContinuousAt f (midpointNode a N m)) :
    Tendsto
      (fun x : ℝ ↦ nystromInterpolant lam f a N U x -
        lam⁻¹ * ((1 / (Complex.I * Real.pi)) *
          (meshWidth N * (U m / ((midpointNode a N m : ℂ) - x)))))
      (𝓝[≠] (midpointNode a N m)) (𝓝 (U m)) ↔
      lam * U m - (discreteHilbertMatrix M).mulVec U m = f (midpointNode a N m) := by
  rw [← nystromInterpolant_node_eq_iff hlam f a hN U m]
  have ht := tendsto_nystromInterpolant_sub_pole lam a hN U m hf
  constructor
  · intro h
    exact tendsto_nhds_unique ht h
  · intro h
    exact (congrArg 𝓝 h) ▸ ht

/-- Replacing each panel integral in the piecewise constant collocation scheme \eqref{E:Col}
by the one-point midpoint quadrature rule (with $0$ on the diagonal) yields the discrete
delta–delta system \eqref{E:DDA1D} for $N \ge 1$. -/
theorem collocation_quadrature_eq_system (lam : ℂ) (f : ℝ → ℂ) (a : ℝ) {N M : ℕ}
    (hN : 1 ≤ N) (U : Fin M → ℂ) (m : Fin M) :
    (lam * piecewiseConstApprox a N U (midpointNode a N m) -
        (1 / (Complex.I * Real.pi)) * ∑ n : Fin M,
          U n * (if n = m then 0 else
            meshWidth N / ((midpointNode a N n : ℂ) - midpointNode a N m)) =
      f (midpointNode a N m)) ↔
      lam * U m - (discreteHilbertMatrix M).mulVec U m = f (midpointNode a N m) := by
  rw [piecewiseConstApprox_midpointNode a hN U m,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ m)]
  simp only [ite_true, mul_zero, add_zero]
  have hsum : (∑ n ∈ Finset.univ.erase m,
      U n * (if n = m then 0 else
        meshWidth N / ((midpointNode a N n : ℂ) - midpointNode a N m))) =
      ∑ n ∈ Finset.univ.erase m,
        meshWidth N * (U n / ((midpointNode a N n : ℂ) - midpointNode a N m)) := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    simp only [Finset.ne_of_mem_erase hn, ite_false]
    ring
  rw [hsum, quadrature_sum_eq_mulVec a hN U m]

end Papers.arxiv_2303_13693
