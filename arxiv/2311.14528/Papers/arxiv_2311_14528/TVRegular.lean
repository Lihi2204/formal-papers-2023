module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Colombo, Gianluca Crippa, Elio
   Marconi, Laura V. Spinolo, "An overview on the local limit of non-local conservation laws,
   and a new proof of a compactness estimate", arXiv:2311.14528,
   https://arxiv.org/abs/2311.14528. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_14528.WStarLimits
public import Papers.arxiv_2311_14528.TVTrunc

import PaperLib.Analysis.BoundedVariation.EssentialVariation.WholeLine
import Papers.arxiv_2311_14528.NonlocalConvTV
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic

/-!
# Total Variation Estimate for Regular Data (`§4.1`, Steps 1–5)

This module formalizes Section 4.1 (`\S\ref{ss:data}`, Steps 1–5) of `arXiv:2311.14528v1`
(`JEDP20.tex`) for global Lagrangian solutions `(u, w)` under the
regular kernel (`\eqref{e:hpkernel}`) and regular datum (`\eqref{e:hpdato}`) assumptions:

* `truncTotVar_eq_max_gridVariation` (Step 2A): compactness of the admissible `N`-point grid set
  and attainment of `truncTotVar uMinus w0 a b N` for every continuous `w0 : ℝ → ℝ` and `a ≤ b`.
* `truncTVAt` and `truncTotVar_lipschitzOnWith` (Step 2B): global Lipschitz continuity of
  `t ↦ truncTVAt V uMinus uPlus w N t` on `[0, ∞)` via characteristic transport of maximizers.
* `alternating_sum_le_gridVariation` and `truncTotVar_le_at_zero_of_regular` (Steps 3–5):
  monotonicity `truncTVAt ... N t ≤ truncTVAt ... N 0` via Rademacher differentiability,
  `exists_pruned_alt_grid`, `lemma_3_1_hasDerivAt_eq_of_le`, `hasDerivAt_w_comp_charLine`, and
  `two_mul_div_sq_mul_integral_alternating_nonpos`.
* `totalVariationOn_eq_iSup_truncTotVar` (`\eqref{e:suptvN}`),
  `totalVariationOn_wStar_le_of_regular`, and `totalVariationOn_wStar_le_u₀_of_regular`: passage to
  the supremum over `N` yielding `TotVar(w(t)) ≤ TotVar(w(0)) ≤ TotVar(u₀)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_14528

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### Step 2A–2B: Attainment and Lipschitz Regularity of `truncTotVar` -/

section TruncatedVariationCompactness

/-- **Step 2A (`§4.1`)**: for any `uMinus : ℝ`, continuous `w0 : ℝ → ℝ`, `a ≤ b`, and `0 < N`, the
truncated total variation `truncTotVar uMinus w0 a b N` is attained on `IsTruncGrid a b` and the
underlying set of grid variation values is bounded above. -/
theorem truncTotVar_eq_max_gridVariation (uMinus : ℝ) {w0 : ℝ → ℝ} (hw0 : Continuous w0)
    {a b : ℝ} (hab : a ≤ b) {N : ℕ} (hN : 0 < N) :
    ∃ xMax : Fin N → ℝ,
      IsTruncGrid a b xMax ∧
      (∀ y : Fin N → ℝ, IsTruncGrid a b y →
        gridVariation uMinus w0 y ≤ gridVariation uMinus w0 xMax) ∧
      BddAbove { v : ℝ | ∃ x : Fin N → ℝ, IsTruncGrid a b x ∧ gridVariation uMinus w0 x = v } ∧
      truncTotVar uMinus w0 a b N = gridVariation uMinus w0 xMax := by
  let S : Set (Fin N → ℝ) := { x : Fin N → ℝ | IsTruncGrid a b x }
  have hb_mem : (fun _ : Fin N ↦ b) ∈ S :=
    isTruncGrid_iff.mpr ⟨hN, fun _ _ _ ↦ le_rfl, hab, rfl⟩
  have hS_sub : S ⊆ Set.univ.pi (fun _ : Fin N ↦ Icc a b) := by
    intro x hx i _
    rcases isTruncGrid_iff.mp hx with ⟨_, hx_mono, hx0, hxb⟩
    exact ⟨hx0.trans (hx_mono (Fin.mk_le_mk.mpr (Nat.zero_le _))),
      (hx_mono (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt i.2))).trans_eq hxb⟩
  have hS_closed : IsClosed S := by
    have hmono_closed : ∀ i j : Fin N, IsClosed { x : Fin N → ℝ | i ≤ j → x i ≤ x j } := by
      intro i j
      by_cases hij : i ≤ j
      · simpa [hij] using isClosed_le (continuous_apply i) (continuous_apply j)
      · simp [hij]
    have hS_eq : S = (⋂ i : Fin N, ⋂ j : Fin N, { x : Fin N → ℝ | i ≤ j → x i ≤ x j }) ∩
        ({ x : Fin N → ℝ | a ≤ x ⟨0, hN⟩ } ∩
          { x : Fin N → ℝ | x ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ = b }) := by
      ext x
      constructor
      · intro hx
        rcases isTruncGrid_iff.mp hx with ⟨_, hx_mono, hx0, hxb⟩
        exact ⟨mem_iInter.mpr fun i ↦ mem_iInter.mpr fun j hij ↦ hx_mono hij, hx0, hxb⟩
      · rintro ⟨hmono, hx0, hxb⟩
        exact isTruncGrid_iff.mpr
          ⟨hN, fun i j hij ↦ (mem_iInter.mp (mem_iInter.mp hmono i) j) hij, hx0, hxb⟩
    rw [hS_eq]
    refine (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ hmono_closed i j).inter
      ((isClosed_le continuous_const (continuous_apply _)).inter
        (isClosed_eq (continuous_apply _) continuous_const))
  have hS_compact : IsCompact S :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hS_closed hS_sub
  have hcont : Continuous (gridVariation uMinus w0 : (Fin N → ℝ) → ℝ) := by
    have hEq : gridVariation uMinus w0 = fun x : Fin N → ℝ ↦
        |w0 (x ⟨0, hN⟩) - uMinus| +
          ∑ i : Fin (N - 1), |w0 (x ⟨i.1 + 1, by omega⟩) - w0 (x ⟨i.1, by omega⟩)| := by
      ext x; exact gridVariation_of_pos uMinus w0 hN x
    rw [hEq]
    fun_prop
  obtain ⟨xMax, hxMax_mem, hxMax_max⟩ :=
    hS_compact.exists_isMaxOn ⟨fun _ ↦ b, hb_mem⟩ hcont.continuousOn
  have hV_ne :
      { v : ℝ | ∃ x : Fin N → ℝ, IsTruncGrid a b x ∧ gridVariation uMinus w0 x = v }.Nonempty :=
    ⟨gridVariation uMinus w0 (fun _ ↦ b), fun _ ↦ b, hb_mem, rfl⟩
  have hV_bdd :
      BddAbove { v : ℝ | ∃ x : Fin N → ℝ, IsTruncGrid a b x ∧ gridVariation uMinus w0 x = v } := by
    refine ⟨gridVariation uMinus w0 xMax, fun v hv ↦ ?_⟩
    rcases hv with ⟨y, hy, rfl⟩
    exact hxMax_max hy
  refine ⟨xMax, hxMax_mem, fun y hy ↦ hxMax_max hy, hV_bdd, ?_⟩
  rw [truncTotVar_def]
  exact le_antisymm
    (csSup_le hV_ne fun v hv ↦ by rcases hv with ⟨y, hy, rfl⟩; exact hxMax_max hy)
    (le_csSup hV_bdd ⟨xMax, hxMax_mem, rfl⟩)

/-- Time-dependent truncated total variation `g_N(t)` on `[X_ε(t, -N, 0), N + V(u_+) t]`
from `\eqref{e:TVN}`. -/
def truncTVAt (V : ℝ → ℝ) (uMinus uPlus : ℝ) (w : ℝ → ℝ → ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  truncTotVar uMinus (w t) (charLine V w t (-(N : ℝ)) 0) ((N : ℝ) + V uPlus * t) N

/-- Definitional unfolding of `truncTVAt`. -/
theorem truncTVAt_def (V : ℝ → ℝ) (uMinus uPlus : ℝ) (w : ℝ → ℝ → ℝ) (N : ℕ) :
    truncTVAt V uMinus uPlus w N = fun t ↦
      truncTotVar uMinus (w t) (charLine V w t (-(N : ℝ)) 0) ((N : ℝ) + V uPlus * t) N := by
  rfl

/-- Evaluation formula for `truncTVAt`. -/
@[simp]
theorem truncTVAt_apply (V : ℝ → ℝ) (uMinus uPlus : ℝ) (w : ℝ → ℝ → ℝ) (N : ℕ) (t : ℝ) :
    truncTVAt V uMinus uPlus w N t =
      truncTotVar uMinus (w t) (charLine V w t (-(N : ℝ)) 0) ((N : ℝ) + V uPlus * t) N := by
  rfl

private lemma truncTVAt_endpoint_le {V : ℝ → ℝ} {K_V : NNReal} (hV_lip : LipschitzWith K_V V)
    {uPlus R₀ : ℝ} {w : ℝ → ℝ → ℝ} (hw_cont : Continuous (uncurry w))
    {L_w : ℝ} (hLw : 0 ≤ L_w)
    (hw_space : ∀ τ x₁ x₂ : ℝ, |w τ x₁ - w τ x₂| ≤ L_w * |x₁ - x₂|)
    (hX_tail : ∀ t : ℝ, 0 ≤ t → ∀ y : ℝ, R₀ ≤ y → charLine V w t y 0 = y + V uPlus * t)
    {N : ℕ} (hRN : R₀ ≤ (N : ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    charLine V w t (-(N : ℝ)) 0 ≤ (N : ℝ) + V uPlus * t := by
  have hmono := (charLine_exp_bounds_of_lip hV_lip hw_cont hLw hw_space t 0).1.monotone
    (by linarith [Nat.cast_nonneg (α := ℝ) N] : -(N : ℝ) ≤ (N : ℝ))
  rwa [hX_tail t ht (N : ℝ) hRN] at hmono

private lemma truncTVAt_sub_le {V : ℝ → ℝ} {K_V : NNReal} (hV_lip : LipschitzWith K_V V)
    (uMinus uPlus : ℝ) {R₀ : ℝ} {w : ℝ → ℝ → ℝ} (hw_cont : Continuous (uncurry w))
    {L_w M_V : ℝ} (hLw : 0 ≤ L_w) (hMV : 0 ≤ M_V)
    (hw_lip : ∀ t₁ t₂ x₁ x₂ : ℝ, |w t₁ x₁ - w t₂ x₂| ≤ L_w * (|x₁ - x₂| + M_V * |t₁ - t₂|))
    (hV_bd : ∀ τ x : ℝ, |V (w τ x)| ≤ M_V)
    (hX_tail : ∀ t : ℝ, 0 ≤ t → ∀ y : ℝ, R₀ ≤ y → charLine V w t y 0 = y + V uPlus * t)
    {N : ℕ} (hN : 0 < N) (hRN : R₀ ≤ (N : ℝ))
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    truncTVAt V uMinus uPlus w N t₂ - truncTVAt V uMinus uPlus w N t₁ ≤
      2 * (N : ℝ) * (2 * L_w * M_V) * |t₂ - t₁| := by
  have hw_space : ∀ τ x₁ x₂ : ℝ, |w τ x₁ - w τ x₂| ≤ L_w * |x₁ - x₂| := fun τ x₁ x₂ ↦ by
    simpa only [sub_self, abs_zero, mul_zero, add_zero] using hw_lip τ τ x₁ x₂
  have hw1 : Continuous (w t₁) := hw_cont.comp (continuous_const.prodMk continuous_id)
  have hw2 : Continuous (w t₂) := hw_cont.comp (continuous_const.prodMk continuous_id)
  have hab1 := truncTVAt_endpoint_le hV_lip hw_cont hLw hw_space hX_tail hRN ht₁
  have hab2 := truncTVAt_endpoint_le hV_lip hw_cont hLw hw_space hX_tail hRN ht₂
  obtain ⟨_, _, _, hbdd1, _⟩ := truncTotVar_eq_max_gridVariation uMinus hw1 hab1 hN
  obtain ⟨xMax₂, hxMax₂_mem, _, _, htot2⟩ :=
    truncTotVar_eq_max_gridVariation uMinus hw2 hab2 hN
  let y : Fin N → ℝ := fun i ↦ charLine V w t₁ (xMax₂ i) t₂
  have hy_mem : IsTruncGrid (charLine V w t₁ (-(N : ℝ)) 0) ((N : ℝ) + V uPlus * t₁) y := by
    rcases isTruncGrid_iff.mp hxMax₂_mem with ⟨_, hx_mono, hx0, hxb⟩
    have hmono12 := (charLine_exp_bounds_of_lip hV_lip hw_cont hLw hw_space t₁ t₂).1.monotone
    refine isTruncGrid_iff.mpr ⟨hN, fun i j hij ↦ hmono12 (hx_mono hij), ?_, ?_⟩
    · have h0 := hmono12 hx0
      dsimp only at h0
      rwa [charLine_comp_of_lip hV_lip hw_cont hw_space 0 t₂ t₁ (-(N : ℝ))] at h0
    · dsimp [y]
      rw [hxb, ← hX_tail t₂ ht₂ (N : ℝ) hRN,
        charLine_comp_of_lip hV_lip hw_cont hw_space 0 t₂ t₁ (N : ℝ),
        hX_tail t₁ ht₁ (N : ℝ) hRN]
  have hy_le : gridVariation uMinus (w t₁) y ≤ truncTVAt V uMinus uPlus w N t₁ := by
    rw [truncTVAt_apply, truncTotVar_def]
    exact le_csSup hbdd1 ⟨y, hy_mem, rfl⟩
  let E : ℝ := 2 * L_w * M_V * |t₂ - t₁|
  have hE_nn : 0 ≤ E := by positivity
  have hpt : ∀ z : ℝ, |w t₂ z - w t₁ (charLine V w t₁ z t₂)| ≤ E := fun z ↦ by
    have htime := charLine_time_diff_le hV_lip hw_cont hw_space hV_bd t₁ z t₂
    rw [abs_sub_comm (charLine V w t₁ z t₂) z, abs_sub_comm t₁ t₂] at htime
    calc |w t₂ z - w t₁ (charLine V w t₁ z t₂)|
        ≤ L_w * (|z - charLine V w t₁ z t₂| + M_V * |t₂ - t₁|) :=
          hw_lip t₂ t₁ z (charLine V w t₁ z t₂)
      _ ≤ L_w * (M_V * |t₂ - t₁| + M_V * |t₂ - t₁|) := by gcongr
      _ = E := by dsimp [E]; ring
  have hfirst :
      |w t₂ (xMax₂ ⟨0, hN⟩) - uMinus| - |w t₁ (y ⟨0, hN⟩) - uMinus| ≤ E := by
    have h1 : |w t₂ (xMax₂ ⟨0, hN⟩) - uMinus| - |w t₁ (y ⟨0, hN⟩) - uMinus| ≤
        |w t₂ (xMax₂ ⟨0, hN⟩) - w t₁ (y ⟨0, hN⟩)| := by
      have := abs_sub_abs_le_abs_sub (w t₂ (xMax₂ ⟨0, hN⟩) - uMinus) (w t₁ (y ⟨0, hN⟩) - uMinus)
      rwa [sub_sub_sub_cancel_right] at this
    exact h1.trans (hpt (xMax₂ ⟨0, hN⟩))
  have hstep : ∀ i : Fin (N - 1),
      |w t₂ (xMax₂ ⟨i.1 + 1, by omega⟩) - w t₂ (xMax₂ ⟨i.1, by omega⟩)| -
        |w t₁ (y ⟨i.1 + 1, by omega⟩) - w t₁ (y ⟨i.1, by omega⟩)| ≤ 2 * E := fun i ↦ by
    have h1 := abs_sub_abs_le_abs_sub
      (w t₂ (xMax₂ ⟨i.1 + 1, by omega⟩) - w t₂ (xMax₂ ⟨i.1, by omega⟩))
      (w t₁ (y ⟨i.1 + 1, by omega⟩) - w t₁ (y ⟨i.1, by omega⟩))
    have h2 : |(w t₂ (xMax₂ ⟨i.1 + 1, by omega⟩) - w t₂ (xMax₂ ⟨i.1, by omega⟩)) -
        (w t₁ (y ⟨i.1 + 1, by omega⟩) - w t₁ (y ⟨i.1, by omega⟩))| ≤
        |w t₂ (xMax₂ ⟨i.1 + 1, by omega⟩) - w t₁ (y ⟨i.1 + 1, by omega⟩)| +
          |w t₂ (xMax₂ ⟨i.1, by omega⟩) - w t₁ (y ⟨i.1, by omega⟩)| := by
      rw [show (w t₂ (xMax₂ ⟨i.1 + 1, by omega⟩) - w t₂ (xMax₂ ⟨i.1, by omega⟩)) -
          (w t₁ (y ⟨i.1 + 1, by omega⟩) - w t₁ (y ⟨i.1, by omega⟩)) =
          (w t₂ (xMax₂ ⟨i.1 + 1, by omega⟩) - w t₁ (y ⟨i.1 + 1, by omega⟩)) -
          (w t₂ (xMax₂ ⟨i.1, by omega⟩) - w t₁ (y ⟨i.1, by omega⟩)) by ring]
      exact abs_sub _ _
    linarith [hpt (xMax₂ ⟨i.1 + 1, by omega⟩), hpt (xMax₂ ⟨i.1, by omega⟩)]
  have hsum_le : (∑ i : Fin (N - 1),
      (|w t₂ (xMax₂ ⟨i.1 + 1, by omega⟩) - w t₂ (xMax₂ ⟨i.1, by omega⟩)| -
        |w t₁ (y ⟨i.1 + 1, by omega⟩) - w t₁ (y ⟨i.1, by omega⟩)|)) ≤
      ((N - 1 : ℕ) : ℝ) * (2 * E) := by
    calc (∑ i : Fin (N - 1),
          (|w t₂ (xMax₂ ⟨i.1 + 1, by omega⟩) - w t₂ (xMax₂ ⟨i.1, by omega⟩)| -
            |w t₁ (y ⟨i.1 + 1, by omega⟩) - w t₁ (y ⟨i.1, by omega⟩)|))
        ≤ ∑ _i : Fin (N - 1), (2 * E) := Finset.sum_le_sum fun i _ ↦ hstep i
      _ = ((N - 1 : ℕ) : ℝ) * (2 * E) := by simp
  have hdiff_grid : gridVariation uMinus (w t₂) xMax₂ - gridVariation uMinus (w t₁) y ≤
      2 * (N : ℝ) * E / 1 := by
    rw [gridVariation_of_pos uMinus (w t₂) hN, gridVariation_of_pos uMinus (w t₁) hN]
    have hsplit : (|w t₂ (xMax₂ ⟨0, hN⟩) - uMinus| +
        ∑ i : Fin (N - 1), |w t₂ (xMax₂ ⟨i.1 + 1, by omega⟩) - w t₂ (xMax₂ ⟨i.1, by omega⟩)|) -
        (|w t₁ (y ⟨0, hN⟩) - uMinus| +
          ∑ i : Fin (N - 1), |w t₁ (y ⟨i.1 + 1, by omega⟩) - w t₁ (y ⟨i.1, by omega⟩)|) =
        (|w t₂ (xMax₂ ⟨0, hN⟩) - uMinus| - |w t₁ (y ⟨0, hN⟩) - uMinus|) +
          ∑ i : Fin (N - 1),
            (|w t₂ (xMax₂ ⟨i.1 + 1, by omega⟩) - w t₂ (xMax₂ ⟨i.1, by omega⟩)| -
              |w t₁ (y ⟨i.1 + 1, by omega⟩) - w t₁ (y ⟨i.1, by omega⟩)|) := by
      rw [Finset.sum_sub_distrib]; ring
    have hNcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hN
    rw [hsplit, div_one]
    have hbd_E : E + ((N - 1 : ℕ) : ℝ) * (2 * E) ≤ 2 * (N : ℝ) * E := by
      nlinarith [hE_nn]
    linarith [hfirst, hsum_le, hbd_E]
  calc truncTVAt V uMinus uPlus w N t₂ - truncTVAt V uMinus uPlus w N t₁
      ≤ gridVariation uMinus (w t₂) xMax₂ - gridVariation uMinus (w t₁) y := by
        rw [truncTVAt_apply, htot2]; linarith
    _ ≤ 2 * (N : ℝ) * E := by simpa only [div_one] using hdiff_grid
    _ = 2 * (N : ℝ) * (2 * L_w * M_V) * |t₂ - t₁| := by dsimp [E]; ring

/-- **Step 2B (`§4.1`)**: for `0 < N` and `R₀ ≤ N`, `truncTVAt V uMinus uPlus w N` is Lipschitz on
`[0, ∞)` with Lipschitz constant `2 * N * (2 * L_w * M_V)`. -/
theorem truncTotVar_lipschitzOnWith {V : ℝ → ℝ} {K_V : NNReal} (hV_lip : LipschitzWith K_V V)
    (uMinus uPlus : ℝ) {R₀ : ℝ} {w : ℝ → ℝ → ℝ} (hw_cont : Continuous (uncurry w))
    {L_w M_V : ℝ} (hLw : 0 ≤ L_w) (hMV : 0 ≤ M_V)
    (hw_lip : ∀ t₁ t₂ x₁ x₂ : ℝ, |w t₁ x₁ - w t₂ x₂| ≤ L_w * (|x₁ - x₂| + M_V * |t₁ - t₂|))
    (hV_bd : ∀ τ x : ℝ, |V (w τ x)| ≤ M_V)
    (hX_tail : ∀ t : ℝ, 0 ≤ t → ∀ y : ℝ, R₀ ≤ y → charLine V w t y 0 = y + V uPlus * t)
    {N : ℕ} (hN : 0 < N) (hRN : R₀ ≤ (N : ℝ)) :
    LipschitzOnWith ⟨2 * (N : ℝ) * (2 * L_w * M_V), by positivity⟩
      (truncTVAt V uMinus uPlus w N) (Ici (0 : ℝ)) := by
  intro t₁ ht₁ t₂ ht₂
  let K : NNReal := ⟨2 * (N : ℝ) * (2 * L_w * M_V), by positivity⟩
  change edist (truncTVAt V uMinus uPlus w N t₁) (truncTVAt V uMinus uPlus w N t₂) ≤
    (K : ℝ≥0∞) * edist t₁ t₂
  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, ENNReal.coe_nnreal_eq,
    ← ENNReal.ofReal_mul K.coe_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := truncTVAt_sub_le hV_lip uMinus uPlus hw_cont hLw hMV hw_lip hV_bd hX_tail
    hN hRN ht₂ ht₁
  have h2 := truncTVAt_sub_le hV_lip uMinus uPlus hw_cont hLw hMV hw_lip hV_bd hX_tail
    hN hRN ht₁ ht₂
  rw [abs_sub_comm t₂ t₁] at h2
  change |truncTVAt V uMinus uPlus w N t₁ - truncTVAt V uMinus uPlus w N t₂| ≤
    2 * (N : ℝ) * (2 * L_w * M_V) * |t₁ - t₂|
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end TruncatedVariationCompactness

/-! ### Steps 3–5: Monotonicity of Truncated Total Variation (`g_N(t) ≤ g_N(0)`) -/

section AlternatingSumAndMonotonicity

private theorem alternating_telescope_sum' (uMinus s : ℝ) (f : ℕ → ℝ) (n : ℕ) :
    s * (f 0 - uMinus) + ∑ i ∈ Finset.range n, (-1 : ℝ) ^ (i + 1) * s * (f (i + 1) - f i) =
      s * (-uMinus + (-1 : ℝ) ^ n * f n) +
        2 * s * ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * f i := by
  induction n with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, pow_zero]; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ,
      show (-1 : ℝ) ^ (n + 1) = -((-1 : ℝ) ^ n) by rw [pow_succ]; ring]
    linarith

/-- Pure algebraic upper bound: for any `s ∈ {1, -1}` and any `m`-point tuple `z`, the
signed alternating sum matches `gridVariation uMinus w0 z` from below without sign assumptions on
increments of `w0 ∘ z`. -/
theorem alternating_sum_le_gridVariation (uMinus : ℝ) (w0 : ℝ → ℝ) {m : ℕ} (hm : 0 < m)
    (z : Fin m → ℝ) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    s * (-uMinus + (-1 : ℝ) ^ (m - 1) * w0 (z ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩)) +
      2 * s * ∑ i : Fin (m - 1), (-1 : ℝ) ^ i.1 * w0 (z ⟨i.1, by omega⟩) ≤
      gridVariation uMinus w0 z := by
  have hunit_mul_le : ∀ c a : ℝ, (c = 1 ∨ c = -1) → c * a ≤ |a| := fun c a hc ↦ by
    rcases hc with rfl | rfl
    · simpa using le_abs_self a
    · simpa using neg_le_abs a
  let f : ℕ → ℝ := fun k ↦ if hk : k < m then w0 (z ⟨k, hk⟩) else 0
  have hf0 : w0 (z ⟨0, hm⟩) = f 0 := by simp [f, hm]
  have hflast : w0 (z ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) = f (m - 1) := by
    simp [f, Nat.sub_lt hm one_pos]
  have hfsum : (∑ i : Fin (m - 1), (-1 : ℝ) ^ i.1 * w0 (z ⟨i.1, by omega⟩)) =
      ∑ i ∈ Finset.range (m - 1), (-1 : ℝ) ^ i * f i := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [f, show i.1 < m by omega]
  rw [hflast, hfsum, ← alternating_telescope_sum' uMinus s f (m - 1),
    gridVariation_of_pos uMinus w0 hm, hf0]
  refine add_le_add (hunit_mul_le s (f 0 - uMinus) hs) ?_
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hpow : (-1 : ℝ) ^ (i.1 + 1) * s = 1 ∨ (-1 : ℝ) ^ (i.1 + 1) * s = -1 := by
    rcases neg_one_pow_eq_or ℝ (i.1 + 1) with h | h <;> rcases hs with h2 | h2 <;> simp [h, h2]
  have hsub : f (i.1 + 1) - f i.1 =
      w0 (z ⟨i.1 + 1, by omega⟩) - w0 (z ⟨i.1, by omega⟩) := by
    simp [f, show i.1 < m by omega, show i.1 + 1 < m by omega]
  rw [hsub]
  exact hunit_mul_le ((-1 : ℝ) ^ (i.1 + 1) * s)
    (w0 (z ⟨i.1 + 1, by omega⟩) - w0 (z ⟨i.1, by omega⟩)) hpow

/-- **Steps 3–5 (`§4.1`)**: for `0 < N`, `R₀ ≤ N`, and every `t ≥ 0`,
`truncTVAt V uMinus uPlus w N t ≤ truncTVAt V uMinus uPlus w N 0`. -/
theorem truncTotVar_le_at_zero_of_regular {ε : ℝ} (hε : 0 < ε)
    {V : ℝ → ℝ} {K_V : NNReal} (hV_lip : LipschitzWith K_V V) (hV_anti : Antitone V)
    {η : ℝ → ℝ} (hη : IsAdmissibleKernel η) (hη_conv : IsConvexKernel η)
    (hη_reg : IsRegularKernel η)
    {u₀ : ℝ → ℝ} (hu₀_meas : AEStronglyMeasurable u₀ volume)
    (hu₀_bd : ∀ᵐ y : ℝ ∂volume, 0 ≤ u₀ y ∧ u₀ y ≤ 1)
    (uMinus uPlus : ℝ) {R₀ : ℝ}
    {u w : ℝ → ℝ → ℝ} (hw_cont : Continuous (uncurry w))
    {L_w M_V : ℝ} (hLw : 0 ≤ L_w) (hMV : 0 ≤ M_V)
    (hw_lip : ∀ t₁ t₂ x₁ x₂ : ℝ, |w t₁ x₁ - w t₂ x₂| ≤ L_w * (|x₁ - x₂| + M_V * |t₁ - t₂|))
    (hV_bd : ∀ τ x : ℝ, |V (w τ x)| ≤ M_V)
    (hu_props : ∀ t : ℝ, 0 ≤ t →
      AEStronglyMeasurable (u t) volume ∧
      (∀ᵐ x ∂volume, 0 ≤ u t x ∧ u t x ≤ 1) ∧
      (∀ x : ℝ, nonlocalConv ε η (u t) x = w t x) ∧
      (∀ a b : ℝ, a ≤ b →
        ∫ x in a..b, u t x = ∫ y in (charLine V w 0 a t)..(charLine V w 0 b t), u₀ y))
    (hX_tail : ∀ t : ℝ, 0 ≤ t → ∀ y : ℝ, R₀ ≤ y → charLine V w t y 0 = y + V uPlus * t)
    (hw_tail : ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, R₀ + V uPlus * t ≤ x → w t x = uPlus)
    {N : ℕ} (hN : 0 < N) (hRN : R₀ ≤ (N : ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    truncTVAt V uMinus uPlus w N t ≤ truncTVAt V uMinus uPlus w N 0 := by
  let g : ℝ → ℝ := truncTVAt V uMinus uPlus w N
  have hw_space : ∀ τ x₁ x₂ : ℝ, |w τ x₁ - w τ x₂| ≤ L_w * |x₁ - x₂| := fun τ x₁ x₂ ↦ by
    simpa only [sub_self, abs_zero, mul_zero, add_zero] using hw_lip τ τ x₁ x₂
  have hg_lip := truncTotVar_lipschitzOnWith hV_lip uMinus uPlus hw_cont hLw hMV hw_lip hV_bd
    hX_tail hN hRN
  have hAC : AbsolutelyContinuousOnInterval g 0 t :=
    (hg_lip.mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)).absolutelyContinuousOnInterval
  have hderiv_nonpos : ∀ t₀ ∈ Ioo (0 : ℝ) t, DifferentiableAt ℝ g t₀ → deriv g t₀ ≤ 0 := by
    intro t₀ ht₀ hdiff
    have hw_t0 : Continuous (w t₀) := hw_cont.comp (continuous_const.prodMk continuous_id)
    have hab0 := truncTVAt_endpoint_le hV_lip hw_cont hLw hw_space hX_tail hRN ht₀.1.le
    obtain ⟨xMax, hxMax_mem, hxMax_max, _, htot0⟩ :=
      truncTotVar_eq_max_gridVariation uMinus hw_t0 hab0 hN
    obtain ⟨m, hm, hmN, x, s, hs, hx_strict, hx0, hxb, hvar, h0, hEven, hOdd⟩ :=
      exists_pruned_alt_grid uMinus (w t₀) hN hab0 hxMax_mem hxMax_max
    let f : ℝ → ℝ := fun τ ↦ s * (-uMinus + (-1 : ℝ) ^ (m - 1) * uPlus) +
      2 * s * ∑ i : Fin (m - 1), (-1 : ℝ) ^ i.1 * w τ (charLine V w τ (x ⟨i.1, by omega⟩) t₀)
    have hle : ∀ τ ∈ Ioo (0 : ℝ) t, f τ ≤ g τ := fun τ hτ ↦ by
      let z : Fin m → ℝ := fun i ↦ charLine V w τ (x i) t₀
      have hz_mono := (charLine_exp_bounds_of_lip hV_lip hw_cont hLw hw_space τ t₀).1.monotone
      have hz_grid :
          IsTruncGrid (charLine V w τ (-(N : ℝ)) 0) ((N : ℝ) + V uPlus * τ) z := by
        refine isTruncGrid_iff.mpr ⟨hm, fun i j hij ↦ hz_mono (hx_strict.monotone hij), ?_, ?_⟩
        · have h1 := hz_mono hx0
          dsimp only at h1
          rwa [charLine_comp_of_lip hV_lip hw_cont hw_space 0 t₀ τ (-(N : ℝ))] at h1
        · dsimp [z]
          rw [hxb, ← hX_tail t₀ ht₀.1.le (N : ℝ) hRN,
            charLine_comp_of_lip hV_lip hw_cont hw_space 0 t₀ τ (N : ℝ),
            hX_tail τ hτ.1.le (N : ℝ) hRN]
      have hz_last : w τ (z ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) = uPlus := by
        have hzb : z ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ = (N : ℝ) + V uPlus * τ :=
          (isTruncGrid_iff.mp hz_grid).2.2.2
        rw [hzb]
        exact hw_tail τ hτ.1.le _ (by linarith)
      have hf_le_grid : f τ ≤ gridVariation uMinus (w τ) z := by
        have hsum := alternating_sum_le_gridVariation uMinus (w τ) hm z hs
        rw [hz_last] at hsum
        exact hsum
      obtain ⟨y, hy_mem, hy_var⟩ := exists_padded_grid_of_le uMinus (w τ) hm hmN hz_grid
      have hw_τ : Continuous (w τ) := hw_cont.comp (continuous_const.prodMk continuous_id)
      have hab_τ := truncTVAt_endpoint_le hV_lip hw_cont hLw hw_space hX_tail hRN hτ.1.le
      obtain ⟨_, _, _, hbdd_τ, _⟩ := truncTotVar_eq_max_gridVariation uMinus hw_τ hab_τ hN
      have hy_le_g : gridVariation uMinus (w τ) y ≤ g τ := by
        dsimp [g]; rw [truncTVAt_apply, truncTotVar_def]
        exact le_csSup hbdd_τ ⟨y, hy_mem, rfl⟩
      linarith
    have heq : f t₀ = g t₀ := by
      have hx_last : w t₀ (x ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) = uPlus := by
        rw [hxb]; exact hw_tail t₀ ht₀.1.le _ (by linarith)
      have hgrid_eq :=
        gridVariation_eq_alternating_sum uMinus (w t₀) hm x s hx_strict.monotone hs h0 hEven hOdd
      rw [hx_last] at hgrid_eq
      calc f t₀
          = s * (-uMinus + (-1 : ℝ) ^ (m - 1) * uPlus) +
              2 * s * ∑ i : Fin (m - 1), (-1 : ℝ) ^ i.1 * w t₀ (x ⟨i.1, by omega⟩) := by
            dsimp [f]; simp_rw [charLine_self]
        _ = gridVariation uMinus (w t₀) x := hgrid_eq.symm
        _ = g t₀ := by dsimp [g]; rw [truncTVAt_apply, htot0, hvar]
    have hd_i : ∀ i : Fin (m - 1),
        IntegrableOn (fun y : ℝ ↦ deriv η ((x ⟨i.1, by omega⟩ - y) / ε) *
            (V (w t₀ (x ⟨i.1, by omega⟩)) - V (w t₀ y)) * u t₀ y)
          (Ioi (x ⟨i.1, by omega⟩)) volume ∧
        HasDerivAt (fun τ : ℝ ↦ w τ (charLine V w τ (x ⟨i.1, by omega⟩) t₀))
          ((1 / ε ^ 2) * ∫ y in Ioi (x ⟨i.1, by omega⟩),
            deriv η ((x ⟨i.1, by omega⟩ - y) / ε) *
              (V (w t₀ (x ⟨i.1, by omega⟩)) - V (w t₀ y)) * u t₀ y) t₀ := fun i ↦
      hasDerivAt_w_comp_charLine hε hV_lip hη hη_conv hη_reg hu₀_meas hu₀_bd hw_cont hLw
        hw_space hu_props ht₀.1 (x ⟨i.1, by omega⟩)
    let I_int (i : Fin (m - 1)) : ℝ :=
      ∫ y in Ioi (x ⟨i.1, by omega⟩),
        deriv η ((x ⟨i.1, by omega⟩ - y) / ε) *
          (V (w t₀ (x ⟨i.1, by omega⟩)) - V (w t₀ y)) * u t₀ y
    let f' : ℝ := 2 * s / ε ^ 2 * ∑ i : Fin (m - 1), (-1 : ℝ) ^ i.1 * I_int i
    have hf_deriv : HasDerivAt f f' t₀ := by
      have hf_sum : HasDerivAt
          (fun τ ↦ ∑ i : Fin (m - 1),
            (-1 : ℝ) ^ i.1 * w τ (charLine V w τ (x ⟨i.1, by omega⟩) t₀))
          (∑ i : Fin (m - 1), (-1 : ℝ) ^ i.1 * ((1 / ε ^ 2) * I_int i)) t₀ :=
        HasDerivAt.fun_sum fun i _ ↦ (hd_i i).2.const_mul ((-1 : ℝ) ^ i.1)
      refine ((hf_sum.const_mul (2 * s)).const_add _).congr_deriv ?_
      have hfactor : ∑ i : Fin (m - 1), (-1 : ℝ) ^ i.1 * ((1 / ε ^ 2) * I_int i) =
          (1 / ε ^ 2) * ∑ i : Fin (m - 1), (-1 : ℝ) ^ i.1 * I_int i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hfactor]
      dsimp [f']; ring
    have hf'_eq : f' = deriv g t₀ :=
      lemma_3_1_hasDerivAt_eq_of_le isOpen_Ioo hle ht₀ hf_deriv hdiff.hasDerivAt heq
    have hw_tail_x : ∀ y ∈ Ioi (x ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩),
        w t₀ y = w t₀ (x ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) := fun y hy ↦ by
      rw [hxb] at hy ⊢
      rw [hw_tail t₀ ht₀.1.le y (by linarith [mem_Ioi.mp hy]),
        hw_tail t₀ ht₀.1.le ((N : ℝ) + V uPlus * t₀) (by linarith)]
    have hf'_nonpos : f' ≤ 0 :=
      two_mul_div_sq_mul_integral_alternating_nonpos hε hm (w t₀) (u t₀) s hx_strict hV_anti
        (fun _ hz ↦ hη_reg.deriv_nonneg_of_neg hη hz)
        (hη_reg.monotoneOn_deriv_of_convex hη_conv) hs hEven hOdd
        ((hu_props t₀ ht₀.1.le).2.1.mono fun _ h ↦ h.1) hw_tail_x (fun k ↦ (hd_i k).1)
    exact hf'_eq ▸ hf'_nonpos
  have hIoo_ae : ∀ᵐ τ ∂(volume.restrict (Ioc 0 t)), τ ∈ Ioo (0 : ℝ) t := by
    have hnet : ∀ᵐ τ ∂volume, τ ≠ t := ae_iff.mpr (by simp)
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hnet] with τ hτ hne
    exact ⟨hτ.1, lt_of_le_of_ne hτ.2 hne⟩
  have hderiv_ae : ∀ᵐ τ ∂(volume.restrict (Ioc 0 t)), deriv g τ ≤ 0 := by
    filter_upwards [ae_restrict_of_ae hAC.ae_differentiableAt, hIoo_ae] with τ hτ_diff hτ_mem
    exact hderiv_nonpos τ hτ_mem (hτ_diff (by rw [uIcc_of_le ht]; exact Ioo_subset_Icc_self hτ_mem))
  have hint_nonpos : g t - g 0 ≤ 0 := by
    rw [← hAC.integral_deriv_eq_sub, intervalIntegral.integral_of_le ht]
    exact integral_nonpos_of_ae hderiv_ae
  exact sub_nonpos.mp hint_nonpos

end AlternatingSumAndMonotonicity

/-! ### Passage to `N → ∞` (`\eqref{e:suptvN}`) and Main Section 4.1 Estimates -/

section WholeLineVariationLimit

/-- **Identity `\eqref{e:suptvN}` (`§4.1`)**: for every `t ≥ 0` and `N₀ : ℕ` with `R₀ ≤ N₀`,
the whole-line distributional total variation of `w t` equals
`⨆ k : ℕ, ENNReal.ofReal (truncTVAt V uMinus uPlus w (N₀ + k) t)`. -/
theorem totalVariationOn_eq_iSup_truncTotVar {ε : ℝ} (hε : 0 < ε)
    {V : ℝ → ℝ} {K_V : NNReal} (hV_lip : LipschitzWith K_V V)
    {η : ℝ → ℝ} (hη : IsAdmissibleKernel η)
    {u₀ : ℝ → ℝ} (hu₀_meas : AEStronglyMeasurable u₀ volume)
    (hu₀_bd : ∀ᵐ y : ℝ ∂volume, 0 ≤ u₀ y ∧ u₀ y ≤ 1)
    {uMinus : ℝ} (huMinus_bd : 0 ≤ uMinus ∧ uMinus ≤ 1)
    (huMinus_lim : Tendsto u₀ (𝓟 (approxContSet u₀ univ) ⊓ atBot) (𝓝 uMinus))
    (uPlus : ℝ) {R₀ : ℝ}
    {u w : ℝ → ℝ → ℝ} (hw_bd : ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, 0 ≤ w t x ∧ w t x ≤ 1)
    (hw_cont : Continuous (uncurry w))
    {L_w M_V : ℝ} (hLw : 0 ≤ L_w) (hMV : 0 ≤ M_V)
    (hw_lip : ∀ t₁ t₂ x₁ x₂ : ℝ, |w t₁ x₁ - w t₂ x₂| ≤ L_w * (|x₁ - x₂| + M_V * |t₁ - t₂|))
    (hV_bd : ∀ τ x : ℝ, |V (w τ x)| ≤ M_V)
    (hu_props : ∀ t : ℝ, 0 ≤ t →
      AEStronglyMeasurable (u t) volume ∧
      (∀ᵐ x ∂volume, 0 ≤ u t x ∧ u t x ≤ 1) ∧
      (∀ x : ℝ, nonlocalConv ε η (u t) x = w t x) ∧
      (∀ a b : ℝ, a ≤ b →
        ∫ x in a..b, u t x = ∫ y in (charLine V w 0 a t)..(charLine V w 0 b t), u₀ y))
    (hX_tail : ∀ t : ℝ, 0 ≤ t → ∀ y : ℝ, R₀ ≤ y → charLine V w t y 0 = y + V uPlus * t)
    {N₀ : ℕ} (hRN₀ : R₀ ≤ (N₀ : ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    TauCeti.totalVariationOn volume ⊤ (w t) =
      ⨆ k : ℕ, ENNReal.ofReal (truncTVAt V uMinus uPlus w (N₀ + k) t) := by
  have hw_space : ∀ τ x₁ x₂ : ℝ, |w τ x₁ - w τ x₂| ≤ L_w * |x₁ - x₂| := fun τ x₁ x₂ ↦ by
    simpa only [sub_self, abs_zero, mul_zero, add_zero] using hw_lip τ τ x₁ x₂
  have hw_t : Continuous (w t) := hw_cont.comp (continuous_const.prodMk continuous_id)
  rw [TauCeti.totalVariationOn_top_eq_eVariationOn_of_continuous hw_t]
  refine le_antisymm ?_ ?_
  · rw [eVariationOn]
    refine iSup_le fun ⟨n, uSeq, hu_mono, _⟩ ↦ ?_
    let B : ℝ := max (|uSeq 0| + M_V * t) (|uSeq n| + |V uPlus| * t)
    let k : ℕ := ⌈B⌉₊ + (n + 2)
    let N : ℕ := N₀ + k
    have hRN : R₀ ≤ (N : ℝ) := hRN₀.trans (by exact_mod_cast Nat.le_add_right N₀ k)
    have hm_pos : 0 < n + 2 := Nat.succ_pos _
    have hmN : n + 2 ≤ N := by dsimp [N, k]; omega
    have hBN : B ≤ (N : ℝ) := by
      have hBk : B ≤ (k : ℝ) :=
        (Nat.le_ceil B).trans (by exact_mod_cast Nat.le_add_right ⌈B⌉₊ (n + 2))
      exact hBk.trans (by exact_mod_cast Nat.le_add_left k N₀)
    have ha_le : charLine V w t (-(N : ℝ)) 0 ≤ uSeq 0 := by
      have htime := charLine_time_diff_le hV_lip hw_cont hw_space hV_bd t (-(N : ℝ)) 0
      rw [sub_zero, abs_of_nonneg ht] at htime
      have h1 : charLine V w t (-(N : ℝ)) 0 ≤ -(N : ℝ) + M_V * t := by
        linarith [(abs_le.mp htime).2]
      have h2 : |uSeq 0| + M_V * t ≤ (N : ℝ) := (le_max_left _ _).trans hBN
      linarith [neg_le_abs (uSeq 0)]
    have hb_ge : uSeq n ≤ (N : ℝ) + V uPlus * t := by
      have h1 : |uSeq n| + |V uPlus| * t ≤ (N : ℝ) := (le_max_right _ _).trans hBN
      have h2 : -(V uPlus * t) ≤ |V uPlus| * t := by
        rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (neg_le_abs _) ht
      linarith [le_abs_self (uSeq n)]
    let x : Fin (n + 2) → ℝ := fun i ↦ if i.1 ≤ n then uSeq i.1 else (N : ℝ) + V uPlus * t
    have hx_grid :
        IsTruncGrid (charLine V w t (-(N : ℝ)) 0) ((N : ℝ) + V uPlus * t) x := by
      refine isTruncGrid_iff.mpr ⟨hm_pos, fun i j hij ↦ ?_, ?_, ?_⟩
      · have hij' : i.1 ≤ j.1 := Fin.mk_le_mk.mp hij
        dsimp [x]
        split_ifs with hi hj hj
        · exact hu_mono hij'
        · exact (hu_mono hi).trans hb_ge
        · omega
        · exact le_rfl
      · simpa [x] using ha_le
      · simp [x]
    have hsum_le_grid :
        (∑ i ∈ Finset.range n, |w t (uSeq (i + 1)) - w t (uSeq i)|) ≤
          gridVariation uMinus (w t) x := by
      let d : ℕ → ℝ := fun j ↦ if hj : j + 1 < n + 2 then
        |w t (x ⟨j + 1, hj⟩) - w t (x ⟨j, by omega⟩)| else 0
      have hsum_split : (∑ i : Fin ((n + 2) - 1),
          |w t (x ⟨i.1 + 1, by omega⟩) - w t (x ⟨i.1, by omega⟩)|) =
          (∑ i ∈ Finset.range n, |w t (uSeq (i + 1)) - w t (uSeq i)|) +
            |w t (x ⟨n + 1, by omega⟩) - w t (x ⟨n, by omega⟩)| := by
        calc (∑ i : Fin ((n + 2) - 1),
              |w t (x ⟨i.1 + 1, by omega⟩) - w t (x ⟨i.1, by omega⟩)|)
            = ∑ i : Fin ((n + 2) - 1), d i.1 :=
              Finset.sum_congr rfl fun i _ ↦ by
                dsimp [d]; simp only [show i.1 + 1 < n + 2 by omega, ↓reduceDIte]
          _ = ∑ j ∈ Finset.range (n + 1), d j := by
              rw [Fin.sum_univ_eq_sum_range, show (n + 2) - 1 = n + 1 by omega]
          _ = (∑ j ∈ Finset.range n, d j) + d n := Finset.sum_range_succ d n
          _ = (∑ i ∈ Finset.range n, |w t (uSeq (i + 1)) - w t (uSeq i)|) +
                |w t (x ⟨n + 1, by omega⟩) - w t (x ⟨n, by omega⟩)| := by
              congr 1
              · refine Finset.sum_congr rfl fun i hi ↦ ?_
                have hi_lt := Finset.mem_range.mp hi
                simp [d, x, hi_lt.le, hi_lt]
              · simp [d]
      rw [gridVariation_of_pos uMinus (w t) hm_pos, hsum_split]
      linarith [abs_nonneg (w t (x ⟨0, hm_pos⟩) - uMinus),
        abs_nonneg (w t (x ⟨n + 1, by omega⟩) - w t (x ⟨n, by omega⟩))]
    obtain ⟨y, hy_mem, hy_var⟩ := exists_padded_grid_of_le uMinus (w t) hm_pos hmN hx_grid
    have hab := truncTVAt_endpoint_le hV_lip hw_cont hLw hw_space hX_tail hRN ht
    obtain ⟨_, _, _, hbdd, _⟩ :=
      truncTotVar_eq_max_gridVariation uMinus hw_t hab (hm_pos.trans_le hmN)
    have hgrid_le_trunc :
        gridVariation uMinus (w t) x ≤ truncTVAt V uMinus uPlus w N t := by
      rw [← hy_var, truncTVAt_apply, truncTotVar_def]
      exact le_csSup hbdd ⟨y, hy_mem, rfl⟩
    have hed_eq : (∑ i ∈ Finset.range n, edist (w t (uSeq (i + 1))) (w t (uSeq i))) =
        ENNReal.ofReal (∑ i ∈ Finset.range n, |w t (uSeq (i + 1)) - w t (uSeq i)|) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [edist_dist, Real.dist_eq]
    rw [hed_eq]
    exact (ENNReal.ofReal_le_ofReal (hsum_le_grid.trans hgrid_le_trunc)).trans
      (le_iSup (fun m ↦ ENNReal.ofReal (truncTVAt V uMinus uPlus w (N₀ + m) t)) k)
  · refine iSup_le fun k ↦ ?_
    by_cases hN0 : N₀ + k = 0
    · rw [hN0, truncTVAt_apply, truncTotVar_def]
      have hemp : { v : ℝ | ∃ x : Fin 0 → ℝ,
          IsTruncGrid (charLine V w t (-(0 : ℕ)) 0) ((0 : ℕ) + V uPlus * t) x ∧
            gridVariation uMinus (w t) x = v } = ∅ := by
        ext v
        simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨x, hx, _⟩
        exact Nat.lt_irrefl 0 (isTruncGrid_iff.mp hx).1
      rw [hemp, Real.sSup_empty, ENNReal.ofReal_zero]
      exact zero_le
    · have hN : 0 < N₀ + k := Nat.pos_of_ne_zero hN0
      have hRN : R₀ ≤ ((N₀ + k : ℕ) : ℝ) :=
        hRN₀.trans (by exact_mod_cast Nat.le_add_right N₀ k)
      have hab := truncTVAt_endpoint_le hV_lip hw_cont hLw hw_space hX_tail hRN ht
      obtain ⟨xMax, hxMax_mem, _, _, htot⟩ :=
        truncTotVar_eq_max_gridVariation uMinus hw_t hab hN
      rw [truncTVAt_apply, htot]
      refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
      have hlim := tendsto_wStar_atBot hε hV_lip hη hu₀_meas hu₀_bd huMinus_bd huMinus_lim hw_bd
        hw_cont hLw hMV hw_lip hV_bd hu_props t ht
      obtain ⟨M, hM⟩ := eventually_atBot.mp ((Metric.tendsto_nhds.mp hlim) (δ : ℝ) hδ)
      let x₀ : ℝ := min M (xMax ⟨0, hN⟩ - 1)
      have hx0_le : x₀ ≤ xMax ⟨0, hN⟩ := (min_le_right _ _).trans (by linarith)
      have hx0_dist : |w t x₀ - uMinus| ≤ (δ : ℝ) := by
        have hlt := hM x₀ (min_le_left _ _)
        rw [Real.dist_eq] at hlt
        exact hlt.le
      rcases isTruncGrid_iff.mp hxMax_mem with ⟨_, hx_mono, _, _⟩
      let p : ℕ → ℝ := fun i ↦ if i = 0 then x₀ else
        xMax ⟨min (i - 1) ((N₀ + k) - 1),
          Nat.lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hN zero_lt_one)⟩
      have hp_mono : Monotone p := by
        intro i j hij
        rcases eq_or_ne i 0 with rfl | hi <;> rcases eq_or_ne j 0 with rfl | hj
        · exact le_rfl
        · simp only [p, ↓reduceIte, hj]
          exact hx0_le.trans (hx_mono (Fin.mk_le_mk.mpr (Nat.zero_le _)))
        · omega
        · simp only [p, hi, hj, ↓reduceIte]
          exact hx_mono (Fin.mk_le_mk.mpr (min_le_min_right _ (Nat.sub_le_sub_right hij 1)))
      have hp_sum_le :
          (∑ i ∈ Finset.range (N₀ + k), edist (w t (p (i + 1))) (w t (p i))) ≤
            eVariationOn (w t) univ :=
        eVariationOn.sum_le hp_mono fun _ ↦ mem_univ _
      have hp_sum_eq :
          (∑ i ∈ Finset.range (N₀ + k), edist (w t (p (i + 1))) (w t (p i))) =
            ENNReal.ofReal (|w t (xMax ⟨0, hN⟩) - w t x₀| + ∑ i : Fin ((N₀ + k) - 1),
              |w t (xMax ⟨i.1 + 1, by omega⟩) - w t (xMax ⟨i.1, by omega⟩)|) := by
        conv_lhs => rw [show N₀ + k = ((N₀ + k) - 1) + 1 by omega, Finset.sum_range_succ']
        rw [add_comm, ENNReal.ofReal_add (abs_nonneg _)
            (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
          ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _]
        congr 1
        · simp only [p, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel, Nat.min_eq_left (Nat.zero_le _), edist_dist, Real.dist_eq]
        · rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hp1 : p (i.1 + 1) = xMax ⟨i.1, by omega⟩ := by
            simp [p]
          have hp2 : p (i.1 + 2) = xMax ⟨i.1 + 1, by omega⟩ := by
            simp [p]
          rw [hp2, hp1, edist_dist, Real.dist_eq]
      have htri : |w t (xMax ⟨0, hN⟩) - uMinus| ≤
          |w t (xMax ⟨0, hN⟩) - w t x₀| + (δ : ℝ) := by
        calc |w t (xMax ⟨0, hN⟩) - uMinus|
            ≤ |w t (xMax ⟨0, hN⟩) - w t x₀| + |w t x₀ - uMinus| := abs_sub_le _ _ _
          _ ≤ |w t (xMax ⟨0, hN⟩) - w t x₀| + (δ : ℝ) := add_le_add le_rfl hx0_dist
      have hgrid_real : gridVariation uMinus (w t) xMax ≤
          (|w t (xMax ⟨0, hN⟩) - w t x₀| + ∑ i : Fin ((N₀ + k) - 1),
            |w t (xMax ⟨i.1 + 1, by omega⟩) - w t (xMax ⟨i.1, by omega⟩)|) + (δ : ℝ) := by
        rw [gridVariation_of_pos uMinus (w t) hN]; linarith
      calc ENNReal.ofReal (gridVariation uMinus (w t) xMax)
          ≤ ENNReal.ofReal ((|w t (xMax ⟨0, hN⟩) - w t x₀| + ∑ i : Fin ((N₀ + k) - 1),
              |w t (xMax ⟨i.1 + 1, by omega⟩) - w t (xMax ⟨i.1, by omega⟩)|) + (δ : ℝ)) :=
            ENNReal.ofReal_le_ofReal hgrid_real
        _ = (∑ i ∈ Finset.range (N₀ + k), edist (w t (p (i + 1))) (w t (p i))) +
              (δ : ℝ≥0∞) := by
            rw [ENNReal.ofReal_add (add_nonneg (abs_nonneg _)
              (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) δ.coe_nonneg,
              hp_sum_eq, ENNReal.ofReal_coe_nnreal]
        _ ≤ eVariationOn (w t) univ + (δ : ℝ≥0∞) := add_le_add hp_sum_le le_rfl

/-- **Main Section 4.1 estimate (`TotVar w(t) ≤ TotVar w(0)`)**: for a global Lagrangian solution
`(u, w)` with regular kernel (`\eqref{e:hpkernel}`) and regular admissible datum
(`\eqref{e:hpdato}`), the total variation of `w(t)` is bounded by the total variation of `w(0)`
for all `t ≥ 0`. -/
theorem totalVariationOn_wStar_le_of_regular {ε : ℝ} (hε : 0 < ε)
    {V : ℝ → ℝ} {K_V : NNReal} (hV_lip : LipschitzWith K_V V) (hV_anti : Antitone V)
    {η : ℝ → ℝ} (hη : IsAdmissibleKernel η) (hη_conv : IsConvexKernel η)
    (hη_reg : IsRegularKernel η)
    {u₀ : ℝ → ℝ} (hu₀ : IsAdmissibleDatum u₀)
    {uPlus R₀ : ℝ} (hreg : IsRegularDatum u₀ uPlus R₀)
    {u w : ℝ → ℝ → ℝ} (hw_bd : ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, 0 ≤ w t x ∧ w t x ≤ 1)
    (hw_cont : Continuous (uncurry w))
    {L_w M_V : ℝ} (hLw : 0 ≤ L_w) (hMV : 0 ≤ M_V)
    (hw_lip : ∀ t₁ t₂ x₁ x₂ : ℝ, |w t₁ x₁ - w t₂ x₂| ≤ L_w * (|x₁ - x₂| + M_V * |t₁ - t₂|))
    (hV_bd : ∀ τ x : ℝ, |V (w τ x)| ≤ M_V)
    (hu_props : ∀ t : ℝ, 0 ≤ t →
      AEStronglyMeasurable (u t) volume ∧
      (∀ᵐ x ∂volume, 0 ≤ u t x ∧ u t x ≤ 1) ∧
      (∀ x : ℝ, nonlocalConv ε η (u t) x = w t x) ∧
      (∀ a b : ℝ, a ≤ b →
        ∫ x in a..b, u t x = ∫ y in (charLine V w 0 a t)..(charLine V w 0 b t), u₀ y))
    (hX_tail : ∀ t : ℝ, 0 ≤ t → ∀ y : ℝ, R₀ ≤ y → charLine V w t y 0 = y + V uPlus * t)
    (hw_tail : ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, R₀ + V uPlus * t ≤ x → w t x = uPlus) :
    ∀ t : ℝ, 0 ≤ t →
      TauCeti.totalVariationOn volume ⊤ (w t) ≤ TauCeti.totalVariationOn volume ⊤ (w 0) := by
  intro t ht
  obtain ⟨uMinus, huMinus_bd, _, huMinus_lim, _⟩ := exists_left_bv_limit_of_regular hu₀ hreg
  let N₀ : ℕ := ⌈R₀⌉₊ + 1
  have hRN₀ : R₀ ≤ (N₀ : ℝ) := (Nat.le_ceil R₀).trans (by exact_mod_cast Nat.le_add_right _ 1)
  have huMinus_approx : Tendsto u₀ (𝓟 (approxContSet u₀ univ) ⊓ atBot) (𝓝 uMinus) :=
    huMinus_lim.mono_left inf_le_right
  rw [totalVariationOn_eq_iSup_truncTotVar hε hV_lip hη hu₀.aestronglyMeasurable hu₀.ae_bounds
      huMinus_bd huMinus_approx uPlus hw_bd hw_cont hLw hMV hw_lip hV_bd hu_props hX_tail hRN₀ ht,
    totalVariationOn_eq_iSup_truncTotVar hε hV_lip hη hu₀.aestronglyMeasurable hu₀.ae_bounds
      huMinus_bd huMinus_approx uPlus hw_bd hw_cont hLw hMV hw_lip hV_bd hu_props hX_tail hRN₀
      le_rfl]
  refine iSup_le fun k ↦ le_iSup_of_le k (ENNReal.ofReal_le_ofReal ?_)
  have hk_pos : 0 < N₀ + k := by dsimp [N₀]; omega
  have hRk : R₀ ≤ ((N₀ + k : ℕ) : ℝ) := hRN₀.trans (by exact_mod_cast Nat.le_add_right N₀ k)
  exact truncTotVar_le_at_zero_of_regular hε hV_lip hV_anti hη hη_conv hη_reg
    hu₀.aestronglyMeasurable hu₀.ae_bounds uMinus uPlus hw_cont hLw hMV hw_lip hV_bd hu_props
    hX_tail hw_tail hk_pos hRk ht

/-- **Main Section 4.1 bound (`TotVar w(t) ≤ TotVar u₀`)**: combining
`totalVariationOn_wStar_le_of_regular`, `w 0 = nonlocalConv ε η u₀`, and
`totalVariationOn_nonlocalConv_le_of_admissible`, `TotVar w(t) ≤ TotVar u₀` for all `t ≥ 0`. -/
theorem totalVariationOn_wStar_le_u₀_of_regular {ε : ℝ} (hε : 0 < ε)
    {V : ℝ → ℝ} {K_V : NNReal} (hV_lip : LipschitzWith K_V V) (hV_anti : Antitone V)
    {η : ℝ → ℝ} (hη : IsAdmissibleKernel η) (hη_conv : IsConvexKernel η)
    (hη_reg : IsRegularKernel η)
    {u₀ : ℝ → ℝ} (hu₀ : IsAdmissibleDatum u₀)
    {uPlus R₀ : ℝ} (hreg : IsRegularDatum u₀ uPlus R₀)
    {u w : ℝ → ℝ → ℝ} (hw_bd : ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, 0 ≤ w t x ∧ w t x ≤ 1)
    (hw_cont : Continuous (uncurry w))
    {L_w M_V : ℝ} (hLw : 0 ≤ L_w) (hMV : 0 ≤ M_V)
    (hw_lip : ∀ t₁ t₂ x₁ x₂ : ℝ, |w t₁ x₁ - w t₂ x₂| ≤ L_w * (|x₁ - x₂| + M_V * |t₁ - t₂|))
    (hV_bd : ∀ τ x : ℝ, |V (w τ x)| ≤ M_V)
    (hu_props : ∀ t : ℝ, 0 ≤ t →
      AEStronglyMeasurable (u t) volume ∧
      (∀ᵐ x ∂volume, 0 ≤ u t x ∧ u t x ≤ 1) ∧
      (∀ x : ℝ, nonlocalConv ε η (u t) x = w t x) ∧
      (∀ a b : ℝ, a ≤ b →
        ∫ x in a..b, u t x = ∫ y in (charLine V w 0 a t)..(charLine V w 0 b t), u₀ y))
    (hX_tail : ∀ t : ℝ, 0 ≤ t → ∀ y : ℝ, R₀ ≤ y → charLine V w t y 0 = y + V uPlus * t)
    (hw_tail : ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, R₀ + V uPlus * t ≤ x → w t x = uPlus) :
    ∀ t : ℝ, 0 ≤ t →
      TauCeti.totalVariationOn volume ⊤ (w t) ≤ TauCeti.totalVariationOn volume ⊤ u₀ := by
  intro t ht
  have hstep1 := totalVariationOn_wStar_le_of_regular hε hV_lip hV_anti hη hη_conv hη_reg hu₀ hreg
    hw_bd hw_cont hLw hMV hw_lip hV_bd hu_props hX_tail hw_tail t ht
  have hw0_eq : w 0 = nonlocalConv ε η u₀ := by
    ext x
    have hw_space : ∀ τ x₁ x₂ : ℝ, |w τ x₁ - w τ x₂| ≤ L_w * |x₁ - x₂| := fun τ x₁ x₂ ↦ by
      simpa only [sub_self, abs_zero, mul_zero, add_zero] using hw_lip τ τ x₁ x₂
    rw [wStar_eq_integral_nonlocalKernel_charLine hε hV_lip hη hu₀.aestronglyMeasurable
      hu₀.ae_bounds hw_cont hLw hw_space hu_props le_rfl x, nonlocalConv_apply]
    simp only [charLine_self]
  rw [hw0_eq] at hstep1
  exact hstep1.trans (totalVariationOn_nonlocalConv_le_of_admissible hε hη hu₀.memLp_top)

end WholeLineVariationLimit

end Papers.arxiv_2311_14528
