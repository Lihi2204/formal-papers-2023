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

public import Papers.arxiv_2311_14528.MaxPrinciple

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Order.IntermediateValue

/-!
# Global Lagrangian Flow and Characteristics for `arXiv:2311.14528`

This module constructs global-in-time Lagrangian solutions `(u_*, w_*, X_*)` on `[0, ∞) × ℝ` by
patching the local contraction step (`exists_local_lagrangian_step`) and maximum principle
(`local_max_principle`) across uniform time slabs `[k T₀, (k + 1) T₀]`:

* `charLine_eq_integral_of_lip`, `charLine_hasDerivAt_of_lip`, `charLine_comp_of_lip`,
  `charLine_inv_of_lip`, `charLine_exp_bounds_of_lip`, `charLine_time_diff_le`: global ODE flow
  properties for `charLine V w` (`\eqref{e:X}`).
* `exists_global_lagrangian_solution`: global existence of `(u_*, w_*)` with `0 ≤ u_* ≤ 1` a.e.,
  `0 ≤ w_* ≤ 1` everywhere (`\eqref{e:mp2}`, `\eqref{e:mp}`), global joint Lipschitz bounds on
  `w_*`, the pushforward mass identity along `charLine V w_*`, and right-tail preservation
  (`\eqref{e:asintoto}`) for regular data (`\eqref{e:hpdato}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2311_14528

open Filter Function MeasureTheory Set
open scoped Topology

section CharLineGlobal

/-- Picard integral equation for `charLine V w` whenever `V` is Lipschitz and `w` is continuous
and uniformly spatially Lipschitz. -/
theorem charLine_eq_integral_of_lip {V : ℝ → ℝ} {K_V : NNReal} (hV_lip : LipschitzWith K_V V)
    {w : ℝ → ℝ → ℝ} (hw_cont : Continuous (uncurry w))
    {L_x : ℝ} (hw_lip : ∀ τ x₁ x₂ : ℝ, |w τ x₁ - w τ x₂| ≤ L_x * |x₁ - x₂|)
    (t y s : ℝ) :
    charLine V w t y s = y + ∫ τ in s..t, V (w τ (charLine V w τ y s)) := by
  let F : ℝ → ℝ → ℝ := fun τ x ↦ V (w τ x)
  have hF_cont : ContinuousOn (uncurry F) (Icc (min s t) (max s t) ×ˢ univ) :=
    (hV_lip.continuous.comp hw_cont).continuousOn
  have hF_lip : ∀ τ ∈ Icc (min s t) (max s t), ∀ x₁ x₂ : ℝ,
      ‖F τ x₁ - F τ x₂‖ ≤ ((K_V : ℝ) * L_x) * ‖x₁ - x₂‖ := fun τ _ x₁ x₂ ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have hV := hV_lip.dist_le_mul (w τ x₁) (w τ x₂)
    rw [Real.dist_eq, Real.dist_eq] at hV
    exact hV.trans (mul_le_mul_of_nonneg_left (hw_lip τ x₁ x₂) K_V.coe_nonneg) |>.trans_eq
      (by ring)
  have hs_mem : s ∈ Icc (min s t) (max s t) := ⟨min_le_left _ _, le_max_left _ _⟩
  have ht_mem : t ∈ Icc (min s t) (max s t) := ⟨min_le_right _ _, le_max_right _ _⟩
  have heq := ODE.nonautFlow_eq_integral hs_mem hF_cont hF_lip y ht_mem
  have hcongr : ∫ τ in s..t, F τ (ODE.nonautFlow F (min s t) (max s t) s y τ) =
      ∫ τ in s..t, V (w τ (charLine V w τ y s)) := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    have hτ_mem : τ ∈ Icc (min s t) (max s t) := uIcc_subset_Icc hs_mem ht_mem hτ
    have hfl := ODE.nonautFlowGlobal_eq_nonautFlow (F := F) hs_mem hτ_mem hF_cont hF_lip y
    dsimp [F]
    rw [charLine_apply]
    exact congrArg (fun x ↦ V (w τ x)) hfl.symm
  rw [charLine_apply]
  change ODE.nonautFlowGlobal F s y t = y + ∫ τ in s..t, V (w τ (charLine V w τ y s))
  rw [ODE.nonautFlowGlobal_def, heq, hcongr]

/-- Global differentiability of `t ↦ charLine V w t y s` on `ℝ`. -/
theorem charLine_hasDerivAt_of_lip {V : ℝ → ℝ} {K_V : NNReal} (hV_lip : LipschitzWith K_V V)
    {w : ℝ → ℝ → ℝ} (hw_cont : Continuous (uncurry w))
    {L_x : ℝ} (hw_lip : ∀ τ x₁ x₂ : ℝ, |w τ x₁ - w τ x₂| ≤ L_x * |x₁ - x₂|)
    (y s t : ℝ) :
    HasDerivAt (fun τ ↦ charLine V w τ y s) (V (w t (charLine V w t y s))) t := by
  let F : ℝ → ℝ → ℝ := fun τ x ↦ V (w τ x)
  have hF_cont : Continuous (uncurry F) := hV_lip.continuous.comp hw_cont
  have hF_lip : ∀ τ x₁ x₂ : ℝ, ‖F τ x₁ - F τ x₂‖ ≤ ((K_V : ℝ) * L_x) * ‖x₁ - x₂‖ :=
    fun τ x₁ x₂ ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      have hV := hV_lip.dist_le_mul (w τ x₁) (w τ x₂)
      rw [Real.dist_eq, Real.dist_eq] at hV
      exact (hV.trans (mul_le_mul_of_nonneg_left (hw_lip τ x₁ x₂) K_V.coe_nonneg)).trans_eq
        (by ring)
  simp only [charLine_apply]
  exact ODE.hasDerivAt_nonautFlowGlobal hF_cont hF_lip s y t

/-- Global cocycle (groupoid) law `charLine V w t (charLine V w s x r) s = charLine V w t x r`. -/
theorem charLine_comp_of_lip {V : ℝ → ℝ} {K_V : NNReal} (hV_lip : LipschitzWith K_V V)
    {w : ℝ → ℝ → ℝ} (hw_cont : Continuous (uncurry w))
    {L_x : ℝ} (hw_lip : ∀ τ x₁ x₂ : ℝ, |w τ x₁ - w τ x₂| ≤ L_x * |x₁ - x₂|)
    (r s t x : ℝ) :
    charLine V w t (charLine V w s x r) s = charLine V w t x r := by
  let F : ℝ → ℝ → ℝ := fun τ y ↦ V (w τ y)
  let a : ℝ := min r (min s t)
  let b : ℝ := max r (max s t)
  have hr : r ∈ Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
  have hs : s ∈ Icc a b := ⟨(min_le_right _ _).trans (min_le_left _ _),
    (le_max_left _ _).trans (le_max_right _ _)⟩
  have ht : t ∈ Icc a b := ⟨(min_le_right _ _).trans (min_le_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩
  have hF_cont : ContinuousOn (uncurry F) (Icc a b ×ˢ univ) :=
    (hV_lip.continuous.comp hw_cont).continuousOn
  have hF_lip : ∀ τ ∈ Icc a b, ∀ x₁ x₂ : ℝ,
      ‖F τ x₁ - F τ x₂‖ ≤ ((K_V : ℝ) * L_x) * ‖x₁ - x₂‖ := fun τ _ x₁ x₂ ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have hV := hV_lip.dist_le_mul (w τ x₁) (w τ x₂)
    rw [Real.dist_eq, Real.dist_eq] at hV
    exact (hV.trans (mul_le_mul_of_nonneg_left (hw_lip τ x₁ x₂) K_V.coe_nonneg)).trans_eq
      (by ring)
  simp only [charLine_apply]
  change ODE.nonautFlowGlobal F s (ODE.nonautFlowGlobal F r x s) t =
    ODE.nonautFlowGlobal F r x t
  rw [ODE.nonautFlowGlobal_eq_nonautFlow hr hs hF_cont hF_lip x,
    ODE.nonautFlowGlobal_eq_nonautFlow hs ht hF_cont hF_lip _,
    ODE.nonautFlowGlobal_eq_nonautFlow hr ht hF_cont hF_lip x]
  exact ODE.nonautFlow_comp hr hs ht hF_cont hF_lip x

/-- Global inverse flow law `charLine V w r (charLine V w s x r) s = x`. -/
theorem charLine_inv_of_lip {V : ℝ → ℝ} {K_V : NNReal} (hV_lip : LipschitzWith K_V V)
    {w : ℝ → ℝ → ℝ} (hw_cont : Continuous (uncurry w))
    {L_x : ℝ} (hw_lip : ∀ τ x₁ x₂ : ℝ, |w τ x₁ - w τ x₂| ≤ L_x * |x₁ - x₂|)
    (r s x : ℝ) :
    charLine V w r (charLine V w s x r) s = x := by
  rw [charLine_comp_of_lip hV_lip hw_cont hw_lip r s r x, charLine_self]

/-- Exponential spatial expansion and Lipschitz bounds (`StrictMono` and bi-Lipschitz estimates)
for `y ↦ charLine V w t y s`. -/
theorem charLine_exp_bounds_of_lip {V : ℝ → ℝ} {K_V : NNReal} (hV_lip : LipschitzWith K_V V)
    {w : ℝ → ℝ → ℝ} (hw_cont : Continuous (uncurry w))
    {L_x : ℝ} (_hLx : 0 ≤ L_x) (hw_lip : ∀ τ x₁ x₂ : ℝ, |w τ x₁ - w τ x₂| ≤ L_x * |x₁ - x₂|)
    (t s : ℝ) :
    StrictMono (fun y ↦ charLine V w t y s) ∧
    (∀ y₁ y₂ : ℝ, y₁ ≤ y₂ →
      Real.exp (-((K_V : ℝ) * L_x) * |t - s|) * (y₂ - y₁) ≤
        charLine V w t y₂ s - charLine V w t y₁ s ∧
      charLine V w t y₂ s - charLine V w t y₁ s ≤
        Real.exp (((K_V : ℝ) * L_x) * |t - s|) * (y₂ - y₁)) := by
  let F : ℝ → ℝ → ℝ := fun τ x ↦ V (w τ x)
  have hF_cont : ContinuousOn (uncurry F) (Icc (min s t) (max s t) ×ˢ univ) :=
    (hV_lip.continuous.comp hw_cont).continuousOn
  have hF_lip : ∀ τ ∈ Icc (min s t) (max s t), ∀ x₁ x₂ : ℝ,
      ‖F τ x₁ - F τ x₂‖ ≤ ((K_V : ℝ) * L_x) * ‖x₁ - x₂‖ := fun τ _ x₁ x₂ ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have hV := hV_lip.dist_le_mul (w τ x₁) (w τ x₂)
    rw [Real.dist_eq, Real.dist_eq] at hV
    exact (hV.trans (mul_le_mul_of_nonneg_left (hw_lip τ x₁ x₂) K_V.coe_nonneg)).trans_eq
      (by ring)
  have hstrict : StrictMono (fun y ↦ charLine V w t y s) := by
    intro y₁ y₂ hy12
    let g : ℝ → ℝ := fun τ ↦ charLine V w τ y₂ s - charLine V w τ y₁ s
    have hg_cont : Continuous g := by
      have hd₁ := fun τ ↦ (charLine_hasDerivAt_of_lip hV_lip hw_cont hw_lip y₁ s τ).continuousAt
      have hd₂ := fun τ ↦ (charLine_hasDerivAt_of_lip hV_lip hw_cont hw_lip y₂ s τ).continuousAt
      exact (continuous_iff_continuousAt.mpr hd₂).sub (continuous_iff_continuousAt.mpr hd₁)
    have hgs : 0 < g s := by dsimp [g]; rw [charLine_self, charLine_self]; linarith
    have hg_ne : ∀ τ : ℝ, g τ ≠ 0 := fun τ h0 ↦ by
      have hsub : charLine V w τ y₂ s = charLine V w τ y₁ s := sub_eq_zero.mp h0
      have hback := congrArg (fun x ↦ charLine V w s x τ) hsub
      rw [charLine_inv_of_lip hV_lip hw_cont hw_lip s τ y₂,
        charLine_inv_of_lip hV_lip hw_cont hw_lip s τ y₁] at hback
      linarith
    by_contra hle
    push Not at hle
    have hg_le : g t ≤ 0 := sub_nonpos.mpr hle
    have hmem0 : (0 : ℝ) ∈ Icc (g t) (g s) := ⟨hg_le, hgs.le⟩
    have hivt := intermediate_value_uIcc (a := t) (b := s) hg_cont.continuousOn (by
      rcases le_total (g t) (g s) with h | h
      · simpa [uIcc_of_le h] using hmem0
      · linarith)
    obtain ⟨τ, _, hτ0⟩ := hivt
    exact hg_ne τ hτ0
  refine ⟨hstrict, fun y₁ y₂ hy12 ↦ ?_⟩
  have hs_mem : s ∈ Icc (min s t) (max s t) := ⟨min_le_left _ _, le_max_left _ _⟩
  have ht_mem : t ∈ Icc (min s t) (max s t) := ⟨min_le_right _ _, le_max_right _ _⟩
  have h1 := ODE.nonautFlowGlobal_eq_nonautFlow hs_mem ht_mem hF_cont hF_lip y₁
  have h2 := ODE.nonautFlowGlobal_eq_nonautFlow hs_mem ht_mem hF_cont hF_lip y₂
  have hlo := ODE.exp_neg_mul_norm_sub_le_nonautFlow hs_mem ht_mem hF_cont hF_lip y₂ y₁
  have hhi := ODE.dist_nonautFlow_self_le hs_mem ht_mem hF_cont hF_lip y₂ y₁
  simp only [charLine_apply]
  change ODE.nonautFlowGlobal F s y₁ t = ODE.nonautFlow F (min s t) (max s t) s y₁ t at h1
  change ODE.nonautFlowGlobal F s y₂ t = ODE.nonautFlow F (min s t) (max s t) s y₂ t at h2
  rw [← h1, ← h2, Real.norm_eq_abs, Real.norm_eq_abs] at hlo
  rw [← h1, ← h2, Real.dist_eq, Real.dist_eq] at hhi
  have hdiff_nn : 0 ≤ ODE.nonautFlowGlobal F s y₂ t - ODE.nonautFlowGlobal F s y₁ t := by
    have hs := hstrict.monotone hy12
    simp only [charLine_apply] at hs
    exact sub_nonneg.mpr hs
  rw [abs_of_nonneg (sub_nonneg.mpr hy12), abs_of_nonneg hdiff_nn] at hlo hhi
  exact ⟨hlo, hhi.trans_eq (mul_comm _ _)⟩

/-- Time-displacement bound `|charLine V w t y s - y| ≤ M * |t - s|` from a uniform velocity
bound `|V (w τ x)| ≤ M`. -/
theorem charLine_time_diff_le {V : ℝ → ℝ} {K_V : NNReal} (hV_lip : LipschitzWith K_V V)
    {w : ℝ → ℝ → ℝ} (hw_cont : Continuous (uncurry w))
    {L_x : ℝ} (hw_lip : ∀ τ x₁ x₂ : ℝ, |w τ x₁ - w τ x₂| ≤ L_x * |x₁ - x₂|)
    {M : ℝ} (hbd : ∀ τ x : ℝ, |V (w τ x)| ≤ M) (t y s : ℝ) :
    |charLine V w t y s - y| ≤ M * |t - s| := by
  rw [charLine_eq_integral_of_lip hV_lip hw_cont hw_lip t y s, add_sub_cancel_left,
    ← Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le_const (C := M)
    fun τ _ ↦ by rw [Real.norm_eq_abs]; exact hbd τ _

end CharLineGlobal

section GlobalFlowConstruction

private lemma piecewise_slab_lipschitz {T₀ L : ℝ} (hT₀ : 0 < T₀) (hL : 0 ≤ L) {f : ℝ → ℝ}
    (hneg : ∀ t : ℝ, t < 0 → f t = f 0)
    (hslab : ∀ k : ℕ, ∀ t₁ ∈ Icc ((k : ℝ) * T₀) (((k + 1 : ℕ) : ℝ) * T₀),
      ∀ t₂ ∈ Icc ((k : ℝ) * T₀) (((k + 1 : ℕ) : ℝ) * T₀),
      |f t₁ - f t₂| ≤ L * |t₁ - t₂|) (t₁ t₂ : ℝ) :
    |f t₁ - f t₂| ≤ L * |t₁ - t₂| := by
  have hstep : ∀ d k₁ : ℕ, ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      ⌊a / T₀⌋₊ = k₁ → ⌊b / T₀⌋₊ = k₁ + d → |f a - f b| ≤ L * (b - a) := by
    intro d
    induction d with
    | zero =>
      intro k₁ a b ha hab hka hkb
      have ha_lo : (k₁ : ℝ) * T₀ ≤ a :=
        (le_div_iff₀ hT₀).mp (hka ▸ Nat.floor_le (div_nonneg ha hT₀.le))
      have ha_hi : a ≤ ((k₁ + 1 : ℕ) : ℝ) * T₀ := by
        have hlt := Nat.lt_floor_add_one (a / T₀)
        rw [hka] at hlt
        exact ((div_lt_iff₀ hT₀).mp (by exact_mod_cast hlt)).le
      have hb_lo : (k₁ : ℝ) * T₀ ≤ b := ha_lo.trans hab
      have hb_hi : b ≤ ((k₁ + 1 : ℕ) : ℝ) * T₀ := by
        have hlt := Nat.lt_floor_add_one (b / T₀)
        rw [hkb, Nat.add_zero] at hlt
        exact ((div_lt_iff₀ hT₀).mp (by exact_mod_cast hlt)).le
      have h := hslab k₁ a ⟨ha_lo, ha_hi⟩ b ⟨hb_lo, hb_hi⟩
      rwa [abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab)] at h
    | succ d ih =>
      intro k₁ a b ha hab hka hkb
      let m : ℝ := ((k₁ + 1 : ℕ) : ℝ) * T₀
      have ha_lo : (k₁ : ℝ) * T₀ ≤ a :=
        (le_div_iff₀ hT₀).mp (hka ▸ Nat.floor_le (div_nonneg ha hT₀.le))
      have ha_hi : a ≤ m := by
        have hlt := Nat.lt_floor_add_one (a / T₀)
        rw [hka] at hlt
        exact ((div_lt_iff₀ hT₀).mp (by exact_mod_cast hlt)).le
      have hm_le_b : m ≤ b := by
        have hb0 : 0 ≤ b := ha.trans hab
        have h1 : ((k₁ + 1 : ℕ) : ℝ) ≤ ((k₁ + (d + 1) : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_add_right (k₁ + 1) d |>.trans_eq (by omega)
        have h2 : ((⌊b / T₀⌋₊ : ℕ) : ℝ) ≤ b / T₀ := Nat.floor_le (div_nonneg hb0 hT₀.le)
        rw [hkb] at h2
        exact (le_div_iff₀ hT₀).mp (h1.trans h2)
      have hm_nn : 0 ≤ m := mul_nonneg (Nat.cast_nonneg _) hT₀.le
      have hm_fl : ⌊m / T₀⌋₊ = k₁ + 1 := by
        dsimp [m]
        rw [mul_div_cancel_right₀ _ hT₀.ne', Nat.floor_natCast]
      have h1 := hslab k₁ a ⟨ha_lo, ha_hi⟩ m ⟨by
        have hle : (k₁ : ℝ) ≤ ((k₁ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k₁
        exact mul_le_mul_of_nonneg_right hle hT₀.le, le_rfl⟩
      rw [abs_sub_comm a m, abs_of_nonneg (sub_nonneg.mpr ha_hi)] at h1
      have h2 := ih (k₁ + 1) m b hm_nn hm_le_b hm_fl (by rw [hkb]; ring)
      calc |f a - f b| ≤ |f a - f m| + |f m - f b| := abs_sub_le _ _ _
        _ ≤ L * (m - a) + L * (b - m) := add_le_add h1 h2
        _ = L * (b - a) := by ring
  have hnonneg : ∀ a b : ℝ, 0 ≤ a → a ≤ b → |f a - f b| ≤ L * (b - a) := by
    intro a b ha hab
    have hfl : ⌊a / T₀⌋₊ ≤ ⌊b / T₀⌋₊ := Nat.floor_mono (div_le_div_of_nonneg_right hab hT₀.le)
    exact hstep (⌊b / T₀⌋₊ - ⌊a / T₀⌋₊) ⌊a / T₀⌋₊ a b ha hab rfl (by omega)
  have hord : ∀ a b : ℝ, a ≤ b → |f a - f b| ≤ L * (b - a) := by
    intro a b hab
    rcases le_or_gt 0 a with ha | ha
    · exact hnonneg a b ha hab
    · rcases le_or_gt 0 b with hb | hb
      · rw [hneg a ha]
        have h := hnonneg 0 b le_rfl hb
        have hle : b - 0 ≤ b - a := by linarith
        exact h.trans (mul_le_mul_of_nonneg_left hle hL)
      · rw [hneg a ha, hneg b hb, sub_self, abs_zero]
        exact mul_nonneg hL (sub_nonneg.mpr hab)
  rcases le_total t₁ t₂ with h12 | h21
  · simpa only [abs_sub_comm t₁ t₂, abs_of_nonneg (sub_nonneg.mpr h12)] using hord t₁ t₂ h12
  · have h := hord t₂ t₁ h21
    rw [abs_sub_comm (f t₂) (f t₁)] at h
    simpa only [abs_of_nonneg (sub_nonneg.mpr h21)] using h

private structure StepState (ε : ℝ) (V η : ℝ → ℝ) (T₀ M_V : ℝ) where
  uInit : ℝ → ℝ
  huInit_meas : AEStronglyMeasurable uInit volume
  huInit_bd : ∀ᵐ x ∂volume, 0 ≤ uInit x ∧ uInit x ≤ 1
  X : ℝ → ℝ → ℝ
  w : ℝ → ℝ → ℝ
  u : ℝ → ℝ → ℝ
  hX_exp : ∀ t ∈ Icc 0 T₀, ∀ y₁ y₂ : ℝ, y₁ ≤ y₂ →
    (1 / 2 : ℝ) * (y₂ - y₁) ≤ X t y₂ - X t y₁ ∧ X t y₂ - X t y₁ ≤ (3 / 2 : ℝ) * (y₂ - y₁)
  hX_time : ∀ t₁ ∈ Icc 0 T₀, ∀ t₂ ∈ Icc 0 T₀, ∀ y : ℝ, |X t₁ y - X t₂ y| ≤ M_V * |t₁ - t₂|
  hX₀ : ∀ y : ℝ, X 0 y = y
  hw_comp : ∀ t ∈ Icc 0 T₀, ∀ x : ℝ,
    w t x = ∫ z : ℝ, nonlocalKernel ε η (x - X t z) * uInit z
  hw_lip : ∀ t₁ ∈ Icc 0 T₀, ∀ t₂ ∈ Icc 0 T₀, ∀ x₁ x₂ : ℝ,
    |w t₁ x₁ - w t₂ x₂| ≤ (8 * kernelBound η / ε) * (|x₁ - x₂| + M_V * |t₁ - t₂|)
  hX_ode : ∀ y : ℝ, ∀ t ∈ Icc 0 T₀, X t y = y + ∫ τ in (0 : ℝ)..t, V (w τ (X τ y))
  hu_joint_meas : AEStronglyMeasurable (uncurry u) (volume.restrict (Icc 0 T₀ ×ˢ univ))
  hu_props : ∀ t ∈ Icc 0 T₀, AEStronglyMeasurable (u t) volume ∧
    (∀ᵐ x ∂volume, 0 ≤ u t x ∧ u t x ≤ 2) ∧
    (∀ x : ℝ, nonlocalConv ε η (u t) x = w t x) ∧
    (∀ a b : ℝ, a ≤ b →
      ∫ x in a..b, u t x = ∫ y in (Function.invFun (X t) a)..(Function.invFun (X t) b), uInit y)
  hu₀_eq : u 0 =ᵐ[volume] uInit
  htail : ∀ uPlus R : ℝ, (0 ≤ uPlus ∧ uPlus ≤ 1) → (∀ᵐ z ∂volume, R < z → uInit z = uPlus) →
    (∀ t ∈ Icc 0 T₀, ∀ y : ℝ, R ≤ y → X t y = y + V uPlus * t) ∧
    (∀ t ∈ Icc 0 T₀, ∀ x : ℝ, R + V uPlus * t ≤ x → w t x = uPlus) ∧
    (∀ t ∈ Icc 0 T₀, ∀ᵐ x ∂volume, R + V uPlus * t < x → u t x = uPlus)
  hu_max : ∀ t ∈ Icc 0 T₀, ∀ᵐ x ∂volume, 0 ≤ u t x ∧ u t x ≤ 1
  hw_max : ∀ t ∈ Icc 0 T₀, ∀ x : ℝ, 0 ≤ w t x ∧ w t x ≤ 1

private def mkStepState {ε : ℝ} (hε : 0 < ε)
    {V : ℝ → ℝ} {K_V : NNReal} (hV_lip : LipschitzWith K_V V) (hV_anti : Antitone V)
    {η : ℝ → ℝ} (hη : IsAdmissibleKernel η)
    (uInit : ℝ → ℝ) (huInit_meas : AEStronglyMeasurable uInit volume)
    (huInit_bd : ∀ᵐ x ∂volume, 0 ≤ uInit x ∧ uInit x ≤ 1) :
    StepState ε V η (picardTimeStep K_V (kernelBound η) ε) (picardVelBound V K_V) :=
  let hT₀ : 0 < picardTimeStep K_V (kernelBound η) ε :=
    picardTimeStep_pos K_V (kernelBound_nonneg η) hε
  let hex := exists_local_lagrangian_step hε hV_lip hη huInit_meas huInit_bd
  let X := Classical.choose hex
  let hrest1 := Classical.choose_spec hex
  let w := Classical.choose hrest1
  let hrest2 := Classical.choose_spec hrest1
  let u := Classical.choose hrest2
  let hp := Classical.choose_spec hrest2
  let hmp := local_max_principle hε hV_lip hV_anti hη huInit_meas huInit_bd hT₀
    hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.2.2.1 hp.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.1
  { uInit := uInit
    huInit_meas := huInit_meas
    huInit_bd := huInit_bd
    X := X
    w := w
    u := u
    hX_exp := hp.1
    hX_time := hp.2.1
    hX₀ := hp.2.2.1
    hw_comp := hp.2.2.2.1
    hw_lip := hp.2.2.2.2.2.1
    hX_ode := hp.2.2.2.2.2.2.1
    hu_joint_meas := hp.2.2.2.2.2.2.2.1
    hu_props := hp.2.2.2.2.2.2.2.2.1
    hu₀_eq := hp.2.2.2.2.2.2.2.2.2.1
    htail := hp.2.2.2.2.2.2.2.2.2.2
    hu_max := hmp.1
    hw_max := hmp.2.1 }

/-- **Global-in-time Lagrangian solution** on `[0, ∞) × ℝ` constructed by iterative patching over
uniform time slabs `[k T₀, (k + 1) T₀]` (`\eqref{e:mp2}`, `\eqref{e:mp}`, `\eqref{e:X}`,
`\eqref{e:asintoto}`). -/
theorem exists_global_lagrangian_solution {ε : ℝ} (hε : 0 < ε)
    {V : ℝ → ℝ} {K_V : NNReal} (hV_lip : LipschitzWith K_V V) (hV_anti : Antitone V)
    {η : ℝ → ℝ} (hη : IsAdmissibleKernel η)
    {u₀ : ℝ → ℝ} (hu₀_meas : AEStronglyMeasurable u₀ volume)
    (hu₀_bd : ∀ᵐ x ∂volume, 0 ≤ u₀ x ∧ u₀ x ≤ 1) :
    let L_w : ℝ := 8 * kernelBound η / ε
    let M_V : ℝ := picardVelBound V K_V
    ∃ u w : ℝ → ℝ → ℝ,
      AEStronglyMeasurable (uncurry u) (volume.restrict (Ici (0 : ℝ) ×ˢ univ)) ∧
      (∀ t : ℝ, 0 ≤ t → AEStronglyMeasurable (u t) volume ∧
        (∀ᵐ x ∂volume, 0 ≤ u t x ∧ u t x ≤ 1) ∧
        (∀ x : ℝ, nonlocalConv ε η (u t) x = w t x) ∧
        (∀ a b : ℝ, a ≤ b →
          ∫ x in a..b, u t x =
            ∫ y in (charLine V w 0 a t)..(charLine V w 0 b t), u₀ y)) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, 0 ≤ w t x ∧ w t x ≤ 1) ∧
      (∀ t₁ t₂ x₁ x₂ : ℝ,
        |w t₁ x₁ - w t₂ x₂| ≤ L_w * (|x₁ - x₂| + M_V * |t₁ - t₂|)) ∧
      u 0 =ᵐ[volume] u₀ ∧
      (∀ x : ℝ, w 0 x = nonlocalConv ε η u₀ x) ∧
      (∀ t s y : ℝ,
        charLine V w t y s = y + ∫ τ in s..t, V (w τ (charLine V w τ y s))) ∧
      (∀ t s y : ℝ,
        |charLine V w t y s - y| ≤ M_V * |t - s|) ∧
      (∀ t s y₁ y₂ : ℝ, y₁ ≤ y₂ →
        Real.exp (-((K_V : ℝ) * L_w) * |t - s|) * (y₂ - y₁) ≤
          charLine V w t y₂ s - charLine V w t y₁ s ∧
        charLine V w t y₂ s - charLine V w t y₁ s ≤
          Real.exp (((K_V : ℝ) * L_w) * |t - s|) * (y₂ - y₁)) ∧
      (∀ uPlus R : ℝ, (0 ≤ uPlus ∧ uPlus ≤ 1) → (∀ᵐ z ∂volume, R < z → u₀ z = uPlus) →
        (∀ t : ℝ, 0 ≤ t → ∀ y : ℝ, R ≤ y → charLine V w t y 0 = y + V uPlus * t) ∧
        (∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, R + V uPlus * t ≤ x → w t x = uPlus) ∧
        (∀ t : ℝ, 0 ≤ t → ∀ᵐ x ∂volume, R + V uPlus * t < x → u t x = uPlus)) := by
  intro L_w M_V
  let T₀ : ℝ := picardTimeStep K_V (kernelBound η) ε
  have hT₀ : 0 < T₀ := picardTimeStep_pos K_V (kernelBound_nonneg η) hε
  have hMV_pos : 0 < M_V := picardVelBound_pos V K_V
  have hLw_nn : 0 ≤ L_w := div_nonneg (mul_nonneg (by norm_num) (kernelBound_nonneg η)) hε.le
  let stepSeq : ℕ → StepState ε V η T₀ M_V := Nat.rec
    (mkStepState hε hV_lip hV_anti hη u₀ hu₀_meas hu₀_bd)
    (fun _ prev ↦ mkStepState hε hV_lip hV_anti hη (prev.u T₀)
      (prev.hu_props T₀ (right_mem_Icc.mpr hT₀.le)).1
      (prev.hu_max T₀ (right_mem_Icc.mpr hT₀.le)))
  let slab (t : ℝ) : ℕ := ⌊t / T₀⌋₊
  let u (t x : ℝ) : ℝ := if 0 ≤ t then (stepSeq (slab t)).u (t - (slab t : ℝ) * T₀) x else u₀ x
  let w (t x : ℝ) : ℝ :=
    if 0 ≤ t then (stepSeq (slab t)).w (t - (slab t : ℝ) * T₀) x else (stepSeq 0).w 0 x
  have hw_glue : ∀ k : ℕ, ∀ x : ℝ, (stepSeq k).w T₀ x = (stepSeq (k + 1)).w 0 x := by
    intro k x
    have h1 := ((stepSeq k).hu_props T₀ (right_mem_Icc.mpr hT₀.le)).2.2.1 x
    have h2 := (stepSeq (k + 1)).hw_comp 0 (left_mem_Icc.mpr hT₀.le) x
    have hX0 : ∀ z, (stepSeq (k + 1)).X 0 z = z := (stepSeq (k + 1)).hX₀
    simp only [hX0] at h2
    have hu_eq : (stepSeq (k + 1)).uInit = (stepSeq k).u T₀ := rfl
    rw [← h1, h2, nonlocalConv_apply, hu_eq]
  have hw_slab_eq : ∀ k : ℕ, ∀ t ∈ Icc ((k : ℝ) * T₀) (((k + 1 : ℕ) : ℝ) * T₀), ∀ x : ℝ,
      w t x = (stepSeq k).w (t - (k : ℝ) * T₀) x := by
    intro k t ht x
    have ht_nn : 0 ≤ t := (mul_nonneg (Nat.cast_nonneg k) hT₀.le).trans ht.1
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · have hfl : slab (((k + 1 : ℕ) : ℝ) * T₀) = k + 1 := by
        dsimp [slab]
        rw [mul_div_cancel_right₀ _ hT₀.ne', Nat.floor_natCast]
      dsimp [w]
      simp only [ht_nn, ↓reduceIte, hfl, sub_self, ← hw_glue k x]
      congr 1; push_cast; ring
    · have hfl : slab t = k := by
        dsimp [slab]
        rw [Nat.floor_eq_iff (div_nonneg ht_nn hT₀.le)]
        refine ⟨(le_div_iff₀ hT₀).mpr ht.1, (div_lt_iff₀ hT₀).mpr ?_⟩
        exact_mod_cast hlt
      dsimp [w]
      simp only [ht_nn, ↓reduceIte, hfl]
  have hslab_mem : ∀ t : ℝ, 0 ≤ t → t - (slab t : ℝ) * T₀ ∈ Icc 0 T₀ := fun t ht ↦ by
    have hfl := Nat.floor_le (div_nonneg ht hT₀.le)
    have hlt := Nat.lt_floor_add_one (t / T₀)
    have h1 : (slab t : ℝ) * T₀ ≤ t := (le_div_iff₀ hT₀).mp hfl
    have h2 : t < ((slab t : ℝ) + 1) * T₀ := (div_lt_iff₀ hT₀).mp hlt
    exact ⟨sub_nonneg.mpr h1, by linarith⟩
  have hw_bd_all : ∀ t x : ℝ, 0 ≤ w t x ∧ w t x ≤ 1 := fun t x ↦ by
    dsimp [w]
    split_ifs with ht
    · exact (stepSeq (slab t)).hw_max _ (hslab_mem t ht) x
    · exact (stepSeq 0).hw_max 0 (left_mem_Icc.mpr hT₀.le) x
  have hw_lip_all : ∀ t₁ t₂ x₁ x₂ : ℝ,
      |w t₁ x₁ - w t₂ x₂| ≤ L_w * (|x₁ - x₂| + M_V * |t₁ - t₂|) := by
    intro t₁ t₂ x₁ x₂
    have hsp : |w t₁ x₁ - w t₁ x₂| ≤ L_w * |x₁ - x₂| := by
      dsimp [w]
      split_ifs with ht
      · have hm := hslab_mem t₁ ht
        have h := (stepSeq (slab t₁)).hw_lip _ hm _ hm x₁ x₂
        simpa only [sub_self, abs_zero, mul_zero, add_zero] using h
      · have h := (stepSeq 0).hw_lip 0 (left_mem_Icc.mpr hT₀.le) 0
          (left_mem_Icc.mpr hT₀.le) x₁ x₂
        simpa only [sub_self, abs_zero, mul_zero, add_zero] using h
    have htm : |w t₁ x₂ - w t₂ x₂| ≤ (L_w * M_V) * |t₁ - t₂| := by
      refine piecewise_slab_lipschitz hT₀ (mul_nonneg hLw_nn hMV_pos.le)
        (f := fun t ↦ w t x₂)
        (fun t ht ↦ by
          simp only [w, not_le.mpr ht, ↓reduceIte, le_rfl]
          have hfl0 : slab 0 = 0 := by simp [slab]
          rw [hfl0, Nat.cast_zero, zero_mul, sub_zero])
        (fun k a ha b hb ↦ by
          rw [hw_slab_eq k a ha x₂, hw_slab_eq k b hb x₂]
          have ha' : a - (k : ℝ) * T₀ ∈ Icc 0 T₀ :=
            ⟨sub_nonneg.mpr ha.1, by have := ha.2; push_cast at this; linarith⟩
          have hb' : b - (k : ℝ) * T₀ ∈ Icc 0 T₀ :=
            ⟨sub_nonneg.mpr hb.1, by have := hb.2; push_cast at this; linarith⟩
          have h := (stepSeq k).hw_lip _ ha' _ hb' x₂ x₂
          rw [sub_self, abs_zero, zero_add] at h
          have heq : |(a - (k : ℝ) * T₀) - (b - (k : ℝ) * T₀)| = |a - b| := by ring_nf
          rw [heq] at h
          exact h.trans_eq (by ring)) t₁ t₂
    calc |w t₁ x₁ - w t₂ x₂| ≤ |w t₁ x₁ - w t₁ x₂| + |w t₁ x₂ - w t₂ x₂| := abs_sub_le _ _ _
      _ ≤ L_w * |x₁ - x₂| + (L_w * M_V) * |t₁ - t₂| := add_le_add hsp htm
      _ = L_w * (|x₁ - x₂| + M_V * |t₁ - t₂|) := by ring
  have hw_cont : Continuous (uncurry w) := by
    refine Metric.continuous_iff.mpr fun (t₀, x₀) δ hδ ↦ ?_
    let C : ℝ := L_w * (1 + M_V) + 1
    have hC : 0 < C := by positivity
    refine ⟨δ / C, div_pos hδ hC, fun (t, x) hdist ↦ ?_⟩
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hdist
    rw [Real.dist_eq]
    have hm1 : |x - x₀| < δ / C := hdist.2
    have hm2 : |t - t₀| < δ / C := hdist.1
    calc |w t x - w t₀ x₀| ≤ L_w * (|x - x₀| + M_V * |t - t₀|) := hw_lip_all t t₀ x x₀
      _ ≤ L_w * (max |x - x₀| |t - t₀| + M_V * max |x - x₀| |t - t₀|) := by
          gcongr <;> [exact le_max_left _ _; exact le_max_right _ _]
      _ = L_w * (1 + M_V) * max |x - x₀| |t - t₀| := by ring
      _ ≤ C * max |x - x₀| |t - t₀| := by gcongr; dsimp [C]; linarith
      _ < C * (δ / C) := mul_lt_mul_of_pos_left (max_lt hm1 hm2) hC
      _ = δ := mul_div_cancel₀ δ hC.ne'
  have hw_space : ∀ τ x₁ x₂ : ℝ, |w τ x₁ - w τ x₂| ≤ L_w * |x₁ - x₂| := fun τ x₁ x₂ ↦ by
    simpa only [sub_self, abs_zero, mul_zero, add_zero] using hw_lip_all τ τ x₁ x₂
  have hV_bd : ∀ τ x : ℝ, |V (w τ x)| ≤ M_V := fun τ x ↦ by
    have hbd := hw_bd_all τ x
    have hV := hV_lip.dist_le_mul (w τ x) 0
    rw [Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg hbd.1] at hV
    calc |V (w τ x)| = |(V (w τ x) - V 0) + V 0| := by ring_nf
      _ ≤ |V (w τ x) - V 0| + |V 0| := abs_add_le _ _
      _ ≤ (K_V : ℝ) * 1 + |V 0| := by
          gcongr; exact hV.trans (by nlinarith [K_V.coe_nonneg])
      _ ≤ M_V := by dsimp [M_V]; rw [picardVelBound_def]; linarith [K_V.coe_nonneg]
  have hX_ode_all := charLine_eq_integral_of_lip hV_lip hw_cont hw_space
  have hX_time_all := charLine_time_diff_le hV_lip hw_cont hw_space hV_bd
  have hX_exp_all := charLine_exp_bounds_of_lip hV_lip hw_cont hLw_nn hw_space
  have hX_comp_all := charLine_comp_of_lip hV_lip hw_cont hw_space
  have hX_inv_all := charLine_inv_of_lip hV_lip hw_cont hw_space
  have hu_joint_meas :
      AEStronglyMeasurable (uncurry u) (volume.restrict (Ici (0 : ℝ) ×ˢ univ)) := by
    let S : ℕ → Set (ℝ × ℝ) := fun k ↦ Ico ((k : ℝ) * T₀) (((k + 1 : ℕ) : ℝ) * T₀) ×ˢ univ
    have hcov : Ici (0 : ℝ) ×ˢ (univ : Set ℝ) = ⋃ k : ℕ, S k := by
      ext ⟨t, x⟩
      simp only [mem_prod, mem_Ici, mem_univ, and_true, mem_iUnion, S, mem_Ico]
      constructor
      · intro ht
        refine ⟨slab t, (le_div_iff₀ hT₀).mp (Nat.floor_le (div_nonneg ht hT₀.le)), ?_⟩
        exact_mod_cast (div_lt_iff₀ hT₀).mp (Nat.lt_floor_add_one (t / T₀))
      · rintro ⟨k, hk, _⟩
        exact (mul_nonneg (Nat.cast_nonneg k) hT₀.le).trans hk
    rw [hcov, aestronglyMeasurable_iUnion_iff]
    intro k
    have hk_meas := (stepSeq k).hu_joint_meas
    let gk : ℝ × ℝ → ℝ := hk_meas.mk (uncurry (stepSeq k).u)
    have hgk_sm : StronglyMeasurable fun p : ℝ × ℝ ↦ gk (p.1 - (k : ℝ) * T₀, p.2) :=
      hk_meas.stronglyMeasurable_mk.comp_measurable
        ((measurable_fst.sub measurable_const).prodMk measurable_snd)
    refine hgk_sm.aestronglyMeasurable.congr ?_
    have hmp : MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1 - (k : ℝ) * T₀, p.2))
        (volume : Measure (ℝ × ℝ)) (volume : Measure (ℝ × ℝ)) := by
      have h1 : MeasurePreserving (fun t : ℝ ↦ t - (k : ℝ) * T₀) volume volume :=
        measurePreserving_sub_right volume ((k : ℝ) * T₀)
      have h2 : MeasurePreserving (id : ℝ → ℝ) volume volume := MeasurePreserving.id volume
      rw [Measure.volume_eq_prod]
      exact h1.prod h2
    have hae_global : ∀ᵐ q : ℝ × ℝ ∂volume,
        q ∈ Icc 0 T₀ ×ˢ univ → uncurry (stepSeq k).u q = gk q :=
      (ae_restrict_iff' (measurableSet_Icc.prod MeasurableSet.univ)).mp hk_meas.ae_eq_mk
    have hae_shift := hmp.quasiMeasurePreserving.ae hae_global
    rw [EventuallyEq, ae_restrict_iff' (measurableSet_Ico.prod MeasurableSet.univ)]
    filter_upwards [hae_shift] with p hp hmem
    obtain ⟨hp1, _⟩ := hmem
    have hfl : slab p.1 = k := by
      dsimp [slab]
      have h0 : 0 ≤ p.1 := (mul_nonneg (Nat.cast_nonneg k) hT₀.le).trans hp1.1
      rw [Nat.floor_eq_iff (div_nonneg h0 hT₀.le)]
      refine ⟨(le_div_iff₀ hT₀).mpr hp1.1, (div_lt_iff₀ hT₀).mpr ?_⟩
      exact_mod_cast hp1.2
    have hp_sub : (p.1 - (k : ℝ) * T₀, p.2) ∈ Icc 0 T₀ ×ˢ univ := by
      refine ⟨⟨sub_nonneg.mpr hp1.1, ?_⟩, mem_univ _⟩
      have hle : p.1 ≤ ((k + 1 : ℕ) : ℝ) * T₀ := hp1.2.le
      push_cast at hle
      linarith
    have h0 : 0 ≤ p.1 := (mul_nonneg (Nat.cast_nonneg k) hT₀.le).trans hp1.1
    have hu_eq : uncurry u p = (stepSeq k).u (p.1 - (k : ℝ) * T₀) p.2 := by
      dsimp only [uncurry, u]
      simp only [h0, ↓reduceIte, hfl]
    rw [hu_eq]
    exact (hp hp_sub).symm
  have hX_slab_inv : ∀ k : ℕ, ∀ t ∈ Icc ((k : ℝ) * T₀) (((k + 1 : ℕ) : ℝ) * T₀), ∀ x : ℝ,
      Function.invFun ((stepSeq k).X (t - (k : ℝ) * T₀)) x =
        charLine V w ((k : ℝ) * T₀) x t := by
    intro k t ht x
    let a : ℝ := (k : ℝ) * T₀
    let b : ℝ := ((k + 1 : ℕ) : ℝ) * T₀
    have hab : a ≤ b := by
      dsimp [a, b]
      have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
      exact mul_le_mul_of_nonneg_right hle hT₀.le
    let F : ℝ → ℝ → ℝ := fun τ y ↦ V (w τ y)
    have hF_cont : ContinuousOn (uncurry F) (Icc a b ×ˢ univ) :=
      (hV_lip.continuous.comp hw_cont).continuousOn
    have hF_lip : ∀ τ ∈ Icc a b, ∀ x₁ x₂ : ℝ,
        ‖F τ x₁ - F τ x₂‖ ≤ ((K_V : ℝ) * L_w) * ‖x₁ - x₂‖ := fun τ _ x₁ x₂ ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      have hV := hV_lip.dist_le_mul (w τ x₁) (w τ x₂)
      rw [Real.dist_eq, Real.dist_eq] at hV
      exact (hV.trans (mul_le_mul_of_nonneg_left (hw_space τ x₁ x₂) K_V.coe_nonneg)).trans_eq
        (by ring)
    let z : ℝ := charLine V w a x t
    let γ : ℝ → ℝ := fun τ ↦ (stepSeq k).X (τ - a) z
    have hγ_cont : ContinuousOn γ (Icc a b) := by
      refine Metric.continuousOn_iff.mpr fun τ₀ hτ₀ δ hδ ↦ ?_
      refine ⟨δ / (M_V + 1), by positivity, fun τ hτ hdist ↦ ?_⟩
      rw [Real.dist_eq] at hdist ⊢
      have hτ₀' : τ₀ - a ∈ Icc 0 T₀ := by
        refine ⟨sub_nonneg.mpr hτ₀.1, ?_⟩
        have h2 := hτ₀.2; dsimp [a, b] at h2 ⊢; push_cast at h2; linarith
      have hτ' : τ - a ∈ Icc 0 T₀ := by
        refine ⟨sub_nonneg.mpr hτ.1, ?_⟩
        have h2 := hτ.2; dsimp [a, b] at h2 ⊢; push_cast at h2; linarith
      have htm := (stepSeq k).hX_time (τ - a) hτ' (τ₀ - a) hτ₀' z
      have hsub : |(τ - a) - (τ₀ - a)| = |τ - τ₀| := by ring_nf
      rw [hsub] at htm
      calc |γ τ - γ τ₀| ≤ M_V * |τ - τ₀| := htm
        _ ≤ (M_V + 1) * |τ - τ₀| := by gcongr; linarith
        _ < (M_V + 1) * (δ / (M_V + 1)) := by gcongr
        _ = δ := mul_div_cancel₀ δ (by positivity)
    have hγ_ode : ∀ τ ∈ Icc a b, γ τ = z + ∫ ρ in a..τ, F ρ (γ ρ) := fun τ hτ ↦ by
      have hτ' : τ - a ∈ Icc 0 T₀ := by
        refine ⟨sub_nonneg.mpr hτ.1, ?_⟩
        have h2 := hτ.2; dsimp [a, b] at h2 ⊢; push_cast at h2; linarith
      have hode := (stepSeq k).hX_ode z (τ - a) hτ'
      have hsub : ∫ σ in (0 : ℝ)..(τ - a), V ((stepSeq k).w σ ((stepSeq k).X σ z)) =
          ∫ ρ in a..τ, V ((stepSeq k).w (ρ - a) ((stepSeq k).X (ρ - a) z)) := by
        have hc := intervalIntegral.integral_comp_sub_right
          (fun ρ ↦ V ((stepSeq k).w ρ ((stepSeq k).X ρ z))) a (a := a) (b := τ)
        simpa only [sub_self] using hc.symm
      have hcongr : ∫ ρ in a..τ, V ((stepSeq k).w (ρ - a) ((stepSeq k).X (ρ - a) z)) =
          ∫ ρ in a..τ, F ρ (γ ρ) := by
        refine intervalIntegral.integral_congr fun ρ hρ ↦ ?_
        have hρ_mem : ρ ∈ Icc a b := uIcc_subset_Icc (left_mem_Icc.mpr hab) hτ hρ
        dsimp [F, γ]
        rw [← hw_slab_eq k ρ hρ_mem _]
      change (stepSeq k).X (τ - a) z = z + ∫ ρ in a..τ, F ρ (γ ρ)
      rw [hode, hsub, hcongr]
    have hγ_deriv : ∀ τ ∈ Icc a b, HasDerivWithinAt γ (F τ (γ τ)) (Icc a b) τ := fun τ hτ ↦ by
      let gExt : ℝ → ℝ := fun ρ ↦ F (projIcc a b hab ρ) (γ (projIcc a b hab ρ))
      have hgExt_cont : Continuous gExt :=
        hF_cont.comp_continuous
          ((continuous_subtype_val.comp (continuous_projIcc (h := hab))).prodMk
            (hγ_cont.comp_continuous
              (continuous_subtype_val.comp (continuous_projIcc (h := hab)))
              fun ρ ↦ (projIcc a b hab ρ).2))
          fun ρ ↦ ⟨(projIcc a b hab ρ).2, mem_univ _⟩
      have hprim : HasDerivAt (fun r ↦ z + ∫ ρ in a..r, gExt ρ) (F τ (γ τ)) τ := by
        simpa only [gExt, projIcc_of_mem hab hτ] using
          (hgExt_cont.integral_hasStrictDerivAt a τ).hasDerivAt.const_add z
      have heqOn : EqOn γ (fun r ↦ z + ∫ ρ in a..r, gExt ρ) (Icc a b) := fun r hr ↦ by
        rw [hγ_ode r hr]
        refine congrArg (z + ·) (intervalIntegral.integral_congr fun ρ hρ ↦ ?_)
        simp only [gExt, projIcc_of_mem hab (uIcc_subset_Icc (left_mem_Icc.mpr hab) hr hρ)]
      exact hprim.hasDerivWithinAt.congr heqOn (heqOn hτ)
    have hγ_init : γ a = z := by dsimp [γ]; rw [sub_self, (stepSeq k).hX₀ z]
    have hflow := ODE.eq_nonautFlow_of_hasDerivWithinAt (left_mem_Icc.mpr hab) hF_cont hF_lip
      hγ_cont hγ_init hγ_deriv ht
    have hz_eq : z = ODE.nonautFlow F a b t x a := by
      dsimp [z]
      rw [charLine_apply]
      exact ODE.nonautFlowGlobal_eq_nonautFlow ht (left_mem_Icc.mpr hab) hF_cont hF_lip x
    have hXt_eq : (stepSeq k).X (t - a) z = x := by
      change γ t = x
      rw [hflow, hz_eq]
      exact ODE.nonautFlow_inv ht (left_mem_Icc.mpr hab) hF_cont hF_lip x
    have ht' : t - a ∈ Icc 0 T₀ := by
      refine ⟨sub_nonneg.mpr ht.1, ?_⟩
      have h2 := ht.2; dsimp [a, b] at h2 ⊢; push_cast at h2; linarith
    have hX_inj : Function.Injective ((stepSeq k).X (t - a)) := by
      intro y₁ y₂ heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h := ((stepSeq k).hX_exp (t - a) ht' y₁ y₂ hlt.le).1
        linarith
      · have h := ((stepSeq k).hX_exp (t - a) ht' y₂ y₁ hgt.le).1
        linarith
    conv_lhs => rw [← hXt_eq]
    exact Function.leftInverse_invFun hX_inj z
  have huInit_mass : ∀ k : ℕ, ∀ a b : ℝ, a ≤ b →
      ∫ z in a..b, (stepSeq k).uInit z =
        ∫ y in (charLine V w 0 a ((k : ℝ) * T₀))..(charLine V w 0 b ((k : ℝ) * T₀)), u₀ y := by
    intro k
    induction k with
    | zero =>
      intro a b _
      simp only [Nat.cast_zero, zero_mul, charLine_self]
      rfl
    | succ k ih =>
      intro a b hab
      change ∫ z in a..b, (stepSeq k).u T₀ z =
        ∫ y in (charLine V w 0 a (((k + 1 : ℕ) : ℝ) * T₀))..
          (charLine V w 0 b (((k + 1 : ℕ) : ℝ) * T₀)), u₀ y
      rw [((stepSeq k).hu_props T₀ (right_mem_Icc.mpr hT₀.le)).2.2.2 a b hab]
      have hinv_a := hX_slab_inv k (((k + 1 : ℕ) : ℝ) * T₀) ⟨by
        have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
        exact mul_le_mul_of_nonneg_right hle hT₀.le, le_rfl⟩ a
      have hinv_b := hX_slab_inv k (((k + 1 : ℕ) : ℝ) * T₀) ⟨by
        have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
        exact mul_le_mul_of_nonneg_right hle hT₀.le, le_rfl⟩ b
      have hsubT : (((k + 1 : ℕ) : ℝ) * T₀) - (k : ℝ) * T₀ = T₀ := by push_cast; ring
      rw [hsubT] at hinv_a hinv_b
      rw [hinv_a, hinv_b]
      have hmono := (hX_exp_all ((k : ℝ) * T₀) (((k + 1 : ℕ) : ℝ) * T₀)).1.monotone hab
      rw [ih _ _ hmono]
      rw [hX_comp_all (((k + 1 : ℕ) : ℝ) * T₀) ((k : ℝ) * T₀) 0 a,
        hX_comp_all (((k + 1 : ℕ) : ℝ) * T₀) ((k : ℝ) * T₀) 0 b]
  have hu_props_all : ∀ t : ℝ, 0 ≤ t → AEStronglyMeasurable (u t) volume ∧
      (∀ᵐ x ∂volume, 0 ≤ u t x ∧ u t x ≤ 1) ∧
      (∀ x : ℝ, nonlocalConv ε η (u t) x = w t x) ∧
      (∀ a b : ℝ, a ≤ b →
        ∫ x in a..b, u t x = ∫ y in (charLine V w 0 a t)..(charLine V w 0 b t), u₀ y) := by
    intro t ht
    have hm := hslab_mem t ht
    have hu_eq : u t = (stepSeq (slab t)).u (t - (slab t : ℝ) * T₀) := by
      ext x; dsimp [u]; simp only [ht, ↓reduceIte]
    have hw_eq : w t = (stepSeq (slab t)).w (t - (slab t : ℝ) * T₀) := by
      ext x; dsimp [w]; simp only [ht, ↓reduceIte]
    refine ⟨hu_eq ▸ ((stepSeq (slab t)).hu_props _ hm).1,
      hu_eq ▸ (stepSeq (slab t)).hu_max _ hm, fun x ↦ ?_, fun a b hab ↦ ?_⟩
    · rw [hu_eq, hw_eq]
      exact ((stepSeq (slab t)).hu_props _ hm).2.2.1 x
    · rw [hu_eq, ((stepSeq (slab t)).hu_props _ hm).2.2.2 a b hab]
      have ht_slab : t ∈ Icc ((slab t : ℝ) * T₀) (((slab t + 1 : ℕ) : ℝ) * T₀) :=
        ⟨by linarith [hm.1], by have := hm.2; push_cast; linarith⟩
      rw [hX_slab_inv (slab t) t ht_slab a, hX_slab_inv (slab t) t ht_slab b]
      have hmono := (hX_exp_all ((slab t : ℝ) * T₀) t).1.monotone hab
      rw [huInit_mass (slab t) _ _ hmono,
        hX_comp_all t ((slab t : ℝ) * T₀) 0 a,
        hX_comp_all t ((slab t : ℝ) * T₀) 0 b]
  have hu₀_eq_all : u 0 =ᵐ[volume] u₀ := by
    have hu0 : u 0 = (stepSeq 0).u 0 := by
      ext x; dsimp [u, slab]; simp
    rw [hu0]
    exact (stepSeq 0).hu₀_eq
  have hw₀_eq_all : ∀ x : ℝ, w 0 x = nonlocalConv ε η u₀ x := fun x ↦ by
    have hw0 : w 0 x = (stepSeq 0).w 0 x := by dsimp [w, slab]; simp
    rw [hw0, (stepSeq 0).hw_comp 0 (left_mem_Icc.mpr hT₀.le) x, nonlocalConv_apply]
    simp only [(stepSeq 0).hX₀]
    rfl
  refine ⟨u, w, hu_joint_meas, hu_props_all, fun t _ x ↦ hw_bd_all t x, hw_lip_all,
    hu₀_eq_all, hw₀_eq_all, fun t s y ↦ hX_ode_all t y s, fun t s y ↦ hX_time_all t y s,
    fun t s y₁ y₂ hy ↦ (hX_exp_all t s).2 y₁ y₂ hy, ?_⟩
  intro uPlus R huPlus htail
  have hstep_tail : ∀ k : ℕ,
      ∀ᵐ z ∂volume, R + V uPlus * ((k : ℝ) * T₀) < z → (stepSeq k).uInit z = uPlus := by
    intro k
    induction k with
    | zero =>
      have hu0 : (stepSeq 0).uInit = u₀ := rfl
      simpa only [Nat.cast_zero, zero_mul, mul_zero, add_zero, hu0] using htail
    | succ k ih =>
      have h_next := ((stepSeq k).htail uPlus (R + V uPlus * ((k : ℝ) * T₀)) huPlus ih).2.2 T₀
        (right_mem_Icc.mpr hT₀.le)
      filter_upwards [h_next] with x hx hRx
      apply hx
      have heq : R + V uPlus * ((k : ℝ) * T₀) + V uPlus * T₀ =
          R + V uPlus * (((k + 1 : ℕ) : ℝ) * T₀) := by push_cast; ring
      linarith
  have hw_tail : ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, R + V uPlus * t ≤ x → w t x = uPlus := by
    intro t ht x hx
    have h_res := ((stepSeq (slab t)).htail uPlus (R + V uPlus * ((slab t : ℝ) * T₀))
      huPlus (hstep_tail (slab t))).2.1 (t - (slab t : ℝ) * T₀) (hslab_mem t ht) x
    dsimp [w]; simp only [ht, ↓reduceIte]
    apply h_res
    linarith
  have hu_tail : ∀ t : ℝ, 0 ≤ t → ∀ᵐ x ∂volume, R + V uPlus * t < x → u t x = uPlus := by
    intro t ht
    have h_res := ((stepSeq (slab t)).htail uPlus (R + V uPlus * ((slab t : ℝ) * T₀))
      huPlus (hstep_tail (slab t))).2.2 (t - (slab t : ℝ) * T₀) (hslab_mem t ht)
    filter_upwards [h_res] with x hx hRx
    dsimp [u]; simp only [ht, ↓reduceIte]
    exact hx (by linarith)
  refine ⟨fun t ht y hy ↦ ?_, hw_tail, hu_tail⟩
  let F : ℝ → ℝ → ℝ := fun τ x ↦ V (w τ x)
  have hF_cont : ContinuousOn (uncurry F) (Icc 0 t ×ˢ univ) :=
    (hV_lip.continuous.comp hw_cont).continuousOn
  have hF_lip : ∀ τ ∈ Icc 0 t, ∀ x₁ x₂ : ℝ,
      ‖F τ x₁ - F τ x₂‖ ≤ ((K_V : ℝ) * L_w) * ‖x₁ - x₂‖ := fun τ _ x₁ x₂ ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have hV := hV_lip.dist_le_mul (w τ x₁) (w τ x₂)
    rw [Real.dist_eq, Real.dist_eq] at hV
    exact (hV.trans (mul_le_mul_of_nonneg_left (hw_space τ x₁ x₂) K_V.coe_nonneg)).trans_eq
      (by ring)
  let γ : ℝ → ℝ := fun τ ↦ y + V uPlus * τ
  have hγ_cont : ContinuousOn γ (Icc 0 t) :=
    (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
  have hγ_deriv : ∀ τ ∈ Icc 0 t, HasDerivWithinAt γ (F τ (γ τ)) (Icc 0 t) τ := fun τ hτ ↦ by
    have hd : HasDerivAt γ (V uPlus) τ :=
      (((hasDerivAt_const τ y).add
        ((hasDerivAt_const τ (V uPlus)).mul (hasDerivAt_id τ))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    have hwτ : w τ (γ τ) = uPlus := hw_tail τ hτ.1 (γ τ) (by dsimp [γ]; linarith)
    dsimp [F]
    rw [hwτ]
    exact hd.hasDerivWithinAt
  have heq := ODE.eq_nonautFlow_of_hasDerivWithinAt (left_mem_Icc.mpr ht) hF_cont hF_lip
    hγ_cont (show γ 0 = y by dsimp [γ]; ring) hγ_deriv (right_mem_Icc.mpr ht)
  have hgl := ODE.nonautFlowGlobal_eq_nonautFlow (F := F) (left_mem_Icc.mpr ht)
    (right_mem_Icc.mpr ht) hF_cont hF_lip y
  rw [charLine_apply]
  change ODE.nonautFlowGlobal F 0 y t = γ t
  rw [hgl, ← heq]

end GlobalFlowConstruction

end Papers.arxiv_2311_14528
