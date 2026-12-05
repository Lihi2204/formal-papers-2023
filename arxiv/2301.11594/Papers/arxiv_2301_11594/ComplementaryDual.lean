/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "On Orlicz classes defined
   in terms of associated weight functions", arXiv:2301.11594, https://arxiv.org/abs/2301.11594,
   DOI: https://doi.org/10.1007/s00605-024-01991-x. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11594.FromNFunctionToWeight

import PaperLib.Analysis.OrliczSobolev.Duality
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Slope

/-!
# Complementary $N$-Functions and Dual Sequences

Formalization of Section 6 (`\label{complementarysection}`, lines 969–1222) of Gerhard Schindl,
*On Orlicz classes defined in terms of associated weight functions* (`arXiv:2301.11594`,
`Orlicz.tex`).

## Main declarations

* **Right-inverses and complementary $N$-function representations**: `rightInv`,
  `rightInv_nonneg`, `bddAbove_rightInv_set`,
  `le_rightInv_of_le`, `rightInv_le_iff`,
  `rightInv_monotone`, `rightInv_continuousWithinAt`,
  `rightInv_tendsto_atTop`, `IsNFunctionRightDensity.rightInv`,
  `IsNFunction.nComplement_eq_sub_at_rightInv`,
  `IsNFunction.exists_nComplement_eq_max`,
  `IsNFunction.nRightDeriv_nComplement`,
  `IsNFunction.nComplement_eq_nFunctionOfRightDensity`.
* **Growth relations under complementary $N$-functions**:
  `IsNFunction.orliczPreceqC_nComplement_iff`,
  `IsNFunction.orliczEquivC_nComplement_iff`,
  `IsNFunction.orliczEssStronger_nComplement_iff`,
  `lfyConjPhi_mul_sub_le_of_le_mul_add`,
  `IsNFunction.nComplement_mul_sub_le_of_le_mul_add`,
  `IsNFunction.orliczPreceq_imp_orliczPreceqC_nComplement`,
  `IsNFunction.orliczPreceq_nComplement_of_le_add`,
  `IsNFunction.assocWeightSeq_eq_exp_integral_rightInv`.
* **Complementary associated weight integrals and Legendre–Fenchel conjugates**:
  `gammaWeight`, `phiComplement`,
  `rightInv_rightDeriv_assocNFunction_eq_gammaWeight`,
  `phiComplement_nComplement_bounds`,
  `nComplement_lfyConjPhi_phiAssocWeight_bounds`,
  `phiComplement_equiv_chain`,
  `phiComplement_assocWeightSeq_equiv_chain`,
  `phiComplement_assocWeightSeq_stdMaxPointSeq_equiv_chain`.
* **Dual sequences, step-by-step counting formulas, and integral representations**:
  `dualSeqQuot`, `dualSeq`, `IsLCWeight.dualSeq`,
  `IsLCWeight.dualSeq_one`, `IsLCWeight.weightQuot_dualSeq`,
  `frequently_weightQuot_lt_succ`, `gammaWeight_eq_log_weightQuot`,
  `exists_weightQuot_one_plateau`, `gammaWeight_of_weightQuot_plateau`,
  `gammaWeight_of_one_lt_weightQuot`, `quotCount_dualSeq_of_lt_one`,
  `quotCount_dualSeq_eq_sSup`, `exists_dualSeq_threshold_index`,
  `quotCount_dualSeq_of_threshold_ge_two`,
  `quotCount_dualSeq_of_threshold_one`,
  `gammaWeight_vs_log_quotCount_dualSeq_of_threshold`,
  `gammaWeight_vs_log_quotCount_dualSeq`, `tildeGammaD`,
  `gammaWeight_vs_tildeGammaD`, `dualIntegralFun`,
  `not_isNFunction_dualIntegralFun`,
  `dualIntegralFun_ne_assocNFunction_dualSeq`,
  `dualIntegralFun_equiv_chain`,
  `dualIntegralFun_assocWeightSeq_equiv_chain`,
  `dualIntegralFun_assocWeightSeq_stdMaxPointSeq_equiv_chain`.

## Source correspondence

* `\label{complementarysection}`, `\eqref{fcdef}`,
  `\eqref{Ncomdef}`, `\eqref{Youngtrafo}`: `rightInv`, `IsNFunctionRightDensity.rightInv`,
  `IsNFunction.nComplement_eq_sub_at_rightInv`, `IsNFunction.exists_nComplement_eq_max`,
  `IsNFunction.nRightDeriv_nComplement`, `IsNFunction.nComplement_eq_nFunctionOfRightDensity`.
* `Remark \ref{compequivrem}` `(i)` & `(ii)`, lines 1007–1010:
  `IsNFunction.orliczPreceqC_nComplement_iff`, `IsNFunction.orliczEquivC_nComplement_iff`,
  `IsNFunction.orliczEssStronger_nComplement_iff`, `lfyConjPhi_mul_sub_le_of_le_mul_add`,
  `IsNFunction.nComplement_mul_sub_le_of_le_mul_add`,
  `IsNFunction.orliczPreceq_imp_orliczPreceqC_nComplement`,
  `IsNFunction.orliczPreceq_nComplement_of_le_add`,
  `IsNFunction.assocWeightSeq_eq_exp_integral_rightInv` (together with
  `lfyConjPhi_phiOfWeight_weightFromN_eq` and `assocWeightSeq_eq_exp_nComplement` in
  `FromNFunctionToWeight`).
* `\eqref{complementary}`, `\eqref{complementary1}`, `\eqref{princorequcom}`,
  `Proposition \ref{princorcom}`, `\eqref{Youngtrafoasusual}`, `\eqref{princorcomequ}`,
  `Theorem \ref{princorcom1}`, `Corollary \ref{princorcom1cor}`: `gammaWeight`, `phiComplement`,
  `rightInv_rightDeriv_assocNFunction_eq_gammaWeight`, `phiComplement_nComplement_bounds`,
  `nComplement_lfyConjPhi_phiAssocWeight_bounds`, `phiComplement_equiv_chain`,
  `phiComplement_assocWeightSeq_equiv_chain`,
  `phiComplement_assocWeightSeq_stdMaxPointSeq_equiv_chain`.
* `\eqref{dualdef}`, line 1090, `Proposition \ref{GammaMprop}`, `Proposition \ref{DeltaDprop}`,
  `Theorem \ref{GammaMvsDprop}` (`\eqref{GammaMvsDpropequ}`), `\eqref{complementary2}`,
  `\eqref{GammaMvsDpropequ1}`, `Theorem \ref{princorcom2}`, line 1221:
  `dualSeqQuot`, `dualSeq`, `IsLCWeight.dualSeq`, `IsLCWeight.dualSeq_one`,
  `IsLCWeight.weightQuot_dualSeq`, `frequently_weightQuot_lt_succ`, `gammaWeight_eq_log_weightQuot`,
  `exists_weightQuot_one_plateau`, `gammaWeight_of_weightQuot_plateau`,
  `gammaWeight_of_one_lt_weightQuot`, `quotCount_dualSeq_of_lt_one`, `quotCount_dualSeq_eq_sSup`,
  `exists_dualSeq_threshold_index`, `quotCount_dualSeq_of_threshold_ge_two`,
  `quotCount_dualSeq_of_threshold_one`, `gammaWeight_vs_log_quotCount_dualSeq_of_threshold`,
  `gammaWeight_vs_log_quotCount_dualSeq`, `tildeGammaD`, `gammaWeight_vs_tildeGammaD`,
  `dualIntegralFun`, `not_isNFunction_dualIntegralFun`, `dualIntegralFun_ne_assocNFunction_dualSeq`,
  `dualIntegralFun_equiv_chain`, `dualIntegralFun_assocWeightSeq_equiv_chain`,
  `dualIntegralFun_assocWeightSeq_stdMaxPointSeq_equiv_chain`.

## Formalization Notes

None.
-/

open Filter Finset MeasureTheory Set Topology intervalIntegral

namespace Papers.arxiv_2301_11594

@[expose] public noncomputable section

section RightInverseAndComplement

/-- Right-inverse `s ↦ sSup {t : ℝ | 0 ≤ t ∧ f t ≤ s}` of a real-valued function on `[0, ∞)`. -/
def rightInv (f : ℝ → ℝ) (s : ℝ) : ℝ := sSup {t : ℝ | 0 ≤ t ∧ f t ≤ s}
theorem rightInv_def (f : ℝ → ℝ) :
    rightInv f = fun s ↦ sSup {t : ℝ | 0 ≤ t ∧ f t ≤ s} := rfl
theorem rightInv_apply (f : ℝ → ℝ) (s : ℝ) :
    rightInv f s = sSup {t : ℝ | 0 ≤ t ∧ f t ≤ s} := rfl
/-- Nonnegativity of `rightInv f s` for any `f : ℝ → ℝ` and `s : ℝ`. -/
theorem rightInv_nonneg (f : ℝ → ℝ) (s : ℝ) : 0 ≤ rightInv f s :=
  Real.sSup_nonneg fun _ ht ↦ ht.1
/-- Sublevel sets `{t : ℝ | 0 ≤ t ∧ f t ≤ s}` are bounded above whenever `f` tends to `+∞`. -/
theorem bddAbove_rightInv_set {f : ℝ → ℝ} (hf : Tendsto f atTop atTop) (s : ℝ) :
    BddAbove {t : ℝ | 0 ≤ t ∧ f t ≤ s} := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hf.eventually_gt_atTop s)
  refine ⟨max T 0, fun t ht ↦ ?_⟩
  by_contra hgt; push Not at hgt; linarith [hT t ((le_max_left T 0).trans hgt.le), ht.2]
/-- Any `t ≥ 0` with `f t ≤ s` is bounded above by `rightInv f s` when `f` tends to `+∞`. -/
theorem le_rightInv_of_le {f : ℝ → ℝ} (hf : Tendsto f atTop atTop) {t s : ℝ} (ht : 0 ≤ t)
    (hle : f t ≤ s) : t ≤ rightInv f s :=
  le_csSup (bddAbove_rightInv_set hf s) ⟨ht, hle⟩
/-- Upper-bound characterization `rightInv f s ≤ u ↔ ∀ t > u, s < f t` for `u ≥ 0` when `f`
tends to `+∞`. -/
theorem rightInv_le_iff {f : ℝ → ℝ} (hf : Tendsto f atTop atTop) {s u : ℝ} (hu : 0 ≤ u) :
    rightInv f s ≤ u ↔ ∀ t > u, s < f t := by
  refine ⟨fun hle t ht ↦ ?_, fun hgt ↦ ?_⟩
  · by_contra hnot; push Not at hnot; linarith [le_rightInv_of_le hf (hu.trans ht.le) hnot]
  · let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ f t ≤ s}
    rcases S.eq_empty_or_nonempty with hS | hS
    · simpa [rightInv_apply, S, hS] using hu
    · refine csSup_le hS fun t ht ↦ ?_
      by_contra htu; push Not at htu; linarith [hgt t htu, ht.2]
/-- Monotonicity of `rightInv f` on `ℝ` whenever `f` tends to `+∞` at `+∞`. -/
theorem rightInv_monotone {f : ℝ → ℝ} (hf : Tendsto f atTop atTop) : Monotone (rightInv f) := by
  intro s₁ s₂ hs
  let S₁ : Set ℝ := {t : ℝ | 0 ≤ t ∧ f t ≤ s₁}
  rcases S₁.eq_empty_or_nonempty with hS₁ | hS₁
  · simpa [rightInv_apply, S₁, hS₁] using rightInv_nonneg f s₂
  · exact csSup_le_csSup (bddAbove_rightInv_set hf s₂) hS₁ fun _ ht ↦ ⟨ht.1, ht.2.trans hs⟩
/-- Right-continuity of `rightInv f` at every `s : ℝ` whenever `f` is nondecreasing on `[0, ∞)`
and tends to `+∞` at `+∞`. -/
theorem rightInv_continuousWithinAt {f : ℝ → ℝ} (hmono : MonotoneOn f (Set.Ici 0))
    (htop : Tendsto f atTop atTop) (s : ℝ) :
    ContinuousWithinAt (rightInv f) (Set.Ici s) s := by
  rw [Metric.continuousWithinAt_iff]; intro ε hε
  set r := rightInv f s; have hr : 0 ≤ r := rightInv_nonneg f s
  have hu : 0 ≤ r + ε / 2 := by linarith
  have hsu : s < f (r + ε / 2) := (rightInv_le_iff htop hr).mp le_rfl (r + ε / 2) (by linarith)
  refine ⟨f (r + ε / 2) - s, sub_pos.mpr hsu, fun s' hs' hdist ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hdist
  have hs'_lt : s' < f (r + ε / 2) := by linarith
  have hlo : r ≤ rightInv f s' := rightInv_monotone htop hs'
  have hhi : rightInv f s' ≤ r + ε / 2 := (rightInv_le_iff htop hu).mpr fun t ht ↦
    hs'_lt.trans_le (hmono hu (hu.trans ht.le) ht.le)
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlo)]; linarith
/-- Unboundedness `rightInv f s → +∞` as `s → +∞` whenever `f` tends to `+∞` at `+∞`. -/
theorem rightInv_tendsto_atTop {f : ℝ → ℝ} (htop : Tendsto f atTop atTop) :
    Tendsto (rightInv f) atTop atTop :=
  tendsto_atTop_atTop.mpr fun B ↦ ⟨f (max B 0), fun _ hs ↦
    (le_max_left B 0).trans (le_rightInv_of_le htop (le_max_right B 0) hs)⟩
/-- If `f` is a right-continuous $N$-function density, then its right-inverse `rightInv f` is also
a right-continuous $N$-function density. -/
theorem IsNFunctionRightDensity.rightInv {f : ℝ → ℝ} (hf : IsNFunctionRightDensity f) :
    IsNFunctionRightDensity (Papers.arxiv_2301_11594.rightInv f) := by
  refine ⟨fun s _ ↦ rightInv_continuousWithinAt hf.monotoneOn hf.tendsto_atTop s,
    (rightInv_monotone hf.tendsto_atTop).monotoneOn _,
    le_antisymm ((rightInv_le_iff hf.tendsto_atTop le_rfl).mpr fun _ ht ↦ hf.pos ht)
      (rightInv_nonneg f 0), fun s hs ↦ ?_, rightInv_tendsto_atTop hf.tendsto_atTop⟩
  obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousWithinAt_iff.mp (hf.continuousWithinAt le_rfl) s hs
  have ht : 0 < δ / 2 := half_pos hδ
  have hdist : dist (δ / 2) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht]; exact half_lt_self hδ
  have hft : f (δ / 2) < s := by
    have h := hδ_lt ht.le hdist
    rwa [Real.dist_eq, hf.map_zero, sub_zero, abs_of_nonneg (hf.nonneg ht.le)] at h
  exact ht.trans_le (le_rightInv_of_le hf.tendsto_atTop ht.le hft.le)
private lemma integral_le_mul_of_Ioo {f : ℝ → ℝ} (hf : MonotoneOn f (Set.Ici 0)) {a b s : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (h : ∀ x ∈ Set.Ioo a b, f x ≤ s) :
    ∫ x in a..b, f x ≤ s * (b - a) := by
  have hint_min : IntervalIntegrable (fun x ↦ min (f x) s) volume a b :=
    MonotoneOn.intervalIntegrable fun x hx y hy hxy ↦ min_le_min_right s
      (hf (ha.trans (Set.uIcc_of_le hab ▸ hx).1) (ha.trans (Set.uIcc_of_le hab ▸ hy).1) hxy)
  rw [intervalIntegral.integral_congr_uIoo fun x hx ↦
    (min_eq_left (h x (Set.uIoo_of_le hab ▸ hx))).symm]
  exact (integral_mono_on hab hint_min intervalIntegrable_const fun _ _ ↦
    min_le_right _ _).trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm])
private lemma mul_le_integral_of_Ioo {f : ℝ → ℝ} (hf : MonotoneOn f (Set.Ici 0)) {a b s : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (h : ∀ x ∈ Set.Ioo a b, s ≤ f x) :
    s * (b - a) ≤ ∫ x in a..b, f x := by
  have hint_max : IntervalIntegrable (fun x ↦ max (f x) s) volume a b :=
    MonotoneOn.intervalIntegrable fun x hx y hy hxy ↦ max_le_max_right s
      (hf (ha.trans (Set.uIcc_of_le hab ▸ hx).1) (ha.trans (Set.uIcc_of_le hab ▸ hy).1) hxy)
  rw [intervalIntegral.integral_congr_uIoo fun x hx ↦
    (max_eq_left (h x (Set.uIoo_of_le hab ▸ hx))).symm]
  exact (by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] :
      s * (b - a) = ∫ _ in a..b, s).trans_le
    (integral_mono_on hab intervalIntegrable_const hint_max fun _ _ ↦ le_max_right _ _)
/-- Young's equality: for any $N$-function `F` and `s : ℝ`, `nComplement F s` is attained at
`t = rightInv (nRightDeriv F) |s|`, giving
`nComplement F s = |s| * rightInv (nRightDeriv F) |s| - F (rightInv (nRightDeriv F) |s|)`. -/
theorem IsNFunction.nComplement_eq_sub_at_rightInv {F : ℝ → ℝ}
    (hF : MeasureTheory.IsNFunction F) (s : ℝ) :
    MeasureTheory.nComplement F s =
      |s| * rightInv (nRightDeriv F) |s| - F (rightInv (nRightDeriv F) |s|) := by
  have hf := IsNFunction.isNFunctionRightDensity_nRightDeriv hF
  set a := |s|; set t₀ := rightInv (nRightDeriv F) a
  have ht₀ : 0 ≤ t₀ := rightInv_nonneg _ a
  have hS_ne : ({u : ℝ | 0 ≤ u ∧ nRightDeriv F u ≤ a}).Nonempty :=
    ⟨0, le_rfl, hf.map_zero.trans_le (abs_nonneg s)⟩
  have hsub_int : ∀ u v : ℝ, 0 ≤ u → u ≤ v → F v - F u = ∫ x in u..v, nRightDeriv F x :=
    fun u v hu huv ↦ by
      rw [IsNFunction.eq_nFunctionOfRightDensity_nRightDeriv hF v,
        IsNFunction.eq_nFunctionOfRightDensity_nRightDeriv hF u,
        nFunctionOfRightDensity_of_nonneg _ (hu.trans huv),
        nFunctionOfRightDensity_of_nonneg _ hu,
        integral_interval_sub_left (hf.intervalIntegrable le_rfl (hu.trans huv))
          (hf.intervalIntegrable le_rfl hu)]
  refine le_antisymm ?_ (by simpa [mul_comm] using hF.sub_le_nComplement ht₀ s)
  rw [MeasureTheory.nComplement_def]
  refine csSup_le ⟨0, 0, le_rfl, by simp [hF.map_zero]⟩ fun _ ⟨t, ht, hy⟩ ↦ ?_
  subst hy; rcases le_total t t₀ with htt₀ | ht₀t
  · have hint := integral_le_mul_of_Ioo hf.monotoneOn ht htt₀ fun x hx ↦ by
      obtain ⟨u, hu, hxu⟩ := exists_lt_of_lt_csSup hS_ne hx.2
      exact (hf.monotoneOn (ht.trans hx.1.le) hu.1 hxu.le).trans hu.2
    rw [← hsub_int t t₀ ht htt₀] at hint; linarith
  · have hint := mul_le_integral_of_Ioo hf.monotoneOn ht₀ ht₀t fun x hx ↦
      ((rightInv_le_iff hf.tendsto_atTop ht₀).mp le_rfl x hx.1).le
    rw [← hsub_int t₀ t ht₀ ht₀t] at hint; linarith
/-- Attainment of the supremum in the Legendre–Fenchel representation of `nComplement F`:
`∀ s : ℝ, ∃ t ≥ 0, nComplement F s = |s| * t - F t`. -/
theorem IsNFunction.exists_nComplement_eq_max {F : ℝ → ℝ}
    (hF : MeasureTheory.IsNFunction F) (s : ℝ) :
    ∃ t ≥ 0, MeasureTheory.nComplement F s = |s| * t - F t :=
  ⟨rightInv (nRightDeriv F) |s|, rightInv_nonneg _ _,
    IsNFunction.nComplement_eq_sub_at_rightInv hF s⟩
/-- The right-hand derivative of `nComplement F` on `[0, ∞)` equals the right-inverse of the
right-hand derivative of `F`. -/
theorem IsNFunction.nRightDeriv_nComplement {F : ℝ → ℝ} (hF : MeasureTheory.IsNFunction F)
    {s : ℝ} (hs : 0 ≤ s) :
    nRightDeriv (MeasureTheory.nComplement F) s = rightInv (nRightDeriv F) s := by
  have hg := (IsNFunction.isNFunctionRightDensity_nRightDeriv hF).rightInv
  have hderiv : HasDerivWithinAt (MeasureTheory.nComplement F)
      (rightInv (nRightDeriv F) s) (Set.Ioi s) s := by
    rw [hasDerivWithinAt_iff_tendsto_slope,
      Set.sdiff_singleton_eq_self (Set.notMem_Ioi.mpr le_rfl)]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((hg.continuousWithinAt hs).mono Set.Ioi_subset_Ici_self) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with u hu
      have h1 := IsNFunction.nComplement_eq_sub_at_rightInv hF s
      have h2 := hF.sub_le_nComplement (rightInv_nonneg (nRightDeriv F) s) u
      rw [abs_of_nonneg hs] at h1; rw [abs_of_nonneg (hs.trans hu.le)] at h2
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hu)]; linarith
    · filter_upwards [self_mem_nhdsWithin] with u hu
      have h1 := IsNFunction.nComplement_eq_sub_at_rightInv hF u
      have h2 := hF.sub_le_nComplement (rightInv_nonneg (nRightDeriv F) u) s
      rw [abs_of_nonneg (hs.trans hu.le)] at h1; rw [abs_of_nonneg hs] at h2
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hu)]; linarith
  rw [nRightDeriv_apply]; exact hderiv.derivWithin (uniqueDiffWithinAt_Ioi s)
/-- Equivalence of the Legendre–Fenchel and right-inverse integral definitions of the
complementary $N$-function: `nComplement F = nFunctionOfRightDensity (rightInv (nRightDeriv F))`. -/
theorem IsNFunction.nComplement_eq_nFunctionOfRightDensity {F : ℝ → ℝ}
    (hF : MeasureTheory.IsNFunction F) :
    MeasureTheory.nComplement F = nFunctionOfRightDensity (rightInv (nRightDeriv F)) := by
  ext x
  rw [IsNFunction.eq_nFunctionOfRightDensity_nRightDeriv hF.nComplement x,
    nFunctionOfRightDensity_apply, nFunctionOfRightDensity_apply]
  exact intervalIntegral.integral_congr fun s hs ↦
    IsNFunction.nRightDeriv_nComplement hF (Set.uIcc_of_le (abs_nonneg x) ▸ hs).1

end RightInverseAndComplement

section ComplementGrowthComparison

private lemma nComplement_le_of_le_mul {F G : ℝ → ℝ}
    (hF : MeasureTheory.IsNFunction F) (hG : MeasureTheory.IsNFunction G)
    {K t₀ : ℝ} (hK : 0 < K) (ht₀ : 0 < t₀) (hle : ∀ t ≥ t₀, F t ≤ G (K * t)) :
    ∃ s₁ > 0, ∀ s ≥ s₁,
      MeasureTheory.nComplement G s ≤ MeasureTheory.nComplement F ((2 * K) * s) := by
  have hFG_all : ∀ t ≥ 0, F t ≤ G (K * t) + F t₀ := fun t ht ↦ by
    rcases le_or_gt t t₀ with htt₀ | htt₀
    · linarith [hF.strictMonoOn_Ici.monotoneOn ht ht₀.le htt₀, hG.nonneg (K * t)]
    · linarith [hle t htt₀.le, hF.nonneg t₀]
  have hcomp_add : ∀ s ≥ 0,
      MeasureTheory.nComplement G s ≤ MeasureTheory.nComplement F (K * s) + F t₀ := fun s hs ↦ by
    rw [MeasureTheory.nComplement_def]
    refine csSup_le ⟨0, 0, le_rfl, by simp [hG.map_zero]⟩ fun _ ⟨u, hu, hy⟩ ↦ ?_
    subst hy; have h1 := hFG_all (u / K) (div_nonneg hu hK.le)
    rw [mul_div_cancel₀ u hK.ne'] at h1
    have h2 := hF.sub_le_nComplement (div_nonneg hu hK.le) (K * s)
    rw [abs_of_nonneg (mul_nonneg hK.le hs), show u / K * (K * s) = u * s by
      field_simp [hK.ne']] at h2
    rw [abs_of_nonneg hs]; linarith
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.mp
    ((hF.nComplement.tendsto_atTop.comp (tendsto_id.const_mul_atTop hK)).eventually_ge_atTop (F t₀))
  refine ⟨max s₀ 1, lt_max_of_lt_right zero_lt_one, fun s hs ↦ ?_⟩
  have hs_nn : 0 ≤ s := zero_le_one.trans ((le_max_right _ _).trans hs)
  have hFs : F t₀ ≤ MeasureTheory.nComplement F (K * s) := hs₀ s ((le_max_left _ _).trans hs)
  have hmul : 2 * MeasureTheory.nComplement F (K * s) ≤
      MeasureTheory.nComplement F (2 * (K * s)) :=
    convexOn_mul_le_mul_of_one_le
      (hF.nComplement.convexOn.subset (Set.subset_univ _) (convex_Ici 0))
      hF.nComplement.map_zero one_le_two (mul_nonneg hK.le hs_nn)
  rw [mul_assoc 2 K s]; linarith [hcomp_add s hs_nn]
/-- Order-reversing invariance of `OrliczPreceqC` under complementary $N$-functions:
`OrliczPreceqC F G ↔ OrliczPreceqC (nComplement G) (nComplement F)`. -/
theorem IsNFunction.orliczPreceqC_nComplement_iff {F G : ℝ → ℝ}
    (hF : MeasureTheory.IsNFunction F) (hG : MeasureTheory.IsNFunction G) :
    OrliczPreceqC F G ↔
      OrliczPreceqC (MeasureTheory.nComplement G) (MeasureTheory.nComplement F) := by
  have hfwd : ∀ {A B : ℝ → ℝ}, MeasureTheory.IsNFunction A → MeasureTheory.IsNFunction B →
      OrliczPreceqC A B →
      OrliczPreceqC (MeasureTheory.nComplement B) (MeasureTheory.nComplement A) :=
    fun hA hB ⟨K, hK, t₀, ht₀, hle⟩ ↦
      let ⟨s₁, hs₁, hs_le⟩ := nComplement_le_of_le_mul hA hB hK ht₀ hle
      ⟨2 * K, mul_pos zero_lt_two hK, s₁, hs₁, hs_le⟩
  refine ⟨hfwd hF hG, fun h ↦ ?_⟩
  simpa [hF.nComplement_nComplement, hG.nComplement_nComplement] using
    hfwd hG.nComplement hF.nComplement h
/-- Invariance of `OrliczEquivC` under complementary $N$-functions:
`OrliczEquivC F G ↔ OrliczEquivC (nComplement F) (nComplement G)`. -/
theorem IsNFunction.orliczEquivC_nComplement_iff {F G : ℝ → ℝ}
    (hF : MeasureTheory.IsNFunction F) (hG : MeasureTheory.IsNFunction G) :
    OrliczEquivC F G ↔
      OrliczEquivC (MeasureTheory.nComplement F) (MeasureTheory.nComplement G) := by
  rw [orliczEquivC_iff, orliczEquivC_iff, IsNFunction.orliczPreceqC_nComplement_iff hF hG,
    IsNFunction.orliczPreceqC_nComplement_iff hG hF, and_comm]
/-- Order-reversing invariance of `OrliczEssStronger` under complementary $N$-functions:
`OrliczEssStronger F G ↔ OrliczEssStronger (nComplement G) (nComplement F)`. -/
theorem IsNFunction.orliczEssStronger_nComplement_iff {F G : ℝ → ℝ}
    (hF : MeasureTheory.IsNFunction F) (hG : MeasureTheory.IsNFunction G) :
    OrliczEssStronger F G ↔
      OrliczEssStronger (MeasureTheory.nComplement G) (MeasureTheory.nComplement F) := by
  have hfwd : ∀ {A B : ℝ → ℝ}, MeasureTheory.IsNFunction A → MeasureTheory.IsNFunction B →
      OrliczEssStronger A B →
      OrliczEssStronger (MeasureTheory.nComplement B) (MeasureTheory.nComplement A) := by
    intro A B hA hB h L hL
    obtain ⟨t₀, ht₀, hle⟩ := h (L / 2) (half_pos hL)
    obtain ⟨s₁, hs₁, hs_le⟩ := nComplement_le_of_le_mul hA hB (half_pos hL) ht₀ hle
    exact ⟨s₁, hs₁, fun s hs ↦ by simpa [show 2 * (L / 2) = L by ring] using hs_le s hs⟩
  refine ⟨hfwd hF hG, fun h ↦ ?_⟩
  simpa [hF.nComplement_nComplement, hG.nComplement_nComplement] using
    hfwd hG.nComplement hF.nComplement h
private lemma bddAbove_lfyConjPhi_set {G : ℝ → ℝ} (hG_nn : ∀ t ≥ 0, 0 ≤ G t)
    (hG_sup : Tendsto (fun t ↦ G t / t) atTop atTop) (s : ℝ) :
    BddAbove {r : ℝ | ∃ t ≥ (0 : ℝ), r = |s| * t - G t} := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hG_sup.eventually_ge_atTop |s|)
  let T' := max T 0; refine ⟨|s| * T', ?_⟩; rintro _ ⟨t, ht, rfl⟩
  rcases le_or_gt t T' with htT | htT
  · linarith [hG_nn t ht, mul_le_mul_of_nonneg_left htT (abs_nonneg s)]
  · have ht_pos : 0 < t := lt_of_le_of_lt (le_max_right T 0) htT
    have h1 := (le_div_iff₀ ht_pos).mp (hT t ((le_max_left T 0).trans htT.le))
    linarith [mul_nonneg (abs_nonneg s) (le_max_right T 0)]
/-- Affine-scaling Legendre–Fenchel inequality: if `G` is nonnegative on `[0, ∞)` with
`G t / t → +∞` and `G t ≤ C * F t + D` for all `t ≥ 0` (`C > 0`), then
`C * lfyConjPhi F (s / C) - D ≤ lfyConjPhi G s` for all `s : ℝ`. -/
theorem lfyConjPhi_mul_sub_le_of_le_mul_add {F G : ℝ → ℝ} (hG_nn : ∀ t ≥ 0, 0 ≤ G t)
    (hG_sup : Tendsto (fun t ↦ G t / t) atTop atTop) {C D : ℝ} (hC : 0 < C)
    (hle : ∀ t ≥ 0, G t ≤ C * F t + D) (s : ℝ) :
    C * lfyConjPhi F (s / C) - D ≤ lfyConjPhi G s := by
  have hbdd := bddAbove_lfyConjPhi_set hG_nn hG_sup s
  have hsup : lfyConjPhi F (s / C) ≤ (lfyConjPhi G s + D) / C := by
    rw [lfyConjPhi_apply]
    refine csSup_le ⟨-F 0, 0, le_rfl, by simp⟩ fun _ ⟨t, ht, hr⟩ ↦ ?_
    subst hr; rw [le_div_iff₀ hC]
    have hG_le : |s| * t - G t ≤ lfyConjPhi G s := by
      rw [lfyConjPhi_apply]; exact le_csSup hbdd ⟨t, ht, rfl⟩
    have habs : (|s / C| * t - F t) * C = |s| * t - C * F t := by
      rw [abs_div, abs_of_pos hC]; field_simp [hC.ne']
    linarith [hle t ht]
  linarith [(le_div_iff₀ hC).mp hsup]
/-- Affine-scaling `nComplement` inequality: for any $N$-function `G`, `C > 0`, and
`∀ t ≥ 0, G t ≤ C * F t + D`, one has `C * nComplement F (s / C) - D ≤ nComplement G s`
for all `s : ℝ`. -/
theorem IsNFunction.nComplement_mul_sub_le_of_le_mul_add {F G : ℝ → ℝ}
    (hG : MeasureTheory.IsNFunction G) {C D : ℝ} (hC : 0 < C)
    (hle : ∀ t ≥ 0, G t ≤ C * F t + D) (s : ℝ) :
    C * MeasureTheory.nComplement F (s / C) - D ≤ MeasureTheory.nComplement G s := by
  simpa only [lfyConjPhi_eq_nComplement] using
    lfyConjPhi_mul_sub_le_of_le_mul_add (fun t _ ↦ hG.nonneg t) hG.tendsto_div_atTop hC hle s
/-- If `OrliczPreceq F G` holds for $N$-functions `F, G`, then there exist `C, D ≥ 1` with
`G t ≤ C * F t + D` on `[0, ∞)` and `C * nComplement F (s / C) - D ≤ nComplement G s` on `ℝ`,
yielding `OrliczPreceqC (nComplement F) (nComplement G)`. -/
theorem IsNFunction.orliczPreceq_imp_orliczPreceqC_nComplement {F G : ℝ → ℝ}
    (hF : MeasureTheory.IsNFunction F) (hG : MeasureTheory.IsNFunction G)
    (hpre : OrliczPreceq F G) :
    (∃ C ≥ (1 : ℝ), ∃ D ≥ (1 : ℝ), (∀ t ≥ 0, G t ≤ C * F t + D) ∧
        (∀ s : ℝ, C * MeasureTheory.nComplement F (s / C) - D ≤ MeasureTheory.nComplement G s)) ∧
      OrliczPreceqC (MeasureTheory.nComplement F) (MeasureTheory.nComplement G) := by
  obtain ⟨t₀, _, C, hC1, hle⟩ := (orliczPreceq_iff).mp hpre
  let D := max (G t₀) 1; have hD1 : 1 ≤ D := le_max_right _ _
  have hGF : ∀ t ≥ 0, G t ≤ C * F t + D := fun t ht ↦ by
    rcases le_or_gt t t₀ with htt₀ | htt₀
    · have h1 := (hG.strictMonoOn_Ici.monotoneOn ht (ht.trans htt₀) htt₀).trans (le_max_left _ 1)
      linarith [mul_nonneg (zero_le_one.trans hC1) (hF.nonneg t)]
    · linarith [hle t htt₀.le]
  refine ⟨⟨C, hC1, D, hD1, hGF,
      IsNFunction.nComplement_mul_sub_le_of_le_mul_add hG (zero_lt_one.trans_le hC1) hGF⟩, ?_⟩
  exact (IsNFunction.orliczPreceqC_nComplement_iff hG hF).mp
    (orliczPreceq_imp_orliczPreceqC
      (Or.inl ⟨hF.map_zero, hF.convexOn.subset (Set.subset_univ _) (convex_Ici 0)⟩) hpre)
/-- Additive-constant `C = 1` refinement: if `G` is an $N$-function and `G t ≤ F t + D` for all
`t ≥ 0`, then `nComplement F s - D ≤ nComplement G s` for all `s : ℝ` and
`OrliczPreceq (nComplement G) (nComplement F)`. -/
theorem IsNFunction.orliczPreceq_nComplement_of_le_add {F G : ℝ → ℝ}
    (hG : MeasureTheory.IsNFunction G) {D : ℝ} (hle : ∀ t ≥ 0, G t ≤ F t + D) :
    (∀ s : ℝ, MeasureTheory.nComplement F s - D ≤ MeasureTheory.nComplement G s) ∧
      OrliczPreceq (MeasureTheory.nComplement G) (MeasureTheory.nComplement F) := by
  have hsub : ∀ s : ℝ, MeasureTheory.nComplement F s - D ≤ MeasureTheory.nComplement G s :=
    fun s ↦ by
      simpa using IsNFunction.nComplement_mul_sub_le_of_le_mul_add (F := F) (D := D) hG zero_lt_one
        (fun t ht ↦ by simpa only [one_mul] using hle t ht) s
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.mp
    (hG.nComplement.tendsto_atTop.eventually_ge_atTop (max D 1))
  refine ⟨hsub, ⟨max s₀ 1, lt_max_of_lt_right zero_lt_one, 2, one_le_two, fun s hs ↦ ?_⟩⟩
  linarith [hsub s, hs₀ s ((le_max_left _ _).trans hs), le_max_left D 1]
/-- Integral-exponential representation of the associated weight sequence of an $N$-function `F`:
`assocWeightSeq F j = exp (∫ s in 0..j, rightInv (nRightDeriv F) s)`. -/
theorem IsNFunction.assocWeightSeq_eq_exp_integral_rightInv {F : ℝ → ℝ}
    (hF : MeasureTheory.IsNFunction F) (j : ℕ) :
    assocWeightSeq F j = Real.exp (∫ s in (0 : ℝ)..(j : ℝ), rightInv (nRightDeriv F) s) := by
  rw [assocWeightSeq_eq_exp_nComplement hF j, IsNFunction.nComplement_eq_nFunctionOfRightDensity hF,
    nFunctionOfRightDensity_of_nonneg _ (Nat.cast_nonneg j)]

end ComplementGrowthComparison

section ComplementaryAssocWeight

private lemma integral_abs_props {g : ℝ → ℝ} (hnn : ∀ s : ℝ, 0 ≤ g s) (hmono : Monotone g)
    (htop : Tendsto g atTop atTop) :
    let F : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..|x|, g s
    (∀ x : ℝ, 0 ≤ F x) ∧ MonotoneOn F (Set.Ici 0) ∧ Tendsto (fun t ↦ F t / t) atTop atTop := by
  intro F
  refine ⟨fun x ↦ intervalIntegral.integral_nonneg (μ := volume) (abs_nonneg x) fun s _ ↦ hnn s,
    fun a ha b hb hab ↦ ?_, tendsto_div_atTop_of_integral_rightContinuous (hmono.monotoneOn _)
      (fun s _ ↦ hnn s) htop fun t ht ↦ by dsimp only [F]; rw [abs_of_nonneg ht]⟩
  dsimp only [F]; rw [abs_of_nonneg ha, abs_of_nonneg hb,
    ← intervalIntegral.integral_add_adjacent_intervals
      ((hmono.monotoneOn _).intervalIntegrable : IntervalIntegrable g volume 0 a)
      ((hmono.monotoneOn _).intervalIntegrable : IntervalIntegrable g volume a b)]
  linarith [intervalIntegral.integral_nonneg (μ := volume) hab fun s _ ↦ hnn s]
/-- Complementary counting function `s ↦ sSup {t : ℝ | 0 ≤ t ∧ (quotCount M (exp t) : ℝ) ≤ s}`
associated with a weight sequence `M`. -/
def gammaWeight (M : ℕ → ℝ) (s : ℝ) : ℝ :=
  sSup {t : ℝ | 0 ≤ t ∧ (Ultradifferentiable.quotCount M (Real.exp t) : ℝ) ≤ s}
theorem gammaWeight_def (M : ℕ → ℝ) :
    gammaWeight M =
      fun s ↦ sSup {t : ℝ | 0 ≤ t ∧ (Ultradifferentiable.quotCount M (Real.exp t) : ℝ) ≤ s} := rfl
theorem gammaWeight_apply (M : ℕ → ℝ) (s : ℝ) :
    gammaWeight M s =
      sSup {t : ℝ | 0 ≤ t ∧ (Ultradifferentiable.quotCount M (Real.exp t) : ℝ) ≤ s} := rfl
/-- Expression of `gammaWeight M` in terms of `rightInv`. -/
theorem gammaWeight_eq_rightInv (M : ℕ → ℝ) (s : ℝ) :
    gammaWeight M s =
      rightInv (fun t ↦ (Ultradifferentiable.quotCount M (Real.exp t) : ℝ)) s := rfl
/-- Nonnegativity of `gammaWeight M s` for all `M : ℕ → ℝ` and `s : ℝ`. -/
theorem gammaWeight_nonneg (M : ℕ → ℝ) (s : ℝ) : 0 ≤ gammaWeight M s := rightInv_nonneg _ s
/-- Monotonicity of `gammaWeight M` on `ℝ` for any `M` satisfying `IsLCWeight`. -/
theorem gammaWeight_monotone {M : ℕ → ℝ} (hM : IsLCWeight M) : Monotone (gammaWeight M) :=
  rightInv_monotone (quotCount_exp_tendsto_atTop hM)
/-- Right-continuity of `gammaWeight M` at every `s : ℝ` for any `M` satisfying `IsLCWeight`. -/
theorem gammaWeight_continuousWithinAt {M : ℕ → ℝ} (hM : IsLCWeight M) (s : ℝ) :
    ContinuousWithinAt (gammaWeight M) (Set.Ici s) s :=
  rightInv_continuousWithinAt ((quotCount_exp_monotone hM).monotoneOn _)
    (quotCount_exp_tendsto_atTop hM) s
/-- Unboundedness `gammaWeight M s → +∞` as `s → +∞` for any `M` satisfying `IsLCWeight`. -/
theorem gammaWeight_tendsto_atTop {M : ℕ → ℝ} (hM : IsLCWeight M) :
    Tendsto (gammaWeight M) atTop atTop :=
  rightInv_tendsto_atTop (quotCount_exp_tendsto_atTop hM)
/-- Complementary associated integral function `x ↦ ∫ s in 0..|x|, gammaWeight M s`. -/
def phiComplement (M : ℕ → ℝ) (x : ℝ) : ℝ := ∫ s in (0 : ℝ)..|x|, gammaWeight M s
theorem phiComplement_def (M : ℕ → ℝ) :
    phiComplement M = fun x ↦ ∫ s in (0 : ℝ)..|x|, gammaWeight M s := rfl
theorem phiComplement_apply (M : ℕ → ℝ) (x : ℝ) :
    phiComplement M x = ∫ s in (0 : ℝ)..|x|, gammaWeight M s := rfl
@[simp, grind =] theorem phiComplement_zero (M : ℕ → ℝ) : phiComplement M 0 = 0 := by
  simp [phiComplement_apply]
@[simp, grind =] theorem phiComplement_neg (M : ℕ → ℝ) (x : ℝ) :
    phiComplement M (-x) = phiComplement M x := by simp [phiComplement_apply]
@[simp, grind =] theorem phiComplement_abs (M : ℕ → ℝ) (x : ℝ) :
    phiComplement M |x| = phiComplement M x := by simp [phiComplement_apply]
/-- Evaluation of `phiComplement M` on `[0, ∞)`. -/
theorem phiComplement_of_nonneg (M : ℕ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    phiComplement M x = ∫ s in (0 : ℝ)..x, gammaWeight M s := by
  rw [phiComplement_apply, abs_of_nonneg hx]
/-- Nonnegativity of `phiComplement M` on `ℝ`. -/
theorem phiComplement_nonneg (M : ℕ → ℝ) (x : ℝ) : 0 ≤ phiComplement M x :=
  intervalIntegral.integral_nonneg (μ := volume) (abs_nonneg x) fun s _ ↦ gammaWeight_nonneg M s
/-- Monotonicity of `phiComplement M` on `[0, ∞)` when `M` satisfies `IsLCWeight`. -/
theorem phiComplement_monotoneOn {M : ℕ → ℝ} (hM : IsLCWeight M) :
    MonotoneOn (phiComplement M) (Set.Ici 0) :=
  (integral_abs_props (gammaWeight_nonneg M) (gammaWeight_monotone hM)
    (gammaWeight_tendsto_atTop hM)).2.1
/-- Superlinearity `phiComplement M t / t → +∞` as `t → +∞` when `M` satisfies `IsLCWeight`. -/
theorem phiComplement_tendsto_div_atTop {M : ℕ → ℝ} (hM : IsLCWeight M) :
    Tendsto (fun t ↦ phiComplement M t / t) atTop atTop :=
  (integral_abs_props (gammaWeight_nonneg M) (gammaWeight_monotone hM)
    (gammaWeight_tendsto_atTop hM)).2.2
/-- Eventual agreement of `rightInv (nRightDeriv (assocNFunction M))` and
`nRightDeriv (nComplement (assocNFunction M))` with `gammaWeight M` for `s ≥ s₀ > 0`. -/
theorem rightInv_rightDeriv_assocNFunction_eq_gammaWeight {M : ℕ → ℝ} (hM : IsLCWeight M) :
    ∃ s₀ > 0, ∀ s ≥ s₀,
      rightInv (nRightDeriv (assocNFunction M)) s = gammaWeight M s ∧
        nRightDeriv (MeasureTheory.nComplement (assocNFunction M)) s = gammaWeight M s := by
  have hFM := assocNFunction_isNFunction hM
  have hfM := IsNFunction.isNFunctionRightDensity_nRightDeriv hFM
  obtain ⟨t₀, ht₀, heq⟩ := assocNFunction_rightDeriv_eq_quotCount hM
  let s₀ := nRightDeriv (assocNFunction M) t₀; have hs₀ : 0 < s₀ := hfM.pos ht₀
  refine ⟨s₀, hs₀, fun s hs ↦ ?_⟩
  have hri : rightInv (nRightDeriv (assocNFunction M)) s = gammaWeight M s := by
    rw [gammaWeight_eq_rightInv, rightInv_apply, rightInv_apply]
    congr 1; ext t; refine and_congr_right fun ht ↦ ?_
    rcases le_or_gt t t₀ with htt₀ | htt₀
    · exact iff_of_true ((hfM.monotoneOn ht ht₀.le htt₀).trans hs)
        (((quotCount_exp_monotone hM htt₀).trans_eq (heq t₀ le_rfl).symm).trans hs)
    · rw [heq t htt₀.le]
  exact ⟨hri, (IsNFunction.nRightDeriv_nComplement hFM (hs₀.le.trans hs)).trans hri⟩
private lemma orliczEquiv_and_equivC_of_add_bounds {G F : ℝ → ℝ}
    (hF : MeasureTheory.IsNFunction F) {C D : ℝ}
    (hCD : ∀ t ≥ 0, G t - C ≤ F t ∧ F t ≤ G t + D) :
    OrliczEquivC G F ∧ OrliczEquiv G F := by
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.mp (hF.tendsto_atTop.eventually_ge_atTop (max C 1))
  obtain ⟨t₂, ht₂⟩ := eventually_atTop.mp (hF.tendsto_atTop.eventually_ge_atTop (2 * max D 1))
  have heq : OrliczEquiv G F :=
    ⟨⟨max t₂ 1, lt_max_of_lt_right zero_lt_one, 2, one_le_two, fun t ht ↦ by
        have ht0 : 0 ≤ t := zero_le_one.trans ((le_max_right _ _).trans ht)
        linarith [(hCD t ht0).2, ht₂ t ((le_max_left _ _).trans ht), le_max_left D 1]⟩,
      ⟨max t₁ 1, lt_max_of_lt_right zero_lt_one, 2, one_le_two, fun t ht ↦ by
        have ht0 : 0 ≤ t := zero_le_one.trans ((le_max_right _ _).trans ht)
        linarith [(hCD t ht0).1, ht₁ t ((le_max_left _ _).trans ht), le_max_left C 1]⟩⟩
  have hconvF : F 0 = 0 ∧ ConvexOn ℝ (Set.Ici 0) F :=
    ⟨hF.map_zero, hF.convexOn.subset (Set.subset_univ _) (convex_Ici 0)⟩
  exact ⟨⟨orliczPreceq_imp_orliczPreceqC (Or.inl hconvF) heq.2,
    orliczPreceq_imp_orliczPreceqC (Or.inr hconvF) heq.1⟩, heq⟩
/-- Uniform additive bounds and mutual `OrliczEquivC` and `OrliczEquiv` equivalences between
`phiComplement M` and `nComplement (assocNFunction M)` for any `M` satisfying `IsLCWeight`. -/
theorem phiComplement_nComplement_bounds {M : ℕ → ℝ} (hM : IsLCWeight M) :
    (∃ C ≥ (1 : ℝ), ∃ D ≥ (1 : ℝ), ∀ t ≥ 0,
        phiComplement M t - C ≤ MeasureTheory.nComplement (assocNFunction M) t ∧
          MeasureTheory.nComplement (assocNFunction M) t ≤ phiComplement M t + D) ∧
      OrliczEquivC (phiComplement M) (MeasureTheory.nComplement (assocNFunction M)) ∧
      OrliczEquiv (phiComplement M) (MeasureTheory.nComplement (assocNFunction M)) := by
  have hFM := assocNFunction_isNFunction hM
  have hfMc := (IsNFunction.isNFunctionRightDensity_nRightDeriv hFM).rightInv
  obtain ⟨s₀, hs₀, heq⟩ := rightInv_rightDeriv_assocNFunction_eq_gammaWeight hM
  let C := max (phiComplement M s₀) 1
  let D := max (MeasureTheory.nComplement (assocNFunction M) s₀) 1
  have hCD : ∀ t ≥ 0, phiComplement M t - C ≤ MeasureTheory.nComplement (assocNFunction M) t ∧
      MeasureTheory.nComplement (assocNFunction M) t ≤ phiComplement M t + D := fun t ht ↦ by
    rcases le_or_gt t s₀ with hts₀ | hts₀
    · have h1 : phiComplement M t ≤ C :=
        (phiComplement_monotoneOn hM ht hs₀.le hts₀).trans (le_max_left _ 1)
      have h2 : MeasureTheory.nComplement (assocNFunction M) t ≤ D :=
        (hFM.nComplement.strictMonoOn_Ici.monotoneOn ht hs₀.le hts₀).trans (le_max_left _ 1)
      exact ⟨by linarith [hFM.nComplement.nonneg t], by linarith [phiComplement_nonneg M t]⟩
    · have htail : ∫ s in s₀..t, gammaWeight M s =
          ∫ s in s₀..t, rightInv (nRightDeriv (assocNFunction M)) s :=
        intervalIntegral.integral_congr fun s hs_mem ↦ by
          rw [Set.uIcc_of_le hts₀.le] at hs_mem; exact (heq s hs_mem.1).1.symm
      have hphi_split : phiComplement M t =
          phiComplement M s₀ + ∫ s in s₀..t, gammaWeight M s := by
        rw [phiComplement_of_nonneg M ht, phiComplement_of_nonneg M hs₀.le,
          ← intervalIntegral.integral_add_adjacent_intervals
            (((gammaWeight_monotone hM).monotoneOn _).intervalIntegrable)
            (((gammaWeight_monotone hM).monotoneOn _).intervalIntegrable)]
      have hFc_split : MeasureTheory.nComplement (assocNFunction M) t =
          MeasureTheory.nComplement (assocNFunction M) s₀ +
            ∫ s in s₀..t, rightInv (nRightDeriv (assocNFunction M)) s := by
        rw [IsNFunction.nComplement_eq_nFunctionOfRightDensity hFM,
          nFunctionOfRightDensity_of_nonneg _ ht, nFunctionOfRightDensity_of_nonneg _ hs₀.le,
          ← intervalIntegral.integral_add_adjacent_intervals
            (hfMc.intervalIntegrable le_rfl hs₀.le) (hfMc.intervalIntegrable hs₀.le ht)]
      exact ⟨by linarith [hFM.nComplement.nonneg s₀, le_max_left (phiComplement M s₀) 1],
        by linarith [phiComplement_nonneg M s₀,
          le_max_left (MeasureTheory.nComplement (assocNFunction M) s₀) 1]⟩
  exact ⟨⟨C, le_max_right _ _, D, le_max_right _ _, hCD⟩,
    orliczEquiv_and_equivC_of_add_bounds hFM.nComplement hCD⟩
/-- Uniform additive bounds and mutual `OrliczEquivC` and `OrliczEquiv` equivalences between
`nComplement (assocNFunction M)` and `lfyConjPhi (phiAssocWeight M)` for `IsLCWeight M`. -/
theorem nComplement_lfyConjPhi_phiAssocWeight_bounds {M : ℕ → ℝ} (hM : IsLCWeight M) :
    (∃ C ≥ (1 : ℝ), ∃ D ≥ (1 : ℝ), ∀ s : ℝ,
        -C + MeasureTheory.nComplement (assocNFunction M) s ≤ lfyConjPhi (phiAssocWeight M) s ∧
          lfyConjPhi (phiAssocWeight M) s ≤ MeasureTheory.nComplement (assocNFunction M) s + D) ∧
      OrliczEquivC (MeasureTheory.nComplement (assocNFunction M))
        (lfyConjPhi (phiAssocWeight M)) ∧
      OrliczEquiv (MeasureTheory.nComplement (assocNFunction M))
        (lfyConjPhi (phiAssocWeight M)) := by
  have hFM := assocNFunction_isNFunction hM
  obtain ⟨⟨C₁, hC₁, D₁, hD₁, hCD₁⟩, _⟩ := assocNFunction_equiv_bounds hM
  have hlo : ∀ s : ℝ,
      -C₁ + MeasureTheory.nComplement (assocNFunction M) s ≤ lfyConjPhi (phiAssocWeight M) s :=
    fun s ↦ by
      have h := lfyConjPhi_mul_sub_le_of_le_mul_add (F := assocNFunction M) (D := C₁)
        (fun t _ ↦ phiAssocWeight_nonneg hM t) (phiAssocWeight_tendsto_div_atTop hM) zero_lt_one
        (fun t ht ↦ by linarith [(hCD₁ t ht).1]) s
      rw [one_mul, div_one, lfyConjPhi_eq_nComplement] at h; linarith
  have hhi : ∀ s : ℝ,
      lfyConjPhi (phiAssocWeight M) s ≤ MeasureTheory.nComplement (assocNFunction M) s + D₁ :=
    fun s ↦ by
      have h := lfyConjPhi_mul_sub_le_of_le_mul_add (F := phiAssocWeight M) (D := D₁)
        (fun t _ ↦ hFM.nonneg t) hFM.tendsto_div_atTop zero_lt_one
        (fun t ht ↦ by linarith [(hCD₁ t ht).2]) s
      rw [one_mul, div_one, lfyConjPhi_eq_nComplement (assocNFunction M)] at h; linarith
  have heq := orliczEquiv_and_equivC_of_add_bounds hFM.nComplement
    (G := lfyConjPhi (phiAssocWeight M)) (C := D₁) (D := C₁)
    (fun t _ ↦ ⟨by linarith [hhi t], by linarith [hlo t]⟩)
  exact ⟨⟨C₁, hC₁, D₁, hD₁, fun s ↦ ⟨hlo s, hhi s⟩⟩, heq.1.symm, heq.2.symm⟩
/-- Equivalence chains `phiComplement M ∼_c nComplement (assocNFunction M) ∼_c
lfyConjPhi (phiAssocWeight M)` and `phiComplement M ∼ nComplement (assocNFunction M) ∼
lfyConjPhi (phiAssocWeight M)` for any `M` satisfying `IsLCWeight`. -/
theorem phiComplement_equiv_chain {M : ℕ → ℝ} (hM : IsLCWeight M) :
    OrliczEquivC (phiComplement M) (MeasureTheory.nComplement (assocNFunction M)) ∧
      OrliczEquivC (MeasureTheory.nComplement (assocNFunction M)) (lfyConjPhi (phiAssocWeight M)) ∧
      OrliczEquiv (phiComplement M) (MeasureTheory.nComplement (assocNFunction M)) ∧
      OrliczEquiv (MeasureTheory.nComplement (assocNFunction M)) (lfyConjPhi (phiAssocWeight M)) :=
  ⟨(phiComplement_nComplement_bounds hM).2.1,
    (nComplement_lfyConjPhi_phiAssocWeight_bounds hM).2.1,
    (phiComplement_nComplement_bounds hM).2.2,
    (nComplement_lfyConjPhi_phiAssocWeight_bounds hM).2.2⟩
/-- Complementary equivalence chains for the associated weight sequence `assocWeightSeq G` and any
valid maximizer sequence `tseq` of an $N$-function `G`. -/
theorem phiComplement_assocWeightSeq_equiv_chain {G : ℝ → ℝ} (hG : MeasureTheory.IsNFunction G)
    {tseq : ℕ → ℝ} (ht0 : tseq 0 ≤ 1) (ht : ∀ j ≥ 1, IsWeightFromNMaxPoint G j (tseq j)) :
    (OrliczEquivC (lfyConjPhi (phiAssocWeight (assocWeightSeq G)))
        (phiComplement (assocWeightSeq G)) ∧
      OrliczEquivC (phiComplement (assocWeightSeq G))
        (MeasureTheory.nComplement (assocNFunction (assocWeightSeq G))) ∧
      OrliczEquivC (MeasureTheory.nComplement (assocNFunction (assocWeightSeq G)))
        (MeasureTheory.nComplement G) ∧
      OrliczEquivC (MeasureTheory.nComplement G) (lfyConjPhi (phiFromN tseq))) ∧
      (OrliczEquiv (lfyConjPhi (phiAssocWeight (assocWeightSeq G)))
        (phiComplement (assocWeightSeq G)) ∧
      OrliczEquiv (phiComplement (assocWeightSeq G))
        (MeasureTheory.nComplement (assocNFunction (assocWeightSeq G)))) := by
  let MG := assocWeightSeq G
  have hMG : IsLCWeight MG := IsNFunction.isLCWeight_assocWeightSeq hG
  have hFMG := assocNFunction_isNFunction hMG; have hchain := phiComplement_equiv_chain hMG
  have hGF : OrliczEquivC (MeasureTheory.nComplement (assocNFunction MG))
      (MeasureTheory.nComplement G) :=
    (IsNFunction.orliczEquivC_nComplement_iff hFMG hG).mp
      (assocNFunction_assocWeightSeq_equiv hG).2.2.1.symm
  obtain ⟨C, _, hphi_bd⟩ := phiFromN_assocWeight_bounds hG ht0 ht
  obtain ⟨⟨C₁, _, D₁, _, hFM_bd⟩, _⟩ := assocNFunction_equiv_bounds hMG
  have hphi_nn : ∀ t ≥ 0, 0 ≤ phiFromN tseq t := fun t ht_nn ↦ by
    rw [phiFromN_of_nonneg tseq ht_nn]
    exact intervalIntegral.integral_nonneg (μ := volume) ht_nn fun _ _ ↦ Nat.cast_nonneg _
  have hphi_sup : Tendsto (fun t ↦ phiFromN tseq t / t) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (((phiAssocWeight_tendsto_div_atTop hMG).atTop_add
        ((tendsto_const_nhds (x := -C)).div_atTop tendsto_id)).atTop_div_const zero_lt_two)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht_pos
    have h := hphi_bd t ht_pos.le; dsimp only [Function.comp_def, id_eq]
    rw [div_le_iff₀ zero_lt_two, ← add_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right ht_pos]
    linarith [h.2.1, h.2.2.1]
  have hconj_lo : ∀ s : ℝ,
      MeasureTheory.nComplement (assocNFunction MG) s - C₁ ≤ lfyConjPhi (phiFromN tseq) s :=
    fun s ↦ by
      have h := lfyConjPhi_mul_sub_le_of_le_mul_add (F := assocNFunction MG) (D := C₁)
        hphi_nn hphi_sup zero_lt_one
        (fun t ht_nn ↦ by linarith [(hphi_bd t ht_nn).1, (hFM_bd t ht_nn).1]) s
      rwa [one_mul, div_one, lfyConjPhi_eq_nComplement (assocNFunction MG)] at h
  have hconj_hi : ∀ s : ℝ,
      2 * lfyConjPhi (phiFromN tseq) (s / 2) - (C + D₁) ≤
        MeasureTheory.nComplement (assocNFunction MG) s :=
    fun s ↦ by
      have h := lfyConjPhi_mul_sub_le_of_le_mul_add (F := phiFromN tseq) (D := C + D₁)
        (fun t _ ↦ hFMG.nonneg t) hFMG.tendsto_div_atTop zero_lt_two (fun t ht_nn ↦ by
          linarith [(hFM_bd t ht_nn).2, (hphi_bd t ht_nn).2.1, (hphi_bd t ht_nn).2.2.1]) s
      rwa [lfyConjPhi_eq_nComplement (assocNFunction MG)] at h
  have hconvFc := hFMG.nComplement.convexOn.subset (Set.subset_univ _) (convex_Ici 0)
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.mp (hFMG.nComplement.tendsto_atTop.eventually_ge_atTop C₁)
  obtain ⟨s₂, hs₂⟩ := eventually_atTop.mp
    ((hFMG.nComplement.tendsto_atTop.comp
      (tendsto_id.const_mul_atTop zero_lt_two)).eventually_ge_atTop (C + D₁))
  have hFc_phiG : OrliczEquivC (MeasureTheory.nComplement (assocNFunction MG))
      (lfyConjPhi (phiFromN tseq)) := by
    refine ⟨⟨2, zero_lt_two, max s₁ 1, lt_max_of_lt_right zero_lt_one, fun s hs ↦ ?_⟩,
      ⟨4, by norm_num, max s₂ 1, lt_max_of_lt_right zero_lt_one, fun s hs ↦ ?_⟩⟩
    · have hs_nn : 0 ≤ s := zero_le_one.trans ((le_max_right _ _).trans hs)
      have hmul := convexOn_mul_le_mul_of_one_le hconvFc hFMG.nComplement.map_zero one_le_two hs_nn
      linarith [hs₁ s ((le_max_left _ _).trans hs), hconj_lo (2 * s)]
    · have hs_nn : 0 ≤ s := zero_le_one.trans ((le_max_right _ _).trans hs)
      have hphi0_nn : 0 ≤ lfyConjPhi (phiFromN tseq) s := by
        rw [lfyConjPhi_apply]
        exact le_csSup (bddAbove_lfyConjPhi_set hphi_nn hphi_sup s)
          ⟨0, le_rfl, by simp [phiFromN_zero]⟩
      have h2 := hconj_hi (2 * s); rw [mul_div_cancel_left₀ s two_ne_zero] at h2
      have hs₂' : C + D₁ ≤ MeasureTheory.nComplement (assocNFunction MG) (2 * s) :=
        hs₂ s ((le_max_left _ _).trans hs)
      have hmul := convexOn_mul_le_mul_of_one_le hconvFc hFMG.nComplement.map_zero one_le_two
        (mul_nonneg zero_le_two hs_nn)
      rw [show (4 : ℝ) * s = 2 * (2 * s) by ring]; linarith
  exact ⟨⟨hchain.2.1.symm.trans hchain.1.symm, hchain.1, hGF, hGF.symm.trans hFc_phiG⟩,
    ⟨hchain.2.2.2.symm.trans hchain.2.2.1.symm, hchain.2.2.1⟩⟩
/-- Specialization of `phiComplement_assocWeightSeq_equiv_chain` to `stdMaxPointSeq G`. -/
theorem phiComplement_assocWeightSeq_stdMaxPointSeq_equiv_chain {G : ℝ → ℝ}
    (hG : MeasureTheory.IsNFunction G) :
    (OrliczEquivC (lfyConjPhi (phiAssocWeight (assocWeightSeq G)))
        (phiComplement (assocWeightSeq G)) ∧
      OrliczEquivC (phiComplement (assocWeightSeq G))
        (MeasureTheory.nComplement (assocNFunction (assocWeightSeq G))) ∧
      OrliczEquivC (MeasureTheory.nComplement (assocNFunction (assocWeightSeq G)))
        (MeasureTheory.nComplement G) ∧
      OrliczEquivC (MeasureTheory.nComplement G)
        (lfyConjPhi (phiFromN (stdMaxPointSeq G)))) ∧
      (OrliczEquiv (lfyConjPhi (phiAssocWeight (assocWeightSeq G)))
        (phiComplement (assocWeightSeq G)) ∧
      OrliczEquiv (phiComplement (assocWeightSeq G))
        (MeasureTheory.nComplement (assocNFunction (assocWeightSeq G)))) :=
  phiComplement_assocWeightSeq_equiv_chain hG (stdMaxPointSeq_zero hG).le
    fun j _ ↦ (stdMaxPointSeq_spec hG j).2

end ComplementaryAssocWeight

section DualSequenceAndCounting

/-- Quotient sequence `δ` of the dual sequence of `M`: `δ_0 = 1`, `δ_{j+1} = 1` for
`j < weightQuot M 1`, and `δ_{j+1} = quotCount M j` for `j ≥ weightQuot M 1`. -/
def dualSeqQuot (M : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | j + 1 =>
    if (j : ℝ) < Ultradifferentiable.weightQuot M 1 then 1
    else (Ultradifferentiable.quotCount M j : ℝ)
theorem dualSeqQuot_def (M : ℕ → ℝ) :
    dualSeqQuot M 0 = 1 ∧ ∀ j : ℕ, dualSeqQuot M (j + 1) =
      if (j : ℝ) < Ultradifferentiable.weightQuot M 1 then 1
      else (Ultradifferentiable.quotCount M j : ℝ) := ⟨rfl, fun _ ↦ rfl⟩
@[simp, grind =] theorem dualSeqQuot_zero (M : ℕ → ℝ) : dualSeqQuot M 0 = 1 := rfl
theorem dualSeqQuot_succ (M : ℕ → ℝ) (j : ℕ) :
    dualSeqQuot M (j + 1) =
      if (j : ℝ) < Ultradifferentiable.weightQuot M 1 then 1
      else (Ultradifferentiable.quotCount M j : ℝ) := rfl
/-- When `0 < weightQuot M 1`, `dualSeqQuot M 1 = 1`. -/
theorem dualSeqQuot_one_of_pos {M : ℕ → ℝ} (hq : 0 < Ultradifferentiable.weightQuot M 1) :
    dualSeqQuot M 1 = 1 := by
  rw [dualSeqQuot_succ, ite_eq_left_iff]; exact fun h ↦ absurd (by simpa using hq) h
/-- Dual sequence `D_j = ∏ k ∈ Finset.range (j + 1), dualSeqQuot M k` of a weight sequence `M`. -/
def dualSeq (M : ℕ → ℝ) (j : ℕ) : ℝ := ∏ k ∈ Finset.range (j + 1), dualSeqQuot M k
theorem dualSeq_def (M : ℕ → ℝ) :
    dualSeq M = fun j ↦ ∏ k ∈ Finset.range (j + 1), dualSeqQuot M k := rfl
theorem dualSeq_apply (M : ℕ → ℝ) (j : ℕ) :
    dualSeq M j = ∏ k ∈ Finset.range (j + 1), dualSeqQuot M k := rfl
@[simp, grind =] theorem dualSeq_zero (M : ℕ → ℝ) : dualSeq M 0 = 1 := by simp [dualSeq_apply]
private lemma dualSeqQuot_props {M : ℕ → ℝ} (hM : IsLCWeight M) :
    dualSeqQuot M 0 = 1 ∧ 1 ≤ dualSeqQuot M 1 ∧ Monotone (dualSeqQuot M) ∧
      Tendsto (dualSeqQuot M) atTop atTop := by
  have h1 : dualSeqQuot M 1 = 1 := dualSeqQuot_one_of_pos (hM.weightQuot_pos 1)
  have hge1 : ∀ k : ℕ, 1 ≤ dualSeqQuot M k := fun k ↦ by
    cases k with
    | zero => exact le_rfl
    | succ j =>
      rw [dualSeqQuot_succ]; split_ifs with hlt
      · exact le_rfl
      · exact_mod_cast (hM.1.le_quotCount_iff hM.2 j le_rfl).mpr (not_lt.mp hlt)
  have hmono : Monotone (dualSeqQuot M) := monotone_nat_of_le_succ fun k ↦ by
    cases k with
    | zero => rw [dualSeqQuot_zero, h1]
    | succ j =>
      rw [dualSeqQuot_succ M j]; split_ifs with hlt
      · exact hge1 (j + 2)
      · rw [dualSeqQuot_succ M (j + 1), ite_eq_right_iff.mpr fun h ↦
          absurd h (not_lt.mpr (by push_cast; linarith [not_lt.mp hlt]))]
        rcases Nat.eq_zero_or_pos (Ultradifferentiable.quotCount M j) with h0 | hpos
        · rw [h0, Nat.cast_zero]; exact Nat.cast_nonneg _
        · exact_mod_cast (hM.1.le_quotCount_iff hM.2 (j + 1 : ℕ) hpos).mpr
            (((hM.1.le_quotCount_iff hM.2 j hpos).mp le_rfl).trans
              (by exact_mod_cast Nat.le_succ j))
  have htend : Tendsto (dualSeqQuot M) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro B
    obtain ⟨N, hN⟩ := exists_nat_ge (max B 1)
    have hN1 : 1 ≤ N := by exact_mod_cast (le_max_right B 1).trans hN
    let K := Nat.ceil (Ultradifferentiable.weightQuot M N)
    refine ⟨K + 1, fun k hk ↦ ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hj_ge_N : Ultradifferentiable.weightQuot M N ≤ (j : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega : K ≤ j))
    have hj_ge_1 : Ultradifferentiable.weightQuot M 1 ≤ (j : ℝ) :=
      (hM.weightQuot_mono le_rfl hN1).trans hj_ge_N
    rw [dualSeqQuot_succ M j, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hj_ge_1)]
    exact (le_max_left B 1).trans (hN.trans (Nat.cast_le.mpr
      ((hM.1.le_quotCount_iff hM.2 j hN1).mpr hj_ge_N)))
  exact ⟨rfl, h1.symm.le, hmono, htend⟩
/-- For every `M` satisfying `IsLCWeight`, its dual sequence `dualSeq M` also satisfies
`IsLCWeight`. -/
theorem IsLCWeight.dualSeq {M : ℕ → ℝ} (hM : IsLCWeight M) :
    IsLCWeight (Papers.arxiv_2301_11594.dualSeq M) := by
  obtain ⟨h0, h1, hmono, htend⟩ := dualSeqQuot_props hM
  exact (isLCWeight_of_prod_quot h0 h1 hmono htend).1
/-- For every `M` satisfying `IsLCWeight`, `dualSeq M 1 = 1`. -/
theorem IsLCWeight.dualSeq_one {M : ℕ → ℝ} (hM : IsLCWeight M) :
    Papers.arxiv_2301_11594.dualSeq M 1 = 1 := by
  rw [dualSeq_apply, Finset.prod_range_succ, Finset.prod_range_one, dualSeqQuot_zero,
    dualSeqQuot_one_of_pos (hM.weightQuot_pos 1), mul_one]
/-- The successive quotients of `dualSeq M` coincide with `dualSeqQuot M` when `IsLCWeight M`. -/
theorem IsLCWeight.weightQuot_dualSeq {M : ℕ → ℝ} (hM : IsLCWeight M) (k : ℕ) :
    Ultradifferentiable.weightQuot (Papers.arxiv_2301_11594.dualSeq M) k = dualSeqQuot M k := by
  obtain ⟨h0, h1, hmono, htend⟩ := dualSeqQuot_props hM
  exact (isLCWeight_of_prod_quot h0 h1 hmono htend).2 k
/-- For any `M` satisfying `IsLCWeight`, `weightQuot M j < weightQuot M (j + 1)` holds for
infinitely many indices `j`. -/
theorem frequently_weightQuot_lt_succ {M : ℕ → ℝ} (hM : IsLCWeight M) :
    ∃ᶠ j in atTop,
      Ultradifferentiable.weightQuot M j < Ultradifferentiable.weightQuot M (j + 1) := by
  rw [Filter.frequently_atTop]; intro N
  have h1 : 1 ≤ max N 1 := le_max_right N 1
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (hM.tendsto_weightQuot.eventually_gt_atTop (Ultradifferentiable.weightQuot M (max N 1)))
  by_contra hnot; push Not at hnot
  have hconst : ∀ m : ℕ, Ultradifferentiable.weightQuot M (max N 1 + m) ≤
      Ultradifferentiable.weightQuot M (max N 1) := fun m ↦ by
    induction m with
    | zero => exact le_rfl
    | succ m ih => exact (hnot (max N 1 + m) (by omega)).trans ih
  let K' := max K (max N 1)
  have hle := hconst (K' - max N 1)
  rw [Nat.add_sub_of_le (le_max_right K (max N 1))] at hle
  linarith [hK K' (le_max_left K (max N 1))]
/-- Exact step-function formula for `gammaWeight M` on `[j, j + 1)` for every `j : ℕ`:
`gammaWeight M s = log (weightQuot M (j + 1))`. -/
theorem gammaWeight_eq_log_weightQuot {M : ℕ → ℝ} (hM : IsLCWeight M) (j : ℕ) {s : ℝ}
    (hjs : (j : ℝ) ≤ s) (hsj : s < (j : ℝ) + 1) :
    gammaWeight M s = Real.log (Ultradifferentiable.weightQuot M (j + 1)) := by
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ (Ultradifferentiable.quotCount M (Real.exp t) : ℝ) ≤ s}
  rcases eq_or_lt_of_le (hM.one_le_weightQuot (j + 1)) with hq1 | hq1
  · have hS_empty : S = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun t ht ↦ by
      have hge : j + 1 ≤ Ultradifferentiable.quotCount M (Real.exp t) :=
        (hM.1.le_quotCount_iff hM.2 (Real.exp t) (Nat.succ_pos j)).mpr
          (hq1 ▸ Real.one_le_exp ht.1)
      have hgeR : (j : ℝ) + 1 ≤ (Ultradifferentiable.quotCount M (Real.exp t) : ℝ) := by
        exact_mod_cast hge
      linarith [ht.2]
    rw [gammaWeight_apply, show {t : ℝ | 0 ≤ t ∧
      (Ultradifferentiable.quotCount M (Real.exp t) : ℝ) ≤ s} = S from rfl,
      hS_empty, Real.sSup_empty, ← hq1, Real.log_one]
  · let L := Real.log (Ultradifferentiable.weightQuot M (j + 1))
    have hL_pos : 0 < L := Real.log_pos hq1
    have hS_eq : S = Set.Ico 0 L := by
      ext t; simp only [S, Set.mem_Ico]
      refine ⟨fun ⟨ht0, hle⟩ ↦ ⟨ht0, ?_⟩, fun ⟨ht0, htL⟩ ↦ ⟨ht0, ?_⟩⟩
      · by_contra hnot; push Not at hnot
        have hexp : Ultradifferentiable.weightQuot M (j + 1) ≤ Real.exp t := by
          rw [← Real.exp_log (zero_lt_one.trans hq1)]; exact Real.exp_le_exp.mpr hnot
        have hge : j + 1 ≤ Ultradifferentiable.quotCount M (Real.exp t) :=
          (hM.1.le_quotCount_iff hM.2 (Real.exp t) (Nat.succ_pos j)).mpr hexp
        have hgeR : (j : ℝ) + 1 ≤ (Ultradifferentiable.quotCount M (Real.exp t) : ℝ) := by
          exact_mod_cast hge
        linarith
      · have hlt_qc : Ultradifferentiable.quotCount M (Real.exp t) ≤ j := by
          by_contra hnot; push Not at hnot
          have hexp := (hM.1.le_quotCount_iff hM.2 (Real.exp t) (Nat.succ_pos j)).mp hnot
          have hexp_lt : Real.exp t < Ultradifferentiable.weightQuot M (j + 1) := by
            rw [← Real.exp_log (zero_lt_one.trans hq1)]; exact Real.exp_lt_exp.mpr htL
          linarith
        exact (Nat.cast_le.mpr hlt_qc).trans hjs
    rw [gammaWeight_apply, show {t : ℝ | 0 ≤ t ∧
      (Ultradifferentiable.quotCount M (Real.exp t) : ℝ) ≤ s} = S from rfl,
      hS_eq, csSup_Ico hL_pos]
/-- When `weightQuot M 1 = 1` for `IsLCWeight M`, there exists `d ≥ 1` such that
`weightQuot M k = 1` for `1 ≤ k ≤ d` and `1 < weightQuot M (d + 1)`. -/
theorem exists_weightQuot_one_plateau {M : ℕ → ℝ} (hM : IsLCWeight M)
    (hq1 : Ultradifferentiable.weightQuot M 1 = 1) :
    ∃ d : ℕ, 1 ≤ d ∧ (∀ k : ℕ, 1 ≤ k → k ≤ d → Ultradifferentiable.weightQuot M k = 1) ∧
      1 < Ultradifferentiable.weightQuot M (d + 1) := by
  classical
  have hex : ∃ m : ℕ, 1 < Ultradifferentiable.weightQuot M (m + 2) := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hM.tendsto_weightQuot.eventually_gt_atTop 1)
    exact ⟨N, hN (N + 2) (by omega)⟩
  let m₀ := Nat.find hex
  refine ⟨m₀ + 1, Nat.succ_pos m₀, fun k hk1 hkd ↦ le_antisymm ?_ (hM.one_le_weightQuot k),
    Nat.find_spec hex⟩
  rcases eq_or_lt_of_le hk1 with rfl | hk2
  · exact hq1.le
  · obtain ⟨i, rfl⟩ : ∃ i, k = i + 2 := ⟨k - 2, by omega⟩
    exact not_lt.mp (Nat.find_min hex (by omega : i < m₀))
/-- Step-by-step evaluation of `gammaWeight M` in the initial-plateau case
`1 = weightQuot M 1 = … = weightQuot M d < weightQuot M (d + 1)` (`d ≥ 1`). -/
theorem gammaWeight_of_weightQuot_plateau {M : ℕ → ℝ} (hM : IsLCWeight M) {d : ℕ} (hd : 1 ≤ d)
    (hplat : ∀ k : ℕ, 1 ≤ k → k ≤ d → Ultradifferentiable.weightQuot M k = 1)
    (hd1 : 1 < Ultradifferentiable.weightQuot M (d + 1)) :
    gammaWeight M 0 = 0 ∧
      (∀ s : ℝ, 0 ≤ s → s < (d : ℝ) → gammaWeight M s = 0) ∧
      (∀ j ≥ d, ∀ s : ℝ, (j : ℝ) ≤ s → s < (j : ℝ) + 1 →
        0 < gammaWeight M s ∧
          gammaWeight M s = Real.log (Ultradifferentiable.weightQuot M (j + 1))) := by
  have hzero : ∀ s : ℝ, 0 ≤ s → s < (d : ℝ) → gammaWeight M s = 0 := fun s hs0 hsd ↦ by
    let j := Nat.floor s; have hjs : (j : ℝ) ≤ s := Nat.floor_le hs0
    have hjd : j < d := by exact_mod_cast hjs.trans_lt hsd
    rw [gammaWeight_eq_log_weightQuot hM j hjs (Nat.lt_floor_add_one s),
      hplat (j + 1) (Nat.succ_pos j) (Nat.succ_le_of_lt hjd), Real.log_one]
  refine ⟨hzero 0 le_rfl (Nat.cast_pos.mpr hd), hzero, fun j hjd s hjs hsj ↦ ?_⟩
  have hval := gammaWeight_eq_log_weightQuot hM j hjs hsj
  exact ⟨hval ▸ Real.log_pos (hd1.trans_le
    (hM.weightQuot_mono (Nat.succ_pos d) (Nat.succ_le_succ hjd))), hval⟩
/-- Step-by-step evaluation and strict positivity of `gammaWeight M` when `1 < weightQuot M 1`:
`gammaWeight M s = log (weightQuot M (j + 1)) > 0` on `[j, j + 1)` for every `j : ℕ`. -/
theorem gammaWeight_of_one_lt_weightQuot {M : ℕ → ℝ} (hM : IsLCWeight M)
    (hq1 : 1 < Ultradifferentiable.weightQuot M 1) (j : ℕ) {s : ℝ}
    (hjs : (j : ℝ) ≤ s) (hsj : s < (j : ℝ) + 1) :
    0 < gammaWeight M s ∧
      gammaWeight M s = Real.log (Ultradifferentiable.weightQuot M (j + 1)) := by
  have hval := gammaWeight_eq_log_weightQuot hM j hjs hsj
  exact ⟨hval ▸ Real.log_pos (hq1.trans_le (hM.weightQuot_mono le_rfl (Nat.succ_pos j))), hval⟩
/-- The counting function `quotCount (dualSeq M)` vanishes on `(-∞, 1)` when `IsLCWeight M`. -/
theorem quotCount_dualSeq_of_lt_one {M : ℕ → ℝ} (hM : IsLCWeight M) {t : ℝ} (ht : t < 1) :
    Ultradifferentiable.quotCount (dualSeq M) t = 0 := by
  have hD := hM.dualSeq
  by_contra hne; have hpos := Nat.pos_of_ne_zero hne
  linarith [(hD.1.le_quotCount_iff hD.2 t hpos).mp le_rfl,
    hD.one_le_weightQuot (Ultradifferentiable.quotCount (dualSeq M) t)]
private lemma sSup_pos_nat_lt_eq_ceil_sub_one {x : ℝ} (hx : 1 < x) :
    sSup {j : ℕ | 1 ≤ j ∧ (j : ℝ) < x} = Nat.ceil x - 1 := by
  have hc2 : 2 ≤ Nat.ceil x := Nat.succ_le_of_lt (Nat.lt_ceil.mpr (by exact_mod_cast hx))
  have hmem : Nat.ceil x - 1 ∈ {j : ℕ | 1 ≤ j ∧ (j : ℝ) < x} :=
    ⟨by omega, Nat.lt_ceil.mp (by omega)⟩
  have hbdd : BddAbove {j : ℕ | 1 ≤ j ∧ (j : ℝ) < x} :=
    ⟨Nat.ceil x - 1, fun j hj ↦ by have := Nat.lt_ceil.mpr hj.2; omega⟩
  exact le_antisymm (csSup_le ⟨Nat.ceil x - 1, hmem⟩ fun j hj ↦ by
      have := Nat.lt_ceil.mpr hj.2; omega) (le_csSup hbdd hmem)
/-- Exact evaluation of `quotCount (dualSeq M) t` on `[n, n + 1)` for every `n ≥ 1` and
`IsLCWeight M`, expressed both as `sSup {j : ℕ | 1 ≤ j ∧ (j : ℝ) < weightQuot M (n + 1) + 1}`
and explicitly as `⌈weightQuot M (n + 1) + 1⌉₊ - 1`. -/
theorem quotCount_dualSeq_eq_sSup {M : ℕ → ℝ} (hM : IsLCWeight M) {n : ℕ} (hn : 1 ≤ n)
    {t : ℝ} (hnt : (n : ℝ) ≤ t) (htn : t < (n : ℝ) + 1) :
    Ultradifferentiable.quotCount (dualSeq M) t =
        sSup {j : ℕ | 1 ≤ j ∧ (j : ℝ) < Ultradifferentiable.weightQuot M (n + 1) + 1} ∧
      Ultradifferentiable.quotCount (dualSeq M) t =
        Nat.ceil (Ultradifferentiable.weightQuot M (n + 1) + 1) - 1 := by
  have hD := hM.dualSeq
  let x := Ultradifferentiable.weightQuot M (n + 1) + 1
  have hx2 : 2 ≤ x := by linarith [hM.one_le_weightQuot (n + 1)]
  have hc2 : 2 ≤ Nat.ceil x := Nat.succ_le_of_lt (Nat.lt_ceil.mpr (by norm_num; linarith))
  have hiff : ∀ m : ℕ, m + 1 ≤ Ultradifferentiable.quotCount (dualSeq M) t ↔
      m + 1 < Nat.ceil x := fun m ↦ by
    rw [hD.1.le_quotCount_iff hD.2 t (Nat.succ_pos m), hM.weightQuot_dualSeq (m + 1),
      dualSeqQuot_succ, Nat.lt_ceil]
    push_cast; simp only [x, add_lt_add_iff_right]; split_ifs with hlt
    · exact iff_of_true ((Nat.one_le_cast.mpr hn).trans hnt)
        (hlt.trans_le (hM.weightQuot_mono le_rfl (Nat.succ_pos n)))
    · refine ⟨fun hle ↦ ?_, fun hlt' ↦ ?_⟩
      · by_contra hge; push Not at hge
        have hqc := (hM.1.le_quotCount_iff hM.2 m (Nat.succ_pos n)).mpr hge
        have hqcR : (n : ℝ) + 1 ≤ (Ultradifferentiable.quotCount M m : ℝ) := by exact_mod_cast hqc
        linarith
      · have hlt_qc : Ultradifferentiable.quotCount M m ≤ n := by
          by_contra hge; push Not at hge
          linarith [(hM.1.le_quotCount_iff hM.2 m (Nat.succ_pos n)).mp hge]
        exact (Nat.cast_le.mpr hlt_qc).trans hnt
  have hlo : Nat.ceil x - 1 ≤ Ultradifferentiable.quotCount (dualSeq M) t := by
    have h1 := (hiff (Nat.ceil x - 2)).mpr (by omega)
    rwa [show Nat.ceil x - 2 + 1 = Nat.ceil x - 1 by omega] at h1
  have hhi : ¬ (Nat.ceil x ≤ Ultradifferentiable.quotCount (dualSeq M) t) := by
    have h1 := (hiff (Nat.ceil x - 1)).mp
    rw [show Nat.ceil x - 1 + 1 = Nat.ceil x by omega] at h1
    exact fun h ↦ (lt_irrefl _) (h1 h)
  have hval : Ultradifferentiable.quotCount (dualSeq M) t = Nat.ceil x - 1 := by omega
  exact ⟨hval.trans (sSup_pos_nat_lt_eq_ceil_sub_one (by linarith : 1 < x)).symm, hval⟩
/-- For every `M` satisfying `IsLCWeight`, there exists `d ≥ 1` such that the minimal integer
`j_min = ⌈weightQuot M 1 + 1⌉₊` satisfies
`weightQuot M d + 1 ≤ j_min < weightQuot M (d + 1) + 1`. -/
theorem exists_dualSeq_threshold_index {M : ℕ → ℝ} (hM : IsLCWeight M) :
    ∃ d : ℕ, 1 ≤ d ∧
      Ultradifferentiable.weightQuot M d + 1 ≤
        (Nat.ceil (Ultradifferentiable.weightQuot M 1 + 1) : ℝ) ∧
      (Nat.ceil (Ultradifferentiable.weightQuot M 1 + 1) : ℝ) <
        Ultradifferentiable.weightQuot M (d + 1) + 1 := by
  classical
  let jmin := Nat.ceil (Ultradifferentiable.weightQuot M 1 + 1)
  have hex : ∃ m : ℕ, (jmin : ℝ) < Ultradifferentiable.weightQuot M (m + 2) + 1 := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hM.tendsto_weightQuot.eventually_gt_atTop (jmin : ℝ))
    exact ⟨N, by linarith [hN (N + 2) (by omega)]⟩
  let m₀ := Nat.find hex
  refine ⟨m₀ + 1, Nat.succ_pos m₀, ?_, Nat.find_spec hex⟩
  rcases eq_or_lt_of_le (Nat.zero_le m₀) with hm0 | hm_pos
  · rw [← hm0]; exact Nat.le_ceil _
  · obtain ⟨i, hi⟩ : ∃ i, m₀ = i + 1 := ⟨m₀ - 1, by omega⟩
    rw [hi]; exact not_lt.mp (Nat.find_min hex (by omega : i < m₀))
/-- Evaluation of `quotCount (dualSeq M)` when the minimal integer `j ≥ weightQuot M 1 + 1`
satisfies `weightQuot M d + 1 ≤ j < weightQuot M (d + 1) + 1` with `d ≥ 2`. -/
theorem quotCount_dualSeq_of_threshold_ge_two {M : ℕ → ℝ} (hM : IsLCWeight M) {d : ℕ}
    (hd : 2 ≤ d)
    (hd_le : Ultradifferentiable.weightQuot M d + 1 ≤
      (Nat.ceil (Ultradifferentiable.weightQuot M 1 + 1) : ℝ)) :
    (∀ n : ℕ, 1 ≤ n → n < d → ∀ t : ℝ, (n : ℝ) ≤ t → t < (n : ℝ) + 1 →
        Ultradifferentiable.quotCount (dualSeq M) t =
          sSup {j : ℕ | 1 ≤ j ∧ (j : ℝ) < Ultradifferentiable.weightQuot M 1 + 1}) ∧
      (∀ n : ℕ, d ≤ n → ∀ t : ℝ, (n : ℝ) ≤ t → t < (n : ℝ) + 1 →
        Ultradifferentiable.quotCount (dualSeq M) t =
          sSup {j : ℕ | 1 ≤ j ∧ (j : ℝ) < Ultradifferentiable.weightQuot M (n + 1) + 1}) := by
  refine ⟨fun n hn1 hnd t hnt htn ↦ ?_,
    fun n hdn t hnt htn ↦ (quotCount_dualSeq_eq_sSup hM (by omega) hnt htn).1⟩
  rw [(quotCount_dualSeq_eq_sSup hM hn1 hnt htn).2,
    sSup_pos_nat_lt_eq_ceil_sub_one (by linarith [hM.one_le_weightQuot 1])]
  have hceil_eq : Nat.ceil (Ultradifferentiable.weightQuot M (n + 1) + 1) =
      Nat.ceil (Ultradifferentiable.weightQuot M 1 + 1) :=
    le_antisymm (Nat.ceil_le.mpr ((by
        linarith [hM.weightQuot_mono (Nat.succ_pos n) (Nat.succ_le_of_lt hnd)] :
        Ultradifferentiable.weightQuot M (n + 1) + 1 ≤
          Ultradifferentiable.weightQuot M d + 1).trans hd_le))
      (Nat.ceil_mono (by linarith [hM.weightQuot_mono le_rfl (Nat.succ_pos n)]))
  rw [hceil_eq]
/-- Evaluation and lower bound of `quotCount (dualSeq M)` when
`⌈weightQuot M 1 + 1⌉₊ < weightQuot M 2 + 1`: for all `n ≥ 1` and `n ≤ t < n + 1`,
`weightQuot M 1 + 1 ≤ quotCount (dualSeq M) t` and
`quotCount (dualSeq M) t = sSup {j : ℕ | 1 ≤ j ∧ (j : ℝ) < weightQuot M (n + 1) + 1}`. -/
theorem quotCount_dualSeq_of_threshold_one {M : ℕ → ℝ} (hM : IsLCWeight M)
    (hd_lt : (Nat.ceil (Ultradifferentiable.weightQuot M 1 + 1) : ℝ) <
      Ultradifferentiable.weightQuot M 2 + 1)
    {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (hnt : (n : ℝ) ≤ t) (htn : t < (n : ℝ) + 1) :
    Ultradifferentiable.weightQuot M 1 + 1 ≤
        (Ultradifferentiable.quotCount (dualSeq M) t : ℝ) ∧
      Ultradifferentiable.quotCount (dualSeq M) t =
        sSup {j : ℕ | 1 ≤ j ∧ (j : ℝ) < Ultradifferentiable.weightQuot M (n + 1) + 1} := by
  have hqc := quotCount_dualSeq_eq_sSup hM hn hnt htn
  have hlt_ceil : Nat.ceil (Ultradifferentiable.weightQuot M 1 + 1) <
      Nat.ceil (Ultradifferentiable.weightQuot M (n + 1) + 1) :=
    Nat.lt_ceil.mpr (hd_lt.trans_le (by
      linarith [hM.weightQuot_mono (by norm_num : 1 ≤ 2) (Nat.succ_le_succ hn)]))
  have hge : Nat.ceil (Ultradifferentiable.weightQuot M 1 + 1) ≤
      Ultradifferentiable.quotCount (dualSeq M) t := by rw [hqc.2]; omega
  exact ⟨(Nat.le_ceil _).trans (Nat.cast_le.mpr hge), hqc.1⟩
private lemma gammaWeight_vs_log_quotCount_dualSeq_ge_one {M : ℕ → ℝ} (hM : IsLCWeight M)
    {t : ℝ} (ht1 : 1 ≤ t) :
    1 ≤ Ultradifferentiable.quotCount (dualSeq M) t ∧
      gammaWeight M t ≤ Real.log (Ultradifferentiable.quotCount (dualSeq M) t) ∧
      Real.log (Ultradifferentiable.quotCount (dualSeq M) t) ≤ gammaWeight M t + 1 := by
  let n := Nat.floor t; have hn1 : 1 ≤ n := Nat.floor_pos.mpr ht1
  have hnt : (n : ℝ) ≤ t := Nat.floor_le (zero_le_one.trans ht1)
  have hγ := gammaWeight_eq_log_weightQuot hM n hnt (Nat.lt_floor_add_one t)
  have hqc := (quotCount_dualSeq_eq_sSup hM hn1 hnt (Nat.lt_floor_add_one t)).2
  set μ := Ultradifferentiable.weightQuot M (n + 1)
  have hμ1 : 1 ≤ μ := hM.one_le_weightQuot (n + 1)
  let c := Nat.ceil (μ + 1)
  have hc2 : 2 ≤ c := Nat.succ_le_of_lt (Nat.lt_ceil.mpr (by norm_num; linarith))
  have hqc_ge1 : 1 ≤ Ultradifferentiable.quotCount (dualSeq M) t := by rw [hqc]; omega
  have hqc_cast : (Ultradifferentiable.quotCount (dualSeq M) t : ℝ) = (c : ℝ) - 1 := by
    rw [hqc, Nat.cast_sub (by omega : 1 ≤ c), Nat.cast_one]
  have hμ_le : μ ≤ (Ultradifferentiable.quotCount (dualSeq M) t : ℝ) := by
    rw [hqc_cast]; linarith [Nat.le_ceil (μ + 1)]
  have hqc_lt : (Ultradifferentiable.quotCount (dualSeq M) t : ℝ) < μ + 1 := by
    have hc_sub : c - 1 < c := by omega
    rw [← hqc] at hc_sub; exact Nat.lt_ceil.mp hc_sub
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by simpa [one_add_one_eq_two] using Real.add_one_le_exp 1
  have hqc_le_eμ : (Ultradifferentiable.quotCount (dualSeq M) t : ℝ) ≤ Real.exp 1 * μ := by
    nlinarith
  have hqc_pos : 0 < (Ultradifferentiable.quotCount (dualSeq M) t : ℝ) := by exact_mod_cast hqc_ge1
  refine ⟨hqc_ge1, hγ ▸ Real.log_le_log (zero_lt_one.trans_le hμ1) hμ_le, ?_⟩
  rw [hγ]; exact (Real.log_le_log hqc_pos hqc_le_eμ).trans_eq (by
    rw [Real.log_mul (Real.exp_pos 1).ne' (zero_lt_one.trans_le hμ1).ne', Real.log_exp]; ring)
/-- Explicit threshold comparison at `t₀ = d` (where `d ≥ 1` and
`weightQuot M d + 1 ≤ ⌈weightQuot M 1 + 1⌉₊ < weightQuot M (d + 1) + 1`): for all `t ≥ d`,
`2 ≤ quotCount (dualSeq M) t` and
`gammaWeight M t ≤ log (quotCount (dualSeq M) t) ≤ gammaWeight M t + 1`. -/
theorem gammaWeight_vs_log_quotCount_dualSeq_of_threshold {M : ℕ → ℝ} (hM : IsLCWeight M)
    {d : ℕ} (hd : 1 ≤ d)
    (hd_lt : (Nat.ceil (Ultradifferentiable.weightQuot M 1 + 1) : ℝ) <
      Ultradifferentiable.weightQuot M (d + 1) + 1)
    {t : ℝ} (ht : (d : ℝ) ≤ t) :
    2 ≤ Ultradifferentiable.quotCount (dualSeq M) t ∧
      gammaWeight M t ≤ Real.log (Ultradifferentiable.quotCount (dualSeq M) t) ∧
      Real.log (Ultradifferentiable.quotCount (dualSeq M) t) ≤ gammaWeight M t + 1 := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hbase := gammaWeight_vs_log_quotCount_dualSeq_ge_one hM (hd1.trans ht)
  let n := Nat.floor t; have hnd : d ≤ n := Nat.le_floor ht
  have hnt : (n : ℝ) ≤ t := Nat.floor_le (zero_le_one.trans (hd1.trans ht))
  have hqc := (quotCount_dualSeq_eq_sSup hM (hd.trans hnd) hnt (Nat.lt_floor_add_one t)).2
  have hjmin_ge2 : 2 ≤ Nat.ceil (Ultradifferentiable.weightQuot M 1 + 1) :=
    Nat.succ_le_of_lt (Nat.lt_ceil.mpr (by rw [Nat.cast_one]; linarith [hM.one_le_weightQuot 1]))
  have hgt2 : ((2 : ℕ) : ℝ) < Ultradifferentiable.weightQuot M (n + 1) + 1 := by
    have h1 : (2 : ℝ) ≤ (Nat.ceil (Ultradifferentiable.weightQuot M 1 + 1) : ℝ) := by
      exact_mod_cast hjmin_ge2
    rw [Nat.cast_ofNat]; linarith [hM.weightQuot_mono (Nat.succ_pos d) (Nat.succ_le_succ hnd)]
  have hc3 : 3 ≤ Nat.ceil (Ultradifferentiable.weightQuot M (n + 1) + 1) :=
    Nat.succ_le_of_lt (Nat.lt_ceil.mpr hgt2)
  exact ⟨by rw [hqc]; omega, hbase.2⟩
/-- Comparison between `gammaWeight M` and `log ∘ quotCount (dualSeq M)`, together with the
asymptotic ratio `gammaWeight M t / log (quotCount (dualSeq M) t) → 1` as `t → +∞`. -/
theorem gammaWeight_vs_log_quotCount_dualSeq {M : ℕ → ℝ} (hM : IsLCWeight M) :
    (∃ t₀ > 0, ∀ t ≥ t₀,
        2 ≤ Ultradifferentiable.quotCount (dualSeq M) t ∧
          gammaWeight M t ≤ Real.log (Ultradifferentiable.quotCount (dualSeq M) t) ∧
          Real.log (Ultradifferentiable.quotCount (dualSeq M) t) ≤ gammaWeight M t + 1) ∧
      Tendsto (fun t ↦ gammaWeight M t / Real.log (Ultradifferentiable.quotCount (dualSeq M) t))
        atTop (𝓝 1) := by
  obtain ⟨d, hd, _, hd_lt⟩ := exists_dualSeq_threshold_index hM
  have hbd : ∀ t ≥ (d : ℝ),
      2 ≤ Ultradifferentiable.quotCount (dualSeq M) t ∧
        gammaWeight M t ≤ Real.log (Ultradifferentiable.quotCount (dualSeq M) t) ∧
        Real.log (Ultradifferentiable.quotCount (dualSeq M) t) ≤ gammaWeight M t + 1 :=
    fun t ht ↦ gammaWeight_vs_log_quotCount_dualSeq_of_threshold hM hd hd_lt ht
  have hlog_top : Tendsto (fun t : ℝ ↦ Real.log (Ultradifferentiable.quotCount (dualSeq M) t))
      atTop atTop :=
    tendsto_atTop_mono' atTop ((eventually_ge_atTop (d : ℝ)).mono fun t ht ↦ (hbd t ht).2.1)
      (gammaWeight_tendsto_atTop hM)
  have hlo_lim : Tendsto (fun t : ℝ ↦
      1 - 1 / Real.log (Ultradifferentiable.quotCount (dualSeq M) t)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hlog_top)
  rw [sub_zero] at hlo_lim
  refine ⟨⟨(d : ℝ), Nat.cast_pos.mpr hd, hbd⟩,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim tendsto_const_nhds ?_ ?_⟩
  · filter_upwards [eventually_ge_atTop (d : ℝ)] with t ht
    have h := hbd t ht
    have hpos : 0 < Real.log (Ultradifferentiable.quotCount (dualSeq M) t) :=
      Real.log_pos (by exact_mod_cast h.1)
    rw [le_div_iff₀ hpos, sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne']; linarith [h.2.2]
  · filter_upwards [eventually_ge_atTop (d : ℝ)] with t ht
    have h := hbd t ht
    exact (div_le_one (Real.log_pos (by exact_mod_cast h.1))).mpr h.2.1
/-- Modified logarithmic dual counting function: `0` for `s < 1` and
`log (quotCount (dualSeq M) s)` for `s ≥ 1`. -/
def tildeGammaD (M : ℕ → ℝ) (s : ℝ) : ℝ :=
  if s < 1 then 0 else Real.log (Ultradifferentiable.quotCount (dualSeq M) s)
theorem tildeGammaD_def (M : ℕ → ℝ) :
    tildeGammaD M =
      fun s ↦ if s < 1 then 0 else Real.log (Ultradifferentiable.quotCount (dualSeq M) s) := rfl
theorem tildeGammaD_apply (M : ℕ → ℝ) (s : ℝ) :
    tildeGammaD M s =
      if s < 1 then 0 else Real.log (Ultradifferentiable.quotCount (dualSeq M) s) := rfl
@[simp, grind =] theorem tildeGammaD_of_lt_one (M : ℕ → ℝ) {s : ℝ} (hs : s < 1) :
    tildeGammaD M s = 0 := ite_eq_left_iff.mpr fun h ↦ absurd hs h
@[simp, grind =] theorem tildeGammaD_of_one_le (M : ℕ → ℝ) {s : ℝ} (hs : 1 ≤ s) :
    tildeGammaD M s = Real.log (Ultradifferentiable.quotCount (dualSeq M) s) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hs)
/-- Nonnegativity of `tildeGammaD M` on `ℝ` when `M` satisfies `IsLCWeight`. -/
theorem tildeGammaD_nonneg {M : ℕ → ℝ} (hM : IsLCWeight M) (s : ℝ) : 0 ≤ tildeGammaD M s := by
  rcases lt_or_ge s 1 with hs | hs
  · rw [tildeGammaD_of_lt_one M hs]
  · rw [tildeGammaD_of_one_le M hs]
    exact Real.log_nonneg (by exact_mod_cast (gammaWeight_vs_log_quotCount_dualSeq_ge_one hM hs).1)
/-- Monotonicity of `tildeGammaD M` on `ℝ` when `M` satisfies `IsLCWeight`. -/
theorem tildeGammaD_monotone {M : ℕ → ℝ} (hM : IsLCWeight M) : Monotone (tildeGammaD M) := by
  have hD := hM.dualSeq; intro a b hab; rcases lt_or_ge a 1 with ha | ha
  · rw [tildeGammaD_of_lt_one M ha]; exact tildeGammaD_nonneg hM b
  · rw [tildeGammaD_of_one_le M ha, tildeGammaD_of_one_le M (ha.trans hab)]
    have ha1 := (gammaWeight_vs_log_quotCount_dualSeq_ge_one hM ha).1
    have hqc : Ultradifferentiable.quotCount (dualSeq M) a ≤
        Ultradifferentiable.quotCount (dualSeq M) b :=
      (hD.1.le_quotCount_iff hD.2 b ha1).mpr
        (((hD.1.le_quotCount_iff hD.2 a ha1).mp le_rfl).trans hab)
    exact Real.log_le_log (by exact_mod_cast ha1) (by exact_mod_cast hqc)
/-- Right-continuity of `tildeGammaD M` at every `s : ℝ` when `M` satisfies `IsLCWeight`. -/
theorem tildeGammaD_continuousWithinAt {M : ℕ → ℝ} (hM : IsLCWeight M) (s : ℝ) :
    ContinuousWithinAt (tildeGammaD M) (Set.Ici s) s := by
  rcases lt_or_ge s 1 with hs | hs
  · have hmem : Set.Ico s 1 ∈ 𝓝[Set.Ici s] s :=
      mem_nhdsWithin.mpr ⟨Set.Iio 1, isOpen_Iio, hs, fun u hu ↦ ⟨hu.2, hu.1⟩⟩
    exact (continuousWithinAt_const :
      ContinuousWithinAt (fun _ ↦ (0 : ℝ)) _ _).congr_of_eventuallyEq
      (Eventually.mono hmem fun u hu ↦ tildeGammaD_of_lt_one M hu.2)
      (tildeGammaD_of_lt_one M hs)
  · have hpos : (0 : ℝ) < (Ultradifferentiable.quotCount (dualSeq M) s : ℝ) := by
      exact_mod_cast (gammaWeight_vs_log_quotCount_dualSeq_ge_one hM hs).1
    exact ((quotCount_cast_rightContinuous hM.dualSeq s).log hpos.ne').congr
      (fun u hu ↦ tildeGammaD_of_one_le M (hs.trans hu)) (tildeGammaD_of_one_le M hs)
/-- Unboundedness `tildeGammaD M s → +∞` as `s → +∞` when `M` satisfies `IsLCWeight`. -/
theorem tildeGammaD_tendsto_atTop {M : ℕ → ℝ} (hM : IsLCWeight M) :
    Tendsto (tildeGammaD M) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (gammaWeight_tendsto_atTop hM)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
  rw [tildeGammaD_of_one_le M hs]; exact (gammaWeight_vs_log_quotCount_dualSeq_ge_one hM hs).2.1
/-- Global additive bounds on `[0, ∞)` and asymptotic ratio `gammaWeight M t / tildeGammaD M t → 1`
when `M` satisfies `IsLCWeight`. -/
theorem gammaWeight_vs_tildeGammaD {M : ℕ → ℝ} (hM : IsLCWeight M) :
    (∃ C ≥ (1 : ℝ), ∃ D ≥ (1 : ℝ), ∀ t ≥ 0,
        -C + gammaWeight M t ≤ tildeGammaD M t ∧ tildeGammaD M t ≤ gammaWeight M t + D) ∧
      Tendsto (fun t ↦ gammaWeight M t / tildeGammaD M t) atTop (𝓝 1) := by
  let C := max (Real.log (Ultradifferentiable.weightQuot M 1)) 1
  refine ⟨⟨C, le_max_right _ _, 1, le_rfl, fun t ht ↦ ?_⟩, ?_⟩
  · rcases lt_or_ge t 1 with ht1 | ht1
    · rw [tildeGammaD_of_lt_one M ht1]
      have hγ : gammaWeight M t = Real.log (Ultradifferentiable.weightQuot M 1) :=
        gammaWeight_eq_log_weightQuot hM 0 (by simpa using ht) (by simpa using ht1)
      exact ⟨by linarith [le_max_left (Real.log (Ultradifferentiable.weightQuot M 1)) 1],
        by linarith [gammaWeight_nonneg M t]⟩
    · rw [tildeGammaD_of_one_le M ht1]
      have h := gammaWeight_vs_log_quotCount_dualSeq_ge_one hM ht1
      exact ⟨by linarith [h.2.1, le_max_right (Real.log (Ultradifferentiable.weightQuot M 1)) 1],
        h.2.2⟩
  · refine (gammaWeight_vs_log_quotCount_dualSeq hM).2.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht1
    rw [tildeGammaD_of_one_le M ht1]
/-- Integral representation `x ↦ ∫ s in 0..|x|, tildeGammaD M s` built from the dual sequence. -/
def dualIntegralFun (M : ℕ → ℝ) (x : ℝ) : ℝ := ∫ s in (0 : ℝ)..|x|, tildeGammaD M s
theorem dualIntegralFun_def (M : ℕ → ℝ) :
    dualIntegralFun M = fun x ↦ ∫ s in (0 : ℝ)..|x|, tildeGammaD M s := rfl
theorem dualIntegralFun_apply (M : ℕ → ℝ) (x : ℝ) :
    dualIntegralFun M x = ∫ s in (0 : ℝ)..|x|, tildeGammaD M s := rfl
@[simp, grind =] theorem dualIntegralFun_zero (M : ℕ → ℝ) : dualIntegralFun M 0 = 0 := by
  simp [dualIntegralFun_apply]
@[simp, grind =] theorem dualIntegralFun_neg (M : ℕ → ℝ) (x : ℝ) :
    dualIntegralFun M (-x) = dualIntegralFun M x := by simp [dualIntegralFun_apply]
@[simp, grind =] theorem dualIntegralFun_abs (M : ℕ → ℝ) (x : ℝ) :
    dualIntegralFun M |x| = dualIntegralFun M x := by simp [dualIntegralFun_apply]
/-- Evaluation of `dualIntegralFun M` on `[0, ∞)`. -/
theorem dualIntegralFun_of_nonneg (M : ℕ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    dualIntegralFun M x = ∫ s in (0 : ℝ)..x, tildeGammaD M s := by
  rw [dualIntegralFun_apply, abs_of_nonneg hx]
/-- Nonnegativity of `dualIntegralFun M` on `ℝ` when `M` satisfies `IsLCWeight`. -/
theorem dualIntegralFun_nonneg {M : ℕ → ℝ} (hM : IsLCWeight M) (x : ℝ) :
    0 ≤ dualIntegralFun M x :=
  (integral_abs_props (tildeGammaD_nonneg hM) (tildeGammaD_monotone hM)
    (tildeGammaD_tendsto_atTop hM)).1 x
/-- Monotonicity of `dualIntegralFun M` on `[0, ∞)` when `M` satisfies `IsLCWeight`. -/
theorem dualIntegralFun_monotoneOn {M : ℕ → ℝ} (hM : IsLCWeight M) :
    MonotoneOn (dualIntegralFun M) (Set.Ici 0) :=
  (integral_abs_props (tildeGammaD_nonneg hM) (tildeGammaD_monotone hM)
    (tildeGammaD_tendsto_atTop hM)).2.1
/-- Superlinearity `dualIntegralFun M t / t → +∞` as `t → +∞` when `M` satisfies `IsLCWeight`. -/
theorem dualIntegralFun_tendsto_div_atTop {M : ℕ → ℝ} (hM : IsLCWeight M) :
    Tendsto (fun t ↦ dualIntegralFun M t / t) atTop atTop :=
  (integral_abs_props (tildeGammaD_nonneg hM) (tildeGammaD_monotone hM)
    (tildeGammaD_tendsto_atTop hM)).2.2
/-- For every sequence `M : ℕ → ℝ`, `dualIntegralFun M` vanishes on `[0, 1]` and therefore is not
an $N$-function (`MeasureTheory.IsNFunction`). -/
theorem not_isNFunction_dualIntegralFun (M : ℕ → ℝ) :
    ¬ MeasureTheory.IsNFunction (dualIntegralFun M) := by
  intro hF
  have hzero : dualIntegralFun M (1 / 2) = 0 := by
    rw [dualIntegralFun_of_nonneg M (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    simpa using intervalIntegral.integral_congr_uIoo (μ := volume) (a := (0 : ℝ)) (b := (1 / 2 : ℝ))
      (f := tildeGammaD M) (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ by
        rw [Set.uIoo_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hs
        exact tildeGammaD_of_lt_one M (by linarith [hs.2])
  exact (by norm_num : (1 / 2 : ℝ) ≠ 0) (hF.eq_zero_iff.mp hzero)
/-- For every `M` satisfying `IsLCWeight`, `dualIntegralFun M` does not coincide directly with the
associated $N$-function `assocNFunction (dualSeq M)` of the dual sequence. -/
theorem dualIntegralFun_ne_assocNFunction_dualSeq {M : ℕ → ℝ} (hM : IsLCWeight M) :
    dualIntegralFun M ≠ assocNFunction (dualSeq M) :=
  fun h ↦ not_isNFunction_dualIntegralFun M (h ▸ assocNFunction_isNFunction hM.dualSeq)
/-- Equivalence chains `dualIntegralFun M ∼_c phiComplement M ∼_c nComplement (assocNFunction M)
∼_c lfyConjPhi (phiAssocWeight M)` and `dualIntegralFun M ∼ phiComplement M ∼
nComplement (assocNFunction M) ∼ lfyConjPhi (phiAssocWeight M)` for any `IsLCWeight M`. -/
theorem dualIntegralFun_equiv_chain {M : ℕ → ℝ} (hM : IsLCWeight M) :
    (OrliczEquivC (dualIntegralFun M) (phiComplement M) ∧
      OrliczEquivC (phiComplement M) (MeasureTheory.nComplement (assocNFunction M)) ∧
      OrliczEquivC (MeasureTheory.nComplement (assocNFunction M))
        (lfyConjPhi (phiAssocWeight M))) ∧
      (OrliczEquiv (dualIntegralFun M) (phiComplement M) ∧
      OrliczEquiv (phiComplement M) (MeasureTheory.nComplement (assocNFunction M)) ∧
      OrliczEquiv (MeasureTheory.nComplement (assocNFunction M))
        (lfyConjPhi (phiAssocWeight M))) := by
  have hFM := assocNFunction_isNFunction hM; have hchain := phiComplement_equiv_chain hM
  obtain ⟨⟨C, _, D, _, hbd⟩, _⟩ := gammaWeight_vs_tildeGammaD hM
  have hint_bd : ∀ t ≥ 0, phiComplement M t - C * t ≤ dualIntegralFun M t ∧
      dualIntegralFun M t ≤ phiComplement M t + D * t := fun t ht ↦ by
    have hg_int : IntervalIntegrable (gammaWeight M) volume 0 t :=
      ((gammaWeight_monotone hM).monotoneOn _).intervalIntegrable
    have ht_int : IntervalIntegrable (tildeGammaD M) volume 0 t :=
      ((tildeGammaD_monotone hM).monotoneOn _).intervalIntegrable
    rw [phiComplement_of_nonneg M ht, dualIntegralFun_of_nonneg M ht]
    have hlo : ∫ s in (0 : ℝ)..t, (gammaWeight M s - C) ≤ ∫ s in (0 : ℝ)..t, tildeGammaD M s :=
      integral_mono_on ht (hg_int.sub intervalIntegrable_const) ht_int fun s hs ↦
        by linarith [(hbd s hs.1).1]
    have hhi : ∫ s in (0 : ℝ)..t, tildeGammaD M s ≤ ∫ s in (0 : ℝ)..t, (gammaWeight M s + D) :=
      integral_mono_on ht ht_int (hg_int.add intervalIntegrable_const) fun s hs ↦ (hbd s hs.1).2
    rw [intervalIntegral.integral_sub hg_int intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm t C] at hlo
    rw [intervalIntegral.integral_add hg_int intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm t D] at hhi
    exact ⟨hlo, hhi⟩
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.mp
    ((dualIntegralFun_tendsto_div_atTop hM).eventually_ge_atTop C)
  obtain ⟨t₂, ht₂⟩ := eventually_atTop.mp
    ((phiComplement_tendsto_div_atTop hM).eventually_ge_atTop D)
  have heq : OrliczEquiv (dualIntegralFun M) (phiComplement M) :=
    ⟨⟨max t₁ 1, lt_max_of_lt_right zero_lt_one, 2, one_le_two, fun t ht ↦ by
        have ht_pos : 0 < t := zero_lt_one.trans_le ((le_max_right _ _).trans ht)
        have hCt : C * t ≤ dualIntegralFun M t :=
          (le_div_iff₀ ht_pos).mp (ht₁ t ((le_max_left _ _).trans ht))
        linarith [(hint_bd t ht_pos.le).1]⟩,
      ⟨max t₂ 1, lt_max_of_lt_right zero_lt_one, 2, one_le_two, fun t ht ↦ by
        have ht_pos : 0 < t := zero_lt_one.trans_le ((le_max_right _ _).trans ht)
        have hDt : D * t ≤ phiComplement M t :=
          (le_div_iff₀ ht_pos).mp (ht₂ t ((le_max_left _ _).trans ht))
        linarith [(hint_bd t ht_pos.le).2]⟩⟩
  have heq_Fc : OrliczEquiv (dualIntegralFun M) (MeasureTheory.nComplement (assocNFunction M)) :=
    heq.trans hchain.2.2.1
  have hconvFc : MeasureTheory.nComplement (assocNFunction M) 0 = 0 ∧
      ConvexOn ℝ (Set.Ici 0) (MeasureTheory.nComplement (assocNFunction M)) :=
    ⟨hFM.nComplement.map_zero, hFM.nComplement.convexOn.subset (Set.subset_univ _) (convex_Ici 0)⟩
  have heqC_Fc : OrliczEquivC (dualIntegralFun M) (MeasureTheory.nComplement (assocNFunction M)) :=
    ⟨orliczPreceq_imp_orliczPreceqC (Or.inl hconvFc) heq_Fc.2,
      orliczPreceq_imp_orliczPreceqC (Or.inr hconvFc) heq_Fc.1⟩
  exact ⟨⟨heqC_Fc.trans hchain.1.symm, hchain.1, hchain.2.1⟩, ⟨heq, hchain.2.2.1, hchain.2.2.2⟩⟩
/-- Full dual-sequence and complementary equivalence chains starting from an $N$-function `G`,
its associated weight sequence `assocWeightSeq G`, and any valid maximizer sequence `tseq`. -/
theorem dualIntegralFun_assocWeightSeq_equiv_chain {G : ℝ → ℝ} (hG : MeasureTheory.IsNFunction G)
    {tseq : ℕ → ℝ} (ht0 : tseq 0 ≤ 1) (ht : ∀ j ≥ 1, IsWeightFromNMaxPoint G j (tseq j)) :
    (OrliczEquivC (dualIntegralFun (assocWeightSeq G))
        (lfyConjPhi (phiAssocWeight (assocWeightSeq G))) ∧
      OrliczEquivC (lfyConjPhi (phiAssocWeight (assocWeightSeq G)))
        (phiComplement (assocWeightSeq G)) ∧
      OrliczEquivC (phiComplement (assocWeightSeq G))
        (MeasureTheory.nComplement (assocNFunction (assocWeightSeq G))) ∧
      OrliczEquivC (MeasureTheory.nComplement (assocNFunction (assocWeightSeq G)))
        (MeasureTheory.nComplement G) ∧
      OrliczEquivC (MeasureTheory.nComplement G) (lfyConjPhi (phiFromN tseq))) ∧
      (OrliczEquiv (dualIntegralFun (assocWeightSeq G))
        (lfyConjPhi (phiAssocWeight (assocWeightSeq G))) ∧
      OrliczEquiv (lfyConjPhi (phiAssocWeight (assocWeightSeq G)))
        (phiComplement (assocWeightSeq G)) ∧
      OrliczEquiv (phiComplement (assocWeightSeq G))
        (MeasureTheory.nComplement (assocNFunction (assocWeightSeq G)))) := by
  have hMG := IsNFunction.isLCWeight_assocWeightSeq hG
  have hd := dualIntegralFun_equiv_chain hMG
  have hc := phiComplement_assocWeightSeq_equiv_chain hG ht0 ht
  exact ⟨⟨hd.1.1.trans hc.1.1.symm, hc.1⟩, ⟨hd.2.1.trans hc.2.1.symm, hc.2⟩⟩
/-- Specialization of `dualIntegralFun_assocWeightSeq_equiv_chain` to `stdMaxPointSeq G`. -/
theorem dualIntegralFun_assocWeightSeq_stdMaxPointSeq_equiv_chain {G : ℝ → ℝ}
    (hG : MeasureTheory.IsNFunction G) :
    (OrliczEquivC (dualIntegralFun (assocWeightSeq G))
        (lfyConjPhi (phiAssocWeight (assocWeightSeq G))) ∧
      OrliczEquivC (lfyConjPhi (phiAssocWeight (assocWeightSeq G)))
        (phiComplement (assocWeightSeq G)) ∧
      OrliczEquivC (phiComplement (assocWeightSeq G))
        (MeasureTheory.nComplement (assocNFunction (assocWeightSeq G))) ∧
      OrliczEquivC (MeasureTheory.nComplement (assocNFunction (assocWeightSeq G)))
        (MeasureTheory.nComplement G) ∧
      OrliczEquivC (MeasureTheory.nComplement G)
        (lfyConjPhi (phiFromN (stdMaxPointSeq G)))) ∧
      (OrliczEquiv (dualIntegralFun (assocWeightSeq G))
        (lfyConjPhi (phiAssocWeight (assocWeightSeq G))) ∧
      OrliczEquiv (lfyConjPhi (phiAssocWeight (assocWeightSeq G)))
        (phiComplement (assocWeightSeq G)) ∧
      OrliczEquiv (phiComplement (assocWeightSeq G))
        (MeasureTheory.nComplement (assocNFunction (assocWeightSeq G)))) :=
  dualIntegralFun_assocWeightSeq_equiv_chain hG (stdMaxPointSeq_zero hG).le
    fun j _ ↦ (stdMaxPointSeq_spec hG j).2

end DualSequenceAndCounting

end

end Papers.arxiv_2301_11594
