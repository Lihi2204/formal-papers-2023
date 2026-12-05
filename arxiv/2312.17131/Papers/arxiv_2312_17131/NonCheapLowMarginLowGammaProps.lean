module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Kelbert, Harold A. Moreno-Franco,
   Nikolai P. Pogorelov, "Optimal Risk Policies and Periodic Dividend Strategies for an Insurance
   Company" (arXiv: "An Optimal Periodic Dividend and Risk Control Problem for an Insurance
   Company"), arXiv:2312.17131v1, https://arxiv.org/abs/2312.17131. Copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_17131.NonCheapLowMarginLowGammaSol

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Low-Margin Low-`\gamma` Properties, Proposition 3.14, and Errata Counterexamples

This module verifies regularity, concavity, NLPDS/HJB solvability, and free-boundary threshold
identifications for the zero-barrier low-`\gamma` candidate `lowMarginZeroBarrierSol` on
`(0, \gamma_2]`, proves Proposition 3.14 (`T3_mid`, `T3_low`, and unified `T3`) on `(0, \gamma_1)`,
and formalizes two mathematical errata in `OPR_one_barrier_claims_12_12_23.tex`
(`arXiv:2312.17131v1`) with universal proofs and explicit instantiations on Table 1 Row 2
parameters `(3/2, 3/10, 4/5, 1/2)` at `\gamma = \gamma_2 / 2`, under standard Lean axioms.

## Main declarations

* `lowMarginZeroBarrierSol_props`: `C^2` smooth-fit regularity on `(0, \infty)`, continuity on
  `[0, \infty)`, strict monotonicity, strict concavity, `AntitoneOn (v'/v'')`, NLPDS/HJB solution,
  `maxRetentionThreshold σ μ v = lowMarginZeroBarrierXB δ σ μ η γ`, and
  `dividendBarrierThreshold v = 0` for all `\gamma \in (0, \gamma_2]`.
* `T3_mid`, `T3_low`, `T3`: Proposition 3.14.(i) for `\gamma \in (\gamma_2, \gamma_1)`,
  Proposition 3.14.(ii) for `\gamma \in (0, \gamma_2]`, and the unified Proposition 3.14 for all
  `\gamma \in (0, \gamma_1)`.
* `erratum_c8_1_sign_error`, `erratum_c8_1_sign_error_table1_row2`: proof that `\eqref{c8.1}`
  (line 760) using `c_{3,3}(M_\gamma)` yields `c_{3,3}(M_\gamma) > c_{3,3}(-M_\gamma)` and a
  strictly positive right-hand limit `v_{\gamma,0}^{\text{printed}}(0+) > 0`, violating `v(0) = 0`.
* `erratum_x_gamma_fBar_zero_lt`, `erratum_x_gamma_fBar_zero_lt_table1_row2`: proof that
  `\bar{f}_{-M_\gamma}(\alpha_\gamma) < \bar{f}_0(\alpha_\gamma)` for `\gamma \in (0, \gamma_2)`,
  refuting line 787's assertion `x_\gamma = \bar{f}_0(\alpha_\gamma)` on `(0, \gamma_2)`.

## Source correspondence

* `OPR_one_barrier_claims_12_12_23.tex`: lines 746–789
  (`\eqref{c8.1}`, Proposition `\ref{T3}`, `\eqref{bar_x_1}`, `\eqref{bar_x_2}`, Optimal strategy),
  Table `\ref{Ta1}` Row 2 (line 1034), and Appendix `\ref{proof3}` (lines 1587–1616).

## Formalization notes

* Line 760 (`\eqref{c8.1}`): literally prints `c_{3,3}(M_\gamma)` instead of
  `c_{3,3}(-M_\gamma)`. Formalized in `erratum_c8_1_sign_error`.
* Line 787 (Optimal strategy for `\gamma \in (0, \gamma_2]`): asserts
  `x_\gamma = \bar{f}_0(\alpha_\gamma)` instead of `\bar{f}_{-M_\gamma}(\alpha_\gamma)` from
  `\eqref{bar_x_2}`. Formalized in `erratum_x_gamma_fBar_zero_lt`.
-/

public section

noncomputable section

open MeasureTheory Filter Set Real
open scoped Topology ContDiff

namespace Papers.arxiv_2312_17131

/-! ### Part 1: Piecewise Calculus Helpers and Zero-Barrier Smooth Fit -/

private lemma hasDerivAt_exp_sub (a b x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (a * (t - b))) (a * Real.exp (a * (x - b))) x := by
  simpa [mul_comm] using (((hasDerivAt_id' x).sub_const b).const_mul a).exp

private lemma hasDerivAt_piecewise_one_knot_Ioi {f₂ f₃ f₂' f₃' : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf₂ : ∀ x ∈ Set.Ioo 0 c, HasDerivAt f₂ (f₂' x) x)
    (hf₂_c : HasDerivWithinAt f₂ (f₂' c) (Set.Iic c) c)
    (hf₃_c : HasDerivWithinAt f₃ (f₃' c) (Set.Ici c) c)
    (hf₃ : ∀ x > c, HasDerivAt f₃ (f₃' x) x)
    (hvc : f₂ c = f₃ c) (hdc : f₂' c = f₃' c) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t ↦ if t < c then f₂ t else f₃ t) (if x < c then f₂' x else f₃' x) x := by
  rcases lt_trichotomy x c with hlt | rfl | hgt
  · rw [ite_eq_left hlt]
    refine (hf₂ x ⟨hx, hlt⟩).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ⟨hx, hlt⟩] with t ht; exact ite_eq_left ht.2
  · rw [ite_eq_right (lt_irrefl x), ← hdc]
    have hL : HasDerivWithinAt (fun t ↦ if t < x then f₂ t else f₃ t) (f₂' x) (Set.Iic x) x := by
      refine hf₂_c.congr (fun t ht ↦ ?_) (by rw [ite_eq_right (lt_irrefl x), hvc])
      rcases eq_or_lt_of_le ht with rfl | htx
      · exact (ite_eq_right (lt_irrefl t)).trans hvc.symm
      · exact ite_eq_left htx
    have hR : HasDerivWithinAt (fun t ↦ if t < x then f₂ t else f₃ t) (f₂' x) (Set.Ici x) x :=
      (hdc ▸ hf₃_c).congr (fun t ht ↦ ite_eq_right (not_lt_of_ge ht)) (ite_eq_right (lt_irrefl x))
    have hU := hL.union hR; rw [Set.Iic_union_Ici] at hU; exact hU.hasDerivAt Filter.univ_mem
  · rw [ite_eq_right (not_lt_of_gt hgt)]
    refine (hf₃ x hgt).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hgt] with t ht; exact ite_eq_right (not_lt_of_gt ht)

private lemma strictAntiOn_Ioi_of_two_closed {q : ℝ → ℝ} {c : ℝ} (_hc : 0 < c)
    (h1 : StrictAntiOn q (Set.Ioc 0 c)) (h2 : StrictAntiOn q (Set.Ici c)) :
    StrictAntiOn q (Set.Ioi 0) := fun x hx y hy hxy ↦ by
  rcases lt_or_ge x c with hxc | hcx
  · rcases le_or_gt y c with hyc | hcy
    · exact h1 ⟨hx, hxc.le⟩ ⟨hy, hyc⟩ hxy
    · exact (h2 le_rfl hcy.le hcy).trans (h1 ⟨hx, hxc.le⟩ ⟨_hc, le_rfl⟩ hxc)
  · exact h2 hcx (le_trans hcx hxy.le) hxy

private lemma continuousOn_deriv_Ioi_of_c2 {v : ℝ → ℝ} (hv : ContDiffOn ℝ 2 v (Set.Ioi 0)) :
    ContinuousOn (deriv v) (Set.Ioi 0) :=
  ((hv.derivWithin (m := 1) (uniqueDiffOn_Ioi 0) (by decide)).continuousOn).congr fun x hx ↦
    (derivWithin_of_isOpen isOpen_Ioi hx).symm

private lemma zeroBarrier_setup {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) (hγ : γ ∈ Set.Ioc 0 (gamma2Threshold δ σ μ η)) :
    let Mγ := lowMarginZeroBarrierM δ σ μ η γ
    γ < gamma1Threshold δ σ μ η ∧ 1 < alphaGamma δ σ μ η γ ∧
      Mγ ∈ Set.Ico 0 (Real.log (alphaGamma δ σ μ η γ)) ∧
      Real.exp (-(-Mγ)) < alphaGamma δ σ μ η γ ∧ 0 < lowMarginZeroBarrierXB δ σ μ η γ := by
  obtain ⟨hγ₂_mem, _, _, _, _⟩ := rem3_13 hδ hσ hη hημ hμ2η
  have hγ₁ : γ < gamma1Threshold δ σ μ η := hγ.2.trans_lt hγ₂_mem.2
  have hα_gt1 := one_lt_alphaGamma_of_lt_gamma1Threshold hδ hσ hη hημ hμ2η hγ.1 hγ₁
  have hα_pos := zero_lt_one.trans hα_gt1
  obtain ⟨hMγ_mem, _, _, _, _, _⟩ := lowMarginZeroBarrierM_spec hδ hσ hη hημ hμ2η hγ
  have hβ : Real.exp (-(-lowMarginZeroBarrierM δ σ μ η γ)) < alphaGamma δ σ μ η γ := by
    rw [neg_neg, ← Real.exp_log hα_pos]; exact Real.exp_lt_exp.mpr hMγ_mem.2
  have hx₀_pos : 0 < lowMarginZeroBarrierXB δ σ μ η γ := by
    rw [lowMarginZeroBarrierXB_apply]
    exact (strictMonoOn_fBarFunc hδ hσ hη hημ hμ2η hγ.1 (-lowMarginZeroBarrierM δ σ μ η γ) hβ).2
  exact ⟨hγ₁, hα_gt1, hMγ_mem, hβ, hx₀_pos⟩

private lemma lowMarginZeroBarrierSol_match_zero {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hη : 0 < η) (hημ : η < μ) (hμ2η : μ < 2 * η)
    (hγ : γ ∈ Set.Ioc 0 (gamma2Threshold δ σ μ η)) :
    lowMarginMidBranch δ σ μ η γ (-lowMarginZeroBarrierM δ σ μ η γ) 0 0 0 = 0 := by
  have hμ := hη.trans hημ; have hηb := etaBar_pos hσ hμ
  obtain ⟨_, _, _, hβ, _⟩ := zeroBarrier_setup hδ hσ hη hημ hμ2η hγ
  obtain ⟨_, _, _, _, _, hc33⟩ := lowMarginZeroBarrierM_spec hδ hσ hη hημ hμ2η hγ
  set Mγ := lowMarginZeroBarrierM δ σ μ η γ
  have hpdf := reinsuranceGammaPdf_pos hδ hσ hμ hγ.1 (Real.exp_pos Mγ)
  rw [lowMarginMidBranch_apply, sub_zero, fBarInv_zero hδ hσ hη hημ hμ2η hγ.1 hβ,
    lowMarginHFunc_self, mul_zero, sub_zero, ← hc33, c33Coeff_apply, neg_neg]
  field_simp [hηb.ne', hpdf.ne', Real.exp_ne_zero Mγ, (add_pos hδ hγ.1).ne']
  ring

private lemma lowMarginZeroBarrierSol_smooth_and_derivs {δ σ μ η γ : ℝ} (hδ : 0 < δ)
    (hσ : 0 < σ) (hη : 0 < η) (hημ : η < μ) (hμ2η : μ < 2 * η)
    (hγ : γ ∈ Set.Ioc 0 (gamma2Threshold δ σ μ η)) :
    let Mγ := lowMarginZeroBarrierM δ σ μ η γ
    let x₀ := lowMarginZeroBarrierXB δ σ μ η γ
    let v := lowMarginZeroBarrierSol δ σ μ η γ
    Continuous v ∧ ContDiffOn ℝ 2 v (Set.Ioi 0) ∧
      (∀ x > 0, deriv v x =
        if x < x₀ then 1 / fBarInv δ σ μ η γ (-Mγ) x
        else c32Coeff δ σ μ η γ * lambdaGamma δ σ η γ *
          Real.exp (lambdaGamma δ σ η γ * (x - x₀)) + γ / (γ + δ)) ∧
      (∀ x > 0, deriv (deriv v) x =
        if x < x₀ then
          -1 / ((fBarInv δ σ μ η γ (-Mγ) x) ^ 2 *
            deriv (fBarFunc δ σ μ η γ (-Mγ)) (fBarInv δ σ μ η γ (-Mγ) x))
        else c32Coeff δ σ μ η γ * (lambdaGamma δ σ η γ) ^ 2 *
          Real.exp (lambdaGamma δ σ η γ * (x - x₀))) := by
  dsimp only
  obtain ⟨_, _, _, hβ, hx₀_pos⟩ := zeroBarrier_setup hδ hσ hη hημ hμ2η hγ
  set Mγ := lowMarginZeroBarrierM δ σ μ η γ; set x₀ := lowMarginZeroBarrierXB δ σ μ η γ
  have hx₀_eq : x₀ = fBarFunc δ σ μ η γ (-Mγ) (alphaGamma δ σ μ η γ) :=
    lowMarginZeroBarrierXB_apply δ σ μ η γ
  have hx₀_add : x₀ = fBarFunc δ σ μ η γ (-Mγ) (alphaGamma δ σ μ η γ) + 0 := by
    rw [hx₀_eq, add_zero]
  obtain ⟨n1, n2, n3⟩ :=
    lowMarginMidBranch_match_xb (vAtB := 0) (b := 0) hδ hσ hη hημ hμ2η hγ.1 hβ
  rw [add_zero] at n1
  let f₂ : ℝ → ℝ := lowMarginMidBranch δ σ μ η γ (-Mγ) 0 0
  let f₃ : ℝ → ℝ := fun x ↦ c32Coeff δ σ μ η γ * Real.exp (lambdaGamma δ σ η γ * (x - x₀)) +
    (γ / (γ + δ)) * (x + η / (δ + γ))
  let f₂' : ℝ → ℝ := fun x ↦ 1 / fBarInv δ σ μ η γ (-Mγ) (x - 0)
  let f₃' : ℝ → ℝ := fun x ↦ c32Coeff δ σ μ η γ * lambdaGamma δ σ η γ *
    Real.exp (lambdaGamma δ σ η γ * (x - x₀)) + γ / (γ + δ)
  let f₂'' : ℝ → ℝ := fun x ↦ -1 / ((fBarInv δ σ μ η γ (-Mγ) (x - 0)) ^ 2 *
    deriv (fBarFunc δ σ μ η γ (-Mγ)) (fBarInv δ σ μ η γ (-Mγ) (x - 0)))
  let f₃'' : ℝ → ℝ := fun x ↦ c32Coeff δ σ μ η γ * (lambdaGamma δ σ η γ) ^ 2 *
    Real.exp (lambdaGamma δ σ η γ * (x - x₀))
  have hm_zero : (0 : ℝ) = f₂ 0 :=
    (lowMarginZeroBarrierSol_match_zero hδ hσ hη hημ hμ2η hγ).symm
  have hn1' : f₂ x₀ = f₃ x₀ := by
    dsimp only [f₂, f₃]; rw [hx₀_eq, n1]; simp only [sub_zero, add_zero, sub_self, mul_zero,
      Real.exp_zero, mul_one]
  have hn2' : f₂' x₀ = f₃' x₀ := by
    dsimp only [f₂', f₃']; rw [sub_zero, hx₀_eq, fBarInv_top hδ hσ hη hημ hμ2η hγ.1 hβ, n2]
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
  have hn3' : f₂'' x₀ = f₃'' x₀ := by
    dsimp only [f₂'', f₃'']; rw [sub_zero, hx₀_eq, fBarInv_top hδ hσ hη hημ hμ2η hγ.1 hβ, n3]
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
  have hdf₂_cont : ContinuousOn f₂ (Set.Icc 0 x₀) := by
    rw [hx₀_add]; exact continuousOn_lowMarginMidBranch hδ hσ hη hημ hμ2η hγ.1 hβ
  have hdf₃ : ∀ x : ℝ, HasDerivAt f₃ (f₃' x) x := fun x ↦ by
    have h1 := (hasDerivAt_exp_sub (lambdaGamma δ σ η γ) x₀ x).const_mul (c32Coeff δ σ μ η γ)
    have h2 : HasDerivAt (fun t ↦ (γ / (γ + δ)) * (t + η / (δ + γ))) (γ / (γ + δ)) x := by
      simpa using ((hasDerivAt_id' x).add_const (η / (δ + γ))).const_mul (γ / (γ + δ))
    exact (h1.add h2).congr_deriv (by dsimp only [f₃']; ring)
  have hd2f₃ : ∀ x : ℝ, HasDerivAt f₃' (f₃'' x) x := fun x ↦ by
    have h1 := (hasDerivAt_exp_sub (lambdaGamma δ σ η γ) x₀ x).const_mul
      (c32Coeff δ σ μ η γ * lambdaGamma δ σ η γ)
    exact (h1.add_const (γ / (γ + δ))).congr_deriv (by dsimp only [f₃'']; ring)
  have hv_piece_eq : lowMarginZeroBarrierSol δ σ μ η γ =
      fun t ↦ if t < 0 then 0 else if t < x₀ then f₂ t else f₃ t := by
    ext t; rw [lowMarginZeroBarrierSol_apply]
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · rw [ite_eq_left ht.le, ite_eq_left ht]
    · rw [ite_eq_left le_rfl, ite_eq_right (lt_irrefl 0), ite_eq_left hx₀_pos, ← hm_zero]
    · rw [ite_eq_right (not_le_of_gt ht), ite_eq_right (not_lt_of_gt ht)]
  have hv_cont : Continuous (lowMarginZeroBarrierSol δ σ μ η γ) := by
    rw [hv_piece_eq]
    exact continuous_piecewise_two_knots hx₀_pos continuousOn_const hdf₂_cont
      (continuous_iff_continuousAt.mpr fun x ↦ (hdf₃ x).continuousAt).continuousOn hm_zero hn1'
  have hv_pos_eq : ∀ x > 0,
      lowMarginZeroBarrierSol δ σ μ η γ x = if x < x₀ then f₂ x else f₃ x := fun x hx ↦ by
    rw [lowMarginZeroBarrierSol_apply, ite_eq_right (not_le_of_gt hx)]
  have hf₂_Iic : HasDerivWithinAt f₂ (f₂' x₀) (Set.Iic x₀) x₀ := by
    have h := hasDerivWithinAt_lowMarginMidBranch_Iic (β := -Mγ) (vAtB := 0) (b := 0)
      hδ hσ hη hημ hμ2η hγ.1 hβ
    dsimp only at h; rw [← hx₀_add] at h
    refine h.congr_deriv ?_
    dsimp only [f₂']; rw [sub_zero, hx₀_eq, fBarInv_top hδ hσ hη hημ hμ2η hγ.1 hβ]
  have hf₂'_Iic : HasDerivWithinAt f₂' (f₂'' x₀) (Set.Iic x₀) x₀ := by
    have h := hasDerivWithinAt_inv_fBarInv_Iic (β := -Mγ) (b := 0) hδ hσ hη hημ hμ2η hγ.1 hβ
    dsimp only at h; rw [← hx₀_add] at h
    refine h.congr_deriv ?_
    dsimp only [f₂'']; rw [sub_zero, hx₀_eq, fBarInv_top hδ hσ hη hημ hμ2η hγ.1 hβ]
  have hv'_has : ∀ x > 0, HasDerivAt (lowMarginZeroBarrierSol δ σ μ η γ)
      (if x < x₀ then f₂' x else f₃' x) x := fun x hx ↦ by
    have h1 := hasDerivAt_piecewise_one_knot_Ioi hx₀_pos
      (fun t ht ↦ hasDerivAt_lowMarginMidBranch (β := -Mγ) (vAtB := 0) (b := 0)
        hδ hσ hη hημ hμ2η hγ.1 hβ (by rwa [← hx₀_add]))
      hf₂_Iic (hdf₃ x₀).hasDerivWithinAt (fun t _ ↦ hdf₃ t) hn1' hn2' hx
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht; exact hv_pos_eq t ht
  have hv''_has : ∀ x > 0, HasDerivAt (fun t ↦ if t < x₀ then f₂' t else f₃' t)
      (if x < x₀ then f₂'' x else f₃'' x) x := fun x hx ↦
    hasDerivAt_piecewise_one_knot_Ioi hx₀_pos
      (fun t ht ↦ hasDerivAt_inv_fBarInv (β := -Mγ) (b := 0)
        hδ hσ hη hημ hμ2η hγ.1 hβ (by rwa [← hx₀_add]))
      hf₂'_Iic (hd2f₃ x₀).hasDerivWithinAt (fun t _ ↦ hd2f₃ t) hn2' hn3' hx
  have hf₂''_cont : ContinuousOn f₂'' (Set.Icc 0 x₀) := by
    rw [hx₀_add]; exact continuousOn_lowMarginMidBranch_deriv2 hδ hσ hη hημ hμ2η hγ.1 hβ
  have hv''_cont : ContinuousOn (fun t ↦ if t < x₀ then f₂'' t else f₃'' t) (Set.Ioi 0) := by
    have hglob : Continuous (fun t ↦ if t < 0 then f₂'' 0 else if t < x₀ then f₂'' t else f₃'' t) :=
      continuous_piecewise_two_knots hx₀_pos continuousOn_const hf₂''_cont
        (by dsimp only [f₃'']; fun_prop) rfl hn3'
    exact (hglob.continuousOn.mono (Set.subset_univ _)).congr
      fun t ht ↦ (ite_eq_right (not_lt_of_gt ht)).symm
  refine ⟨hv_cont, contDiffOn_Ioi_of_hasDerivAt hv'_has hv''_has hv''_cont, fun x hx ↦ ?_,
    fun x hx ↦ ?_⟩
  · rw [(hv'_has x hx).deriv]; dsimp only [f₂', f₃']; simp only [sub_zero]
  · rw [deriv2_eq_on_Ioi hv'_has hv''_has hx]; dsimp only [f₂'', f₃'']; simp only [sub_zero]

/-! ### Part 2: Zero-Barrier Properties and Proposition 3.14 (`T3_mid`, `T3_low`, `T3`) -/

/-- Complete analytic and HJB/NLPDS verification for `lowMarginZeroBarrierSol` on `(0, \gamma_2]`
(covering both `\gamma < \gamma_2` and the boundary `\gamma = \gamma_2` where `M_\gamma = 0`). -/
theorem lowMarginZeroBarrierSol_props {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) (hγ : γ ∈ Set.Ioc 0 (gamma2Threshold δ σ μ η)) :
    let x₀ := lowMarginZeroBarrierXB δ σ μ η γ
    let v := lowMarginZeroBarrierSol δ σ μ η γ
    0 < x₀ ∧ isHjbSolution δ σ μ η γ v ∧ isNlpdsSolution δ σ μ η γ v x₀ 0 ∧
      ContDiffOn ℝ 2 v (Set.Ioi 0) ∧ ContinuousOn v (Set.Ici 0) ∧
      StrictMonoOn v (Set.Ioi 0) ∧ (∀ x > 0, deriv (deriv v) x < 0) ∧
      AntitoneOn (fun x ↦ deriv v x / deriv (deriv v) x) (Set.Ioi 0) ∧
      maxRetentionThreshold σ μ v = x₀ ∧ dividendBarrierThreshold v = 0 ∧
      {x : ℝ | 0 < x ∧ 1 ≤ -μ * deriv v x / (σ ^ 2 * deriv (deriv v) x)}.Nonempty ∧
      {x : ℝ | 0 < x ∧ deriv v x < 1}.Nonempty := by
  dsimp only; have hμ := hη.trans hημ; have hγ0 : 0 < γ := hγ.1
  obtain ⟨_, hα_gt1, hMγ_mem, hβ, hx₀_pos⟩ := zeroBarrier_setup hδ hσ hη hημ hμ2η hγ
  set Mγ := lowMarginZeroBarrierM δ σ μ η γ; set x₀ := lowMarginZeroBarrierXB δ σ μ η γ
  set v := lowMarginZeroBarrierSol δ σ μ η γ
  have hx₀_eq : x₀ = fBarFunc δ σ μ η γ (-Mγ) (alphaGamma δ σ μ η γ) :=
    lowMarginZeroBarrierXB_apply δ σ μ η γ
  have hlam := lambdaGamma_neg hδ.le hσ hη hγ0
  have hc32 := c32Coeff_neg hσ hμ (zero_lt_one.trans hα_gt1) hlam.ne
  obtain ⟨hv_cont, hv_c2, hdv, hd2v⟩ :=
    lowMarginZeroBarrierSol_smooth_and_derivs hδ hσ hη hημ hμ2η hγ
  have hv0 : v 0 = 0 := by dsimp only [v]; rw [lowMarginZeroBarrierSol_apply, ite_eq_left le_rfl]
  have hv_conc2 : ∀ x > 0, deriv (deriv v) x < 0 := fun x hx ↦ by
    rw [hd2v x hx]; split_ifs with h1
    · have hy_mem := (fBarInv_spec hδ hσ hη hημ hγ0 hβ ⟨hx.le, hx₀_eq ▸ h1.le⟩).1
      exact div_neg_of_neg_of_pos (by linarith) (mul_pos
        (sq_pos_of_pos ((Real.exp_pos Mγ).trans_le (by simpa using hy_mem.1)))
        (deriv_fBarFunc_pos hδ hσ hη hημ hμ2η hγ0 (-Mγ) hy_mem))
    · exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hc32 (sq_pos_of_neg hlam))
        (Real.exp_pos _)
  have hv_mono : StrictMonoOn v (Set.Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) hv_cont.continuousOn fun x hx ↦ ?_
    rw [interior_Ioi] at hx; rw [hdv x hx]; split_ifs with h1
    · have hy_mem := (fBarInv_spec hδ hσ hη hημ hγ0 hβ ⟨hx.le, hx₀_eq ▸ h1.le⟩).1
      exact one_div_pos.mpr ((Real.exp_pos (-(-Mγ))).trans_le hy_mem.1)
    · have ht1 : 0 < c32Coeff δ σ μ η γ * lambdaGamma δ σ η γ *
          Real.exp (lambdaGamma δ σ η γ * (x - x₀)) :=
        mul_pos (mul_pos_of_neg_of_neg hc32 hlam) (Real.exp_pos _)
      linarith [show 0 < γ / (γ + δ) by positivity]
  have hv_nlpds : isNlpdsSolution δ σ μ η γ v x₀ 0 := by
    refine ⟨hv0, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have hx0 : 0 < x := hx.1
      rw [hdv x hx0, hd2v x hx0, ite_eq_left hx.2, ite_eq_left hx.2, ite_eq_left hx0, hv0]
      have hsol : v x = lowMarginMidBranch δ σ μ η γ (-Mγ) 0 0 x := by
        dsimp only [v]
        rw [lowMarginZeroBarrierSol_apply, ite_eq_right (not_le_of_gt hx0), ite_eq_left hx.2]
      rw [hsol]
      simpa only [sub_zero, add_zero] using
        lowMarginMidBranch_ode (vAtB := 0) (b := 0) hδ hσ hη hημ hμ2η hγ0 hβ
          ⟨hx0, by rw [add_zero, ← hx₀_eq]; exact hx.2⟩
    · have hx0 : 0 < x := hx₀_pos.trans hx
      rw [hdv x hx0, hd2v x hx0, ite_eq_right (not_lt_of_gt hx), ite_eq_right (not_lt_of_gt hx),
        ite_eq_left hx0, hv0]
      have hsol : v x = c32Coeff δ σ μ η γ * Real.exp (lambdaGamma δ σ η γ * (x - x₀)) +
          (γ / (γ + δ)) * (x + η / (δ + γ)) := by
        dsimp only [v]
        rw [lowMarginZeroBarrierSol_apply, ite_eq_right (not_le_of_gt hx0),
          ite_eq_right (not_lt_of_gt hx)]
      rw [hsol]
      simpa only [sub_zero, add_zero] using
        lowMarginRightBranch_ode (δ := δ) (σ := σ) (η := η) (γ := γ) (b := 0) (xb := x₀)
          (vAtB := 0) (c3 := c32Coeff δ σ μ η γ) hδ hσ hγ0 x
  obtain ⟨_, n2, n3⟩ := lowMarginMidBranch_match_xb (vAtB := 0) (b := 0) hδ hσ hη hημ hμ2η hγ0 hβ
  have hdv_lt1 : ∀ x > 0, deriv v x < 1 := fun x hx ↦ by
    rw [hdv x hx]; split_ifs with h1
    · have hy_ioo := fBarInv_mem_Ioo hδ hσ hη hημ hγ0 hβ ⟨hx, hx₀_eq ▸ h1⟩
      have hge1 : 1 ≤ Real.exp (-(-Mγ)) := by rw [neg_neg]; exact Real.one_le_exp hMγ_mem.1
      exact div_lt_one (zero_lt_one.trans (hge1.trans_lt hy_ioo.1)) |>.mpr
        (hge1.trans_lt hy_ioo.1)
    · have hle_exp : Real.exp (lambdaGamma δ σ η γ * (x - x₀)) ≤ 1 :=
        Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg hlam.le (sub_nonneg.mpr (not_lt.mp h1)))
      have hmul_pos : 0 < c32Coeff δ σ μ η γ * lambdaGamma δ σ η γ :=
        mul_pos_of_neg_of_neg hc32 hlam
      have hle : c32Coeff δ σ μ η γ * lambdaGamma δ σ η γ *
          Real.exp (lambdaGamma δ σ η γ * (x - x₀)) + γ / (γ + δ) ≤
          1 / alphaGamma δ σ μ η γ := by
        rw [n2]; linarith [mul_le_of_le_one_right hmul_pos.le hle_exp]
      exact hle.trans_lt ((div_lt_one (zero_lt_one.trans hα_gt1)).mpr (by linarith))
  have hbγ_ne : {x : ℝ | 0 < x ∧ deriv v x < 1}.Nonempty :=
    ⟨1, zero_lt_one, hdv_lt1 1 zero_lt_one⟩
  have hbγ_eq : dividendBarrierThreshold v = 0 := by
    rw [dividendBarrierThreshold_def,
      show {x : ℝ | 0 < x ∧ deriv v x < 1} = Set.Ioi 0 from
        Set.ext fun x ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, hdv_lt1 x h⟩⟩,
      csInf_Ioi]
  have hq_1 : StrictAntiOn (fun x ↦ deriv v x / deriv (deriv v) x) (Set.Ioc 0 x₀) := by
    have hval : ∀ x ∈ Set.Ioc 0 x₀, deriv v x / deriv (deriv v) x =
        (1 / fBarInv δ σ μ η γ (-Mγ) (x - 0)) / (-1 / ((fBarInv δ σ μ η γ (-Mγ) (x - 0)) ^ 2 *
          deriv (fBarFunc δ σ μ η γ (-Mγ)) (fBarInv δ σ μ η γ (-Mγ) (x - 0)))) := fun x hx ↦ by
      rcases eq_or_lt_of_le hx.2 with rfl | hlt
      · rw [hdv x₀ hx₀_pos, hd2v x₀ hx₀_pos, ite_eq_right (lt_irrefl x₀),
          ite_eq_right (lt_irrefl x₀),
          show x₀ - lowMarginZeroBarrierXB δ σ μ η γ = 0 from sub_self _]
        simp only [mul_zero, Real.exp_zero, mul_one]
        rw [sub_zero, hx₀_eq, fBarInv_top hδ hσ hη hημ hμ2η hγ0 hβ, n2, n3]
      · rw [hdv x hx.1, hd2v x hx.1, ite_eq_left hlt, ite_eq_left hlt, sub_zero]
    intro x₁ hx₁ x₂ hx₂ hlt; dsimp only; rw [hval x₁ hx₁, hval x₂ hx₂]
    exact strictAntiOn_lowMarginMidBranch_ratio hδ hσ hη hημ hμ2η hγ0 hβ
      ⟨hx₁.1.le, by rw [← hx₀_eq, add_zero]; exact hx₁.2⟩
      ⟨hx₂.1.le, by rw [← hx₀_eq, add_zero]; exact hx₂.2⟩ hlt
  have hq_2 : StrictAntiOn (fun x ↦ deriv v x / deriv (deriv v) x) (Set.Ici x₀) := by
    have hval : ∀ x ≥ x₀, deriv v x / deriv (deriv v) x =
        (c32Coeff δ σ μ η γ * lambdaGamma δ σ η γ * Real.exp (lambdaGamma δ σ η γ * (x - x₀)) +
            γ / (γ + δ)) / (c32Coeff δ σ μ η γ * (lambdaGamma δ σ η γ) ^ 2 *
          Real.exp (lambdaGamma δ σ η γ * (x - x₀))) := fun x hx ↦ by
      have hx0 : 0 < x := hx₀_pos.trans_le hx
      rw [hdv x hx0, hd2v x hx0, ite_eq_right (not_lt_of_ge hx), ite_eq_right (not_lt_of_ge hx)]
    intro x₁ hx₁ x₂ hx₂ hlt; dsimp only; rw [hval x₁ hx₁, hval x₂ hx₂]
    exact strictAntiOn_lowMarginRight_ratio hδ hσ hη hμ hγ0 (zero_lt_one.trans hα_gt1) x₀
      hx₁ hx₂ hlt
  have hq_strictAnti := strictAntiOn_Ioi_of_two_closed hx₀_pos hq_1 hq_2
  have hv_ratio : AntitoneOn (fun x ↦ deriv v x / deriv (deriv v) x) (Set.Ioi 0) :=
    hq_strictAnti.antitoneOn
  have hrat_at_x₀ : -μ * deriv v x₀ / (σ ^ 2 * deriv (deriv v) x₀) = 1 := by
    rw [hdv x₀ hx₀_pos, hd2v x₀ hx₀_pos, ite_eq_right (lt_irrefl x₀), ite_eq_right (lt_irrefl x₀),
      show x₀ - lowMarginZeroBarrierXB δ σ μ η γ = 0 from sub_self _]
    simp only [mul_zero, Real.exp_zero, mul_one]
    rw [← n2, ← n3,
      lowMarginMidBranch_ratio_eq hσ hμ (-Mγ) (alphaGamma δ σ μ η γ)
        (zero_lt_one.trans hα_gt1).ne'
        (deriv_fBarFunc_pos hδ hσ hη hημ hμ2η hγ0 (-Mγ) ⟨hβ.le, le_rfl⟩).ne',
      lowMarginF5_alphaGamma hδ hσ hη hημ hμ2η hγ0 (-Mγ)]
  have hrat_lt : ∀ x ∈ Set.Ioo 0 x₀, -μ * deriv v x / (σ ^ 2 * deriv (deriv v) x) < 1 := by
    intro x hx
    have hneg : -μ / σ ^ 2 < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hμ) (sq_pos_of_pos hσ)
    have hmul := mul_lt_mul_of_neg_left (hq_strictAnti hx.1 hx₀_pos hx.2) hneg
    linarith [show (-μ / σ ^ 2) * (deriv v x₀ / deriv (deriv v) x₀) = 1 by rw [← hrat_at_x₀]; ring,
      show (-μ / σ ^ 2) * (deriv v x / deriv (deriv v) x) =
        -μ * deriv v x / (σ ^ 2 * deriv (deriv v) x) by ring]
  have hrat_ge : ∀ x ≥ x₀, 1 ≤ -μ * deriv v x / (σ ^ 2 * deriv (deriv v) x) := by
    intro x hx
    have hneg : -μ / σ ^ 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ.le) (sq_nonneg σ)
    have hmul := mul_le_mul_of_nonpos_left (hv_ratio hx₀_pos (hx₀_pos.trans_le hx) hx) hneg
    linarith [show (-μ / σ ^ 2) * (deriv v x₀ / deriv (deriv v) x₀) = 1 by rw [← hrat_at_x₀]; ring,
      show (-μ / σ ^ 2) * (deriv v x / deriv (deriv v) x) =
        -μ * deriv v x / (σ ^ 2 * deriv (deriv v) x) by ring]
  have hxγ_ne : {x : ℝ | 0 < x ∧ 1 ≤ -μ * deriv v x / (σ ^ 2 * deriv (deriv v) x)}.Nonempty :=
    ⟨x₀, hx₀_pos, hrat_at_x₀.ge⟩
  have hxγ_eq : maxRetentionThreshold σ μ v = x₀ :=
    maxRetentionThreshold_eq_of hx₀_pos hrat_lt hrat_ge
  have hv_hjb : isHjbSolution δ σ μ η γ v := by
    rw [p1 hσ hη hημ.le hγ.1 hv_c2 hv_cont.continuousOn hv_mono.monotoneOn hv_conc2 hv_ratio
      hxγ_ne hbγ_ne, hxγ_eq, hbγ_eq]; exact hv_nlpds
  exact ⟨hx₀_pos, hv_hjb, hv_nlpds, hv_c2, hv_cont.continuousOn, hv_mono, hv_conc2, hv_ratio,
    hxγ_eq, hbγ_eq, hxγ_ne, hbγ_ne⟩

/-- **Proposition 3.14.(i) (`T3_mid`, lines 768–772)**: For `\eta < \mu < 2\eta` and
`\gamma \in (\gamma_2, \gamma_1)`, `lowMarginLowGammaSol δ σ μ η γ (lowMarginBarrierLow δ σ μ η γ)`
satisfies `0 < b_\gamma < x_\gamma`, solves both the HJB equation and the NLPDS with
`b_\gamma = lowMarginBarrierLow δ σ μ η γ` (`\eqref{b_3}`) and
`x_\gamma = lowMarginRetentionLow δ σ μ η γ` (`\eqref{bar_x_1}`), and is `C^2`, strictly
increasing, and strictly concave with decreasing `v' / v''` on `(0, \infty)`. -/
theorem T3_mid {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hημ : η < μ)
    (hμ2η : μ < 2 * η) (hγ : γ ∈ Set.Ioo (gamma2Threshold δ σ μ η) (gamma1Threshold δ σ μ η)) :
    let bγ := lowMarginBarrierLow δ σ μ η γ
    let xγ := lowMarginRetentionLow δ σ μ η γ
    let v := lowMarginLowGammaSol δ σ μ η γ bγ
    0 < bγ ∧ bγ < xγ ∧ isHjbSolution δ σ μ η γ v ∧ isNlpdsSolution δ σ μ η γ v xγ bγ ∧
      ContDiffOn ℝ 2 v (Set.Ioi 0) ∧ ContinuousOn v (Set.Ici 0) ∧
      StrictMonoOn v (Set.Ioi 0) ∧ (∀ x > 0, deriv (deriv v) x < 0) ∧
      AntitoneOn (fun x ↦ deriv v x / deriv (deriv v) x) (Set.Ioi 0) ∧
      maxRetentionThreshold σ μ v = xγ ∧ dividendBarrierThreshold v = bγ ∧
      {x : ℝ | 0 < x ∧ 1 ≤ -μ * deriv v x / (σ ^ 2 * deriv (deriv v) x)}.Nonempty ∧
      {x : ℝ | 0 < x ∧ deriv v x < 1}.Nonempty := by
  dsimp only; have hμ := hη.trans hημ
  obtain ⟨hγ₂_mem, _, _, _, hrem⟩ := rem3_13 hδ hσ hη hημ hμ2η
  have hγ_pos : 0 < γ := hγ₂_mem.1.trans hγ.1
  have hE12 : holdsE12 δ σ μ η γ := (hrem γ hγ).1
  have hα_gt1 := one_lt_alphaGamma_of_lt_gamma1Threshold hδ hσ hη hημ hμ2η hγ_pos hγ.2
  have hbγ_pos : 0 < lowMarginBarrierLow δ σ μ η γ := by
    rw [lowMarginBarrierLow_apply]
    exact (lowMarginZeroGammaM_pos_and_lowMarginBMax_pos hδ hσ hη hημ hμ2η hγ_pos hE12).2
  set bγ := lowMarginBarrierLow δ σ μ η γ; set xγ := lowMarginRetentionLow δ σ μ η γ
  set v := lowMarginLowGammaSol δ σ μ η γ bγ
  have hb_mem : bγ ∈ Set.Ioc 0 (lowMarginBMax δ σ μ η γ) :=
    ⟨hbγ_pos, (lowMarginBarrierLow_apply δ σ μ η γ).le⟩
  obtain ⟨_, _, hM₂_zero, _, _, _, _, _, _⟩ :=
    lowMarginM2_spec hδ hσ hη hημ hμ2η hγ_pos hα_gt1.le hE12 hb_mem
  have hM₂_eq : lowMarginM2 δ σ μ η γ bγ = 0 :=
    hM₂_zero.mpr (lowMarginBarrierLow_apply δ σ μ η γ)
  have hxb_eq : lowMarginXB δ σ μ η γ bγ = xγ := by
    dsimp only [xγ]; rw [lowMarginXB_apply, hM₂_eq, lowMarginRetentionLow_apply]
  have hβ0 : Real.exp (-(0 : ℝ)) < alphaGamma δ σ μ η γ := by simpa using hα_gt1
  have hb_lt_xγ : bγ < xγ := by
    dsimp only [xγ]; rw [lowMarginRetentionLow_apply]
    exact lt_add_of_pos_left bγ (strictMonoOn_fBarFunc hδ hσ hη hημ hμ2η hγ_pos 0 hβ0).2
  obtain ⟨hv_c2, hv_cont_Ici, hv_mono, hv_nlpds⟩ :=
    pr3 hδ hσ hη hημ hμ2η hγ_pos hγ.2 hE12 hb_mem
  rw [hxb_eq] at hv_nlpds
  obtain ⟨_, _, hdv, _⟩ :=
    lowMarginLowGammaSol_smooth_and_derivs hδ hσ hη hημ hμ2η hγ_pos hγ.2 hE12 hb_mem
  obtain ⟨hv_conc2, _, _, hv_ratio, hrat_lt, hrat_at_xb, _, _⟩ :=
    rem_equ11_2 hδ hσ hη hημ hμ2η hγ_pos hγ.2 hE12 hb_mem
  rw [hxb_eq] at hrat_lt hrat_at_xb
  have hxγ_pos : 0 < xγ := hbγ_pos.trans hb_lt_xγ
  have hrat_ge : ∀ x ≥ xγ, 1 ≤ -μ * deriv v x / (σ ^ 2 * deriv (deriv v) x) := by
    intro x hx
    have hneg : -μ / σ ^ 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ.le) (sq_nonneg σ)
    have hmul := mul_le_mul_of_nonpos_left (hv_ratio hxγ_pos (hxγ_pos.trans_le hx) hx) hneg
    linarith [show (-μ / σ ^ 2) * (deriv v xγ / deriv (deriv v) xγ) = 1 by rw [← hrat_at_xb]; ring,
      show (-μ / σ ^ 2) * (deriv v x / deriv (deriv v) x) =
        -μ * deriv v x / (σ ^ 2 * deriv (deriv v) x) by ring]
  have hxγ_ne : {x : ℝ | 0 < x ∧ 1 ≤ -μ * deriv v x / (σ ^ 2 * deriv (deriv v) x)}.Nonempty :=
    ⟨xγ, hxγ_pos, hrat_at_xb.ge⟩
  have hxγ_eq : maxRetentionThreshold σ μ v = xγ :=
    maxRetentionThreshold_eq_of hxγ_pos hrat_lt hrat_ge
  have hdv_bγ : deriv v bγ = 1 := by
    rw [hdv bγ hbγ_pos, ite_eq_right (lt_irrefl bγ), ite_eq_left (hxb_eq ▸ hb_lt_xγ), hM₂_eq,
      sub_self, fBarInv_zero hδ hσ hη hημ hμ2η hγ_pos hβ0, neg_zero, Real.exp_zero, div_one]
  have hdv_anti : StrictAntiOn (deriv v) (Set.Ioi 0) :=
    strictAntiOn_of_deriv_neg (convex_Ioi 0) (continuousOn_deriv_Ioi_of_c2 hv_c2)
      fun x hx ↦ hv_conc2 x (by rwa [interior_Ioi] at hx)
  have hbγ_ne : {x : ℝ | 0 < x ∧ deriv v x < 1}.Nonempty :=
    ⟨bγ + 1, hbγ_pos.trans (lt_add_one bγ),
      by linarith [hdv_anti hbγ_pos (hbγ_pos.trans (lt_add_one bγ)) (lt_add_one bγ), hdv_bγ]⟩
  have hbγ_eq : dividendBarrierThreshold v = bγ := dividendBarrierThreshold_eq_of hbγ_pos
    (fun x hx ↦ by linarith [hdv_anti hx.1 hbγ_pos hx.2, hdv_bγ]) hdv_bγ
    (fun x hx ↦ by linarith [hdv_anti hbγ_pos (hbγ_pos.trans hx) hx, hdv_bγ])
  have hv_hjb : isHjbSolution δ σ μ η γ v := by
    rw [p1 hσ hη hημ.le hγ_pos hv_c2 hv_cont_Ici hv_mono.monotoneOn hv_conc2 hv_ratio
      hxγ_ne hbγ_ne, hxγ_eq, hbγ_eq]; exact hv_nlpds
  exact ⟨hbγ_pos, hb_lt_xγ, hv_hjb, hv_nlpds, hv_c2, hv_cont_Ici, hv_mono, hv_conc2, hv_ratio,
    hxγ_eq, hbγ_eq, hxγ_ne, hbγ_ne⟩

/-- **Proposition 3.14.(ii) (`T3_low`, lines 773–777 & 1615)**: For `\eta < \mu < 2\eta` and
`\gamma \in (0, \gamma_2]`, `lowMarginZeroBarrierSol δ σ μ η γ` satisfies `0 < x_\gamma`,
solves both the HJB equation and the NLPDS with `b_\gamma = 0` and
`x_\gamma = lowMarginZeroBarrierXB δ σ μ η γ` (`\eqref{bar_x_2}`), and is `C^2`, strictly
increasing, and strictly concave with decreasing `v' / v''` on `(0, \infty)`. -/
theorem T3_low {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hημ : η < μ)
    (hμ2η : μ < 2 * η) (hγ : γ ∈ Set.Ioc 0 (gamma2Threshold δ σ μ η)) :
    let x₀ := lowMarginZeroBarrierXB δ σ μ η γ
    let v := lowMarginZeroBarrierSol δ σ μ η γ
    0 < x₀ ∧ isHjbSolution δ σ μ η γ v ∧ isNlpdsSolution δ σ μ η γ v x₀ 0 ∧
      ContDiffOn ℝ 2 v (Set.Ioi 0) ∧ ContinuousOn v (Set.Ici 0) ∧
      StrictMonoOn v (Set.Ioi 0) ∧ (∀ x > 0, deriv (deriv v) x < 0) ∧
      AntitoneOn (fun x ↦ deriv v x / deriv (deriv v) x) (Set.Ioi 0) ∧
      maxRetentionThreshold σ μ v = x₀ ∧ dividendBarrierThreshold v = 0 ∧
      {x : ℝ | 0 < x ∧ 1 ≤ -μ * deriv v x / (σ ^ 2 * deriv (deriv v) x)}.Nonempty ∧
      {x : ℝ | 0 < x ∧ deriv v x < 1}.Nonempty :=
  lowMarginZeroBarrierSol_props hδ hσ hη hημ hμ2η hγ

/-- **Unified Proposition 3.14 (`T3`)**: Complete low-intensity solution characterization across
`\gamma \in (0, \gamma_1)` for `\eta < \mu < 2\eta`, combining the zero-barrier branch
`\gamma \in (0, \gamma_2]` (`T3_low`) and positive-barrier branch `\gamma \in (\gamma_2, \gamma_1)`
(`T3_mid`). -/
theorem T3 {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hημ : η < μ)
    (hμ2η : μ < 2 * η) (hγ : γ ∈ Set.Ioo 0 (gamma1Threshold δ σ μ η)) :
    let γ₂ := gamma2Threshold δ σ μ η
    let v := if γ ≤ γ₂ then lowMarginZeroBarrierSol δ σ μ η γ
      else lowMarginLowGammaSol δ σ μ η γ (lowMarginBarrierLow δ σ μ η γ)
    let xγ := if γ ≤ γ₂ then lowMarginZeroBarrierXB δ σ μ η γ
      else lowMarginRetentionLow δ σ μ η γ
    let bγ := if γ ≤ γ₂ then (0 : ℝ) else lowMarginBarrierLow δ σ μ η γ
    0 ≤ bγ ∧ bγ < xγ ∧ (γ ≤ γ₂ → bγ = 0) ∧ (γ₂ < γ → 0 < bγ) ∧
      isHjbSolution δ σ μ η γ v ∧ isNlpdsSolution δ σ μ η γ v xγ bγ ∧
      ContDiffOn ℝ 2 v (Set.Ioi 0) ∧ ContinuousOn v (Set.Ici 0) ∧
      StrictMonoOn v (Set.Ioi 0) ∧ (∀ x > 0, deriv (deriv v) x < 0) ∧
      AntitoneOn (fun x ↦ deriv v x / deriv (deriv v) x) (Set.Ioi 0) ∧
      maxRetentionThreshold σ μ v = xγ ∧ dividendBarrierThreshold v = bγ ∧
      {x : ℝ | 0 < x ∧ 1 ≤ -μ * deriv v x / (σ ^ 2 * deriv (deriv v) x)}.Nonempty ∧
      {x : ℝ | 0 < x ∧ deriv v x < 1}.Nonempty := by
  dsimp only
  by_cases hle : γ ≤ gamma2Threshold δ σ μ η
  · rw [ite_eq_left hle, ite_eq_left hle, ite_eq_left hle]
    obtain ⟨hx₀, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
      T3_low hδ hσ hη hημ hμ2η ⟨hγ.1, hle⟩
    exact ⟨le_rfl, hx₀, fun _ ↦ rfl, fun hgt ↦ (hle.not_gt hgt).elim,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  · have hlt : gamma2Threshold δ σ μ η < γ := lt_of_not_ge hle
    rw [ite_eq_right hle, ite_eq_right hle, ite_eq_right hle]
    obtain ⟨hbγ, hbx, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
      T3_mid hδ hσ hη hημ hμ2η ⟨hlt, hγ.2⟩
    exact ⟨hbγ.le, hbx, fun h ↦ (hle h).elim, fun _ ↦ hbγ,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

/-! ### Part 3: Formalized Source Discrepancy Counterexamples -/

/-- **Erratum 1 (`\eqref{c8.1}`, line 760)**: For every `\eta < \mu < 2\eta` and
`\gamma \in (0, \gamma_2)`, replacing `-M_\gamma` by `M_\gamma` in `c_{3,3}` strictly increases
the coefficient (`c_{3,3}(-M_\gamma) < c_{3,3}(M_\gamma)`) and makes the literally printed
solution `lowMarginZeroBarrierSolPrinted` satisfy
`\lim_{x \downarrow 0} v_{\gamma, 0}^{\mathrm{printed}}(x) = L > 0`, violating `v(0) = 0`. -/
theorem erratum_c8_1_sign_error {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) (hγ : γ ∈ Set.Ioo 0 (gamma2Threshold δ σ μ η)) :
    let Mγ := lowMarginZeroBarrierM δ σ μ η γ
    let L := (1 / (Real.exp Mγ * (δ + γ))) *
      (reinsuranceGammaPdf δ σ μ γ (Real.exp Mγ) * Real.exp Mγ / etaBar σ μ *
        c33Coeff δ σ μ η γ Mγ - (μ - η))
    c33Coeff δ σ μ η γ (-Mγ) < c33Coeff δ σ μ η γ Mγ ∧ 0 < L ∧
      Tendsto (lowMarginZeroBarrierSolPrinted δ σ μ η γ) (𝓝[>] 0) (𝓝 L) := by
  dsimp only; have hμ := hη.trans hημ; have hηb := etaBar_pos hσ hμ
  have hsub : 0 < μ - η := sub_pos.mpr hημ
  obtain ⟨hγ₂_mem, _, _, _, _⟩ := rem3_13 hδ hσ hη hημ hμ2η
  have hγ_mem : γ ∈ Set.Ioc 0 (gamma2Threshold δ σ μ η) := ⟨hγ.1, hγ.2.le⟩
  obtain ⟨_, hα_gt1, hMγ_mem, hβ, hx₀_pos⟩ := zeroBarrier_setup hδ hσ hη hημ hμ2η hγ_mem
  obtain ⟨_, hMγ_pos_iff, _, _, _, _⟩ := lowMarginZeroBarrierM_spec hδ hσ hη hημ hμ2η hγ_mem
  set Mγ := lowMarginZeroBarrierM δ σ μ η γ; set x₀ := lowMarginZeroBarrierXB δ σ μ η γ
  have hMγ_pos : 0 < Mγ := hMγ_pos_iff.mpr hγ.2
  have hα_pos : 0 < alphaGamma δ σ μ η γ := zero_lt_one.trans hα_gt1
  have hγ_mul_α : γ * alphaGamma δ σ μ η γ < δ + γ := by
    rw [alphaGamma_eq hδ hσ hη.le]
    have hS := add_pos_of_pos_of_nonneg hη (Real.sqrt_nonneg (η ^ 2 + 2 * σ ^ 2 * (δ + γ)))
    have hlt := mul_lt_mul_of_pos_left (sub_lt_self 1 (div_pos hμ hS)) (add_pos hγ.1 hδ)
    calc γ * (((γ + δ) / γ) * (1 - μ / (η + Real.sqrt (η ^ 2 + 2 * σ ^ 2 * (δ + γ)))))
        = (γ + δ) * (1 - μ / (η + Real.sqrt (η ^ 2 + 2 * σ ^ 2 * (δ + γ)))) := by
            field_simp [hγ.1.ne']
      _ < δ + γ := by linarith
  have hα_ub : alphaGamma δ σ μ η γ < (etaBar σ μ * (δ + γ) + 1) / (γ * etaBar σ μ) := by
    rw [lt_div_iff₀ (mul_pos hγ.1 hηb)]
    linarith [mul_lt_mul_of_pos_right hγ_mul_α hηb]
  have hexp_lt : Real.exp (-Mγ) < Real.exp Mγ := Real.exp_lt_exp.mpr (by linarith)
  have hexp_M_lt_α : Real.exp Mγ < alphaGamma δ σ μ η γ := by
    rw [← Real.exp_log hα_pos]; exact Real.exp_lt_exp.mpr hMγ_mem.2
  have hz1 : Real.exp (-Mγ) ∈ Set.Ioc 0 ((etaBar σ μ * (δ + γ) + 1) / (γ * etaBar σ μ)) :=
    ⟨Real.exp_pos (-Mγ), (hexp_lt.trans (hexp_M_lt_α.trans hα_ub)).le⟩
  have hz2 : Real.exp Mγ ∈ Set.Ioc 0 ((etaBar σ μ * (δ + γ) + 1) / (γ * etaBar σ μ)) :=
    ⟨Real.exp_pos Mγ, (hexp_M_lt_α.trans hα_ub).le⟩
  have hmul_lt := strictMonoOn_mul_reinsuranceGammaPdf hδ hσ hμ hγ.1 hz1 hz2 hexp_lt
  have hden_pos1 : 0 < Real.exp (-Mγ) * reinsuranceGammaPdf δ σ μ γ (Real.exp (-Mγ)) :=
    mul_pos (Real.exp_pos (-Mγ)) (reinsuranceGammaPdf_pos hδ hσ hμ hγ.1 (Real.exp_pos (-Mγ)))
  have hden_pos2 : 0 < Real.exp Mγ * reinsuranceGammaPdf δ σ μ γ (Real.exp Mγ) :=
    mul_pos (Real.exp_pos Mγ) (reinsuranceGammaPdf_pos hδ hσ hμ hγ.1 (Real.exp_pos Mγ))
  have hc33_lt : c33Coeff δ σ μ η γ (-Mγ) < c33Coeff δ σ μ η γ Mγ := by
    rw [c33Coeff_apply, neg_neg, c33Coeff_apply]
    exact div_lt_div_of_pos_left (mul_pos hηb hsub) hden_pos1 hmul_lt
  set L := (1 / (Real.exp Mγ * (δ + γ))) *
    (reinsuranceGammaPdf δ σ μ γ (Real.exp Mγ) * Real.exp Mγ / etaBar σ μ *
      c33Coeff δ σ μ η γ Mγ - (μ - η))
  have hL_pos : 0 < L := by
    have hpdf_M := reinsuranceGammaPdf_pos hδ hσ hμ hγ.1 (Real.exp_pos Mγ)
    have hzero : reinsuranceGammaPdf δ σ μ γ (Real.exp Mγ) * Real.exp Mγ / etaBar σ μ *
        c33Coeff δ σ μ η γ (-Mγ) - (μ - η) = 0 := by
      rw [c33Coeff_apply, neg_neg]; field_simp [hηb.ne', hpdf_M.ne', Real.exp_ne_zero Mγ]; ring
    have hpos_br : 0 < reinsuranceGammaPdf δ σ μ γ (Real.exp Mγ) * Real.exp Mγ / etaBar σ μ *
        c33Coeff δ σ μ η γ Mγ - (μ - η) := by
      have hmul := mul_lt_mul_of_pos_left hc33_lt
        (div_pos (mul_pos hpdf_M (Real.exp_pos Mγ)) hηb)
      linarith
    exact mul_pos (one_div_pos.mpr (mul_pos (Real.exp_pos Mγ) (add_pos hδ hγ.1))) hpos_br
  have hx₀_eq : x₀ = fBarFunc δ σ μ η γ (-Mγ) (alphaGamma δ σ μ η γ) :=
    lowMarginZeroBarrierXB_apply δ σ μ η γ
  let P : ℝ → ℝ := fun x ↦
    let y := fBarInv δ σ μ η γ (-Mγ) x
    (1 / (y * (δ + γ))) * (reinsuranceGammaPdf δ σ μ γ y * y / etaBar σ μ *
      (c33Coeff δ σ μ η γ Mγ - etaBar σ μ * (μ - η) * lowMarginHFunc δ σ μ γ (-Mγ) y) -
      (μ - η)) + (γ / (δ + γ)) * x
  have hP_cont : ContinuousOn P (Set.Icc 0 x₀) := by
    have hy_cont : ContinuousOn (fun x ↦ fBarInv δ σ μ η γ (-Mγ) x) (Set.Icc 0 x₀) := by
      rw [hx₀_eq]; exact continuousOn_fBarInv hδ hσ hη hημ hμ2η hγ.1 hβ
    have hy_pos : ∀ x ∈ Set.Icc 0 x₀, fBarInv δ σ μ η γ (-Mγ) x ∈ Set.Ioi 0 := fun x hx ↦
      (Real.exp_pos Mγ).trans_le (by
        simpa using (fBarInv_spec hδ hσ hη hημ hγ.1 hβ ⟨hx.1, hx₀_eq ▸ hx.2⟩).1.1)
    have hg_cont := (continuousOn_reinsuranceGammaPdf δ σ μ γ).comp hy_cont hy_pos
    have hH0 : ContinuousOn (lowMarginHFunc δ σ μ γ (-Mγ)) (Set.Ioi 0) := fun y hy ↦
      (hasDerivAt_lowMarginHFunc hδ hσ hμ hγ.1 (-Mγ) hy).continuousAt.continuousWithinAt
    have hH_cont := hH0.comp hy_cont hy_pos
    refine ContinuousOn.add ?_ (by fun_prop)
    refine (continuousOn_const.div (hy_cont.mul continuousOn_const) fun x hx ↦
      mul_ne_zero (hy_pos x hx).ne' (add_pos hδ hγ.1).ne').mul ?_
    exact (((hg_cont.mul hy_cont).div_const _).mul (continuousOn_const.sub
      (continuousOn_const.mul hH_cont))).sub continuousOn_const
  have hP0 : P 0 = L := by
    dsimp only [P]
    rw [fBarInv_zero hδ hσ hη hημ hμ2η hγ.1 hβ, lowMarginHFunc_self, neg_neg, mul_zero, sub_zero,
      mul_zero, add_zero]
  have hP_tend : Tendsto P (𝓝[>] 0) (𝓝 L) := by
    rw [← hP0]
    have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Set.Icc 0 x₀] 0 :=
      nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT hx₀_pos)
        Set.Ioo_subset_Icc_self)
    exact (hP_cont 0 ⟨le_rfl, hx₀_pos.le⟩).tendsto.mono_left hle
  have hev : P =ᶠ[𝓝[>] 0] lowMarginZeroBarrierSolPrinted δ σ μ η γ := by
    filter_upwards [Ioo_mem_nhdsGT hx₀_pos] with x hx
    rw [lowMarginZeroBarrierSolPrinted_apply, ite_eq_right (not_le_of_gt hx.1), ite_eq_left hx.2]
  exact ⟨hc33_lt, hL_pos, hP_tend.congr' hev⟩

/-- Concrete Table 1 Row 2 instantiation (`\delta = 3/2`, `\sigma = 3/10`, `\mu = 4/5`,
`\eta = 1/2`, `\gamma = \gamma_2 / 2`) of `erratum_c8_1_sign_error`. -/
theorem erratum_c8_1_sign_error_table1_row2 :
    let δ : ℝ := 3 / 2; let σ : ℝ := 3 / 10; let μ : ℝ := 4 / 5; let η : ℝ := 1 / 2
    let γ : ℝ := gamma2Threshold δ σ μ η / 2
    let Mγ := lowMarginZeroBarrierM δ σ μ η γ
    c33Coeff δ σ μ η γ (-Mγ) < c33Coeff δ σ μ η γ Mγ ∧
      ∃ L > 0, Tendsto (lowMarginZeroBarrierSolPrinted δ σ μ η γ) (𝓝[>] 0) (𝓝 L) := by
  dsimp only
  have hδ : (0 : ℝ) < 3 / 2 := by norm_num
  have hσ : (0 : ℝ) < 3 / 10 := by norm_num
  have hη : (0 : ℝ) < 1 / 2 := by norm_num
  have hημ : (1 / 2 : ℝ) < 4 / 5 := by norm_num
  have hμ2η : (4 / 5 : ℝ) < 2 * (1 / 2) := by norm_num
  have hγ2 := (rem3_13 hδ hσ hη hημ hμ2η).1.1
  have hγ : gamma2Threshold (3 / 2) (3 / 10) (4 / 5) (1 / 2) / 2 ∈
      Set.Ioo 0 (gamma2Threshold (3 / 2) (3 / 10) (4 / 5) (1 / 2)) :=
    ⟨half_pos hγ2, half_lt_self hγ2⟩
  obtain ⟨hc, hL, ht⟩ := erratum_c8_1_sign_error hδ hσ hη hημ hμ2η hγ
  exact ⟨hc, _, hL, ht⟩

/-- **Erratum 2 (line 787)**: For every `\eta < \mu < 2\eta` and `\gamma \in (0, \gamma_2)`,
`\bar{f}_{-M_\gamma}(\alpha_\gamma) < \bar{f}_0(\alpha_\gamma)`, refuting the claim at line 787
that `x_\gamma = \bar{f}_0(\alpha_\gamma)` on `(0, \gamma_2)`. -/
theorem erratum_x_gamma_fBar_zero_lt {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) (hγ : γ ∈ Set.Ioo 0 (gamma2Threshold δ σ μ η)) :
    fBarFunc δ σ μ η γ (-lowMarginZeroBarrierM δ σ μ η γ) (alphaGamma δ σ μ η γ) <
      fBarFunc δ σ μ η γ 0 (alphaGamma δ σ μ η γ) := by
  have hμ := hη.trans hημ
  have hγ_mem : γ ∈ Set.Ioc 0 (gamma2Threshold δ σ μ η) := ⟨hγ.1, hγ.2.le⟩
  obtain ⟨_, hα_gt1, hMγ_mem, _, _⟩ := zeroBarrier_setup hδ hσ hη hημ hμ2η hγ_mem
  obtain ⟨_, hMγ_pos_iff, _, _, _, _⟩ := lowMarginZeroBarrierM_spec hδ hσ hη hημ hμ2η hγ_mem
  set Mγ := lowMarginZeroBarrierM δ σ μ η γ; set α := alphaGamma δ σ μ η γ
  have hMγ_pos : 0 < Mγ := hMγ_pos_iff.mpr hγ.2
  have hα_pos : 0 < α := zero_lt_one.trans hα_gt1
  let K : ℝ → ℝ := fun z ↦ reinsuranceGammaPdf δ σ μ γ z *
    (σ ^ 2 / (μ * α * reinsuranceGammaPdf δ σ μ γ α) +
      etaBar σ μ * (μ - η) * ∫ y in z..α, 1 / (y ^ 2 * reinsuranceGammaPdf δ σ μ γ y))
  have hderiv_K : ∀ β : ℝ, ∀ z ∈ Set.Ioi 0, HasDerivAt (fBarFunc δ σ μ η γ β) (K z) z := by
    intro β z hz
    have hc : ContinuousOn (fun y : ℝ ↦ 1 / (y ^ 2 * reinsuranceGammaPdf δ σ μ γ y)) (Set.Ioi 0) :=
      continuousOn_const.div ((continuousOn_pow 2).mul (continuousOn_reinsuranceGammaPdf δ σ μ γ))
        fun y hy ↦ mul_ne_zero (pow_ne_zero 2 (Set.mem_Ioi.mp hy).ne')
          (reinsuranceGammaPdf_pos hδ hσ hμ hγ.1 hy).ne'
    have hsub_int : lowMarginHFunc δ σ μ γ β α - lowMarginHFunc δ σ μ γ β z =
        ∫ y in z..α, 1 / (y ^ 2 * reinsuranceGammaPdf δ σ μ γ y) := by
      rw [lowMarginHFunc_apply, lowMarginHFunc_apply]
      have hI1 : IntervalIntegrable (fun y : ℝ ↦ 1 / (y ^ 2 * reinsuranceGammaPdf δ σ μ γ y))
          volume (Real.exp (-β)) z :=
        (hc.mono (show Set.uIcc (Real.exp (-β)) z ⊆ Set.Ioi 0 from fun _ hy ↦
          lt_of_lt_of_le (lt_min (Real.exp_pos (-β)) hz) hy.1)).intervalIntegrable
      have hI2 : IntervalIntegrable (fun y : ℝ ↦ 1 / (y ^ 2 * reinsuranceGammaPdf δ σ μ γ y))
          volume z α :=
        (hc.mono (show Set.uIcc z α ⊆ Set.Ioi 0 from fun _ hy ↦
          lt_of_lt_of_le (lt_min hz hα_pos) hy.1)).intervalIntegrable
      rw [← intervalIntegral.integral_add_adjacent_intervals hI1 hI2, add_sub_cancel_left]
    refine (hasDerivAt_fBarFunc (η := η) hδ hσ hμ hγ.1 β hz).congr_deriv ?_
    dsimp only [K]; rw [← hsub_int, c31Coeff_apply]; ring
  let D : ℝ → ℝ := fun z ↦ fBarFunc δ σ μ η γ 0 z - fBarFunc δ σ μ η γ (-Mγ) z
  have hD_deriv : ∀ z ∈ Set.Ioi 0, HasDerivAt D 0 z := fun z hz ↦
    ((hderiv_K 0 z hz).sub (hderiv_K (-Mγ) z hz)).congr_deriv (sub_self _)
  have hD_const : D α = D (Real.exp Mγ) := (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero
    (fun z hz ↦ (hD_deriv z hz).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ by
      rw [((hD_deriv z hz).hasFDerivAt.hasFDerivWithinAt).fderivWithin
        (isOpen_Ioi.uniqueDiffWithinAt hz)]
      simp)
    hα_pos (Real.exp_pos Mγ)
  have hD_exp : D (Real.exp Mγ) = fBarFunc δ σ μ η γ 0 (Real.exp Mγ) := by
    dsimp only [D]
    have hself := fBarFunc_self δ σ μ η γ (-Mγ)
    rw [neg_neg] at hself; rw [hself, sub_zero]
  have hβ0 : Real.exp (-(0 : ℝ)) < α := by simpa using hα_gt1
  have hmono := (strictMonoOn_fBarFunc hδ hσ hη hημ hμ2η hγ.1 0 hβ0).1
  have hexp1 : (1 : ℝ) < Real.exp Mγ := Real.one_lt_exp_iff.mpr hMγ_pos
  have hexpα : Real.exp Mγ ≤ α := by
    rw [← Real.exp_log hα_pos]; exact Real.exp_le_exp.mpr hMγ_mem.2.le
  have hpos : 0 < fBarFunc δ σ μ η γ 0 (Real.exp Mγ) := by
    have hself0 := fBarFunc_self δ σ μ η γ 0
    rw [neg_zero, Real.exp_zero] at hself0
    calc (0 : ℝ) = fBarFunc δ σ μ η γ 0 1 := hself0.symm
      _ < fBarFunc δ σ μ η γ 0 (Real.exp Mγ) :=
          hmono ⟨by rw [neg_zero, Real.exp_zero], hα_gt1.le⟩
            ⟨by rw [neg_zero, Real.exp_zero]; exact hexp1.le, hexpα⟩ hexp1
  have hdiff : fBarFunc δ σ μ η γ 0 α - fBarFunc δ σ μ η γ (-Mγ) α =
      fBarFunc δ σ μ η γ 0 (Real.exp Mγ) := hD_const.trans hD_exp
  linarith

/-- Concrete Table 1 Row 2 instantiation (`\delta = 3/2`, `\sigma = 3/10`, `\mu = 4/5`,
`\eta = 1/2`, `\gamma = \gamma_2 / 2`) of `erratum_x_gamma_fBar_zero_lt`. -/
theorem erratum_x_gamma_fBar_zero_lt_table1_row2 :
    let δ : ℝ := 3 / 2; let σ : ℝ := 3 / 10; let μ : ℝ := 4 / 5; let η : ℝ := 1 / 2
    let γ : ℝ := gamma2Threshold δ σ μ η / 2
    fBarFunc δ σ μ η γ (-lowMarginZeroBarrierM δ σ μ η γ) (alphaGamma δ σ μ η γ) <
      fBarFunc δ σ μ η γ 0 (alphaGamma δ σ μ η γ) := by
  have hδ : (0 : ℝ) < 3 / 2 := by norm_num
  have hσ : (0 : ℝ) < 3 / 10 := by norm_num
  have hη : (0 : ℝ) < 1 / 2 := by norm_num
  have hημ : (1 / 2 : ℝ) < 4 / 5 := by norm_num
  have hμ2η : (4 / 5 : ℝ) < 2 * (1 / 2) := by norm_num
  have hγ2 := (rem3_13 hδ hσ hη hημ hμ2η).1.1
  exact erratum_x_gamma_fBar_zero_lt hδ hσ hη hημ hμ2η ⟨half_pos hγ2, half_lt_self hγ2⟩

end Papers.arxiv_2312_17131

end
