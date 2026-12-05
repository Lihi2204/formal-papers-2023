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

public import Papers.arxiv_2301_11594.AssociatedNFunction

import PaperLib.Analysis.OrliczSobolev.Duality
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# From $N$-Functions to Associated Weight Sequences

Formalization of Section 5 (`\label{fromNtoassofct}`, lines 821–968) of Gerhard Schindl,
*On Orlicz classes defined in terms of associated weight functions* (`arXiv:2301.11594`,
`Orlicz.tex`).

## Main declarations

* **Weights from $N$-functions and inverses** (`\eqref{Flogweight}`, `\eqref{Flogweightinverse}`):
  `weightFromN`, `IsNFunction.isWeightFunW0_weightFromN`,
  `weightFromNInverse`, `IsWeightFunW0.weightFromNInverse_props`.
* **Legendre–Fenchel–Young conjugate** (`\eqref{LFYconjugate}`): `lfyConjPhi`,
  `lfyConjPhi_eq_nComplement`, `IsNFunction.nComplement_div_monotoneOn`,
  `IsNFunction.lfyConjPhi_phiOfWeight_weightFromN_props`,
  `IsNFunction.lfyConjPhi_nComplement`.
* **Associated weight sequence $M^F$ and two-sided weight equivalence** (`\eqref{assosequ}`,
  `\eqref{assoweightequiv}`, `\eqref{assoweightequiv1}`, `Theorem \ref{assoweightequivlemma}`,
  and converse sequence proposition): `assocWeightSeq`,
  `assocWeightSeq_eq_sSup_one_le`, `assocWeightSeq_eq_exp_nComplement`,
  `IsNFunction.isLCWeight_assocWeightSeq`,
  `IsNFunction.assocWeight_assocWeightSeq_bounds`,
  `IsNFunction.phiAssocWeight_assocWeightSeq_bounds`,
  `IsNFunction.orliczEquiv_weightFromN_assocWeight`,
  `assocNFunction_assocWeightSeq_bounds`,
  `assocNFunction_assocWeightSeq_equiv`,
  `assocWeightSeq_assocNFunction_equiv`.
* **Maximizer sequences, quotient sandwich, and counting comparison** (`\eqref{vfromF}`,
  `\eqref{rmucomparison}`, `\eqref{Fcounting}`, `Proposition \ref{assoseququotientcomparion}`,
  `\eqref{Gvequation}`, `Theorem \ref{assoseququotientcomparioncor}`):
  `weightFromNInvVal`, `IsWeightFromNMaxPoint`,
  `IsNFunction.exists_isWeightFromNMaxPoint`,
  `weightFromNMaxPoint_le_weightQuot_le`, `countingFromN`,
  `stdMaxPointSeq`, `countingFromN_sandwich`,
  `tendsto_quotCount_div_countingFromN_one`, `phiFromN`,
  `not_isNFunction_phiFromN`, `phiFromN_assocWeight_bounds`,
  `phiFromN_equiv_chain`.

## Source correspondence

* `\eqref{Flogweight}`, `\eqref{Flogweightinverse}`: `weightFromN`,
  `IsNFunction.isWeightFunW0_weightFromN`, `weightFromNInverse`,
  `IsWeightFunW0.weightFromNInverse_props`.
* `\eqref{LFYconjugate}`, `\eqref{assosequ}`: `lfyConjPhi`, `lfyConjPhi_eq_nComplement`,
  `IsNFunction.lfyConjPhi_phiOfWeight_weightFromN_props`, `IsNFunction.lfyConjPhi_nComplement`,
  `assocWeightSeq`, `assocWeightSeq_eq_sSup_one_le`, `assocWeightSeq_eq_exp_nComplement`,
  `IsNFunction.isLCWeight_assocWeightSeq`.
* `\eqref{assoweightequiv}`, `\eqref{assoweightequiv1}`, `Theorem \ref{assoweightequivlemma}`,
  lines 891–895: `IsNFunction.assocWeight_assocWeightSeq_bounds`,
  `IsNFunction.phiAssocWeight_assocWeightSeq_bounds`,
  `IsNFunction.orliczEquiv_weightFromN_assocWeight`, `assocNFunction_assocWeightSeq_bounds`,
  `assocNFunction_assocWeightSeq_equiv`, `assocWeightSeq_assocNFunction_equiv`.
* `\eqref{vfromF}`, `\eqref{rmucomparison}`, `\eqref{Fcounting}`,
  `Proposition \ref{assoseququotientcomparion}`, `\eqref{Gvequation}`,
  `Theorem \ref{assoseququotientcomparioncor}`: `weightFromNInvVal`, `IsWeightFromNMaxPoint`,
  `IsNFunction.exists_isWeightFromNMaxPoint`, `stdMaxPointSeq`,
  `weightFromNMaxPoint_le_weightQuot_le`, `countingFromN`, `countingFromN_sandwich`,
  `tendsto_quotCount_div_countingFromN_one`, `phiFromN`, `not_isNFunction_phiFromN`,
  `phiFromN_assocWeight_bounds`, `phiFromN_equiv_chain`.

## Formalization Notes
None.
-/

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2301_11594

@[expose] public noncomputable section

section WeightFromN

/-- Weight function `ω_F` associated with `F : ℝ → ℝ`: `0` for `t ≤ 1` and `F (log t)` for
`t > 1`. -/
def weightFromN (F : ℝ → ℝ) (t : ℝ) : ℝ := if t ≤ 1 then 0 else F (Real.log t)
theorem weightFromN_def (F : ℝ → ℝ) :
    weightFromN F = fun t ↦ if t ≤ 1 then 0 else F (Real.log t) := rfl
theorem weightFromN_apply (F : ℝ → ℝ) (t : ℝ) :
    weightFromN F t = if t ≤ 1 then 0 else F (Real.log t) := rfl
@[simp, grind =] theorem weightFromN_of_le_one (F : ℝ → ℝ) {t : ℝ} (ht : t ≤ 1) :
    weightFromN F t = 0 := ite_eq_left_iff.mpr fun h ↦ absurd ht h
@[simp, grind =] theorem weightFromN_of_one_lt (F : ℝ → ℝ) {t : ℝ} (ht : 1 < t) :
    weightFromN F t = F (Real.log t) := ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt ht)
/-- For `t ≥ 0` and `F 0 = 0`, `weightFromN F (Real.exp t) = F t`. -/
theorem weightFromN_exp_of_nonneg {F : ℝ → ℝ} (hF0 : F 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    weightFromN F (Real.exp t) = F t := (eq_or_lt_of_le ht).elim (fun h ↦ by simp [← h, hF0])
  fun h ↦ by rw [weightFromN_of_one_lt F (Real.one_lt_exp_iff.mpr h), Real.log_exp]
/-- For `t ≥ 0` and `F 0 = 0`, `phiOfWeight (weightFromN F) t = F t`. -/
theorem phiOfWeight_weightFromN_of_nonneg {F : ℝ → ℝ} (hF0 : F 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    phiOfWeight (weightFromN F) t = F t := by
  rw [phiOfWeight_apply, weightFromN_exp_of_nonneg hF0 ht]
/-- For `t ≤ 0`, `phiOfWeight (weightFromN F) t = 0`. -/
theorem phiOfWeight_weightFromN_of_nonpos (F : ℝ → ℝ) {t : ℝ} (ht : t ≤ 0) :
    phiOfWeight (weightFromN F) t = 0 := by
  rw [phiOfWeight_apply, weightFromN_of_le_one F (Real.exp_le_one_iff.mpr ht)]
/-- Continuity of `weightFromN F` on `ℝ` whenever `F` is continuous and `F 0 = 0`. -/
theorem continuous_weightFromN {F : ℝ → ℝ} (hF_cont : Continuous F) (hF0 : F 0 = 0) :
    Continuous (weightFromN F) := by
  rw [← continuousOn_univ, show (Set.univ : Set ℝ) = Set.Iic 1 ∪ Set.Ici 1 by ext x; simp]
  refine ContinuousOn.union_of_isClosed
    (continuousOn_const.congr fun t ht ↦ weightFromN_of_le_one F ht) ?_ isClosed_Iic isClosed_Ici
  refine (hF_cont.comp_continuousOn (Real.continuousOn_log.mono fun t ht ↦
    ne_of_gt (lt_of_lt_of_le zero_lt_one ht))).congr fun t ht ↦ ?_
  exact (eq_or_lt_of_le ht).elim (fun h ↦ by simp [← h, hF0]) (weightFromN_of_one_lt F)
private lemma weightFromN_nonneg {F : ℝ → ℝ} (hF : MeasureTheory.IsNFunction F) (t : ℝ) :
    0 ≤ weightFromN F t := by rw [weightFromN_apply]; split_ifs; exacts [le_rfl, hF.nonneg _]
private lemma phiOfWeight_weightFromN_nonneg {F : ℝ → ℝ} (hF : MeasureTheory.IsNFunction F)
    (t : ℝ) : 0 ≤ phiOfWeight (weightFromN F) t := by
  rw [phiOfWeight_apply]; exact weightFromN_nonneg hF (Real.exp t)
/-- For every $N$-function `F`, `weightFromN F` belongs to the weight class `IsWeightFunW0`. -/
theorem IsNFunction.isWeightFunW0_weightFromN {F : ℝ → ℝ} (hF : MeasureTheory.IsNFunction F) :
    IsWeightFunW0 (weightFromN F) := by
  refine (isWeightFunW0_iff _).mpr ⟨(isWeightFunOmega0_iff _).mpr ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact (continuous_weightFromN hF.continuous hF.map_zero).continuousOn
  · intro a _ b _ hab; rw [weightFromN_apply, weightFromN_apply]; split_ifs with ha hb hb
    exacts [le_rfl, hF.nonneg _, absurd (hab.trans hb) ha, hF.strictMonoOn_Ici.monotoneOn
      (Real.log_nonneg (not_le.mp ha).le) (Real.log_nonneg (not_le.mp hb).le)
      (Real.log_le_log (zero_lt_one.trans (not_le.mp ha)) hab)]
  · exact fun _ ht ↦ weightFromN_of_le_one F ht.2
  · exact (hF.tendsto_atTop.comp Real.tendsto_log_atTop).congr'
      ((eventually_gt_atTop (1 : ℝ)).mono fun _ ht ↦ (weightFromN_of_one_lt F ht).symm)
  · rw [hasOmega3_iff, Asymptotics.isLittleO_iff]; intro c hc
    obtain ⟨S, hS⟩ := eventually_atTop.mp (hF.tendsto_div_atTop.eventually_ge_atTop c⁻¹)
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (max S 1),
      eventually_gt_atTop (1 : ℝ)] with t htlog ht1
    have hlog_pos : 0 < Real.log t := Real.log_pos ht1
    have h1 := mul_le_mul_of_nonneg_left
      ((le_div_iff₀ hlog_pos).mp (hS _ ((le_max_left S 1).trans htlog))) hc.le
    rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at h1
    rwa [weightFromN_of_one_lt F ht1, Real.norm_of_nonneg hlog_pos.le,
      Real.norm_of_nonneg (hF.nonneg _)]
  · rw [hasOmega4_iff]; refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]; rcases le_or_gt (a * x + b * y) 0 with hxy | hxy
    · rw [phiOfWeight_weightFromN_of_nonpos F hxy]
      exact add_nonneg (mul_nonneg ha (phiOfWeight_weightFromN_nonneg hF x))
        (mul_nonneg hb (phiOfWeight_weightFromN_nonneg hF y))
    · rw [phiOfWeight_weightFromN_of_nonneg hF.map_zero hxy.le]
      rcases le_or_gt 0 x with hx | hx <;> rcases le_or_gt 0 y with hy | hy
      · rw [phiOfWeight_weightFromN_of_nonneg hF.map_zero hx,
          phiOfWeight_weightFromN_of_nonneg hF.map_zero hy]
        exact hF.convexOn.2 (mem_univ x) (mem_univ y) ha hb hab
      · rw [phiOfWeight_weightFromN_of_nonneg hF.map_zero hx,
          phiOfWeight_weightFromN_of_nonpos F hy.le, mul_zero, add_zero]
        exact (hF.strictMonoOn_Ici.monotoneOn hxy.le (mul_nonneg ha hx) (by nlinarith)).trans
          (IsNFunction.mul_le_of_le_one hF ha (by linarith) hx)
      · rw [phiOfWeight_weightFromN_of_nonpos F hx.le,
          phiOfWeight_weightFromN_of_nonneg hF.map_zero hy, mul_zero, zero_add]
        exact (hF.strictMonoOn_Ici.monotoneOn hxy.le (mul_nonneg hb hy) (by nlinarith)).trans
          (IsNFunction.mul_le_of_le_one hF hb (by linarith) hy)
      · exfalso; nlinarith
/-- Even exponential reparametrization `F_ω(t) = φ_ω(|t|) = ω(e^{|t|})` of a weight `ω : ℝ → ℝ`. -/
def weightFromNInverse (ω : ℝ → ℝ) (t : ℝ) : ℝ := phiOfWeight ω |t|
theorem weightFromNInverse_def (ω : ℝ → ℝ) : weightFromNInverse ω = fun t ↦ phiOfWeight ω |t| := rfl
theorem weightFromNInverse_apply (ω : ℝ → ℝ) (t : ℝ) :
    weightFromNInverse ω t = phiOfWeight ω |t| := rfl
@[simp, grind =] theorem weightFromNInverse_neg (ω : ℝ → ℝ) (t : ℝ) :
    weightFromNInverse ω (-t) = weightFromNInverse ω t := by simp [weightFromNInverse_apply]
@[simp, grind =] theorem weightFromNInverse_abs (ω : ℝ → ℝ) (t : ℝ) :
    weightFromNInverse ω |t| = weightFromNInverse ω t := by simp [weightFromNInverse_apply]
/-- For `t ≥ 0`, `weightFromNInverse ω t = ω (Real.exp t)`. -/
theorem weightFromNInverse_of_nonneg (ω : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    weightFromNInverse ω t = ω (Real.exp t) := by
  rw [weightFromNInverse_apply, phiOfWeight_apply, abs_of_nonneg ht]
/-- Evenness of `weightFromNInverse ω` on `ℝ`. -/
theorem weightFromNInverse_even (ω : ℝ → ℝ) : Function.Even (weightFromNInverse ω) :=
  weightFromNInverse_neg ω
/-- Properties of `weightFromNInverse ω` for `IsWeightFunW0 ω`: even, convex on `ℝ`, continuous,
vanishes at `0`, nondecreasing on `[0, ∞)`, superlinear `F_ω t / t → +∞`, and admitting an
`OrliczEquivC`- and `OrliczEquiv`-equivalent $N$-function having `F_ω` as its principal part. -/
theorem IsWeightFunW0.weightFromNInverse_props {ω : ℝ → ℝ} (hω : IsWeightFunW0 ω) :
    Function.Even (weightFromNInverse ω) ∧ ConvexOn ℝ Set.univ (weightFromNInverse ω) ∧
      Continuous (weightFromNInverse ω) ∧ weightFromNInverse ω 0 = 0 ∧
      MonotoneOn (weightFromNInverse ω) (Set.Ici 0) ∧
      Tendsto (fun t ↦ weightFromNInverse ω t / t) atTop atTop ∧
      ∃ F : ℝ → ℝ, MeasureTheory.IsNFunction F ∧ IsPrincipalPart (weightFromNInverse ω) F ∧
        OrliczEquivC F (weightFromNInverse ω) ∧ OrliczEquiv F (weightFromNInverse ω) := by
  have h0 : weightFromNInverse ω 0 = 0 := by
    rw [weightFromNInverse_of_nonneg ω le_rfl, Real.exp_zero]
    exact hω.1.eq_zero_of_mem_Icc ⟨zero_le_one, le_rfl⟩
  have hmono : MonotoneOn (weightFromNInverse ω) (Set.Ici 0) := fun a ha b hb hab ↦ by
    rw [weightFromNInverse_of_nonneg ω ha, weightFromNInverse_of_nonneg ω hb]
    exact hω.1.monotoneOn (Real.exp_pos a).le (Real.exp_pos b).le (Real.exp_le_exp.mpr hab)
  have hconv : ConvexOn ℝ Set.univ (weightFromNInverse ω) := by
    have hg_conv : ConvexOn ℝ Set.univ (phiOfWeight ω) := (hasOmega4_iff ω).mp hω.2.2
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, weightFromNInverse_apply, phiOfWeight_apply]
    have htri : |a * x + b * y| ≤ a * |x| + b * |y| :=
      (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    exact (hω.1.monotoneOn (Real.exp_pos _).le (Real.exp_pos _).le (Real.exp_le_exp.mpr htri)).trans
      (by simpa [smul_eq_mul, phiOfWeight_apply] using
        hg_conv.2 (mem_univ |x|) (mem_univ |y|) ha hb hab)
  have hnn : ∀ t ≥ 0, 0 ≤ weightFromNInverse ω t := fun t ht ↦ by
    rw [weightFromNInverse_of_nonneg ω ht]; exact hω.1.nonneg (Real.exp_pos t).le
  have hdiv : Tendsto (fun t ↦ weightFromNInverse ω t / t) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro B; let B' : ℝ := max B 1
    have hB' : 0 < B' := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
    obtain ⟨T, hT⟩ := eventually_atTop.mp
      ((Real.tendsto_exp_atTop.eventually (((hasOmega3_iff ω).mp hω.2.1).bound
        (inv_pos.mpr hB'))).and (eventually_ge_atTop (1 : ℝ)))
    refine ⟨T, fun t ht ↦ ?_⟩
    obtain ⟨hbound, ht1⟩ := hT t ht; have ht0 : 0 ≤ t := zero_le_one.trans ht1
    rw [Real.log_exp, Real.norm_of_nonneg ht0, ← weightFromNInverse_of_nonneg ω ht0,
      Real.norm_of_nonneg (hnn t ht0)] at hbound
    have h := mul_le_mul_of_nonneg_left hbound hB'.le
    rw [← mul_assoc, mul_inv_cancel₀ hB'.ne', one_mul] at h
    exact (le_max_left B 1).trans ((le_div_iff₀ (zero_lt_one.trans_le ht1)).mpr h)
  have hconv_Ici := hconv.subset (Set.subset_univ _) (convex_Ici 0)
  obtain ⟨F, hF, hprinc, _⟩ := principalPart_exists hnn hconv_Ici hdiv
  exact ⟨weightFromNInverse_even ω, hconv, continuousOn_univ.mp (hconv.continuousOn isOpen_univ),
    h0, hmono, hdiv, ⟨F, hF, hprinc,
      (principalPart_equiv_bounds hnn hconv_Ici hdiv hF hprinc).2.2⟩⟩
end WeightFromN

section LegendreFenchelYoung

/-- Legendre–Fenchel–Young conjugate `s ↦ sSup {r | ∃ t ≥ 0, r = |s| * t - F t}` of `F : ℝ → ℝ`. -/
def lfyConjPhi (F : ℝ → ℝ) (s : ℝ) : ℝ := sSup {r : ℝ | ∃ t ≥ (0 : ℝ), r = |s| * t - F t}
theorem lfyConjPhi_def (F : ℝ → ℝ) (s : ℝ) :
    lfyConjPhi F s = sSup {r : ℝ | ∃ t ≥ (0 : ℝ), r = |s| * t - F t} := rfl
theorem lfyConjPhi_apply (F : ℝ → ℝ) (s : ℝ) :
    lfyConjPhi F s = sSup {r : ℝ | ∃ t ≥ (0 : ℝ), r = |s| * t - F t} := rfl
@[simp, grind =] theorem lfyConjPhi_neg (F : ℝ → ℝ) (s : ℝ) : lfyConjPhi F (-s) = lfyConjPhi F s :=
  by simp [lfyConjPhi_apply]
@[simp, grind =] theorem lfyConjPhi_abs (F : ℝ → ℝ) (s : ℝ) : lfyConjPhi F |s| = lfyConjPhi F s :=
  by simp [lfyConjPhi_apply]
/-- Equality between `lfyConjPhi` and `MeasureTheory.nComplement`. -/
theorem lfyConjPhi_eq_nComplement (F : ℝ → ℝ) (s : ℝ) :
    lfyConjPhi F s = MeasureTheory.nComplement F s := by
  rw [lfyConjPhi_apply, MeasureTheory.nComplement_def]; congr 1; ext r; simp [mul_comm]
/-- For an $N$-function `F`, `lfyConjPhi (phiOfWeight (weightFromN F))` coincides with
`MeasureTheory.nComplement F`. -/
theorem lfyConjPhi_phiOfWeight_weightFromN_eq {F : ℝ → ℝ} (hF : MeasureTheory.IsNFunction F)
    (s : ℝ) : lfyConjPhi (phiOfWeight (weightFromN F)) s = MeasureTheory.nComplement F s := by
  rw [← lfyConjPhi_eq_nComplement F s, lfyConjPhi_apply, lfyConjPhi_apply]; congr 1; ext r
  exact exists_congr fun t ↦ and_congr_right fun ht ↦ by
    rw [phiOfWeight_weightFromN_of_nonneg hF.map_zero ht]
/-- Properties of `phiOfWeight (weightFromN F)` for an $N$-function `F`. -/
theorem IsNFunction.phiOfWeight_weightFromN_props {F : ℝ → ℝ} (hF : MeasureTheory.IsNFunction F) :
    MonotoneOn (phiOfWeight (weightFromN F)) (Set.Ici 0) ∧
      ConvexOn ℝ Set.univ (phiOfWeight (weightFromN F)) ∧ phiOfWeight (weightFromN F) 0 = 0 ∧
      Tendsto (fun t ↦ phiOfWeight (weightFromN F) t / t) atTop atTop := by
  have hW := IsNFunction.isWeightFunW0_weightFromN hF
  refine ⟨fun a ha b _ hab ↦ ?_, (hasOmega4_iff _).mp hW.2.2,
    (phiOfWeight_weightFromN_of_nonneg hF.map_zero le_rfl).trans hF.map_zero,
    hF.tendsto_div_atTop.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦ by
      dsimp only; rw [phiOfWeight_weightFromN_of_nonneg hF.map_zero ht])⟩
  rw [phiOfWeight_weightFromN_of_nonneg hF.map_zero ha,
    phiOfWeight_weightFromN_of_nonneg hF.map_zero (ha.trans hab)]
  exact hF.strictMonoOn_Ici.monotoneOn ha (ha.trans hab) hab
/-- For an $N$-function `F`, `s ↦ nComplement F s / s` is nondecreasing on `(0, ∞)`. -/
theorem IsNFunction.nComplement_div_monotoneOn {F : ℝ → ℝ} (hF : MeasureTheory.IsNFunction F) :
    MonotoneOn (fun s ↦ MeasureTheory.nComplement F s / s) (Set.Ioi 0) := by
  have hC := hF.nComplement; have hconv := hC.convexOn.subset (Set.subset_univ _) (convex_Ici 0)
  intro s hs t _ hst; have hs0 : (0 : ℝ) < s := hs; have ht0 : (0 : ℝ) < t := lt_of_lt_of_le hs0 hst
  have hmul := convexOn_mul_le_of_le_one hconv hC.map_zero (div_nonneg hs0.le ht0.le)
    ((div_le_one ht0).mpr hst) ht0.le
  rw [div_mul_cancel₀ s ht0.ne'] at hmul
  have hmul' := mul_le_mul_of_nonneg_right hmul ht0.le
  rw [div_mul_eq_mul_div, div_mul_cancel₀ _ ht0.ne'] at hmul'
  rw [div_le_div_iff₀ hs0 ht0]; linarith
/-- Biconjugation `lfyConjPhi (MeasureTheory.nComplement F) s = F s` for any $N$-function `F`. -/
theorem IsNFunction.lfyConjPhi_nComplement {F : ℝ → ℝ} (hF : MeasureTheory.IsNFunction F)
    (s : ℝ) : lfyConjPhi (MeasureTheory.nComplement F) s = F s := by
  rw [lfyConjPhi_eq_nComplement, hF.nComplement_nComplement]
/-- Properties of `lfyConjPhi (phiOfWeight (weightFromN F))` for an $N$-function `F`: convex on `ℝ`,
vanishes at `0`, `s ↦ φ^*_{ω_F}(s) / s` is nondecreasing on `(0, ∞)` and tends to `+∞`, and
biconjugation recovers `phiOfWeight (weightFromN F)` on `[0, ∞)` and `F` globally via `nComplement`.
-/
theorem IsNFunction.lfyConjPhi_phiOfWeight_weightFromN_props {F : ℝ → ℝ}
    (hF : MeasureTheory.IsNFunction F) :
    ConvexOn ℝ Set.univ (lfyConjPhi (phiOfWeight (weightFromN F))) ∧
      lfyConjPhi (phiOfWeight (weightFromN F)) 0 = 0 ∧
      MonotoneOn (fun s ↦ lfyConjPhi (phiOfWeight (weightFromN F)) s / s) (Set.Ioi 0) ∧
      Tendsto (fun s ↦ lfyConjPhi (phiOfWeight (weightFromN F)) s / s) atTop atTop ∧
      (∀ s ≥ 0, lfyConjPhi (lfyConjPhi (phiOfWeight (weightFromN F))) s =
        phiOfWeight (weightFromN F) s) ∧
      (∀ s : ℝ, lfyConjPhi (MeasureTheory.nComplement F) s = F s) := by
  have heq : lfyConjPhi (phiOfWeight (weightFromN F)) = MeasureTheory.nComplement F :=
    funext (lfyConjPhi_phiOfWeight_weightFromN_eq hF)
  have hC := hF.nComplement
  refine ⟨heq ▸ hC.convexOn, heq ▸ hC.map_zero, heq ▸ IsNFunction.nComplement_div_monotoneOn hF,
    by simpa [heq] using hC.tendsto_div_atTop, fun s hs ↦ ?_, IsNFunction.lfyConjPhi_nComplement hF⟩
  rw [heq, IsNFunction.lfyConjPhi_nComplement hF s,
    phiOfWeight_weightFromN_of_nonneg hF.map_zero hs]
end LegendreFenchelYoung

section AssocWeightSeq

/-- Associated weight sequence `M^F_j = sSup {x | ∃ t > 0, x = t ^ j / exp (weightFromN F t)}`. -/
def assocWeightSeq (F : ℝ → ℝ) (j : ℕ) : ℝ :=
  sSup {x : ℝ | ∃ t > (0 : ℝ), x = t ^ j / Real.exp (weightFromN F t)}
theorem assocWeightSeq_def (F : ℝ → ℝ) (j : ℕ) :
    assocWeightSeq F j = sSup {x : ℝ | ∃ t > (0 : ℝ), x = t ^ j / Real.exp (weightFromN F t)} := rfl
theorem assocWeightSeq_apply (F : ℝ → ℝ) (j : ℕ) :
    assocWeightSeq F j = sSup {x : ℝ | ∃ t > (0 : ℝ), x = t ^ j / Real.exp (weightFromN F t)} := rfl
private lemma assocWeightSeq_term_le_exp_nComplement {F : ℝ → ℝ}
    (hF : MeasureTheory.IsNFunction F) (j : ℕ) {t : ℝ} (ht : 0 < t) :
    t ^ j / Real.exp (weightFromN F t) ≤ Real.exp (MeasureTheory.nComplement F j) := by
  rcases le_or_gt t 1 with ht1 | ht1
  · rw [weightFromN_of_le_one F ht1, Real.exp_zero, div_one]
    exact (pow_le_one₀ ht.le ht1).trans (Real.one_le_exp (hF.nComplement_nonneg j))
  · rw [weightFromN_of_one_lt F ht1, show t ^ j / Real.exp (F (Real.log t)) =
        Real.exp (Real.log t * (j : ℝ) - F (Real.log t)) by
      rw [Real.exp_sub, ← Real.rpow_def_of_pos ht (j : ℝ), Real.rpow_natCast]]
    have hsub := hF.sub_le_nComplement (Real.log_pos ht1).le (j : ℝ)
    rw [abs_of_nonneg (Nat.cast_nonneg j)] at hsub; exact Real.exp_le_exp.mpr hsub
private lemma bddAbove_assocWeightSeq_pos {F : ℝ → ℝ} (hF : MeasureTheory.IsNFunction F) (j : ℕ) :
    BddAbove {x : ℝ | ∃ t > (0 : ℝ), x = t ^ j / Real.exp (weightFromN F t)} :=
  ⟨Real.exp (MeasureTheory.nComplement F j),
    fun _ ⟨_, ht, hx⟩ ↦ hx ▸ assocWeightSeq_term_le_exp_nComplement hF j ht⟩
/-- Restriction to `t ≥ 1` in the supremum defining `assocWeightSeq F j` for an $N$-function `F`. -/
theorem assocWeightSeq_eq_sSup_one_le {F : ℝ → ℝ} (hF : MeasureTheory.IsNFunction F) (j : ℕ) :
    assocWeightSeq F j = sSup {x : ℝ | ∃ t ≥ (1 : ℝ), x = t ^ j / Real.exp (weightFromN F t)} := by
  have h1_pos : (1 : ℝ) ∈ {x : ℝ | ∃ t > (0 : ℝ), x = t ^ j / Real.exp (weightFromN F t)} :=
    ⟨1, zero_lt_one, by simp⟩
  have h1_one : (1 : ℝ) ∈ {x : ℝ | ∃ t ≥ (1 : ℝ), x = t ^ j / Real.exp (weightFromN F t)} :=
    ⟨1, le_rfl, by simp⟩
  have hbdd_one : BddAbove {x : ℝ | ∃ t ≥ (1 : ℝ), x = t ^ j / Real.exp (weightFromN F t)} :=
    ⟨Real.exp (MeasureTheory.nComplement F j), fun _ ⟨_, ht, hx⟩ ↦
      hx ▸ assocWeightSeq_term_le_exp_nComplement hF j (zero_lt_one.trans_le ht)⟩
  rw [assocWeightSeq_apply]
  refine le_antisymm (csSup_le ⟨1, h1_pos⟩ ?_)
    (csSup_le_csSup (bddAbove_assocWeightSeq_pos hF j) ⟨1, h1_one⟩
      fun _ ⟨t, ht, hx⟩ ↦ ⟨t, zero_lt_one.trans_le ht, hx⟩)
  rintro _ ⟨t, ht, rfl⟩; rcases le_or_gt t 1 with ht1 | ht1
  · rw [weightFromN_of_le_one F ht1, Real.exp_zero, div_one]
    exact (pow_le_one₀ ht.le ht1).trans (le_csSup hbdd_one h1_one)
  · exact le_csSup hbdd_one ⟨t, ht1.le, rfl⟩
/-- Exponential conjugate formula `assocWeightSeq F j = exp (nComplement F j)` for every
$N$-function `F` and `j : ℕ`. -/
theorem assocWeightSeq_eq_exp_nComplement {F : ℝ → ℝ} (hF : MeasureTheory.IsNFunction F) (j : ℕ) :
    assocWeightSeq F j = Real.exp (MeasureTheory.nComplement F j) := by
  have h1_mem : (1 : ℝ) ∈ {x : ℝ | ∃ t > (0 : ℝ), x = t ^ j / Real.exp (weightFromN F t)} :=
    ⟨1, zero_lt_one, by simp⟩
  rw [assocWeightSeq_apply]
  refine le_antisymm (csSup_le ⟨1, h1_mem⟩ fun _ ⟨_, ht, hx⟩ ↦
    hx ▸ assocWeightSeq_term_le_exp_nComplement hF j ht) (le_of_forall_lt fun y hy ↦ ?_)
  rcases le_or_gt y 0 with hy0 | hy0
  · exact hy0.trans_lt (zero_lt_one.trans_le (le_csSup (bddAbove_assocWeightSeq_pos hF j) h1_mem))
  · have hlog_lt : Real.log y < MeasureTheory.nComplement F j := by
      rwa [← Real.exp_log hy0, Real.exp_lt_exp] at hy
    rw [MeasureTheory.nComplement_def] at hlog_lt
    obtain ⟨_, ⟨s, hs, rfl⟩, hrs⟩ := exists_lt_of_lt_csSup
      (⟨0, 0, le_rfl, by simp [hF.map_zero]⟩ :
        {y : ℝ | ∃ t ≥ 0, y = t * |(j : ℝ)| - F t}.Nonempty) hlog_lt
    rw [abs_of_nonneg (Nat.cast_nonneg j)] at hrs
    have hexp_lt : y < Real.exp (s * (j : ℝ) - F s) := by
      rw [← Real.exp_log hy0]; exact Real.exp_lt_exp.mpr hrs
    refine hexp_lt.trans_le (le_csSup (bddAbove_assocWeightSeq_pos hF j)
      ⟨Real.exp s, Real.exp_pos s, ?_⟩)
    rw [weightFromN_exp_of_nonneg hF.map_zero hs, Real.exp_sub,
      ← Real.rpow_natCast (Real.exp s), Real.rpow_def_of_pos (Real.exp_pos s), Real.log_exp]
/-- For every $N$-function `F`, its associated weight sequence `assocWeightSeq F` satisfies
`IsLCWeight`. -/
theorem IsNFunction.isLCWeight_assocWeightSeq {F : ℝ → ℝ} (hF : MeasureTheory.IsNFunction F) :
    IsLCWeight (assocWeightSeq F) := by
  have hC := hF.nComplement; have hM := assocWeightSeq_eq_exp_nComplement hF
  rw [isLCWeight_iff_pos_logConvex_proper]
  refine ⟨fun j ↦ by rw [hM j]; exact Real.exp_pos _,
    by rw [hM 0, Nat.cast_zero, hF.nComplement_zero, Real.exp_zero],
    by rw [hM 0, hM 1, Nat.cast_zero, hF.nComplement_zero, Real.exp_zero]
       exact Real.one_le_exp (hC.nonneg _), fun k hk ↦ ?_, ?_⟩
  · rw [hM k, hM (k - 1), hM (k + 1), ← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hmid : (1 / 2 : ℝ) * ((k - 1 : ℕ) : ℝ) + (1 / 2 : ℝ) * ((k + 1 : ℕ) : ℝ) = (k : ℝ) := by
      rw [Nat.cast_sub hk, Nat.cast_one, Nat.cast_add, Nat.cast_one]; ring
    have hconv := hC.convexOn.2 (mem_univ ((k - 1 : ℕ) : ℝ)) (mem_univ ((k + 1 : ℕ) : ℝ))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul, hmid] at hconv; rw [show ((2 : ℕ) : ℝ) = 2 by norm_num]; linarith
  · refine (Real.tendsto_exp_atTop.comp
      (hC.tendsto_div_atTop.comp tendsto_natCast_atTop_atTop)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with j _
    dsimp only [Function.comp_def]
    rw [hM j, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, div_eq_mul_inv]
/-- Two-sided associated weight bounds for an $N$-function `G`:
`ω_{M^G}(t) ≤ ω_G(t) ≤ 2 ω_{M^G}(t) + C` for all `t ≥ 0`. -/
theorem IsNFunction.assocWeight_assocWeightSeq_bounds {G : ℝ → ℝ}
    (hG : MeasureTheory.IsNFunction G) :
    ∃ C ≥ (1 : ℝ), ∀ t ≥ 0,
      Ultradifferentiable.assocWeight (assocWeightSeq G) t ≤ weightFromN G t ∧
        weightFromN G t ≤ 2 * Ultradifferentiable.assocWeight (assocWeightSeq G) t + C := by
  have hM := IsNFunction.isLCWeight_assocWeightSeq hG
  have hM_eq := assocWeightSeq_eq_exp_nComplement hG
  let C₂ : ℝ := MeasureTheory.nComplement G 2
  refine ⟨max 1 C₂, le_max_left _ _, fun t ht ↦ ?_⟩
  rcases le_or_gt t 1 with ht1 | ht1
  · rw [assocWeight_eq_zero_of_le_one hM.1 ht ht1, weightFromN_of_le_one G ht1, mul_zero, zero_add]
    exact ⟨le_rfl, zero_le_one.trans (le_max_left _ _)⟩
  · have ht_pos : 0 < t := zero_lt_one.trans ht1
    set s := Real.log t; have hs_pos : 0 < s := Real.log_pos ht1
    have hlog_eq : ∀ k : ℕ,
        Real.log (t ^ k / assocWeightSeq G k) = (k : ℝ) * s - MeasureTheory.nComplement G k :=
      fun k ↦ by
        rw [Real.log_div (pow_pos ht_pos k).ne' (hM.ne_zero k), Real.log_pow, hM_eq k, Real.log_exp]
    have hlower : Ultradifferentiable.assocWeight (assocWeightSeq G) t ≤ weightFromN G t := by
      rw [weightFromN_of_one_lt G ht1, Ultradifferentiable.assocWeight_def]
      refine ciSup_le fun k ↦ ?_; rw [hlog_eq k]
      have hy := abs_mul_le_add_nComplement hG s k
      rw [abs_mul, abs_of_pos hs_pos, abs_of_nonneg (Nat.cast_nonneg k), mul_comm] at hy; linarith
    have hs_bound : s ≤ Ultradifferentiable.assocWeight (assocWeightSeq G) t + C₂ := by
      have h2 := hM.1.le_assocWeight hM.2 ht_pos 2
      rw [hlog_eq 2] at h2; norm_num at h2; dsimp only [C₂]; linarith
    refine ⟨hlower, ?_⟩
    rw [weightFromN_of_one_lt G ht1, ← congrFun hG.nComplement_nComplement s,
      MeasureTheory.nComplement_def]
    have hne : {y : ℝ | ∃ t ≥ 0, y = t * |s| - MeasureTheory.nComplement G t}.Nonempty :=
      ⟨0, 0, le_rfl, by simp [hG.nComplement.map_zero]⟩
    refine csSup_le hne fun _ ⟨u, hu, h⟩ ↦ ?_; subst h; rw [abs_of_pos hs_pos]
    let j : ℕ := Nat.floor u; have hj_le : (j : ℝ) ≤ u := Nat.floor_le hu
    have hu_lt : u < (j : ℝ) + 1 := Nat.lt_floor_add_one u
    have hGc_le := hG.nComplement.strictMonoOn_Ici.monotoneOn (Nat.cast_nonneg j) hu hj_le
    have hj_bound : (j : ℝ) * s - MeasureTheory.nComplement G j ≤
        Ultradifferentiable.assocWeight (assocWeightSeq G) t := by
      rw [← hlog_eq j]; exact hM.1.le_assocWeight hM.2 ht_pos j
    have : u * s - MeasureTheory.nComplement G u ≤
        ((j : ℝ) * s - MeasureTheory.nComplement G j) + s := by nlinarith
    linarith [le_max_right (1 : ℝ) C₂]
/-- Exponential two-sided bounds for an $N$-function `G`:
`phiAssocWeight (assocWeightSeq G) t ≤ G t ≤ 2 * phiAssocWeight (assocWeightSeq G) t + C` for all
`t ≥ 0`. -/
theorem IsNFunction.phiAssocWeight_assocWeightSeq_bounds {G : ℝ → ℝ}
    (hG : MeasureTheory.IsNFunction G) :
    ∃ C ≥ (1 : ℝ), ∀ t ≥ 0,
      phiAssocWeight (assocWeightSeq G) t ≤ G t ∧
        G t ≤ 2 * phiAssocWeight (assocWeightSeq G) t + C := by
  obtain ⟨C, hC1, hC⟩ := IsNFunction.assocWeight_assocWeightSeq_bounds hG
  refine ⟨C, hC1, fun t ht ↦ ?_⟩
  have h := hC (Real.exp t) (Real.exp_pos t).le
  rwa [← phiAssocWeight_of_nonneg (assocWeightSeq G) ht, weightFromN_exp_of_nonneg hG.map_zero ht]
    at h
/-- Asymptotic equivalence `OrliczEquiv (weightFromN G) (assocWeight (assocWeightSeq G))`. -/
theorem IsNFunction.orliczEquiv_weightFromN_assocWeight {G : ℝ → ℝ}
    (hG : MeasureTheory.IsNFunction G) :
    OrliczEquiv (weightFromN G) (Ultradifferentiable.assocWeight (assocWeightSeq G)) := by
  have hM := IsNFunction.isLCWeight_assocWeightSeq hG
  obtain ⟨C, _, hC⟩ := IsNFunction.assocWeight_assocWeightSeq_bounds hG
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp
    ((hM.1.tendsto_assocWeight_atTop hM.2).eventually_ge_atTop C)
  refine ⟨⟨1, zero_lt_one, 1, le_rfl, fun t ht ↦ by rw [one_mul]; exact (hC t (by linarith)).1⟩,
    ⟨max t₀ 1, lt_max_of_lt_right zero_lt_one, 3, by norm_num, fun t ht ↦ ?_⟩⟩
  linarith [(hC t (zero_le_one.trans ((le_max_right _ _).trans ht))).2,
    ht₀ t ((le_max_left _ _).trans ht)]
/-- Two-sided affine bounds between an $N$-function `G` and `assocNFunction (assocWeightSeq G)`:
`F_{M^G}(t) ≤ G(t) + A ≤ 2 F_{M^G}(t) + B ≤ F_{M^G}(2t) + B` for all `t ≥ 0`. -/
theorem assocNFunction_assocWeightSeq_bounds {G : ℝ → ℝ} (hG : MeasureTheory.IsNFunction G) :
    ∃ A ≥ (1 : ℝ), ∃ B ≥ (1 : ℝ), ∀ t ≥ 0,
      assocNFunction (assocWeightSeq G) t ≤ G t + A ∧
        G t + A ≤ 2 * assocNFunction (assocWeightSeq G) t + B ∧
        2 * assocNFunction (assocWeightSeq G) t + B ≤
          assocNFunction (assocWeightSeq G) (2 * t) + B := by
  have hM := IsNFunction.isLCWeight_assocWeightSeq hG; have hF := assocNFunction_isNFunction hM
  obtain ⟨C, hC1, hC⟩ := IsNFunction.phiAssocWeight_assocWeightSeq_bounds hG
  obtain ⟨⟨C₁, hC₁, D₁, hD₁, hCD⟩, _⟩ := assocNFunction_equiv_bounds hM
  refine ⟨D₁, hD₁, 2 * C₁ + C + D₁, by linarith, fun t ht ↦ ?_⟩
  have hmul : 2 * assocNFunction (assocWeightSeq G) t ≤ assocNFunction (assocWeightSeq G) (2 * t) :=
    convexOn_mul_le_mul_of_one_le (hF.convexOn.subset (subset_univ _) (convex_Ici 0))
      hF.map_zero one_le_two ht
  exact ⟨by linarith [(hCD t ht).2, (hC t ht).1],
    by linarith [(hCD t ht).1, (hC t ht).2], by linarith⟩
/-- Equivalence of an $N$-function `G` with `assocNFunction (assocWeightSeq G)` and
`phiAssocWeight (assocWeightSeq G)` under both `OrliczEquiv` and `OrliczEquivC`. -/
theorem assocNFunction_assocWeightSeq_equiv {G : ℝ → ℝ} (hG : MeasureTheory.IsNFunction G) :
    OrliczEquiv G (assocNFunction (assocWeightSeq G)) ∧
      OrliczEquiv (assocNFunction (assocWeightSeq G)) (phiAssocWeight (assocWeightSeq G)) ∧
      OrliczEquivC G (assocNFunction (assocWeightSeq G)) ∧
      OrliczEquivC (assocNFunction (assocWeightSeq G)) (phiAssocWeight (assocWeightSeq G)) := by
  have hM := IsNFunction.isLCWeight_assocWeightSeq hG
  have hF := assocNFunction_isNFunction hM
  have hb := assocNFunction_equiv_bounds hM
  obtain ⟨A, hA1, B, _, hB⟩ := assocNFunction_assocWeightSeq_bounds hG
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.mp (hG.tendsto_atTop.eventually_ge_atTop A)
  obtain ⟨t₂, ht₂⟩ := eventually_atTop.mp (hF.tendsto_atTop.eventually_ge_atTop B)
  have heqGF : OrliczEquiv G (assocNFunction (assocWeightSeq G)) :=
    ⟨⟨max t₁ 1, lt_max_of_lt_right zero_lt_one, 2, by norm_num, fun t ht ↦ by
        linarith [(hB t (zero_le_one.trans ((le_max_right _ _).trans ht))).1,
          ht₁ t ((le_max_left _ _).trans ht)]⟩,
      ⟨max t₂ 1, lt_max_of_lt_right zero_lt_one, 3, by norm_num, fun t ht ↦ by
        linarith [(hB t (zero_le_one.trans ((le_max_right _ _).trans ht))).2.1,
          ht₂ t ((le_max_left _ _).trans ht), hA1]⟩⟩
  exact ⟨heqGF, hb.2.2.2,
    orliczEquiv_imp_orliczEquivC ⟨hG.map_zero, hG.convexOn.subset (subset_univ _) (convex_Ici 0)⟩
      ⟨hF.map_zero, hF.convexOn.subset (subset_univ _) (convex_Ici 0)⟩ heqGF,
    hb.2.2.1⟩
/-- Starting from `IsLCWeight L`, `assocWeightSeq (assocNFunction L)` satisfies uniform constant-
factor bounds `A⁻¹ * L j ≤ M^{F_L}_j ≤ B * L j` for all `j : ℕ`, giving `ExpEquiv` between
`assocWeightSeq (assocNFunction L)` and `L` as well as `OrliczEquivC` and `OrliczEquiv` between
`assocNFunction L` and `assocNFunction (assocWeightSeq (assocNFunction L))`. -/
theorem assocWeightSeq_assocNFunction_equiv {L : ℕ → ℝ} (hL : IsLCWeight L) :
    (∃ A ≥ (1 : ℝ), ∃ B ≥ (1 : ℝ), ∀ j : ℕ,
        A⁻¹ * L j ≤ assocWeightSeq (assocNFunction L) j ∧
          assocWeightSeq (assocNFunction L) j ≤ B * L j) ∧
      Ultradifferentiable.ExpEquiv (assocWeightSeq (assocNFunction L)) L ∧
      OrliczEquivC (assocNFunction L) (assocNFunction (assocWeightSeq (assocNFunction L))) ∧
      OrliczEquiv (assocNFunction L) (assocNFunction (assocWeightSeq (assocNFunction L))) := by
  have hFL := assocNFunction_isNFunction hL; have hM := IsNFunction.isLCWeight_assocWeightSeq hFL
  obtain ⟨⟨C, hC1, D, hD1, hCD⟩, _⟩ := assocNFunction_equiv_bounds hL
  have hw_bounds : ∀ t > 0,
      Ultradifferentiable.assocWeight L t - C ≤ weightFromN (assocNFunction L) t ∧
        weightFromN (assocNFunction L) t ≤ Ultradifferentiable.assocWeight L t + D := fun t ht ↦ by
    rcases le_or_gt t 1 with ht1 | ht1
    · rw [assocWeight_eq_zero_of_le_one hL.1 ht.le ht1, weightFromN_of_le_one _ ht1]
      exact ⟨by linarith, by linarith⟩
    · have hs : 0 ≤ Real.log t := (Real.log_pos ht1).le; have h := hCD (Real.log t) hs
      rwa [phiAssocWeight_of_nonneg L hs, Real.exp_log ht,
        ← weightFromN_of_one_lt (assocNFunction L) ht1] at h
  let A := Real.exp D; let B := Real.exp C
  have hA1 : 1 ≤ A := Real.one_le_exp (by linarith)
  have hB1 : 1 ≤ B := Real.one_le_exp (by linarith)
  have hA_pos : 0 < A := Real.exp_pos D; have hB_pos : 0 < B := Real.exp_pos C
  have hseq : ∀ j : ℕ, A⁻¹ * L j ≤ assocWeightSeq (assocNFunction L) j ∧
      assocWeightSeq (assocNFunction L) j ≤ B * L j := fun j ↦ by
    have hbdd_M := bddAbove_assocWeightSeq_pos hFL j
    have h1_M : (1 : ℝ) ∈ {x : ℝ | ∃ t > (0 : ℝ),
        x = t ^ j / Real.exp (weightFromN (assocNFunction L) t)} := ⟨1, zero_lt_one, by simp⟩
    have h1_L : (1 : ℝ) ∈ {x : ℝ | ∃ T > (0 : ℝ),
        x = T ^ j * Real.exp (-Ultradifferentiable.assocWeight L T)} :=
      ⟨1, zero_lt_one, by simp [assocWeight_eq_zero_of_le_one hL.1 zero_le_one le_rfl]⟩
    have hL_bdd : BddAbove {x : ℝ | ∃ T > (0 : ℝ),
        x = T ^ j * Real.exp (-Ultradifferentiable.assocWeight L T)} :=
      ⟨L j, fun _ ⟨T, hT, hx⟩ ↦ hx ▸ hL.1.pow_mul_exp_neg_assocWeight_le hL.2 hT j⟩
    constructor
    · have hsup : L j ≤ A * assocWeightSeq (assocNFunction L) j := by
        rw [hL.1.weight_duality hL.2 j]; refine csSup_le ⟨1, h1_L⟩ fun _ ⟨t, ht, hx⟩ ↦ ?_
        subst hx; rw [assocWeightSeq_apply]
        refine (?_ : _ ≤ A * (t ^ j / Real.exp (weightFromN (assocNFunction L) t))).trans
          (mul_le_mul_of_nonneg_left (le_csSup hbdd_M ⟨t, ht, rfl⟩) hA_pos.le)
        rw [div_eq_mul_inv, ← Real.exp_neg, ← mul_assoc, mul_comm A (t ^ j), mul_assoc,
          ← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [(hw_bounds t ht).2]))
          (pow_nonneg ht.le j)
      have hmul := mul_le_mul_of_nonneg_left hsup (inv_pos.mpr hA_pos).le
      rwa [← mul_assoc, inv_mul_cancel₀ hA_pos.ne', one_mul] at hmul
    · rw [assocWeightSeq_apply, hL.1.weight_duality hL.2 j]
      refine csSup_le ⟨1, h1_M⟩ fun _ ⟨t, ht, hx⟩ ↦ ?_; subst hx
      refine (?_ : _ ≤ B * (t ^ j * Real.exp (-Ultradifferentiable.assocWeight L t))).trans
        (mul_le_mul_of_nonneg_left (le_csSup hL_bdd ⟨t, ht, rfl⟩) hB_pos.le)
      rw [div_eq_mul_inv, ← Real.exp_neg, ← mul_assoc, mul_comm B (t ^ j), mul_assoc,
        ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [(hw_bounds t ht).1]))
        (pow_nonneg ht.le j)
  have hexp : Ultradifferentiable.ExpEquiv (assocWeightSeq (assocNFunction L)) L :=
    (weightPreceq_and_symm_iff_expEquiv hM.pos hL.pos hM.zero_eq hL.zero_eq).mp
      ⟨(weightPreceq_iff_exists_pow hM.pos hL.pos hM.zero_eq hL.zero_eq).mpr ⟨B, hB1, fun j ↦ by
          cases j with
          | zero => simp [hM.zero_eq, hL.zero_eq]
          | succ m =>
            have hpow : B ≤ B ^ (m + 1) := by simpa using pow_le_pow_right₀ hB1 (Nat.succ_pos m)
            exact (hseq (m + 1)).2.trans (mul_le_mul_of_nonneg_right hpow (hL.pos (m + 1)).le)⟩,
        (weightPreceq_iff_exists_pow hL.pos hM.pos hL.zero_eq hM.zero_eq).mpr ⟨A, hA1, fun j ↦ by
          cases j with
          | zero => simp [hM.zero_eq, hL.zero_eq]
          | succ m =>
            have hm := mul_le_mul_of_nonneg_left (hseq (m + 1)).1 hA_pos.le
            rw [← mul_assoc, mul_inv_cancel₀ hA_pos.ne', one_mul] at hm
            have hpow : A ≤ A ^ (m + 1) := by simpa using pow_le_pow_right₀ hA1 (Nat.succ_pos m)
            exact hm.trans (mul_le_mul_of_nonneg_right hpow (hM.pos (m + 1)).le)⟩⟩
  have heq := assocNFunction_assocWeightSeq_equiv hFL
  exact ⟨⟨A, hA1, B, hB1, hseq⟩, hexp, heq.2.2.1, heq.1⟩
end AssocWeightSeq

section MaximizerAndCounting

/-- Normalized exponentially decaying weight `v_G(t) = 1` for `t < 1` and `exp (-G (log t))`
for `t ≥ 1`. -/
def weightFromNInvVal (G : ℝ → ℝ) (t : ℝ) : ℝ := if t < 1 then 1 else Real.exp (-G (Real.log t))
theorem weightFromNInvVal_def (G : ℝ → ℝ) :
    weightFromNInvVal G = fun t ↦ if t < 1 then 1 else Real.exp (-G (Real.log t)) := rfl
theorem weightFromNInvVal_apply (G : ℝ → ℝ) (t : ℝ) :
    weightFromNInvVal G t = if t < 1 then 1 else Real.exp (-G (Real.log t)) := rfl
@[simp, grind =] theorem weightFromNInvVal_of_lt_one (G : ℝ → ℝ) {t : ℝ} (ht : t < 1) :
    weightFromNInvVal G t = 1 := ite_eq_left_iff.mpr fun h ↦ absurd ht h
@[simp, grind =] theorem weightFromNInvVal_of_one_le (G : ℝ → ℝ) {t : ℝ} (ht : 1 ≤ t) :
    weightFromNInvVal G t = Real.exp (-G (Real.log t)) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_ge ht)
/-- When `G 0 = 0`, `weightFromNInvVal G t = Real.exp (-weightFromN G t)` for every `t : ℝ`. -/
theorem weightFromNInvVal_eq_exp_neg_weightFromN {G : ℝ → ℝ} (hG0 : G 0 = 0) (t : ℝ) :
    weightFromNInvVal G t = Real.exp (-weightFromN G t) := by
  rcases lt_trichotomy t 1 with ht | rfl | ht
  · rw [weightFromNInvVal_of_lt_one G ht, weightFromN_of_le_one G ht.le, neg_zero, Real.exp_zero]
  · simp [hG0]
  · rw [weightFromNInvVal_of_one_le G ht.le, weightFromN_of_one_lt G ht]
private lemma weightFromNInvVal_le_one {G : ℝ → ℝ} (hG : MeasureTheory.IsNFunction G) (t : ℝ) :
    weightFromNInvVal G t ≤ 1 := by
  rw [weightFromNInvVal_eq_exp_neg_weightFromN hG.map_zero]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (weightFromN_nonneg hG t))
/-- Representation of `assocWeightSeq G j` in terms of `weightFromNInvVal G`:
`assocWeightSeq G j = sSup {x | ∃ t > 0, x = t ^ j * weightFromNInvVal G t}`. -/
theorem assocWeightSeq_eq_sSup_weightFromNInvVal {G : ℝ → ℝ} (hG : MeasureTheory.IsNFunction G)
    (j : ℕ) :
    assocWeightSeq G j = sSup {x : ℝ | ∃ t > (0 : ℝ), x = t ^ j * weightFromNInvVal G t} := by
  rw [assocWeightSeq_apply]; congr 1; ext x
  exact exists_congr fun t ↦ and_congr_right fun _ ↦ by
    rw [weightFromNInvVal_eq_exp_neg_weightFromN hG.map_zero t, Real.exp_neg, div_eq_mul_inv]
/-- Predicate asserting that `t ≥ 0` is a global maximizer of `s ↦ s^j v_G(s)` on `[0, ∞)`. -/
def IsWeightFromNMaxPoint (G : ℝ → ℝ) (j : ℕ) (t : ℝ) : Prop :=
  0 ≤ t ∧ ∀ s ≥ 0, s ^ j * weightFromNInvVal G s ≤ t ^ j * weightFromNInvVal G t
theorem isWeightFromNMaxPoint_def (G : ℝ → ℝ) (j : ℕ) (t : ℝ) :
    IsWeightFromNMaxPoint G j t =
      (0 ≤ t ∧ ∀ s ≥ 0, s ^ j * weightFromNInvVal G s ≤ t ^ j * weightFromNInvVal G t) := rfl
@[simp, grind =] theorem isWeightFromNMaxPoint_iff {G : ℝ → ℝ} {j : ℕ} {t : ℝ} :
    IsWeightFromNMaxPoint G j t ↔
      0 ≤ t ∧ ∀ s ≥ 0, s ^ j * weightFromNInvVal G s ≤ t ^ j * weightFromNInvVal G t := Iff.rfl
/-- At `j = 0`, `t = 1` is a global maximizer of `s ↦ s^0 v_G(s)`. -/
theorem IsNFunction.isWeightFromNMaxPoint_zero_one {G : ℝ → ℝ} (hG : MeasureTheory.IsNFunction G) :
    IsWeightFromNMaxPoint G 0 1 :=
  ⟨zero_le_one, fun s _ ↦ by simpa [hG.map_zero] using weightFromNInvVal_le_one hG s⟩
/-- Any maximizer at `j = 0` for an $N$-function `G` satisfies `t ≤ 1`. -/
theorem IsNFunction.le_one_of_isWeightFromNMaxPoint_zero {G : ℝ → ℝ}
    (hG : MeasureTheory.IsNFunction G) {t : ℝ} (ht : IsWeightFromNMaxPoint G 0 t) : t ≤ 1 := by
  by_contra hgt; push Not at hgt; have hle := ht.2 1 zero_le_one
  simp only [pow_zero, one_mul, weightFromNInvVal_of_one_le G le_rfl, Real.log_one, hG.map_zero,
    neg_zero, Real.exp_zero, weightFromNInvVal_of_one_le G hgt.le] at hle
  linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (hG.pos_of_ne_zero (Real.log_pos hgt).ne'))]
/-- For `j ≥ 1`, any maximizer `t` of `s ↦ s^j v_G(s)` satisfies `1 ≤ t`. -/
theorem IsNFunction.one_le_of_isWeightFromNMaxPoint {G : ℝ → ℝ}
    (hG : MeasureTheory.IsNFunction G) {j : ℕ} (hj : 1 ≤ j) {t : ℝ}
    (ht : IsWeightFromNMaxPoint G j t) : 1 ≤ t := by
  by_contra hlt; push Not at hlt; have hle := ht.2 1 zero_le_one
  rw [one_pow, one_mul, weightFromNInvVal_of_one_le G le_rfl, Real.log_one, hG.map_zero,
    neg_zero, Real.exp_zero, weightFromNInvVal_of_lt_one G hlt, mul_one] at hle
  linarith [pow_lt_one₀ ht.1 hlt (Nat.ne_of_gt hj)]
private lemma pow_mul_weightFromNInvVal_le_assocWeightSeq {G : ℝ → ℝ}
    (hG : MeasureTheory.IsNFunction G) (j : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    s ^ j * weightFromNInvVal G s ≤ assocWeightSeq G j := by
  have hbdd : BddAbove {x : ℝ | ∃ t > (0 : ℝ), x = t ^ j * weightFromNInvVal G t} :=
    ⟨Real.exp (MeasureTheory.nComplement G j), fun _ ⟨t, ht, hx⟩ ↦ by
      rw [hx, weightFromNInvVal_eq_exp_neg_weightFromN hG.map_zero t, Real.exp_neg,
        ← div_eq_mul_inv]
      exact assocWeightSeq_term_le_exp_nComplement hG j ht⟩
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · cases j with
    | zero => simp [assocWeightSeq_eq_exp_nComplement hG, hG.nComplement.map_zero]
    | succ k => simp [assocWeightSeq_eq_exp_nComplement hG, (Real.exp_pos _).le]
  · rw [assocWeightSeq_eq_sSup_weightFromNInvVal hG j]; exact le_csSup hbdd ⟨s, hs_pos, rfl⟩
/-- Any maximizer `t` of `s ↦ s^j v_G(s)` attains `t^j v_G(t) = assocWeightSeq G j`. -/
theorem IsNFunction.eq_assocWeightSeq_of_isWeightFromNMaxPoint {G : ℝ → ℝ}
    (hG : MeasureTheory.IsNFunction G) {j : ℕ} {t : ℝ} (ht : IsWeightFromNMaxPoint G j t) :
    t ^ j * weightFromNInvVal G t = assocWeightSeq G j := by
  refine le_antisymm (pow_mul_weightFromNInvVal_le_assocWeightSeq hG j ht.1) ?_
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · cases j with
    | zero => simp [assocWeightSeq_eq_exp_nComplement hG, hG.nComplement.map_zero]
    | succ k => linarith [IsNFunction.one_le_of_isWeightFromNMaxPoint hG (Nat.succ_pos k) ht]
  · rw [assocWeightSeq_eq_sSup_weightFromNInvVal hG j]
    exact csSup_le ⟨t ^ j * weightFromNInvVal G t, t, ht_pos, rfl⟩
      fun _ ⟨s, hs, hx⟩ ↦ hx ▸ ht.2 s hs.le
/-- Existence of a global maximizer `t ≥ 1` of `s ↦ s^j v_G(s)` for every `j : ℕ`. -/
theorem IsNFunction.exists_isWeightFromNMaxPoint {G : ℝ → ℝ} (hG : MeasureTheory.IsNFunction G)
    (j : ℕ) : ∃ t ≥ (1 : ℝ), IsWeightFromNMaxPoint G j t := by
  cases j with
  | zero => exact ⟨1, le_rfl, IsNFunction.isWeightFromNMaxPoint_zero_one hG⟩
  | succ m =>
    let k := m + 1; let f : ℝ → ℝ := fun s ↦ s ^ k * weightFromNInvVal G s
    obtain ⟨U, hU⟩ := eventually_atTop.mp (hG.tendsto_div_atTop.eventually_ge_atTop (k : ℝ))
    let U₁ := max U 1; have hU₁_pos : 0 < U₁ := lt_of_lt_of_le zero_lt_one (le_max_right U 1)
    let R := Real.exp U₁; have hR1 : 1 ≤ R := Real.one_le_exp hU₁_pos.le
    obtain ⟨t, htIcc, htmax⟩ := isCompact_Icc.exists_isMaxOn ⟨1, left_mem_Icc.mpr hR1⟩
      (((continuous_pow k).mul ((Real.continuous_exp.comp
        (continuous_weightFromN hG.continuous hG.map_zero).neg).congr
          fun s ↦ (weightFromNInvVal_eq_exp_neg_weightFromN hG.map_zero s).symm)).continuousOn)
    refine ⟨t, htIcc.1, zero_le_one.trans htIcc.1, fun s hs ↦ ?_⟩
    have hf1 : 1 ≤ f t := (by simp [f, hG.map_zero] : f 1 = 1) ▸ htmax (left_mem_Icc.mpr hR1)
    rcases lt_or_ge s 1 with hs1 | hs1
    · exact (by dsimp only [f]; rw [weightFromNInvVal_of_lt_one G hs1, mul_one]
                exact pow_le_one₀ hs hs1.le : f s ≤ 1).trans hf1
    · rcases le_or_gt s R with hsR | hsR
      · exact htmax ⟨hs1, hsR⟩
      · have hs_pos : 0 < s := zero_lt_one.trans_le hs1
        have hlog_ge : U₁ ≤ Real.log s := by
          have := hsR.le; rwa [← Real.exp_log hs_pos, Real.exp_le_exp] at this
        have hmul : (k : ℝ) * Real.log s - G (Real.log s) ≤ 0 := by
          have := (le_div_iff₀ (lt_of_lt_of_le hU₁_pos hlog_ge)).mp
            (hU (Real.log s) ((le_max_left U 1).trans hlog_ge)); linarith
        refine (?_ : f s ≤ 1).trans hf1
        dsimp only [f]; rw [weightFromNInvVal_of_one_le G hs1, ← Real.rpow_natCast s k,
          Real.rpow_def_of_pos hs_pos, ← Real.exp_add, mul_comm (Real.log s) (k : ℝ),
          ← sub_eq_add_neg]; exact Real.exp_le_one_iff.mpr hmul
/-- Canonical choice of maximizer sequence `t_j ≥ 1` for an $N$-function `G`, defaulting to `1`
outside `MeasureTheory.IsNFunction`. -/
def stdMaxPointSeq (G : ℝ → ℝ) (j : ℕ) : ℝ := by
  classical exact if hG : MeasureTheory.IsNFunction G then
    Classical.choose (IsNFunction.exists_isWeightFromNMaxPoint hG j) else 1
/-- Specification of `stdMaxPointSeq`: for any $N$-function `G`, `1 ≤ stdMaxPointSeq G j` and
`IsWeightFromNMaxPoint G j (stdMaxPointSeq G j)`. -/
theorem stdMaxPointSeq_spec {G : ℝ → ℝ} (hG : MeasureTheory.IsNFunction G) (j : ℕ) :
    1 ≤ stdMaxPointSeq G j ∧ IsWeightFromNMaxPoint G j (stdMaxPointSeq G j) := by
  classical rw [stdMaxPointSeq]; split_ifs
  exact Classical.choose_spec (IsNFunction.exists_isWeightFromNMaxPoint hG j)
/-- At `j = 0`, `stdMaxPointSeq G 0 = 1` for every $N$-function `G`. -/
theorem stdMaxPointSeq_zero {G : ℝ → ℝ} (hG : MeasureTheory.IsNFunction G) :
    stdMaxPointSeq G 0 = 1 :=
  le_antisymm (IsNFunction.le_one_of_isWeightFromNMaxPoint_zero hG (stdMaxPointSeq_spec hG 0).2)
    (stdMaxPointSeq_spec hG 0).1
private lemma weightQuot_succ_le_maxPoint {G : ℝ → ℝ} (hG : MeasureTheory.IsNFunction G)
    {j : ℕ} {t : ℝ} (ht : IsWeightFromNMaxPoint G (j + 1) t) :
    Ultradifferentiable.weightQuot (assocWeightSeq G) (j + 1) ≤ t := by
  have hM := IsNFunction.isLCWeight_assocWeightSeq hG
  rw [Ultradifferentiable.weightQuot_succ]; refine (div_le_iff₀ (hM.pos j)).mpr ?_
  rw [← IsNFunction.eq_assocWeightSeq_of_isWeightFromNMaxPoint hG ht, pow_succ', mul_assoc]
  exact mul_le_mul_of_nonneg_left (pow_mul_weightFromNInvVal_le_assocWeightSeq hG j ht.1)
    (zero_lt_one.trans_le (IsNFunction.one_le_of_isWeightFromNMaxPoint hG (Nat.succ_pos j) ht)).le
private lemma maxPoint_le_weightQuot_succ {G : ℝ → ℝ} (hG : MeasureTheory.IsNFunction G)
    {j : ℕ} {t : ℝ} (ht : IsWeightFromNMaxPoint G j t) :
    t ≤ Ultradifferentiable.weightQuot (assocWeightSeq G) (j + 1) := by
  have hM := IsNFunction.isLCWeight_assocWeightSeq hG
  rw [Ultradifferentiable.weightQuot_succ, le_div_iff₀ (hM.pos j),
    ← IsNFunction.eq_assocWeightSeq_of_isWeightFromNMaxPoint hG ht, ← mul_assoc, ← pow_succ']
  exact pow_mul_weightFromNInvVal_le_assocWeightSeq hG (j + 1) ht.1
/-- Quotient sandwich for any valid maximizer sequence `t` (`t 0 ≤ 1` and
`∀ j ≥ 1, IsWeightFromNMaxPoint G j (t j)`): `t j ≤ weightQuot (assocWeightSeq G) (j + 1) ≤
t (j + 1)` for all `j : ℕ`. -/
theorem weightFromNMaxPoint_le_weightQuot_le {G : ℝ → ℝ} (hG : MeasureTheory.IsNFunction G)
    {t : ℕ → ℝ} (ht0 : t 0 ≤ 1) (ht : ∀ j ≥ 1, IsWeightFromNMaxPoint G j (t j)) (j : ℕ) :
    t j ≤ Ultradifferentiable.weightQuot (assocWeightSeq G) (j + 1) ∧
      Ultradifferentiable.weightQuot (assocWeightSeq G) (j + 1) ≤ t (j + 1) :=
  ⟨match j with
    | 0 => ht0.trans ((IsNFunction.isLCWeight_assocWeightSeq hG).one_le_weightQuot 1)
    | m + 1 => maxPoint_le_weightQuot_succ hG (ht (m + 1) (Nat.succ_pos m)),
    weightQuot_succ_le_maxPoint hG (ht (j + 1) (Nat.succ_pos j))⟩
/-- Counting function `x ↦ Nat.card {j : ℕ | 1 ≤ j ∧ tseq j ≤ x}` associated with a maximizer
sequence `tseq : ℕ → ℝ`. -/
def countingFromN (tseq : ℕ → ℝ) (x : ℝ) : ℕ := Nat.card {j : ℕ | 1 ≤ j ∧ tseq j ≤ x}
theorem countingFromN_def (tseq : ℕ → ℝ) (x : ℝ) :
    countingFromN tseq x = Nat.card {j : ℕ | 1 ≤ j ∧ tseq j ≤ x} := rfl
theorem countingFromN_apply (tseq : ℕ → ℝ) (x : ℝ) :
    countingFromN tseq x = Nat.card {j : ℕ | 1 ≤ j ∧ tseq j ≤ x} := rfl
private lemma maxPointSeq_monotoneOn {G : ℝ → ℝ} (hG : MeasureTheory.IsNFunction G)
    {tseq : ℕ → ℝ} (ht : ∀ j ≥ 1, IsWeightFromNMaxPoint G j (tseq j)) :
    MonotoneOn tseq (Set.Ici 1) := fun i hi j _ hij ↦ by
  have hi1 : 1 ≤ i := hi
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    have hk1 : 1 ≤ k := hi1.trans hk
    exact (ih hk1).trans ((maxPoint_le_weightQuot_succ hG (ht k hk1)).trans
      (weightQuot_succ_le_maxPoint hG (ht (k + 1) (Nat.succ_pos k))))
/-- Characterization of `countingFromN tseq x`: for `k ≥ 1`,
`k ≤ countingFromN tseq x ↔ tseq k ≤ x`. -/
theorem le_countingFromN_iff {G : ℝ → ℝ} (hG : MeasureTheory.IsNFunction G) {tseq : ℕ → ℝ}
    (ht : ∀ j ≥ 1, IsWeightFromNMaxPoint G j (tseq j)) (x : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    k ≤ countingFromN tseq x ↔ tseq k ≤ x := by
  have hM := IsNFunction.isLCWeight_assocWeightSeq hG
  let S : Set ℕ := {j : ℕ | 1 ≤ j ∧ tseq j ≤ x}
  have hSfin : S.Finite := by
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hM.tendsto_weightQuot (x + 1)
    refine (Set.finite_Iio (max N 1)).subset fun j hj ↦ ?_
    by_contra hge; simp only [Set.mem_Iio, not_lt] at hge
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by have := hj.1; omega⟩
    linarith [hN (m + 1) ((le_max_left N 1).trans hge),
      weightQuot_succ_le_maxPoint hG (ht (m + 1) (Nat.succ_pos m)), hj.2]
  have hmono := maxPointSeq_monotoneOn hG ht
  have hS_eq : S = Set.Icc 1 (countingFromN tseq x) := by
    by_cases hne : S.Nonempty
    · have hfn : hSfin.toFinset.Nonempty := hne.elim fun i hi ↦ ⟨i, hSfin.mem_toFinset.mpr hi⟩
      let m := hSfin.toFinset.max' hfn
      have hmS : m ∈ S := hSfin.mem_toFinset.mp (Finset.max'_mem _ hfn)
      have hSIcc : S = Set.Icc 1 m := Set.ext fun i ↦
        ⟨fun hi ↦ ⟨hi.1, Finset.le_max' _ i (hSfin.mem_toFinset.mpr hi)⟩,
          fun hi ↦ ⟨hi.1, (hmono hi.1 hmS.1 hi.2).trans hmS.2⟩⟩
      rw [hSIcc, show countingFromN tseq x = m by
        rw [countingFromN_def, show {j : ℕ | 1 ≤ j ∧ tseq j ≤ x} = S from rfl, hSIcc,
          ← Finset.coe_Icc, Nat.card_coe_set_eq, Set.ncard_coe_finset, Nat.card_Icc]; omega]
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne, show countingFromN tseq x = 0 by
        rw [countingFromN_def, show {j : ℕ | 1 ≤ j ∧ tseq j ≤ x} = S from rfl, hne]; simp]
      ext i; simp
  simpa [S, hk] using (show k ∈ S ↔ k ∈ Set.Icc 1 (countingFromN tseq x) by rw [hS_eq]).symm
private lemma countingFromN_monotone {G : ℝ → ℝ} (hG : MeasureTheory.IsNFunction G)
    {tseq : ℕ → ℝ} (ht : ∀ j ≥ 1, IsWeightFromNMaxPoint G j (tseq j)) :
    Monotone (countingFromN tseq) := fun a b hab ↦
  (Nat.eq_zero_or_pos (countingFromN tseq a)).elim (fun h0 ↦ h0 ▸ Nat.zero_le _) fun hpos ↦
    (le_countingFromN_iff hG ht b hpos).mpr
      (((le_countingFromN_iff hG ht a hpos).mp le_rfl).trans hab)
private lemma countingFromN_tendsto_atTop {G : ℝ → ℝ} (hG : MeasureTheory.IsNFunction G)
    {tseq : ℕ → ℝ} (ht : ∀ j ≥ 1, IsWeightFromNMaxPoint G j (tseq j)) :
    Tendsto (fun x : ℝ ↦ (countingFromN tseq x : ℝ)) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro B; obtain ⟨n, hn⟩ := exists_nat_ge (max B 1)
  have hn1 : 1 ≤ n := by exact_mod_cast (le_max_right B 1).trans hn
  exact ⟨tseq n, fun x hx ↦ (le_max_left B 1).trans
    (hn.trans (Nat.cast_le.mpr ((le_countingFromN_iff hG ht x hn1).mpr hx)))⟩
/-- Counting sandwich for any valid maximizer sequence `tseq` (`tseq 0 ≤ 1` and
`∀ j ≥ 1, IsWeightFromNMaxPoint G j (tseq j)`):
`quotCount (assocWeightSeq G) x ≤ countingFromN tseq x + 1 ≤ quotCount (assocWeightSeq G) x + 1`
for all `x ≥ 0`. -/
theorem countingFromN_sandwich {G : ℝ → ℝ} (hG : MeasureTheory.IsNFunction G) {tseq : ℕ → ℝ}
    (ht0 : tseq 0 ≤ 1) (ht : ∀ j ≥ 1, IsWeightFromNMaxPoint G j (tseq j)) {x : ℝ} (hx : 0 ≤ x) :
    Ultradifferentiable.quotCount (assocWeightSeq G) x ≤ countingFromN tseq x + 1 ∧
      countingFromN tseq x + 1 ≤ Ultradifferentiable.quotCount (assocWeightSeq G) x + 1 := by
  have hM := IsNFunction.isLCWeight_assocWeightSeq hG
  have hcmp := weightFromNMaxPoint_le_weightQuot_le hG ht0 ht
  set N := Ultradifferentiable.quotCount (assocWeightSeq G) x; set S := countingFromN tseq x
  rcases lt_or_ge x 1 with hx1 | hx1
  · have hx_lt1 : 0 ≤ x ∧ x < 1 := ⟨hx, hx1⟩
    have hN0 : N = 0 := by_contra fun hne ↦ by
      linarith [(hM.1.le_quotCount_iff hM.2 x (Nat.pos_of_ne_zero hne)).mp le_rfl,
        hM.one_le_weightQuot N, hx_lt1.2]
    have hS0 : S = 0 := by_contra fun hne ↦ by
      have hpos := Nat.pos_of_ne_zero hne
      linarith [(le_countingFromN_iff hG ht x hpos).mp le_rfl,
        IsNFunction.one_le_of_isWeightFromNMaxPoint hG hpos (ht S hpos), hx_lt1.2]
    rw [hN0, hS0]; omega
  · refine ⟨(le_or_gt N 1).elim (fun _ ↦ by omega) fun hN1 ↦ ?_,
      Nat.add_le_add_right ((Nat.eq_zero_or_pos S).elim (fun h0 ↦ h0 ▸ Nat.zero_le N) fun hS_pos ↦
        by obtain ⟨m, hm⟩ : ∃ m, S = m + 1 := ⟨S - 1, by omega⟩
           exact (hM.1.le_quotCount_iff hM.2 x hS_pos).mpr
             ((hm ▸ (hcmp m).2).trans ((le_countingFromN_iff hG ht x hS_pos).mp le_rfl))) 1⟩
    have hqN := (hM.1.le_quotCount_iff hM.2 x (by omega : 1 ≤ N)).mp le_rfl
    have ht_le : tseq (N - 1) ≤ Ultradifferentiable.weightQuot (assocWeightSeq G) N := by
      rw [← (by omega : (N - 1) + 1 = N)]; exact (hcmp (N - 1)).1
    have := (le_countingFromN_iff hG ht x (by omega : 1 ≤ N - 1)).mpr (ht_le.trans hqN); omega
/-- Asymptotic ratio `quotCount (assocWeightSeq G) x / countingFromN tseq x → 1` as `x → +∞` for
any valid maximizer sequence `tseq`. -/
theorem tendsto_quotCount_div_countingFromN_one {G : ℝ → ℝ} (hG : MeasureTheory.IsNFunction G)
    {tseq : ℕ → ℝ} (ht0 : tseq 0 ≤ 1) (ht : ∀ j ≥ 1, IsWeightFromNMaxPoint G j (tseq j)) :
    Tendsto (fun x : ℝ ↦
      (Ultradifferentiable.quotCount (assocWeightSeq G) x : ℝ) / (countingFromN tseq x : ℝ))
      atTop (𝓝 1) := by
  have hhi : Tendsto (fun x : ℝ ↦ (1 : ℝ) + 1 / (countingFromN tseq x : ℝ)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop (countingFromN_tendsto_atTop hG ht))
  rw [add_zero] at hhi; have hmem := eventually_ge_atTop (max 0 (tseq 1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi
    (hmem.mono fun x hx ↦ ?_) (hmem.mono fun x hx ↦ ?_)
  · have hsw := countingFromN_sandwich hG ht0 ht ((le_max_left _ _).trans hx)
    have hS_pos : (0 : ℝ) < (countingFromN tseq x : ℝ) := by
      exact_mod_cast (le_countingFromN_iff hG ht x le_rfl).mpr ((le_max_right _ _).trans hx)
    exact (one_le_div hS_pos).mpr (by exact_mod_cast (by omega :
      countingFromN tseq x ≤ Ultradifferentiable.quotCount (assocWeightSeq G) x))
  · have hsw := countingFromN_sandwich hG ht0 ht ((le_max_left _ _).trans hx)
    have hS_pos : (0 : ℝ) < (countingFromN tseq x : ℝ) := by
      exact_mod_cast (le_countingFromN_iff hG ht x le_rfl).mpr ((le_max_right _ _).trans hx)
    have h2 : (Ultradifferentiable.quotCount (assocWeightSeq G) x : ℝ) ≤
        (countingFromN tseq x : ℝ) + 1 := by exact_mod_cast hsw.1
    exact (div_le_div_of_nonneg_right h2 hS_pos.le).trans_eq (by rw [add_div, div_self hS_pos.ne'])
/-- Integral counting profile `x ↦ ∫ t in 0..|x|, (countingFromN tseq (Real.exp t) : ℝ)`. -/
def phiFromN (tseq : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..|x|, (countingFromN tseq (Real.exp t) : ℝ)
theorem phiFromN_def (tseq : ℕ → ℝ) :
    phiFromN tseq = fun x ↦ ∫ t in (0 : ℝ)..|x|, (countingFromN tseq (Real.exp t) : ℝ) := rfl
theorem phiFromN_apply (tseq : ℕ → ℝ) (x : ℝ) :
    phiFromN tseq x = ∫ t in (0 : ℝ)..|x|, (countingFromN tseq (Real.exp t) : ℝ) := rfl
@[simp, grind =] theorem phiFromN_zero (tseq : ℕ → ℝ) : phiFromN tseq 0 = 0 := by
  simp [phiFromN_apply]
@[simp, grind =] theorem phiFromN_neg (tseq : ℕ → ℝ) (x : ℝ) :
    phiFromN tseq (-x) = phiFromN tseq x := by simp [phiFromN_apply]
@[simp, grind =] theorem phiFromN_abs (tseq : ℕ → ℝ) (x : ℝ) :
    phiFromN tseq |x| = phiFromN tseq x := by simp [phiFromN_apply]
/-- For `x ≥ 0`, `phiFromN tseq x = ∫ t in 0..x, (countingFromN tseq (Real.exp t) : ℝ)`. -/
theorem phiFromN_of_nonneg (tseq : ℕ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    phiFromN tseq x = ∫ t in (0 : ℝ)..x, (countingFromN tseq (Real.exp t) : ℝ) := by
  rw [phiFromN_apply, abs_of_nonneg hx]
private lemma countingFromN_exp_monotone {G : ℝ → ℝ} (hG : MeasureTheory.IsNFunction G)
    {tseq : ℕ → ℝ} (ht : ∀ j ≥ 1, IsWeightFromNMaxPoint G j (tseq j)) :
    Monotone (fun t : ℝ ↦ (countingFromN tseq (Real.exp t) : ℝ)) := fun _ _ hab ↦ by
  dsimp only; exact_mod_cast countingFromN_monotone hG ht (Real.exp_le_exp.mpr hab)
/-- For every $N$-function `G` and maximizer sequence `tseq`, `phiFromN tseq` fails to be an
$N$-function (`MeasureTheory.IsNFunction`): either `tseq 1 = 1` (preventing `φ^G(x) / x → 0` at
`0⁺`) or `1 < tseq 1` (causing `φ^G` to vanish on `(0, log (tseq 1))`). -/
theorem not_isNFunction_phiFromN {G : ℝ → ℝ} (hG : MeasureTheory.IsNFunction G) {tseq : ℕ → ℝ}
    (ht : ∀ j ≥ 1, IsWeightFromNMaxPoint G j (tseq j)) :
    ¬ MeasureTheory.IsNFunction (phiFromN tseq) := by
  intro hF
  rcases eq_or_lt_of_le (IsNFunction.one_le_of_isWeightFromNMaxPoint hG le_rfl (ht 1 le_rfl)) with
    ht1_eq | ht1_gt
  · have hge_x : ∀ x > 0, x ≤ phiFromN tseq x := fun x hx ↦ by
      rw [phiFromN_of_nonneg tseq hx.le]
      have hint : IntervalIntegrable (fun t : ℝ ↦ (countingFromN tseq (Real.exp t) : ℝ))
          volume 0 x := ((countingFromN_exp_monotone hG ht).monotoneOn _).intervalIntegrable
      refine (by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] :
        x = ∫ _ in (0 : ℝ)..x, (1 : ℝ)).trans_le
        (intervalIntegral.integral_mono_on hx.le intervalIntegrable_const hint fun t ht_mem ↦ ?_)
      exact_mod_cast (le_countingFromN_iff hG ht (Real.exp t) le_rfl).mpr
        (ht1_eq ▸ Real.one_le_exp ht_mem.1)
    have hge1 : ∀ᶠ x in 𝓝[>] (0 : ℝ), (1 : ℝ) ≤ phiFromN tseq x / x := by
      filter_upwards [self_mem_nhdsWithin] with x hx; exact (one_le_div hx).mpr (hge_x x hx)
    linarith [le_of_tendsto_of_tendsto tendsto_const_nhds hF.tendsto_div_nhdsWithin_zero hge1]
  · let x : ℝ := Real.log (tseq 1) / 2
    have hlog_pos : 0 < Real.log (tseq 1) := Real.log_pos ht1_gt
    have hx_pos : 0 < x := half_pos hlog_pos
    have hx_zero : phiFromN tseq x = 0 := by
      rw [phiFromN_of_nonneg tseq hx_pos.le]
      simpa using intervalIntegral.integral_congr_uIoo (μ := volume) (a := (0 : ℝ)) (b := x)
        (f := fun t : ℝ ↦ (countingFromN tseq (Real.exp t) : ℝ)) (g := fun _ ↦ (0 : ℝ))
        fun t ht_mem ↦ by
          rw [Set.uIoo_of_le hx_pos.le] at ht_mem
          have hexp_lt : Real.exp t < tseq 1 := by
            rw [← Real.exp_log (zero_lt_one.trans ht1_gt)]
            exact Real.exp_lt_exp.mpr (ht_mem.2.trans (half_lt_self hlog_pos))
          have hcnt0 : countingFromN tseq (Real.exp t) = 0 := by
            by_contra hne
            linarith [(le_countingFromN_iff hG ht (Real.exp t) le_rfl).mp (Nat.pos_of_ne_zero hne)]
          simp [hcnt0]
    exact hx_pos.ne' (hF.eq_zero_iff.mp hx_zero)
/-- Explicit two-sided bounds comparing `phiFromN tseq` and `phiAssocWeight (assocWeightSeq G)`:
`φ^G(t) ≤ φ_{ω_{M^G}}(t) ≤ φ^G(t) + t ≤ 2 φ^G(t) + C ≤ φ^G(2t) + C` for all `t ≥ 0`. -/
theorem phiFromN_assocWeight_bounds {G : ℝ → ℝ} (hG : MeasureTheory.IsNFunction G) {tseq : ℕ → ℝ}
    (ht0 : tseq 0 ≤ 1) (ht : ∀ j ≥ 1, IsWeightFromNMaxPoint G j (tseq j)) :
    ∃ C ≥ (1 : ℝ), ∀ t ≥ 0,
      phiFromN tseq t ≤ phiAssocWeight (assocWeightSeq G) t ∧
        phiAssocWeight (assocWeightSeq G) t ≤ phiFromN tseq t + t ∧
        phiFromN tseq t + t ≤ 2 * phiFromN tseq t + C ∧
        2 * phiFromN tseq t + C ≤ phiFromN tseq (2 * t) + C := by
  have hM := IsNFunction.isLCWeight_assocWeightSeq hG
  let q : ℝ → ℝ := fun u ↦ (countingFromN tseq (Real.exp u) : ℝ)
  let r : ℝ → ℝ := fun u ↦ (Ultradifferentiable.quotCount (assocWeightSeq G) (Real.exp u) : ℝ)
  have hq_mono : Monotone q := countingFromN_exp_monotone hG ht
  have hphi_div_top := tendsto_div_atTop_of_integral_rightContinuous (hq_mono.monotoneOn _)
    (fun _ _ ↦ Nat.cast_nonneg _) ((countingFromN_tendsto_atTop hG ht).comp Real.tendsto_exp_atTop)
    (fun _ hu ↦ phiFromN_of_nonneg tseq hu)
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hphi_div_top.eventually_ge_atTop (1 : ℝ))
  let C : ℝ := max T 1; refine ⟨C, le_max_right T 1, fun t ht_nn ↦ ?_⟩
  have hq_int : ∀ a b : ℝ, IntervalIntegrable q volume a b :=
    fun a b ↦ (hq_mono.monotoneOn _).intervalIntegrable
  have hr_int : IntervalIntegrable r volume 0 t :=
    ((quotCount_exp_monotone hM).monotoneOn _).intervalIntegrable
  have h1 : phiFromN tseq t ≤ phiAssocWeight (assocWeightSeq G) t := by
    rw [phiFromN_of_nonneg tseq ht_nn, phiAssocWeight_eq_integral hM ht_nn]
    refine intervalIntegral.integral_mono_on ht_nn (hq_int 0 t) hr_int fun u _ ↦ ?_
    have hsw := countingFromN_sandwich hG ht0 ht (Real.exp_pos u).le
    exact_mod_cast (by omega : countingFromN tseq (Real.exp u) ≤
      Ultradifferentiable.quotCount (assocWeightSeq G) (Real.exp u))
  have h2 : phiAssocWeight (assocWeightSeq G) t ≤ phiFromN tseq t + t := by
    rw [phiFromN_of_nonneg tseq ht_nn, phiAssocWeight_eq_integral hM ht_nn, show
        (∫ u in (0 : ℝ)..t, q u) + t = ∫ u in (0 : ℝ)..t, (q u + 1) by
      rw [intervalIntegral.integral_add (hq_int 0 t) intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]]
    refine intervalIntegral.integral_mono_on ht_nn hr_int
      ((hq_int 0 t).add intervalIntegrable_const) fun u _ ↦ ?_
    dsimp only [r, q]; exact_mod_cast (countingFromN_sandwich hG ht0 ht (Real.exp_pos u).le).1
  have hphi_nn : 0 ≤ phiFromN tseq t := (phiFromN_of_nonneg tseq ht_nn).symm ▸
    intervalIntegral.integral_nonneg ht_nn fun _ _ ↦ Nat.cast_nonneg _
  have h3 : phiFromN tseq t + t ≤ 2 * phiFromN tseq t + C :=
    (le_or_gt t C).elim (fun _ ↦ by linarith) fun htC ↦ by
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ((le_max_right T 1).trans htC.le)
      linarith [(one_le_div ht_pos).mp (hT t ((le_max_left T 1).trans htC.le)), le_max_right T 1]
  refine ⟨h1, h2, h3, ?_⟩
  rw [phiFromN_of_nonneg tseq ht_nn, phiFromN_of_nonneg tseq (by linarith)]
  have hadj := intervalIntegral.integral_add_adjacent_intervals (hq_int 0 t) (hq_int t (2 * t))
  have hleft := (intervalIntegral.integral_mono_on ht_nn (hq_int 0 t) intervalIntegrable_const
    fun _ hu ↦ hq_mono hu.2).trans_eq
    (by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero])
  have hright := (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring :
    t * q t = ∫ _ in t..(2 * t), q t).trans_le (intervalIntegral.integral_mono_on (by linarith)
      intervalIntegrable_const (hq_int t (2 * t)) fun _ hu ↦ hq_mono hu.1)
  linarith
/-- Full equivalence chain between `G`, `assocNFunction (assocWeightSeq G)`,
`phiAssocWeight (assocWeightSeq G)`, and `phiFromN tseq` under both `OrliczEquivC` and
`OrliczEquiv` for any valid maximizer sequence `tseq`. -/
theorem phiFromN_equiv_chain {G : ℝ → ℝ} (hG : MeasureTheory.IsNFunction G) {tseq : ℕ → ℝ}
    (ht0 : tseq 0 ≤ 1) (ht : ∀ j ≥ 1, IsWeightFromNMaxPoint G j (tseq j)) :
    OrliczEquivC G (assocNFunction (assocWeightSeq G)) ∧
      OrliczEquivC (assocNFunction (assocWeightSeq G)) (phiAssocWeight (assocWeightSeq G)) ∧
      OrliczEquivC (phiAssocWeight (assocWeightSeq G)) (phiFromN tseq) ∧
      OrliczEquiv G (assocNFunction (assocWeightSeq G)) ∧
      OrliczEquiv (assocNFunction (assocWeightSeq G)) (phiAssocWeight (assocWeightSeq G)) ∧
      OrliczEquiv (phiAssocWeight (assocWeightSeq G)) (phiFromN tseq) := by
  have hM := IsNFunction.isLCWeight_assocWeightSeq hG
  have hbase := assocNFunction_assocWeightSeq_equiv hG
  obtain ⟨C, _, hC⟩ := phiFromN_assocWeight_bounds hG ht0 ht
  have hphi_top : Tendsto (phiFromN tseq) atTop atTop :=
    tendsto_atTop_mono' atTop ((eventually_ge_atTop (0 : ℝ)).mono fun t ht_nn ↦ by
        linarith [(hC t ht_nn).2.1, (hC t ht_nn).2.2.1])
      (((phiAssocWeight_tendsto_atTop hM).atTop_add
        (tendsto_const_nhds (x := -C))).atTop_div_const zero_lt_two)
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp (hphi_top.eventually_ge_atTop C)
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.mp
    ((hphi_top.comp (tendsto_id.const_mul_atTop zero_lt_two)).eventually_ge_atTop C)
  refine ⟨hbase.2.2.1, hbase.2.2.2,
    ⟨⟨4, by norm_num, max t₁ 1, lt_max_of_lt_right zero_lt_one, fun t ht_ge ↦ ?_⟩,
      ⟨1, zero_lt_one, 1, zero_lt_one, fun t ht_ge ↦ by
        rw [one_mul]; exact (hC t (zero_le_one.trans ht_ge)).1⟩⟩,
    hbase.1, hbase.2.1,
    ⟨⟨1, zero_lt_one, 1, le_rfl, fun t ht_ge ↦ by
        rw [one_mul]; exact (hC t (zero_le_one.trans ht_ge)).1⟩,
      ⟨max t₀ 1, lt_max_of_lt_right zero_lt_one, 3, by norm_num, fun t ht_ge ↦ by
        have ht_nn : 0 ≤ t := zero_le_one.trans ((le_max_right _ _).trans ht_ge)
        linarith [(hC t ht_nn).2.1, (hC t ht_nn).2.2.1, ht₀ t ((le_max_left _ _).trans ht_ge)]⟩⟩⟩
  have ht_nn : 0 ≤ t := zero_le_one.trans ((le_max_right _ _).trans ht_ge)
  have hCt : C ≤ phiFromN tseq (2 * t) := by
    simpa only [Function.comp_def, id_eq] using ht₁ t ((le_max_left _ _).trans ht_ge)
  rw [show (4 : ℝ) * t = 2 * (2 * t) by ring]
  linarith [(hC t ht_nn).2.1, (hC t ht_nn).2.2.1, (hC t ht_nn).2.2.2,
    (hC (2 * t) (by linarith)).2.2.2]
end MaximizerAndCounting

end
end Papers.arxiv_2301_11594
