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

public import Papers.arxiv_2301_11594.WeightSequences
public import Papers.arxiv_2301_11594.PrincipalPart

import Papers.arxiv_2301_11594.WeightExamples

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Associated $N$-Functions from Weight Sequences

Formalization of the weight-sequence part of Section 3.2 (`\label{fromassotoN}`, lines 440–553)
of Gerhard Schindl, *On Orlicz classes defined in terms of associated weight functions*
(`arXiv:2301.11594`, `Orlicz.tex`).

## Main declarations

* **Exponential associated weight profile** (`\eqref{intreprvarphi}`):
  `phiAssocWeight`, `phiAssocWeight_of_nonneg`,
  `phiAssocWeight_nonneg`, `phiAssocWeight_monotoneOn`,
  `phiAssocWeight_convexOn_univ`, `phiAssocWeight_continuous`,
  `phiAssocWeight_tendsto_atTop`, `phiAssocWeight_tendsto_div_atTop`,
  `phiAssocWeight_eq_integral`, `nRightDeriv_phiAssocWeight`.
* **Failure of the $N$-function conditions for $\varphi_{\omega_M}$**
  (`Remark \ref{Nfunctionfailrem}`):
  `not_isNFunctionRightDensity_quotCount_exp`,
  `not_isNFunction_phiAssocWeight`,
  `one_le_quotCount_exp_of_nonnormalized`,
  `not_isNFunctionRightDensity_quotCount_exp_of_nonnormalized`.
* **Associated $N$-functions via principal parts** (`Corollary \ref{princor}` &
  `Definition \ref{assoNfctdef}`):
  `exists_isNFunction_isPrincipalPart_phiAssocWeight`,
  `assocNFunction`, `assocNFunction_isNFunction`,
  `isPrincipalPart_phiAssocWeight_assocNFunction`,
  `equiv_bounds_of_isPrincipalPart_phiAssocWeight`,
  `assocNFunction_equiv_bounds`,
  `rightDeriv_eq_quotCount_of_isPrincipalPart_phiAssocWeight`,
  `assocNFunction_rightDeriv_eq_quotCount`.
* **Invariance of Orlicz growth relations under passing to $F_M$**
  (`Corollary \ref{Bigorelationcor}`):
  `IsPrincipalPart.orliczPreceqC_iff` through
  `IsPrincipalPart.orliczLittleO_iff`, and
  `assocNFunction_orliczPreceqC_iff` through
  `assocNFunction_orliczLittleO_iff`.
* **Comparison with Young, strong Young, and Orlicz functions**
  (`Remark \ref{failurecounterrem}`):
  `IsYoungFunReal`, `IsStrongYoungFun`, `IsOrliczFunReal`,
  `IsNFunction.isStrongYoungFun`, `IsStrongYoungFun.isOrliczFunReal`,
  `IsLCWeight.isYoungFunReal_phiAssocWeight`,
  `IsLCWeight.isOrliczFunReal_phiAssocWeight`,
  `IsLCWeight.isStrongYoungFun_phiAssocWeight_iff`,
  `exists_isStrongYoungFun_not_isNFunction`,
  `exists_isOrliczFunReal_not_isStrongYoungFun`.

## Source correspondence

* `\label{fromassotoN}` / `\eqref{intreprvarphi}`:
  `phiAssocWeight`, `phiAssocWeight_eq_integral`, `quotCount_exp_monotone`,
  `quotCount_exp_continuousWithinAt`, `quotCount_exp_tendsto_atTop`,
  `nRightDeriv_phiAssocWeight`, `phiAssocWeight_div_monotoneOn`, `phiAssocWeight_tendsto_div_atTop`.
* `Remark \ref{Nfunctionfailrem}`:
  `not_isNFunctionRightDensity_quotCount_exp`, `not_isNFunction_phiAssocWeight`,
  `not_tendsto_phiAssocWeight_div_nhdsWithin_zero_of_weightQuot_one`,
  `phiAssocWeight_div_eq_zero_of_one_lt_weightQuot`,
  `one_le_quotCount_exp_of_nonnormalized`,
  `not_isNFunctionRightDensity_quotCount_exp_of_nonnormalized`.
* `Corollary \ref{princor}` / `\eqref{equivwithCforM}` / `\eqref{princorequ}` /
  `Definition \ref{assoNfctdef}`:
  `exists_isNFunction_isPrincipalPart_phiAssocWeight`, `assocNFunction`,
  `assocNFunction_isNFunction`, `isPrincipalPart_phiAssocWeight_assocNFunction`,
  `equiv_bounds_of_isPrincipalPart_phiAssocWeight`, `assocNFunction_equiv_bounds`,
  `orliczEquiv_of_isPrincipalPart_phiAssocWeight`,
  `rightDeriv_eq_quotCount_of_isPrincipalPart_phiAssocWeight`,
  `assocNFunction_rightDeriv_eq_quotCount`.
* `Corollary \ref{Bigorelationcor}`:
  `IsPrincipalPart.orliczPreceqC_iff`–`IsPrincipalPart.orliczLittleO_iff`,
  `assocNFunction_orliczPreceqC_iff`–`assocNFunction_orliczLittleO_iff`.
* `Remark \ref{failurecounterrem}`:
  `IsYoungFunReal`, `IsStrongYoungFun`, `IsOrliczFunReal`, `IsNFunction.isStrongYoungFun`,
  `IsStrongYoungFun.isOrliczFunReal`, `IsLCWeight.isYoungFunReal_phiAssocWeight`,
  `IsLCWeight.isOrliczFunReal_phiAssocWeight`, `IsLCWeight.isStrongYoungFun_phiAssocWeight_iff`,
  `exists_isStrongYoungFun_not_isNFunction`, `exists_isOrliczFunReal_not_isStrongYoungFun`.

## Formalization Notes

None.
-/

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2301_11594

@[expose] public noncomputable section

section PhiAssocWeight

/-- Even exponential reparametrization `φ_{ω_M}(t) = ω_M(e^{|t|})` of the associated weight
function of a sequence `M : ℕ → ℝ`. -/
def phiAssocWeight (M : ℕ → ℝ) (t : ℝ) : ℝ :=
  phiOfWeight (fun s ↦ Ultradifferentiable.assocWeight M |s|) |t|

theorem phiAssocWeight_def (M : ℕ → ℝ) :
    phiAssocWeight M =
      fun t ↦ phiOfWeight (fun s ↦ Ultradifferentiable.assocWeight M |s|) |t| := rfl

theorem phiAssocWeight_apply (M : ℕ → ℝ) (t : ℝ) :
    phiAssocWeight M t = phiOfWeight (fun s ↦ Ultradifferentiable.assocWeight M |s|) |t| := rfl

@[simp, grind =]
theorem phiAssocWeight_neg (M : ℕ → ℝ) (t : ℝ) :
    phiAssocWeight M (-t) = phiAssocWeight M t := by
  simp [phiAssocWeight_apply]

@[simp, grind =]
theorem phiAssocWeight_abs (M : ℕ → ℝ) (t : ℝ) :
    phiAssocWeight M |t| = phiAssocWeight M t := by
  simp [phiAssocWeight_apply]

/-- Evenness of `phiAssocWeight M` on `ℝ`. -/
theorem phiAssocWeight_even (M : ℕ → ℝ) : Function.Even (phiAssocWeight M) :=
  phiAssocWeight_neg M

/-- For `t ≥ 0`, `phiAssocWeight M t = Ultradifferentiable.assocWeight M (Real.exp t)`. -/
theorem phiAssocWeight_of_nonneg (M : ℕ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    phiAssocWeight M t = Ultradifferentiable.assocWeight M (Real.exp t) := by
  rw [phiAssocWeight_apply, phiOfWeight_apply, abs_of_nonneg ht, abs_of_pos (Real.exp_pos t)]

/-- Value of `phiAssocWeight M` at `0` for any weight sequence `M`: `phiAssocWeight M 0 = 0`. -/
theorem phiAssocWeight_zero {M : ℕ → ℝ} (hM : Ultradifferentiable.IsWeightSeq M) :
    phiAssocWeight M 0 = 0 := by
  rw [phiAssocWeight_of_nonneg M le_rfl, Real.exp_zero]
  exact assocWeight_eq_zero_of_le_one hM zero_le_one le_rfl

/-- For any weight sequence `M`, `phiAssocWeight M t = 0` when `0 ≤ t` and
`Real.exp t ≤ Ultradifferentiable.weightQuot M 1`. -/
theorem phiAssocWeight_eq_zero_of_exp_le {M : ℕ → ℝ} (hM : Ultradifferentiable.IsWeightSeq M)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : Real.exp t ≤ Ultradifferentiable.weightQuot M 1) :
    phiAssocWeight M t = 0 := by
  rw [phiAssocWeight_of_nonneg M ht0]
  exact assocWeight_eq_zero_of_le_weightQuot_one hM (Real.exp_pos t).le ht1

/-- Nonnegativity of `phiAssocWeight M` for any `M` satisfying `IsLCWeight`. -/
theorem phiAssocWeight_nonneg {M : ℕ → ℝ} (hM : IsLCWeight M) (t : ℝ) :
    0 ≤ phiAssocWeight M t := by
  rw [phiAssocWeight_apply, phiOfWeight_apply, abs_of_pos (Real.exp_pos |t|)]
  exact hM.1.assocWeight_nonneg hM.2 (Real.exp_pos |t|)

/-- Monotonicity of `phiAssocWeight M` on `[0, ∞)` for any `M` satisfying `IsLCWeight`. -/
theorem phiAssocWeight_monotoneOn {M : ℕ → ℝ} (hM : IsLCWeight M) :
    MonotoneOn (phiAssocWeight M) (Set.Ici 0) := by
  intro s hs t _ hst
  rw [phiAssocWeight_of_nonneg M hs, phiAssocWeight_of_nonneg M (hs.trans hst)]
  exact hM.1.monotoneOn_assocWeight hM.2 (Real.exp_pos s) (Real.exp_pos t) (Real.exp_le_exp.mpr hst)

/-- Global convexity of `phiAssocWeight M` on `ℝ` for any `M` satisfying `IsLCWeight`. -/
theorem phiAssocWeight_convexOn_univ {M : ℕ → ℝ} (hM : IsLCWeight M) :
    ConvexOn ℝ Set.univ (phiAssocWeight M) := by
  let ω : ℝ → ℝ := fun s ↦ Ultradifferentiable.assocWeight M |s|
  let g : ℝ → ℝ := phiOfWeight ω
  have hW := hM.isWeightFunW0_assocWeight
  have hg_mono : MonotoneOn g (Set.Ici 0) := by
    intro u _ v _ huv
    dsimp only [g]
    rw [phiOfWeight_apply, phiOfWeight_apply]
    exact hW.1.monotoneOn (Real.exp_pos u).le (Real.exp_pos v).le (Real.exp_le_exp.mpr huv)
  have hg_conv : ConvexOn ℝ Set.univ g := (hasOmega4_iff ω).mp hW.2.2
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, phiAssocWeight_apply]
  change g |a * x + b * y| ≤ a * g |x| + b * g |y|
  have htri : |a * x + b * y| ≤ a * |x| + b * |y| :=
    (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  have h1 : g |a * x + b * y| ≤ g (a * |x| + b * |y|) :=
    hg_mono (abs_nonneg _) (add_nonneg (mul_nonneg ha (abs_nonneg x))
      (mul_nonneg hb (abs_nonneg y))) htri
  exact h1.trans (by simpa [smul_eq_mul] using hg_conv.2 (mem_univ |x|) (mem_univ |y|) ha hb hab)

/-- Global continuity of `phiAssocWeight M` on `ℝ` for any `M` satisfying `IsLCWeight`. -/
@[fun_prop]
theorem phiAssocWeight_continuous {M : ℕ → ℝ} (hM : IsLCWeight M) :
    Continuous (phiAssocWeight M) :=
  continuousOn_univ.mp ((phiAssocWeight_convexOn_univ hM).continuousOn isOpen_univ)

/-- Monotonicity of `t ↦ phiAssocWeight M t / t` on `(0, ∞)` for any `M` satisfying
`IsLCWeight`. -/
theorem phiAssocWeight_div_monotoneOn {M : ℕ → ℝ} (hM : IsLCWeight M) :
    MonotoneOn (fun t ↦ phiAssocWeight M t / t) (Set.Ioi 0) := by
  have hconv : ConvexOn ℝ (Set.Ici 0) (phiAssocWeight M) :=
    (phiAssocWeight_convexOn_univ hM).subset (Set.subset_univ _) (convex_Ici 0)
  intro s hs t _ hst
  have hs0 : (0 : ℝ) < s := hs
  have ht0 : (0 : ℝ) < t := lt_of_lt_of_le hs0 hst
  have hmul := convexOn_mul_le_of_le_one hconv (phiAssocWeight_zero hM.1)
    (div_nonneg hs0.le ht0.le) ((div_le_one ht0).mpr hst) ht0.le
  rw [div_mul_cancel₀ s ht0.ne'] at hmul
  have hmul' := mul_le_mul_of_nonneg_right hmul ht0.le
  rw [div_mul_eq_mul_div, div_mul_cancel₀ _ ht0.ne'] at hmul'
  rw [div_le_div_iff₀ hs0 ht0]
  linarith

/-- Coercivity `phiAssocWeight M t → +∞` as `t → +∞` for any `M` satisfying `IsLCWeight`. -/
theorem phiAssocWeight_tendsto_atTop {M : ℕ → ℝ} (hM : IsLCWeight M) :
    Tendsto (phiAssocWeight M) atTop atTop := by
  refine (hM.isWeightFunW0_assocWeight.1.tendsto_atTop.comp Real.tendsto_exp_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  dsimp only [Function.comp_def]
  rw [abs_of_pos (Real.exp_pos t), ← phiAssocWeight_of_nonneg M ht]

/-- Superlinearity `phiAssocWeight M t / t → +∞` as `t → +∞` for any `M` satisfying
`IsLCWeight`, proved via `HasOmega3` on the associated weight. -/
theorem phiAssocWeight_tendsto_div_atTop {M : ℕ → ℝ} (hM : IsLCWeight M) :
    Tendsto (fun t ↦ phiAssocWeight M t / t) atTop atTop := by
  let ω : ℝ → ℝ := fun s ↦ Ultradifferentiable.assocWeight M |s|
  have h3 : HasOmega3 ω := hM.isWeightFunW0_assocWeight.2.1
  rw [tendsto_atTop_atTop]
  intro B
  let B' : ℝ := max B 1
  have hB' : 0 < B' := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  have ho := ((hasOmega3_iff ω).mp h3).bound (inv_pos.mpr hB')
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    ((Real.tendsto_exp_atTop.eventually ho).and (eventually_ge_atTop (1 : ℝ)))
  refine ⟨T, fun t ht ↦ ?_⟩
  obtain ⟨hbound, ht1⟩ := hT t ht
  have ht0 : 0 ≤ t := zero_le_one.trans ht1
  have hphi_eq : ω (Real.exp t) = phiAssocWeight M t := by
    dsimp only [ω]
    rw [abs_of_pos (Real.exp_pos t), phiAssocWeight_of_nonneg M ht0]
  rw [Real.log_exp, Real.norm_of_nonneg ht0, hphi_eq,
    Real.norm_of_nonneg (phiAssocWeight_nonneg hM t)] at hbound
  have hmul : B' * t ≤ phiAssocWeight M t := by
    have h := mul_le_mul_of_nonneg_left hbound hB'.le
    rwa [← mul_assoc, mul_inv_cancel₀ hB'.ne', one_mul] at h
  exact (le_max_left B 1).trans ((le_div_iff₀ (zero_lt_one.trans_le ht1)).mpr hmul)

/-- Exponential integral representation:
`phiAssocWeight M t = ∫ u in 0..t, (quotCount M (Real.exp u) : ℝ)` for `t ≥ 0`. -/
theorem phiAssocWeight_eq_integral {M : ℕ → ℝ} (hM : IsLCWeight M) {t : ℝ} (ht : 0 ≤ t) :
    phiAssocWeight M t =
      ∫ u in (0 : ℝ)..t, (Ultradifferentiable.quotCount M (Real.exp u) : ℝ) := by
  rw [phiAssocWeight_apply, abs_of_nonneg ht]
  exact assocWeight_phi_eq_integral hM ht

/-- Monotonicity of `t ↦ (quotCount M (Real.exp t) : ℝ)` on `ℝ` for any `M` satisfying
`IsLCWeight`. -/
theorem quotCount_exp_monotone {M : ℕ → ℝ} (hM : IsLCWeight M) :
    Monotone (fun t : ℝ ↦ (Ultradifferentiable.quotCount M (Real.exp t) : ℝ)) := by
  intro a b hab
  dsimp only
  exact_mod_cast (by
    rcases Nat.eq_zero_or_pos (Ultradifferentiable.quotCount M (Real.exp a)) with h0 | hpos
    · rw [h0]; exact Nat.zero_le _
    · exact (hM.1.le_quotCount_iff hM.2 (Real.exp b) hpos).mpr
        (((hM.1.le_quotCount_iff hM.2 (Real.exp a) hpos).mp le_rfl).trans
          (Real.exp_le_exp.mpr hab)) :
    Ultradifferentiable.quotCount M (Real.exp a) ≤ Ultradifferentiable.quotCount M (Real.exp b))

/-- Right-continuity of `t ↦ (quotCount M (Real.exp t) : ℝ)` at every `t : ℝ` for any `M`
satisfying `IsLCWeight`. -/
theorem quotCount_exp_continuousWithinAt {M : ℕ → ℝ} (hM : IsLCWeight M) (t : ℝ) :
    ContinuousWithinAt (fun u : ℝ ↦ (Ultradifferentiable.quotCount M (Real.exp u) : ℝ))
      (Set.Ici t) t := by
  have hrc := quotCount_cast_rightContinuous hM (Real.exp t)
  have hexp : ContinuousWithinAt Real.exp (Set.Ici t) t :=
    Real.continuous_exp.continuousAt.continuousWithinAt
  have hmaps : Set.MapsTo Real.exp (Set.Ici t) (Set.Ici (Real.exp t)) :=
    fun u hu ↦ Real.exp_le_exp.mpr hu
  exact hrc.comp hexp hmaps

/-- Unboundedness `t ↦ (quotCount M (Real.exp t) : ℝ) → +∞` as `t → +∞` for any `M`
satisfying `IsLCWeight`. -/
theorem quotCount_exp_tendsto_atTop {M : ℕ → ℝ} (hM : IsLCWeight M) :
    Tendsto (fun t : ℝ ↦ (Ultradifferentiable.quotCount M (Real.exp t) : ℝ)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  obtain ⟨n, hn⟩ := exists_nat_ge (max B 1)
  have hn1 : 1 ≤ n := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := (le_max_right B 1).trans hn
    exact_mod_cast h1
  refine ⟨Real.log (Ultradifferentiable.weightQuot M n), fun t ht ↦ ?_⟩
  have hle : Ultradifferentiable.weightQuot M n ≤ Real.exp t :=
    (Real.log_le_iff_le_exp (hM.weightQuot_pos n)).mp ht
  have hqc : n ≤ Ultradifferentiable.quotCount M (Real.exp t) :=
    (hM.1.le_quotCount_iff hM.2 (Real.exp t) hn1).mpr hle
  exact (le_max_left B 1).trans (hn.trans (Nat.cast_le.mpr hqc))

/-- Right-differentiability of `phiAssocWeight M` at every `t ≥ 0` with right derivative
`(quotCount M (Real.exp t) : ℝ)` for any `M` satisfying `IsLCWeight`. -/
theorem hasDerivWithinAt_phiAssocWeight {M : ℕ → ℝ} (hM : IsLCWeight M) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (phiAssocWeight M) (Ultradifferentiable.quotCount M (Real.exp t) : ℝ)
      (Set.Ioi t) t := by
  let q : ℝ → ℝ := fun u ↦ (Ultradifferentiable.quotCount M (Real.exp u) : ℝ)
  have hint : IntervalIntegrable q volume 0 t :=
    ((quotCount_exp_monotone hM).monotoneOn _).intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter q (𝓝[>] t) := by
    have hint1 : IntervalIntegrable q volume t (t + 1) :=
      ((quotCount_exp_monotone hM).monotoneOn _).intervalIntegrable
    exact AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hint1.1.aestronglyMeasurable
      (Ioc_mem_nhdsGT (by linarith : t < t + 1))
  have hd : HasDerivWithinAt (fun u ↦ ∫ s in (0 : ℝ)..u, q s) (q t) (Set.Ici t) t :=
    intervalIntegral.integral_hasDerivWithinAt_right hint hmeas
      ((quotCount_exp_continuousWithinAt hM t).mono Ioi_subset_Ici_self)
  refine (hd.congr_of_eventuallyEq ?_ (phiAssocWeight_eq_integral hM ht)).mono Ioi_subset_Ici_self
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact phiAssocWeight_eq_integral hM (ht.trans hu)

/-- Exact right derivative `nRightDeriv (phiAssocWeight M) t = (quotCount M (Real.exp t) : ℝ)`
for all `t ≥ 0` when `M` satisfies `IsLCWeight`. -/
theorem nRightDeriv_phiAssocWeight {M : ℕ → ℝ} (hM : IsLCWeight M) {t : ℝ} (ht : 0 ≤ t) :
    nRightDeriv (phiAssocWeight M) t = (Ultradifferentiable.quotCount M (Real.exp t) : ℝ) :=
  (hasDerivWithinAt_phiAssocWeight hM ht).derivWithin (uniqueDiffWithinAt_Ioi t)

end PhiAssocWeight

section FailureRemark

/-- For every `M` satisfying `IsLCWeight`, `t ↦ (quotCount M (Real.exp t) : ℝ)` fails condition
`(II)` of `IsNFunctionRightDensity` (either at `0` when `weightQuot M 1 = 1` or on an initial
interval `(0, log (weightQuot M 1))` when `1 < weightQuot M 1`). -/
theorem not_isNFunctionRightDensity_quotCount_exp {M : ℕ → ℝ} (hM : IsLCWeight M) :
    ¬ IsNFunctionRightDensity (fun t ↦ (Ultradifferentiable.quotCount M (Real.exp t) : ℝ)) := by
  intro hf
  rcases eq_or_lt_of_le (hM.one_le_weightQuot 1) with hq1 | hq1
  · have hge : 1 ≤ Ultradifferentiable.quotCount M (Real.exp 0) :=
      (hM.1.le_quotCount_iff hM.2 (Real.exp 0) le_rfl).mpr (by rw [← hq1, Real.exp_zero])
    have h0 : (Ultradifferentiable.quotCount M (Real.exp 0) : ℝ) = 0 := hf.map_zero
    have hgeR : (1 : ℝ) ≤ (Ultradifferentiable.quotCount M (Real.exp 0) : ℝ) := by
      exact_mod_cast hge
    linarith
  · let t : ℝ := Real.log (Ultradifferentiable.weightQuot M 1) / 2
    have hlog_pos : 0 < Real.log (Ultradifferentiable.weightQuot M 1) := Real.log_pos hq1
    have ht_pos : 0 < t := half_pos hlog_pos
    have hpos_val : 0 < (Ultradifferentiable.quotCount M (Real.exp t) : ℝ) := hf.pos ht_pos
    have hqc_pos : 1 ≤ Ultradifferentiable.quotCount M (Real.exp t) := by
      have hnat : 0 < Ultradifferentiable.quotCount M (Real.exp t) := by exact_mod_cast hpos_val
      exact hnat
    have hle := (hM.1.le_quotCount_iff hM.2 (Real.exp t) le_rfl).mp hqc_pos
    have hexp_lt : Real.exp t < Ultradifferentiable.weightQuot M 1 := by
      rw [← Real.exp_log (lt_trans zero_lt_one hq1)]
      exact Real.exp_lt_exp.mpr (half_lt_self hlog_pos)
    linarith

private lemma exists_pos_phiAssocWeight_eq_zero_of_one_lt_weightQuot {M : ℕ → ℝ}
    (hM : Ultradifferentiable.IsWeightSeq M) (hq1 : 1 < Ultradifferentiable.weightQuot M 1) :
    ∃ t > 0, phiAssocWeight M t = 0 := by
  let t : ℝ := Real.log (Ultradifferentiable.weightQuot M 1) / 2
  have hlog_pos : 0 < Real.log (Ultradifferentiable.weightQuot M 1) := Real.log_pos hq1
  have ht_pos : 0 < t := half_pos hlog_pos
  have hexp_le : Real.exp t ≤ Ultradifferentiable.weightQuot M 1 := by
    rw [← Real.exp_log (lt_trans zero_lt_one hq1)]
    exact Real.exp_le_exp.mpr (half_lt_self hlog_pos).le
  exact ⟨t, ht_pos, phiAssocWeight_eq_zero_of_exp_le hM ht_pos.le hexp_le⟩

/-- For every `M` satisfying `IsLCWeight`, `phiAssocWeight M` fails to be a real $N$-function
(`MeasureTheory.IsNFunction`). -/
theorem not_isNFunction_phiAssocWeight {M : ℕ → ℝ} (hM : IsLCWeight M) :
    ¬ MeasureTheory.IsNFunction (phiAssocWeight M) := by
  intro hF
  rcases eq_or_lt_of_le (hM.one_le_weightQuot 1) with hq1 | hq1
  · have hzero : nRightDeriv (phiAssocWeight M) 0 = 0 :=
      (IsNFunction.isNFunctionRightDensity_nRightDeriv hF).map_zero
    have hge : 1 ≤ Ultradifferentiable.quotCount M (Real.exp 0) :=
      (hM.1.le_quotCount_iff hM.2 (Real.exp 0) le_rfl).mpr (by rw [← hq1, Real.exp_zero])
    have hgeR : (1 : ℝ) ≤ (Ultradifferentiable.quotCount M (Real.exp 0) : ℝ) := by
      exact_mod_cast hge
    rw [nRightDeriv_phiAssocWeight hM le_rfl] at hzero
    linarith
  · obtain ⟨t, ht_pos, hphi0⟩ := exists_pos_phiAssocWeight_eq_zero_of_one_lt_weightQuot hM.1 hq1
    exact ht_pos.ne' (hF.eq_zero_iff.mp hphi0)

/-- When `weightQuot M 1 = 1`, `phiAssocWeight M t / t ≥ 1` for all `t > 0`, so the right-hand
limit of `phiAssocWeight M t / t` at `0` cannot be `0`. -/
theorem not_tendsto_phiAssocWeight_div_nhdsWithin_zero_of_weightQuot_one {M : ℕ → ℝ}
    (hM : IsLCWeight M) (hq1 : Ultradifferentiable.weightQuot M 1 = 1) :
    ¬ Tendsto (fun t ↦ phiAssocWeight M t / t) (𝓝[>] 0) (𝓝 0) := by
  intro htend
  have hM1 : M 1 = 1 := by
    rw [Ultradifferentiable.weightQuot_def, Nat.sub_self, hM.zero_eq, div_one] at hq1
    exact hq1
  have hge1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), (1 : ℝ) ≤ phiAssocWeight M t / t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hle := hM.1.le_assocWeight hM.2 (Real.exp_pos t) 1
    rw [pow_one, hM1, div_one, Real.log_exp, ← phiAssocWeight_of_nonneg M ht.le] at hle
    exact (one_le_div ht).mpr hle
  have hlim : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds htend hge1
  linarith

/-- When `1 < weightQuot M 1`, `phiAssocWeight M t / t` vanishes on a nondegenerate initial interval
`(0, log (weightQuot M 1)]`. -/
theorem phiAssocWeight_div_eq_zero_of_one_lt_weightQuot {M : ℕ → ℝ} (hM : IsLCWeight M)
    (hq1 : 1 < Ultradifferentiable.weightQuot M 1) :
    ∃ t > 0, phiAssocWeight M t / t = 0 := by
  obtain ⟨t, ht_pos, hphi0⟩ := exists_pos_phiAssocWeight_eq_zero_of_one_lt_weightQuot hM.1 hq1
  exact ⟨t, ht_pos, by rw [hphi0, zero_div]⟩

private lemma weightQuot_mono_of_pos_logConvex {M : ℕ → ℝ} (hpos : ∀ j : ℕ, 0 < M j)
    (hlc : ∀ k ≥ 1, (M k) ^ 2 ≤ M (k - 1) * M (k + 1)) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    Ultradifferentiable.weightQuot M i ≤ Ultradifferentiable.weightQuot M j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    refine ih.trans ?_
    rw [Ultradifferentiable.weightQuot_def, Ultradifferentiable.weightQuot_succ,
      div_le_div_iff₀ (hpos (m - 1)) (hpos m)]
    simpa [sq, mul_comm] using hlc m (hi.trans hm)

private lemma mul_prod_weightQuot_eq {M : ℕ → ℝ} (hpos : ∀ j : ℕ, 0 < M j) (k : ℕ) :
    M 0 * ∏ i ∈ Finset.Icc 1 k, Ultradifferentiable.weightQuot M i = M k := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by ext i; simp; omega,
      Finset.prod_insert (by simp), mul_left_comm, ih, Ultradifferentiable.weightQuot_succ,
      div_mul_cancel₀ _ (hpos n).ne']

private lemma tendsto_weightQuot_of_pos_logConvex_proper {M : ℕ → ℝ} (hpos : ∀ j : ℕ, 0 < M j)
    (hlc : ∀ k ≥ 1, (M k) ^ 2 ≤ M (k - 1) * M (k + 1))
    (hprop : Ultradifferentiable.IsProperWeight M) :
    Tendsto (Ultradifferentiable.weightQuot M) atTop atTop := by
  let C : ℝ := max (M 0) 1
  have hC1 : 1 ≤ C := le_max_right _ _
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  have hbound : ∀ k ≥ 1, (M k) ^ ((k : ℝ)⁻¹) ≤ C * Ultradifferentiable.weightQuot M k := by
    intro k hk
    have hq_pos : ∀ i : ℕ, 0 < Ultradifferentiable.weightQuot M i := fun i ↦ by
      rw [Ultradifferentiable.weightQuot_def]; exact div_pos (hpos i) (hpos (i - 1))
    have hprod_le : M k ≤ M 0 * (Ultradifferentiable.weightQuot M k) ^ k := by
      rw [← mul_prod_weightQuot_eq hpos k]
      refine mul_le_mul_of_nonneg_left ?_ (hpos 0).le
      exact (Finset.prod_le_prod₀ (fun i _ ↦ (hq_pos i).le) fun i hi ↦
        weightQuot_mono_of_pos_logConvex hpos hlc (Finset.mem_Icc.mp hi).1
          (Finset.mem_Icc.mp hi).2).trans_eq (by rw [Finset.prod_const, Nat.card_Icc]; simp)
    have hr := Real.rpow_le_rpow (hpos k).le hprod_le (by positivity : (0 : ℝ) ≤ (k : ℝ)⁻¹)
    rw [Real.mul_rpow (hpos 0).le (pow_nonneg (hq_pos k).le k), ← Real.rpow_natCast,
      ← Real.rpow_mul (hq_pos k).le,
      mul_inv_cancel₀ (Nat.cast_pos.mpr hk).ne', Real.rpow_one] at hr
    have hk1_inv : (k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hk)
    have hM0_le : (M 0) ^ ((k : ℝ)⁻¹) ≤ C := by
      have h1 := Real.rpow_le_rpow (hpos 0).le (le_max_left (M 0) 1)
        (by positivity : (0 : ℝ) ≤ (k : ℝ)⁻¹)
      have h2 := Real.rpow_le_rpow_of_exponent_le hC1 hk1_inv
      rw [Real.rpow_one] at h2
      exact h1.trans h2
    exact hr.trans (mul_le_mul_of_nonneg_right hM0_le (hq_pos k).le)
  rw [tendsto_atTop_atTop]
  intro B
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hprop (C * B)
  refine ⟨max N 1, fun k hk ↦ ?_⟩
  have h1 := hN k ((le_max_left N 1).trans hk)
  have h2 := hbound k ((le_max_right N 1).trans hk)
  exact le_of_mul_le_mul_left (h1.trans h2) hCpos

/-- Non-normalized log-convex proper weight sequences (`M 1 < M 0`) still satisfy
`1 ≤ quotCount M (Real.exp t)` for all `t ≥ 0`, so condition `(II)` fails at `t = 0`. -/
theorem one_le_quotCount_exp_of_nonnormalized {M : ℕ → ℝ} (hpos : ∀ j : ℕ, 0 < M j)
    (hlc : ∀ k ≥ 1, (M k) ^ 2 ≤ M (k - 1) * M (k + 1)) (hM10 : M 1 < M 0)
    (hprop : Ultradifferentiable.IsProperWeight M) :
    ∀ t ≥ 0, 1 ≤ Ultradifferentiable.quotCount M (Real.exp t) := by
  have htend := tendsto_weightQuot_of_pos_logConvex_proper hpos hlc hprop
  intro t ht
  let S : Set ℕ := {k : ℕ | 1 ≤ k ∧ Ultradifferentiable.weightQuot M k ≤ Real.exp t}
  have hSfin : S.Finite := by
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp htend (Real.exp t + 1)
    refine (Set.finite_Iio N).subset fun k hk ↦ ?_
    by_contra hge
    simp only [Set.mem_Iio, not_lt] at hge
    linarith [hN k hge, hk.2]
  have hmem : (1 : ℕ) ∈ S := by
    refine ⟨le_rfl, ?_⟩
    rw [Ultradifferentiable.weightQuot_def, Nat.sub_self]
    exact ((div_lt_one (hpos 0)).mpr hM10).le.trans (Real.one_le_exp ht)
  rw [Ultradifferentiable.quotCount_def]
  exact @Nat.card_pos S ⟨⟨1, hmem⟩⟩ hSfin

/-- Under the non-normalized log-convex hypotheses of `one_le_quotCount_exp_of_nonnormalized`,
`t ↦ (quotCount M (Real.exp t) : ℝ)` also fails `IsNFunctionRightDensity` at `t = 0`. -/
theorem not_isNFunctionRightDensity_quotCount_exp_of_nonnormalized {M : ℕ → ℝ}
    (hpos : ∀ j : ℕ, 0 < M j) (hlc : ∀ k ≥ 1, (M k) ^ 2 ≤ M (k - 1) * M (k + 1))
    (hM10 : M 1 < M 0) (hprop : Ultradifferentiable.IsProperWeight M) :
    ¬ IsNFunctionRightDensity (fun t ↦ (Ultradifferentiable.quotCount M (Real.exp t) : ℝ)) := by
  intro hf
  have hge := one_le_quotCount_exp_of_nonnormalized hpos hlc hM10 hprop 0 le_rfl
  have hgeR : (1 : ℝ) ≤ (Ultradifferentiable.quotCount M (Real.exp 0) : ℝ) := by exact_mod_cast hge
  linarith [hf.map_zero]

end FailureRemark

section PrincipalPartAndAssocNFunction

/-- Existence of an $N$-function having `phiAssocWeight M` as its principal part, with matching
right derivative `(quotCount M (Real.exp t) : ℝ)` for large `t`. -/
theorem exists_isNFunction_isPrincipalPart_phiAssocWeight {M : ℕ → ℝ} (hM : IsLCWeight M) :
    ∃ F : ℝ → ℝ, MeasureTheory.IsNFunction F ∧ IsPrincipalPart (phiAssocWeight M) F ∧
      ∃ t₀ > 0, ∀ t ≥ t₀, nRightDeriv F t = (Ultradifferentiable.quotCount M (Real.exp t) : ℝ) := by
  obtain ⟨F, hF, hprinc, t₀, ht₀, hderiv⟩ := principalPart_exists
    (fun t _ ↦ phiAssocWeight_nonneg hM t)
    ((phiAssocWeight_convexOn_univ hM).subset (Set.subset_univ _) (convex_Ici 0))
    (phiAssocWeight_tendsto_div_atTop hM)
  refine ⟨F, hF, hprinc, t₀, ht₀, fun t ht ↦ ?_⟩
  rw [hderiv t ht, nRightDeriv_phiAssocWeight hM (ht₀.le.trans ht)]

/-- The associated $N$-function `F_M` of a weight sequence `M`,
chosen from `exists_isNFunction_isPrincipalPart_phiAssocWeight` when `IsLCWeight M` holds and
defaulting to `fun x ↦ x ^ 2` otherwise. -/
def assocNFunction (M : ℕ → ℝ) : ℝ → ℝ := by
  classical
  exact if hM : IsLCWeight M then
    Classical.choose (exists_isNFunction_isPrincipalPart_phiAssocWeight hM)
  else fun x ↦ x ^ 2

private lemma assocNFunction_spec {M : ℕ → ℝ} (hM : IsLCWeight M) :
    MeasureTheory.IsNFunction (assocNFunction M) ∧
      IsPrincipalPart (phiAssocWeight M) (assocNFunction M) ∧
      ∃ t₀ > 0, ∀ t ≥ t₀,
        nRightDeriv (assocNFunction M) t = (Ultradifferentiable.quotCount M (Real.exp t) : ℝ) := by
  classical
  rw [assocNFunction]
  split_ifs
  exact Classical.choose_spec (exists_isNFunction_isPrincipalPart_phiAssocWeight hM)

/-- When `M` satisfies `IsLCWeight`, `assocNFunction M` is an $N$-function. -/
theorem assocNFunction_isNFunction {M : ℕ → ℝ} (hM : IsLCWeight M) :
    MeasureTheory.IsNFunction (assocNFunction M) :=
  (assocNFunction_spec hM).1

/-- When `M` satisfies `IsLCWeight`, `phiAssocWeight M` is the principal part of
`assocNFunction M`. -/
theorem isPrincipalPart_phiAssocWeight_assocNFunction {M : ℕ → ℝ} (hM : IsLCWeight M) :
    IsPrincipalPart (phiAssocWeight M) (assocNFunction M) :=
  (assocNFunction_spec hM).2.1

/-- Universal equivalence bounds: for any `M` satisfying `IsLCWeight`
and any $N$-function `F` with `IsPrincipalPart (phiAssocWeight M) F`, `F` and `phiAssocWeight M`
differ by bounded constants on `[0, ∞)`, satisfy `F t / phiAssocWeight M t → 1`, and are both
`OrliczEquivC`- and `OrliczEquiv`-equivalent. -/
theorem equiv_bounds_of_isPrincipalPart_phiAssocWeight {M : ℕ → ℝ} (hM : IsLCWeight M)
    {F : ℝ → ℝ} (hF : MeasureTheory.IsNFunction F)
    (hprinc : IsPrincipalPart (phiAssocWeight M) F) :
    (∃ C ≥ (1 : ℝ), ∃ D ≥ (1 : ℝ),
        ∀ t ≥ 0, phiAssocWeight M t - C ≤ F t ∧ F t ≤ phiAssocWeight M t + D) ∧
      Tendsto (fun t ↦ F t / phiAssocWeight M t) atTop (𝓝 1) ∧
      OrliczEquivC F (phiAssocWeight M) ∧ OrliczEquiv F (phiAssocWeight M) :=
  principalPart_equiv_bounds (fun t _ ↦ phiAssocWeight_nonneg hM t)
    ((phiAssocWeight_convexOn_univ hM).subset (Set.subset_univ _) (convex_Ici 0))
    (phiAssocWeight_tendsto_div_atTop hM) hF hprinc

/-- Principal-part equivalence bounds specialized to `assocNFunction M`. -/
theorem assocNFunction_equiv_bounds {M : ℕ → ℝ} (hM : IsLCWeight M) :
    (∃ C ≥ (1 : ℝ), ∃ D ≥ (1 : ℝ),
        ∀ t ≥ 0, phiAssocWeight M t - C ≤ assocNFunction M t ∧
          assocNFunction M t ≤ phiAssocWeight M t + D) ∧
      Tendsto (fun t ↦ assocNFunction M t / phiAssocWeight M t) atTop (𝓝 1) ∧
      OrliczEquivC (assocNFunction M) (phiAssocWeight M) ∧
      OrliczEquiv (assocNFunction M) (phiAssocWeight M) :=
  equiv_bounds_of_isPrincipalPart_phiAssocWeight hM (assocNFunction_isNFunction hM)
    (isPrincipalPart_phiAssocWeight_assocNFunction hM)

/-- Any two $N$-functions sharing `phiAssocWeight M` as their principal part are both
`OrliczEquivC`- and `OrliczEquiv`-equivalent. -/
theorem orliczEquiv_of_isPrincipalPart_phiAssocWeight {M : ℕ → ℝ} (hM : IsLCWeight M)
    {F₁ F₂ : ℝ → ℝ} (hF₁ : MeasureTheory.IsNFunction F₁) (hF₂ : MeasureTheory.IsNFunction F₂)
    (hp₁ : IsPrincipalPart (phiAssocWeight M) F₁)
    (hp₂ : IsPrincipalPart (phiAssocWeight M) F₂) :
    OrliczEquivC F₁ F₂ ∧ OrliczEquiv F₁ F₂ := by
  have hb₁ := equiv_bounds_of_isPrincipalPart_phiAssocWeight hM hF₁ hp₁
  have hb₂ := equiv_bounds_of_isPrincipalPart_phiAssocWeight hM hF₂ hp₂
  exact ⟨hb₁.2.2.1.trans hb₂.2.2.1.symm, hb₁.2.2.2.trans hb₂.2.2.2.symm⟩

/-- Universal right-derivative equality: for any `M` satisfying `IsLCWeight`
and any `F : ℝ → ℝ` with `IsPrincipalPart (phiAssocWeight M) F`, the right derivative of `F` agrees
with `(quotCount M (Real.exp t) : ℝ)` for all sufficiently large `t`. -/
theorem rightDeriv_eq_quotCount_of_isPrincipalPart_phiAssocWeight {M : ℕ → ℝ} (hM : IsLCWeight M)
    {F : ℝ → ℝ} (hprinc : IsPrincipalPart (phiAssocWeight M) F) :
    ∃ t₀ > 0, ∀ t ≥ t₀, nRightDeriv F t = (Ultradifferentiable.quotCount M (Real.exp t) : ℝ) := by
  obtain ⟨t₀, ht₀, hFQ⟩ := (isPrincipalPart_iff).mp hprinc
  refine ⟨t₀, ht₀, fun t ht ↦ ?_⟩
  have hderiv : HasDerivWithinAt F (Ultradifferentiable.quotCount M (Real.exp t) : ℝ)
      (Set.Ioi t) t := by
    refine (hasDerivWithinAt_phiAssocWeight hM (ht₀.le.trans ht)).congr_of_eventuallyEq ?_
      (hFQ t ht).symm
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact (hFQ u (ht.trans hu.le)).symm
  rw [nRightDeriv_apply]
  exact hderiv.derivWithin (uniqueDiffWithinAt_Ioi t)

/-- Right-derivative equality specialized to `assocNFunction M`:
`nRightDeriv (assocNFunction M) t = (quotCount M (Real.exp t) : ℝ)` for large `t`. -/
theorem assocNFunction_rightDeriv_eq_quotCount {M : ℕ → ℝ} (hM : IsLCWeight M) :
    ∃ t₀ > 0, ∀ t ≥ t₀,
      nRightDeriv (assocNFunction M) t = (Ultradifferentiable.quotCount M (Real.exp t) : ℝ) :=
  (assocNFunction_spec hM).2.2

end PrincipalPartAndAssocNFunction

section BigORelationCor

/-- Symmetry of `IsPrincipalPart`. -/
theorem IsPrincipalPart.symm {Q F : ℝ → ℝ} (h : IsPrincipalPart Q F) : IsPrincipalPart F Q := by
  obtain ⟨t₀, ht₀, hQF⟩ := (isPrincipalPart_iff).mp h
  exact (isPrincipalPart_iff).mpr ⟨t₀, ht₀, fun t ht ↦ (hQF t ht).symm⟩

private lemma orliczPreceqC_of_isPrincipalPart {A₁ B₁ A₂ B₂ : ℝ → ℝ}
    (h₁ : IsPrincipalPart B₁ A₁) (h₂ : IsPrincipalPart B₂ A₂)
    (hpre : OrliczPreceqC A₁ A₂) : OrliczPreceqC B₁ B₂ := by
  obtain ⟨t₁, _, hAB₁⟩ := (isPrincipalPart_iff).mp h₁
  obtain ⟨t₂, _, hAB₂⟩ := (isPrincipalPart_iff).mp h₂
  obtain ⟨K, hK, t₀, ht₀, hle⟩ := (orliczPreceqC_iff).mp hpre
  refine (orliczPreceqC_iff).mpr ⟨K, hK, max t₀ (max t₁ (t₂ / K)),
    lt_max_of_lt_left ht₀, fun t ht ↦ ?_⟩
  have ht₀' : t₀ ≤ t := (le_max_left _ _).trans ht
  have ht₁' : t₁ ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans ht
  have ht₂' : t₂ ≤ K * t :=
    (div_le_iff₀' hK).mp (((le_max_right _ _).trans (le_max_right _ _)).trans ht)
  rw [hAB₁ t ht₁', hAB₂ (K * t) ht₂']
  exact hle t ht₀'

private lemma orliczPreceq_of_isPrincipalPart {A₁ B₁ A₂ B₂ : ℝ → ℝ}
    (h₁ : IsPrincipalPart B₁ A₁) (h₂ : IsPrincipalPart B₂ A₂)
    (hpre : OrliczPreceq A₁ A₂) : OrliczPreceq B₁ B₂ := by
  obtain ⟨t₁, _, hAB₁⟩ := (isPrincipalPart_iff).mp h₁
  obtain ⟨t₂, _, hAB₂⟩ := (isPrincipalPart_iff).mp h₂
  obtain ⟨t₀, ht₀, K, hK, hle⟩ := (orliczPreceq_iff).mp hpre
  refine (orliczPreceq_iff).mpr ⟨max t₀ (max t₁ t₂), lt_max_of_lt_left ht₀, K, hK, fun t ht ↦ ?_⟩
  rw [hAB₁ t (((le_max_left _ _).trans (le_max_right _ _)).trans ht),
    hAB₂ t (((le_max_right _ _).trans (le_max_right _ _)).trans ht)]
  exact hle t ((le_max_left _ _).trans ht)

private lemma orliczEssStronger_of_isPrincipalPart {A₁ B₁ A₂ B₂ : ℝ → ℝ}
    (h₁ : IsPrincipalPart B₁ A₁) (h₂ : IsPrincipalPart B₂ A₂)
    (hstrong : OrliczEssStronger A₁ A₂) : OrliczEssStronger B₁ B₂ := by
  obtain ⟨t₁, _, hAB₁⟩ := (isPrincipalPart_iff).mp h₁
  obtain ⟨t₂, _, hAB₂⟩ := (isPrincipalPart_iff).mp h₂
  intro K hK
  obtain ⟨t₀, ht₀, hle⟩ := hstrong K hK
  refine ⟨max t₀ (max t₁ (t₂ / K)), lt_max_of_lt_left ht₀, fun t ht ↦ ?_⟩
  rw [hAB₁ t (((le_max_left _ _).trans (le_max_right _ _)).trans ht),
    hAB₂ (K * t) ((div_le_iff₀' hK).mp (((le_max_right _ _).trans (le_max_right _ _)).trans ht))]
  exact hle t ((le_max_left _ _).trans ht)

private lemma orliczCompStronger_of_isPrincipalPart {A₁ B₁ A₂ B₂ : ℝ → ℝ}
    (h₁ : IsPrincipalPart B₁ A₁) (h₂ : IsPrincipalPart B₂ A₂)
    (hstrong : OrliczCompStronger A₁ A₂) : OrliczCompStronger B₁ B₂ := by
  obtain ⟨t₁, _, hAB₁⟩ := (isPrincipalPart_iff).mp h₁
  obtain ⟨t₂, _, hAB₂⟩ := (isPrincipalPart_iff).mp h₂
  intro ε hε
  obtain ⟨K, hK, t₀, ht₀, hle⟩ := hstrong ε hε
  refine ⟨K, hK, max t₀ (max t₁ (t₂ / ε)), lt_max_of_lt_left ht₀, fun t ht ↦ ?_⟩
  rw [hAB₁ t (((le_max_left _ _).trans (le_max_right _ _)).trans ht),
    hAB₂ (ε * t) ((div_le_iff₀' hε).mp (((le_max_right _ _).trans (le_max_right _ _)).trans ht))]
  exact hle t ((le_max_left _ _).trans ht)

private lemma orliczRapidlyInc_of_isPrincipalPart {A₁ B₁ A₂ B₂ : ℝ → ℝ}
    (h₁ : IsPrincipalPart B₁ A₁) (h₂ : IsPrincipalPart B₂ A₂)
    (hrap : OrliczRapidlyInc A₁ A₂) : OrliczRapidlyInc B₁ B₂ := by
  obtain ⟨t₁, _, hAB₁⟩ := (isPrincipalPart_iff).mp h₁
  obtain ⟨t₂, _, hAB₂⟩ := (isPrincipalPart_iff).mp h₂
  intro ε hε
  obtain ⟨δ, hδ, t₀, ht₀, hle⟩ := hrap ε hε
  refine ⟨δ, hδ, max t₀ (max (t₁ / δ) t₂), lt_max_of_lt_left ht₀, fun t ht ↦ ?_⟩
  rw [hAB₁ (δ * t) ((div_le_iff₀' hδ).mp (((le_max_left _ _).trans (le_max_right _ _)).trans ht)),
    hAB₂ t (((le_max_right _ _).trans (le_max_right _ _)).trans ht)]
  exact hle t ((le_max_left _ _).trans ht)

/-- Congruence of `OrliczPreceqC` under principal-part equivalence. -/
theorem IsPrincipalPart.orliczPreceqC_iff {Q₁ F₁ Q₂ F₂ : ℝ → ℝ}
    (h₁ : IsPrincipalPart Q₁ F₁) (h₂ : IsPrincipalPart Q₂ F₂) :
    OrliczPreceqC F₁ F₂ ↔ OrliczPreceqC Q₁ Q₂ :=
  ⟨orliczPreceqC_of_isPrincipalPart h₁ h₂, orliczPreceqC_of_isPrincipalPart h₁.symm h₂.symm⟩

/-- Congruence of `OrliczEquivC` under principal-part equivalence. -/
theorem IsPrincipalPart.orliczEquivC_iff {Q₁ F₁ Q₂ F₂ : ℝ → ℝ}
    (h₁ : IsPrincipalPart Q₁ F₁) (h₂ : IsPrincipalPart Q₂ F₂) :
    OrliczEquivC F₁ F₂ ↔ OrliczEquivC Q₁ Q₂ := by
  rw [Papers.arxiv_2301_11594.orliczEquivC_iff, Papers.arxiv_2301_11594.orliczEquivC_iff,
    h₁.orliczPreceqC_iff h₂, h₂.orliczPreceqC_iff h₁]

/-- Congruence of `OrliczPreceq` under principal-part equivalence. -/
theorem IsPrincipalPart.orliczPreceq_iff {Q₁ F₁ Q₂ F₂ : ℝ → ℝ}
    (h₁ : IsPrincipalPart Q₁ F₁) (h₂ : IsPrincipalPart Q₂ F₂) :
    OrliczPreceq F₁ F₂ ↔ OrliczPreceq Q₁ Q₂ :=
  ⟨orliczPreceq_of_isPrincipalPart h₁ h₂, orliczPreceq_of_isPrincipalPart h₁.symm h₂.symm⟩

/-- Congruence of `OrliczEquiv` under principal-part equivalence. -/
theorem IsPrincipalPart.orliczEquiv_iff {Q₁ F₁ Q₂ F₂ : ℝ → ℝ}
    (h₁ : IsPrincipalPart Q₁ F₁) (h₂ : IsPrincipalPart Q₂ F₂) :
    OrliczEquiv F₁ F₂ ↔ OrliczEquiv Q₁ Q₂ := by
  rw [Papers.arxiv_2301_11594.orliczEquiv_iff, Papers.arxiv_2301_11594.orliczEquiv_iff,
    h₁.orliczPreceq_iff h₂, h₂.orliczPreceq_iff h₁]

/-- Congruence of `OrliczEssStronger` under principal-part equivalence. -/
theorem IsPrincipalPart.orliczEssStronger_iff {Q₁ F₁ Q₂ F₂ : ℝ → ℝ}
    (h₁ : IsPrincipalPart Q₁ F₁) (h₂ : IsPrincipalPart Q₂ F₂) :
    OrliczEssStronger F₁ F₂ ↔ OrliczEssStronger Q₁ Q₂ :=
  ⟨orliczEssStronger_of_isPrincipalPart h₁ h₂, orliczEssStronger_of_isPrincipalPart h₁.symm h₂.symm⟩

/-- Congruence of `OrliczCompStronger` under principal-part equivalence. -/
theorem IsPrincipalPart.orliczCompStronger_iff {Q₁ F₁ Q₂ F₂ : ℝ → ℝ}
    (h₁ : IsPrincipalPart Q₁ F₁) (h₂ : IsPrincipalPart Q₂ F₂) :
    OrliczCompStronger F₁ F₂ ↔ OrliczCompStronger Q₁ Q₂ :=
  ⟨orliczCompStronger_of_isPrincipalPart h₁ h₂,
    orliczCompStronger_of_isPrincipalPart h₁.symm h₂.symm⟩

/-- Congruence of `OrliczRapidlyInc` under principal-part equivalence. -/
theorem IsPrincipalPart.orliczRapidlyInc_iff {Q₁ F₁ Q₂ F₂ : ℝ → ℝ}
    (h₁ : IsPrincipalPart Q₁ F₁) (h₂ : IsPrincipalPart Q₂ F₂) :
    OrliczRapidlyInc F₁ F₂ ↔ OrliczRapidlyInc Q₁ Q₂ :=
  ⟨orliczRapidlyInc_of_isPrincipalPart h₁ h₂, orliczRapidlyInc_of_isPrincipalPart h₁.symm h₂.symm⟩

/-- Congruence of `OrliczLittleO` under principal-part equivalence. -/
theorem IsPrincipalPart.orliczLittleO_iff {Q₁ F₁ Q₂ F₂ : ℝ → ℝ}
    (h₁ : IsPrincipalPart Q₁ F₁) (h₂ : IsPrincipalPart Q₂ F₂) :
    OrliczLittleO F₁ F₂ ↔ OrliczLittleO Q₁ Q₂ := by
  obtain ⟨t₁, _, hQF₁⟩ := (isPrincipalPart_iff).mp h₁
  obtain ⟨t₂, _, hQF₂⟩ := (isPrincipalPart_iff).mp h₂
  have hev₁ : Q₁ =ᶠ[atTop] F₁ := eventually_atTop.mpr ⟨t₁, hQF₁⟩
  have hev₂ : Q₂ =ᶠ[atTop] F₂ := eventually_atTop.mpr ⟨t₂, hQF₂⟩
  rw [Papers.arxiv_2301_11594.orliczLittleO_iff, Papers.arxiv_2301_11594.orliczLittleO_iff]
  exact ⟨fun h ↦ h.congr' hev₂.symm hev₁.symm, fun h ↦ h.congr' hev₂ hev₁⟩

/-- Equivalence of `OrliczPreceqC` between `assocNFunction` and `phiAssocWeight`:
`F_M ≼_c F_L ↔ φ_{ω_M} ≼_c φ_{ω_L}`. -/
theorem assocNFunction_orliczPreceqC_iff {M L : ℕ → ℝ} (hM : IsLCWeight M) (hL : IsLCWeight L) :
    OrliczPreceqC (assocNFunction M) (assocNFunction L) ↔
      OrliczPreceqC (phiAssocWeight M) (phiAssocWeight L) :=
  (isPrincipalPart_phiAssocWeight_assocNFunction hM).orliczPreceqC_iff
    (isPrincipalPart_phiAssocWeight_assocNFunction hL)

/-- Equivalence of `OrliczEquivC` between `assocNFunction` and `phiAssocWeight`:
`F_M ∼_c F_L ↔ φ_{ω_M} ∼_c φ_{ω_L}`. -/
theorem assocNFunction_orliczEquivC_iff {M L : ℕ → ℝ} (hM : IsLCWeight M) (hL : IsLCWeight L) :
    OrliczEquivC (assocNFunction M) (assocNFunction L) ↔
      OrliczEquivC (phiAssocWeight M) (phiAssocWeight L) :=
  (isPrincipalPart_phiAssocWeight_assocNFunction hM).orliczEquivC_iff
    (isPrincipalPart_phiAssocWeight_assocNFunction hL)

/-- Equivalence of `OrliczPreceq` between `assocNFunction` and `phiAssocWeight`:
`F_M ≼ F_L ↔ φ_{ω_M} ≼ φ_{ω_L}`. -/
theorem assocNFunction_orliczPreceq_iff {M L : ℕ → ℝ} (hM : IsLCWeight M) (hL : IsLCWeight L) :
    OrliczPreceq (assocNFunction M) (assocNFunction L) ↔
      OrliczPreceq (phiAssocWeight M) (phiAssocWeight L) :=
  (isPrincipalPart_phiAssocWeight_assocNFunction hM).orliczPreceq_iff
    (isPrincipalPart_phiAssocWeight_assocNFunction hL)

/-- Equivalence of `OrliczEquiv` between `assocNFunction` and `phiAssocWeight`:
`F_M ∼ F_L ↔ φ_{ω_M} ∼ φ_{ω_L}`. -/
theorem assocNFunction_orliczEquiv_iff {M L : ℕ → ℝ} (hM : IsLCWeight M) (hL : IsLCWeight L) :
    OrliczEquiv (assocNFunction M) (assocNFunction L) ↔
      OrliczEquiv (phiAssocWeight M) (phiAssocWeight L) :=
  (isPrincipalPart_phiAssocWeight_assocNFunction hM).orliczEquiv_iff
    (isPrincipalPart_phiAssocWeight_assocNFunction hL)

/-- Equivalence of `OrliczEssStronger` between `assocNFunction` and `phiAssocWeight`:
`F_M ≼≼_c F_L ↔ φ_{ω_M} ≼≼_c φ_{ω_L}`. -/
theorem assocNFunction_orliczEssStronger_iff {M L : ℕ → ℝ} (hM : IsLCWeight M)
    (hL : IsLCWeight L) :
    OrliczEssStronger (assocNFunction M) (assocNFunction L) ↔
      OrliczEssStronger (phiAssocWeight M) (phiAssocWeight L) :=
  (isPrincipalPart_phiAssocWeight_assocNFunction hM).orliczEssStronger_iff
    (isPrincipalPart_phiAssocWeight_assocNFunction hL)

/-- Equivalence of `OrliczCompStronger` between `assocNFunction` and `phiAssocWeight`:
`F_L` is completely stronger than `F_M` iff `φ_{ω_L}` is completely stronger than `φ_{ω_M}`. -/
theorem assocNFunction_orliczCompStronger_iff {M L : ℕ → ℝ} (hM : IsLCWeight M)
    (hL : IsLCWeight L) :
    OrliczCompStronger (assocNFunction M) (assocNFunction L) ↔
      OrliczCompStronger (phiAssocWeight M) (phiAssocWeight L) :=
  (isPrincipalPart_phiAssocWeight_assocNFunction hM).orliczCompStronger_iff
    (isPrincipalPart_phiAssocWeight_assocNFunction hL)

/-- Equivalence of `OrliczRapidlyInc` between `assocNFunction` and `phiAssocWeight`:
`F_L` increases more rapidly than `F_M` iff `φ_{ω_L}` increases more rapidly than `φ_{ω_M}`. -/
theorem assocNFunction_orliczRapidlyInc_iff {M L : ℕ → ℝ} (hM : IsLCWeight M) (hL : IsLCWeight L) :
    OrliczRapidlyInc (assocNFunction M) (assocNFunction L) ↔
      OrliczRapidlyInc (phiAssocWeight M) (phiAssocWeight L) :=
  (isPrincipalPart_phiAssocWeight_assocNFunction hM).orliczRapidlyInc_iff
    (isPrincipalPart_phiAssocWeight_assocNFunction hL)

/-- Equivalence of `OrliczLittleO` between `assocNFunction` and `phiAssocWeight`:
`F_M ◁ F_L ↔ φ_{ω_M} ◁ φ_{ω_L}`. -/
theorem assocNFunction_orliczLittleO_iff {M L : ℕ → ℝ} (hM : IsLCWeight M) (hL : IsLCWeight L) :
    OrliczLittleO (assocNFunction M) (assocNFunction L) ↔
      OrliczLittleO (phiAssocWeight M) (phiAssocWeight L) :=
  (isPrincipalPart_phiAssocWeight_assocNFunction hM).orliczLittleO_iff
    (isPrincipalPart_phiAssocWeight_assocNFunction hL)

end BigORelationCor

section YoungAndOrliczClasses

/-- Real-valued Young function: even, convex on `ℝ`, normalized
(`F 0 = 0`), nonnegative everywhere, and tending to `+∞` at `+∞`. -/
def IsYoungFunReal (F : ℝ → ℝ) : Prop :=
  Function.Even F ∧ ConvexOn ℝ Set.univ F ∧ F 0 = 0 ∧ (∀ x, 0 ≤ F x) ∧ Tendsto F atTop atTop

theorem isYoungFunReal_def (F : ℝ → ℝ) :
    IsYoungFunReal F =
      (Function.Even F ∧ ConvexOn ℝ Set.univ F ∧ F 0 = 0 ∧ (∀ x, 0 ≤ F x) ∧
        Tendsto F atTop atTop) := rfl

@[simp, grind =]
theorem isYoungFunReal_iff {F : ℝ → ℝ} :
    IsYoungFunReal F ↔
      Function.Even F ∧ ConvexOn ℝ Set.univ F ∧ F 0 = 0 ∧ (∀ x, 0 ≤ F x) ∧
        Tendsto F atTop atTop := Iff.rfl

theorem IsYoungFunReal.even {F : ℝ → ℝ} (hF : IsYoungFunReal F) : Function.Even F := hF.1
theorem IsYoungFunReal.map_neg {F : ℝ → ℝ} (hF : IsYoungFunReal F) (t : ℝ) : F (-t) = F t := hF.1 t

theorem IsYoungFunReal.abs {F : ℝ → ℝ} (hF : IsYoungFunReal F) (t : ℝ) : F |t| = F t :=
  (le_or_gt 0 t).elim (fun h ↦ by rw [abs_of_nonneg h])
    (fun h ↦ by rw [abs_of_neg h, hF.map_neg])

theorem IsYoungFunReal.convexOn {F : ℝ → ℝ} (hF : IsYoungFunReal F) : ConvexOn ℝ Set.univ F :=
  hF.2.1

theorem IsYoungFunReal.map_zero {F : ℝ → ℝ} (hF : IsYoungFunReal F) : F 0 = 0 := hF.2.2.1
theorem IsYoungFunReal.nonneg {F : ℝ → ℝ} (hF : IsYoungFunReal F) (x : ℝ) : 0 ≤ F x := hF.2.2.2.1 x

theorem IsYoungFunReal.tendsto_atTop {F : ℝ → ℝ} (hF : IsYoungFunReal F) :
    Tendsto F atTop atTop := hF.2.2.2.2

/-- Continuity on `ℝ` of any `IsYoungFunReal` function. -/
theorem IsYoungFunReal.continuous {F : ℝ → ℝ} (hF : IsYoungFunReal F) : Continuous F :=
  continuousOn_univ.mp (hF.convexOn.continuousOn isOpen_univ)

/-- Monotonicity on `[0, ∞)` of any `IsYoungFunReal` function. -/
theorem IsYoungFunReal.monotoneOn {F : ℝ → ℝ} (hF : IsYoungFunReal F) :
    MonotoneOn F (Set.Ici 0) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le (ha.trans hab) with h0 | hb_pos
  · have ha0 : a = 0 := le_antisymm (hab.trans h0.symm.le) ha
    rw [ha0, ← h0]
  · have hmul := convexOn_mul_le_of_le_one (hF.convexOn.subset (Set.subset_univ _) (convex_Ici 0))
      hF.map_zero (div_nonneg ha hb_pos.le) ((div_le_one hb_pos).mpr hab) hb_pos.le
    rw [div_mul_cancel₀ a hb_pos.ne'] at hmul
    exact hmul.trans (mul_le_of_le_one_left (hF.nonneg b) ((div_le_one hb_pos).mpr hab))

/-- Strong real-valued Young function: a real Young function
that is continuous and strictly positive on `(0, ∞)`. -/
def IsStrongYoungFun (F : ℝ → ℝ) : Prop :=
  IsYoungFunReal F ∧ Continuous F ∧ ∀ t > 0, 0 < F t

theorem isStrongYoungFun_def (F : ℝ → ℝ) :
    IsStrongYoungFun F = (IsYoungFunReal F ∧ Continuous F ∧ ∀ t > 0, 0 < F t) := rfl

@[simp, grind =]
theorem isStrongYoungFun_iff {F : ℝ → ℝ} :
    IsStrongYoungFun F ↔ IsYoungFunReal F ∧ Continuous F ∧ ∀ t > 0, 0 < F t := Iff.rfl

theorem IsStrongYoungFun.isYoungFunReal {F : ℝ → ℝ} (hF : IsStrongYoungFun F) :
    IsYoungFunReal F := hF.1

theorem IsStrongYoungFun.continuous {F : ℝ → ℝ} (hF : IsStrongYoungFun F) : Continuous F := hF.2.1

theorem IsStrongYoungFun.pos_of_pos {F : ℝ → ℝ} (hF : IsStrongYoungFun F) {t : ℝ} (ht : 0 < t) :
    0 < F t := hF.2.2 t ht

/-- Strict positivity of a strong Young function at every nonzero point. -/
theorem IsStrongYoungFun.pos_of_ne_zero {F : ℝ → ℝ} (hF : IsStrongYoungFun F) {t : ℝ}
    (ht : t ≠ 0) : 0 < F t := by
  rw [← hF.isYoungFunReal.abs t]
  exact hF.pos_of_pos (abs_pos.mpr ht)

/-- Zero characterization `F t = 0 ↔ t = 0` for a strong Young function. -/
theorem IsStrongYoungFun.eq_zero_iff {F : ℝ → ℝ} (hF : IsStrongYoungFun F) {t : ℝ} :
    F t = 0 ↔ t = 0 :=
  ⟨fun h0 ↦ by_contra fun ht ↦ (hF.pos_of_ne_zero ht).ne' h0,
    fun ht ↦ ht ▸ hF.isYoungFunReal.map_zero⟩

/-- Real-valued Orlicz function: a real Young function that
is not identically zero (equivalently, strictly positive at some `t > 0`). -/
def IsOrliczFunReal (F : ℝ → ℝ) : Prop :=
  IsYoungFunReal F ∧ ∃ t > 0, 0 < F t

theorem isOrliczFunReal_def (F : ℝ → ℝ) :
    IsOrliczFunReal F = (IsYoungFunReal F ∧ ∃ t > 0, 0 < F t) := rfl

@[simp, grind =]
theorem isOrliczFunReal_iff {F : ℝ → ℝ} :
    IsOrliczFunReal F ↔ IsYoungFunReal F ∧ ∃ t > 0, 0 < F t := Iff.rfl

theorem IsOrliczFunReal.isYoungFunReal {F : ℝ → ℝ} (hF : IsOrliczFunReal F) :
    IsYoungFunReal F := hF.1

theorem IsOrliczFunReal.exists_pos {F : ℝ → ℝ} (hF : IsOrliczFunReal F) :
    ∃ t > 0, 0 < F t := hF.2

/-- Every $N$-function is a strong Young function. -/
theorem IsNFunction.isStrongYoungFun {F : ℝ → ℝ} (hF : MeasureTheory.IsNFunction F) :
    IsStrongYoungFun F :=
  ⟨⟨hF.even, hF.convexOn, hF.map_zero, hF.nonneg, hF.tendsto_atTop⟩, hF.continuous,
    fun _ ht ↦ hF.pos_of_ne_zero ht.ne'⟩

/-- Every strong Young function is an Orlicz function. -/
theorem IsStrongYoungFun.isOrliczFunReal {F : ℝ → ℝ} (hF : IsStrongYoungFun F) :
    IsOrliczFunReal F :=
  ⟨hF.isYoungFunReal, 1, zero_lt_one, hF.pos_of_pos zero_lt_one⟩

/-- For every `M` satisfying `IsLCWeight`, `phiAssocWeight M` is a real Young function. -/
theorem IsLCWeight.isYoungFunReal_phiAssocWeight {M : ℕ → ℝ} (hM : IsLCWeight M) :
    IsYoungFunReal (phiAssocWeight M) :=
  ⟨phiAssocWeight_even M, phiAssocWeight_convexOn_univ hM, phiAssocWeight_zero hM.1,
    phiAssocWeight_nonneg hM, phiAssocWeight_tendsto_atTop hM⟩

/-- For every `M` satisfying `IsLCWeight`, `phiAssocWeight M` is a real Orlicz function. -/
theorem IsLCWeight.isOrliczFunReal_phiAssocWeight {M : ℕ → ℝ} (hM : IsLCWeight M) :
    IsOrliczFunReal (phiAssocWeight M) := by
  refine ⟨hM.isYoungFunReal_phiAssocWeight, ?_⟩
  exact (((phiAssocWeight_tendsto_atTop hM).eventually (eventually_gt_atTop (0 : ℝ))).and
    (eventually_gt_atTop (0 : ℝ))).exists.imp fun _ ⟨hphi, ht⟩ ↦ ⟨ht, hphi⟩

/-- For `M` satisfying `IsLCWeight`, `phiAssocWeight M` is a strong Young function if and only if
`Ultradifferentiable.weightQuot M 1 = 1`. -/
theorem IsLCWeight.isStrongYoungFun_phiAssocWeight_iff {M : ℕ → ℝ} (hM : IsLCWeight M) :
    IsStrongYoungFun (phiAssocWeight M) ↔ Ultradifferentiable.weightQuot M 1 = 1 := by
  constructor
  · intro hS
    rcases eq_or_lt_of_le (hM.one_le_weightQuot 1) with hq1 | hq1
    · exact hq1.symm
    · obtain ⟨t, ht_pos, hphi0⟩ := exists_pos_phiAssocWeight_eq_zero_of_one_lt_weightQuot hM.1 hq1
      linarith [hS.pos_of_pos ht_pos]
  · intro hq1
    refine ⟨hM.isYoungFunReal_phiAssocWeight, phiAssocWeight_continuous hM, fun t ht ↦ ?_⟩
    have hM1 : M 1 = 1 := by
      rw [Ultradifferentiable.weightQuot_def, Nat.sub_self, hM.zero_eq, div_one] at hq1
      exact hq1
    have hle := hM.1.le_assocWeight hM.2 (Real.exp_pos t) 1
    rw [pow_one, hM1, div_one, Real.log_exp, ← phiAssocWeight_of_nonneg M ht.le] at hle
    exact ht.trans_le hle

/-- Strict separation of `IsStrongYoungFun` and `MeasureTheory.IsNFunction`,
witnessed by `phiAssocWeight (gevreySeq 1)`. -/
theorem exists_isStrongYoungFun_not_isNFunction :
    ∃ F : ℝ → ℝ, IsStrongYoungFun F ∧ ¬ MeasureTheory.IsNFunction F := by
  have hG : IsLCWeight (gevreySeq 1) := isLCWeight_gevreySeq zero_lt_one
  have hq1 : Ultradifferentiable.weightQuot (gevreySeq 1) 1 = 1 := by
    rw [weightQuot_gevreySeq 1 le_rfl]; norm_num
  exact ⟨phiAssocWeight (gevreySeq 1), hG.isStrongYoungFun_phiAssocWeight_iff.mpr hq1,
    not_isNFunction_phiAssocWeight hG⟩

/-- Strict separation of `IsOrliczFunReal` and `IsStrongYoungFun`,
witnessed by `phiAssocWeight (qPowSeq 2 2)`. -/
theorem exists_isOrliczFunReal_not_isStrongYoungFun :
    ∃ F : ℝ → ℝ, IsOrliczFunReal F ∧ ¬ IsStrongYoungFun F := by
  have hQ : IsLCWeight (qPowSeq 2 2) := isLCWeight_qPowSeq one_lt_two one_lt_two
  have hq1 : Ultradifferentiable.weightQuot (qPowSeq 2 2) 1 ≠ 1 := by
    rw [weightQuot_qPowSeq zero_lt_two 2 le_rfl]
    norm_num
  exact ⟨phiAssocWeight (qPowSeq 2 2), hQ.isOrliczFunReal_phiAssocWeight,
    fun hS ↦ hq1 (hQ.isStrongYoungFun_phiAssocWeight_iff.mp hS)⟩

end YoungAndOrliczClasses

end

end Papers.arxiv_2301_11594
