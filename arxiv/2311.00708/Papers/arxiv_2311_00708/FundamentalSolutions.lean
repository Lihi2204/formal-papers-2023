module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vina Apriliani, Masato Kimura, Hiroshi
   Ohtsuka, "Two-step minimization approach to Sobolev-type inequality with bounded potential in
   1D", arXiv:2311.00708, https://arxiv.org/abs/2311.00708. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CaratheodorySecondOrder
public import Papers.arxiv_2311_00708.GreenAndRatios

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Decaying Fundamental Solutions `φ_±` of `-u'' + V u = 0`

Formalizes Theorem `\label{phipm}` (`\eqref{ivp}`, `\eqref{phi+}`, `\eqref{phi-}`,
`\eqref{uax}`) of Vina Apriliani, Masato Kimura, and Hiroshi Ohtsuka, *Two-step minimization
approach to Sobolev-type inequality with bounded potential in 1D* (`arXiv:2311.00708`,
Section 3, L534–689).

## Main declarations

* `Papers.arxiv_2311_00708.fundSolPlus`, `Papers.arxiv_2311_00708.fundSolMinus`,
  `Papers.arxiv_2311_00708.isSecondOrderMildSol_fundSolPlus`,
  `Papers.arxiv_2311_00708.isSecondOrderMildSol_fundSolMinus`,
  `Papers.arxiv_2311_00708.memWkpLocReal_two_fundSolPlus`,
  `Papers.arxiv_2311_00708.memWkpLocReal_two_fundSolMinus`,
  `Papers.arxiv_2311_00708.tendsto_fundSolPlus_atTop`,
  `Papers.arxiv_2311_00708.tendsto_fundSolMinus_atBot`,
  `Papers.arxiv_2311_00708.fundSolPlus_bounds`, `Papers.arxiv_2311_00708.fundSolMinus_bounds`,
  `Papers.arxiv_2311_00708.deriv_fundSolMinus_pos`,
  `Papers.arxiv_2311_00708.deriv_fundSolPlus_neg`,
  `Papers.arxiv_2311_00708.firstMinSol_eq_piecewise_fundSol`,
  `Papers.arxiv_2311_00708.unique_fundSolPlus`, `Papers.arxiv_2311_00708.unique_fundSolMinus`.

## Source correspondence

* `arXiv:2311.00708`, Section 3, L534–689:
  Theorem `\label{phipm}` (`\eqref{ivp}`, `\eqref{phi+}`, `\eqref{phi-}`, `\eqref{uax}`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open TauCeti TauCeti.W1p
open scoped ContDiff Distributions ENNReal InnerProductSpace Interval NNReal Topology

namespace Papers.arxiv_2311_00708

local instance : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

/-! ### Decaying fundamental solutions `φ_±` -/

section FundamentalSolutions

/-- Decaying right fundamental solution `φ_+` solving `φ_+'' = V φ_+`, `φ_+(0) = 1`,
`φ_+'(0) = u_0'(0_+)` (`\eqref{ivp}`, `\eqref{odeV}`). -/
def fundSolPlus (V : ℝ → ℝ) : ℝ → ℝ :=
  ODE.secondOrderMildSol V 1 (rightDerivAt V 0)

/-- Definitional formula for `fundSolPlus`. -/
theorem fundSolPlus_def (V : ℝ → ℝ) :
    fundSolPlus V = ODE.secondOrderMildSol V 1 (rightDerivAt V 0) := by
  unfold fundSolPlus; rfl

/-- Decaying left fundamental solution `φ_-` solving `φ_-'' = V φ_-`, `φ_-(0) = 1`,
`φ_-'(0) = u_0'(0_-)` (`\eqref{ivp}`, `\eqref{odeV}`). -/
def fundSolMinus (V : ℝ → ℝ) : ℝ → ℝ :=
  ODE.secondOrderMildSol V 1 (leftDerivAt V 0)

/-- Definitional formula for `fundSolMinus`. -/
theorem fundSolMinus_def (V : ℝ → ℝ) :
    fundSolMinus V = ODE.secondOrderMildSol V 1 (leftDerivAt V 0) := by
  unfold fundSolMinus; rfl

/-- `fundSolPlus V` is a global mild solution of `φ'' = V φ` on `ℝ`. -/
theorem isSecondOrderMildSol_fundSolPlus {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) :
    ODE.IsSecondOrderMildSol V (fundSolPlus V) :=
  ODE.isSecondOrderMildSol_secondOrderMildSol (hV.memLp.locallyIntegrable le_top) 1
    (rightDerivAt V 0)

/-- `fundSolMinus V` is a global mild solution of `φ'' = V φ` on `ℝ`. -/
theorem isSecondOrderMildSol_fundSolMinus {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) :
    ODE.IsSecondOrderMildSol V (fundSolMinus V) :=
  ODE.isSecondOrderMildSol_secondOrderMildSol (hV.memLp.locallyIntegrable le_top) 1
    (leftDerivAt V 0)

/-- Initial value `φ_+(0) = 1`. -/
theorem fundSolPlus_zero {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) :
    fundSolPlus V 0 = 1 :=
  ODE.secondOrderMildSol_zero (hV.memLp.locallyIntegrable le_top) 1 (rightDerivAt V 0)

/-- Initial slope `φ_+'(0) = u_0'(0_+)`. -/
theorem deriv_fundSolPlus_zero {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) :
    deriv (fundSolPlus V) 0 = rightDerivAt V 0 :=
  ODE.deriv_secondOrderMildSol_zero (hV.memLp.locallyIntegrable le_top) 1 (rightDerivAt V 0)

/-- Initial value `φ_-(0) = 1`. -/
theorem fundSolMinus_zero {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) :
    fundSolMinus V 0 = 1 :=
  ODE.secondOrderMildSol_zero (hV.memLp.locallyIntegrable le_top) 1 (leftDerivAt V 0)

/-- Initial slope `φ_-'(0) = u_0'(0_-)`. -/
theorem deriv_fundSolMinus_zero {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) :
    deriv (fundSolMinus V) 0 = leftDerivAt V 0 :=
  ODE.deriv_secondOrderMildSol_zero (hV.memLp.locallyIntegrable le_top) 1 (leftDerivAt V 0)

private lemma memLpLocReal_of_isBoundedPotential {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) : MemLpLocReal ⊤ univ V := by
  have h1 : MemLp V ⊤ (volume.restrict univ) := by rw [Measure.restrict_univ]; exact hV.memLp
  exact h1.memLpLocReal

/-- Local Sobolev regularity `φ_+ ∈ W^{2,\infty}_{loc}(ℝ)`. -/
theorem memWkpLocReal_two_fundSolPlus {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) :
    MemWkpLocReal ⊤ univ 2 (fundSolPlus V) :=
  (isSecondOrderMildSol_fundSolPlus hV).memWkpLocReal_two (memLpLocReal_of_isBoundedPotential hV)

/-- Local Sobolev regularity `φ_- ∈ W^{2,\infty}_{loc}(ℝ)`. -/
theorem memWkpLocReal_two_fundSolMinus {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) :
    MemWkpLocReal ⊤ univ 2 (fundSolMinus V) :=
  (isSecondOrderMildSol_fundSolMinus hV).memWkpLocReal_two (memLpLocReal_of_isBoundedPotential hV)

/-- Pointwise a.e. ODE `φ_+''(x) = V(x) φ_+(x)` on `ℝ` (`\eqref{ivp}`). -/
theorem ae_deriv_deriv_fundSolPlus {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) :
    ∀ᵐ x ∂volume, HasDerivAt (deriv (fundSolPlus V)) (V x * fundSolPlus V x) x ∧
      deriv (deriv (fundSolPlus V)) x = V x * fundSolPlus V x := by
  filter_upwards [(isSecondOrderMildSol_fundSolPlus hV).ae_hasDerivAt_deriv] with x hx
  exact ⟨hx, hx.deriv⟩

/-- Pointwise a.e. ODE `φ_-''(x) = V(x) φ_-(x)` on `ℝ` (`\eqref{ivp}`). -/
theorem ae_deriv_deriv_fundSolMinus {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) :
    ∀ᵐ x ∂volume, HasDerivAt (deriv (fundSolMinus V)) (V x * fundSolMinus V x) x ∧
      deriv (deriv (fundSolMinus V)) x = V x * fundSolMinus V x := by
  filter_upwards [(isSecondOrderMildSol_fundSolMinus hV).ae_hasDerivAt_deriv] with x hx
  exact ⟨hx, hx.deriv⟩

private lemma integrable_potential_mul_firstMinSol {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (a : ℝ) :
    Integrable (fun x : ℝ ↦ V x * realLineEval (firstMinSol V a) x) volume := by
  have hs₀ : 0 < Real.sqrt v₀ := Real.sqrt_pos.mpr hV.v₀_pos
  have hexp_int : Integrable (fun x : ℝ ↦ Real.exp (-Real.sqrt v₀ * |x - a|)) volume := by
    let e := realLineExp a (Real.sqrt v₀ / 2) (by linarith)
    have hsq := ((Lp.memLp (h1ValueL e)).ae_eq (h1ValueL_ae_eq_realLineEval e)).integrable_sq
    refine hsq.congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only [e]
    rw [realLineEval_realLineExp, sq, ← Real.exp_add]
    ring_nf
  have hu_int : Integrable (realLineEval (firstMinSol V a)) volume := by
    refine hexp_int.mono' (continuous_realLineEval (firstMinSol V a)).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (firstMinSol_pos hV a x).le]
    exact firstMinSol_le_exp_neg_sqrt_v₀ hV a x
  refine hu_int.bdd_mul hV.aestronglyMeasurable (c := v₁) ?_
  filter_upwards [hV.ae_le] with x ⟨hx₀, hx₁⟩
  rw [Real.norm_of_nonneg (hV.v₀_pos.le.trans hx₀)]
  exact hx₁

private lemma setIntegral_Iic_sub {f : ℝ → ℝ} (hf : Integrable f volume) (x y : ℝ) :
    (∫ t in Iic y, f t) - ∫ t in Iic x, f t = ∫ t in x..y, f t := by
  have hle : ∀ p q : ℝ, p ≤ q → (∫ t in Iic q, f t) - ∫ t in Iic p, f t = ∫ t in p..q, f t :=
    fun p q hpq ↦ by
      rw [← Iic_union_Ioc_eq_Iic hpq, setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        hf.integrableOn hf.integrableOn, intervalIntegral.integral_of_le hpq]
      ring
  rcases le_total x y with h | h
  · exact hle x y h
  · rw [intervalIntegral.integral_symm]; linarith [hle y x h]

private lemma neg_setIntegral_Ici_sub {f : ℝ → ℝ} (hf : Integrable f volume) (x y : ℝ) :
    (-(∫ t in Ici y, f t)) - (-(∫ t in Ici x, f t)) = ∫ t in x..y, f t := by
  have hle : ∀ p q : ℝ, p ≤ q →
      (-(∫ t in Ici q, f t)) - (-(∫ t in Ici p, f t)) = ∫ t in p..q, f t :=
    fun p q hpq ↦ by
      rw [integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi]
      have hunion : Ioc p q ∪ Ioi q = Ioi p := Ioc_union_Ioi_eq_Ioi hpq
      have hdisj : Disjoint (Ioc p q) (Ioi q) :=
        Set.disjoint_iff.mpr fun _ ⟨ht1, ht2⟩ ↦ not_lt_of_ge ht1.2 ht2
      rw [← hunion, setIntegral_union hdisj measurableSet_Ioi hf.integrableOn hf.integrableOn,
        intervalIntegral.integral_of_le hpq]
      ring
  rcases le_total x y with h | h
  · exact hle x y h
  · rw [intervalIntegral.integral_symm]; linarith [hle y x h]

private lemma continuous_setIntegral_Iic {f : ℝ → ℝ} (hf : Integrable f volume) :
    Continuous (fun x : ℝ ↦ ∫ t in Iic x, f t) := by
  have heq : (fun x : ℝ ↦ ∫ t in Iic x, f t) =
      fun x : ℝ ↦ (∫ t in Iic (0 : ℝ), f t) + ∫ t in (0 : ℝ)..x, f t := by
    ext x; linarith [setIntegral_Iic_sub hf 0 x]
  rw [heq, continuous_iff_continuousAt]
  intro x
  let m := min (0 : ℝ) x - 1
  let M := max (0 : ℝ) x + 1
  have hint : IntervalIntegrable f volume m M := hf.intervalIntegrable
  have h0 : (0 : ℝ) ∈ uIcc m M :=
    Icc_subset_uIcc ⟨by dsimp [m]; linarith [min_le_left (0 : ℝ) x],
      by dsimp [M]; linarith [le_max_left (0 : ℝ) x]⟩
  have hcontOn : ContinuousOn (fun y ↦ (∫ t in Iic (0 : ℝ), f t) + ∫ t in (0 : ℝ)..y, f t)
      (Icc m M) :=
    continuousOn_const.add ((continuousOn_primitive_interval' hint h0).mono Icc_subset_uIcc)
  exact hcontOn.continuousAt (Icc_mem_nhds (by dsimp [m]; linarith [min_le_right (0 : ℝ) x])
    (by dsimp [M]; linarith [le_max_right (0 : ℝ) x]))

private lemma continuous_neg_setIntegral_Ici {f : ℝ → ℝ} (hf : Integrable f volume) :
    Continuous (fun x : ℝ ↦ -(∫ t in Ici x, f t)) := by
  have heq : (fun x : ℝ ↦ -(∫ t in Ici x, f t)) =
      fun x : ℝ ↦ (-(∫ t in Ici (0 : ℝ), f t)) + ∫ t in (0 : ℝ)..x, f t := by
    ext x; linarith [neg_setIntegral_Ici_sub hf 0 x]
  rw [heq, continuous_iff_continuousAt]
  intro x
  let m := min (0 : ℝ) x - 1
  let M := max (0 : ℝ) x + 1
  have hint : IntervalIntegrable f volume m M := hf.intervalIntegrable
  have h0 : (0 : ℝ) ∈ uIcc m M :=
    Icc_subset_uIcc ⟨by dsimp [m]; linarith [min_le_left (0 : ℝ) x],
      by dsimp [M]; linarith [le_max_left (0 : ℝ) x]⟩
  have hcontOn : ContinuousOn (fun y ↦ (-(∫ t in Ici (0 : ℝ), f t)) + ∫ t in (0 : ℝ)..y, f t)
      (Icc m M) :=
    continuousOn_const.add ((continuousOn_primitive_interval' hint h0).mono Icc_subset_uIcc)
  exact hcontOn.continuousAt (Icc_mem_nhds (by dsimp [m]; linarith [min_le_right (0 : ℝ) x])
    (by dsimp [M]; linarith [le_max_right (0 : ℝ) x]))

private lemma gronwall_secondOrder_eq_on_Icc {q z₁ z₁' z₂ z₂' : ℝ → ℝ} {v₁ x : ℝ}
    (hv₁ : 0 ≤ v₁) (hx : 0 ≤ x)
    (hq_meas : AEStronglyMeasurable q volume)
    (hq : ∀ᵐ t ∂volume, |q t| ≤ v₁)
    (hz₁_cont : ContinuousOn z₁ (Icc 0 x)) (hz₁'_cont : ContinuousOn z₁' (Icc 0 x))
    (hz₂_cont : ContinuousOn z₂ (Icc 0 x)) (hz₂'_cont : ContinuousOn z₂' (Icc 0 x))
    (h0 : z₁ 0 = z₂ 0) (h0' : z₁' 0 = z₂' 0)
    (h1_int : ∀ t ∈ Icc 0 x, z₁ t = z₁ 0 + ∫ s in (0 : ℝ)..t, z₁' s)
    (h2_int : ∀ t ∈ Icc 0 x, z₂ t = z₂ 0 + ∫ s in (0 : ℝ)..t, z₂' s)
    (h1'_int : ∀ t ∈ Icc 0 x, z₁' t = z₁' 0 + ∫ s in (0 : ℝ)..t, q s * z₁ s)
    (h2'_int : ∀ t ∈ Icc 0 x, z₂' t = z₂' 0 + ∫ s in (0 : ℝ)..t, q s * z₂ s) :
    z₁ x = z₂ x := by
  let w : ℝ → ℝ := fun t ↦ |z₁ t - z₂ t| + |z₁' t - z₂' t|
  have hw_cont : ContinuousOn w (Icc 0 x) :=
    (hz₁_cont.sub hz₂_cont).norm.add (hz₁'_cont.sub hz₂'_cont).norm
  have hw_nn : ∀ t : ℝ, 0 ≤ w t := fun t ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hw_int : ∀ t ∈ Icc 0 x, IntervalIntegrable w volume 0 t := fun t ht ↦
    (hw_cont.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
  have hw_bound : ∀ t ∈ Icc 0 x, w t ≤ (1 + v₁) * ∫ s in (0 : ℝ)..t, w s := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have hsub1 : z₁ t - z₂ t = ∫ s in (0 : ℝ)..t, (z₁' s - z₂' s) := by
      have hsubIcc : uIcc 0 t ⊆ Icc 0 x := by
        rw [uIcc_of_le ht0]; exact Icc_subset_Icc_right ht.2
      have hz1'_int : IntervalIntegrable z₁' volume 0 t :=
        (hz₁'_cont.mono hsubIcc).intervalIntegrable
      have hz2'_int : IntervalIntegrable z₂' volume 0 t :=
        (hz₂'_cont.mono hsubIcc).intervalIntegrable
      rw [h1_int t ht, h2_int t ht, h0, intervalIntegral.integral_sub hz1'_int hz2'_int]
      ring
    have hq1_int : IntervalIntegrable (fun s ↦ q s * z₁ s) volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht0]
      refine (hz₁_cont.mono (Icc_subset_Icc_right ht.2)).integrableOn_Icc.bdd_mul
        hq_meas.restrict (ae_restrict_of_ae (μ := volume) (s := Icc 0 t) hq)
    have hq2_int : IntervalIntegrable (fun s ↦ q s * z₂ s) volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht0]
      refine (hz₂_cont.mono (Icc_subset_Icc_right ht.2)).integrableOn_Icc.bdd_mul
        hq_meas.restrict (ae_restrict_of_ae (μ := volume) (s := Icc 0 t) hq)
    have hsub2 : z₁' t - z₂' t = ∫ s in (0 : ℝ)..t, q s * (z₁ s - z₂ s) := by
      rw [h1'_int t ht, h2'_int t ht, h0']
      have heq : (fun s ↦ q s * (z₁ s - z₂ s)) =
          fun s ↦ q s * z₁ s - q s * z₂ s := by ext s; simp [mul_sub]
      rw [heq, intervalIntegral.integral_sub hq1_int hq2_int]
      ring
    have hbd1 : |z₁ t - z₂ t| ≤ ∫ s in (0 : ℝ)..t, w s := by
      rw [hsub1]
      calc |∫ s in (0 : ℝ)..t, (z₁' s - z₂' s)|
          ≤ ∫ s in (0 : ℝ)..t, |z₁' s - z₂' s| :=
            intervalIntegral.abs_integral_le_integral_abs ht0
        _ ≤ ∫ s in (0 : ℝ)..t, w s :=
            intervalIntegral.integral_mono_on ht0
              ((hz₁'_cont.sub hz₂'_cont).norm.mono
                (by rw [uIcc_of_le ht0]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
              (hw_int t ht) (fun s _ ↦ le_add_of_nonneg_left (abs_nonneg _))
    have hbd2 : |z₁' t - z₂' t| ≤ v₁ * ∫ s in (0 : ℝ)..t, w s := by
      rw [hsub2, ← intervalIntegral.integral_const_mul]
      calc |∫ s in (0 : ℝ)..t, q s * (z₁ s - z₂ s)|
          ≤ ∫ s in (0 : ℝ)..t, |q s * (z₁ s - z₂ s)| :=
            intervalIntegral.abs_integral_le_integral_abs ht0
        _ ≤ ∫ s in (0 : ℝ)..t, v₁ * w s := by
            refine intervalIntegral.integral_mono_ae_restrict ht0
              ((hq1_int.sub hq2_int).congr fun s ↦ by simp [mul_sub]).norm
              ((hw_int t ht).const_mul v₁) ?_
            filter_upwards [ae_restrict_of_ae (μ := volume) (s := Icc 0 t) hq] with s hs
            rw [abs_mul]
            exact mul_le_mul hs (le_add_of_nonneg_right (abs_nonneg _)) (abs_nonneg _) hv₁
    calc w t = |z₁ t - z₂ t| + |z₁' t - z₂' t| := rfl
      _ ≤ (∫ s in (0 : ℝ)..t, w s) + v₁ * ∫ s in (0 : ℝ)..t, w s := add_le_add hbd1 hbd2
      _ = (1 + v₁) * ∫ s in (0 : ℝ)..t, w s := by ring
  let Z : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, w s
  have hZ_ac : AbsolutelyContinuousOnInterval Z 0 x := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hw_cont
    have hM0 : 0 ≤ M :=
      (hw_nn 0).trans (by simpa [Real.norm_eq_abs, abs_of_nonneg (hw_nn 0)] using hM 0 ⟨le_rfl, hx⟩)
    have hlip : LipschitzOnWith ⟨M, hM0⟩ Z (Icc 0 x) := by
      refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
      rw [Real.dist_eq, Real.dist_eq]
      have hsub : Z a - Z b = ∫ s in b..a, w s := by
        dsimp only [Z]
        linarith [intervalIntegral.integral_add_adjacent_intervals
          (hw_int b hb) ((hw_cont.mono (uIcc_subset_Icc hb ha)).intervalIntegrable)]
      rw [hsub]
      exact intervalIntegral.norm_integral_le_of_norm_le_const (C := M)
        (fun s hs ↦ hM s (uIcc_subset_Icc hb ha (uIoc_subset_uIcc hs)))
    exact (hlip.mono (by rw [uIcc_of_le hx])).absolutelyContinuousOnInterval
  have hZ_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 x), HasDerivAt Z (w t) t := by
    have hae : ∀ᵐ t ∂volume.restrict (Icc 0 x), t ∈ Ioo 0 x := by
      have hdiff : Icc 0 x \ Ioo 0 x ⊆ {0, x} := fun t ⟨h1, h2⟩ ↦ by
        simp only [mem_Ioo, not_and_or, not_lt] at h2
        rcases h2 with h2 | h2
        · exact Or.inl (le_antisymm h2 h1.1)
        · exact Or.inr (le_antisymm h1.2 h2)
      rw [ae_restrict_iff' measurableSet_Icc]
      have hnull : volume ({0, x} : Set ℝ) = 0 :=
        measure_union_null (measure_singleton 0) (measure_singleton x)
      filter_upwards [compl_mem_ae_iff.mpr (measure_mono_null hdiff hnull)] with t ht hmem
      by_contra hnot
      exact ht ⟨hmem, hnot⟩
    filter_upwards [hae] with t ht
    have hmeas_w : StronglyMeasurableAtFilter w (𝓝 t) volume :=
      (hw_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
    have h0x : (0 : ℝ) ∈ Icc 0 x := ⟨le_rfl, hx⟩
    have hxx : x ∈ Icc 0 x := ⟨hx, le_rfl⟩
    have hsub : uIcc 0 t ⊆ uIcc 0 x := uIcc_subset_uIcc
      (Icc_subset_uIcc h0x) (Icc_subset_uIcc ⟨ht.1.le, ht.2.le⟩)
    exact intervalIntegral.integral_hasDerivAt_right ((hw_int x hxx).mono_set hsub)
      hmeas_w (hw_cont.continuousAt (Icc_mem_nhds ht.1 ht.2))
  have hZ_ineq : ∀ᵐ t ∂volume.restrict (Icc 0 x), w t ≤ (1 + v₁) * Z t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall hw_bound
  have hZx : Z x ≤ Z 0 * Real.exp ((1 + v₁) * (x - 0)) :=
    ODE.le_mul_exp_of_deriv_le_mul hx hZ_ac hZ_deriv hZ_ineq
  simp only [Z, intervalIntegral.integral_same, zero_mul] at hZx
  have hxx : x ∈ Icc 0 x := ⟨hx, le_rfl⟩
  have hwx : w x = 0 := le_antisymm ((hw_bound x hxx).trans
    (mul_nonpos_of_nonneg_of_nonpos (by linarith) hZx)) (hw_nn x)
  have habs0 : |z₁ x - z₂ x| = 0 :=
    le_antisymm (le_trans (le_add_of_nonneg_right (abs_nonneg _)) hwx.le) (abs_nonneg _)
  exact sub_eq_zero.mp (abs_eq_zero.mp habs0)

/-- On `[0, ∞)`, `φ_+(x) = u_0(x)`. -/
theorem fundSolPlus_eq_firstMinSol_of_nonneg {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) {x : ℝ} (hx : 0 ≤ x) :
    fundSolPlus V x = realLineEval (firstMinSol V 0) x := by
  let u₀ := firstMinSol V 0
  let gR : ℝ → ℝ := fun t ↦ -(∫ r in Ici t, V r * realLineEval u₀ r)
  have hφ := isSecondOrderMildSol_fundSolPlus hV
  have hq : ∀ᵐ t ∂volume, |V t| ≤ v₁ := by
    filter_upwards [hV.ae_le] with t ⟨ht₀, ht₁⟩
    rwa [abs_of_nonneg (hV.v₀_pos.le.trans ht₀)]
  refine gronwall_secondOrder_eq_on_Icc hV.v₁_pos.le hx hV.aestronglyMeasurable hq
    hφ.continuous.continuousOn hφ.continuous_deriv.continuousOn
    (continuous_realLineEval u₀).continuousOn
    (continuous_neg_setIntegral_Ici (integrable_potential_mul_firstMinSol hV 0)).continuousOn
    (by rw [fundSolPlus_zero hV, realLineEval_firstMinSol_self hV 0])
    (by
      change deriv (fundSolPlus V) 0 = gR 0
      dsimp only [gR]
      rw [deriv_fundSolPlus_zero hV, rightDerivAt_eq_neg_integral_Ici hV 0])
    (fun t _ ↦ by
      linarith [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ hφ.hasDerivAt s) (hφ.continuous_deriv.intervalIntegrable 0 t)])
    (fun t ht ↦ by
      have hsub := realLineEval_sub_eq_integral_h1DerivL u₀ 0 t
      have hint : ∫ s in (0 : ℝ)..t, (h1DerivL u₀ : ℝ → ℝ) s = ∫ s in (0 : ℝ)..t, gR s := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [h1DerivL_firstMinSol_ae_eq_deriv hV 0] with s hs hsmem
        rw [uIoc_of_le ht.1] at hsmem
        dsimp only [gR]
        rw [hs, deriv_firstMinSol_eq_neg_integral_Ici hV hsmem.1]
      linarith)
    (fun t _ ↦ hφ.deriv_eq_add_intervalIntegral t)
    (fun t _ ↦ by
      have hsub := neg_setIntegral_Ici_sub (integrable_potential_mul_firstMinSol hV 0) 0 t
      linarith)

/-- On `(-∞, 0]`, `φ_-(x) = u_0(x)`. -/
theorem fundSolMinus_eq_firstMinSol_of_nonpos {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) {x : ℝ} (hx : x ≤ 0) :
    fundSolMinus V x = realLineEval (firstMinSol V 0) x := by
  let u₀ := firstMinSol V 0
  let gL : ℝ → ℝ := fun t ↦ ∫ r in Iic t, V r * realLineEval u₀ r
  have hφ := isSecondOrderMildSol_fundSolMinus hV
  have hq : ∀ᵐ t ∂volume, |V (-t)| ≤ v₁ := by
    filter_upwards [(Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae hV.ae_le]
      with t ⟨ht₀, ht₁⟩
    rwa [abs_of_nonneg (hV.v₀_pos.le.trans ht₀)]
  have hq_meas : AEStronglyMeasurable (fun t : ℝ ↦ V (-t)) volume :=
    hV.aestronglyMeasurable.comp_measurePreserving (Measure.measurePreserving_neg volume)
  have hres := gronwall_secondOrder_eq_on_Icc (x := -x) hV.v₁_pos.le (neg_nonneg.mpr hx)
    hq_meas hq
    (hφ.continuous.comp continuous_neg).continuousOn
    (hφ.continuous_deriv.neg.comp continuous_neg).continuousOn
    ((continuous_realLineEval u₀).comp continuous_neg).continuousOn
    ((continuous_setIntegral_Iic (integrable_potential_mul_firstMinSol hV 0)).neg.comp
      continuous_neg).continuousOn
    (by
      change fundSolMinus V (-0) = realLineEval u₀ (-0)
      rw [neg_zero, fundSolMinus_zero hV, realLineEval_firstMinSol_self hV 0])
    (by
      change -deriv (fundSolMinus V) (-0) = -gL (-0)
      rw [neg_zero, deriv_fundSolMinus_zero hV, neg_inj]
      simp only [gL]
      exact leftDerivAt_eq_integral_Iic hV 0)
    (fun t _ ↦ by
      have hd : ∀ s : ℝ,
          HasDerivAt (fun r ↦ fundSolMinus V (-r)) (-deriv (fundSolMinus V) (-s)) s :=
        fun s ↦ ((hφ.hasDerivAt (-s)).comp s (hasDerivAt_neg s)).congr_deriv (by ring)
      have hint : IntervalIntegrable (fun s ↦ -deriv (fundSolMinus V) (-s)) volume 0 t :=
        (hφ.continuous_deriv.neg.comp continuous_neg).intervalIntegrable 0 t
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s) hint
      dsimp only [Function.comp_def, Pi.neg_apply]
      linarith)
    (fun t ht ↦ by
      change realLineEval u₀ (-t) = realLineEval u₀ (-0) + ∫ s in (0 : ℝ)..t, -gL (-s)
      rw [neg_zero]
      have hsub0 := realLineEval_sub_eq_integral_h1DerivL u₀ 0 (-t)
      have hsub : ∫ s in (0 : ℝ)..(-t), (h1DerivL u₀ : ℝ → ℝ) s =
          -(∫ s in (-t)..(0 : ℝ), (h1DerivL u₀ : ℝ → ℝ) s) :=
        intervalIntegral.integral_symm (-t) 0
      rw [hsub, show (0 : ℝ) = -0 by norm_num, ← intervalIntegral.integral_comp_neg] at hsub0
      rw [neg_zero] at hsub0
      have hint : ∫ s in (0 : ℝ)..t, -(h1DerivL u₀ : ℝ → ℝ) (-s) =
          ∫ s in (0 : ℝ)..t, -gL (-s) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [(Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae
          (h1DerivL_firstMinSol_ae_eq_deriv hV 0)] with s hs hsmem
        rw [uIoc_of_le ht.1] at hsmem
        simp only [gL]
        rw [hs, deriv_firstMinSol_eq_integral_Iic hV (neg_lt_zero.mpr hsmem.1)]
      rw [intervalIntegral.integral_neg] at hint
      linarith)
    (fun t _ ↦ by
      change -deriv (fundSolMinus V) (-t) =
        -deriv (fundSolMinus V) (-0) + ∫ s in (0 : ℝ)..t, V (-s) * fundSolMinus V (-s)
      rw [neg_zero]
      have hsub := hφ.deriv_eq_add_intervalIntegral (-t)
      have hneg_int : ∫ s in (0 : ℝ)..(-t), V s * fundSolMinus V s =
          -(∫ s in (-t)..(0 : ℝ), V s * fundSolMinus V s) :=
        intervalIntegral.integral_symm (-t) 0
      rw [hneg_int, show (0 : ℝ) = -0 by norm_num, ← intervalIntegral.integral_comp_neg] at hsub
      rw [neg_zero] at hsub
      linarith)
    (fun t _ ↦ by
      change -gL (-t) = -gL (-0) + ∫ s in (0 : ℝ)..t, V (-s) * realLineEval u₀ (-s)
      simp only [gL, neg_zero]
      have hsub := setIntegral_Iic_sub (integrable_potential_mul_firstMinSol hV 0) 0 (-t)
      have hneg_int : ∫ s in (0 : ℝ)..(-t), V s * realLineEval u₀ s =
          -(∫ s in (-t)..(0 : ℝ), V s * realLineEval u₀ s) :=
        intervalIntegral.integral_symm (-t) 0
      rw [hneg_int, show (0 : ℝ) = -0 by norm_num, ← intervalIntegral.integral_comp_neg] at hsub
      rw [neg_zero] at hsub
      linarith)
  simpa using hres

/-- Far-field decay `lim_{x → +∞} φ_+(x) = 0` (`\eqref{ivp}`). -/
theorem tendsto_fundSolPlus_atTop {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) :
    Tendsto (fundSolPlus V) atTop (𝓝 0) :=
  (tendsto_realLineEval_atTop (firstMinSol V 0)).congr'
    (Filter.eventuallyEq_of_mem (Ici_mem_atTop 0) fun _ hx ↦
      (fundSolPlus_eq_firstMinSol_of_nonneg hV hx).symm)

/-- Far-field decay `lim_{x → -∞} φ_-(x) = 0` (`\eqref{ivp}`). -/
theorem tendsto_fundSolMinus_atBot {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) :
    Tendsto (fundSolMinus V) atBot (𝓝 0) :=
  (tendsto_realLineEval_atBot (firstMinSol V 0)).congr'
    (Filter.eventuallyEq_of_mem (Iic_mem_atBot 0) fun _ hx ↦
      (fundSolMinus_eq_firstMinSol_of_nonpos hV hx).symm)

/-- Strict positivity `0 < φ_-(x)` for all `x ∈ ℝ`. -/
theorem fundSolMinus_pos {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (x : ℝ) :
    0 < fundSolMinus V x := by
  rcases le_or_gt x 0 with hx | hx
  · rw [fundSolMinus_eq_firstMinSol_of_nonpos hV hx]
    exact firstMinSol_pos hV 0 x
  · have hpos := ODE.isSecondOrderMildSol_pos_of_nonneg_of_initial_pos
      hV.ae_nonneg (isSecondOrderMildSol_fundSolMinus hV)
      (by rw [fundSolMinus_zero hV]; exact zero_lt_one)
      (by rw [deriv_fundSolMinus_zero hV]; exact (leftDerivAt_pos hV 0).le) x hx.le
    exact hpos.2.1

/-- **Two-sided exponential bounds `\eqref{phi-}`** for `φ_-`:
`√(v₀ / v₁) exp(min(√v₀ x, √v₁ x)) ≤ φ_-(x) ≤ √(v₁ / v₀) exp(max(√v₀ x, √v₁ x))` (`x ∈ ℝ`). -/
theorem fundSolMinus_bounds {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (x : ℝ) :
    Real.sqrt (v₀ / v₁) * Real.exp (min (Real.sqrt v₀ * x) (Real.sqrt v₁ * x)) ≤
        fundSolMinus V x ∧
      fundSolMinus V x ≤
        Real.sqrt (v₁ / v₀) * Real.exp (max (Real.sqrt v₀ * x) (Real.sqrt v₁ * x)) := by
  have hs₀ : 0 < Real.sqrt v₀ := Real.sqrt_pos.mpr hV.v₀_pos
  have hs₁ : 0 < Real.sqrt v₁ := Real.sqrt_pos.mpr hV.v₁_pos
  have hs_le : Real.sqrt v₀ ≤ Real.sqrt v₁ := Real.sqrt_le_sqrt hV.v₀_le_v₁
  have hratio_le_one : Real.sqrt (v₀ / v₁) ≤ 1 := by
    rw [Real.sqrt_le_one]
    exact (div_le_one hV.v₁_pos).mpr hV.v₀_le_v₁
  have hone_le_ratio : 1 ≤ Real.sqrt (v₁ / v₀) := by
    rw [Real.one_le_sqrt]
    exact (one_le_div hV.v₀_pos).mpr hV.v₀_le_v₁
  rcases le_or_gt x 0 with hx | hx
  · rw [fundSolMinus_eq_firstMinSol_of_nonpos hV hx]
    have hmin : min (Real.sqrt v₀ * x) (Real.sqrt v₁ * x) = Real.sqrt v₁ * x :=
      min_eq_right (mul_le_mul_of_nonpos_right hs_le hx)
    have hmax : max (Real.sqrt v₀ * x) (Real.sqrt v₁ * x) = Real.sqrt v₀ * x :=
      max_eq_left (mul_le_mul_of_nonpos_right hs_le hx)
    have habs : |x - 0| = -x := by rw [sub_zero, abs_of_nonpos hx]
    rw [hmin, hmax]
    constructor
    · calc Real.sqrt (v₀ / v₁) * Real.exp (Real.sqrt v₁ * x)
          ≤ 1 * Real.exp (-Real.sqrt v₁ * |x - 0|) := by
            rw [habs]
            exact mul_le_mul_of_nonneg_right hratio_le_one (Real.exp_nonneg _) |>.trans_eq
              (by ring_nf)
        _ = Real.exp (-Real.sqrt v₁ * |x - 0|) := one_mul _
        _ ≤ realLineEval (firstMinSol V 0) x := exp_neg_sqrt_v₁_le_firstMinSol hV 0 x
    · calc realLineEval (firstMinSol V 0) x
          ≤ Real.exp (-Real.sqrt v₀ * |x - 0|) := firstMinSol_le_exp_neg_sqrt_v₀ hV 0 x
        _ = 1 * Real.exp (Real.sqrt v₀ * x) := by rw [habs]; ring_nf
        _ ≤ Real.sqrt (v₁ / v₀) * Real.exp (Real.sqrt v₀ * x) :=
            mul_le_mul_of_nonneg_right hone_le_ratio (Real.exp_nonneg _)
  · have hmin : min (Real.sqrt v₀ * x) (Real.sqrt v₁ * x) = Real.sqrt v₀ * x :=
      min_eq_left (mul_le_mul_of_nonneg_right hs_le hx.le)
    have hmax : max (Real.sqrt v₀ * x) (Real.sqrt v₁ * x) = Real.sqrt v₁ * x :=
      max_eq_right (mul_le_mul_of_nonneg_right hs_le hx.le)
    rw [hmin, hmax]
    let φ := fundSolMinus V
    have hφ := isSecondOrderMildSol_fundSolMinus hV
    let m := leftDerivAt V 0
    have hm_bds := leftDerivAt_bounds hV 0
    have hφ_ac : ∀ t : ℝ, AbsolutelyContinuousOnInterval φ 0 t := fun t ↦ by
      have hcd : ContDiffOn ℝ 1 φ (uIcc 0 t) := hφ.contDiff.contDiffOn
      obtain ⟨K, hK⟩ := hcd.exists_lipschitzOnWith one_ne_zero (convex_uIcc 0 t) isCompact_uIcc
      exact hK.absolutelyContinuousOnInterval
    constructor
    · -- Lower bound via `y(t) := φ'(t) + √v₀ φ(t)`
      let y : ℝ → ℝ := fun t ↦ deriv φ t + Real.sqrt v₀ * φ t
      have hy_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 x),
          HasDerivAt y (V t * φ t + Real.sqrt v₀ * deriv φ t) t := by
        rw [ae_restrict_iff' measurableSet_Icc]
        filter_upwards [(ae_deriv_deriv_fundSolMinus hV)] with t ht _
        exact ht.1.add ((hφ.hasDerivAt t).const_mul (Real.sqrt v₀))
      have hy_ineq : ∀ᵐ t ∂volume.restrict (Icc 0 x),
          Real.sqrt v₀ * y t ≤ V t * φ t + Real.sqrt v₀ * deriv φ t := by
        rw [ae_restrict_iff' measurableSet_Icc]
        filter_upwards [hV.ae_v₀_le] with t ht _
        have hpos := (fundSolMinus_pos hV t).le
        dsimp only [y]
        nlinarith [Real.mul_self_sqrt hV.v₀_pos.le]
      have hy_exp : ∀ t ∈ Icc 0 x, (m + Real.sqrt v₀) * Real.exp (Real.sqrt v₀ * (t - 0)) ≤
          deriv φ t + Real.sqrt v₀ * φ t := by
        intro t ht
        have hlip0 := (ContinuousLinearMap.mul ℝ ℝ (Real.sqrt v₀)).lipschitzWith
        have hy_ac_t : AbsolutelyContinuousOnInterval y 0 t :=
          (hφ.absolutelyContinuousOnInterval_deriv ht.1).add
            (hlip0.comp_absolutelyContinuousOnInterval (hφ_ac t))
        have h := ODE.mul_exp_le_of_mul_le_deriv ht.1 hy_ac_t
          (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) hy_deriv)
          (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) hy_ineq)
        have hy0 : y 0 = m + Real.sqrt v₀ := by
          dsimp [y, φ, m]; rw [deriv_fundSolMinus_zero hV, fundSolMinus_zero hV, mul_one]
        rwa [hy0] at h
      have hadd := ODE.add_exp_le_of_deriv_ge hx.le hs₀ (hφ_ac x)
        ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun t _ ↦ hφ.hasDerivAt t))
        ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hy_exp))
      dsimp only [φ] at hadd
      rw [fundSolMinus_zero hV, one_mul, sub_zero] at hadd
      have hcoeff : Real.sqrt (v₀ / v₁) ≤ (m + Real.sqrt v₀) / (2 * Real.sqrt v₀) := by
        rw [le_div_iff₀ (by positivity)]
        have h1 : v₀ / Real.sqrt v₁ = Real.sqrt v₀ * Real.sqrt (v₀ / v₁) := by
          rw [Real.sqrt_div hV.v₀_pos.le, ← mul_div_assoc, Real.mul_self_sqrt hV.v₀_pos.le]
        have hsq : 0 ≤ (1 - Real.sqrt (v₀ / v₁)) ^ 2 := sq_nonneg _
        have hle1 : v₀ / v₁ ≤ Real.sqrt (v₀ / v₁) := by
          nlinarith [Real.sq_sqrt (div_nonneg hV.v₀_pos.le hV.v₁_pos.le),
            Real.sqrt_nonneg (v₀ / v₁)]
        nlinarith [hm_bds.1, Real.sq_sqrt (div_nonneg hV.v₀_pos.le hV.v₁_pos.le)]
      have hexp_diff : 0 ≤ Real.exp (Real.sqrt v₀ * x) - Real.exp (-Real.sqrt v₀ * x) := by
        rw [sub_nonneg, Real.exp_le_exp]; nlinarith
      have h2 : Real.exp (-Real.sqrt v₀ * x) +
          Real.sqrt (v₀ / v₁) * (Real.exp (Real.sqrt v₀ * x) - Real.exp (-Real.sqrt v₀ * x)) ≤
          φ x := by
        nlinarith [mul_le_mul_of_nonneg_right hcoeff hexp_diff]
      have h3 : Real.sqrt (v₀ / v₁) * Real.exp (Real.sqrt v₀ * x) ≤
          Real.exp (-Real.sqrt v₀ * x) +
            Real.sqrt (v₀ / v₁) * (Real.exp (Real.sqrt v₀ * x) - Real.exp (-Real.sqrt v₀ * x)) := by
        have : 0 ≤ (1 - Real.sqrt (v₀ / v₁)) * Real.exp (-Real.sqrt v₀ * x) :=
          mul_nonneg (sub_nonneg.mpr hratio_le_one) (Real.exp_nonneg _)
        linarith
      exact h3.trans h2
    · -- Upper bound via `y(t) := φ'(t) + √v₁ φ(t)`
      let y : ℝ → ℝ := fun t ↦ deriv φ t + Real.sqrt v₁ * φ t
      have hy_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 x),
          HasDerivAt y (V t * φ t + Real.sqrt v₁ * deriv φ t) t := by
        rw [ae_restrict_iff' measurableSet_Icc]
        filter_upwards [(ae_deriv_deriv_fundSolMinus hV)] with t ht _
        exact ht.1.add ((hφ.hasDerivAt t).const_mul (Real.sqrt v₁))
      have hy_ineq : ∀ᵐ t ∂volume.restrict (Icc 0 x),
          V t * φ t + Real.sqrt v₁ * deriv φ t ≤ Real.sqrt v₁ * y t := by
        rw [ae_restrict_iff' measurableSet_Icc]
        filter_upwards [hV.ae_le_v₁] with t ht _
        have hpos := (fundSolMinus_pos hV t).le
        dsimp only [y]
        nlinarith [Real.mul_self_sqrt hV.v₁_pos.le]
      have hy_exp : ∀ t ∈ Icc 0 x, deriv φ t + Real.sqrt v₁ * φ t ≤
          (m + Real.sqrt v₁) * Real.exp (Real.sqrt v₁ * (t - 0)) := by
        intro t ht
        have hlip1 := (ContinuousLinearMap.mul ℝ ℝ (Real.sqrt v₁)).lipschitzWith
        have hy_ac_t : AbsolutelyContinuousOnInterval y 0 t :=
          (hφ.absolutelyContinuousOnInterval_deriv ht.1).add
            (hlip1.comp_absolutelyContinuousOnInterval (hφ_ac t))
        have h := ODE.le_mul_exp_of_deriv_le_mul ht.1 hy_ac_t
          (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) hy_deriv)
          (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) hy_ineq)
        have hy0 : y 0 = m + Real.sqrt v₁ := by
          dsimp [y, φ, m]; rw [deriv_fundSolMinus_zero hV, fundSolMinus_zero hV, mul_one]
        rwa [hy0] at h
      have hadd := ODE.le_add_exp_of_deriv_le hx.le hs₁ (hφ_ac x)
        ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun t _ ↦ hφ.hasDerivAt t))
        ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hy_exp))
      dsimp only [φ] at hadd
      rw [fundSolMinus_zero hV, one_mul, sub_zero] at hadd
      have hcoeff : (m + Real.sqrt v₁) / (2 * Real.sqrt v₁) ≤ Real.sqrt (v₁ / v₀) := by
        rw [div_le_iff₀ (by positivity)]
        have h1 : v₁ / Real.sqrt v₀ = Real.sqrt v₁ * Real.sqrt (v₁ / v₀) := by
          rw [Real.sqrt_div hV.v₁_pos.le, ← mul_div_assoc, Real.mul_self_sqrt hV.v₁_pos.le]
        have hsq : 0 ≤ (Real.sqrt (v₁ / v₀) - 1) ^ 2 := sq_nonneg _
        have hle1 : Real.sqrt (v₁ / v₀) ≤ v₁ / v₀ := by
          nlinarith [Real.sq_sqrt (div_nonneg hV.v₁_pos.le hV.v₀_pos.le),
            Real.sqrt_nonneg (v₁ / v₀)]
        nlinarith [hm_bds.2, Real.sq_sqrt (div_nonneg hV.v₁_pos.le hV.v₀_pos.le)]
      have hexp_diff : 0 ≤ Real.exp (Real.sqrt v₁ * x) - Real.exp (-Real.sqrt v₁ * x) := by
        rw [sub_nonneg, Real.exp_le_exp]; nlinarith
      have h2 : φ x ≤ Real.exp (-Real.sqrt v₁ * x) +
          Real.sqrt (v₁ / v₀) * (Real.exp (Real.sqrt v₁ * x) - Real.exp (-Real.sqrt v₁ * x)) := by
        nlinarith [mul_le_mul_of_nonneg_right hcoeff hexp_diff]
      have h3 : Real.exp (-Real.sqrt v₁ * x) +
          Real.sqrt (v₁ / v₀) * (Real.exp (Real.sqrt v₁ * x) - Real.exp (-Real.sqrt v₁ * x)) ≤
          Real.sqrt (v₁ / v₀) * Real.exp (Real.sqrt v₁ * x) := by
        have : 0 ≤ (Real.sqrt (v₁ / v₀) - 1) * Real.exp (-Real.sqrt v₁ * x) :=
          mul_nonneg (sub_nonneg.mpr hone_le_ratio) (Real.exp_nonneg _)
        linarith
      exact h2.trans h3

private lemma locallyIntegrable_comp_neg {f : ℝ → ℝ} (hf : LocallyIntegrable f volume) :
    LocallyIntegrable (fun t : ℝ ↦ f (-t)) volume := by
  intro x
  obtain ⟨s, hs, hint⟩ := hf (-x)
  refine ⟨Neg.neg ⁻¹' s, continuousAt_neg.preimage_mem_nhds (by simpa using hs), ?_⟩
  have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
  exact (hmp.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hint

private def realLineReflect (u : W1p volume (⊤ : Opens ℝ) 2) : W1p volume (⊤ : Opens ℝ) 2 :=
  ofRealLineFTC
    ((continuous_realLineEval u).comp continuous_neg)
    (((Lp.memLp (h1ValueL u)).comp_measurePreserving (Measure.measurePreserving_neg volume)).ae_eq
      ((Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae
        (h1ValueL_ae_eq_realLineEval u)))
    ((Lp.memLp (h1DerivL u)).comp_measurePreserving (Measure.measurePreserving_neg volume)).neg
    (fun a b _ ↦ by
      dsimp only [Function.comp_def, Pi.neg_apply]
      have hftc := realLineEval_sub_eq_integral_h1DerivL u (-a) (-b)
      have h1 := intervalIntegral.integral_comp_neg
        (fun x ↦ (h1DerivL u : ℝ → ℝ) x) (a := b) (b := a)
      rw [hftc, ← h1, intervalIntegral.integral_symm a b, ← intervalIntegral.integral_neg])

private lemma realLineEval_realLineReflect (u : W1p volume (⊤ : Opens ℝ) 2) (x : ℝ) :
    realLineEval (realLineReflect u) x = realLineEval u (-x) :=
  realLineEval_ofRealLineFTC _ _ _ _ x

private lemma firstMinSol_comp_neg_zero {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (x : ℝ) :
    realLineEval (firstMinSol (fun t ↦ V (-t)) 0) x = realLineEval (firstMinSol V 0) (-x) := by
  let V' : ℝ → ℝ := fun t ↦ V (-t)
  have hV' := hV.comp_neg
  let u₀ := firstMinSol V 0
  let w := realLineReflect u₀
  have hw_at : realLineEval w 0 = 1 := by
    dsimp only [w]
    rw [realLineEval_realLineReflect, neg_zero, realLineEval_firstMinSol_self hV 0]
  have hw_ortho : ∀ v : W1p volume (⊤ : Opens ℝ) 2, realLineEval v 0 = 0 →
      potentialInner V' w v = 0 := by
    intro v hv0
    have hvr0 : realLineEval (realLineReflect v) 0 = 0 := by
      rw [realLineEval_realLineReflect, neg_zero, hv0]
    have hortho := potentialInner_firstMinSol_eq_zero hV 0 hvr0
    have heq : potentialInner V' w v = potentialInner V u₀ (realLineReflect v) := by
      rw [potentialInner_def, potentialInner_def]
      have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
      rw [← hmp.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding (fun t ↦
        (h1DerivL u₀ : ℝ → ℝ) t * (h1DerivL (realLineReflect v) : ℝ → ℝ) t +
          V t * (h1ValueL u₀ : ℝ → ℝ) t * (h1ValueL (realLineReflect v) : ℝ → ℝ) t)]
      refine integral_congr_ae ?_
      have hw_d : (h1DerivL w : ℝ → ℝ) =ᵐ[volume] fun t ↦ -(h1DerivL u₀ : ℝ → ℝ) (-t) :=
        h1DerivL_ofRealLineFTC_ae _ _ _ _
      have hv_d : (h1DerivL (realLineReflect v) : ℝ → ℝ) =ᵐ[volume]
          fun t ↦ -(h1DerivL v : ℝ → ℝ) (-t) :=
        h1DerivL_ofRealLineFTC_ae _ _ _ _
      filter_upwards [hw_d, hmp.quasiMeasurePreserving.ae hv_d,
        h1ValueL_ae_eq_realLineEval w, h1ValueL_ae_eq_realLineEval v,
        hmp.quasiMeasurePreserving.ae (h1ValueL_ae_eq_realLineEval u₀),
        hmp.quasiMeasurePreserving.ae (h1ValueL_ae_eq_realLineEval (realLineReflect v))]
        with t hwd hvd hwv hvv huv hvrv
      have hvd' :
          (h1DerivL (realLineReflect v) : ℝ → ℝ) (-t) = -(h1DerivL v : ℝ → ℝ) t := by
        simpa using hvd
      rw [hwd, hvd', hwv, hvv, huv, hvrv,
        realLineEval_realLineReflect, realLineEval_realLineReflect]
      simp only [neg_neg, V']
      ring
    rw [heq, hortho]
  have hw_eq : w = firstMinSol V' 0 := eq_firstMinSol_of_ortho hV' hw_at hw_ortho
  rw [← hw_eq, realLineEval_realLineReflect]

private lemma fundSolPlus_eq_fundSolMinus_comp_neg {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (x : ℝ) :
    fundSolPlus V x = fundSolMinus (fun t ↦ V (-t)) (-x) := by
  let V' : ℝ → ℝ := fun t ↦ V (-t)
  have hV' := hV.comp_neg
  have hslope : leftDerivAt V' 0 = -rightDerivAt V 0 := by
    have hneg : HasDerivWithinAt (fun t : ℝ ↦ -t) (-1) (Iic 0) 0 :=
      (hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt
    have hci : HasDerivWithinAt (realLineEval (firstMinSol V 0))
        (rightDerivAt V 0) (Ici 0) (-0) := by
      rw [neg_zero, rightDerivAt_eq_neg_integral_Ici hV 0]
      exact hasDerivWithinAt_firstMinSol_Ici hV 0
    have hdiff0 : HasDerivWithinAt (realLineEval (firstMinSol V 0) ∘ fun t : ℝ ↦ -t)
        (rightDerivAt V 0 * -1) (Iic 0) 0 :=
      hci.comp (0 : ℝ) hneg (fun t ht ↦ mem_Ici.mpr (neg_nonneg.mpr (mem_Iic.mp ht)))
    have hdiff : HasDerivWithinAt (fun t ↦ realLineEval (firstMinSol V 0) (-t))
        (-rightDerivAt V 0) (Iic 0) 0 := by
      simpa [Function.comp_def, mul_neg_one] using hdiff0
    have hwithin : HasDerivWithinAt (realLineEval (firstMinSol V' 0))
        (-rightDerivAt V 0) (Iic 0) 0 :=
      hdiff.congr (fun t _ ↦ firstMinSol_comp_neg_zero hV t)
        (firstMinSol_comp_neg_zero hV 0)
    rw [leftDerivAt_def]
    exact hwithin.derivWithin (uniqueDiffWithinAt_Iic 0)
  let ψ : ℝ → ℝ := fun t ↦ fundSolMinus V' (-t)
  have hφm := isSecondOrderMildSol_fundSolMinus hV'
  have hψ : ODE.IsSecondOrderMildSol V ψ := by
    have hd : ∀ t : ℝ, HasDerivAt ψ (-deriv (fundSolMinus V') (-t)) t := fun t ↦
      ((hφm.hasDerivAt (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by ring)
    have hderiv_ψ : deriv ψ = fun t ↦ -deriv (fundSolMinus V') (-t) := funext fun t ↦ (hd t).deriv
    refine ⟨hφm.contDiff.comp contDiff_neg, ?_, fun t ↦ ?_⟩
    · have hloc := locallyIntegrable_comp_neg hφm.locallyIntegrable_mul
      simpa [ψ, V'] using hloc
    · rw [hderiv_ψ]
      dsimp only [ψ, V']
      rw [neg_zero]
      have hsub := hφm.deriv_eq_add_intervalIntegral (-t)
      have hneg_int : ∫ s in (0 : ℝ)..(-t), V' s * fundSolMinus V' s =
          -(∫ s in (-t)..(0 : ℝ), V' s * fundSolMinus V' s) :=
        intervalIntegral.integral_symm (-t) 0
      rw [hneg_int, show (0 : ℝ) = -0 by norm_num, ← intervalIntegral.integral_comp_neg
        (fun s ↦ V' s * fundSolMinus V' s) (a := 0) (b := t)] at hsub
      rw [neg_zero] at hsub
      dsimp only [V'] at hsub
      simp only [neg_neg] at hsub
      linarith
  have hψ0 : ψ 0 = 1 := by
    dsimp only [ψ]
    rw [neg_zero, fundSolMinus_zero hV']
  have hdψ0 : deriv ψ 0 = rightDerivAt V 0 := by
    have hd0 : HasDerivAt (fundSolMinus V') (deriv (fundSolMinus V') 0) (-0) := by
      rw [neg_zero]; exact hφm.hasDerivAt 0
    have hd : HasDerivAt (fun t ↦ fundSolMinus V' (-t)) (-deriv (fundSolMinus V') 0) 0 :=
      (hd0.comp (0 : ℝ) (hasDerivAt_neg 0)).congr_deriv (by ring)
    have hd' : deriv ψ 0 = -deriv (fundSolMinus V') 0 := hd.deriv
    rw [hd', deriv_fundSolMinus_zero hV', hslope, neg_neg]
  exact ODE.eq_of_isSecondOrderMildSol_eq_at (hV.memLp.locallyIntegrable le_top)
    (isSecondOrderMildSol_fundSolPlus hV) hψ 0
    (by rw [fundSolPlus_zero hV, hψ0]) (by rw [deriv_fundSolPlus_zero hV, hdψ0]) x

/-- Strict positivity `0 < φ_+(x)` for all `x ∈ ℝ`. -/
theorem fundSolPlus_pos {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (x : ℝ) :
    0 < fundSolPlus V x := by
  rw [fundSolPlus_eq_fundSolMinus_comp_neg hV x]
  exact fundSolMinus_pos hV.comp_neg (-x)

/-- **Two-sided exponential bounds `\eqref{phi+}`** for `φ_+`:
`√(v₀ / v₁) exp(-max(√v₀ x, √v₁ x)) ≤ φ_+(x) ≤ √(v₁ / v₀) exp(-min(√v₀ x, √v₁ x))` (`x ∈ ℝ`). -/
theorem fundSolPlus_bounds {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (x : ℝ) :
    Real.sqrt (v₀ / v₁) * Real.exp (-max (Real.sqrt v₀ * x) (Real.sqrt v₁ * x)) ≤
        fundSolPlus V x ∧
      fundSolPlus V x ≤
        Real.sqrt (v₁ / v₀) * Real.exp (-min (Real.sqrt v₀ * x) (Real.sqrt v₁ * x)) := by
  rw [fundSolPlus_eq_fundSolMinus_comp_neg hV x]
  have hb := fundSolMinus_bounds hV.comp_neg (-x)
  have hmin : min (Real.sqrt v₀ * -x) (Real.sqrt v₁ * -x) =
      -max (Real.sqrt v₀ * x) (Real.sqrt v₁ * x) := by
    simp only [mul_neg, min_neg_neg]
  have hmax : max (Real.sqrt v₀ * -x) (Real.sqrt v₁ * -x) =
      -min (Real.sqrt v₀ * x) (Real.sqrt v₁ * x) := by
    simp only [mul_neg, max_neg_neg]
  rwa [hmin, hmax] at hb

private lemma integrableOn_potential_mul_fundSolMinus_Iic {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (x : ℝ) :
    IntegrableOn (fun t : ℝ ↦ V t * fundSolMinus V t) (Iic x) volume := by
  have h0 : IntegrableOn (fun t : ℝ ↦ V t * fundSolMinus V t) (Iic 0) volume := by
    refine (integrable_potential_mul_firstMinSol hV 0).integrableOn.congr_fun
      (fun t ht ↦ ?_) measurableSet_Iic
    rw [fundSolMinus_eq_firstMinSol_of_nonpos hV (mem_Iic.mp ht)]
  have hseg : IntegrableOn (fun t : ℝ ↦ V t * fundSolMinus V t) (Ioc 0 (max x 0)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_max_right x 0)).mp
      ((isSecondOrderMildSol_fundSolMinus hV).intervalIntegrable_mul 0 (max x 0))
  have hunion :
      IntegrableOn (fun t : ℝ ↦ V t * fundSolMinus V t) (Iic 0 ∪ Ioc 0 (max x 0)) volume :=
    h0.union hseg
  rw [Iic_union_Ioc_eq_Iic (le_max_right x 0)] at hunion
  exact hunion.mono_set (Iic_subset_Iic.mpr (le_max_left x 0))

private lemma deriv_fundSolMinus_eq_integral_Iic {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (x : ℝ) :
    deriv (fundSolMinus V) x = ∫ t in Iic x, V t * fundSolMinus V t := by
  have hφ := isSecondOrderMildSol_fundSolMinus hV
  have h_id : ∀ n : ℕ,
      let R : ℝ := |x| + (n : ℝ) + 1
      deriv (fundSolMinus V) x =
        (∫ t in Iic x, V t * fundSolMinus V t) +
          (deriv (fundSolMinus V) (-R) - ∫ t in Iic (-R), V t * fundSolMinus V t) := by
    intro n R
    have hRx : -R ≤ x := by
      have : -|x| ≤ x := neg_abs_le x
      dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hsub := hφ.deriv_sub_eq_intervalIntegral (-R) x
    have hint_split : ∫ t in (-R)..x, V t * fundSolMinus V t =
        (∫ t in Iic x, V t * fundSolMinus V t) - ∫ t in Iic (-R), V t * fundSolMinus V t := by
      have hseg : IntegrableOn (fun t : ℝ ↦ V t * fundSolMinus V t) (Ioc (-R) x) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hRx).mp (hφ.intervalIntegrable_mul (-R) x)
      rw [intervalIntegral.integral_of_le hRx, ← Iic_union_Ioc_eq_Iic hRx,
        setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
          (integrableOn_potential_mul_fundSolMinus_Iic hV (-R)) hseg]
      ring
    linarith
  have hR_zero : ∀ n : ℕ,
      let R : ℝ := |x| + (n : ℝ) + 1
      deriv (fundSolMinus V) (-R) - ∫ t in Iic (-R), V t * fundSolMinus V t = 0 := by
    intro n R
    have hR_pos : 0 < R := by dsimp [R]; positivity
    have hR_neg : -R < 0 := by linarith
    have hd_eq : deriv (fundSolMinus V) (-R) = deriv (realLineEval (firstMinSol V 0)) (-R) := by
      have hev : fundSolMinus V =ᶠ[𝓝 (-R)] realLineEval (firstMinSol V 0) :=
        Filter.eventuallyEq_of_mem (Iio_mem_nhds hR_neg) fun t ht ↦
          fundSolMinus_eq_firstMinSol_of_nonpos hV ht.le
      exact hev.deriv_eq
    have hint_eq : ∫ t in Iic (-R), V t * fundSolMinus V t =
        ∫ t in Iic (-R), V t * realLineEval (firstMinSol V 0) t := by
      refine setIntegral_congr_fun measurableSet_Iic fun t ht ↦ ?_
      rw [fundSolMinus_eq_firstMinSol_of_nonpos hV ((mem_Iic.mp ht).trans hR_neg.le)]
    rw [hd_eq, hint_eq, deriv_firstMinSol_eq_integral_Iic hV hR_neg, sub_self]
  have h0 := h_id 0
  have hz0 := hR_zero 0
  dsimp only at h0 hz0
  linarith

private lemma deriv_fundSolPlus_eq_neg_integral_Ici {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (x : ℝ) :
    deriv (fundSolPlus V) x = -(∫ t in Ici x, V t * fundSolPlus V t) := by
  let V' : ℝ → ℝ := fun t ↦ V (-t)
  have hV' := hV.comp_neg
  have hφm := isSecondOrderMildSol_fundSolMinus hV'
  have hd : HasDerivAt (fun t ↦ fundSolMinus V' (-t)) (-deriv (fundSolMinus V') (-x)) x :=
    ((hφm.hasDerivAt (-x)).comp x (hasDerivAt_neg x)).congr_deriv (by ring)
  have hfeq : fundSolPlus V = fun t ↦ fundSolMinus V' (-t) :=
    funext fun t ↦ fundSolPlus_eq_fundSolMinus_comp_neg hV t
  rw [hfeq, hd.deriv, deriv_fundSolMinus_eq_integral_Iic hV' (-x)]
  congr 1
  have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hpre : Neg.neg ⁻¹' Iic (-x) = Ici x := by ext t; simp
  have hmeas_pre : MeasurableSet (Neg.neg ⁻¹' Iic (-x)) := by
    rw [hpre]; exact measurableSet_Ici
  rw [← hpre, ← hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
    (fun t ↦ V' t * fundSolMinus V' t) (Iic (-x))]
  refine setIntegral_congr_fun hmeas_pre fun t _ ↦ ?_
  simp only [V', neg_neg]

/-- Strict monotonicity `0 < φ_-'(x)` for all `x ∈ ℝ`. -/
theorem deriv_fundSolMinus_pos {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (x : ℝ) :
    0 < deriv (fundSolMinus V) x := by
  rw [deriv_fundSolMinus_eq_integral_Iic hV x]
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (by linarith : x - 1 ≤ x))
    (isSecondOrderMildSol_fundSolMinus hV).continuous.continuousOn
  let c : ℝ := v₀ * fundSolMinus V t₀
  have hc_pos : 0 < c := mul_pos hV.v₀_pos (fundSolMinus_pos hV t₀)
  have h1 : c ≤ ∫ t in Ioc (x - 1) x, V t * fundSolMinus V t := by
    have hconst : ∫ _ in Ioc (x - 1) x, c = c := by
      simp [Measure.real, Real.volume_Ioc]
    rw [← hconst]
    have hae : ∀ᵐ t ∂volume.restrict (Ioc (x - 1) x), c ≤ V t * fundSolMinus V t := by
      have hv : ∀ᵐ t ∂volume.restrict (Ioc (x - 1) x), v₀ ≤ V t :=
        ae_restrict_of_ae (μ := volume) (s := Ioc (x - 1) x) hV.ae_v₀_le
      have hm : ∀ᵐ t ∂volume.restrict (Ioc (x - 1) x), t ∈ Ioc (x - 1) x :=
        ae_restrict_mem measurableSet_Ioc
      filter_upwards [hv, hm] with t ht hmem
      exact mul_le_mul ht (ht₀_min (Ioc_subset_Icc_self hmem)) (fundSolMinus_pos hV t₀).le
        (hV.v₀_pos.le.trans ht)
    exact setIntegral_mono_ae_restrict (integrableOn_const (hs := by simp))
      ((integrableOn_potential_mul_fundSolMinus_Iic hV x).mono_set Ioc_subset_Iic_self) hae
  have h2 : ∫ t in Ioc (x - 1) x, V t * fundSolMinus V t ≤
      ∫ t in Iic x, V t * fundSolMinus V t := by
    refine setIntegral_mono_set (integrableOn_potential_mul_fundSolMinus_Iic hV x) ?_
      Ioc_subset_Iic_self.eventuallySubset
    filter_upwards [ae_restrict_of_ae (μ := volume) (s := Iic x) hV.ae_nonneg] with t ht
    exact mul_nonneg ht (fundSolMinus_pos hV t).le
  linarith

/-- Strict anti-monotonicity `φ_+'(x) < 0` for all `x ∈ ℝ`. -/
theorem deriv_fundSolPlus_neg {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (x : ℝ) :
    deriv (fundSolPlus V) x < 0 := by
  let V' : ℝ → ℝ := fun t ↦ V (-t)
  have hV' := hV.comp_neg
  have hφm := isSecondOrderMildSol_fundSolMinus hV'
  have hd : HasDerivAt (fun t ↦ fundSolMinus V' (-t)) (-deriv (fundSolMinus V') (-x)) x :=
    ((hφm.hasDerivAt (-x)).comp x (hasDerivAt_neg x)).congr_deriv (by ring)
  have hfeq : fundSolPlus V = fun t ↦ fundSolMinus V' (-t) :=
    funext fun t ↦ fundSolPlus_eq_fundSolMinus_comp_neg hV t
  rw [hfeq, hd.deriv]
  linarith [deriv_fundSolMinus_pos hV' (-x)]

private lemma memLp_Iio_of_eq_on_Iio_zero {h h₀ : ℝ → ℝ} (a : ℝ)
    (hh_cont : Continuous h) (hh₀_lp : MemLp h₀ 2 (volume : Measure ℝ))
    (heq : ∀ t < 0, h t = h₀ t) :
    MemLp h 2 (volume.restrict (Iio a)) := by
  rw [memLp_two_iff_integrable_sq hh_cont.aestronglyMeasurable.restrict]
  have hsub : Iio a ⊆ Iio 0 ∪ Icc 0 (max a 0) := fun t ht ↦ by
    rcases lt_or_ge t 0 with h0 | h0
    · exact Or.inl h0
    · exact Or.inr ⟨h0, (mem_Iio.mp ht).le.trans (le_max_left a 0)⟩
  have h1 : IntegrableOn (fun t ↦ ‖h t‖ ^ 2) (Iio 0) volume := by
    refine (hh₀_lp.norm.integrable_sq.integrableOn).congr_fun (fun t ht ↦ ?_) measurableSet_Iio
    rw [heq t ht]
  have h2 : IntegrableOn (fun t ↦ ‖h t‖ ^ 2) (Icc 0 (max a 0)) volume :=
    (hh_cont.norm.pow 2).integrableOn_Icc
  simpa only [Real.norm_eq_abs, sq_abs] using ((h1.union h2).mono_set hsub).integrable

private lemma memLp_Ioi_of_eq_on_Ioi_zero {h h₀ : ℝ → ℝ} (a : ℝ)
    (hh_cont : Continuous h) (hh₀_lp : MemLp h₀ 2 (volume : Measure ℝ))
    (heq : ∀ t > 0, h t = h₀ t) :
    MemLp h 2 (volume.restrict (Ioi a)) := by
  rw [memLp_two_iff_integrable_sq hh_cont.aestronglyMeasurable.restrict]
  have hsub : Ioi a ⊆ Icc (min a 0) 0 ∪ Ioi 0 := fun t ht ↦ by
    rcases lt_or_ge 0 t with h0 | h0
    · exact Or.inr h0
    · exact Or.inl ⟨(min_le_left a 0).trans (mem_Ioi.mp ht).le, h0⟩
  have h1 : IntegrableOn (fun t ↦ ‖h t‖ ^ 2) (Icc (min a 0) 0) volume :=
    (hh_cont.norm.pow 2).integrableOn_Icc
  have h2 : IntegrableOn (fun t ↦ ‖h t‖ ^ 2) (Ioi 0) volume := by
    refine (hh₀_lp.norm.integrable_sq.integrableOn).congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    rw [heq t ht]
  simpa only [Real.norm_eq_abs, sq_abs] using ((h1.union h2).mono_set hsub).integrable

/-- **Piecewise fundamental-solution representation `\eqref{uax}`**:
`u_a(x) = φ_-(x) / φ_-(a)` for `x < a`, and `u_a(x) = φ_+(x) / φ_+(a)` for `x ≥ a`. -/
theorem firstMinSol_eq_piecewise_fundSol {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (a x : ℝ) :
    realLineEval (firstMinSol V a) x =
      if x < a then fundSolMinus V x / fundSolMinus V a
      else fundSolPlus V x / fundSolPlus V a := by
  have hφm := isSecondOrderMildSol_fundSolMinus hV
  have hφp := isSecondOrderMildSol_fundSolPlus hV
  have hφm_a : fundSolMinus V a ≠ 0 := (fundSolMinus_pos hV a).ne'
  have hφp_a : fundSolPlus V a ≠ 0 := (fundSolPlus_pos hV a).ne'
  let cM : ℝ := (fundSolMinus V a)⁻¹
  let cP : ℝ := (fundSolPlus V a)⁻¹
  let f₁ : ℝ → ℝ := fun t ↦ cM * fundSolMinus V t
  let g₁ : ℝ → ℝ := fun t ↦ cM * deriv (fundSolMinus V) t
  let f₂ : ℝ → ℝ := fun t ↦ cP * fundSolPlus V t
  let g₂ : ℝ → ℝ := fun t ↦ cP * deriv (fundSolPlus V) t
  let u₀ := firstMinSol V 0
  have hf₁_lp : MemLp f₁ 2 (volume.restrict (Iio a)) :=
    (memLp_Iio_of_eq_on_Iio_zero a hφm.continuous
      ((Lp.memLp (h1ValueL u₀)).ae_eq (h1ValueL_ae_eq_realLineEval u₀))
      (fun t ht ↦ fundSolMinus_eq_firstMinSol_of_nonpos hV ht.le)).const_mul cM
  have hg₁_lp : MemLp g₁ 2 (volume.restrict (Iio a)) := by
    refine (memLp_Iio_of_eq_on_Iio_zero a hφm.continuous_deriv
      ((Lp.memLp (h1DerivL u₀)).ae_eq (h1DerivL_firstMinSol_ae_eq_deriv hV 0))
      (fun t ht ↦ ?_)).const_mul cM
    rw [deriv_fundSolMinus_eq_integral_Iic hV t, deriv_firstMinSol_eq_integral_Iic hV ht]
    refine setIntegral_congr_fun measurableSet_Iic fun r hr ↦ ?_
    rw [fundSolMinus_eq_firstMinSol_of_nonpos hV ((mem_Iic.mp hr).trans ht.le)]
  have hf₂_lp : MemLp f₂ 2 (volume.restrict (Ioi a)) :=
    (memLp_Ioi_of_eq_on_Ioi_zero a hφp.continuous
      ((Lp.memLp (h1ValueL u₀)).ae_eq (h1ValueL_ae_eq_realLineEval u₀))
      (fun t ht ↦ fundSolPlus_eq_firstMinSol_of_nonneg hV ht.le)).const_mul cP
  have hg₂_lp : MemLp g₂ 2 (volume.restrict (Ioi a)) := by
    refine (memLp_Ioi_of_eq_on_Ioi_zero a hφp.continuous_deriv
      ((Lp.memLp (h1DerivL u₀)).ae_eq (h1DerivL_firstMinSol_ae_eq_deriv hV 0))
      (fun t ht ↦ ?_)).const_mul cP
    rw [deriv_fundSolPlus_eq_neg_integral_Ici hV t, deriv_firstMinSol_eq_neg_integral_Ici hV ht]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ici fun r hr ↦ ?_
    rw [fundSolPlus_eq_firstMinSol_of_nonneg hV (ht.le.trans (mem_Ici.mp hr))]
  let w : W1p volume (⊤ : Opens ℝ) 2 :=
    glueAtPointRealLine (x₀ := a) (f₁ := f₁) (g₁ := g₁) (f₂ := f₂) (g₂ := g₂)
      (continuous_const.mul hφm.continuous).continuousOn
      (continuous_const.mul hφp.continuous).continuousOn
      (by simp [f₁, f₂, cM, cP, inv_mul_cancel₀ hφm_a, inv_mul_cancel₀ hφp_a])
      hf₁_lp hg₁_lp hf₂_lp hg₂_lp
      (fun s t _ _ ↦ by
        have hd : ∀ r : ℝ, HasDerivAt f₁ (g₁ r) r := fun r ↦
          ((hφm.hasDerivAt r).const_mul cM)
        exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hd r)
          ((continuous_const.mul hφm.continuous_deriv).intervalIntegrable s t)).symm)
      (fun s t _ _ ↦ by
        have hd : ∀ r : ℝ, HasDerivAt f₂ (g₂ r) r := fun r ↦
          ((hφp.hasDerivAt r).const_mul cP)
        exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hd r)
          ((continuous_const.mul hφp.continuous_deriv).intervalIntegrable s t)).symm)
  have hw_at : realLineEval w a = 1 := by
    rw [realLineEval_glueAtPointRealLine_of_ge _ _ _ _ _ _ _ _ _ le_rfl]
    simp [f₂, cP, inv_mul_cancel₀ hφp_a]
  have hw_ortho : ∀ v : W1p volume (⊤ : Opens ℝ) 2, realLineEval v a = 0 →
      potentialInner V w v = 0 := by
    intro v hva
    let f : ℝ → ℝ := fun t ↦
      (h1DerivL w : ℝ → ℝ) t * (h1DerivL v : ℝ → ℝ) t +
        V t * (h1ValueL w : ℝ → ℝ) t * (h1ValueL v : ℝ → ℝ) t
    have hf_int : Integrable f volume := integrable_potentialInner hV w v
    have h_ibp : ∀ R : ℝ, |a| < R →
        ∫ t in (-R)..R, f t = g₂ R * realLineEval v R - g₁ (-R) * realLineEval v (-R) := by
      intro R hR
      have ha_low : -R ≤ a := by linarith [neg_abs_le a]
      have ha_high : a ≤ R := by linarith [le_abs_self a]
      have hv_ac_deriv : ∀ s t : ℝ, s ≤ t →
          AbsolutelyContinuousOnInterval (realLineEval v) s t ∧
            ∀ᵐ r, r ∈ uIoc s t → HasDerivAt (realLineEval v) ((h1DerivL v : ℝ → ℝ) r) r := by
        intro s t hst
        have hfin : IsFiniteMeasure (volume.restrict (Ioo (s - 1) (t + 1))) :=
          ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
        have hg_int : IntegrableOn (h1DerivL v : ℝ → ℝ) (Ioo (s - 1) (t + 1)) volume :=
          ((Lp.memLp (h1DerivL v)).mono_measure Measure.restrict_le_self).integrable Fact.out
        have hweak : HasWeakLineDerivOn volume ⟨Ioo (s - 1) (t + 1), isOpen_Ioo⟩
            (realLineEval v) (h1DerivL v : ℝ → ℝ) 1 := by
          refine (((hasWeakLineDerivOn_const (μ := volume)
              (Ω := ⟨Ioo (s - 1) (t + 1), isOpen_Ioo⟩) (v := 1) (realLineEval v (s - 1))).add
            (hasWeakLineDerivOn_intervalIntegral_left hg_int)).congr_ae ?_).congr_ae_deriv
            (EventuallyEq.of_eq (zero_add _))
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with r _
          dsimp only [Pi.add_apply]; linarith [realLineEval_sub_eq_integral_h1DerivL v (s - 1) r]
        have hsub : uIcc s t ⊆ uIcc (s - 1) (t + 1) := by
          rw [uIcc_of_le (by linarith : s - 1 ≤ t + 1)]
          exact uIcc_subset_Icc ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        have hAC1 := hweak.absolutelyContinuousOnInterval hg_int
          (continuous_realLineEval v).continuousOn EventuallyEq.rfl (by linarith : s - 1 ≤ t + 1)
        refine ⟨hAC1.mono hsub, ?_⟩
        filter_upwards [hweak.ae_hasDerivAt (continuous_realLineEval v).continuousOn
          EventuallyEq.rfl (by linarith : s - 1 ≤ t + 1)] with r hr hmem
        refine hr ?_
        rw [uIoc_of_le (by linarith : s - 1 ≤ t + 1)]
        rw [uIoc_of_le hst] at hmem
        exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      have hL : ∫ t in (-R)..a, f t = g₁ a * realLineEval v a - g₁ (-R) * realLineEval v (-R) := by
        have hg1_ac : AbsolutelyContinuousOnInterval g₁ (-R) a :=
          (ContinuousLinearMap.mul ℝ ℝ cM).lipschitzWith.comp_absolutelyContinuousOnInterval
            (hφm.absolutelyContinuousOnInterval_deriv ha_low)
        have hAC : AbsolutelyContinuousOnInterval (fun t ↦ g₁ t * realLineEval v t) (-R) a :=
          hg1_ac.mul (hv_ac_deriv (-R) a ha_low).1
        have hderiv : ∀ᵐ t, t ∈ uIoc (-R) a →
            HasDerivAt (fun t ↦ g₁ t * realLineEval v t) (f t) t := by
          rw [uIoc_of_le ha_low]
          filter_upwards [(ae_restrict_iff' measurableSet_Iio).mp
              (h1DerivL_glueAtPointRealLine_Iio_ae _ _ _ _ _ _ _ _ _),
            h1ValueL_ae_eq_realLineEval w, h1ValueL_ae_eq_realLineEval v,
            (ae_deriv_deriv_fundSolMinus hV),
            (hv_ac_deriv (-R) a ha_low).2, volume.ae_ne a] with t hwd hwv hvv hφm2 hdv hta hmem
          have hmem' := mem_Ioc.mp hmem
          have hlt_a : t < a := lt_of_le_of_ne hmem'.2 hta
          have h1 := hwd hlt_a
          have h2 : realLineEval w t = f₁ t :=
            realLineEval_glueAtPointRealLine_of_le _ _ _ _ _ _ _ _ _ hlt_a.le
          have hdg1 : HasDerivAt g₁ (V t * f₁ t) t := by
            simpa [g₁, f₁, mul_left_comm, mul_assoc] using (hφm2.1.const_mul cM)
          refine (hdg1.mul (hdv (by rw [uIoc_of_le ha_low]; exact hmem))).congr_deriv ?_
          dsimp only [f]
          rw [h1, hwv, h2, hvv]
          ring
        exact hAC.integral_eq_sub_of_ae_hasDerivAt hderiv
      have hR_int : ∫ t in a..R, f t = g₂ R * realLineEval v R - g₂ a * realLineEval v a := by
        have hg2_ac : AbsolutelyContinuousOnInterval g₂ a R :=
          (ContinuousLinearMap.mul ℝ ℝ cP).lipschitzWith.comp_absolutelyContinuousOnInterval
            (hφp.absolutelyContinuousOnInterval_deriv ha_high)
        have hAC : AbsolutelyContinuousOnInterval (fun t ↦ g₂ t * realLineEval v t) a R :=
          hg2_ac.mul (hv_ac_deriv a R ha_high).1
        have hderiv : ∀ᵐ t, t ∈ uIoc a R →
            HasDerivAt (fun t ↦ g₂ t * realLineEval v t) (f t) t := by
          rw [uIoc_of_le ha_high]
          filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp
              (h1DerivL_glueAtPointRealLine_Ioi_ae _ _ _ _ _ _ _ _ _),
            h1ValueL_ae_eq_realLineEval w, h1ValueL_ae_eq_realLineEval v,
            (ae_deriv_deriv_fundSolPlus hV),
            (hv_ac_deriv a R ha_high).2, volume.ae_ne a] with t hwd hwv hvv hφp2 hdv hta hmem
          have hmem' := mem_Ioc.mp hmem
          have hgt_a : a < t := hmem'.1
          have h1 := hwd hgt_a
          have h2 : realLineEval w t = f₂ t :=
            realLineEval_glueAtPointRealLine_of_ge _ _ _ _ _ _ _ _ _ hgt_a.le
          have hdg2 : HasDerivAt g₂ (V t * f₂ t) t := by
            simpa [g₂, f₂, mul_left_comm, mul_assoc] using (hφp2.1.const_mul cP)
          refine (hdg2.mul (hdv (by rw [uIoc_of_le ha_high]; exact hmem))).congr_deriv ?_
          dsimp only [f]
          rw [h1, hwv, h2, hvv]
          ring
        exact hAC.integral_eq_sub_of_ae_hasDerivAt hderiv
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hf_int.intervalIntegrable (a := -R) (b := a))
        (hf_int.intervalIntegrable (a := a) (b := R)), hL, hR_int, hva]
      ring
    have hlim_int : Tendsto (fun n : ℕ ↦ ∫ t in (-(|a| + (n : ℝ) + 1))..(|a| + (n : ℝ) + 1), f t)
        atTop (𝓝 (potentialInner V w v)) := by
      rw [potentialInner_def]
      have htop : Tendsto (fun n : ℕ ↦ |a| + (n : ℝ) + 1) atTop atTop := by
        have hn : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        simpa [add_assoc] using tendsto_const_nhds.add_atTop hn
      have hbot : Tendsto (fun n : ℕ ↦ -(|a| + (n : ℝ) + 1)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp htop
      have hsplit_int : ∫ t : ℝ, f t = (∫ t in Iic (0 : ℝ), f t) + ∫ t in Ioi (0 : ℝ), f t := by
        rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
          hf_int.integrableOn hf_int.integrableOn, Iic_union_Ioi, setIntegral_univ]
      rw [hsplit_int]
      refine ((intervalIntegral_tendsto_integral_Iic 0 hf_int.integrableOn hbot).add
        (intervalIntegral_tendsto_integral_Ioi 0 hf_int.integrableOn htop)).congr' ?_
      filter_upwards with n
      exact intervalIntegral.integral_add_adjacent_intervals
        (hf_int.intervalIntegrable (a := -(|a| + (n : ℝ) + 1)) (b := 0))
        (hf_int.intervalIntegrable (a := 0) (b := |a| + (n : ℝ) + 1))
    have hlim_bd : Tendsto (fun n : ℕ ↦
        g₂ (|a| + (n : ℝ) + 1) * realLineEval v (|a| + (n : ℝ) + 1) -
          g₁ (-(|a| + (n : ℝ) + 1)) * realLineEval v (-(|a| + (n : ℝ) + 1)))
        atTop (𝓝 0) := by
      have htop : Tendsto (fun n : ℕ ↦ |a| + (n : ℝ) + 1) atTop atTop := by
        have hn : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        simpa [add_assoc] using tendsto_const_nhds.add_atTop hn
      have hbot : Tendsto (fun n : ℕ ↦ -(|a| + (n : ℝ) + 1)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp htop
      have hg2_bdd : ∀ n : ℕ, |g₂ (|a| + (n : ℝ) + 1)| ≤ |cP| * (v₁ / Real.sqrt v₀) := by
        intro n
        let R : ℝ := |a| + (n : ℝ) + 1
        have hR_pos : 0 < R := by dsimp [R]; positivity
        have heq_d : deriv (fundSolPlus V) R = deriv (realLineEval u₀) R :=
          (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hR_pos) fun t ht ↦
            fundSolPlus_eq_firstMinSol_of_nonneg hV ht.le).deriv_eq
        have hb := firstMinSol_deriv_bounds hV (x := R) (a := 0) hR_pos.ne'
        rw [realSign_of_neg (by linarith), neg_one_mul] at hb
        have hneg : deriv (realLineEval u₀) R ≤ 0 := by
          have := (mul_nonneg (div_nonneg hV.v₀_pos.le (Real.sqrt_nonneg _))
            (Real.exp_nonneg _)).trans hb.1
          linarith
        dsimp only [g₂]
        rw [abs_mul, heq_d, abs_of_nonpos hneg]
        refine mul_le_mul_of_nonneg_left (hb.2.trans ?_) (abs_nonneg _)
        have hexp : Real.exp (-Real.sqrt v₀ * |R - 0|) ≤ 1 := by
          rw [Real.exp_le_one_iff]; nlinarith [Real.sqrt_pos.mpr hV.v₀_pos, abs_nonneg (R - 0)]
        calc (v₁ / Real.sqrt v₀) * Real.exp (-Real.sqrt v₀ * |R - 0|)
            ≤ (v₁ / Real.sqrt v₀) * 1 :=
              mul_le_mul_of_nonneg_left hexp (div_nonneg hV.v₁_pos.le (Real.sqrt_nonneg _))
          _ = v₁ / Real.sqrt v₀ := mul_one _
      have hg1_bdd : ∀ n : ℕ, |g₁ (-(|a| + (n : ℝ) + 1))| ≤ |cM| * (v₁ / Real.sqrt v₀) := by
        intro n
        let R : ℝ := |a| + (n : ℝ) + 1
        have hR_pos : 0 < R := by dsimp [R]; positivity
        have heq_d : deriv (fundSolMinus V) (-R) = deriv (realLineEval u₀) (-R) :=
          (Filter.eventuallyEq_of_mem (Iio_mem_nhds (by linarith : -R < 0)) fun t ht ↦
            fundSolMinus_eq_firstMinSol_of_nonpos hV ht.le).deriv_eq
        have hb := firstMinSol_deriv_bounds hV (x := -R) (a := 0) (by linarith)
        rw [realSign_of_pos (by linarith), one_mul] at hb
        have hpos : 0 ≤ deriv (realLineEval u₀) (-R) :=
          (mul_nonneg (div_nonneg hV.v₀_pos.le (Real.sqrt_nonneg _))
            (Real.exp_nonneg _)).trans hb.1
        dsimp only [g₁]
        rw [abs_mul, heq_d, abs_of_nonneg hpos]
        refine mul_le_mul_of_nonneg_left (hb.2.trans ?_) (abs_nonneg _)
        have hexp : Real.exp (-Real.sqrt v₀ * |-R - 0|) ≤ 1 := by
          rw [Real.exp_le_one_iff]; nlinarith [Real.sqrt_pos.mpr hV.v₀_pos, abs_nonneg (-R - 0)]
        calc (v₁ / Real.sqrt v₀) * Real.exp (-Real.sqrt v₀ * |-R - 0|)
            ≤ (v₁ / Real.sqrt v₀) * 1 :=
              mul_le_mul_of_nonneg_left hexp (div_nonneg hV.v₁_pos.le (Real.sqrt_nonneg _))
          _ = v₁ / Real.sqrt v₀ := mul_one _
      have hterm1 : Tendsto (fun n : ℕ ↦
          g₂ (|a| + (n : ℝ) + 1) * realLineEval v (|a| + (n : ℝ) + 1)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hlim1 := Filter.Tendsto.const_mul (|cP| * (v₁ / Real.sqrt v₀))
          (((tendsto_realLineEval_atTop v).comp htop).norm)
        have hlim1' : Tendsto (fun n : ℕ ↦ (|cP| * (v₁ / Real.sqrt v₀)) *
            ‖realLineEval v (|a| + (n : ℝ) + 1)‖) atTop (𝓝 0) := by
          simpa using hlim1
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim1'
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hg2_bdd n) (abs_nonneg _)
      have hterm2 : Tendsto (fun n : ℕ ↦
          g₁ (-(|a| + (n : ℝ) + 1)) * realLineEval v (-(|a| + (n : ℝ) + 1))) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hlim2 := Filter.Tendsto.const_mul (|cM| * (v₁ / Real.sqrt v₀))
          (((tendsto_realLineEval_atBot v).comp hbot).norm)
        have hlim2' : Tendsto (fun n : ℕ ↦ (|cM| * (v₁ / Real.sqrt v₀)) *
            ‖realLineEval v (-(|a| + (n : ℝ) + 1))‖) atTop (𝓝 0) := by
          simpa using hlim2
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim2'
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hg1_bdd n) (abs_nonneg _)
      simpa using hterm1.sub hterm2
    have heq : (fun n : ℕ ↦ ∫ t in (-(|a| + (n : ℝ) + 1))..(|a| + (n : ℝ) + 1), f t) =
        fun n : ℕ ↦ g₂ (|a| + (n : ℝ) + 1) * realLineEval v (|a| + (n : ℝ) + 1) -
          g₁ (-(|a| + (n : ℝ) + 1)) * realLineEval v (-(|a| + (n : ℝ) + 1)) :=
      funext fun n ↦ h_ibp (|a| + (n : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    rw [heq] at hlim_int
    exact tendsto_nhds_unique hlim_int hlim_bd
  have hw_eq : w = firstMinSol V a := eq_firstMinSol_of_ortho hV hw_at hw_ortho
  have hval := congrArg (fun z ↦ realLineEval z x) hw_eq
  rw [← hval]
  split_ifs with hlt
  · rw [realLineEval_glueAtPointRealLine_of_le _ _ _ _ _ _ _ _ _ hlt.le]
    simp [f₁, cM, div_eq_inv_mul]
  · rw [realLineEval_glueAtPointRealLine_of_ge _ _ _ _ _ _ _ _ _ (not_lt.mp hlt)]
    simp [f₂, cP, div_eq_inv_mul]

/-- **Uniqueness of `φ_+` (`\label{phipm}`, `\eqref{ivp}`)**: any global mild solution `ψ` of
`ψ'' = V ψ` with `ψ(0) = 1` and `lim_{x → +∞} ψ(x) = 0` coincides with `fundSolPlus V`. -/
theorem unique_fundSolPlus {V ψ : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (hψ : ODE.IsSecondOrderMildSol V ψ)
    (hψ0 : ψ 0 = 1) (hψ_lim : Tendsto ψ atTop (𝓝 0)) (x : ℝ) :
    ψ x = fundSolPlus V x := by
  have hW : TauCeti.scalarWronskian (fundSolPlus V) (deriv (fundSolPlus V))
      (fundSolMinus V) (deriv (fundSolMinus V)) 0 ≠ 0 := by
    rw [TauCeti.scalarWronskian_apply, fundSolPlus_zero hV, fundSolMinus_zero hV,
      deriv_fundSolPlus_zero hV, deriv_fundSolMinus_zero hV, one_mul, mul_one]
    exact leftDerivAt_sub_rightDerivAt_ne_zero hV 0
  obtain ⟨c₁, c₂, hcomb⟩ := ODE.exists_eq_add_smul_of_isSecondOrderMildSol
    (hV.memLp.locallyIntegrable le_top) (isSecondOrderMildSol_fundSolPlus hV)
    (isSecondOrderMildSol_fundSolMinus hV) hψ hW
  have hc₂ : c₂ = 0 := by
    by_contra hne
    have hs₀ : 0 < Real.sqrt v₀ := Real.sqrt_pos.mpr hV.v₀_pos
    have hratio : 0 < Real.sqrt (v₀ / v₁) := Real.sqrt_pos.mpr (div_pos hV.v₀_pos hV.v₁_pos)
    have hφm_atTop : Tendsto (fundSolMinus V) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_
        ((Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hs₀)).const_mul_atTop hratio)
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have h1 := (fundSolMinus_bounds hV t).1
      have hmin : min (Real.sqrt v₀ * t) (Real.sqrt v₁ * t) = Real.sqrt v₀ * t :=
        min_eq_left (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hV.v₀_le_v₁) ht)
      rwa [hmin] at h1
    have hc₁_lim : Tendsto (fun t ↦ c₁ * fundSolPlus V t) atTop (𝓝 0) := by
      simpa using (tendsto_fundSolPlus_atTop hV).const_mul c₁
    have hdiff_zero : Tendsto (fun t ↦ |ψ t - c₁ * fundSolPlus V t|) atTop (𝓝 0) := by
      simpa using (hψ_lim.sub hc₁_lim).abs
    have hdiff_top : Tendsto (fun t ↦ |ψ t - c₁ * fundSolPlus V t|) atTop atTop := by
      have heq : (fun t ↦ |ψ t - c₁ * fundSolPlus V t|) = fun t ↦ |c₂| * fundSolMinus V t := by
        ext t
        rw [hcomb t, add_sub_cancel_left, abs_mul, abs_of_pos (fundSolMinus_pos hV t)]
      rw [heq]
      exact hφm_atTop.const_mul_atTop (abs_pos.mpr hne)
    exact not_tendsto_atTop_of_tendsto_nhds hdiff_zero hdiff_top
  have hc₁ : c₁ = 1 := by
    have h0 := hcomb 0
    rw [hψ0, hc₂, zero_mul, add_zero, fundSolPlus_zero hV, mul_one] at h0
    exact h0.symm
  rw [hcomb x, hc₁, hc₂, one_mul, zero_mul, add_zero]

private lemma isSecondOrderMildSol_comp_neg {V ψ : ℝ → ℝ} (hψ : ODE.IsSecondOrderMildSol V ψ) :
    ODE.IsSecondOrderMildSol (fun t ↦ V (-t)) (fun t ↦ ψ (-t)) := by
  refine ⟨hψ.contDiff.comp contDiff_neg,
    locallyIntegrable_comp_neg hψ.locallyIntegrable_mul,
    fun t ↦ ?_⟩
  have hderiv : ∀ s : ℝ, deriv (fun r ↦ ψ (-r)) s = -deriv ψ (-s) := fun s ↦ by
    have hd' : HasDerivAt (fun r ↦ ψ (-r)) (-deriv ψ (-s)) s :=
      ((hψ.hasDerivAt (-s)).comp s (hasDerivAt_neg s)).congr_deriv (by simp)
    exact hd'.deriv
  rw [hderiv t, hderiv 0, neg_zero, hψ.deriv_eq_add_intervalIntegral (-t),
    intervalIntegral.integral_symm (-t) 0, show (0 : ℝ) = -0 by norm_num,
    ← intervalIntegral.integral_comp_neg (fun s ↦ V s * ψ s) (a := 0) (b := t), neg_zero]
  ring

/-- **Uniqueness of `φ_-` (`\label{phipm}`, `\eqref{ivp}`)**: any global mild solution `ψ` of
`ψ'' = V ψ` with `ψ(0) = 1` and `lim_{x → -∞} ψ(x) = 0` coincides with `fundSolMinus V`. -/
theorem unique_fundSolMinus {V ψ : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (hψ : ODE.IsSecondOrderMildSol V ψ)
    (hψ0 : ψ 0 = 1) (hψ_lim : Tendsto ψ atBot (𝓝 0)) (x : ℝ) :
    ψ x = fundSolMinus V x := by
  have huniq := unique_fundSolPlus hV.comp_neg (isSecondOrderMildSol_comp_neg hψ)
    (by simpa using hψ0) (hψ_lim.comp tendsto_neg_atTop_atBot) (-x)
  have href := fundSolPlus_eq_fundSolMinus_comp_neg hV.comp_neg (-x)
  simp only [neg_neg] at huniq href
  exact huniq.trans href

end FundamentalSolutions

end Papers.arxiv_2311_00708





