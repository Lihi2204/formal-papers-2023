module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubhanshu Shekhar, Aaditya Ramdas, "On the
   near-optimality of betting confidence sets for bounded means", arXiv:2310.01547,
   https://arxiv.org/abs/2310.01547. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys
public import PaperLib.InformationTheory.KullbackLeibler.Gaussian
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2310_01547.InfoProjectionDual
public import Papers.arxiv_2310_01547.NonasympCILower
public import TauCeti.Probability.Distributions.Gaussian.Quantile

import PaperLib.InformationTheory.KullbackLeibler.EventProjection

/-!
# Instantiations of the Non-Asymptotic CI Lower Bound (arXiv:2310.01547, §6.1)

Formalizes the Section 6.1 instantiations of `prop:lower-bound-1` (`newMain.tex:504–523`) for
one-parameter Bernoulli and fixed-variance Gaussian families:
- **Bernoulli family** (`bernoulliClass`): closed-form `klInfPlusUnit`, `klInfMinusUnit`,
  `klInfPlus`, and `klInfMinus` equal to `InformationTheory.binaryKLDiv (p : ℝ) m`, equality of
  the parametric Bernoulli and full `[0, 1]`-bounded information projections and inverses, strict
  monotonicity / antitonicity and closed-form boundary inverses, and the Bernoulli instantiations
  of `prop:lower-bound-1` (`prop_lower_bound_1_bernoulli`,
  `prop_lower_bound_1_bernoulli_binaryKL`).
- **Fixed-variance Gaussian family** (`gaussianVarClass`): closed-form `klInfPlus` and
  `klInfMinus` equal to `(μ - m)^2 / (2 * σ^2)`, closed-form positive-threshold inverses
  `μ ± σ * √(2 * x)`, and the Gaussian instantiations of `prop:lower-bound-1` giving
  `2 * σ * √(a(n, α) / 2) ≤ w n P α` (`prop_lower_bound_1_gaussian`,
  `prop_lower_bound_1_gaussian_binaryKL`).
- **Oracle CI widths and Gaussian witness** (`binomialOracleWidth`, `gaussianOracleWidth`,
  `gaussianOracleCI`): Binomial and standard-normal quantile oracle widths
  (`newMain.tex:511, 515`) and an active Gaussian oracle CI witness satisfying
  `prop_lower_bound_1_gaussian`.

## Source correspondence

* `newMain.tex:509`: `bernoulliClass`, `klInfPlusUnit_bernoulliMeasure`,
  `klInfMinusUnit_bernoulliMeasure`, `klInfPlus_bernoulliMeasure_eq_klInfGe`,
  `klInfMinus_bernoulliMeasure_eq_klInfLe`, `klInfPlus_bernoulliMeasure`,
  `klInfMinus_bernoulliMeasure`, `binaryKLDiv_klInfPlusUnitInv_bernoulliMeasure`,
  `binaryKLDiv_klInfMinusUnitInv_bernoulliMeasure`, `prop_lower_bound_1_bernoulli`,
  `prop_lower_bound_1_bernoulli_binaryKL`.
* `newMain.tex:511`: `binomialOracleWidth`, `binomialOracleWidth_nonneg`,
  `binomialOracleWidth_le_one`.
* `newMain.tex:513`: `gaussianVarClass`, `klInfPlus_gaussianReal`, `klInfMinus_gaussianReal`,
  `klInfPlusInv_gaussianReal`, `klInfMinusInv_gaussianReal`, `prop_lower_bound_1_gaussian`,
  `prop_lower_bound_1_gaussian_binaryKL`.
* `newMain.tex:515`: `gaussianOracleWidth`, `gaussianOracleCI`,
  `isConfidenceInterval_gaussianOracleCI`, `lower_bound_le_gaussianOracleWidth`.
-/

public section

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter Set

namespace Papers.arxiv_2310_01547

/-! ### 1. Bernoulli Family and Projections (`newMain.tex:509`) -/

section BernoulliInstantiation

/-- The family of Bernoulli probability measures on `{0, 1} ⊆ ℝ`. -/
def bernoulliClass : Set (Measure ℝ) :=
  {Q : Measure ℝ | ∃ q : unitInterval, Q = ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 q}

lemma bernoulliClass_def :
    bernoulliClass = {Q : Measure ℝ |
      ∃ q : unitInterval, Q = ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 q} := by
  rfl

@[simp]
lemma mem_bernoulliClass_iff {Q : Measure ℝ} :
    Q ∈ bernoulliClass ↔
      ∃ q : unitInterval, Q = ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 q := by
  exact Iff.rfl

lemma bernoulliMeasure_mem_bernoulliClass (p : unitInterval) :
    ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p ∈ bernoulliClass := by
  exact ⟨p, rfl⟩

lemma ae_mem_Icc_bernoulliMeasure (p : unitInterval) :
    ∀ᵐ x ∂ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p, x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ae_iff]
  exact ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_notMem p
    measurableSet_Icc.compl (by simp) (by simp)

lemma bernoulliMeasure_mem_probUnitInterval (p : unitInterval) :
    ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p ∈ probUnitInterval :=
  mem_probUnitInterval_iff.mpr ⟨inferInstance, ae_mem_Icc_bernoulliMeasure p⟩

lemma bernoulliClass_subset_probUnitInterval : bernoulliClass ⊆ probUnitInterval := by
  intro Q hQ
  obtain ⟨q, rfl⟩ := mem_bernoulliClass_iff.mp hQ
  exact bernoulliMeasure_mem_probUnitInterval q

private lemma integrable_id_bernoulliMeasure (p : unitInterval) :
    Integrable id (ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p) :=
  ProbabilityTheory.integrable_bernoulliMeasure 1 0 p id

lemma integral_id_bernoulliMeasure (p : unitInterval) :
    ∫ x, x ∂ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p = (p : ℝ) := by
  rw [ProbabilityTheory.integral_bernoulliMeasure 1 0 p (fun x : ℝ ↦ x)]
  simp

private lemma measurable_one_sub : Measurable (fun t : ℝ ↦ 1 - t) :=
  measurable_const.sub measurable_id

private lemma map_one_sub_bernoulliMeasure (p : unitInterval) :
    (ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p).map (fun t : ℝ ↦ 1 - t) =
      ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 (unitInterval.symm p) := by
  rw [ProbabilityTheory.map_bernoulliMeasure' (1 : ℝ) 0 measurable_one_sub p,
    sub_self, sub_zero, ProbabilityTheory.bernoulliMeasure_def,
    ProbabilityTheory.bernoulliMeasure_def, unitInterval.symm_symm, add_comm]

lemma klDiv_bernoulliMeasure (p q : unitInterval) :
    InformationTheory.klDiv (ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p)
        (ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 q) =
      InformationTheory.binaryKL p q :=
  InformationTheory.klDiv_bernoulliMeasure_scaled one_ne_zero p q

lemma klDiv_bernoulliMeasure_of_mem_Ioo (p : unitInterval) {q : unitInterval}
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    InformationTheory.klDiv (ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p)
        (ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 q) =
      ENNReal.ofReal (InformationTheory.binaryKLDiv (p : ℝ) (q : ℝ)) := by
  rw [klDiv_bernoulliMeasure, InformationTheory.binaryKL_of_pos_of_lt_one p hq0 hq1,
    InformationTheory.binaryKLDiv_def]

private lemma klDiv_map_one_sub_prob (P Q : Measure ℝ) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    InformationTheory.klDiv (P.map (fun t : ℝ ↦ 1 - t)) (Q.map (fun t : ℝ ↦ 1 - t)) =
      InformationTheory.klDiv P Q := by
  refine le_antisymm (InformationTheory.klDiv_map_le P Q measurable_one_sub) ?_
  have h := InformationTheory.klDiv_map_le (P.map (fun t : ℝ ↦ 1 - t))
    (Q.map (fun t : ℝ ↦ 1 - t)) measurable_one_sub
  have hcomp : ((fun t : ℝ ↦ 1 - t) ∘ fun t : ℝ ↦ 1 - t) = id := by ext t; simp
  rwa [Measure.map_map measurable_one_sub measurable_one_sub,
    Measure.map_map measurable_one_sub measurable_one_sub, hcomp,
    Measure.map_id, Measure.map_id] at h

private lemma klInfGe_dirac_zero_lower {m : ℝ} (_hm0 : 0 < m) (_hm1 : m < 1) :
    ENNReal.ofReal (-Real.log (1 - m)) ≤ InformationTheory.klInfGe (Measure.dirac 0) m := by
  rw [InformationTheory.klInfGe_def]
  refine le_iInf fun Q ↦ le_iInf fun _ ↦ le_iInf fun hQ ↦ le_iInf fun hmQ ↦ ?_
  let s : Set ℝ := {(0 : ℝ)}
  have hs : MeasurableSet s := measurableSet_singleton 0
  have hint_id : Integrable id Q := by
    refine Integrable.of_bound aestronglyMeasurable_id 1 ?_
    filter_upwards [hQ] with x hx
    rw [id_eq, Real.norm_eq_abs, abs_of_nonneg hx.1]
    exact hx.2
  have hint_ind : Integrable (sᶜ.indicator fun _ : ℝ ↦ (1 : ℝ)) Q :=
    (integrable_const (1 : ℝ)).indicator hs.compl
  have hae_le : (fun x : ℝ ↦ x) ≤ᵐ[Q] sᶜ.indicator fun _ : ℝ ↦ (1 : ℝ) := by
    filter_upwards [hQ] with x hx
    by_cases hx0 : x = 0
    · subst hx0; simp [s]
    · have hmem : x ∈ sᶜ := hx0
      simp [hmem, hx.2]
  have hm_compl : m ≤ Q.real sᶜ := by
    have hle := integral_mono_ae hint_id hint_ind hae_le
    rw [integral_indicator_const (1 : ℝ) hs.compl, smul_eq_mul, mul_one] at hle
    exact hmQ.trans hle
  have hprob : Q.real s + Q.real sᶜ = 1 := by
    have h := measureReal_add_measureReal_compl (μ := Q) hs
    rwa [probReal_univ] at h
  have hQs_le : Q.real s ≤ 1 - m := by linarith
  have hdiv := InformationTheory.ite_neg_log_measureReal_le_klDiv
    (μ := Measure.dirac (0 : ℝ)) (ν := Q) hs (by simp [s])
  split_ifs at hdiv with hQ0
  · exact le_trans le_top hdiv
  · have hQpos : 0 < Q.real s := lt_of_le_of_ne measureReal_nonneg (Ne.symm hQ0)
    have hlog_le : Real.log (Q.real s) ≤ Real.log (1 - m) := Real.log_le_log hQpos hQs_le
    have hle_ofReal :
        ENNReal.ofReal (-Real.log (1 - m)) ≤ ENNReal.ofReal (-Real.log (Q.real s)) :=
      ENNReal.ofReal_le_ofReal (by linarith)
    exact hle_ofReal.trans hdiv

/-- Exact right-sided `[0, 1]`-bounded information projection of `bernoulliMeasure 1 0 p` for
`m ∈ [p, 1)`: `klInfPlusUnit (bernoulliMeasure 1 0 p) m = binaryKLDiv p m`. -/
theorem klInfPlusUnit_bernoulliMeasure (p : unitInterval) {m : ℝ} (hp : (p : ℝ) ≤ m)
    (hm : m < 1) :
    klInfPlusUnit (ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p) m =
      InformationTheory.binaryKLDiv (p : ℝ) m := by
  let P := ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p
  rcases hp.eq_or_lt with rfl | hpm
  · rw [klInfPlusUnit_eq_zero_of_le_integral (ae_mem_Icc_bernoulliMeasure p)
      (by rw [integral_id_bernoulliMeasure]), InformationTheory.binaryKLDiv_self]
  · have hm0 : 0 < m := (unitInterval.nonneg p).trans_lt hpm
    let q : unitInterval := ⟨m, hm0.le, hm.le⟩
    have hupper_enn : InformationTheory.klInfGe P m ≤
        ENNReal.ofReal (InformationTheory.binaryKLDiv (p : ℝ) m) := by
      calc InformationTheory.klInfGe P m
          ≤ InformationTheory.klDiv P (ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 q) :=
            InformationTheory.klInfGe_le_klDiv (ae_mem_Icc_bernoulliMeasure q)
              (by rw [integral_id_bernoulliMeasure])
        _ = ENNReal.ofReal (InformationTheory.binaryKLDiv (p : ℝ) m) :=
            klDiv_bernoulliMeasure_of_mem_Ioo p hm0 hm
    have hbin_nn : 0 ≤ InformationTheory.binaryKLDiv (p : ℝ) m :=
      InformationTheory.binaryKLDiv_nonneg p.2 ⟨hm0, hm⟩
    have hupper : klInfPlusUnit P m ≤ InformationTheory.binaryKLDiv (p : ℝ) m := by
      rw [klInfPlusUnit_def]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hupper_enn).trans_eq
        (ENNReal.toReal_ofReal hbin_nn)
    have hlower : InformationTheory.binaryKLDiv (p : ℝ) m ≤ klInfPlusUnit P m := by
      rcases (unitInterval.nonneg p).eq_or_lt with hp0 | hp_pos
      · have hpz : p = 0 := Subtype.ext hp0.symm
        subst hpz
        have h1m_pos : 0 < 1 - m := sub_pos.mpr hm
        have hlog_nn : 0 ≤ -Real.log (1 - m) :=
          neg_nonneg.mpr (Real.log_nonpos h1m_pos.le (by linarith [hm0]))
        have hge := klInfGe_dirac_zero_lower hm0 hm
        rw [← ProbabilityTheory.bernoulliMeasure_zero (1 : ℝ) 0] at hge
        rw [Set.Icc.coe_zero, InformationTheory.binaryKLDiv_zero_left, klInfPlusUnit_def]
        exact (ENNReal.toReal_ofReal hlog_nn).symm.trans_le
          (ENNReal.toReal_mono
            (InformationTheory.klInfGe_ne_top_of_lt_one (ae_mem_Icc_bernoulliMeasure 0) hm) hge)
      · have h1m : 0 < 1 - m := sub_pos.mpr hm
        set lam : ℝ := ((p : ℝ) - m) / (m * (1 - m))
        have hlam_mem : lam ∈ Set.Ioc (-(1 - m)⁻¹) 0 := by
          refine ⟨?_, ?_⟩
          · have hdiff : (-(1 - m)⁻¹) < lam := by
              rw [← sub_pos]
              have heq : lam - (-(1 - m)⁻¹) = (p : ℝ) / (m * (1 - m)) := by
                dsimp only [lam]
                field_simp [hm0.ne', h1m.ne']
                ring
              rw [heq]
              exact div_pos hp_pos (mul_pos hm0 h1m)
            exact hdiff
          · exact div_nonpos_of_nonpos_of_nonneg (by linarith) (mul_pos hm0 h1m).le
        have hdual : dualPayoffObj P m lam = InformationTheory.binaryKLDiv (p : ℝ) m := by
          rw [dualPayoffObj_def, ProbabilityTheory.integral_bernoulliMeasure 1 0 p
              (fun x : ℝ ↦ Real.log (1 + lam * (x - m)))]
          have h1 : 1 + lam * (1 - m) = (p : ℝ) / m := by
            dsimp [lam]; field_simp [hm0.ne', h1m.ne']; ring
          have h0 : 1 + lam * (0 - m) = (1 - (p : ℝ)) / (1 - m) := by
            dsimp [lam]; field_simp [hm0.ne', h1m.ne']; ring
          rw [h1, h0, smul_eq_mul, smul_eq_mul, InformationTheory.binaryKLDiv_def]
        exact hdual ▸ dualPayoffObj_le_klInfPlusUnit (ae_mem_Icc_bernoulliMeasure p) hm hlam_mem
    exact le_antisymm hupper hlower

/-- Exact equivalence between the parametric Bernoulli right-sided projection and the `[0, 1]`
bounded nonparametric projection: `klInfPlus (bernoulliMeasure 1 0 p) m bernoulliClass =
klInfGe (bernoulliMeasure 1 0 p) m` for every `m : ℝ`. -/
theorem klInfPlus_bernoulliMeasure_eq_klInfGe (p : unitInterval) (m : ℝ) :
    klInfPlus (ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p) m bernoulliClass =
      InformationTheory.klInfGe (ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p) m := by
  let P := ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p
  refine le_antisymm ?_ ?_
  · rcases le_or_gt m (p : ℝ) with hmp | hpm
    · rw [klInfPlus_eq_zero_of_mem (bernoulliMeasure_mem_bernoulliClass p)
        (integrable_id_bernoulliMeasure p) (by rw [integral_id_bernoulliMeasure]; exact hmp)]
      exact zero_le
    · rcases lt_or_ge m 1 with hm1 | hm1
      · have hm0 : 0 < m := (unitInterval.nonneg p).trans_lt hpm
        let q : unitInterval := ⟨m, hm0.le, hm1.le⟩
        have hkl_le : klInfPlus P m bernoulliClass ≤
            ENNReal.ofReal (InformationTheory.binaryKLDiv (p : ℝ) m) := by
          calc klInfPlus P m bernoulliClass
              ≤ InformationTheory.klDiv P (ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 q) :=
                klInfPlus_le_klDiv (bernoulliMeasure_mem_bernoulliClass q)
                  (integrable_id_bernoulliMeasure q) (by rw [integral_id_bernoulliMeasure])
            _ = ENNReal.ofReal (InformationTheory.binaryKLDiv (p : ℝ) m) :=
                klDiv_bernoulliMeasure_of_mem_Ioo p hm0 hm1
        have hbin_eq : InformationTheory.binaryKLDiv (p : ℝ) m = klInfPlusUnit P m :=
          (klInfPlusUnit_bernoulliMeasure p hpm.le hm1).symm
        rw [hbin_eq, klInfPlusUnit_def,
          ENNReal.ofReal_toReal (InformationTheory.klInfGe_ne_top_of_lt_one
            (ae_mem_Icc_bernoulliMeasure p) hm1)] at hkl_le
        exact hkl_le
      · have htop : InformationTheory.klInfGe P m = ⊤ := by
          rw [InformationTheory.klInfGe_def]
          refine eq_top_iff.mpr
            (le_iInf fun Q ↦ le_iInf fun _ ↦ le_iInf fun hQ ↦ le_iInf fun hmQ ↦ ?_)
          have hid : Integrable (fun x : ℝ ↦ x) Q := by
            refine Integrable.of_bound aestronglyMeasurable_id 1 ?_
            filter_upwards [hQ] with x hx
            rw [Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2
          have hmean_le : ∫ x, x ∂Q ≤ 1 := by
            calc ∫ x, x ∂Q ≤ ∫ _x, (1 : ℝ) ∂Q :=
                  integral_mono_ae hid (integrable_const 1) (hQ.mono fun _ hx ↦ hx.2)
              _ = 1 := by simp
          rcases hm1.eq_or_lt with rfl | hgt1
          · have hp_lt1 : (p : ℝ) < 1 := lt_of_lt_of_le hpm le_rfl
            have h1x_int : Integrable (fun x : ℝ ↦ 1 - x) Q := (integrable_const 1).sub hid
            have h1x_nn : ∀ᵐ x ∂Q, (0 : ℝ) ≤ 1 - x :=
              hQ.mono fun _ hx ↦ sub_nonneg.mpr hx.2
            have h1x_le0 : ∫ x, (1 - x) ∂Q ≤ 0 := by
              rw [integral_sub (integrable_const 1) hid, integral_const, probReal_univ,
                smul_eq_mul, mul_one]
              linarith
            have h1x_eq0 : ∫ x, (1 - x) ∂Q = 0 :=
              le_antisymm h1x_le0 (integral_nonneg_of_ae h1x_nn)
            have hae0 : (fun _ : ℝ ↦ (0 : ℝ)) =ᵐ[Q] fun x : ℝ ↦ 1 - x :=
              (integral_eq_iff_of_ae_le (integrable_const (0 : ℝ)) h1x_int h1x_nn).mp
                (by simp [h1x_eq0])
            have hQ_compl0 : Q ({(1 : ℝ)}ᶜ) = 0 := by
              change Q {x : ℝ | ¬x = 1} = 0
              rw [← ae_iff]
              filter_upwards [hae0] with x hx
              linarith
            have hP_compl_pos : P ({(1 : ℝ)}ᶜ) ≠ 0 := by
              rw [ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem p
                (measurableSet_singleton 1).compl (by simp) (by simp)]
              simp only [ne_eq, ENNReal.coe_eq_zero, ← NNReal.coe_ne_zero]
              change 1 - (p : ℝ) ≠ 0
              linarith
            exact (InformationTheory.klDiv_of_not_ac fun hac ↦ hP_compl_pos (hac hQ_compl0)).ge
          · exfalso; linarith
        exact htop ▸ le_top
  · rw [← klInfPlus_probUnitInterval_eq_klInfGe]
    exact klInfPlus_anti_class P m bernoulliClass_subset_probUnitInterval

/-- Exact right-sided Bernoulli information projection over `bernoulliClass`:
for `m ∈ [p, 1)`, `klInfPlus (bernoulliMeasure 1 0 p) m bernoulliClass =
ENNReal.ofReal (binaryKLDiv p m)`. -/
theorem klInfPlus_bernoulliMeasure (p : unitInterval) {m : ℝ} (hp : (p : ℝ) ≤ m) (hm : m < 1) :
    klInfPlus (ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p) m bernoulliClass =
      ENNReal.ofReal (InformationTheory.binaryKLDiv (p : ℝ) m) := by
  rw [klInfPlus_bernoulliMeasure_eq_klInfGe, ← klInfPlusUnit_bernoulliMeasure p hp hm,
    klInfPlusUnit_def, ENNReal.ofReal_toReal
      (InformationTheory.klInfGe_ne_top_of_lt_one (ae_mem_Icc_bernoulliMeasure p) hm)]

/-- Exact left-sided `[0, 1]`-bounded information projection of `bernoulliMeasure 1 0 p` for
`m ∈ (0, p]`: `klInfMinusUnit (bernoulliMeasure 1 0 p) m = binaryKLDiv p m`. -/
theorem klInfMinusUnit_bernoulliMeasure (p : unitInterval) {m : ℝ} (hm0 : 0 < m)
    (hp : m ≤ (p : ℝ)) :
    klInfMinusUnit (ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p) m =
      InformationTheory.binaryKLDiv (p : ℝ) m := by
  rw [klInfMinusUnit_eq_klInfPlusUnit_map_one_sub, map_one_sub_bernoulliMeasure,
    klInfPlusUnit_bernoulliMeasure (unitInterval.symm p)
      (by rw [unitInterval.coe_symm_eq]; linarith) (by linarith),
    unitInterval.coe_symm_eq, InformationTheory.binaryKLDiv_one_sub]

/-- Exact equivalence between the parametric Bernoulli left-sided projection and the `[0, 1]`
bounded nonparametric projection: `klInfMinus (bernoulliMeasure 1 0 p) m bernoulliClass =
klInfLe (bernoulliMeasure 1 0 p) m` for every `m : ℝ`. -/
theorem klInfMinus_bernoulliMeasure_eq_klInfLe (p : unitInterval) (m : ℝ) :
    klInfMinus (ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p) m bernoulliClass =
      InformationTheory.klInfLe (ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p) m := by
  let P := ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p
  have hsymm : klInfMinus P m bernoulliClass =
      klInfPlus (P.map (fun t : ℝ ↦ 1 - t)) (1 - m) bernoulliClass := by
    refine le_antisymm ?_ ?_
    · rw [klInfPlus_def]
      refine le_iInf₂ fun Q hQ ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun hmQ ↦ ?_
      obtain ⟨q, rfl⟩ := mem_bernoulliClass_iff.mp hQ
      let Q' := ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 (unitInterval.symm q)
      have hQ'eq : Q' = (ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 q).map (fun t ↦ 1 - t) :=
        (map_one_sub_bernoulliMeasure q).symm
      have hQ'm : ∫ x, x ∂Q' ≤ m := by
        rw [integral_id_bernoulliMeasure, unitInterval.coe_symm_eq]
        rw [integral_id_bernoulliMeasure] at hmQ
        linarith
      have hkl : InformationTheory.klDiv P Q' =
          InformationTheory.klDiv (P.map (fun t ↦ 1 - t))
            (ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 q) := by
        rw [← klDiv_map_one_sub_prob P Q', hQ'eq,
          Measure.map_map measurable_one_sub measurable_one_sub]
        have hcomp : ((fun t : ℝ ↦ 1 - t) ∘ fun t : ℝ ↦ 1 - t) = id := by ext t; simp
        rw [hcomp, Measure.map_id]
      exact hkl ▸ klInfMinus_le_klDiv (bernoulliMeasure_mem_bernoulliClass _)
        (integrable_id_bernoulliMeasure _) hQ'm
    · rw [klInfMinus_def]
      refine le_iInf₂ fun Q hQ ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun hmQ ↦ ?_
      obtain ⟨q, rfl⟩ := mem_bernoulliClass_iff.mp hQ
      let Q' := ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 (unitInterval.symm q)
      have hQ'eq : Q' = (ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 q).map (fun t ↦ 1 - t) :=
        (map_one_sub_bernoulliMeasure q).symm
      have hQ'm : 1 - m ≤ ∫ x, x ∂Q' := by
        rw [integral_id_bernoulliMeasure, unitInterval.coe_symm_eq]
        rw [integral_id_bernoulliMeasure] at hmQ
        linarith
      have hkl : InformationTheory.klDiv (P.map (fun t ↦ 1 - t)) Q' =
          InformationTheory.klDiv P (ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 q) := by
        rw [hQ'eq, klDiv_map_one_sub_prob]
      exact hkl ▸ klInfPlus_le_klDiv (bernoulliMeasure_mem_bernoulliClass _)
        (integrable_id_bernoulliMeasure _) hQ'm
  rw [hsymm, map_one_sub_bernoulliMeasure, klInfPlus_bernoulliMeasure_eq_klInfGe,
    InformationTheory.klInfLe_eq_klInfGe_map_one_sub, map_one_sub_bernoulliMeasure]

/-- Exact left-sided Bernoulli information projection over `bernoulliClass`:
for `m ∈ (0, p]`, `klInfMinus (bernoulliMeasure 1 0 p) m bernoulliClass =
ENNReal.ofReal (binaryKLDiv p m)`. -/
theorem klInfMinus_bernoulliMeasure (p : unitInterval) {m : ℝ} (hm0 : 0 < m) (hp : m ≤ (p : ℝ)) :
    klInfMinus (ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p) m bernoulliClass =
      ENNReal.ofReal (InformationTheory.binaryKLDiv (p : ℝ) m) := by
  rw [klInfMinus_bernoulliMeasure_eq_klInfLe, ← klInfMinusUnit_bernoulliMeasure p hm0 hp,
    klInfMinusUnit_def, InformationTheory.klInfLe_eq_klInfGe_map_one_sub,
    map_one_sub_bernoulliMeasure, ENNReal.ofReal_toReal
      (InformationTheory.klInfGe_ne_top_of_lt_one
        (ae_mem_Icc_bernoulliMeasure (unitInterval.symm p)) (by linarith))]

lemma klInfPlusInv_bernoulliMeasure_eq_unit (p : unitInterval) {r : ℝ} (hr : 0 < r) :
    klInfPlusInv (ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p) bernoulliClass
        (ENNReal.ofReal r) =
      klInfPlusUnitInv (ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p) r := by
  rw [klInfPlusInv_def]
  simp_rw [klInfPlus_bernoulliMeasure_eq_klInfGe, ← klInfPlus_probUnitInterval_eq_klInfGe]
  rw [← klInfPlusInv_def, ← klInfPlusUnitInv_eq_klInfPlusInv (ae_mem_Icc_bernoulliMeasure p) hr]

lemma klInfMinusInv_bernoulliMeasure_eq_unit (p : unitInterval) {r : ℝ} (hr : 0 < r) :
    klInfMinusInv (ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p) bernoulliClass
        (ENNReal.ofReal r) =
      klInfMinusUnitInv (ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p) r := by
  rw [klInfMinusInv_def]
  simp_rw [klInfMinus_bernoulliMeasure_eq_klInfLe, ← klInfMinus_probUnitInterval_eq_klInfLe]
  rw [← klInfMinusInv_def,
    ← klInfMinusUnitInv_eq_klInfMinusInv (ae_mem_Icc_bernoulliMeasure p) hr]

/-- For `(p : ℝ) < 1` and `r > 0`, the right-sided Bernoulli inverse lies strictly in `(p, 1)`. -/
theorem klInfPlusUnitInv_bernoulliMeasure_mem_Ioo {p : unitInterval} (hp : (p : ℝ) < 1)
    {r : ℝ} (hr : 0 < r) :
    klInfPlusUnitInv (ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p) r ∈ Set.Ioo (p : ℝ) 1 := by
  let P := ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p
  have hlo : (p : ℝ) < klInfPlusUnitInv P r := by
    have h := integral_lt_klInfPlusUnitInv (ae_mem_Icc_bernoulliMeasure p)
      (by rw [integral_id_bernoulliMeasure]; exact hp) hr
    rwa [integral_id_bernoulliMeasure] at h
  have h1p : 0 < 1 - (p : ℝ) := sub_pos.mpr hp
  set C : ℝ := max 0 ((r - (p : ℝ) * Real.log (p : ℝ)) / (1 - (p : ℝ))) + 1
  have hC_pos : 0 < C := by positivity
  set m : ℝ := 1 - (1 - (p : ℝ)) * Real.exp (-C)
  have hexp_lt : Real.exp (-C) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hexp_pos : 0 < Real.exp (-C) := Real.exp_pos (-C)
  have hm_gt : (p : ℝ) < m := by dsimp [m]; nlinarith
  have hm_lt : m < 1 := by dsimp [m]; nlinarith
  have hm_pos : 0 < m := (unitInterval.nonneg p).trans_lt hm_gt
  have hm_Icc : m ∈ Set.Icc (0 : ℝ) 1 := ⟨hm_pos.le, hm_lt.le⟩
  have hbin_ge : r ≤ InformationTheory.binaryKLDiv (p : ℝ) m := by
    have h1m : 1 - m = (1 - (p : ℝ)) * Real.exp (-C) := by dsimp [m]; ring
    have hdiv_eq : (1 - (p : ℝ)) / (1 - m) = Real.exp C := by
      rw [h1m, div_mul_cancel_left₀ h1p.ne', Real.exp_neg, inv_inv]
    have hlog2 : Real.log ((1 - (p : ℝ)) / (1 - m)) = C := by rw [hdiv_eq, Real.log_exp]
    have hterm1 : (p : ℝ) * Real.log (p : ℝ) ≤ (p : ℝ) * Real.log ((p : ℝ) / m) := by
      rcases (unitInterval.nonneg p).eq_or_lt with hp0 | hp_pos
      · simp [← hp0]
      · rw [Real.log_div hp_pos.ne' hm_pos.ne']
        have hlogm : Real.log m ≤ 0 := Real.log_nonpos hm_pos.le hm_lt.le
        nlinarith
    have hC_ge : (r - (p : ℝ) * Real.log (p : ℝ)) / (1 - (p : ℝ)) < C := by
      dsimp [C]; linarith [le_max_right 0 ((r - (p : ℝ) * Real.log (p : ℝ)) / (1 - (p : ℝ)))]
    have hmul : r - (p : ℝ) * Real.log (p : ℝ) < (1 - (p : ℝ)) * C :=
      (div_lt_iff₀' h1p).mp hC_ge
    rw [InformationTheory.binaryKLDiv_def, hlog2]
    linarith
  have hge_enn : ENNReal.ofReal r ≤ InformationTheory.klInfGe P m := by
    have hbin_eq := klInfPlusUnit_bernoulliMeasure p hm_gt.le hm_lt
    have hle_ofReal : ENNReal.ofReal r ≤ ENNReal.ofReal (klInfPlusUnit P m) := by
      rw [hbin_eq]
      exact ENNReal.ofReal_le_ofReal hbin_ge
    rwa [klInfPlusUnit_def, ENNReal.ofReal_toReal
      (InformationTheory.klInfGe_ne_top_of_lt_one (ae_mem_Icc_bernoulliMeasure p) hm_lt)]
      at hle_ofReal
  exact ⟨hlo, (klInfPlusUnitInv_le_of_le hm_Icc hge_enn).trans_lt hm_lt⟩

/-- Characterization of the right-sided Bernoulli inverse: for `p < 1` and `r > 0`,
`binaryKLDiv p (klInfPlusUnitInv (bernoulliMeasure 1 0 p) r) = r`. -/
theorem binaryKLDiv_klInfPlusUnitInv_bernoulliMeasure {p : unitInterval} (hp : (p : ℝ) < 1)
    {r : ℝ} (hr : 0 < r) :
    InformationTheory.binaryKLDiv (p : ℝ)
        (klInfPlusUnitInv (ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p) r) = r := by
  have hmem := klInfPlusUnitInv_bernoulliMeasure_mem_Ioo hp hr
  rw [← klInfPlusUnit_bernoulliMeasure p hmem.1.le hmem.2]
  exact klInfPlusUnit_klInfPlusUnitInv_eq (ae_mem_Icc_bernoulliMeasure p) hr.le
    (by rwa [integral_id_bernoulliMeasure])

/-- For `0 < (p : ℝ)` and `r > 0`, the left-sided Bernoulli inverse lies strictly in `(0, p)`. -/
theorem klInfMinusUnitInv_bernoulliMeasure_mem_Ioo {p : unitInterval} (hp : 0 < (p : ℝ))
    {r : ℝ} (hr : 0 < r) :
    klInfMinusUnitInv (ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p) r ∈ Set.Ioo 0 (p : ℝ) := by
  rw [klInfMinusUnitInv_eq_one_sub_klInfPlusUnitInv_map_one_sub, map_one_sub_bernoulliMeasure]
  have hsymm : ((unitInterval.symm p : unitInterval) : ℝ) < 1 := by
    rw [unitInterval.coe_symm_eq]; linarith
  have hmem := klInfPlusUnitInv_bernoulliMeasure_mem_Ioo hsymm hr
  rw [unitInterval.coe_symm_eq] at hmem
  exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩

/-- Characterization of the left-sided Bernoulli inverse: for `p > 0` and `r > 0`,
`binaryKLDiv p (klInfMinusUnitInv (bernoulliMeasure 1 0 p) r) = r`. -/
theorem binaryKLDiv_klInfMinusUnitInv_bernoulliMeasure {p : unitInterval} (hp : 0 < (p : ℝ))
    {r : ℝ} (hr : 0 < r) :
    InformationTheory.binaryKLDiv (p : ℝ)
        (klInfMinusUnitInv (ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p) r) = r := by
  have hmem := klInfMinusUnitInv_bernoulliMeasure_mem_Ioo hp hr
  rw [← klInfMinusUnit_bernoulliMeasure p hmem.1 hmem.2.le]
  exact klInfMinusUnit_klInfMinusUnitInv_eq (ae_mem_Icc_bernoulliMeasure p) hr.le
    (by rwa [integral_id_bernoulliMeasure])

lemma klInfPlusUnitInv_bernoulliMeasure_one {r : ℝ} (hr : 0 < r) :
    klInfPlusUnitInv (ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 1) r = 1 := by
  classical
  have hmem := klInfPlusUnitInv_mem_Icc (ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 1) r
  refine le_antisymm hmem.2 ?_
  rw [klInfPlusUnitInv_def]
  split_ifs with hne
  · refine le_csInf hne fun m hm ↦ ?_
    by_contra hm_lt1
    push Not at hm_lt1
    have h0 : InformationTheory.klInfGe (ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 1) m = 0 :=
      InformationTheory.klInfGe_eq_zero_of_le_integral (ae_mem_Icc_bernoulliMeasure 1)
        (by rw [integral_id_bernoulliMeasure]; exact hm_lt1.le)
    exact not_lt_of_ge hm.2 (h0 ▸ ENNReal.ofReal_pos.mpr hr)
  · exact le_rfl

lemma klInfMinusUnitInv_bernoulliMeasure_zero {r : ℝ} (hr : 0 < r) :
    klInfMinusUnitInv (ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 0) r = 0 := by
  rw [klInfMinusUnitInv_eq_one_sub_klInfPlusUnitInv_map_one_sub, map_one_sub_bernoulliMeasure,
    unitInterval.symm_zero, klInfPlusUnitInv_bernoulliMeasure_one hr, sub_self]

lemma klInfPlusUnitInv_bernoulliMeasure_zero {r : ℝ} (hr : 0 < r) :
    klInfPlusUnitInv (ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 0) r = 1 - Real.exp (-r) := by
  let P0 := ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 0
  have hmem := klInfPlusUnitInv_bernoulliMeasure_mem_Ioo (p := 0) (by norm_num) hr
  have hbin := binaryKLDiv_klInfPlusUnitInv_bernoulliMeasure (p := 0) (by norm_num) hr
  rw [Set.Icc.coe_zero, InformationTheory.binaryKLDiv_zero_left] at hbin
  have h1m : 0 < 1 - klInfPlusUnitInv P0 r := sub_pos.mpr hmem.2
  have hlog : Real.log (1 - klInfPlusUnitInv P0 r) = -r := by linarith
  have hexp : 1 - klInfPlusUnitInv P0 r = Real.exp (-r) := by
    rw [← Real.exp_log h1m, hlog]
  linarith

lemma klInfMinusUnitInv_bernoulliMeasure_one {r : ℝ} (hr : 0 < r) :
    klInfMinusUnitInv (ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 1) r = Real.exp (-r) := by
  rw [klInfMinusUnitInv_eq_one_sub_klInfPlusUnitInv_map_one_sub, map_one_sub_bernoulliMeasure,
    unitInterval.symm_one, klInfPlusUnitInv_bernoulliMeasure_zero hr, sub_sub_cancel]

lemma strictMonoOn_klInfPlusUnitInv_bernoulliMeasure {p : unitInterval} (hp : (p : ℝ) < 1) :
    StrictMonoOn (klInfPlusUnitInv (ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p))
      (Set.Ici 0) := by
  let P := ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p
  intro r₁ hr₁ r₂ hr₂ hlt
  have hmono := klInfPlusUnitInv_mono P hlt.le
  rcases (Set.mem_Ici.mp hr₁).eq_or_lt with rfl | hr₁_pos
  · have hz : klInfPlusUnitInv P 0 = 0 := by
      refine le_antisymm ?_ (klInfPlusUnitInv_mem_Icc P 0).1
      exact klInfPlusUnitInv_le_of_le ⟨le_rfl, zero_le_one⟩ (by simp)
    rw [hz]
    exact (unitInterval.nonneg p).trans_lt (klInfPlusUnitInv_bernoulliMeasure_mem_Ioo hp hlt).1
  · refine lt_of_le_of_ne hmono fun heq ↦ ?_
    have h1 := binaryKLDiv_klInfPlusUnitInv_bernoulliMeasure hp hr₁_pos
    have h2 := binaryKLDiv_klInfPlusUnitInv_bernoulliMeasure hp (hr₁_pos.trans hlt)
    rw [heq] at h1
    linarith

lemma strictAntiOn_klInfMinusUnitInv_bernoulliMeasure {p : unitInterval} (hp : 0 < (p : ℝ)) :
    StrictAntiOn (klInfMinusUnitInv (ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p))
      (Set.Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  rw [klInfMinusUnitInv_eq_one_sub_klInfPlusUnitInv_map_one_sub,
    klInfMinusUnitInv_eq_one_sub_klInfPlusUnitInv_map_one_sub, map_one_sub_bernoulliMeasure]
  have hsymm : ((unitInterval.symm p : unitInterval) : ℝ) < 1 := by
    rw [unitInterval.coe_symm_eq]; linarith
  linarith [strictMonoOn_klInfPlusUnitInv_bernoulliMeasure hsymm hr₁ hr₂ hlt]

/-- **Bernoulli instantiation of `prop:lower-bound-1` (sharp binary-KL rate)**
(`newMain.tex:509`): valid for all `α ∈ (0, 1 / 2)` and `n ≥ 1`. Any valid level-`(1 - α)` CI
method `C` over the Bernoulli family with a.s. width at most `w n P α` satisfies
`max (klInfPlusUnitInv P r - p) (p - klInfMinusUnitInv P r) ≤ w n P α` for
`r = binaryKLDiv (1 - α) α / n`, where the inverse points solve `binaryKLDiv p m = r`. -/
theorem prop_lower_bound_1_bernoulli_binaryKL (p : unitInterval) {n : ℕ} (hn : 0 < n)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    {C : (k : ℕ) → ℝ → (Fin k → ℝ) → Set ℝ} {w : ℕ → Measure ℝ → ℝ → ℝ}
    (hC_meas : ∀ m : ℝ, MeasurableSet {x : Fin n → ℝ | m ∈ C n α x})
    (hC_cov : ∀ q : unitInterval,
      1 - α ≤ (Measure.pi fun _ : Fin n ↦
        ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 q).real {x | (q : ℝ) ∈ C n α x})
    (hC_width : ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦
        ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p),
      BddBelow (C n α x) ∧ BddAbove (C n α x) ∧ ciWidth (C n α x) ≤ w n
        (ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p) α) :
    let P := ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p
    let r := InformationTheory.binaryKLDiv (1 - α) α / n
    max (klInfPlusUnitInv P r - (p : ℝ)) ((p : ℝ) - klInfMinusUnitInv P r) ≤ w n P α := by
  intro P r
  have hr : 0 < r := div_pos (binaryKLDiv_one_sub_pos hα0 hα1) (Nat.cast_pos.mpr hn)
  have hcov : ∀ Q ∈ bernoulliClass, IsProbabilityMeasure Q → Integrable id Q →
      1 - α ≤ (Measure.pi fun _ : Fin n ↦ Q).real {x | (∫ y, y ∂Q) ∈ C n α x} := by
    intro Q hQ _ _
    obtain ⟨q, rfl⟩ := mem_bernoulliClass_iff.mp hQ
    rw [integral_id_bernoulliMeasure]
    exact hC_cov q
  have hlb := prop_lower_bound_1_binaryKL (bernoulliMeasure_mem_bernoulliClass p)
    (integrable_id_bernoulliMeasure p) hn hα0 hα1 hC_meas hcov hC_width
  dsimp only at hlb
  rwa [integral_id_bernoulliMeasure, klInfPlusInv_bernoulliMeasure_eq_unit p hr,
    klInfMinusInv_bernoulliMeasure_eq_unit p hr] at hlb

/-- **Bernoulli instantiation of `prop:lower-bound-1` (`lowerBoundRate n α` form)**
(`newMain.tex:509`): for any valid level-`(1 - α)` CI method `C` over the Bernoulli family with
`0 < lowerBoundRate n α` and a.s. width at most `w n P α`,
`max (klInfPlusUnitInv P (a n α) - p) (p - klInfMinusUnitInv P (a n α)) ≤ w n P α`. -/
theorem prop_lower_bound_1_bernoulli (p : unitInterval) {n : ℕ} (hn : 0 < n)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) (ha : 0 < lowerBoundRate n α)
    {C : (k : ℕ) → ℝ → (Fin k → ℝ) → Set ℝ} {w : ℕ → Measure ℝ → ℝ → ℝ}
    (hC_meas : ∀ m : ℝ, MeasurableSet {x : Fin n → ℝ | m ∈ C n α x})
    (hC_cov : ∀ q : unitInterval,
      1 - α ≤ (Measure.pi fun _ : Fin n ↦
        ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 q).real {x | (q : ℝ) ∈ C n α x})
    (hC_width : ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦
        ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p),
      BddBelow (C n α x) ∧ BddAbove (C n α x) ∧ ciWidth (C n α x) ≤ w n
        (ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p) α) :
    let P := ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p
    let r := lowerBoundRate n α
    max (klInfPlusUnitInv P r - (p : ℝ)) ((p : ℝ) - klInfMinusUnitInv P r) ≤ w n P α := by
  intro P r
  have hcov : ∀ Q ∈ bernoulliClass, IsProbabilityMeasure Q → Integrable id Q →
      1 - α ≤ (Measure.pi fun _ : Fin n ↦ Q).real {x | (∫ y, y ∂Q) ∈ C n α x} := by
    intro Q hQ _ _
    obtain ⟨q, rfl⟩ := mem_bernoulliClass_iff.mp hQ
    rw [integral_id_bernoulliMeasure]
    exact hC_cov q
  have hlb := prop_lower_bound_1 (bernoulliMeasure_mem_bernoulliClass p)
    (integrable_id_bernoulliMeasure p) hn hα0 hα1 ha hC_meas hcov hC_width
  dsimp only at hlb
  rwa [integral_id_bernoulliMeasure, klInfPlusInv_bernoulliMeasure_eq_unit p ha,
    klInfMinusInv_bernoulliMeasure_eq_unit p ha] at hlb

end BernoulliInstantiation

/-! ### 2. Fixed-Variance Gaussian Family and Instantiation (`newMain.tex:513`) -/

section GaussianInstantiation

/-- The family of univariate Gaussian distributions with fixed variance `v : ℝ≥0`. -/
def gaussianVarClass (v : ℝ≥0) : Set (Measure ℝ) :=
  {Q : Measure ℝ | ∃ m : ℝ, Q = ProbabilityTheory.gaussianReal m v}

lemma gaussianVarClass_def (v : ℝ≥0) :
    gaussianVarClass v = {Q : Measure ℝ | ∃ m : ℝ, Q = ProbabilityTheory.gaussianReal m v} := by
  rfl

@[simp]
lemma mem_gaussianVarClass_iff {v : ℝ≥0} {Q : Measure ℝ} :
    Q ∈ gaussianVarClass v ↔ ∃ m : ℝ, Q = ProbabilityTheory.gaussianReal m v := by
  exact Iff.rfl

lemma gaussianReal_mem_gaussianVarClass (m : ℝ) (v : ℝ≥0) :
    ProbabilityTheory.gaussianReal m v ∈ gaussianVarClass v := by
  exact ⟨m, rfl⟩

lemma integrable_id_gaussianReal (m : ℝ) (v : ℝ≥0) :
    Integrable id (ProbabilityTheory.gaussianReal m v) :=
  (ProbabilityTheory.memLp_id_gaussianReal 2).integrable one_le_two

/-- Exact right-sided Gaussian information projection over `gaussianVarClass v` (`v ≠ 0`) when
`μ ≤ m`:
`klInfPlus (gaussianReal μ v) m (gaussianVarClass v) = ENNReal.ofReal ((μ - m)^2 / (2v))`. -/
theorem klInfPlus_gaussianReal (μ m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (hm : μ ≤ m) :
    klInfPlus (ProbabilityTheory.gaussianReal μ v) m (gaussianVarClass v) =
      ENNReal.ofReal ((μ - m) ^ 2 / (2 * (v : ℝ))) := by
  refine le_antisymm ?_ ?_
  · calc klInfPlus (ProbabilityTheory.gaussianReal μ v) m (gaussianVarClass v)
        ≤ InformationTheory.klDiv (ProbabilityTheory.gaussianReal μ v)
            (ProbabilityTheory.gaussianReal m v) :=
          klInfPlus_le_klDiv (gaussianReal_mem_gaussianVarClass m v)
            (integrable_id_gaussianReal m v) (by simp)
      _ = ENNReal.ofReal ((μ - m) ^ 2 / (2 * (v : ℝ))) :=
          InformationTheory.klDiv_gaussianReal_same_var μ m hv
  · rw [klInfPlus_def]
    refine le_iInf₂ fun Q hQ ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun hmQ ↦ ?_
    obtain ⟨q, rfl⟩ := mem_gaussianVarClass_iff.mp hQ
    rw [ProbabilityTheory.integral_id_gaussianReal] at hmQ
    rw [InformationTheory.klDiv_gaussianReal_same_var μ q hv]
    have hv_pos : (0 : ℝ) < 2 * (v : ℝ) := by
      have : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
      positivity
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hv_pos.le)
    nlinarith [hm, hmQ]

/-- Vanishing of the right-sided Gaussian information projection when `m ≤ μ`. -/
theorem klInfPlus_gaussianReal_of_le (μ m : ℝ) (v : ℝ≥0) (hm : m ≤ μ) :
    klInfPlus (ProbabilityTheory.gaussianReal μ v) m (gaussianVarClass v) = 0 :=
  klInfPlus_eq_zero_of_mem (gaussianReal_mem_gaussianVarClass μ v)
    (integrable_id_gaussianReal μ v) (by simpa using hm)

/-- Exact left-sided Gaussian information projection over `gaussianVarClass v` (`v ≠ 0`) when
`m ≤ μ`:
`klInfMinus (gaussianReal μ v) m (gaussianVarClass v) = ENNReal.ofReal ((μ - m)^2 / (2v))`. -/
theorem klInfMinus_gaussianReal (μ m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (hm : m ≤ μ) :
    klInfMinus (ProbabilityTheory.gaussianReal μ v) m (gaussianVarClass v) =
      ENNReal.ofReal ((μ - m) ^ 2 / (2 * (v : ℝ))) := by
  refine le_antisymm ?_ ?_
  · calc klInfMinus (ProbabilityTheory.gaussianReal μ v) m (gaussianVarClass v)
        ≤ InformationTheory.klDiv (ProbabilityTheory.gaussianReal μ v)
            (ProbabilityTheory.gaussianReal m v) :=
          klInfMinus_le_klDiv (gaussianReal_mem_gaussianVarClass m v)
            (integrable_id_gaussianReal m v) (by simp)
      _ = ENNReal.ofReal ((μ - m) ^ 2 / (2 * (v : ℝ))) :=
          InformationTheory.klDiv_gaussianReal_same_var μ m hv
  · rw [klInfMinus_def]
    refine le_iInf₂ fun Q hQ ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun hmQ ↦ ?_
    obtain ⟨q, rfl⟩ := mem_gaussianVarClass_iff.mp hQ
    rw [ProbabilityTheory.integral_id_gaussianReal] at hmQ
    rw [InformationTheory.klDiv_gaussianReal_same_var μ q hv]
    have hv_pos : (0 : ℝ) < 2 * (v : ℝ) := by
      have : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
      positivity
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hv_pos.le)
    nlinarith [hm, hmQ]

/-- Vanishing of the left-sided Gaussian information projection when `μ ≤ m`. -/
theorem klInfMinus_gaussianReal_of_ge (μ m : ℝ) (v : ℝ≥0) (hm : μ ≤ m) :
    klInfMinus (ProbabilityTheory.gaussianReal μ v) m (gaussianVarClass v) = 0 :=
  klInfMinus_eq_zero_of_mem (gaussianReal_mem_gaussianVarClass μ v)
    (integrable_id_gaussianReal μ v) (by simpa using hm)

/-- Closed-form right-sided inverse projection for `gaussianVarClass v` (`v ≠ 0`, `0 < x`):
`klInfPlusInv (gaussianReal μ v) (gaussianVarClass v) (ENNReal.ofReal x) = μ + √(2 * v * x)`. -/
theorem klInfPlusInv_gaussianReal (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {x : ℝ} (hx : 0 < x) :
    klInfPlusInv (ProbabilityTheory.gaussianReal μ v) (gaussianVarClass v) (ENNReal.ofReal x) =
      μ + Real.sqrt (2 * (v : ℝ) * x) := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have h2v_pos : 0 < 2 * (v : ℝ) := by positivity
  have hset : {m : ℝ | ENNReal.ofReal x ≤
      klInfPlus (ProbabilityTheory.gaussianReal μ v) m (gaussianVarClass v)} =
      Set.Ici (μ + Real.sqrt (2 * (v : ℝ) * x)) := by
    ext m
    simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    rcases le_or_gt m μ with hm | hm
    · rw [klInfPlus_gaussianReal_of_le μ m v hm]
      constructor
      · intro hx0; exact absurd hx0 (not_le_of_gt (ENNReal.ofReal_pos.mpr hx))
      · intro hge
        exfalso
        have hsqrt : 0 < Real.sqrt (2 * (v : ℝ) * x) := Real.sqrt_pos.mpr (mul_pos h2v_pos hx)
        linarith
    · rw [klInfPlus_gaussianReal μ m hv hm.le,
        ENNReal.ofReal_le_ofReal_iff (div_nonneg (sq_nonneg _) h2v_pos.le),
        le_div_iff₀ h2v_pos, mul_comm x (2 * (v : ℝ))]
      have hsub : 0 < m - μ := sub_pos.mpr hm
      rw [show (μ - m) ^ 2 = (m - μ) ^ 2 by ring,
        ← Real.sqrt_le_sqrt_iff (sq_nonneg (m - μ)), Real.sqrt_sq hsub.le]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [klInfPlusInv_def, hset, csInf_Ici]

/-- Closed-form left-sided inverse projection for `gaussianVarClass v` (`v ≠ 0`, `0 < x`):
`klInfMinusInv (gaussianReal μ v) (gaussianVarClass v) (ENNReal.ofReal x) = μ - √(2 * v * x)`. -/
theorem klInfMinusInv_gaussianReal (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {x : ℝ} (hx : 0 < x) :
    klInfMinusInv (ProbabilityTheory.gaussianReal μ v) (gaussianVarClass v) (ENNReal.ofReal x) =
      μ - Real.sqrt (2 * (v : ℝ) * x) := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have h2v_pos : 0 < 2 * (v : ℝ) := by positivity
  have hset : {m : ℝ | ENNReal.ofReal x ≤
      klInfMinus (ProbabilityTheory.gaussianReal μ v) m (gaussianVarClass v)} =
      Set.Iic (μ - Real.sqrt (2 * (v : ℝ) * x)) := by
    ext m
    simp only [Set.mem_ofPred_eq, Set.mem_Iic]
    rcases le_or_gt μ m with hm | hm
    · rw [klInfMinus_gaussianReal_of_ge μ m v hm]
      constructor
      · intro hx0; exact absurd hx0 (not_le_of_gt (ENNReal.ofReal_pos.mpr hx))
      · intro hle
        exfalso
        have hsqrt : 0 < Real.sqrt (2 * (v : ℝ) * x) := Real.sqrt_pos.mpr (mul_pos h2v_pos hx)
        linarith
    · rw [klInfMinus_gaussianReal μ m hv hm.le,
        ENNReal.ofReal_le_ofReal_iff (div_nonneg (sq_nonneg _) h2v_pos.le),
        le_div_iff₀ h2v_pos, mul_comm x (2 * (v : ℝ))]
      have hsub : 0 < μ - m := sub_pos.mpr hm
      rw [← Real.sqrt_le_sqrt_iff (sq_nonneg (μ - m)), Real.sqrt_sq hsub.le]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [klInfMinusInv_def, hset, csSup_Iic]

lemma two_mul_sigma_mul_sqrt_div_two {σ r : ℝ} (hσ : 0 ≤ σ) (_hr : 0 ≤ r) :
    2 * σ * Real.sqrt (r / 2) = Real.sqrt (2 * σ ^ 2 * r) := by
  have h1 : 2 * Real.sqrt (r / 2) = Real.sqrt (2 * r) := by
    calc 2 * Real.sqrt (r / 2)
        = Real.sqrt (2 ^ 2) * Real.sqrt (r / 2) := by rw [Real.sqrt_sq (by norm_num)]
      _ = Real.sqrt (2 ^ 2 * (r / 2)) := by rw [← Real.sqrt_mul (by norm_num)]
      _ = Real.sqrt (2 * r) := by congr 1; ring
  calc 2 * σ * Real.sqrt (r / 2)
      = σ * (2 * Real.sqrt (r / 2)) := by ring
    _ = Real.sqrt (σ ^ 2) * Real.sqrt (2 * r) := by rw [h1, Real.sqrt_sq hσ]
    _ = Real.sqrt (σ ^ 2 * (2 * r)) := by rw [← Real.sqrt_mul (sq_nonneg σ)]
    _ = Real.sqrt (2 * σ ^ 2 * r) := by congr 1; ring

lemma two_mul_sigma_mul_sqrt_div_two_eq {σ r : ℝ} (_hr : 0 ≤ r) :
    2 * σ * Real.sqrt (r / 2) = σ * Real.sqrt (2 * r) := by
  have h1 : 2 * Real.sqrt (r / 2) = Real.sqrt (2 * r) := by
    calc 2 * Real.sqrt (r / 2)
        = Real.sqrt (2 ^ 2) * Real.sqrt (r / 2) := by rw [Real.sqrt_sq (by norm_num)]
      _ = Real.sqrt (2 ^ 2 * (r / 2)) := by rw [← Real.sqrt_mul (by norm_num)]
      _ = Real.sqrt (2 * r) := by congr 1; ring
  rw [show 2 * σ * Real.sqrt (r / 2) = σ * (2 * Real.sqrt (r / 2)) by ring, h1]

private lemma gaussian_lower_bound_of_rate (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {n : ℕ} (hn : 0 < n) {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (hr0 : 0 < r) (hr : r ≤ InformationTheory.binaryKLDiv (1 - α) α / n)
    {C : (k : ℕ) → ℝ → (Fin k → ℝ) → Set ℝ} {w : ℕ → Measure ℝ → ℝ → ℝ}
    (hC_meas : ∀ m : ℝ, MeasurableSet {x : Fin n → ℝ | m ∈ C n α x})
    (hC_cov : ∀ q : ℝ,
      1 - α ≤ (Measure.pi fun _ : Fin n ↦
        ProbabilityTheory.gaussianReal q ⟨σ ^ 2, sq_nonneg σ⟩).real {x | q ∈ C n α x})
    (hC_width : ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦
        ProbabilityTheory.gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩),
      BddBelow (C n α x) ∧ BddAbove (C n α x) ∧ ciWidth (C n α x) ≤ w n
        (ProbabilityTheory.gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) α) :
    2 * σ * Real.sqrt (r / 2) ≤
      w n (ProbabilityTheory.gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) α := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := by
    intro h
    have h0 : σ ^ 2 = 0 := congrArg NNReal.toReal h
    exact hσ.ne' (sq_eq_zero_iff.mp h0)
  have hcov : ∀ Q ∈ gaussianVarClass v, IsProbabilityMeasure Q → Integrable id Q →
      1 - α ≤ (Measure.pi fun _ : Fin n ↦ Q).real {x | (∫ y, y ∂Q) ∈ C n α x} := by
    intro Q hQ _ _
    obtain ⟨q, rfl⟩ := mem_gaussianVarClass_iff.mp hQ
    rw [ProbabilityTheory.integral_id_gaussianReal]
    exact hC_cov q
  have hlb := prop_lower_bound_1_binaryKL (gaussianReal_mem_gaussianVarClass μ v)
    (integrable_id_gaussianReal μ v) hn hα0 hα1 hC_meas hcov hC_width
  dsimp only at hlb
  let r0 : ℝ := InformationTheory.binaryKLDiv (1 - α) α / n
  have hmono : ENNReal.ofReal r ≤ ENNReal.ofReal r0 := ENNReal.ofReal_le_ofReal hr
  have hplus : klInfPlusInv (ProbabilityTheory.gaussianReal μ v) (gaussianVarClass v)
      (ENNReal.ofReal r) ≤
      klInfPlusInv (ProbabilityTheory.gaussianReal μ v) (gaussianVarClass v)
        (ENNReal.ofReal r0) := by
    refine klInfPlusInv_mono hmono
      (bddBelow_setOf_le_klInfPlus (gaussianReal_mem_gaussianVarClass μ v)
        (integrable_id_gaussianReal μ v) (ENNReal.ofReal_pos.mpr hr0)) ?_
    refine ⟨μ + Real.sqrt (2 * (v : ℝ) * r0), ?_⟩
    rw [Set.mem_ofPred_eq,
      klInfPlus_gaussianReal μ _ hv (le_add_of_nonneg_right (Real.sqrt_nonneg _))]
    have hbin_pos : 0 < r0 := div_pos (binaryKLDiv_one_sub_pos hα0 hα1) (Nat.cast_pos.mpr hn)
    have hsq : (μ - (μ + Real.sqrt (2 * (v : ℝ) * r0))) ^ 2 / (2 * (v : ℝ)) = r0 := by
      rw [show μ - (μ + Real.sqrt (2 * (v : ℝ) * r0)) = -Real.sqrt (2 * (v : ℝ) * r0) by ring,
        neg_sq, Real.sq_sqrt (mul_nonneg (by positivity) hbin_pos.le)]
      have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
      field_simp [hv_pos.ne']
    rw [hsq]
  rw [ProbabilityTheory.integral_id_gaussianReal] at hlb
  have hle_w : klInfPlusInv (ProbabilityTheory.gaussianReal μ v) (gaussianVarClass v)
      (ENNReal.ofReal r) - μ ≤ w n (ProbabilityTheory.gaussianReal μ v) α :=
    (sub_le_sub_right hplus μ).trans ((le_max_left _ _).trans hlb)
  rw [klInfPlusInv_gaussianReal μ hv hr0, add_sub_cancel_left] at hle_w
  rw [two_mul_sigma_mul_sqrt_div_two hσ.le hr0.le]
  exact hle_w

/-- **Gaussian instantiation of `prop:lower-bound-1` (sharp binary-KL rate)**
(`newMain.tex:513`): valid for every `σ > 0`, `n ≥ 1`, and `α ∈ (0, 1 / 2)`. Any valid
level-`(1 - α)` CI method `C` over `gaussianVarClass ⟨σ^2, _⟩` with a.s. width at most
`w n (gaussianReal μ v) α` satisfies
`2 * σ * √(binaryKLDiv (1 - α) α / (2 * n)) ≤ w n (gaussianReal μ v) α`. -/
theorem prop_lower_bound_1_gaussian_binaryKL (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {n : ℕ} (hn : 0 < n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    {C : (k : ℕ) → ℝ → (Fin k → ℝ) → Set ℝ} {w : ℕ → Measure ℝ → ℝ → ℝ}
    (hC_meas : ∀ m : ℝ, MeasurableSet {x : Fin n → ℝ | m ∈ C n α x})
    (hC_cov : ∀ q : ℝ,
      1 - α ≤ (Measure.pi fun _ : Fin n ↦
        ProbabilityTheory.gaussianReal q ⟨σ ^ 2, sq_nonneg σ⟩).real {x | q ∈ C n α x})
    (hC_width : ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦
        ProbabilityTheory.gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩),
      BddBelow (C n α x) ∧ BddAbove (C n α x) ∧ ciWidth (C n α x) ≤ w n
        (ProbabilityTheory.gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) α) :
    2 * σ * Real.sqrt ((InformationTheory.binaryKLDiv (1 - α) α / n) / 2) ≤
      w n (ProbabilityTheory.gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) α :=
  gaussian_lower_bound_of_rate μ hσ hn hα0 hα1
    (div_pos (binaryKLDiv_one_sub_pos hα0 hα1) (Nat.cast_pos.mpr hn)) le_rfl
    hC_meas hC_cov hC_width

/-- **Gaussian instantiation of `prop:lower-bound-1` (`lowerBoundRate n α` form)**
(`newMain.tex:513`): for `σ > 0`, `n ≥ 1`, `α ∈ (0, 1 / 2)` with `0 < lowerBoundRate n α`, any
valid level-`(1 - α)` CI method `C` over the fixed-variance Gaussian class `N(·, σ^2)` with a.s.
width at most `w n P α` satisfies `2 * σ * √(a(n, α) / 2) ≤ w n P α`. -/
theorem prop_lower_bound_1_gaussian (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {n : ℕ} (hn : 0 < n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) (ha : 0 < lowerBoundRate n α)
    {C : (k : ℕ) → ℝ → (Fin k → ℝ) → Set ℝ} {w : ℕ → Measure ℝ → ℝ → ℝ}
    (hC_meas : ∀ m : ℝ, MeasurableSet {x : Fin n → ℝ | m ∈ C n α x})
    (hC_cov : ∀ q : ℝ,
      1 - α ≤ (Measure.pi fun _ : Fin n ↦
        ProbabilityTheory.gaussianReal q ⟨σ ^ 2, sq_nonneg σ⟩).real {x | q ∈ C n α x})
    (hC_width : ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦
        ProbabilityTheory.gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩),
      BddBelow (C n α x) ∧ BddAbove (C n α x) ∧ ciWidth (C n α x) ≤ w n
        (ProbabilityTheory.gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) α) :
    2 * σ * Real.sqrt (lowerBoundRate n α / 2) ≤
      w n (ProbabilityTheory.gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) α :=
  gaussian_lower_bound_of_rate μ hσ hn hα0 hα1 ha
    (lowerBoundRate_le_binaryKLDiv_div n hα0 (by linarith)) hC_meas hC_cov hC_width

end GaussianInstantiation

/-! ### 3. Oracle CI Widths and Active Witness (`newMain.tex:511, 515`) -/

section OracleCI

/-- Width of the Binomial quantile oracle benchmark (`newMain.tex:511`):
`w^*(n, p, α) = (z_{1 - α / 2} - z_{α / 2}) / n`, where `z_β` is the `β`-quantile of
`Bin(n, p)` pushed forward to `ℝ`. -/
noncomputable def binomialOracleWidth (n : ℕ) (p : unitInterval) (α : ℝ) : ℝ :=
  (((ProbabilityTheory.binomial n p).map (Nat.cast : ℕ → ℝ)).quantile (1 - α / 2) -
    ((ProbabilityTheory.binomial n p).map (Nat.cast : ℕ → ℝ)).quantile (α / 2)) / n

lemma binomialOracleWidth_def (n : ℕ) (p : unitInterval) (α : ℝ) :
    binomialOracleWidth n p α =
      (((ProbabilityTheory.binomial n p).map (Nat.cast : ℕ → ℝ)).quantile (1 - α / 2) -
        ((ProbabilityTheory.binomial n p).map (Nat.cast : ℕ → ℝ)).quantile (α / 2)) / n := by
  rfl

lemma binomialOracleWidth_nonneg (n : ℕ) (p : unitInterval) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) : 0 ≤ binomialOracleWidth n p α := by
  rw [binomialOracleWidth_def]
  have hle : α / 2 ≤ 1 - α / 2 := by linarith
  have h1 : α / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h2 : 1 - α / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hq := Measure.monotoneOn_quantile
    ((ProbabilityTheory.binomial n p).map (Nat.cast : ℕ → ℝ)) h1 h2 hle
  exact div_nonneg (sub_nonneg.mpr hq) (Nat.cast_nonneg n)

lemma binomialOracleWidth_le_one {n : ℕ} (hn : 0 < n) (p : unitInterval) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) : binomialOracleWidth n p α ≤ 1 := by
  rw [binomialOracleWidth_def]
  let ν := (ProbabilityTheory.binomial n p).map (Nat.cast : ℕ → ℝ)
  have hν_prob : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply Measurable.of_discrete MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hsupp : ∀ᵐ x ∂ν, x ∈ Set.Icc (0 : ℝ) (n : ℝ) := by
    dsimp only [ν]
    refine (ae_map_iff (Measurable.of_discrete).aemeasurable measurableSet_Icc).mpr ?_
    filter_upwards [ProbabilityTheory.ae_le_of_hasLaw_binomial
      (ProbabilityTheory.HasLaw.id (μ := ProbabilityTheory.binomial n p))] with k hk
    exact ⟨Nat.cast_nonneg k, Nat.cast_le.mpr hk⟩
  have hmem1 := Set.ordConnected_Icc.quantile_mem hsupp
    (show 0 < 1 - α / 2 by linarith) (show 1 - α / 2 < 1 by linarith)
  have hmem2 := Set.ordConnected_Icc.quantile_mem hsupp
    (show 0 < α / 2 by linarith) (show α / 2 < 1 by linarith)
  rw [div_le_one (Nat.cast_pos.mpr hn)]
  linarith [hmem1.2, hmem2.1]

/-- Symmetric normal-quantile oracle CI width (`newMain.tex:515`):
`w^*(σ, n, α) = σ * (z_{1 - α / 2} - z_{α / 2}) / √n`, where `z_β` is the `β`-quantile of the
standard normal law `gaussianReal 0 1`. (Note: `newMain.tex:515` prints `z_α` in place of
`z_{α / 2}` in the narrative formula; using `z_{α / 2}` ensures symmetric `(1 - α)` coverage
around the sample mean.) -/
noncomputable def gaussianOracleWidth (σ : ℝ) (n : ℕ) (α : ℝ) : ℝ :=
  σ * ((ProbabilityTheory.gaussianReal 0 1).quantile (1 - α / 2) -
    (ProbabilityTheory.gaussianReal 0 1).quantile (α / 2)) / Real.sqrt n

lemma gaussianOracleWidth_def (σ : ℝ) (n : ℕ) (α : ℝ) :
    gaussianOracleWidth σ n α =
      σ * ((ProbabilityTheory.gaussianReal 0 1).quantile (1 - α / 2) -
        (ProbabilityTheory.gaussianReal 0 1).quantile (α / 2)) / Real.sqrt n := by
  rfl

lemma quantile_gaussianReal_zero_one_symm {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    (ProbabilityTheory.gaussianReal 0 1).quantile (1 - β) =
      -(ProbabilityTheory.gaussianReal 0 1).quantile β := by
  have h1 : 1 - β ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hβ1, by linarith⟩
  have h2 : β ∈ Set.Ioo (0 : ℝ) 1 := ⟨hβ0, hβ1⟩
  rw [TauCeti.Probability.quantile_gaussianReal_zero_one h1,
    TauCeti.Probability.quantile_gaussianReal_zero_one h2,
    show 2 * (1 - β) - 1 = -(2 * β - 1) by ring, Real.erfInv_neg]
  ring

lemma gaussianOracleWidth_eq_two_mul {σ : ℝ} {n : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    gaussianOracleWidth σ n α =
      2 * σ * (ProbabilityTheory.gaussianReal 0 1).quantile (1 - α / 2) / Real.sqrt n := by
  have hsym := quantile_gaussianReal_zero_one_symm (show 0 < α / 2 by linarith)
    (show α / 2 < 1 by linarith)
  have hq : (ProbabilityTheory.gaussianReal 0 1).quantile (α / 2) =
      -(ProbabilityTheory.gaussianReal 0 1).quantile (1 - α / 2) := by linarith
  rw [gaussianOracleWidth_def, hq]
  ring

lemma gaussianOracleWidth_nonneg {σ : ℝ} (hσ : 0 ≤ σ) (n : ℕ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) : 0 ≤ gaussianOracleWidth σ n α := by
  rw [gaussianOracleWidth_def]
  have h1 : α / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h2 : 1 - α / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hq := Measure.monotoneOn_quantile (ProbabilityTheory.gaussianReal 0 1) h1 h2 (by linarith)
  exact div_nonneg (mul_nonneg hσ (sub_nonneg.mpr hq)) (Real.sqrt_nonneg n)

/-- Sample-mean centered normal oracle CI `[x̄_n - w^*/2, x̄_n + w^*/2]`. -/
noncomputable def gaussianOracleCI (σ : ℝ) (k : ℕ) (α : ℝ) (x : Fin k → ℝ) : Set ℝ :=
  let xbar := (∑ i : Fin k, x i) / k
  Set.Icc (xbar - gaussianOracleWidth σ k α / 2) (xbar + gaussianOracleWidth σ k α / 2)

lemma gaussianOracleCI_def (σ : ℝ) (k : ℕ) (α : ℝ) (x : Fin k → ℝ) :
    gaussianOracleCI σ k α x =
      Set.Icc ((∑ i : Fin k, x i) / k - gaussianOracleWidth σ k α / 2)
        ((∑ i : Fin k, x i) / k + gaussianOracleWidth σ k α / 2) := by
  rfl

private lemma map_sum_pi_gaussianReal (n : ℕ) (q : ℝ) (v : ℝ≥0) :
    (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.gaussianReal q v).map
        (fun x : Fin n → ℝ ↦ ∑ i, x i) =
      ProbabilityTheory.gaussianReal (n * q) (n * v) := by
  refine Measure.ext_of_charFun ?_
  ext t
  have hmeas : Measurable (fun x : Fin n → ℝ ↦ ∑ i, x i) := by fun_prop
  rw [charFun_apply_real, integral_map hmeas.aemeasurable (by fun_prop)]
  have hexp : ∀ x : Fin n → ℝ,
      Complex.exp (↑t * ↑(∑ i : Fin n, x i) * Complex.I) =
        ∏ i : Fin n, Complex.exp (↑t * ↑(x i) * Complex.I) := fun x ↦ by
    simp_rw [Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul, Complex.exp_sum]
  simp_rw [hexp]
  have hint_prod := MeasureTheory.integral_fintype_prod_eq_prod
    (μ := fun _ : Fin n ↦ ProbabilityTheory.gaussianReal q v)
    (fun _ (xi : ℝ) ↦ Complex.exp (↑t * ↑xi * Complex.I))
  rw [hint_prod]
  simp_rw [← charFun_apply_real, ProbabilityTheory.charFun_gaussianReal]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma map_sampleMean_pi_gaussianReal {n : ℕ} (hn : 0 < n) (q : ℝ) (v : ℝ≥0) :
    (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.gaussianReal q v).map
        (fun x : Fin n → ℝ ↦ (∑ i, x i) / n) =
      ProbabilityTheory.gaussianReal q (v / n) := by
  have hcomp : (fun x : Fin n → ℝ ↦ (∑ i, x i) / n) =
      (fun y : ℝ ↦ y / n) ∘ (fun x : Fin n → ℝ ↦ ∑ i, x i) := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), map_sum_pi_gaussianReal,
    ProbabilityTheory.gaussianReal_map_div_const]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  congr 1
  · field_simp [hn_ne]
  · apply NNReal.coe_injective
    simp only [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_mk]
    field_simp [hn_ne]

/-- `gaussianOracleCI σ` is measurable and achieves coverage `1 - α` across the entire
fixed-variance Gaussian family `gaussianVarClass ⟨σ^2, _⟩`, with exact deterministic width
`gaussianOracleWidth σ n α`. -/
theorem isConfidenceInterval_gaussianOracleCI {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 0 < n)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (∀ m : ℝ, MeasurableSet {x : Fin n → ℝ | m ∈ gaussianOracleCI σ n α x}) ∧
      (∀ q : ℝ, 1 - α ≤ (Measure.pi fun _ : Fin n ↦
        ProbabilityTheory.gaussianReal q ⟨σ ^ 2, sq_nonneg σ⟩).real
          {x | q ∈ gaussianOracleCI σ n α x}) ∧
      (∀ x : Fin n → ℝ, BddBelow (gaussianOracleCI σ n α x) ∧
        BddAbove (gaussianOracleCI σ n α x) ∧
        ciWidth (gaussianOracleCI σ n α x) ≤ gaussianOracleWidth σ n α) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hw0 := gaussianOracleWidth_nonneg hσ.le n hα0 hα1
  refine ⟨fun m ↦ ?_, fun q ↦ ?_, fun x ↦ ?_⟩
  · have hmeas : Measurable (fun x : Fin n → ℝ ↦ (∑ i, x i) / (n : ℝ)) := by fun_prop
    have heq : {x : Fin n → ℝ | m ∈ gaussianOracleCI σ n α x} =
        (fun x : Fin n → ℝ ↦ (∑ i, x i) / (n : ℝ)) ⁻¹'
          Set.Icc (m - gaussianOracleWidth σ n α / 2) (m + gaussianOracleWidth σ n α / 2) := by
      ext x
      simp only [gaussianOracleCI_def, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc]
      constructor <;> intro h <;> exact ⟨by linarith [h.2], by linarith [h.1]⟩
    rw [heq]
    exact hmeas measurableSet_Icc
  · let z : ℝ := (ProbabilityTheory.gaussianReal 0 1).quantile (1 - α / 2)
    have hz_pos : 0 ≤ z := by
      have hhalf : (1 / 2 : ℝ) ≤ 1 - α / 2 := by linarith
      have h0 : (ProbabilityTheory.gaussianReal 0 1).quantile (1 / 2) = 0 := by
        rw [TauCeti.Probability.quantile_gaussianReal_zero_one (by norm_num)]
        norm_num
      exact h0 ▸ Measure.monotoneOn_quantile (ProbabilityTheory.gaussianReal 0 1)
        (by norm_num) ⟨by linarith, by linarith⟩ hhalf
    have hhw : gaussianOracleWidth σ n α / 2 = (σ / Real.sqrt n) * z := by
      rw [gaussianOracleWidth_eq_two_mul hα0 hα1]
      ring
    have hset : {x : Fin n → ℝ | q ∈ gaussianOracleCI σ n α x} =
        (fun x : Fin n → ℝ ↦ ((∑ i, x i) / n - q) / (σ / Real.sqrt n)) ⁻¹'
          Set.Icc (-z) z := by
      have hscale : 0 < σ / Real.sqrt n := div_pos hσ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
      ext x
      simp only [gaussianOracleCI_def, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc, hhw]
      rw [le_div_iff₀ hscale, div_le_iff₀ hscale]
      constructor <;> intro h <;> exact ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩
    have hlaw : (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.gaussianReal q v).map
        (fun x : Fin n → ℝ ↦ ((∑ i, x i) / n - q) / (σ / Real.sqrt n)) =
        ProbabilityTheory.gaussianReal 0 1 := by
      let f₁ : (Fin n → ℝ) → ℝ := fun x ↦ (∑ i, x i) / n
      let f₂ : ℝ → ℝ := fun y ↦ (y - q) / (σ / Real.sqrt n)
      have hcomp :
          (fun x : Fin n → ℝ ↦ ((∑ i, x i) / n - q) / (σ / Real.sqrt n)) = f₂ ∘ f₁ := rfl
      rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
        map_sampleMean_pi_gaussianReal hn q v]
      have hf2 : f₂ = (fun y : ℝ ↦ y / (σ / Real.sqrt n)) ∘ (fun y : ℝ ↦ y - q) := rfl
      rw [hf2, ← Measure.map_map (by fun_prop) (by fun_prop),
        ProbabilityTheory.gaussianReal_map_sub_const, sub_self,
        ProbabilityTheory.gaussianReal_map_div_const, zero_div]
      congr 1
      apply NNReal.coe_injective
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hv_coe : (v : ℝ) = σ ^ 2 := rfl
      rw [NNReal.coe_div, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_mk,
        NNReal.coe_one, hv_coe, div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      field_simp [hσ.ne', hn_ne]
    rw [hset, ← map_measureReal_apply (by fun_prop) measurableSet_Icc, hlaw]
    have hno : NullSingletonClass (ProbabilityTheory.gaussianReal 0 1) :=
      ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
    have h1 : (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic z) = 1 - α / 2 := by
      rw [← ProbabilityTheory.cdf_eq_real]
      exact Measure.cdf_quantile_of_noAtoms (ProbabilityTheory.gaussianReal 0 1)
        (by linarith) (by linarith)
    have h2 : (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic (-z)) = α / 2 := by
      rw [← ProbabilityTheory.cdf_eq_real, TauCeti.Probability.cdf_gaussianReal_zero_one_neg,
        ProbabilityTheory.cdf_eq_real, h1]
      ring
    have hdiff : Set.Iic z \ Set.Iic (-z) = Set.Ioc (-z) z := by
      ext y
      simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_Ioc, not_le]
      exact ⟨fun h ↦ ⟨h.2, h.1⟩, fun h ↦ ⟨h.2, h.1⟩⟩
    have hIoc : (ProbabilityTheory.gaussianReal 0 1).real (Set.Ioc (-z) z) =
        (ProbabilityTheory.gaussianReal 0 1).real (Set.Icc (-z) z) := by
      refine measureReal_congr ?_
      have hsing : (ProbabilityTheory.gaussianReal 0 1) {(-z)} = 0 := measure_singleton (-z)
      exact Ioc_ae_eq_Icc' hsing
    have hsub : Set.Iic (-z) ⊆ Set.Iic z := Set.Iic_subset_Iic.mpr (by linarith)
    rw [← hIoc, ← hdiff, measureReal_sdiff hsub measurableSet_Iic, h1, h2]
    linarith
  · rw [gaussianOracleCI_def]
    refine ⟨bddBelow_Icc, bddAbove_Icc, ?_⟩
    rw [ciWidth_Icc (by linarith)]
    linarith

/-- Active non-vacuity corollary applying `prop_lower_bound_1_gaussian` to `gaussianOracleCI σ`:
for `σ > 0`, `n ≥ 1`, `α ∈ (0, 1 / 2)`, `2 * σ * √(a(n, α) / 2) ≤ gaussianOracleWidth σ n α`
(and at the sharp `binaryKLDiv (1 - α) α / n` rate without positivity restrictions on `a`). -/
theorem lower_bound_le_gaussianOracleWidth {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 0 < n)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    2 * σ * Real.sqrt ((InformationTheory.binaryKLDiv (1 - α) α / n) / 2) ≤
      gaussianOracleWidth σ n α := by
  obtain ⟨hmeas, hcov, hw⟩ :=
    isConfidenceInterval_gaussianOracleCI hσ hn hα0 (by linarith)
  let w : ℕ → Measure ℝ → ℝ → ℝ := fun k _ a ↦ gaussianOracleWidth σ k a
  exact prop_lower_bound_1_gaussian_binaryKL (w := w) 0 hσ hn hα0 hα1 hmeas hcov
    (ae_of_all _ hw)

end OracleCI

end Papers.arxiv_2310_01547
