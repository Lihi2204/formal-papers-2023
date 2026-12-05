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

public import Papers.arxiv_2310_01547.InfoProjection

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Dual Representation and Inverse API for Information Projections (arXiv:2310.01547)

Formalizes the `[0, 1]` inverse projection API, Honda–Takemura dual bridge, and dual payoff
calculus from Shekhar and Ramdas (2023):
- Complete `[0, 1]`-bounded inverse projection API (`klInfMinusUnitInv_*`) and inverse
  continuity / attainment for both `klInfPlusUnitInv` and `klInfMinusUnitInv`.
- Paper's sign-convention dual objective `dualPayoffObj P m lam = ∫ x, log (1 + lam * (x - m)) ∂P`
  (`eq:klinf-dual`) bridged to `InformationTheory.klDualObj` and `klDualSup`.
- Dual payoff differentiability, uniqueness of interior first-order roots, and interior root
  existence supporting `InfoProjectionLocal.lean`.
-/

public section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Set

namespace Papers.arxiv_2310_01547

/-! ### Private Measure and Algebraic Helpers -/

private lemma integrable_id_Icc {Q : Measure ℝ} [IsFiniteMeasure Q]
    (hQ : ∀ᵐ x ∂Q, x ∈ Set.Icc (0 : ℝ) 1) : Integrable id Q := by
  refine Integrable.of_bound aestronglyMeasurable_id 1 ?_
  filter_upwards [hQ] with x hx
  rw [id_eq, Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2

private lemma integral_mem_Icc {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (hQ : ∀ᵐ x ∂Q, x ∈ Set.Icc (0 : ℝ) 1) : ∫ x, x ∂Q ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨integral_nonneg_of_ae (hQ.mono fun _ hx ↦ hx.1), ?_⟩
  calc ∫ x, x ∂Q ≤ ∫ _x, (1 : ℝ) ∂Q :=
        integral_mono_ae (integrable_id_Icc hQ) (integrable_const 1) (hQ.mono fun _ hx ↦ hx.2)
    _ = 1 := by simp

private lemma memLp_id_two_Icc {P : Measure ℝ} [IsFiniteMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) : MemLp id 2 P := by
  refine MemLp.of_bound aestronglyMeasurable_id 1 ?_
  filter_upwards [hP] with x hx
  rw [id_eq, Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2

private lemma measurable_one_sub : Measurable (fun t : ℝ ↦ 1 - t) :=
  measurable_const.sub measurable_id

private lemma isProb_map_one_sub (P : Measure ℝ) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (P.map (fun t : ℝ ↦ 1 - t)) :=
  ⟨by rw [Measure.map_apply measurable_one_sub MeasurableSet.univ, preimage_univ, measure_univ]⟩

private lemma ae_Icc_map_one_sub {P : Measure ℝ} (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ x ∂P.map (fun t : ℝ ↦ 1 - t), x ∈ Set.Icc (0 : ℝ) 1 := by
  refine (ae_map_iff measurable_one_sub.aemeasurable measurableSet_Icc).mpr ?_
  filter_upwards [hP] with x hx; exact ⟨by linarith [hx.2], by linarith [hx.1]⟩

private lemma integral_map_one_sub {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) :
    ∫ x, x ∂P.map (fun t : ℝ ↦ 1 - t) = 1 - ∫ x, x ∂P := by
  have hid : Integrable (fun x : ℝ ↦ x) P := integrable_id_Icc hP
  have h := integral_map (μ := P) (φ := fun t : ℝ ↦ 1 - t) (f := fun x : ℝ ↦ x)
    measurable_one_sub.aemeasurable aestronglyMeasurable_id
  rw [h, integral_sub (integrable_const 1) hid, integral_const, probReal_univ, smul_eq_mul,
    mul_one]

private lemma inv_one_add_eq {u : ℝ} (hu : 1 + u ≠ 0) :
    (1 + u)⁻¹ = 1 - u + u ^ 2 / (1 + u) := by
  field_simp [hu]; ring

private lemma sub_abs_le_one {x m : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hm : m ∈ Set.Icc (0 : ℝ) 1) :
    |x - m| ≤ 1 :=
  abs_le.mpr ⟨by linarith [hx.1, hm.2], by linarith [hx.2, hm.1]⟩

private lemma sub_abs_le_abs_add_one {x m : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |x - m| ≤ |m| + 1 :=
  (abs_sub x m).trans (by rw [abs_of_nonneg hx.1]; linarith [hx.2])

private lemma sq_sub_integrable_Icc {P : Measure ℝ} [IsFiniteMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) (m : ℝ) :
    Integrable (fun x : ℝ ↦ (x - m) ^ 2) P := by
  refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) ((|m| + 1) ^ 2) ?_
  filter_upwards [hP] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (sub_abs_le_abs_add_one hx) 2

private lemma integral_affine_add_sq {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) (m a b : ℝ) :
    Integrable (fun x : ℝ ↦ 1 + a * (x - m) + b * (x - m) ^ 2) P ∧
      ∫ x, (1 + a * (x - m) + b * (x - m) ^ 2) ∂P =
        1 + a * (∫ x, x ∂P - m) + b * (Var[id; P] + (∫ x, x ∂P - m) ^ 2) := by
  have hpx : Integrable (fun x : ℝ ↦ x) P := integrable_id_Icc hP
  have ha : Integrable (fun x : ℝ ↦ a * (x - m)) P := (hpx.sub (integrable_const m)).const_mul a
  have h1 : Integrable (fun x : ℝ ↦ 1 + a * (x - m)) P := (integrable_const 1).add ha
  have h2 : Integrable (fun x : ℝ ↦ b * (x - m) ^ 2) P := (sq_sub_integrable_Icc hP m).const_mul b
  refine ⟨h1.add h2, ?_⟩
  have hsq := InformationTheory.integral_sub_sq_eq_variance_add_sq (memLp_id_two_Icc hP) m
  have hsq' : ∫ x, (x - m) ^ 2 ∂P = Var[id; P] + (∫ x, x ∂P - m) ^ 2 := by simpa [id] using hsq
  rw [integral_add h1 h2, integral_add (integrable_const 1) ha,
    integral_const_mul, integral_const_mul, integral_sub hpx (integrable_const m),
    integral_const, integral_const, probReal_univ, smul_eq_mul, smul_eq_mul, mul_one, one_mul,
    hsq']

/-! ### 1. Left-Sided Inverse API and Continuity / Attainment -/

section InverseAPI

private lemma bddAbove_klInfMinusUnitSet (P : Measure ℝ) (x : ℝ) :
    BddAbove {m ∈ Set.Icc (0 : ℝ) 1 | ENNReal.ofReal x ≤ InformationTheory.klInfLe P m} :=
  ⟨1, fun _ h ↦ h.1.2⟩

lemma klInfMinusUnitInv_eq_one_sub_klInfPlusUnitInv_map_one_sub (P : Measure ℝ)
    [IsFiniteMeasure P] (x : ℝ) :
    klInfMinusUnitInv P x = 1 - klInfPlusUnitInv (P.map (fun t : ℝ ↦ 1 - t)) x := by
  classical
  let P' := P.map (fun t : ℝ ↦ 1 - t)
  have hiff : ∀ m : ℝ, m ∈ Set.Icc (0 : ℝ) 1 ∧ ENNReal.ofReal x ≤ InformationTheory.klInfLe P m ↔
      1 - m ∈ Set.Icc (0 : ℝ) 1 ∧ ENNReal.ofReal x ≤ InformationTheory.klInfGe P' (1 - m) := by
    intro m; rw [InformationTheory.klInfLe_eq_klInfGe_map_one_sub]
    exact ⟨fun h ↦ ⟨⟨by linarith [h.1.2], by linarith [h.1.1]⟩, h.2⟩,
      fun h ↦ ⟨⟨by linarith [h.1.2], by linarith [h.1.1]⟩, h.2⟩⟩
  by_cases hne :
      {m ∈ Set.Icc (0 : ℝ) 1 | ENNReal.ofReal x ≤ InformationTheory.klInfLe P m}.Nonempty
  · obtain ⟨m₀, hm₀⟩ := hne
    have h1 : klInfMinusUnitInv P x ≤ 1 - klInfPlusUnitInv P' x := by
      rw [klInfMinusUnitInv_def, ite_eq_left ⟨m₀, hm₀⟩]
      refine csSup_le ⟨m₀, hm₀⟩ fun m hm ↦ ?_
      have hsub := (hiff m).mp hm
      linarith [klInfPlusUnitInv_le_of_le hsub.1 hsub.2]
    have h2 : 1 - klInfPlusUnitInv P' x ≤ klInfMinusUnitInv P x := by
      have hne' :
          {t ∈ Set.Icc (0 : ℝ) 1 | ENNReal.ofReal x ≤ InformationTheory.klInfGe P' t}.Nonempty :=
        ⟨1 - m₀, (hiff m₀).mp hm₀⟩
      have hle : 1 - klInfMinusUnitInv P x ≤ klInfPlusUnitInv P' x := by
        rw [klInfPlusUnitInv_def, ite_eq_left hne']
        refine le_csInf hne' fun t ht ↦ ?_
        have hsub := (hiff (1 - t)).mpr (by simpa [sub_sub_cancel] using ht)
        rw [klInfMinusUnitInv_def, ite_eq_left ⟨m₀, hm₀⟩]
        linarith [le_csSup (bddAbove_klInfMinusUnitSet P x) hsub]
      linarith
    exact le_antisymm h1 h2
  · have hne' :
        ¬ {t ∈ Set.Icc (0 : ℝ) 1 | ENNReal.ofReal x ≤ InformationTheory.klInfGe P' t}.Nonempty :=
      fun ⟨t, ht⟩ ↦ hne ⟨1 - t, (hiff (1 - t)).mpr (by simpa [sub_sub_cancel] using ht)⟩
    rw [klInfMinusUnitInv_def, klInfPlusUnitInv_def, ite_eq_right hne, ite_eq_right hne']
    norm_num

lemma klInfMinusUnitInv_mem_Icc (P : Measure ℝ) [IsFiniteMeasure P] (x : ℝ) :
    klInfMinusUnitInv P x ∈ Set.Icc (0 : ℝ) 1 := by
  have h := klInfPlusUnitInv_mem_Icc (P.map (fun t : ℝ ↦ 1 - t)) x
  rw [klInfMinusUnitInv_eq_one_sub_klInfPlusUnitInv_map_one_sub]
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

lemma klInfMinusUnitInv_anti (P : Measure ℝ) [IsFiniteMeasure P] :
    Antitone (klInfMinusUnitInv P) := by
  intro x₁ x₂ hx
  rw [klInfMinusUnitInv_eq_one_sub_klInfPlusUnitInv_map_one_sub,
    klInfMinusUnitInv_eq_one_sub_klInfPlusUnitInv_map_one_sub]
  linarith [klInfPlusUnitInv_mono (P.map (fun t : ℝ ↦ 1 - t)) hx]

lemma le_klInfMinusUnitInv_of_le {P : Measure ℝ} [IsFiniteMeasure P] {m x : ℝ}
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (hle : ENNReal.ofReal x ≤ InformationTheory.klInfLe P m) :
    m ≤ klInfMinusUnitInv P x := by
  rw [klInfMinusUnitInv_eq_one_sub_klInfPlusUnitInv_map_one_sub]
  rw [InformationTheory.klInfLe_eq_klInfGe_map_one_sub] at hle
  linarith [klInfPlusUnitInv_le_of_le ⟨by linarith [hm.2], by linarith [hm.1]⟩ hle]

lemma klInfMinusUnitInv_le_of_klInfLe_lt {P : Measure ℝ} [IsFiniteMeasure P] {m x : ℝ}
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (hlt : InformationTheory.klInfLe P m < ENNReal.ofReal x) :
    klInfMinusUnitInv P x ≤ m := by
  rw [klInfMinusUnitInv_eq_one_sub_klInfPlusUnitInv_map_one_sub]
  rw [InformationTheory.klInfLe_eq_klInfGe_map_one_sub] at hlt
  linarith [le_klInfPlusUnitInv_of_klInfGe_lt ⟨by linarith [hm.2], by linarith [hm.1]⟩ hlt]

lemma klInfMinusUnitInv_le_of_lt {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) {m x : ℝ} (hm : m ∈ Set.Ioc (0 : ℝ) 1)
    (hlt : klInfMinusUnit P m < x) :
    klInfMinusUnitInv P x ≤ m := by
  have _ : IsProbabilityMeasure (P.map (fun t : ℝ ↦ 1 - t)) := isProb_map_one_sub P
  rw [klInfMinusUnitInv_eq_one_sub_klInfPlusUnitInv_map_one_sub]
  rw [klInfMinusUnit_eq_klInfPlusUnit_map_one_sub] at hlt
  linarith [le_klInfPlusUnitInv_of_lt (ae_Icc_map_one_sub hP)
    ⟨by linarith [hm.2], by linarith [hm.1]⟩ hlt]

lemma ofReal_le_klInfLe_of_lt_klInfMinusUnitInv {P : Measure ℝ} [IsFiniteMeasure P] {m x : ℝ}
    (hm : 0 ≤ m) (hlt : m < klInfMinusUnitInv P x) :
    ENNReal.ofReal x ≤ InformationTheory.klInfLe P m := by
  rw [klInfMinusUnitInv_eq_one_sub_klInfPlusUnitInv_map_one_sub] at hlt
  rw [InformationTheory.klInfLe_eq_klInfGe_map_one_sub]
  exact ofReal_le_klInfGe_of_klInfPlusUnitInv_lt (by linarith) (by linarith)

lemma le_klInfMinusUnit_of_lt_klInfMinusUnitInv {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) {m x : ℝ} (hm : 0 < m)
    (hlt : m < klInfMinusUnitInv P x) :
    x ≤ klInfMinusUnit P m := by
  have _ : IsProbabilityMeasure (P.map (fun t : ℝ ↦ 1 - t)) := isProb_map_one_sub P
  rw [klInfMinusUnitInv_eq_one_sub_klInfPlusUnitInv_map_one_sub] at hlt
  rw [klInfMinusUnit_eq_klInfPlusUnit_map_one_sub]
  exact le_klInfPlusUnit_of_klInfPlusUnitInv_lt (ae_Icc_map_one_sub hP)
    (by linarith) (by linarith)

lemma klInfMinusUnitInv_eq_klInfMinusInv {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) {x : ℝ} (hx : 0 < x) :
    klInfMinusUnitInv P x = klInfMinusInv P probUnitInterval (ENNReal.ofReal x) := by
  let P' := P.map (fun t : ℝ ↦ 1 - t)
  have _ : IsProbabilityMeasure P' := isProb_map_one_sub P
  have hP' := ae_Icc_map_one_sub hP
  rw [klInfMinusUnitInv_eq_one_sub_klInfPlusUnitInv_map_one_sub,
    klInfPlusUnitInv_eq_klInfPlusInv hP' hx, klInfMinusInv_def, klInfPlusInv_def]
  simp_rw [klInfMinus_probUnitInterval_eq_klInfLe, klInfPlus_probUnitInterval_eq_klInfGe,
    InformationTheory.klInfLe_eq_klInfGe_map_one_sub]
  have htop : InformationTheory.klInfGe P' 2 = ⊤ := by
    rw [InformationTheory.klInfGe_def]
    exact eq_top_iff.mpr (le_iInf fun Q ↦ le_iInf fun _ ↦ le_iInf fun hQ ↦
      le_iInf fun hmQ ↦ by exfalso; linarith [(integral_mem_Icc hQ).2, hmQ])
  have hTne : {t : ℝ | ENNReal.ofReal x ≤ InformationTheory.klInfGe P' t}.Nonempty :=
    ⟨2, by rw [Set.mem_ofPred_eq, htop]; exact le_top⟩
  have hTbdd : BddBelow {t : ℝ | ENNReal.ofReal x ≤ InformationTheory.klInfGe P' t} := by
    refine ⟨0, fun t ht ↦ ?_⟩
    by_contra ht0; push Not at ht0
    have h0 := InformationTheory.klInfGe_eq_zero_of_le_integral hP'
      (ht0.le.trans (integral_mem_Icc hP').1)
    exact not_lt_of_ge ht (h0 ▸ ENNReal.ofReal_pos.mpr hx)
  have hSne : {m : ℝ | ENNReal.ofReal x ≤ InformationTheory.klInfGe P' (1 - m)}.Nonempty :=
    ⟨-1, by rw [Set.mem_ofPred_eq, show (1 : ℝ) - (-1) = 2 by norm_num, htop]; exact le_top⟩
  have hSbdd : BddAbove {m : ℝ | ENNReal.ofReal x ≤ InformationTheory.klInfGe P' (1 - m)} := by
    refine ⟨1, fun m hm ↦ ?_⟩
    by_contra hm1; push Not at hm1
    have h0 := InformationTheory.klInfGe_eq_zero_of_le_integral hP'
      (le_trans (by linarith [hm1] : 1 - m ≤ 0) (integral_mem_Icc hP').1)
    exact not_lt_of_ge hm (h0 ▸ ENNReal.ofReal_pos.mpr hx)
  refine le_antisymm ?_ (csSup_le hSne fun m hm ↦ by linarith [csInf_le hTbdd hm])
  have : 1 - sSup {m : ℝ | ENNReal.ofReal x ≤ InformationTheory.klInfGe P' (1 - m)} ≤
      sInf {t : ℝ | ENNReal.ofReal x ≤ InformationTheory.klInfGe P' t} :=
    le_csInf hTne fun t ht ↦ by
      have ht' : 1 - t ∈ {m : ℝ | ENNReal.ofReal x ≤ InformationTheory.klInfGe P' (1 - m)} := by
        rw [Set.mem_ofPred_eq, sub_sub_cancel]; exact ht
      linarith [le_csSup hSbdd ht']
  linarith

/-- Continuity of `klInfPlus P · probUnitInterval` on `(-∞, 1)`. -/
theorem klInfPlus_probUnitInterval_continuousOn {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) :
    ContinuousOn (fun m ↦ klInfPlus P m probUnitInterval) (Set.Iio (1 : ℝ)) := by
  refine (ENNReal.continuous_ofReal.comp_continuousOn
    (continuousOn_klInfPlusUnit hP)).congr fun m hm ↦ ?_
  dsimp only [Function.comp_apply]
  rw [klInfPlus_probUnitInterval_eq_klInfGe, klInfPlusUnit_def,
    ENNReal.ofReal_toReal (InformationTheory.klInfGe_ne_top_of_lt_one hP hm)]

/-- Continuity of `klInfMinus P · probUnitInterval` on `(0, ∞)`. -/
theorem klInfMinus_probUnitInterval_continuousOn {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) :
    ContinuousOn (fun m ↦ klInfMinus P m probUnitInterval) (Set.Ioi (0 : ℝ)) := by
  have _ : IsProbabilityMeasure (P.map (fun t : ℝ ↦ 1 - t)) := isProb_map_one_sub P
  refine (ENNReal.continuous_ofReal.comp_continuousOn
    (continuousOn_klInfMinusUnit hP)).congr fun m hm ↦ ?_
  have hfin : InformationTheory.klInfLe P m ≠ ⊤ := by
    rw [InformationTheory.klInfLe_eq_klInfGe_map_one_sub]
    exact InformationTheory.klInfGe_ne_top_of_lt_one (ae_Icc_map_one_sub hP)
      (by linarith [Set.mem_Ioi.mp hm])
  dsimp only [Function.comp_apply]
  rw [klInfMinus_probUnitInterval_eq_klInfLe, klInfMinusUnit_def, ENNReal.ofReal_toReal hfin]

lemma integral_lt_klInfPlusUnitInv {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) (hμ : ∫ x, x ∂P < 1) {x : ℝ} (hx : 0 < x) :
    ∫ x, x ∂P < klInfPlusUnitInv P x := by
  have hcont := (continuousOn_klInfPlusUnit hP).continuousWithinAt hμ
  rw [ContinuousWithinAt, klInfPlusUnit_eq_zero_of_le_integral hP le_rfl] at hcont
  obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hcont x hx
  set m := min ((∫ y, y ∂P + 1) / 2) (∫ y, y ∂P + δ / 2)
  have hm_gt : ∫ y, y ∂P < m := lt_min (by linarith) (by linarith)
  have hm_lt : m < 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hm_dist : dist m (∫ y, y ∂P) < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hm_gt)]
    linarith [min_le_right ((∫ y, y ∂P + 1) / 2) (∫ y, y ∂P + δ / 2)]
  have hval : klInfPlusUnit P m < x := by
    have hlt := hball hm_lt hm_dist
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (klInfPlusUnit_nonneg P m)] at hlt
  exact hm_gt.trans_le (le_klInfPlusUnitInv_of_lt hP
    ⟨(integral_mem_Icc hP).1.trans hm_gt.le, hm_lt⟩ hval)

lemma klInfMinusUnitInv_lt_integral {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) (hμ : 0 < ∫ x, x ∂P) {x : ℝ} (hx : 0 < x) :
    klInfMinusUnitInv P x < ∫ x, x ∂P := by
  have _ : IsProbabilityMeasure (P.map (fun t : ℝ ↦ 1 - t)) := isProb_map_one_sub P
  have h := integral_lt_klInfPlusUnitInv (ae_Icc_map_one_sub hP)
    (by rw [integral_map_one_sub hP]; linarith) hx
  rw [integral_map_one_sub hP] at h
  rw [klInfMinusUnitInv_eq_one_sub_klInfPlusUnitInv_map_one_sub]
  linarith

/-- Attainment for `klInfPlusUnitInv`: if `klInfPlusUnitInv P x ∈ (0, 1)`, then
`klInfPlusUnit P (klInfPlusUnitInv P x) = x`. -/
theorem klInfPlusUnit_klInfPlusUnitInv_eq_of_mem_Ioo {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) {x : ℝ}
    (hm : klInfPlusUnitInv P x ∈ Set.Ioo (0 : ℝ) 1) :
    klInfPlusUnit P (klInfPlusUnitInv P x) = x := by
  set mStar := klInfPlusUnitInv P x
  have hcont :=
    Metric.continuousWithinAt_iff.mp ((continuousOn_klInfPlusUnit hP).continuousWithinAt hm.2)
  refine le_antisymm
    (le_of_forall_pos_le_add fun ε hε ↦ ?_) (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  · obtain ⟨δ, hδ, hball⟩ := hcont ε hε
    set m₀ := max (mStar / 2) (mStar - δ / 2)
    have hm₀_pos : 0 < m₀ := lt_max_of_lt_left (by linarith [hm.1])
    have hm₀_lt : m₀ < mStar := max_lt (by linarith [hm.1]) (by linarith)
    have hm₀_1 : m₀ < 1 := hm₀_lt.trans hm.2
    have hm₀_dist : dist m₀ mStar < δ := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hm₀_lt)]
      linarith [le_max_right (mStar / 2) (mStar - δ / 2)]
    have hkl_lt : InformationTheory.klInfGe P m₀ < ENNReal.ofReal x := by
      by_contra hge; push Not at hge
      exact not_le_of_gt hm₀_lt (klInfPlusUnitInv_le_of_le ⟨hm₀_pos.le, hm₀_1.le⟩ hge)
    have hxpos : 0 < x := by
      by_contra hx0; push Not at hx0
      rw [ENNReal.ofReal_of_nonpos hx0] at hkl_lt
      exact not_lt_of_ge bot_le hkl_lt
    have hval : klInfPlusUnit P m₀ < x := by
      rw [klInfPlusUnit_def, ← ENNReal.ofReal_lt_ofReal_iff hxpos,
        ENNReal.ofReal_toReal (InformationTheory.klInfGe_ne_top_of_lt_one hP hm₀_1)]
      exact hkl_lt
    linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hball hm₀_1 hm₀_dist)).1]
  · obtain ⟨δ, hδ, hball⟩ := hcont ε hε
    set m₁ := min ((mStar + 1) / 2) (mStar + δ / 2)
    have hm₁_gt : mStar < m₁ := lt_min (by linarith [hm.2]) (by linarith)
    have hm₁_1 : m₁ < 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith [hm.2])
    have hm₁_dist : dist m₁ mStar < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hm₁_gt)]
      linarith [min_le_right ((mStar + 1) / 2) (mStar + δ / 2)]
    have hval := le_klInfPlusUnit_of_klInfPlusUnitInv_lt hP hm₁_gt hm₁_1
    linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hball hm₁_1 hm₁_dist)).2]

/-- Attainment for `klInfPlusUnitInv` when `klInfPlusUnitInv P x ∈ (∫ x, x ∂P, 1)`. -/
theorem klInfPlusUnit_klInfPlusUnitInv_eq {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) {x : ℝ} (_hx : 0 ≤ x)
    (hm : klInfPlusUnitInv P x ∈ Set.Ioo (∫ y, y ∂P) 1) :
    klInfPlusUnit P (klInfPlusUnitInv P x) = x :=
  klInfPlusUnit_klInfPlusUnitInv_eq_of_mem_Ioo hP ⟨(integral_mem_Icc hP).1.trans_lt hm.1, hm.2⟩

/-- Attainment for `klInfMinusUnitInv`: if `klInfMinusUnitInv P x ∈ (0, 1)`, then
`klInfMinusUnit P (klInfMinusUnitInv P x) = x`. -/
theorem klInfMinusUnit_klInfMinusUnitInv_eq_of_mem_Ioo {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) {x : ℝ}
    (hm : klInfMinusUnitInv P x ∈ Set.Ioo (0 : ℝ) 1) :
    klInfMinusUnit P (klInfMinusUnitInv P x) = x := by
  have _ : IsProbabilityMeasure (P.map (fun t : ℝ ↦ 1 - t)) := isProb_map_one_sub P
  rw [klInfMinusUnitInv_eq_one_sub_klInfPlusUnitInv_map_one_sub] at hm ⊢
  rw [klInfMinusUnit_eq_klInfPlusUnit_map_one_sub, sub_sub_cancel]
  exact klInfPlusUnit_klInfPlusUnitInv_eq_of_mem_Ioo (ae_Icc_map_one_sub hP)
    ⟨by linarith [hm.2], by linarith [hm.1]⟩

/-- Attainment for `klInfMinusUnitInv` when `klInfMinusUnitInv P x ∈ (0, ∫ x, x ∂P)`. -/
theorem klInfMinusUnit_klInfMinusUnitInv_eq {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) {x : ℝ} (_hx : 0 ≤ x)
    (hm : klInfMinusUnitInv P x ∈ Set.Ioo (0 : ℝ) (∫ y, y ∂P)) :
    klInfMinusUnit P (klInfMinusUnitInv P x) = x :=
  klInfMinusUnit_klInfMinusUnitInv_eq_of_mem_Ioo hP ⟨hm.1, hm.2.trans_le (integral_mem_Icc hP).2⟩

end InverseAPI

/-! ### 2. Sign-Convention Dual Representation (`eq:klinf-dual`) -/

section DualObjective

/-- Paper's sign-convention dual objective `∫ x, log (1 + lam * (x - m)) ∂P` (`eq:klinf-dual`). -/
noncomputable def dualPayoffObj (P : Measure ℝ) (m lam : ℝ) : ℝ :=
  ∫ x, Real.log (1 + lam * (x - m)) ∂P

lemma dualPayoffObj_def (P : Measure ℝ) (m lam : ℝ) :
    dualPayoffObj P m lam = ∫ x, Real.log (1 + lam * (x - m)) ∂P := by rfl

@[simp]
lemma dualPayoffObj_zero (P : Measure ℝ) (m : ℝ) : dualPayoffObj P m 0 = 0 := by
  simp [dualPayoffObj_def]

lemma dualPayoffObj_neg (P : Measure ℝ) (m lam : ℝ) :
    dualPayoffObj P m (-lam) = InformationTheory.klDualObj P m lam := by
  rw [dualPayoffObj_def, InformationTheory.klDualObj_def]
  congr 1; ext x; ring_nf

lemma klDualObj_neg (P : Measure ℝ) (m lam : ℝ) :
    InformationTheory.klDualObj P m (-lam) = dualPayoffObj P m lam := by
  rw [← dualPayoffObj_neg, neg_neg]

lemma dualPayoffObj_map_one_sub (P : Measure ℝ) (m lam : ℝ) :
    dualPayoffObj (P.map (fun t : ℝ ↦ 1 - t)) (1 - m) (-lam) = dualPayoffObj P m lam := by
  rw [dualPayoffObj_def, dualPayoffObj_def, integral_map measurable_one_sub.aemeasurable
    (Measurable.aestronglyMeasurable (by fun_prop))]
  congr 1; ext x; ring_nf

lemma dualPayoffObj_le_klInfPlusUnit {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) {m lam : ℝ} (hm : m < 1)
    (hlam : lam ∈ Set.Ioc (-(1 - m)⁻¹) 0) :
    dualPayoffObj P m lam ≤ klInfPlusUnit P m := by
  rw [← klDualObj_neg, klInfPlusUnit_def]
  have hneg : -lam ∈ Set.Ico 0 (1 / (1 - m)) := by
    rw [one_div]; exact ⟨neg_nonneg.mpr hlam.2, neg_lt.mpr hlam.1⟩
  exact (ENNReal.ofReal_le_iff_le_toReal
    (InformationTheory.klInfGe_ne_top_of_lt_one hP hm)).mp
    (InformationTheory.ofReal_klDualObj_le_klInfGe hP hm hneg)

/-- For all `m < 1`, `klInfPlusUnit P m = InformationTheory.klDualSup P m`. -/
theorem klInfPlusUnit_eq_klDualSup {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) {m : ℝ} (hm : m < 1) :
    klInfPlusUnit P m = InformationTheory.klDualSup P m := by
  by_cases hμm : ∫ x, x ∂P < m
  · rw [klInfPlusUnit_def, InformationTheory.toReal_klInfGe_eq_klDualSup hP hμm hm]
  · push Not at hμm
    have hle : InformationTheory.klDualSup P m ≤ 0 := by
      have h1 := InformationTheory.ofReal_klDualSup_le_klInfGe hP hm
      rwa [InformationTheory.klInfGe_eq_zero_of_le_integral hP hμm, nonpos_iff_eq_zero,
        ENNReal.ofReal_eq_zero] at h1
    exact (klInfPlusUnit_eq_zero_of_le_integral hP hμm).trans
      (le_antisymm hle (InformationTheory.klDualSup_nonneg hP hm)).symm

/-- Paper's right-sided dual representation (`eq:klinf-dual`, `+` case) over `(-(1 - m)⁻¹, 0]`. -/
theorem klInfPlusUnit_eq_sSup_dualPayoff {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) {m : ℝ} (hm : m < 1) :
    klInfPlusUnit P m = sSup (dualPayoffObj P m '' Set.Ioc (-(1 - m)⁻¹) 0) := by
  rw [klInfPlusUnit_eq_klDualSup hP hm, InformationTheory.klDualSup_def]
  congr 1; ext y
  refine ⟨?_, ?_⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨-t, ⟨by rw [neg_lt_neg_iff, ← one_div]; exact ht.2, neg_nonpos.mpr ht.1⟩,
      dualPayoffObj_neg P m t⟩
  · rintro ⟨lam, hlam, rfl⟩
    refine ⟨-lam, ⟨neg_nonneg.mpr hlam.2, by rw [one_div]; exact neg_lt.mpr hlam.1⟩,
      klDualObj_neg P m lam⟩

/-- Paper's left-sided dual representation (`eq:klinf-dual`, `-` case) over `[0, m⁻¹)`. -/
theorem klInfMinusUnit_eq_sSup_dualPayoff {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) {m : ℝ} (hm : 0 < m) :
    klInfMinusUnit P m = sSup (dualPayoffObj P m '' Set.Ico 0 m⁻¹) := by
  have _ : IsProbabilityMeasure (P.map (fun t : ℝ ↦ 1 - t)) := isProb_map_one_sub P
  rw [klInfMinusUnit_eq_klInfPlusUnit_map_one_sub,
    klInfPlusUnit_eq_sSup_dualPayoff (ae_Icc_map_one_sub hP) (by linarith)]
  congr 1; ext y
  refine ⟨?_, ?_⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨-t, ⟨neg_nonneg.mpr ht.2,
      by rw [show 1 - (1 - m) = m by ring] at ht; linarith [ht.1]⟩, ?_⟩
    rw [← dualPayoffObj_map_one_sub P m (-t), neg_neg]
  · rintro ⟨lam, hlam, rfl⟩
    refine ⟨-lam, ⟨by rw [show 1 - (1 - m) = m by ring]; exact neg_lt_neg hlam.2,
      neg_nonpos.mpr hlam.1⟩, dualPayoffObj_map_one_sub P m lam⟩

end DualObjective

/-! ### 3. Dual Payoff Calculus and Interior Root Existence -/

section DualPayoffCalculus

lemma one_add_mul_sub_pos {m lam x : ℝ} (hm : m < 1)
    (hlam : lam ∈ Set.Ioc (-(1 - m)⁻¹) 0) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < 1 + lam * (x - m) := by
  have h1m : 0 < 1 - m := sub_pos.mpr hm
  have h1 := mul_lt_mul_of_pos_right hlam.1 h1m
  rw [neg_mul, inv_mul_cancel₀ h1m.ne'] at h1
  nlinarith [hlam.2, hx.2]

lemma integrable_dualPayoffObj {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) {m lam : ℝ} (hm : m < 1)
    (hlam : lam ∈ Set.Ioc (-(1 - m)⁻¹) 0) :
    Integrable (fun x : ℝ ↦ Real.log (1 + lam * (x - m))) P := by
  set c := 1 + lam * (1 - m)
  have hc : 0 < c := one_add_mul_sub_pos hm hlam ⟨zero_le_one, le_rfl⟩
  set M := 1 + |lam| * (|m| + 1)
  have hM : 0 < M := by positivity
  refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop))
    (max |Real.log c| |Real.log M|) ?_
  filter_upwards [hP] with x hx
  have hlo : c ≤ 1 + lam * (x - m) := by dsimp [c]; nlinarith [hlam.2, hx.2]
  have hprod : |lam * (x - m)| ≤ |lam| * (|m| + 1) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (sub_abs_le_abs_add_one hx) (abs_nonneg lam)
  have hhi : 1 + lam * (x - m) ≤ M := by linarith [(abs_le.mp hprod).2]
  have hl1 := Real.log_le_log hc hlo
  have hl2 := Real.log_le_log (lt_of_lt_of_le hc hlo) hhi
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [neg_abs_le (Real.log c), le_max_left |Real.log c| |Real.log M|],
    by linarith [le_abs_self (Real.log M), le_max_right |Real.log c| |Real.log M|]⟩

lemma integrable_inv_one_add {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) {m lam : ℝ} (hm : m < 1)
    (hlam : lam ∈ Set.Ioc (-(1 - m)⁻¹) 0) :
    Integrable (fun x : ℝ ↦ (1 + lam * (x - m))⁻¹) P := by
  have hlo : 0 < 1 + lam * (1 - m) := one_add_mul_sub_pos hm hlam ⟨zero_le_one, le_rfl⟩
  refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop))
    (1 + lam * (1 - m))⁻¹ ?_
  filter_upwards [hP] with x hx
  have h1 : 1 + lam * (1 - m) ≤ 1 + lam * (x - m) := by nlinarith [hlam.2, hx.2]
  have hp := lt_of_lt_of_le hlo h1
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
  exact (inv_le_inv₀ hp hlo).mpr h1

lemma hasDerivAt_dualPayoffObj {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) {m lam₀ : ℝ} (hm : m < 1)
    (hlam₀ : lam₀ ∈ Set.Ioo (-(1 - m)⁻¹) 0) :
    Integrable (fun x : ℝ ↦ (x - m) / (1 + lam₀ * (x - m))) P ∧
      HasDerivAt (dualPayoffObj P m) (∫ x, (x - m) / (1 + lam₀ * (x - m)) ∂P) lam₀ := by
  obtain ⟨a, ha1, ha2⟩ := exists_between hlam₀.1
  set b := lam₀ / 2
  have hb1 : lam₀ < b := by dsimp [b]; linarith [hlam₀.2]
  have hb0 : b ≤ 0 := by dsimp [b]; linarith [hlam₀.2]
  set c := 1 + a * (1 - m)
  have hc : 0 < c := one_add_mul_sub_pos hm ⟨ha1, ha2.le.trans hlam₀.2.le⟩ ⟨zero_le_one, le_rfl⟩
  have hlower : ∀ lam ∈ Set.Ioo a b, ∀ x ∈ Set.Icc (0 : ℝ) 1, c ≤ 1 + lam * (x - m) :=
    fun lam hlam x hx ↦ by
      dsimp [c]; nlinarith [hlam.1, hlam.2.trans_le hb0, hx.2, sub_pos.mpr hm]
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun lam x ↦ Real.log (1 + lam * (x - m)))
    (F' := fun lam x ↦ (x - m) / (1 + lam * (x - m)))
    (bound := fun _ ↦ (|m| + 1) / c) (Ioo_mem_nhds ha2 hb1)
    (Eventually.of_forall fun _ ↦ Measurable.aestronglyMeasurable (by fun_prop))
    (integrable_dualPayoffObj hP hm ⟨hlam₀.1, hlam₀.2.le⟩)
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_ (integrable_const _) ?_
  · filter_upwards [hP] with x hx lam hlam
    have hpos := lt_of_lt_of_le hc (hlower lam hlam x hx)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos]
    exact div_le_div₀ (by positivity) (sub_abs_le_abs_add_one hx) hc (hlower lam hlam x hx)
  · filter_upwards [hP] with x hx lam hlam
    have hpos := lt_of_lt_of_le hc (hlower lam hlam x hx)
    have hd : HasDerivAt (fun t ↦ 1 + t * (x - m)) (x - m) lam := by
      simpa using ((hasDerivAt_id lam).mul_const (x - m)).const_add (1 : ℝ)
    simpa [div_eq_mul_inv] using hd.log hpos.ne'

lemma mul_deriv_dualPayoffObj {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) {m lam : ℝ} (hm : m < 1)
    (hlam : lam ∈ Set.Ioo (-(1 - m)⁻¹) 0) :
    lam * ∫ x, (x - m) / (1 + lam * (x - m)) ∂P = 1 - ∫ x, (1 + lam * (x - m))⁻¹ ∂P := by
  have hae : (fun x ↦ lam * ((x - m) / (1 + lam * (x - m)))) =ᵐ[P]
      fun x ↦ 1 - (1 + lam * (x - m))⁻¹ := by
    filter_upwards [hP] with x hx
    have hp := (one_add_mul_sub_pos hm ⟨hlam.1, hlam.2.le⟩ hx).ne'
    field_simp [hp]; ring
  rw [← integral_const_mul, integral_congr_ae hae,
    integral_sub (integrable_const 1) (integrable_inv_one_add hP hm ⟨hlam.1, hlam.2.le⟩),
    integral_const, probReal_univ, smul_eq_mul, mul_one]

private lemma div_sub_one_eq_inv_diff {lam₁ lam₂ d : ℝ} (hd : 1 + lam₂ * d ≠ 0) (hl : lam₂ ≠ 0) :
    (1 + lam₁ * d) / (1 + lam₂ * d) - 1 =
      (lam₁ - lam₂) / lam₂ * (1 - (1 + lam₂ * d)⁻¹) := by
  have h1 : 1 - (1 + lam₂ * d)⁻¹ = lam₂ * d / (1 + lam₂ * d) := by
    rw [eq_div_iff hd, sub_mul, one_mul, inv_mul_cancel₀ hd]; ring
  have h2 : (1 + lam₁ * d) / (1 + lam₂ * d) - 1 = (lam₁ - lam₂) * d / (1 + lam₂ * d) := by
    rw [sub_eq_iff_eq_add, div_eq_iff hd, add_mul, one_mul, div_mul_cancel₀ _ hd]; ring
  rw [h1, h2]; field_simp [hl]

lemma dualPayoffObj_sub_le_mul {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) {m lam₁ lam₂ : ℝ} (hm : m < 1)
    (h1 : lam₁ ∈ Set.Ioc (-(1 - m)⁻¹) 0) (h2 : lam₂ ∈ Set.Ioo (-(1 - m)⁻¹) 0) :
    dualPayoffObj P m lam₁ - dualPayoffObj P m lam₂ ≤
      (lam₁ - lam₂) / lam₂ * (1 - ∫ x, (1 + lam₂ * (x - m))⁻¹ ∂P) := by
  have hi1 := integrable_dualPayoffObj hP hm h1
  have hi2 := integrable_dualPayoffObj hP hm ⟨h2.1, h2.2.le⟩
  have hinv := integrable_inv_one_add hP hm ⟨h2.1, h2.2.le⟩
  have hlhs :
      Integrable (fun x ↦ Real.log (1 + lam₁ * (x - m)) - Real.log (1 + lam₂ * (x - m))) P :=
    hi1.sub hi2
  have hrhs : Integrable (fun x ↦ (lam₁ - lam₂) / lam₂ * (1 - (1 + lam₂ * (x - m))⁻¹)) P :=
    ((integrable_const 1).sub hinv).const_mul _
  have hae : (fun x ↦ Real.log (1 + lam₁ * (x - m)) - Real.log (1 + lam₂ * (x - m))) ≤ᵐ[P]
      fun x ↦ (lam₁ - lam₂) / lam₂ * (1 - (1 + lam₂ * (x - m))⁻¹) := by
    filter_upwards [hP] with x hx
    have hu := one_add_mul_sub_pos hm h1 hx
    have hv := one_add_mul_sub_pos hm ⟨h2.1, h2.2.le⟩ hx
    have hlog := Real.log_le_sub_one_of_pos (div_pos hu hv)
    rw [Real.log_div hu.ne' hv.ne', div_sub_one_eq_inv_diff hv.ne' h2.2.ne] at hlog
    exact hlog
  have hle := integral_mono_ae hlhs hrhs hae
  rw [integral_sub hi1 hi2, ← dualPayoffObj_def, ← dualPayoffObj_def, integral_const_mul,
    integral_sub (integrable_const 1) hinv, integral_const, probReal_univ, smul_eq_mul,
    mul_one] at hle
  exact hle

lemma eq_of_dualPayoffObj_eq_of_root {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) {m lam₁ lam₂ : ℝ} (hμm : ∫ x, x ∂P < m) (hm : m < 1)
    (h1 : lam₁ ∈ Set.Ioc (-(1 - m)⁻¹) 0) (h2 : lam₂ ∈ Set.Ioo (-(1 - m)⁻¹) 0)
    (hroot : ∫ x, (1 + lam₂ * (x - m))⁻¹ ∂P = 1)
    (heq : dualPayoffObj P m lam₁ = dualPayoffObj P m lam₂) : lam₁ = lam₂ := by
  by_contra hne
  have hi1 := integrable_dualPayoffObj hP hm h1
  have hi2 := integrable_dualPayoffObj hP hm ⟨h2.1, h2.2.le⟩
  have hinv := integrable_inv_one_add hP hm ⟨h2.1, h2.2.le⟩
  have hlhs :
      Integrable (fun x ↦ Real.log (1 + lam₁ * (x - m)) - Real.log (1 + lam₂ * (x - m))) P :=
    hi1.sub hi2
  have hrhs : Integrable (fun x ↦ (lam₁ - lam₂) / lam₂ * (1 - (1 + lam₂ * (x - m))⁻¹)) P :=
    ((integrable_const 1).sub hinv).const_mul _
  have hae : (fun x ↦ Real.log (1 + lam₁ * (x - m)) - Real.log (1 + lam₂ * (x - m))) ≤ᵐ[P]
      fun x ↦ (lam₁ - lam₂) / lam₂ * (1 - (1 + lam₂ * (x - m))⁻¹) := by
    filter_upwards [hP] with x hx
    have hu := one_add_mul_sub_pos hm h1 hx
    have hv := one_add_mul_sub_pos hm ⟨h2.1, h2.2.le⟩ hx
    have hlog := Real.log_le_sub_one_of_pos (div_pos hu hv)
    rw [Real.log_div hu.ne' hv.ne', div_sub_one_eq_inv_diff hv.ne' h2.2.ne] at hlog
    exact hlog
  have hint_eq : ∫ x, (Real.log (1 + lam₁ * (x - m)) - Real.log (1 + lam₂ * (x - m))) ∂P =
      ∫ x, (lam₁ - lam₂) / lam₂ * (1 - (1 + lam₂ * (x - m))⁻¹) ∂P := by
    rw [integral_sub hi1 hi2, ← dualPayoffObj_def, ← dualPayoffObj_def, heq, sub_self,
      integral_const_mul, integral_sub (integrable_const 1) hinv, integral_const,
      probReal_univ, smul_eq_mul, mul_one, hroot, sub_self, mul_zero]
  have hae_eq := (integral_eq_iff_of_ae_le hlhs hrhs hae).mp hint_eq
  have hxeq : ∀ᵐ x ∂P, x = m := by
    filter_upwards [hP, hae_eq] with x hx hxe
    have hu := one_add_mul_sub_pos hm h1 hx
    have hv := one_add_mul_sub_pos hm ⟨h2.1, h2.2.le⟩ hx
    have hdiv1 : (1 + lam₁ * (x - m)) / (1 + lam₂ * (x - m)) = 1 := by
      by_contra hdiv_ne
      have hlt := Real.log_lt_sub_one_of_pos (div_pos hu hv) hdiv_ne
      rw [Real.log_div hu.ne' hv.ne', div_sub_one_eq_inv_diff hv.ne' h2.2.ne] at hlt
      linarith
    have hzero : (lam₁ - lam₂) * (x - m) = 0 := by
      have := (div_eq_one_iff_eq hv.ne').mp hdiv1; linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne))
  have hmean : ∫ x, x ∂P = m := (integral_congr_ae hxeq).trans (by simp)
  linarith

lemma dualPayoffObj_eq_klInfPlusUnit_of_root {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) {m lamStar : ℝ} (hm : m < 1)
    (hlam : lamStar ∈ Set.Ioo (-(1 - m)⁻¹) 0)
    (hroot : ∫ x, (1 + lamStar * (x - m))⁻¹ ∂P = 1) :
    dualPayoffObj P m lamStar = klInfPlusUnit P m := by
  refine le_antisymm (dualPayoffObj_le_klInfPlusUnit hP hm ⟨hlam.1, hlam.2.le⟩) ?_
  rw [klInfPlusUnit_eq_sSup_dualPayoff hP hm]
  refine csSup_le ⟨0, 0, ⟨by rw [neg_lt_zero, inv_pos]; linarith, le_rfl⟩,
    dualPayoffObj_zero P m⟩ ?_
  rintro _ ⟨lam, hlam_mem, rfl⟩
  have hsub := dualPayoffObj_sub_le_mul hP hm hlam_mem hlam
  rw [hroot, sub_self, mul_zero] at hsub
  linarith

private lemma exists_small_lam_inv_lt_one {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) {m η : ℝ} (hμm : ∫ x, x ∂P < m) (hm : m < 1)
    (hη : 0 < η) (hη1 : η ≤ 1 / 2) :
    ∃ lam ∈ Set.Ioo (-η) 0, ∫ x, (1 + lam * (x - m))⁻¹ ∂P < 1 := by
  set t := min (η / 2) ((m - ∫ x, x ∂P) / 4)
  have ht_pos : 0 < t := lt_min (by positivity) (by linarith)
  have h1m : 0 < 1 - m := sub_pos.mpr hm
  have ht_le_half : t ≤ 1 / (2 * (1 - m)) := by
    have h1 : t ≤ 1 / 4 := (min_le_left _ _).trans (by linarith)
    have h2 : (1 : ℝ) / 4 ≤ 1 / (2 * (1 - m)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith [(integral_mem_Icc hP).1]
    exact h1.trans h2
  have ht_lt_inv : t < (1 - m)⁻¹ :=
    ht_le_half.trans_lt (by rw [one_div, inv_lt_inv₀ (by positivity) h1m]; linarith)
  refine ⟨-t, ⟨by linarith [min_le_left (η / 2) ((m - ∫ x, x ∂P) / 4)], by linarith⟩, ?_⟩
  have hlam_mem : -t ∈ Set.Ioc (-(1 - m)⁻¹) 0 := ⟨by linarith, by linarith⟩
  have hpoint : ∀ᵐ x ∂P, (1 + (-t) * (x - m))⁻¹ ≤ 1 + t * (x - m) + 2 * t ^ 2 := by
    filter_upwards [hP] with x hx
    have htm : t * (1 - m) ≤ 1 / 2 := by
      have : (1 / (2 * (1 - m))) * (1 - m) = 1 / 2 := by field_simp [h1m.ne']
      nlinarith [mul_le_mul_of_nonneg_right ht_le_half h1m.le]
    have hlow : (1 : ℝ) / 2 ≤ 1 + (-t) * (x - m) := by nlinarith [hx.2]
    have hpos : 0 < 1 + (-t) * (x - m) := by linarith
    have hxm := sub_abs_le_one hx ⟨(integral_mem_Icc hP).1.trans hμm.le, hm.le⟩
    have hsq : (x - m) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (x - m)]
    rw [inv_one_add_eq hpos.ne']
    have hdiv : ((-t) * (x - m)) ^ 2 / (1 + (-t) * (x - m)) ≤ 2 * t ^ 2 := by
      rw [div_le_iff₀ hpos, mul_pow, neg_sq]; nlinarith [hsq, hlow, sq_nonneg t]
    linarith
  obtain ⟨haff_int, haff_val⟩ := integral_affine_add_sq hP m t 0
  simp only [zero_mul, add_zero] at haff_int haff_val
  have hrhs_int : Integrable (fun x ↦ 1 + t * (x - m) + 2 * t ^ 2) P :=
    haff_int.add (integrable_const (2 * t ^ 2))
  have hint_le := integral_mono_ae (integrable_inv_one_add hP hm hlam_mem) hrhs_int hpoint
  rw [integral_add haff_int (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
    one_mul, haff_val] at hint_le
  nlinarith [min_le_right (η / 2) ((m - ∫ x, x ∂P) / 4)]

private lemma continuousOn_integral_inv {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) {m : ℝ} (hm : m < 1) :
    ContinuousOn (fun lam : ℝ ↦ ∫ x, (1 + lam * (x - m))⁻¹ ∂P) (Set.Ioc (-(1 - m)⁻¹) 0) := by
  intro lam₀ hlam₀
  have h1m : 0 < 1 - m := sub_pos.mpr hm
  obtain ⟨r, hr_gt, hr_lt⟩ := exists_between hlam₀.1
  have hr_pos : 0 < 1 + r * (1 - m) :=
    one_add_mul_sub_pos hm ⟨hr_gt, hr_lt.le.trans hlam₀.2⟩ ⟨zero_le_one, le_rfl⟩
  have hnhds : Set.Ioc r 0 ∈ 𝓝[Set.Ioc (-(1 - m)⁻¹) 0] lam₀ :=
    mem_nhdsWithin.mpr ⟨Set.Ioi r, isOpen_Ioi, hr_lt, fun _ ht ↦ ⟨ht.1, ht.2.2⟩⟩
  refine continuousWithinAt_of_dominated (bound := fun _ ↦ (1 + r * (1 - m))⁻¹)
    (eventually_of_mem hnhds fun _ _ ↦ Measurable.aestronglyMeasurable (by fun_prop))
    (eventually_of_mem hnhds fun lam hlam ↦ hP.mono fun x hx ↦ ?_) (integrable_const _) ?_
  · have h1 : 1 + r * (1 - m) ≤ 1 + lam * (x - m) := by nlinarith [hlam.1, hlam.2, hx.2]
    have hpos := lt_of_lt_of_le hr_pos h1
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    exact (inv_le_inv₀ hpos hr_pos).mpr h1
  · filter_upwards [hP] with x hx
    exact ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).inv₀
      (one_add_mul_sub_pos hm hlam₀ hx).ne').continuousWithinAt

lemma exists_root_of_inv_gt_one {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) {m lam₁ : ℝ} (hμm : ∫ x, x ∂P < m) (hm : m < 1)
    (hlam₁ : lam₁ ∈ Set.Ioo (-(1 - m)⁻¹) 0) (hgt₁ : 1 < ∫ x, (1 + lam₁ * (x - m))⁻¹ ∂P) :
    ∃ lamStar ∈ Set.Ioo lam₁ 0, ∫ x, (1 + lamStar * (x - m))⁻¹ ∂P = 1 := by
  obtain ⟨lam₀, hlam₀, hlt₀⟩ := exists_small_lam_inv_lt_one hP hμm hm
    (lt_min (neg_pos.mpr hlam₁.2) (by norm_num)) (min_le_right _ _)
  have hlam₁_lt_lam₀ : lam₁ < lam₀ := by linarith [hlam₀.1, min_le_left (-lam₁) (1 / 2)]
  obtain ⟨lamStar, hmem, heq⟩ := intermediate_value_Icc' hlam₁_lt_lam₀.le
    ((continuousOn_integral_inv hP hm).mono fun t ht ↦
      ⟨hlam₁.1.trans_le ht.1, ht.2.trans hlam₀.2.le⟩) ⟨hlt₀.le, hgt₁.le⟩
  exact ⟨lamStar, ⟨lt_of_le_of_ne hmem.1 fun h ↦ by linarith [h ▸ heq],
    hmem.2.trans_lt hlam₀.2⟩, heq⟩

end DualPayoffCalculus

end Papers.arxiv_2310_01547
