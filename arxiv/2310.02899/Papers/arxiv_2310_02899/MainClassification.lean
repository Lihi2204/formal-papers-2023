module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kalle Koskinen, "Infinite volume Gibbs
   states of the generalized mean-field orthoplicial model", arXiv:2310.02899 (v2),
   https://arxiv.org/abs/2310.02899v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Support
public import Papers.arxiv_2310_02899.Defs
public import Papers.arxiv_2310_02899.FreeEnergyBasic
public import Papers.arxiv_2310_02899.FreeEnergyLegendre
public import Papers.arxiv_2310_02899.MixtureWeakFull
public import Papers.arxiv_2310_02899.TiltingTaylor

import PaperLib.Probability.Exchangeability.ProductKernel
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Measure.Portmanteau
import Papers.arxiv_2310_02899.CurieWeissExamples
import Papers.arxiv_2310_02899.FundamentalInequality
import Papers.arxiv_2310_02899.HalfConstrainedAndFullLDP
import Papers.arxiv_2310_02899.KLAndWeakEquiv
import Papers.arxiv_2310_02899.LDPConcentration
import Papers.arxiv_2310_02899.LorentzianEntropy
import Papers.arxiv_2310_02899.MicrocanonicalKernel
import Papers.arxiv_2310_02899.SimplexBasic

/-!
# Classification of Infinite-Volume Gibbs States (`arXiv:2310.02899v2`)

Connects the mixture convergence theorems (`MixtureWeakFull`, `LDPConcentration`,
`HalfConstrainedAndFullLDP`) with the locally uniform convergence of microcanonical expectations
(`FundamentalInequality`) via generalized dominated convergence (`KLAndWeakEquiv`) to prove the
main infinite-volume Gibbs state classification theorems of `arXiv:2310.02899v2` under standard
Lean axioms:

- `thm:partial limiting point` (`main.tex:449-453`, `1375-1377`):
  `limitingStates_gibbsMeasure_subset`
- `thm:single point` (`main.tex:459-467`): `locallyWeaklyConverges_gibbsMeasure_of_unique_max`
- `ex:CW non-vanishing` (`main.tex:470-483`): `locallyWeaklyConverges_cwExternalField`
- `thm:double point` (`main.tex:494-502`): `locallyWeaklyConverges_gibbsMeasure_of_even_double_max`
- `ex:CW vanishing` (`main.tex:505-518`): `locallyWeaklyConverges_cwZeroField_of_le`,
  `locallyWeaklyConverges_cwZeroField_of_gt`
- `thm:limiting state full` (`main.tex:645-652`, repaired with `^(1 / (2 * k_∞))`):
  `locallyWeaklyConverges_gibbsMeasure_full`, together with its unconditional non-degenerate
  witness `nonvacuity_limiting_state_full`.

## Source correspondence

Read against `main.tex` (`arXiv:2310.02899v2`):

- `thm:partial limiting point` (`main.tex:449-453`, `1375-1377`):
  `limitingStates_gibbsMeasure_subset`.
- `thm:single point` (`main.tex:459-467`): `locallyWeaklyConverges_gibbsMeasure_of_unique_max`.
- `ex:CW non-vanishing` (`main.tex:470-483`): `locallyWeaklyConverges_cwExternalField`.
- `thm:double point` (`main.tex:494-502`): `locallyWeaklyConverges_gibbsMeasure_of_even_double_max`.
- `ex:CW vanishing` (`main.tex:505-518`): `locallyWeaklyConverges_cwZeroField_of_le`,
  `locallyWeaklyConverges_cwZeroField_of_gt`.
- `thm:limiting state full` (`main.tex:645-652`): `locallyWeaklyConverges_gibbsMeasure_full`,
  `nonvacuity_limiting_state_full`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ContDiff ENNReal NNReal

namespace Papers.arxiv_2310_02899

/-! ### Grand-Canonical Kernel Measurability and Generalized Convergence Bridge -/

section KernelAndBridge

private lemma measurable_grandCanonicalSingle_opt :
    Measurable (fun m : ℝ ↦
      if m ∈ Ioo (-1 : ℝ) 1 then grandCanonicalSingle (betaOpt m 1) (muOpt m 1)
      else Measure.dirac 0) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have hsq : Measurable (fun m : ℝ ↦ Real.sqrt (1 ^ 2 - m ^ 2)) :=
    (measurable_const.sub (measurable_id.pow_const 2)).sqrt
  have hbeta : Measurable (fun m : ℝ ↦ betaOpt m 1) := by
    simp_rw [betaOpt_apply]
    exact measurable_id.neg.div (hsq.mul (measurable_const.add hsq))
  have hmu : Measurable (fun m : ℝ ↦ muOpt m 1) := by
    simp_rw [muOpt_apply]; exact hsq.inv
  have hZ : Measurable (fun m : ℝ ↦ grandCanonicalZ (betaOpt m 1) (muOpt m 1)) := by
    simp_rw [grandCanonicalZ_apply]
    exact (hmu.add hbeta).inv.add (hmu.sub hbeta).inv
  have hd_m : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal
      (Real.exp (-betaOpt p.1 1 * p.2 - muOpt p.1 1 * |p.2|) /
        grandCanonicalZ (betaOpt p.1 1) (muOpt p.1 1))) :=
    ENNReal.measurable_ofReal.comp
      (((((hbeta.comp measurable_fst).neg.mul measurable_snd).sub
        ((hmu.comp measurable_fst).mul (continuous_abs.measurable.comp measurable_snd))).exp).div
        (hZ.comp measurable_fst))
  have hint_m : Measurable (fun m : ℝ ↦
      ∫⁻ φ, s.indicator (fun φ ↦ ENNReal.ofReal
        (Real.exp (-betaOpt m 1 * φ - muOpt m 1 * |φ|) /
          grandCanonicalZ (betaOpt m 1) (muOpt m 1))) φ) :=
    (hd_m.indicator (hs.preimage measurable_snd)).lintegral_prod_right'
  have heq : (fun m : ℝ ↦
      (if m ∈ Ioo (-1 : ℝ) 1 then grandCanonicalSingle (betaOpt m 1) (muOpt m 1)
       else Measure.dirac 0) s) = fun m ↦
      if m ∈ Ioo (-1 : ℝ) 1 then
        ∫⁻ φ, s.indicator (fun φ ↦ ENNReal.ofReal
          (Real.exp (-betaOpt m 1 * φ - muOpt m 1 * |φ|) /
            grandCanonicalZ (betaOpt m 1) (muOpt m 1))) φ
      else Measure.dirac 0 s := by
    funext m; split_ifs with hm
    · have hbm := mem_domainA_betaOpt_muOpt (mem_domainA_iff.mpr ⟨zero_lt_one, abs_lt.mpr hm⟩)
      rw [grandCanonicalSingle_apply, withDensity_apply _ hs, ← lintegral_indicator hs]
      refine lintegral_congr_ae (Eventually.of_forall fun φ ↦ ?_)
      by_cases hφ : φ ∈ s
      · simp only [Set.indicator_of_mem hφ, grandCanonicalDensity_of_mem hbm]
      · simp [hφ]
    · rfl
  rw [heq]
  exact hint_m.ite measurableSet_Ioo measurable_const

/-- Totalized measurable grand-canonical infinite-volume Markov kernel
`m ↦ grandCanonicalInf (betaOpt m 1) (muOpt m 1)` on `(-1, 1)` (padded with `dirac 0` outside). -/
noncomputable def grandCanonicalInfKernel (m : ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦
    if m ∈ Ioo (-1 : ℝ) 1 then grandCanonicalSingle (betaOpt m 1) (muOpt m 1) else Measure.dirac 0

theorem grandCanonicalInfKernel_def (m : ℝ) :
    grandCanonicalInfKernel m = Measure.infinitePi fun _ : ℕ ↦
      if m ∈ Ioo (-1 : ℝ) 1 then grandCanonicalSingle (betaOpt m 1) (muOpt m 1)
      else Measure.dirac 0 := by rfl

theorem grandCanonicalInfKernel_of_mem {m : ℝ} (hm : m ∈ Ioo (-1 : ℝ) 1) :
    grandCanonicalInfKernel m = grandCanonicalInf (betaOpt m 1) (muOpt m 1) := by
  rw [grandCanonicalInfKernel_def, grandCanonicalInf_apply]
  simp [hm]

theorem measurable_grandCanonicalInfKernel : Measurable grandCanonicalInfKernel := by
  have hprob : ∀ m : ℝ, IsProbabilityMeasure
      (if m ∈ Ioo (-1 : ℝ) 1 then grandCanonicalSingle (betaOpt m 1) (muOpt m 1)
       else Measure.dirac 0) := fun m ↦ by
    split_ifs with hm
    · exact isProbabilityMeasure_grandCanonicalSingle
        (mem_domainA_betaOpt_muOpt (mem_domainA_iff.mpr ⟨zero_lt_one, abs_lt.mpr hm⟩))
    · infer_instance
  exact ProbabilityTheory.measurable_infinitePi_of_measurable_coe ℕ
    (fun s hs ↦ (Measure.measurable_coe hs).comp measurable_grandCanonicalSingle_opt)

theorem isProbabilityMeasure_grandCanonicalInfKernel (m : ℝ) :
    IsProbabilityMeasure (grandCanonicalInfKernel m) := by
  by_cases hm : m ∈ Ioo (-1 : ℝ) 1
  · rw [grandCanonicalInfKernel_of_mem hm]
    exact isProbabilityMeasure_grandCanonicalInf
      (mem_domainA_betaOpt_muOpt (mem_domainA_iff.mpr ⟨zero_lt_one, abs_lt.mpr hm⟩))
  · rw [grandCanonicalInfKernel_def]
    simp only [hm, ↓reduceIte]
    infer_instance

private lemma isProbabilityMeasure_bind_grandCanonicalInfKernel (κ : Measure ℝ)
    [IsProbabilityMeasure κ] :
    IsProbabilityMeasure (κ.bind grandCanonicalInfKernel) := ⟨by
  rw [Measure.bind_apply MeasurableSet.univ measurable_grandCanonicalInfKernel.aemeasurable]
  have h1 : ∀ m, grandCanonicalInfKernel m Set.univ = 1 := fun m ↦
    (isProbabilityMeasure_grandCanonicalInfKernel m).measure_univ
  simp [h1]⟩

private lemma integral_bind_of_bounded {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Measure α) [IsProbabilityMeasure κ] (ν : α → Measure β) (hν_m : Measurable ν)
    [∀ a, IsProbabilityMeasure (ν a)] {f : β → ℝ} (hf_m : Measurable f)
    (hf_b : ∃ M : ℝ, ∀ x, |f x| ≤ M) :
    ∫ x, f x ∂(κ.bind ν) = ∫ a, (∫ x, f x ∂(ν a)) ∂κ := by
  rcases hf_b with ⟨M, hM⟩
  let M' : ℝ := max M 0
  have hM' : ∀ x, |f x| ≤ M' := fun x ↦ (hM x).trans (le_max_left M 0)
  have _ : IsProbabilityMeasure (κ.bind ν) := ⟨by
    rw [Measure.bind_apply MeasurableSet.univ hν_m.aemeasurable]
    simp [fun a ↦ (inferInstance : IsProbabilityMeasure (ν a)).measure_univ]⟩
  have hpart : ∀ (s : ℝ), |s| = 1 →
      Integrable (fun a : α ↦ (∫⁻ x, ENNReal.ofReal (s * f x) ∂(ν a)).toReal) κ ∧
      (∫⁻ x, ENNReal.ofReal (s * f x) ∂(κ.bind ν)).toReal =
        ∫ a, (∫⁻ x, ENNReal.ofReal (s * f x) ∂(ν a)).toReal ∂κ := fun s hs ↦ by
    have hsf_m : Measurable (fun x ↦ ENNReal.ofReal (s * f x)) :=
      ENNReal.measurable_ofReal.comp (measurable_const.mul hf_m)
    have hbd_m : ∀ a, ∫⁻ x, ENNReal.ofReal (s * f x) ∂(ν a) ≤ ENNReal.ofReal M' := fun a ↦
      calc ∫⁻ x, ENNReal.ofReal (s * f x) ∂(ν a)
          ≤ ∫⁻ _, ENNReal.ofReal M' ∂(ν a) :=
            lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (by
              calc s * f x ≤ |s * f x| := le_abs_self _
                _ = |f x| := by rw [abs_mul, hs, one_mul]
                _ ≤ M' := hM' x)
        _ = ENNReal.ofReal M' := by simp
    have hmeas_int : Measurable (fun a : α ↦ (∫⁻ x, ENNReal.ofReal (s * f x) ∂(ν a)).toReal) :=
      ENNReal.measurable_toReal.comp ((Measure.measurable_lintegral hsf_m).comp hν_m)
    have hint : Integrable (fun a : α ↦ (∫⁻ x, ENNReal.ofReal (s * f x) ∂(ν a)).toReal) κ :=
      Integrable.of_bound hmeas_int.aestronglyMeasurable M' (Eventually.of_forall fun a ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbd_m a)).trans_eq
          (ENNReal.toReal_ofReal (le_max_right M 0)))
    refine ⟨hint, ?_⟩
    rw [Measure.lintegral_bind hν_m.aemeasurable hsf_m.aemeasurable,
      integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) hint.1]
    congr 1
    exact lintegral_congr_ae (Eventually.of_forall fun a ↦
      (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hbd_m a))).symm)
  obtain ⟨hpos_int, hpos_eq⟩ := hpart 1 (by simp)
  obtain ⟨hneg_int, hneg_eq⟩ := hpart (-1) (by simp)
  simp_rw [one_mul] at hpos_int hpos_eq
  simp_rw [neg_one_mul] at hneg_int hneg_eq
  have hf_int_B : Integrable f (κ.bind ν) :=
    Integrable.of_bound hf_m.aestronglyMeasurable M'
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hM' x)
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf_int_B, hpos_eq, hneg_eq,
    ← integral_sub hpos_int hneg_int]
  refine integral_congr_ae (Eventually.of_forall fun a ↦ ?_)
  have hf_int_a : Integrable f (ν a) :=
    Integrable.of_bound hf_m.aestronglyMeasurable M'
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hM' x)
  exact (integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf_int_a).symm

private lemma projNat_eq_restrict (I : Finset ℕ) : projNat I = I.restrict :=
  funext fun _ ↦ funext fun _ ↦ projNat_apply I _ _

private lemma eq_of_forall_projNat_integral_eq_measure {μ₁ μ₂ : Measure (ℕ → ℝ)}
    [hμ₁ : IsProbabilityMeasure μ₁] [hμ₂ : IsProbabilityMeasure μ₂]
    (heq : ∀ (I : Finset ℕ) (f : (I → ℝ) →ᵇ ℝ),
      ∫ x, f (projNat I x) ∂μ₁ = ∫ x, f (projNat I x) ∂μ₂) :
    μ₁ = μ₂ := by
  have hmap : ∀ I : Finset ℕ, μ₁.map I.restrict = μ₂.map I.restrict := fun I ↦ by
    let P₁ : ProbabilityMeasure (I → ℝ) :=
      ⟨μ₁.map I.restrict, (Measure.isProbabilityMeasure_map_iff
        (Finset.measurable_restrict I).aemeasurable).mpr hμ₁⟩
    let P₂ : ProbabilityMeasure (I → ℝ) :=
      ⟨μ₂.map I.restrict, (Measure.isProbabilityMeasure_map_iff
        (Finset.measurable_restrict I).aemeasurable).mpr hμ₂⟩
    have hP : P₁ = P₂ := by
      have hconst : Tendsto (fun _ : ℕ ↦ P₁) atTop (𝓝 P₂) := by
        rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
        intro f
        have hrew : ∀ P : Measure (ℕ → ℝ),
            ∫ y, f y ∂(P.map I.restrict) = ∫ x, f (projNat I x) ∂P := fun P ↦ by
          rw [integral_map (Finset.measurable_restrict I).aemeasurable
            f.continuous.aestronglyMeasurable, ← projNat_eq_restrict]
        change Tendsto (fun _ : ℕ ↦ ∫ y, f y ∂(μ₁.map I.restrict)) atTop
          (𝓝 (∫ y, f y ∂(μ₂.map I.restrict)))
        rw [hrew μ₁, hrew μ₂, heq I f]
        exact tendsto_const_nhds
      exact tendsto_nhds_unique tendsto_const_nhds hconst
    exact congrArg (fun P : ProbabilityMeasure (I → ℝ) ↦ (P : Measure (I → ℝ))) hP
  have _ : ∀ I : Finset ℕ, IsFiniteMeasure (μ₂.map I.restrict) :=
    fun I ↦ Measure.isFiniteMeasure_map μ₂ I.restrict
  exact IsProjectiveLimit.unique (P := fun I : Finset ℕ ↦ μ₂.map I.restrict) hmap fun _ ↦ rfl

private lemma exists_compact_continuity_superset {κ : ProbabilityMeasure ℝ} {S : Set ℝ}
    (hS_comp : IsCompact S) (hS_ne : S.Nonempty) (hS_sub : S ⊆ Ioo (-1 : ℝ) 1)
    (hκ_supp : (κ : Measure ℝ) Sᶜ = 0) :
    ∃ K : Set ℝ, IsCompact K ∧ K ⊆ Ioo (-1 : ℝ) 1 ∧
      (κ : Measure ℝ) (frontier K) = 0 ∧ (κ : Measure ℝ) Kᶜ = 0 := by
  let a : ℝ := sInf S
  let b : ℝ := sSup S
  have ha_mem : a ∈ S := hS_comp.isClosed.csInf_mem hS_ne hS_comp.bddBelow
  have hb_mem : b ∈ S := hS_comp.isClosed.csSup_mem hS_ne hS_comp.bddAbove
  have hab : a ≤ b := csInf_le hS_comp.bddBelow hb_mem
  have ha_ioo : a ∈ Ioo (-1 : ℝ) 1 := hS_sub ha_mem
  have hb_ioo : b ∈ Ioo (-1 : ℝ) 1 := hS_sub hb_mem
  let δ : ℝ := min ((a + 1) / 2) ((1 - b) / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith [ha_ioo.1]) (by linarith [hb_ioo.2])
  refine ⟨Icc (a - δ) (b + δ), isCompact_Icc, fun x hx ↦ ?_, ?_, ?_⟩
  · have hδ1 : δ ≤ (a + 1) / 2 := min_le_left _ _
    have hδ2 : δ ≤ (1 - b) / 2 := min_le_right _ _
    exact ⟨by linarith [hx.1, ha_ioo.1], by linarith [hx.2, hb_ioo.2]⟩
  · have hfr : frontier (Icc (a - δ) (b + δ)) ⊆ Sᶜ := by
      rw [frontier_Icc (by linarith : a - δ ≤ b + δ)]
      intro x hx
      rcases hx with rfl | rfl
      · intro hmem; linarith [csInf_le hS_comp.bddBelow hmem]
      · intro hmem; linarith [le_csSup hS_comp.bddAbove hmem]
    exact measure_mono_null hfr hκ_supp
  · have hSK : S ⊆ Icc (a - δ) (b + δ) := fun x hx ↦
      ⟨by linarith [csInf_le hS_comp.bddBelow hx], by linarith [le_csSup hS_comp.bddAbove hx]⟩
    exact measure_mono_null (compl_subset_compl.mpr hSK) hκ_supp

private lemma tendsto_integral_gibbsMeasure_subseq {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) {ns : ℕ → ℕ} (hns : StrictMono ns)
    {κ : ProbabilityMeasure ℝ}
    (hκ : Tendsto (fun k ↦ gibbsMixtureProbMeasure g hg (ns k)) atTop (𝓝 κ))
    {K : Set ℝ} (hK : IsCompact K) (hK_sub : K ⊆ Ioo (-1 : ℝ) 1)
    (hK_front : (κ : Measure ℝ) (frontier K) = 0) (hK_supp : (κ : Measure ℝ) Kᶜ = 0)
    (I : Finset ℕ) (f : (I → ℝ) →ᵇ ℝ) :
    Tendsto (fun k ↦ ∫ ϕ, f (projNat I (spinZeroPad (ns k) ϕ)) ∂(gibbsMeasure (ns k) g))
      atTop (𝓝 (∫ x, f (projNat I x) ∂((κ : Measure ℝ).bind grandCanonicalInfKernel))) := by
  let f_n : ℕ → ℝ → ℝ := fun n m ↦
    ∫ ϕ, f (projNat I (spinZeroPad n ϕ)) ∂(microProb n m 1)
  let f_inf : ℝ → ℝ := fun m ↦
    ∫ x, f (projNat I x) ∂(grandCanonicalInf (betaOpt m 1) (muOpt m 1))
  let f_kern : ℝ → ℝ := fun m ↦
    ∫ x, f (projNat I x) ∂(grandCanonicalInfKernel m)
  have hf_bdd : ∃ M : ℝ, ∀ k m, |f_n (ns k) m| ≤ M := ⟨‖f‖, fun k m ↦ by
    dsimp only [f_n]
    by_cases hm : 0 < (1 : ℝ) ∧ |m| ≤ 1 ∧ (2 ≤ ns k ∨ (1 ≤ ns k ∧ |m| = 1))
    · have _ := isProbabilityMeasure_microProb (n := ns k) (m := m) (ρ := 1) hm.1 hm.2.1 hm.2.2
      have hf_m : Measurable (fun ϕ : Fin (ns k) → ℝ ↦ f (projNat I (spinZeroPad (ns k) ϕ))) :=
        (f.continuous.comp ((continuous_projNat I).comp (continuous_spinZeroPad (ns k)))).measurable
      have hf_int : Integrable (fun ϕ ↦ f (projNat I (spinZeroPad (ns k) ϕ)))
          (microProb (ns k) m 1) :=
        Integrable.of_bound hf_m.aestronglyMeasurable ‖f‖
          (Eventually.of_forall fun _ ↦ f.norm_coe_le_norm _)
      exact abs_integral_le_integral_abs.trans <|
        (integral_mono hf_int.abs (integrable_const ‖f‖) fun ϕ ↦ by
          simpa [Real.norm_eq_abs] using f.norm_coe_le_norm _).trans_eq
          (by rw [integral_const, probReal_univ, one_smul])
    · rw [microProb_def, ite_eq_right_iff.mpr fun h ↦ absurd h hm]
      simp⟩
  have hf_meas : ∀ k, AEStronglyMeasurable (f_n (ns k))
      (gibbsMixtureProbMeasure g hg (ns k) : Measure ℝ) := fun k ↦ by
    have hf_m : Measurable (fun ϕ : Fin (ns k) → ℝ ↦ f (projNat I (spinZeroPad (ns k) ϕ))) :=
      (f.continuous.comp ((continuous_projNat I).comp (continuous_spinZeroPad (ns k)))).measurable
    have hm := measurable_integral_microProb (ns k) hf_m ⟨‖f‖, fun ϕ ↦ by
      simpa [Real.norm_eq_abs] using f.norm_coe_le_norm _⟩
    exact (hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have hf_cont : ContinuousOn f_inf K := by
    let emb : ℝ → ℝ × ℝ := fun m ↦ (m, 1)
    have hemb : ContinuousOn emb K := (continuous_id.prodMk continuous_const).continuousOn
    exact (continuousOn_grandCanonicalInf_local_integral I f).comp hemb fun m hm ↦
      mem_domainA_iff.mpr ⟨zero_lt_one, abs_lt.mpr (hK_sub hm)⟩
  have hf_unif : TendstoUniformlyOn (fun k ↦ f_n (ns k)) f_inf atTop K :=
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦
      hns.tendsto_atTop.eventually
        (Metric.tendstoUniformlyOn_iff.mp
          (tendstoUniformlyOn_microProb_local_integral I f hK hK_sub) ε hε)
  have hgen := tendsto_integral_of_tendsto_probabilityMeasure_of_tendstoUniformlyOn_eq_integral
    hκ hK hK_front hK_supp hf_bdd hf_meas hf_cont hf_unif
  have hlhs : (fun k ↦ ∫ ϕ, f (projNat I (spinZeroPad (ns k) ϕ)) ∂(gibbsMeasure (ns k) g)) =ᶠ[atTop]
      fun k ↦ ∫ m, f_n (ns k) m ∂(gibbsMixtureProbMeasure g hg (ns k) : Measure ℝ) := by
    filter_upwards [eventually_ge_atTop 2] with k hk
    have hnk : 2 ≤ ns k := hk.trans (hns.id_le k)
    have hnk1 : 1 ≤ ns k := by omega
    rw [coe_gibbsMixtureProbMeasure_of_pos hg hnk1]
    exact integral_gibbsMeasure hnk hg
      (f.continuous.comp ((continuous_projNat I).comp (continuous_spinZeroPad (ns k)))).measurable
      ⟨‖f‖, fun _ ↦ by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm _⟩
  have hrhs : ∫ m, f_inf m ∂(κ : Measure ℝ) =
      ∫ x, f (projNat I x) ∂((κ : Measure ℝ).bind grandCanonicalInfKernel) := by
    have _ := isProbabilityMeasure_grandCanonicalInfKernel
    have hkern : ∫ x, f (projNat I x) ∂((κ : Measure ℝ).bind grandCanonicalInfKernel) =
        ∫ m, f_kern m ∂(κ : Measure ℝ) :=
      integral_bind_of_bounded (κ : Measure ℝ) grandCanonicalInfKernel
        measurable_grandCanonicalInfKernel
        (f.continuous.comp (continuous_projNat I)).measurable
        ⟨‖f‖, fun _ ↦ by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm _⟩
    rw [hkern]
    refine integral_congr_ae ?_
    have hae_K : ∀ᵐ m ∂(κ : Measure ℝ), m ∈ K := ae_iff.mpr hK_supp
    filter_upwards [hae_K] with m hm
    dsimp only [f_inf, f_kern]
    rw [grandCanonicalInfKernel_of_mem (hK_sub hm)]
  rw [hrhs] at hgen
  exact hgen.congr' hlhs.symm

private lemma hasLDP_gibbsMixtureProbMeasure {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) :
    TauCeti.Probability.HasLDP atTop (fun n : ℕ ↦ ((n : ℝ≥0))⁻¹)
      (fun n ↦ (gibbsMixtureProbMeasure g hg n : Measure ℝ)) (gibbsRateFn g) := by
  have hLDP := hasLDP_gibbsMixtureProb hg
  refine ⟨hLDP.lowerSemicontinuous, fun G hG ↦ ?_, fun F hF ↦ ?_⟩
  · have hcongr : (fun n : ℕ ↦ ((((n : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) *
        ENNReal.log ((gibbsMixtureProbMeasure g hg n : Measure ℝ) G)) =ᶠ[atTop]
      fun n ↦ ((((n : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) * ENNReal.log (gibbsMixtureProb n g G) :=
      eventually_ge_atTop 1 |>.mono fun n hn ↦ by
        dsimp only; rw [coe_gibbsMixtureProbMeasure_of_pos hg hn]
    rw [liminf_congr hcongr]; exact hLDP.lower_bound G hG
  · have hcongr : (fun n : ℕ ↦ ((((n : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) *
        ENNReal.log ((gibbsMixtureProbMeasure g hg n : Measure ℝ) F)) =ᶠ[atTop]
      fun n ↦ ((((n : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) * ENNReal.log (gibbsMixtureProb n g F) :=
      eventually_ge_atTop 1 |>.mono fun n hn ↦ by
        dsimp only; rw [coe_gibbsMixtureProbMeasure_of_pos hg hn]
    rw [limsup_congr hcongr]; exact hLDP.upper_bound F hF

private lemma tendsto_nnreal_inv_zero :
    Tendsto (fun n : ℕ ↦ ((n : ℝ≥0))⁻¹) atTop (𝓝 (0 : ℝ≥0)) := by
  rw [← NNReal.tendsto_coe]
  simpa only [NNReal.coe_zero, NNReal.coe_inv, NNReal.coe_natCast, Function.comp_def] using
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))

private lemma eventually_nnreal_inv_pos : ∀ᶠ n : ℕ in atTop, (0 : ℝ≥0) < ((n : ℝ≥0))⁻¹ :=
  eventually_ge_atTop 1 |>.mono fun n hn ↦ inv_pos.mpr (Nat.cast_pos.mpr (by omega))

private lemma zeroSet_gibbsRateFn_eq {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) :
    zeroSet (gibbsRateFn g) = globalMaxima g := by
  ext m
  rw [mem_zeroSet_iff, gibbsRateFn_eq_zero_iff hg m, mem_globalMaxima_iff]
  have hEq : ∀ x : ℝ, g x + limitEntropyUnit x = tiltingFn g x := fun x ↦ by
    rw [limitEntropyUnit_apply, tiltingFn_def, add_assoc]
  simp_rw [hEq]

end KernelAndBridge

/-! ### Partial Limiting Point (`thm:partial limiting point`) -/

section PartialLimitingPoint

/-- **Lemma `thm:partial limiting point`** (`main.tex:449-453`, `1375-1377`): every infinite-volume
Gibbs state `ν ∈ limitingStates (fun n ↦ gibbsMeasure n g)` is a mixture of grand-canonical
product states `grandCanonicalInf (betaOpt m 1) (muOpt m 1)` directed by a probability measure `κ`
supported on `globalMaxima g` (`M*(ψ^g)`). -/
theorem limitingStates_gibbsMeasure_subset {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (-1 : ℝ) 1))
    (hM_sub : globalMaxima g ⊆ Ioo (-1 : ℝ) 1)
    {ν : ProbabilityMeasure (ℕ → ℝ)} (hν : ν ∈ limitingStates (fun n ↦ gibbsMeasure n g)) :
    ∃ κ : ProbabilityMeasure ℝ,
      (κ : Measure ℝ).support ⊆ globalMaxima g ∧
      (κ : Measure ℝ) (Icc (-1 : ℝ) 1)ᶜ = 0 ∧
      (ν : Measure (ℕ → ℝ)) = (κ : Measure ℝ).bind grandCanonicalInfKernel ∧
      (∀ (I : Finset ℕ) (f : (I → ℝ) →ᵇ ℝ),
        ∫ x, f (projNat I x) ∂(ν : Measure (ℕ → ℝ)) =
          ∫ m, (∫ x, f (projNat I x) ∂(grandCanonicalInf (betaOpt m 1) (muOpt m 1)))
            ∂(κ : Measure ℝ)) := by
  obtain ⟨ns, hns, hns_lim⟩ := (mem_limitingStates_iff _ _).mp hν
  have hI := isGoodRateFunction_gibbsRateFn hg
  have hLDP_m := hasLDP_gibbsMixtureProbMeasure hg
  have hε0 := tendsto_nnreal_inv_zero
  have hε_pos := eventually_nnreal_inv_pos
  obtain ⟨κ, hκ_lim, ψ, hψ, hκ_tendsto⟩ :=
    exists_subseq_tendsto_of_hasLDP hε0 hε_pos hLDP_m hI hns
  have hzero_eq := zeroSet_gibbsRateFn_eq hg
  have hκ_supp : (κ : Measure ℝ).support ⊆ globalMaxima g := by
    rw [← hzero_eq]
    exact support_subset_zeroSet_of_mem_weakLimitPoints hε0 hε_pos hLDP_m hI hκ_lim
  have hκ_compl : (κ : Measure ℝ) (globalMaxima g)ᶜ = 0 := by
    rw [← hzero_eq]
    exact mem_zeroSet_of_mem_weakLimitPoints hε0 hε_pos hLDP_m hI hκ_lim
  have hM_comp : IsCompact (globalMaxima g) := by
    rw [← hzero_eq]; exact isCompact_zeroSet hI
  have hM_ne : (globalMaxima g).Nonempty := by
    rw [← hzero_eq]; exact nonempty_zeroSet_of_hasLDP hLDP_m hI
  obtain ⟨K, hK, hK_sub, hK_front, hK_supp⟩ :=
    exists_compact_continuity_superset hM_comp hM_ne hM_sub hκ_compl
  have heq_int : ∀ (I : Finset ℕ) (f : (I → ℝ) →ᵇ ℝ),
      ∫ x, f (projNat I x) ∂(ν : Measure (ℕ → ℝ)) =
        ∫ x, f (projNat I x) ∂((κ : Measure ℝ).bind grandCanonicalInfKernel) := fun I f ↦ by
    have h1 := (hns_lim I f).comp hψ.tendsto_atTop
    have h2 := tendsto_integral_gibbsMeasure_subseq hg (hns.comp hψ) hκ_tendsto
      hK hK_sub hK_front hK_supp I f
    exact tendsto_nhds_unique h1 h2
  have _ := isProbabilityMeasure_bind_grandCanonicalInfKernel (κ : Measure ℝ)
  have hν_eq : (ν : Measure (ℕ → ℝ)) = (κ : Measure ℝ).bind grandCanonicalInfKernel :=
    eq_of_forall_projNat_integral_eq_measure heq_int
  have hκ_icc : (κ : Measure ℝ) (Icc (-1 : ℝ) 1)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr (hM_sub.trans Ioo_subset_Icc_self)) hκ_compl
  refine ⟨κ, hκ_supp, hκ_icc, hν_eq, fun I f ↦ ?_⟩
  have _ := isProbabilityMeasure_grandCanonicalInfKernel
  have hkern : ∫ x, f (projNat I x) ∂((κ : Measure ℝ).bind grandCanonicalInfKernel) =
      ∫ m, (∫ x, f (projNat I x) ∂grandCanonicalInfKernel m) ∂(κ : Measure ℝ) :=
    integral_bind_of_bounded (κ : Measure ℝ) grandCanonicalInfKernel
      measurable_grandCanonicalInfKernel
      (show Measurable (fun x ↦ f (projNat I x)) from
        (f.continuous.comp (continuous_projNat I)).measurable)
      ⟨‖f‖, fun _ ↦ by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm _⟩
  rw [heq_int I f, hkern]
  refine integral_congr_ae ?_
  filter_upwards [ae_iff.mpr hκ_compl] with m hm
  rw [grandCanonicalInfKernel_of_mem (hM_sub hm)]

end PartialLimitingPoint

/-! ### Single-Point (`thm:single point`) and Non-Vanishing CW (`ex:CW non-vanishing`) -/

section SinglePoint

/-- **Theorem `thm:single point`** (`main.tex:459-467`, generalized from `C^1([-1, 1])` to
`ContinuousOn g (Icc (-1) 1)`): if `ψ^g` has a unique global maximizer `mStar ∈ (-1, 1)`, then
`gibbsMeasure n g` converges locally weakly to `grandCanonicalInf (betaOpt mStar 1)
  (muOpt mStar 1)`. -/
theorem locallyWeaklyConverges_gibbsMeasure_of_unique_max {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) {mStar : ℝ} (hm_ioo : mStar ∈ Ioo (-1 : ℝ) 1)
    (hmax : globalMaxima g = {mStar}) :
    LocallyWeaklyConverges (fun n ↦ gibbsMeasure n g)
      (grandCanonicalInf (betaOpt mStar 1) (muOpt mStar 1)) := by
  have hI := isGoodRateFunction_gibbsRateFn hg
  have hLDP_m := hasLDP_gibbsMixtureProbMeasure hg
  have hε0 := tendsto_nnreal_inv_zero
  have hε_pos := eventually_nnreal_inv_pos
  have hzero : zeroSet (gibbsRateFn g) = {mStar} := by
    rw [zeroSet_gibbsRateFn_eq hg, hmax]
  have hκ_tendsto := tendsto_dirac_of_hasLDP_of_unique_zero hε0 hε_pos hLDP_m hI hzero
  have hdirac_compl : (diracProba mStar : Measure ℝ) ({mStar} : Set ℝ)ᶜ = 0 := by
    rw [diracProba_toMeasure_apply' mStar (measurableSet_singleton mStar).compl]; simp
  obtain ⟨K, hK, hK_sub, hK_front, hK_supp⟩ :=
    exists_compact_continuity_superset isCompact_singleton
    (singleton_nonempty mStar) (singleton_subset_iff.mpr hm_ioo) hdirac_compl
  rw [locallyWeaklyConverges_def]
  intro I f
  have ht := tendsto_integral_gibbsMeasure_subseq hg strictMono_id hκ_tendsto
    hK hK_sub hK_front hK_supp I f
  have hbind : (diracProba mStar : Measure ℝ).bind grandCanonicalInfKernel =
      grandCanonicalInf (betaOpt mStar 1) (muOpt mStar 1) := by
    rw [show (diracProba mStar : Measure ℝ) = Measure.dirac mStar from rfl,
      Measure.dirac_bind measurable_grandCanonicalInfKernel,
      grandCanonicalInfKernel_of_mem hm_ioo]
  rwa [hbind] at ht

/-- **Example `ex:CW non-vanishing`** (`main.tex:470-483`): for `β > 0`, `J > 0`, `h ≠ 0`, the
finite-volume Gibbs states `gibbsMeasure n (cwExternalField β J h)` converge locally weakly to
`grandCanonicalInf (betaOpt mStar 1) (muOpt mStar 1)` at the unique maximizer `mStar ∈ (-1, 1)`. -/
theorem locallyWeaklyConverges_cwExternalField {β J h : ℝ} (hβ : 0 < β) (hJ : 0 < J) (hh : h ≠ 0) :
    ∃ mStar ∈ Ioo (-1 : ℝ) 1,
      globalMaxima (cwExternalField β J h) = {mStar} ∧
      LocallyWeaklyConverges (fun n ↦ gibbsMeasure n (cwExternalField β J h))
        (grandCanonicalInf (betaOpt mStar 1) (muOpt mStar 1)) := by
  obtain ⟨mStar, hm_ioo, hmax, _, _⟩ := exists_eq_singleton_globalMaxima_cwExternalField hβ hJ hh
  exact ⟨mStar, hm_ioo, hmax,
    locallyWeaklyConverges_gibbsMeasure_of_unique_max (continuousOn_cwExternalField β J h)
      hm_ioo hmax⟩

end SinglePoint

/-! ### Even Double-Point Convergence (`thm:double point`) and Vanishing CW (`ex:CW vanishing`) -/

section DoublePoint

private lemma microPartitionFn_neg_left {n : ℕ} (M N : ℝ) :
    microPartitionFn n (-M) N = microPartitionFn n M N := by
  by_cases hn0 : n = 0
  · subst hn0
    have hterm : ∀ σ : Fin 0 → Bool, ∀ P Q : ℝ, microSignTerm 0 σ P Q = 0 := fun σ P Q ↦ by
      rw [microSignTerm_def]
      split_ifs with h
      · exfalso; rcases h with ⟨⟨i, _⟩, _⟩; exact Fin.elim0 i
      · rfl
    have hraw : ∀ P Q : ℝ, microMeasureRaw 0 P Q = 0 := fun P Q ↦ by
      simp only [microMeasureRaw_def, lt_self_iff_false, ↓reduceIte]
      split_ifs <;> simp [hterm]
    simp [microPartitionFn_def, hraw]
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
  have hneg_univ : ∀ R : ℝ,
      ((simplexMeasure (Fin n) R).map (fun x i ↦ -x i)) Set.univ =
        simplexMeasure (Fin n) R Set.univ := fun R ↦ by
    have hneg_m : Measurable (fun x : Fin n → ℝ ↦ fun i ↦ -x i) :=
      measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).neg
    rw [Measure.map_apply hneg_m MeasurableSet.univ, preimage_univ]
  by_cases hA : 0 < N ∧ |M| < N
  · have hA_mem : (M, N) ∈ domainA := mem_domainA_iff.mpr hA
    have hA_neg : (-M, N) ∈ domainA := mem_domainA_iff.mpr ⟨hA.1, by rw [abs_neg]; exact hA.2⟩
    by_cases hn1' : n = 1
    · subst hn1'
      have hterm : ∀ σ : Fin 1 → Bool, ∀ P Q : ℝ, microSignTerm 1 σ P Q = 0 := fun σ P Q ↦ by
        rw [microSignTerm_def]
        split_ifs with h
        · exfalso; rcases h with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
          have hi0 : i = 0 := Fin.fin_one_eq_zero i
          have hj0 : j = 0 := Fin.fin_one_eq_zero j
          subst hi0; subst hj0; simp [hi] at hj
        · rfl
      rw [microPartitionFn_def, microPartitionFn_def, microMeasureRaw_of_mem_domainA hA_neg,
        microMeasureRaw_of_mem_domainA hA_mem]
      simp [hterm]
    · have hn2 : 2 ≤ n := by omega
      rw [microPartitionFn_eq_sum_of_mem_domainA_raw hn2 hA_neg,
        microPartitionFn_eq_sum_of_mem_domainA_raw hn2 hA_mem]
      congr 1
      refine Finset.sum_bij (fun k _ ↦ n - k) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Icc] at hk ⊢
        omega
      · intro k₁ hk₁ k₂ hk₂ heq
        rw [Finset.mem_Icc] at hk₁ hk₂
        omega
      · intro k hk
        rw [Finset.mem_Icc] at hk
        exact ⟨n - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        rw [Finset.mem_Icc] at hk
        rw [Nat.choose_symm (by omega : k ≤ n), show n - (n - k) - 1 = k - 1 by omega,
          show (N + -M) / 2 = (N - M) / 2 by ring,
          show (N - -M) / 2 = (N + M) / 2 by ring]
        ring
  · by_cases hpos : 0 < N ∧ M = N
    · rcases hpos with ⟨hN, rfl⟩
      rw [microPartitionFn_def, microPartitionFn_def, microMeasureRaw_of_neg hn1 hN,
        microMeasureRaw_of_eq hn1 hN, hneg_univ M]
    · by_cases hneg : 0 < N ∧ M = -N
      · rcases hneg with ⟨hN, rfl⟩
        rw [neg_neg, microPartitionFn_def, microPartitionFn_def, microMeasureRaw_of_eq hn1 hN,
          microMeasureRaw_of_neg hn1 hN, hneg_univ N]
      · have h0 : microMeasureRaw n M N = 0 := by
          rw [microMeasureRaw_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hA),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hpos),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hneg)]
        have h0_neg : microMeasureRaw n (-M) N = 0 := by
          rw [microMeasureRaw_def,
            ite_eq_right_iff.mpr (fun h ↦ absurd ⟨h.1, by simpa [abs_neg] using h.2⟩ hA),
            ite_eq_right_iff.mpr (fun h ↦ absurd ⟨h.1, by linarith [h.2]⟩ hneg),
            ite_eq_right_iff.mpr (fun h ↦ absurd ⟨h.1, by linarith [h.2]⟩ hpos)]
        rw [microPartitionFn_def, microPartitionFn_def, h0, h0_neg]

private lemma gibbsMixtureProb_map_neg {n : ℕ} (hn : 1 ≤ n) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) (hg_even : ∀ m ∈ Icc (-1 : ℝ) 1, g (-m) = g m) :
    (gibbsMixtureProb n g).map Neg.neg = gibbsMixtureProb n g := by
  have _ := isProbabilityMeasure_gibbsMixtureProb hn hg
  have _ : IsProbabilityMeasure ((gibbsMixtureProb n g).map Neg.neg) :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  let P₁ : ProbabilityMeasure ℝ := ⟨(gibbsMixtureProb n g).map Neg.neg, inferInstance⟩
  let P₂ : ProbabilityMeasure ℝ := ⟨gibbsMixtureProb n g, inferInstance⟩
  have hP : P₁ = P₂ := by
    have hconst : Tendsto (fun _ : ℕ ↦ P₁) atTop (𝓝 P₂) := by
      rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
      intro f
      change Tendsto (fun _ : ℕ ↦ ∫ m, f m ∂((gibbsMixtureProb n g).map Neg.neg)) atTop
        (𝓝 (∫ m, f m ∂(gibbsMixtureProb n g)))
      have heq : ∫ m, f m ∂((gibbsMixtureProb n g).map Neg.neg) =
          ∫ m, f m ∂(gibbsMixtureProb n g) := by
        let fNeg : ℝ →ᵇ ℝ := f.compContinuous ⟨Neg.neg, continuous_neg⟩
        rw [integral_map measurable_neg.aemeasurable f.continuous.aestronglyMeasurable]
        change ∫ m, fNeg m ∂(gibbsMixtureProb n g) = ∫ m, f m ∂(gibbsMixtureProb n g)
        rw [integral_gibbsMixtureProb_bcf hg fNeg, integral_gibbsMixtureProb_bcf hg f]
        congr 1
        have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
        have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Icc (-1 : ℝ) 1 = Icc (-1 : ℝ) 1 := by
          ext m; simp [and_comm]
        have hint : ∫ m in Icc (-1 : ℝ) 1, (n : ℝ) * Real.exp ((n : ℝ) * g m) *
              microPartitionFn n (m * n) n * f (-m) =
            ∫ m in Icc (-1 : ℝ) 1, (n : ℝ) * Real.exp ((n : ℝ) * g m) *
              microPartitionFn n (m * n) n * f m := by
          have hs := hmp.setIntegral_preimage_emb measurableEmbedding_neg
            (fun m ↦ (n : ℝ) * Real.exp ((n : ℝ) * g m) * microPartitionFn n (m * n) n * f m)
            (Icc (-1 : ℝ) 1)
          rw [hpre] at hs
          rw [← hs]
          refine setIntegral_congr_fun measurableSet_Icc fun m hm ↦ ?_
          rw [hg_even m hm, show (-m) * (n : ℝ) = -(m * (n : ℝ)) by ring, microPartitionFn_neg_left]
        have h1 : g (-1) = g 1 := by simpa using hg_even 1 (by norm_num)
        have h2 : microPartitionFn n (-(n : ℝ)) n = microPartitionFn n n n := by
          simpa using microPartitionFn_neg_left (n : ℝ) n
        simp only [fNeg, BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk,
          neg_neg]
        rw [hint, h1, h2]
        ring
      rw [heq]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique tendsto_const_nhds hconst
  exact congrArg (fun P : ProbabilityMeasure ℝ ↦ (P : Measure ℝ)) hP

/-- **Theorem `thm:double point`** (`main.tex:494-502`): if `g` is continuous and even on `[-1, 1]`
and `ψ^g` has precisely two symmetric global maximizers `{mPlus, -mPlus}` with `0 < mPlus < 1`,
then `gibbsMeasure n g` converges locally weakly to
`(1 / 2) • grandCanonicalInf (betaOpt mPlus 1) (muOpt mPlus 1) +
 (1 / 2) • grandCanonicalInf (betaOpt (-mPlus) 1) (muOpt (-mPlus) 1)`. -/
theorem locallyWeaklyConverges_gibbsMeasure_of_even_double_max {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) (hg_even : ∀ m ∈ Icc (-1 : ℝ) 1, g (-m) = g m)
    {mPlus : ℝ} (hm_pos : 0 < mPlus) (hm_lt : mPlus < 1)
    (hmax : globalMaxima g = {mPlus, -mPlus}) :
    LocallyWeaklyConverges (fun n ↦ gibbsMeasure n g)
      ((1 / 2 : ℝ≥0∞) • grandCanonicalInf (betaOpt mPlus 1) (muOpt mPlus 1) +
        (1 / 2 : ℝ≥0∞) • grandCanonicalInf (betaOpt (-mPlus) 1) (muOpt (-mPlus) 1)) := by
  let S : Finset ℝ := {mPlus, -mPlus}
  have hne : mPlus ≠ -mPlus := by linarith
  have hS_eq : (S : Set ℝ) = globalMaxima g := by
    rw [hmax]; simp [S]
  have hS_sub : (S : Set ℝ) ⊆ Ioo (-1 : ℝ) 1 := by
    intro m hm
    rw [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hm
    rcases hm with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
  have hI := isGoodRateFunction_gibbsRateFn hg
  have hLDP_m := hasLDP_gibbsMixtureProbMeasure hg
  have hε0 := tendsto_nnreal_inv_zero
  have hε_pos := eventually_nnreal_inv_pos
  have hzero : (S : Set ℝ) = zeroSet (gibbsRateFn g) := by
    rw [hS_eq, zeroSet_gibbsRateFn_eq hg]
  let δ : ℝ := min (mPlus / 2) ((1 - mPlus) / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ_sep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ < dist x y := by
    intro x hx y hy hxy
    rw [Finset.mem_insert, Finset.mem_singleton] at hx hy
    have h1 : δ ≤ mPlus / 2 := min_le_left _ _
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · rw [Real.dist_eq, show x - -x = 2 * x by ring, abs_of_pos (by linarith)]; linarith
    · rw [Real.dist_eq, show -y - y = -(2 * y) by ring, abs_neg, abs_of_pos (by linarith)]; linarith
    · exact absurd rfl hxy
  have hdisj : Disjoint (Metric.closedBall mPlus δ) (Metric.closedBall (-mPlus) δ) := by
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rw [Metric.mem_closedBall, Real.dist_eq] at hx₁ hx₂
    have h1 : δ ≤ mPlus / 2 := min_le_left _ _
    linarith [abs_le.mp hx₁, abs_le.mp hx₂]
  have hsymm_ball : ∀ n ≥ 1, (gibbsMixtureProbMeasure g hg n : Measure ℝ).real
      (Metric.closedBall mPlus δ) = (gibbsMixtureProbMeasure g hg n : Measure ℝ).real
      (Metric.closedBall (-mPlus) δ) := fun n hn ↦ by
    rw [coe_gibbsMixtureProbMeasure_of_pos hg hn]
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Metric.closedBall mPlus δ = Metric.closedBall (-mPlus) δ := by
      ext x; simp [Metric.mem_closedBall, Real.dist_eq, sub_neg_eq_add]
    calc (gibbsMixtureProb n g).real (Metric.closedBall mPlus δ)
        = ((gibbsMixtureProb n g).map Neg.neg).real (Metric.closedBall mPlus δ) := by
            rw [gibbsMixtureProb_map_neg hn hg hg_even]
      _ = (gibbsMixtureProb n g).real ((Neg.neg : ℝ → ℝ) ⁻¹' Metric.closedBall mPlus δ) := by
            rw [Measure.real_def,
              Measure.map_apply measurable_neg Metric.isClosed_closedBall.measurableSet,
              Measure.real_def]
      _ = (gibbsMixtureProb n g).real (Metric.closedBall (-mPlus) δ) := by rw [hpre]
  have hunion_eq : ∀ n ≥ 1, (gibbsMixtureProbMeasure g hg n : Measure ℝ).real
      (unionClosedBall S δ) = 2 * (gibbsMixtureProbMeasure g hg n : Measure ℝ).real
      (Metric.closedBall mPlus δ) := fun n hn ↦ by
    rw [unionClosedBall_def]
    have hbi : (⋃ x ∈ S, Metric.closedBall x δ) =
        Metric.closedBall mPlus δ ∪ Metric.closedBall (-mPlus) δ := by
      simp [S]
    rw [hbi, measureReal_union hdisj Metric.isClosed_closedBall.measurableSet, ← hsymm_ball n hn]
    ring
  let κ_lim : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac mPlus +
    (1 / 2 : ℝ≥0∞) • Measure.dirac (-mPlus)
  have hκ_prob : IsProbabilityMeasure κ_lim := ⟨by
    simp only [κ_lim, add_apply, smul_apply, Measure.dirac_apply_of_mem (mem_univ _),
      smul_eq_mul, mul_one]
    rw [← two_mul, one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]⟩
  let κP : ProbabilityMeasure ℝ := ⟨κ_lim, hκ_prob⟩
  have hκ_tendsto : Tendsto (gibbsMixtureProbMeasure g hg) atTop (𝓝 κP) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    have hsplit := tendsto_integral_sub_weight_split hε0 hε_pos hLDP_m hI hzero hδ_pos hδ_sep f
    have hA_tendsto : Tendsto (fun n ↦
        (gibbsMixtureProbMeasure g hg n : Measure ℝ).real (unionClosedBall S δ)) atTop (𝓝 1) := by
      simpa [Measure.real, Function.comp_def] using
        (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp
          (tendsto_measure_unionClosedBall_one hε0 hε_pos hLDP_m hI hzero hδ_pos)
    have hlim_val : ∫ m, f m ∂(κP : Measure ℝ) =
      (1 / 2 : ℝ) * f mPlus + (1 / 2 : ℝ) * f (-mPlus) := by
      change ∫ m, f m ∂κ_lim = _
      have hf1 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac mPlus) := by
        have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac mPlus) := ⟨by simp⟩
        exact f.integrable _
      have hf2 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac (-mPlus)) := by
        have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac (-mPlus)) := ⟨by simp⟩
        exact f.integrable _
      rw [integral_add_measure hf1 hf2, integral_smul_measure, integral_smul_measure,
        integral_dirac' _ _ f.continuous.stronglyMeasurable,
        integral_dirac' _ _ f.continuous.stronglyMeasurable, smul_eq_mul, smul_eq_mul,
        show (1 / 2 : ℝ≥0∞).toReal = 1 / 2 by norm_num]
    have hsum_ev : (fun n : ℕ ↦ ∑ x ∈ S,
          ((gibbsMixtureProbMeasure g hg n : Measure ℝ).real (Metric.closedBall x δ) /
            (gibbsMixtureProbMeasure g hg n : Measure ℝ).real (unionClosedBall S δ)) *
            f x) =ᶠ[atTop]
        fun n ↦ (1 / 2 : ℝ) * f mPlus + (1 / 2 : ℝ) * f (-mPlus) := by
      filter_upwards [eventually_ge_atTop 1,
        hA_tendsto.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn hA_pos
      have hu := hunion_eq n hn
      have hu_ne : (gibbsMixtureProbMeasure g hg n : Measure ℝ).real (unionClosedBall S δ) ≠ 0 :=
        hA_pos.ne'
      have hcb_ne : (gibbsMixtureProbMeasure g hg n : Measure ℝ).real (Metric.closedBall mPlus δ) ≠
          0 := fun h0 ↦ hu_ne (by rw [hu, h0, mul_zero])
      have h1 : (gibbsMixtureProbMeasure g hg n : Measure ℝ).real (Metric.closedBall mPlus δ) /
          (gibbsMixtureProbMeasure g hg n : Measure ℝ).real (unionClosedBall S δ) = 1 / 2 := by
        rw [hu]; field_simp [hcb_ne]
      have h2 : (gibbsMixtureProbMeasure g hg n : Measure ℝ).real (Metric.closedBall (-mPlus) δ) /
          (gibbsMixtureProbMeasure g hg n : Measure ℝ).real (unionClosedBall S δ) = 1 / 2 := by
        rw [← hsymm_ball n hn, hu]; field_simp [hcb_ne]
      rw [show S = {mPlus, -mPlus} from rfl, Finset.sum_pair hne, h1, h2]
    have hdiff0 : Tendsto (fun n ↦ (∫ m, f m ∂(gibbsMixtureProbMeasure g hg n : Measure ℝ)) -
        ((1 / 2 : ℝ) * f mPlus + (1 / 2 : ℝ) * f (-mPlus))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine hsplit.congr' ?_
      filter_upwards [hsum_ev] with n hn
      rw [hn, Real.norm_eq_abs]
    rw [hlim_val]
    simpa using hdiff0.add_const ((1 / 2 : ℝ) * f mPlus + (1 / 2 : ℝ) * f (-mPlus))
  have hκ_compl : (κP : Measure ℝ) (S : Set ℝ)ᶜ = 0 := by
    change κ_lim (S : Set ℝ)ᶜ = 0
    have hm1 : mPlus ∈ (S : Set ℝ) := by simp [S]
    have hm2 : -mPlus ∈ (S : Set ℝ) := by simp [S]
    simp [κ_lim, hm1, hm2]
  obtain ⟨K, hK, hK_sub, hK_front, hK_supp⟩ := exists_compact_continuity_superset
    S.finite_toSet.isCompact (by simp [S]) hS_sub hκ_compl
  rw [locallyWeaklyConverges_def]
  intro I f
  have ht := tendsto_integral_gibbsMeasure_subseq hg strictMono_id hκ_tendsto
    hK hK_sub hK_front hK_supp I f
  have hbind : (κP : Measure ℝ).bind grandCanonicalInfKernel =
      (1 / 2 : ℝ≥0∞) • grandCanonicalInf (betaOpt mPlus 1) (muOpt mPlus 1) +
        (1 / 2 : ℝ≥0∞) • grandCanonicalInf (betaOpt (-mPlus) 1) (muOpt (-mPlus) 1) := by
    change κ_lim.bind grandCanonicalInfKernel = _
    rw [show κ_lim = (1 / 2 : ℝ≥0∞) • Measure.dirac mPlus +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (-mPlus) from rfl]
    ext A hA
    rw [Measure.bind_apply hA measurable_grandCanonicalInfKernel.aemeasurable,
      lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac' (f := fun a ↦ grandCanonicalInfKernel a A) mPlus
        ((Measure.measurable_coe hA).comp measurable_grandCanonicalInfKernel),
      lintegral_dirac' (f := fun a ↦ grandCanonicalInfKernel a A) (-mPlus)
        ((Measure.measurable_coe hA).comp measurable_grandCanonicalInfKernel),
      grandCanonicalInfKernel_of_mem (hS_sub (by simp [S])),
      grandCanonicalInfKernel_of_mem (hS_sub (by simp [S]))]
    simp
  rwa [hbind] at ht

/-- **Example `ex:CW vanishing` (subcritical/critical regime `β J ≤ 1 / 2`)** (`main.tex:505-518`):
for `0 < β`, `0 < J`, `β * J ≤ 1 / 2`, `gibbsMeasure n (cwZeroField β J)` converges locally weakly
to the pure zero-magnetization state `grandCanonicalInf 0 1`. -/
theorem locallyWeaklyConverges_cwZeroField_of_le {β J : ℝ} (_hβ : 0 < β) (_hJ : 0 < J)
    (hβJ : β * J ≤ 1 / 2) :
    LocallyWeaklyConverges (fun n ↦ gibbsMeasure n (cwZeroField β J))
      (grandCanonicalInf 0 1) := by
  have hmax := globalMaxima_cwZeroField_of_le hβJ
  have hconv := locallyWeaklyConverges_gibbsMeasure_of_unique_max (continuousOn_cwZeroField β J)
    (by norm_num : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1) hmax
  have hopt : betaOpt 0 1 = 0 ∧ muOpt 0 1 = 1 := by
    rw [betaOpt_apply, muOpt_apply]; norm_num
  rwa [hopt.1, hopt.2] at hconv

/-- **Example `ex:CW vanishing` (supercritical regime `β J > 1 / 2`)** (`main.tex:505-518`):
for `0 < β`, `0 < J`, `1 / 2 < β * J`, `gibbsMeasure n (cwZeroField β J)` converges locally weakly
to the symmetric `1 / 2`-mixture of `grandCanonicalInf (betaOpt (±mPlus) 1) (muOpt (±mPlus) 1)`. -/
theorem locallyWeaklyConverges_cwZeroField_of_gt {β J : ℝ} (hβ : 0 < β) (hJ : 0 < J)
    (hβJ : 1 / 2 < β * J) :
    let mPlus := Real.sqrt (1 - ((Real.sqrt (4 / (β * J) + 1) - 1) / 2) ^ 2)
    LocallyWeaklyConverges (fun n ↦ gibbsMeasure n (cwZeroField β J))
      ((1 / 2 : ℝ≥0∞) • grandCanonicalInf (betaOpt mPlus 1) (muOpt mPlus 1) +
        (1 / 2 : ℝ≥0∞) • grandCanonicalInf (betaOpt (-mPlus) 1) (muOpt (-mPlus) 1)) := by
  obtain ⟨hm_ioo, hmax, _, _⟩ := globalMaxima_cwZeroField_of_gt hβ hJ hβJ
  exact locallyWeaklyConverges_gibbsMeasure_of_even_double_max (continuousOn_cwZeroField β J)
    (fun m _ ↦ cwZeroField_neg β J m) hm_ioo.1 hm_ioo.2 hmax

end DoublePoint

/-! ### Full Infinite-Volume Gibbs State Classification (`thm:limiting state full`) -/

section LimitingStateFull

/-- **Theorem `thm:limiting state full`** (`main.tex:645-652`, repaired with `^(1 / (2 * k_∞))`):
if `g` is continuous on `[-1, 1]`, smooth on `(-1, 1)`, and `ψ^g` has finitely many global
maximizers `S = globalMaxima g ⊆ (-1, 1)` all of finite type, then `gibbsMeasure n g` converges
locally weakly to `limitingGibbsState g S`. -/
theorem locallyWeaklyConverges_gibbsMeasure_full {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc (-1 : ℝ) 1))
    (hg_smooth : ContDiffOn ℝ ∞ g (Ioo (-1 : ℝ) 1))
    {S : Finset ℝ} (hS_ne : S.Nonempty) (hS_eq : (S : Set ℝ) = globalMaxima g)
    (hS_sub : (S : Set ℝ) ⊆ Ioo (-1 : ℝ) 1)
    (hS_type : ∀ mStar ∈ S, ∃ k, IsMaxOfType g mStar k) :
    LocallyWeaklyConverges (fun n ↦ gibbsMeasure n g) (limitingGibbsState g S) := by
  let κP : ProbabilityMeasure ℝ :=
    ⟨limitingMixtureProb g S, isProbabilityMeasure_limitingMixtureProb hS_ne hS_type⟩
  have hκ_tendsto : Tendsto (gibbsMixtureProbMeasure g hg_cont) atTop (𝓝 κP) :=
    tendsto_gibbsMixtureProbMeasure_full hg_cont hg_smooth hS_ne hS_eq hS_sub hS_type
  have hκ_compl : (κP : Measure ℝ) (S : Set ℝ)ᶜ = 0 :=
    limitingMixtureProb_compl_eq_zero g S
  obtain ⟨K, hK, hK_sub, hK_front, hK_supp⟩ := exists_compact_continuity_superset
    S.finite_toSet.isCompact (Finset.coe_nonempty.mpr hS_ne) hS_sub hκ_compl
  rw [locallyWeaklyConverges_def]
  intro I f
  have ht := tendsto_integral_gibbsMeasure_subseq hg_cont strictMono_id hκ_tendsto
    hK hK_sub hK_front hK_supp I f
  have hbind : (κP : Measure ℝ).bind grandCanonicalInfKernel = limitingGibbsState g S := by
    change (limitingMixtureProb g S).bind grandCanonicalInfKernel = limitingGibbsState g S
    rw [← limitingMixtureProb_bind_grandCanonicalInf_eq_limitingGibbsState hS_type]
    refine Measure.bind_congr_right ?_
    filter_upwards [ae_iff.mpr (limitingMixtureProb_compl_eq_zero g S)] with m hm
    exact grandCanonicalInfKernel_of_mem (hS_sub hm)
  rwa [hbind] at ht

/-- Unconditional non-degenerate witness verifying all joint hypotheses of
`locallyWeaklyConverges_gibbsMeasure_full` (and `tendsto_gibbsMixtureProb_full`) on the asymmetric
degree-5 polynomial potential `counterexample650Potential` with double global maximizers
`{1 / 2, -(1 / 2)} ⊆ (-1, 1)` of type `k = 1`. -/
theorem nonvacuity_limiting_state_full :
    LocallyWeaklyConverges (fun n ↦ gibbsMeasure n counterexample650Potential)
      (limitingGibbsState counterexample650Potential counterexample650Maxima) :=
  locallyWeaklyConverges_gibbsMeasure_full
    (contDiff_counterexample650Potential.continuous.continuousOn)
    contDiff_counterexample650Potential.contDiffOn
    ⟨1 / 2, by simp [counterexample650Maxima_def]⟩
    globalMaxima_counterexample650Potential
    (fun m hm ↦ by
      rw [counterexample650Maxima_def, Finset.coe_insert, Finset.coe_singleton,
        mem_insert_iff, mem_singleton_iff] at hm
      rcases hm with rfl | rfl <;> norm_num)
    (fun m hm ↦ ⟨1, isMaxOfType_counterexample650Potential m hm⟩)

end LimitingStateFull

end Papers.arxiv_2310_02899
