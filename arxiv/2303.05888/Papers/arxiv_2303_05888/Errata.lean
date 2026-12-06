module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Müller, Emerson Melo, Ruben
   Schlotter, "A Distributionally Robust Random Utility Model", arXiv:2303.05888 (v1),
   https://arxiv.org/abs/2303.05888. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FDivergence.Convexity
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2303_05888.Defs
public import Papers.arxiv_2303_05888.RumAndDivergence

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Probability.Distributions.Gumbel.Basic
import TauCeti.Probability.Distributions.Gumbel.Max
import TauCeti.Probability.Distributions.Gumbel.Moments
import TauCeti.Probability.Distributions.Gumbel.PDF

/-!
# Formalization Counterexamples for `arxiv-2303.05888`

Compiling, genuine-carrier counterexamples under standard Lean axioms for all four mathematical
discrepancies documented in `README.md#formalization-notes` for
*A Distributionally Robust Random Utility Model* (`arXiv:2303.05888v1`):

1. **Flat generator at `1` and `ρ = 0` recovery**
   (`erratum_flat_generator_zero_divergence_and_rho_zero`): Prop. 1 (Sec. 3.1)
   and Cor. 1 at `ρ = 0` fail without strict convexity at `1`.
2. **Boundary dual minimizer `λ^\star = 0` and Table 1 conjugates**
   (`erratum_boundary_lambda_zero_and_table1_conjugates`):
   (a) bounded-domain generator in `Φ` with `ρ = 2 > 1` has boundary minimizer `λ^\star = 0`
   (Lemmas 2–3, Sec. 3.3); (b) Table 1 (Sec. 3.3) pairs unnormalized
   `t log t` with `e^{s-1}` rather than `e^s - 1` for `t log t - t + 1`; (c) Table 1 omits
   `s < 1` for the Hellinger conjugate (`φ*(1) = ⊤`).
3. **Shift invariance along `1` and simplex effective domain**
   (`erratum_shift_invariance_and_simplex_domain`):
   (a) `W^{DRO}` is affine along `ℝ · 1` (Lemma 1(i) vs. Lemma 4); (b) `(W^{DRO})*` over `u ∈ U`
   is finite outside `Δ_{J+1}` while `int Δ_{J+1} = ∅` (Theorem 2); (c) MNL boundary point
   `0 ∈ Δ̃_1` is unattained by `v ↦ projU 1 (∇W(embedU 1 v))` (Theorem 3).
4. **Missing `1 / λ` exponent in the KL random coefficient model**
   (`erratum_rcm_missing_inv_lambda_exponent`): Sec. 4.2 Eq. (30).

## Source correspondence

* `Robust_RUM_March_2023_copy.tex` (`arXiv:2303.05888v1`):
  Prop. 1 (Sec. 3.1), Cor. 1 (Sec. 3.2), Table 1 (Sec. 3.3),
  Lemmas 2–3 (Sec. 3.3), Lemma 4 (Sec. 4.1), Theorems 2–3 (Sec. 4.1),
  and Sec. 4.2 Eq. (30).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2303_05888

/-! ### Shared Gumbel nominal witnesses and helper lemmas -/

section GumbelWitness

/-- Standard bivariate i.i.d. Gumbel nominal distribution on `EuclideanSpace ℝ (Fin 2)`. -/
def stdBivariateGumbel : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (Measure.pi fun _ : Fin 2 ↦ gumbelMeasure 0 1).map (WithLp.toLp 2)

/-- Standard univariate Gumbel nominal distribution on `EuclideanSpace ℝ (Fin 1)`. -/
def stdUnivariateGumbel : Measure (EuclideanSpace ℝ (Fin 1)) :=
  (gumbelMeasure 0 1).map (fun x : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x))

/-- Median `-log(log 2)` of the standard `Gumbel(0, 1)` distribution. -/
def gumbelMedian : ℝ := -Real.log (Real.log 2)

private instance instIsProbGumbel01 : IsProbabilityMeasure (gumbelMeasure 0 1) :=
  isProbabilityMeasure_gumbelMeasure zero_lt_one 0

private lemma continuous_toLp_fin (n : ℕ) :
    Continuous (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) :=
  (PiLp.homeomorph 2 (fun _ : Fin n ↦ ℝ)).symm.continuous

private lemma measurable_toLp_fin (n : ℕ) :
    Measurable (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) :=
  (continuous_toLp_fin n).measurable

private lemma isProbabilityMeasure_map_of_measurable {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) [IsProbabilityMeasure μ] {f : α → β}
    (hf : Measurable f) : IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma pi_fin2_eq_map_prod (μ : Measure ℝ) [SigmaFinite μ] :
    (Measure.pi fun _ : Fin 2 ↦ μ) = (μ.prod μ).map (fun p : ℝ × ℝ ↦ ![p.1, p.2]) := by
  refine Measure.pi_eq fun s hs ↦ ?_
  have hm : Measurable (fun p : ℝ × ℝ ↦ ![p.1, p.2]) :=
    Measurable.of_eval fun i ↦ by fin_cases i <;> fun_prop
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : ((fun p : ℝ × ℝ ↦ ![p.1, p.2]) ⁻¹' Set.univ.pi s) = s 0 ×ˢ s 1 := by
    ext p; simp [Fin.forall_fin_two]
  rw [hpre, Measure.prod_prod, Fin.prod_univ_two]

private lemma pi_fin1_eq_map (μ : Measure ℝ) [SigmaFinite μ] :
    (Measure.pi fun _ : Fin 1 ↦ μ) = μ.map (fun x : ℝ ↦ (fun _ : Fin 1 ↦ x)) := by
  refine Measure.pi_eq fun s hs ↦ ?_
  have hm : Measurable (fun x : ℝ ↦ (fun _ : Fin 1 ↦ x)) :=
    Measurable.of_eval fun _ ↦ measurable_id
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : ((fun x : ℝ ↦ (fun _ : Fin 1 ↦ x)) ⁻¹' Set.univ.pi s) = s 0 := by
    ext x; simp [Fin.forall_fin_one]
  rw [hpre, Fin.prod_univ_one]

private lemma gumbel_pos_of_open {U : Set ℝ} (hU : IsOpen U) {x : ℝ} (hx : x ∈ U) :
    0 < gumbelMeasure 0 1 U := by
  have hsupp : x ∈ (gumbelMeasure 0 1).support := by
    rw [support_gumbelMeasure zero_lt_one 0]; exact mem_univ _
  rw [Measure.mem_support_iff, Filter.frequently_smallSets] at hsupp
  obtain ⟨s, hs_sub, hs_pos⟩ := hsupp U (hU.mem_nhds hx)
  exact hs_pos.trans_le (measure_mono hs_sub)

private lemma lsc_indicator_of_continuous {f : ℝ → ℝ} (hf : Continuous f) {S : Set ℝ}
    [DecidablePred (· ∈ S)] (hS : IsClosed S) :
    LowerSemicontinuous (fun t : ℝ ↦ if t ∈ S then (f t : EReal) else ⊤) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  induction y using EReal.rec with
  | bot =>
    have hempty : (fun t : ℝ ↦ if t ∈ S then (f t : EReal) else ⊤) ⁻¹' Set.Iic ⊥ = ∅ := by
      ext t; simp only [mem_preimage, mem_Iic, le_bot_iff, mem_empty_iff_false, iff_false]
      split_ifs
      · exact EReal.coe_ne_bot _
      · exact top_ne_bot
    rw [hempty]; exact isClosed_empty
  | top =>
    have huniv : (fun t : ℝ ↦ if t ∈ S then (f t : EReal) else ⊤) ⁻¹' Set.Iic ⊤ = Set.univ := by
      ext t; simp
    rw [huniv]; exact isClosed_univ
  | coe r =>
    have heq : (fun t : ℝ ↦ if t ∈ S then (f t : EReal) else ⊤) ⁻¹' Set.Iic (r : EReal) =
        S ∩ { t : ℝ | f t ≤ r } := by
      ext t; simp only [mem_preimage, mem_Iic, mem_inter_iff, Set.mem_ofPred_eq]
      split_ifs with ht
      · norm_cast; exact ⟨fun h ↦ ⟨ht, h⟩, fun h ↦ h.2⟩
      · simp [ht]
    rw [heq]; exact hS.inter (isClosed_le hf continuous_const)

private lemma coe_ennreal_ofReal_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    ((ENNReal.ofReal r : ℝ≥0∞) : EReal) = (r : EReal) := by
  rw [EReal.coe_ennreal_ofReal, max_eq_left hr]

theorem isRumNominal_stdBivariateGumbel : IsRumNominal stdBivariateGumbel where
  isProb := by
    have hm : Measurable (fun p : ℝ × ℝ ↦ ![p.1, p.2]) :=
      Measurable.of_eval fun i ↦ by fin_cases i <;> fun_prop
    have hpi_prob : IsProbabilityMeasure (Measure.pi fun _ : Fin 2 ↦ gumbelMeasure 0 1) := by
      rw [pi_fin2_eq_map_prod]; exact isProbabilityMeasure_map_of_measurable _ hm
    exact isProbabilityMeasure_map_of_measurable _ (measurable_toLp_fin 2)
  ac_volume := by
    have h1 : gumbelMeasure 0 1 ≪ (volume : Measure ℝ) := by
      rw [gumbelMeasure_eq_withDensity 0 1]; exact withDensity_absolutelyContinuous _ _
    have hm : Measurable (fun p : ℝ × ℝ ↦ ![p.1, p.2]) :=
      Measurable.of_eval fun i ↦ by fin_cases i <;> fun_prop
    have hpi : (Measure.pi fun _ : Fin 2 ↦ gumbelMeasure 0 1) ≪
        (volume : Measure (Fin 2 → ℝ)) := by
      rw [pi_fin2_eq_map_prod, volume_pi, pi_fin2_eq_map_prod]
      exact (h1.prod h1).map hm
    rw [← (PiLp.volume_preserving_toLp (Fin 2)).map_eq]
    exact hpi.map (measurable_toLp_fin 2)
  integrable_coord j := by
    have hemp : MeasurePreserving (Function.eval j)
        (Measure.pi fun _ : Fin 2 ↦ gumbelMeasure 0 1) (gumbelMeasure 0 1) :=
      measurePreserving_eval (fun _ : Fin 2 ↦ gumbelMeasure 0 1) j
    have hid : Integrable id (gumbelMeasure 0 1) :=
      (memLp_id_gumbelMeasure 0 1 1).integrable le_rfl
    have heval : Integrable (fun x : Fin 2 → ℝ ↦ x j)
        (Measure.pi fun _ : Fin 2 ↦ gumbelMeasure 0 1) :=
      (hemp.integrable_comp hid.aestronglyMeasurable).2 hid
    exact (integrable_map_measure (PiLp.continuous_apply 2 _ j).aestronglyMeasurable
      (measurable_toLp_fin 2).aemeasurable).2 heval
  support_eq_univ := by
    ext ε
    simp only [mem_univ, iff_true]
    rw [Measure.mem_support_iff, Filter.frequently_smallSets]
    intro U hU
    obtain ⟨W, hW_sub, hW_open, hεW⟩ := mem_nhds_iff.mp hU
    have hW' : IsOpen ((WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) ⁻¹' W) :=
      hW_open.preimage (continuous_toLp_fin 2)
    obtain ⟨I, t, hIt, hIsub⟩ := isOpen_pi_iff.mp hW' ε.ofLp hεW
    let t' : Fin 2 → Set ℝ := fun i ↦ if i ∈ I then t i else Set.univ
    have hIsub' : Set.univ.pi t' ⊆
        (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) ⁻¹' W := by
      intro x hx
      refine hIsub fun i hi ↦ ?_
      have hxi : x i ∈ t' i := hx i (mem_univ i)
      dsimp [t'] at hxi; rwa [ite_eq_left (Finset.mem_coe.mp hi)] at hxi
    refine ⟨W, hW_sub, ?_⟩
    rw [stdBivariateGumbel, Measure.map_apply (measurable_toLp_fin 2) hW_open.measurableSet]
    have hpos : 0 < (Measure.pi fun _ : Fin 2 ↦ gumbelMeasure 0 1) (Set.univ.pi t') := by
      rw [Measure.pi_pi, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
      intro i _
      by_cases hi : i ∈ I
      · simp only [t', ite_eq_left hi]
        exact (gumbel_pos_of_open (hIt i hi).1 (hIt i hi).2).ne'
      · simp [t', hi]
    exact hpos.trans_le (measure_mono hIsub')

theorem isRumNominal_stdUnivariateGumbel : IsRumNominal stdUnivariateGumbel where
  isProb := by
    have hm : Measurable (fun x : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x)) :=
      (continuous_toLp_fin 1).measurable.comp (continuous_pi fun _ ↦ continuous_id).measurable
    exact isProbabilityMeasure_map_of_measurable _ hm
  ac_volume := by
    have h1 : gumbelMeasure 0 1 ≪ (volume : Measure ℝ) := by
      rw [gumbelMeasure_eq_withDensity 0 1]; exact withDensity_absolutelyContinuous _ _
    have hm1 : Measurable (fun x : ℝ ↦ (fun _ : Fin 1 ↦ x)) :=
      Measurable.of_eval fun _ ↦ measurable_id
    have hfin1 : (gumbelMeasure 0 1).map (fun x : ℝ ↦ (fun _ : Fin 1 ↦ x)) ≪
        (volume : Measure (Fin 1 → ℝ)) := by
      rw [volume_pi, pi_fin1_eq_map]; exact h1.map hm1
    rw [← (PiLp.volume_preserving_toLp (Fin 1)).map_eq, stdUnivariateGumbel,
      show (fun x : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x)) =
        (WithLp.toLp 2 : (Fin 1 → ℝ) → EuclideanSpace ℝ (Fin 1)) ∘
          (fun x : ℝ ↦ (fun _ : Fin 1 ↦ x)) from rfl,
      ← Measure.map_map (measurable_toLp_fin 1) hm1]
    exact hfin1.map (measurable_toLp_fin 1)
  integrable_coord j := by
    fin_cases j
    have hid : Integrable id (gumbelMeasure 0 1) :=
      (memLp_id_gumbelMeasure 0 1 1).integrable le_rfl
    have hm : Measurable (fun x : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x)) :=
      (continuous_toLp_fin 1).measurable.comp (continuous_pi fun _ ↦ continuous_id).measurable
    exact (integrable_map_measure (PiLp.continuous_apply 2 _ 0).aestronglyMeasurable
      hm.aemeasurable).2 hid
  support_eq_univ := by
    ext ε
    simp only [mem_univ, iff_true]
    rw [Measure.mem_support_iff, Filter.frequently_smallSets]
    intro U hU
    obtain ⟨W, hW_sub, hW_open, hεW⟩ := mem_nhds_iff.mp hU
    have hcont : Continuous (fun x : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x)) :=
      (continuous_toLp_fin 1).comp (continuous_pi fun _ ↦ continuous_id)
    have hW' : IsOpen ((fun x : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x)) ⁻¹' W) :=
      hW_open.preimage hcont
    have hmem : ε 0 ∈ (fun x : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x)) ⁻¹' W := by
      have heq : WithLp.toLp 2 (fun _ : Fin 1 ↦ ε 0) = ε := by ext i; fin_cases i; rfl
      simpa [mem_preimage, heq] using hεW
    refine ⟨W, hW_sub, ?_⟩
    rw [stdUnivariateGumbel, Measure.map_apply hcont.measurable hW_open.measurableSet]
    exact gumbel_pos_of_open hW' hmem

private lemma gumbelMeasure_Iic_median :
    gumbelMeasure 0 1 (Set.Iic gumbelMedian) = ENNReal.ofReal (1 / 2) := by
  rw [gumbelMeasure_Iic zero_lt_one 0 gumbelMedian]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hexp : Real.exp (-Real.exp (-((gumbelMedian - 0) / 1))) = 1 / 2 := by
    simp only [gumbelMedian, sub_zero, div_one, neg_neg, Real.exp_log hlog2, Real.exp_neg,
      Real.exp_log (by norm_num : (0 : ℝ) < 2), inv_eq_one_div]
  rw [hexp]

private lemma gumbelMeasure_Ioi_median :
    gumbelMeasure 0 1 (Set.Ioi gumbelMedian) = ENNReal.ofReal (1 / 2) := by
  rw [← Set.compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, gumbelMeasure_Iic_median,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
  norm_num

end GumbelWitness

/-! ### Erratum 1: Flat generator at `1` (`Prop. 1` and `Cor. 1` at `ρ = 0`) -/

section Erratum1

/-- Convex generator in `Φ` that vanishes identically on `[1/2, 3/2]`. -/
def flatPhiGen (t : ℝ) : EReal :=
  if 0 ≤ t then ((max 0 (|t - 1| - 1 / 2) : ℝ) : EReal) else ⊤

theorem isPhiDivGen_flatPhiGen : IsPhiDivGen flatPhiGen where
  convex_epigraph := by
    intro p hp q hq a b ha hb hab
    simp only [Set.mem_ofPred_eq, flatPhiGen] at hp hq ⊢
    split_ifs at hp with hp0; swap; · simp at hp
    split_ifs at hq with hq0; swap; · simp at hq
    have hpq0 : 0 ≤ (a • p + b • q).1 := add_nonneg (mul_nonneg ha hp0) (mul_nonneg hb hq0)
    rw [ite_eq_left hpq0]
    norm_cast at hp hq ⊢
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      max_le_iff] at hp hq ⊢
    refine ⟨by nlinarith [hp.1, hq.1], ?_⟩
    have htri : |a * p.1 + b * q.1 - 1| ≤ a * |p.1 - 1| + b * |q.1 - 1| := by
      rw [show a * p.1 + b * q.1 - 1 = a * (p.1 - 1) + b * (q.1 - 1) by linarith]
      exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    have hp2 : a * (|p.1 - 1| - 1 / 2) ≤ a * p.2 := mul_le_mul_of_nonneg_left hp.2 ha
    have hq2 : b * (|q.1 - 1| - 1 / 2) ≤ b * q.2 := mul_le_mul_of_nonneg_left hq.2 hb
    linarith
  closed_lsc := by
    have heq : flatPhiGen = fun t : ℝ ↦
        if t ∈ Set.Ici (0 : ℝ) then ((max 0 (|t - 1| - 1 / 2) : ℝ) : EReal) else ⊤ := rfl
    rw [heq]
    have hcont : Continuous (fun t : ℝ ↦ max 0 (|t - 1| - 1 / 2)) :=
      continuous_const.max ((continuous_abs.comp (continuous_id.sub continuous_const)).sub
        continuous_const)
    exact lsc_indicator_of_continuous hcont isClosed_Ici
  nonneg t := by
    simp only [flatPhiGen]
    split_ifs
    · exact EReal.coe_nonneg.2 (le_max_left 0 _)
    · exact le_top
  map_one := by simp [flatPhiGen]
  dom_nonneg t ht := by simp [flatPhiGen, not_le.2 ht]
  one_mem_interior_dom := by
    have hdom : { t : ℝ | flatPhiGen t ≠ ⊤ } = Set.Ici 0 := by
      ext t; simp only [Set.mem_ofPred_eq, ne_eq, mem_Ici, flatPhiGen]
      split_ifs with ht <;> simp [ht]
    rw [hdom, interior_Ici]
    exact mem_Ioi.2 zero_lt_one
  finite_at_zero := by simp [flatPhiGen]

private def flatLikelihood (ε : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if ε 0 ≤ gumbelMedian then 1 / 2 else 3 / 2

private lemma flatLikelihood_nonneg (ε : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ flatLikelihood ε := by
  dsimp [flatLikelihood]; split_ifs <;> norm_num

/-- Likelihood-ratio tilt of `stdBivariateGumbel` taking values `1/2` on `{ε 0 ≤ gumbelMedian}`
and `3/2` on `{ε 0 > gumbelMedian}`. -/
def flatPerturbedGumbel : Measure (EuclideanSpace ℝ (Fin 2)) :=
  stdBivariateGumbel.withDensity fun ε ↦ ENNReal.ofReal (flatLikelihood ε)

private lemma stdBivariateGumbel_coord0_Iic :
    stdBivariateGumbel { ε : EuclideanSpace ℝ (Fin 2) | ε 0 ≤ gumbelMedian } =
      ENNReal.ofReal (1 / 2) := by
  have hm : MeasurableSet { ε : EuclideanSpace ℝ (Fin 2) | ε 0 ≤ gumbelMedian } :=
    measurableSet_le (PiLp.continuous_apply 2 _ 0).measurable measurable_const
  rw [stdBivariateGumbel, Measure.map_apply (measurable_toLp_fin 2) hm]
  have hpre : ((WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) ⁻¹'
      { ε | ε 0 ≤ gumbelMedian }) =
      Set.univ.pi (fun i : Fin 2 ↦ if i = 0 then Set.Iic gumbelMedian else Set.univ) := by
    ext x; simp only [mem_preimage, Set.mem_ofPred_eq, mem_univ_pi]
    exact ⟨fun hx i ↦ by fin_cases i <;> simp [hx], fun hx ↦ by simpa using hx 0⟩
  rw [hpre, Measure.pi_pi, Fin.prod_univ_two]
  simp [gumbelMeasure_Iic_median]

private lemma isProbabilityMeasure_flatPerturbedGumbel :
    IsProbabilityMeasure flatPerturbedGumbel := by
  refine ⟨?_⟩
  have : IsProbabilityMeasure stdBivariateGumbel := isRumNominal_stdBivariateGumbel.isProb
  let A : Set (EuclideanSpace ℝ (Fin 2)) := { ε | ε 0 ≤ gumbelMedian }
  have hA : MeasurableSet A :=
    measurableSet_le (PiLp.continuous_apply 2 _ 0).measurable measurable_const
  have hAc : stdBivariateGumbel Aᶜ = ENNReal.ofReal (1 / 2) := by
    rw [prob_compl_eq_one_sub hA, stdBivariateGumbel_coord0_Iic,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
    norm_num
  have hfn : (fun ε ↦ ENNReal.ofReal (flatLikelihood ε)) =
      fun ε ↦ A.indicator (fun _ ↦ ENNReal.ofReal (1 / 2)) ε +
        Aᶜ.indicator (fun _ ↦ ENNReal.ofReal (3 / 2)) ε := by
    funext ε; by_cases hε : ε ∈ A
    · have h0 : ε 0 ≤ gumbelMedian := hε; simp [A, flatLikelihood, hε, h0]
    · have h0 : ¬ ε 0 ≤ gumbelMedian := hε; simp [A, flatLikelihood, hε, h0]
  rw [flatPerturbedGumbel, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, hfn,
    lintegral_add_left (measurable_const.indicator hA),
    lintegral_indicator_const hA, lintegral_indicator_const hA.compl,
    stdBivariateGumbel_coord0_Iic, hAc,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private lemma sup'_fin2_vecCons (x y : ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (fun j : Fin 2 ↦ ![x, y] j) = max x y := by
  apply le_antisymm
  · rw [Finset.sup'_le_iff]; intro j _; fin_cases j <;> simp
  · exact max_le (Finset.le_sup' (fun j : Fin 2 ↦ ![x, y] j) (Finset.mem_univ 0))
      (Finset.le_sup' (fun j : Fin 2 ↦ ![x, y] j) (Finset.mem_univ 1))

private lemma integral_lt_of_add_const_on {ν : Measure ℝ} [IsFiniteMeasure ν] {f g : ℝ → ℝ}
    (hf : Integrable f ν) (hg : Integrable g ν) (hle : ∀ᵐ x ∂ν, f x ≤ g x)
    {S : Set ℝ} (hS : MeasurableSet S) (hS_pos : 0 < ν S) {c : ℝ} (hc : 0 < c)
    (hS_gap : ∀ x ∈ S, f x + c ≤ g x) :
    ∫ x, f x ∂ν < ∫ x, g x ∂ν := by
  rw [← sub_pos, ← integral_sub hg hf]
  have hdiff : Integrable (fun x ↦ g x - f x) ν := hg.sub hf
  rw [← integral_add_compl hS hdiff]
  have hnonneg : 0 ≤ ∫ x in Sᶜ, (g x - f x) ∂ν :=
    setIntegral_nonneg_ae hS.compl (hle.mono fun x hx _ ↦ sub_nonneg.2 hx)
  have hpos_S : 0 < ∫ x in S, (g x - f x) ∂ν := by
    have hconst : ∫ _ in S, c ∂ν = ν.real S * c := by rw [setIntegral_const, smul_eq_mul]
    have hreal_pos : 0 < ν.real S := ENNReal.toReal_pos hS_pos.ne' (measure_ne_top ν S)
    calc 0 < ν.real S * c := mul_pos hreal_pos hc
      _ = ∫ _ in S, c ∂ν := hconst.symm
      _ ≤ ∫ x in S, (g x - f x) ∂ν :=
        setIntegral_mono_on (integrableOn_const (measure_ne_top ν S)) hdiff.integrableOn hS
          fun x hx ↦ by linarith [hS_gap x hx]
  linarith

/-- **Erratum 1 (`Prop. 1` and `Cor. 1` at `ρ = 0`)**: For `flatPhiGen ∈ Φ` (vanishing on
`[1/2, 3/2]`) and `stdBivariateGumbel`, `flatPerturbedGumbel` satisfies `G ≪ F`, `G ≠ F`,
`D_φ(G ‖ F) = 0`, and `W^{DRO}(0) > W(0)` at `ρ = 0`. -/
theorem erratum_flat_generator_zero_divergence_and_rho_zero :
    IsRumNominal stdBivariateGumbel ∧
    IsPhiDivGen flatPhiGen ∧
    IsProbabilityMeasure flatPerturbedGumbel ∧
    flatPerturbedGumbel ≪ stdBivariateGumbel ∧
    flatPerturbedGumbel ≠ stdBivariateGumbel ∧
    phiDivergence flatPhiGen flatPerturbedGumbel stdBivariateGumbel = 0 ∧
    ((rumSurplus stdBivariateGumbel 0 : ℝ) : EReal) <
      droSurplus flatPhiGen stdBivariateGumbel 0 0 := by
  have hF : IsRumNominal stdBivariateGumbel := isRumNominal_stdBivariateGumbel
  have : IsProbabilityMeasure stdBivariateGumbel := hF.isProb
  have : IsProbabilityMeasure flatPerturbedGumbel := isProbabilityMeasure_flatPerturbedGumbel
  have hac : flatPerturbedGumbel ≪ stdBivariateGumbel := withDensity_absolutelyContinuous _ _
  let A : Set (EuclideanSpace ℝ (Fin 2)) := { ε | ε 0 ≤ gumbelMedian }
  have hA : MeasurableSet A :=
    measurableSet_le (PiLp.continuous_apply 2 _ 0).measurable measurable_const
  have hL_meas : Measurable (fun ε ↦ ENNReal.ofReal (flatLikelihood ε)) :=
    ENNReal.measurable_ofReal.comp (Measurable.ite hA measurable_const measurable_const)
  have hL_nn : Measurable (fun ε ↦ (flatLikelihood ε).toNNReal) :=
    Measurable.real_toNNReal (Measurable.ite hA measurable_const measurable_const)
  have hne : flatPerturbedGumbel ≠ stdBivariateGumbel := by
    intro heq
    have h1 := congrArg (fun m : Measure (EuclideanSpace ℝ (Fin 2)) ↦ m A) heq
    have heqOn : Set.EqOn (fun ε ↦ ENNReal.ofReal (flatLikelihood ε))
        (fun _ ↦ ENNReal.ofReal (1 / 2)) A := fun ε hε ↦ by
      have h0 : ε 0 ≤ gumbelMedian := hε; simp [flatLikelihood, h0]
    rw [flatPerturbedGumbel, withDensity_apply _ hA, setLIntegral_congr_fun hA heqOn,
      setLIntegral_const, stdBivariateGumbel_coord0_Iic,
      ← ENNReal.ofReal_mul (by norm_num)] at h1
    norm_num at h1
  have hrn : flatPerturbedGumbel.rnDeriv stdBivariateGumbel =ᵐ[stdBivariateGumbel]
      fun ε ↦ ENNReal.ofReal (flatLikelihood ε) :=
    Measure.rnDeriv_withDensity stdBivariateGumbel hL_meas
  have hdiv0 : phiDivergence flatPhiGen flatPerturbedGumbel stdBivariateGumbel = 0 := by
    rw [phiDivergence_of_ac flatPhiGen hac]
    have hae : (fun ε ↦ erealToENNReal
        (flatPhiGen (flatPerturbedGumbel.rnDeriv stdBivariateGumbel ε).toReal))
        =ᵐ[stdBivariateGumbel] fun _ ↦ 0 := by
      filter_upwards [hrn] with ε hε
      have hnn := flatLikelihood_nonneg ε
      rw [hε, ENNReal.toReal_ofReal hnn]; dsimp [flatPhiGen]; rw [ite_eq_left hnn]
      dsimp [flatLikelihood]; split_ifs <;> simp <;> norm_num
    rw [lintegral_congr_ae hae, lintegral_zero]
  have hint0 : Integrable (surplusKernel 0) stdBivariateGumbel :=
    integrable_surplusKernel_of_coords stdBivariateGumbel hF.integrable_coord 0
  have hintG : Integrable (surplusKernel 0) flatPerturbedGumbel := by
    rw [flatPerturbedGumbel, integrable_withDensity_iff hL_meas
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine (hint0.norm.const_mul (3 / 2 : ℝ)).mono'
      (hint0.aestronglyMeasurable.mul (ENNReal.measurable_toReal.comp hL_meas).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ε ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, ENNReal.toReal_ofReal (flatLikelihood_nonneg ε),
      abs_of_nonneg (flatLikelihood_nonneg ε), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    dsimp [flatLikelihood]; split_ifs <;> norm_num
  have hmemU : flatPerturbedGumbel ∈ uncertaintySet flatPhiGen stdBivariateGumbel 0 := by
    rw [mem_uncertaintySet_iff]; exact ⟨inferInstance, hac, by simp [hdiv0]⟩
  have hsurp_lt :
      rumSurplus stdBivariateGumbel 0 < ∫ ε, surplusKernel 0 ε ∂flatPerturbedGumbel := by
    have hL_coe : (fun ε ↦ ENNReal.ofReal (flatLikelihood ε)) =
        fun ε ↦ ((flatLikelihood ε).toNNReal : ℝ≥0∞) := rfl
    rw [rumSurplus_apply, flatPerturbedGumbel, hL_coe, integral_withDensity_eq_integral_smul hL_nn]
    have hsmul : (fun ε ↦ (flatLikelihood ε).toNNReal • surplusKernel 0 ε) =
        fun ε ↦ surplusKernel 0 ε +
          (1 / 2 : ℝ) * (if ε 0 ≤ gumbelMedian then (-1 : ℝ) else 1) * surplusKernel 0 ε := by
      funext ε
      rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (flatLikelihood_nonneg ε)]
      dsimp [flatLikelihood]; split_ifs <;> ring
    rw [hsmul]
    have hint_diff : Integrable (fun ε ↦
        (1 / 2 : ℝ) * (if ε 0 ≤ gumbelMedian then (-1 : ℝ) else 1) * surplusKernel 0 ε)
        stdBivariateGumbel := by
      refine (hint0.norm.const_mul (1 / 2 : ℝ)).mono' ?_ (Filter.Eventually.of_forall fun ε ↦ ?_)
      · exact ((Measurable.ite hA measurable_const measurable_const).const_mul
          (1 / 2 : ℝ)).aestronglyMeasurable.mul hint0.aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have h1 : |if ε 0 ≤ gumbelMedian then (-1 : ℝ) else 1| = 1 := by split_ifs <;> norm_num
        rw [h1, mul_one, Real.norm_eq_abs]
    rw [integral_add hint0 hint_diff]
    suffices hpos_diff : 0 < ∫ ε,
        (1 / 2 : ℝ) * (if ε 0 ≤ gumbelMedian then (-1 : ℝ) else 1) * surplusKernel 0 ε
        ∂stdBivariateGumbel by linarith
    have hm_vec : Measurable (fun p : ℝ × ℝ ↦ ![p.1, p.2]) :=
      Measurable.of_eval fun i ↦ by fin_cases i <;> fun_prop
    have hprod_map : stdBivariateGumbel =
        ((gumbelMeasure 0 1).prod (gumbelMeasure 0 1)).map
          (fun p : ℝ × ℝ ↦ WithLp.toLp 2 ![p.1, p.2]) := by
      rw [stdBivariateGumbel, pi_fin2_eq_map_prod,
        Measure.map_map (measurable_toLp_fin 2) hm_vec]; rfl
    let hpair : ℝ × ℝ → ℝ := fun p ↦
      (1 / 2 : ℝ) * (if p.1 ≤ gumbelMedian then (-1 : ℝ) else 1) * max p.1 p.2
    have hmap_meas : Measurable (fun p : ℝ × ℝ ↦ WithLp.toLp 2 ![p.1, p.2]) :=
      (measurable_toLp_fin 2).comp hm_vec
    have hint_diff_map : Integrable (fun ε ↦
        (1 / 2 : ℝ) * (if ε 0 ≤ gumbelMedian then (-1 : ℝ) else 1) * surplusKernel 0 ε)
        (((gumbelMeasure 0 1).prod (gumbelMeasure 0 1)).map
          (fun p : ℝ × ℝ ↦ WithLp.toLp 2 ![p.1, p.2])) := hprod_map ▸ hint_diff
    have hpair_int : Integrable hpair ((gumbelMeasure 0 1).prod (gumbelMeasure 0 1)) := by
      have hcomp := (integrable_map_measure hint_diff_map.aestronglyMeasurable
        hmap_meas.aemeasurable).1 hint_diff_map
      refine hcomp.congr (Filter.Eventually.of_forall fun p ↦ ?_)
      dsimp [hpair]; rw [surplusKernel_def]; simp only [PiLp.zero_apply, zero_add]
      change (1 / 2 * if p.1 ≤ gumbelMedian then -1 else 1) *
        Finset.univ.sup' Finset.univ_nonempty (fun j : Fin 2 ↦ ![p.1, p.2] j) = _
      rw [sup'_fin2_vecCons]
    rw [hprod_map, integral_map hmap_meas.aemeasurable hint_diff_map.aestronglyMeasurable]
    have hrewrite : (fun p : ℝ × ℝ ↦
        (1 / 2 : ℝ) * (if (WithLp.toLp 2 ![p.1, p.2]) 0 ≤ gumbelMedian
          then (-1 : ℝ) else 1) *
          surplusKernel 0 (WithLp.toLp 2 ![p.1, p.2])) = hpair := by
      funext p; dsimp [hpair]; rw [surplusKernel_def]; simp only [PiLp.zero_apply, zero_add]
      change (1 / 2 * if p.1 ≤ gumbelMedian then -1 else 1) *
        Finset.univ.sup' Finset.univ_nonempty (fun j : Fin 2 ↦ ![p.1, p.2] j) = _
      rw [sup'_fin2_vecCons]
    rw [hrewrite, integral_prod hpair hpair_int]
    let μ := gumbelMeasure 0 1
    let g : ℝ → ℝ := fun x ↦ ∫ y, max x y ∂μ
    have hg_eq : (fun x ↦ ∫ y, hpair (x, y) ∂μ) =
        fun x ↦ (1 / 2 : ℝ) * ((if x ≤ gumbelMedian then (-1 : ℝ) else 1) * g x) := by
      funext x
      dsimp [hpair, g]
      rw [integral_const_mul ((1 / 2 : ℝ) * (if x ≤ gumbelMedian then (-1 : ℝ) else 1))
        (fun y ↦ max x y), mul_assoc]
    rw [hg_eq, integral_const_mul (1 / 2 : ℝ)
      (fun x ↦ (if x ≤ gumbelMedian then (-1 : ℝ) else 1) * g x)]
    suffices hpos_g : 0 < ∫ x, (if x ≤ gumbelMedian then (-1 : ℝ) else 1) * g x ∂μ by positivity
    have hid : Integrable id μ := (memLp_id_gumbelMeasure 0 1 1).integrable le_rfl
    have habs_y : Integrable (fun y : ℝ ↦ |y|) μ := hid.norm
    have hg_int_max (x : ℝ) : Integrable (fun y ↦ max x y) μ := by
      refine ((integrable_const |x|).add habs_y).mono'
        (measurable_const.max measurable_id).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, Pi.add_apply, abs_le]
      exact ⟨by linarith [neg_abs_le x, le_max_left x y, abs_nonneg y],
        max_le (by linarith [le_abs_self x, abs_nonneg y])
          (by linarith [le_abs_self y, abs_nonneg x])⟩
    have hg_mono : Monotone g := fun x₁ x₂ hx ↦
      integral_mono (hg_int_max x₁) (hg_int_max x₂) fun y ↦ max_le_max_right y hx
    have hg_int : Integrable g μ := by
      refine ((integrable_const (∫ y, |y| ∂μ)).add habs_y).mono'
        hg_mono.measurable.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, Pi.add_apply]
      calc |g x| ≤ ∫ y, |max x y| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ y, (|x| + |y|) ∂μ :=
          integral_mono (hg_int_max x).abs ((integrable_const |x|).add habs_y) fun y ↦ by
            rw [abs_le]
            exact ⟨by linarith [neg_abs_le x, le_max_left x y, abs_nonneg y],
              max_le (by linarith [le_abs_self x, abs_nonneg y])
                (by linarith [le_abs_self y, abs_nonneg x])⟩
        _ = (∫ y, |y| ∂μ) + |x| := by
          rw [integral_add (integrable_const |x|) habs_y, integral_const, probReal_univ,
            smul_eq_mul, one_mul, add_comm]
    let B : Set ℝ := Set.Iic gumbelMedian
    have hB : MeasurableSet B := measurableSet_Iic
    have hsplit : (fun x ↦ (if x ≤ gumbelMedian then (-1 : ℝ) else 1) * g x) =
        fun x ↦ Bᶜ.indicator g x - B.indicator g x := by
      funext x
      by_cases hx : x ∈ B
      · have hx' : x ≤ gumbelMedian := hx
        simp only [hx', ↓reduceIte, hx, Set.indicator_of_mem, Set.notMem_compl_iff,
          Set.indicator_of_notMem, zero_sub, neg_mul, one_mul]
      · have hx' : ¬ x ≤ gumbelMedian := hx
        simp only [hx', ↓reduceIte, hx, not_false_eq_true, Set.indicator_of_notMem,
          Set.mem_compl_iff, Set.indicator_of_mem, sub_zero, one_mul]
    rw [hsplit, integral_sub (hg_int.indicator hB.compl) (hg_int.indicator hB),
      integral_indicator hB.compl, integral_indicator hB, sub_pos]
    have hle_left : ∫ x in B, g x ∂μ ≤ (1 / 2 : ℝ) * g gumbelMedian := by
      calc ∫ x in B, g x ∂μ ≤ ∫ _ in B, g gumbelMedian ∂μ :=
            setIntegral_mono_on hg_int.integrableOn (integrableOn_const (measure_ne_top μ B)) hB
              fun x hx ↦ hg_mono hx
        _ = (1 / 2 : ℝ) * g gumbelMedian := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, gumbelMeasure_Iic_median,
              ENNReal.toReal_ofReal (by norm_num)]
    have hlt_right : (1 / 2 : ℝ) * g gumbelMedian < ∫ x in Bᶜ, g x ∂μ := by
      have hconst_eq : (1 / 2 : ℝ) * g gumbelMedian = ∫ _ in Bᶜ, g gumbelMedian ∂μ := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Set.compl_Iic,
          gumbelMeasure_Ioi_median, ENNReal.toReal_ofReal (by norm_num)]
      rw [hconst_eq]
      refine integral_lt_of_add_const_on
        (integrableOn_const (measure_ne_top μ Bᶜ)) hg_int.integrableOn
        ?_ (S := Set.Ioi (gumbelMedian + 1)) isOpen_Ioi.measurableSet ?_
        (by norm_num : (0 : ℝ) < 1 / 2) (fun x hx ↦ ?_)
      · rw [ae_restrict_iff' hB.compl]
        exact Filter.Eventually.of_forall fun x hx ↦ by
          rw [Set.compl_Iic, mem_Ioi] at hx; exact hg_mono hx.le
      · rw [Measure.restrict_apply isOpen_Ioi.measurableSet]
        have hsub : Set.Ioi (gumbelMedian + 1) ∩ Bᶜ = Set.Ioi (gumbelMedian + 1) := by
          ext x; simp [B]
        rw [hsub]
        exact gumbel_pos_of_open isOpen_Ioi (by linarith : gumbelMedian + 1 < gumbelMedian + 2)
      · have hx' : gumbelMedian + 1 < x := hx
        have hdiff_int : Integrable (fun y ↦ max x y - max gumbelMedian y) μ :=
          (hg_int_max x).sub (hg_int_max gumbelMedian)
        have hsub_eq : ∫ y, (max x y - max gumbelMedian y) ∂μ = g x - g gumbelMedian :=
          integral_sub (hg_int_max x) (hg_int_max gumbelMedian)
        rw [← integral_add_compl hB hdiff_int] at hsub_eq
        have hnn_Bc : 0 ≤ ∫ y in Bᶜ, (max x y - max gumbelMedian y) ∂μ :=
          setIntegral_nonneg hB.compl fun y _ ↦
            sub_nonneg.2 (max_le_max_right y (by linarith))
        have hge_B : (1 / 2 : ℝ) ≤ ∫ y in B, (max x y - max gumbelMedian y) ∂μ := by
          calc (1 / 2 : ℝ) = ∫ _ in B, (1 : ℝ) ∂μ := by
                rw [setIntegral_const, smul_eq_mul, Measure.real, gumbelMeasure_Iic_median,
                  ENNReal.toReal_ofReal (by norm_num), mul_one]
            _ ≤ ∫ y in B, (max x y - max gumbelMedian y) ∂μ :=
                setIntegral_mono_on (integrableOn_const (measure_ne_top μ B)) hdiff_int.integrableOn
                  hB fun y hy ↦ by
                    have hy' : y ≤ gumbelMedian := hy
                    rw [max_eq_left hy', max_eq_left (by linarith)]
                    linarith
        linarith
    linarith
  refine ⟨hF, isPhiDivGen_flatPhiGen, inferInstance, hac, hne, hdiv0, ?_⟩
  rw [droSurplus_def]
  exact (EReal.coe_lt_coe_iff.2 hsurp_lt).trans_le
    (le_iSup₂ (f := fun G (_ : G ∈ { G ∈ uncertaintySet flatPhiGen stdBivariateGumbel 0 |
      Integrable (surplusKernel 0) G }) ↦ ((∫ ε, surplusKernel 0 ε ∂G : ℝ) : EReal))
      flatPerturbedGumbel ⟨hmemU, hintG⟩)

end Erratum1

/-! ### Erratum 2: Boundary dual minimizer `λ^\star = 0` and Table 1 conjugates -/

section Erratum2

/-- Lower-semicircular generator in `Φ` with bounded effective domain `[0, 2]`. -/
def circPhiGen (t : ℝ) : EReal :=
  if t ∈ Set.Icc (0 : ℝ) 2 then ((1 - Real.sqrt (1 - (t - 1) ^ 2) : ℝ) : EReal) else ⊤

/-- Unnormalized KL generator `t ↦ t log t` on `[0, ∞)` (with `0 log 0 = 0`). -/
def klUnnormPhiGen (t : ℝ) : EReal :=
  if 0 ≤ t then ((t * Real.log t : ℝ) : EReal) else ⊤

/-- Normalized KL generator `t ↦ t log t - t + 1` on `[0, ∞)`. -/
def klNormPhiGen (t : ℝ) : EReal :=
  if 0 ≤ t then ((t * Real.log t - t + 1 : ℝ) : EReal) else ⊤

/-- Hellinger generator `t ↦ (√t - 1)^2` on `[0, ∞)`. -/
def hellingerPhiGen (t : ℝ) : EReal :=
  if 0 ≤ t then (((Real.sqrt t - 1) ^ 2 : ℝ) : EReal) else ⊤

private lemma circPhiGen_val_nonneg (t : ℝ) : 0 ≤ 1 - Real.sqrt (1 - (t - 1) ^ 2) := by
  have hsq : 0 ≤ (t - 1) ^ 2 := sq_nonneg _
  have hle : Real.sqrt (1 - (t - 1) ^ 2) ≤ 1 := Real.sqrt_le_iff.2 ⟨zero_le_one, by linarith⟩
  linarith

private lemma circPhiGen_ne_top {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 2) : circPhiGen t ≠ ⊤ := by
  dsimp [circPhiGen]; rw [ite_eq_left ht]; exact EReal.coe_ne_top _

theorem isPhiDivGen_circPhiGen : IsPhiDivGen circPhiGen where
  convex_epigraph := by
    intro p hp q hq a b ha hb hab
    simp only [Set.mem_ofPred_eq, circPhiGen] at hp hq ⊢
    split_ifs at hp with hp0; swap; · simp at hp
    split_ifs at hq with hq0; swap; · simp at hq
    have hpq0 : (a • p + b • q).1 ∈ Set.Icc (0 : ℝ) 2 := convex_Icc (0 : ℝ) 2 hp0 hq0 ha hb hab
    rw [ite_eq_left hpq0]
    norm_cast at hp hq ⊢
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hp hq ⊢
    have hiff : ∀ t y : ℝ, t ∈ Set.Icc (0 : ℝ) 2 →
        (1 - Real.sqrt (1 - (t - 1) ^ 2) ≤ y ↔ (t - 1) ^ 2 + (max 0 (1 - y)) ^ 2 ≤ 1) := by
      intro t y ht
      have hdisc : 0 ≤ 1 - (t - 1) ^ 2 := by nlinarith [ht.1, ht.2]
      by_cases hy : 1 ≤ y
      · rw [max_eq_left (by linarith)]
        have hsqrt : 0 ≤ Real.sqrt (1 - (t - 1) ^ 2) := Real.sqrt_nonneg _
        constructor <;> intro _ <;> nlinarith [ht.1, ht.2]
      · push Not at hy
        rw [max_eq_right (by linarith),
          show 1 - Real.sqrt (1 - (t - 1) ^ 2) ≤ y ↔
            1 - y ≤ Real.sqrt (1 - (t - 1) ^ 2) from ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
          Real.le_sqrt (by linarith) hdisc]
        constructor <;> intro h <;> linarith
    rw [hiff _ _ hp0] at hp; rw [hiff _ _ hq0] at hq
    rw [hiff (a * p.1 + b * q.1) (a * p.2 + b * q.2) (by
      simpa [Prod.fst_add, Prod.smul_fst, smul_eq_mul] using hpq0)]
    have hmax_le : max 0 (1 - (a * p.2 + b * q.2)) ≤
        a * max 0 (1 - p.2) + b * max 0 (1 - q.2) := by
      refine max_le
        (add_nonneg (mul_nonneg ha (le_max_left _ _)) (mul_nonneg hb (le_max_left _ _))) ?_
      have h1 : 1 - p.2 ≤ max 0 (1 - p.2) := le_max_right _ _
      have h2 : 1 - q.2 ≤ max 0 (1 - q.2) := le_max_right _ _
      nlinarith
    have hsq_max : (max 0 (1 - (a * p.2 + b * q.2))) ^ 2 ≤
        (a * max 0 (1 - p.2) + b * max 0 (1 - q.2)) ^ 2 :=
      pow_le_pow_left₀ (le_max_left _ _) hmax_le 2
    have hquad_x : (a * p.1 + b * q.1 - 1) ^ 2 ≤ a * (p.1 - 1) ^ 2 + b * (q.1 - 1) ^ 2 := by
      have hid : a * (p.1 - 1) ^ 2 + b * (q.1 - 1) ^ 2 - (a * p.1 + b * q.1 - 1) ^ 2 =
          a * b * (p.1 - q.1) ^ 2 := by
        calc a * (p.1 - 1) ^ 2 + b * (q.1 - 1) ^ 2 - (a * p.1 + b * q.1 - 1) ^ 2
            = (a + b) * (a * (p.1 - 1) ^ 2 + b * (q.1 - 1) ^ 2) -
                (a * p.1 + b * q.1 - (a + b)) ^ 2 := by rw [hab, one_mul]
          _ = a * b * (p.1 - q.1) ^ 2 := by ring
      have : 0 ≤ a * b * (p.1 - q.1) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
      linarith
    have hquad_z : (a * max 0 (1 - p.2) + b * max 0 (1 - q.2)) ^ 2 ≤
        a * (max 0 (1 - p.2)) ^ 2 + b * (max 0 (1 - q.2)) ^ 2 := by
      have hid : a * (max 0 (1 - p.2)) ^ 2 + b * (max 0 (1 - q.2)) ^ 2 -
          (a * max 0 (1 - p.2) + b * max 0 (1 - q.2)) ^ 2 =
          a * b * (max 0 (1 - p.2) - max 0 (1 - q.2)) ^ 2 := by
        calc a * (max 0 (1 - p.2)) ^ 2 + b * (max 0 (1 - q.2)) ^ 2 -
            (a * max 0 (1 - p.2) + b * max 0 (1 - q.2)) ^ 2
            = (a + b) * (a * (max 0 (1 - p.2)) ^ 2 + b * (max 0 (1 - q.2)) ^ 2) -
                (a * max 0 (1 - p.2) + b * max 0 (1 - q.2)) ^ 2 := by rw [hab, one_mul]
          _ = a * b * (max 0 (1 - p.2) - max 0 (1 - q.2)) ^ 2 := by ring
      have : 0 ≤ a * b * (max 0 (1 - p.2) - max 0 (1 - q.2)) ^ 2 :=
        mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
      linarith
    nlinarith
  closed_lsc := lsc_indicator_of_continuous
    (continuous_const.sub (Real.continuous_sqrt.comp
      (continuous_const.sub ((continuous_id.sub continuous_const).pow 2))))
    isClosed_Icc
  nonneg t := by
    simp only [circPhiGen]; split_ifs
    · exact EReal.coe_nonneg.2 (circPhiGen_val_nonneg t)
    · exact le_top
  map_one := by simp [circPhiGen]
  dom_nonneg t ht := by dsimp [circPhiGen]; rw [ite_eq_right fun h ↦ absurd h.1 (not_le.2 ht)]
  one_mem_interior_dom := by
    have hdom : { t : ℝ | circPhiGen t ≠ ⊤ } = Set.Icc (0 : ℝ) 2 := by
      ext t; simp only [Set.mem_ofPred_eq, ne_eq]
      exact ⟨fun h ↦ by_contra fun hnot ↦ h (by dsimp [circPhiGen]; rw [ite_eq_right hnot]),
        circPhiGen_ne_top⟩
    rw [hdom, interior_Icc]; exact ⟨by norm_num, by norm_num⟩
  finite_at_zero := circPhiGen_ne_top (by simp)

private lemma perspConj_circPhiGen_zero (y : ℝ) :
    perspConj circPhiGen 0 y = ((2 * max 0 y : ℝ) : EReal) := by
  apply le_antisymm
  · rw [perspConj_def]; refine iSup_le fun t ↦ ?_
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 2
    · rw [ite_eq_right (circPhiGen_ne_top ht)]
      simp only [EReal.coe_zero, zero_mul, sub_zero, EReal.coe_le_coe_iff]
      rcases le_total y 0 with hy | hy
      · rw [max_eq_left hy, mul_zero]; exact mul_nonpos_of_nonneg_of_nonpos ht.1 hy
      · rw [max_eq_right hy]; exact mul_le_mul_of_nonneg_right ht.2 hy
    · have heq : circPhiGen t = ⊤ := by dsimp [circPhiGen]; rw [ite_eq_right ht]
      rw [ite_eq_left heq]; exact bot_le
  · rcases le_total 0 y with hy | hy
    · have h2 := le_perspConj circPhiGen (t := 2) (circPhiGen_ne_top (by simp)) 0 y
      simpa [max_eq_right hy] using h2
    · have h0 := le_perspConj circPhiGen (t := 0) (circPhiGen_ne_top (by simp)) 0 y
      simpa [max_eq_left hy] using h0

private lemma perspConj_circPhiGen_sub_ge (lam y : ℝ) :
    ((|y| - lam : ℝ) : EReal) ≤ perspConj circPhiGen lam y - (y : EReal) := by
  have hval0 : circPhiGen 0 = (1 : EReal) := by
    dsimp [circPhiGen]; rw [ite_eq_left (by simp)]; norm_num
  have hval2 : circPhiGen 2 = (1 : EReal) := by
    dsimp [circPhiGen]; rw [ite_eq_left (by simp)]; norm_num
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy]
    have ht2 := le_perspConj circPhiGen (t := 2) (circPhiGen_ne_top (by simp)) lam y
    rw [hval2] at ht2
    refine le_trans ?_ (EReal.sub_le_sub ht2 (le_refl (y : EReal)))
    norm_cast; ring_nf; exact le_rfl
  · rw [abs_of_nonpos hy]
    have ht0 := le_perspConj circPhiGen (t := 0) (circPhiGen_ne_top (by simp)) lam y
    rw [hval0] at ht0
    refine le_trans ?_ (EReal.sub_le_sub ht0 (le_refl (y : EReal)))
    norm_cast; ring_nf; exact le_rfl

private lemma real_sub_one_le_mul_log {r : ℝ} (hr : 0 < r) : r - 1 ≤ r * Real.log r := by
  have h := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hr) hr.le
  have hmul : r * (1 - r⁻¹) = r - 1 := by rw [mul_sub, mul_one, mul_inv_cancel₀ hr.ne']
  linarith

private lemma phiConj_klUnnormPhiGen (s : ℝ) :
    phiConj klUnnormPhiGen s = ((Real.exp (s - 1) : ℝ) : EReal) := by
  apply le_antisymm
  · rw [phiConj_apply]; refine iSup_le fun t ↦ ?_
    by_cases ht : 0 ≤ t
    · simp only [klUnnormPhiGen, ite_eq_left ht]; norm_cast
      rcases eq_or_lt_of_le ht with rfl | ht_pos
      · simp [Real.exp_nonneg]
      · set r : ℝ := t / Real.exp (s - 1)
        have hr_pos : 0 < r := div_pos ht_pos (Real.exp_pos _)
        have ht_eq : t = r * Real.exp (s - 1) := (div_mul_cancel₀ t (Real.exp_pos _).ne').symm
        have h1 := real_sub_one_le_mul_log hr_pos
        conv_lhs => rw [ht_eq, Real.log_mul hr_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
        have hid : r * Real.exp (s - 1) * s - r * Real.exp (s - 1) * (Real.log r + (s - 1)) =
            Real.exp (s - 1) * (r - r * Real.log r) := by ring
        rw [hid]; nlinarith [Real.exp_pos (s - 1)]
    · simp [klUnnormPhiGen, ht]
  · rw [phiConj_apply]; refine le_iSup_of_le (Real.exp (s - 1)) ?_
    simp only [klUnnormPhiGen, ite_eq_left (Real.exp_pos _).le, Real.log_exp]
    norm_cast; ring_nf; exact le_rfl

private lemma phiConj_klNormPhiGen (s : ℝ) :
    phiConj klNormPhiGen s = ((Real.exp s - 1 : ℝ) : EReal) := by
  apply le_antisymm
  · rw [phiConj_apply]; refine iSup_le fun t ↦ ?_
    by_cases ht : 0 ≤ t
    · simp only [klNormPhiGen, ite_eq_left ht]; norm_cast
      rcases eq_or_lt_of_le ht with rfl | ht_pos
      · simp; linarith [Real.add_one_le_exp s, Real.exp_pos s]
      · set r : ℝ := t / Real.exp s
        have hr_pos : 0 < r := div_pos ht_pos (Real.exp_pos _)
        have ht_eq : t = r * Real.exp s := (div_mul_cancel₀ t (Real.exp_pos _).ne').symm
        have h1 := real_sub_one_le_mul_log hr_pos
        conv_lhs => rw [ht_eq, Real.log_mul hr_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
        have hid : r * Real.exp s * s - (r * Real.exp s * (Real.log r + s) - r * Real.exp s + 1) =
            Real.exp s * (r - r * Real.log r) - 1 := by ring
        rw [hid]; nlinarith [Real.exp_pos s]
    · simp [klNormPhiGen, ht]
  · rw [phiConj_apply]; refine le_iSup_of_le (Real.exp s) ?_
    simp only [klNormPhiGen, ite_eq_left (Real.exp_pos _).le, Real.log_exp]
    norm_cast; ring_nf; exact le_rfl

/-- **Erratum 2 (`Lemmas 2–3` and `Table 1`)**:
(a) For `circPhiGen ∈ Φ` supported on `[0, 2]` and `ρ = 2 > 1` on `stdUnivariateGumbel`, the unique
dual minimizer lies on the boundary `λ^\star = 0` (`(0, gumbelMedian)` strictly beats every
`(lam, mu)` with `lam > 0`); (b) `klUnnormPhiGen` has conjugate `e^{s-1}` while `klNormPhiGen`
has conjugate `e^s - 1` (distinct at `s = 0`); (c) `hellingerPhiGen` has `φ*(1) = ⊤`. -/
theorem erratum_boundary_lambda_zero_and_table1_conjugates :
    IsRumNominal stdUnivariateGumbel ∧
    IsPhiDivGen circPhiGen ∧
    (∀ lam y : ℝ, 0 ≤ lam → perspConj circPhiGen lam y ≤ ((2 * max 0 y + lam : ℝ) : EReal)) ∧
    (∀ lam mu : ℝ, 0 < lam →
      dualObj circPhiGen stdUnivariateGumbel 2 0 0 gumbelMedian <
        dualObj circPhiGen stdUnivariateGumbel 2 0 lam mu) ∧
    (∀ s : ℝ, phiConj klUnnormPhiGen s = ((Real.exp (s - 1) : ℝ) : EReal)) ∧
    (∀ s : ℝ, phiConj klNormPhiGen s = ((Real.exp s - 1 : ℝ) : EReal)) ∧
    phiConj klUnnormPhiGen 0 ≠ phiConj klNormPhiGen 0 ∧
    phiConj hellingerPhiGen 1 = ⊤ := by
  have hF : IsRumNominal stdUnivariateGumbel := isRumNominal_stdUnivariateGumbel
  have hpersp_ub : ∀ lam y : ℝ, 0 ≤ lam →
      perspConj circPhiGen lam y ≤ ((2 * max 0 y + lam : ℝ) : EReal) := by
    intro lam y hlam; rw [perspConj_def]; refine iSup_le fun t ↦ ?_
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 2
    · rw [ite_eq_right (circPhiGen_ne_top ht)]; dsimp [circPhiGen]; rw [ite_eq_left ht]; norm_cast
      have hphi_nn := circPhiGen_val_nonneg t
      have hty : t * y ≤ 2 * max 0 y := by
        rcases le_total y 0 with hy | hy
        · rw [max_eq_left hy, mul_zero]; exact mul_nonpos_of_nonneg_of_nonpos ht.1 hy
        · rw [max_eq_right hy]; exact mul_le_mul_of_nonneg_right ht.2 hy
      nlinarith
    · have heq : circPhiGen t = ⊤ := by dsimp [circPhiGen]; rw [ite_eq_right ht]
      rw [ite_eq_left heq]; exact bot_le
  have hdual_min : ∀ lam mu : ℝ, 0 < lam →
      dualObj circPhiGen stdUnivariateGumbel 2 0 0 gumbelMedian <
        dualObj circPhiGen stdUnivariateGumbel 2 0 lam mu := by
    intro lam mu hlam
    let μ := gumbelMeasure 0 1
    let emb : ℝ → EuclideanSpace ℝ (Fin 1) := fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x)
    have hid : Integrable id μ := (memLp_id_gumbelMeasure 0 1 1).integrable le_rfl
    have hm_lp : Measurable emb :=
      (continuous_toLp_fin 1).measurable.comp (continuous_pi fun _ ↦ continuous_id).measurable
    have hsurp0 : ∀ x : ℝ, surplusKernel 0 (emb x) = x := fun x ↦ by
      rw [surplusKernel_def]; simp [emb]
    have habs_eq (c : ℝ) : ∀ z : ℝ, 2 * max 0 (z - c) - (z - c) = |z - c| := fun z ↦ by
      rcases le_total 0 (z - c) with h | h
      · rw [max_eq_right h, abs_of_nonneg h]; ring
      · rw [max_eq_left h, abs_of_nonpos h]; ring
    have h0_eq : dualObj circPhiGen stdUnivariateGumbel 2 0 0 gumbelMedian =
        ((rumSurplus stdUnivariateGumbel 0 + ∫ x, |x - gumbelMedian| ∂μ : ℝ) : EReal) := by
      rw [dualObj_def, stdUnivariateGumbel, zero_mul, zero_add]
      have hmeas0 : Measurable fun ε : EuclideanSpace ℝ (Fin 1) ↦
          erealToENNReal (perspConj circPhiGen 0 (surplusKernel 0 ε - gumbelMedian) -
            ((surplusKernel 0 ε - gumbelMedian : ℝ) : EReal)) := by
        have hfun : (fun ε : EuclideanSpace ℝ (Fin 1) ↦
            erealToENNReal (perspConj circPhiGen 0 (surplusKernel 0 ε - gumbelMedian) -
              ((surplusKernel 0 ε - gumbelMedian : ℝ) : EReal))) =
            fun ε ↦ ENNReal.ofReal |surplusKernel 0 ε - gumbelMedian| := by
          funext ε; rw [perspConj_circPhiGen_zero, ← EReal.coe_sub, erealToENNReal_coe, habs_eq]
        rw [hfun]; fun_prop
      rw [lintegral_map hmeas0 hm_lp]
      have hcomp : (fun x : ℝ ↦
          erealToENNReal (perspConj circPhiGen 0 (surplusKernel 0 (emb x) - gumbelMedian) -
            ((surplusKernel 0 (emb x) - gumbelMedian : ℝ) : EReal))) =
          fun x ↦ ENNReal.ofReal |x - gumbelMedian| := by
        funext x
        rw [hsurp0, perspConj_circPhiGen_zero, ← EReal.coe_sub, erealToENNReal_coe, habs_eq]
      have habs_int : Integrable (fun x ↦ |x - gumbelMedian|) μ :=
        (hid.sub (integrable_const gumbelMedian)).abs
      rw [hcomp, ← ofReal_integral_eq_lintegral_ofReal habs_int
        (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _),
        coe_ennreal_ofReal_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _), ← EReal.coe_add]
    have hmed_le : ∫ x, |x - gumbelMedian| ∂μ ≤ ∫ x, |x - mu| ∂μ := by
      let B : Set ℝ := Set.Iic gumbelMedian
      have hB : MeasurableSet B := measurableSet_Iic
      have hpt : ∀ x : ℝ,
          |x - gumbelMedian| + (if x ≤ gumbelMedian then mu - gumbelMedian else gumbelMedian - mu) ≤
            |x - mu| := by
        intro x; by_cases hx : x ≤ gumbelMedian
        · rw [ite_eq_left hx, abs_of_nonpos (by linarith)]; linarith [neg_abs_le (x - mu)]
        · rw [ite_eq_right hx, abs_of_nonneg (by linarith)]; linarith [le_abs_self (x - mu)]
      have hfn : (fun x ↦ if x ≤ gumbelMedian then mu - gumbelMedian else gumbelMedian - mu) =
          fun x ↦ B.indicator (fun _ ↦ mu - gumbelMedian) x +
            Bᶜ.indicator (fun _ ↦ gumbelMedian - mu) x := by
        funext x; by_cases hx : x ∈ B
        · have hx' : x ≤ gumbelMedian := hx
          simp only [hx', ↓reduceIte, hx, Set.indicator_of_mem, Set.notMem_compl_iff,
            Set.indicator_of_notMem, add_zero]
        · have hx' : ¬ x ≤ gumbelMedian := hx
          simp only [hx', ↓reduceIte, hx, not_false_eq_true, Set.indicator_of_notMem,
            Set.mem_compl_iff, Set.indicator_of_mem, zero_add]
      have hint_step : Integrable
          (fun x ↦ if x ≤ gumbelMedian then mu - gumbelMedian else gumbelMedian - mu) μ := by
        rw [hfn]
        exact ((integrable_const _).indicator hB).add ((integrable_const _).indicator hB.compl)
      have hstep_zero : ∫ x,
          (if x ≤ gumbelMedian then mu - gumbelMedian else gumbelMedian - mu) ∂μ = 0 := by
        rw [hfn, integral_add ((integrable_const _).indicator hB)
          ((integrable_const _).indicator hB.compl),
          integral_indicator_const (mu - gumbelMedian) hB,
          integral_indicator_const (gumbelMedian - mu) hB.compl,
          smul_eq_mul, smul_eq_mul, Measure.real, Measure.real, gumbelMeasure_Iic_median,
          Set.compl_Iic, gumbelMeasure_Ioi_median, ENNReal.toReal_ofReal (by norm_num)]
        ring
      have habs1 : Integrable (fun x ↦ |x - gumbelMedian|) μ := (hid.sub (integrable_const _)).abs
      have habs2 : Integrable (fun x ↦ |x - mu|) μ := (hid.sub (integrable_const _)).abs
      calc ∫ x, |x - gumbelMedian| ∂μ
          = ∫ x, (|x - gumbelMedian| +
              (if x ≤ gumbelMedian then mu - gumbelMedian else gumbelMedian - mu)) ∂μ := by
            rw [integral_add habs1 hint_step, hstep_zero, add_zero]
        _ ≤ ∫ x, |x - mu| ∂μ := integral_mono (habs1.add hint_step) habs2 hpt
    have hlb_lin : ((ENNReal.ofReal ((∫ x, |x - mu| ∂μ) - lam) : ℝ≥0∞) : EReal) ≤
        ((∫⁻ ε, erealToENNReal (perspConj circPhiGen lam (surplusKernel 0 ε - mu) -
          ((surplusKernel 0 ε - mu : ℝ) : EReal)) ∂stdUnivariateGumbel : ℝ≥0∞) : EReal) := by
      rw [EReal.coe_ennreal_le_coe_ennreal_iff]
      have hmeas_lb : Measurable fun ε : EuclideanSpace ℝ (Fin 1) ↦
          ENNReal.ofReal (max 0 (|surplusKernel 0 ε - mu| - lam)) := by fun_prop
      have hpt_lb : ∀ ε : EuclideanSpace ℝ (Fin 1),
          ENNReal.ofReal (max 0 (|surplusKernel 0 ε - mu| - lam)) ≤
            erealToENNReal (perspConj circPhiGen lam (surplusKernel 0 ε - mu) -
              ((surplusKernel 0 ε - mu : ℝ) : EReal)) := by
        intro ε; rcases le_total (|surplusKernel 0 ε - mu| - lam) 0 with hle0 | hge0
        · rw [max_eq_left hle0, ENNReal.ofReal_zero]; exact bot_le
        · rw [max_eq_right hge0, ← erealToENNReal_coe]
          exact erealToENNReal_mono (EReal.coe_nonneg.2 hge0) (perspConj_circPhiGen_sub_ge lam _)
      refine (lintegral_mono hpt_lb).trans' ?_
      rw [stdUnivariateGumbel, lintegral_map hmeas_lb hm_lp]
      have hcomp_lb : (fun x : ℝ ↦
          ENNReal.ofReal (max 0 (|surplusKernel 0 (emb x) - mu| - lam))) =
          fun x ↦ ENNReal.ofReal (max 0 (|x - mu| - lam)) := by funext x; rw [hsurp0]
      rw [hcomp_lb]
      have habs_mu : Integrable (fun x ↦ |x - mu|) μ := (hid.sub (integrable_const mu)).abs
      have hint_max : Integrable (fun x : ℝ ↦ max 0 (|x - mu| - lam)) μ :=
        (integrable_const (0 : ℝ)).sup (habs_mu.sub (integrable_const lam))
      rw [← ofReal_integral_eq_lintegral_ofReal hint_max
        (Filter.Eventually.of_forall fun _ ↦ le_max_left _ _)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc (∫ x, |x - mu| ∂μ) - lam
          = ∫ x, (|x - mu| - lam) ∂μ := by
            rw [integral_sub habs_mu (integrable_const lam), integral_const,
              probReal_univ, one_smul]
        _ ≤ ∫ x, max 0 (|x - mu| - lam) ∂μ :=
            integral_mono (habs_mu.sub (integrable_const lam)) hint_max fun _ ↦ le_max_right _ _
    have hcoe_ofReal (r : ℝ) : (r : EReal) ≤ ((ENNReal.ofReal r : ℝ≥0∞) : EReal) := by
      rcases le_total r 0 with hr | hr
      · rw [ENNReal.ofReal_of_nonpos hr]; exact EReal.coe_le_coe_iff.2 hr
      · exact (coe_ennreal_ofReal_of_nonneg hr).symm.le
    rw [h0_eq, dualObj_def]
    calc ((rumSurplus stdUnivariateGumbel 0 + ∫ x, |x - gumbelMedian| ∂μ : ℝ) : EReal)
        < ((lam * 2 + rumSurplus stdUnivariateGumbel 0 +
            ((∫ x, |x - mu| ∂μ) - lam) : ℝ) : EReal) := by rw [EReal.coe_lt_coe_iff]; linarith
      _ = ((lam * 2 + rumSurplus stdUnivariateGumbel 0 : ℝ) : EReal) +
            (((∫ x, |x - mu| ∂μ) - lam : ℝ) : EReal) := by rw [EReal.coe_add]
      _ ≤ ((lam * 2 + rumSurplus stdUnivariateGumbel 0 : ℝ) : EReal) +
            ((ENNReal.ofReal ((∫ x, |x - mu| ∂μ) - lam) : ℝ≥0∞) : EReal) :=
          add_le_add_right (hcoe_ofReal _) _
      _ ≤ ((lam * 2 + rumSurplus stdUnivariateGumbel 0 : ℝ) : EReal) +
            ((∫⁻ ε, erealToENNReal (perspConj circPhiGen lam (surplusKernel 0 ε - mu) -
              ((surplusKernel 0 ε - mu : ℝ) : EReal)) ∂stdUnivariateGumbel : ℝ≥0∞) : EReal) :=
          add_le_add_right hlb_lin _
  have hkl_ne : phiConj klUnnormPhiGen 0 ≠ phiConj klNormPhiGen 0 := by
    rw [phiConj_klUnnormPhiGen 0, phiConj_klNormPhiGen 0, Real.exp_zero, sub_self,
      ne_eq, EReal.coe_eq_coe_iff]
    exact ne_of_gt (Real.exp_pos _)
  have hhell : phiConj hellingerPhiGen 1 = ⊤ := by
    by_contra htop
    have hge0 : ((0 : ℝ) : EReal) ≤ phiConj hellingerPhiGen 1 := by
      rw [phiConj_apply]; refine le_iSup_of_le 1 ?_; simp [hellingerPhiGen]
    set M : ℝ := (phiConj hellingerPhiGen 1).toReal
    have hM_eq : phiConj hellingerPhiGen 1 = (M : EReal) :=
      (EReal.coe_toReal htop (ne_of_gt ((EReal.bot_lt_coe 0).trans_le hge0))).symm
    have hM0 : 0 ≤ M := EReal.coe_le_coe_iff.1 (hM_eq ▸ hge0)
    set k : ℝ := max 1 (|M| + 2)
    have hk0 : 0 ≤ k := zero_le_one.trans (le_max_left 1 _)
    have hstep : (((k ^ 2) * 1 : ℝ) : EReal) - hellingerPhiGen (k ^ 2) ≤
        ⨆ t : ℝ, ((t * 1 : ℝ) : EReal) - hellingerPhiGen t :=
      le_iSup_of_le (k ^ 2) (le_refl _)
    rw [← phiConj_apply, hM_eq] at hstep
    simp only [hellingerPhiGen, ite_eq_left (sq_nonneg k)] at hstep
    rw [Real.sqrt_sq hk0] at hstep
    norm_cast at hstep
    have hkM : |M| + 2 ≤ k := le_max_right _ _
    linarith [le_abs_self M]
  exact ⟨hF, isPhiDivGen_circPhiGen, hpersp_ub, hdual_min, phiConj_klUnnormPhiGen,
    phiConj_klNormPhiGen, hkl_ne, hhell⟩

end Erratum2

/-! ### Erratum 3: Shift invariance along `1`, full-space conjugate domain, and boundary MNL -/

section Erratum3

private lemma droSurplus_add_smul_ones_uncond {J : ℕ} (φ : ℝ → EReal)
    (F : Measure (EuclideanSpace ℝ (Fin (J + 1)))) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin (J + 1))) (c : ℝ) :
    droSurplus φ F ρ (u + c • onesVec J) = droSurplus φ F ρ u + (c : EReal) := by
  let S : Set (Measure (EuclideanSpace ℝ (Fin (J + 1)))) :=
    { G ∈ uncertaintySet φ F ρ | Integrable (surplusKernel 0) G }
  have hterm : ∀ G ∈ S,
      ((∫ ε, surplusKernel (u + c • onesVec J) ε ∂G : ℝ) : EReal) =
        ((∫ ε, surplusKernel u ε ∂G : ℝ) : EReal) + (c : EReal) := by
    intro G hG
    have : IsProbabilityMeasure G := (mem_uncertaintySet_iff.1 hG.1).1
    have hint : Integrable (surplusKernel u) G := (integrable_surplusKernel_iff_zero G u).2 hG.2
    have hfun : (fun ε ↦ surplusKernel (u + c • onesVec J) ε) = fun ε ↦ surplusKernel u ε + c :=
      funext fun ε ↦ surplusKernel_add_smul_ones u ε c
    rw [hfun, integral_add hint (integrable_const c), integral_const, probReal_univ,
      smul_eq_mul, one_mul, EReal.coe_add]
  apply le_antisymm
  · rw [droSurplus_def]; refine iSup₂_le fun G hG ↦ ?_; rw [hterm G hG]
    refine add_le_add_left ?_ _; rw [droSurplus_def]
    exact le_iSup₂ (f := fun G (_ : G ∈ S) ↦ ((∫ ε, surplusKernel u ε ∂G : ℝ) : EReal)) G hG
  · have hsub : droSurplus φ F ρ u ≤ droSurplus φ F ρ (u + c • onesVec J) + ((-c : ℝ) : EReal) := by
      rw [droSurplus_def]; refine iSup₂_le fun G hG ↦ ?_
      have h1 : ((∫ ε, surplusKernel u ε ∂G : ℝ) : EReal) =
          ((∫ ε, surplusKernel (u + c • onesVec J) ε ∂G : ℝ) : EReal) + ((-c : ℝ) : EReal) := by
        rw [hterm G hG, add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero]
      rw [h1]; refine add_le_add_left ?_ _; rw [droSurplus_def]
      exact le_iSup₂ (f := fun G (_ : G ∈ S) ↦
        ((∫ ε, surplusKernel (u + c • onesVec J) ε ∂G : ℝ) : EReal)) G hG
    calc droSurplus φ F ρ u + (c : EReal)
        ≤ (droSurplus φ F ρ (u + c • onesVec J) + ((-c : ℝ) : EReal)) + (c : EReal) :=
          add_le_add_left hsub _
      _ = droSurplus φ F ρ (u + c • onesVec J) := by
          rw [add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero]

/-- Vector `(-1, 1) ∈ ℝ^2` lying outside `fullSimplex 1` whose inner product on `utilSubspace 1`
coincides with `(0, 1) ∈ fullSimplex 1`. -/
def pOutsideSimplex : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (Fin.cons (-1 : ℝ) (fun _ : Fin 1 ↦ (1 : ℝ)))

/-- **Erratum 3 (`Lemma 4` and `Theorems 2–3`)**:
(a) `droSurplus` is affine along `ℝ • onesVec 1`;
(b) `pOutsideSimplex = (-1, 1) ∉ fullSimplex 1` has finite conjugate on `utilSubspace 1`, while
`interior (fullSimplex 1) = ∅` in `EuclideanSpace ℝ (Fin 2)`;
(c) `0 ∈ reducedSimplex 1` is not in `Set.range (fun v ↦ projU 1 (∇mnlSurplus 1 (embedU 1 v)))`. -/
theorem erratum_shift_invariance_and_simplex_domain :
    (∀ (φ : ℝ → EReal) (F : Measure (EuclideanSpace ℝ (Fin 2))) (ρ c : ℝ),
      droSurplus φ F ρ (0 + c • onesVec 1) = droSurplus φ F ρ 0 + (c : EReal)) ∧
    pOutsideSimplex ∉ fullSimplex 1 ∧
    interior (fullSimplex 1) = (∅ : Set (EuclideanSpace ℝ (Fin 2))) ∧
    (∀ (φ : ℝ → EReal) (F : Measure (EuclideanSpace ℝ (Fin 2))) (ρ : ℝ),
      φ 1 = 0 → IsRumNominal F → 0 ≤ ρ →
        (⨆ u ∈ (utilSubspace 1 : Set (EuclideanSpace ℝ (Fin 2))),
          (((⟪u, pOutsideSimplex⟫_ℝ : ℝ) : EReal) - droSurplus φ F ρ u)) < ⊤) ∧
    (0 : EuclideanSpace ℝ (Fin 1)) ∈ reducedSimplex 1 ∧
    (0 : EuclideanSpace ℝ (Fin 1)) ∉ Set.range (fun v : EuclideanSpace ℝ (Fin 1) ↦
      projU 1 (gradient (mnlSurplus (1 : ℝ)) (embedU 1 v))) := by
  refine ⟨fun φ F ρ c ↦ droSurplus_add_smul_ones_uncond φ F ρ 0 c, ?_, ?_, ?_, ?_, ?_⟩
  · intro hp; have h0 := (mem_fullSimplex_iff.1 hp).1 0; simp [pOutsideSimplex] at h0; linarith
  · rw [eq_empty_iff_forall_notMem]
    intro p hp
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hp
    obtain ⟨δ, hδ_pos, hball⟩ := hp
    set q : EuclideanSpace ℝ (Fin 2) := p + (δ / 2) • onesVec 1
    have hdist : dist q p < δ := by
      rw [dist_eq_norm, show q - p = (δ / 2) • onesVec 1 by simp [q],
        norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have hnorm_ones : ‖onesVec 1‖ = Real.sqrt 2 := by
        rw [PiLp.norm_eq_of_L2]; simp [onesVec_apply]
      rw [hnorm_ones]
      nlinarith [(Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)).2 (by norm_num : (2 : ℝ) < 2 ^ 2)]
    have hsum_q := (mem_fullSimplex_iff.1 (hball hdist)).2
    have hsum_p := (mem_fullSimplex_iff.1 (hball (Metric.mem_ball_self hδ_pos))).2
    simp only [q, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, onesVec_apply, mul_one,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hsum_q hsum_p
    linarith
  · intro φ F ρ hφ1 hF hρ
    have : IsProbabilityMeasure F := hF.isProb
    have hint0 : Integrable (surplusKernel 0) F :=
      integrable_surplusKernel_of_coords F hF.integrable_coord 0
    have hF_mem : F ∈ { G ∈ uncertaintySet φ F ρ | Integrable (surplusKernel 0) G } := by
      refine ⟨mem_uncertaintySet_iff.2 ⟨hF.isProb, Measure.AbsolutelyContinuous.rfl, ?_⟩, hint0⟩
      rw [phiDivergence_of_ac φ Measure.AbsolutelyContinuous.rfl]
      have hae : (fun ε ↦ erealToENNReal (φ (F.rnDeriv F ε).toReal)) =ᵐ[F] fun _ ↦ 0 := by
        filter_upwards [F.rnDeriv_self] with ε hε; simp [hε, hφ1]
      rw [lintegral_congr_ae hae, lintegral_zero]; exact bot_le
    let C : ℝ := -∫ ε, ε 1 ∂F
    refine lt_of_le_of_lt (iSup₂_le fun u hu ↦ ?_) (EReal.coe_lt_top C)
    have hu0 : u 0 = 0 := mem_utilSubspace_iff.1 hu
    have hinner : ⟪u, pOutsideSimplex⟫_ℝ = u 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [pOutsideSimplex, hu0]
    have hrum_lb : u 1 + ∫ ε, ε 1 ∂F ≤ rumSurplus F u := by
      rw [rumSurplus_apply]
      calc u 1 + ∫ ε, ε 1 ∂F
          = ∫ ε, (u 1 + ε 1) ∂F := by
            rw [integral_add (integrable_const _) (hF.integrable_coord 1),
              integral_const, probReal_univ, smul_eq_mul, one_mul]
        _ ≤ ∫ ε, surplusKernel u ε ∂F :=
            integral_mono ((integrable_const _).add (hF.integrable_coord 1))
              ((integrable_surplusKernel_iff_zero F u).2 hint0) fun ε ↦ le_surplusKernel u ε 1
    have hdro_lb : ((rumSurplus F u : ℝ) : EReal) ≤ droSurplus φ F ρ u := by
      rw [rumSurplus_apply, droSurplus_def]
      exact le_iSup₂ (f := fun G (_ : G ∈ { G ∈ uncertaintySet φ F ρ |
        Integrable (surplusKernel 0) G }) ↦ ((∫ ε, surplusKernel u ε ∂G : ℝ) : EReal)) F hF_mem
    have hdiff_le : (((⟪u, pOutsideSimplex⟫_ℝ : ℝ) : EReal) - ((rumSurplus F u : ℝ) : EReal)) ≤
        (C : EReal) := by
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff, hinner]; dsimp [C]; linarith
    exact (EReal.sub_le_sub (le_refl _) hdro_lb).trans hdiff_le
  · rw [mem_reducedSimplex_iff]; refine ⟨fun i ↦ by fin_cases i; simp, by simp⟩
  · rintro ⟨v, hv⟩
    dsimp only at hv
    have hgrad := (hasGradientAt_mnlSurplus (by norm_num : (0 : ℝ) < 1) (embedU 1 v)).gradient
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) hv
    rw [hgrad, projU_apply, PiLp.zero_apply] at h0
    simp only [mnlChoiceProb_def] at h0
    have hpos :
        0 < Real.exp (embedU 1 v (Fin.succ 0) / 1) / ∑ l : Fin 2, Real.exp (embedU 1 v l / 1) :=
      div_pos (Real.exp_pos _) (Finset.sum_pos (fun l _ ↦ Real.exp_pos _) Finset.univ_nonempty)
    linarith

end Erratum3

/-! ### Erratum 4: Missing `1 / λ` exponent in Sec. 4.2 Eq. (30) -/

section Erratum4

/-- True KL dual inner objective `λ log E_{F_e}[(∑_j exp((u_j + (Z e)_j)/T))^{T / λ}]` for an
equal-weight two-point shock `e ∈ {e₀, e₁}`. -/
def rcmTrueKlInner (J : ℕ) (T lam : ℝ) (u : EuclideanSpace ℝ (Fin (J + 1)))
    (Z : ℝ → EuclideanSpace ℝ (Fin (J + 1))) (e₀ e₁ : ℝ) : ℝ :=
  lam * Real.log
    ((1 / 2 : ℝ) * (∑ j : Fin (J + 1), Real.exp ((u j + Z e₀ j) / T)) ^ (T / lam) +
     (1 / 2 : ℝ) * (∑ j : Fin (J + 1), Real.exp ((u j + Z e₁ j) / T)) ^ (T / lam))

/-- Paper's Sec. 4.2 Eq. (30) inner objective
`λ log E_{F_e}[(∑_j exp((u_j + (Z e)_j)/T))^T]` omitting the `1 / λ` power. -/
def rcmPaperEq40Inner (J : ℕ) (T lam : ℝ) (u : EuclideanSpace ℝ (Fin (J + 1)))
    (Z : ℝ → EuclideanSpace ℝ (Fin (J + 1))) (e₀ e₁ : ℝ) : ℝ :=
  lam * Real.log
    ((1 / 2 : ℝ) * (∑ j : Fin (J + 1), Real.exp ((u j + Z e₀ j) / T)) ^ T +
     (1 / 2 : ℝ) * (∑ j : Fin (J + 1), Real.exp ((u j + Z e₁ j) / T)) ^ T)

/-- **Erratum 4 (`Sec. 4.2 Eq. (30)`)**: For `J = 1`, `T = 1`, `λ = 2`, `u = 0`, `Z(e) = (0, e)`,
and a two-point shock `e ∈ {0, log 4}` with weights `(1/2, 1/2)`, the true KL dual term
`2 log ((√2 + √5)/2)` is strictly smaller than Eq. (30)'s `2 log (7/2)`. -/
theorem erratum_rcm_missing_inv_lambda_exponent :
    let Z : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun e ↦ WithLp.toLp 2 (Fin.cons (0 : ℝ) (fun _ : Fin 1 ↦ e))
    rcmTrueKlInner 1 1 2 0 Z 0 (Real.log 4) <
      rcmPaperEq40Inner 1 1 2 0 Z 0 (Real.log 4) := by
  dsimp only [rcmTrueKlInner, rcmPaperEq40Inner]
  let z0 : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (Fin.cons (0 : ℝ) (fun _ : Fin 1 ↦ (0 : ℝ)))
  let z1 : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (Fin.cons (0 : ℝ) (fun _ : Fin 1 ↦ Real.log 4))
  let s0 : ℝ := ∑ j : Fin 2, Real.exp (((0 : EuclideanSpace ℝ (Fin 2)) j + z0 j) / 1)
  let s1 : ℝ := ∑ j : Fin 2, Real.exp (((0 : EuclideanSpace ℝ (Fin 2)) j + z1 j) / 1)
  have hsum0 : s0 = 2 := by dsimp [s0, z0]; simp [Fin.sum_univ_two]; norm_num
  have hsum1 : s1 = 5 := by
    dsimp [s1, z1]; simp [Fin.sum_univ_two, Real.exp_log (by norm_num : (0 : ℝ) < 4)]; norm_num
  change 2 * Real.log ((1 / 2 : ℝ) * s0 ^ ((1 : ℝ) / 2) + (1 / 2 : ℝ) * s1 ^ ((1 : ℝ) / 2)) <
    2 * Real.log ((1 / 2 : ℝ) * s0 ^ (1 : ℝ) + (1 / 2 : ℝ) * s1 ^ (1 : ℝ))
  rw [hsum0, hsum1, rpow_one, rpow_one, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  have hsqrt2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)).2 (by norm_num)
  have hsqrt5 : Real.sqrt 5 < 5 := (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 5)).2 (by norm_num)
  have hpos : 0 < (1 / 2 : ℝ) * Real.sqrt 2 + (1 / 2 : ℝ) * Real.sqrt 5 := by positivity
  have hlt : (1 / 2 : ℝ) * Real.sqrt 2 + (1 / 2 : ℝ) * Real.sqrt 5 <
      (1 / 2 : ℝ) * 2 + (1 / 2 : ℝ) * 5 := by linarith
  exact mul_lt_mul_of_pos_left (Real.log_lt_log hpos hlt) (by norm_num)

end Erratum4

attribute [nolint defsWithUnderscore] klNormPhiGen klUnnormPhiGen flatPhiGen hellingerPhiGen
  circPhiGen stdUnivariateGumbel stdBivariateGumbel flatPerturbedGumbel gumbelMedian
  pOutsideSimplex rcmPaperEq40Inner rcmTrueKlInner

end Papers.arxiv_2303_05888

end

end
