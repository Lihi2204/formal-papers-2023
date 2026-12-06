module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Lukas Igelbrink, Jasper Ischebeck,
   "Ancestral reproductive bias in continuous time branching trees under various sampling
   schemes", arXiv:2309.05998, https://arxiv.org/abs/2309.05998, DOI:
   https://doi.org/10.1007/s00285-024-02105-9. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_05998.UniformAncestral
public import TauCeti.Probability.Distributions.Exponential.Basic

import PaperLib.Probability.BranchingProcess.BellmanHarrisMarkov
import Papers.arxiv_2309_05998.ConditionedMarker
import TauCeti.Probability.Independence.InfinitePi

/-!
# Marginal Mixture, Rate Bias, and Specializations of Uniform Ancestral Sampling

Formalization of Corollary 2.2, the ancestral reproductive rate bias
(Equation (2.2)), the exponential specialization (`\mu = \mathrm{Exp}(r)`), and the
discrete-time Galton–Watson specialization (`\mu = \delta_1`) in Section 2
(`II.tex:170-196`) of Jan Lukas Igelbrink and Jasper Ischebeck, *Ancestral reproductive bias in
continuous-time branching trees under various sampling schemes* (`arXiv:2309.05998v2`,
`II.tex`).

## Main declarations

- `Papers.arxiv_2309_05998.measure_bhUnif_lineage_marginal_eq`,
  `Papers.arxiv_2309_05998.cond_bhUnif_lineage_marginal_eq`,
  `Papers.arxiv_2309_05998.map_bhUnifMaxMarker_restrict_pos`,
  `Papers.arxiv_2309_05998.cond_bhUnifMaxMarker_pos`: marginal/conditioned laws
  and densities of `S`.
- `Papers.arxiv_2309_05998.bhRateBias`, `Papers.arxiv_2309_05998.bhRateBias_nonneg`,
  `Papers.arxiv_2309_05998.bhRateBias_le_one`,
  `Papers.arxiv_2309_05998.bhRateBias_eq_integral_cond_bhUnifMaxMarker`: rate bias
  (Equation (2.2)).
- `Papers.arxiv_2309_05998.bhPGF_nnrealExpMeasure_zero_lt_one`,
  `Papers.arxiv_2309_05998.measure_bhUnif_lineage_nnrealExpMeasure`,
  `Papers.arxiv_2309_05998.cond_bhUnif_lineage_marginal_nnrealExpMeasure`,
  `Papers.arxiv_2309_05998.bhRateBias_mul_exp_rate_eq_integral_cond`: exponential-lifetime
  specializations (`μ = nnrealExpMeasure r`, `II.tex:176-184`).
- `Papers.arxiv_2309_05998.ae_length_bhUnifPicked_dirac_one`,
  `Papers.arxiv_2309_05998.measure_bhUnif_dirac_one_natCast`,
  `Papers.arxiv_2309_05998.measure_bhUnif_dirac_one_natCast_of_pos`,
  `Papers.arxiv_2309_05998.exists_bhUnif_witness`: discrete-time specialization (`μ = δ_1`) and
  concrete supercritical witness.

## Source correspondence

- `II.tex`: Section 2 (Corollary 2.2, Equation (2.2),
  `II.tex:170-196`).

## Formalization Notes

- `II.tex:183` writes `F_T'(s) / (1 - F_t(0))` for `F_T'(s) / (1 - F_T(0))` (Equation (2.2));
  `Papers.arxiv_2309_05998.cond_bhUnifMaxMarker_pos` uses `1 - bhPGF ν μ T 0`.
- `II.tex:191-195` omits `J = n` on the left-hand side; `(bhUnifPicked n ω).length = n` holds a.s.
  on `{0 < bhPopSize ω.1 n}` (`Papers.arxiv_2309_05998.ae_length_bhUnifPicked_dirac_one`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal MeasureTheory

namespace Papers.arxiv_2309_05998

open ProbabilityTheory TauCeti.Probability

/-! ### 3. Marginal mixture, marker density, rate bias, discrete specialization, and witness -/

section CorollariesAndRateBias

private lemma bhPopCount_lt_top_of_zero_lt_bhPopSize {ω : List ℕ → ℕ × ℝ≥0} {t : ℝ≥0}
    (hpos : 0 < bhPopSize ω t) : bhPopCount ω t < ⊤ := by
  by_contra hnot
  have htop : bhPopCount ω t = ⊤ := top_le_iff.mp (not_lt.mp hnot)
  rw [bhPopSize_def, htop, ENNReal.toReal_top, Nat.floor_zero] at hpos; exact hpos.false

private lemma measurable_prod_bhPGF_renewal (ν : Measure ℕ) (μ : Measure ℝ≥0)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (T : ℝ≥0) (j : ℕ) (ℓ : Fin j → ℕ) :
    Measurable fun p : (ℕ → ℝ≥0) × ℝ ↦
      ∏ i : Fin j, ENNReal.ofReal ((bhPGF ν μ (T - bhRenewalVec j p.1 i) p.2) ^ (ℓ i - 1)) := by
  refine Finset.measurable_prod _ fun i _ ↦ ?_
  have hm_t : Measurable fun p : (ℕ → ℝ≥0) × ℝ ↦ T - bhRenewalVec j p.1 i :=
    measurable_const.sub ((measurable_pi_apply i).comp ((measurable_bhRenewalVec j).comp
      measurable_fst))
  exact (((measurable_uncurry_bhPGF ν μ).comp (hm_t.prodMk measurable_snd)).pow_const
    (ℓ i - 1)).ennreal_ofReal

private lemma measure_bhUnifMaxMarker_cond {ω₁ : List ℕ → ℕ × ℝ≥0} {T : ℝ≥0}
    (hpos : 0 < bhPopSize ω₁ T) (hfin : bhPopCount ω₁ T < ⊤) {B : Set ℝ} (hB : MeasurableSet B) :
    (Measure.infinitePi fun _ : List ℕ ↦ uniformMeasure 0 1)
        {ω₂ | bhUnifMaxMarker T (ω₁, ω₂) ∈ B} =
      ∫⁻ s in B ∩ Ioc (0 : ℝ) 1,
        ENNReal.ofReal ((bhPopSize ω₁ T : ℝ) * s ^ (bhPopSize ω₁ T - 1)) := by
  let P₂ : Measure (List ℕ → ℝ) := Measure.infinitePi fun _ : List ℕ ↦ uniformMeasure 0 1
  have hpart : {ω₂ : List ℕ → ℝ | bhUnifMaxMarker T (ω₁, ω₂) ∈ B} =
      ⋃ u ∈ bhAliveFinset ω₁ T,
        {ω₂ | bhUnifPicked T (ω₁, ω₂) = u ∧ bhUnifMaxMarker T (ω₁, ω₂) ∈ B} := by
    ext ω₂; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    exact ⟨fun hm ↦ ⟨bhUnifPicked T (ω₁, ω₂), bhUnifPicked_mem_bhAliveFinset hpos, rfl, hm⟩,
      fun ⟨_, _, _, hm⟩ ↦ hm⟩
  have hdisj : (bhAliveFinset ω₁ T : Set (List ℕ)).PairwiseDisjoint
      fun u ↦ {ω₂ | bhUnifPicked T (ω₁, ω₂) = u ∧ bhUnifMaxMarker T (ω₁, ω₂) ∈ B} :=
    fun u _ v _ huv ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ huv (h1.1.symm.trans h2.1)
  rw [hpart, measure_biUnion_finset hdisj fun u _ ↦
      ((measurableSet_bhUnifPicked_eq T u).inter ((measurable_bhUnifMaxMarker T) hB)).preimage
        measurable_prodMk_left]
  have hterm : ∀ u ∈ bhAliveFinset ω₁ T,
      P₂ {ω₂ | bhUnifPicked T (ω₁, ω₂) = u ∧ bhUnifMaxMarker T (ω₁, ω₂) ∈ B} =
        ∫⁻ s in B ∩ Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ (bhPopSize ω₁ T - 1)) := fun u hu ↦
    measure_bhUnifPicked_and_bhUnifMaxMarker_cond hpos hfin hu hB
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_bhAliveFinset_eq_bhPopSize hfin,
    nsmul_eq_mul, ← lintegral_const_mul _ (by fun_prop)]
  refine setLIntegral_congr_fun (hB.inter measurableSet_Ioc) fun s _ ↦ ?_
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- Marginal ancestral lineage distribution obtained by integrating
`Papers.arxiv_2309_05998.measure_bhUnif_lineage_eq` over `s ∈ (0, 1)`. -/
theorem measure_bhUnif_lineage_marginal_eq (ν : Measure ℕ) (μ : Measure ℝ≥0)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (T : ℝ≥0)
    (hfin : ∀ᵐ ω₁ ∂bhTreeMeasure ν μ, bhBornCount ω₁ T < ⊤) (j : ℕ)
    {A : Set (Fin j → ℝ≥0)} (hA : MeasurableSet A) (ℓ : Fin j → ℕ) :
    bhUnifMeasure ν μ {ω | 0 < bhPopSize ω.1 T ∧ (bhUnifPicked T ω).length = j ∧
        bhLineageTimesLen j ω.1 (bhUnifPicked T ω) ∈ A ∧
        bhLineageOffspringLen j ω.1 (bhUnifPicked T ω) = ℓ} =
      (∏ i : Fin j, (ℓ i : ℝ≥0∞) * ν {ℓ i}) *
        ∫⁻ s in Ioo (0 : ℝ) 1,
          ∫⁻ ξ in bhRenewalSlice T j ∩ bhRenewalVec j ⁻¹' A,
            (∏ i : Fin j, ENNReal.ofReal ((bhPGF ν μ (T - bhRenewalVec j ξ i) s) ^ (ℓ i - 1)))
            ∂(Measure.infinitePi fun _ : ℕ ↦ μ) := by
  have hfull := measure_bhUnif_lineage_eq ν μ T hfin j hA ℓ MeasurableSet.univ
  simp only [Set.mem_univ, and_true, Set.univ_inter] at hfull
  rw [hfull, setLIntegral_prod_symm _
    (measurable_prod_bhPGF_renewal ν μ T j ℓ).aemeasurable.restrict,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc]

/-- Survival probability `{ω | 0 < bhPopSize ω.1 T}` under
`Papers.arxiv_2309_05998.bhUnifMeasure`. -/
theorem bhUnifMeasure_pos_eq (ν : Measure ℕ) (μ : Measure ℝ≥0)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (T : ℝ≥0) :
    bhUnifMeasure ν μ {ω | 0 < bhPopSize ω.1 T} = ENNReal.ofReal (1 - bhPGF ν μ T 0) := by
  have hm : MeasurableSet {ω₁ : List ℕ → ℕ × ℝ≥0 | 0 < bhPopSize ω₁ T} :=
    (measurable_bhPopSize T) measurableSet_Ioi
  have hcompl : ((fun ω₁ : List ℕ → ℕ × ℝ≥0 ↦ bhPopSize ω₁ T) ⁻¹' {0})ᶜ =
      {ω₁ | 0 < bhPopSize ω₁ T} := by ext ω₁; simp [pos_iff_ne_zero]
  rw [show {ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ) | 0 < bhPopSize ω.1 T} =
      Prod.fst ⁻¹' {ω₁ | 0 < bhPopSize ω₁ T} from rfl,
    ← Measure.map_apply measurable_fst hm, bhUnifMeasure_def, Measure.map_fst_prod]
  simp only [measure_univ, one_smul]
  have hreal : (bhTreeMeasure ν μ).real {ω₁ | 0 < bhPopSize ω₁ T} = 1 - bhPGF ν μ T 0 := by
    rw [← hcompl, probReal_compl_eq_one_sub ((measurable_bhPopSize T) (measurableSet_singleton 0))]
    exact congrArg (1 - ·) (bhPGF_zero_arg ν μ T).symm
  rw [← hreal, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- When `bhPGF ν μ T 0 < 1`, `(bhUnifMeasure ν μ)[| {ω | 0 < bhPopSize ω.1 T}]` is a
probability measure. -/
theorem isProbabilityMeasure_cond_bhUnifMeasure_pos (ν : Measure ℕ) (μ : Measure ℝ≥0)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] {T : ℝ≥0} (hsurv : bhPGF ν μ T 0 < 1) :
    IsProbabilityMeasure ((bhUnifMeasure ν μ)[| {ω | 0 < bhPopSize ω.1 T}]) :=
  cond_isProbabilityMeasure (by
    rw [bhUnifMeasure_pos_eq]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hsurv)).ne')

/-- Survival-conditioned marginal ancestral lineage distribution. -/
theorem cond_bhUnif_lineage_marginal_eq (ν : Measure ℕ) (μ : Measure ℝ≥0)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (T : ℝ≥0)
    (hfin : ∀ᵐ ω₁ ∂bhTreeMeasure ν μ, bhBornCount ω₁ T < ⊤) (hsurv : bhPGF ν μ T 0 < 1)
    (j : ℕ) {A : Set (Fin j → ℝ≥0)} (hA : MeasurableSet A) (ℓ : Fin j → ℕ) :
    (bhUnifMeasure ν μ)[{ω | (bhUnifPicked T ω).length = j ∧
        bhLineageTimesLen j ω.1 (bhUnifPicked T ω) ∈ A ∧
        bhLineageOffspringLen j ω.1 (bhUnifPicked T ω) = ℓ} |
        {ω | 0 < bhPopSize ω.1 T}] =
      ENNReal.ofReal ((1 - bhPGF ν μ T 0)⁻¹) *
        ((∏ i : Fin j, (ℓ i : ℝ≥0∞) * ν {ℓ i}) *
          ∫⁻ s in Ioo (0 : ℝ) 1,
            ∫⁻ ξ in bhRenewalSlice T j ∩ bhRenewalVec j ⁻¹' A,
              (∏ i : Fin j, ENNReal.ofReal ((bhPGF ν μ (T - bhRenewalVec j ξ i) s) ^ (ℓ i - 1)))
              ∂(Measure.infinitePi fun _ : ℕ ↦ μ)) := by
  have hs_pos : MeasurableSet
      {ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ) | 0 < bhPopSize ω.1 T} :=
    measurable_fst ((measurable_bhPopSize T) measurableSet_Ioi)
  rw [cond_apply hs_pos, bhUnifMeasure_pos_eq, ENNReal.ofReal_inv_of_pos (sub_pos.mpr hsurv)]
  exact congrArg _ (measure_bhUnif_lineage_marginal_eq ν μ T hfin j hA ℓ)

private lemma summable_bhPopSize_real_succ' (ν : Measure ℕ) (μ : Measure ℝ≥0)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (T : ℝ≥0) :
    Summable (fun n : ℕ ↦ (bhTreeMeasure ν μ).real {ω | bhPopSize ω T = n + 1}) := by
  have h := (hasSum_bhPGF ν μ T (by norm_num : |(1 : ℝ)| ≤ 1)).summable
  simpa only [one_pow, mul_one] using (summable_nat_add_iff 1).mpr h

private lemma integrableOn_succ_pow_indicator_Ioo {B : Set ℝ} (hB : MeasurableSet B) (n : ℕ) :
    IntegrableOn (fun s : ℝ ↦ ((n + 1 : ℕ) : ℝ) * B.indicator (fun _ ↦ 1) s * s ^ n)
      (Ioo 0 1) := by
  refine (IntegrableOn.mono_set (f := fun _ : ℝ ↦ ((n + 1 : ℕ) : ℝ))
    (continuous_const.continuousOn.integrableOn_Icc) Ioo_subset_Icc_self).mono'
    (((measurable_const.mul (measurable_const.indicator hB)).mul
      (measurable_id.pow_const n)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (n + 1)),
    abs_pow, abs_of_nonneg hs.1.le]
  have hind_le : |B.indicator (fun _ ↦ (1 : ℝ)) s| ≤ 1 := by by_cases hsB : s ∈ B <;> simp [hsB]
  calc ((n + 1 : ℕ) : ℝ) * |B.indicator (fun _ ↦ 1) s| * s ^ n
      ≤ ((n + 1 : ℕ) : ℝ) * 1 * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hind_le (Nat.cast_nonneg _))
          (pow_le_one₀ hs.1.le hs.2.le) (pow_nonneg hs.1.le n) (by positivity)
    _ = ((n + 1 : ℕ) : ℝ) := by ring

private lemma lintegral_bhPopSize_eq_tsum_deriv (ν : Measure ℕ) (μ : Measure ℝ≥0)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (T : ℝ≥0) {B : Set ℝ}
    (hB : MeasurableSet B) :
    (∑' n : ℕ, ENNReal.ofReal ((bhTreeMeasure ν μ).real {ω₁ | bhPopSize ω₁ T = n + 1} *
        ∫ s in Ioo (0 : ℝ) 1, ((n + 1 : ℕ) : ℝ) * B.indicator (fun _ ↦ 1) s * s ^ n)) =
      ∫⁻ s in B, (if s ∈ Ioo (0 : ℝ) 1 then ENNReal.ofReal (deriv (bhPGF ν μ T) s) else 0) := by
  let term (n : ℕ) : ℝ := (bhTreeMeasure ν μ).real {ω₁ | bhPopSize ω₁ T = n + 1} *
    ∫ s in Ioo (0 : ℝ) 1, ((n + 1 : ℕ) : ℝ) * B.indicator (fun _ ↦ 1) s * s ^ n
  have hterm_nn : ∀ n, 0 ≤ term n := fun n ↦ mul_nonneg measureReal_nonneg
    (setIntegral_nonneg measurableSet_Ioo fun s hs ↦ mul_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (by by_cases h : s ∈ B <;> simp [h]))
      (pow_nonneg hs.1.le _))
  have hsumm : Summable term := (summable_bhPopSize_real_succ' ν μ T).of_nonneg_of_le
    hterm_nn fun n ↦ mul_le_of_le_one_right measureReal_nonneg (by
      have hmono : ∫ s in Ioo (0 : ℝ) 1, ((n + 1 : ℕ) : ℝ) * B.indicator (fun _ ↦ 1) s * s ^ n ≤
          ∫ s in Ioo (0 : ℝ) 1, ((n + 1 : ℕ) : ℝ) * s ^ n :=
        setIntegral_mono_on (integrableOn_succ_pow_indicator_Ioo hB n)
          (((continuous_const.mul (continuous_pow n)).continuousOn.integrableOn_Icc).mono_set
            Ioo_subset_Icc_self) measurableSet_Ioo fun s hs ↦ by
          have hb : B.indicator (fun _ ↦ (1 : ℝ)) s ≤ 1 := by by_cases h : s ∈ B <;> simp [h]
          exact mul_le_mul_of_nonneg_right
            ((mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (n + 1))).trans_eq (mul_one _))
            (pow_nonneg hs.1.le _)
      refine hmono.trans_eq ?_
      rw [← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
        intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n),
        sub_zero, one_pow, Nat.cast_succ]
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hn])
  have hg_bdd : ∀ s ∈ Ioo (0 : ℝ) 1, |B.indicator (fun _ ↦ (1 : ℝ)) s| ≤ 1 := fun s _ ↦ by
    by_cases h : s ∈ B <;> simp [h]
  rw [← ENNReal.ofReal_tsum_of_nonneg hterm_nn hsumm,
    ← integral_mul_deriv_bhPGF_Ioo_eq_tsum ν μ T (g := B.indicator fun _ ↦ (1 : ℝ))
      (measurable_const.indicator hB) hg_bdd]
  have hderiv_int := integrableOn_mul_deriv_bhPGF_Ioo ν μ T (measurable_const.indicator hB) hg_bdd
  have hderiv_nn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun s ↦ B.indicator (fun _ ↦ (1 : ℝ)) s * deriv (bhPGF ν μ T) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact mul_nonneg (by by_cases h : s ∈ B <;> simp [h])
      (deriv_bhPGF_nonneg ν μ T ⟨hs.1.le, hs.2⟩)
  rw [ofReal_integral_eq_lintegral_ofReal hderiv_int hderiv_nn,
    show (fun s : ℝ ↦ ENNReal.ofReal (B.indicator (fun _ ↦ (1 : ℝ)) s * deriv (bhPGF ν μ T) s)) =
      B.indicator (fun s ↦ ENNReal.ofReal (deriv (bhPGF ν μ T) s)) from funext fun s ↦ by
        by_cases hs : s ∈ B <;> simp [hs],
    setLIntegral_indicator hB, Set.inter_comm B (Ioo 0 1),
    ← setLIntegral_indicator measurableSet_Ioo]
  exact setLIntegral_congr_fun hB fun s _ ↦ by by_cases hs : s ∈ Ioo (0 : ℝ) 1 <;> simp [hs]

/-- Unnormalized Lebesgue density of `bhUnifMaxMarker T` on `{0 < bhPopSize ω.1 T}`:
the density at `s ∈ (0, 1)` equals `deriv (bhPGF ν μ T) s`. -/
theorem map_bhUnifMaxMarker_restrict_pos (ν : Measure ℕ) (μ : Measure ℝ≥0)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (T : ℝ≥0) :
    ((bhUnifMeasure ν μ).restrict {ω | 0 < bhPopSize ω.1 T}).map (bhUnifMaxMarker T) =
      volume.withDensity
        (fun s ↦ if s ∈ Ioo (0 : ℝ) 1 then ENNReal.ofReal (deriv (bhPGF ν μ T) s) else 0) := by
  let P₁ := bhTreeMeasure ν μ
  let P₂ : Measure (List ℕ → ℝ) := Measure.infinitePi fun _ : List ℕ ↦ uniformMeasure 0 1
  have hm_pos : MeasurableSet {ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ) | 0 < bhPopSize ω.1 T} :=
    measurable_fst ((measurable_bhPopSize T) measurableSet_Ioi)
  ext B hB
  have hS_meas : MeasurableSet {ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ) |
      0 < bhPopSize ω.1 T ∧ bhUnifMaxMarker T ω ∈ B} :=
    hm_pos.inter ((measurable_bhUnifMaxMarker T) hB)
  rw [Measure.map_apply (measurable_bhUnifMaxMarker T) hB, Measure.restrict_apply' hm_pos,
    show bhUnifMaxMarker T ⁻¹' B ∩ {ω | 0 < bhPopSize ω.1 T} =
      {ω | 0 < bhPopSize ω.1 T ∧ bhUnifMaxMarker T ω ∈ B} from by ext ω; exact and_comm,
    bhUnifMeasure_def, Measure.prod_apply hS_meas]
  have hIoo_Ioc : volume.restrict (B ∩ Ioo (0 : ℝ) 1) = volume.restrict (B ∩ Ioc (0 : ℝ) 1) := by
    rw [← Measure.restrict_restrict hB, ← Measure.restrict_restrict hB,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hsec : ∀ ω₁, P₂ (Prod.mk ω₁ ⁻¹' {ω | 0 < bhPopSize ω.1 T ∧ bhUnifMaxMarker T ω ∈ B}) =
      ∑' n : ℕ, if bhPopSize ω₁ T = n + 1 then
        ∫⁻ s in B ∩ Ioo (0 : ℝ) 1, ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * s ^ n)
      else 0 := fun ω₁ ↦ by
    by_cases hpos : 0 < bhPopSize ω₁ T
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      have hm1 : bhPopSize ω₁ T = m + 1 := hm
      rw [show Prod.mk ω₁ ⁻¹' {ω | 0 < bhPopSize ω.1 T ∧ bhUnifMaxMarker T ω ∈ B} =
            {ω₂ | bhUnifMaxMarker T (ω₁, ω₂) ∈ B} from by ext ω₂; simp [hpos],
        measure_bhUnifMaxMarker_cond hpos (bhPopCount_lt_top_of_zero_lt_bhPopSize hpos) hB,
        ← hIoo_Ioc, hm1, tsum_eq_single m (fun n hnm ↦ ite_eq_right fun h ↦
          absurd (Nat.succ_inj.mp h).symm hnm), ite_eq_left rfl]
      simp
    · have hpop0 : bhPopSize ω₁ T = 0 := Nat.eq_zero_of_not_pos hpos
      rw [show Prod.mk ω₁ ⁻¹' {ω | 0 < bhPopSize ω.1 T ∧ bhUnifMaxMarker T ω ∈ B} = ∅ from by
          ext ω₂; simp [hpos], measure_empty]
      exact (tsum_eq_zero_iff.mpr fun n ↦ ite_eq_right fun h ↦ by omega).symm
  have hm_n : ∀ n : ℕ, Measurable fun ω₁ : List ℕ → ℕ × ℝ≥0 ↦
      if bhPopSize ω₁ T = n + 1 then
        ∫⁻ s in B ∩ Ioo (0 : ℝ) 1, ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * s ^ n) else 0 := fun n ↦
    Measurable.ite ((measurable_bhPopSize T) (measurableSet_singleton (n + 1)))
      measurable_const measurable_const
  rw [lintegral_congr hsec, lintegral_tsum fun n ↦ (hm_n n).aemeasurable]
  have heval : ∀ n, (∫⁻ ω₁, (if bhPopSize ω₁ T = n + 1 then
      ∫⁻ s in B ∩ Ioo (0 : ℝ) 1, ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * s ^ n) else 0) ∂P₁) =
      ENNReal.ofReal (P₁.real {ω₁ | bhPopSize ω₁ T = n + 1} *
        ∫ s in Ioo (0 : ℝ) 1, ((n + 1 : ℕ) : ℝ) * B.indicator (fun _ ↦ 1) s * s ^ n) := fun n ↦ by
    have hm_eq : MeasurableSet {ω₁ : List ℕ → ℕ × ℝ≥0 | bhPopSize ω₁ T = n + 1} :=
      (measurable_bhPopSize T) (measurableSet_singleton (n + 1))
    rw [show (fun ω₁ : List ℕ → ℕ × ℝ≥0 ↦ if bhPopSize ω₁ T = n + 1 then
          ∫⁻ s in B ∩ Ioo (0 : ℝ) 1, ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * s ^ n) else 0) =
        {ω₁ | bhPopSize ω₁ T = n + 1}.indicator
          (fun _ ↦ ∫⁻ s in B ∩ Ioo (0 : ℝ) 1, ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * s ^ n)) from by
        ext ω₁; simp [Set.indicator_apply],
      lintegral_indicator hm_eq, setLIntegral_const, mul_comm,
      show P₁ {ω₁ | bhPopSize ω₁ T = n + 1} =
        ENNReal.ofReal (P₁.real {ω₁ | bhPopSize ω₁ T = n + 1}) from by
          rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P₁ _)]]
    have hnn_n : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun s : ℝ ↦ ((n + 1 : ℕ) : ℝ) * B.indicator (fun _ ↦ 1) s * s ^ n := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by by_cases h : s ∈ B <;> simp [h]))
        (pow_nonneg hs.1.le _)
    have hset_int : (∫⁻ s in B ∩ Ioo (0 : ℝ) 1, ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * s ^ n)) =
        ENNReal.ofReal (∫ s in Ioo (0 : ℝ) 1,
          ((n + 1 : ℕ) : ℝ) * B.indicator (fun _ ↦ 1) s * s ^ n) := by
      rw [ofReal_integral_eq_lintegral_ofReal (integrableOn_succ_pow_indicator_Ioo hB n) hnn_n,
        ← setLIntegral_indicator hB]
      exact setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by by_cases h : s ∈ B <;> simp [h]
    rw [hset_int, ← ENNReal.ofReal_mul measureReal_nonneg]
  rw [tsum_congr heval]; dsimp only [P₁]
  rw [lintegral_bhPopSize_eq_tsum_deriv ν μ T hB, withDensity_apply _ hB]

/-- Survival-conditioned Lebesgue density of `bhUnifMaxMarker T` (`II.tex:183`):
on `s ∈ (0, 1)`, the conditional density equals `deriv (bhPGF ν μ T) s / (1 - bhPGF ν μ T 0)`. -/
theorem cond_bhUnifMaxMarker_pos (ν : Measure ℕ) (μ : Measure ℝ≥0)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] {T : ℝ≥0} (hsurv : bhPGF ν μ T 0 < 1) :
    ((bhUnifMeasure ν μ)[| {ω | 0 < bhPopSize ω.1 T}]).map (bhUnifMaxMarker T) =
      volume.withDensity (fun s ↦ if s ∈ Ioo (0 : ℝ) 1 then
        ENNReal.ofReal (deriv (bhPGF ν μ T) s / (1 - bhPGF ν μ T 0)) else 0) := by
  let g : ℝ → ℝ≥0∞ := fun s ↦
    if s ∈ Ioo (0 : ℝ) 1 then ENNReal.ofReal (deriv (bhPGF ν μ T) s) else 0
  have hg : Measurable g := Measurable.ite measurableSet_Ioo
    (measurable_deriv (bhPGF ν μ T)).ennreal_ofReal measurable_const
  rw [ProbabilityTheory.cond, Measure.map_smul _ (measurable_bhUnifMaxMarker T).aemeasurable,
    map_bhUnifMaxMarker_restrict_pos, bhUnifMeasure_pos_eq,
    ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hsurv)]
  ext B hB
  rw [smul_apply, smul_eq_mul, withDensity_apply _ hB, withDensity_apply _ hB,
    show (fun s ↦ if s ∈ Ioo (0 : ℝ) 1 then ENNReal.ofReal (deriv (bhPGF ν μ T) s) else 0) = g
      from rfl, ← lintegral_const_mul _ hg]
  refine setLIntegral_congr_fun hB fun s _ ↦ ?_
  by_cases hs : s ∈ Ioo (0 : ℝ) 1
  · dsimp only [g]
    rw [ite_eq_left hs, ite_eq_left hs,
      ← ENNReal.ofReal_mul (inv_pos.mpr (sub_pos.mpr hsurv)).le, mul_comm, ← div_eq_mul_inv]
  · dsimp only [g]
    rw [ite_eq_right hs, ite_eq_right hs, mul_zero]

/-- Ancestral reproductive rate bias `B(t, T, ℓ)` (Equation (2.2) in `II.tex:180`):
`(1 - bhPGF ν μ T 0)⁻¹ * ∫ s in Ioo 0 1, (bhPGF ν μ (T - t) s) ^ (ℓ - 1) * deriv (bhPGF ν μ T) s`.
-/
def bhRateBias (ν : Measure ℕ) (μ : Measure ℝ≥0) (t T : ℝ≥0) (ℓ : ℕ) : ℝ :=
  (1 - bhPGF ν μ T 0)⁻¹ *
    ∫ s in Ioo (0 : ℝ) 1, (bhPGF ν μ (T - t) s) ^ (ℓ - 1) * deriv (bhPGF ν μ T) s

/-- Definitional unfolding of `Papers.arxiv_2309_05998.bhRateBias`. -/
theorem bhRateBias_def (ν : Measure ℕ) (μ : Measure ℝ≥0) (t T : ℝ≥0) (ℓ : ℕ) :
    bhRateBias ν μ t T ℓ = (1 - bhPGF ν μ T 0)⁻¹ *
      ∫ s in Ioo (0 : ℝ) 1, (bhPGF ν μ (T - t) s) ^ (ℓ - 1) * deriv (bhPGF ν μ T) s := by rfl

/-- Nonnegativity of `Papers.arxiv_2309_05998.bhRateBias`. -/
theorem bhRateBias_nonneg (ν : Measure ℕ) (μ : Measure ℝ≥0) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ] (t T : ℝ≥0) (ℓ : ℕ) : 0 ≤ bhRateBias ν μ t T ℓ := by
  rw [bhRateBias_def]
  exact mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr (bhPGF_mem_Icc ν μ T ⟨le_rfl, zero_le_one⟩).2))
    (setIntegral_nonneg measurableSet_Ioo fun s hs ↦ mul_nonneg
      (pow_nonneg (bhPGF_mem_Icc ν μ (T - t) (Ioo_subset_Icc_self hs)).1 _)
      (deriv_bhPGF_nonneg ν μ T ⟨hs.1.le, hs.2⟩))

/-- Upper bound `bhRateBias ν μ t T ℓ ≤ 1` when survival has positive probability
`bhPGF ν μ T 0 < 1`. -/
theorem bhRateBias_le_one (ν : Measure ℕ) (μ : Measure ℝ≥0) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ] (t T : ℝ≥0) (ℓ : ℕ) (hsurv : bhPGF ν μ T 0 < 1) :
    bhRateBias ν μ t T ℓ ≤ 1 := by
  rw [bhRateBias_def]
  have hden_pos : 0 < 1 - bhPGF ν μ T 0 := sub_pos.mpr hsurv
  let g : ℝ → ℝ := fun s ↦ (bhPGF ν μ (T - t) s) ^ (ℓ - 1)
  have hg_meas : Measurable g :=
    ((measurable_uncurry_bhPGF ν μ).comp (measurable_const.prodMk measurable_id)).pow_const (ℓ - 1)
  have hi1 : IntegrableOn (fun s ↦ g s * deriv (bhPGF ν μ T) s) (Ioo 0 1) :=
    integrableOn_mul_deriv_bhPGF_Ioo ν μ T hg_meas fun s hs ↦ by
      have hmem := bhPGF_mem_Icc ν μ (T - t) (Ioo_subset_Icc_self hs)
      rw [abs_of_nonneg (pow_nonneg hmem.1 _)]; exact pow_le_one₀ hmem.1 hmem.2
  have hmono : ∫ s in Ioo (0 : ℝ) 1, g s * deriv (bhPGF ν μ T) s ≤
      ∫ s in Ioo (0 : ℝ) 1, deriv (bhPGF ν μ T) s :=
    setIntegral_mono_on hi1 (integrableOn_deriv_bhPGF_Ioo ν μ T) measurableSet_Ioo fun s hs ↦
      mul_le_of_le_one_left (deriv_bhPGF_nonneg ν μ T ⟨hs.1.le, hs.2⟩)
        (pow_le_one₀ (bhPGF_mem_Icc ν μ (T - t) (Ioo_subset_Icc_self hs)).1
          (bhPGF_mem_Icc ν μ (T - t) (Ioo_subset_Icc_self hs)).2)
  calc (1 - bhPGF ν μ T 0)⁻¹ * ∫ s in Ioo (0 : ℝ) 1, g s * deriv (bhPGF ν μ T) s
      ≤ (1 - bhPGF ν μ T 0)⁻¹ * ∫ s in Ioo (0 : ℝ) 1, deriv (bhPGF ν μ T) s :=
        mul_le_mul_of_nonneg_left hmono (inv_pos.mpr hden_pos).le
    _ = (1 - bhPGF ν μ T 0)⁻¹ * (1 - bhPGF ν μ T 0) := by rw [integral_deriv_bhPGF_Ioo]
    _ = 1 := inv_mul_cancel₀ hden_pos.ne'

/-- Expectation representation of `Papers.arxiv_2309_05998.bhRateBias`:
`bhRateBias ν μ t T ℓ = E[(bhPGF ν μ (T - t) S) ^ (ℓ - 1) | 0 < N_T]`. -/
theorem bhRateBias_eq_integral_cond_bhUnifMaxMarker (ν : Measure ℕ) (μ : Measure ℝ≥0)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (t T : ℝ≥0) (ℓ : ℕ)
    (hsurv : bhPGF ν μ T 0 < 1) :
    bhRateBias ν μ t T ℓ = ∫ ω, (bhPGF ν μ (T - t) (bhUnifMaxMarker T ω)) ^ (ℓ - 1)
      ∂(bhUnifMeasure ν μ)[| {ω | 0 < bhPopSize ω.1 T}] := by
  let f : ℝ → ℝ := fun s ↦ (bhPGF ν μ (T - t) s) ^ (ℓ - 1)
  have hf_meas : Measurable f :=
    ((measurable_uncurry_bhPGF ν μ).comp (measurable_const.prodMk measurable_id)).pow_const (ℓ - 1)
  let ρ : ℝ → ℝ≥0∞ := fun s ↦
    if s ∈ Ioo (0 : ℝ) 1 then ENNReal.ofReal (deriv (bhPGF ν μ T) s / (1 - bhPGF ν μ T 0)) else 0
  have hρ_meas : Measurable ρ := Measurable.ite measurableSet_Ioo
    (((measurable_deriv (bhPGF ν μ T)).div_const _).ennreal_ofReal) measurable_const
  rw [← integral_map (measurable_bhUnifMaxMarker T).aemeasurable hf_meas.aestronglyMeasurable,
    cond_bhUnifMaxMarker_pos ν μ hsurv,
    integral_withDensity_eq_integral_toReal_smul hρ_meas
      (ae_of_all _ fun s ↦ by dsimp [ρ]; split_ifs <;> simp)]
  have hcon : (fun s : ℝ ↦ (ρ s).toReal • f s) = (Ioo (0 : ℝ) 1).indicator
      (fun s ↦ (1 - bhPGF ν μ T 0)⁻¹ * (f s * deriv (bhPGF ν μ T) s)) := by
    funext s
    by_cases hs : s ∈ Ioo (0 : ℝ) 1
    · have hnn := div_nonneg (deriv_bhPGF_nonneg ν μ T ⟨hs.1.le, hs.2⟩) (sub_pos.mpr hsurv).le
      rw [Set.indicator_of_mem hs]; simp only [ρ, hs, ↓reduceIte, ENNReal.toReal_ofReal hnn,
        smul_eq_mul]; ring
    · rw [Set.indicator_of_notMem hs]
      simp only [ρ, hs, ↓reduceIte, ENNReal.toReal_zero, zero_smul]
  rw [hcon, integral_indicator measurableSet_Ioo, integral_const_mul, bhRateBias_def]

private lemma bhBirthTime_eq_length_of_lifetime_one {ω₁ : List ℕ → ℕ × ℝ≥0}
    (h1 : ∀ u : List ℕ, (ω₁ u).2 = 1) (u : List ℕ) : bhBirthTime ω₁ u = (u.length : ℝ≥0) := by
  induction u generalizing ω₁ with
  | nil => simp
  | cons i v ih => rw [bhBirthTime_cons, h1 [], List.length_cons, Nat.cast_succ,
      ih (fun w ↦ by rw [bhShift_apply]; exact h1 (i :: w)), add_comm]

private lemma ae_bhLifetime_eq_one_dirac_one (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    ∀ᵐ ω₁ ∂bhTreeMeasure ν (Measure.dirac 1), ∀ u : List ℕ, (ω₁ u).2 = 1 :=
  ae_all_iff.mpr fun u ↦ by
    rw [ae_iff, show {ω₁ : List ℕ → ℕ × ℝ≥0 | ¬ (ω₁ u).2 = 1} =
        (fun ω₁ ↦ ω₁ u) ⁻¹' (Prod.snd ⁻¹' ({1}ᶜ)) from by ext ω₁; simp,
      ← Measure.map_apply (measurable_pi_apply u)
        (measurable_snd (measurableSet_singleton (1 : ℝ≥0)).compl),
      bhTreeMeasure_map_eval ν (Measure.dirac 1) u,
      ← Measure.map_apply measurable_snd (measurableSet_singleton (1 : ℝ≥0)).compl,
      Measure.map_snd_prod]
    simp [Measure.dirac_apply' _ (measurableSet_singleton (1 : ℝ≥0)).compl]

/-- Under `μ = Measure.dirac 1`, almost every tree has finite `bhBornCount ω₁ T` at all times `T`
(requiring no finite-mean assumption on `ν`). -/
theorem ae_forall_bhBornCount_lt_top_dirac_one (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    ∀ᵐ ω₁ ∂bhTreeMeasure ν (Measure.dirac 1), ∀ T : ℝ≥0, bhBornCount ω₁ T < ⊤ := by
  filter_upwards [ae_bhLifetime_eq_one_dirac_one ν] with ω₁ h1 T
  rw [bhBornCount_lt_top_iff_finite]
  refine (ulamHarrisBallFinset (bhOffspring ω₁) ⌊(T : ℝ)⌋₊).finite_toSet.subset fun u hu ↦ ?_
  rw [Finset.mem_coe, mem_ulamHarrisBallFinset]
  exact ⟨Nat.le_floor (by exact_mod_cast (bhBirthTime_eq_length_of_lifetime_one h1 u ▸ hu.2 :
    (u.length : ℝ≥0) ≤ T)), hu.1⟩

/-- Under `μ = Measure.dirac 1` at integer horizon `n : ℕ`, almost surely on `{0 < bhPopSize ω.1 n}`
the picked individual has generation length `n`. -/
theorem ae_length_bhUnifPicked_dirac_one (ν : Measure ℕ) [IsProbabilityMeasure ν] (n : ℕ) :
    ∀ᵐ ω ∂bhUnifMeasure ν (Measure.dirac 1),
      0 < bhPopSize ω.1 (n : ℝ≥0) → (bhUnifPicked (n : ℝ≥0) ω).length = n := by
  have hae : ∀ᵐ ω ∂bhUnifMeasure ν (Measure.dirac 1), ∀ u : List ℕ, (ω.1 u).2 = 1 :=
    (by rw [bhUnifMeasure_def]; exact Measure.quasiMeasurePreserving_fst :
      QuasiMeasurePreserving Prod.fst _ _).ae (ae_bhLifetime_eq_one_dirac_one ν)
  filter_upwards [hae] with ω h1 hpos
  have halive := (mem_bhAliveFinset (bhPopCount_lt_top_of_zero_lt_bhPopSize hpos)).mp
    (bhUnifPicked_mem_bhAliveFinset hpos)
  have h1' : (bhUnifPicked (n : ℝ≥0) ω).length ≤ n := by
    exact_mod_cast (bhBirthTime_eq_length_of_lifetime_one h1 _ ▸ halive.2.1 :
      ((bhUnifPicked (n : ℝ≥0) ω).length : ℝ≥0) ≤ (n : ℝ≥0))
  have h2' : n < (bhUnifPicked (n : ℝ≥0) ω).length + 1 := by
    exact_mod_cast (by rw [← bhBirthTime_eq_length_of_lifetime_one h1,
      ← h1 (bhUnifPicked (n : ℝ≥0) ω), ← bhDeathTime_def]; exact halive.2.2 :
      (n : ℝ≥0) < ((bhUnifPicked (n : ℝ≥0) ω).length : ℝ≥0) + 1)
  omega

/-- Discrete-time Galton–Watson specialization (`μ = Measure.dirac 1`, `II.tex:191-195`):
at integer horizon `T = n`, the joint distribution of `(L₁, ..., L_n, S)` on
`{0 < bhPopSize ω.1 n ∧ (bhUnifPicked n ω).length = n}` reduces to the single `s`-integral
over `B ∩ Ioc 0 1` of
`∏ i : Fin n, ENNReal.ofReal ((bhPGF ν (Measure.dirac 1) (n - (i.1 + 1)) s) ^ (ℓ i - 1))`. -/
theorem measure_bhUnif_dirac_one_natCast (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (n : ℕ) (ℓ : Fin n → ℕ) {B : Set ℝ} (hB : MeasurableSet B) :
    bhUnifMeasure ν (Measure.dirac 1) {ω | 0 < bhPopSize ω.1 (n : ℝ≥0) ∧
        (bhUnifPicked (n : ℝ≥0) ω).length = n ∧
        bhLineageOffspringLen n ω.1 (bhUnifPicked (n : ℝ≥0) ω) = ℓ ∧
        bhUnifMaxMarker (n : ℝ≥0) ω ∈ B} =
      (∏ i : Fin n, (ℓ i : ℝ≥0∞) * ν {ℓ i}) *
        ∫⁻ s in B ∩ Ioc (0 : ℝ) 1, ∏ i : Fin n,
          ENNReal.ofReal ((bhPGF ν (Measure.dirac 1) (n - (i.1 + 1)) s) ^ (ℓ i - 1)) := by
  let Pμ := Measure.infinitePi fun _ : ℕ ↦ Measure.dirac (1 : ℝ≥0)
  have hfin := (ae_forall_bhBornCount_lt_top_dirac_one ν).mono fun _ h ↦ h n
  have hmain := measure_bhUnif_lineage_eq ν (Measure.dirac 1) (n : ℝ≥0) hfin n
    MeasurableSet.univ ℓ hB
  simp only [Set.mem_univ, true_and, Set.preimage_univ, Set.inter_univ] at hmain
  rw [hmain]; congr 1
  rw [setLIntegral_prod_symm _
    (measurable_prod_bhPGF_renewal ν (Measure.dirac 1) (n : ℝ≥0) n ℓ).aemeasurable.restrict]
  have hae_one : ∀ᵐ ξ ∂Pμ, ξ = fun _ : ℕ ↦ (1 : ℝ≥0) := by
    filter_upwards [ae_all_iff.mpr fun k : ℕ ↦ by
      rw [ae_iff, show {ξ : ℕ → ℝ≥0 | ¬ ξ k = 1} = (fun ξ : ℕ → ℝ≥0 ↦ ξ k) ⁻¹' ({1}ᶜ) from rfl,
        ← Measure.map_apply (measurable_pi_apply k) (measurableSet_singleton (1 : ℝ≥0)).compl,
        Measure.infinitePi_map_eval]
      simp [Measure.dirac_apply' _ (measurableSet_singleton (1 : ℝ≥0)).compl]] with ξ hξ
    exact funext hξ
  have hξ_mem : (fun _ : ℕ ↦ (1 : ℝ≥0)) ∈ bhRenewalSlice (n : ℝ≥0) n := by
    rw [mem_bhRenewalSlice_iff]; simp [TauCeti.Probability.arrival_def]
  refine setLIntegral_congr_fun (hB.inter measurableSet_Ioc) fun s _ ↦ ?_
  have hinner_ae : (bhRenewalSlice (n : ℝ≥0) n).indicator (fun ξ ↦ ∏ i : Fin n,
        ENNReal.ofReal ((bhPGF ν (Measure.dirac 1) ((n : ℝ≥0) - bhRenewalVec n ξ i) s) ^
          (ℓ i - 1))) =ᵐ[Pμ] fun _ ↦ ∏ i : Fin n,
        ENNReal.ofReal ((bhPGF ν (Measure.dirac 1) (n - (i.1 + 1)) s) ^ (ℓ i - 1)) := by
    filter_upwards [hae_one] with ξ hξ
    subst hξ; rw [Set.indicator_of_mem hξ_mem]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [bhRenewalVec_def, TauCeti.Probability.arrival_def]
  rw [← lintegral_indicator (measurableSet_bhRenewalSlice (n : ℝ≥0) n),
    lintegral_congr_ae hinner_ae, lintegral_const, measure_univ, mul_one]

/-- Discrete-time Galton–Watson specialization (`II.tex:193`) omitting the almost-surely redundant
`(bhUnifPicked n ω).length = n` constraint. -/
theorem measure_bhUnif_dirac_one_natCast_of_pos (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (n : ℕ) (ℓ : Fin n → ℕ) {B : Set ℝ} (hB : MeasurableSet B) :
    bhUnifMeasure ν (Measure.dirac 1) {ω | 0 < bhPopSize ω.1 (n : ℝ≥0) ∧
        bhLineageOffspringLen n ω.1 (bhUnifPicked (n : ℝ≥0) ω) = ℓ ∧
        bhUnifMaxMarker (n : ℝ≥0) ω ∈ B} =
      (∏ i : Fin n, (ℓ i : ℝ≥0∞) * ν {ℓ i}) *
        ∫⁻ s in B ∩ Ioc (0 : ℝ) 1, ∏ i : Fin n,
          ENNReal.ofReal ((bhPGF ν (Measure.dirac 1) (n - (i.1 + 1)) s) ^ (ℓ i - 1)) := by
  have hcongr : {ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ) | 0 < bhPopSize ω.1 (n : ℝ≥0) ∧
        bhLineageOffspringLen n ω.1 (bhUnifPicked (n : ℝ≥0) ω) = ℓ ∧
        bhUnifMaxMarker (n : ℝ≥0) ω ∈ B} =ᵐ[bhUnifMeasure ν (Measure.dirac 1)]
      {ω | 0 < bhPopSize ω.1 (n : ℝ≥0) ∧ (bhUnifPicked (n : ℝ≥0) ω).length = n ∧
        bhLineageOffspringLen n ω.1 (bhUnifPicked (n : ℝ≥0) ω) = ℓ ∧
        bhUnifMaxMarker (n : ℝ≥0) ω ∈ B} := by
    rw [ae_eq_set]; have hae := ae_length_bhUnifPicked_dirac_one ν n
    exact ⟨measure_mono_null (by rintro ω ⟨⟨h1, h2, h3⟩, hn⟩ hl; exact hn ⟨h1, hl h1, h2, h3⟩)
      (ae_iff.mp hae), measure_mono_null
      (by rintro ω ⟨⟨h1, _, h2, h3⟩, hn⟩ _; exact hn ⟨h1, h2, h3⟩) (ae_iff.mp hae)⟩
  rw [measure_congr hcongr]; exact measure_bhUnif_dirac_one_natCast ν n ℓ hB

/-- Concrete supercritical non-vacuity witness verifying all hypotheses jointly with strictly
positive lineage mass and strictly positive rate bias. -/
theorem exists_bhUnif_witness :
    ∃ (ν : Measure ℕ) (μ : Measure ℝ≥0),
      IsSupercriticalOffspring ν ∧ IsProbabilityMeasure μ ∧
      offspringMean ν * μ.real {0} < 1 ∧
      (∀ᵐ ω₁ ∂bhTreeMeasure ν μ, ∀ t : ℝ≥0, bhBornCount ω₁ t < ⊤) ∧ bhPGF ν μ 1 0 < 1 ∧
      0 < bhUnifMeasure ν μ {ω | 0 < bhPopSize ω.1 1 ∧ (bhUnifPicked 1 ω).length = 1 ∧
        bhLineageTimesLen 1 ω.1 (bhUnifPicked 1 ω) ∈ (Set.univ : Set (Fin 1 → ℝ≥0)) ∧
        bhLineageOffspringLen 1 ω.1 (bhUnifPicked 1 ω) = (fun _ ↦ 2) ∧
        bhUnifMaxMarker 1 ω ∈ Ioc (0 : ℝ) 1} ∧
      bhUnifMeasure ν μ {ω | 0 < bhPopSize ω.1 1 ∧ (bhUnifPicked 1 ω).length = 1 ∧
        bhLineageTimesLen 1 ω.1 (bhUnifPicked 1 ω) ∈ (Set.univ : Set (Fin 1 → ℝ≥0)) ∧
        bhLineageOffspringLen 1 ω.1 (bhUnifPicked 1 ω) = (fun _ ↦ 2) ∧
        bhUnifMaxMarker 1 ω ∈ Ioc (0 : ℝ) 1} = ENNReal.ofReal (3 / 4) ∧
      0 < bhRateBias ν μ 1 1 2 ∧ bhRateBias ν μ 1 1 2 = 2 / 3 := by
  let ν : Measure ℕ := binaryOffspringMeasure (1 / 4) 0 (3 / 4)
  let μ : Measure ℝ≥0 := Measure.dirac 1
  have hν_sup : IsSupercriticalOffspring ν := isSupercriticalOffspring_binaryOffspringMeasure
    (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
  have hμ0 : μ {0} = 0 := by simp [μ, Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ≥0))]
  have h0 : offspringMean ν * μ.real {0} < 1 := by simp [Measure.real, hμ0]
  have hfin := ae_forall_bhBornCount_lt_top ν μ h0
  have hpgf_zero : ∀ s ∈ Icc (0 : ℝ) 1, bhPGF ν μ 0 s = s := fun s hs ↦
    bhPGF_zero_of_null_zero ν μ hμ0 (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩)
  have hpgf_one : ∀ s : ℝ, |s| ≤ 1 → bhPGF ν μ 1 s = 1 / 4 + 3 / 4 * s ^ 2 := fun s hs ↦ by
    rw [← Nat.cast_one, bhPGF_dirac_one_natCast ν 1 hs, Function.iterate_one,
      pgf_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num)]; ring
  have hsurv : bhPGF ν μ 1 0 < 1 := by rw [hpgf_one 0 (by norm_num)]; norm_num
  have hmeas_ev : bhUnifMeasure ν μ {ω | 0 < bhPopSize ω.1 1 ∧ (bhUnifPicked 1 ω).length = 1 ∧
      bhLineageTimesLen 1 ω.1 (bhUnifPicked 1 ω) ∈ (Set.univ : Set (Fin 1 → ℝ≥0)) ∧
      bhLineageOffspringLen 1 ω.1 (bhUnifPicked 1 ω) = (fun _ ↦ 2) ∧
      bhUnifMaxMarker 1 ω ∈ Ioc (0 : ℝ) 1} = ENNReal.ofReal (3 / 4) := by
    simp only [Set.mem_univ, true_and]
    rw [← Nat.cast_one, measure_bhUnif_dirac_one_natCast ν 1 (fun _ ↦ 2) measurableSet_Ioc]
    simp_rw [Fin.prod_univ_one]; rw [binaryOffspringMeasure_apply]
    simp only [Fin.isValue, Set.indicator_singleton, Nat.cast_ofNat, Set.inter_self, Fin.val_zero]
    have hcon : ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (bhPGF ν μ 0 s) = ENNReal.ofReal (1 / 2) := by
      rw [setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦
          congrArg ENNReal.ofReal (hpgf_zero s (Ioc_subset_Icc_self hs)),
        show (fun s : ℝ ↦ ENNReal.ofReal s) = fun s ↦ ENNReal.ofReal (id s) from rfl,
        ← ofReal_integral_eq_lintegral_ofReal
          (continuousOn_id.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs; exact hs.1.le),
        ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
      norm_num
    rw [show ((↑(1 : ℕ) : ℝ≥0) - (↑(0 : ℕ) + 1)) = 0 from by norm_num,
      show (2 : ℕ) - 1 = 1 from rfl]
    simp only [pow_one, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : ℕ) ≠ 2),
      Pi.single_eq_of_ne (by decide : (1 : ℕ) ≠ 2), Pi.one_apply, mul_zero, zero_add, mul_one]
    rw [hcon, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hderiv : EqOn (deriv (bhPGF ν μ 1)) (fun s : ℝ ↦ 3 / 2 * s) (Ioo 0 1) := fun s hs ↦ by
    have hev : bhPGF ν μ 1 =ᶠ[𝓝 s] fun x : ℝ ↦ 1 / 4 + 3 / 4 * x ^ 2 := by
      filter_upwards [Ioo_mem_nhds (by linarith [hs.1] : (-1 : ℝ) < s) hs.2] with x hx
      exact hpgf_one x (abs_le.mpr ⟨hx.1.le, hx.2.le⟩)
    have hd : HasDerivAt (fun x : ℝ ↦ 1 / 4 + 3 / 4 * x ^ 2) (3 / 2 * s) s := by
      convert ((hasDerivAt_pow 2 s).const_mul (3 / 4 : ℝ)).const_add (1 / 4 : ℝ) using 1; ring
    rw [hev.deriv_eq, hd.deriv]
  have hbias : bhRateBias ν μ 1 1 2 = 2 / 3 := by
    have hcon : EqOn (fun s : ℝ ↦ (bhPGF ν μ 0 s) ^ (2 - 1) * deriv (bhPGF ν μ 1) s)
        (fun s : ℝ ↦ 3 / 2 * s ^ 2) (Ioo 0 1) := fun s hs ↦ by
      simp only [show (2 : ℕ) - 1 = 1 from rfl, pow_one, hpgf_zero s (Ioo_subset_Icc_self hs),
        hderiv hs]; ring
    rw [bhRateBias_def, tsub_self, hpgf_one 0 (by norm_num),
      setIntegral_congr_fun measurableSet_Ioo hcon, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  exact ⟨ν, μ, hν_sup, inferInstance, h0, hfin, hsurv,
    hmeas_ev ▸ ENNReal.ofReal_pos.mpr (by norm_num), hmeas_ev, by rw [hbias]; norm_num, hbias⟩

end CorollariesAndRateBias

/-! ### 4. Exponential-lifetime specialization (`μ = nnrealExpMeasure r`) -/

section ExponentialSpecialization

/-- Under exponential lifetimes `μ = nnrealExpMeasure r` (`r > 0`), extinction at time `T` has
probability strictly less than `1` for every offspring probability law `ν`
(`bhPGF ν (nnrealExpMeasure r) T 0 ≤ 1 - Real.exp (-r * T) < 1`). -/
theorem bhPGF_nnrealExpMeasure_zero_lt_one (ν : Measure ℕ) [IsProbabilityMeasure ν]
    {r : ℝ} (hr : 0 < r) (T : ℝ≥0) :
    bhPGF ν (nnrealExpMeasure r) T 0 < 1 := by
  have hprob := isProbabilityMeasure_nnrealExpMeasure hr
  rw [bhPGF_zero_arg]
  have hcompl : {ω : List ℕ → ℕ × ℝ≥0 | bhPopSize ω T = 0}ᶜ =
      {ω : List ℕ → ℕ × ℝ≥0 | 0 < bhPopSize ω T} := by
    ext ω; simp [pos_iff_ne_zero]
  have hm0 : MeasurableSet {ω : List ℕ → ℕ × ℝ≥0 | bhPopSize ω T = 0} :=
    (measurable_bhPopSize T) (measurableSet_singleton 0)
  rw [← sub_pos, ← probReal_compl_eq_one_sub hm0, hcompl]
  have hsub : {ω : List ℕ → ℕ × ℝ≥0 | T < (ω []).2} ⊆
      {ω : List ℕ → ℕ × ℝ≥0 | 0 < bhPopSize ω T} := by
    intro ω hT
    have halive : bhAliveAtSet ω T = {[]} := bhAliveAtSet_of_lt_rootLifetime hT
    have hcnt : bhPopCount ω T = 1 := by
      rw [bhPopCount_def, halive, tsum_eq_single []]
      · simp
      · intro u hu; simp [hu]
    change 0 < bhPopSize ω T
    rw [bhPopSize_def, hcnt]
    norm_num
  have hroot : (bhTreeMeasure ν (nnrealExpMeasure r)).real
      {ω : List ℕ → ℕ × ℝ≥0 | T < (ω []).2} = Real.exp (-r * (T : ℝ)) := by
    rw [show {ω : List ℕ → ℕ × ℝ≥0 | T < (ω []).2} =
        (fun ω : List ℕ → ℕ × ℝ≥0 ↦ ω []) ⁻¹' (Prod.snd ⁻¹' Ioi T) from rfl,
      ← map_measureReal_apply (measurable_pi_apply []) (measurable_snd measurableSet_Ioi),
      bhTreeMeasure_map_eval ν (nnrealExpMeasure r) [],
      ← map_measureReal_apply measurable_snd measurableSet_Ioi,
      Measure.map_snd_prod, measure_univ, one_smul, measureReal_Ioi_nnrealExpMeasure hr T]
  refine lt_of_lt_of_le (Real.exp_pos _) (hroot ▸ measureReal_mono hsub)

private lemma measurableSet_openSimplex_exp (T : ℝ≥0) (j : ℕ) {A : Set (Fin j → ℝ≥0)}
    (hA : MeasurableSet A) :
    MeasurableSet {t : Fin j → ℝ |
      StrictMono t ∧ (∀ i : Fin j, 0 < t i ∧ t i < (T : ℝ)) ∧
        (fun i : Fin j ↦ (t i).toNNReal) ∈ A} := by
  have h1 : MeasurableSet {t : Fin j → ℝ | StrictMono t} := by
    rw [show {t : Fin j → ℝ | StrictMono t} =
        ⋂ (a : Fin j), ⋂ (b : Fin j), ⋂ (_ : a < b), {t : Fin j → ℝ | t a < t b} by
      ext t; simp [StrictMono]]
    exact MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦
      MeasurableSet.iInter fun _ ↦ measurableSet_lt (measurable_pi_apply a) (measurable_pi_apply b)
  have h2 : MeasurableSet {t : Fin j → ℝ | ∀ i : Fin j, 0 < t i ∧ t i < (T : ℝ)} := by
    rw [show {t : Fin j → ℝ | ∀ i : Fin j, 0 < t i ∧ t i < (T : ℝ)} =
        ⋂ i : Fin j, ({t : Fin j → ℝ | 0 < t i} ∩ {t : Fin j → ℝ | t i < (T : ℝ)}) by
      ext t; simp]
    exact MeasurableSet.iInter fun i ↦
      (measurableSet_lt measurable_const (measurable_pi_apply i)).inter
        (measurableSet_lt (measurable_pi_apply i) measurable_const)
  exact h1.inter (h2.inter
    ((measurable_pi_iff.mpr fun i ↦ measurable_real_toNNReal.comp (measurable_pi_apply i)) hA))

private lemma setLIntegral_bhRenewalSlice_nnrealExpMeasure {r : ℝ} (hr : 0 < r) (T : ℝ≥0)
    (j : ℕ) {A : Set (Fin j → ℝ≥0)} (hA : MeasurableSet A)
    {f : (Fin j → ℝ≥0) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ξ in bhRenewalSlice T j ∩ bhRenewalVec j ⁻¹' A, f (bhRenewalVec j ξ)
        ∂(Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure r) =
      ENNReal.ofReal (r ^ j * Real.exp (-r * (T : ℝ))) *
        ∫⁻ t in {t : Fin j → ℝ | StrictMono t ∧ (∀ i : Fin j, 0 < t i ∧ t i < (T : ℝ)) ∧
            (fun i : Fin j ↦ (t i).toNNReal) ∈ A},
          f (fun i : Fin j ↦ (t i).toNNReal) := by
  let Pμ : Measure (ℕ → ℝ≥0) := Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure r
  let S : Set (Fin j → ℝ) := {t : Fin j → ℝ | StrictMono t ∧ ∀ i : Fin j, 0 < t i ∧ t i < (T : ℝ)}
  let φ : (Fin j → ℝ) → (Fin j → ℝ≥0) := fun t i ↦ (t i).toNNReal
  have hS : MeasurableSet S := by
    simpa [S] using measurableSet_openSimplex_exp T j MeasurableSet.univ
  have hφ : Measurable φ :=
    measurable_pi_iff.mpr fun i ↦ measurable_real_toNNReal.comp (measurable_pi_apply i)
  let M₁ : Measure (Fin j → ℝ≥0) := (Pμ.restrict (bhRenewalSlice T j)).map (bhRenewalVec j)
  let M₂ : Measure (Fin j → ℝ≥0) :=
    ENNReal.ofReal (r ^ j * Real.exp (-r * (T : ℝ))) • ((volume.restrict S).map φ)
  have hM : M₁ = M₂ := by
    ext C hC
    rw [Measure.map_apply (measurable_bhRenewalVec j) hC,
      Measure.restrict_apply ((measurable_bhRenewalVec j) hC), Set.inter_comm,
      infinitePi_nnrealExpMeasure_bhRenewalSlice_inter hr T j hC]
    simp only [M₂, smul_apply, smul_eq_mul, Measure.map_apply hφ hC,
      Measure.restrict_apply (hφ hC)]
    congr 2
    ext t
    simp only [S, φ, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
    tauto
  have hl1 : ∫⁻ ξ in bhRenewalSlice T j ∩ bhRenewalVec j ⁻¹' A, f (bhRenewalVec j ξ) ∂Pμ =
      ∫⁻ x, A.indicator f x ∂M₁ := by
    rw [lintegral_map (hf.indicator hA) (measurable_bhRenewalVec j),
      ← lintegral_indicator (measurableSet_bhRenewalSlice T j),
      ← lintegral_indicator ((measurableSet_bhRenewalSlice T j).inter
        ((measurable_bhRenewalVec j) hA))]
    congr 1; ext ξ
    by_cases h1 : ξ ∈ bhRenewalSlice T j <;> by_cases h2 : bhRenewalVec j ξ ∈ A <;>
      simp [h1, h2]
  have hl2 : ∫⁻ x, A.indicator f x ∂M₂ =
      ENNReal.ofReal (r ^ j * Real.exp (-r * (T : ℝ))) *
        ∫⁻ t in {t : Fin j → ℝ | StrictMono t ∧ (∀ i : Fin j, 0 < t i ∧ t i < (T : ℝ)) ∧
            (fun i : Fin j ↦ (t i).toNNReal) ∈ A},
          f (fun i : Fin j ↦ (t i).toNNReal) := by
    rw [lintegral_smul_measure, lintegral_map (hf.indicator hA) hφ, smul_eq_mul,
      ← lintegral_indicator hS,
      ← lintegral_indicator (measurableSet_openSimplex_exp T j hA)]
    congr 2; ext t
    by_cases h1 : StrictMono t ∧ ∀ i : Fin j, 0 < t i ∧ t i < (T : ℝ) <;>
      by_cases h2 : φ t ∈ A <;> simp [S, φ, h1, h2]
  rw [hl1, hM, hl2]

/-- Exponential-lifetime specialization of `Papers.arxiv_2309_05998.measure_bhUnif_lineage_eq`
(`μ = nnrealExpMeasure r`, `r > 0`, `II.tex:176-177`) under an explicit nonexplosion hypothesis. -/
theorem measure_bhUnif_lineage_nnrealExpMeasure_of_ae_finite (ν : Measure ℕ)
    [IsProbabilityMeasure ν] {r : ℝ} (hr : 0 < r) (T : ℝ≥0)
    (hfin : ∀ᵐ ω₁ ∂bhTreeMeasure ν (nnrealExpMeasure r), bhBornCount ω₁ T < ⊤) (j : ℕ)
    {A : Set (Fin j → ℝ≥0)} (hA : MeasurableSet A) (ℓ : Fin j → ℕ)
    {B : Set ℝ} (hB : MeasurableSet B) :
    bhUnifMeasure ν (nnrealExpMeasure r) {ω | 0 < bhPopSize ω.1 T ∧
        (bhUnifPicked T ω).length = j ∧
        bhLineageTimesLen j ω.1 (bhUnifPicked T ω) ∈ A ∧
        bhLineageOffspringLen j ω.1 (bhUnifPicked T ω) = ℓ ∧
        bhUnifMaxMarker T ω ∈ B} =
      ENNReal.ofReal (r ^ j * Real.exp (-r * (T : ℝ))) *
        (∏ i : Fin j, (ℓ i : ℝ≥0∞) * ν {ℓ i}) *
          ∫⁻ p in {t : Fin j → ℝ | StrictMono t ∧ (∀ i : Fin j, 0 < t i ∧ t i < (T : ℝ)) ∧
              (fun i : Fin j ↦ (t i).toNNReal) ∈ A} ×ˢ (B ∩ Ioc (0 : ℝ) 1),
            (∏ i : Fin j, ENNReal.ofReal ((bhPGF ν (nnrealExpMeasure r)
              (T - (p.1 i).toNNReal) p.2) ^ (ℓ i - 1))) := by
  have hprob := isProbabilityMeasure_nnrealExpMeasure hr
  let S_A : Set (Fin j → ℝ) := {t : Fin j → ℝ | StrictMono t ∧
    (∀ i : Fin j, 0 < t i ∧ t i < (T : ℝ)) ∧ (fun i : Fin j ↦ (t i).toNNReal) ∈ A}
  have hS_A : MeasurableSet S_A := measurableSet_openSimplex_exp T j hA
  have hm_f : ∀ s : ℝ, Measurable fun x : Fin j → ℝ≥0 ↦
      ∏ i : Fin j, ENNReal.ofReal ((bhPGF ν (nnrealExpMeasure r) (T - x i) s) ^ (ℓ i - 1)) :=
    fun s ↦ Finset.measurable_prod _ fun i _ ↦ (((measurable_bhPGF ν (nnrealExpMeasure r) s).comp
      (measurable_const.sub (measurable_pi_apply i))).pow_const (ℓ i - 1)).ennreal_ofReal
  have hm_pair : Measurable fun p : (Fin j → ℝ) × ℝ ↦
      ∏ i : Fin j, ENNReal.ofReal ((bhPGF ν (nnrealExpMeasure r)
        (T - (p.1 i).toNNReal) p.2) ^ (ℓ i - 1)) := by
    refine Finset.measurable_prod _ fun i _ ↦ ?_
    have hm_t : Measurable fun p : (Fin j → ℝ) × ℝ ↦ T - (p.1 i).toNNReal :=
      measurable_const.sub (measurable_real_toNNReal.comp ((measurable_pi_apply i).comp
        measurable_fst))
    exact (((measurable_uncurry_bhPGF ν (nnrealExpMeasure r)).comp
      (hm_t.prodMk measurable_snd)).pow_const (ℓ i - 1)).ennreal_ofReal
  rw [measure_bhUnif_lineage_eq ν (nnrealExpMeasure r) T hfin j hA ℓ hB,
    setLIntegral_prod_symm _ (measurable_prod_bhPGF_renewal ν (nnrealExpMeasure r) T j ℓ
      ).aemeasurable.restrict]
  have hcon_s : ∀ s ∈ B ∩ Ioc (0 : ℝ) 1,
      (∫⁻ ξ in bhRenewalSlice T j ∩ bhRenewalVec j ⁻¹' A,
        ∏ i : Fin j, ENNReal.ofReal ((bhPGF ν (nnrealExpMeasure r)
          (T - bhRenewalVec j ξ i) s) ^ (ℓ i - 1))
          ∂(Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure r)) =
      ENNReal.ofReal (r ^ j * Real.exp (-r * (T : ℝ))) *
        ∫⁻ t in S_A, ∏ i : Fin j, ENNReal.ofReal ((bhPGF ν (nnrealExpMeasure r)
          (T - (t i).toNNReal) s) ^ (ℓ i - 1)) := fun s _ ↦
    setLIntegral_bhRenewalSlice_nnrealExpMeasure hr T j hA (hm_f s)
  rw [setLIntegral_congr_fun (hB.inter measurableSet_Ioc) hcon_s]
  have hm_outer : Measurable fun s : ℝ ↦ ∫⁻ t in S_A, ∏ i : Fin j,
      ENNReal.ofReal ((bhPGF ν (nnrealExpMeasure r) (T - (t i).toNNReal) s) ^ (ℓ i - 1)) :=
    Measurable.lintegral_prod_left' hm_pair
  rw [lintegral_const_mul _ hm_outer,
    ← setLIntegral_prod_symm _ hm_pair.aemeasurable.restrict, mul_left_comm, ← mul_assoc]
  rfl

/-- Exponential-lifetime specialization of `Papers.arxiv_2309_05998.measure_bhUnif_lineage_eq`
(`μ = nnrealExpMeasure r`, `r > 0`, `II.tex:176-177`) for finite-mean offspring laws `ν`. -/
theorem measure_bhUnif_lineage_nnrealExpMeasure (ν : Measure ℕ) [HasFiniteOffspringMean ν]
    {r : ℝ} (hr : 0 < r) (T : ℝ≥0) (j : ℕ) {A : Set (Fin j → ℝ≥0)} (hA : MeasurableSet A)
    (ℓ : Fin j → ℕ) {B : Set ℝ} (hB : MeasurableSet B) :
    bhUnifMeasure ν (nnrealExpMeasure r) {ω | 0 < bhPopSize ω.1 T ∧
        (bhUnifPicked T ω).length = j ∧
        bhLineageTimesLen j ω.1 (bhUnifPicked T ω) ∈ A ∧
        bhLineageOffspringLen j ω.1 (bhUnifPicked T ω) = ℓ ∧
        bhUnifMaxMarker T ω ∈ B} =
      ENNReal.ofReal (r ^ j * Real.exp (-r * (T : ℝ))) *
        (∏ i : Fin j, (ℓ i : ℝ≥0∞) * ν {ℓ i}) *
          ∫⁻ p in {t : Fin j → ℝ | StrictMono t ∧ (∀ i : Fin j, 0 < t i ∧ t i < (T : ℝ)) ∧
              (fun i : Fin j ↦ (t i).toNNReal) ∈ A} ×ˢ (B ∩ Ioc (0 : ℝ) 1),
            (∏ i : Fin j, ENNReal.ofReal ((bhPGF ν (nnrealExpMeasure r)
              (T - (p.1 i).toNNReal) p.2) ^ (ℓ i - 1))) := by
  have hprob := isProbabilityMeasure_nnrealExpMeasure hr
  have h0 : offspringMean ν * (nnrealExpMeasure r).real {0} < 1 := by simp [Measure.real]
  exact measure_bhUnif_lineage_nnrealExpMeasure_of_ae_finite ν hr T
    ((ae_forall_bhBornCount_lt_top ν (nnrealExpMeasure r) h0).mono fun _ h ↦ h T) j hA ℓ hB

/-- Exponential-lifetime specialization of
`Papers.arxiv_2309_05998.cond_bhUnif_lineage_marginal_eq` (`μ = nnrealExpMeasure r`, `r > 0`,
`II.tex:176-184`) under an explicit nonexplosion hypothesis. -/
theorem cond_bhUnif_lineage_marginal_nnrealExpMeasure_of_ae_finite (ν : Measure ℕ)
    [IsProbabilityMeasure ν] {r : ℝ} (hr : 0 < r) (T : ℝ≥0)
    (hfin : ∀ᵐ ω₁ ∂bhTreeMeasure ν (nnrealExpMeasure r), bhBornCount ω₁ T < ⊤) (j : ℕ)
    {A : Set (Fin j → ℝ≥0)} (hA : MeasurableSet A) (ℓ : Fin j → ℕ) :
    (bhUnifMeasure ν (nnrealExpMeasure r))[{ω | (bhUnifPicked T ω).length = j ∧
        bhLineageTimesLen j ω.1 (bhUnifPicked T ω) ∈ A ∧
        bhLineageOffspringLen j ω.1 (bhUnifPicked T ω) = ℓ} |
        {ω | 0 < bhPopSize ω.1 T}] =
      ENNReal.ofReal ((1 - bhPGF ν (nnrealExpMeasure r) T 0)⁻¹ *
          (r ^ j * Real.exp (-r * (T : ℝ)))) *
        ((∏ i : Fin j, (ℓ i : ℝ≥0∞) * ν {ℓ i}) *
          ∫⁻ s in Ioo (0 : ℝ) 1,
            ∫⁻ t in {t : Fin j → ℝ | StrictMono t ∧ (∀ i : Fin j, 0 < t i ∧ t i < (T : ℝ)) ∧
                (fun i : Fin j ↦ (t i).toNNReal) ∈ A},
              (∏ i : Fin j, ENNReal.ofReal ((bhPGF ν (nnrealExpMeasure r)
                (T - (t i).toNNReal) s) ^ (ℓ i - 1)))) := by
  have hprob := isProbabilityMeasure_nnrealExpMeasure hr
  have hsurv := bhPGF_nnrealExpMeasure_zero_lt_one ν hr T
  have hm_f : ∀ s : ℝ, Measurable fun x : Fin j → ℝ≥0 ↦
      ∏ i : Fin j, ENNReal.ofReal ((bhPGF ν (nnrealExpMeasure r) (T - x i) s) ^ (ℓ i - 1)) :=
    fun s ↦ Finset.measurable_prod _ fun i _ ↦ (((measurable_bhPGF ν (nnrealExpMeasure r) s).comp
      (measurable_const.sub (measurable_pi_apply i))).pow_const (ℓ i - 1)).ennreal_ofReal
  have hm_pair : Measurable fun p : (Fin j → ℝ) × ℝ ↦
      ∏ i : Fin j, ENNReal.ofReal ((bhPGF ν (nnrealExpMeasure r)
        (T - (p.1 i).toNNReal) p.2) ^ (ℓ i - 1)) := by
    refine Finset.measurable_prod _ fun i _ ↦ ?_
    have hm_t : Measurable fun p : (Fin j → ℝ) × ℝ ↦ T - (p.1 i).toNNReal :=
      measurable_const.sub (measurable_real_toNNReal.comp ((measurable_pi_apply i).comp
        measurable_fst))
    exact (((measurable_uncurry_bhPGF ν (nnrealExpMeasure r)).comp
      (hm_t.prodMk measurable_snd)).pow_const (ℓ i - 1)).ennreal_ofReal
  rw [cond_bhUnif_lineage_marginal_eq ν (nnrealExpMeasure r) T hfin hsurv j hA ℓ]
  have hcon_s : ∀ s ∈ Ioo (0 : ℝ) 1,
      (∫⁻ ξ in bhRenewalSlice T j ∩ bhRenewalVec j ⁻¹' A,
        ∏ i : Fin j, ENNReal.ofReal ((bhPGF ν (nnrealExpMeasure r)
          (T - bhRenewalVec j ξ i) s) ^ (ℓ i - 1))
          ∂(Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure r)) =
      ENNReal.ofReal (r ^ j * Real.exp (-r * (T : ℝ))) *
        ∫⁻ t in {t : Fin j → ℝ | StrictMono t ∧ (∀ i : Fin j, 0 < t i ∧ t i < (T : ℝ)) ∧
            (fun i : Fin j ↦ (t i).toNNReal) ∈ A},
          ∏ i : Fin j, ENNReal.ofReal ((bhPGF ν (nnrealExpMeasure r)
            (T - (t i).toNNReal) s) ^ (ℓ i - 1)) := fun s _ ↦
    setLIntegral_bhRenewalSlice_nnrealExpMeasure hr T j hA (hm_f s)
  rw [setLIntegral_congr_fun measurableSet_Ioo hcon_s]
  have hm_outer : Measurable fun s : ℝ ↦ ∫⁻ t in {t : Fin j → ℝ | StrictMono t ∧
      (∀ i : Fin j, 0 < t i ∧ t i < (T : ℝ)) ∧ (fun i : Fin j ↦ (t i).toNNReal) ∈ A},
      ∏ i : Fin j, ENNReal.ofReal ((bhPGF ν (nnrealExpMeasure r)
        (T - (t i).toNNReal) s) ^ (ℓ i - 1)) :=
    Measurable.lintegral_prod_left' hm_pair
  rw [lintegral_const_mul _ hm_outer,
    ENNReal.ofReal_mul (inv_nonneg.mpr (sub_pos.mpr hsurv).le)]
  ring

/-- Exponential-lifetime specialization of
`Papers.arxiv_2309_05998.cond_bhUnif_lineage_marginal_eq` (`μ = nnrealExpMeasure r`, `r > 0`,
`II.tex:176-184`) for finite-mean offspring laws `ν`. -/
theorem cond_bhUnif_lineage_marginal_nnrealExpMeasure (ν : Measure ℕ)
    [HasFiniteOffspringMean ν] {r : ℝ} (hr : 0 < r) (T : ℝ≥0) (j : ℕ)
    {A : Set (Fin j → ℝ≥0)} (hA : MeasurableSet A) (ℓ : Fin j → ℕ) :
    (bhUnifMeasure ν (nnrealExpMeasure r))[{ω | (bhUnifPicked T ω).length = j ∧
        bhLineageTimesLen j ω.1 (bhUnifPicked T ω) ∈ A ∧
        bhLineageOffspringLen j ω.1 (bhUnifPicked T ω) = ℓ} |
        {ω | 0 < bhPopSize ω.1 T}] =
      ENNReal.ofReal ((1 - bhPGF ν (nnrealExpMeasure r) T 0)⁻¹ *
          (r ^ j * Real.exp (-r * (T : ℝ)))) *
        ((∏ i : Fin j, (ℓ i : ℝ≥0∞) * ν {ℓ i}) *
          ∫⁻ s in Ioo (0 : ℝ) 1,
            ∫⁻ t in {t : Fin j → ℝ | StrictMono t ∧ (∀ i : Fin j, 0 < t i ∧ t i < (T : ℝ)) ∧
                (fun i : Fin j ↦ (t i).toNNReal) ∈ A},
              (∏ i : Fin j, ENNReal.ofReal ((bhPGF ν (nnrealExpMeasure r)
                (T - (t i).toNNReal) s) ^ (ℓ i - 1)))) := by
  have hprob := isProbabilityMeasure_nnrealExpMeasure hr
  have h0 : offspringMean ν * (nnrealExpMeasure r).real {0} < 1 := by simp [Measure.real]
  exact cond_bhUnif_lineage_marginal_nnrealExpMeasure_of_ae_finite ν hr T
    ((ae_forall_bhBornCount_lt_top ν (nnrealExpMeasure r) h0).mono fun _ h ↦ h T) j hA ℓ

/-- Biased compound Poisson rate (`II.tex:182`): under exponential lifetimes
`μ = nnrealExpMeasure r` (`r > 0`), the conditional expectation given `{0 < N_T}` of the
`S`-dependent Poisson size-`ℓ` reproduction intensity `r * ℓ * ν.real {ℓ} * F_{T-t}(S)^{ℓ-1}`
equals `r * ℓ * ν.real {ℓ} * B(t, T, ℓ)`. -/
theorem bhRateBias_mul_exp_rate_eq_integral_cond (ν : Measure ℕ) [IsProbabilityMeasure ν]
    {r : ℝ} (hr : 0 < r) (t T : ℝ≥0) (ℓ : ℕ) :
    r * (ℓ : ℝ) * ν.real {ℓ} * bhRateBias ν (nnrealExpMeasure r) t T ℓ =
      ∫ ω, r * (ℓ : ℝ) * ν.real {ℓ} *
          (bhPGF ν (nnrealExpMeasure r) (T - t) (bhUnifMaxMarker T ω)) ^ (ℓ - 1)
        ∂(bhUnifMeasure ν (nnrealExpMeasure r))[| {ω | 0 < bhPopSize ω.1 T}] := by
  have hprob := isProbabilityMeasure_nnrealExpMeasure hr
  rw [integral_const_mul,
    ← bhRateBias_eq_integral_cond_bhUnifMaxMarker ν (nnrealExpMeasure r) t T ℓ
      (bhPGF_nnrealExpMeasure_zero_lt_one ν hr T)]

end ExponentialSpecialization


end Papers.arxiv_2309_05998
