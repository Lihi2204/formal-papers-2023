module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Botao Hao, Rahul Jain, Tor Lattimore,
   Benjamin Van Roy, Zheng Wen, "Leveraging Demonstrations to Improve Online Learning: Quality
   Matters", arXiv:2302.03319 (v4), https://arxiv.org/abs/2302.03319. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_03319.Setting
public import Papers.arxiv_2302_03319.RegretDecomposition
public import Mathlib.Probability.Distributions.Binomial
public import Papers.arxiv_2302_03319.GaussianOrderStatistics
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Real

/-!
# Informative Action Set Bound for Gaussian Bandits (Lemma 4.5)

Formalizes Lemma 4.5 (`lemma:lemma1`) of Botao Hao, Rahul Jain, Tor Lattimore, Benjamin Van Roy,
and Zheng Wen, *"Leveraging Demonstrations to Improve Online Learning: Quality Matters"*
(`arXiv:2302.03319v4`), building on the Gaussian tail, binomial concentration, and
order-statistic disintegration results in `GaussianOrderStatistics.lean`. Theorem 4.6
(`thm:main-regretbound`, Eq. `eqn:final_bound`) is proved in `InformedTSBound.lean`.

## Main declarations

- `Papers.«arxiv-2302.03319».demonstratedActions_isInformative`: Lemma 4.5 (`lemma:lemma1`), part 1,
  proving that the deduplicated demonstration set $\mathcal{U}_A$ is $(1 - f_1)$-informative when
  $K \ge \log_2 T$.
- `Papers.«arxiv-2302.03319».expected_card_demonstratedActions_le`: Lemma 4.5 (`lemma:lemma1`),
  part 2, proving $\mathbb{E}[|\mathcal{U}_A|] \le f_2$ (`informativeCardBound`).
- `Papers.«arxiv-2302.03319».demonstratedActions_isInformative_and_card_le`: combined statement
  of Lemma 4.5 (`lemma:lemma1`).

## Source correspondence

- `theory.tex` (Section 4.3, Lemma 4.5 `lemma:lemma1`).
- `appendix.tex` (Section C `sec:proof_lemma1`).

## Formalization notes

See `Papers/arxiv-2302.03319/README.md` (`## Formalization Notes`) for constant-factor and regime
conditions in Lemma 4.5.
-/

public section

namespace Papers.arxiv_2302_03319

open scoped BigOperators ENNReal NNReal unitInterval
open MeasureTheory ProbabilityTheory

private lemma integrable_finset_sum_aux {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_aux {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_aux s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma finset_prod_le_one_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (mul_le_of_le_one_right (h0 a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi)))).trans
      (h1 a (Finset.mem_insert_self a s))

private lemma integrable_of_nonneg_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Measurable f) (C : ℝ)
    (h0 : ∀ ω, 0 ≤ f ω) (hC : ∀ ω, f ω ≤ C) : Integrable f P :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (h0 ω)]; exact hC ω)

private lemma integral_const_prob {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (c : ℝ) : ∫ _ω : Ω, c ∂P = c := by simp [Measure.real]

section GaussianBanditInformativeSet

private lemma prob_max_gaussian_nonpos_eq_integral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : ℕ}
    (θ : Ω → EuclideanSpace ℝ (Fin K)) (hθ_meas : Measurable θ)
    (hθ_law : ∀ i : Fin K, HasLaw (fun ω ↦ (θ ω).ofLp i) (gaussianReal 0 1) P)
    (hθ_indep : iIndepFun (fun i ω ↦ (θ ω).ofLp i) P)
    (optArmFn : EuclideanSpace ℝ (Fin K) → Fin K) (hopt_meas : Measurable optArmFn)
    (hopt : IsOptimalArm (stdBasisArm K) θ (fun ω ↦ optArmFn (θ ω))) :
    P.real {ω | ∀ i : Fin K, (θ ω).ofLp i ≤ 0} =
      ∫ x in Set.Iic (0 : ℝ), (K : ℝ) * stdNormalCDF x ^ (K - 1) ∂gaussianReal 0 1 := by
  classical
  have hties := ae_no_gaussian_ties θ hθ_law hθ_indep
  have harm : ∀ a₁ : Fin K,
      P.real {ω | optArmFn (θ ω) = a₁ ∧ (θ ω).ofLp a₁ ≤ 0} =
        ∫ x in Set.Iic (0 : ℝ), stdNormalCDF x ^ (K - 1) ∂gaussianReal 0 1 := by
    intro a₁
    have hae : {ω | optArmFn (θ ω) = a₁ ∧ (θ ω).ofLp a₁ ≤ 0} =ᵐ[P]
        {ω | (θ ω).ofLp a₁ ≤ 0 ∧ ∀ b ∈ Finset.univ.erase a₁, (θ ω).ofLp b ≤ (θ ω).ofLp a₁} := by
      filter_upwards [hties] with ω hω
      refine ⟨fun h ↦ ⟨h.2, fun b _ ↦ ?_⟩, fun h ↦ ⟨?_, h.1⟩⟩
      · have hb := hopt ω b
        dsimp only at hb
        rw [h.1, actionMeanReward_stdBasisArm, actionMeanReward_stdBasisArm] at hb; exact hb
      · by_contra hne
        have h2 := hopt ω a₁
        dsimp only at h2
        rw [actionMeanReward_stdBasisArm, actionMeanReward_stdBasisArm] at h2
        exact hω (optArmFn (θ ω)) a₁ hne
          (le_antisymm (h.2 _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)) h2)
    rw [measureReal_congr hae]
    let E_neg : Set (ℝ × (OtherArms K a₁ → ℝ)) := {p | p.1 ≤ 0 ∧ ∀ b : OtherArms K a₁, p.2 b ≤ p.1}
    have heq_neg : {p : ℝ × (OtherArms K a₁ → ℝ) | ∀ b : OtherArms K a₁, p.2 b ≤ p.1} =
        ⋂ b : OtherArms K a₁, {p : ℝ × (OtherArms K a₁ → ℝ) | p.2 b ≤ p.1} := by ext p; simp
    have hE_meas : MeasurableSet E_neg :=
      (measurableSet_le measurable_fst measurable_const).inter
        (heq_neg ▸ MeasurableSet.iInter fun b ↦
          measurableSet_le ((measurable_pi_apply b).comp measurable_snd) measurable_fst)
    have hpre : {ω | (θ ω).ofLp a₁ ≤ 0 ∧ ∀ b ∈ Finset.univ.erase a₁, (θ ω).ofLp b ≤ (θ ω).ofLp a₁} =
        {ω | ((θ ω).ofLp a₁, fun b : OtherArms K a₁ ↦ (θ ω).ofLp b.1) ∈ E_neg} := by
      ext ω; simp only [Set.mem_ofPred_eq, E_neg]
      exact and_congr_right fun _ ↦ ⟨fun h b ↦ h b.1 b.2, fun h b hb ↦ h ⟨b, hb⟩⟩
    rw [hpre, gaussian_order_stat_slice_prob θ hθ_meas hθ_law hθ_indep a₁ E_neg hE_meas,
      ← integral_indicator measurableSet_Iic]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ≤ 0
    · simp only [Set.indicator_of_mem (Set.mem_Iic.mpr hx)]
      let Y_other : Ω → (OtherArms K a₁ → ℝ) := fun ω b ↦ (θ ω).ofLp b.1
      have hY_meas : Measurable Y_other :=
        Measurable.of_eval fun b ↦ measurable_euc_coord θ hθ_meas b.1
      rw [show Prod.mk x ⁻¹' E_neg =
            ⋂ b : OtherArms K a₁, (fun y : OtherArms K a₁ → ℝ ↦ y b) ⁻¹' Set.Iic x
            by ext y; simp [E_neg, hx],
          map_measureReal_apply hY_meas
            (MeasurableSet.iInter fun b ↦ measurableSet_Iic.preimage (measurable_pi_apply b)),
          show Y_other ⁻¹'
              (⋂ b : OtherArms K a₁, (fun y : OtherArms K a₁ → ℝ ↦ y b) ⁻¹' Set.Iic x) =
            ⋂ i ∈ Finset.univ.erase a₁, (fun ω ↦ (θ ω).ofLp i) ⁻¹' Set.Iic x by
            ext ω; simp only [Set.mem_preimage, Set.mem_iInter, Set.mem_Iic, Y_other]
            exact ⟨fun h i hi ↦ h ⟨i, hi⟩, fun h b ↦ h b.1 b.2⟩,
          Measure.real,
          hθ_indep.measure_inter_preimage_eq_mul
            (Finset.univ.erase a₁) (fun _ _ ↦ measurableSet_Iic),
          ENNReal.toReal_prod]
      have h1 : ∀ i ∈ Finset.univ.erase a₁,
          (P ((fun ω ↦ (θ ω).ofLp i) ⁻¹' Set.Iic x)).toReal = stdNormalCDF x := fun i _ ↦ by
        rw [Measure.map_apply_of_aemeasurable (hθ_law i).aemeasurable measurableSet_Iic |>.symm,
          (hθ_law i).map_eq, ← Measure.real, stdNormalCDF_eq_measureReal_Iic]
      rw [Finset.prod_congr rfl h1, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ a₁),
        Finset.card_univ, Fintype.card_fin]
    · simp only [Set.indicator_of_notMem (Set.mem_Iic.not.mpr hx)]
      rw [show Prod.mk x ⁻¹' E_neg = ∅ by ext y; simp [E_neg, hx], measureReal_empty]
  have hbu := measureReal_biUnion_finset (μ := P) (s := (Finset.univ : Finset (Fin K)))
    (f := fun a₁ ↦ {ω | optArmFn (θ ω) = a₁ ∧ (θ ω).ofLp a₁ ≤ 0})
    (fun _ _ _ _ hne_a ↦ by
      change Disjoint _ _; rw [Set.disjoint_left]; intro ω h1 h2
      exact hne_a (h1.1.symm.trans h2.1))
    (fun a₁ _ ↦ ((hopt_meas.comp hθ_meas) (measurableSet_singleton a₁)).inter
      ((measurable_euc_coord θ hθ_meas a₁) measurableSet_Iic))
  rw [show {ω | ∀ i : Fin K, (θ ω).ofLp i ≤ 0} =
      ⋃ a₁ ∈ (Finset.univ : Finset (Fin K)),
        {ω | optArmFn (θ ω) = a₁ ∧ (θ ω).ofLp a₁ ≤ 0} by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
          refine ⟨fun hall ↦ ⟨optArmFn (θ ω), Finset.mem_univ _, rfl, hall _⟩,
            fun ⟨a₁, _, ha₁, hle⟩ i ↦ ?_⟩
          have hi := hopt ω i
          dsimp only at hi
          rw [ha₁, actionMeanReward_stdBasisArm, actionMeanReward_stdBasisArm] at hi
          exact hi.trans hle, hbu]
  simp_rw [harm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← integral_const_mul]

private lemma demonstratedActions_fail_prob_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K N : ℕ} (hK : 1 ≤ K) {β : ℝ}
    (θ ϑ : Ω → EuclideanSpace ℝ (Fin K)) (hθ_meas : Measurable θ) (hϑ_meas : Measurable ϑ)
    (optArmFn : EuclideanSpace ℝ (Fin K) → Fin K) (hopt_meas : Measurable optArmFn)
    (demoActions : Fin N → Ω → Fin K) (hdemo_meas : ∀ n : Fin N, Measurable (demoActions n))
    (hdemo_cond : ∀ (E : Set (EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K))),
      MeasurableSet E → ∀ (a : Fin N → Fin K),
        P.real {ω | (θ ω, ϑ ω) ∈ E ∧ ∀ n : Fin N, demoActions n ω = a n} =
          ∫ ω in (fun ω ↦ (θ ω, ϑ ω)) ⁻¹' E,
            ∏ n : Fin N, softmaxExpertProb β (stdBasisArm K) (ϑ ω) (a n) ∂P) :
    P.real {ω | optArmFn (θ ω) ∉ demonstratedActions (fun n ↦ demoActions n ω)} =
      ∫ ω, ∏ _n : Fin N, (1 - softmaxExpertProb β (stdBasisArm K) (ϑ ω) (optArmFn (θ ω))) ∂P := by
  classical
  have _ : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
  have harm_eq : ∀ a' : Fin K,
      P.real {ω | optArmFn (θ ω) = a' ∧ ∀ n : Fin N, demoActions n ω ≠ a'} =
        ∫ ω in (fun ω ↦ (θ ω, ϑ ω)) ⁻¹' {p | optArmFn p.1 = a'},
          ∏ n : Fin N, (1 - softmaxExpertProb β (stdBasisArm K) (ϑ ω) a') ∂P := by
    intro a'
    have hbu := measureReal_biUnion_finset (μ := P)
      (s := (Finset.univ : Finset (Fin N → OtherArms K a')))
      (f := fun f ↦ {ω | (θ ω, ϑ ω) ∈ {p | optArmFn p.1 = a'} ∧
        ∀ n : Fin N, demoActions n ω = (f n).1})
      (fun _ _ _ _ hne_f ↦ by
        change Disjoint _ _; rw [Set.disjoint_left]; intro ω h1 h2
        apply hne_f; funext n; exact Subtype.ext ((h1.2 n).symm.trans (h2.2 n)))
      (fun f _ ↦ by
        rw [show {ω | (θ ω, ϑ ω) ∈ {p | optArmFn p.1 = a'} ∧
              ∀ n : Fin N, demoActions n ω = (f n).1} =
            ((optArmFn ∘ θ) ⁻¹' {a'}) ∩ ⋂ n : Fin N, (demoActions n) ⁻¹' {(f n).1} by ext ω; simp]
        exact ((hopt_meas.comp hθ_meas) (measurableSet_singleton a')).inter
          (MeasurableSet.iInter fun n ↦ (hdemo_meas n) (measurableSet_singleton (f n).1)))
    rw [show {ω | optArmFn (θ ω) = a' ∧ ∀ n : Fin N, demoActions n ω ≠ a'} =
        ⋃ f ∈ (Finset.univ : Finset (Fin N → OtherArms K a')),
          {ω | (θ ω, ϑ ω) ∈ {p | optArmFn p.1 = a'} ∧ ∀ n : Fin N, demoActions n ω = (f n).1} by
            ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
            refine ⟨fun ⟨ha', hall⟩ ↦ ⟨fun n ↦
              ⟨demoActions n ω, Finset.mem_erase.mpr ⟨hall n, Finset.mem_univ _⟩⟩,
              Finset.mem_univ _, ha', fun _ ↦ rfl⟩,
              fun ⟨f, _, ha', hf⟩ ↦ ⟨ha', fun n ↦ by
                rw [hf n]; exact (Finset.mem_erase.mp (f n).2).1⟩⟩, hbu]
    simp_rw [hdemo_cond {p | optArmFn p.1 = a'}
      ((hopt_meas (measurableSet_singleton a')).preimage measurable_fst) _]
    have hint_f : ∀ f ∈ (Finset.univ : Finset (Fin N → OtherArms K a')),
        IntegrableOn (fun ω ↦ ∏ n : Fin N, softmaxExpertProb β (stdBasisArm K) (ϑ ω) (f n).1)
          ((fun ω ↦ (θ ω, ϑ ω)) ⁻¹' {p | optArmFn p.1 = a'}) P := fun f _ ↦
      (integrable_softmax_prod β ϑ hϑ_meas fun n ↦ (f n).1).integrableOn
    rw [← integral_finset_sum_aux _ hint_f]
    refine setIntegral_congr_fun
      ((hopt_meas.comp hθ_meas) (measurableSet_singleton a')) fun ω _ ↦ ?_
    rw [← Fintype.prod_sum
      (fun (_ : Fin N) (b : OtherArms K a') ↦ softmaxExpertProb β (stdBasisArm K) (ϑ ω) b.1)]
    refine Finset.prod_congr rfl fun n _ ↦ ?_
    rw [Finset.sum_coe_sort (Finset.univ.erase a') _,
      Finset.sum_erase_eq_sub (Finset.mem_univ a'), softmaxExpertProb_sum_eq_one]
  have hbu2 := measureReal_biUnion_finset (μ := P) (s := (Finset.univ : Finset (Fin K)))
    (f := fun a' ↦ {ω | optArmFn (θ ω) = a' ∧ ∀ n : Fin N, demoActions n ω ≠ a'})
    (fun _ _ _ _ hne_a ↦ by
      change Disjoint _ _; rw [Set.disjoint_left]; intro ω h1 h2
      exact hne_a (h1.1.symm.trans h2.1))
    (fun a' _ ↦ by
      rw [show {ω | optArmFn (θ ω) = a' ∧ ∀ n : Fin N, demoActions n ω ≠ a'} =
          ((optArmFn ∘ θ) ⁻¹' {a'}) ∩ ⋂ n : Fin N, ((demoActions n) ⁻¹' {a'})ᶜ by ext ω; simp]
      exact ((hopt_meas.comp hθ_meas) (measurableSet_singleton a')).inter
        (MeasurableSet.iInter fun n ↦ ((hdemo_meas n) (measurableSet_singleton a')).compl))
  rw [show {ω | optArmFn (θ ω) ∉ demonstratedActions (fun n ↦ demoActions n ω)} =
      ⋃ a' ∈ (Finset.univ : Finset (Fin K)),
        {ω | optArmFn (θ ω) = a' ∧ ∀ n : Fin N, demoActions n ω ≠ a'} by
          ext ω; simp only [Set.mem_ofPred_eq, mem_demonstratedActions, not_exists, Set.mem_iUnion]
          exact ⟨fun h ↦ ⟨optArmFn (θ ω), Finset.mem_univ _, rfl, h⟩,
            fun ⟨a', _, ha', h⟩ ↦ ha' ▸ h⟩, hbu2]
  simp_rw [harm_eq]
  have hint_a' : ∀ a' ∈ (Finset.univ : Finset (Fin K)),
      Integrable (fun ω ↦ ((optArmFn ∘ θ) ⁻¹' {a'}).indicator
        (fun ω' ↦ ∏ n : Fin N, (1 - softmaxExpertProb β (stdBasisArm K) (ϑ ω') a')) ω) P :=
    fun a' _ ↦ (integrable_one_sub_softmax_prod β ϑ hϑ_meas (fun _ ↦ a') measurable_const).indicator
      ((hopt_meas.comp hθ_meas) (measurableSet_singleton a'))
  have hsum_ind : ∑ a' : Fin K,
      ∫ ω in (fun ω ↦ (θ ω, ϑ ω)) ⁻¹' {p | optArmFn p.1 = a'},
        ∏ n : Fin N, (1 - softmaxExpertProb β (stdBasisArm K) (ϑ ω) a') ∂P =
      ∑ a' : Fin K, ∫ ω, ((optArmFn ∘ θ) ⁻¹' {a'}).indicator
        (fun ω' ↦ ∏ n : Fin N, (1 - softmaxExpertProb β (stdBasisArm K) (ϑ ω') a')) ω ∂P :=
    Finset.sum_congr rfl fun a' _ ↦
      (integral_indicator ((hopt_meas.comp hθ_meas) (measurableSet_singleton a'))).symm
  rw [hsum_ind, ← integral_finset_sum_aux (s := Finset.univ)
    (f := fun a' ω ↦ ((optArmFn ∘ θ) ⁻¹' {a'}).indicator
      (fun ω' ↦ ∏ n : Fin N, (1 - softmaxExpertProb β (stdBasisArm K) (ϑ ω') a')) ω) hint_a']
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [Finset.sum_eq_single (s := Finset.univ)
    (f := fun a' ↦ ((optArmFn ∘ θ) ⁻¹' {a'}).indicator
      (fun ω' ↦ ∏ n : Fin N, (1 - softmaxExpertProb β (stdBasisArm K) (ϑ ω') a')) ω)
    (optArmFn (θ ω))]
  · simp
  · intro a' _ hne; simp [Set.indicator_of_notMem, Ne.symm hne]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

private lemma prob_noise_linf_compl_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K T : ℕ} (hK : 1 ≤ K) (hT : 1 ≤ T)
    {lam : ℝ} (hlam : 0 < lam) (θ ϑ : Ω → EuclideanSpace ℝ (Fin K))
    (hϑ_diff : ∀ i : Fin K, HasLaw (fun ω ↦ (ϑ ω).ofLp i - (θ ω).ofLp i)
      (gaussianReal 0 ⟨1 / lam ^ 2, by positivity⟩) P) :
    P.real {ω | ∀ i : Fin K, |(ϑ ω).ofLp i - (θ ω).ofLp i| ≤
      Real.sqrt (2 * Real.log ((T : ℝ) * (K : ℝ))) / lam}ᶜ ≤ 1 / (T : ℝ) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hTK1 : 1 ≤ (T : ℝ) * (K : ℝ) := by
    nlinarith [show (1 : ℝ) ≤ (T : ℝ) from Nat.one_le_cast.mpr hT,
      show (1 : ℝ) ≤ (K : ℝ) from Nat.one_le_cast.mpr hK]
  set r := Real.sqrt (2 * Real.log ((T : ℝ) * (K : ℝ))) / lam
  have hsub : {ω | ∀ i : Fin K, |(ϑ ω).ofLp i - (θ ω).ofLp i| ≤ r}ᶜ ⊆
      {ω | ∃ i : Fin K, r ≤ |(ϑ ω).ofLp i - (θ ω).ofLp i|} := by
    intro ω hω; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hω
    obtain ⟨i, hi⟩ := hω; exact ⟨i, le_of_lt hi⟩
  let v : ℝ≥0 := ⟨1 / lam ^ 2, by positivity⟩
  have hv : 0 < v := by rw [← NNReal.coe_lt_coe]; exact div_pos zero_lt_one (sq_pos_of_pos hlam)
  have htail := gaussian_sup_abs_tail_le (fun i ω ↦ (ϑ ω).ofLp i - (θ ω).ofLp i) hv hϑ_diff
    (t := r) (div_nonneg (Real.sqrt_nonneg _) (le_of_lt hlam))
  have hcalc : (K : ℝ) * Real.exp (-r ^ 2 / (2 * (v : ℝ))) = 1 / (T : ℝ) := by
    have hr_sq : r ^ 2 = 2 * Real.log ((T : ℝ) * (K : ℝ)) / lam ^ 2 := by
      dsimp only [r]; rw [div_pow, Real.sq_sqrt (mul_nonneg zero_le_two (Real.log_nonneg hTK1))]
    have hexp_arg : -r ^ 2 / (2 * (v : ℝ)) = -Real.log ((T : ℝ) * (K : ℝ)) := by
      change -r ^ 2 / (2 * (1 / lam ^ 2)) = -Real.log ((T : ℝ) * (K : ℝ))
      rw [hr_sq]; field_simp [ne_of_gt hlam]
    rw [hexp_arg, Real.exp_neg, Real.exp_log (by positivity)]
    field_simp [ne_of_gt hK_pos, ne_of_gt hT_pos]
  exact (measureReal_mono hsub).trans (htail.trans (le_of_eq hcalc))

/-- Lemma 4.5 (`theory.tex`, `lemma:lemma1`, part 1, and `appendix.tex`, Section C): under a
standard Gaussian prior $\theta \sim \mathcal{N}(0, I_K)$, noisy expert knowledge $\vartheta -
\theta \sim \mathcal{N}(0, I_K / \lambda^2)$, and $N$ conditionally independent softmax
demonstrations, if $K \ge \log_2 T$ and $\alpha_1 < 1$, then $\mathcal{U}_A$ is
$(1 - f_1)$-informative with `informativeFailureBound` ($3/T + \cdots$). -/
theorem demonstratedActions_isInformative {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K N T : ℕ} (hK : 2 ≤ K)
    (hT : 1 ≤ T) (hlog2 : Real.logb 2 (T : ℝ) ≤ (K : ℝ))
    {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam) (hTβ : 1 < (T : ℝ) * β)
    (hα₁ : deliberatenessPenalty K T β < 1)
    (hf₁_le_one : informativeFailureBound K N T
      (deliberatenessPenalty K T β) (knowledgeabilityPenalty K T β lam) β ≤ 1)
    (θ ϑ : Ω → EuclideanSpace ℝ (Fin K)) (hθ_meas : Measurable θ) (hϑ_meas : Measurable ϑ)
    (hθ_law : ∀ i : Fin K, HasLaw (fun ω ↦ (θ ω).ofLp i) (gaussianReal 0 1) P)
    (hθ_indep : iIndepFun (fun i ω ↦ (θ ω).ofLp i) P)
    (hϑ_diff : ∀ i : Fin K, HasLaw (fun ω ↦ (ϑ ω).ofLp i - (θ ω).ofLp i)
      (gaussianReal 0 ⟨1 / lam ^ 2, by positivity⟩) P)
    (optArmFn : EuclideanSpace ℝ (Fin K) → Fin K) (hopt_meas : Measurable optArmFn)
    (hopt : IsOptimalArm (stdBasisArm K) θ (fun ω ↦ optArmFn (θ ω)))
    (demoActions : Fin N → Ω → Fin K) (hdemo_meas : ∀ n : Fin N, Measurable (demoActions n))
    (hdemo_cond : ∀ (E : Set (EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K))),
      MeasurableSet E → ∀ (a : Fin N → Fin K),
        P.real {ω | (θ ω, ϑ ω) ∈ E ∧ ∀ n : Fin N, demoActions n ω = a n} =
          ∫ ω in (fun ω ↦ (θ ω, ϑ ω)) ⁻¹' E,
            ∏ n : Fin N, softmaxExpertProb β (stdBasisArm K) (ϑ ω) (a n) ∂P) :
    IsInformativeSet (fun ω ↦ demonstratedActions (fun n ↦ demoActions n ω))
      (fun ω ↦ optArmFn (θ ω)) P
      (informativeFailureBound K N T
        (deliberatenessPenalty K T β) (knowledgeabilityPenalty K T β lam) β) := by
  classical
  have _ : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr (by omega)
  let α₁ := deliberatenessPenalty K T β
  let α₂ := knowledgeabilityPenalty K T β lam
  let f₁ := informativeFailureBound K N T α₁ α₂ β
  let Δ := Real.log ((T : ℝ) * β) / β
  have hΔ_pos : 0 < Δ := div_pos (Real.log_pos hTβ) hβ
  have hexp_Δ : Real.exp (-β * Δ) = 1 / ((T : ℝ) * β) := by
    have h1 : -β * Δ = -Real.log ((T : ℝ) * β) := by dsimp only [Δ]; field_simp [ne_of_gt hβ]
    rw [h1, Real.exp_neg, Real.exp_log (by linarith), one_div]
  have hα₁_pos : 0 < α₁ := mul_pos hK_pos (lt_min hΔ_pos zero_lt_one)
  let r := Real.sqrt (2 * Real.log ((T : ℝ) * (K : ℝ))) / lam
  have hexp_2βr : Real.exp (2 * β * r) = α₂ := by
    dsimp only [α₂, r]; rw [knowledgeabilityPenalty_def]; congr 1; ring
  let E₁ : Set Ω := {ω | ∀ i : Fin K, |(ϑ ω).ofLp i - (θ ω).ofLp i| ≤ r}
  have hE₁_meas : MeasurableSet E₁ := by
    rw [show E₁ = ⋂ i : Fin K, {ω | |(ϑ ω).ofLp i - (θ ω).ofLp i| ≤ r} by ext ω; simp [E₁]]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le
      (continuous_abs.measurable.comp
        ((measurable_euc_coord ϑ hϑ_meas i).sub (measurable_euc_coord θ hθ_meas i)))
      measurable_const
  have hE₁_compl : P.real E₁ᶜ ≤ 1 / (T : ℝ) :=
    prob_noise_linf_compl_le (by omega) hT hlam θ ϑ hϑ_diff
  have hα₂_ge : 1 ≤ α₂ := one_le_knowledgeabilityPenalty K T (le_of_lt hβ) hlam (by nlinarith)
  let g_fail : ℕ → ℝ := fun k ↦
    (1 - (α₂ * (((k + 1 : ℕ) : ℝ) + (K : ℝ) / ((T : ℝ) * β)))⁻¹) ^ N
  have hg_fail_nonneg : ∀ k : ℕ, 0 ≤ g_fail k := fun k ↦
    pow_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ (by
      have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos k)
      have : 0 ≤ (K : ℝ) / ((T : ℝ) * β) := by positivity
      nlinarith))) N
  have hg_fail_le_one : ∀ k : ℕ, g_fail k ≤ 1 := fun k ↦
    pow_le_one₀ (sub_nonneg.mpr (inv_le_one_of_one_le₀ (by
      have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos k)
      have : 0 ≤ (K : ℝ) / ((T : ℝ) * β) := by positivity
      nlinarith))) (sub_le_self 1 (by positivity))
  have hpt_E₁ : ∀ ω ∈ E₁,
      ∏ n : Fin N, (1 - softmaxExpertProb β (stdBasisArm K) (ϑ ω) (optArmFn (θ ω))) ≤
        g_fail ((nearOptimalSet (θ ω) (optArmFn (θ ω)) Δ).card - 1) := by
    intro ω hω
    have hcard_pos : 1 ≤ (nearOptimalSet (θ ω) (optArmFn (θ ω)) Δ).card :=
      Finset.card_pos.mpr ⟨optArmFn (θ ω), optimalArm_mem_nearOptimalSet (θ ω) _ (le_of_lt hΔ_pos)⟩
    have hsm := softmax_optimal_lower_bound (Δ := Δ) (θ ω) (ϑ ω) (optArmFn (θ ω)) (hopt ω)
      (le_of_lt hβ) hω
    have hcard_cast : ((nearOptimalSet (θ ω) (optArmFn (θ ω)) Δ).card : ℝ) =
        (((nearOptimalSet (θ ω) (optArmFn (θ ω)) Δ).card - 1 + 1 : ℕ) : ℝ) := by
      rw [Nat.sub_add_cancel hcard_pos]
    rw [hexp_2βr, hexp_Δ, one_div, hcard_cast] at hsm
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ (sub_nonneg.mpr (softmaxExpertProb_le_one _ _ _ _))
      (sub_le_sub_left hsm 1) N
  have hint_gfail : Integrable (fun ω ↦
      g_fail ((nearOptimalSet (θ ω) (optArmFn (θ ω)) Δ).card - 1)) P :=
    integrable_of_nonneg_le ((Measurable.of_discrete : Measurable g_fail).comp
      ((measurable_card_nearOptimalSet_opt θ hθ_meas (fun ω ↦ optArmFn (θ ω))
        (hopt_meas.comp hθ_meas) Δ).sub_const 1)) 1
      (fun _ ↦ hg_fail_nonneg _) (fun _ ↦ hg_fail_le_one _)
  have hint_prod := integrable_one_sub_softmax_prod (P := P) (N := N) β ϑ hϑ_meas
    (fun ω ↦ optArmFn (θ ω)) (hopt_meas.comp hθ_meas)
  have hsplit_E₁ : ∫ ω, ∏ n : Fin N,
      (1 - softmaxExpertProb β (stdBasisArm K) (ϑ ω) (optArmFn (θ ω))) ∂P ≤
      (∫ ω, g_fail ((nearOptimalSet (θ ω) (optArmFn (θ ω)) Δ).card - 1) ∂P) + 1 / (T : ℝ) := by
    rw [← integral_add_compl hE₁_meas hint_prod]
    have h1 :=
      (setIntegral_mono_on hint_prod.integrableOn hint_gfail.integrableOn hE₁_meas hpt_E₁).trans
      (setIntegral_le_integral hint_gfail (Filter.Eventually.of_forall fun _ ↦ hg_fail_nonneg _))
    have h2 : ∫ ω in E₁ᶜ, ∏ n : Fin N,
        (1 - softmaxExpertProb β (stdBasisArm K) (ϑ ω) (optArmFn (θ ω))) ∂P ≤ 1 / (T : ℝ) := by
      calc _ ≤ ∫ _ω in E₁ᶜ, (1 : ℝ) ∂P :=
            setIntegral_mono_on hint_prod.integrableOn (integrableOn_const (hs := by simp))
              hE₁_meas.compl fun ω _ ↦ finset_prod_le_one_of_nonneg (Finset.univ : Finset (Fin N))
                (fun _ _ ↦ sub_nonneg.mpr (softmaxExpertProb_le_one _ _ _ _))
                (fun _ _ ↦ sub_le_self 1 (softmaxExpertProb_nonneg _ _ _ _))
        _ = P.real E₁ᶜ := by simp [Measure.real]
        _ ≤ 1 / (T : ℝ) := hE₁_compl
    linarith
  rw [expected_nearOptimalSet_fn_eq_integral_binomial θ hθ_meas hθ_law hθ_indep
    (fun ω ↦ optArmFn (θ ω)) (hopt_meas.comp hθ_meas) hopt (le_of_lt hΔ_pos) g_fail] at hsplit_E₁
  have hbin_sub : ∀ x : ℝ, (⟨slabConditionalProb Δ x,
      ⟨slabConditionalProb_nonneg Δ x, slabConditionalProb_le_one Δ x⟩⟩ : I) = slabProbI Δ x :=
    fun _ ↦ Subtype.ext rfl
  simp_rw [hbin_sub] at hsplit_E₁
  have hnorm_dens : ∫ x : ℝ, (K : ℝ) * stdNormalCDF x ^ (K - 1) ∂gaussianReal 0 1 = 1 := by
    have h1 := expected_nearOptimalSet_fn_eq_integral_binomial θ hθ_meas hθ_law hθ_indep
      (fun ω ↦ optArmFn (θ ω)) (hopt_meas.comp hθ_meas) hopt (le_of_lt hΔ_pos) (fun _ ↦ (1 : ℝ))
    simp only [integral_const, Measure.real, smul_eq_mul, mul_one, one_mul, measure_univ,
      ENNReal.toReal_one] at h1
    exact h1.symm
  have hdens_int := integrable_stdNormalCDF_pow (K : ℝ) (K - 1)
  have hE₃_Iic : ∫ x in Set.Iic (0 : ℝ), (K : ℝ) * stdNormalCDF x ^ (K - 1) ∂gaussianReal 0 1 ≤
      1 / (T : ℝ) := by
    rw [← prob_max_gaussian_nonpos_eq_integral θ hθ_meas hθ_law hθ_indep optArmFn hopt_meas hopt,
      prob_max_gaussian_nonpos θ hθ_law hθ_indep,
      show (1 / 2 : ℝ) ^ K = (2 : ℝ) ^ (-(K : ℝ)) by
        rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two]]
    exact two_pow_neg_le_inv_of_log2_le (by omega) hlog2
  let u₀ := α₁ + Real.log (T : ℝ) / Real.log (1 / α₁)
  let main_term := (1 - (α₂ * (1 + u₀ + (K : ℝ) / ((T : ℝ) * β)))⁻¹) ^ N
  have hu₀_nn : 0 ≤ u₀ := add_nonneg (le_of_lt hα₁_pos)
    (div_nonneg (Real.log_nonneg hT1) (le_of_lt (Real.log_pos (one_lt_one_div hα₁_pos hα₁))))
  have hmain_nn : 0 ≤ main_term := pow_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ (by
    have : 0 ≤ (K : ℝ) / ((T : ℝ) * β) := by positivity
    nlinarith))) N
  have hE₃_inner : ∀ x ∈ Set.Ici (0 : ℝ),
      (∫ k : ℕ, g_fail k ∂ProbabilityTheory.binomial (K - 1) (slabProbI Δ x)) ≤
        1 / (T : ℝ) + main_term := by
    intro x hx
    have hΦ_ge : 1 / 2 ≤ stdNormalCDF x := by
      rw [← stdNormalCDF_zero]; exact monotone_stdNormalCDF hx
    have hmean_le : ((K - 1 : ℕ) : ℝ) * (slabProbI Δ x : ℝ) ≤ α₁ :=
      mul_le_mul (Nat.cast_le.mpr (Nat.sub_le K 1))
        (slabConditionalProb_le_min_of_half_le (le_of_lt hΔ_pos) hΦ_ge)
        (slabConditionalProb_nonneg Δ x) (Nat.cast_nonneg K)
    have htail_bin : (ProbabilityTheory.binomial (K - 1) (slabProbI Δ x)).real
        {k : ℕ | u₀ ≤ (k : ℝ)} ≤ 1 / (T : ℝ) :=
      binomial_upper_tail_le_of_mean_le
        (P := ProbabilityTheory.binomial (K - 1) (slabProbI Δ x))
        ⟨measurable_id.aemeasurable, Measure.map_id⟩
        hα₁_pos hα₁ hT_pos hmean_le
    rw [integral_binomial g_fail]; simp only [smul_eq_mul]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Iic (K - 1)) (fun k : ℕ ↦ u₀ ≤ (k : ℝ))]
    have h_hi_le : ∑ k ∈ (Finset.Iic (K - 1)).filter (fun k : ℕ ↦ u₀ ≤ (k : ℝ)),
        ((K - 1).choose k : ℝ) * (slabProbI Δ x : ℝ) ^ k *
          (1 - (slabProbI Δ x : ℝ)) ^ (K - 1 - k) * g_fail k ≤ 1 / (T : ℝ) := by
      have hbu_k := measureReal_biUnion_finset
        (μ := ProbabilityTheory.binomial (K - 1) (slabProbI Δ x))
        (s := (Finset.Iic (K - 1)).filter (fun k : ℕ ↦ u₀ ≤ (k : ℝ)))
        (f := fun k : ℕ ↦ ({k} : Set ℕ))
        (fun _ _ _ _ hne ↦ by change Disjoint _ _; simp [hne])
        (fun k _ ↦ measurableSet_singleton k)
      calc _ ≤ ∑ k ∈ (Finset.Iic (K - 1)).filter (fun k : ℕ ↦ u₀ ≤ (k : ℝ)),
              (ProbabilityTheory.binomial (K - 1) (slabProbI Δ x)).real {k} :=
            Finset.sum_le_sum fun k _ ↦ by
              rw [binomial_real_singleton]
              exact mul_le_of_le_one_right binomial_nonneg (hg_fail_le_one k)
        _ = (ProbabilityTheory.binomial (K - 1) (slabProbI Δ x)).real
              (⋃ k ∈ (Finset.Iic (K - 1)).filter (fun k : ℕ ↦ u₀ ≤ (k : ℝ)), ({k} : Set ℕ)) :=
            hbu_k.symm
        _ ≤ (ProbabilityTheory.binomial (K - 1) (slabProbI Δ x)).real {k : ℕ | u₀ ≤ (k : ℝ)} :=
            measureReal_mono fun k hk ↦ by
              simp only [Set.mem_iUnion, Finset.mem_filter, Set.mem_singleton_iff] at hk
              obtain ⟨k', ⟨_, hk'u⟩, rfl⟩ := hk; exact hk'u
        _ ≤ 1 / (T : ℝ) := htail_bin
    have h_lo_le : ∑ k ∈ (Finset.Iic (K - 1)).filter (fun k : ℕ ↦ ¬u₀ ≤ (k : ℝ)),
        ((K - 1).choose k : ℝ) * (slabProbI Δ x : ℝ) ^ k *
          (1 - (slabProbI Δ x : ℝ)) ^ (K - 1 - k) * g_fail k ≤ main_term := by
      calc _ ≤ ∑ k ∈ (Finset.Iic (K - 1)).filter (fun k : ℕ ↦ ¬u₀ ≤ (k : ℝ)),
              ((K - 1).choose k : ℝ) * (slabProbI Δ x : ℝ) ^ k *
                (1 - (slabProbI Δ x : ℝ)) ^ (K - 1 - k) * main_term := by
            refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ binomial_nonneg
            have hlt : (k : ℝ) < u₀ := not_le.mp (Finset.mem_filter.mp hk).2
            refine pow_le_pow_left₀ (sub_nonneg.mpr (inv_le_one_of_one_le₀ (by
              have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos k)
              have : 0 ≤ (K : ℝ) / ((T : ℝ) * β) := by positivity
              nlinarith))) ?_ N
            refine sub_le_sub_left (inv_anti₀ (by positivity) ?_) 1
            have : 0 < α₂ := knowledgeabilityPenalty_pos K T β lam
            have : ((k + 1 : ℕ) : ℝ) ≤ 1 + u₀ := by push_cast; linarith
            nlinarith
        _ ≤ ∑ k ∈ Finset.Iic (K - 1),
              ((K - 1).choose k : ℝ) * (slabProbI Δ x : ℝ) ^ k *
                (1 - (slabProbI Δ x : ℝ)) ^ (K - 1 - k) * main_term :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ ↦ mul_nonneg binomial_nonneg hmain_nn)
        _ = main_term := by
            have hbin_sum : ∑ k ∈ Finset.Iic (K - 1),
                ((K - 1).choose k : ℝ) * (slabProbI Δ x : ℝ) ^ k *
                  (1 - (slabProbI Δ x : ℝ)) ^ (K - 1 - k) = 1 := by
              rw [← Nat.range_succ_eq_Iic]
              have hpow := add_pow (slabProbI Δ x : ℝ) (1 - (slabProbI Δ x : ℝ)) (K - 1)
              simp only [add_sub_cancel, one_pow] at hpow
              calc ∑ i ∈ Finset.range (K - 1 + 1),
                    ((K - 1).choose i : ℝ) * (slabProbI Δ x : ℝ) ^ i *
                      (1 - (slabProbI Δ x : ℝ)) ^ (K - 1 - i)
                  = ∑ i ∈ Finset.range (K - 1 + 1),
                      (slabProbI Δ x : ℝ) ^ i * (1 - (slabProbI Δ x : ℝ)) ^ (K - 1 - i) *
                        ((K - 1).choose i : ℝ) :=
                    Finset.sum_congr rfl fun i _ ↦ by ring
                _ = 1 := hpow.symm
            rw [← Finset.sum_mul, hbin_sum, one_mul]
    linarith
  have hbin_int_integrable : Integrable (fun x : ℝ ↦
      (∫ k : ℕ, g_fail k ∂ProbabilityTheory.binomial (K - 1) (slabProbI Δ x)) *
        ((K : ℝ) * stdNormalCDF x ^ (K - 1))) (gaussianReal 0 1) := by
    have hq_meas := measurable_slabConditionalProb Δ
    have hmeas : Measurable fun x : ℝ ↦
        (∫ k : ℕ, g_fail k ∂ProbabilityTheory.binomial (K - 1) (slabProbI Δ x)) *
          ((K : ℝ) * stdNormalCDF x ^ (K - 1)) := by
      rw [show (fun x : ℝ ↦
            (∫ k : ℕ, g_fail k ∂ProbabilityTheory.binomial (K - 1) (slabProbI Δ x)) *
            ((K : ℝ) * stdNormalCDF x ^ (K - 1))) =
          fun x ↦ ∑ k ∈ Finset.Iic (K - 1),
            ((K - 1).choose k : ℝ) * slabConditionalProb Δ x ^ k *
              (1 - slabConditionalProb Δ x) ^ (K - 1 - k) * g_fail k *
              ((K : ℝ) * stdNormalCDF x ^ (K - 1)) by
            ext x; rw [integral_binomial g_fail, Finset.sum_mul]
            exact Finset.sum_congr rfl fun k _ ↦ by simp [smul_eq_mul, slabProbI_def]]
      exact Finset.measurable_sum _ fun k _ ↦
        ((((measurable_const.mul (hq_meas.pow_const k)).mul
          ((measurable_const.sub hq_meas).pow_const (K - 1 - k))).mul measurable_const).mul
          (measurable_const.mul (measurable_stdNormalCDF.pow_const (K - 1))))
    exact integrable_of_nonneg_le hmeas (K : ℝ)
      (fun x ↦ mul_nonneg (integral_nonneg hg_fail_nonneg)
        (mul_nonneg (Nat.cast_nonneg K) (pow_nonneg (stdNormalCDF_nonneg x) _)))
      (fun x ↦ (mul_le_of_le_one_left
        (mul_nonneg (Nat.cast_nonneg K) (pow_nonneg (stdNormalCDF_nonneg x) _))
        (by
          calc _ ≤ ∫ _k : ℕ, (1 : ℝ) ∂ProbabilityTheory.binomial (K - 1) (slabProbI Δ x) :=
              integral_mono (integrable_binomial _) (integrable_const 1) hg_fail_le_one
            _ = 1 := by simp [Measure.real])).trans
        (mul_le_of_le_one_right (Nat.cast_nonneg K)
          (pow_le_one₀ (stdNormalCDF_nonneg x) (stdNormalCDF_le_one x))))
  have hint_split_0 : ∫ x : ℝ,
      (∫ k : ℕ, g_fail k ∂ProbabilityTheory.binomial (K - 1) (slabProbI Δ x)) *
        ((K : ℝ) * stdNormalCDF x ^ (K - 1)) ∂gaussianReal 0 1 ≤ 2 / (T : ℝ) + main_term := by
    rw [← integral_add_compl
      (measurableSet_Iic : MeasurableSet (Set.Iic (0 : ℝ))) hbin_int_integrable]
    have hneg_part : ∫ x in Set.Iic (0 : ℝ),
        (∫ k : ℕ, g_fail k ∂ProbabilityTheory.binomial (K - 1) (slabProbI Δ x)) *
          ((K : ℝ) * stdNormalCDF x ^ (K - 1)) ∂gaussianReal 0 1 ≤ 1 / (T : ℝ) := by
      calc _ ≤ ∫ x in Set.Iic (0 : ℝ), (K : ℝ) * stdNormalCDF x ^ (K - 1) ∂gaussianReal 0 1 :=
            setIntegral_mono_on hbin_int_integrable.integrableOn hdens_int.integrableOn
              measurableSet_Iic fun x _ ↦ mul_le_of_le_one_left
                (mul_nonneg (Nat.cast_nonneg K) (pow_nonneg (stdNormalCDF_nonneg x) _)) (by
                  calc _ ≤ ∫ _k : ℕ, (1 : ℝ) ∂ProbabilityTheory.binomial (K - 1) (slabProbI Δ x) :=
                      integral_mono (integrable_binomial _) (integrable_const 1) hg_fail_le_one
                    _ = 1 := by simp [Measure.real])
        _ ≤ 1 / (T : ℝ) := hE₃_Iic
    have hpos_part : ∫ x in (Set.Iic (0 : ℝ))ᶜ,
        (∫ k : ℕ, g_fail k ∂ProbabilityTheory.binomial (K - 1) (slabProbI Δ x)) *
          ((K : ℝ) * stdNormalCDF x ^ (K - 1)) ∂gaussianReal 0 1 ≤
        1 / (T : ℝ) + main_term := by
      calc _ ≤ ∫ x in (Set.Iic (0 : ℝ))ᶜ, (1 / (T : ℝ) + main_term) *
              ((K : ℝ) * stdNormalCDF x ^ (K - 1)) ∂gaussianReal 0 1 :=
            setIntegral_mono_on hbin_int_integrable.integrableOn
              (hdens_int.const_mul _).integrableOn measurableSet_Iic.compl fun x hx ↦
                mul_le_mul_of_nonneg_right (hE₃_inner x (le_of_lt (not_le.mp hx)))
                  (mul_nonneg (Nat.cast_nonneg K) (pow_nonneg (stdNormalCDF_nonneg x) _))
        _ ≤ ∫ x : ℝ, (1 / (T : ℝ) + main_term) *
              ((K : ℝ) * stdNormalCDF x ^ (K - 1)) ∂gaussianReal 0 1 :=
            setIntegral_le_integral (hdens_int.const_mul _) (Filter.Eventually.of_forall fun x ↦
              mul_nonneg (add_nonneg (by positivity) hmain_nn)
                (mul_nonneg (Nat.cast_nonneg K) (pow_nonneg (stdNormalCDF_nonneg x) _)))
        _ = 1 / (T : ℝ) + main_term := by rw [integral_const_mul, hnorm_dens, mul_one]
    linarith [show 1 / (T : ℝ) + (1 / (T : ℝ) + main_term) = 2 / (T : ℝ) + main_term by ring]
  have hf₁_eq : f₁ = 3 / (T : ℝ) + main_term := by
    dsimp only [f₁, main_term, u₀]
    rw [informativeFailureBound_def, one_div]
    ring
  have hfail_bound : P.real {ω | optArmFn (θ ω) ∉ demonstratedActions (fun n ↦ demoActions n ω)} ≤
      f₁ := by
    rw [demonstratedActions_fail_prob_eq (by omega) θ ϑ hθ_meas hϑ_meas optArmFn hopt_meas
      demoActions hdemo_meas hdemo_cond, hf₁_eq]
    linarith [show (2 / (T : ℝ) + main_term) + 1 / (T : ℝ) = 3 / (T : ℝ) + main_term by ring]
  have hfail_meas : MeasurableSet
      {ω | optArmFn (θ ω) ∈ demonstratedActions (fun n ↦ demoActions n ω)} := by
    rw [show {ω | optArmFn (θ ω) ∈ demonstratedActions (fun n ↦ demoActions n ω)} =
      ⋃ n : Fin N, {ω | demoActions n ω = optArmFn (θ ω)} by ext ω; simp [eq_comm]]
    exact MeasurableSet.iUnion fun n ↦ measurableSet_eq_fun (hdemo_meas n) (hopt_meas.comp hθ_meas)
  have hf₁_nn : 0 ≤ informativeFailureBound K N T (deliberatenessPenalty K T β)
      (knowledgeabilityPenalty K T β lam) β := by
    change 0 ≤ f₁; rw [hf₁_eq]; exact add_nonneg (by positivity) hmain_nn
  refine ⟨hf₁_nn, hf₁_le_one, ?_⟩
  have hunion : P.real {ω | optArmFn (θ ω) ∈ demonstratedActions (fun n ↦ demoActions n ω)} +
      P.real {ω | optArmFn (θ ω) ∉ demonstratedActions (fun n ↦ demoActions n ω)} = 1 := by
    rw [show {ω | optArmFn (θ ω) ∉ demonstratedActions (fun n ↦ demoActions n ω)} =
      {ω | optArmFn (θ ω) ∈ demonstratedActions (fun n ↦ demoActions n ω)}ᶜ from rfl,
      ← measureReal_union disjoint_compl_right hfail_meas.compl,
      Set.union_compl_self, probReal_univ]
  linarith

private noncomputable def computableMaxArm : ∀ {K : ℕ}, 1 ≤ K → (Fin K → ℝ) → Fin K
  | 0, hK, _ => absurd hK (by omega)
  | 1, _, _ => ⟨0, Nat.zero_lt_one⟩
  | K + 2, _, ω =>
    let rest := computableMaxArm (K := K + 1) (by omega) (Fin.tail ω)
    if ω (Fin.succ rest) ≤ ω 0 then 0 else Fin.succ rest

private lemma computableMaxArm_measurable : ∀ {K : ℕ} (hK : 1 ≤ K),
    Measurable (computableMaxArm hK)
  | 0, hK => absurd hK (by omega)
  | 1, _ => measurable_const
  | K + 2, _ => by
    have ih := computableMaxArm_measurable (K := K + 1) (by omega)
    have htail : Measurable (Fin.tail : (Fin (K + 2) → ℝ) → (Fin (K + 1) → ℝ)) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply (Fin.succ i)
    have hrest : Measurable fun ω : Fin (K + 2) → ℝ ↦
        Fin.succ (computableMaxArm (K := K + 1) (by omega) (Fin.tail ω)) :=
      (Measurable.of_discrete (f := Fin.succ)).comp (ih.comp htail)
    have heval : Measurable fun ω : Fin (K + 2) → ℝ ↦
        ω (Fin.succ (computableMaxArm (K := K + 1) (by omega) (Fin.tail ω))) := by
      rw [show (fun ω : Fin (K + 2) → ℝ ↦
            ω (Fin.succ (computableMaxArm (K := K + 1) (by omega) (Fin.tail ω)))) =
          fun ω ↦ ∑ i : Fin (K + 2),
            if Fin.succ (computableMaxArm (K := K + 1) (by omega) (Fin.tail ω)) = i
            then ω i else 0 by
              ext ω; simp]
      exact Finset.measurable_sum _ fun i _ ↦
        Measurable.ite (hrest (measurableSet_singleton i)) (measurable_pi_apply i) measurable_const
    exact Measurable.ite (measurableSet_le heval (measurable_pi_apply 0)) measurable_const hrest

private lemma computableMaxArm_ge : ∀ {K : ℕ} (hK : 1 ≤ K) (ω : Fin K → ℝ) (a : Fin K),
    ω a ≤ ω (computableMaxArm hK ω)
  | 0, hK, _, _ => absurd hK (by omega)
  | 1, _, ω, a => by rw [Fin.eq_zero a]; rfl
  | K + 2, _, ω, a => by
    dsimp only [computableMaxArm]
    split_ifs with h
    · refine Fin.cases le_rfl (fun b ↦ ?_) a
      exact (computableMaxArm_ge (K := K + 1) (by omega) (Fin.tail ω) b).trans h
    · refine Fin.cases (le_of_lt (not_le.mp h)) (fun b ↦ ?_) a
      exact computableMaxArm_ge (K := K + 1) (by omega) (Fin.tail ω) b

private lemma integral_mul_stdNormalCDF_pow {K : ℕ} (hK : 1 ≤ K) :
    ∫ x : ℝ, (K : ℝ) * stdNormalCDF x ^ (K - 1) ∂gaussianReal 0 1 = 1 := by
  classical
  have _ : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
  let P : Measure (Fin K → ℝ) := Measure.pi fun _ : Fin K ↦ gaussianReal 0 1
  let θ : (Fin K → ℝ) → EuclideanSpace ℝ (Fin K) := fun ω ↦ WithLp.toLp 2 ω
  have hθ_meas : Measurable θ := (PiLp.continuous_toLp 2 (fun _ : Fin K ↦ ℝ)).measurable
  have hθ_law : ∀ i : Fin K, HasLaw (fun ω ↦ (θ ω).ofLp i) (gaussianReal 0 1) P := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable,
      (MeasureTheory.measurePreserving_eval (fun _ : Fin K ↦ gaussianReal 0 1) i).map_eq⟩
  have hθ_indep : iIndepFun (fun i (ω : Fin K → ℝ) ↦ (θ ω).ofLp i) P :=
    ProbabilityTheory.iIndepFun_pi fun _ ↦ aemeasurable_id
  have hopt : IsOptimalArm (stdBasisArm K) θ (computableMaxArm hK) := fun ω a ↦ by
    rw [actionMeanReward_stdBasisArm, actionMeanReward_stdBasisArm]
    exact computableMaxArm_ge hK ω a
  have h1 := expected_nearOptimalSet_fn_eq_integral_binomial (P := P) θ hθ_meas hθ_law hθ_indep
    (computableMaxArm hK) (computableMaxArm_measurable hK) hopt le_rfl (fun _ ↦ (1 : ℝ))
  simp only [integral_const, Measure.real, smul_eq_mul, mul_one, one_mul, measure_univ,
    ENNReal.toReal_one] at h1
  exact h1.symm

private lemma expected_card_nearOptimalSet_sub_one_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K T : ℕ} (hK : 2 ≤ K)
    {β : ℝ} (hβ : 0 < β) (hTβ : 1 < (T : ℝ) * β)
    (θ : Ω → EuclideanSpace ℝ (Fin K)) (hθ_meas : Measurable θ)
    (hθ_law : ∀ i : Fin K, HasLaw (fun ω ↦ (θ ω).ofLp i) (gaussianReal 0 1) P)
    (hθ_indep : iIndepFun (fun i ω ↦ (θ ω).ofLp i) P)
    (optArmFn : EuclideanSpace ℝ (Fin K) → Fin K) (hopt_meas : Measurable optArmFn)
    (hopt : IsOptimalArm (stdBasisArm K) θ (fun ω ↦ optArmFn (θ ω))) :
    ∫ ω, (((nearOptimalSet (θ ω) (optArmFn (θ ω))
        (Real.log ((T : ℝ) * β) / β)).card - 1 : ℕ) : ℝ) ∂P ≤
      deliberatenessPenalty K T β := by
  classical
  let Δ := Real.log ((T : ℝ) * β) / β
  have hΔ_pos : 0 < Δ := div_pos (Real.log_pos hTβ) hβ
  have hnorm_B2 : ∫ x : ℝ, ((K - 1 : ℕ) : ℝ) * stdNormalCDF x ^ (K - 2) ∂gaussianReal 0 1 = 1 := by
    have h1 := integral_mul_stdNormalCDF_pow (K := K - 1) (by omega)
    have hsub2 : K - 1 - 1 = K - 2 := by omega
    simpa [hsub2] using h1
  have hB_le_K : ∫ ω, (((nearOptimalSet (θ ω) (optArmFn (θ ω)) Δ).card - 1 : ℕ) : ℝ) ∂P ≤
      (K : ℝ) := by
    have hmeas_B : Measurable fun ω ↦
        (((nearOptimalSet (θ ω) (optArmFn (θ ω)) Δ).card - 1 : ℕ) : ℝ) :=
      (Measurable.of_discrete : Measurable fun n : ℕ ↦ (n : ℝ)).comp
        ((measurable_card_nearOptimalSet_opt θ hθ_meas
          (fun ω ↦ optArmFn (θ ω)) (hopt_meas.comp hθ_meas) Δ).sub_const 1)
    have hcard_le : ∀ ω, ((nearOptimalSet (θ ω) (optArmFn (θ ω)) Δ).card - 1 : ℕ) ≤ K := fun ω ↦ by
      have := Finset.card_le_univ (nearOptimalSet (θ ω) (optArmFn (θ ω)) Δ)
      simp only [Fintype.card_fin] at this; omega
    calc _ ≤ ∫ _ω : Ω, (K : ℝ) ∂P :=
          integral_mono (integrable_of_nonneg_le hmeas_B (K : ℝ)
            (fun _ ↦ Nat.cast_nonneg _) (fun ω ↦ Nat.cast_le.mpr (hcard_le ω)))
            (integrable_const (K : ℝ)) fun ω ↦ Nat.cast_le.mpr (hcard_le ω)
      _ = (K : ℝ) := integral_const_prob _
  have hinner_eq : ∀ x : ℝ,
      (∫ k : ℕ, (k : ℝ) ∂ProbabilityTheory.binomial (K - 1) (slabProbI Δ x)) =
        ((K - 1 : ℕ) : ℝ) * slabConditionalProb Δ x := fun x ↦ by
    have hmean := integral_of_hasLaw_binomial (X := fun k : ℕ ↦ (k : ℝ)) (n := K - 1)
      (p := slabProbI Δ x)
      ⟨(Measurable.of_discrete : Measurable fun k : ℕ ↦ (k : ℝ)).aemeasurable, rfl⟩
    rw [mul_comm] at hmean; exact hmean
  rw [expected_nearOptimalSet_fn_eq_integral_binomial θ hθ_meas hθ_law hθ_indep
    (fun ω ↦ optArmFn (θ ω)) (hopt_meas.comp hθ_meas) hopt (le_of_lt hΔ_pos) (fun k : ℕ ↦ (k : ℝ))]
  change ∫ x : ℝ, (∫ k : ℕ, (k : ℝ) ∂ProbabilityTheory.binomial (K - 1) (slabProbI Δ x)) *
    ((K : ℝ) * stdNormalCDF x ^ (K - 1)) ∂gaussianReal 0 1 ≤ _
  simp_rw [hinner_eq]
  rw [expected_nearOptimalSet_fn_eq_integral_binomial θ hθ_meas hθ_law hθ_indep
    (fun ω ↦ optArmFn (θ ω)) (hopt_meas.comp hθ_meas) hopt (le_of_lt hΔ_pos)
    (fun k : ℕ ↦ (k : ℝ))] at hB_le_K
  change ∫ x : ℝ, (∫ k : ℕ, (k : ℝ) ∂ProbabilityTheory.binomial (K - 1) (slabProbI Δ x)) *
    ((K : ℝ) * stdNormalCDF x ^ (K - 1)) ∂gaussianReal 0 1 ≤ (K : ℝ) at hB_le_K
  simp_rw [hinner_eq] at hB_le_K
  have hpt_B : ∀ x : ℝ, ((K - 1 : ℕ) : ℝ) * slabConditionalProb Δ x *
      ((K : ℝ) * stdNormalCDF x ^ (K - 1)) ≤
      ((K : ℝ) * Δ) * (((K - 1 : ℕ) : ℝ) * stdNormalCDF x ^ (K - 2)) := fun x ↦ by
    have hpow_split : stdNormalCDF x ^ (K - 1) = stdNormalCDF x * stdNormalCDF x ^ (K - 2) := by
      rw [show K - 1 = (K - 2) + 1 by omega, pow_succ']
    rw [slabConditionalProb_def, hpow_split]
    have hcancel : (gaussianReal 0 1).real (Set.Ioc (x - Δ) x) / stdNormalCDF x *
        ((K : ℝ) * (stdNormalCDF x * stdNormalCDF x ^ (K - 2))) =
        (gaussianReal 0 1).real (Set.Ioc (x - Δ) x) * ((K : ℝ) * stdNormalCDF x ^ (K - 2)) := by
      field_simp [ne_of_gt (stdNormalCDF_pos x)]
    rw [mul_assoc, hcancel]
    have hsqrt : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
    have hIoc_le_Δ : (gaussianReal 0 1).real (Set.Ioc (x - Δ) x) ≤ Δ :=
      (gaussianReal_Ioc_le_div_sqrt_two_pi (le_of_lt hΔ_pos) x).trans
        (by simpa using div_le_div_of_nonneg_left (le_of_lt hΔ_pos) zero_lt_one hsqrt)
    have hrem_nn : 0 ≤ (K : ℝ) * stdNormalCDF x ^ (K - 2) :=
      mul_nonneg (Nat.cast_nonneg K) (pow_nonneg (stdNormalCDF_nonneg x) _)
    calc ((K - 1 : ℕ) : ℝ) *
          ((gaussianReal 0 1).real (Set.Ioc (x - Δ) x) * ((K : ℝ) * stdNormalCDF x ^ (K - 2))) ≤
        ((K - 1 : ℕ) : ℝ) * (Δ * ((K : ℝ) * stdNormalCDF x ^ (K - 2))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hIoc_le_Δ hrem_nn) (Nat.cast_nonneg _)
      _ = ((K : ℝ) * Δ) * (((K - 1 : ℕ) : ℝ) * stdNormalCDF x ^ (K - 2)) := by ring
  have hint_lhs : Integrable (fun x : ℝ ↦ ((K - 1 : ℕ) : ℝ) * slabConditionalProb Δ x *
      ((K : ℝ) * stdNormalCDF x ^ (K - 1))) (gaussianReal 0 1) :=
    integrable_of_nonneg_le
      ((measurable_const.mul (measurable_slabConditionalProb Δ)).mul
        (measurable_const.mul (measurable_stdNormalCDF.pow_const (K - 1))))
      (((K - 1 : ℕ) : ℝ) * (K : ℝ))
      (fun x ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (slabConditionalProb_nonneg Δ x))
        (mul_nonneg (Nat.cast_nonneg K) (pow_nonneg (stdNormalCDF_nonneg x) _)))
      (fun x ↦ mul_le_mul
        (mul_le_of_le_one_right (Nat.cast_nonneg _) (slabConditionalProb_le_one Δ x))
        (mul_le_of_le_one_right (Nat.cast_nonneg K)
          (pow_le_one₀ (stdNormalCDF_nonneg x) (stdNormalCDF_le_one x)))
        (mul_nonneg (Nat.cast_nonneg K) (pow_nonneg (stdNormalCDF_nonneg x) _))
        (Nat.cast_nonneg _))
  have hbound_KΔ : ∫ x : ℝ, ((K - 1 : ℕ) : ℝ) * slabConditionalProb Δ x *
      ((K : ℝ) * stdNormalCDF x ^ (K - 1)) ∂gaussianReal 0 1 ≤ (K : ℝ) * Δ := by
    calc _ ≤ ∫ x : ℝ, ((K : ℝ) * Δ) *
            (((K - 1 : ℕ) : ℝ) * stdNormalCDF x ^ (K - 2)) ∂gaussianReal 0 1 :=
          integral_mono hint_lhs ((integrable_stdNormalCDF_pow _ (K - 2)).const_mul _) hpt_B
      _ = (K : ℝ) * Δ := by rw [integral_const_mul, hnorm_B2, mul_one]
  rw [show deliberatenessPenalty K T β = min ((K : ℝ) * Δ) (K : ℝ) by
    dsimp only [Δ]
    rw [deliberatenessPenalty_def, mul_min_of_nonneg _ _ (Nat.cast_nonneg K), mul_one]]
  exact le_min hbound_KΔ hB_le_K

/-- Lemma 4.5 (`theory.tex`, `lemma:lemma1`, part 2, and `appendix.tex`, Section C): under a
standard Gaussian prior $\theta \sim \mathcal{N}(0, I_K)$, noisy expert knowledge $\vartheta -
\theta \sim \mathcal{N}(0, I_K / \lambda^2)$, and $N$ conditionally independent softmax
demonstrations, $\mathbb{E}[|\mathcal{U}_A|] \le f_2$ where $f_2$ is `informativeCardBound`
(with $+ 1/T$). -/
theorem expected_card_demonstratedActions_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K N T : ℕ} (hK : 2 ≤ K)
    (hT : 1 ≤ T) {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam) (hTβ : 1 < (T : ℝ) * β)
    (θ ϑ : Ω → EuclideanSpace ℝ (Fin K)) (hθ_meas : Measurable θ) (hϑ_meas : Measurable ϑ)
    (hθ_law : ∀ i : Fin K, HasLaw (fun ω ↦ (θ ω).ofLp i) (gaussianReal 0 1) P)
    (hθ_indep : iIndepFun (fun i ω ↦ (θ ω).ofLp i) P)
    (hϑ_diff_indep : IndepFun θ (fun ω ↦ ϑ ω - θ ω) P)
    (hϑ_diff : ∀ i : Fin K, HasLaw (fun ω ↦ (ϑ ω).ofLp i - (θ ω).ofLp i)
      (gaussianReal 0 ⟨1 / lam ^ 2, by positivity⟩) P)
    (hϑ_diff_iIndep : iIndepFun (fun i ω ↦ (ϑ ω).ofLp i - (θ ω).ofLp i) P)
    (optArmFn : EuclideanSpace ℝ (Fin K) → Fin K) (hopt_meas : Measurable optArmFn)
    (hopt : IsOptimalArm (stdBasisArm K) θ (fun ω ↦ optArmFn (θ ω)))
    (demoActions : Fin N → Ω → Fin K) (hdemo_meas : ∀ n : Fin N, Measurable (demoActions n))
    (hdemo_cond : ∀ (E : Set (EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K))),
      MeasurableSet E → ∀ (a : Fin N → Fin K),
        P.real {ω | (θ ω, ϑ ω) ∈ E ∧ ∀ n : Fin N, demoActions n ω = a n} =
          ∫ ω in (fun ω ↦ (θ ω, ϑ ω)) ⁻¹' E,
            ∏ n : Fin N, softmaxExpertProb β (stdBasisArm K) (ϑ ω) (a n) ∂P) :
    ∫ ω, ((demonstratedActions (fun n ↦ demoActions n ω)).card : ℝ) ∂P ≤
      informativeCardBound K N T
        (deliberatenessPenalty K T β) (knowledgeabilityPenalty K T β lam) β := by
  classical
  have _ : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  let α₁ := deliberatenessPenalty K T β
  let α₂ := knowledgeabilityPenalty K T β lam
  let Δ := Real.log ((T : ℝ) * β) / β
  have hΔ_pos : 0 < Δ := div_pos (Real.log_pos hTβ) hβ
  have hexp_Δ : Real.exp (-β * Δ) = 1 / ((T : ℝ) * β) := by
    have h1 : -β * Δ = -Real.log ((T : ℝ) * β) := by dsimp only [Δ]; field_simp [ne_of_gt hβ]
    rw [h1, Real.exp_neg, Real.exp_log (by linarith), one_div]
  let r := Real.sqrt (2 * Real.log ((T : ℝ) * (K : ℝ))) / lam
  have hr_nonneg : 0 ≤ r := div_nonneg (Real.sqrt_nonneg _) (le_of_lt hlam)
  have hexp_2βr : Real.exp (2 * β * r) = α₂ := by
    dsimp only [α₂, r]; rw [knowledgeabilityPenalty_def]; congr 1; ring
  let δ : Fin K → Ω → ℝ := fun i ω ↦ (ϑ ω).ofLp i - (θ ω).ofLp i
  let v : ℝ≥0 := ⟨1 / lam ^ 2, by positivity⟩
  have hv_pos : 0 < v := by rw [← NNReal.coe_lt_coe]; exact div_pos zero_lt_one (sq_pos_of_pos hlam)
  have hv2_pos : 0 < v + v := add_pos hv_pos hv_pos
  have hTK1 : 1 ≤ (T : ℝ) * (K : ℝ) := by
    nlinarith [show (1 : ℝ) ≤ (T : ℝ) from Nat.one_le_cast.mpr hT,
      show (1 : ℝ) ≤ (K : ℝ) from Nat.one_le_cast.mpr (by omega)]
  have htail_pair : ∀ {a a₁ : Fin K}, a ≠ a₁ →
      P.real {ω | 2 * r < δ a ω - δ a₁ ω} ≤ 1 / ((T : ℝ) * (K : ℝ)) ^ 2 := by
    intro a a₁ haa₁
    have hind_aa₁ : IndepFun (δ a) (fun ω ↦ -δ a₁ ω) P :=
      (hϑ_diff_iIndep.indepFun haa₁).neg_right
    have hlaw_a : HasLaw (δ a) (gaussianReal 0 v) P := hϑ_diff a
    have hlaw_neg : HasLaw (fun ω ↦ -δ a₁ ω) (gaussianReal 0 v) P := by
      have hneg := gaussianReal_neg (hϑ_diff a₁)
      rw [neg_zero] at hneg
      exact hneg
    have hlaw_sub : HasLaw (fun ω ↦ δ a ω - δ a₁ ω) (gaussianReal 0 (v + v)) P := by
      refine ⟨(hlaw_a.aemeasurable.sub (hϑ_diff a₁).aemeasurable), ?_⟩
      have hmap := gaussianReal_add_gaussianReal_of_indepFun hind_aa₁ hlaw_a hlaw_neg
      rw [add_zero] at hmap
      rwa [show (fun ω ↦ δ a ω - δ a₁ ω) = δ a + fun ω ↦ -δ a₁ ω by
        ext ω; simp [sub_eq_add_neg]]
    have hgauss_tail := gaussian_abs_tail_le hv2_pos hlaw_sub (mul_nonneg zero_le_two hr_nonneg)
    have hsub_abs : {ω | 2 * r < δ a ω - δ a₁ ω} ⊆ {ω | 2 * r ≤ |δ a ω - δ a₁ ω|} := by
      intro ω hω
      rw [Set.mem_ofPred_eq] at hω ⊢
      exact (le_of_lt hω).trans (le_abs_self _)
    have hcalc : Real.exp (-(2 * r) ^ 2 / (2 * ((v + v : ℝ≥0) : ℝ))) =
        1 / ((T : ℝ) * (K : ℝ)) ^ 2 := by
      have hr_sq : r ^ 2 = 2 * Real.log ((T : ℝ) * (K : ℝ)) / lam ^ 2 := by
        dsimp only [r]; rw [div_pow, Real.sq_sqrt (mul_nonneg zero_le_two (Real.log_nonneg hTK1))]
      have hv_coe : ((v + v : ℝ≥0) : ℝ) = 2 / lam ^ 2 := by
        rw [NNReal.coe_add]
        change (1 / lam ^ 2 : ℝ) + (1 / lam ^ 2 : ℝ) = 2 / lam ^ 2
        ring
      have hexp_arg : -(2 * r) ^ 2 / (2 * ((v + v : ℝ≥0) : ℝ)) =
          -(2 * Real.log ((T : ℝ) * (K : ℝ))) := by
        rw [hv_coe, show -(2 * r) ^ 2 = -4 * r ^ 2 by ring, hr_sq]
        field_simp [ne_of_gt hlam]
        ring
      rw [hexp_arg, Real.exp_neg, show (2 : ℝ) * Real.log ((T : ℝ) * (K : ℝ)) =
          Real.log (((T : ℝ) * (K : ℝ)) ^ 2) by
        rw [Real.log_pow]; norm_num,
        Real.exp_log (by positivity), one_div]
    exact (measureReal_mono hsub_abs).trans (hgauss_tail.trans (le_of_eq hcalc))
  have hcard_int : Integrable
      (fun ω ↦ ((demonstratedActions (fun n ↦ demoActions n ω)).card : ℝ)) P :=
    integrable_of_nonneg_le (measurable_card_demonstratedActions demoActions hdemo_meas) (K : ℝ)
      (fun _ ↦ Nat.cast_nonneg _) (fun _ ↦ Nat.cast_le.mpr (card_demonstratedActions_le _))
  have hcard_le_K : ∫ ω, ((demonstratedActions (fun n ↦ demoActions n ω)).card : ℝ) ∂P ≤ (K : ℝ) :=
    (integral_mono hcard_int (integrable_const (K : ℝ)) fun ω ↦
      Nat.cast_le.mpr (card_demonstratedActions_le _)).trans (le_of_eq (integral_const_prob _))
  have hsubopt_arm : ∀ a : Fin K,
      P.real {ω | a ∈ demonstratedActions (fun n ↦ demoActions n ω) ∧
        a ∉ nearOptimalSet (θ ω) (optArmFn (θ ω)) Δ} ≤
      α₂ * ((N : ℝ) / ((T : ℝ) * β)) + 1 / ((T : ℝ) * (K : ℝ)) ^ 2 := by
    intro a
    let BadA_diff : Set (EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K)) :=
      {p | a ∉ nearOptimalSet p.1 (optArmFn p.1) Δ ∧
        (p.2.ofLp a - p.1.ofLp a) - (p.2.ofLp (optArmFn p.1) - p.1.ofLp (optArmFn p.1)) ≤ 2 * r}
    have hBad_meas : MeasurableSet BadA_diff := by
      have h1 : MeasurableSet {p : EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) |
          a ∉ nearOptimalSet p.1 (optArmFn p.1) Δ} := by
        rw [show {p : EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) |
              a ∉ nearOptimalSet p.1 (optArmFn p.1) Δ} =
            {p | Δ < p.1.ofLp (optArmFn p.1) - p.1.ofLp a} by
          ext p; simp only [Set.mem_ofPred_eq, mem_nearOptimalSet,
            actionMeanReward_stdBasisArm, not_le]]
        exact measurableSet_lt measurable_const
          ((measurable_euc_apply _ measurable_fst (optArmFn ∘ Prod.fst)
            (hopt_meas.comp measurable_fst)).sub
            (measurable_euc_coord _ measurable_fst a))
      have h2 : MeasurableSet {p : EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) |
          (p.2.ofLp a - p.1.ofLp a) - (p.2.ofLp (optArmFn p.1) - p.1.ofLp (optArmFn p.1)) ≤
            2 * r} :=
        measurableSet_le
          (((measurable_euc_coord _ measurable_snd a).sub
              (measurable_euc_coord _ measurable_fst a)).sub
            ((measurable_euc_apply _ measurable_snd (optArmFn ∘ Prod.fst)
              (hopt_meas.comp measurable_fst)).sub
              (measurable_euc_apply _ measurable_fst (optArmFn ∘ Prod.fst)
                (hopt_meas.comp measurable_fst))))
          measurable_const
      exact h1.inter h2
    have hsub_union : {ω | a ∈ demonstratedActions (fun n ↦ demoActions n ω) ∧
        a ∉ nearOptimalSet (θ ω) (optArmFn (θ ω)) Δ} ⊆
        (⋃ n ∈ (Finset.univ : Finset (Fin N)),
          {ω | (θ ω, ϑ ω) ∈ BadA_diff ∧ demoActions n ω = a}) ∪
        (⋃ a₁ ∈ Finset.univ.erase a, {ω | optArmFn (θ ω) = a₁ ∧ 2 * r < δ a ω - δ a₁ ω}) := by
      intro ω ⟨hmem, hbad⟩
      by_cases hdiff : δ a ω - δ (optArmFn (θ ω)) ω ≤ 2 * r
      · obtain ⟨n, hn⟩ := (mem_demonstratedActions _ a).mp hmem
        exact Or.inl (Set.mem_biUnion (Finset.mem_univ n) ⟨⟨hbad, hdiff⟩, hn⟩)
      · have hne : optArmFn (θ ω) ≠ a := by
          rintro heq
          exact hbad (heq ▸ optimalArm_mem_nearOptimalSet (θ ω) a (le_of_lt hΔ_pos))
        exact Or.inr (Set.mem_biUnion (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
          ⟨rfl, not_le.mp hdiff⟩)
    have hstep_n : ∀ n : Fin N,
        P.real {ω | (θ ω, ϑ ω) ∈ BadA_diff ∧ demoActions n ω = a} ≤ α₂ / ((T : ℝ) * β) := by
      intro n
      have hbu_n := measureReal_biUnion_finset (μ := P)
        (s := (Finset.univ : Finset (Fin N → Fin K)).filter (fun f ↦ f n = a))
        (f := fun f ↦ {ω | (θ ω, ϑ ω) ∈ BadA_diff ∧ ∀ m : Fin N, demoActions m ω = f m})
        (fun _ _ _ _ hne_f ↦ by
          change Disjoint _ _; rw [Set.disjoint_left]; intro ω h1 h2
          apply hne_f; funext m; exact (h1.2 m).symm.trans (h2.2 m))
        (fun f _ ↦ by
          rw [show {ω | (θ ω, ϑ ω) ∈ BadA_diff ∧ ∀ m : Fin N, demoActions m ω = f m} =
              ((fun ω ↦ (θ ω, ϑ ω)) ⁻¹' BadA_diff) ∩
                ⋂ m : Fin N, (demoActions m) ⁻¹' {f m} by ext ω; simp]
          exact ((hθ_meas.prodMk hϑ_meas) hBad_meas).inter
            (MeasurableSet.iInter fun m ↦ (hdemo_meas m) (measurableSet_singleton (f m))))
      rw [show {ω | (θ ω, ϑ ω) ∈ BadA_diff ∧ demoActions n ω = a} =
          ⋃ f ∈ (Finset.univ : Finset (Fin N → Fin K)).filter (fun f ↦ f n = a),
            {ω | (θ ω, ϑ ω) ∈ BadA_diff ∧ ∀ m : Fin N, demoActions m ω = f m} by
              ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
              exact ⟨fun ⟨hb, hn⟩ ↦ ⟨fun m ↦ demoActions m ω,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩, hb, fun _ ↦ rfl⟩,
                fun ⟨f, hf_mem, hb, hf⟩ ↦
                  ⟨hb, by rw [hf n, (Finset.mem_filter.mp hf_mem).2]⟩⟩, hbu_n]
      simp_rw [hdemo_cond BadA_diff hBad_meas _]
      have hint_f : ∀ f ∈ (Finset.univ : Finset (Fin N → Fin K)).filter (fun f ↦ f n = a),
          IntegrableOn (fun ω ↦ ∏ m : Fin N, softmaxExpertProb β (stdBasisArm K) (ϑ ω) (f m))
            ((fun ω ↦ (θ ω, ϑ ω)) ⁻¹' BadA_diff) P := fun f _ ↦
        (integrable_softmax_prod β ϑ hϑ_meas f).integrableOn
      rw [← integral_finset_sum_aux _ hint_f]
      calc ∫ ω in (fun ω ↦ (θ ω, ϑ ω)) ⁻¹' BadA_diff,
            ∑ f ∈ (Finset.univ : Finset (Fin N → Fin K)).filter (fun f ↦ f n = a),
              ∏ m : Fin N, softmaxExpertProb β (stdBasisArm K) (ϑ ω) (f m) ∂P
          ≤ ∫ _ω in (fun ω ↦ (θ ω, ϑ ω)) ⁻¹' BadA_diff, (α₂ / ((T : ℝ) * β)) ∂P := by
            refine setIntegral_mono_on
              (integrable_finset_sum_aux _ hint_f) (integrableOn_const (hs := by simp))
              ((hθ_meas.prodMk hϑ_meas) hBad_meas) fun ω hω ↦ ?_
            let extFn : (↥(Finset.univ.erase n) → Fin K) → (Fin N → Fin K) := fun g m ↦
              if hm : m = n then a else g ⟨m, Finset.mem_erase.mpr ⟨hm, Finset.mem_univ m⟩⟩
            have hsum_sub : ∑ f ∈ (Finset.univ : Finset (Fin N → Fin K)).filter (fun f ↦ f n = a),
                ∏ m : Fin N, softmaxExpertProb β (stdBasisArm K) (ϑ ω) (f m) =
                ∑ g : (↥(Finset.univ.erase n) → Fin K),
                  ∏ m : Fin N, softmaxExpertProb β (stdBasisArm K) (ϑ ω) (extFn g m) := by
              refine Finset.sum_bij (i := fun f _ (m : ↥(Finset.univ.erase n)) ↦ f m.1)
                (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
              · intro f₁ hf₁ f₂ hf₂ h; funext m; by_cases hm : m = n
                · rw [hm, (Finset.mem_filter.mp hf₁).2, (Finset.mem_filter.mp hf₂).2]
                · exact congr_fun h ⟨m, Finset.mem_erase.mpr ⟨hm, Finset.mem_univ m⟩⟩
              · intro g _
                refine ⟨extFn g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [extFn]⟩,
                  funext fun m ↦ ?_⟩
                dsimp only [extFn]
                exact dite_eq_right fun hm ↦ absurd hm (Finset.ne_of_mem_erase m.2)
              · intro f hf; congr 1; funext m; dsimp only [extFn]
                split_ifs with hm
                · rw [hm, (Finset.mem_filter.mp hf).2]
                · rfl
            rw [hsum_sub]
            have hprod_split : ∀ g : (↥(Finset.univ.erase n) → Fin K),
                ∏ m : Fin N, softmaxExpertProb β (stdBasisArm K) (ϑ ω) (extFn g m) =
                softmaxExpertProb β (stdBasisArm K) (ϑ ω) a *
                  ∏ m : ↥(Finset.univ.erase n),
                    softmaxExpertProb β (stdBasisArm K) (ϑ ω) (g m) := by
              intro g; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ n)]
              have hat : extFn g n = a := by simp [extFn]
              rw [hat]; congr 1; rw [← Finset.prod_coe_sort (Finset.univ.erase n)]
              refine Finset.prod_congr rfl fun m _ ↦ ?_
              dsimp only [extFn]
              rw [dite_eq_right fun hm ↦ absurd hm (Finset.ne_of_mem_erase m.2)]
            simp_rw [hprod_split, ← Finset.mul_sum]
            rw [← Fintype.prod_sum (fun (_ : ↥(Finset.univ.erase n)) (b : Fin K) ↦
              softmaxExpertProb β (stdBasisArm K) (ϑ ω) b),
              softmaxExpertProb_sum_eq_one, Finset.prod_const_one, mul_one]
            have hsm_ub := softmax_suboptimal_upper_bound_of_diff (θ ω) (ϑ ω) (optArmFn (θ ω)) a
              (le_of_lt hβ) hω.2 hω.1
            have hexp_split : Real.exp (-β * (Δ - 2 * r)) = α₂ / ((T : ℝ) * β) := by
              rw [show -β * (Δ - 2 * r) = -β * Δ + 2 * β * r by ring,
                Real.exp_add, hexp_Δ, hexp_2βr]; ring
            rwa [hexp_split] at hsm_ub
        _ ≤ α₂ / ((T : ℝ) * β) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real]
            have hle1 : (P ((fun ω ↦ (θ ω, ϑ ω)) ⁻¹' BadA_diff)).toReal ≤ 1 :=
              ENNReal.toReal_le_of_le_ofReal zero_le_one
                (by rw [ENNReal.ofReal_one, ← measure_univ (μ := P)];
                    exact measure_mono (Set.subset_univ _))
            exact mul_le_of_le_one_left
              (div_nonneg (knowledgeabilityPenalty_pos K T β lam).le (by positivity)) hle1
    have hnoise_union :
        P.real (⋃ a₁ ∈ Finset.univ.erase a, {ω | optArmFn (θ ω) = a₁ ∧ 2 * r < δ a ω - δ a₁ ω}) ≤
          1 / ((T : ℝ) * (K : ℝ)) ^ 2 := by
      have hbu_arm := measureReal_biUnion_finset (μ := P) (s := Finset.univ.erase a)
        (f := fun a₁ ↦ {ω | optArmFn (θ ω) = a₁ ∧ 2 * r < δ a ω - δ a₁ ω})
        (fun a₁ _ a₂ _ hne ↦ by
          change Disjoint _ _; rw [Set.disjoint_left]; intro ω h1 h2
          exact hne (h1.1.symm.trans h2.1))
        (fun a₁ _ ↦ ((hopt_meas.comp hθ_meas) (measurableSet_singleton a₁)).inter
          (measurableSet_lt measurable_const
            (((measurable_euc_coord ϑ hϑ_meas a).sub (measurable_euc_coord θ hθ_meas a)).sub
              ((measurable_euc_coord ϑ hϑ_meas a₁).sub (measurable_euc_coord θ hθ_meas a₁)))))
      have hterm_indep : ∀ a₁ ∈ Finset.univ.erase a,
          P.real {ω | optArmFn (θ ω) = a₁ ∧ 2 * r < δ a ω - δ a₁ ω} ≤
            P.real {ω | optArmFn (θ ω) = a₁} * (1 / ((T : ℝ) * (K : ℝ)) ^ 2) := by
        intro a₁ ha₁
        have haa₁ : a ≠ a₁ := (Finset.mem_erase.mp ha₁).1.symm
        let ψ : EuclideanSpace ℝ (Fin K) → ℝ := fun z ↦ z.ofLp a - z.ofLp a₁
        have hψ_meas : Measurable ψ :=
          (continuous_apply a).measurable.comp
            (PiLp.continuous_ofLp 2 (fun _ : Fin K ↦ ℝ)).measurable |>.sub
          ((continuous_apply a₁).measurable.comp
            (PiLp.continuous_ofLp 2 (fun _ : Fin K ↦ ℝ)).measurable)
        have hind_event : IndepFun (optArmFn ∘ θ) (ψ ∘ fun ω ↦ ϑ ω - θ ω) P :=
          hϑ_diff_indep.comp hopt_meas hψ_meas
        have hψ_eq : (ψ ∘ fun ω ↦ ϑ ω - θ ω) = fun ω ↦ δ a ω - δ a₁ ω := by
          ext ω; simp [ψ, δ, PiLp.sub_apply]
        rw [hψ_eq] at hind_event
        have hinter_eq : {ω | optArmFn (θ ω) = a₁ ∧ 2 * r < δ a ω - δ a₁ ω} =
            (optArmFn ∘ θ) ⁻¹' {a₁} ∩ (fun ω ↦ δ a ω - δ a₁ ω) ⁻¹' Set.Ioi (2 * r) := by
          ext ω; simp
        have hind_meas := hind_event.measure_inter_preimage_eq_mul
          {a₁} (Set.Ioi (2 * r)) (measurableSet_singleton a₁) measurableSet_Ioi
        rw [hinter_eq, Measure.real, hind_meas, ENNReal.toReal_mul, ← Measure.real, ← Measure.real]
        exact mul_le_mul_of_nonneg_left (htail_pair haa₁) measureReal_nonneg
      have hbu_opt := measureReal_biUnion_finset (μ := P) (s := Finset.univ.erase a)
        (f := fun a₁ ↦ {ω | optArmFn (θ ω) = a₁})
        (fun a₁ _ a₂ _ hne ↦ by
          change Disjoint _ _; rw [Set.disjoint_left]; intro ω h1 h2
          exact hne (h1.symm.trans h2))
        (fun a₁ _ ↦ (hopt_meas.comp hθ_meas) (measurableSet_singleton a₁))
      have hsum_opt_le_one : ∑ a₁ ∈ Finset.univ.erase a, P.real {ω | optArmFn (θ ω) = a₁} ≤ 1 := by
        rw [← hbu_opt]
        exact measureReal_le_one
      calc P.real (⋃ a₁ ∈ Finset.univ.erase a, {ω | optArmFn (θ ω) = a₁ ∧ 2 * r < δ a ω - δ a₁ ω})
          = ∑ a₁ ∈ Finset.univ.erase a, P.real {ω | optArmFn (θ ω) = a₁ ∧ 2 * r < δ a ω - δ a₁ ω} :=
            hbu_arm
        _ ≤ ∑ a₁ ∈ Finset.univ.erase a,
              P.real {ω | optArmFn (θ ω) = a₁} * (1 / ((T : ℝ) * (K : ℝ)) ^ 2) :=
            Finset.sum_le_sum hterm_indep
        _ = (∑ a₁ ∈ Finset.univ.erase a, P.real {ω | optArmFn (θ ω) = a₁}) *
              (1 / ((T : ℝ) * (K : ℝ)) ^ 2) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * (1 / ((T : ℝ) * (K : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_right hsum_opt_le_one (by positivity)
        _ = 1 / ((T : ℝ) * (K : ℝ)) ^ 2 := one_mul _
    calc P.real {ω | a ∈ demonstratedActions (fun n ↦ demoActions n ω) ∧
            a ∉ nearOptimalSet (θ ω) (optArmFn (θ ω)) Δ}
        ≤ P.real ((⋃ n ∈ (Finset.univ : Finset (Fin N)),
            {ω | (θ ω, ϑ ω) ∈ BadA_diff ∧ demoActions n ω = a}) ∪
            (⋃ a₁ ∈ Finset.univ.erase a,
              {ω | optArmFn (θ ω) = a₁ ∧ 2 * r < δ a ω - δ a₁ ω})) :=
          measureReal_mono hsub_union
      _ ≤ (∑ n ∈ (Finset.univ : Finset (Fin N)),
            P.real {ω | (θ ω, ϑ ω) ∈ BadA_diff ∧ demoActions n ω = a}) +
            P.real (⋃ a₁ ∈ Finset.univ.erase a,
              {ω | optArmFn (θ ω) = a₁ ∧ 2 * r < δ a ω - δ a₁ ω}) :=
          (measureReal_union_le _ _).trans (add_le_add_left (measureReal_biUnion_finset_le _ _) _)
      _ ≤ (∑ _n ∈ (Finset.univ : Finset (Fin N)), (α₂ / ((T : ℝ) * β))) +
            1 / ((T : ℝ) * (K : ℝ)) ^ 2 :=
          add_le_add (Finset.sum_le_sum fun n _ ↦ hstep_n n) hnoise_union
      _ = α₂ * ((N : ℝ) / ((T : ℝ) * β)) + 1 / ((T : ℝ) * (K : ℝ)) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hpt_card : ∀ ω : Ω, ((demonstratedActions (fun n ↦ demoActions n ω)).card : ℝ) ≤
      (((nearOptimalSet (θ ω) (optArmFn (θ ω)) Δ).card - 1 : ℕ) : ℝ) + 1 +
        ∑ a : Fin K, {ω' | a ∈ demonstratedActions (fun n ↦ demoActions n ω') ∧
          a ∉ nearOptimalSet (θ ω') (optArmFn (θ ω')) Δ}.indicator (fun _ ↦ (1 : ℝ)) ω := by
    intro ω
    let U := demonstratedActions (fun n ↦ demoActions n ω)
    let B := nearOptimalSet (θ ω) (optArmFn (θ ω)) Δ
    have hcard_split : U.card = (U ∩ B).card + (U \ B).card :=
      (Finset.card_inter_add_card_sdiff U B).symm
    have h1 : (U ∩ B).card ≤ (B.card - 1) + 1 := by
      have hB_pos : 1 ≤ B.card :=
        Finset.card_pos.mpr
          ⟨optArmFn (θ ω), optimalArm_mem_nearOptimalSet (θ ω) _ (le_of_lt hΔ_pos)⟩
      have hsub : (U ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
      omega
    have h2 : ((U \ B).card : ℝ) = ∑ a : Fin K,
        {ω' | a ∈ demonstratedActions (fun n ↦ demoActions n ω') ∧
          a ∉ nearOptimalSet (θ ω') (optArmFn (θ ω')) Δ}.indicator (fun _ ↦ (1 : ℝ)) ω := by
      have hcard_eq : (U \ B).card = ∑ a : Fin K, if a ∈ U ∧ a ∉ B then 1 else 0 := by
        rw [← Finset.card_filter]; congr 1; ext a
        simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hcard_eq, Nat.cast_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases ha : a ∈ U ∧ a ∉ B
      · have ha' : (∃ n, demoActions n ω = a) ∧
            Δ + (θ ω).ofLp a < (θ ω).ofLp (optArmFn (θ ω)) := by
          simpa [U, B, mem_demonstratedActions, nearOptimalSet_def,
            actionMeanReward_stdBasisArm] using ha
        simp [ha, ha']
      · have ha' : ¬((∃ n, demoActions n ω = a) ∧
            Δ + (θ ω).ofLp a < (θ ω).ofLp (optArmFn (θ ω))) := by
          simpa [U, B, mem_demonstratedActions, nearOptimalSet_def,
            actionMeanReward_stdBasisArm] using ha
        simp [ha, ha']
    have hnat_le : (U.card : ℝ) ≤ (((B.card - 1 : ℕ) : ℝ) + 1) + ((U \ B).card : ℝ) := by
      exact_mod_cast (show U.card ≤ (B.card - 1 + 1) + (U \ B).card by omega)
    linarith
  have hint_B_sub : Integrable
      (fun ω ↦ (((nearOptimalSet (θ ω) (optArmFn (θ ω)) Δ).card - 1 : ℕ) : ℝ)) P :=
    integrable_of_nonneg_le ((Measurable.of_discrete : Measurable fun n : ℕ ↦ (n : ℝ)).comp
      ((measurable_card_nearOptimalSet_opt θ hθ_meas (fun ω ↦ optArmFn (θ ω))
        (hopt_meas.comp hθ_meas) Δ).sub_const 1)) (K : ℝ)
      (fun _ ↦ Nat.cast_nonneg _) (fun ω ↦ Nat.cast_le.mpr (by
        have := Finset.card_le_univ (nearOptimalSet (θ ω) (optArmFn (θ ω)) Δ)
        simp only [Fintype.card_fin] at this; omega))
  have hmeas_ind : ∀ a : Fin K, MeasurableSet
      {ω' | a ∈ demonstratedActions (fun n ↦ demoActions n ω') ∧
        a ∉ nearOptimalSet (θ ω') (optArmFn (θ ω')) Δ} := fun a ↦ by
    have h1 : MeasurableSet {ω' | a ∈ demonstratedActions (fun n ↦ demoActions n ω')} := by
      rw [show {ω' | a ∈ demonstratedActions (fun n ↦ demoActions n ω')} =
        ⋃ n : Fin N, (demoActions n) ⁻¹' {a} by ext ω; simp]
      exact MeasurableSet.iUnion fun n ↦ (hdemo_meas n) (measurableSet_singleton a)
    have h2 : MeasurableSet {ω' | a ∉ nearOptimalSet (θ ω') (optArmFn (θ ω')) Δ} := by
      rw [show {ω' | a ∉ nearOptimalSet (θ ω') (optArmFn (θ ω')) Δ} =
          {ω' | Δ < (θ ω').ofLp (optArmFn (θ ω')) - (θ ω').ofLp a} by
        ext ω; simp only [Set.mem_ofPred_eq, mem_nearOptimalSet,
          actionMeanReward_stdBasisArm, not_le]]
      exact measurableSet_lt measurable_const
        ((measurable_euc_apply θ hθ_meas (fun ω ↦ optArmFn (θ ω)) (hopt_meas.comp hθ_meas)).sub
          (measurable_euc_coord θ hθ_meas a))
    exact h1.inter h2
  have hint_ind : ∀ a ∈ (Finset.univ : Finset (Fin K)), Integrable
      (fun ω ↦ {ω' | a ∈ demonstratedActions (fun n ↦ demoActions n ω') ∧
        a ∉ nearOptimalSet (θ ω') (optArmFn (θ ω')) Δ}.indicator (fun _ ↦ (1 : ℝ)) ω) P :=
    fun a _ ↦ (integrable_const (1 : ℝ)).indicator (hmeas_ind a)
  have hK_tail_le : (K : ℝ) * (1 / ((T : ℝ) * (K : ℝ)) ^ 2) ≤ 1 / (T : ℝ) := by
    have hK_ge_one : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr (by omega)
    have hT_ge_one : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
    rw [show (K : ℝ) * (1 / ((T : ℝ) * (K : ℝ)) ^ 2) = 1 / ((T : ℝ) * ((T : ℝ) * (K : ℝ))) by
      field_simp [ne_of_gt hK_pos, ne_of_gt hT_pos]]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hbound_sum : ∫ ω, ((demonstratedActions (fun n ↦ demoActions n ω)).card : ℝ) ∂P ≤
      α₁ + 1 + α₂ * ((K : ℝ) * (N : ℝ) / ((T : ℝ) * β)) + 1 / (T : ℝ) := by
    calc ∫ ω, ((demonstratedActions (fun n ↦ demoActions n ω)).card : ℝ) ∂P
        ≤ ∫ ω, ((((nearOptimalSet (θ ω) (optArmFn (θ ω)) Δ).card - 1 : ℕ) : ℝ) + 1 +
            ∑ a : Fin K, {ω' | a ∈ demonstratedActions (fun n ↦ demoActions n ω') ∧
              a ∉ nearOptimalSet (θ ω') (optArmFn (θ ω')) Δ}.indicator (fun _ ↦ (1 : ℝ)) ω) ∂P :=
          integral_mono hcard_int ((hint_B_sub.add (integrable_const 1)).add
            (integrable_finset_sum_aux _ hint_ind)) hpt_card
      _ = (∫ ω, (((nearOptimalSet (θ ω) (optArmFn (θ ω)) Δ).card - 1 : ℕ) : ℝ) ∂P) +
            (∫ _ω : Ω, (1 : ℝ) ∂P) +
            ∑ a : Fin K, ∫ ω, {ω' | a ∈ demonstratedActions (fun n ↦ demoActions n ω') ∧
              a ∉ nearOptimalSet (θ ω') (optArmFn (θ ω')) Δ}.indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
          rw [integral_add
              (f := fun ω ↦ (((nearOptimalSet (θ ω) (optArmFn (θ ω)) Δ).card - 1 : ℕ) : ℝ) + 1)
              (g := fun ω ↦ ∑ a : Fin K, {ω' | a ∈ demonstratedActions (fun n ↦ demoActions n ω') ∧
                a ∉ nearOptimalSet (θ ω') (optArmFn (θ ω')) Δ}.indicator (fun _ ↦ (1 : ℝ)) ω)
              (hint_B_sub.add (integrable_const 1)) (integrable_finset_sum_aux _ hint_ind),
            integral_add
              (f := fun ω ↦ (((nearOptimalSet (θ ω) (optArmFn (θ ω)) Δ).card - 1 : ℕ) : ℝ))
              (g := fun _ ↦ (1 : ℝ)) hint_B_sub (integrable_const 1),
            integral_finset_sum_aux _ hint_ind]
      _ ≤ α₁ + 1 + ∑ _a : Fin K, (α₂ * ((N : ℝ) / ((T : ℝ) * β)) +
        1 / ((T : ℝ) * (K : ℝ)) ^ 2) := by
          have hB_le := expected_card_nearOptimalSet_sub_one_le hK hβ hTβ θ hθ_meas hθ_law hθ_indep
            optArmFn hopt_meas hopt
          have h1_int := integral_const_prob (P := P) (1 : ℝ)
          have hsum_le : ∑ a : Fin K,
              ∫ ω, {ω' | a ∈ demonstratedActions (fun n ↦ demoActions n ω') ∧
              a ∉ nearOptimalSet (θ ω') (optArmFn (θ ω')) Δ}.indicator (fun _ ↦ (1 : ℝ)) ω ∂P ≤
              ∑ _a : Fin K, (α₂ * ((N : ℝ) / ((T : ℝ) * β)) + 1 / ((T : ℝ) * (K : ℝ)) ^ 2) := by
            refine Finset.sum_le_sum fun a _ ↦ ?_
            rw [integral_indicator (hmeas_ind a), integral_const, smul_eq_mul, mul_one,
              Measure.real, Measure.restrict_apply_univ]
            exact hsubopt_arm a
          linarith
      _ = α₁ + 1 + α₂ * ((K : ℝ) * (N : ℝ) / ((T : ℝ) * β)) +
            (K : ℝ) * (1 / ((T : ℝ) * (K : ℝ)) ^ 2) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ α₁ + 1 + α₂ * ((K : ℝ) * (N : ℝ) / ((T : ℝ) * β)) + 1 / (T : ℝ) := by
          linarith
  rw [informativeCardBound_def]; exact le_min hbound_sum hcard_le_K

/-- Lemma 4.5 (`theory.tex`, `lemma:lemma1`, and `appendix.tex`, Section C): for a $K$-armed
Gaussian bandit with prior $\theta \sim \mathcal{N}(0, I_K)$, noisy expert knowledge $\vartheta -
\theta \sim \mathcal{N}(0, I_K / \lambda^2)$, and $N$ conditionally independent softmax
demonstrations, if $K \ge \log_2 T$ and $\alpha_1 < 1$, then $\mathcal{U}_A$ is
$(1 - f_1)$-informative and $\mathbb{E}[|\mathcal{U}_A|] \le f_2$ (`informativeCardBound`). -/
theorem demonstratedActions_isInformative_and_card_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K N T : ℕ} (hK : 2 ≤ K) (hT : 1 ≤ T)
    (hlog2 : Real.logb 2 (T : ℝ) ≤ (K : ℝ))
    {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam) (hTβ : 1 < (T : ℝ) * β)
    (hα₁ : deliberatenessPenalty K T β < 1)
    (hf₁_le_one : informativeFailureBound K N T
      (deliberatenessPenalty K T β) (knowledgeabilityPenalty K T β lam) β ≤ 1)
    (θ ϑ : Ω → EuclideanSpace ℝ (Fin K)) (hθ_meas : Measurable θ) (hϑ_meas : Measurable ϑ)
    (hθ_law : ∀ i : Fin K, HasLaw (fun ω ↦ (θ ω).ofLp i) (gaussianReal 0 1) P)
    (hθ_indep : iIndepFun (fun i ω ↦ (θ ω).ofLp i) P)
    (hϑ_diff_indep : IndepFun θ (fun ω ↦ ϑ ω - θ ω) P)
    (hϑ_diff : ∀ i : Fin K, HasLaw (fun ω ↦ (ϑ ω).ofLp i - (θ ω).ofLp i)
      (gaussianReal 0 ⟨1 / lam ^ 2, by positivity⟩) P)
    (hϑ_diff_iIndep : iIndepFun (fun i ω ↦ (ϑ ω).ofLp i - (θ ω).ofLp i) P)
    (optArmFn : EuclideanSpace ℝ (Fin K) → Fin K) (hopt_meas : Measurable optArmFn)
    (hopt : IsOptimalArm (stdBasisArm K) θ (fun ω ↦ optArmFn (θ ω)))
    (demoActions : Fin N → Ω → Fin K) (hdemo_meas : ∀ n : Fin N, Measurable (demoActions n))
    (hdemo_cond : ∀ (E : Set (EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K))),
      MeasurableSet E → ∀ (a : Fin N → Fin K),
        P.real {ω | (θ ω, ϑ ω) ∈ E ∧ ∀ n : Fin N, demoActions n ω = a n} =
          ∫ ω in (fun ω ↦ (θ ω, ϑ ω)) ⁻¹' E,
            ∏ n : Fin N, softmaxExpertProb β (stdBasisArm K) (ϑ ω) (a n) ∂P) :
    IsInformativeSet (fun ω ↦ demonstratedActions (fun n ↦ demoActions n ω))
      (fun ω ↦ optArmFn (θ ω)) P
      (informativeFailureBound K N T
        (deliberatenessPenalty K T β) (knowledgeabilityPenalty K T β lam) β) ∧
    ∫ ω, ((demonstratedActions (fun n ↦ demoActions n ω)).card : ℝ) ∂P ≤
      informativeCardBound K N T
        (deliberatenessPenalty K T β) (knowledgeabilityPenalty K T β lam) β :=
  ⟨demonstratedActions_isInformative hK hT hlog2 hβ hlam hTβ hα₁ hf₁_le_one
    θ ϑ hθ_meas hϑ_meas hθ_law hθ_indep hϑ_diff optArmFn hopt_meas hopt
    demoActions hdemo_meas hdemo_cond,
   expected_card_demonstratedActions_le hK hT hβ hlam hTβ
    θ ϑ hθ_meas hϑ_meas hθ_law hθ_indep hϑ_diff_indep hϑ_diff hϑ_diff_iIndep
    optArmFn hopt_meas hopt demoActions hdemo_meas hdemo_cond⟩

end GaussianBanditInformativeSet

end Papers.arxiv_2302_03319
