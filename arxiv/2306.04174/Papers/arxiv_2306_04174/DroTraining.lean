module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yves Rychener, Daniel Kuhn, Tobias Sutter,
   "End-to-End Learning for Stochastic Optimization: A Bayesian Perspective", arXiv:2306.04174,
   https://arxiv.org/abs/2306.04174. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2306_04174.Defs

import PaperLib.MeasureTheory.Integral.Interchangeability
import PaperLib.Optimization.Minimax.UniqueDanskin
import PaperLib.Probability.StochasticApproximation.InvStepWeight
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# End-to-End Learning for Distributionally Robust Optimization

Formalization of the distributionally robust optimization (DRO) equivalence, Danskin envelope
differentiation over weakly compact ambiguity sets of probability measures, and unbiasedness of
the end-to-end DRO stochastic gradient scheme from Rychener, Kuhn, and Sutter, *End-to-End
Learning for Stochastic Optimization: A Bayesian Perspective* (`arXiv:2306.04174`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_04174.abs_droLoss_sub_le`,
  `Papers.arxiv_2306_04174.continuousOn_droLoss_of_lipschitz`,
  `Papers.arxiv_2306_04174.continuous_droLoss_of_isSmoothLoss`,
  `Papers.arxiv_2306_04174.abs_dro_comp_loss_sub_le`,
  `Papers.arxiv_2306_04174.measurable_droLoss_of_countable_dense`:
  Lipschitz, continuity, composite-Lipschitz, and Castaing measurability calculus for `droLoss`.
* `Papers.arxiv_2306_04174.condExp_droLoss_comp_ae_eq`,
  `Papers.arxiv_2306_04174.droStaticExpectedLoss_eq_integral_condExp`,
  `Papers.arxiv_2306_04174.lemma_dro_equivalence`,
  `Papers.arxiv_2306_04174.lemma_dro_equivalence_univ`,
  `Papers.arxiv_2306_04174.lemma_dro_optimal_value_eq`:
  conditioning invariance, iterated-expectation reformulation, interchangeability equivalence
  between pointwise and static functional DRO, and compact measurable selector / optimal-value
  equality.
* `Papers.arxiv_2306_04174.hasGradientAt_droLoss_of_unique_maximizer`,
  `Papers.arxiv_2306_04174.abs_droParametricExpectedLoss_le`,
  `Papers.arxiv_2306_04174.hasGradientAt_droParametricExpectedLoss`,
  `Papers.arxiv_2306_04174.gradient_droParametricExpectedLoss_eq`,
  `Papers.arxiv_2306_04174.condExp_norm_alg3Grad_sq_le`,
  `Papers.arxiv_2306_04174.thm_equivalence_algo_3`,
  `Papers.arxiv_2306_04174.thm_equivalence_algo_3_comap`:
  unique-maximizer Danskin differentiation of `droLoss`, uniform boundedness and dominated
  gradient interchange for $\chi(w)$, conditional second-moment bound, and conditional
  unbiasedness of the DRO stochastic gradient.
* `Papers.arxiv_2306_04174.dro_nonunique_maximizer_not_differentiable`,
  `Papers.arxiv_2306_04174.witness_thm_equivalence_algo_3_fin2`:
  non-uniqueness non-differentiability sharpness witness and a two-dimensional intended-domain
  joint witness instantiating the DRO stochastic gradient unbiasedness theorem.

## Source correspondence

Compiled source: `main.tex` (`arXiv:2306.04174`, Section 4.3.2 &
Appendix B):
* `\label{lemma:dro-equivalence}` (lines 979–993, referenced at lines 667–671) —
  `condExp_droLoss_comp_ae_eq`, `droStaticExpectedLoss_eq_integral_condExp`,
  `lemma_dro_equivalence`, `lemma_dro_equivalence_univ`, `lemma_dro_optimal_value_eq`.
* `\label{thm:equivalence:algo:3}` (lines 692–694, proof lines 996–1007) —
  `hasGradientAt_droLoss_of_unique_maximizer`, `abs_droParametricExpectedLoss_le`,
  `hasGradientAt_droParametricExpectedLoss`, `gradient_droParametricExpectedLoss_eq`,
  `condExp_norm_alg3Grad_sq_le`, `thm_equivalence_algo_3`, `thm_equivalence_algo_3_comap`.
* Remark on uniqueness of maximizers (lines 696–697) —
  `dro_nonunique_maximizer_not_differentiable`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction InnerProductSpace MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2306_04174

/-! ### Continuity, Lipschitz, and Castaing measurability calculus for `droLoss` -/

section DroCalculus

private lemma bddAbove_image_droLoss {𝒳 𝒴 𝒜 : Type*} [MeasurableSpace 𝒴]
    {ℓ : 𝒴 → 𝒜 → ℝ} {B_ℓ : ℝ} (hB : IsBoundedLoss ℓ B_ℓ)
    (U : 𝒳 → Set (ProbabilityMeasure 𝒴)) (x : 𝒳) (a : 𝒜) :
    BddAbove ((fun Q : ProbabilityMeasure 𝒴 ↦ ∫ y, ℓ y a ∂(Q : Measure 𝒴)) '' U x) := by
  refine ⟨B_ℓ, ?_⟩
  rintro _ ⟨Q, _, rfl⟩
  have hle : ‖∫ y, ℓ y a ∂(Q : Measure 𝒴)‖ ≤ ∫ _y, B_ℓ ∂(Q : Measure 𝒴) :=
    norm_integral_le_of_norm_le (integrable_const B_ℓ)
      (Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs]
        exact (isBoundedLoss_iff.mp hB).2 y a)
  have habs : |∫ y, ℓ y a ∂(Q : Measure 𝒴)| ≤ B_ℓ := by
    simpa [Real.norm_eq_abs, MeasureTheory.integral_const, Measure.real] using hle
  exact (abs_le.mp habs).2

private lemma droLoss_sub_le_aux {𝒳 𝒴 𝒜 : Type*} [MeasurableSpace 𝒴] [SeminormedAddCommGroup 𝒜]
    {ℓ : 𝒴 → 𝒜 → ℝ} {U : 𝒳 → Set (ProbabilityMeasure 𝒴)} {x : 𝒳} {a₁ a₂ : 𝒜} {B_ℓ L : ℝ}
    (hU : (U x).Nonempty) (hB : IsBoundedLoss ℓ B_ℓ)
    (hmeas₁ : Measurable (fun y ↦ ℓ y a₁)) (hmeas₂ : Measurable (fun y ↦ ℓ y a₂))
    (hlip : ∀ y, |ℓ y a₁ - ℓ y a₂| ≤ L * ‖a₁ - a₂‖) :
    droLoss ℓ U x a₁ - droLoss ℓ U x a₂ ≤ L * ‖a₁ - a₂‖ := by
  rw [droLoss_apply, droLoss_apply, sub_le_iff_le_add']
  refine csSup_le (hU.image _) ?_
  rintro _ ⟨Q, hQ, rfl⟩
  have hint₁ : Integrable (fun y ↦ ℓ y a₁) (Q : Measure 𝒴) :=
    Integrable.of_bound hmeas₁.aestronglyMeasurable B_ℓ
      (Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs]
        exact (isBoundedLoss_iff.mp hB).2 y a₁)
  have hint₂ : Integrable (fun y ↦ ℓ y a₂) (Q : Measure 𝒴) :=
    Integrable.of_bound hmeas₂.aestronglyMeasurable B_ℓ
      (Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs]
        exact (isBoundedLoss_iff.mp hB).2 y a₂)
  have hdiff : ∫ y, ℓ y a₁ ∂(Q : Measure 𝒴) - ∫ y, ℓ y a₂ ∂(Q : Measure 𝒴) ≤ L * ‖a₁ - a₂‖ := by
    rw [← integral_sub hint₁ hint₂]
    have hle : ‖∫ y, (ℓ y a₁ - ℓ y a₂) ∂(Q : Measure 𝒴)‖ ≤
        ∫ _y, (L * ‖a₁ - a₂‖) ∂(Q : Measure 𝒴) :=
      norm_integral_le_of_norm_le (integrable_const _)
        (Filter.Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs]
          exact hlip y)
    have habs : |∫ y, (ℓ y a₁ - ℓ y a₂) ∂(Q : Measure 𝒴)| ≤ L * ‖a₁ - a₂‖ := by
      simpa [Real.norm_eq_abs, MeasureTheory.integral_const, Measure.real] using hle
    exact (abs_le.mp habs).2
  have hle_sup : ∫ y, ℓ y a₂ ∂(Q : Measure 𝒴) ≤
      sSup ((fun Q : ProbabilityMeasure 𝒴 ↦ ∫ y, ℓ y a₂ ∂(Q : Measure 𝒴)) '' U x) :=
    le_csSup (bddAbove_image_droLoss hB U x a₂) ⟨Q, hQ, rfl⟩
  linarith

/-- Uniform Lipschitz bound on the worst-case DRO loss `droLoss ℓ U x` inherited from a uniform
Lipschitz bound on the underlying bounded measurable loss `ℓ`. -/
theorem abs_droLoss_sub_le {𝒳 𝒴 𝒜 : Type*} [MeasurableSpace 𝒴] [SeminormedAddCommGroup 𝒜]
    {ℓ : 𝒴 → 𝒜 → ℝ} {U : 𝒳 → Set (ProbabilityMeasure 𝒴)} {x : 𝒳} {a₁ a₂ : 𝒜} {B_ℓ L : ℝ}
    (hU : (U x).Nonempty) (hB : IsBoundedLoss ℓ B_ℓ)
    (hmeas₁ : Measurable (fun y ↦ ℓ y a₁)) (hmeas₂ : Measurable (fun y ↦ ℓ y a₂))
    (hlip : ∀ y, |ℓ y a₁ - ℓ y a₂| ≤ L * ‖a₁ - a₂‖) :
    |droLoss ℓ U x a₁ - droLoss ℓ U x a₂| ≤ L * ‖a₁ - a₂‖ := by
  rw [abs_le]
  refine ⟨?_, droLoss_sub_le_aux hU hB hmeas₁ hmeas₂ hlip⟩
  have hsymm : droLoss ℓ U x a₂ - droLoss ℓ U x a₁ ≤ L * ‖a₁ - a₂‖ := by
    have h := droLoss_sub_le_aux hU hB hmeas₂ hmeas₁ fun y ↦ by
      rw [abs_sub_comm, norm_sub_rev]
      exact hlip y
    rwa [norm_sub_rev] at h
  linarith

/-- Continuity of `droLoss ℓ U x` on a decision subset `𝒜₀` when the bounded measurable loss `ℓ`
is uniformly Lipschitz on `𝒜₀` across all outcomes `y`. -/
theorem continuousOn_droLoss_of_lipschitz {𝒳 𝒴 𝒜 : Type*} [MeasurableSpace 𝒴]
    [SeminormedAddCommGroup 𝒜] {ℓ : 𝒴 → 𝒜 → ℝ} {U : 𝒳 → Set (ProbabilityMeasure 𝒴)}
    {𝒜₀ : Set 𝒜} {x : 𝒳} {B_ℓ L : ℝ}
    (hU : (U x).Nonempty) (hB : IsBoundedLoss ℓ B_ℓ)
    (hmeas : ∀ a ∈ 𝒜₀, Measurable (fun y ↦ ℓ y a)) (hL : 0 ≤ L)
    (hlip : ∀ y, ∀ a₁ ∈ 𝒜₀, ∀ a₂ ∈ 𝒜₀, |ℓ y a₁ - ℓ y a₂| ≤ L * ‖a₁ - a₂‖) :
    ContinuousOn (droLoss ℓ U x) 𝒜₀ := by
  have hlipOn : LipschitzOnWith ⟨L, hL⟩ (droLoss ℓ U x) 𝒜₀ := by
    refine LipschitzOnWith.of_dist_le_mul fun a₁ ha₁ a₂ ha₂ ↦ ?_
    rw [Real.dist_eq, dist_eq_norm]
    exact abs_droLoss_sub_le hU hB (hmeas a₁ ha₁) (hmeas a₂ ha₂) fun y ↦ hlip y a₁ ha₁ a₂ ha₂
  exact hlipOn.continuousOn

/-- Global continuity of `droLoss ℓ U x` in the decision variable under boundedness and uniform
smoothness of `ℓ`. -/
theorem continuous_droLoss_of_isSmoothLoss {𝒳 𝒴 𝒜 : Type*} [MeasurableSpace 𝒴]
    [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
    {ℓ : 𝒴 → 𝒜 → ℝ} {gradℓ : 𝒴 → 𝒜 → 𝒜} {U : 𝒳 → Set (ProbabilityMeasure 𝒴)}
    {x : 𝒳} {B_ℓ B_g L_g : ℝ}
    (hU : (U x).Nonempty) (hB : IsBoundedLoss ℓ B_ℓ) (hℓ : IsSmoothLoss ℓ gradℓ B_g L_g)
    (hmeas : ∀ a, Measurable (fun y ↦ ℓ y a)) :
    Continuous (droLoss ℓ U x) :=
  continuousOn_univ.mp <| continuousOn_droLoss_of_lipschitz hU hB (fun a _ ↦ hmeas a)
    (isSmoothLoss_iff.mp hℓ).1 fun y a₁ _ a₂ _ ↦ abs_loss_sub_le_of_isSmoothLoss hℓ y a₁ a₂

/-- Uniform Lipschitz bound on the parametric worst-case loss `w ↦ droLoss ℓ U x (m w x)` with
constant `B_m * B_g`. -/
theorem abs_dro_comp_loss_sub_le {W 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace 𝒴]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup 𝒜]
    [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
    {ℓ : 𝒴 → 𝒜 → ℝ} {gradℓ : 𝒴 → 𝒜 → 𝒜} {m : W → 𝒳 → 𝒜} {Dm : W → 𝒳 → (W →L[ℝ] 𝒜)}
    {U : 𝒳 → Set (ProbabilityMeasure 𝒴)} {x : 𝒳} {B_ℓ B_g L_g B_m L_m : ℝ}
    (hU : (U x).Nonempty) (hB : IsBoundedLoss ℓ B_ℓ)
    (hℓ : IsSmoothLoss ℓ gradℓ B_g L_g) (hm : IsSmoothDecisionMap m Dm B_m L_m)
    (hmeas : ∀ w, Measurable (fun y ↦ ℓ y (m w x))) (w₁ w₂ : W) :
    |droLoss ℓ U x (m w₁ x) - droLoss ℓ U x (m w₂ x)| ≤ (B_m * B_g) * ‖w₁ - w₂‖ := by
  calc |droLoss ℓ U x (m w₁ x) - droLoss ℓ U x (m w₂ x)|
      ≤ B_g * ‖m w₁ x - m w₂ x‖ :=
        abs_droLoss_sub_le hU hB (hmeas w₁) (hmeas w₂)
          (fun y ↦ abs_loss_sub_le_of_isSmoothLoss hℓ y (m w₁ x) (m w₂ x))
    _ ≤ B_g * (B_m * ‖w₁ - w₂‖) :=
        mul_le_mul_of_nonneg_left (norm_decisionMap_sub_le_of_isSmoothDecisionMap hm x w₁ w₂)
          (isSmoothLoss_iff.mp hℓ).1
    _ = (B_m * B_g) * ‖w₁ - w₂‖ := by ring

/-- Castaing representation and measurability of `x ↦ droLoss ℓ U x a`: when `U x` admits a
measurable countable dense selector family `q : ℕ → 𝒳 → ProbabilityMeasure 𝒴` and `y ↦ ℓ y a` is
continuous and uniformly bounded, `droLoss ℓ U x a` equals the countable supremum
`⨆ n, ∫ y, ℓ y a ∂(q n x)` and is measurable in `x`. -/
theorem measurable_droLoss_of_countable_dense {𝒳 𝒴 𝒜 : Type*} [MeasurableSpace 𝒳]
    [TopologicalSpace 𝒴] [MeasurableSpace 𝒴] [OpensMeasurableSpace 𝒴]
    {ℓ : 𝒴 → 𝒜 → ℝ} {U : 𝒳 → Set (ProbabilityMeasure 𝒴)} {B_ℓ : ℝ} {a : 𝒜}
    (q : ℕ → 𝒳 → ProbabilityMeasure 𝒴)
    (hq_meas : ∀ n, Measurable (q n))
    (hU_dense : ∀ x, (U x).Nonempty ∧
      U x ⊆ closure (Set.range fun n ↦ q n x) ∧ Set.range (fun n ↦ q n x) ⊆ U x)
    (hB : IsBoundedLoss ℓ B_ℓ)
    (hℓ_cont : Continuous (fun y ↦ ℓ y a)) :
    (∀ x, droLoss ℓ U x a = ⨆ n : ℕ, ∫ y, ℓ y a ∂(q n x : Measure 𝒴)) ∧
      Measurable (fun x ↦ droLoss ℓ U x a) := by
  let Φ : ProbabilityMeasure 𝒴 → ℝ := fun Q ↦ ∫ y, ℓ y a ∂(Q : Measure 𝒴)
  let fa_b : 𝒴 →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨fun y ↦ ℓ y a, hℓ_cont⟩ (2 * B_ℓ)
    fun y₁ y₂ ↦ by
      have h1 : |ℓ y₁ a| ≤ B_ℓ := (isBoundedLoss_iff.mp hB).2 y₁ a
      have h2 : |ℓ y₂ a| ≤ B_ℓ := (isBoundedLoss_iff.mp hB).2 y₂ a
      change |ℓ y₁ a - ℓ y₂ a| ≤ 2 * B_ℓ
      exact (abs_sub _ _).trans (by linarith)
  have hΦ_cont : Continuous Φ := by
    simpa [Φ, fa_b] using ProbabilityMeasure.continuous_integral_boundedContinuousFunction fa_b
  have hΦ_bd : ∀ Q : ProbabilityMeasure 𝒴, |Φ Q| ≤ B_ℓ := fun Q ↦ by
    have hle : ‖∫ y, ℓ y a ∂(Q : Measure 𝒴)‖ ≤ ∫ _y, B_ℓ ∂(Q : Measure 𝒴) :=
      norm_integral_le_of_norm_le (integrable_const B_ℓ)
        (Filter.Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs]
          exact (isBoundedLoss_iff.mp hB).2 y a)
    simpa [Φ, Real.norm_eq_abs, MeasureTheory.integral_const, Measure.real] using hle
  have hbdd_nat : ∀ x, BddAbove (Set.range fun n : ℕ ↦ Φ (q n x)) := fun x ↦
    ⟨B_ℓ, by rintro _ ⟨n, rfl⟩; exact (abs_le.mp (hΦ_bd (q n x))).2⟩
  have hrepr : ∀ x, droLoss ℓ U x a = ⨆ n : ℕ, Φ (q n x) := by
    intro x
    rw [droLoss_apply]
    refine le_antisymm ?_ ?_
    · refine csSup_le ((hU_dense x).1.image _) ?_
      rintro _ ⟨Q, hQ, rfl⟩
      have hclosed : IsClosed (Φ ⁻¹' Set.Iic (⨆ n : ℕ, Φ (q n x))) :=
        isClosed_Iic.preimage hΦ_cont
      have hrange_sub : Set.range (fun n ↦ q n x) ⊆ Φ ⁻¹' Set.Iic (⨆ n : ℕ, Φ (q n x)) := by
        rintro _ ⟨n, rfl⟩
        exact le_ciSup (hbdd_nat x) n
      exact (closure_minimal hrange_sub hclosed) ((hU_dense x).2.1 hQ)
    · refine ciSup_le fun n ↦ ?_
      exact le_csSup (bddAbove_image_droLoss hB U x a)
        ⟨q n x, (hU_dense x).2.2 ⟨n, rfl⟩, rfl⟩
  refine ⟨hrepr, ?_⟩
  have hΦ_meas : Measurable Φ := by
    have hshift : Φ = fun Q : ProbabilityMeasure 𝒴 ↦
        (∫⁻ y, ENNReal.ofReal (ℓ y a + B_ℓ) ∂(Q : Measure 𝒴)).toReal - B_ℓ := by
      ext Q
      have hint : Integrable (fun y ↦ ℓ y a) (Q : Measure 𝒴) :=
        Integrable.of_bound hℓ_cont.measurable.aestronglyMeasurable B_ℓ
          (Filter.Eventually.of_forall fun y ↦ by
            rw [Real.norm_eq_abs]
            exact (isBoundedLoss_iff.mp hB).2 y a)
      have hnonneg : ∀ y, 0 ≤ ℓ y a + B_ℓ := fun y ↦ by
        linarith [(abs_le.mp ((isBoundedLoss_iff.mp hB).2 y a)).1]
      have hlint := integral_eq_lintegral_of_nonneg_ae (μ := (Q : Measure 𝒴))
        (Filter.Eventually.of_forall hnonneg)
        (hℓ_cont.add continuous_const).measurable.aestronglyMeasurable
      have hadd : ∫ y, (ℓ y a + B_ℓ) ∂(Q : Measure 𝒴) = Φ Q + B_ℓ := by
        rw [integral_add hint (integrable_const B_ℓ)]
        simp [Φ, MeasureTheory.integral_const, Measure.real]
      linarith
    rw [hshift]
    have hl : Measurable (fun μ : Measure 𝒴 ↦ ∫⁻ y, ENNReal.ofReal (ℓ y a + B_ℓ) ∂μ) :=
      Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp (hℓ_cont.measurable.add_const _))
    exact ((ENNReal.measurable_toReal.comp hl).comp measurable_subtype_coe).sub_const B_ℓ
  have heq : (fun x ↦ droLoss ℓ U x a) = fun x ↦ ⨆ n : ℕ, Φ (q n x) := funext hrepr
  rw [heq]
  refine measurable_of_Ioi fun r ↦ ?_
  have hpre : (fun x ↦ ⨆ n : ℕ, Φ (q n x)) ⁻¹' Set.Ioi r =
      ⋃ n : ℕ, (fun x ↦ Φ (q n x)) ⁻¹' Set.Ioi r := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_iUnion, lt_ciSup_iff (hbdd_nat x)]
  rw [hpre]
  exact MeasurableSet.iUnion fun n ↦ (hΦ_meas.comp (hq_meas n)) measurableSet_Ioi

end DroCalculus

/-! ### Equivalence of pointwise DRO and static functional DRO -/

section DroEquivalence

private lemma integrable_droLoss_comp {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [TopologicalSpace 𝒜] [SecondCountableTopology 𝒜]
    [MeasurableSpace 𝒜] [OpensMeasurableSpace 𝒜]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → 𝒳} {𝒜₀ : Set 𝒜} {ℓ : 𝒴 → 𝒜 → ℝ}
    {U : 𝒳 → Set (ProbabilityMeasure 𝒴)} {B_ℓ : ℝ} {m : 𝒳 → 𝒜}
    (hX : Measurable X) (hU_ne : ∀ x, (U x).Nonempty)
    (hU_meas : ∀ a ∈ 𝒜₀, Measurable (fun x ↦ droLoss ℓ U x a))
    (hU_cont : ∀ x, ContinuousOn (droLoss ℓ U x) 𝒜₀)
    (hB : IsBoundedLoss ℓ B_ℓ)
    (hm_meas : Measurable m) (hm_mem : ∀ x, m x ∈ 𝒜₀) :
    Integrable (fun ω ↦ droLoss ℓ U (X ω) (m (X ω))) P := by
  have hcomp : Measurable (fun x ↦ droLoss ℓ U x (m x)) :=
    MeasureTheory.measurable_comp_of_continuousOn hU_meas hU_cont hm_meas hm_mem
  exact Integrable.of_bound (hcomp.comp hX).aestronglyMeasurable B_ℓ
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]
      exact abs_droLoss_le_of_isBoundedLoss hB (hU_ne (X ω)) (m (X ω)))

/-- Invariance of the worst-case DRO loss `droLoss ℓ U (X ω) (m (X ω))` under conditioning on the
observation `X`: since it is a measurable function of `X`, it agrees almost surely with its
conditional expectation given `X`. -/
theorem condExp_droLoss_comp_ae_eq {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [TopologicalSpace 𝒜] [SecondCountableTopology 𝒜]
    [MeasurableSpace 𝒜] [OpensMeasurableSpace 𝒜]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → 𝒳} {𝒜₀ : Set 𝒜} {ℓ : 𝒴 → 𝒜 → ℝ}
    {U : 𝒳 → Set (ProbabilityMeasure 𝒴)} {B_ℓ : ℝ} {m : 𝒳 → 𝒜}
    (hX : Measurable X) (hU_ne : ∀ x, (U x).Nonempty)
    (hU_meas : ∀ a ∈ 𝒜₀, Measurable (fun x ↦ droLoss ℓ U x a))
    (hU_cont : ∀ x, ContinuousOn (droLoss ℓ U x) 𝒜₀)
    (hB : IsBoundedLoss ℓ B_ℓ)
    (hm_meas : Measurable m) (hm_mem : ∀ x, m x ∈ 𝒜₀) :
    P[fun ω ↦ droLoss ℓ U (X ω) (m (X ω)) |
        (inferInstance : MeasurableSpace 𝒳).comap X] =ᵐ[P]
      fun ω ↦ droLoss ℓ U (X ω) (m (X ω)) := by
  have hcomp : Measurable (fun x ↦ droLoss ℓ U x (m x)) :=
    MeasureTheory.measurable_comp_of_continuousOn hU_meas hU_cont hm_meas hm_mem
  have hX_comap : Measurable[(inferInstance : MeasurableSpace 𝒳).comap X] X :=
    Measurable.of_comap_le le_rfl
  have hsm : StronglyMeasurable[(inferInstance : MeasurableSpace 𝒳).comap X]
      (fun ω ↦ droLoss ℓ U (X ω) (m (X ω))) :=
    (hcomp.comp hX_comap).stronglyMeasurable
  have hint : Integrable (fun ω ↦ droLoss ℓ U (X ω) (m (X ω))) P :=
    integrable_droLoss_comp hX hU_ne hU_meas hU_cont hB hm_meas hm_mem
  exact Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable hX.comap_le hsm hint)

/-- Tower-property reformulation of the static functional DRO objective via the conditional
expectation given the observation `X`. -/
theorem droStaticExpectedLoss_eq_integral_condExp {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → 𝒳} {ℓ : 𝒴 → 𝒜 → ℝ} {U : 𝒳 → Set (ProbabilityMeasure 𝒴)} {m : 𝒳 → 𝒜}
    (hX : Measurable X) :
    droStaticExpectedLoss P X ℓ U m =
      ∫ ω, P[fun ω' ↦ droLoss ℓ U (X ω') (m (X ω')) |
        (inferInstance : MeasurableSpace 𝒳).comap X] ω ∂P := by
  rw [droStaticExpectedLoss_apply, integral_condExp hX.comap_le]

/-- Equivalence of pointwise distributionally robust optimization and the static functional DRO
problem on a decision subset `𝒜₀`: a measurable decision map `mStar` valued in `𝒜₀` minimizes the
static expected DRO loss over all measurable maps into `𝒜₀` if and only if `mStar (X ω)` minimizes
`droLoss ℓ U (X ω)` on `𝒜₀` almost surely. -/
theorem lemma_dro_equivalence {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [TopologicalSpace 𝒜] [SecondCountableTopology 𝒜]
    [MeasurableSpace 𝒜] [OpensMeasurableSpace 𝒜]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → 𝒳} {𝒜₀ : Set 𝒜} {ℓ : 𝒴 → 𝒜 → ℝ}
    {U : 𝒳 → Set (ProbabilityMeasure 𝒴)} {B_ℓ : ℝ} {mStar : 𝒳 → 𝒜}
    (hX : Measurable X) (hU_ne : ∀ x, (U x).Nonempty)
    (hU_meas : ∀ a ∈ 𝒜₀, Measurable (fun x ↦ droLoss ℓ U x a))
    (hU_cont : ∀ x, ContinuousOn (droLoss ℓ U x) 𝒜₀)
    (hB : IsBoundedLoss ℓ B_ℓ)
    (hmStar_meas : Measurable mStar) (hmStar_mem : ∀ x, mStar x ∈ 𝒜₀) :
    (∀ m : 𝒳 → 𝒜, Measurable m → (∀ x, m x ∈ 𝒜₀) →
        droStaticExpectedLoss P X ℓ U mStar ≤ droStaticExpectedLoss P X ℓ U m) ↔
      ∀ᵐ ω ∂P, IsMinOn (droLoss ℓ U (X ω)) 𝒜₀ (mStar (X ω)) := by
  simp only [droStaticExpectedLoss_apply]
  exact MeasureTheory.forall_measurable_integral_le_iff_ae_isMinOn_of_bounded hX
    hU_meas hU_cont (fun x a _ ↦ abs_droLoss_le_of_isBoundedLoss hB (hU_ne x) a)
    hmStar_meas hmStar_mem

/-- Unconstrained specialization of the DRO interchangeability equivalence to the whole decision
space `Set.univ`. -/
theorem lemma_dro_equivalence_univ {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [TopologicalSpace 𝒜] [SecondCountableTopology 𝒜]
    [MeasurableSpace 𝒜] [OpensMeasurableSpace 𝒜]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → 𝒳} {ℓ : 𝒴 → 𝒜 → ℝ}
    {U : 𝒳 → Set (ProbabilityMeasure 𝒴)} {B_ℓ : ℝ} {mStar : 𝒳 → 𝒜}
    (hX : Measurable X) (hU_ne : ∀ x, (U x).Nonempty)
    (hU_meas : ∀ a, Measurable (fun x ↦ droLoss ℓ U x a))
    (hU_cont : ∀ x, Continuous (droLoss ℓ U x))
    (hB : IsBoundedLoss ℓ B_ℓ)
    (hmStar_meas : Measurable mStar) :
    (∀ m : 𝒳 → 𝒜, Measurable m →
        droStaticExpectedLoss P X ℓ U mStar ≤ droStaticExpectedLoss P X ℓ U m) ↔
      ∀ᵐ ω ∂P, IsMinOn (droLoss ℓ U (X ω)) Set.univ (mStar (X ω)) := by
  have h := lemma_dro_equivalence (P := P) (X := X) (𝒜₀ := Set.univ) (ℓ := ℓ) (U := U) (B_ℓ := B_ℓ)
    (mStar := mStar) hX hU_ne (fun a _ ↦ hU_meas a) (fun x ↦ (hU_cont x).continuousOn) hB
    hmStar_meas fun _ ↦ Set.mem_univ _
  simpa using h

/-- On a nonempty compact decision subset `𝒜₀` of a second-countable metric Borel space, there
exists a measurable DRO selector solving both the pointwise and static functional DRO problems,
and the infimum of the static expected DRO loss equals the expectation of the pointwise minimum
worst-case loss. -/
theorem lemma_dro_optimal_value_eq {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [MetricSpace 𝒜] [SecondCountableTopology 𝒜]
    [MeasurableSpace 𝒜] [BorelSpace 𝒜]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → 𝒳} {𝒜₀ : Set 𝒜} {ℓ : 𝒴 → 𝒜 → ℝ}
    {U : 𝒳 → Set (ProbabilityMeasure 𝒴)} {B_ℓ : ℝ}
    (hX : Measurable X) (h𝒜₀_ne : 𝒜₀.Nonempty) (h𝒜₀_compact : IsCompact 𝒜₀)
    (hU_ne : ∀ x, (U x).Nonempty)
    (hU_meas : ∀ a ∈ 𝒜₀, Measurable (fun x ↦ droLoss ℓ U x a))
    (hU_cont : ∀ x, ContinuousOn (droLoss ℓ U x) 𝒜₀)
    (hB : IsBoundedLoss ℓ B_ℓ) :
    (∃ mStar : 𝒳 → 𝒜, Measurable mStar ∧ (∀ x, mStar x ∈ 𝒜₀) ∧
        (∀ x, IsMinOn (droLoss ℓ U x) 𝒜₀ (mStar x)) ∧
        (∀ m : 𝒳 → 𝒜, Measurable m → (∀ x, m x ∈ 𝒜₀) →
          droStaticExpectedLoss P X ℓ U mStar ≤ droStaticExpectedLoss P X ℓ U m)) ∧
      sInf (droStaticExpectedLoss P X ℓ U ''
          {m : 𝒳 → 𝒜 | Measurable m ∧ ∀ x, m x ∈ 𝒜₀}) =
        ∫ ω, sInf ((droLoss ℓ U (X ω)) '' 𝒜₀) ∂P := by
  have hF_bound : ∀ x, ∀ a ∈ 𝒜₀, |droLoss ℓ U x a| ≤ B_ℓ :=
    fun x a _ ↦ abs_droLoss_le_of_isBoundedLoss hB (hU_ne x) a
  obtain ⟨mStar, hmStar_meas, hmStar_mem, hmStar_min⟩ :=
    MeasureTheory.exists_measurable_isMinOn_of_isCompact h𝒜₀_ne h𝒜₀_compact hU_meas hU_cont
  have hmStar_opt : ∀ m : 𝒳 → 𝒜, Measurable m → (∀ x, m x ∈ 𝒜₀) →
      droStaticExpectedLoss P X ℓ U mStar ≤ droStaticExpectedLoss P X ℓ U m :=
    (lemma_dro_equivalence hX hU_ne hU_meas hU_cont hB hmStar_meas hmStar_mem).mpr
      (Filter.Eventually.of_forall fun ω ↦ hmStar_min (X ω))
  refine ⟨⟨mStar, hmStar_meas, hmStar_mem, hmStar_min, hmStar_opt⟩, ?_⟩
  rw [droStaticExpectedLoss_def]
  exact MeasureTheory.sInf_measurable_integral_eq_integral_sInf hX h𝒜₀_ne h𝒜₀_compact
    hU_meas hU_cont hF_bound

end DroEquivalence

/-! ### Danskin differentiation and conditional unbiasedness of the DRO SGD gradient -/

section DroTraining

/-- Pointwise Danskin gradient formula for the parametric DRO loss `w ↦ droLoss ℓ U x (m w x)`
over a nonempty weakly compact ambiguity set `U x` admitting a unique maximizer `Q₀ ∈ U x` at
`w₀`. -/
theorem hasGradientAt_droLoss_of_unique_maximizer {W 𝒳 𝒴 𝒜 : Type*}
    [TopologicalSpace 𝒴] [MeasurableSpace 𝒴] [OpensMeasurableSpace 𝒴]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
    {ℓ : 𝒴 → 𝒜 → ℝ} {gradℓ : 𝒴 → 𝒜 → 𝒜} {m : W → 𝒳 → 𝒜} {Dm : W → 𝒳 → (W →L[ℝ] 𝒜)}
    {U : 𝒳 → Set (ProbabilityMeasure 𝒴)} {B_ℓ B_g L_g B_m L_m : ℝ}
    {x : 𝒳} {w₀ : W} {Q₀ : ProbabilityMeasure 𝒴}
    (hB : IsBoundedLoss ℓ B_ℓ) (hℓ : IsSmoothLoss ℓ gradℓ B_g L_g)
    (hm : IsSmoothDecisionMap m Dm B_m L_m)
    (hℓ_cont : ∀ a, Continuous (fun y ↦ ℓ y a))
    (hgradℓ_cont : ∀ a, Continuous (fun y ↦ gradℓ y a))
    (hU_ne : (U x).Nonempty) (hU_comp : IsCompact (U x)) (hQ₀ : Q₀ ∈ U x)
    (huniq :
      IsMaxOn (fun Q : ProbabilityMeasure 𝒴 ↦ ∫ y, ℓ y (m w₀ x) ∂(Q : Measure 𝒴)) (U x) Q₀ ∧
      ∀ Q ∈ U x,
        IsMaxOn (fun Q : ProbabilityMeasure 𝒴 ↦ ∫ y, ℓ y (m w₀ x) ∂(Q : Measure 𝒴)) (U x) Q →
          Q = Q₀) :
    HasGradientAt (fun w ↦ droLoss ℓ U x (m w x)) (droCompGrad gradℓ m Dm w₀ x Q₀) w₀ := by
  have hgx₀_cont : Continuous (fun y ↦ compGrad gradℓ m Dm w₀ x y) := by
    have heq : (fun y ↦ compGrad gradℓ m Dm w₀ x y) =
        fun y ↦ (Dm w₀ x).adjoint (gradℓ y (m w₀ x)) := funext fun y ↦ compGrad_apply ..
    rw [heq]
    exact (Dm w₀ x).adjoint.continuous.comp (hgradℓ_cont (m w₀ x))
  have hL_nonneg : 0 ≤ smoothCompLip B_g L_g B_m L_m :=
    smoothCompLip_nonneg (isSmoothLoss_iff.mp hℓ).1 (isSmoothLoss_iff.mp hℓ).2.1
      (isSmoothDecisionMap_iff.mp hm).2.1
  have hgx_equi : ∀ ε > 0, ∀ᶠ w in 𝓝 w₀, ∀ y : 𝒴,
      ‖compGrad gradℓ m Dm w x y - compGrad gradℓ m Dm w₀ x y‖ ≤ ε := by
    intro ε hε
    let L := smoothCompLip B_g L_g B_m L_m
    have hL1 : 0 < L + 1 := by linarith
    filter_upwards [Metric.ball_mem_nhds w₀ (div_pos hε hL1)] with w hw y
    have hdist : ‖w - w₀‖ < ε / (L + 1) := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    calc ‖compGrad gradℓ m Dm w x y - compGrad gradℓ m Dm w₀ x y‖
        ≤ L * ‖w - w₀‖ := norm_compGrad_sub_le hℓ hm x y w w₀
      _ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hdist.le hL_nonneg
      _ ≤ (L + 1) * (ε / (L + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) (div_pos hε hL1).le
      _ = ε := mul_div_cancel₀ ε hL1.ne'
  have hres := Optimization.hasGradientAt_sSup_integral_probabilityMeasure
    (U := U x) (f := fun w y ↦ ℓ y (m w x)) (gx := fun w y ↦ compGrad gradℓ m Dm w x y)
    (w₀ := w₀) (Q₀ := Q₀) (B := B_ℓ) (M := B_m * B_g)
    hU_ne hU_comp
    (Filter.Eventually.of_forall fun w ↦ hℓ_cont (m w x))
    (fun y ↦ (isBoundedLoss_iff.mp hB).2 y (m w₀ x))
    hgx₀_cont
    (Filter.Eventually.of_forall fun w y ↦ norm_compGrad_le hℓ hm w x y)
    (Filter.Eventually.of_forall fun w y ↦ hasGradientAt_comp_loss hℓ hm x y w)
    hgx_equi hQ₀ huniq
  simpa only [droLoss_apply, droCompGrad_apply] using hres

/-- Uniform boundedness of the parametric DRO objective `droParametricExpectedLoss` under a
probability measure when `ℓ` is bounded and `U (X ω)` is almost surely nonempty. -/
theorem abs_droParametricExpectedLoss_le {Ω W 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒴] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → 𝒳}
    {ℓ : 𝒴 → 𝒜 → ℝ} {U : 𝒳 → Set (ProbabilityMeasure 𝒴)} {m : W → 𝒳 → 𝒜} {B_ℓ : ℝ}
    (hB : IsBoundedLoss ℓ B_ℓ) (hU_ne : ∀ᵐ ω ∂P, (U (X ω)).Nonempty) (w : W) :
    |droParametricExpectedLoss P X ℓ U m w| ≤ B_ℓ := by
  rw [droParametricExpectedLoss_apply]
  have hle : ‖∫ ω, droLoss ℓ U (X ω) (m w (X ω)) ∂P‖ ≤ ∫ _ω, B_ℓ ∂P :=
    norm_integral_le_of_norm_le (integrable_const B_ℓ)
      (hU_ne.mono fun ω hne ↦ by
        rw [Real.norm_eq_abs]
        exact abs_droLoss_le_of_isBoundedLoss hB hne (m w (X ω)))
  simpa [Real.norm_eq_abs, MeasureTheory.integral_const, Measure.real] using hle

/-- Differentiation under the expectation for the parametric DRO objective
$\chi(w) = \mathbb{E}[\mathrm{droLoss}(\ell, U, X, m_w(X))]$ when the ambiguity set `U (X ω)`
is almost surely nonempty, weakly compact, and admits a unique maximizer `QStar w₀ (X ω)` at
`w₀`. -/
theorem hasGradientAt_droParametricExpectedLoss {Ω W 𝒳 𝒴 𝒜 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [TopologicalSpace 𝒴] [MeasurableSpace 𝒴] [OpensMeasurableSpace 𝒴]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → 𝒳}
    {ℓ : 𝒴 → 𝒜 → ℝ} {gradℓ : 𝒴 → 𝒜 → 𝒜} {m : W → 𝒳 → 𝒜} {Dm : W → 𝒳 → (W →L[ℝ] 𝒜)}
    {U : 𝒳 → Set (ProbabilityMeasure 𝒴)} {QStar : W → 𝒳 → ProbabilityMeasure 𝒴}
    {B_ℓ B_g L_g B_m L_m : ℝ} {w₀ : W}
    (hB : IsBoundedLoss ℓ B_ℓ) (hℓ : IsSmoothLoss ℓ gradℓ B_g L_g)
    (hm : IsSmoothDecisionMap m Dm B_m L_m)
    (hℓ_cont : ∀ a, Continuous (fun y ↦ ℓ y a))
    (hgradℓ_cont : ∀ a, Continuous (fun y ↦ gradℓ y a))
    (hX : Measurable X)
    (hU_ne : ∀ᵐ ω ∂P, (U (X ω)).Nonempty)
    (hU_comp : ∀ᵐ ω ∂P, IsCompact (U (X ω)))
    (hQ_mem : ∀ᵐ ω ∂P, QStar w₀ (X ω) ∈ U (X ω))
    (hQ_uniq : ∀ᵐ ω ∂P,
      IsMaxOn (fun Q : ProbabilityMeasure 𝒴 ↦ ∫ y, ℓ y (m w₀ (X ω)) ∂(Q : Measure 𝒴))
        (U (X ω)) (QStar w₀ (X ω)) ∧
      ∀ Q ∈ U (X ω),
        IsMaxOn (fun Q : ProbabilityMeasure 𝒴 ↦ ∫ y, ℓ y (m w₀ (X ω)) ∂(Q : Measure 𝒴))
          (U (X ω)) Q → Q = QStar w₀ (X ω))
    (hdro_meas : ∀ w, Measurable (fun x ↦ droLoss ℓ U x (m w x)))
    (hg_meas : StronglyMeasurable (fun x ↦ droCompGrad gradℓ m Dm w₀ x (QStar w₀ x))) :
    HasGradientAt (droParametricExpectedLoss P X ℓ U m)
      (∫ ω, droCompGrad gradℓ m Dm w₀ (X ω) (QStar w₀ (X ω)) ∂P) w₀ := by
  rw [droParametricExpectedLoss_def]
  have hint : Integrable (fun ω ↦ droLoss ℓ U (X ω) (m w₀ (X ω))) P :=
    Integrable.of_bound ((hdro_meas w₀).comp hX).aestronglyMeasurable B_ℓ
      (hU_ne.mono fun ω hne ↦ by
        rw [Real.norm_eq_abs]
        exact abs_droLoss_le_of_isBoundedLoss hB hne (m w₀ (X ω)))
  have hgrad_ae : ∀ᵐ ω ∂P, HasGradientAt (fun w ↦ droLoss ℓ U (X ω) (m w (X ω)))
      (droCompGrad gradℓ m Dm w₀ (X ω) (QStar w₀ (X ω))) w₀ := by
    filter_upwards [hU_ne, hU_comp, hQ_mem, hQ_uniq] with ω hne hcomp hmem huniq
    exact hasGradientAt_droLoss_of_unique_maximizer hB hℓ hm hℓ_cont hgradℓ_cont hne hcomp hmem
      huniq
  have hres := ProbabilityTheory.hasGradientAt_integral_of_lipschitz (P := P)
    (F := fun w ω ↦ droLoss ℓ U (X ω) (m w (X ω)))
    (gradF := fun ω ↦ droCompGrad gradℓ m Dm w₀ (X ω) (QStar w₀ (X ω))) (w₀ := w₀)
    hint (Filter.Eventually.of_forall fun w ↦ ((hdro_meas w).comp hX).aestronglyMeasurable)
    hgrad_ae (hg_meas.comp_measurable hX).aestronglyMeasurable
    ⟨B_m * B_g, 1, zero_lt_one, hU_ne.mono fun ω hne w _ ↦
      abs_dro_comp_loss_sub_le hne hB hℓ hm (fun w' ↦ (hℓ_cont (m w' (X ω))).measurable) w w₀⟩
  exact hres.2

/-- Explicit integral representation of the gradient of the parametric DRO objective `χ`. -/
theorem gradient_droParametricExpectedLoss_eq {Ω W 𝒳 𝒴 𝒜 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [TopologicalSpace 𝒴] [MeasurableSpace 𝒴] [OpensMeasurableSpace 𝒴]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → 𝒳}
    {ℓ : 𝒴 → 𝒜 → ℝ} {gradℓ : 𝒴 → 𝒜 → 𝒜} {m : W → 𝒳 → 𝒜} {Dm : W → 𝒳 → (W →L[ℝ] 𝒜)}
    {U : 𝒳 → Set (ProbabilityMeasure 𝒴)} {QStar : W → 𝒳 → ProbabilityMeasure 𝒴}
    {B_ℓ B_g L_g B_m L_m : ℝ} {w₀ : W}
    (hB : IsBoundedLoss ℓ B_ℓ) (hℓ : IsSmoothLoss ℓ gradℓ B_g L_g)
    (hm : IsSmoothDecisionMap m Dm B_m L_m)
    (hℓ_cont : ∀ a, Continuous (fun y ↦ ℓ y a))
    (hgradℓ_cont : ∀ a, Continuous (fun y ↦ gradℓ y a))
    (hX : Measurable X)
    (hU_ne : ∀ᵐ ω ∂P, (U (X ω)).Nonempty)
    (hU_comp : ∀ᵐ ω ∂P, IsCompact (U (X ω)))
    (hQ_mem : ∀ᵐ ω ∂P, QStar w₀ (X ω) ∈ U (X ω))
    (hQ_uniq : ∀ᵐ ω ∂P,
      IsMaxOn (fun Q : ProbabilityMeasure 𝒴 ↦ ∫ y, ℓ y (m w₀ (X ω)) ∂(Q : Measure 𝒴))
        (U (X ω)) (QStar w₀ (X ω)) ∧
      ∀ Q ∈ U (X ω),
        IsMaxOn (fun Q : ProbabilityMeasure 𝒴 ↦ ∫ y, ℓ y (m w₀ (X ω)) ∂(Q : Measure 𝒴))
          (U (X ω)) Q → Q = QStar w₀ (X ω))
    (hdro_meas : ∀ w, Measurable (fun x ↦ droLoss ℓ U x (m w x)))
    (hg_meas : StronglyMeasurable (fun x ↦ droCompGrad gradℓ m Dm w₀ x (QStar w₀ x))) :
    gradient (droParametricExpectedLoss P X ℓ U m) w₀ =
      ∫ ω, droCompGrad gradℓ m Dm w₀ (X ω) (QStar w₀ (X ω)) ∂P :=
  (hasGradientAt_droParametricExpectedLoss hB hℓ hm hℓ_cont hgradℓ_cont hX hU_ne hU_comp hQ_mem
    hQ_uniq hdro_meas hg_meas).gradient

/-- Conditional second-moment bound for the DRO stochastic gradient under uniform gradient and
derivative bounds. -/
theorem condExp_norm_alg3Grad_sq_le {Ω W 𝒳 𝒴 𝒜 : Type*}
    {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W] [MeasurableSpace W]
    [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℓ : 𝒴 → 𝒜 → ℝ} {gradℓ : 𝒴 → 𝒜 → 𝒜} {m : W → 𝒳 → 𝒜} {Dm : W → 𝒳 → (W →L[ℝ] 𝒜)}
    {QStar : W → 𝒳 → ProbabilityMeasure 𝒴} {B_g L_g B_m L_m : ℝ}
    {η : ℕ → ℝ} {w₀ : Ω → W} {Xk : ℕ → Ω → 𝒳} {k : ℕ}
    (h𝒢 : 𝒢 ≤ mΩ) (hℓ : IsSmoothLoss ℓ gradℓ B_g L_g) (hm : IsSmoothDecisionMap m Dm B_m L_m)
    (hXk_meas : Measurable (Xk k))
    (hwk_meas : Measurable[𝒢] (alg3Iterate gradℓ m Dm QStar η w₀ Xk k))
    (hG_meas : StronglyMeasurable
      (Function.uncurry fun w x ↦ droCompGrad gradℓ m Dm w x (QStar w x))) :
    P[fun ω ↦ ‖alg3Grad gradℓ m Dm QStar η w₀ Xk k ω‖ ^ 2 | 𝒢] ≤ᵐ[P]
      fun _ ↦ (B_m * B_g) ^ 2 := by
  have hwk_mΩ : Measurable (alg3Iterate gradℓ m Dm QStar η w₀ Xk k) := hwk_meas.mono h𝒢 le_rfl
  have hgrad_eq : alg3Grad gradℓ m Dm QStar η w₀ Xk k =
      fun ω ↦ Function.uncurry (fun w x ↦ droCompGrad gradℓ m Dm w x (QStar w x))
        (alg3Iterate gradℓ m Dm QStar η w₀ Xk k ω, Xk k ω) := by
    ext ω
    exact alg3Grad_apply gradℓ m Dm QStar η w₀ Xk k ω
  have hsm : StronglyMeasurable (alg3Grad gradℓ m Dm QStar η w₀ Xk k) := by
    rw [hgrad_eq]
    exact hG_meas.comp_measurable (hwk_mΩ.prodMk hXk_meas)
  have hL2 : MemLp (alg3Grad gradℓ m Dm QStar η w₀ Xk k) 2 P :=
    MemLp.of_bound hsm.aestronglyMeasurable (B_m * B_g)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [alg3Grad_apply]
        exact norm_droCompGrad_le hℓ hm _ _ _)
  refine (condExp_mono (hL2.integrable_norm_pow (by norm_num))
    (integrable_const ((B_m * B_g) ^ 2)) ?_).trans ?_
  · exact Filter.Eventually.of_forall fun ω ↦ by
      dsimp only
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [alg3Grad_apply]
      exact norm_droCompGrad_le hℓ hm _ _ _
  · rw [condExp_const h𝒢]

/-- Conditional unbiasedness and conditional second-moment bound for the DRO stochastic gradient
with respect to any sub-$\sigma$-algebra `𝒢` making the current iterate measurable and independent
of the fresh observation `Xk k`. -/
theorem thm_equivalence_algo_3 {Ω W 𝒳 𝒴 𝒜 : Type*}
    {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [TopologicalSpace 𝒴] [MeasurableSpace 𝒴] [OpensMeasurableSpace 𝒴]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W]
    [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → 𝒳}
    {ℓ : 𝒴 → 𝒜 → ℝ} {gradℓ : 𝒴 → 𝒜 → 𝒜} {m : W → 𝒳 → 𝒜} {Dm : W → 𝒳 → (W →L[ℝ] 𝒜)}
    {U : 𝒳 → Set (ProbabilityMeasure 𝒴)} {QStar : W → 𝒳 → ProbabilityMeasure 𝒴}
    {B_ℓ B_g L_g B_m L_m : ℝ} {η : ℕ → ℝ} {w₀ : Ω → W} {Xk : ℕ → Ω → 𝒳} {k : ℕ}
    (h𝒢 : 𝒢 ≤ mΩ)
    (hB : IsBoundedLoss ℓ B_ℓ) (hℓ : IsSmoothLoss ℓ gradℓ B_g L_g)
    (hm : IsSmoothDecisionMap m Dm B_m L_m)
    (hℓ_cont : ∀ a, Continuous (fun y ↦ ℓ y a))
    (hgradℓ_cont : ∀ a, Continuous (fun y ↦ gradℓ y a))
    (hX : Measurable X) (hXk_meas : Measurable (Xk k))
    (hXk_law : P.map (Xk k) = P.map X)
    (hindep : Indep ((inferInstance : MeasurableSpace 𝒳).comap (Xk k)) 𝒢 P)
    (hwk_meas : Measurable[𝒢] (alg3Iterate gradℓ m Dm QStar η w₀ Xk k))
    (hU_ne : ∀ᵐ x ∂(P.map X), (U x).Nonempty)
    (hU_comp : ∀ᵐ x ∂(P.map X), IsCompact (U x))
    (hQ_mem : ∀ w, ∀ᵐ x ∂(P.map X), QStar w x ∈ U x)
    (hQ_uniq : ∀ w, ∀ᵐ x ∂(P.map X),
      IsMaxOn (fun Q : ProbabilityMeasure 𝒴 ↦ ∫ y, ℓ y (m w x) ∂(Q : Measure 𝒴))
        (U x) (QStar w x) ∧
      ∀ Q ∈ U x,
        IsMaxOn (fun Q : ProbabilityMeasure 𝒴 ↦ ∫ y, ℓ y (m w x) ∂(Q : Measure 𝒴))
          (U x) Q → Q = QStar w x)
    (hdro_meas : ∀ w, Measurable (fun x ↦ droLoss ℓ U x (m w x)))
    (hG_meas : StronglyMeasurable
      (Function.uncurry fun w x ↦ droCompGrad gradℓ m Dm w x (QStar w x))) :
    P[alg3Grad gradℓ m Dm QStar η w₀ Xk k | 𝒢] =ᵐ[P]
        (fun ω ↦ gradient (droParametricExpectedLoss P X ℓ U m)
          (alg3Iterate gradℓ m Dm QStar η w₀ Xk k ω)) ∧
      P[fun ω ↦ ‖alg3Grad gradℓ m Dm QStar η w₀ Xk k ω‖ ^ 2 | 𝒢] ≤ᵐ[P]
        fun _ ↦ (B_m * B_g) ^ 2 := by
  have hwk_mΩ : Measurable (alg3Iterate gradℓ m Dm QStar η w₀ Xk k) := hwk_meas.mono h𝒢 le_rfl
  have hG_int : Integrable (fun ω ↦
      droCompGrad gradℓ m Dm (alg3Iterate gradℓ m Dm QStar η w₀ Xk k ω) (Xk k ω)
        (QStar (alg3Iterate gradℓ m Dm QStar η w₀ Xk k ω) (Xk k ω))) P :=
    Integrable.of_bound
      (hG_meas.comp_measurable (hwk_mΩ.prodMk hXk_meas)).aestronglyMeasurable (B_m * B_g)
      (Filter.Eventually.of_forall fun ω ↦ norm_droCompGrad_le hℓ hm _ _ _)
  have hmap_fin : IsFiniteMeasure (P.map X) := Measure.isFiniteMeasure_map (μ := P) (f := X)
  have hF_int : ∀ w' : W, Integrable (fun x ↦ droLoss ℓ U x (m w' x)) (P.map X) := fun w' ↦
    Integrable.of_bound (hdro_meas w').aestronglyMeasurable B_ℓ
      (hU_ne.mono fun x hne ↦ by
        rw [Real.norm_eq_abs]
        exact abs_droLoss_le_of_isBoundedLoss hB hne (m w' x))
  have hcond := (ProbabilityTheory.condExp_hasGradientAt_of_indep
    (m := mΩ) (𝒢 := 𝒢) (P := P) h𝒢 hwk_meas hXk_meas hindep hXk_law
    (F := fun w x ↦ droLoss ℓ U x (m w x))
    (G := fun w x ↦ droCompGrad gradℓ m Dm w x (QStar w x))
    hG_meas hG_int hF_int
    (fun _ ↦ Filter.Eventually.of_forall fun w' ↦ (hdro_meas w').aestronglyMeasurable)
    (fun w' ↦ by
      filter_upwards [hU_ne, hU_comp, hQ_mem w', hQ_uniq w'] with x hne hcomp hmem huniq
      exact hasGradientAt_droLoss_of_unique_maximizer hB hℓ hm hℓ_cont hgradℓ_cont hne hcomp hmem
        huniq)
    (fun w' ↦
      (hG_meas.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    (fun w' ↦ ⟨B_m * B_g, 1, zero_lt_one, hU_ne.mono fun x hne w'' _ ↦
      abs_dro_comp_loss_sub_le hne hB hℓ hm (fun w''' ↦ (hℓ_cont (m w''' x)).measurable)
        w'' w'⟩)).2
  have hgrad_eq : alg3Grad gradℓ m Dm QStar η w₀ Xk k =
      fun ω ↦ droCompGrad gradℓ m Dm (alg3Iterate gradℓ m Dm QStar η w₀ Xk k ω) (Xk k ω)
        (QStar (alg3Iterate gradℓ m Dm QStar η w₀ Xk k ω) (Xk k ω)) := by
    ext ω
    exact alg3Grad_apply gradℓ m Dm QStar η w₀ Xk k ω
  have hobj_eq : (fun w : W ↦ ∫ x, droLoss ℓ U x (m w x) ∂(P.map X)) =
      droParametricExpectedLoss P X ℓ U m := by
    ext w
    rw [integral_map hX.aemeasurable (hdro_meas w).aestronglyMeasurable,
      droParametricExpectedLoss_apply]
  refine ⟨?_, condExp_norm_alg3Grad_sq_le h𝒢 hℓ hm hXk_meas hwk_meas hG_meas⟩
  rw [hgrad_eq, ← hobj_eq]
  exact hcond

/-- Unbiasedness and conditional second-moment bound for the DRO stochastic gradient conditioned
directly on the current iterate `alg3Iterate ... k` when `Xk k` is independent of that iterate. -/
theorem thm_equivalence_algo_3_comap {Ω W 𝒳 𝒴 𝒜 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [TopologicalSpace 𝒴] [MeasurableSpace 𝒴] [OpensMeasurableSpace 𝒴]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W]
    [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → 𝒳}
    {ℓ : 𝒴 → 𝒜 → ℝ} {gradℓ : 𝒴 → 𝒜 → 𝒜} {m : W → 𝒳 → 𝒜} {Dm : W → 𝒳 → (W →L[ℝ] 𝒜)}
    {U : 𝒳 → Set (ProbabilityMeasure 𝒴)} {QStar : W → 𝒳 → ProbabilityMeasure 𝒴}
    {B_ℓ B_g L_g B_m L_m : ℝ} {η : ℕ → ℝ} {w₀ : Ω → W} {Xk : ℕ → Ω → 𝒳} {k : ℕ}
    (hB : IsBoundedLoss ℓ B_ℓ) (hℓ : IsSmoothLoss ℓ gradℓ B_g L_g)
    (hm : IsSmoothDecisionMap m Dm B_m L_m)
    (hℓ_cont : ∀ a, Continuous (fun y ↦ ℓ y a))
    (hgradℓ_cont : ∀ a, Continuous (fun y ↦ gradℓ y a))
    (hX : Measurable X) (hXk_meas : Measurable (Xk k))
    (hXk_law : P.map (Xk k) = P.map X)
    (hwk_meas : Measurable (alg3Iterate gradℓ m Dm QStar η w₀ Xk k))
    (hindep : IndepFun (Xk k) (alg3Iterate gradℓ m Dm QStar η w₀ Xk k) P)
    (hU_ne : ∀ᵐ x ∂(P.map X), (U x).Nonempty)
    (hU_comp : ∀ᵐ x ∂(P.map X), IsCompact (U x))
    (hQ_mem : ∀ w, ∀ᵐ x ∂(P.map X), QStar w x ∈ U x)
    (hQ_uniq : ∀ w, ∀ᵐ x ∂(P.map X),
      IsMaxOn (fun Q : ProbabilityMeasure 𝒴 ↦ ∫ y, ℓ y (m w x) ∂(Q : Measure 𝒴))
        (U x) (QStar w x) ∧
      ∀ Q ∈ U x,
        IsMaxOn (fun Q : ProbabilityMeasure 𝒴 ↦ ∫ y, ℓ y (m w x) ∂(Q : Measure 𝒴))
          (U x) Q → Q = QStar w x)
    (hdro_meas : ∀ w, Measurable (fun x ↦ droLoss ℓ U x (m w x)))
    (hG_meas : StronglyMeasurable
      (Function.uncurry fun w x ↦ droCompGrad gradℓ m Dm w x (QStar w x))) :
    P[alg3Grad gradℓ m Dm QStar η w₀ Xk k |
        MeasurableSpace.comap (alg3Iterate gradℓ m Dm QStar η w₀ Xk k) inferInstance] =ᵐ[P]
        (fun ω ↦ gradient (droParametricExpectedLoss P X ℓ U m)
          (alg3Iterate gradℓ m Dm QStar η w₀ Xk k ω)) ∧
      P[fun ω ↦ ‖alg3Grad gradℓ m Dm QStar η w₀ Xk k ω‖ ^ 2 |
        MeasurableSpace.comap (alg3Iterate gradℓ m Dm QStar η w₀ Xk k) inferInstance] ≤ᵐ[P]
        fun _ ↦ (B_m * B_g) ^ 2 :=
  thm_equivalence_algo_3 hwk_meas.comap_le hB hℓ hm hℓ_cont hgradℓ_cont hX hXk_meas hXk_law
    hindep (Measurable.of_comap_le le_rfl) hU_ne hU_comp hQ_mem hQ_uniq hdro_meas hG_meas

end DroTraining

/-! ### Non-uniqueness sharpness and two-dimensional intended-domain witness -/

section Witnesses

/-- Sharpness of the unique-maximizer hypothesis for Danskin differentiation of `droLoss`: with
the smooth bounded loss `ℓ y a = Real.sin y * Real.sin a`, smooth decision map `m w () = w`, and
weakly compact ambiguity set `U () = {dirac (-π / 2), dirac (π / 2)}`, both Dirac masses maximize
the expected loss at `w = 0`, yet `w ↦ droLoss ℓ U () (m w ()) = |Real.sin w|` fails to be
differentiable at `w = 0`. -/
theorem dro_nonunique_maximizer_not_differentiable :
    let Q_neg : ProbabilityMeasure ℝ :=
      ⟨Measure.dirac (-(Real.pi / 2)), Measure.dirac.isProbabilityMeasure⟩
    let Q_pos : ProbabilityMeasure ℝ :=
      ⟨Measure.dirac (Real.pi / 2), Measure.dirac.isProbabilityMeasure⟩
    let U : Unit → Set (ProbabilityMeasure ℝ) := fun _ ↦ {Q_neg, Q_pos}
    let ℓ : ℝ → ℝ → ℝ := fun y a ↦ Real.sin y * Real.sin a
    let gradℓ : ℝ → ℝ → ℝ := fun y a ↦ Real.sin y * Real.cos a
    let m : ℝ → Unit → ℝ := fun w _ ↦ w
    let Dm : ℝ → Unit → (ℝ →L[ℝ] ℝ) := fun _ _ ↦ ContinuousLinearMap.id ℝ ℝ
    IsBoundedLoss ℓ 1 ∧ IsSmoothLoss ℓ gradℓ 1 1 ∧ IsSmoothDecisionMap m Dm 1 0 ∧
      (U ()).Nonempty ∧ IsCompact (U ()) ∧ Q_neg ≠ Q_pos ∧
      IsMaxOn (fun Q : ProbabilityMeasure ℝ ↦ ∫ y, ℓ y (m 0 ()) ∂(Q : Measure ℝ)) (U ()) Q_neg ∧
      IsMaxOn (fun Q : ProbabilityMeasure ℝ ↦ ∫ y, ℓ y (m 0 ()) ∂(Q : Measure ℝ)) (U ()) Q_pos ∧
      (∀ w : ℝ, droLoss ℓ U () (m w ()) = |Real.sin w|) ∧
      ¬ DifferentiableAt ℝ (fun w : ℝ ↦ droLoss ℓ U () (m w ())) 0 := by
  intro Q_neg Q_pos U ℓ gradℓ m Dm
  have hQneg_int : ∀ a : ℝ, ∫ y, ℓ y a ∂(Q_neg : Measure ℝ) = -Real.sin a := fun a ↦ by
    change ∫ y, Real.sin y * Real.sin a ∂(Measure.dirac (-(Real.pi / 2))) = -Real.sin a
    rw [integral_dirac, Real.sin_neg, Real.sin_pi_div_two]
    ring
  have hQpos_int : ∀ a : ℝ, ∫ y, ℓ y a ∂(Q_pos : Measure ℝ) = Real.sin a := fun a ↦ by
    change ∫ y, Real.sin y * Real.sin a ∂(Measure.dirac (Real.pi / 2)) = Real.sin a
    rw [integral_dirac, Real.sin_pi_div_two, one_mul]
  have hB : IsBoundedLoss ℓ 1 := by
    rw [isBoundedLoss_iff]
    refine ⟨zero_le_one, fun y a ↦ ?_⟩
    simp only [ℓ, abs_mul]
    calc |Real.sin y| * |Real.sin a| ≤ 1 * 1 :=
          mul_le_mul (Real.abs_sin_le_one y) (Real.abs_sin_le_one a) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hℓ : IsSmoothLoss ℓ gradℓ 1 1 := by
    rw [isSmoothLoss_iff]
    refine ⟨zero_le_one, zero_le_one, fun y a ↦ ?_, fun y a ↦ ?_, fun y a₁ a₂ ↦ ?_⟩
    · exact ((Real.hasDerivAt_sin a).const_mul (Real.sin y)).hasGradientAt
    · simp only [gradℓ, Real.norm_eq_abs, abs_mul]
      calc |Real.sin y| * |Real.cos a| ≤ 1 * 1 :=
            mul_le_mul (Real.abs_sin_le_one y) (Real.abs_cos_le_one a) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    · simp only [gradℓ, Real.norm_eq_abs, ← mul_sub, abs_mul, one_mul]
      calc |Real.sin y| * |Real.cos a₁ - Real.cos a₂|
          ≤ 1 * |a₁ - a₂| :=
            mul_le_mul (Real.abs_sin_le_one y) (Real.abs_cos_sub_cos_le a₁ a₂) (abs_nonneg _)
              zero_le_one
        _ = |a₁ - a₂| := one_mul _
  have hm : IsSmoothDecisionMap m Dm 1 0 := by
    rw [isSmoothDecisionMap_iff]
    refine ⟨zero_le_one, le_rfl, fun _ w ↦ hasFDerivAt_id w, fun _ _ ↦ by simp [Dm],
      fun _ _ _ ↦ by simp [Dm]⟩
  have hne : Q_neg ≠ Q_pos := by
    intro h
    have hval :=
      congrArg (fun Q : ProbabilityMeasure ℝ ↦ ∫ y, ℓ y (Real.pi / 2) ∂(Q : Measure ℝ)) h
    rw [hQneg_int, hQpos_int, Real.sin_pi_div_two] at hval
    norm_num at hval
  have hmax_neg : IsMaxOn (fun Q : ProbabilityMeasure ℝ ↦ ∫ y, ℓ y (m 0 ()) ∂(Q : Measure ℝ))
      (U ()) Q_neg := by
    intro Q hQ
    rcases hQ with rfl | rfl <;> simp [m, hQneg_int, hQpos_int]
  have hmax_pos : IsMaxOn (fun Q : ProbabilityMeasure ℝ ↦ ∫ y, ℓ y (m 0 ()) ∂(Q : Measure ℝ))
      (U ()) Q_pos := by
    intro Q hQ
    rcases hQ with rfl | rfl <;> simp [m, hQneg_int, hQpos_int]
  have hsup : ∀ w : ℝ, droLoss ℓ U () (m w ()) = |Real.sin w| := by
    intro w
    rw [droLoss_apply]
    simp only [m, U, Set.image_pair, hQneg_int, hQpos_int]
    rw [csSup_pair, max_comm, abs_eq_max_neg]
  refine ⟨hB, hℓ, hm, ⟨Q_neg, Set.mem_insert _ _⟩, isCompact_singleton.insert Q_neg, hne,
    hmax_neg, hmax_pos, hsup, ?_⟩
  intro hdiff
  have hdiff' : DifferentiableAt ℝ (fun w : ℝ ↦ |Real.sin w|) 0 := by
    simpa only [hsup] using hdiff
  let g : ℝ := deriv (fun w : ℝ ↦ |Real.sin w|) 0
  have hg : HasDerivAt (fun w : ℝ ↦ |Real.sin w|) g 0 := hdiff'.hasDerivAt
  have hslope : Tendsto (slope (fun w : ℝ ↦ |Real.sin w|) 0) (𝓝[≠] 0) (𝓝 g) :=
    hasDerivAt_iff_tendsto_slope.mp hg
  have hsin_slope : Tendsto (slope Real.sin 0) (𝓝[≠] 0) (𝓝 1) := by
    simpa [Real.cos_zero] using hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_sin 0)
  have hR : Tendsto (slope Real.sin 0) (𝓝[>] 0) (𝓝 g) := by
    refine (hslope.mono_left (nhdsWithin_mono 0 fun x hx ↦ ne_of_gt hx)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with t ht
    have hpos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
    simp [slope_def_field, abs_of_pos hpos]
  have hL : Tendsto (fun t ↦ -slope Real.sin 0 t) (𝓝[<] 0) (𝓝 g) := by
    refine (hslope.mono_left (nhdsWithin_mono 0 fun x hx ↦ ne_of_lt hx)).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr Real.pi_pos)] with t ht
    have hneg : Real.sin t < 0 := by
      have hpos : 0 < Real.sin (-t) := Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.2])
        (by linarith [ht.1])
      rw [Real.sin_neg] at hpos
      linarith
    simp [slope_def_field, abs_of_neg hneg, neg_div]
  have hg1 : (1 : ℝ) = g :=
    tendsto_nhds_unique (hsin_slope.mono_left (nhdsWithin_mono 0 fun x hx ↦ ne_of_gt hx)) hR
  have hgneg1 : (-1 : ℝ) = g :=
    tendsto_nhds_unique ((hsin_slope.mono_left (nhdsWithin_mono 0 fun x hx ↦ ne_of_lt hx)).neg) hL
  linarith

private lemma hasDerivAt_inv_one_add_sq_mul_sin_cos (y : ℝ) (a : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt
      (fun a' : EuclideanSpace ℝ (Fin 2) ↦
        (1 / 4 : ℝ) * (1 / (1 + y ^ 2)) * (Real.sin (a' 0) + Real.cos (a' 1)) -
          2 * y ^ 2 / (1 + y ^ 2))
      (((1 / 4 : ℝ) * (1 / (1 + y ^ 2))) •
        (Real.cos (a 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          (-Real.sin (a 1)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) a := by
  rw [Optimization.hasGradientAt_iff_hasFDerivAt_innerSL]
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hc0 : HasFDerivAt (fun a' : EuclideanSpace ℝ (Fin 2) ↦ a' 0) (innerSL ℝ e0) a := by
    have hfun : (fun a' : EuclideanSpace ℝ (Fin 2) ↦ a' 0) = fun a' ↦ innerSL ℝ e0 a' := by
      ext a'; simp [e0, innerSL_apply_apply, EuclideanSpace.inner_single_left]
    rw [hfun]; exact (innerSL ℝ e0).hasFDerivAt
  have hc1 : HasFDerivAt (fun a' : EuclideanSpace ℝ (Fin 2) ↦ a' 1) (innerSL ℝ e1) a := by
    have hfun : (fun a' : EuclideanSpace ℝ (Fin 2) ↦ a' 1) = fun a' ↦ innerSL ℝ e1 a' := by
      ext a'; simp [e1, innerSL_apply_apply, EuclideanSpace.inner_single_left]
    rw [hfun]; exact (innerSL ℝ e1).hasFDerivAt
  have hsin := ((Real.hasDerivAt_sin (a 0)).hasFDerivAt).comp a hc0
  have hcos := ((Real.hasDerivAt_cos (a 1)).hasFDerivAt).comp a hc1
  have htot := ((hsin.add hcos).const_mul ((1 / 4 : ℝ) * (1 / (1 + y ^ 2)))).sub_const
    (2 * y ^ 2 / (1 + y ^ 2))
  refine htot.congr_fderiv ?_
  ext v
  simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, innerSL_apply_apply,
    inner_smul_left, inner_add_left, smul_eq_mul, conj_trivial]
  ring

/-- Non-degenerate two-dimensional intended-domain witness instantiating `thm_equivalence_algo_3`:
on `W = 𝒜 = EuclideanSpace ℝ (Fin 2)`, `𝒳 = Bool`, `𝒴 = ℝ`, with product uniform observation law,
strictly separated two-point weakly compact ambiguity sets `U false = {δ₀, δ₁}` and
`U true = {δ₁, δ₂}`, smooth bounded coupled loss `ℓ`, and `x`-dependent linear decision map `m`,
every hypothesis of `thm_equivalence_algo_3` holds jointly and yields conditional unbiasedness
and the conditional second-moment bound for the DRO stochastic gradient. -/
theorem witness_thm_equivalence_algo_3_fin2 :
    let μ₀ : Measure Bool := (1 / 2 : ENNReal) • Measure.dirac false +
      (1 / 2 : ENNReal) • Measure.dirac true
    let P : Measure (Bool × Bool) := μ₀.prod μ₀
    let Q₀ : ProbabilityMeasure ℝ := ⟨Measure.dirac 0, Measure.dirac.isProbabilityMeasure⟩
    let Q₁ : ProbabilityMeasure ℝ := ⟨Measure.dirac 1, Measure.dirac.isProbabilityMeasure⟩
    let Q₂ : ProbabilityMeasure ℝ := ⟨Measure.dirac 2, Measure.dirac.isProbabilityMeasure⟩
    let U : Bool → Set (ProbabilityMeasure ℝ) := fun x ↦ if x then {Q₁, Q₂} else {Q₀, Q₁}
    let QStar : EuclideanSpace ℝ (Fin 2) → Bool → ProbabilityMeasure ℝ :=
      fun _ x ↦ if x then Q₁ else Q₀
    let ℓ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun y a ↦
      (1 / 4 : ℝ) * (1 / (1 + y ^ 2)) * (Real.sin (a 0) + Real.cos (a 1)) -
        2 * y ^ 2 / (1 + y ^ 2)
    let gradℓ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y a ↦
      ((1 / 4 : ℝ) * (1 / (1 + y ^ 2))) •
        (Real.cos (a 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          (-Real.sin (a 1)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    let m : EuclideanSpace ℝ (Fin 2) → Bool → EuclideanSpace ℝ (Fin 2) :=
      fun w x ↦ (if x then (1 : ℝ) else (1 / 2 : ℝ)) • w
    let Dm : EuclideanSpace ℝ (Fin 2) → Bool →
        (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
      fun _ x ↦ (if x then (1 : ℝ) else (1 / 2 : ℝ)) •
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let w₀ : Bool × Bool → EuclideanSpace ℝ (Fin 2) := fun ω ↦
      if ω.1 then EuclideanSpace.single 0 1 else EuclideanSpace.single 1 1
    let X : Bool × Bool → Bool := Prod.fst
    let Xk : ℕ → Bool × Bool → Bool := fun _ ω ↦ ω.2
    IsProbabilityMeasure P ∧
      P[alg3Grad gradℓ m Dm QStar (fun _ ↦ 1) w₀ Xk 0 |
          (inferInstance : MeasurableSpace Bool).comap Prod.fst] =ᵐ[P]
        (fun ω ↦ gradient (droParametricExpectedLoss P X ℓ U m)
          (alg3Iterate gradℓ m Dm QStar (fun _ ↦ 1) w₀ Xk 0 ω)) ∧
      P[fun ω ↦ ‖alg3Grad gradℓ m Dm QStar (fun _ ↦ 1) w₀ Xk 0 ω‖ ^ 2 |
          (inferInstance : MeasurableSpace Bool).comap Prod.fst] ≤ᵐ[P]
        fun _ ↦ (1 * 1 : ℝ) ^ 2 := by
  intro μ₀ P Q₀ Q₁ Q₂ U QStar ℓ gradℓ m Dm w₀ X Xk
  have hμ₀_prob : IsProbabilityMeasure μ₀ := ⟨by simp [μ₀, ENNReal.inv_two_add_inv_two]⟩
  have hP_prob : IsProbabilityMeasure P := inferInstance
  refine ⟨hP_prob, ?_⟩
  have hinv : ∀ y : ℝ, 1 / (1 + y ^ 2) ≤ 1 := fun y ↦ by
    rw [div_le_one (by positivity)]; linarith [sq_nonneg y]
  have he0 : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
  have he1 : ‖EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 1
  have hS_bd : ∀ a : EuclideanSpace ℝ (Fin 2), |Real.sin (a 0) + Real.cos (a 1)| ≤ 2 := fun a ↦
    (abs_add_le _ _).trans (by linarith [Real.abs_sin_le_one (a 0), Real.abs_cos_le_one (a 1)])
  have hB : IsBoundedLoss ℓ 3 := by
    rw [isBoundedLoss_iff]
    refine ⟨by norm_num, fun y a ↦ ?_⟩
    have hfrac : y ^ 2 / (1 + y ^ 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have h1 : |(1 / 4 : ℝ) * (1 / (1 + y ^ 2)) * (Real.sin (a 0) + Real.cos (a 1))| ≤ 1 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      calc (1 / 4 : ℝ) * (1 / (1 + y ^ 2)) * |Real.sin (a 0) + Real.cos (a 1)|
          ≤ (1 / 4 : ℝ) * 1 * 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hinv y) (by norm_num)) (hS_bd a) (abs_nonneg _)
              (by norm_num)
        _ ≤ 1 := by norm_num
    have h2 : |2 * y ^ 2 / (1 + y ^ 2)| ≤ 2 := by
      rw [abs_of_nonneg (by positivity), mul_div_assoc]; linarith
    exact (abs_sub _ _).trans (by linarith)
  have hℓ : IsSmoothLoss ℓ gradℓ 1 1 := by
    rw [isSmoothLoss_iff]
    refine ⟨zero_le_one, zero_le_one, fun y a ↦ hasDerivAt_inv_one_add_sq_mul_sin_cos y a,
      fun y a ↦ ?_, fun y a₁ a₂ ↦ ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have hvec : ‖Real.cos (a 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          (-Real.sin (a 1)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ ≤ 2 := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, he0, he1, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_neg]
        linarith [Real.abs_cos_le_one (a 0), Real.abs_sin_le_one (a 1)]
      calc (1 / 4 : ℝ) * (1 / (1 + y ^ 2)) *
            ‖Real.cos (a 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
              (-Real.sin (a 1)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖
          ≤ (1 / 4 : ℝ) * 1 * 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hinv y) (by norm_num)) hvec (norm_nonneg _)
              (by norm_num)
        _ ≤ 1 := by norm_num
    · have hsplit : gradℓ y a₁ - gradℓ y a₂ = ((1 / 4 : ℝ) * (1 / (1 + y ^ 2))) •
          ((Real.cos (a₁ 0) - Real.cos (a₂ 0)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
            (Real.sin (a₂ 1) - Real.sin (a₁ 1)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
        simp only [gradℓ, ← smul_sub, sub_smul, neg_smul]; congr 1; abel
      rw [hsplit, norm_smul, Real.norm_of_nonneg (by positivity), one_mul]
      have hcos : |Real.cos (a₁ 0) - Real.cos (a₂ 0)| ≤ ‖a₁ - a₂‖ :=
        (Real.abs_cos_sub_cos_le (a₁ 0) (a₂ 0)).trans
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (a₁ - a₂) 0)
      have hsin : |Real.sin (a₂ 1) - Real.sin (a₁ 1)| ≤ ‖a₁ - a₂‖ := by
        rw [abs_sub_comm]
        exact (Real.abs_sin_sub_sin_le (a₁ 1) (a₂ 1)).trans
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (a₁ - a₂) 1)
      have hvec : ‖(Real.cos (a₁ 0) - Real.cos (a₂ 0)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          (Real.sin (a₂ 1) - Real.sin (a₁ 1)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ ≤
          2 * ‖a₁ - a₂‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, he0, he1, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
        linarith
      calc (1 / 4 : ℝ) * (1 / (1 + y ^ 2)) *
            ‖(Real.cos (a₁ 0) - Real.cos (a₂ 0)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
              (Real.sin (a₂ 1) - Real.sin (a₁ 1)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖
          ≤ (1 / 4 : ℝ) * 1 * (2 * ‖a₁ - a₂‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hinv y) (by norm_num)) hvec (norm_nonneg _)
              (by norm_num)
        _ ≤ ‖a₁ - a₂‖ := by nlinarith [norm_nonneg (a₁ - a₂)]
  have hm : IsSmoothDecisionMap m Dm 1 0 := by
    rw [isSmoothDecisionMap_iff]
    refine ⟨zero_le_one, le_rfl, fun x w ↦ ?_, fun x _ ↦ ?_, fun _ _ _ ↦ by simp [Dm]⟩
    · exact (hasFDerivAt_id w).const_smul (if x then (1 : ℝ) else (1 / 2 : ℝ))
    · cases x
      · simp only [Dm, Bool.false_eq_true, ↓reduceIte, norm_smul,
          Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (by norm_num)).trans
          (by norm_num)
      · simp [Dm]
  have hden_cont : Continuous (fun y : ℝ ↦ 1 + y ^ 2) := by fun_prop
  have hinv_cont : Continuous (fun y : ℝ ↦ (1 : ℝ) / (1 + y ^ 2)) :=
    continuous_const.div hden_cont fun y ↦ by positivity
  have hℓ_cont : ∀ a, Continuous (fun y : ℝ ↦ ℓ y a) := fun a ↦
    ((continuous_const.mul hinv_cont).mul continuous_const).sub
      ((continuous_const.mul (continuous_id.pow 2)).div hden_cont fun y ↦ by positivity)
  have hgradℓ_cont : ∀ a, Continuous (fun y : ℝ ↦ gradℓ y a) := fun a ↦
    (continuous_const.mul hinv_cont).smul continuous_const
  have hQ0_int : ∀ a, ∫ y, ℓ y a ∂(Q₀ : Measure ℝ) =
      (1 / 4 : ℝ) * (Real.sin (a 0) + Real.cos (a 1)) := fun a ↦ by
    change ∫ y, ℓ y a ∂(Measure.dirac 0) = _; rw [integral_dirac]; simp [ℓ]
  have hQ1_int : ∀ a, ∫ y, ℓ y a ∂(Q₁ : Measure ℝ) =
      (1 / 8 : ℝ) * (Real.sin (a 0) + Real.cos (a 1)) - 1 := fun a ↦ by
    change ∫ y, ℓ y a ∂(Measure.dirac 1) = _; rw [integral_dirac]; simp only [ℓ]; ring
  have hQ2_int : ∀ a, ∫ y, ℓ y a ∂(Q₂ : Measure ℝ) =
      (1 / 20 : ℝ) * (Real.sin (a 0) + Real.cos (a 1)) - 8 / 5 := fun a ↦ by
    change ∫ y, ℓ y a ∂(Measure.dirac 2) = _; rw [integral_dirac]; simp only [ℓ]; ring
  have h01 : ∀ a, ∫ y, ℓ y a ∂(Q₁ : Measure ℝ) < ∫ y, ℓ y a ∂(Q₀ : Measure ℝ) := fun a ↦ by
    rw [hQ0_int, hQ1_int]; linarith [(abs_le.mp (hS_bd a)).1, (abs_le.mp (hS_bd a)).2]
  have h12 : ∀ a, ∫ y, ℓ y a ∂(Q₂ : Measure ℝ) < ∫ y, ℓ y a ∂(Q₁ : Measure ℝ) := fun a ↦ by
    rw [hQ1_int, hQ2_int]; linarith [(abs_le.mp (hS_bd a)).1, (abs_le.mp (hS_bd a)).2]
  have hXk_law : P.map (Xk 0) = P.map X := by
    change (μ₀.prod μ₀).map Prod.snd = (μ₀.prod μ₀).map Prod.fst
    rw [Measure.map_snd_prod, Measure.map_fst_prod]
  let _ : MeasurableSpace (EuclideanSpace ℝ (Fin 2)) := borel (EuclideanSpace ℝ (Fin 2))
  have _ : BorelSpace (EuclideanSpace ℝ (Fin 2)) := ⟨rfl⟩
  have hindep : Indep ((inferInstance : MeasurableSpace Bool).comap (Xk 0))
      ((inferInstance : MeasurableSpace Bool).comap Prod.fst) P := by
    rw [Indep_iff]
    rintro s₁ s₂ ⟨t₁, _, rfl⟩ ⟨t₂, _, rfl⟩
    have h1 : Xk 0 ⁻¹' t₁ = Set.univ ×ˢ t₁ := by ext ⟨a, b⟩; simp [Xk]
    have h2 : (Prod.fst : Bool × Bool → Bool) ⁻¹' t₂ = t₂ ×ˢ Set.univ := by ext ⟨a, b⟩; simp
    have h12 : (Xk 0 ⁻¹' t₁) ∩ (Prod.fst ⁻¹' t₂) = t₂ ×ˢ t₁ := by ext ⟨a, b⟩; simp [Xk, and_comm]
    rw [h12, h1, h2]
    simp only [P, Measure.prod_prod, measure_univ, one_mul, mul_comm]
  have hwk_meas : Measurable[(inferInstance : MeasurableSpace Bool).comap Prod.fst]
      (alg3Iterate gradℓ m Dm QStar (fun _ ↦ 1) w₀ Xk 0) := by
    rw [alg3Iterate_zero]
    let f : Bool → EuclideanSpace ℝ (Fin 2) :=
      fun b ↦ if b then EuclideanSpace.single 0 1 else EuclideanSpace.single 1 1
    exact (measurable_of_countable f).comp (Measurable.of_comap_le le_rfl)
  have hG_meas : StronglyMeasurable
      (Function.uncurry fun w x ↦ droCompGrad gradℓ m Dm w x (QStar w x)) := by
    have hcont : Continuous
        (Function.uncurry fun w x ↦ droCompGrad gradℓ m Dm w x (QStar w x)) := by
      rw [continuous_prod_of_discrete_right]
      intro x
      have hlip : LipschitzWith 1 (fun w ↦ droCompGrad gradℓ m Dm w x (QStar w x)) := by
        refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
        rw [dist_eq_norm, dist_eq_norm, droCompGrad_apply, droCompGrad_apply]
        have hq : QStar w₁ x = QStar w₂ x := rfl
        rw [hq]
        have hint : ∀ w, Integrable (fun y ↦ compGrad gradℓ m Dm w x y)
            (QStar w₂ x : Measure ℝ) := fun w ↦ by
          have hc : Continuous (fun y ↦ compGrad gradℓ m Dm w x y) := by
            have heq : (fun y ↦ compGrad gradℓ m Dm w x y) =
                fun y ↦ (Dm w x).adjoint (gradℓ y (m w x)) := funext fun y ↦ compGrad_apply ..
            rw [heq]; exact (Dm w x).adjoint.continuous.comp (hgradℓ_cont (m w x))
          exact Integrable.of_bound hc.stronglyMeasurable.aestronglyMeasurable (1 * 1)
            (Filter.Eventually.of_forall fun y ↦ norm_compGrad_le hℓ hm w x y)
        rw [← integral_sub (hint w₁) (hint w₂)]
        have hle := norm_integral_le_of_norm_le (μ := (QStar w₂ x : Measure ℝ))
          (integrable_const (smoothCompLip 1 1 1 0 * ‖w₁ - w₂‖))
          (Filter.Eventually.of_forall fun y ↦ norm_compGrad_sub_le hℓ hm x y w₁ w₂)
        have hbd : ‖∫ y, (compGrad gradℓ m Dm w₁ x y - compGrad gradℓ m Dm w₂ x y)
            ∂(QStar w₂ x : Measure ℝ)‖ ≤ smoothCompLip 1 1 1 0 * ‖w₁ - w₂‖ := by
          simpa [MeasureTheory.integral_const, Measure.real] using hle
        simpa [smoothCompLip_def] using hbd
      exact hlip.continuous
    exact hcont.stronglyMeasurable
  exact thm_equivalence_algo_3 (P := P) (X := X) (ℓ := ℓ) (gradℓ := gradℓ) (m := m) (Dm := Dm)
    (U := U) (QStar := QStar) (η := fun _ ↦ 1) (w₀ := w₀) (Xk := Xk) (k := 0)
    measurable_fst.comap_le hB hℓ hm hℓ_cont hgradℓ_cont measurable_fst measurable_snd hXk_law
    hindep hwk_meas
    (Filter.Eventually.of_forall fun x ↦ by cases x <;> exact ⟨_, Set.mem_insert _ _⟩)
    (Filter.Eventually.of_forall fun x ↦ by cases x <;> exact isCompact_singleton.insert _)
    (fun _ ↦ Filter.Eventually.of_forall fun x ↦ by cases x <;> exact Set.mem_insert _ _)
    (fun _ ↦ Filter.Eventually.of_forall fun x ↦ by
      cases x
      · refine ⟨fun Q hQ ↦ ?_, fun Q hQ hQm ↦ ?_⟩
        · rcases hQ with rfl | rfl
          · exact le_rfl
          · exact (h01 _).le
        · rcases hQ with rfl | rfl
          · rfl
          · exact absurd (hQm (Set.mem_insert _ _)) (not_le.mpr (h01 _))
      · refine ⟨fun Q hQ ↦ ?_, fun Q hQ hQm ↦ ?_⟩
        · rcases hQ with rfl | rfl
          · exact le_rfl
          · exact (h12 _).le
        · rcases hQ with rfl | rfl
          · rfl
          · exact absurd (hQm (Set.mem_insert _ _)) (not_le.mpr (h12 _)))
    (fun _ ↦ measurable_of_countable _) hG_meas

end Witnesses

end Papers.arxiv_2306_04174

end
end
