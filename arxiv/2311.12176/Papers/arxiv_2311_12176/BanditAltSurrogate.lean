module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng-Che Chang, Matthieu R. Bloch, "Covert
   Online Decision Making: From Sequential Hypothesis Testing to Stochastic Bandits",
   arXiv:2311.12176 (v1), https://arxiv.org/abs/2311.12176. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12176.BanditDivergenceTools

import Mathlib.Algebra.Order.Chebyshev

/-!
# Empirical Bandits and Everywhere-Continuous GLR Surrogate

Formalizes the empirical Gaussian bandit estimator, tie-broken best-arm decision rule, and
everywhere-continuous concave GLR surrogate of Chang–Bloch (`arXiv:2311.12176v1`, Section 8.1 and
Appendix D) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2311.12176».empPulls`, `Papers.«arxiv-2311.12176».empActivePulls`,
  `Papers.«arxiv-2311.12176».empMean`, `Papers.«arxiv-2311.12176».empBandit`,
  `Papers.«arxiv-2311.12176».empBestArm`: empirical pull counts, empirical Gaussian bandit, and
  canonical best-arm selector `(918)–(927)`, `(946)`, `(990)`.
* `Papers.«arxiv-2311.12176».contAltValue`: everywhere-continuous concave GLR statistic
  coinciding with `gaussianAltValue` on `UniqueBestArm` `(933)`, `(1607)`.
* `Papers.«arxiv-2311.12176».contAltValue_empBandit_le_sum_sq`: quadratic Cauchy–Schwarz bound on
  the empirical GLR statistic.
-/

public section

open Filter Finset Function InformationTheory MeasurableSpace MeasureTheory Preorder
  ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_12176

section EmpiricalBanditAndBestArm

/-- Borel measurable structure on `GaussianBandit K` induced by `GaussianBandit.mean`. -/
instance instMeasurableSpaceGaussianBandit {K : ℕ} : MeasurableSpace (GaussianBandit K) :=
  MeasurableSpace.comap GaussianBandit.mean inferInstance

instance instBorelSpaceGaussianBandit {K : ℕ} : BorelSpace (GaussianBandit K) :=
  ⟨by
    have hb : (inferInstance : MeasurableSpace (Fin (K + 1) → ℝ)) = borel _ :=
      BorelSpace.measurable_eq
    change MeasurableSpace.comap GaussianBandit.mean _ = borel (GaussianBandit K)
    rw [hb, borel_comap]⟩

lemma measurable_to_gaussianBandit_iff {K : ℕ} {α : Type*} [MeasurableSpace α]
    {f : α → GaussianBandit K} :
    Measurable f ↔ ∀ x : Fin (K + 1), Measurable fun a ↦ (f a).mean x := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap f (MeasurableSpace.comap GaussianBandit.mean _) ≤ _ ↔ _
  rw [MeasurableSpace.comap_comp, ← measurable_iff_comap_le, measurable_pi_iff]; rfl

/-- History pull count `T_x(r + 1)` on an Alice prefix `h : Iic r → Fin (K + 1) × ℝ` (`(922)`). -/
def empPulls {K : ℕ} (x : Fin (K + 1)) (r : ℕ) (h : Iic r → Fin (K + 1) × ℝ) : ℕ :=
  ∑ i : Iic r, if (h i).1 = x then 1 else 0
lemma empPulls_def {K : ℕ} (x : Fin (K + 1)) (r : ℕ) (h : Iic r → Fin (K + 1) × ℝ) :
    empPulls x r h = ∑ i : Iic r, if (h i).1 = x then 1 else 0 := by rfl

/-- History active-arm pull count `T_{𝒳 \ {0}}(r + 1)` on `h` (`(946)`). -/
def empActivePulls {K : ℕ} (r : ℕ) (h : Iic r → Fin (K + 1) × ℝ) : ℕ :=
  ∑ i : Iic r, if (h i).1 ≠ 0 then 1 else 0
lemma empActivePulls_def {K : ℕ} (r : ℕ) (h : Iic r → Fin (K + 1) × ℝ) :
    empActivePulls r h = ∑ i : Iic r, if (h i).1 ≠ 0 then 1 else 0 := by rfl

/-- Empirical mean `μ(ν̂_x(r + 1))` of arm `x` on history `h`, fixing arm `0` at `0` and
defaulting unpulled arms to `0` (`(918)`). -/
noncomputable def empMean {K : ℕ} (x : Fin (K + 1)) (r : ℕ)
    (h : Iic r → Fin (K + 1) × ℝ) : ℝ :=
  if x = 0 then 0 else if empPulls x r h = 0 then 0
  else (∑ i : Iic r, if (h i).1 = x then (h i).2 else 0) / (empPulls x r h : ℝ)
lemma empMean_def {K : ℕ} (x : Fin (K + 1)) (r : ℕ) (h : Iic r → Fin (K + 1) × ℝ) :
    empMean x r h = if x = 0 then 0 else if empPulls x r h = 0 then 0
      else (∑ i : Iic r, if (h i).1 = x then (h i).2 else 0) / (empPulls x r h : ℝ) := by rfl
@[simp] lemma empMean_zero {K : ℕ} (r : ℕ) (h : Iic r → Fin (K + 1) × ℝ) :
    empMean 0 r h = 0 := by simp [empMean_def]

/-- Empirical unit-variance Gaussian bandit `𝒱̂(r + 1)` constructed from history `h` (`(926)`). -/
noncomputable def empBandit {K : ℕ} (r : ℕ) (h : Iic r → Fin (K + 1) × ℝ) : GaussianBandit K :=
  ⟨fun x ↦ empMean x r h, empMean_zero r h⟩
lemma empBandit_def {K : ℕ} (r : ℕ) (h : Iic r → Fin (K + 1) × ℝ) :
    empBandit r h = ⟨fun x ↦ empMean x r h, empMean_zero r h⟩ := by rfl
@[simp] lemma empBandit_mean {K : ℕ} (r : ℕ) (h : Iic r → Fin (K + 1) × ℝ) (x : Fin (K + 1)) :
    (empBandit r h).mean x = empMean x r h := by rfl

lemma empPulls_aliceHist {K : ℕ} {𝒵 : Type*} (x : Fin (K + 1)) (r : ℕ)
    (ω : ℕ → StepCoord K ℝ 𝒵) : empPulls x r (aliceHist r ω) = armCount x (r + 1) ω := by
  rw [empPulls_def, armCount_def, show Finset.range (r + 1) = Finset.Iic r by ext i; simp]
  exact Finset.sum_coe_sort (Finset.Iic r) (fun i ↦ if (ω i).1 = x then 1 else 0)

lemma empActivePulls_aliceHist {K : ℕ} {𝒵 : Type*} (r : ℕ) (ω : ℕ → StepCoord K ℝ 𝒵) :
    empActivePulls r (aliceHist r ω) = activePulls (r + 1) ω := by
  rw [empActivePulls_def, activePulls_def,
    show Finset.range (r + 1) = Finset.Iic r by ext i; simp]
  exact Finset.sum_coe_sort (Finset.Iic r) (fun i ↦ if (ω i).1 ≠ 0 then 1 else 0)

lemma sum_empPulls_erase_zero {K : ℕ} (r : ℕ) (h : Iic r → Fin (K + 1) × ℝ) :
    ∑ x ∈ Finset.univ.erase 0, empPulls x r h = empActivePulls r h := by
  simp_rw [empPulls_def, empActivePulls_def]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : (h i).1 = 0
  · simp [hi]
  · rw [Finset.sum_eq_single (h i).1 (fun x _ hx ↦ by simp [Ne.symm hx])
      fun hm ↦ absurd (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩) hm]; simp [hi]

@[fun_prop] lemma measurable_empPulls {K : ℕ} (x : Fin (K + 1)) (r : ℕ) :
    Measurable (empPulls x r) := by
  rw [show empPulls x r = fun h ↦ ∑ i : Iic r, if (h i).1 = x then 1 else 0 from
    funext (empPulls_def x r)]
  exact Finset.measurable_sum Finset.univ fun i _ ↦ Measurable.ite
    ((measurable_fst.comp (measurable_pi_apply i)) (measurableSet_singleton x))
    measurable_const measurable_const

@[fun_prop] lemma measurable_empActivePulls {K : ℕ} (r : ℕ) :
    Measurable (empActivePulls (K := K) r) := by
  rw [show empActivePulls (K := K) r = fun h ↦ ∑ i : Iic r, if (h i).1 ≠ 0 then 1 else 0 from
    funext (empActivePulls_def r)]
  exact Finset.measurable_sum Finset.univ fun i _ ↦ Measurable.ite
    ((measurable_fst.comp (measurable_pi_apply i)) (measurableSet_singleton 0).compl)
    measurable_const measurable_const

@[fun_prop] lemma measurable_empMean {K : ℕ} (x : Fin (K + 1)) (r : ℕ) :
    Measurable (empMean x r) := by
  by_cases hx : x = 0
  · subst hx; rw [funext (empMean_zero r)]; exact measurable_const
  · rw [show empMean x r = fun h ↦ if empPulls x r h = 0 then 0 else
        (∑ i : Iic r, if (h i).1 = x then (h i).2 else 0) / (empPulls x r h : ℝ) from
      funext fun h ↦ by simp [empMean_def, hx]]
    refine Measurable.ite ((measurable_empPulls x r) (measurableSet_singleton 0)) measurable_const
      (Measurable.div (Finset.measurable_sum Finset.univ fun i _ ↦ Measurable.ite
        ((measurable_fst.comp (measurable_pi_apply i)) (measurableSet_singleton x))
        (measurable_snd.comp (measurable_pi_apply i)) measurable_const)
      ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_empPulls x r)))

@[fun_prop] lemma measurable_empBandit {K : ℕ} (r : ℕ) : Measurable (empBandit (K := K) r) :=
  measurable_to_gaussianBandit_iff.mpr fun x ↦ measurable_empMean x r

/-- Nonemptiness of the filtered finite set of optimal arms of `V'`. -/
lemma bestArmFinset_nonempty {K : ℕ} (V' : GaussianBandit K) :
    (Finset.univ.filter fun x : Fin (K + 1) ↦
      ∀ y : Fin (K + 1), V'.mean y ≤ V'.mean x).Nonempty :=
  let ⟨x, hx⟩ := bestArmSet_nonempty V'; ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩

/-- Canonical tie-broken optimal arm `x*(𝒱')` selecting the smallest index in `bestArmSet V'`
(`(990)`). -/
noncomputable def empBestArm {K : ℕ} (V' : GaussianBandit K) : Fin (K + 1) :=
  (Finset.univ.filter fun x : Fin (K + 1) ↦
    ∀ y : Fin (K + 1), V'.mean y ≤ V'.mean x).min' (bestArmFinset_nonempty V')
lemma empBestArm_def {K : ℕ} (V' : GaussianBandit K) :
    empBestArm V' = (Finset.univ.filter fun x : Fin (K + 1) ↦
      ∀ y : Fin (K + 1), V'.mean y ≤ V'.mean x).min' (bestArmFinset_nonempty V') := by rfl
lemma empBestArm_mem_bestArmSet {K : ℕ} (V' : GaussianBandit K) :
    empBestArm V' ∈ bestArmSet V' :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (bestArmFinset_nonempty V'))).2
lemma empBestArm_eq_of_uniqueBestArm {K : ℕ} {V' : GaussianBandit K} {x₁ : Fin (K + 1)}
    (hbest : UniqueBestArm V' x₁) : empBestArm V' = x₁ := by
  have hmem := empBestArm_mem_bestArmSet V'
  rwa [bestArmSet_eq_singleton_of_uniqueBestArm hbest, Set.mem_singleton_iff] at hmem

@[fun_prop] lemma measurable_empBestArm {K : ℕ} : Measurable (empBestArm (K := K)) := by
  refine measurable_to_countable' fun x ↦ ?_
  have hset : empBestArm ⁻¹' {x} =
      (⋂ y : Fin (K + 1), {V' : GaussianBandit K | V'.mean y ≤ V'.mean x}) ∩
        ⋂ z ∈ Finset.univ.filter (· < x),
          ⋃ y : Fin (K + 1), {V' : GaussianBandit K | V'.mean z < V'.mean y} := by
    ext V'
    simp only [Set.mem_preimage, Set.mem_singleton_iff, empBestArm_def, Finset.min'_eq_iff,
      Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hx, hm⟩ ↦ ⟨hx, fun z hz ↦ by by_contra! h; exact not_le_of_gt hz (hm z h)⟩,
      fun ⟨hx, hl⟩ ↦ ⟨hx, fun z hz ↦ by
        by_contra! h; obtain ⟨y, hy⟩ := hl z h; exact not_lt_of_ge (hz y) hy⟩⟩
  rw [hset]
  exact (MeasurableSet.iInter fun y ↦ (isClosed_le (continuous_gaussianBandit_mean_apply y)
    (continuous_gaussianBandit_mean_apply x)).measurableSet).inter
    (Finset.measurableSet_biInter _ fun z _ ↦ MeasurableSet.iUnion fun y ↦
      (isOpen_lt (continuous_gaussianBandit_mean_apply z)
        (continuous_gaussianBandit_mean_apply y)).measurableSet)

lemma measurable_empBestArm_empBandit {K : ℕ} (r : ℕ) :
    Measurable fun h : Iic r → Fin (K + 1) × ℝ ↦ empBestArm (empBandit r h) :=
  measurable_empBestArm.comp (measurable_empBandit r)

end EmpiricalBanditAndBestArm

section ContinuousAltSurrogate

/-- Candidate best-arm branch value for the continuous GLR surrogate at candidate arm `x₁`. -/
noncomputable def altValAtReal {K : ℕ} (V' : GaussianBandit K)
    (w : Fin (K + 1) → ℝ) (x₁ : Fin (K + 1)) : ℝ :=
  if x₁ = 0 then
    if hne : (Finset.univ.erase (0 : Fin (K + 1))).Nonempty then
      (Finset.univ.erase 0).inf' hne fun x ↦ max 0 (w x) * (max 0 (-V'.mean x)) ^ 2 / 2
    else 0
  else
    let t₀ := max 0 (w x₁) * (max 0 (V'.mean x₁)) ^ 2 / 2
    if hne : ((Finset.univ.erase (0 : Fin (K + 1))).erase x₁).Nonempty then
      min t₀ (((Finset.univ.erase 0).erase x₁).inf' hne fun x ↦
        ((max 0 (w x₁) * max 0 (w x)) / (max 0 (w x₁) + max 0 (w x))) *
          (max 0 (V'.mean x₁ - V'.mean x)) ^ 2 / 2)
    else t₀

lemma altValAtReal_def {K : ℕ} (V' : GaussianBandit K)
    (w : Fin (K + 1) → ℝ) (x₁ : Fin (K + 1)) :
    altValAtReal V' w x₁ =
      if x₁ = 0 then
        if hne : (Finset.univ.erase (0 : Fin (K + 1))).Nonempty then
          (Finset.univ.erase 0).inf' hne fun x ↦ max 0 (w x) * (max 0 (-V'.mean x)) ^ 2 / 2
        else 0
      else
        let t₀ := max 0 (w x₁) * (max 0 (V'.mean x₁)) ^ 2 / 2
        if hne : ((Finset.univ.erase (0 : Fin (K + 1))).erase x₁).Nonempty then
          min t₀ (((Finset.univ.erase 0).erase x₁).inf' hne fun x ↦
            ((max 0 (w x₁) * max 0 (w x)) / (max 0 (w x₁) + max 0 (w x))) *
              (max 0 (V'.mean x₁ - V'.mean x)) ^ 2 / 2)
        else t₀ := by rfl

private lemma altValAtReal_nonneg {K : ℕ} (V' : GaussianBandit K)
    (w : Fin (K + 1) → ℝ) (x₁ : Fin (K + 1)) : 0 ≤ altValAtReal V' w x₁ := by
  rw [altValAtReal_def]; split_ifs
  · exact (Finset.le_inf'_iff _ _).mpr fun x _ ↦ by positivity
  · exact le_rfl
  · exact le_min (by positivity) ((Finset.le_inf'_iff _ _).mpr fun x _ ↦ by positivity)
  · positivity

private lemma altValAtReal_eq_zero_of_not_uniqueBestArm {K : ℕ} {V' : GaussianBandit K}
    (w : Fin (K + 1) → ℝ) {x₁ : Fin (K + 1)} (hnot : ¬ UniqueBestArm V' x₁) :
    altValAtReal V' w x₁ = 0 := by
  rw [UniqueBestArm_def] at hnot; push Not at hnot; obtain ⟨y, hy_ne, hy_ge⟩ := hnot
  refine le_antisymm ?_ (altValAtReal_nonneg V' w x₁); rw [altValAtReal_def]
  by_cases hx₁ : x₁ = 0
  · subst hx₁; have hm : y ∈ Finset.univ.erase (0 : Fin (K + 1)) :=
      Finset.mem_erase.mpr ⟨hy_ne, Finset.mem_univ y⟩
    have hne : (Finset.univ.erase (0 : Fin (K + 1))).Nonempty := ⟨y, hm⟩
    simp only [↓reduceIte, hne, ↓reduceDIte]
    exact (Finset.inf'_le _ hm).trans_eq
      (by simp [max_eq_left (by linarith [V'.mean_zero] : -V'.mean y ≤ 0)])
  · simp only [hx₁, ↓reduceIte]
    rcases eq_or_ne y 0 with rfl | hy0
    · have ht0 : max 0 (w x₁) * (max 0 (V'.mean x₁)) ^ 2 / 2 = 0 := by
        simp [max_eq_left (by linarith [V'.mean_zero] : V'.mean x₁ ≤ 0)]
      split_ifs <;> [exact (min_le_left _ _).trans_eq ht0; exact ht0.le]
    · have hm : y ∈ (Finset.univ.erase (0 : Fin (K + 1))).erase x₁ :=
        Finset.mem_erase.mpr ⟨hy_ne, Finset.mem_erase.mpr ⟨hy0, Finset.mem_univ y⟩⟩
      have hne1 : ((Finset.univ.erase (0 : Fin (K + 1))).erase x₁).Nonempty := ⟨y, hm⟩
      simp only [hne1, ↓reduceDIte]
      exact (min_le_right _ _).trans ((Finset.inf'_le _ hm).trans_eq
        (by simp [max_eq_left (by linarith : V'.mean x₁ - V'.mean y ≤ 0)]))

/-- Real-weight extension of the continuous GLR statistic `contAltValue`. -/
noncomputable def contAltValueReal {K : ℕ} (V' : GaussianBandit K) (w : Fin (K + 1) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (altValAtReal V' w)
lemma contAltValueReal_def {K : ℕ} (V' : GaussianBandit K) (w : Fin (K + 1) → ℝ) :
    contAltValueReal V' w = Finset.univ.sup' Finset.univ_nonempty (altValAtReal V' w) := by rfl

/-- Everywhere-continuous GLR statistic `(V', w) ↦ contAltValue V' w` on `GaussianBandit K` and
`w : Fin (K + 1) → ℝ≥0`, coinciding with `gaussianAltValue` whenever `V'` has a unique best arm
and vanishing on bandits with tied optimal arms (`(933)`, `(1607)`). -/
noncomputable def contAltValue {K : ℕ} (V' : GaussianBandit K) (w : Fin (K + 1) → ℝ≥0) : ℝ :=
  contAltValueReal V' fun x ↦ (w x : ℝ)
lemma contAltValue_def {K : ℕ} (V' : GaussianBandit K) (w : Fin (K + 1) → ℝ≥0) :
    contAltValue V' w = contAltValueReal V' fun x ↦ (w x : ℝ) := by rfl
lemma contAltValueReal_nonneg {K : ℕ} (V' : GaussianBandit K) (w : Fin (K + 1) → ℝ) :
    0 ≤ contAltValueReal V' w :=
  (altValAtReal_nonneg V' w 0).trans (Finset.le_sup' _ (Finset.mem_univ (0 : Fin (K + 1))))
lemma contAltValue_nonneg {K : ℕ} (V' : GaussianBandit K) (w : Fin (K + 1) → ℝ≥0) :
    0 ≤ contAltValue V' w := contAltValueReal_nonneg V' _

theorem contAltValueReal_eq_zero_of_not_uniqueBestArm {K : ℕ} {V' : GaussianBandit K}
    (hnot : ¬ ∃ x₁ : Fin (K + 1), UniqueBestArm V' x₁) (w : Fin (K + 1) → ℝ) :
    contAltValueReal V' w = 0 :=
  le_antisymm (Finset.sup'_le _ _ fun x₁ _ ↦
    (altValAtReal_eq_zero_of_not_uniqueBestArm w fun h ↦ hnot ⟨x₁, h⟩).le)
    (contAltValueReal_nonneg V' w)
theorem contAltValue_eq_zero_of_not_uniqueBestArm {K : ℕ} {V' : GaussianBandit K}
    (hnot : ¬ ∃ x₁ : Fin (K + 1), UniqueBestArm V' x₁) (w : Fin (K + 1) → ℝ≥0) :
    contAltValue V' w = 0 := contAltValueReal_eq_zero_of_not_uniqueBestArm hnot _

private lemma contAltValueReal_eq_branch_of_uniqueBestArm {K : ℕ} {V' : GaussianBandit K}
    {x₁ : Fin (K + 1)} (hbest : UniqueBestArm V' x₁) (w : Fin (K + 1) → ℝ) :
    contAltValueReal V' w = altValAtReal V' w x₁ := by
  refine le_antisymm (Finset.sup'_le _ _ fun z _ ↦ ?_) (Finset.le_sup' _ (Finset.mem_univ x₁))
  rcases eq_or_ne z x₁ with rfl | hne
  · exact le_rfl
  · rw [altValAtReal_eq_zero_of_not_uniqueBestArm w
      fun hz ↦ lt_asymm (hbest z hne) (hz x₁ hne.symm)]
    exact altValAtReal_nonneg V' w x₁

/-- Exact agreement `contAltValue V' w = gaussianAltValue V' w` for every `w : Fin (K + 1) → ℝ≥0`
whenever `V'` has a unique best arm `x₁`. -/
theorem contAltValue_eq_gaussianAltValue_of_uniqueBestArm {K : ℕ} {V' : GaussianBandit K}
    {x₁ : Fin (K + 1)} (hbest : UniqueBestArm V' x₁) (w : Fin (K + 1) → ℝ≥0) :
    contAltValue V' w = gaussianAltValue V' w := by
  rw [contAltValue_def, contAltValueReal_eq_branch_of_uniqueBestArm hbest]
  by_cases hK : 1 ≤ K
  · rcases eq_or_ne x₁ 0 with rfl | hx₁
    · have hne : (Finset.univ.erase (0 : Fin (K + 1))).Nonempty := Finset.card_pos.mp
        (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
            omega)
      rw [gaussianAltValue_eq_inf'_of_uniqueBestArm_zero hK hbest w, altValAtReal_def]
      simp only [↓reduceIte, hne, ↓reduceDIte]
      refine Finset.inf'_congr _ rfl fun x hx ↦ ?_
      have hneg : 0 ≤ -V'.mean x := by linarith [hbest x (Finset.mem_erase.mp hx).1, V'.mean_zero]
      rw [max_eq_right (w x).coe_nonneg, max_eq_right hneg, neg_sq]
    · have hpos0 : 0 ≤ V'.mean x₁ := by linarith [hbest 0 hx₁.symm, V'.mean_zero]
      by_cases hK2 : 2 ≤ K
      · have hne : ((Finset.univ.erase (0 : Fin (K + 1))).erase x₁).Nonempty :=
          Finset.card_pos.mp (lt_of_lt_of_le (by simp; omega) Finset.pred_card_le_card_erase)
        rw [gaussianAltFormula hbest hx₁ hne w, altValAtReal_def]
        simp only [hx₁, ↓reduceIte, hne, ↓reduceDIte]; congr 1
        · rw [max_eq_right (w x₁).coe_nonneg, max_eq_right hpos0]
        · refine Finset.inf'_congr _ rfl fun x hx ↦ ?_
          rw [max_eq_right (w x₁).coe_nonneg, max_eq_right (w x).coe_nonneg,
            max_eq_right (sub_nonneg.mpr (hbest x (Finset.mem_erase.mp hx).1).le)]
      · have hK1 : K = 1 := by omega
        subst hK1
        have hnot_ne : ¬ ((Finset.univ.erase (0 : Fin 2)).erase x₁).Nonempty := by
          fin_cases x₁
          · contradiction
          · decide
        rw [gaussianAltValue_eq_of_uniqueBestArm_of_one hbest hx₁ w, altValAtReal_def]
        simp only [hx₁, ↓reduceIte, hnot_ne, ↓reduceDIte, max_eq_right (w x₁).coe_nonneg,
          max_eq_right hpos0]
  · have hK0 : K = 0 := by omega
    subst hK0; obtain rfl : x₁ = 0 := Fin.eq_zero x₁
    have hemp : altBandits V' = ∅ := by
      rw [altBandits_def]; ext V''
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, Set.not_disjoint_iff]
      exact ⟨0, by simp [bestArmSet_def, Fin.forall_fin_one],
        by simp [bestArmSet_def, Fin.forall_fin_one]⟩
    rw [altValAtReal_def]; simp [gaussianAltValue_def, hemp]

lemma gaussianAltValue_nonneg {K : ℕ} (V : GaussianBandit K) (w : Fin (K + 1) → ℝ≥0) :
    0 ≤ gaussianAltValue V w := by
  rw [gaussianAltValue_def]; rcases (altBandits V).eq_empty_or_nonempty with hemp | hne
  · simp [hemp]
  · refine le_csInf (hne.image _) ?_; rintro _ ⟨V', _, rfl⟩
    exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (w x).coe_nonneg ENNReal.toReal_nonneg

private lemma continuous_max_zero_harmonic :
    Continuous fun p : ℝ × ℝ ↦ (max 0 p.1 * max 0 p.2) / (max 0 p.1 + max 0 p.2) := by
  have hharm : Continuous fun q : ℝ≥0 × ℝ≥0 ↦
      (q.1 : ℝ) * (q.2 : ℝ) / ((q.1 : ℝ) + (q.2 : ℝ)) := by
    rw [continuous_iff_continuousAt]; rintro ⟨a, b⟩
    rcases (add_nonneg a.coe_nonneg b.coe_nonneg).eq_or_lt' with hab0 | hab_pos
    · have ha0 : a = 0 := NNReal.coe_eq_zero.mp (by linarith [a.coe_nonneg, b.coe_nonneg])
      have hb0 : b = 0 := NNReal.coe_eq_zero.mp (by linarith [a.coe_nonneg, b.coe_nonneg])
      subst ha0 hb0
      rw [Metric.continuousAt_iff]; refine fun ε hε ↦ ⟨ε, hε, fun {q} hdist ↦ ?_⟩
      have hq1_lt : (q.1 : ℝ) < ε := by
        simpa [NNReal.dist_eq, abs_of_nonneg q.1.coe_nonneg] using
          lt_of_le_of_lt (le_max_left _ _) hdist
      have hle_q1 : (q.1 : ℝ) * (q.2 : ℝ) / ((q.1 : ℝ) + (q.2 : ℝ)) ≤ (q.1 : ℝ) := by
        rcases (add_nonneg q.1.coe_nonneg q.2.coe_nonneg).eq_or_lt' with h0 | hpos
        · simp [show (q.1 : ℝ) = 0 by linarith [q.1.coe_nonneg, q.2.coe_nonneg]]
        · rw [div_le_iff₀ hpos]; nlinarith [q.1.coe_nonneg, q.2.coe_nonneg]
      rw [Real.dist_eq, show ((0 : ℝ≥0) : ℝ) * ((0 : ℝ≥0) : ℝ) /
        (((0 : ℝ≥0) : ℝ) + ((0 : ℝ≥0) : ℝ)) = 0 by simp, sub_zero, abs_of_nonneg (by positivity)]
      exact hle_q1.trans_lt hq1_lt
    · exact ((NNReal.continuous_coe.comp continuous_fst).continuousAt.mul
        (NNReal.continuous_coe.comp continuous_snd).continuousAt).div
        ((NNReal.continuous_coe.comp continuous_fst).continuousAt.add
          (NNReal.continuous_coe.comp continuous_snd).continuousAt) hab_pos.ne'
  exact hharm.comp
    (((continuous_const.max continuous_fst).subtype_mk fun p ↦ le_max_left 0 p.1).prodMk
      ((continuous_const.max continuous_snd).subtype_mk fun p ↦ le_max_left 0 p.2))

/-- Global continuity of `(V', w) ↦ contAltValueReal V' w`. -/
theorem continuous_contAltValueReal {K : ℕ} :
    Continuous fun p : GaussianBandit K × (Fin (K + 1) → ℝ) ↦ contAltValueReal p.1 p.2 := by
  have hm : ∀ x, Continuous fun p : GaussianBandit K × (Fin (K + 1) → ℝ) ↦ p.1.mean x :=
    fun x ↦ (continuous_gaussianBandit_mean_apply x).comp continuous_fst
  have hw : ∀ x, Continuous fun p : GaussianBandit K × (Fin (K + 1) → ℝ) ↦ p.2 x :=
    fun x ↦ (continuous_apply x).comp continuous_snd
  refine Continuous.finset_sup'_apply Finset.univ_nonempty fun x₁ _ ↦ ?_
  by_cases hx₁ : x₁ = 0
  · subst hx₁; by_cases hne : (Finset.univ.erase (0 : Fin (K + 1))).Nonempty
    · exact (Continuous.finset_inf'_apply hne fun x _ ↦
        (((continuous_const (y := (0 : ℝ))).max (hw x)).mul
          (((continuous_const (y := (0 : ℝ))).max (hm x).neg).pow 2)).div_const 2
        ).congr fun p ↦ by simp [altValAtReal_def, hne]
    · exact (continuous_const (y := (0 : ℝ))).congr fun p ↦ by simp [altValAtReal_def, hne]
  · have ht0 : Continuous fun p : GaussianBandit K × (Fin (K + 1) → ℝ) ↦
        max 0 (p.2 x₁) * (max 0 (p.1.mean x₁)) ^ 2 / 2 :=
      (((continuous_const (y := (0 : ℝ))).max (hw x₁)).mul
        (((continuous_const (y := (0 : ℝ))).max (hm x₁)).pow 2)).div_const 2
    by_cases hne : ((Finset.univ.erase (0 : Fin (K + 1))).erase x₁).Nonempty
    · exact (ht0.min (Continuous.finset_inf'_apply hne fun x _ ↦
        ((continuous_max_zero_harmonic.comp ((hw x₁).prodMk (hw x))).mul
          (((continuous_const (y := (0 : ℝ))).max ((hm x₁).sub (hm x))).pow 2)).div_const 2
        )).congr fun p ↦ by simp [altValAtReal_def, hx₁, hne]
    · exact ht0.congr fun p ↦ by simp [altValAtReal_def, hx₁, hne]

/-- Global continuity of `(V', w) ↦ contAltValue V' w`. -/
theorem continuous_contAltValue {K : ℕ} :
    Continuous fun p : GaussianBandit K × (Fin (K + 1) → ℝ≥0) ↦ contAltValue p.1 p.2 :=
  (continuous_contAltValueReal.comp (continuous_fst.prodMk (continuous_pi fun x ↦
    NNReal.continuous_coe.comp ((continuous_apply x).comp continuous_snd)))).congr fun p ↦
    (contAltValue_def p.1 p.2).symm

theorem continuousOn_contAltValueReal {K : ℕ} (ζ : ℝ) :
    ContinuousOn (fun p : GaussianBandit K × (Fin (K + 1) → ℝ) ↦ contAltValueReal p.1 p.2)
      (Set.univ ×ˢ {w : Fin (K + 1) → ℝ | ∀ x ≠ 0, ζ ≤ w x}) :=
  continuous_contAltValueReal.continuousOn

private lemma measurable_finset_inf' {ι α : Type*} [MeasurableSpace α]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable fun a ↦ s.inf' hs fun i ↦ f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | insert i s _ ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · simpa using hf i (Finset.mem_insert_self i ∅)
    · simp_rw [Finset.inf'_insert hs']
      exact (hf i (Finset.mem_insert_self i s)).inf
        (ih hs' fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma measurable_finset_sup' {ι α : Type*} [MeasurableSpace α]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable fun a ↦ s.sup' hs fun i ↦ f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | insert i s _ ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · simpa using hf i (Finset.mem_insert_self i ∅)
    · simp_rw [Finset.sup'_insert hs']
      exact (hf i (Finset.mem_insert_self i s)).sup
        (ih hs' fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

lemma measurable_contAltValue_empBandit {K : ℕ} (r : ℕ) :
    Measurable fun h : Iic r → Fin (K + 1) × ℝ ↦
      contAltValue (empBandit r h) (fun x ↦ (empPulls x r h : ℝ≥0)) := by
  have hcw : ∀ x, Measurable fun h : Iic r → Fin (K + 1) × ℝ ↦ (empPulls x r h : ℝ) := fun x ↦
    (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_empPulls x r)
  have hcm : ∀ x, Measurable fun h : Iic r → Fin (K + 1) × ℝ ↦ (empBandit r h).mean x := fun x ↦
    measurable_empMean x r
  have hm_alt : ∀ x₁ : Fin (K + 1), Measurable fun h : Iic r → Fin (K + 1) × ℝ ↦
      altValAtReal (empBandit r h) (fun x ↦ (empPulls x r h : ℝ)) x₁ := fun x₁ ↦ by
    rw [show (fun h ↦ altValAtReal (empBandit r h) (fun x ↦ (empPulls x r h : ℝ)) x₁) =
        fun h ↦ _ from funext fun h ↦ altValAtReal_def _ _ _]
    by_cases hx₁ : x₁ = 0
    · subst hx₁; by_cases hne : (Finset.univ.erase (0 : Fin (K + 1))).Nonempty
      · simp only [↓reduceIte, hne, ↓reduceDIte]
        exact measurable_finset_inf' _ hne _ fun x _ ↦
          (((measurable_const.max (hcw x)).mul
            ((measurable_const.max (hcm x).neg).pow_const 2)).div_const 2)
      · simp only [↓reduceIte, hne, ↓reduceDIte]; exact measurable_const
    · simp only [hx₁, ↓reduceIte]
      have ht0 : Measurable fun h : Iic r → Fin (K + 1) × ℝ ↦
          max 0 (empPulls x₁ r h : ℝ) * (max 0 ((empBandit r h).mean x₁)) ^ 2 / 2 :=
        ((measurable_const.max (hcw x₁)).mul
          ((measurable_const.max (hcm x₁)).pow_const 2)).div_const 2
      by_cases hne : ((Finset.univ.erase (0 : Fin (K + 1))).erase x₁).Nonempty
      · simp only [hne, ↓reduceDIte]
        exact ht0.min (measurable_finset_inf' _ hne _ fun x _ ↦
          ((continuous_max_zero_harmonic.measurable.comp ((hcw x₁).prodMk (hcw x))).mul
            ((measurable_const.max ((hcm x₁).sub (hcm x))).pow_const 2)).div_const 2)
      · simp only [hne, ↓reduceDIte]; exact ht0
  rw [show (fun h ↦ contAltValue (empBandit r h) (fun x ↦ (empPulls x r h : ℝ≥0))) =
      fun h ↦ Finset.univ.sup' Finset.univ_nonempty
        (fun x₁ ↦ altValAtReal (empBandit r h) (fun x ↦ (empPulls x r h : ℝ)) x₁) from by
    ext h; rw [contAltValue_def, contAltValueReal_def]; rfl]
  exact measurable_finset_sup' Finset.univ Finset.univ_nonempty _ fun x₁ _ ↦ hm_alt x₁

private lemma contAltValueReal_eq_contAltValue_toNNReal {K : ℕ} (V' : GaussianBandit K)
    (w : Fin (K + 1) → ℝ) :
    contAltValueReal V' w = contAltValue V' fun x ↦ Real.toNNReal (w x) := by
  have hc : ∀ u : ℝ, max 0 (Real.toNNReal u : ℝ) = max 0 u := fun u ↦ by
    rw [Real.coe_toNNReal', max_comm u 0, max_eq_right (le_max_left 0 u)]
  rw [contAltValue_def, contAltValueReal_def, contAltValueReal_def]
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun x₁ _ ↦ ?_
  rw [altValAtReal_def, altValAtReal_def]; by_cases hx₁ : x₁ = 0
  · subst hx₁; by_cases hne : (Finset.univ.erase (0 : Fin (K + 1))).Nonempty
    · simp only [↓reduceIte, hne, ↓reduceDIte]; exact Finset.inf'_congr _ rfl fun x _ ↦ by rw [hc]
    · simp [hne]
  · simp only [hx₁, ↓reduceIte]
    by_cases hne : ((Finset.univ.erase (0 : Fin (K + 1))).erase x₁).Nonempty
    · simp only [hne, ↓reduceDIte]; congr 1; exacts [by rw [hc],
        Finset.inf'_congr _ rfl fun x _ ↦ by rw [hc (w x₁), hc (w x)]]
    · simp only [hne, ↓reduceDIte]; rw [hc]

/-- Concavity of `w ↦ contAltValueReal V' w` on `{w | ∀ x ≠ 0, 0 ≤ w x}` for every
`V' : GaussianBandit K`. -/
theorem concaveOn_contAltValueReal {K : ℕ} (V' : GaussianBandit K) :
    ConcaveOn ℝ {w : Fin (K + 1) → ℝ | ∀ x : Fin (K + 1), x ≠ 0 → 0 ≤ w x}
      (contAltValueReal V') := by
  let S : Set (Fin (K + 1) → ℝ) := {w | ∀ x ≠ 0, 0 ≤ w x}
  have hconvS : Convex ℝ S := fun w₁ hw₁ w₂ hw₂ a b ha hb _ x hx ↦
    add_nonneg (mul_nonneg ha (hw₁ x hx)) (mul_nonneg hb (hw₂ x hx))
  refine ⟨hconvS, fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦ ?_⟩
  by_cases hbest_ex : ∃ x₁ : Fin (K + 1), UniqueBestArm V' x₁
  · obtain ⟨x₁, hbest⟩ := hbest_ex; by_cases hK : 1 ≤ K
    · let toNN : (Fin (K + 1) → ℝ) → (Fin (K + 1) → ℝ≥0) := fun w x ↦ Real.toNNReal (w x)
      have hto_eq : ∀ w, contAltValueReal V' w = gaussianAltValue V' (toNN w) := fun w ↦
        (contAltValueReal_eq_contAltValue_toNNReal V' w).trans
          (contAltValue_eq_gaussianAltValue_of_uniqueBestArm hbest (toNN w))
      rw [hto_eq w₁, hto_eq w₂, hto_eq (a • w₁ + b • w₂)]
      have hne_alt : (altBandits V').Nonempty := by
        rcases eq_or_ne x₁ 0 with rfl | hx₁
        · exact ⟨⟨fun y ↦ if y = ⟨1, by omega⟩ then 1 else 0, by simp [Fin.ext_iff]⟩,
            (mem_altBandits_iff_of_uniqueBestArm hbest).mpr
              ⟨⟨1, by omega⟩, by simp [Fin.ext_iff], by simp⟩⟩
        · exact ⟨⟨fun y ↦ if y = x₁ then -1 else V'.mean y, by simp [hx₁.symm, V'.mean_zero]⟩,
            (mem_altBandits_iff_of_uniqueBestArm hbest).mpr
              ⟨0, hx₁.symm, by simp [hx₁.symm, V'.mean_zero]⟩⟩
      rw [gaussianAltValue_def V' (toNN (a • w₁ + b • w₂))]
      refine le_csInf (hne_alt.image _) ?_; rintro _ ⟨V'', hV'', rfl⟩; dsimp only
      have hbdd : ∀ w : Fin (K + 1) → ℝ≥0, BddBelow ((fun U : GaussianBandit K ↦
          ∑ x ∈ Finset.univ.erase 0, (w x : ℝ) * (klDiv (V'.armLaw x) (U.armLaw x)).toReal) ''
            altBandits V') := fun w ↦ ⟨0, by
        rintro _ ⟨U, _, rfl⟩
        exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (w x).coe_nonneg ENNReal.toReal_nonneg⟩
      have hlin : ∑ x ∈ Finset.univ.erase 0,
            ((toNN (a • w₁ + b • w₂) x : ℝ) * (klDiv (V'.armLaw x) (V''.armLaw x)).toReal) =
          a * (∑ x ∈ Finset.univ.erase 0,
            ((toNN w₁ x : ℝ) * (klDiv (V'.armLaw x) (V''.armLaw x)).toReal)) +
          b * (∑ x ∈ Finset.univ.erase 0,
            ((toNN w₂ x : ℝ) * (klDiv (V'.armLaw x) (V''.armLaw x)).toReal)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hx0 := (Finset.mem_erase.mp hx).1
        rw [show (toNN (a • w₁ + b • w₂) x : ℝ) = a * w₁ x + b * w₂ x from
          Real.coe_toNNReal _ (hconvS hw₁ hw₂ ha hb hab x hx0),
          show (toNN w₁ x : ℝ) = w₁ x from Real.coe_toNNReal _ (hw₁ x hx0),
          show (toNN w₂ x : ℝ) = w₂ x from Real.coe_toNNReal _ (hw₂ x hx0)]; ring
      rw [hlin, smul_eq_mul, smul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (csInf_le (hbdd (toNN w₁)) ⟨V'', hV'', rfl⟩) ha)
        (mul_le_mul_of_nonneg_left (csInf_le (hbdd (toNN w₂)) ⟨V'', hV'', rfl⟩) hb)
    · have hK0 : K = 0 := by omega
      subst hK0; obtain rfl : x₁ = 0 := Fin.eq_zero x₁
      have hz : ∀ w, contAltValueReal V' w = 0 := fun w ↦ by
        rw [contAltValueReal_eq_branch_of_uniqueBestArm hbest, altValAtReal_def]; simp
      simp [hz]
  · simp [contAltValueReal_eq_zero_of_not_uniqueBestArm hbest_ex]

/-- Pointwise quadratic upper bound `contAltValue V' w ≤ ∑_{x ≠ 0} w_x μ(ν'_x)² / 2`. -/
theorem contAltValue_le_sum_sq_div_two {K : ℕ} (V' : GaussianBandit K)
    (w : Fin (K + 1) → ℝ≥0) :
    contAltValue V' w ≤ ∑ x ∈ Finset.univ.erase 0, (w x : ℝ) * (V'.mean x) ^ 2 / 2 := by
  rw [contAltValue_def, contAltValueReal_def]; refine Finset.sup'_le _ _ fun x₁ _ ↦ ?_
  have hterm : ∀ x ∈ Finset.univ.erase (0 : Fin (K + 1)), ∀ m : ℝ, m ^ 2 ≤ (V'.mean x) ^ 2 →
      max 0 (w x : ℝ) * m ^ 2 / 2 ≤
        ∑ y ∈ Finset.univ.erase 0, (w y : ℝ) * (V'.mean y) ^ 2 / 2 := fun x hx m hsq ↦ by
    rw [max_eq_right (w x).coe_nonneg]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (w x).coe_nonneg)
      (by norm_num)).trans (Finset.single_le_sum
        (fun y _ ↦ div_nonneg (mul_nonneg (w y).coe_nonneg (sq_nonneg _)) (by norm_num)) hx)
  rw [altValAtReal_def]; by_cases hx₁ : x₁ = 0
  · subst hx₁; by_cases hne : (Finset.univ.erase (0 : Fin (K + 1))).Nonempty
    · simp only [↓reduceIte, hne, ↓reduceDIte]; obtain ⟨x, hx⟩ := hne
      refine (Finset.inf'_le _ hx).trans (hterm x hx _ ?_)
      rcases le_total 0 (-V'.mean x) with h0 | h0
      · rw [max_eq_right h0, neg_sq]
      · rw [max_eq_left h0]; simpa using sq_nonneg (V'.mean x)
    · simp only [↓reduceIte, hne, ↓reduceDIte]
      exact Finset.sum_nonneg fun y _ ↦
        div_nonneg (mul_nonneg (w y).coe_nonneg (sq_nonneg _)) (by norm_num)
  · simp only [hx₁, ↓reduceIte]
    have ht0 := hterm x₁ (Finset.mem_erase.mpr ⟨hx₁, Finset.mem_univ x₁⟩) (max 0 (V'.mean x₁)) (by
      rcases le_total 0 (V'.mean x₁) with h0 | h0
      · rw [max_eq_right h0]
      · rw [max_eq_left h0]; simpa using sq_nonneg (V'.mean x₁))
    split_ifs <;> [exact (min_le_left _ _).trans ht0; exact ht0]

/-- Deterministic Cauchy–Schwarz upper bound on the empirical GLR statistic `R_{r+1}` in terms of
active-arm squared observations. -/
theorem contAltValue_empBandit_le_sum_sq {K : ℕ} (r : ℕ) (h : Iic r → Fin (K + 1) × ℝ) :
    contAltValue (empBandit r h) (fun x ↦ (empPulls x r h : ℝ≥0)) ≤
      (1 / 2) * ∑ i : Iic r, if (h i).1 ≠ 0 then (h i).2 ^ 2 else 0 := by
  refine (contAltValue_le_sum_sq_div_two _ _).trans ?_
  have harm : ∀ x ∈ Finset.univ.erase (0 : Fin (K + 1)),
      (empPulls x r h : ℝ) * (empMean x r h) ^ 2 ≤
        ∑ i : Iic r, if (h i).1 = x then (h i).2 ^ 2 else 0 := fun x hx ↦ by
    have hx0 := (Finset.mem_erase.mp hx).1
    by_cases hp : empPulls x r h = 0
    · simp only [empMean_def, hx0, hp, ↓reduceIte, zero_pow (by norm_num : 2 ≠ 0), mul_zero]
      exact Finset.sum_nonneg fun i _ ↦ by split_ifs <;> [exact sq_nonneg _; exact le_rfl]
    · let S : Finset (Iic r) := Finset.univ.filter fun i : Iic r ↦ (h i).1 = x
      have hcard : (S.card : ℝ) = (empPulls x r h : ℝ) := by rw [empPulls_def]; norm_cast; simp [S]
      have hcp : (0 : ℝ) < (S.card : ℝ) := hcard.symm ▸ Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)
      rw [empMean_def]; simp only [hx0, hp, ↓reduceIte]
      rw [show (∑ i : Iic r, if (h i).1 = x then (h i).2 else 0) = ∑ i ∈ S, (h i).2 from by
          simp [S, Finset.sum_filter],
        show (∑ i : Iic r, if (h i).1 = x then (h i).2 ^ 2 else 0) = ∑ i ∈ S, (h i).2 ^ 2 from by
          simp [S, Finset.sum_filter],
        ← hcard, show (S.card : ℝ) * ((∑ i ∈ S, (h i).2) / (S.card : ℝ)) ^ 2 =
          (∑ i ∈ S, (h i).2) ^ 2 / (S.card : ℝ) by field_simp [hcp.ne'],
        div_le_iff₀' hcp]
      exact sq_sum_le_card_mul_sum_sq
  calc ∑ x ∈ Finset.univ.erase 0, ((empPulls x r h : ℝ≥0) : ℝ) * ((empBandit r h).mean x) ^ 2 / 2
      = (1 / 2) * ∑ x ∈ Finset.univ.erase 0, (empPulls x r h : ℝ) * (empMean x r h) ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by
          simp only [empBandit_mean, NNReal.coe_natCast]; ring
    _ ≤ (1 / 2) * ∑ x ∈ Finset.univ.erase 0,
        ∑ i : Iic r, if (h i).1 = x then (h i).2 ^ 2 else 0 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum harm) (by norm_num)
    _ = (1 / 2) * ∑ i : Iic r, if (h i).1 ≠ 0 then (h i).2 ^ 2 else 0 := by
        congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : (h i).1 = 0
        · simp [hi]
        · rw [Finset.sum_eq_single (h i).1 (fun x _ hx ↦ by simp [Ne.symm hx])
            fun hm ↦ absurd (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩) hm]; simp [hi]

end ContinuousAltSurrogate

end Papers.arxiv_2311_12176
