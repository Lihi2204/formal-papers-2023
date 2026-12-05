module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emma Andrade, Jessalyn Bolkema, Thomas
   Dexter, Harrison Eggers, Victoria Luongo, Felice Manganiello, Luke Szramowski, "CSS-T Codes
   from Reed Muller Codes", arXiv:2305.06423 (v2), https://arxiv.org/abs/2305.06423, DOI:
   https://doi.org/10.1109/JSAIT.2025.3583217. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2305_06423.Defs

import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Smooth
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Asymptotic Properties of Binary Reed–Muller Codes

Formalization of Section 3 (`\label{s:asympt}`, lines 114–176 of `main-3.tex`) of Andrade et
al., *CSS-T Codes From Reed Muller Codes* (`arXiv:2305.06423v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2305_06423.stdNormalCDF`: standard normal cumulative distribution function
  `ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)` with its value at zero, positivity,
  upper bound, continuity, strict monotonicity, and asymptotic limits.
* `Papers.arxiv_2305_06423.stdNormalCDFEReal`: continuous monotone extension of `stdNormalCDF`
  to `EReal`, sending `⊥ ↦ 0` and `⊤ ↦ 1`.
* `Papers.arxiv_2305_06423.abs_binomialHalfSum_sub_stdNormalCDF_le`:
  quantitative Berry–Esseen normal approximation for the $\mathrm{Binomial}(m, 1/2)$ cumulative
  distribution function, connecting the rate of $\mathrm{RM}(r, m)$ to $\Phi((2r - m)/\sqrt{m})$.
* `Papers.arxiv_2305_06423.exists_tendsto_relMinDist_rmCode_ne_zero_iff` and
  `tendsto_relMinDist_rmCode_ne_zero_iff` (Proposition 3): a family $\mathrm{RM}(r(s), m(s))$
  with $m(s) \to \infty$ has nonvanishing
  asymptotic relative minimum distance if and only if $r(s)$ converges to a finite real limit.
* `Papers.arxiv_2305_06423.tendsto_codeRate_rmCode` and
  `tendsto_codeRate_rmCode_of_tendsto_real` (Proposition 4): the asymptotic rate of
  $\mathrm{RM}(r(s), m(s))$ equals
  $\Phi(\lim_{s \to \infty} (2r(s) - m(s))/\sqrt{m(s)})$.
* `tendsto_codeRate_rmCode_half_sub_ne_zero_iff` (Proposition 5):
  $\mathrm{RM}(\lfloor(m-1)/2\rfloor - t(m), m)$ has nonvanishing
  asymptotic rate if and only if $\lim_{m \to \infty} t(m)/\sqrt{m} \neq \infty$, with asymptotic
  rate in $[0, 1/2]$ when $\lim_{m \to \infty} t(m)/\sqrt{m} \ge 0$ and in $[1/2, 1]$ when
  $\lim_{m \to \infty} t(m)/\sqrt{m} \le 0$.
* `Papers.arxiv_2305_06423.not_nonvanishing_codeRate_and_relMinDist_rmCode`,
  `Papers.arxiv_2305_06423.not_exists_nonvanishing_codeRate_and_relMinDist_rmCode`,
  `Papers.arxiv_2305_06423.tendsto_relMinDist_rmCode_zero_of_tendsto_codeRate`,
  `Papers.arxiv_2305_06423.tendsto_codeRate_rmCode_zero_of_eventually_pos_relMinDist`,
  `Papers.arxiv_2305_06423.tendsto_relMinDist_rmCode_zero_of_eventually_pos_codeRate`, and
  `Papers.arxiv_2305_06423.not_eventually_pos_codeRate_and_relMinDist_rmCode` (Proposition 6):
  no family $\mathrm{RM}(r(m), m)$ can have both nonvanishing asymptotic rate and nonvanishing
  asymptotic relative distance.
-/

public section

namespace Papers.arxiv_2305_06423

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

section StandardNormalCDF

/-- Standard normal cumulative distribution function $\Phi(x) = \mathbb{P}(Z \le x)$ for
$Z \sim \mathcal{N}(0, 1)$. -/
noncomputable abbrev stdNormalCDF (x : ℝ) : ℝ :=
  ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x

/-- Definitional formula for `stdNormalCDF`. -/
theorem stdNormalCDF_def (x : ℝ) :
    stdNormalCDF x = ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x :=
  rfl

/-- Median evaluation of the standard normal CDF: $\Phi(0) = 1 / 2$. -/
theorem stdNormalCDF_zero : stdNormalCDF 0 = 1 / 2 :=
  TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero

/-- The standard normal CDF is strictly positive everywhere on $\mathbb{R}$. -/
theorem stdNormalCDF_pos (x : ℝ) : 0 < stdNormalCDF x :=
  TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero x

/-- The standard normal CDF is strictly less than $1$ everywhere on $\mathbb{R}$. -/
theorem stdNormalCDF_lt_one (x : ℝ) : stdNormalCDF x < 1 :=
  TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero x

/-- Continuity of the standard normal CDF. -/
theorem continuous_stdNormalCDF : Continuous stdNormalCDF :=
  (TauCeti.Probability.contDiff_cdf_gaussianReal 0 one_ne_zero (n := 1)).continuous

/-- Strict monotonicity of the standard normal CDF on $\mathbb{R}$. -/
theorem strictMono_stdNormalCDF : StrictMono stdNormalCDF :=
  TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero

/-- Lower limit of the standard normal CDF: $\lim_{x \to -\infty} \Phi(x) = 0$. -/
theorem tendsto_stdNormalCDF_atBot : Tendsto stdNormalCDF atBot (nhds 0) :=
  ProbabilityTheory.tendsto_cdf_atBot (ProbabilityTheory.gaussianReal 0 1)

/-- Upper limit of the standard normal CDF: $\lim_{x \to +\infty} \Phi(x) = 1$. -/
theorem tendsto_stdNormalCDF_atTop : Tendsto stdNormalCDF atTop (nhds 1) :=
  ProbabilityTheory.tendsto_cdf_atTop (ProbabilityTheory.gaussianReal 0 1)

/-- Continuous extension of the standard normal cumulative distribution function $\Phi$ to
`EReal`, sending `⊥ ↦ 0` and `⊤ ↦ 1`. -/
@[expose] noncomputable def stdNormalCDFEReal (z : EReal) : ℝ :=
  match z with
  | ⊥ => 0
  | ⊤ => 1
  | (x : ℝ) => stdNormalCDF x

@[simp, grind =]
theorem stdNormalCDFEReal_bot : stdNormalCDFEReal ⊥ = 0 :=
  rfl

@[simp, grind =]
theorem stdNormalCDFEReal_top : stdNormalCDFEReal ⊤ = 1 :=
  rfl

@[simp, grind =]
theorem stdNormalCDFEReal_coe (x : ℝ) :
    stdNormalCDFEReal (x : EReal) = stdNormalCDF x :=
  rfl

@[simp, grind =]
theorem stdNormalCDFEReal_zero : stdNormalCDFEReal 0 = 1 / 2 := by
  change stdNormalCDFEReal ((0 : ℝ) : EReal) = 1 / 2
  rw [stdNormalCDFEReal_coe, stdNormalCDF_zero]

/-- The extended standard normal CDF is continuous on `EReal`. -/
theorem continuous_stdNormalCDFEReal : Continuous stdNormalCDFEReal := by
  refine continuous_iff_continuousAt.mpr fun z ↦ ?_
  cases z with
  | bot =>
    rw [ContinuousAt, stdNormalCDFEReal_bot, EReal.nhds_bot_basis.tendsto_left_iff]
    intro s hs
    obtain ⟨M, hM⟩ := eventually_atBot.mp (tendsto_stdNormalCDF_atBot hs)
    refine ⟨M, trivial, fun w hw ↦ ?_⟩
    cases w with
    | bot => exact mem_of_mem_nhds hs
    | top => simp at hw
    | coe x => exact hM x (EReal.coe_lt_coe_iff.mp hw).le
  | top =>
    rw [ContinuousAt, stdNormalCDFEReal_top, EReal.nhds_top_basis.tendsto_left_iff]
    intro s hs
    obtain ⟨M, hM⟩ := eventually_atTop.mp (tendsto_stdNormalCDF_atTop hs)
    refine ⟨M, trivial, fun w hw ↦ ?_⟩
    cases w with
    | bot => simp at hw
    | top => exact mem_of_mem_nhds hs
    | coe x => exact hM x (EReal.coe_lt_coe_iff.mp hw).le
  | coe x =>
    rw [ContinuousAt, stdNormalCDFEReal_coe, EReal.nhds_coe, tendsto_map'_iff]
    exact continuous_stdNormalCDF.continuousAt

/-- `stdNormalCDFEReal` is nonnegative everywhere on `EReal`. -/
theorem stdNormalCDFEReal_nonneg (z : EReal) : 0 ≤ stdNormalCDFEReal z := by
  cases z with
  | bot => simp
  | top => simp
  | coe x => exact (stdNormalCDF_pos x).le

/-- `stdNormalCDFEReal` is bounded above by `1` everywhere on `EReal`. -/
theorem stdNormalCDFEReal_le_one (z : EReal) : stdNormalCDFEReal z ≤ 1 := by
  cases z with
  | bot => simp
  | top => simp
  | coe x => exact (stdNormalCDF_lt_one x).le

/-- On `EReal`, $\Phi(z) \neq 0$ if and only if $z \neq -\infty$. -/
theorem stdNormalCDFEReal_ne_zero_iff (z : EReal) : stdNormalCDFEReal z ≠ 0 ↔ z ≠ ⊥ := by
  cases z with
  | bot => simp
  | top => simp
  | coe x =>
    simp only [stdNormalCDFEReal_coe, ne_eq, EReal.coe_ne_bot, not_false_eq_true, iff_true]
    exact (stdNormalCDF_pos x).ne'

/-- `stdNormalCDFEReal` is monotone on `EReal`. -/
theorem monotone_stdNormalCDFEReal : Monotone stdNormalCDFEReal := by
  intro a b hab
  cases a with
  | bot =>
    rw [stdNormalCDFEReal_bot]
    exact stdNormalCDFEReal_nonneg b
  | top =>
    obtain rfl : b = ⊤ := top_le_iff.mp hab
    exact le_rfl
  | coe x =>
    cases b with
    | bot => simp at hab
    | top =>
      rw [stdNormalCDFEReal_coe, stdNormalCDFEReal_top]
      exact (stdNormalCDF_lt_one x).le
    | coe y =>
      simp only [stdNormalCDFEReal_coe]
      exact strictMono_stdNormalCDF.monotone (EReal.coe_le_coe_iff.mp hab)

end StandardNormalCDF

section BerryEsseenBinomial

private noncomputable def radEmbed (m : ℕ) (b : Fin m → Bool) : Fin m → ℝ :=
  fun j ↦ if b j then 1 else -1

private theorem radEmbed_injective (m : ℕ) : Function.Injective (radEmbed m) := by
  intro b₁ b₂ h
  ext j
  have hj := congr_fun h j
  simp only [radEmbed] at hj
  cases h₁ : b₁ j <;> cases h₂ : b₂ j <;> simp only [h₁, h₂, Bool.false_eq_true, ↓reduceIte] at hj
  · rfl
  · norm_num at hj
  · norm_num at hj
  · rfl

private theorem sum_radEmbed (m : ℕ) (b : Fin m → Bool) :
    ∑ j : Fin m, radEmbed m b j =
      2 * ((Finset.univ.filter fun j : Fin m ↦ b j = true).card : ℝ) - (m : ℝ) := by
  have hterm : ∀ j : Fin m, radEmbed m b j = 2 * (if b j = true then (1 : ℝ) else 0) - 1 := by
    intro j
    cases h : b j <;> norm_num [radEmbed, h]
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

private theorem card_filter_le_eq_sum_choose (m r : ℕ) :
    ((Finset.univ.filter fun b : Fin m → Bool ↦
        (Finset.univ.filter fun j : Fin m ↦ b j = true).card ≤ r).card : ℝ) =
      (∑ i ∈ Finset.range (r + 1), m.choose i : ℝ) := by
  norm_cast
  let suppOf : (Fin m → Bool) → Finset (Fin m) :=
    fun b ↦ Finset.univ.filter fun j : Fin m ↦ b j = true
  have hbij :
      (Finset.univ.filter fun b : Fin m → Bool ↦ (suppOf b).card ≤ r).card =
        ((Finset.range (r + 1)).biUnion
          fun k ↦ (Finset.univ : Finset (Fin m)).powersetCard k).card := by
    refine Finset.card_bij (fun b _ ↦ suppOf b) (fun b hb ↦ ?_) (fun a _ b _ hab ↦ ?_)
      (fun S hS ↦ ?_)
    · rw [Finset.mem_biUnion]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      exact ⟨(suppOf b).card, Finset.mem_range.mpr (by omega),
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩
    · ext j
      have hj : j ∈ suppOf a ↔ j ∈ suppOf b := by rw [hab]
      simp only [suppOf, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      cases ha : a j <;> cases hb : b j <;> simp_all
    · rw [Finset.mem_biUnion] at hS
      rcases hS with ⟨k, hk, hSk⟩
      rw [Finset.mem_powersetCard] at hSk
      refine ⟨fun j ↦ decide (j ∈ S), ?_, ?_⟩
      · have heq : suppOf (fun j ↦ decide (j ∈ S)) = S := by
          ext j; simp [suppOf]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, heq, hSk.2]
        exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      · ext j; simp [suppOf]
  rw [hbij, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro k₁ _ k₂ _ hne S hS₁ hS₂ A hA
    have h1 := Finset.mem_powersetCard.mp (hS₁ hA)
    have h2 := Finset.mem_powersetCard.mp (hS₂ hA)
    exact absurd (h1.2.symm.trans h2.2) hne

private theorem infinitePi_rademacher_map_fin (m : ℕ) :
    (Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)).map
      (fun ω (j : Fin m) ↦ ω j) =
      Measure.pi (fun _ : Fin m ↦ TauCeti.Probability.rademacherMeasure) := by
  let ρ := TauCeti.Probability.rademacherMeasure
  rw [← Measure.infinitePi_eq_pi]
  refine Measure.eq_infinitePi (fun _ : Fin m ↦ ρ) fun s t ht ↦ ?_
  rw [Measure.map_apply (by fun_prop) (.pi s.countable_toSet fun _ _ ↦ ht _)]
  let emb : Fin m ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  have hpre :
      (fun (ω : ℕ → ℝ) (j : Fin m) ↦ ω j) ⁻¹' ((s : Set (Fin m)).pi t) =
        ((s.map emb : Finset ℕ) : Set ℕ).pi
          (fun i ↦ if hi : i < m then t ⟨i, hi⟩ else Set.univ) := by
    ext ω
    simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_map]
    constructor
    · rintro h i ⟨j, hj, rfl⟩
      simp only [emb, Function.Embedding.coeFn_mk, j.2, ↓reduceDIte]
      exact h j hj
    · intro h j hj
      have hj' := h j.1 ⟨j, hj, rfl⟩
      simpa only [emb, Function.Embedding.coeFn_mk, j.2, ↓reduceDIte] using hj'
  rw [hpre, Measure.infinitePi_pi]
  · rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [emb, ρ]
  · intro i _
    split_ifs with hi
    · exact ht ⟨i, hi⟩
    · exact MeasurableSet.univ

private theorem rademacher_fin_sum_prob {m r : ℕ} (hm : 1 ≤ m) :
    (Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)).real
      {ω : ℕ → ℝ | (√(m : ℝ))⁻¹ * ∑ j ∈ Finset.range m, ω j ≤
        (2 * (r : ℝ) - (m : ℝ)) / √(m : ℝ)} =
      (∑ i ∈ Finset.range (r + 1), m.choose i : ℝ) / (2 : ℝ) ^ m := by
  let ρ := TauCeti.Probability.rademacherMeasure
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ ρ
  let μ : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ ρ
  let E : Set (Fin m → ℝ) :=
    {v | (√(m : ℝ))⁻¹ * ∑ j : Fin m, v j ≤ (2 * (r : ℝ) - (m : ℝ)) / √(m : ℝ)}
  have hE_meas : MeasurableSet E := by
    have hcont : Continuous fun v : Fin m → ℝ ↦ (√(m : ℝ))⁻¹ * ∑ j : Fin m, v j := by fun_prop
    exact measurableSet_Iic.preimage hcont.measurable
  have hpre :
      {ω : ℕ → ℝ | (√(m : ℝ))⁻¹ * ∑ j ∈ Finset.range m, ω j ≤
        (2 * (r : ℝ) - (m : ℝ)) / √(m : ℝ)} =
      (fun (ω : ℕ → ℝ) (j : Fin m) ↦ ω j) ⁻¹' E := by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_preimage, E, Fin.sum_univ_eq_sum_range]
  rw [hpre, ← map_measureReal_apply (by fun_prop) hE_meas, infinitePi_rademacher_map_fin m]
  change μ.real E = _
  let S_all : Finset (Fin m → ℝ) := Finset.univ.image (radEmbed m)
  have hatom (b : Fin m → Bool) : μ {radEmbed m b} = (1 / 2 : ℝ≥0∞) ^ m := by
    have hpi : μ = Measure.infinitePi fun _ : Fin m ↦ ρ := (Measure.infinitePi_eq_pi _).symm
    rw [hpi, Measure.infinitePi_singleton_of_fintype]
    have heach : ∀ j : Fin m, ρ {radEmbed m b j} = (1 / 2 : ℝ≥0∞) := by
      intro j
      simp only [ρ, TauCeti.Probability.rademacherMeasure_singleton, radEmbed]
      cases b j <;> simp
    simp_rw [heach, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hS_univ : μ (S_all : Set (Fin m → ℝ)) = 1 := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m → Bool))
        fun b ↦ ({radEmbed m b} : Set (Fin m → ℝ)) := by
      intro b₁ _ b₂ _ hne
      exact Set.disjoint_singleton.mpr fun h ↦ hne (radEmbed_injective m h)
    have hunion :
        (⋃ b ∈ (Finset.univ : Finset (Fin m → Bool)), ({radEmbed m b} : Set (Fin m → ℝ))) =
          Set.range (radEmbed m) := by
      ext v; simp [eq_comm]
    rw [← hunion, measure_biUnion_finset hdisj (fun b _ ↦ measurableSet_singleton _)]
    simp_rw [hatom, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, one_div, ← mul_pow,
      ENNReal.mul_inv_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤),
      one_pow]
  have hcompl : μ (S_all : Set (Fin m → ℝ))ᶜ = 0 := by
    rw [prob_compl_eq_zero_iff S_all.measurableSet]
    exact hS_univ
  have hE_eq : μ E = μ (E ∩ (S_all : Set (Fin m → ℝ))) := by
    refine le_antisymm ?_ (measure_mono inter_subset_left)
    calc
      μ E ≤ μ (E ∩ (S_all : Set (Fin m → ℝ)) ∪ (S_all : Set (Fin m → ℝ))ᶜ) :=
        measure_mono fun v hv ↦ by
          by_cases hvs : v ∈ (S_all : Set (Fin m → ℝ))
          · exact Or.inl ⟨hv, hvs⟩
          · exact Or.inr hvs
      _ ≤ μ (E ∩ (S_all : Set (Fin m → ℝ))) + μ (S_all : Set (Fin m → ℝ))ᶜ :=
        measure_union_le _ _
      _ = μ (E ∩ (S_all : Set (Fin m → ℝ))) := by rw [hcompl, add_zero]
  let good : Finset (Fin m → Bool) :=
    Finset.univ.filter fun b : Fin m → Bool ↦
      (Finset.univ.filter fun j : Fin m ↦ b j = true).card ≤ r
  have hsqrt_pos : 0 < √(m : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  have hgood_iff (b : Fin m → Bool) : radEmbed m b ∈ E ↔ b ∈ good := by
    simp only [E, good, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and,
      sum_radEmbed m b, div_eq_inv_mul, mul_le_mul_iff_right₀ (inv_pos.mpr hsqrt_pos),
      sub_le_sub_iff_right]
    norm_cast
    omega
  have hinter_eq :
      E ∩ (S_all : Set (Fin m → ℝ)) =
        ⋃ b ∈ good, ({radEmbed m b} : Set (Fin m → ℝ)) := by
    ext v
    simp only [mem_inter_iff, Finset.mem_coe, S_all, Finset.mem_image, Finset.mem_univ, true_and,
      mem_iUnion, mem_singleton_iff, exists_prop]
    constructor
    · rintro ⟨hvE, b, rfl⟩
      exact ⟨b, (hgood_iff b).mp hvE, rfl⟩
    · rintro ⟨b, hbg, rfl⟩
      exact ⟨(hgood_iff b).mpr hbg, b, rfl⟩
  rw [measureReal_def, hE_eq, hinter_eq,
    measure_biUnion_finset (fun b₁ _ b₂ _ hne ↦
      Set.disjoint_singleton.mpr fun h ↦ hne (radEmbed_injective m h))
      (fun _ _ ↦ measurableSet_singleton _)]
  simp_rw [hatom, Finset.sum_const, nsmul_eq_mul]
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow]
  have hhalf : (1 / 2 : ℝ≥0∞).toReal = (2 : ℝ)⁻¹ := by norm_num
  rw [hhalf, inv_pow, ← div_eq_mul_inv]
  congr 1
  exact card_filter_le_eq_sum_choose m r

/-- Quantitative Berry–Esseen normal approximation for the $\mathrm{Binomial}(m, 1/2)$ cumulative
distribution function: for $1 \le m$,
$$\left|\frac{1}{2^m}\sum_{i=0}^r \binom{m}{i} - \Phi\!\left(\frac{2r - m}{\sqrt{m}}\right)\right|
  \le \frac{27}{\sqrt{m}}.$$ -/
theorem abs_binomialHalfSum_sub_stdNormalCDF_le {m r : ℕ} (hm : 1 ≤ m) :
    |(∑ i ∈ Finset.range (r + 1), m.choose i : ℝ) / (2 : ℝ) ^ m -
      stdNormalCDF ((2 * (r : ℝ) - (m : ℝ)) / Real.sqrt (m : ℝ))| ≤
      27 / Real.sqrt (m : ℝ) := by
  let ρ : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ ρ
  let X : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
  have hmp (j : ℕ) : MeasurePreserving (X j) P ρ :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ρ) j
  have hind : iIndepFun X P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ ρ) (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id
  have hident (j : ℕ) : IdentDistrib (X j) (X 0) P P :=
    ⟨(measurable_pi_apply j).aemeasurable, (measurable_pi_apply 0).aemeasurable,
      (hmp j).map_eq.trans (hmp 0).map_eq.symm⟩
  have hint3 : Integrable (fun ω ↦ |X 0 ω| ^ 3) P :=
    (integrable_map_measure (continuous_abs.pow 3).measurable.aestronglyMeasurable
      (measurable_pi_apply 0).aemeasurable).mp
      ((hmp 0).map_eq ▸ TauCeti.Probability.integrable_rademacherMeasure _)
  have hvar_eq : Var[X 0; P] = 1 :=
    (IdentDistrib.variance_eq
      ⟨(measurable_pi_apply 0).aemeasurable, aemeasurable_id,
        (hmp 0).map_eq.trans Measure.map_id.symm⟩).trans
      TauCeti.Probability.variance_id_rademacherMeasure
  have hmean_eq : P[X 0] = 0 := by
    have hm0 := integral_map (μ := P) (φ := X 0) (measurable_pi_apply 0).aemeasurable
      (f := fun u : ℝ ↦ u) measurable_id.aestronglyMeasurable
    rw [(hmp 0).map_eq] at hm0
    exact hm0.symm.trans TauCeti.Probability.integral_id_rademacherMeasure
  have hcube_eq : ∫ ω, |X 0 ω - P[X 0]| ^ 3 ∂P = 1 := by
    rw [hmean_eq]
    simp only [sub_zero]
    have hc := integral_map (μ := P) (φ := X 0) (measurable_pi_apply 0).aemeasurable
      (f := fun u : ℝ ↦ |u| ^ 3) (continuous_abs.pow 3).measurable.aestronglyMeasurable
    rw [(hmp 0).map_eq, TauCeti.Probability.integral_rademacherMeasure] at hc
    exact hc.symm.trans (by norm_num)
  have hbe := sSup_abs_measureReal_iid_sum_sub_cdf_gaussianReal_le hind hident hint3
    (by rw [hvar_eq]; exact zero_lt_one) hm
  rw [hcube_eq, hvar_eq, Real.sqrt_one, one_pow, one_mul, mul_one] at hbe
  simp only [hmean_eq, sub_zero, X] at hbe
  have hbdd : BddAbove (Set.range fun x : ℝ ↦
      |P.real {ω | (√(m : ℝ))⁻¹ * ∑ j ∈ Finset.range m, ω j ≤ x} -
        cdf (gaussianReal 0 1) x|) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨x, rfl⟩
    have hP_le : P.real {ω | (√(m : ℝ))⁻¹ * ∑ j ∈ Finset.range m, ω j ≤ x} ≤ 1 := by
      rw [measureReal_def]
      exact (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one
    rw [abs_sub_le_iff]
    constructor
    · linarith [cdf_nonneg (gaussianReal 0 1) x]
    · linarith [cdf_le_one (gaussianReal 0 1) x,
        measureReal_nonneg (μ := P)
          (s := {ω | (√(m : ℝ))⁻¹ * ∑ j ∈ Finset.range m, ω j ≤ x})]
  let x₀ : ℝ := (2 * (r : ℝ) - (m : ℝ)) / Real.sqrt (m : ℝ)
  have hle : |P.real {ω | (√(m : ℝ))⁻¹ * ∑ j ∈ Finset.range m, ω j ≤ x₀} -
      cdf (gaussianReal 0 1) x₀| ≤ 27 / Real.sqrt (m : ℝ) :=
    (le_csSup hbdd ⟨x₀, rfl⟩).trans hbe
  dsimp only [x₀] at hle
  rw [rademacher_fin_sum_prob hm, ← stdNormalCDF_def] at hle
  exact hle

end BerryEsseenBinomial

section AsymptoticProperties

private theorem tendsto_relMinDist_rmCode_of_tendsto {r m : ℕ → ℕ}
    (hm : Tendsto m atTop atTop) {c : ℝ} (hc : Tendsto (fun s ↦ (r s : ℝ)) atTop (nhds c)) :
    Tendsto (fun s ↦ relMinDist (rmCode (r s) (m s))) atTop (nhds ((2 : ℝ) ^ (-c))) := by
  have hr_lt : ∀ᶠ s in atTop, (r s : ℝ) < c + 1 :=
    hc.eventually (gt_mem_nhds (by linarith))
  have hm_ge : ∀ᶠ s in atTop, c + 1 ≤ (m s : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp hm).eventually_ge_atTop (c + 1)
  have hexp : Tendsto (fun s ↦ (2 : ℝ) ^ (-(r s : ℝ))) atTop (nhds ((2 : ℝ) ^ (-c))) :=
    (Real.continuousAt_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).tendsto.comp hc.neg
  refine hexp.congr' ?_
  filter_upwards [hr_lt, hm_ge] with s hrs hms
  have hrm : r s ≤ m s := Nat.cast_le.mp (hrs.le.trans hms)
  rw [relMinDist_rmCode_eq_zpow_min, Nat.min_eq_left hrm, ← Real.rpow_intCast]
  push_cast
  rfl

/-- Proposition 3: a sequence of binary Reed–Muller codes
$\mathrm{RM}(r(s), m(s))$ with $m(s) \to \infty$ has nonvanishing asymptotic relative minimum
distance if and only if $r(s)$ converges to a finite real limit. -/
theorem tendsto_relMinDist_rmCode_ne_zero_iff {r m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {L : ℝ} (hL : Tendsto (fun s ↦ relMinDist (rmCode (r s) (m s))) atTop (nhds L)) :
    L ≠ 0 ↔ ∃ c : ℝ, Tendsto (fun s ↦ (r s : ℝ)) atTop (nhds c) := by
  constructor
  · intro hL0
    have hL' : Tendsto (fun s ↦ (2 : ℝ) ^ (-((min (r s) (m s) : ℕ) : ℝ))) atTop (nhds L) := by
      refine hL.congr fun s ↦ ?_
      rw [relMinDist_rmCode_eq_zpow_min, ← Real.rpow_intCast]
      push_cast
      rfl
    have hlog := (Real.continuousAt_log hL0).tendsto.comp hL'
    have hlog_eq : (Real.log ∘ fun s ↦ (2 : ℝ) ^ (-((min (r s) (m s) : ℕ) : ℝ))) =
        fun s ↦ -((min (r s) (m s) : ℕ) : ℝ) * Real.log 2 := by
      ext s
      rw [Function.comp_apply, Real.log_rpow zero_lt_two]
    rw [hlog_eq] at hlog
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    let c : ℝ := -Real.log L / Real.log 2
    have hmin : Tendsto (fun s ↦ ((min (r s) (m s) : ℕ) : ℝ)) atTop (nhds c) := by
      have hdiv := hlog.div_const (-Real.log 2)
      have hsimp : (fun s ↦ -((min (r s) (m s) : ℕ) : ℝ) * Real.log 2 / -Real.log 2) =
          fun s ↦ ((min (r s) (m s) : ℕ) : ℝ) := by
        ext s
        field_simp [hlog2]
      rw [hsimp] at hdiv
      simpa [c, div_neg, neg_div] using hdiv
    refine ⟨c, hmin.congr' ?_⟩
    have hmin_lt : ∀ᶠ s in atTop, ((min (r s) (m s) : ℕ) : ℝ) < c + 1 :=
      hmin.eventually (gt_mem_nhds (by linarith))
    have hm_ge : ∀ᶠ s in atTop, c + 1 ≤ (m s : ℝ) :=
      (tendsto_natCast_atTop_atTop.comp hm).eventually_ge_atTop (c + 1)
    filter_upwards [hmin_lt, hm_ge] with s hlt hge
    have hlt_nat : min (r s) (m s) < m s := Nat.cast_lt.mp (lt_of_lt_of_le hlt hge)
    have hmin_eq : min (r s) (m s) = r s := by omega
    rw [hmin_eq]
  · rintro ⟨c, hc⟩
    have hLeq : L = (2 : ℝ) ^ (-c) :=
      tendsto_nhds_unique hL (tendsto_relMinDist_rmCode_of_tendsto hm hc)
    rw [hLeq]
    exact (Real.rpow_pos_of_pos zero_lt_two (-c)).ne'

/-- Existential form of Proposition 3: a sequence of binary Reed–Muller codes
$\mathrm{RM}(r(s), m(s))$ with $m(s) \to \infty$ converges to a nonzero asymptotic relative minimum
distance if and only if $r(s)$ converges to a finite real limit. -/
theorem exists_tendsto_relMinDist_rmCode_ne_zero_iff {r m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    (∃ L : ℝ, L ≠ 0 ∧ Tendsto (fun s ↦ relMinDist (rmCode (r s) (m s))) atTop (nhds L)) ↔
      ∃ c : ℝ, Tendsto (fun s ↦ (r s : ℝ)) atTop (nhds c) := by
  constructor
  · rintro ⟨L, hL0, hL⟩
    exact (tendsto_relMinDist_rmCode_ne_zero_iff hm hL).mp hL0
  · rintro ⟨c, hc⟩
    exact ⟨(2 : ℝ) ^ (-c), (Real.rpow_pos_of_pos zero_lt_two (-c)).ne',
      tendsto_relMinDist_rmCode_of_tendsto hm hc⟩

private theorem tendsto_inv_sqrt_natCast (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) :
    Tendsto (fun s ↦ (Real.sqrt (m s : ℝ))⁻¹) atTop (nhds 0) := by
  have hm_real : Tendsto (fun s ↦ (m s : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm
  have hsqrt : Tendsto (fun s ↦ Real.sqrt (m s : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hm_real
  exact tendsto_inv_atTop_zero.comp hsqrt

/-- Proposition 4: if $m(s) \to \infty$ and
$(2r(s) - m(s))/\sqrt{m(s)} \to L \in [-\infty, +\infty]$, then the asymptotic rate of
$\mathrm{RM}(r(s), m(s))$ equals $\Phi(L)$. -/
theorem tendsto_codeRate_rmCode {r m : ℕ → ℕ} (hm : Tendsto m atTop atTop) {L : EReal}
    (hL : Tendsto (fun s ↦ (((2 * (r s : ℝ) - (m s : ℝ)) / Real.sqrt (m s : ℝ) : ℝ) : EReal))
      atTop (nhds L)) :
    Tendsto (fun s ↦ codeRate (rmCode (r s) (m s))) atTop (nhds (stdNormalCDFEReal L)) := by
  let z : ℕ → ℝ := fun s ↦ (2 * (r s : ℝ) - (m s : ℝ)) / Real.sqrt (m s : ℝ)
  have hphi : Tendsto (fun s ↦ stdNormalCDF (z s)) atTop (nhds (stdNormalCDFEReal L)) :=
    (continuous_stdNormalCDFEReal.tendsto L).comp hL
  have hbound : Tendsto (fun s ↦ 27 / Real.sqrt (m s : ℝ)) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_sqrt_natCast m hm).const_mul (27 : ℝ)
  have hdiff : Tendsto (fun s ↦ codeRate (rmCode (r s) (m s)) - stdNormalCDF (z s))
      atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound
    filter_upwards [hm.eventually_ge_atTop 1] with s hs
    rw [Real.norm_eq_abs, codeRate_rmCode]
    exact abs_binomialHalfSum_sub_stdNormalCDF_le hs
  simpa using hdiff.add hphi

/-- Finite-limit specialization of Proposition 4. -/
theorem tendsto_codeRate_rmCode_of_tendsto_real {r m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {c : ℝ}
    (hc : Tendsto (fun s ↦ (2 * (r s : ℝ) - (m s : ℝ)) / Real.sqrt (m s : ℝ)) atTop (nhds c)) :
    Tendsto (fun s ↦ codeRate (rmCode (r s) (m s))) atTop (nhds (stdNormalCDF c)) :=
  tendsto_codeRate_rmCode hm (EReal.tendsto_coe.mpr hc)

private theorem two_mul_ediv_two_sub_bounds (m : ℕ) :
    (-2 : ℤ) ≤ 2 * (((m : ℤ) - 1) / 2) - (m : ℤ) ∧
      2 * (((m : ℤ) - 1) / 2) - (m : ℤ) ≤ -1 := by
  omega

private theorem neg_two_mul_coe_ereal (c : ℝ) :
    (-2 : EReal) * (c : EReal) = ((-2 * c : ℝ) : EReal) := by
  rw [EReal.neg_mul, neg_mul, EReal.coe_neg, EReal.coe_mul]
  rfl

/-- Proposition 5: for $r(m) = \lfloor(m-1)/2\rfloor - t(m)$ with
$t(m)/\sqrt{m} \to L \in [-\infty, +\infty]$, the asymptotic rate of $\mathrm{RM}(r(m), m)$ equals
$\Phi(-2L)$, which is nonzero if and only if $L \neq +\infty$. Moreover, $\Phi(-2L) \in [0, 1/2]$
when $L \ge 0$ and $\Phi(-2L) \in [1/2, 1]$ when $L \le 0$. -/
theorem tendsto_codeRate_rmCode_half_sub_ne_zero_iff {t : ℕ → ℤ} {L : EReal}
    (hL : Tendsto (fun m : ℕ ↦ (((t m : ℝ) / Real.sqrt (m : ℝ) : ℝ) : EReal))
      atTop (nhds L)) :
    Tendsto (fun m : ℕ ↦ codeRate (rmCode ((((m : ℤ) - 1) / 2 - t m).toNat) m)) atTop
      (nhds (stdNormalCDFEReal (-2 * L))) ∧
    (stdNormalCDFEReal (-2 * L) ≠ 0 ↔ L ≠ ⊤) ∧
    (0 ≤ L → 0 ≤ stdNormalCDFEReal (-2 * L) ∧ stdNormalCDFEReal (-2 * L) ≤ 1 / 2) ∧
    (L ≤ 0 → 1 / 2 ≤ stdNormalCDFEReal (-2 * L) ∧ stdNormalCDFEReal (-2 * L) ≤ 1) := by
  let r : ℕ → ℕ := fun m ↦ (((m : ℤ) - 1) / 2 - t m).toNat
  let err : ℕ → ℝ := fun m ↦
    ((2 * (((m : ℤ) - 1) / 2) - (m : ℤ) : ℤ) : ℝ) / Real.sqrt (m : ℝ)
  have herr_tendsto : Tendsto err atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h2 : Tendsto (fun m : ℕ ↦ 2 * (Real.sqrt (m : ℝ))⁻¹) atTop (nhds 0) := by
      simpa using (tendsto_inv_sqrt_natCast id tendsto_id).const_mul (2 : ℝ)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h2
    filter_upwards [eventually_ge_atTop 1] with m _
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _))
    obtain ⟨hb1, hb2⟩ := two_mul_ediv_two_sub_bounds m
    have hb1' : (-2 : ℝ) ≤ ((2 * (((m : ℤ) - 1) / 2) - (m : ℤ) : ℤ) : ℝ) := by exact_mod_cast hb1
    have hb2' : ((2 * (((m : ℤ) - 1) / 2) - (m : ℤ) : ℤ) : ℝ) ≤ -1 := by exact_mod_cast hb2
    rw [abs_le]
    constructor <;> linarith
  have hnonneg_of_bdd : ∀ {B : ℝ},
      (∀ᶠ m : ℕ in atTop, (t m : ℝ) / Real.sqrt (m : ℝ) ≤ B) →
      ∀ᶠ m : ℕ in atTop, 0 ≤ (((m : ℤ) - 1) / 2 - t m) := by
    intro B hB
    let B' : ℝ := max B 1
    have hsqrt_top : Tendsto (fun m : ℕ ↦ Real.sqrt (m : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop 1, hB,
      hsqrt_top.eventually_ge_atTop (2 * B' + 2)] with m hm hBm hsq
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
    have hsqrt_ge_one : 1 ≤ Real.sqrt (m : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hm)
    have ht_le : (t m : ℝ) ≤ B * Real.sqrt (m : ℝ) := (div_le_iff₀ hsqrt_pos).mp hBm
    have hsq_mul : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) :=
      Real.mul_self_sqrt hm_pos.le
    have hBB' : B ≤ B' := le_max_left B 1
    have hm_bound : 2 * B * Real.sqrt (m : ℝ) + 2 ≤ (m : ℝ) := by nlinarith
    obtain ⟨hb1, _⟩ := two_mul_ediv_two_sub_bounds m
    have hb1' : (-2 : ℝ) ≤ ((2 * (((m : ℤ) - 1) / 2) - (m : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast hb1
    push_cast at hb1'
    have ht_le_div : (t m : ℝ) ≤ ((((m : ℤ) - 1) / 2 : ℤ) : ℝ) := by linarith
    have ht_le_div_int : t m ≤ ((m : ℤ) - 1) / 2 := by exact_mod_cast ht_le_div
    omega
  have hev_eq_of_nonneg :
      (∀ᶠ m : ℕ in atTop, 0 ≤ (((m : ℤ) - 1) / 2 - t m)) →
      ∀ᶠ m in atTop,
        (2 * (r m : ℝ) - (m : ℝ)) / Real.sqrt (m : ℝ) =
          -2 * ((t m : ℝ) / Real.sqrt (m : ℝ)) + err m := by
    intro hnn_all
    filter_upwards [eventually_ge_atTop 1, hnn_all] with m _ hnn
    have hr_cast : (r m : ℤ) = ((m : ℤ) - 1) / 2 - t m := Int.toNat_of_nonneg hnn
    have hr_real : (r m : ℝ) = ((((m : ℤ) - 1) / 2 : ℤ) : ℝ) - (t m : ℝ) := by
      exact_mod_cast hr_cast
    simp only [err, hr_real]
    push_cast
    ring
  have hneg2L :
      Tendsto (fun m ↦ (((2 * (r m : ℝ) - (m : ℝ)) / Real.sqrt (m : ℝ) : ℝ) : EReal))
        atTop (nhds (-2 * L)) := by
    cases L with
    | bot =>
      rw [EReal.tendsto_coe_nhds_bot_iff] at hL
      have h2bot : (-2 : EReal) * ⊥ = ⊤ := EReal.mul_bot_of_neg (by norm_num)
      rw [h2bot, EReal.tendsto_coe_nhds_top_iff]
      have hev := hev_eq_of_nonneg (hnonneg_of_bdd (tendsto_atBot.mp hL 0))
      refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
      exact (hL.const_mul_atBot_of_neg (by norm_num : (-2 : ℝ) < 0)).atTop_add herr_tendsto
    | top =>
      rw [EReal.tendsto_coe_nhds_top_iff] at hL
      have h2top : (-2 : EReal) * ⊤ = ⊥ := EReal.mul_top_of_neg (by norm_num)
      rw [h2top, EReal.tendsto_coe_nhds_bot_iff, tendsto_atBot]
      intro M
      have hneg2 : Tendsto (fun m : ℕ ↦ -2 * ((t m : ℝ) / Real.sqrt (m : ℝ))) atTop atBot :=
        hL.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0)
      have hnsqrt : Tendsto (fun m : ℕ ↦ -Real.sqrt (m : ℝ)) atTop atBot :=
        Filter.tendsto_neg_atTop_atBot.comp
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      filter_upwards [eventually_ge_atTop 1, tendsto_atBot.mp hneg2 M,
        tendsto_atBot.mp hnsqrt M] with m hm hM1 hM2
      by_cases hnn : 0 ≤ (((m : ℤ) - 1) / 2 - t m)
      · have hr_cast : (r m : ℤ) = ((m : ℤ) - 1) / 2 - t m := Int.toNat_of_nonneg hnn
        have hr_real : (r m : ℝ) = ((((m : ℤ) - 1) / 2 : ℤ) : ℝ) - (t m : ℝ) := by
          exact_mod_cast hr_cast
        have herr_le : err m ≤ 0 := by
          obtain ⟨_, hb2⟩ := two_mul_ediv_two_sub_bounds m
          have hb2' : ((2 * (((m : ℤ) - 1) / 2) - (m : ℤ) : ℤ) : ℝ) ≤ 0 := by
            exact_mod_cast hb2.trans (by norm_num)
          exact div_nonpos_of_nonpos_of_nonneg hb2' (Real.sqrt_nonneg _)
        have heq : (2 * (r m : ℝ) - (m : ℝ)) / Real.sqrt (m : ℝ) =
            -2 * ((t m : ℝ) / Real.sqrt (m : ℝ)) + err m := by
          simp only [err, hr_real]
          push_cast
          ring
        linarith
      · have hlt : ((m : ℤ) - 1) / 2 - t m ≤ 0 := by omega
        have hr0 : r m = 0 := Int.toNat_of_nonpos hlt
        have hsqrt_eq : -(m : ℝ) / Real.sqrt (m : ℝ) = -Real.sqrt (m : ℝ) := by
          rw [neg_div, Real.div_sqrt]
        have heq : (2 * (r m : ℝ) - (m : ℝ)) / Real.sqrt (m : ℝ) = -Real.sqrt (m : ℝ) := by
          simp [r, hr0, hsqrt_eq]
        linarith
    | coe c =>
      rw [EReal.tendsto_coe] at hL
      rw [neg_two_mul_coe_ereal c, EReal.tendsto_coe]
      have hev := hev_eq_of_nonneg
        (hnonneg_of_bdd ((hL.eventually (Iio_mem_nhds (lt_add_one c))).mono fun _ h ↦ h.le))
      refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
      simpa using (hL.const_mul (-2)).add herr_tendsto
  have hrate : Tendsto (fun m ↦ codeRate (rmCode (r m) m)) atTop
      (nhds (stdNormalCDFEReal (-2 * L))) :=
    tendsto_codeRate_rmCode tendsto_id hneg2L
  refine ⟨hrate, ?_, ?_, ?_⟩
  · rw [stdNormalCDFEReal_ne_zero_iff]
    cases L with
    | bot => simp [EReal.mul_bot_of_neg (by norm_num : (-2 : EReal) < 0)]
    | top => simp [EReal.mul_top_of_neg (by norm_num : (-2 : EReal) < 0)]
    | coe c =>
      rw [neg_two_mul_coe_ereal c]
      simp only [ne_eq, EReal.coe_ne_bot, EReal.coe_ne_top, not_false_eq_true]
  · intro hL0
    refine ⟨stdNormalCDFEReal_nonneg _, ?_⟩
    rw [← stdNormalCDFEReal_zero]
    refine monotone_stdNormalCDFEReal ?_
    cases L with
    | bot => simp at hL0
    | top =>
      rw [EReal.mul_top_of_neg (by norm_num : (-2 : EReal) < 0)]
      exact bot_le
    | coe c =>
      have hc : 0 ≤ c := by exact_mod_cast hL0
      rw [neg_two_mul_coe_ereal c]
      exact_mod_cast (by linarith : -2 * c ≤ 0)
  · intro hL0
    refine ⟨?_, stdNormalCDFEReal_le_one _⟩
    rw [← stdNormalCDFEReal_zero]
    refine monotone_stdNormalCDFEReal ?_
    cases L with
    | bot =>
      rw [EReal.mul_bot_of_neg (by norm_num : (-2 : EReal) < 0)]
      exact le_top
    | top => simp at hL0
    | coe c =>
      have hc : c ≤ 0 := by exact_mod_cast hL0
      rw [neg_two_mul_coe_ereal c]
      exact_mod_cast (by linarith : 0 ≤ -2 * c)

/-- Proposition 6: a family of binary Reed–Muller codes $\mathrm{RM}(r(m), m)$ cannot have both
nonvanishing asymptotic rate and nonvanishing asymptotic relative distance; if its asymptotic
relative distance is nonzero, then its asymptotic rate tends to `0`. -/
theorem not_nonvanishing_codeRate_and_relMinDist_rmCode {r : ℕ → ℕ} {L_d : ℝ}
    (hLd : Tendsto (fun m ↦ relMinDist (rmCode (r m) m)) atTop (nhds L_d)) (hLd0 : L_d ≠ 0) :
    Tendsto (fun m ↦ codeRate (rmCode (r m) m)) atTop (nhds 0) := by
  obtain ⟨c, hc⟩ := (tendsto_relMinDist_rmCode_ne_zero_iff tendsto_id hLd).mp hLd0
  have hsqrt_top : Tendsto (fun m : ℕ ↦ Real.sqrt (m : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hterm1 : Tendsto (fun m ↦ 2 * (r m : ℝ) / Real.sqrt (m : ℝ)) atTop (nhds 0) :=
    (hc.const_mul 2).div_atTop hsqrt_top
  have hterm2 : Tendsto (fun m : ℕ ↦ -Real.sqrt (m : ℝ)) atTop atBot :=
    Filter.tendsto_neg_atTop_atBot.comp hsqrt_top
  have hbot : Tendsto (fun m ↦ (2 * (r m : ℝ) - (m : ℝ)) / Real.sqrt (m : ℝ)) atTop atBot := by
    refine (hterm1.add_atBot hterm2).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m _
    have hsq : (m : ℝ) / Real.sqrt (m : ℝ) = Real.sqrt (m : ℝ) := Real.div_sqrt
    calc
      2 * (r m : ℝ) / Real.sqrt (m : ℝ) + -Real.sqrt (m : ℝ) =
          2 * (r m : ℝ) / Real.sqrt (m : ℝ) - (m : ℝ) / Real.sqrt (m : ℝ) := by
        rw [hsq, sub_eq_add_neg]
      _ = (2 * (r m : ℝ) - (m : ℝ)) / Real.sqrt (m : ℝ) := by ring
  simpa using tendsto_codeRate_rmCode tendsto_id (EReal.tendsto_coe_nhds_bot_iff.mpr hbot)

/-- Existential form of Proposition 6: for any sequence `r : ℕ → ℕ`, the family
$\mathrm{RM}(r(m), m)$ cannot have both a nonzero asymptotic rate and a nonzero asymptotic
relative minimum distance. -/
theorem not_exists_nonvanishing_codeRate_and_relMinDist_rmCode (r : ℕ → ℕ) :
    ¬ ((∃ L_r : ℝ, L_r ≠ 0 ∧ Tendsto (fun m ↦ codeRate (rmCode (r m) m)) atTop (nhds L_r)) ∧
      (∃ L_d : ℝ, L_d ≠ 0 ∧ Tendsto (fun m ↦ relMinDist (rmCode (r m) m)) atTop (nhds L_d))) := by
  rintro ⟨⟨L_r, hLr0, hLr⟩, ⟨L_d, hLd0, hLd⟩⟩
  exact hLr0 (tendsto_nhds_unique hLr
    (not_nonvanishing_codeRate_and_relMinDist_rmCode hLd hLd0))

/-- Non-convergent form of Proposition 6 (distance to rate): if the relative minimum distance of
$\mathrm{RM}(r(m), m)$ is eventually bounded below by some $\delta > 0$, then its code rate
tends to `0`. -/
theorem tendsto_codeRate_rmCode_zero_of_eventually_pos_relMinDist {r : ℕ → ℕ} {δ : ℝ}
    (hδ : 0 < δ) (hrel : ∀ᶠ m in atTop, δ ≤ relMinDist (rmCode (r m) m)) :
    Tendsto (fun m ↦ codeRate (rmCode (r m) m)) atTop (nhds 0) := by
  have hpow : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-(n : ℤ))) atTop (nhds 0) := by
    simpa [zpow_neg, zpow_natCast, inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (2 : ℝ)⁻¹ < 1)
  obtain ⟨N, hN⟩ := (hpow.eventually (gt_mem_nhds hδ)).exists
  have hr_bdd : ∀ᶠ m : ℕ in atTop, (r m : ℝ) ≤ (N : ℝ) := by
    filter_upwards [eventually_ge_atTop N, hrel] with m hmN hmrel
    rw [relMinDist_rmCode_eq_zpow_min] at hmrel
    have hlt_pow : (2 : ℝ) ^ (-(N : ℤ)) < (2 : ℝ) ^ (-((min (r m) m : ℕ) : ℤ)) :=
      lt_of_lt_of_le hN hmrel
    have hlt_exp : -(N : ℤ) < -((min (r m) m : ℕ) : ℤ) :=
      (zpow_lt_zpow_iff_right₀ one_lt_two).mp hlt_pow
    have hmin_lt : min (r m) m < N := by omega
    have hr_le : r m ≤ N := by omega
    exact_mod_cast hr_le
  have hsqrt_top : Tendsto (fun m : ℕ ↦ Real.sqrt (m : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hterm1 : Tendsto (fun m : ℕ ↦ 2 * (N : ℝ) / Real.sqrt (m : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hsqrt_top
  have hterm2 : Tendsto (fun m : ℕ ↦ -Real.sqrt (m : ℝ)) atTop atBot :=
    Filter.tendsto_neg_atTop_atBot.comp hsqrt_top
  have hupper :
      Tendsto (fun m : ℕ ↦ (2 * (N : ℝ) - (m : ℝ)) / Real.sqrt (m : ℝ)) atTop atBot := by
    refine (hterm1.add_atBot hterm2).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m _
    have hsq : (m : ℝ) / Real.sqrt (m : ℝ) = Real.sqrt (m : ℝ) := Real.div_sqrt
    calc
      2 * (N : ℝ) / Real.sqrt (m : ℝ) + -Real.sqrt (m : ℝ) =
          2 * (N : ℝ) / Real.sqrt (m : ℝ) - (m : ℝ) / Real.sqrt (m : ℝ) := by
        rw [hsq, sub_eq_add_neg]
      _ = (2 * (N : ℝ) - (m : ℝ)) / Real.sqrt (m : ℝ) := by ring
  have hbot :
      Tendsto (fun m : ℕ ↦ (2 * (r m : ℝ) - (m : ℝ)) / Real.sqrt (m : ℝ)) atTop atBot := by
    refine tendsto_atBot_mono' atTop ?_ hupper
    filter_upwards [eventually_ge_atTop 1, hr_bdd] with m _ hrm
    exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  simpa using tendsto_codeRate_rmCode tendsto_id (EReal.tendsto_coe_nhds_bot_iff.mpr hbot)

/-- Non-convergent form of Proposition 6 (rate to distance): if the code rate of
$\mathrm{RM}(r(m), m)$ is eventually bounded below by some $\delta > 0$, then its relative
minimum distance tends to `0`. -/
theorem tendsto_relMinDist_rmCode_zero_of_eventually_pos_codeRate {r : ℕ → ℕ} {δ : ℝ}
    (hδ : 0 < δ) (hrate : ∀ᶠ m in atTop, δ ≤ codeRate (rmCode (r m) m)) :
    Tendsto (fun m ↦ relMinDist (rmCode (r m) m)) atTop (nhds 0) := by
  obtain ⟨B, hB_all⟩ := eventually_atBot.mp
    (tendsto_stdNormalCDF_atBot (Iio_mem_nhds (half_pos hδ)))
  have hB : stdNormalCDF B < δ / 2 := hB_all B le_rfl
  let z : ℕ → ℝ := fun m ↦ (2 * (r m : ℝ) - (m : ℝ)) / Real.sqrt (m : ℝ)
  have hbound : Tendsto (fun m : ℕ ↦ 27 / Real.sqrt (m : ℝ)) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_sqrt_natCast id tendsto_id).const_mul (27 : ℝ)
  have hdiff : Tendsto (fun m ↦ codeRate (rmCode (r m) m) - stdNormalCDF (z m))
      atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound
    filter_upwards [eventually_ge_atTop 1] with m hm
    rw [Real.norm_eq_abs, codeRate_rmCode]
    exact abs_binomialHalfSum_sub_stdNormalCDF_le hm
  have hz_gt : ∀ᶠ m in atTop, B < z m := by
    filter_upwards [hrate, hdiff.eventually (gt_mem_nhds (half_pos hδ))] with m hmrate hmdiff
    have hphi_gt : stdNormalCDF B < stdNormalCDF (z m) := by linarith
    exact strictMono_stdNormalCDF.lt_iff_lt.mp hphi_gt
  have hsqrt_top : Tendsto (fun m : ℕ ↦ Real.sqrt (m : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hmin_ge : ∀ᶠ m : ℕ in atTop, (m : ℝ) / 4 ≤ ((min (r m) m : ℕ) : ℝ) := by
    filter_upwards [eventually_ge_atTop 1, hz_gt, hsqrt_top.eventually_ge_atTop (2 * |B|)]
      with m hm hzm hsqB
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
    have hmul : B * Real.sqrt (m : ℝ) < 2 * (r m : ℝ) - (m : ℝ) :=
      (lt_div_iff₀ hsqrt_pos).mp hzm
    have hsq_mul : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) :=
      Real.mul_self_sqrt hm_pos.le
    have hB_ge : -|B| ≤ B := neg_abs_le B
    have hB_mul : -(m : ℝ) / 2 ≤ B * Real.sqrt (m : ℝ) := by
      have h1 : -Real.sqrt (m : ℝ) / 2 ≤ B := by linarith
      calc
        -(m : ℝ) / 2 = -(Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) / 2 := by rw [hsq_mul]
        _ = (-Real.sqrt (m : ℝ) / 2) * Real.sqrt (m : ℝ) := by ring
        _ ≤ B * Real.sqrt (m : ℝ) := mul_le_mul_of_nonneg_right h1 hsqrt_pos.le
    have hr_ge : (m : ℝ) / 4 ≤ (r m : ℝ) := by linarith
    rw [Nat.cast_min]
    exact le_min hr_ge (by linarith)
  have hmin_top : Tendsto (fun m : ℕ ↦ ((min (r m) m : ℕ) : ℝ)) atTop atTop :=
    tendsto_atTop_mono' atTop hmin_ge
      (Filter.Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 4) tendsto_natCast_atTop_atTop)
  have hexp_arg : Tendsto (fun m : ℕ ↦ Real.log 2 * -((min (r m) m : ℕ) : ℝ)) atTop atBot :=
    Tendsto.const_mul_atBot (Real.log_pos one_lt_two)
      (Filter.tendsto_neg_atTop_atBot.comp hmin_top)
  refine (Real.tendsto_exp_atBot.comp hexp_arg).congr fun m ↦ ?_
  rw [Function.comp_apply, relMinDist_rmCode_eq_zpow_min, ← Real.rpow_intCast,
    Real.rpow_def_of_pos zero_lt_two]
  push_cast
  rfl

/-- Symmetric form of Proposition 6: if a family of binary Reed–Muller codes
$\mathrm{RM}(r(m), m)$ has a nonzero asymptotic rate, then its asymptotic relative minimum
distance tends to `0`. -/
theorem tendsto_relMinDist_rmCode_zero_of_tendsto_codeRate {r : ℕ → ℕ} {L_r : ℝ}
    (hLr : Tendsto (fun m ↦ codeRate (rmCode (r m) m)) atTop (nhds L_r)) (hLr0 : L_r ≠ 0) :
    Tendsto (fun m ↦ relMinDist (rmCode (r m) m)) atTop (nhds 0) := by
  have hLr_nonneg : 0 ≤ L_r :=
    ge_of_tendsto' hLr fun m ↦ codeRate_nonneg (rmCode (r m) m)
  have hLr_pos : 0 < L_r := lt_of_le_of_ne hLr_nonneg hLr0.symm
  exact tendsto_relMinDist_rmCode_zero_of_eventually_pos_codeRate (half_pos hLr_pos)
    ((hLr.eventually (lt_mem_nhds (half_lt_self hLr_pos))).mono fun _ h ↦ h.le)

/-- Non-convergent impossibility form of Proposition 6: for any sequence `r : ℕ → ℕ`,
$\mathrm{RM}(r(m), m)$ cannot have both code rate and relative minimum distance eventually
bounded below by positive constants. -/
theorem not_eventually_pos_codeRate_and_relMinDist_rmCode (r : ℕ → ℕ) :
    ¬ ((∃ δ_r : ℝ, 0 < δ_r ∧ ∀ᶠ m in atTop, δ_r ≤ codeRate (rmCode (r m) m)) ∧
      (∃ δ_d : ℝ, 0 < δ_d ∧ ∀ᶠ m in atTop, δ_d ≤ relMinDist (rmCode (r m) m))) := by
  rintro ⟨⟨δ_r, hδr, hrate⟩, ⟨δ_d, hδd, hrel⟩⟩
  have hzero := tendsto_codeRate_rmCode_zero_of_eventually_pos_relMinDist hδd hrel
  obtain ⟨m, hmr, hm0⟩ := (hrate.and (hzero.eventually (gt_mem_nhds hδr))).exists
  linarith

end AsymptoticProperties

end Papers.arxiv_2305_06423
