module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Numair Sani, Atalanti A. Mastakouri,
   "Tightening Bounds on Probabilities of Causation By Merging Datasets", arXiv:2310.08406 (v1),
   https://arxiv.org/abs/2310.08406. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_08406.ColliderModels
public import Papers.arxiv_2310_08406.TridentModels
import all Papers.arxiv_2310_08406.TridentModels

/-!
# Constructive Structural Causal Model Realizations

This module constructs explicit Structural Causal Models on `Measure.pi` realizing arbitrary
compatible parameters for `ColliderSCM`, `TridentSCM`, and `ConfoundedTridentSCM`, attaining
both the lower and upper Fréchet--Hoeffding / Dawid counterfactual couplings via uniform noise
on $[0, 1]$ (`unitIntervalMeasure`) and finite PMF measures in `arXiv:2310.08406v1`.

## Main declarations

- `exists_colliderSCM_realization`
- `exists_tridentSCM_realization`
- `exists_confoundedTridentSCM_realization`

## Source correspondence

- `Appendix/appendix_main.tex`: constructive SCM witnesses for Theorems 1, 2, 3, and 6
  (realizing any marginal distributions and conditional probabilities $z(b, i, c)$ as well as
  extremal lower/upper counterfactual couplings achieving the Dawid bounds).

## Formalization Notes

None.
-/

open MeasureTheory ProbabilityTheory Relation Set
open scoped ENNReal

namespace Papers.arxiv_2310_08406

public section

section UnitIntervalAndCouplings

private noncomputable def unitIntervalMeasure : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

private lemma isProbabilityMeasure_unitInterval : IsProbabilityMeasure unitIntervalMeasure :=
  ⟨by rw [unitIntervalMeasure, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩

private lemma unitIntervalMeasure_real_eq {s t : Set ℝ} (heq : s ∩ Icc (0 : ℝ) 1 = t) :
    unitIntervalMeasure.real s = (volume t).toReal := by
  rw [Measure.real_def, unitIntervalMeasure, Measure.restrict_apply' measurableSet_Icc, heq]

private lemma unitIntervalMeasure_real_Ico {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    unitIntervalMeasure.real {u : ℝ | 0 ≤ u ∧ u < a} = a := by
  rw [unitIntervalMeasure_real_eq (show {u : ℝ | 0 ≤ u ∧ u < a} ∩ Icc 0 1 = Ico 0 a by
      ext u; exact ⟨fun ⟨h, _⟩ ↦ h, fun ⟨h0, ha⟩ ↦ ⟨⟨h0, ha⟩, h0, ha.le.trans ha1⟩⟩),
    Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal ha0]

private lemma unitIntervalMeasure_real_Ioc {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    unitIntervalMeasure.real {u : ℝ | 1 - b < u ∧ u ≤ 1} = b := by
  rw [unitIntervalMeasure_real_eq (show {u : ℝ | 1 - b < u ∧ u ≤ 1} ∩ Icc 0 1 = Ioc (1 - b) 1 by
      ext u; exact ⟨fun ⟨h, _⟩ ↦ h, fun ⟨hbu, hu1⟩ ↦
        ⟨⟨hbu, hu1⟩, (sub_nonneg.mpr hb1).trans hbu.le, hu1⟩⟩),
    Real.volume_Ioc, sub_sub_cancel, ENNReal.toReal_ofReal hb0]

private lemma unitIntervalMeasure_not_Ico_ne_zero {q : ℝ} (hq1 : q < 1) :
    unitIntervalMeasure {u : ℝ | ¬ (0 ≤ u ∧ u < q)} ≠ 0 := by
  have hpos : 0 < volume (Icc (max 0 q) 1) := by
    rw [Real.volume_Icc, ENNReal.ofReal_pos]
    simpa only [sub_pos, max_lt_iff] using ⟨zero_lt_one, hq1⟩
  refine (lt_of_lt_of_le hpos ?_).ne'
  rw [unitIntervalMeasure, Measure.restrict_apply' measurableSet_Icc]
  exact measure_mono fun _ ⟨hmu, hu1⟩ ↦
    ⟨fun ⟨_, huq⟩ ↦ not_lt_of_ge ((le_max_right 0 q).trans hmu) huq,
      (le_max_left 0 q).trans hmu, hu1⟩

private noncomputable def couple (isLower : Bool) (a b u : ℝ) (x : Bool) : Bool :=
  if x then decide (0 ≤ u ∧ u < a)
  else if isLower then decide (0 ≤ u ∧ u < b) else decide (1 - b < u ∧ u ≤ 1)

private def couplePnsSet (isLower : Bool) (a b : ℝ) : Set ℝ :=
  {u : ℝ | couple isLower a b u true = true ∧ couple isLower a b u false = false}

private lemma measurableSet_couple (isLower : Bool) (a b : ℝ) (x : Bool) :
    MeasurableSet {u : ℝ | couple isLower a b u x = true} := by
  cases x <;> cases isLower <;> dsimp only [couple] <;>
    simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
  exacts [measurableSet_Ioc, measurableSet_Ico, measurableSet_Ico, measurableSet_Ico]

private lemma unitIntervalMeasure_real_couple_bool (isLower : Bool) {f : Bool → ℝ}
    (hf : ∀ b, 0 ≤ f b ∧ f b ≤ 1) (b : Bool) :
    unitIntervalMeasure.real {u : ℝ | couple isLower (f true) (f false) u b = true} = f b := by
  cases b <;> cases isLower <;> dsimp only [couple] <;>
    simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
  exacts [unitIntervalMeasure_real_Ioc (hf false).1 (hf false).2,
    unitIntervalMeasure_real_Ico (hf false).1 (hf false).2,
    unitIntervalMeasure_real_Ico (hf true).1 (hf true).2,
    unitIntervalMeasure_real_Ico (hf true).1 (hf true).2]

private lemma unitIntervalMeasure_real_couple_pns_true {a b : ℝ} (ha1 : a ≤ 1) (hb0 : 0 ≤ b) :
    unitIntervalMeasure.real (couplePnsSet true a b) = max 0 (a - b) := by
  have heq : couplePnsSet true a b ∩ Icc 0 1 = Ico b a := by
    ext u; simp only [couplePnsSet, couple, ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq,
      decide_eq_false_iff_not, mem_inter_iff, mem_ofPred_eq, mem_Icc, mem_Ico]
    exact ⟨fun ⟨⟨⟨hu0, hua⟩, hnb⟩, _⟩ ↦ ⟨not_lt.mp fun hub ↦ hnb ⟨hu0, hub⟩, hua⟩,
      fun ⟨hbu, hua⟩ ↦ ⟨⟨⟨hb0.trans hbu, hua⟩, fun ⟨_, hub⟩ ↦ not_lt_of_ge hbu hub⟩,
        hb0.trans hbu, hua.le.trans ha1⟩⟩
  rw [unitIntervalMeasure_real_eq heq, Real.volume_Ico, ENNReal.toReal_ofReal', max_comm]

private lemma unitIntervalMeasure_real_couple_pns_false {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb1 : b ≤ 1) :
    unitIntervalMeasure.real (couplePnsSet false a b) = a - max 0 (a - (1 - b)) := by
  by_cases h : a ≤ 1 - b
  · have heq : couplePnsSet false a b ∩ Icc 0 1 = Ico 0 a := by
      ext u; simp only [couplePnsSet, couple, ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq,
        decide_eq_false_iff_not, mem_inter_iff, mem_ofPred_eq, mem_Icc, mem_Ico]
      exact ⟨fun ⟨⟨h0, _⟩, _⟩ ↦ h0, fun ⟨hu0, hua⟩ ↦
        ⟨⟨⟨hu0, hua⟩, fun ⟨hbu, _⟩ ↦ not_lt_of_ge (hua.le.trans h) hbu⟩, hu0, hua.le.trans ha1⟩⟩
    rw [unitIntervalMeasure_real_eq heq, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal ha0,
      max_eq_left (sub_nonpos.mpr h), sub_zero]
  · have hlt : 1 - b < a := lt_of_not_ge h
    have heq : couplePnsSet false a b ∩ Icc 0 1 = Icc 0 (1 - b) := by
      ext u; simp only [couplePnsSet, couple, ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq,
        decide_eq_false_iff_not, mem_inter_iff, mem_ofPred_eq, mem_Icc]
      exact ⟨fun ⟨⟨⟨hu0, hua⟩, hnb⟩, _⟩ ↦ ⟨hu0, not_lt.mp fun hbu ↦ hnb ⟨hbu, hua.le.trans ha1⟩⟩,
        fun ⟨hu0, hu1b⟩ ↦ ⟨⟨⟨hu0, hu1b.trans_lt hlt⟩, fun ⟨hbu, _⟩ ↦ not_lt_of_ge hu1b hbu⟩,
          hu0, (hu1b.trans_lt hlt).le.trans ha1⟩⟩
    rw [unitIntervalMeasure_real_eq heq, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hb1), max_eq_right (sub_nonneg.mpr hlt.le)]; ring

private lemma couple_pns_sum {ι : Type*} (s : Finset ι) (w : ι → ℝ) (z : Bool → ι → ℝ)
    (hz : ∀ b i, 0 ≤ z b i ∧ z b i ≤ 1) (isLower : Bool) :
    ∑ i ∈ s, w i * unitIntervalMeasure.real (couplePnsSet isLower (z true i) (z false i)) =
      if isLower then ∑ i ∈ s, w i * max 0 (z true i - z false i)
      else (∑ i ∈ s, w i * z true i) - ∑ i ∈ s, w i * max 0 (z true i - (1 - z false i)) := by
  cases isLower <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · simp_rw [unitIntervalMeasure_real_couple_pns_false (hz true _).1 (hz true _).2 (hz false _).2,
      mul_sub, Finset.sum_sub_distrib]
  · simp_rw [unitIntervalMeasure_real_couple_pns_true (hz true _).2 (hz false _).1]

end UnitIntervalAndCouplings

section MeasureHelpers

private def boolDist (p : ℝ) : Bool → ℝ := fun b ↦ if b then p else 1 - p

private lemma isProbDist_boolDist {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : IsProbDist (boolDist p) :=
  isProbDist_iff.mpr ⟨fun b ↦ by cases b <;> simp [boolDist] <;> linarith, by simp [boolDist]⟩

private lemma isProbDist_of_pos {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp0 : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) : IsProbDist p :=
  isProbDist_iff.mpr ⟨fun i ↦ (hp0 i).le, hp1⟩

private noncomputable def finMeasure {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    {p : ι → ℝ} (hp : IsProbDist p) : Measure ι := hp.toPMF.toMeasure

private lemma isProbabilityMeasure_finMeasure {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    {p : ι → ℝ} (hp : IsProbDist p) : IsProbabilityMeasure (finMeasure hp) :=
  PMF.toMeasure.isProbabilityMeasure hp.toPMF

private lemma finMeasure_singleton_ne_zero {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {p : ι → ℝ} (hp : IsProbDist p) {i : ι} (hi : 0 < p i) :
    finMeasure hp {i} ≠ 0 := by
  rw [finMeasure, hp.toPMF.toMeasure_apply_singleton i (measurableSet_singleton i), hp.toPMF_apply]
  exact (ENNReal.ofReal_pos.mpr hi).ne'

private lemma finMeasure_real_singleton {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {p : ι → ℝ} (hp : IsProbDist p) (i : ι) :
    (finMeasure hp).real {i} = p i := by
  rw [Measure.real_def, finMeasure,
    hp.toPMF.toMeasure_apply_singleton i (measurableSet_singleton i),
    hp.toPMF_apply, ENNReal.toReal_ofReal (hp.nonneg i)]

private lemma measurable_bool_of_measurableSet {α : Type*} [MeasurableSpace α]
    {g : α → Bool} (hg : MeasurableSet {x : α | g x = true}) : Measurable g := by
  intro s _; rw [show g ⁻¹' s = ⋃ b ∈ s, g ⁻¹' {b} by ext x; simp]
  refine MeasurableSet.biUnion (to_countable s) fun b _ ↦ ?_
  cases b
  · rw [show g ⁻¹' {false} = ({x : α | g x = true})ᶜ by ext x; simp [Bool.not_eq_true]]
    exact hg.compl
  · exact hg

private lemma measurable_discrete_prod_real {P κ : Type*} [MeasurableSpace P]
    [Countable κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
    (K : P → κ) (hK : Measurable K) (f : κ → ℝ → Bool)
    (hf : ∀ k, MeasurableSet {u : ℝ | f k u = true}) :
    Measurable (fun p : P × ℝ ↦ f (K p.1) p.2) := by
  refine measurable_bool_of_measurableSet ?_
  rw [show {p : P × ℝ | f (K p.1) p.2 = true} =
      ⋃ k : κ, (K ∘ Prod.fst) ⁻¹' {k} ∩ Prod.snd ⁻¹' {u : ℝ | f k u = true} by
    ext ⟨p, u⟩; simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage,
      Function.comp_apply, mem_singleton_iff]
    exact ⟨fun h ↦ ⟨K p, rfl, h⟩, fun ⟨_, h, hu⟩ ↦ h ▸ hu⟩]
  exact MeasurableSet.iUnion fun k ↦
    ((hK.comp measurable_fst) (measurableSet_singleton k)).inter (measurable_snd (hf k))

private lemma measureReal_eq_sum_fiber {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) [IsFiniteMeasure P] (f : Ω → ι) (s : Set Ω)
    (hs : ∀ i : ι, MeasurableSet (s ∩ {ω | f ω = i})) :
    P.real s = ∑ i : ι, P.real (s ∩ {ω | f ω = i}) := by
  have heq : s = ⋃ i : ι, (s ∩ {ω | f ω = i}) := by ext ω; simp
  have hdisj : Pairwise fun i j : ι ↦ Disjoint (s ∩ {ω | f ω = i}) (s ∩ {ω | f ω = j}) :=
    fun _ _ hij ↦ disjoint_left.mpr fun _ ⟨_, hi⟩ ⟨_, hj⟩ ↦ hij (hi.symm.trans hj)
  rw [Measure.real_def]; conv_lhs => rw [heq]
  rw [measure_iUnion hdisj hs, tsum_fintype, ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]; rfl

private lemma pi_subset_eq {V : Type*} [Fintype V] {𝒰 : V → Type*} [∀ v, MeasurableSpace (𝒰 v)]
    (μ : ∀ v, Measure (𝒰 v)) [∀ v, IsProbabilityMeasure (μ v)] {T : Set (∀ v, 𝒰 v)}
    (S : Finset V) (s : ∀ v, Set (𝒰 v)) (hs : ∀ v ∉ S, s v = univ)
    (hT : ∀ ω, ω ∈ T ↔ ∀ v ∈ S, ω v ∈ s v) : Measure.pi μ T = ∏ v ∈ S, μ v (s v) := by
  classical
  have heq : T = univ.pi s := by
    ext ω; rw [hT, mem_univ_pi]
    exact ⟨fun h v ↦ by by_cases hv : v ∈ S; exacts [h v hv, (hs v hv).symm ▸ trivial],
      fun h v _ ↦ h v⟩
  rw [heq, Measure.pi_pi]
  exact (Finset.prod_subset (Finset.subset_univ S) fun v _ hv ↦ by
    rw [hs v hv, measure_univ]).symm

private lemma pi_one_eq {V : Type*} [Fintype V] {𝒰 : V → Type*} [∀ v, MeasurableSpace (𝒰 v)]
    (μ : ∀ v, Measure (𝒰 v)) [∀ v, IsProbabilityMeasure (μ v)] {T : Set (∀ v, 𝒰 v)}
    (v₀ : V) (s₀ : Set (𝒰 v₀)) (hT : ∀ ω, ω ∈ T ↔ ω v₀ ∈ s₀) : Measure.pi μ T = μ v₀ s₀ := by
  classical
  simpa [Function.update_self] using pi_subset_eq μ {v₀}
    (Function.update (fun _ ↦ univ) v₀ s₀)
    (fun v hv ↦ Function.update_of_ne (Finset.notMem_singleton.mp hv) _ _)
    (fun ω ↦ (hT ω).trans (by simp [Function.update_self]))

private lemma pi_one_real {V : Type*} [Fintype V] {𝒰 : V → Type*} [∀ v, MeasurableSpace (𝒰 v)]
    (μ : ∀ v, Measure (𝒰 v)) [∀ v, IsProbabilityMeasure (μ v)] {T : Set (∀ v, 𝒰 v)}
    (v₀ : V) (s₀ : Set (𝒰 v₀)) (hT : ∀ ω, ω ∈ T ↔ ω v₀ ∈ s₀) :
    (Measure.pi μ).real T = (μ v₀).real s₀ := by rw [Measure.real_def, pi_one_eq μ v₀ s₀ hT]; rfl

private lemma pi_two_eq {V : Type*} [Fintype V] {𝒰 : V → Type*} [∀ v, MeasurableSpace (𝒰 v)]
    (μ : ∀ v, Measure (𝒰 v)) [∀ v, IsProbabilityMeasure (μ v)] {T : Set (∀ v, 𝒰 v)} {v₀ v₁ : V}
    (hne : v₀ ≠ v₁) (s₀ : Set (𝒰 v₀)) (s₁ : Set (𝒰 v₁))
    (hT : ∀ ω, ω ∈ T ↔ ω v₀ ∈ s₀ ∧ ω v₁ ∈ s₁) : Measure.pi μ T = μ v₀ s₀ * μ v₁ s₁ := by
  classical
  let f := Function.update (Function.update (fun _ ↦ univ) v₁ s₁) v₀ s₀
  have h := pi_subset_eq μ {v₀, v₁} f
    (fun v hv ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv; simp [f, hv.1, hv.2])
    (fun ω ↦ (hT ω).trans (by simp [f, hne.symm]))
  simpa [f, Finset.prod_pair hne, hne.symm] using h

private lemma pi_two_real {V : Type*} [Fintype V] {𝒰 : V → Type*} [∀ v, MeasurableSpace (𝒰 v)]
    (μ : ∀ v, Measure (𝒰 v)) [∀ v, IsProbabilityMeasure (μ v)] {T : Set (∀ v, 𝒰 v)} {v₀ v₁ : V}
    (hne : v₀ ≠ v₁) (s₀ : Set (𝒰 v₀)) (s₁ : Set (𝒰 v₁))
    (hT : ∀ ω, ω ∈ T ↔ ω v₀ ∈ s₀ ∧ ω v₁ ∈ s₁) :
    (Measure.pi μ).real T = (μ v₀).real s₀ * (μ v₁).real s₁ := by
  rw [Measure.real_def, pi_two_eq μ hne s₀ s₁ hT, ENNReal.toReal_mul]; rfl

private lemma pi_three_real {V : Type*} [Fintype V] {𝒰 : V → Type*} [∀ v, MeasurableSpace (𝒰 v)]
    (μ : ∀ v, Measure (𝒰 v)) [∀ v, IsProbabilityMeasure (μ v)] {T : Set (∀ v, 𝒰 v)}
    {v₀ v₁ v₂ : V} (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h12 : v₁ ≠ v₂)
    (s₀ : Set (𝒰 v₀)) (s₁ : Set (𝒰 v₁)) (s₂ : Set (𝒰 v₂))
    (hT : ∀ ω, ω ∈ T ↔ ω v₀ ∈ s₀ ∧ ω v₁ ∈ s₁ ∧ ω v₂ ∈ s₂) :
    (Measure.pi μ).real T = (μ v₀).real s₀ * (μ v₁).real s₁ * (μ v₂).real s₂ := by
  classical
  let f := Function.update (Function.update (Function.update (fun _ ↦ univ) v₂ s₂) v₁ s₁) v₀ s₀
  have h := pi_subset_eq μ {v₀, v₁, v₂} f
    (fun v hv ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      simp [f, hv.1, hv.2.1, hv.2.2])
    (fun ω ↦ (hT ω).trans (by simp [f, h01.symm, h02.symm, h12.symm]))
  rw [Measure.real_def, h, ENNReal.toReal_prod, Finset.prod_insert (by simp [h01, h02]),
    Finset.prod_pair h12]
  simp [f, h01.symm, h02.symm, h12.symm, mul_assoc, Measure.real_def]

private lemma pi_preimage_singleton_ne_zero {V : Type*} [Fintype V] {𝒰 : V → Type*}
    [∀ v, MeasurableSpace (𝒰 v)] (μ : ∀ v, Measure (𝒰 v)) [∀ v, IsProbabilityMeasure (μ v)]
    (v₀ : V) {f : (∀ v, 𝒰 v) → 𝒰 v₀} (hf : ∀ ω, f ω = ω v₀) {x : 𝒰 v₀}
    (hx : μ v₀ {x} ≠ 0) : Measure.pi μ {ω | f ω = x} ≠ 0 := by
  rw [pi_one_eq μ v₀ {x} fun ω ↦ by simp [hf ω]]; exact hx

private lemma pi_preimage_singleton_real {V : Type*} [Fintype V] {𝒰 : V → Type*}
    [∀ v, MeasurableSpace (𝒰 v)] (μ : ∀ v, Measure (𝒰 v)) [∀ v, IsProbabilityMeasure (μ v)]
    (v₀ : V) {f : (∀ v, 𝒰 v) → 𝒰 v₀} (hf : ∀ ω, f ω = ω v₀) (x : 𝒰 v₀) :
    (Measure.pi μ).real {ω | f ω = x} = (μ v₀).real {x} :=
  pi_one_real μ v₀ {x} fun ω ↦ by simp [hf ω]

private lemma potentialResponse_notMem {V : Type*} [Finite V] {α 𝒰 : V → Type*}
    (M : StructuralSCM α 𝒰) (S : Set V) (val : ∀ v : S, α v.1) (u : ∀ v, 𝒰 v)
    {v : V} (hv : v ∉ S) :
    M.potentialResponse S val u v = M.mech v (fun w ↦ M.potentialResponse S val u w.1) (u v) := by
  rw [StructuralSCM.potentialResponse_apply, StructuralSCM.eval_eq]
  exact dite_eq_right (c := v ∈ S) (h := Classical.propDecidable _) hv

private lemma doVertexResponse_ne {V : Type*} [Finite V] {α 𝒰 : V → Type*}
    (M : StructuralSCM α 𝒰) (x : V) (a : α x) (u : ∀ v, 𝒰 v) {v : V} (hv : v ≠ x) :
    M.doVertexResponse x a u v = M.mech v (fun w ↦ M.doVertexResponse x a u w.1) (u v) := by
  rw [StructuralSCM.doVertexResponse_apply, StructuralSCM.eval_eq]
  exact dite_eq_right (c := v ∈ ({x} : Set V)) (h := Classical.propDecidable _) hv

private lemma notMem_ancestorSet_singleton_of_isSource {V : Type*} (G : Digraph V) {x v : V}
    (hx : x ≠ v) (hv : G.IsSource v) : x ∉ G.ancestorSet {v} := by
  intro hm; rcases G.mem_ancestorSet_iff.mp hm with ⟨t, ht, hxt⟩
  rw [mem_singleton_iff] at ht; subst ht
  cases hxt with | refl => exact hx rfl | tail _ hadj => exact hv _ hadj

end MeasureHelpers

section ExogenousSpaces

private abbrev exog4 (T0 : Type) (N M_dim : ℕ) (v : Fin 4) : Type :=
  Nat.casesOn v.val T0
    (fun m ↦ Nat.casesOn m ℝ (fun k ↦ Nat.casesOn k (Fin (N + 1)) (fun _ ↦ Fin (M_dim + 1))))

@[instance_reducible]
private def exog4Meas (T0 : Type) [MeasurableSpace T0] (N M_dim : ℕ) (v : Fin 4) :
    MeasurableSpace (exog4 T0 N M_dim v) :=
  match v with
  | ⟨0, _⟩ => ‹MeasurableSpace T0› | ⟨1, _⟩ => (inferInstance : MeasurableSpace ℝ)
  | ⟨2, _⟩ => (inferInstance : MeasurableSpace (Fin (N + 1)))
  | ⟨3, _⟩ => (inferInstance : MeasurableSpace (Fin (M_dim + 1)))
  | ⟨_ + 4, h⟩ => absurd h (by omega)

private noncomputable def exog4Measure {T0 : Type} [MeasurableSpace T0]
    {N M_dim : ℕ} (μ0 : Measure T0) {py : Fin (N + 1) → ℝ} {pC : Fin (M_dim + 1) → ℝ}
    (hpy : IsProbDist py) (hpC : IsProbDist pC) (v : Fin 4) :
    @Measure (exog4 T0 N M_dim v) (exog4Meas T0 N M_dim v) :=
  match v with
  | ⟨0, _⟩ => (μ0 : Measure T0) | ⟨1, _⟩ => (unitIntervalMeasure : Measure ℝ)
  | ⟨2, _⟩ => (finMeasure hpy : Measure (Fin (N + 1)))
  | ⟨3, _⟩ => (finMeasure hpC : Measure (Fin (M_dim + 1))) | ⟨_ + 4, h⟩ => absurd h (by omega)

private lemma exog4Measure_isProb {T0 : Type} [MeasurableSpace T0] {N M_dim : ℕ}
    (μ0 : Measure T0) [IsProbabilityMeasure μ0] {py : Fin (N + 1) → ℝ} {pC : Fin (M_dim + 1) → ℝ}
    (hpy : IsProbDist py) (hpC : IsProbDist pC) (v : Fin 4) :
    @IsProbabilityMeasure (exog4 T0 N M_dim v) (exog4Meas T0 N M_dim v)
      (exog4Measure μ0 hpy hpC v) := by
  rcases v with ⟨v, hv⟩; rcases v with _ | _ | _ | _ | _
  exacts [‹IsProbabilityMeasure μ0›, isProbabilityMeasure_unitInterval,
    isProbabilityMeasure_finMeasure hpy, isProbabilityMeasure_finMeasure hpC, by omega]

private abbrev colExog (N : ℕ) (v : Fin 3) : Type := exog4 Bool N 0 ⟨v.val, by omega⟩

@[instance_reducible]
private def colExogMeas (N : ℕ) (v : Fin 3) : MeasurableSpace (colExog N v) :=
  exog4Meas Bool N 0 ⟨v.val, by omega⟩

private noncomputable def colMeasure {N : ℕ} {px : ℝ} {py : Fin (N + 1) → ℝ}
    (hpx : IsProbDist (boolDist px)) (hpy : IsProbDist py) (v : Fin 3) :
    @Measure (colExog N v) (colExogMeas N v) :=
  exog4Measure (finMeasure hpx) hpy (isProbDist_iff.mpr ⟨fun _ ↦ zero_le_one, by simp⟩)
    ⟨v.val, by omega⟩

private lemma colMeasure_isProb {N : ℕ} {px : ℝ} {py : Fin (N + 1) → ℝ}
    (hpx : IsProbDist (boolDist px)) (hpy : IsProbDist py) (v : Fin 3) :
    @IsProbabilityMeasure (colExog N v) (colExogMeas N v) (colMeasure hpx hpy v) := by
  have _ := isProbabilityMeasure_finMeasure hpx
  exact exog4Measure_isProb (finMeasure hpx) hpy _ ⟨v.val, by omega⟩

end ExogenousSpaces

section ColliderRealization

private lemma vStruct_mem_01 : (0 : Fin 3) ∈ vStructureGraph.inNeighborSet 1 :=
  (Digraph.mem_inNeighborSet_iff.trans (vStructureGraph_adj 0 1)).mpr (Or.inl ⟨rfl, rfl⟩)

private lemma vStruct_mem_21 : (2 : Fin 3) ∈ vStructureGraph.inNeighborSet 1 :=
  (Digraph.mem_inNeighborSet_iff.trans (vStructureGraph_adj 2 1)).mpr (Or.inr ⟨rfl, rfl⟩)

private noncomputable def colSCM (N : ℕ) (z : Bool → Fin (N + 1) → ℝ) (isLower : Bool) :
    StructuralSCM (colliderCarrier N) (colExog N) where
  graph := vStructureGraph
  acyclic := isAcyclic_vStructureGraph
  mech v := match v with
    | ⟨0, _⟩ => fun _ (u₀ : Bool) ↦ u₀
    | ⟨1, _⟩ => fun p (u₁ : ℝ) ↦ couple isLower (z true (p ⟨2, vStruct_mem_21⟩))
        (z false (p ⟨2, vStruct_mem_21⟩)) u₁ (p ⟨0, vStruct_mem_01⟩)
    | ⟨2, _⟩ => fun _ (u₂ : Fin (N + 1)) ↦ u₂ | ⟨_ + 3, h⟩ => absurd h (by omega)

private lemma colSCM_potentialResponse_one {N : ℕ} (z : Bool → Fin (N + 1) → ℝ) (isLower : Bool)
    (x : Bool) (y : Fin (N + 1)) (ω : ∀ v : Fin 3, colExog N v) :
    (colSCM N z isLower).potentialResponse ({0, 2} : Set (Fin 3))
        (fun w ↦ colliderVal x y w.1) ω 1 = couple isLower (z true y) (z false y) (ω 1) x := by
  rw [potentialResponse_notMem _ _ _ _ (by simp)]
  let R := (colSCM N z isLower).potentialResponse ({0, 2} : Set (Fin 3))
    (fun w ↦ colliderVal x y w.1) ω
  change couple isLower (z true (R 2)) (z false (R 2)) (ω 1) (R 0) = _
  rw [show R 2 = y from StructuralSCM.potentialResponse_mem _ _ _ _ (Or.inr rfl),
    show R 0 = x from StructuralSCM.potentialResponse_mem _ _ _ _ (Or.inl rfl)]

private lemma colSCM_doVertexResponse_one {N : ℕ} (z : Bool → Fin (N + 1) → ℝ) (isLower : Bool)
    (x : Bool) (ω : ∀ v : Fin 3, colExog N v) :
    (colSCM N z isLower).doVertexResponse 0 x ω 1 =
      couple isLower (z true (ω 2)) (z false (ω 2)) (ω 1) x := by
  let R := (colSCM N z isLower).doVertexResponse 0 x ω
  have h2 : R 2 = ω 2 :=
    ((colSCM N z isLower).doVertexResponse_eq_eval_of_notMem_ancestorSet 0 x ω (v := 2)
      (notMem_ancestorSet_singleton_of_isSource _ (by decide) isSource_vStructureGraph.2.1)).trans
      ((colSCM N z isLower).eval_source ω isSource_vStructureGraph.2.1)
  rw [doVertexResponse_ne _ _ _ _ (by decide)]
  change couple isLower (z true (R 2)) (z false (R 2)) (ω 1) (R 0) = _
  rw [show R 0 = x from StructuralSCM.doVertexResponse_self _ _ _ _, h2]

/-- Constructive `ColliderSCM` realization for any parameters $p_x \in (0, 1)$, $p_{y_i} > 0$
with $\sum p_{y_i} = 1$, and $z(b, i) \in [0, 1]$, attaining either the lower (`isLower = true`) or
upper (`isLower = false`) Dawid bound on `S.pns`. -/
theorem exists_colliderSCM_realization {N : ℕ} {px : ℝ} {py : Fin (N + 1) → ℝ}
    {z : Bool → Fin (N + 1) → ℝ}
    (hpx0 : 0 < px) (hpx1 : px < 1)
    (hpy0 : ∀ i, 0 < py i) (hpy1 : ∑ i : Fin (N + 1), py i = 1)
    (hz : ∀ b i, 0 ≤ z b i ∧ z b i ≤ 1) (isLower : Bool) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (𝒰 : Fin 3 → Type)
      (_ : ∀ v, MeasurableSpace (𝒰 v)) (S : ColliderSCM N Ω 𝒰),
      S.pX = px ∧ (∀ i, S.pY i = py i) ∧ (∀ b i, S.zCond b i = z b i) ∧
        S.pns = if isLower then deltaOfCond N py z else S.pT true - gammaOfCond N py z := by
  let _ := colExogMeas N; let _ : MeasurableSpace (∀ v : Fin 3, colExog N v) := MeasurableSpace.pi
  have hpx_dist := isProbDist_boolDist hpx0.le hpx1.le
  have hpy_dist := isProbDist_of_pos hpy0 hpy1
  let μ := colMeasure (N := N) hpx_dist hpy_dist
  have _ : ∀ v, IsProbabilityMeasure (μ v) := colMeasure_isProb hpx_dist hpy_dist
  have hmech : ∀ v : Fin 3, Measurable
      (fun p : (∀ w : (colSCM N z isLower).graph.inNeighborSet v, colliderCarrier N w.1) ×
        colExog N v ↦ (colSCM N z isLower).mech v p.1 p.2) := by
    intro v; rcases v with ⟨v, hv⟩; match v with
    | 0 | 2 => exact measurable_snd
    | 1 =>
      let K : (∀ w : vStructureGraph.inNeighborSet 1, colliderCarrier N w.1) →
          Bool × Fin (N + 1) := fun pa ↦ (pa ⟨0, vStruct_mem_01⟩, pa ⟨2, vStruct_mem_21⟩)
      exact measurable_discrete_prod_real K ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
        (fun bi u ↦ couple isLower (z true bi.2) (z false bi.2) u bi.1) fun ⟨_, _⟩ ↦
          measurableSet_couple isLower _ _ _
    | _ + 3 => omega
  have hev0 (ω) : (colSCM N z isLower).eval ω 0 = ω 0 :=
    (colSCM N z isLower).eval_source ω isSource_vStructureGraph.1
  have hev2 (ω) : (colSCM N z isLower).eval ω 2 = ω 2 :=
    (colSCM N z isLower).eval_source ω isSource_vStructureGraph.2.1
  let S : ColliderSCM N (∀ v : Fin 3, colExog N v) (colExog N) :=
    { M := colSCM N z isLower, graph_eq := rfl, P := Measure.pi μ, prob := inferInstance,
      U := fun v ω ↦ ω v, U_meas := fun v ↦ measurable_pi_apply v,
      U_indep := iIndepFun_pi (μ := μ) (X := fun _ x ↦ x) (fun _ ↦ aemeasurable_id),
      mech_meas := hmech,
      posX := fun b ↦ pi_preimage_singleton_ne_zero μ 0 hev0
        (finMeasure_singleton_ne_zero hpx_dist (by cases b <;> simp [boolDist] <;> linarith)),
      posY := fun y ↦ pi_preimage_singleton_ne_zero μ 2 hev2
        (finMeasure_singleton_ne_zero hpy_dist (hpy0 y)) }
  have hpX : S.pX = px := by
    rw [ColliderSCM.pX_def, show S.P = Measure.pi μ from rfl,
      pi_preimage_singleton_real μ 0 (fun ω ↦ (S.X_def ω).trans (hev0 ω)) true,
      show (μ 0).real {true} = (finMeasure hpx_dist).real {true} from rfl]
    simpa [boolDist] using finMeasure_real_singleton hpx_dist true
  have hpY (i : Fin (N + 1)) : S.pY i = py i := by
    rw [ColliderSCM.pY_def, show S.P = Measure.pi μ from rfl,
      pi_preimage_singleton_real μ 2 (fun ω ↦ (S.Y_def ω).trans (hev2 ω)) i]
    exact finMeasure_real_singleton hpy_dist i
  have hzCond (b : Bool) (i : Fin (N + 1)) : S.zCond b i = z b i := by
    rw [S.zCond_eq_Z_joint b i, show S.P = Measure.pi μ from rfl,
      pi_one_real μ (1 : Fin 3) {u : ℝ | couple isLower (z true i) (z false i) u b = true}
        (fun ω ↦ by simp only [ColliderSCM.Z_joint_def, S, colSCM_potentialResponse_one]; rfl),
      show (μ 1).real _ = unitIntervalMeasure.real _ from rfl,
      unitIntervalMeasure_real_couple_bool isLower (fun b' ↦ hz b' i) b]
  have hpns : S.pns = if isLower then deltaOfCond N py z else S.pT true - gammaOfCond N py z := by
    rw [ColliderSCM.pns_def, probNecessitySufficiency_def,
      measureReal_eq_sum_fiber S.P S.Y {ω | S.Z_cf true ω = true ∧ S.Z_cf false ω = false}
        fun i ↦ ((S.measurable_Z_cf true (measurableSet_singleton true)).inter
          (S.measurable_Z_cf false (measurableSet_singleton false))).inter
          (S.measurable_Y (measurableSet_singleton i))]
    have hterm (i : Fin (N + 1)) :
        S.P.real ({ω | S.Z_cf true ω = true ∧ S.Z_cf false ω = false} ∩ {ω | S.Y ω = i}) =
          py i * unitIntervalMeasure.real (couplePnsSet isLower (z true i) (z false i)) := by
      rw [show S.P = Measure.pi μ from rfl,
        pi_two_real μ (v₀ := (1 : Fin 3)) (v₁ := (2 : Fin 3)) (by decide)
          (couplePnsSet isLower (z true i) (z false i)) ({i} : Set (Fin (N + 1))) (fun ω ↦ by
            simp only [ColliderSCM.Z_cf_def, ColliderSCM.Y_def, S, colSCM_doVertexResponse_one,
              hev2, couplePnsSet, mem_inter_iff, mem_ofPred_eq, mem_singleton_iff]
            exact ⟨fun ⟨h, h2⟩ ↦ ⟨h2 ▸ h, h2⟩, fun ⟨h, h2⟩ ↦ ⟨h2 ▸ h, h2⟩⟩),
        show (μ 2).real {i} = (finMeasure hpy_dist).real {i} from rfl,
        finMeasure_real_singleton hpy_dist i, mul_comm]; rfl
    simp_rw [hterm, couple_pns_sum Finset.univ py z hz isLower]; cases isLower
    · simp only [Bool.false_eq_true, ↓reduceIte, gammaOfCond_def]
      rw [S.pT_eq_sum true]; congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hpY i, hzCond true i]
    · simp only [↓reduceIte, deltaOfCond_def]
  exact ⟨∀ v : Fin 3, colExog N v, inferInstance, colExog N, colExogMeas N, S,
    hpX, hpY, hzCond, hpns⟩

end ColliderRealization

section TridentRealizations

private lemma measurable_couple_trident {N M_dim : ℕ} (G : Digraph (Fin 4))
    (h0 : (0 : Fin 4) ∈ G.inNeighborSet 1) (h2 : (2 : Fin 4) ∈ G.inNeighborSet 1)
    (h3 : (3 : Fin 4) ∈ G.inNeighborSet 1) (z : Bool → Fin (N + 1) → Fin (M_dim + 1) → ℝ)
    (isLower : Bool) :
    Measurable (fun p : (∀ w : G.inNeighborSet 1, tridentCarrier N M_dim w.1) × ℝ ↦
      couple isLower (z true (p.1 ⟨2, h2⟩) (p.1 ⟨3, h3⟩))
        (z false (p.1 ⟨2, h2⟩) (p.1 ⟨3, h3⟩)) p.2 (p.1 ⟨0, h0⟩)) :=
  let K : (∀ w : G.inNeighborSet 1, tridentCarrier N M_dim w.1) →
      Bool × Fin (N + 1) × Fin (M_dim + 1) := fun pa ↦ (pa ⟨0, h0⟩, pa ⟨2, h2⟩, pa ⟨3, h3⟩)
  measurable_discrete_prod_real K
    ((measurable_pi_apply _).prodMk ((measurable_pi_apply _).prodMk (measurable_pi_apply _)))
    (fun bic u ↦ couple isLower (z true bic.2.1 bic.2.2) (z false bic.2.1 bic.2.2) u bic.1)
    fun ⟨_, _, _⟩ ↦ measurableSet_couple isLower _ _ _

private lemma tri_mem_01 : (0 : Fin 4) ∈ tridentGraph.inNeighborSet 1 :=
  (Digraph.mem_inNeighborSet_iff.trans (tridentGraph_adj 0 1)).mpr ⟨Or.inl rfl, rfl⟩

private lemma tri_mem_21 : (2 : Fin 4) ∈ tridentGraph.inNeighborSet 1 :=
  (Digraph.mem_inNeighborSet_iff.trans (tridentGraph_adj 2 1)).mpr ⟨Or.inr (Or.inl rfl), rfl⟩

private lemma tri_mem_31 : (3 : Fin 4) ∈ tridentGraph.inNeighborSet 1 :=
  (Digraph.mem_inNeighborSet_iff.trans (tridentGraph_adj 3 1)).mpr ⟨Or.inr (Or.inr rfl), rfl⟩

private noncomputable def triSCM (N M_dim : ℕ) (z : Bool → Fin (N + 1) → Fin (M_dim + 1) → ℝ)
    (isLower : Bool) : StructuralSCM (tridentCarrier N M_dim) (exog4 Bool N M_dim) where
  graph := tridentGraph
  acyclic := isAcyclic_tridentGraph
  mech v := match v with
    | ⟨0, _⟩ => fun _ (u₀ : Bool) ↦ u₀
    | ⟨1, _⟩ => fun p (u₁ : ℝ) ↦ couple isLower (z true (p ⟨2, tri_mem_21⟩) (p ⟨3, tri_mem_31⟩))
        (z false (p ⟨2, tri_mem_21⟩) (p ⟨3, tri_mem_31⟩)) u₁ (p ⟨0, tri_mem_01⟩)
    | ⟨2, _⟩ => fun _ (u₂ : Fin (N + 1)) ↦ u₂ | ⟨3, _⟩ => fun _ (u₃ : Fin (M_dim + 1)) ↦ u₃
    | ⟨_ + 4, h⟩ => absurd h (by omega)

private lemma triSCM_potentialResponse_one {N M_dim : ℕ}
    (z : Bool → Fin (N + 1) → Fin (M_dim + 1) → ℝ) (isLower : Bool)
    (x : Bool) (y : Fin (N + 1)) (c : Fin (M_dim + 1)) (ω : ∀ v : Fin 4, exog4 Bool N M_dim v) :
    (triSCM N M_dim z isLower).potentialResponse ({0, 2, 3} : Set (Fin 4))
        (fun w ↦ tridentVal x y c w.1) ω 1 = couple isLower (z true y c) (z false y c) (ω 1) x := by
  rw [potentialResponse_notMem _ _ _ _ (by simp)]
  let R := (triSCM N M_dim z isLower).potentialResponse ({0, 2, 3} : Set (Fin 4))
    (fun w ↦ tridentVal x y c w.1) ω
  change couple isLower (z true (R 2) (R 3)) (z false (R 2) (R 3)) (ω 1) (R 0) = _
  rw [show R 2 = y from StructuralSCM.potentialResponse_mem _ _ _ _ (Or.inr (Or.inl rfl)),
    show R 3 = c from StructuralSCM.potentialResponse_mem _ _ _ _ (Or.inr (Or.inr rfl)),
    show R 0 = x from StructuralSCM.potentialResponse_mem _ _ _ _ (Or.inl rfl)]

private lemma triSCM_doVertexResponse_one {N M_dim : ℕ}
    (z : Bool → Fin (N + 1) → Fin (M_dim + 1) → ℝ) (isLower : Bool)
    (x : Bool) (ω : ∀ v : Fin 4, exog4 Bool N M_dim v) :
    (triSCM N M_dim z isLower).doVertexResponse 0 x ω 1 =
      couple isLower (z true (ω 2) (ω 3)) (z false (ω 2) (ω 3)) (ω 1) x := by
  let R := (triSCM N M_dim z isLower).doVertexResponse 0 x ω
  have h2 : R 2 = ω 2 :=
    ((triSCM N M_dim z isLower).doVertexResponse_eq_eval_of_notMem_ancestorSet 0 x ω (v := 2)
      (notMem_ancestorSet_singleton_of_isSource _ (by decide) isSource_tridentGraph.2.1)).trans
      ((triSCM N M_dim z isLower).eval_source ω isSource_tridentGraph.2.1)
  have h3 : R 3 = ω 3 :=
    ((triSCM N M_dim z isLower).doVertexResponse_eq_eval_of_notMem_ancestorSet 0 x ω (v := 3)
      (notMem_ancestorSet_singleton_of_isSource _ (by decide) isSource_tridentGraph.2.2.1)).trans
      ((triSCM N M_dim z isLower).eval_source ω isSource_tridentGraph.2.2.1)
  rw [doVertexResponse_ne _ _ _ _ (by decide)]
  change couple isLower (z true (R 2) (R 3)) (z false (R 2) (R 3)) (ω 1) (R 0) = _
  rw [show R 0 = x from StructuralSCM.doVertexResponse_self _ _ _ _, h2, h3]

/-- Constructive `TridentSCM` realization for any parameters $p_x \in (0, 1)$, $p_{y_i} > 0$,
$p_c > 0$, and $z(b, i, c) \in [0, 1]$, attaining either the lower (`isLower = true`) or upper
(`isLower = false`) stratified Dawid bound on `S.pns`. -/
theorem exists_tridentSCM_realization {N M_dim : ℕ} {px : ℝ} {py : Fin (N + 1) → ℝ}
    {pC : Fin (M_dim + 1) → ℝ} {z : Bool → Fin (N + 1) → Fin (M_dim + 1) → ℝ}
    (hpx0 : 0 < px) (hpx1 : px < 1)
    (hpy0 : ∀ i, 0 < py i) (hpy1 : ∑ i : Fin (N + 1), py i = 1)
    (hpC0 : ∀ c, 0 < pC c) (hpC1 : ∑ c : Fin (M_dim + 1), pC c = 1)
    (hz : ∀ b i c, 0 ≤ z b i c ∧ z b i c ≤ 1) (isLower : Bool) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (𝒰 : Fin 4 → Type)
      (_ : ∀ v, MeasurableSpace (𝒰 v)) (S : TridentSCM N M_dim Ω 𝒰),
      S.pX = px ∧ (∀ i, S.pY i = py i) ∧ (∀ c, S.pC c = pC c) ∧
        (∀ b i c, S.zCond b i c = z b i c) ∧
        S.pns =
          if isLower then
            ∑ c : Fin (M_dim + 1), pC c * deltaOfCond N py (fun b i ↦ z b i c)
          else
            S.pT true - ∑ c : Fin (M_dim + 1), pC c * gammaOfCond N py (fun b i ↦ z b i c) := by
  let _ := exog4Meas Bool N M_dim
  let _ : MeasurableSpace (∀ v : Fin 4, exog4 Bool N M_dim v) := MeasurableSpace.pi
  have hpx_dist := isProbDist_boolDist hpx0.le hpx1.le
  have hpy_dist := isProbDist_of_pos hpy0 hpy1
  have hpC_dist := isProbDist_of_pos hpC0 hpC1
  have _ := isProbabilityMeasure_finMeasure hpx_dist
  let μ := exog4Measure (N := N) (M_dim := M_dim) (finMeasure hpx_dist) hpy_dist hpC_dist
  have _ : ∀ v, IsProbabilityMeasure (μ v) :=
    exog4Measure_isProb (finMeasure hpx_dist) hpy_dist hpC_dist
  have hmech : ∀ v : Fin 4, Measurable
      (fun p : (∀ w : (triSCM N M_dim z isLower).graph.inNeighborSet v,
          tridentCarrier N M_dim w.1) × exog4 Bool N M_dim v ↦
        (triSCM N M_dim z isLower).mech v p.1 p.2) := by
    intro v; rcases v with ⟨v, hv⟩; match v with
    | 0 | 2 | 3 => exact measurable_snd
    | 1 => exact measurable_couple_trident tridentGraph tri_mem_01 tri_mem_21 tri_mem_31 z isLower
    | _ + 4 => omega
  have hev0 (ω) : (triSCM N M_dim z isLower).eval ω 0 = ω 0 :=
    (triSCM N M_dim z isLower).eval_source ω isSource_tridentGraph.1
  have hev2 (ω) : (triSCM N M_dim z isLower).eval ω 2 = ω 2 :=
    (triSCM N M_dim z isLower).eval_source ω isSource_tridentGraph.2.1
  have hev3 (ω) : (triSCM N M_dim z isLower).eval ω 3 = ω 3 :=
    (triSCM N M_dim z isLower).eval_source ω isSource_tridentGraph.2.2.1
  let S : TridentSCM N M_dim (∀ v : Fin 4, exog4 Bool N M_dim v) (exog4 Bool N M_dim) :=
    { M := triSCM N M_dim z isLower, graph_eq := rfl, P := Measure.pi μ, prob := inferInstance,
      U := fun v ω ↦ ω v, U_meas := fun v ↦ measurable_pi_apply v,
      U_indep := iIndepFun_pi (μ := μ) (X := fun _ x ↦ x) (fun _ ↦ aemeasurable_id),
      mech_meas := hmech,
      posX := fun b ↦ pi_preimage_singleton_ne_zero μ 0 hev0
        (finMeasure_singleton_ne_zero hpx_dist (by cases b <;> simp [boolDist] <;> linarith)),
      posY := fun y ↦ pi_preimage_singleton_ne_zero μ 2 hev2
        (finMeasure_singleton_ne_zero hpy_dist (hpy0 y)),
      posC := fun c ↦ pi_preimage_singleton_ne_zero μ 3 hev3
        (finMeasure_singleton_ne_zero hpC_dist (hpC0 c)) }
  have hpX : S.pX = px := by
    rw [TridentSCM.pX_def, show S.P = Measure.pi μ from rfl,
      pi_preimage_singleton_real μ 0 (fun ω ↦ (S.X_def ω).trans (hev0 ω)) true,
      show (μ 0).real {true} = (finMeasure hpx_dist).real {true} from rfl]
    simpa [boolDist] using finMeasure_real_singleton hpx_dist true
  have hpY (i : Fin (N + 1)) : S.pY i = py i := by
    rw [TridentSCM.pY_def, show S.P = Measure.pi μ from rfl,
      pi_preimage_singleton_real μ 2 (fun ω ↦ (S.Y_def ω).trans (hev2 ω)) i]
    exact finMeasure_real_singleton hpy_dist i
  have hpC (c : Fin (M_dim + 1)) : S.pC c = pC c := by
    rw [TridentSCM.pC_def, show S.P = Measure.pi μ from rfl,
      pi_preimage_singleton_real μ 3 (fun ω ↦ (S.C_def ω).trans (hev3 ω)) c]
    exact finMeasure_real_singleton hpC_dist c
  have hzCond (b : Bool) (i : Fin (N + 1)) (c : Fin (M_dim + 1)) : S.zCond b i c = z b i c := by
    rw [S.zCond_eq_Z_joint b i c, show S.P = Measure.pi μ from rfl,
      pi_one_real μ (1 : Fin 4) {u : ℝ | couple isLower (z true i c) (z false i c) u b = true}
        (fun ω ↦ by simp only [TridentSCM.Z_joint_def, S, triSCM_potentialResponse_one]; rfl),
      show (μ 1).real _ = unitIntervalMeasure.real _ from rfl,
      unitIntervalMeasure_real_couple_bool isLower (fun b' ↦ hz b' i c) b]
  have hpns : S.pns =
      if isLower then
        ∑ c : Fin (M_dim + 1), pC c * deltaOfCond N py (fun b i ↦ z b i c)
      else
        S.pT true - ∑ c : Fin (M_dim + 1), pC c * gammaOfCond N py (fun b i ↦ z b i c) := by
    rw [TridentSCM.pns_def, probNecessitySufficiency_def,
      measureReal_eq_sum_fiber S.P (fun ω ↦ (S.Y ω, S.C ω))
        {ω | S.Z_cf true ω = true ∧ S.Z_cf false ω = false} fun ic ↦
          ((S.measurable_Z_cf true (measurableSet_singleton true)).inter
            (S.measurable_Z_cf false (measurableSet_singleton false))).inter
            ((S.measurable_Y.prodMk S.measurable_C) (measurableSet_singleton ic))]
    have hterm (ic : Fin (N + 1) × Fin (M_dim + 1)) :
        S.P.real ({ω | S.Z_cf true ω = true ∧ S.Z_cf false ω = false} ∩
            {ω | (S.Y ω, S.C ω) = ic}) =
          pC ic.2 * (py ic.1 * unitIntervalMeasure.real
            (couplePnsSet isLower (z true ic.1 ic.2) (z false ic.1 ic.2))) := by
      rw [show S.P = Measure.pi μ from rfl,
        pi_three_real μ (v₀ := (1 : Fin 4)) (v₁ := (2 : Fin 4)) (v₂ := (3 : Fin 4))
          (by decide) (by decide) (by decide)
          (couplePnsSet isLower (z true ic.1 ic.2) (z false ic.1 ic.2))
          ({ic.1} : Set (Fin (N + 1))) ({ic.2} : Set (Fin (M_dim + 1))) (fun ω ↦ by
            simp only [TridentSCM.Z_cf_def, TridentSCM.Y_def, TridentSCM.C_def, S,
              triSCM_doVertexResponse_one, hev2, hev3, couplePnsSet, mem_inter_iff, mem_ofPred_eq,
              mem_singleton_iff, Prod.ext_iff]
            exact ⟨fun ⟨h, h2, h3⟩ ↦ ⟨h2 ▸ h3 ▸ h, h2, h3⟩,
              fun ⟨h, h2, h3⟩ ↦ ⟨h2 ▸ h3 ▸ h, h2, h3⟩⟩),
        show (μ 2).real {ic.1} = (finMeasure hpy_dist).real {ic.1} from rfl,
        show (μ 3).real {ic.2} = (finMeasure hpC_dist).real {ic.2} from rfl,
        finMeasure_real_singleton hpy_dist ic.1, finMeasure_real_singleton hpC_dist ic.2]
      change unitIntervalMeasure.real _ * py ic.1 * pC ic.2 = _; ring
    simp_rw [hterm, Fintype.sum_prod_type_right]
    have hinner (c : Fin (M_dim + 1)) :
        ∑ i : Fin (N + 1), pC c * (py i * unitIntervalMeasure.real
            (couplePnsSet isLower (z true i c) (z false i c))) =
          pC c * if isLower then deltaOfCond N py (fun b i ↦ z b i c)
            else (∑ i : Fin (N + 1), py i * z true i c) -
              gammaOfCond N py (fun b i ↦ z b i c) := by
      rw [← Finset.mul_sum, couple_pns_sum Finset.univ py (fun b i ↦ z b i c)
        (fun b i ↦ hz b i c) isLower, deltaOfCond_def, gammaOfCond_def]
    simp_rw [hinner]; cases isLower
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_sub, Finset.sum_sub_distrib]
      rw [S.pT_eq_sum_C true]; congr 1; refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [hpC c, S.pTC_eq_sum true c]; congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hpY i, hzCond true i c]
    · simp only [↓reduceIte]
  exact ⟨∀ v : Fin 4, exog4 Bool N M_dim v, inferInstance, exog4 Bool N M_dim,
    exog4Meas Bool N M_dim, S, hpX, hpY, hpC, hzCond, hpns⟩

private lemma conf_mem_30 : (3 : Fin 4) ∈ confoundedTridentGraph.inNeighborSet 0 :=
  (Digraph.mem_inNeighborSet_iff.trans (confoundedTridentGraph_adj 3 0)).mpr (Or.inl ⟨rfl, rfl⟩)

private lemma conf_mem_01 : (0 : Fin 4) ∈ confoundedTridentGraph.inNeighborSet 1 :=
  (Digraph.mem_inNeighborSet_iff.trans (confoundedTridentGraph_adj 0 1)).mpr
    (Or.inr ⟨Or.inl rfl, rfl⟩)

private lemma conf_mem_21 : (2 : Fin 4) ∈ confoundedTridentGraph.inNeighborSet 1 :=
  (Digraph.mem_inNeighborSet_iff.trans (confoundedTridentGraph_adj 2 1)).mpr
    (Or.inr ⟨Or.inr (Or.inl rfl), rfl⟩)

private lemma conf_mem_31 : (3 : Fin 4) ∈ confoundedTridentGraph.inNeighborSet 1 :=
  (Digraph.mem_inNeighborSet_iff.trans (confoundedTridentGraph_adj 3 1)).mpr
    (Or.inr ⟨Or.inr (Or.inr rfl), rfl⟩)

private noncomputable def confTriSCM (N M_dim : ℕ) (qx : Fin (M_dim + 1) → ℝ)
    (z : Bool → Fin (N + 1) → Fin (M_dim + 1) → ℝ) :
    StructuralSCM (tridentCarrier N M_dim) (exog4 ℝ N M_dim) where
  graph := confoundedTridentGraph
  acyclic := isAcyclic_confoundedTridentGraph
  mech v := match v with
    | ⟨0, _⟩ => fun p (u₀ : ℝ) ↦ decide (0 ≤ u₀ ∧ u₀ < qx (p ⟨3, conf_mem_30⟩))
    | ⟨1, _⟩ => fun p (u₁ : ℝ) ↦ couple true (z true (p ⟨2, conf_mem_21⟩) (p ⟨3, conf_mem_31⟩))
        (z false (p ⟨2, conf_mem_21⟩) (p ⟨3, conf_mem_31⟩)) u₁ (p ⟨0, conf_mem_01⟩)
    | ⟨2, _⟩ => fun _ (u₂ : Fin (N + 1)) ↦ u₂ | ⟨3, _⟩ => fun _ (u₃ : Fin (M_dim + 1)) ↦ u₃
    | ⟨_ + 4, h⟩ => absurd h (by omega)

private lemma confTriSCM_potentialResponse_one {N M_dim : ℕ} (qx : Fin (M_dim + 1) → ℝ)
    (z : Bool → Fin (N + 1) → Fin (M_dim + 1) → ℝ)
    (x : Bool) (y : Fin (N + 1)) (c : Fin (M_dim + 1)) (ω : ∀ v : Fin 4, exog4 ℝ N M_dim v) :
    (confTriSCM N M_dim qx z).potentialResponse ({0, 2, 3} : Set (Fin 4))
        (fun w ↦ tridentVal x y c w.1) ω 1 = couple true (z true y c) (z false y c) (ω 1) x := by
  rw [potentialResponse_notMem _ _ _ _ (by simp)]
  let R := (confTriSCM N M_dim qx z).potentialResponse ({0, 2, 3} : Set (Fin 4))
    (fun w ↦ tridentVal x y c w.1) ω
  change couple true (z true (R 2) (R 3)) (z false (R 2) (R 3)) (ω 1) (R 0) = _
  rw [show R 2 = y from StructuralSCM.potentialResponse_mem _ _ _ _ (Or.inr (Or.inl rfl)),
    show R 3 = c from StructuralSCM.potentialResponse_mem _ _ _ _ (Or.inr (Or.inr rfl)),
    show R 0 = x from StructuralSCM.potentialResponse_mem _ _ _ _ (Or.inl rfl)]

/-- Constructive `ConfoundedTridentSCM` realization for any parameters $q_x(c) \in (0, 1)$,
$p_{y_i} > 0$, $p_c > 0$, and $z(b, i, c) \in [0, 1]$. -/
theorem exists_confoundedTridentSCM_realization {N M_dim : ℕ}
    {qx : Fin (M_dim + 1) → ℝ} {py : Fin (N + 1) → ℝ}
    {pC : Fin (M_dim + 1) → ℝ} {z : Bool → Fin (N + 1) → Fin (M_dim + 1) → ℝ}
    (hqx : ∀ c, 0 < qx c ∧ qx c < 1)
    (hpy0 : ∀ i, 0 < py i) (hpy1 : ∑ i : Fin (N + 1), py i = 1)
    (hpC0 : ∀ c, 0 < pC c) (hpC1 : ∑ c : Fin (M_dim + 1), pC c = 1)
    (hz : ∀ b i c, 0 ≤ z b i c ∧ z b i c ≤ 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (𝒰 : Fin 4 → Type)
      (_ : ∀ v, MeasurableSpace (𝒰 v)) (E : ConfoundedTridentSCM N M_dim Ω 𝒰),
      (∀ i, E.pY i = py i) ∧ (∀ c, E.pC c = pC c) ∧
        (∀ c, E.pX_cond c = qx c) ∧ (∀ b i c, E.zCond b i c = z b i c) := by
  let _ := exog4Meas ℝ N M_dim
  let _ : MeasurableSpace (∀ v : Fin 4, exog4 ℝ N M_dim v) := MeasurableSpace.pi
  have hpy_dist := isProbDist_of_pos hpy0 hpy1
  have hpC_dist := isProbDist_of_pos hpC0 hpC1
  have _ := isProbabilityMeasure_unitInterval
  let μ := exog4Measure (N := N) (M_dim := M_dim) unitIntervalMeasure hpy_dist hpC_dist
  have _ : ∀ v, IsProbabilityMeasure (μ v) :=
    exog4Measure_isProb unitIntervalMeasure hpy_dist hpC_dist
  have hmech : ∀ v : Fin 4, Measurable
      (fun p : (∀ w : (confTriSCM N M_dim qx z).graph.inNeighborSet v,
          tridentCarrier N M_dim w.1) × exog4 ℝ N M_dim v ↦
        (confTriSCM N M_dim qx z).mech v p.1 p.2) := by
    intro v; rcases v with ⟨v, hv⟩; match v with
    | 0 =>
      let K : (∀ w : confoundedTridentGraph.inNeighborSet 0, tridentCarrier N M_dim w.1) →
          Fin (M_dim + 1) := fun pa ↦ pa ⟨3, conf_mem_30⟩
      exact measurable_discrete_prod_real K (measurable_pi_apply _)
        (fun c u ↦ decide (0 ≤ u ∧ u < qx c)) fun c ↦ by
          simp only [decide_eq_true_eq]; exact measurableSet_Ico
    | 1 =>
      exact measurable_couple_trident confoundedTridentGraph
        conf_mem_01 conf_mem_21 conf_mem_31 z true
    | 2 | 3 => exact measurable_snd
    | _ + 4 => omega
  have hev2 (ω) : (confTriSCM N M_dim qx z).eval ω 2 = ω 2 :=
    (confTriSCM N M_dim qx z).eval_source ω isSource_confoundedTridentGraph.1
  have hev3 (ω) : (confTriSCM N M_dim qx z).eval ω 3 = ω 3 :=
    (confTriSCM N M_dim qx z).eval_source ω isSource_confoundedTridentGraph.2.1
  have hev0 (ω) : (confTriSCM N M_dim qx z).eval ω 0 =
      decide (0 ≤ (show ℝ from ω 0) ∧ (show ℝ from ω 0) < qx (ω 3)) := by
    rw [StructuralSCM.eval_eq]
    change decide (0 ≤ (show ℝ from ω 0) ∧
      (show ℝ from ω 0) < qx ((confTriSCM N M_dim qx z).eval ω 3)) = _; rw [hev3]
  have hposXC (b : Bool) (c : Fin (M_dim + 1)) :
      Measure.pi μ {ω | (confTriSCM N M_dim qx z).eval (fun v ↦ ω v) 0 = b ∧
        (confTriSCM N M_dim qx z).eval (fun v ↦ ω v) 3 = c} ≠ 0 := by
    let sx : Set ℝ := if b then {u | 0 ≤ u ∧ u < qx c} else {u | ¬ (0 ≤ u ∧ u < qx c)}
    rw [pi_two_eq μ (v₀ := (0 : Fin 4)) (v₁ := (3 : Fin 4)) (by decide) sx
        ({c} : Set (Fin (M_dim + 1))) (fun ω ↦ by
          simp only [hev0, hev3, mem_ofPred_eq, mem_singleton_iff]
          change (decide (0 ≤ (show ℝ from ω 0) ∧ (show ℝ from ω 0) < qx (ω 3)) = b ∧
            ω 3 = c) ↔ (show ℝ from ω 0) ∈ sx ∧ ω 3 = c
          cases b <;> simp only [sx, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not,
            decide_eq_true_eq, mem_ofPred_eq] <;>
            exact ⟨fun ⟨hx, hc⟩ ↦ ⟨hc ▸ hx, hc⟩, fun ⟨hx, hc⟩ ↦ ⟨hc ▸ hx, hc⟩⟩)]
    refine mul_ne_zero ?_ (finMeasure_singleton_ne_zero hpC_dist (hpC0 c))
    change unitIntervalMeasure sx ≠ 0; cases b
    · simpa [sx] using unitIntervalMeasure_not_Ico_ne_zero (hqx c).2
    · rw [← measureReal_ne_zero_iff (h := measure_ne_top _ _)]
      simpa [sx, unitIntervalMeasure_real_Ico (hqx c).1.le (hqx c).2.le] using (hqx c).1.ne'
  let E : ConfoundedTridentSCM N M_dim (∀ v : Fin 4, exog4 ℝ N M_dim v) (exog4 ℝ N M_dim) :=
    { M := confTriSCM N M_dim qx z, graph_eq := rfl, P := Measure.pi μ, prob := inferInstance,
      U := fun v ω ↦ ω v, U_meas := fun v ↦ measurable_pi_apply v,
      U_indep := iIndepFun_pi (μ := μ) (X := fun _ x ↦ x) (fun _ ↦ aemeasurable_id),
      mech_meas := hmech, posXC := hposXC,
      posY := fun y ↦ pi_preimage_singleton_ne_zero μ 2 hev2
        (finMeasure_singleton_ne_zero hpy_dist (hpy0 y)) }
  have hEY (ω) : E.Y ω = ω 2 := hev2 ω; have hEC (ω) : E.C ω = ω 3 := hev3 ω
  have hEX (ω) : E.X ω =
      decide (0 ≤ (show ℝ from ω 0) ∧ (show ℝ from ω 0) < qx (ω 3)) := hev0 ω
  have hEZ (b i c ω) : E.Z_joint b i c ω = couple true (z true i c) (z false i c) (ω 1) b :=
    confTriSCM_potentialResponse_one qx z b i c ω
  have hpY (i : Fin (N + 1)) : E.pY i = py i := by
    rw [ConfoundedTridentSCM.pY_def, show E.P = Measure.pi μ from rfl,
      pi_preimage_singleton_real μ 2 hEY i]
    exact finMeasure_real_singleton hpy_dist i
  have hpC (c : Fin (M_dim + 1)) : E.pC c = pC c := by
    rw [ConfoundedTridentSCM.pC_def, show E.P = Measure.pi μ from rfl,
      pi_preimage_singleton_real μ 3 hEC c]
    exact finMeasure_real_singleton hpC_dist c
  have hpX_cond (c : Fin (M_dim + 1)) : E.pX_cond c = qx c := by
    have hsC : MeasurableSet {ω | E.C ω = c} := E.measurable_C (measurableSet_singleton c)
    rw [ConfoundedTridentSCM.pX_cond_def, cond_real_apply_eq_div hsC]
    have hnum : E.P.real ({ω | E.C ω = c} ∩ {ω | E.X ω = true}) = qx c * pC c := by
      rw [show E.P = Measure.pi μ from rfl,
        pi_two_real μ (v₀ := (0 : Fin 4)) (v₁ := (3 : Fin 4)) (by decide)
          {u : ℝ | 0 ≤ u ∧ u < qx c} ({c} : Set (Fin (M_dim + 1))) (fun ω ↦ by
            simp only [hEC, hEX, mem_inter_iff, mem_ofPred_eq, mem_singleton_iff]
            change (ω 3 = c ∧ decide (0 ≤ (show ℝ from ω 0) ∧
              (show ℝ from ω 0) < qx (ω 3)) = true) ↔
              (0 ≤ (show ℝ from ω 0) ∧ (show ℝ from ω 0) < qx c) ∧ ω 3 = c
            simp only [decide_eq_true_eq]
            exact ⟨fun ⟨h3, hx⟩ ↦ ⟨h3 ▸ hx, h3⟩, fun ⟨h0, h3⟩ ↦ ⟨h3, h3.symm ▸ h0⟩⟩),
        show (μ 0).real _ = unitIntervalMeasure.real _ from rfl,
        show (μ 3).real {c} = (finMeasure hpC_dist).real {c} from rfl,
        unitIntervalMeasure_real_Ico (hqx c).1.le (hqx c).2.le,
        finMeasure_real_singleton hpC_dist c]
    rw [hnum, show E.P.real {ω | E.C ω = c} = pC c from
        (ConfoundedTridentSCM.pC_def E c).symm.trans (hpC c), mul_div_cancel_right₀ _ (hpC0 c).ne']
  have hzCond (b : Bool) (i : Fin (N + 1)) (c : Fin (M_dim + 1)) : E.zCond b i c = z b i c := by
    rw [E.zCond_eq_Z_joint b i c, show E.P = Measure.pi μ from rfl,
      pi_one_real μ (1 : Fin 4) {u : ℝ | couple true (z true i c) (z false i c) u b = true}
        (fun ω ↦ by simp only [hEZ]; rfl),
      show (μ 1).real _ = unitIntervalMeasure.real _ from rfl,
      unitIntervalMeasure_real_couple_bool true (fun b' ↦ hz b' i c) b]
  exact ⟨∀ v : Fin 4, exog4 ℝ N M_dim v, inferInstance, exog4 ℝ N M_dim,
    exog4Meas ℝ N M_dim, E, hpY, hpC, hpX_cond, hzCond⟩

end TridentRealizations

end

end Papers.arxiv_2310_08406
