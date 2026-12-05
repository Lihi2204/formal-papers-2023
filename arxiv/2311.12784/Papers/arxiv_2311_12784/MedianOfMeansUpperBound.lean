module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trung Dang, Jasper C. H. Lee, Maoyuan Song,
   Paul Valiant, "Optimality in Mean Estimation: Beyond Worst-Case, Beyond Sub-Gaussian, and
   Beyond $1+\alpha$ Moments", arXiv:2311.12784, https://arxiv.org/abs/2311.12784. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Nonparametric.MedianOfMeans
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Moments.Basic
public import Papers.arxiv_2311_12784.Trimmed

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Moments.Pi

/-!
# Median-of-Means Estimator and Upper Error Bound

Formalization of the Median-of-Means (MoM) estimator (`\label{alg:MoMAlgo}`,
`arXiv-main.tex:981-990`), single-group error bound (`\label{lem:MoM-singlegroup}`,
`arXiv-main.tex:996-999`), exponential Chernoff majority bound, and the full MoM upper error bound
(`\label{prop:MoM-error}`, `arXiv-main.tex:581-587, 1012-1018`) from Dang–Lee–Song–Valiant
(`arXiv:2311.12784`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

We formalize both the exact-divisibility statement `momEstimatorWith_error_exact` (matching
`\label{prop:MoM-error}` with `K = 4.5 * log (1 / δ)` and `n = K * b`) and the general unrounded
estimator `momEstimator` with `momEstimator_error_general` holding for all `n > 0`, `0 < δ`,
`δ ≤ Real.exp (-4)`, and `Real.log (1 / δ) / n ≤ 1 / 60`.
-/

public section

namespace Papers.arxiv_2311_12784

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-! ### Block partition and Median-of-Means estimator -/

/-- Disjoint block index embedding `(j, i) ↦ j * b + i` from `Fin K × Fin b` into `Fin n`
whenever `K * b ≤ n`. -/
def momIndex {K b n : ℕ} (h : K * b ≤ n) (j : Fin K) (i : Fin b) : Fin n :=
  ⟨j.1 * b + i.1, by
    calc
      j.1 * b + i.1 < j.1 * b + b := Nat.add_lt_add_left i.isLt _
      _ = (j.1 + 1) * b := by ring
      _ ≤ K * b := Nat.mul_le_mul_right b j.isLt
      _ ≤ n := h⟩

/-- Underlying natural-number index of `momIndex`. -/
@[simp] theorem val_momIndex {K b n : ℕ} (h : K * b ≤ n) (j : Fin K) (i : Fin b) :
    (momIndex h j i : ℕ) = j.1 * b + i.1 := by rw [momIndex]

/-- Defining equation for `momIndex`. -/
theorem momIndex_def {K b n : ℕ} (h : K * b ≤ n) (j : Fin K) (i : Fin b) :
    (momIndex h j i : ℕ) = j.1 * b + i.1 := by rw [val_momIndex]

/-- The block index map `(j, i) ↦ momIndex h j i` is injective on `Fin K × Fin b`. -/
theorem momIndex_injective {K b n : ℕ} (h : K * b ≤ n) :
    Function.Injective (fun q : Fin K × Fin b ↦ momIndex h q.1 q.2) := by
  rintro ⟨j₁, i₁⟩ ⟨j₂, i₂⟩ heq
  have hval : j₁.1 * b + i₁.1 = j₂.1 * b + i₂.1 := congrArg Fin.val heq
  have hnot_lt : ∀ a₁ a₂ : Fin K, ∀ c₁ c₂ : Fin b,
      a₁.1 * b + c₁.1 = a₂.1 * b + c₂.1 → ¬ a₁.1 < a₂.1 := fun a₁ a₂ c₁ c₂ heq' hlt ↦ by
    have : a₁.1 * b + b ≤ a₂.1 * b := by
      simpa [Nat.add_mul, Nat.one_mul] using Nat.mul_le_mul_right b hlt
    have := c₁.isLt; omega
  have hj : j₁ = j₂ := Fin.ext (le_antisymm (not_lt.mp (hnot_lt j₂ j₁ i₂ i₁ hval.symm))
    (not_lt.mp (hnot_lt j₁ j₂ i₁ i₂ hval)))
  subst hj; have hi : i₁ = i₂ := Fin.ext (by omega); subst hi; rfl

/-- Partition of a sample `x : Fin n → ℝ` into `K` disjoint blocks of size `b` (`K * b ≤ n`). -/
def momBlockPartition (K b : ℕ) {n : ℕ} (h : K * b ≤ n) (x : Fin n → ℝ) : Fin K → Fin b → ℝ :=
  fun j i ↦ x (momIndex h j i)

/-- Defining equation for `momBlockPartition`. -/
theorem momBlockPartition_def (K b : ℕ) {n : ℕ} (h : K * b ≤ n) :
    momBlockPartition K b h = fun x j i ↦ x (momIndex h j i) := by
  funext x j i; rw [momBlockPartition]

/-- Pointwise evaluation of `momBlockPartition`. -/
@[simp] theorem momBlockPartition_apply (K b : ℕ) {n : ℕ} (h : K * b ≤ n) (x : Fin n → ℝ)
    (j : Fin K) (i : Fin b) : momBlockPartition K b h x j i = x (momIndex h j i) := by
  rw [momBlockPartition_def]

/-- Borel measurability of `momBlockPartition`. -/
@[fun_prop] theorem measurable_momBlockPartition (K b : ℕ) {n : ℕ} (h : K * b ≤ n) :
    Measurable (momBlockPartition K b h) := by
  rw [momBlockPartition_def]
  exact Measurable.of_eval fun j ↦ Measurable.of_eval fun i ↦ measurable_pi_apply (momIndex h j i)

/-- Median-of-Means estimator with explicit block count `K` and block size `b` (`K * b ≤ n`). -/
noncomputable def momEstimatorWith (K b : ℕ) [NeZero K] {n : ℕ} (h : K * b ≤ n)
    (x : Fin n → ℝ) : ℝ :=
  ProbabilityTheory.medianOfMeans (momBlockPartition K b h x)

/-- Defining equation for `momEstimatorWith`. -/
theorem momEstimatorWith_def (K b : ℕ) [NeZero K] {n : ℕ} (h : K * b ≤ n) :
    momEstimatorWith K b h =
      fun x ↦ ProbabilityTheory.medianOfMeans (momBlockPartition K b h x) := by
  funext x; rw [momEstimatorWith]

/-- Pointwise evaluation of `momEstimatorWith`. -/
@[simp] theorem momEstimatorWith_apply (K b : ℕ) [NeZero K] {n : ℕ} (h : K * b ≤ n)
    (x : Fin n → ℝ) :
    momEstimatorWith K b h x = ProbabilityTheory.medianOfMeans (momBlockPartition K b h x) := by
  rw [momEstimatorWith_def]

/-- Borel measurability of `momEstimatorWith`. -/
@[fun_prop] theorem measurable_momEstimatorWith (K b : ℕ) [NeZero K] {n : ℕ} (h : K * b ≤ n) :
    Measurable (momEstimatorWith K b h) := by
  rw [momEstimatorWith_def]
  exact ProbabilityTheory.measurable_medianOfMeans.comp (measurable_momBlockPartition K b h)

/-- Canonical Median-of-Means group count `max 1 ⌈4.5 * log (1 / δ)⌉₊`. -/
noncomputable def momGroups (δ : ℝ) : ℕ := max 1 (Nat.ceil (4.5 * Real.log (1 / δ)))

/-- Defining equation for `momGroups`. -/
theorem momGroups_def :
    momGroups = fun δ : ℝ ↦ max 1 (Nat.ceil (4.5 * Real.log (1 / δ))) := by
  funext δ; rw [momGroups]

/-- Pointwise evaluation of `momGroups`. -/
@[simp] theorem momGroups_apply (δ : ℝ) :
    momGroups δ = max 1 (Nat.ceil (4.5 * Real.log (1 / δ))) := by rw [momGroups_def]

/-- `momGroups δ` is always nonzero. -/
instance neZero_momGroups (δ : ℝ) : NeZero (momGroups δ) :=
  ⟨by rw [momGroups_apply]; exact Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _))⟩

/-- `momGroups δ` is at least `1`. -/
theorem one_le_momGroups (δ : ℝ) : 1 ≤ momGroups δ := by
  rw [momGroups_apply]; exact le_max_left 1 _

/-- `(momGroups δ : ℝ)` upper-bounds `4.5 * Real.log (1 / δ)`. -/
theorem le_momGroups_cast (δ : ℝ) : 4.5 * Real.log (1 / δ) ≤ (momGroups δ : ℝ) := by
  rw [momGroups_apply]; exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))

/-- Canonical Median-of-Means block size `n / momGroups δ`. -/
noncomputable def momGroupSize (n : ℕ) (δ : ℝ) : ℕ := n / momGroups δ

/-- Defining equation for `momGroupSize`. -/
theorem momGroupSize_def : momGroupSize = fun n δ ↦ n / momGroups δ := by
  funext n δ; rw [momGroupSize]

/-- Pointwise evaluation of `momGroupSize`. -/
@[simp] theorem momGroupSize_apply (n : ℕ) (δ : ℝ) : momGroupSize n δ = n / momGroups δ := by
  rw [momGroupSize_def]

/-- Total number of grouped observations `momGroups δ * momGroupSize n δ` is at most `n`. -/
theorem momGroups_mul_momGroupSize_le (n : ℕ) (δ : ℝ) : momGroups δ * momGroupSize n δ ≤ n := by
  rw [momGroupSize_apply]; exact Nat.mul_div_le n (momGroups δ)

/-- Canonical unrounded Median-of-Means estimator on `n` samples at confidence level `δ`. -/
noncomputable def momEstimator (n : ℕ) (δ : ℝ) (x : Fin n → ℝ) : ℝ :=
  momEstimatorWith (momGroups δ) (momGroupSize n δ) (momGroups_mul_momGroupSize_le n δ) x

/-- Defining equation for `momEstimator`. -/
theorem momEstimator_def (n : ℕ) (δ : ℝ) : momEstimator n δ =
    fun x ↦ momEstimatorWith (momGroups δ) (momGroupSize n δ)
      (momGroups_mul_momGroupSize_le n δ) x := by funext x; rw [momEstimator]

/-- Pointwise evaluation of `momEstimator`. -/
@[simp] theorem momEstimator_apply (n : ℕ) (δ : ℝ) (x : Fin n → ℝ) : momEstimator n δ x =
    momEstimatorWith (momGroups δ) (momGroupSize n δ)
      (momGroups_mul_momGroupSize_le n δ) x := by rw [momEstimator_def]

/-- Borel measurability of `momEstimator`. -/
@[fun_prop] theorem measurable_momEstimator (n : ℕ) (δ : ℝ) : Measurable (momEstimator n δ) := by
  rw [momEstimator_def]
  exact measurable_momEstimatorWith (momGroups δ) (momGroupSize n δ)
    (momGroups_mul_momGroupSize_le n δ)

private theorem measurePreserving_pi_embedding {ι ι' α : Type*} [Fintype ι] [Fintype ι']
    [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (e : ι' ↪ ι) :
    MeasurePreserving (fun (x : ι → α) (i : ι') ↦ x (e i))
      (Measure.pi fun _ : ι ↦ ν) (Measure.pi fun _ : ι' ↦ ν) := by
  classical
  have hm : Measurable (fun (x : ι → α) (i : ι') ↦ x (e i)) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (e i)
  refine ⟨hm, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  let t : ι → Set α := fun j ↦ if h : ∃ i : ι', e i = j then s h.choose else univ
  have hpre : (fun (x : ι → α) (i : ι') ↦ x (e i)) ⁻¹' univ.pi s = univ.pi t := by
    ext x; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    refine ⟨fun hx j ↦ ?_, fun hx i ↦ ?_⟩
    · dsimp only [t]; split_ifs with h
      · rw [← congrArg x h.choose_spec]; exact hx h.choose
      · exact Set.mem_univ _
    · have hex : ∃ i' : ι', e i' = e i := ⟨i, rfl⟩
      have hj := hx (e i); simp only [t, hex, ↓reduceDIte] at hj
      rwa [e.injective hex.choose_spec] at hj
  rw [hpre, Measure.pi_pi]
  have hprod : (∏ j : ι, ν (t j)) = ∏ j ∈ Finset.univ.map e, ν (t j) := by
    symm; refine Finset.prod_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    have hnot : ¬ ∃ i : ι', e i = j :=
      fun ⟨i, hi⟩ ↦ hj (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, hi⟩)
    simp only [t, hnot, ↓reduceDIte, measure_univ]
  rw [hprod, Finset.prod_map]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hex : ∃ i' : ι', e i' = e i := ⟨i, rfl⟩
  simp only [t, hex, ↓reduceDIte, e.injective hex.choose_spec]

private theorem measurePreserving_curry_fin_pi (K b : ℕ) (p : Measure ℝ)
    [IsProbabilityMeasure p] :
    MeasurePreserving (fun (x : Fin K × Fin b → ℝ) (j : Fin K) (i : Fin b) ↦ x (j, i))
      (Measure.pi fun _ : Fin K × Fin b ↦ p)
      (Measure.pi fun _ : Fin K ↦ Measure.pi fun _ : Fin b ↦ p) := by
  have hm : Measurable (fun (x : Fin K × Fin b → ℝ) (j : Fin K) (i : Fin b) ↦ x (j, i)) :=
    Measurable.of_eval fun j ↦ Measurable.of_eval fun i ↦ measurable_pi_apply (j, i)
  refine ⟨hm, ?_⟩
  let f : (Fin K × Fin b → ℝ) → (Fin K → Fin b → ℝ) := fun x j i ↦ x (j, i)
  let g : (Fin K → Fin b → ℝ) → (Fin K × Fin b → ℝ) := fun y q ↦ y q.1 q.2
  have hgm : Measurable g :=
    Measurable.of_eval fun q ↦ (measurable_pi_apply q.2).comp (measurable_pi_apply q.1)
  suffices hback : (Measure.pi fun _ : Fin K ↦ Measure.pi fun _ : Fin b ↦ p).map g =
      Measure.pi fun _ : Fin K × Fin b ↦ p by
    rw [← hback, Measure.map_map hm hgm]
    have hcomp : f ∘ g = id := funext fun _ ↦ rfl
    rw [hcomp, Measure.map_id]
  symm; refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply hgm (MeasurableSet.univ_pi hs)]
  have hpre : g ⁻¹' univ.pi s = univ.pi fun j : Fin K ↦ univ.pi fun i : Fin b ↦ s (j, i) := by
    ext y; simp only [g, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    exact ⟨fun h j i ↦ h (j, i), fun h ⟨j, i⟩ ↦ h j i⟩
  rw [hpre, Measure.pi_pi]; simp_rw [Measure.pi_pi]
  exact (Fintype.prod_prod_type (fun q : Fin K × Fin b ↦ p (s q))).symm

/-- `momBlockPartition` preserves the product measure from `Fin n → ℝ` to `Fin K → Fin b → ℝ`. -/
theorem measurePreserving_momBlockPartition (p : Measure ℝ) [IsProbabilityMeasure p] (K b : ℕ)
    {n : ℕ} (h : K * b ≤ n) :
    MeasurePreserving (momBlockPartition K b h) (Measure.pi fun _ : Fin n ↦ p)
      (Measure.pi fun _ : Fin K ↦ Measure.pi fun _ : Fin b ↦ p) := by
  let e : Fin K × Fin b ↪ Fin n := ⟨fun q ↦ momIndex h q.1 q.2, momIndex_injective h⟩
  have hcomp : (fun (x : Fin K × Fin b → ℝ) (j : Fin K) (i : Fin b) ↦ x (j, i)) ∘
      (fun (x : Fin n → ℝ) (q : Fin K × Fin b) ↦ x (e q)) = momBlockPartition K b h := by
    ext x j i; rfl
  simpa only [hcomp] using
    (measurePreserving_curry_fin_pi K b p).comp (measurePreserving_pi_embedding p e)

/-- Mapping the product measure `p^⊗n` through `momBlockPartition` produces the nested i.i.d.
product measure over `K` blocks of size `b`. -/
theorem map_momBlockPartition_pi (p : Measure ℝ) [IsProbabilityMeasure p] (K b : ℕ) {n : ℕ}
    (h : K * b ≤ n) :
    (Measure.pi fun _ : Fin n ↦ p).map (momBlockPartition K b h) =
      Measure.pi fun _ : Fin K ↦ Measure.pi fun _ : Fin b ↦ p :=
  (measurePreserving_momBlockPartition p K b h).map_eq

/-! ### Single-group error bound -/

/-- Union bound on the probability that any sample in a block of size `b` falls outside
`trimmedInterval p t`. -/
theorem measureReal_pi_compl_trimmedInterval {p : Measure ℝ} [IsProbabilityMeasure p]
    [NullSingletonClass p] {t : ℝ} (ht : t ∈ Ioo 0 1) (b : ℕ) :
    (Measure.pi fun _ : Fin b ↦ p).real {y : Fin b → ℝ | ¬ ∀ i, y i ∈ trimmedInterval p t} ≤
      (b : ℝ) * t := by
  have hset : {y : Fin b → ℝ | ¬ ∀ i, y i ∈ trimmedInterval p t} =
      ⋃ i : Fin b, (fun y : Fin b → ℝ ↦ y i) ⁻¹' (trimmedInterval p t)ᶜ := by ext y; simp
  rw [hset]
  calc
    (Measure.pi fun _ : Fin b ↦ p).real
        (⋃ i : Fin b, (fun y : Fin b → ℝ ↦ y i) ⁻¹' (trimmedInterval p t)ᶜ)
      ≤ ∑ i : Fin b, (Measure.pi fun _ : Fin b ↦ p).real
          ((fun y : Fin b → ℝ ↦ y i) ⁻¹' (trimmedInterval p t)ᶜ) :=
        measureReal_iUnion_fintype_le _
    _ = ∑ _i : Fin b, p.real (trimmedInterval p t)ᶜ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [(measurePreserving_eval (fun _ : Fin b ↦ p) i).measureReal_preimage
          (measurableSet_trimmedInterval p t).compl.nullMeasurableSet]
    _ = (b : ℝ) * t := by
        rw [measureReal_compl_trimmedInterval ht, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

/-- Conditioning the product measure `p^⊗b` on all `b` samples lying inside `trimmedInterval p t`
yields the product measure of the trimmed distribution `trimmedDist p t`. -/
theorem cond_pi_trimmedInterval {p : Measure ℝ} [IsProbabilityMeasure p] (t : ℝ) (b : ℕ) :
    (Measure.pi fun _ : Fin b ↦ p)[|{y : Fin b → ℝ | ∀ i, y i ∈ trimmedInterval p t}] =
      Measure.pi fun _ : Fin b ↦ trimmedDist p t := by
  have hset : {y : Fin b → ℝ | ∀ i, y i ∈ trimmedInterval p t} =
      Set.univ.pi (fun _ : Fin b ↦ trimmedInterval p t) := by ext y; simp
  rw [hset]
  have hm : ∀ _ : Fin b, MeasurableSet (trimmedInterval p t) := fun _ ↦
    measurableSet_trimmedInterval p t
  refine (Measure.pi_eq fun s _ ↦ ?_).symm
  rw [cond_apply (MeasurableSet.univ_pi hm), ← Set.pi_inter_distrib, Measure.pi_pi, Measure.pi_pi,
    ENNReal.prod_inv_distrib (fun _ _ _ _ _ ↦ Or.inr (measure_ne_top p _)),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun _ _ ↦ ?_
  rw [trimmedDist_def, cond_apply (measurableSet_trimmedInterval p t)]

/-- Single-group Chebyshev + union-bound error guarantee: for `b` i.i.d. samples from an atomless
distribution `p` with `b * stdTrimLevel n δ ≤ 1 / 10`, the sample mean deviates from the trimmed
mean by more than `3 * distStdDev (stdTrimmed n δ p) / Real.sqrt b` with probability at most
`1 / 5`. -/
theorem mom_singlegroup_error {p : Measure ℝ} [IsProbabilityMeasure p] [NullSingletonClass p]
    {n : ℕ} {δ : ℝ} {b : ℕ} (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hbd : stdTrimLevel n δ < 1) (hb : 0 < b) (hbt : (b : ℝ) * stdTrimLevel n δ ≤ 1 / 10) :
    (Measure.pi fun _ : Fin b ↦ p).real
      {y : Fin b → ℝ | 3 * distStdDev (stdTrimmed n δ p) / Real.sqrt b <
        |ProbabilityTheory.sampleMean y - distMean (stdTrimmed n δ p)|} ≤ 1 / 5 := by
  let t : ℝ := stdTrimLevel n δ
  have ht : t ∈ Ioo 0 1 := stdTrimLevel_mem_Ioo hn hδ0 hδ1 hbd
  let q : Measure ℝ := stdTrimmed n δ p
  have hq_prob : IsProbabilityMeasure q := by
    rw [show q = trimmedDist p t from stdTrimmed_def n δ p]
    exact isProbabilityMeasure_trimmedDist ht
  have hq_memLp : MemLp id 2 q := by
    rw [show q = trimmedDist p t from stdTrimmed_def n δ p]; exact memLp_id_trimmedDist p t
  have hq_sd_pos : 0 < distStdDev q := by
    rw [show q = trimmedDist p t from stdTrimmed_def n δ p]; exact distStdDev_pos_trimmedDist ht
  let P : Measure (Fin b → ℝ) := Measure.pi fun _ : Fin b ↦ p
  let E : Set (Fin b → ℝ) := {y : Fin b → ℝ | ∀ i, y i ∈ trimmedInterval p t}
  let A : Set (Fin b → ℝ) :=
    {y : Fin b → ℝ |
      3 * distStdDev q / Real.sqrt b < |ProbabilityTheory.sampleMean y - distMean q|}
  have hE_eq : E = Set.univ.pi (fun _ : Fin b ↦ trimmedInterval p t) := by ext y; simp [E]
  have hE_meas : MeasurableSet E := by
    rw [hE_eq]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_trimmedInterval p t
  have hEc_le : P.real Eᶜ ≤ 1 / 10 := by
    have hEc_eq : Eᶜ = {y : Fin b → ℝ | ¬ ∀ i, y i ∈ trimmedInterval p t} := by ext y; simp [E]
    rw [hEc_eq]; exact (measureReal_pi_compl_trimmedInterval ht b).trans hbt
  have hE_real_eq : P.real E = 1 - P.real Eᶜ := by rw [probReal_compl_eq_one_sub hE_meas]; ring
  have hE_pos : 0 < P E := pos_iff_ne_zero.mpr fun h0 ↦ by
    have : 0 < P.real E := by linarith
    simp [Measure.real, h0] at this
  have hcond : P[|E] = Measure.pi fun _ : Fin b ↦ q := by
    simpa only [P, E, q, stdTrimmed_def] using cond_pi_trimmedInterval t b
  have hcheb : (P[|E]).real A ≤ 1 / 9 := by
    have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
    let s : ℝ := 3 * distStdDev q / Real.sqrt (b : ℝ)
    have hs_pos : 0 < s := by positivity
    have h_ne : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
    have hpi := TauCeti.meas_ge_le_variance_div_card_mul_sq_pi (ι := Fin b) (ν := q)
      hq_memLp hs_pos
    have hsub : A ⊆ {x : Fin b → ℝ | s ≤ |(∑ j, id (x j)) / Fintype.card (Fin b) -
        ∫ a, id a ∂q|} := by
      intro y hy; simp only [A, mem_ofPred_eq] at hy; simp only [mem_ofPred_eq, id_eq]
      rw [ProbabilityTheory.sampleMean_apply, Fintype.card_fin, distMean_def] at hy
      simpa only [Fintype.card_fin] using hy.le
    have hvar_eq : Var[id; q] / ((Fintype.card (Fin b) : ℝ) * s ^ 2) = 1 / 9 := by
      rw [Fintype.card_fin, ← distStdDev_sq q]; dsimp only [s]
      rw [div_pow, mul_pow, Real.sq_sqrt hb_pos.le]; field_simp [hb_pos.ne', hq_sd_pos.ne']; ring
    rw [hvar_eq] at hpi; rw [hcond]
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans
      (ENNReal.toReal_le_of_le_ofReal (by norm_num) hpi)
  have hEA_eq : P.real (E ∩ A) = P.real E * (P[|E]).real A := by
    have hmul : P E * P[A | E] = P (E ∩ A) := by
      rw [cond_apply hE_meas, ← mul_assoc, ENNReal.mul_inv_cancel hE_pos.ne' (measure_ne_top P E),
        one_mul]
    rw [Measure.real, ← hmul, ENNReal.toReal_mul]; rfl
  have hA_sub : A ⊆ (E ∩ A) ∪ Eᶜ := fun y hy ↦ by
    by_cases hyE : y ∈ E
    · exact Or.inl ⟨hyE, hy⟩
    · exact Or.inr hyE
  calc
    P.real A ≤ P.real ((E ∩ A) ∪ Eᶜ) := measureReal_mono hA_sub (measure_ne_top P _)
    _ ≤ P.real (E ∩ A) + P.real Eᶜ := measureReal_union_le _ _
    _ = (1 - P.real Eᶜ) * (P[|E]).real A + P.real Eᶜ := by rw [hEA_eq, hE_real_eq]
    _ ≤ (1 - P.real Eᶜ) * (1 / 9) + P.real Eᶜ := by
        have h1 : 0 ≤ 1 - P.real Eᶜ := by rw [← hE_real_eq]; exact measureReal_nonneg
        gcongr
    _ ≤ 1 / 5 := by linarith

/-! ### Exponential Chernoff bound and `prop:MoM-error` -/

/-- For `δ ∈ (0, 1)` and `(K : ℝ) ≥ 4.5 * log (1 / δ)`, we have `(4 / 5 : ℝ) ^ K ≤ δ`. -/
theorem four_fifths_pow_le_of_ge {δ : ℝ} {K : ℕ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hK : 4.5 * Real.log (1 / δ) ≤ (K : ℝ)) : (4 / 5 : ℝ) ^ K ≤ δ := by
  have hexp2 : Real.exp 2 < (5 / 4 : ℝ) ^ 9 := by
    have h1 := Real.exp_one_lt_d9
    rw [show Real.exp 2 = Real.exp 1 * Real.exp 1 by rw [← Real.exp_add]; norm_num]
    have h1_nn : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    calc Real.exp 1 * Real.exp 1 < 2.7182818286 * 2.7182818286 := by nlinarith
      _ < (5 / 4 : ℝ) ^ 9 := by norm_num
  have hpow9 : (4 / 5 : ℝ) ^ 9 < Real.exp (-2) := by
    have hinv : ((5 / 4 : ℝ) ^ 9)⁻¹ < (Real.exp 2)⁻¹ := inv_strictAnti₀ (Real.exp_pos 2) hexp2
    rwa [← inv_pow, inv_div, ← Real.exp_neg] at hinv
  have hlog9 : 9 * Real.log (4 / 5 : ℝ) < -2 := by
    have h := Real.log_lt_log (by positivity) hpow9; rwa [Real.log_pow, Real.log_exp] at h
  have hlog45 : 4.5 * Real.log (4 / 5 : ℝ) ≤ -1 := by linarith
  have hlog_neg : Real.log (4 / 5 : ℝ) ≤ 0 := by linarith
  have hlog_inv_pos : 0 ≤ Real.log (1 / δ) := (Real.log_pos (one_lt_one_div hδ0 hδ1)).le
  have hlog_bound : (K : ℝ) * Real.log (4 / 5 : ℝ) ≤ Real.log δ := by
    calc (K : ℝ) * Real.log (4 / 5 : ℝ) ≤ (4.5 * Real.log (1 / δ)) * Real.log (4 / 5 : ℝ) :=
          mul_le_mul_of_nonpos_right hK hlog_neg
      _ = Real.log (1 / δ) * (4.5 * Real.log (4 / 5 : ℝ)) := by ring
      _ ≤ Real.log (1 / δ) * (-1) := mul_le_mul_of_nonneg_left hlog45 hlog_inv_pos
      _ = Real.log δ := by rw [one_div, Real.log_inv]; ring
  rw [← Real.log_pow] at hlog_bound
  exact (Real.log_le_log_iff (by positivity) hδ0).mp hlog_bound

/-- Exponential Chernoff majority bound for `K` mutually independent `[0, 1]` random variables
each with expectation at most `1 / 5`. -/
theorem chernoff_majority_one_fifth {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {K : ℕ} {Z : Fin K → Ω → ℝ} (hIndep : iIndepFun Z P)
    (hMeas : ∀ j, AEMeasurable (Z j) P) (h01 : ∀ j, ∀ᵐ ω ∂P, Z j ω ∈ Icc (0 : ℝ) 1)
    (hmean : ∀ j, ∫ ω, Z j ω ∂P ≤ 1 / 5) :
    P.real {ω | (K : ℝ) / 2 ≤ ∑ j : Fin K, Z j ω} ≤ (4 / 5 : ℝ) ^ K := by
  let t : ℝ := Real.log 4
  have ht : 0 ≤ t := Real.log_nonneg (by norm_num)
  have hint : Integrable (fun ω ↦ Real.exp (t * ∑ j : Fin K, Z j ω)) P :=
    hIndep.integrable_exp_mul_sum_of_ae_mem_Icc (fun j _ ↦ hMeas j) (fun j _ ↦ h01 j) t
  have hmarkov := measure_ge_le_exp_mul_mgf (μ := P) (X := fun ω ↦ ∑ j : Fin K, Z j ω)
    ((K : ℝ) / 2) ht hint
  have hmgf_sum : mgf (fun ω ↦ ∑ j : Fin K, Z j ω) P t = ∏ j : Fin K, mgf (Z j) P t := by
    have heq : (fun ω ↦ ∑ j : Fin K, Z j ω) = ∑ j : Fin K, Z j := by ext ω; simp
    rw [heq]; exact hIndep.mgf_sum₀ hMeas Finset.univ
  have hexp_t : Real.exp t = 4 := Real.exp_log (by norm_num)
  have hmgf_le : ∀ j : Fin K, mgf (Z j) P t ≤ 8 / 5 := fun j ↦ by
    have h1 := mgf_le_one_add_integral_mul_exp_sub_one (hMeas j) (h01 j) t
    rw [hexp_t] at h1; linarith [hmean j]
  have hprod_le : ∏ j : Fin K, mgf (Z j) P t ≤ (8 / 5 : ℝ) ^ K := by
    calc ∏ j : Fin K, mgf (Z j) P t ≤ ∏ _j : Fin K, (8 / 5 : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ mgf_nonneg) fun j _ ↦ hmgf_le j
      _ = (8 / 5 : ℝ) ^ K := by simp [← div_pow]
  have hcoef : Real.exp (-t * ((K : ℝ) / 2)) = (1 / 2 : ℝ) ^ K := by
    have hlog4 : t = 2 * Real.log 2 := by
      dsimp only [t]; rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    have hlog_eq : -t * ((K : ℝ) / 2) = Real.log ((1 / 2 : ℝ) ^ K) := by
      rw [hlog4, Real.log_pow, one_div, Real.log_inv]; ring
    rw [hlog_eq, Real.exp_log (by positivity)]
  calc P.real {ω | (K : ℝ) / 2 ≤ ∑ j : Fin K, Z j ω}
      ≤ Real.exp (-t * ((K : ℝ) / 2)) * mgf (fun ω ↦ ∑ j : Fin K, Z j ω) P t := hmarkov
    _ = (1 / 2 : ℝ) ^ K * ∏ j : Fin K, mgf (Z j) P t := by rw [hcoef, hmgf_sum]
    _ ≤ (1 / 2 : ℝ) ^ K * (8 / 5 : ℝ) ^ K := by gcongr
    _ = (4 / 5 : ℝ) ^ K := by rw [← mul_pow]; norm_num

/-- Exponential Chernoff majority bound specialized to indicator random variables of events each
with probability at most `1 / 5`. -/
theorem chernoff_majority_one_fifth_indicator {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {K : ℕ} {A : Fin K → Set Ω} {Z : Fin K → Ω → ℝ}
    (hIndep : iIndepFun Z P) (hMeas : ∀ j, MeasurableSet (A j))
    (hZ : ∀ j, Z j = (A j).indicator 1) (hprob : ∀ j, P.real (A j) ≤ 1 / 5) :
    P.real {ω | (K : ℝ) / 2 ≤ ∑ j : Fin K, Z j ω} ≤ (4 / 5 : ℝ) ^ K := by
  classical
  have hZa : ∀ j, AEMeasurable (Z j) P := fun j ↦ by
    rw [hZ j]; exact (measurable_const.indicator (hMeas j)).aemeasurable
  have h01 : ∀ j, ∀ᵐ ω ∂P, Z j ω ∈ Icc (0 : ℝ) 1 := fun j ↦
    Filter.Eventually.of_forall fun ω ↦ by rw [hZ j, Set.indicator_apply]; split_ifs <;> norm_num
  have hmean : ∀ j, ∫ ω, Z j ω ∂P ≤ 1 / 5 := fun j ↦ by
    rw [hZ j, integral_indicator_one (hMeas j)]; exact hprob j
  exact chernoff_majority_one_fifth hIndep hZa h01 hmean

/-- Median-of-Means concentration bound `(4 / 5)^K` for independent block means with single-block
failure probability at most `1 / 5`. -/
theorem measureReal_lt_abs_medianOfMeans_sub_le_four_fifths_pow {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {K b : ℕ} [NeZero K]
    {X : Fin K → Ω → Fin b → ℝ} {μ t : ℝ}
    (hIndep : iIndepFun (fun j ω ↦ ProbabilityTheory.sampleMean (X j ω)) P)
    (hMeas : ∀ j, AEMeasurable (fun ω ↦ ProbabilityTheory.sampleMean (X j ω)) P)
    (hp₀ : ∀ j, P.real {ω | t < |ProbabilityTheory.sampleMean (X j ω) - μ|} ≤ 1 / 5) :
    P.real {ω | t < |ProbabilityTheory.medianOfMeans (fun j ↦ X j ω) - μ|} ≤ (4 / 5 : ℝ) ^ K := by
  let g : ℝ → ℝ := fun y ↦ if t < |y - μ| then 1 else 0
  have hset_meas : MeasurableSet {y : ℝ | t < |y - μ|} :=
    (continuous_abs.comp (continuous_id.sub continuous_const)).isOpen_preimage _ isOpen_Ioi
      |>.measurableSet
  have hg_meas : Measurable g := Measurable.ite hset_meas measurable_const measurable_const
  let Z : Fin K → Ω → ℝ := fun j ω ↦ g (ProbabilityTheory.sampleMean (X j ω))
  have hZ_indep : iIndepFun Z P := hIndep.comp (fun _ ↦ g) (fun _ ↦ hg_meas)
  have hZ_meas : ∀ j, AEMeasurable (Z j) P := fun j ↦ hg_meas.comp_aemeasurable (hMeas j)
  have hZ_01 : ∀ j, ∀ᵐ ω ∂P, Z j ω ∈ Icc (0 : ℝ) 1 := fun j ↦
    Filter.Eventually.of_forall fun ω ↦ by dsimp only [Z, g]; split_ifs <;> norm_num
  have hZ_mean : ∀ j, ∫ ω, Z j ω ∂P ≤ 1 / 5 := fun j ↦ by
    have hset : Z j = {ω | t < |ProbabilityTheory.sampleMean (X j ω) - μ|}.indicator
        (fun _ ↦ (1 : ℝ)) := by ext ω; simp only [Z, g, Set.indicator_apply, Set.mem_ofPred_eq]
    have hnull : NullMeasurableSet {ω | t < |ProbabilityTheory.sampleMean (X j ω) - μ|} P :=
      (hMeas j).nullMeasurable hset_meas
    rw [hset, integral_indicator₀ hnull, setIntegral_const, smul_eq_mul, mul_one]; exact hp₀ j
  have hsub : {ω | t < |ProbabilityTheory.medianOfMeans (fun j ↦ X j ω) - μ|} ⊆
      {ω | (K : ℝ) / 2 ≤ ∑ j : Fin K, Z j ω} := by
    intro ω hω; simp only [Set.mem_ofPred_eq] at hω ⊢
    have hcard := ProbabilityTheory.lt_abs_medianOfMeans_sub_imp_card_le (fun j ↦ X j ω) μ t hω
    have hsum : ((Finset.univ.filter fun j : Fin K ↦
        t < |ProbabilityTheory.sampleMean (X j ω) - μ|).card : ℝ) = ∑ j : Fin K, Z j ω := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp only [Z, g]; split_ifs <;> simp
    linarith
  exact (measureReal_mono hsub (measure_ne_top P _)).trans
    (chernoff_majority_one_fifth hZ_indep hZ_meas hZ_01 hZ_mean)

/-- Core deviation bound for `momEstimatorWith` around the trimmed mean
`distMean (stdTrimmed n δ p)`. -/
theorem momEstimatorWith_sub_trimmedMean_error {p : Measure ℝ} (hp : IsAtomlessFiniteMeanDist p)
    {n K b : ℕ} [NeZero K] (h : K * b ≤ n) {δ : ℝ} (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hbd : stdTrimLevel n δ < 1) (hb : 0 < b) (hbt : (b : ℝ) * stdTrimLevel n δ ≤ 1 / 10)
    (hK : 4.5 * Real.log (1 / δ) ≤ (K : ℝ)) :
    (Measure.pi fun _ : Fin n ↦ p).real
      {x | 3 * distStdDev (stdTrimmed n δ p) / Real.sqrt b <
        |momEstimatorWith K b h x - distMean (stdTrimmed n δ p)|} ≤ δ := by
  have := hp.isProbabilityMeasure; have := hp.nullSingletonClass
  let μ' : ℝ := distMean (stdTrimmed n δ p)
  let s : ℝ := 3 * distStdDev (stdTrimmed n δ p) / Real.sqrt b
  let Pn : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ p
  let Pb : Measure (Fin b → ℝ) := Measure.pi fun _ : Fin b ↦ p
  let PKb : Measure (Fin K → Fin b → ℝ) := Measure.pi fun _ : Fin K ↦ Pb
  have hmp : MeasurePreserving (momBlockPartition K b h) Pn PKb :=
    measurePreserving_momBlockPartition p K b h
  have hS_meas : MeasurableSet
      {z : Fin K → Fin b → ℝ | s < |ProbabilityTheory.medianOfMeans z - μ'|} :=
    ((continuous_abs.comp (continuous_id.sub continuous_const)).measurable.comp
      ProbabilityTheory.measurable_medianOfMeans) isOpen_Ioi.measurableSet
  have hpre_eq : Pn.real {x | s < |momEstimatorWith K b h x - μ'|} =
      PKb.real {z : Fin K → Fin b → ℝ | s < |ProbabilityTheory.medianOfMeans z - μ'|} := by
    rw [← hmp.measureReal_preimage hS_meas.nullMeasurableSet]; congr 1
  have hmean_indep : iIndepFun (fun (j : Fin K) (z : Fin K → Fin b → ℝ) ↦
      ProbabilityTheory.sampleMean (z j)) PKb := (iIndepFun_pi fun _ ↦ aemeasurable_id).sampleMean
  have hmean_meas : ∀ j : Fin K, AEMeasurable (fun z : Fin K → Fin b → ℝ ↦
      ProbabilityTheory.sampleMean (z j)) PKb := fun j ↦
    (ProbabilityTheory.measurable_sampleMean_fin.comp (measurable_pi_apply j)).aemeasurable
  have hsingle : ∀ j : Fin K, PKb.real
      {z : Fin K → Fin b → ℝ | s < |ProbabilityTheory.sampleMean (z j) - μ'|} ≤ 1 / 5 := by
    intro j
    have hT_meas : MeasurableSet {y : Fin b → ℝ | s < |ProbabilityTheory.sampleMean y - μ'|} :=
      ((continuous_abs.comp (continuous_id.sub continuous_const)).measurable.comp
        ProbabilityTheory.measurable_sampleMean_fin) isOpen_Ioi.measurableSet
    have heval : PKb.real
        {z : Fin K → Fin b → ℝ | s < |ProbabilityTheory.sampleMean (z j) - μ'|} =
        Pb.real {y : Fin b → ℝ | s < |ProbabilityTheory.sampleMean y - μ'|} := by
      simpa [Set.preimage] using
        (measurePreserving_eval (fun _ : Fin K ↦ Pb) j).measureReal_preimage
          hT_meas.nullMeasurableSet
    rw [heval]; exact mom_singlegroup_error hn hδ0 hδ1 hbd hb hbt
  rw [hpre_eq]
  have hmom := measureReal_lt_abs_medianOfMeans_sub_le_four_fifths_pow
    hmean_indep hmean_meas hsingle
  exact hmom.trans (four_fifths_pow_le_of_ge hδ0 hδ1 hK)

/-- Exact Median-of-Means error bound when `K = 4.5 * log (1 / δ)` and
`n = K * b`. -/
theorem momEstimatorWith_error_exact {p : Measure ℝ} (hp : IsAtomlessFiniteMeanDist p)
    {n K b : ℕ} [NeZero K] {δ : ℝ} (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hbd : stdTrimLevel n δ < 1) (hb : 0 < b) (hK : (K : ℝ) = 4.5 * Real.log (1 / δ))
    (hn_eq : n = K * b) :
    (Measure.pi fun _ : Fin n ↦ p).real
      {x | |distMean p - distMean (stdTrimmed n δ p)| +
        3 * distStdDev (stdTrimmed n δ p) * Real.sqrt (4.5 * Real.log (1 / δ) / (n : ℝ)) <
          |momEstimatorWith K b (Nat.le_of_eq (by rw [hn_eq])) x - distMean p|} ≤ δ := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hn_cast : (n : ℝ) = (K : ℝ) * (b : ℝ) := by exact_mod_cast hn_eq
  have hlog_eq : Real.log (1 / δ) = (K : ℝ) / 4.5 := by
    rw [eq_div_iff (by norm_num), mul_comm, ← hK]
  have hbt : (b : ℝ) * stdTrimLevel n δ ≤ 1 / 10 := by
    rw [stdTrimLevel_def, hlog_eq, hn_cast]
    have hval : (b : ℝ) * (0.45 * ((K : ℝ) / 4.5) / ((K : ℝ) * (b : ℝ))) = 1 / 10 := by
      field_simp [hK_pos.ne', hb_pos.ne']; norm_num
    exact hval.le
  have hsqrt_eq : 3 * distStdDev (stdTrimmed n δ p) *
      Real.sqrt (4.5 * Real.log (1 / δ) / (n : ℝ)) =
      3 * distStdDev (stdTrimmed n δ p) / Real.sqrt b := by
    rw [← hK, hn_cast, div_mul_cancel_left₀ hK_pos.ne', Real.sqrt_inv, ← div_eq_mul_inv]
  have hsub : {x : Fin n → ℝ | |distMean p - distMean (stdTrimmed n δ p)| +
        3 * distStdDev (stdTrimmed n δ p) * Real.sqrt (4.5 * Real.log (1 / δ) / (n : ℝ)) <
          |momEstimatorWith K b (Nat.le_of_eq (by rw [hn_eq])) x - distMean p|} ⊆
      {x : Fin n → ℝ | 3 * distStdDev (stdTrimmed n δ p) / Real.sqrt b <
        |momEstimatorWith K b (Nat.le_of_eq (by rw [hn_eq])) x -
          distMean (stdTrimmed n δ p)|} := by
    intro x hx; simp only [mem_ofPred_eq] at hx ⊢; rw [hsqrt_eq] at hx
    have htri := abs_add_le
      (momEstimatorWith K b (Nat.le_of_eq (by rw [hn_eq])) x - distMean (stdTrimmed n δ p))
      (distMean (stdTrimmed n δ p) - distMean p)
    rw [sub_add_sub_cancel, abs_sub_comm (distMean (stdTrimmed n δ p)) (distMean p)] at htri
    linarith
  have := hp.isProbabilityMeasure
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans
    (momEstimatorWith_sub_trimmedMean_error hp (Nat.le_of_eq (by rw [hn_eq])) hn hδ0 hδ1 hbd hb
      hbt hK.ge)

/-- Complementary high-probability form of `momEstimatorWith_error_exact`. -/
theorem probReal_momEstimatorWith_le_exact {p : Measure ℝ} (hp : IsAtomlessFiniteMeanDist p)
    {n K b : ℕ} [NeZero K] {δ : ℝ} (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hbd : stdTrimLevel n δ < 1) (hb : 0 < b) (hK : (K : ℝ) = 4.5 * Real.log (1 / δ))
    (hn_eq : n = K * b) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ p).real
      {x | |momEstimatorWith K b (Nat.le_of_eq (by rw [hn_eq])) x - distMean p| ≤
        |distMean p - distMean (stdTrimmed n δ p)| +
          3 * distStdDev (stdTrimmed n δ p) * Real.sqrt (4.5 * Real.log (1 / δ) / (n : ℝ))} := by
  have := hp.isProbabilityMeasure
  set B : ℝ := |distMean p - distMean (stdTrimmed n δ p)| +
    3 * distStdDev (stdTrimmed n δ p) * Real.sqrt (4.5 * Real.log (1 / δ) / (n : ℝ))
  have hm : MeasurableSet {x : Fin n → ℝ |
      |momEstimatorWith K b (Nat.le_of_eq (by rw [hn_eq])) x - distMean p| ≤ B} :=
    ((continuous_abs.comp (continuous_id.sub continuous_const)).measurable.comp
      (measurable_momEstimatorWith K b _)) isClosed_Iic.measurableSet
  have hc : {x : Fin n → ℝ | |momEstimatorWith K b (Nat.le_of_eq (by rw [hn_eq])) x -
        distMean p| ≤ B}ᶜ =
      {x : Fin n → ℝ |
        B < |momEstimatorWith K b (Nat.le_of_eq (by rw [hn_eq])) x - distMean p|} := by
    ext x; simp [not_le]
  have h1 := probReal_compl_eq_one_sub (μ := Measure.pi fun _ : Fin n ↦ p) hm
  have h2 : (Measure.pi fun _ : Fin n ↦ p).real
      {x | B < |momEstimatorWith K b (Nat.le_of_eq (by rw [hn_eq])) x - distMean p|} ≤ δ :=
    momEstimatorWith_error_exact hp hn hδ0 hδ1 hbd hb hK hn_eq
  rw [hc] at h1; linarith

/-! ### General unrounded Median-of-Means error bound -/

/-- When `0 < δ ≤ exp (-4)`, we have `18 ≤ 4.5 * log (1 / δ)`. -/
theorem four_point_five_log_ge_eighteen {δ : ℝ} (hδ0 : 0 < δ) (hδ_exp : δ ≤ Real.exp (-4)) :
    18 ≤ 4.5 * Real.log (1 / δ) := by
  have hinv : Real.exp 4 ≤ 1 / δ := by
    rw [le_div_iff₀ hδ0]
    calc Real.exp 4 * δ ≤ Real.exp 4 * Real.exp (-4) := by gcongr
      _ = 1 := by rw [← Real.exp_add]; norm_num
  have hlog : 4 ≤ Real.log (1 / δ) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 4) hinv
  linarith

/-- When `0 < δ ≤ exp (-4)`, `momGroups δ` simplifies to `Nat.ceil (4.5 * log (1 / δ))`. -/
theorem momGroups_eq_ceil {δ : ℝ} (hδ0 : 0 < δ) (hδ_exp : δ ≤ Real.exp (-4)) :
    momGroups δ = Nat.ceil (4.5 * Real.log (1 / δ)) := by
  have h18 := four_point_five_log_ge_eighteen hδ0 hδ_exp
  rw [momGroups_apply, max_eq_right (Nat.one_le_ceil_iff.mpr (by linarith))]

/-- When `0 < n`, `0 < δ ≤ exp (-4)`, and `log (1 / δ) / n ≤ 1 / 60`, the unrounded block size
`momGroupSize n δ` is strictly positive. -/
theorem momGroupSize_pos {n : ℕ} {δ : ℝ} (hn : 0 < n) (hδ0 : 0 < δ) (hδ_exp : δ ≤ Real.exp (-4))
    (hldn : Real.log (1 / δ) / (n : ℝ) ≤ 1 / 60) : 0 < momGroupSize n δ := by
  have h18 := four_point_five_log_ge_eighteen hδ0 hδ_exp
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h60 : Real.log (1 / δ) ≤ 1 / 60 * (n : ℝ) := (div_le_iff₀ hn_pos).mp hldn
  have hK_lt : (momGroups δ : ℝ) < 4.5 * Real.log (1 / δ) + 1 := by
    rw [momGroups_eq_ceil hδ0 hδ_exp]; exact Nat.ceil_lt_add_one (by linarith)
  have hK_le_n : momGroups δ ≤ n := by exact_mod_cast (by linarith : (momGroups δ : ℝ) ≤ (n : ℝ))
  rw [momGroupSize_apply]; exact Nat.div_pos hK_le_n (NeZero.pos (momGroups δ))

/-- For every `n > 0` and `δ : ℝ`, `(momGroupSize n δ : ℝ) * stdTrimLevel n δ ≤ 1 / 10`. -/
theorem momGroupSize_mul_stdTrimLevel_le {n : ℕ} {δ : ℝ} (hn : 0 < n) :
    (momGroupSize n δ : ℝ) * stdTrimLevel n δ ≤ 1 / 10 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmul_le : (momGroupSize n δ : ℝ) * (momGroups δ : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (by rw [mul_comm]; exact momGroups_mul_momGroupSize_le n δ)
  have hstep : (momGroupSize n δ : ℝ) * (4.5 * Real.log (1 / δ)) ≤ (n : ℝ) :=
    (mul_le_mul_of_nonneg_left (le_momGroups_cast δ) (Nat.cast_nonneg _)).trans hmul_le
  rw [stdTrimLevel_def]
  calc (momGroupSize n δ : ℝ) * (0.45 * Real.log (1 / δ) / (n : ℝ))
      = ((momGroupSize n δ : ℝ) * (4.5 * Real.log (1 / δ))) / (10 * (n : ℝ)) := by ring
    _ ≤ (n : ℝ) / (10 * (n : ℝ)) := by gcongr
    _ = 1 / 10 := by field_simp [hn_pos.ne']

/-- Rounding slack bound: under `0 < n`, `0 < δ ≤ exp (-4)`, and `log (1 / δ) / n ≤ 1 / 60`,
we have `3 / √(momGroupSize n δ) ≤ 4 * √(4.5 * log (1 / δ) / n)`. -/
theorem three_div_sqrt_momGroupSize_le {n : ℕ} {δ : ℝ} (hn : 0 < n) (hδ0 : 0 < δ)
    (hδ_exp : δ ≤ Real.exp (-4)) (hldn : Real.log (1 / δ) / (n : ℝ) ≤ 1 / 60) :
    3 / Real.sqrt (momGroupSize n δ) ≤ 4 * Real.sqrt (4.5 * Real.log (1 / δ) / (n : ℝ)) := by
  have h18 := four_point_five_log_ge_eighteen hδ0 hδ_exp
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h60 : Real.log (1 / δ) ≤ 1 / 60 * (n : ℝ) := (div_le_iff₀ hn_pos).mp hldn
  have hK_lt : (momGroups δ : ℝ) < 4.75 * Real.log (1 / δ) := by
    rw [momGroups_eq_ceil hδ0 hδ_exp]
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ 4.5 * Real.log (1 / δ))]
  have h12K : 12 * momGroups δ ≤ n := by
    exact_mod_cast (by push_cast; linarith : ((12 * momGroups δ : ℕ) : ℝ) ≤ (n : ℝ))
  have hb_ge_12 : (12 : ℝ) ≤ (momGroupSize n δ : ℝ) := by
    exact_mod_cast (by
      rw [momGroupSize_apply, Nat.le_div_iff_mul_le (NeZero.pos (momGroups δ))]; linarith [h12K])
  have hb_pos : (0 : ℝ) < (momGroupSize n δ : ℝ) := by linarith
  have hn_lt_real : (n : ℝ) < ((momGroupSize n δ : ℝ) + 1) * (momGroups δ : ℝ) := by
    exact_mod_cast (by
      rw [momGroupSize_apply, mul_comm]; exact Nat.lt_mul_div_succ n (NeZero.pos (momGroups δ)))
  have hnb : (n : ℝ) ≤ 8 * Real.log (1 / δ) * (momGroupSize n δ : ℝ) := by
    have hmul1 : ((momGroupSize n δ : ℝ) + 1) * (momGroups δ : ℝ) ≤
        ((13 / 12 : ℝ) * (momGroupSize n δ : ℝ)) * (4.75 * Real.log (1 / δ)) :=
      mul_le_mul (by linarith) hK_lt.le (Nat.cast_nonneg _) (by positivity)
    linarith
  have hsq : (3 / Real.sqrt (momGroupSize n δ)) ^ 2 ≤
      (4 * Real.sqrt (4.5 * Real.log (1 / δ) / (n : ℝ))) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hb_pos.le, Real.sq_sqrt (by positivity)]
    have halg : 9 / (momGroupSize n δ : ℝ) ≤ 16 * (4.5 * Real.log (1 / δ) / (n : ℝ)) := by
      rw [show (16 : ℝ) * (4.5 * Real.log (1 / δ) / (n : ℝ)) =
        (72 * Real.log (1 / δ)) / (n : ℝ) by ring, div_le_div_iff₀ hb_pos hn_pos]; linarith
    linarith
  exact le_of_sq_le_sq hsq (by positivity)

/-- General unrounded Median-of-Means upper bound (`\label{prop:MoM-error}` for arbitrary
`n > 0`, `0 < δ ≤ exp (-4)`, and `log (1 / δ) / n ≤ 1 / 60`). -/
theorem momEstimator_error_general {p : Measure ℝ} (hp : IsAtomlessFiniteMeanDist p) {n : ℕ}
    {δ : ℝ} (hn : 0 < n) (hδ0 : 0 < δ) (hδ_exp : δ ≤ Real.exp (-4))
    (hldn : Real.log (1 / δ) / (n : ℝ) ≤ 1 / 60) :
    (Measure.pi fun _ : Fin n ↦ p).real
      {x | |distMean p - distMean (stdTrimmed n δ p)| +
        4 * distStdDev (stdTrimmed n δ p) * Real.sqrt (4.5 * Real.log (1 / δ) / (n : ℝ)) <
          |momEstimator n δ x - distMean p|} ≤ δ := by
  have := hp.isProbabilityMeasure
  have hδ1 : δ < 1 := hδ_exp.trans_lt (Real.exp_lt_one_iff.mpr (by norm_num))
  have hbd : stdTrimLevel n δ < 1 := stdTrimLevel_lt_one_of_le (hldn.trans (by norm_num))
  have hcore := momEstimatorWith_sub_trimmedMean_error hp (momGroups_mul_momGroupSize_le n δ)
    hn hδ0 hδ1 hbd (momGroupSize_pos hn hδ0 hδ_exp hldn)
    (momGroupSize_mul_stdTrimLevel_le hn) (le_momGroups_cast δ)
  have hs_le : 3 * distStdDev (stdTrimmed n δ p) / Real.sqrt (momGroupSize n δ) ≤
      4 * distStdDev (stdTrimmed n δ p) * Real.sqrt (4.5 * Real.log (1 / δ) / (n : ℝ)) := by
    have hr := three_div_sqrt_momGroupSize_le hn hδ0 hδ_exp hldn
    have hmul := mul_le_mul_of_nonneg_left hr (distStdDev_nonneg (stdTrimmed n δ p))
    linarith [show 3 * distStdDev (stdTrimmed n δ p) / Real.sqrt (momGroupSize n δ) =
        distStdDev (stdTrimmed n δ p) * (3 / Real.sqrt (momGroupSize n δ)) by ring,
      show distStdDev (stdTrimmed n δ p) * (4 * Real.sqrt (4.5 * Real.log (1 / δ) / (n : ℝ))) =
        4 * distStdDev (stdTrimmed n δ p) * Real.sqrt (4.5 * Real.log (1 / δ) / (n : ℝ)) by ring]
  have hsub : {x : Fin n → ℝ | |distMean p - distMean (stdTrimmed n δ p)| +
        4 * distStdDev (stdTrimmed n δ p) * Real.sqrt (4.5 * Real.log (1 / δ) / (n : ℝ)) <
          |momEstimator n δ x - distMean p|} ⊆
      {x : Fin n → ℝ | 3 * distStdDev (stdTrimmed n δ p) / Real.sqrt (momGroupSize n δ) <
        |momEstimatorWith (momGroups δ) (momGroupSize n δ)
          (momGroups_mul_momGroupSize_le n δ) x - distMean (stdTrimmed n δ p)|} := by
    intro x hx; simp only [mem_ofPred_eq, momEstimator_apply] at hx ⊢
    have htri := abs_add_le
      (momEstimatorWith (momGroups δ) (momGroupSize n δ)
        (momGroups_mul_momGroupSize_le n δ) x - distMean (stdTrimmed n δ p))
      (distMean (stdTrimmed n δ p) - distMean p)
    rw [sub_add_sub_cancel, abs_sub_comm (distMean (stdTrimmed n δ p)) (distMean p)] at htri
    linarith
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans hcore

/-- Failure probability bound in terms of `4 * errorFn n δ p` for the canonical unrounded
Median-of-Means estimator `momEstimator n δ`. -/
theorem momEstimator_error_general_four_errorFn {p : Measure ℝ} (hp : IsAtomlessFiniteMeanDist p)
    {n : ℕ} {δ : ℝ} (hn : 0 < n) (hδ0 : 0 < δ) (hδ_exp : δ ≤ Real.exp (-4))
    (hldn : Real.log (1 / δ) / (n : ℝ) ≤ 1 / 60) :
    (Measure.pi fun _ : Fin n ↦ p).real
      {x | 4 * errorFn n δ p < |momEstimator n δ x - distMean p|} ≤ δ := by
  have := hp.isProbabilityMeasure
  have hsub : {x : Fin n → ℝ | 4 * errorFn n δ p < |momEstimator n δ x - distMean p|} ⊆
      {x : Fin n → ℝ | |distMean p - distMean (stdTrimmed n δ p)| +
        4 * distStdDev (stdTrimmed n δ p) * Real.sqrt (4.5 * Real.log (1 / δ) / (n : ℝ)) <
          |momEstimator n δ x - distMean p|} := by
    intro x hx; simp only [mem_ofPred_eq] at hx ⊢; rw [errorFn_def] at hx
    linarith [abs_nonneg (distMean p - distMean (stdTrimmed n δ p))]
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans
    (momEstimator_error_general hp hn hδ0 hδ_exp hldn)

/-- High-probability `4`-approximation guarantee: with probability at least `1 - δ`, the canonical
unrounded estimator `momEstimator n δ` achieves estimation error at most `4 * errorFn n δ p`. -/
theorem probReal_momEstimator_le_four_errorFn {p : Measure ℝ} (hp : IsAtomlessFiniteMeanDist p)
    {n : ℕ} {δ : ℝ} (hn : 0 < n) (hδ0 : 0 < δ) (hδ_exp : δ ≤ Real.exp (-4))
    (hldn : Real.log (1 / δ) / (n : ℝ) ≤ 1 / 60) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ p).real
      {x | |momEstimator n δ x - distMean p| ≤ 4 * errorFn n δ p} := by
  have := hp.isProbabilityMeasure
  have hm : MeasurableSet
      {x : Fin n → ℝ | |momEstimator n δ x - distMean p| ≤ 4 * errorFn n δ p} :=
    ((continuous_abs.comp (continuous_id.sub continuous_const)).measurable.comp
      (measurable_momEstimator n δ)) isClosed_Iic.measurableSet
  have hc : {x : Fin n → ℝ | |momEstimator n δ x - distMean p| ≤ 4 * errorFn n δ p}ᶜ =
      {x : Fin n → ℝ | 4 * errorFn n δ p < |momEstimator n δ x - distMean p|} := by
    ext x; simp [not_le]
  have h1 := probReal_compl_eq_one_sub (μ := Measure.pi fun _ : Fin n ↦ p) hm
  rw [hc] at h1; linarith [momEstimator_error_general_four_errorFn hp hn hδ0 hδ_exp hldn]

/-! ### Non-vacuity witness -/

/-- Joint non-vacuity witness on `TauCeti.Probability.uniformMeasure 0 1` verifying all
hypotheses of both `momEstimatorWith_error_exact` (at `K = 45`, `b = 100`, `n = 4500`,
`δ = Real.exp (-10)`) and `momEstimator_error_general` (at `n = 600`, `δ = Real.exp (-10)`). -/
theorem exists_momEstimator_nonvacuous_witness :
    ∃ p : Measure ℝ, IsAtomlessFiniteMeanDist p ∧
      (∃ (n K b : ℕ) (δ : ℝ) (_ : NeZero K) (hn_eq : n = K * b),
        0 < n ∧ 0 < δ ∧ δ < 1 ∧ stdTrimLevel n δ < 1 ∧ 0 < b ∧
          (K : ℝ) = 4.5 * Real.log (1 / δ) ∧ 0 < errorFn n δ p ∧
          (Measure.pi fun _ : Fin n ↦ p).real
            {x | |distMean p - distMean (stdTrimmed n δ p)| +
              3 * distStdDev (stdTrimmed n δ p) * Real.sqrt (4.5 * Real.log (1 / δ) / (n : ℝ)) <
                |momEstimatorWith K b (Nat.le_of_eq hn_eq.symm) x - distMean p|} ≤ δ) ∧
      (∃ (n : ℕ) (δ : ℝ),
        0 < n ∧ 0 < δ ∧ δ ≤ Real.exp (-4) ∧ Real.log (1 / δ) / (n : ℝ) ≤ 1 / 60 ∧
          0 < errorFn n δ p ∧
          1 - δ ≤ (Measure.pi fun _ : Fin n ↦ p).real
            {x | |momEstimator n δ x - distMean p| ≤ 4 * errorFn n δ p}) := by
  have hp : IsAtomlessFiniteMeanDist (TauCeti.Probability.uniformMeasure 0 1) :=
    isAtomlessFiniteMeanDist_uniformMeasure_zero_one
  have := hp.isProbabilityMeasure; have := hp.nullSingletonClass
  let δ : ℝ := Real.exp (-10)
  have hδ0 : 0 < δ := Real.exp_pos _
  have hδ1 : δ < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hlog : Real.log (1 / δ) = 10 := by
    dsimp only [δ]; rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  have hbd_4500 : stdTrimLevel 4500 δ < 1 := by rw [stdTrimLevel_def, hlog]; norm_num
  have hK : (45 : ℝ) = 4.5 * Real.log (1 / δ) := by rw [hlog]; norm_num
  have hexact := momEstimatorWith_error_exact hp (n := 4500) (K := 45) (b := 100) (δ := δ)
    (by norm_num) hδ0 hδ1 hbd_4500 (by norm_num) hK rfl
  have hδ_exp : δ ≤ Real.exp (-4) := Real.exp_le_exp.mpr (by norm_num)
  have hldn_600 : Real.log (1 / δ) / (600 : ℝ) ≤ 1 / 60 := by rw [hlog]; norm_num
  have hbd_600 : stdTrimLevel 600 δ < 1 :=
    stdTrimLevel_lt_one_of_le (hldn_600.trans (by norm_num))
  have hgen := probReal_momEstimator_le_four_errorFn hp (n := 600) (δ := δ)
    (by norm_num) hδ0 hδ_exp hldn_600
  refine ⟨TauCeti.Probability.uniformMeasure 0 1, hp,
    ⟨4500, 45, 100, δ, inferInstance, rfl, by norm_num, hδ0, hδ1, hbd_4500, by norm_num, hK,
      errorFn_pos (by norm_num) hδ0 hδ1 hbd_4500, by simpa using hexact⟩,
    ⟨600, δ, by norm_num, hδ0, hδ_exp, hldn_600, errorFn_pos (by norm_num) hδ0 hδ1 hbd_600,
      hgen⟩⟩

end Papers.arxiv_2311_12784
