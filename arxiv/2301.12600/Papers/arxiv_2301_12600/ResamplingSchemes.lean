module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake A. Soloff, Rina Foygel Barber, Rebecca
   Willett, "Bagging Provides Assumption-free Stability", arXiv:2301.12600 (v1),
   https://arxiv.org/abs/2301.12600. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2301_12600.Resampling
public import Mathlib.Data.List.OfFn
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import TauCeti.Probability.Distributions.Hypergeometric.Basic

import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import TauCeti.Data.Finset.Powerset
import TauCeti.Probability.Distributions.Hypergeometric.Sampling

/-!
# Concrete Resampling Schemes and Inclusion Parameters

Formalizes the four concrete resampling schemes (subbagging, Bernoulli subbagging, classical
bagging, and Poissonized bagging), their permutation symmetry, inclusion probabilities `p`,
negative pairwise inclusion covariances `q`, nondegeneracy, and hypergeometric / leave-one-out
properties from Jake A. Soloff, Rina Foygel Barber, and Rebecca Willett, *"Bagging Provides
Assumption-free Stability"*, `arXiv:2301.12600v1`.

## Main declarations

- `Papers.arxiv_2301_12600.subbaggingSupport`,
  `Papers.arxiv_2301_12600.subbaggingResampling`: uniform without-replacement resampling of
  length-`m` index bags from `Fin n`, together with finite support, symmetry,
  `inclusionProb = m / n`, `negInclusionCov = m * (n - m) / (n ^ 2 * (n - 1))`, nondegeneracy,
  leave-one-out conditioning `condResampling`, and hypergeometric intersection laws.
- `Papers.arxiv_2301_12600.bernoulliSubbaggingResampling`: Binomial-size without-replacement
  subbagging drawing `M ~ Binomial(n, m / n)` followed by `subbaggingResampling n M`, with
  finite support, symmetry, `inclusionProb = m / n`, `negInclusionCov = 0`, and nondegeneracy.
- `Papers.arxiv_2301_12600.classicalBaggingResampling`: uniform with-replacement resampling of
  length-`m` bags from `Fin n` with finite support, symmetry,
  `inclusionProb = 1 - (1 - 1 / n) ^ m`,
  `negInclusionCov = (1 - 1 / n) ^ (2 * m) - (1 - 2 / n) ^ m`, and nondegeneracy.
- `Papers.arxiv_2301_12600.poissonizedBaggingResampling`: Poisson-size with-replacement bagging
  drawing `M ~ Poisson(m)` followed by `classicalBaggingResampling n M`, with symmetry,
  `inclusionProb = 1 - exp(-m / n)`, `negInclusionCov = 0`, and nondegeneracy.

## Source correspondence

- `src/body.tex` (Section 3.1, Section 3.2,
  `\label{assumption:symmetry}`, `\label{def:p-q}`, `\label{tab-parameters}`,
  `\label{assumption:nondegeneracy}`, `\label{eqn-define-Qn-Qn1}`).
-/

public section

namespace Papers.arxiv_2301_12600

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal Nat

attribute [local instance] listDiscreteMeasurableSpace

local instance instMeasurableSingletonClassListSchemes {α : Type*} :
    MeasurableSingletonClass (List α) :=
  ⟨fun _ ↦ trivial⟩

section SubbaggingResampling

/-- Finite set of all duplicate-free bags of length `m` drawn from `Fin n`, defined as the image
of injective maps `Fin m → Fin n` under `List.ofFn`. -/
def subbaggingSupport (n m : ℕ) : Finset (List (Fin n)) :=
  (Finset.univ.filter (fun f : Fin m → Fin n ↦ Function.Injective f)).image List.ofFn

/-- Definitional equality for `subbaggingSupport`. -/
theorem subbaggingSupport_def (n m : ℕ) :
    subbaggingSupport n m =
      (Finset.univ.filter (fun f : Fin m → Fin n ↦ Function.Injective f)).image List.ofFn := by
  unfold subbaggingSupport; rfl

/-- A list belongs to `subbaggingSupport n m` if and only if it has length `m` and no duplicate
entries. -/
@[simp]
theorem mem_subbaggingSupport {n m : ℕ} {r : List (Fin n)} :
    r ∈ subbaggingSupport n m ↔ r.length = m ∧ r.Nodup := by
  rw [subbaggingSupport_def, Finset.mem_image]
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨List.length_ofFn, ?_⟩
    rw [List.nodup_iff_injective_get]
    intro i j hij
    have hval : f (Fin.cast List.length_ofFn i) = f (Fin.cast List.length_ofFn j) := by
      simpa only [List.get_ofFn] using hij
    exact Fin.cast_injective _ ((Finset.mem_filter.mp hf).2 hval)
  · rintro ⟨rfl, hnodup⟩
    exact ⟨r.get, Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.nodup_iff_injective_get.mp hnodup⟩,
      List.ofFn_get r⟩

/-- Exact cardinality `n.descFactorial m` of `subbaggingSupport n m`. -/
@[simp]
theorem card_subbaggingSupport (n m : ℕ) :
    #(subbaggingSupport n m) = n.descFactorial m := by
  rw [subbaggingSupport_def, Finset.card_image_of_injective _ List.ofFn_injective]
  have hbij : #(Finset.univ.filter (fun f : Fin m → Fin n ↦ Function.Injective f)) =
      Fintype.card (Fin m ↪ Fin n) :=
    Finset.card_bij (fun f hf ↦ ⟨f, (Finset.mem_filter.mp hf).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ funext fun i ↦ DFunLike.congr_fun h i)
      (fun e _ ↦ ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.injective⟩, by ext; rfl⟩)
  rw [hbij, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]

/-- `subbaggingSupport n m` is nonempty whenever `m ≤ n`. -/
theorem subbaggingSupport_nonempty {n m : ℕ} (hm : m ≤ n) :
    (subbaggingSupport n m).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hemp
  have hcard := card_subbaggingSupport n m
  rw [hemp, Finset.card_empty] at hcard
  exact (Nat.descFactorial_pos.mpr hm).ne' hcard.symm

/-- Subbagging resampling distribution drawing a sequence of `m` distinct indices uniformly
without replacement from `Fin n`. -/
noncomputable def subbaggingResampling (n m : ℕ) (hm : m ≤ n) : PMF (List (Fin n)) :=
  PMF.ofFinset
    (fun r ↦ if r ∈ subbaggingSupport n m then (#(subbaggingSupport n m) : ℝ≥0∞)⁻¹ else 0)
    (subbaggingSupport n m)
    (by
      have hne : #(subbaggingSupport n m) ≠ 0 :=
        Finset.card_ne_zero.mpr (subbaggingSupport_nonempty hm)
      rw [Finset.sum_congr rfl fun _ hr ↦ ite_eq_left hr, Finset.sum_const, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hne) (ENNReal.natCast_ne_top _))
    (fun _ hr ↦ ite_eq_right hr)

/-- Definitional equality for `subbaggingResampling`. -/
theorem subbaggingResampling_def (n m : ℕ) (hm : m ≤ n) :
    subbaggingResampling n m hm =
      PMF.ofFinset
        (fun r ↦ if r ∈ subbaggingSupport n m then (#(subbaggingSupport n m) : ℝ≥0∞)⁻¹ else 0)
        (subbaggingSupport n m)
        (by
          have hne : #(subbaggingSupport n m) ≠ 0 :=
            Finset.card_ne_zero.mpr (subbaggingSupport_nonempty hm)
          rw [Finset.sum_congr rfl fun _ hr ↦ ite_eq_left hr, Finset.sum_const, nsmul_eq_mul]
          exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hne) (ENNReal.natCast_ne_top _))
        (fun _ hr ↦ ite_eq_right hr) := by
  unfold subbaggingResampling; rfl

/-- Pointwise probability mass of `subbaggingResampling n m hm` at a bag `r`. -/
@[simp]
theorem subbaggingResampling_apply (n m : ℕ) (hm : m ≤ n) (r : List (Fin n)) :
    subbaggingResampling n m hm r =
      if r ∈ subbaggingSupport n m then (n.descFactorial m : ℝ≥0∞)⁻¹ else 0 := by
  rw [subbaggingResampling_def, PMF.ofFinset_apply, card_subbaggingSupport]

/-- The support of `subbaggingResampling n m hm` equals `subbaggingSupport n m`. -/
@[simp]
theorem support_subbaggingResampling {n m : ℕ} (hm : m ≤ n) :
    (subbaggingResampling n m hm).support = (subbaggingSupport n m : Set (List (Fin n))) := by
  ext r; rw [PMF.mem_support_iff, subbaggingResampling_apply]
  have hpos : (n.descFactorial m : ℝ≥0∞)⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  by_cases hr : r ∈ subbaggingSupport n m <;> simp [hr, hpos]

/-- `subbaggingResampling n m hm` has finite support. -/
theorem support_subbaggingResampling_finite {n m : ℕ} (hm : m ≤ n) :
    (subbaggingResampling n m hm).support.Finite := by
  rw [support_subbaggingResampling hm]; exact (subbaggingSupport n m).finite_toSet

/-- Permuting indices preserves membership in `subbaggingSupport n m`. -/
theorem map_perm_mem_subbaggingSupport {n m : ℕ} (σ : Equiv.Perm (Fin n)) (r : List (Fin n)) :
    r.map σ ∈ subbaggingSupport n m ↔ r ∈ subbaggingSupport n m := by
  simp [mem_subbaggingSupport, List.nodup_map_iff σ.injective]

/-- Subbagging is permutation-invariant (`IsSymmetricResampling`). -/
theorem isSymmetricResampling_subbaggingResampling {n m : ℕ} (hm : m ≤ n) :
    IsSymmetricResampling (subbaggingResampling n m hm) := by
  rw [isSymmetricResampling_iff]; intro r σ
  simp only [subbaggingResampling_apply, map_perm_mem_subbaggingSupport]

/-- The probability measure associated to `subbaggingResampling n m hm` coincides with the finite
uniform measure `uniformOn (subbaggingSupport n m)`. -/
theorem toMeasure_subbaggingResampling_eq_uniformOn {n m : ℕ} (hm : m ≤ n) :
    (subbaggingResampling n m hm).toMeasure =
      uniformOn (subbaggingSupport n m : Set (List (Fin n))) := by
  apply Measure.ext_of_singleton; intro r
  rw [PMF.toMeasure_apply_singleton _ _ .of_discrete,
    Finset.uniformOn_coe_finset_apply_singleton, subbaggingResampling_apply, card_subbaggingSupport]
  by_cases hr : r ∈ subbaggingSupport n m <;> simp [hr]

/-- Any bag `r` with nonzero singleton mass under `(subbaggingResampling n m hm).toMeasure` lies
in `subbaggingSupport n m`. -/
theorem mem_subbaggingSupport_of_toMeasure_singleton_ne_zero {n m : ℕ} {hm : m ≤ n}
    {r : List (Fin n)} (hr : (subbaggingResampling n m hm).toMeasure {r} ≠ 0) :
    r ∈ subbaggingSupport n m := by
  by_contra hnot
  exact hr (by rw [PMF.toMeasure_apply_singleton _ _ .of_discrete,
    subbaggingResampling_apply, ite_eq_right hnot])

/-- Real measure of any event under `subbaggingResampling` as a normalized filter cardinality. -/
theorem subbaggingResampling_measureReal_apply {n m : ℕ} (hm : m ≤ n)
    (P : List (Fin n) → Prop) [DecidablePred P] :
    (subbaggingResampling n m hm).toMeasure.real {r | P r} =
      (#((subbaggingSupport n m).filter P) : ℝ) / (n.descFactorial m : ℝ) := by
  rw [toMeasure_subbaggingResampling_eq_uniformOn hm, Measure.real_def,
    ← uniformOn_inter_self (subbaggingSupport n m).finite_toSet,
    show (subbaggingSupport n m : Set (List (Fin n))) ∩ {r | P r} =
        (((subbaggingSupport n m).filter P) : Set (List (Fin n))) by ext r; simp,
    uniformOn_apply_finset, Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
    card_subbaggingSupport, ENNReal.toReal_div]
  simp

/-- Pushing `subbaggingResampling n m hm` forward along `List.toFinset` yields the uniform
distribution on `m`-element subsets `(Finset.univ : Finset (Fin n)).powersetCard m`. -/
theorem subbaggingResampling_map_toFinset {n m : ℕ} (hm : m ≤ n) :
    (subbaggingResampling n m hm).toMeasure.map List.toFinset =
      uniformOn (((Finset.univ : Finset (Fin n)).powersetCard m) : Set (Finset (Fin n))) := by
  classical
  rw [toMeasure_subbaggingResampling_eq_uniformOn hm]
  apply Measure.ext_of_singleton; intro u
  rw [Measure.map_apply_of_aemeasurable (Finset.aemeasurable_uniformOn_finset _ _)
      (measurableSet_singleton u), Finset.uniformOn_coe_finset_apply_singleton,
    ← uniformOn_inter_self (subbaggingSupport n m).finite_toSet,
    show (subbaggingSupport n m : Set (List (Fin n))) ∩ List.toFinset ⁻¹' {u} =
        (((subbaggingSupport n m).filter fun r ↦ r.toFinset = u) : Set (List (Fin n))) by
      ext r; simp,
    uniformOn_apply_finset, Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
    card_subbaggingSupport, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  by_cases hu : u ∈ (Finset.univ : Finset (Fin n)).powersetCard m
  · rw [ite_eq_left hu]
    let e : Fin m ≃ u :=
      (Fintype.equivFinOfCardEq (by simp [(Finset.mem_powersetCard.mp hu).2])).symm
    have hfiber : #((subbaggingSupport n m).filter fun r ↦ r.toFinset = u) = m.factorial := by
      rw [← show Fintype.card (Equiv.Perm (Fin m)) = m.factorial by
          rw [Fintype.card_perm, Fintype.card_fin]]
      refine Finset.card_bij (fun r hr ↦ ?_) (fun _ _ ↦ Finset.mem_univ _)
        (fun r₁ hr₁ r₂ hr₂ hEq ↦ ?_) (fun τ _ ↦ ?_)
      · obtain ⟨⟨hlen, hnodup⟩, hto⟩ :=
          (Finset.mem_filter.mp hr).imp_left mem_subbaggingSupport.mp
        let f : Fin m → u := fun j ↦ ⟨r[j.1]'((hlen ▸ j.2)), by
          rw [← hto, List.mem_toFinset]; exact List.getElem_mem _⟩
        have hfinj : Function.Injective f := fun _ _ hj ↦ Fin.cast_injective hlen.symm
          ((List.nodup_iff_injective_get.mp hnodup) (congrArg Subtype.val hj))
        exact Equiv.ofBijective (e.symm ∘ f)
          (Finite.injective_iff_bijective.mp (e.symm.injective.comp hfinj))
      · obtain ⟨⟨hlen₁, _⟩, _⟩ := (Finset.mem_filter.mp hr₁).imp_left mem_subbaggingSupport.mp
        obtain ⟨⟨hlen₂, _⟩, _⟩ := (Finset.mem_filter.mp hr₂).imp_left mem_subbaggingSupport.mp
        exact List.ext_getElem (hlen₁.trans hlen₂.symm) fun idx h1 _ ↦
          congrArg Subtype.val (e.symm.injective (DFunLike.congr_fun hEq ⟨idx, hlen₁ ▸ h1⟩))
      · let g : Fin m → Fin n := fun j ↦ (e (τ j)).1
        refine ⟨List.ofFn g, Finset.mem_filter.mpr ⟨mem_subbaggingSupport.mpr
          ⟨List.length_ofFn, List.nodup_ofFn.mpr
            (Subtype.val_injective.comp (e.injective.comp τ.injective))⟩, ?_⟩,
          by ext j; simp [g]⟩
        ext x; simp only [List.mem_toFinset, List.mem_ofFn, g]
        exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (e (τ j)).2, fun hx ↦ ⟨τ.symm (e.symm ⟨x, hx⟩), by simp⟩⟩
    rw [hfiber, Nat.descFactorial_eq_factorial_mul_choose n m, Nat.cast_mul]
    nth_rw 1 [← mul_one (m.factorial : ℝ≥0∞)]
    rw [ENNReal.mul_div_mul_left 1 _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
        (ENNReal.natCast_ne_top _), one_div]
  · rw [ite_eq_right hu]
    have hemp : ((subbaggingSupport n m).filter fun r ↦ r.toFinset = u) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun r hr hru ↦ hu (Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by
          obtain ⟨hlen, hnodup⟩ := mem_subbaggingSupport.mp hr
          rw [← hru, List.toFinset_card_of_nodup hnodup, hlen]⟩)
    simp [hemp]

/-- Counting elements of a marked subset `t : Finset (Fin n)` inside a bag drawn from
`subbaggingResampling n m hm` follows `TauCeti.Probability.hypergeometricMeasure n #t m`. -/
theorem subbaggingResampling_map_card_inter {n m : ℕ} (hm : m ≤ n) (t : Finset (Fin n)) :
    (subbaggingResampling n m hm).toMeasure.map (fun r ↦ #(r.toFinset ∩ t)) =
      TauCeti.Probability.hypergeometricMeasure n #t m := by
  change (subbaggingResampling n m hm).toMeasure.map ((fun u ↦ #(u ∩ t)) ∘ List.toFinset) = _
  rw [← Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
    subbaggingResampling_map_toFinset hm, Finset.map_card_inter_uniformOn_powersetCard]
  simp

/-- Cardinality of `{i : Fin n | i.1 < K}` when `K ≤ n`. -/
theorem card_filter_lt_fin {n K : ℕ} (hK : K ≤ n) :
    #(Finset.univ.filter fun i : Fin n ↦ i.1 < K) = K :=
  (Finset.card_bij (fun i _ ↦ i.1)
    (fun _ hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun k hk ↦ ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) hK⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)).trans
    (Finset.card_range K)

/-- Counting indices `< K` (`K ≤ n`) in a subbagging sample `r ~ subbaggingResampling n m hm`
has exact law `TauCeti.Probability.hypergeometricMeasure n K m`. -/
theorem subbaggingResampling_map_card_filter_lt {n K m : ℕ} (hK : K ≤ n) (hm : m ≤ n) :
    (subbaggingResampling n m hm).toMeasure.map
        (fun r : List (Fin n) ↦ (r.countP fun i ↦ decide (i.1 < K))) =
      TauCeti.Probability.hypergeometricMeasure n K m := by
  let t : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.1 < K)
  have hae : (fun r : List (Fin n) ↦ (r.countP fun i ↦ decide (i.1 < K))) =ᵐ[
      (subbaggingResampling n m hm).toMeasure] (fun r ↦ #(r.toFinset ∩ t)) := by
    refine ae_iff_of_countable.mpr fun r hr ↦ ?_
    dsimp only
    have hnodup :=
      (mem_subbaggingSupport.mp (mem_subbaggingSupport_of_toMeasure_singleton_ne_zero hr)).2
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnodup.filter _),
      show (r.filter fun i : Fin n ↦ decide (i.1 < K)).toFinset = r.toFinset ∩ t by ext i; simp [t]]
  rw [Measure.map_congr hae, subbaggingResampling_map_card_inter hm t, card_filter_lt_fin hK]

/-- Single-index inclusion probability `inclusionProb (subbaggingResampling n m hm) = m / n`
for `0 < n`. -/
@[simp]
theorem inclusionProb_subbaggingResampling {n m : ℕ} (hm : m ≤ n) (hn : 0 < n) :
    inclusionProb (subbaggingResampling n m hm) = (m : ℝ) / (n : ℝ) := by
  rw [inclusionProb_def, dite_eq_left hn, inclusionProbOf_def]
  let t : Finset (Fin n) := {⟨0, hn⟩}
  have hev : {r : List (Fin n) | (⟨0, hn⟩ : Fin n) ∈ r} =
      (fun r : List (Fin n) ↦ #(r.toFinset ∩ t)) ⁻¹' ({1} : Set ℕ) := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, t]
    by_cases h0 : (⟨0, hn⟩ : Fin n) ∈ r <;> simp [h0]
  rw [hev, Measure.real_def,
    ← Measure.map_apply (measurable_of_countable _) (measurableSet_singleton 1),
    subbaggingResampling_map_card_inter hm t, Finset.card_singleton, ← Measure.real_def,
    TauCeti.Probability.hypergeometricMeasure_real_singleton (Nat.succ_le_of_lt hn) 1]
  by_cases hm0 : m = 0
  · subst hm0; simp
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    rw [ite_eq_left hm1, Nat.choose_self, Nat.cast_one, one_mul]
    have hchooseR : (n : ℝ) * ((n - 1).choose (m - 1) : ℝ) = (m : ℝ) * (n.choose m : ℝ) := by
      exact_mod_cast (by simpa [Nat.descFactorial_one, Nat.mul_comm] using
        (Nat.descFactorial_mul_choose (m := 1) hm1 n).symm :
        n * (n - 1).choose (m - 1) = m * n.choose m)
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hcnR : (n.choose m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hm)
    field_simp [hnR, hcnR]; linarith

/-- Pairwise inclusion probability `m * (m - 1) / (n * (n - 1))` for distinct indices under
subbagging (`1 < n`). -/
theorem pairInclusionProbOf_subbaggingResampling {n m : ℕ} (hm : m ≤ n)
    {i j : Fin n} (hij : i ≠ j) :
    pairInclusionProbOf (subbaggingResampling n m hm) i j =
      (m : ℝ) * ((m : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1)) := by
  have hn : 1 < n := by
    by_contra hle
    exact hij (@Subsingleton.elim _ (Fin.subsingleton_iff_le_one.mpr (not_lt.mp hle)) i j)
  rw [pairInclusionProbOf_def]
  let t : Finset (Fin n) := {i, j}
  have hev : {r : List (Fin n) | i ∈ r ∧ j ∈ r} =
      (fun r : List (Fin n) ↦ #(r.toFinset ∩ t)) ⁻¹' ({2} : Set ℕ) := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hi, hj⟩
      have : r.toFinset ∩ t = t := Finset.inter_eq_right.mpr fun x hx ↦ by
        simp only [t, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [hi, hj]
      rw [this, Finset.card_pair hij]
    · intro hcard
      have heq : r.toFinset ∩ t = t := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
        (by rw [Finset.card_pair hij, hcard])
      have hi_mem : i ∈ r.toFinset ∩ t := by rw [heq]; simp [t]
      have hj_mem : j ∈ r.toFinset ∩ t := by rw [heq]; simp [t]
      exact ⟨List.mem_toFinset.mp (Finset.mem_inter.mp hi_mem).1,
        List.mem_toFinset.mp (Finset.mem_inter.mp hj_mem).1⟩
  rw [hev, Measure.real_def,
    ← Measure.map_apply (measurable_of_countable _) (measurableSet_singleton 2),
    subbaggingResampling_map_card_inter hm t, Finset.card_pair hij, ← Measure.real_def,
    TauCeti.Probability.hypergeometricMeasure_real_singleton (Nat.succ_le_of_lt hn) 2]
  by_cases hm2 : 2 ≤ m
  · rw [ite_eq_left hm2, Nat.choose_self, Nat.cast_one, one_mul]
    have hnat : (m - 1) * m * n.choose m = (n - 1) * n * (n - 2).choose (m - 2) := by
      simpa [Nat.descFactorial_succ, Nat.mul_assoc] using
        Nat.descFactorial_mul_choose (m := 2) hm2 n
    have hreal : ((m : ℝ) - 1) * (m : ℝ) * (n.choose m : ℝ) =
        ((n : ℝ) - 1) * (n : ℝ) * ((n - 2).choose (m - 2) : ℝ) := by
      rw [← show ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 by rw [Nat.cast_sub (by omega)]; norm_num,
        ← show ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 by rw [Nat.cast_sub (by omega)]; norm_num]
      exact_mod_cast hnat
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1R : (n : ℝ) - 1 ≠ 0 := by have : (1 : ℝ) < n := Nat.one_lt_cast.mpr hn; linarith
    have hcnR : (n.choose m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hm)
    field_simp [hnR, hn1R, hcnR]; linarith
  · rw [ite_eq_right hm2]
    have : m ≤ 1 := by omega
    interval_cases m <;> simp

/-- Negative inclusion covariance `negInclusionCov (subbaggingResampling n m hm) =
m * (n - m) / (n ^ 2 * (n - 1))` for `1 < n`. -/
@[simp]
theorem negInclusionCov_subbaggingResampling {n m : ℕ} (hm : m ≤ n) (hn : 1 < n) :
    negInclusionCov (subbaggingResampling n m hm) =
      (m : ℝ) * ((n : ℝ) - (m : ℝ)) / ((n : ℝ) ^ 2 * ((n : ℝ) - 1)) := by
  have hn0 : 0 < n := lt_trans Nat.zero_lt_one hn
  rw [negInclusionCov_def, dite_eq_left hn, inclusionProb_subbaggingResampling hm hn0,
    pairInclusionProbOf_subbaggingResampling hm (show (⟨0, hn0⟩ : Fin n) ≠ ⟨1, hn⟩ by
      simp [Fin.ext_iff])]
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
  have hn1R : (n : ℝ) - 1 ≠ 0 := by have : (1 : ℝ) < n := Nat.one_lt_cast.mpr hn; linarith
  field_simp [hnR, hn1R]; ring

/-- Subbagging `m` out of `n` is nondegenerate whenever `1 ≤ m` and `m < n`. -/
theorem isNondegenerateResampling_subbaggingResampling {n m : ℕ}
    (hm1 : 1 ≤ m) (hmn : m < n) :
    IsNondegenerateResampling (subbaggingResampling n m hmn.le) := by
  have hn1 : 1 < n := lt_of_le_of_lt hm1 hmn
  have hn0 : 0 < n := lt_trans Nat.zero_lt_one hn1
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hmnR : (m : ℝ) < n := Nat.cast_lt.mpr hmn
  have hn1R : (0 : ℝ) < (n : ℝ) - 1 := by have : (1 : ℝ) < n := Nat.one_lt_cast.mpr hn1; linarith
  have hnmR : (0 : ℝ) ≤ (n : ℝ) - m := sub_nonneg.mpr hmnR.le
  rw [isNondegenerateResampling_iff, inclusionProb_subbaggingResampling hmn.le hn0,
    negInclusionCov_subbaggingResampling hmn.le hn1]
  exact ⟨⟨div_pos hmR hnR, (div_lt_one hnR).mpr hmnR⟩, by positivity⟩

/-- Conditioning `subbaggingResampling n m` on excluding an observation yields
`subbaggingResampling (n - 1) m`. -/
@[simp]
theorem condResampling_subbaggingResampling {n m : ℕ} (hmn : m < n)
    (hsym : IsSymmetricResampling (subbaggingResampling n m hmn.le))
    (hn : 0 < n)
    (hp : inclusionProb (subbaggingResampling n m hmn.le) < 1) :
    condResampling (subbaggingResampling n m hmn.le) hsym hn hp =
      subbaggingResampling (n - 1) m (Nat.le_pred_of_lt hmn) := by
  have hm' : m ≤ n - 1 := Nat.le_pred_of_lt hmn
  let i₀ : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hmem_lift : ∀ r' : List (Fin (n - 1)),
      liftLooBag i₀ r' ∈ subbaggingSupport n m ↔ r' ∈ subbaggingSupport (n - 1) m := fun r' ↦ by
    rw [liftLooBag_def, mem_subbaggingSupport, mem_subbaggingSupport,
      List.length_map, List.nodup_map_iff (looIndex_injective i₀)]
  ext r'
  rw [← ENNReal.toReal_eq_toReal_iff' ((condResampling _ hsym hn hp).apply_ne_top r')
    ((subbaggingResampling (n - 1) m hm').apply_ne_top r'),
    condResampling_toReal_eq hsym hn hp i₀ r', subbaggingResampling_apply,
    subbaggingResampling_apply, inclusionProb_subbaggingResampling hmn.le hn]
  by_cases hr' : r' ∈ subbaggingSupport (n - 1) m
  · rw [ite_eq_left ((hmem_lift r').mpr hr'), ite_eq_left hr', ENNReal.toReal_inv,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hdesc : n.descFactorial m * (n - m) = n * (n - 1).descFactorial m := by
      cases n with
      | zero => omega
      | succ k =>
        have hsub : k + 1 - m = k - m + 1 := by omega
        have h1 := Nat.descFactorial_succ (k + 1) m
        have h2 := Nat.succ_descFactorial_succ k m
        rw [Nat.add_sub_cancel, hsub]; rw [hsub] at h1; linarith
    have hdescR : (n.descFactorial m : ℝ) * ((n - m : ℕ) : ℝ) =
        (n : ℝ) * ((n - 1).descFactorial m : ℝ) := by exact_mod_cast hdesc
    have hd1 : (0 : ℝ) < (n.descFactorial m : ℝ) :=
      Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hmn.le)
    have hd2 : (0 : ℝ) < ((n - 1).descFactorial m : ℝ) :=
      Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hm')
    have hnm0 : ((n - m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show (1 : ℝ) - (m : ℝ) / n = ((n - m : ℕ) : ℝ) / n by
      rw [Nat.cast_sub hmn.le]; field_simp [hnR.ne']]
    field_simp [hnR.ne', hd1.ne', hd2.ne', hnm0]; linarith
  · simp [hr', show liftLooBag i₀ r' ∉ subbaggingSupport n m from fun h ↦ hr' ((hmem_lift r').mp h)]

/-- Simplified stability constant `(1 / (4 * n)) * (p / (1 - p) + q / (1 - p)^2) =
m / (4 * (n - 1) * (n - m))` for subbagging (`1 < n`, `m < n`). -/
theorem subbagging_stability_lhs_eq {n m : ℕ} (hn : 1 < n) (hmn : m < n) :
    (1 / (4 * (n : ℝ))) *
        (inclusionProb (subbaggingResampling n m hmn.le) /
            (1 - inclusionProb (subbaggingResampling n m hmn.le)) +
          negInclusionCov (subbaggingResampling n m hmn.le) /
            (1 - inclusionProb (subbaggingResampling n m hmn.le)) ^ 2) =
      (m : ℝ) / (4 * ((n : ℝ) - 1) * ((n : ℝ) - (m : ℝ))) := by
  have hn0 : 0 < n := lt_trans Nat.zero_lt_one hn
  rw [inclusionProb_subbaggingResampling hmn.le hn0,
    negInclusionCov_subbaggingResampling hmn.le hn]
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
  have hn1R : (n : ℝ) - 1 ≠ 0 := by have : (1 : ℝ) < n := Nat.one_lt_cast.mpr hn; linarith
  have hnmR : (n : ℝ) - m ≠ 0 := by have : (m : ℝ) < n := Nat.cast_lt.mpr hmn; linarith
  have h1p : (1 : ℝ) - (m : ℝ) / n ≠ 0 := by
    intro h
    have : (m : ℝ) = n := by field_simp [hnR] at h; linarith
    exact hnmR (by linarith)
  field_simp [hnR, hn1R, hnmR, h1p]; ring

end SubbaggingResampling

section BernoulliSubbaggingResampling

/-- Inclusion-rate parameter `m / n ∈ [0, 1]` for Bernoulli subbagging (`m ≤ n`). -/
noncomputable def bernoulliSubbaggingProb (n m : ℕ) (hm : m ≤ n) : unitInterval :=
  ⟨(m : ℝ) / (n : ℝ),
    ⟨by positivity, div_le_one_of_le₀ (Nat.cast_le.mpr hm) (Nat.cast_nonneg n)⟩⟩

/-- Real coercion of `bernoulliSubbaggingProb n m hm`. -/
@[simp]
theorem coe_bernoulliSubbaggingProb (n m : ℕ) (hm : m ≤ n) :
    (bernoulliSubbaggingProb n m hm : ℝ) = (m : ℝ) / (n : ℝ) := by
  unfold bernoulliSubbaggingProb; rfl

/-- Every point in the support of `(ProbabilityTheory.binomial n p).toPMF` is at most `n`. -/
theorem le_of_mem_support_binomial_toPMF {n M : ℕ} {p : unitInterval}
    (hM : M ∈ (ProbabilityTheory.binomial n p).toPMF.support) : M ≤ n := by
  by_contra hlt
  rw [PMF.mem_support_iff, Measure.toPMF_apply, ProbabilityTheory.binomial_singleton,
    Nat.choose_eq_zero_of_lt (not_le.mp hlt), Nat.cast_zero, zero_mul, zero_mul,
    ENNReal.ofReal_zero] at hM
  exact hM rfl

/-- Bernoulli subbagging resampling distribution: draws bag size `M ~ Binomial(n, m / n)` and then
samples `M` distinct indices uniformly without replacement from `Fin n`. -/
noncomputable def bernoulliSubbaggingResampling (n m : ℕ) (hm : m ≤ n) : PMF (List (Fin n)) :=
  (ProbabilityTheory.binomial n (bernoulliSubbaggingProb n m hm)).toPMF.bindOnSupport
    (fun M hM ↦ subbaggingResampling n M (le_of_mem_support_binomial_toPMF hM))

/-- Definitional equality for `bernoulliSubbaggingResampling`. -/
theorem bernoulliSubbaggingResampling_def (n m : ℕ) (hm : m ≤ n) :
    bernoulliSubbaggingResampling n m hm =
      (ProbabilityTheory.binomial n (bernoulliSubbaggingProb n m hm)).toPMF.bindOnSupport
        (fun M hM ↦ subbaggingResampling n M (le_of_mem_support_binomial_toPMF hM)) := by
  unfold bernoulliSubbaggingResampling; rfl

/-- Bernoulli subbagging is permutation-invariant (`IsSymmetricResampling`). -/
theorem isSymmetricResampling_bernoulliSubbaggingResampling {n m : ℕ} (hm : m ≤ n) :
    IsSymmetricResampling (bernoulliSubbaggingResampling n m hm) := by
  rw [isSymmetricResampling_iff]; intro r σ
  rw [bernoulliSubbaggingResampling_def, PMF.bindOnSupport_apply, PMF.bindOnSupport_apply]
  refine tsum_congr fun M ↦ ?_
  split_ifs with hM
  · rfl
  · rw [(isSymmetricResampling_iff _).mp
      (isSymmetricResampling_subbaggingResampling (le_of_mem_support_binomial_toPMF hM)) r σ]

/-- `bernoulliSubbaggingResampling n m hm` has finite support. -/
theorem support_bernoulliSubbaggingResampling_finite {n m : ℕ} (hm : m ≤ n) :
    (bernoulliSubbaggingResampling n m hm).support.Finite := by
  refine ((Finset.range (n + 1)).biUnion (subbaggingSupport n)).finite_toSet.subset fun r hr ↦ ?_
  rw [bernoulliSubbaggingResampling_def, PMF.mem_support_bindOnSupport_iff] at hr
  obtain ⟨M, hM, hrM⟩ := hr
  rw [support_subbaggingResampling] at hrM
  exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
    ⟨M, Finset.mem_range.mpr (Nat.lt_succ_of_le (le_of_mem_support_binomial_toPMF hM)), hrM⟩)

private lemma bernoulliSubbagging_measureReal_eq_sum {n m : ℕ} (hm : m ≤ n)
    (E : Set (List (Fin n))) :
    (bernoulliSubbaggingResampling n m hm).toMeasure.real E =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * ((m : ℝ) / (n : ℝ)) ^ k * (1 - (m : ℝ) / (n : ℝ)) ^ (n - k) *
          (if hk : k ≤ n then (subbaggingResampling n k hk).toMeasure.real E else 0) := by
  set q := bernoulliSubbaggingProb n m hm
  set B := (ProbabilityTheory.binomial n q).toPMF
  rw [Measure.real_def, bernoulliSubbaggingResampling_def,
    PMF.toMeasure_bindOnSupport_apply _ _ .of_discrete,
    tsum_eq_sum (s := Finset.range (n + 1)) fun k hk ↦ by
      have h0 : B k = 0 := by_contra fun hne ↦
        hk (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_of_mem_support_binomial_toPMF hne)))
      exact mul_eq_zero.mpr (Or.inl h0),
    ENNReal.toReal_sum fun k _ ↦ ENNReal.mul_ne_top (B.apply_ne_top k) (by
      split_ifs <;> simp [measure_ne_top])]
  refine Finset.sum_congr rfl fun k hk_mem ↦ ?_
  have hk : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
  have hprod : B k * (if h : B k = 0 then 0 else
      (subbaggingResampling n k (le_of_mem_support_binomial_toPMF h)).toMeasure E) =
      B k * (subbaggingResampling n k hk).toMeasure E := by by_cases h : B k = 0 <;> simp [h]
  rw [hprod, ENNReal.toReal_mul, dite_eq_left hk, ← Measure.real_def]
  have hBk : (B k).toReal =
      (n.choose k : ℝ) * ((m : ℝ) / (n : ℝ)) ^ k * (1 - (m : ℝ) / (n : ℝ)) ^ (n - k) := by
    change ((ProbabilityTheory.binomial n q).toPMF k).toReal = _
    rw [Measure.toPMF_apply, ← Measure.real_def, ProbabilityTheory.binomial_real_singleton,
      coe_bernoulliSubbaggingProb]
  rw [hBk]

/-- Single-index inclusion probability `inclusionProb (bernoulliSubbaggingResampling n m hm) =
m / n` for `0 < n`. -/
@[simp]
theorem inclusionProb_bernoulliSubbaggingResampling {n m : ℕ} (hm : m ≤ n) (hn : 0 < n) :
    inclusionProb (bernoulliSubbaggingResampling n m hm) = (m : ℝ) / (n : ℝ) := by
  let i₀ : Fin n := ⟨0, hn⟩; set x : ℝ := (m : ℝ) / (n : ℝ)
  rw [inclusionProb_def, dite_eq_left hn, inclusionProbOf_def,
    bernoulliSubbagging_measureReal_eq_sum hm {r | i₀ ∈ r}]
  have hsub : ∀ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k) *
        (if hk : k ≤ n then (subbaggingResampling n k hk).toMeasure.real {r | i₀ ∈ r} else 0) =
      (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k) * ((k : ℝ) / (n : ℝ)) := fun k hk_mem ↦ by
    have hk : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
    have hp := inclusionProb_subbaggingResampling hk hn
    rw [inclusionProb_def, dite_eq_left hn, inclusionProbOf_def] at hp; rw [dite_eq_left hk, hp]
  rw [Finset.sum_congr rfl hsub, Finset.sum_range_succ', Nat.cast_zero, zero_div, mul_zero,
    add_zero]
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hstep : ∀ k ∈ Finset.range n,
      (n.choose (k + 1) : ℝ) * x ^ (k + 1) * (1 - x) ^ (n - (k + 1)) *
          (((k + 1 : ℕ) : ℝ) / (n : ℝ)) =
        x * (x ^ k * (1 - x) ^ (n - 1 - k) * ((n - 1).choose k : ℝ)) := fun k _ ↦ by
    have hchooseR : ((k + 1 : ℕ) : ℝ) * (n.choose (k + 1) : ℝ) =
        (n : ℝ) * ((n - 1).choose k : ℝ) := by
      exact_mod_cast (by simpa [Nat.descFactorial_one, Nat.mul_comm] using
        Nat.descFactorial_mul_choose (m := 1) (Nat.succ_le_succ (Nat.zero_le k)) n :
        (k + 1) * n.choose (k + 1) = n * (n - 1).choose k)
    rw [show n - (k + 1) = n - 1 - k by omega, pow_succ]; field_simp [hnR]
    linear_combination x * x ^ k * (1 - x) ^ (n - 1 - k) * hchooseR
  rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum,
    show Finset.range n = Finset.range (n - 1 + 1) by congr 1; omega]
  have hbinom := add_pow x (1 - x) (n - 1); rw [add_sub_cancel, one_pow] at hbinom
  rw [← hbinom, mul_one]

/-- Pairwise inclusion probability `(m / n) ^ 2` for distinct indices under Bernoulli subbagging. -/
theorem pairInclusionProbOf_bernoulliSubbaggingResampling {n m : ℕ} (hm : m ≤ n)
    {i j : Fin n} (hij : i ≠ j) :
    pairInclusionProbOf (bernoulliSubbaggingResampling n m hm) i j =
      ((m : ℝ) / (n : ℝ)) ^ 2 := by
  have hn1 : 1 < n := by
    by_contra hle
    exact hij (@Subsingleton.elim _ (Fin.subsingleton_iff_le_one.mpr (not_lt.mp hle)) i j)
  set x : ℝ := (m : ℝ) / (n : ℝ)
  rw [pairInclusionProbOf_def, bernoulliSubbagging_measureReal_eq_sum hm {r | i ∈ r ∧ j ∈ r}]
  have hsub : ∀ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k) *
        (if hk : k ≤ n then
          (subbaggingResampling n k hk).toMeasure.real {r | i ∈ r ∧ j ∈ r} else 0) =
      (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k) *
        ((k : ℝ) * ((k : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1))) := fun k hk_mem ↦ by
    have hk : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
    have hp := pairInclusionProbOf_subbaggingResampling hk hij
    rw [pairInclusionProbOf_def] at hp; rw [dite_eq_left hk, hp]
  rw [Finset.sum_congr rfl hsub]
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 2 := ⟨n - 2, by omega⟩
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, zero_div, mul_zero, add_zero, Nat.zero_add, Nat.cast_one,
    sub_self]
  have hnR : ((d + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1R : ((d + 2 : ℕ) : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < ((d + 2 : ℕ) : ℝ) := Nat.one_lt_cast.mpr (by omega); linarith
  have hstep : ∀ k ∈ Finset.range (d + 1),
      ((d + 2).choose (k + 1 + 1) : ℝ) * x ^ (k + 1 + 1) * (1 - x) ^ (d + 2 - (k + 1 + 1)) *
          (((k + 1 + 1 : ℕ) : ℝ) * (((k + 1 + 1 : ℕ) : ℝ) - 1) /
            (((d + 2 : ℕ) : ℝ) * (((d + 2 : ℕ) : ℝ) - 1))) =
        x ^ 2 * (x ^ k * (1 - x) ^ (d - k) * (d.choose k : ℝ)) := fun k _ ↦ by
    have hnat : (k + 1) * (k + 2) * (d + 2).choose (k + 2) = (d + 1) * (d + 2) * d.choose k := by
      simpa [Nat.descFactorial_succ, Nat.mul_assoc] using
        Nat.descFactorial_mul_choose (m := 2) (by omega : 2 ≤ k + 2) (d + 2)
    have hreal : (((k + 1 + 1 : ℕ) : ℝ) - 1) * ((k + 1 + 1 : ℕ) : ℝ) *
        ((d + 2).choose (k + 1 + 1) : ℝ) =
        (((d + 2 : ℕ) : ℝ) - 1) * ((d + 2 : ℕ) : ℝ) * (d.choose k : ℝ) := by
      rw [show (((k + 1 + 1 : ℕ) : ℝ) - 1) = ((k + 1 : ℕ) : ℝ) by push_cast; ring,
        show (((d + 2 : ℕ) : ℝ) - 1) = ((d + 1 : ℕ) : ℝ) by push_cast; ring]
      exact_mod_cast hnat
    rw [show d + 2 - (k + 1 + 1) = d - k by omega,
      show x ^ (k + 1 + 1) = x ^ 2 * x ^ k by ring]
    field_simp [hnR, hn1R]; linear_combination x ^ 2 * x ^ k * (1 - x) ^ (d - k) * hreal
  rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum]
  have hbinom := add_pow x (1 - x) d; rw [add_sub_cancel, one_pow] at hbinom
  rw [← hbinom, mul_one]

/-- Bernoulli subbagging decorrelates distinct observations (`negInclusionCov = 0`). -/
@[simp]
theorem negInclusionCov_bernoulliSubbaggingResampling {n m : ℕ} (hm : m ≤ n) :
    negInclusionCov (bernoulliSubbaggingResampling n m hm) = 0 := by
  rw [negInclusionCov_def]; split_ifs with hn
  · have hn0 : 0 < n := lt_trans Nat.zero_lt_one hn
    rw [inclusionProb_bernoulliSubbaggingResampling hm hn0,
      pairInclusionProbOf_bernoulliSubbaggingResampling hm
        (show (⟨0, hn0⟩ : Fin n) ≠ ⟨1, hn⟩ by simp [Fin.ext_iff]), sub_self]
  · rfl

/-- Bernoulli subbagging with `1 ≤ m < n` is nondegenerate (`p ∈ (0, 1)` and `q ≥ 0`). -/
theorem isNondegenerateResampling_bernoulliSubbaggingResampling {n m : ℕ}
    (hm1 : 1 ≤ m) (hmn : m < n) :
    IsNondegenerateResampling (bernoulliSubbaggingResampling n m hmn.le) := by
  have hn0 : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (hm1.trans hmn.le)
  rw [isNondegenerateResampling_iff, inclusionProb_bernoulliSubbaggingResampling hmn.le hn0,
    negInclusionCov_bernoulliSubbaggingResampling hmn.le]
  exact ⟨⟨div_pos (Nat.cast_pos.mpr hm1) (Nat.cast_pos.mpr hn0),
    (div_lt_one (Nat.cast_pos.mpr hn0)).mpr (Nat.cast_lt.mpr hmn)⟩, le_rfl⟩

end BernoulliSubbaggingResampling

private lemma integral_not_mem_pair_eq {n : ℕ} (μ : Measure (List (Fin n))) (i₀ i₁ : Fin n) :
    ∫ r : List (Fin n), (if i₀ ∉ r then (1 : ℝ) else 0) * (if i₁ ∉ r then (1 : ℝ) else 0) ∂μ =
      μ.real {r : List (Fin n) | ∀ j ∈ ({i₀, i₁} : Finset (Fin n)), j ∉ r} := by
  have hset : (fun r : List (Fin n) ↦
      (if i₀ ∉ r then (1 : ℝ) else 0) * (if i₁ ∉ r then (1 : ℝ) else 0)) =
      {r : List (Fin n) | ∀ j ∈ ({i₀, i₁} : Finset (Fin n)), j ∉ r}.indicator
        (fun _ ↦ (1 : ℝ)) := by
    ext r; by_cases h0 : i₀ ∈ r <;> by_cases h1 : i₁ ∈ r <;> simp [h0, h1]
  rw [hset, integral_indicator .of_discrete, setIntegral_const, smul_eq_mul, mul_one]

section ClassicalBaggingResampling

/-- Classical bagging resampling distribution drawing `m` indices independently and uniformly
with replacement from `Fin n`. -/
noncomputable def classicalBaggingResampling (n m : ℕ) (hn : 0 < n) : PMF (List (Fin n)) :=
  (PMF.ofFintype (fun _ : Fin m → Fin n ↦ ((n ^ m : ℕ) : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi_const, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (pow_ne_zero m hn.ne'))
      (ENNReal.natCast_ne_top _))).map List.ofFn

/-- Pointwise probability mass of `classicalBaggingResampling n m hn` at a bag `r`. -/
@[simp]
theorem classicalBaggingResampling_apply (n m : ℕ) (hn : 0 < n) (r : List (Fin n)) :
    classicalBaggingResampling n m hn r =
      if r.length = m then ((n ^ m : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
  unfold classicalBaggingResampling; rw [PMF.map_apply]
  by_cases hr : r.length = m
  · subst hr
    have hiff : ∀ f : Fin r.length → Fin n, (r = List.ofFn f ↔ f = r.get) := fun f ↦
      ⟨fun h ↦ List.ofFn_injective (h.symm.trans (List.ofFn_get r).symm),
        fun hf ↦ hf ▸ (List.ofFn_get r).symm⟩
    simp_rw [hiff, PMF.ofFintype_apply]; rw [tsum_ite_eq]; simp
  · rw [ite_eq_right hr]
    exact tsum_eq_zero_iff.mpr fun f ↦ by simp [show r ≠ List.ofFn f from fun h ↦
      hr (h ▸ List.length_ofFn)]

/-- `classicalBaggingResampling n m hn` has finite support. -/
theorem support_classicalBaggingResampling_finite {n m : ℕ} (hn : 0 < n) :
    (classicalBaggingResampling n m hn).support.Finite := by
  refine (Set.finite_range (List.ofFn : (Fin m → Fin n) → List (Fin n))).subset fun r hr ↦ ?_
  rw [PMF.mem_support_iff, classicalBaggingResampling_apply] at hr
  by_cases hlen : r.length = m
  · exact ⟨fun j ↦ r.get (Fin.cast hlen.symm j),
      List.ext_getElem (List.length_ofFn.trans hlen.symm) fun _ _ _ ↦ by simp⟩
  · simp [hlen] at hr

/-- Classical bagging is permutation-invariant (`IsSymmetricResampling`). -/
theorem isSymmetricResampling_classicalBaggingResampling {n m : ℕ} (hn : 0 < n) :
    IsSymmetricResampling (classicalBaggingResampling n m hn) := by
  rw [isSymmetricResampling_iff]; intro r σ; simp [classicalBaggingResampling_apply]

/-- Joint non-inclusion probability `(1 - #s / n) ^ m` of a subset `s : Finset (Fin n)` under
`classicalBaggingResampling n m hn`. -/
theorem classicalBagging_not_mem_prob {n m : ℕ} (hn : 0 < n) (s : Finset (Fin n)) :
    (classicalBaggingResampling n m hn).toMeasure.real
        {r : List (Fin n) | ∀ i ∈ s, i ∉ r} =
      (1 - (#s : ℝ) / (n : ℝ)) ^ m := by
  classical
  have hmeas : Measurable (List.ofFn : (Fin m → Fin n) → List (Fin n)) := measurable_of_countable _
  let U : Finset (Fin m → Fin n) := Fintype.piFinset fun _ : Fin m ↦ Finset.univ \ s
  have hpre : List.ofFn ⁻¹' {r : List (Fin n) | ∀ i ∈ s, i ∉ r} = (U : Set (Fin m → Fin n)) := by
    ext f
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, List.mem_ofFn, Finset.mem_coe,
      Fintype.mem_piFinset, Finset.mem_sdiff, Finset.mem_univ, true_and, U]
    exact ⟨fun h j hfj ↦ h (f j) hfj ⟨j, rfl⟩, fun h i hi ⟨j, hfj⟩ ↦ h j (hfj ▸ hi)⟩
  have h1 : (classicalBaggingResampling n m hn).toMeasure {r : List (Fin n) | ∀ i ∈ s, i ∉ r} =
      ((#(Finset.univ \ s) ^ m : ℕ) : ℝ≥0∞) * ((n ^ m : ℕ) : ℝ≥0∞)⁻¹ := by
    unfold classicalBaggingResampling
    rw [← PMF.toMeasure_map _ _ hmeas, Measure.map_apply hmeas .of_discrete, hpre,
      PMF.toMeasure_ofFintype_apply _ (U : Set (Fin m → Fin n)) .of_discrete]
    have htsum : (∑' x : Fin m → Fin n,
        (U : Set (Fin m → Fin n)).indicator (fun _ ↦ ((n ^ m : ℕ) : ℝ≥0∞)⁻¹) x) =
        ∑ _x ∈ U, ((n ^ m : ℕ) : ℝ≥0∞)⁻¹ := by rw [tsum_fintype]; simp [Set.indicator]
    rw [htsum, Finset.sum_const, Fintype.card_piFinset_const, nsmul_eq_mul]
  rw [Measure.real_def, h1, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  have hs_le : #s ≤ n := (Finset.card_le_univ s).trans_eq (Fintype.card_fin n)
  have hcard_sdiff : #(Finset.univ \ s) = n - #s := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  rw [hcard_sdiff, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub hs_le, ← div_eq_mul_inv, ← div_pow]
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [show ((n : ℝ) - #s) / n = 1 - (#s : ℝ) / n by field_simp [hnR]]

/-- Inclusion probability `1 - (1 - 1 / n) ^ m` for classical bagging (`0 < n`). -/
@[simp]
theorem inclusionProb_classicalBaggingResampling {n m : ℕ} (hn : 0 < n) :
    inclusionProb (classicalBaggingResampling n m hn) = 1 - (1 - 1 / (n : ℝ)) ^ m := by
  rw [inclusionProb_def, dite_eq_left hn, inclusionProbOf_def]
  let i₀ : Fin n := ⟨0, hn⟩
  have hcompl : {r : List (Fin n) | i₀ ∈ r} =
      {r : List (Fin n) | ∀ j ∈ ({i₀} : Finset (Fin n)), j ∉ r}ᶜ := by ext r; simp
  rw [hcompl, measureReal_compl .of_discrete, probReal_univ,
    classicalBagging_not_mem_prob hn {i₀}, Finset.card_singleton, Nat.cast_one]

/-- Negative inclusion covariance `(1 - 1 / n) ^ (2 * m) - (1 - 2 / n) ^ m` for classical bagging
(`1 < n`). -/
@[simp]
theorem negInclusionCov_classicalBaggingResampling {n m : ℕ} (hn : 1 < n) :
    negInclusionCov (classicalBaggingResampling n m (lt_trans Nat.zero_lt_one hn)) =
      (1 - 1 / (n : ℝ)) ^ (2 * m) - (1 - 2 / (n : ℝ)) ^ m := by
  have hn0 : 0 < n := lt_trans Nat.zero_lt_one hn
  let i₀ : Fin n := ⟨0, hn0⟩; let i₁ : Fin n := ⟨1, hn⟩
  have hij : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have hnot_both := integral_indicator_not_mem_mul
    (isSymmetricResampling_classicalBaggingResampling (n := n) (m := m) hn0) hij
  rw [integral_not_mem_pair_eq, classicalBagging_not_mem_prob hn0 {i₀, i₁}, Finset.card_pair hij,
    inclusionProb_classicalBaggingResampling hn0] at hnot_both
  norm_num at hnot_both
  linarith [show ((1 - (n : ℝ)⁻¹) ^ m) ^ 2 = (1 - 1 / (n : ℝ)) ^ (2 * m) by
    rw [one_div, ← pow_mul, mul_comm m 2]]

/-- Classical bagging of `m` observations out of `n` is nondegenerate whenever `1 ≤ m` and
`1 < n`. -/
theorem isNondegenerateResampling_classicalBaggingResampling {n m : ℕ}
    (hm1 : 1 ≤ m) (hn : 1 < n) :
    IsNondegenerateResampling (classicalBaggingResampling n m (lt_trans Nat.zero_lt_one hn)) := by
  have hn0 : 0 < n := lt_trans Nat.zero_lt_one hn
  have hnR1 : (1 : ℝ) < n := Nat.one_lt_cast.mpr hn
  have hnR2 : (2 : ℝ) ≤ n := by exact_mod_cast (Nat.succ_le_of_lt hn)
  have hinv_lt : 1 / (n : ℝ) < 1 := (div_lt_one (by linarith)).mpr hnR1
  have hbase_pos : 0 < 1 - 1 / (n : ℝ) := by linarith
  have hpow_lt : (1 - 1 / (n : ℝ)) ^ m < 1 :=
    pow_lt_one₀ hbase_pos.le (sub_lt_self 1 (by positivity)) (Nat.pos_iff_ne_zero.mp hm1)
  have hpow_pos : 0 < (1 - 1 / (n : ℝ)) ^ m := pow_pos hbase_pos m
  have htwo_nn : 0 ≤ 1 - 2 / (n : ℝ) := by
    linarith [(div_le_one (by linarith : (0 : ℝ) < n)).mpr hnR2]
  have hsq_ge : 1 - 2 / (n : ℝ) ≤ (1 - 1 / (n : ℝ)) ^ 2 := by
    linarith [sq_nonneg (1 / (n : ℝ)),
      show (1 - 1 / (n : ℝ)) ^ 2 = 1 - 2 / (n : ℝ) + (1 / (n : ℝ)) ^ 2 by ring]
  have hcov_ge : (1 - 2 / (n : ℝ)) ^ m ≤ (1 - 1 / (n : ℝ)) ^ (2 * m) := by
    rw [pow_mul]; exact pow_le_pow_left₀ htwo_nn hsq_ge m
  rw [isNondegenerateResampling_iff, inclusionProb_classicalBaggingResampling hn0,
    negInclusionCov_classicalBaggingResampling hn]
  exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

end ClassicalBaggingResampling

section PoissonizedBaggingResampling

/-- Poissonized bagging resampling distribution: draws bag size `M ~ Poisson(m)` and then samples
`M` indices independently and uniformly with replacement from `Fin n`. -/
noncomputable def poissonizedBaggingResampling (n : ℕ) (m : ℝ≥0) (hn : 0 < n) :
    PMF (List (Fin n)) :=
  (ProbabilityTheory.poissonMeasure m).toPMF.bind (fun M : ℕ ↦ classicalBaggingResampling n M hn)

/-- Definitional equality for `poissonizedBaggingResampling`. -/
theorem poissonizedBaggingResampling_def (n : ℕ) (m : ℝ≥0) (hn : 0 < n) :
    poissonizedBaggingResampling n m hn =
      (ProbabilityTheory.poissonMeasure m).toPMF.bind
        (fun M : ℕ ↦ classicalBaggingResampling n M hn) := by
  unfold poissonizedBaggingResampling; rfl

/-- Poissonized bagging is permutation-invariant (`IsSymmetricResampling`). -/
theorem isSymmetricResampling_poissonizedBaggingResampling {n : ℕ} (m : ℝ≥0) (hn : 0 < n) :
    IsSymmetricResampling (poissonizedBaggingResampling n m hn) := by
  rw [isSymmetricResampling_iff]; intro r σ
  rw [poissonizedBaggingResampling_def, PMF.bind_apply, PMF.bind_apply]
  exact tsum_congr fun M ↦ by
    rw [(isSymmetricResampling_iff _).mp (isSymmetricResampling_classicalBaggingResampling hn) r σ]

private lemma poissonizedBagging_not_mem_prob {n : ℕ} (m : ℝ≥0) (hn : 0 < n)
    (s : Finset (Fin n)) :
    (poissonizedBaggingResampling n m hn).toMeasure.real {r : List (Fin n) | ∀ i ∈ s, i ∉ r} =
      Real.exp (-(m : ℝ) * (#s : ℝ) / (n : ℝ)) := by
  rw [Measure.real_def, poissonizedBaggingResampling_def,
    PMF.toMeasure_bind_apply _ _ _ .of_discrete,
    ENNReal.tsum_toReal_eq fun M ↦ ENNReal.mul_ne_top
      ((ProbabilityTheory.poissonMeasure m).toPMF.apply_ne_top M) (measure_ne_top _ _)]
  set c : ℝ := (m : ℝ) * (1 - (#s : ℝ) / (n : ℝ))
  have hterm : ∀ M : ℕ, (((ProbabilityTheory.poissonMeasure m).toPMF M) *
      (classicalBaggingResampling n M hn).toMeasure {r | ∀ i ∈ s, i ∉ r}).toReal =
      Real.exp (-(m : ℝ)) * (c ^ M / (M.factorial : ℝ)) := fun M ↦ by
    rw [ENNReal.toReal_mul, Measure.toPMF_apply, ← Measure.real_def, ← Measure.real_def,
      ProbabilityTheory.poissonMeasure_real_singleton, classicalBagging_not_mem_prob hn s]
    dsimp only [c]; rw [mul_pow]; ring
  simp_rw [hterm]
  rw [tsum_mul_left, show (∑' M : ℕ, c ^ M / (M.factorial : ℝ)) = Real.exp c by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div], ← Real.exp_add]
  congr 1; dsimp only [c]; ring

/-- Single-index inclusion probability `1 - exp(-m / n)` for Poissonized bagging (`0 < n`). -/
@[simp]
theorem inclusionProb_poissonizedBaggingResampling {n : ℕ} (m : ℝ≥0) (hn : 0 < n) :
    inclusionProb (poissonizedBaggingResampling n m hn) = 1 - Real.exp (-(m : ℝ) / (n : ℝ)) := by
  rw [inclusionProb_def, dite_eq_left hn, inclusionProbOf_def]
  let i₀ : Fin n := ⟨0, hn⟩
  have hcompl : {r : List (Fin n) | i₀ ∈ r} =
      {r : List (Fin n) | ∀ j ∈ ({i₀} : Finset (Fin n)), j ∉ r}ᶜ := by ext r; simp
  rw [hcompl, measureReal_compl .of_discrete, probReal_univ,
    poissonizedBagging_not_mem_prob m hn {i₀}, Finset.card_singleton, Nat.cast_one, mul_one]

/-- Poissonized bagging decorrelates distinct observations (`negInclusionCov = 0`). -/
@[simp]
theorem negInclusionCov_poissonizedBaggingResampling {n : ℕ} (m : ℝ≥0) (hn : 0 < n) :
    negInclusionCov (poissonizedBaggingResampling n m hn) = 0 := by
  by_cases hn1 : 1 < n
  · let i₀ : Fin n := ⟨0, hn⟩; let i₁ : Fin n := ⟨1, hn1⟩
    have hij : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
    have hnot_both := integral_indicator_not_mem_mul
      (isSymmetricResampling_poissonizedBaggingResampling m hn) hij
    rw [integral_not_mem_pair_eq, poissonizedBagging_not_mem_prob m hn {i₀, i₁},
      Finset.card_pair hij, inclusionProb_poissonizedBaggingResampling m hn] at hnot_both
    have hsq : (1 - (1 - Real.exp (-(m : ℝ) / (n : ℝ)))) ^ 2 =
        Real.exp (-(m : ℝ) * ((2 : ℕ) : ℝ) / (n : ℝ)) := by
      rw [sub_sub_cancel, sq, ← Real.exp_add]; congr 1; push_cast; ring
    linarith
  · rw [negInclusionCov_def, dite_eq_right hn1]

/-- Poissonized bagging is nondegenerate (`p ∈ (0, 1)` and `q ≥ 0`) whenever `0 < n` and
`0 < m`. -/
theorem isNondegenerateResampling_poissonizedBaggingResampling {n : ℕ} {m : ℝ≥0}
    (hn : 0 < n) (hm : 0 < m) :
    IsNondegenerateResampling (poissonizedBaggingResampling n m hn) := by
  rw [isNondegenerateResampling_iff, inclusionProb_poissonizedBaggingResampling m hn,
    negInclusionCov_poissonizedBaggingResampling m hn]
  have hneg : -(m : ℝ) / (n : ℝ) < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos (NNReal.coe_pos.mpr hm)) (Nat.cast_pos.mpr hn)
  exact ⟨⟨by linarith [Real.exp_lt_one_iff.mpr hneg], by linarith [Real.exp_pos (-(m : ℝ) / n)]⟩,
    le_rfl⟩

end PoissonizedBaggingResampling

end Papers.arxiv_2301_12600
