module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Blanquicett, Janko Gravner, David
   Sivakoff, Luke Wilson, "Two-dimensional supercritical growth dynamics with one-dimensional
   nucleation", arXiv:2305.04378, https://arxiv.org/abs/2305.04378v1, DOI:
   https://doi.org/10.1214/25-aap2198. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2305_04378.GeneralLineUpperCore
public import Papers.arxiv_2305_04378.PrelimBounds
public import Papers.arxiv_2305_04378.SetBernoulliTools

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic

/-!
# Asymmetric Line Growth: Single-Layer and Base-Step Concentration Bounds

Probabilistic concentration bounds supporting Section 7.1 for
asymmetric line growth $\mathcal{Z} = [0, r - 1] \times [0, s - 1]$ (`lineGrowthZeroSet r s`)
with $2 \le s < r$ under standard Lean axioms:

1. **Single-layer half-step bounds**: disjoint-block saturation lower bounds and multiplicative
   Chernoff / all-miss exponential bounds for the initial vertical step, horizontal half-step,
   inductive vertical half-step, and final strip-completion vertical half-step.
2. **Sprinkled product-space utilities and base step**: layer extension `extendLayers`,
   asymptotic growth utilities on `smallProbFilter`, and the base vertical step
   `pi_base_vert_tendsto_zero` on `Measure.pi`.

## Main declarations

- `Papers.arxiv_2305_04378.prob_horizHalfStep_le_exp`,
- `Papers.arxiv_2305_04378.prob_vertHalfStep_le_exp`,
- `Papers.arxiv_2305_04378.prob_finalVertHalfStep_no_full_le_exp`,
- `Papers.arxiv_2305_04378.extendLayers`,
- `Papers.arxiv_2305_04378.pi_base_vert_tendsto_zero`.

## Source correspondence

`lng2.tex` (`arXiv:2305.04378v1`):
- Section 7.1: probabilistic concentration estimates for the
  comparison process of `\label{lemma-asym-upper-ind}` and `\label{lemma-line-asym-upper}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_04378

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Asymptotics BigOperators ENNReal Finset unitInterval

/-! ### 1. Single-layer half-step concentration and saturation bounds -/

section SingleLayerBounds

/-- Lower bound for the event that at least one of `#J` pairwise disjoint finsets of size `d` is
contained in `S ~ setBer(Set.univ, p')`. -/
private lemma setBernoulli_real_exists_subset_ge {ι α : Type*} (J : Finset α) (B : α → Finset ι)
    {d : ℕ} (p' : unitInterval)
    (hdisj : (J : Set α).PairwiseDisjoint fun j ↦ (B j : Set ι))
    (hcard : ∀ j ∈ J, #(B j) = d) :
    min ((#J : ℝ) * (p' : ℝ) ^ d) 1 / 2 ≤
      (setBer((Set.univ : Set ι), p')).real {S : Set ι | ∃ j ∈ J, (B j : Set ι) ⊆ S} := by
  let μ := setBer((Set.univ : Set ι), p')
  let E : α → Set (Set ι) := fun j ↦ {S : Set ι | (B j : Set ι) ⊆ S}
  have hmE : ∀ j ∈ J, MeasurableSet (E j) := fun j _ ↦ measurableSet_subset_finset (B j)
  have hmU : MeasurableSet {S : Set ι | ∃ j ∈ J, (B j : Set ι) ⊆ S} := by
    convert J.measurableSet_biUnion hmE using 1
    ext S; simp [E]
  have hcompl : {S : Set ι | ∃ j ∈ J, (B j : Set ι) ⊆ S}ᶜ = ⋂ j ∈ J, (E j)ᶜ := by
    ext S; simp [E]
  have hCdep : ∀ j ∈ J, ∀ S : Set ι, S ∈ (E j)ᶜ ↔ S ∩ (B j : Set ι) ∈ (E j)ᶜ := fun j _ S ↦ by
    simp only [Set.mem_compl_iff, E, Set.mem_ofPred_eq, Set.subset_inter_iff, Set.Subset.rfl,
      and_true]
  have hprob_E : ∀ j ∈ J, μ.real (E j) = (p' : ℝ) ^ d := fun j hj ↦ by
    rw [setBernoulli_real_subset_finset p' (Set.subset_univ _), hcard j hj]
  have hprob_C : μ.real (⋂ j ∈ J, (E j)ᶜ) = (1 - (p' : ℝ) ^ d) ^ #J := by
    rw [setBernoulli_real_biInter_eq_prod_of_pairwise_disjoint Set.univ p' J hdisj
      (fun j hj ↦ (hmE j hj).compl) hCdep]
    have hterm : ∀ j ∈ J, μ.real (E j)ᶜ = 1 - (p' : ℝ) ^ d := fun j hj ↦ by
      rw [probReal_compl_eq_one_sub (hmE j hj), hprob_E j hj]
    rw [Finset.prod_congr rfl hterm, Finset.prod_const]
  rw [show μ.real {S : Set ι | ∃ j ∈ J, (B j : Set ι) ⊆ S} =
      1 - μ.real {S : Set ι | ∃ j ∈ J, (B j : Set ι) ⊆ S}ᶜ by
    linarith [probReal_compl_eq_one_sub (μ := μ) hmU], hcompl, hprob_C]
  exact one_sub_pow_ge_half_min #J (pow_nonneg p'.2.1 d) (pow_le_one₀ p'.2.1 p'.2.2)

/-- Disjointness of vertical blocks `(x₁, j * s + (off + b))` across distinct block indices `j`
when `off + len ≤ s`. -/
private lemma pairwiseDisjoint_vertBlock {s off len : ℕ} (hs : 1 ≤ s) (hlen : off + len ≤ s)
    (x₁ : ℤ) (J : Set ℕ) :
    J.PairwiseDisjoint fun j ↦
      (((Finset.range len).image fun b ↦ (x₁, ((j * s + (off + b) : ℕ) : ℤ))) :
        Set (ℤ × ℤ)) := by
  intro j₁ _ j₂ _ hne
  refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
  simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_range] at hz₁ hz₂
  rcases hz₁ with ⟨b₁, hb₁, rfl⟩
  rcases hz₂ with ⟨b₂, hb₂, hEq⟩
  injection hEq with _ h2
  have hnat : j₂ * s + (off + b₂) = j₁ * s + (off + b₁) := by exact_mod_cast h2
  have hdiv : (j₂ * s + (off + b₂)) / s = (j₁ * s + (off + b₁)) / s := congrArg (· / s) hnat
  rw [mul_comm j₂ s, mul_comm j₁ s, Nat.mul_add_div hs, Nat.mul_add_div hs,
    Nat.div_eq_of_lt (by omega : off + b₂ < s), Nat.div_eq_of_lt (by omega : off + b₁ < s),
    Nat.add_zero, Nat.add_zero] at hdiv
  exact hne hdiv.symm

/-- A lattice point `(i * r + a, j * s + b)` with `i < n / r`, `j < n / s`, `a < r`, and `b < s`
lies in `latticeBox2D n`. -/
private lemma mem_latticeBox2D_of_strip_lt {r s n i j a b : ℕ}
    (hi : i < n / r) (hj : j < n / s) (ha : a < r) (hb : b < s) :
    (((i * r + a : ℕ) : ℤ), ((j * s + b : ℕ) : ℤ)) ∈ (latticeBox2D n : Set (ℤ × ℤ)) := by
  have hmul_r : (i + 1) * r ≤ n := (Nat.mul_le_mul_right r hi).trans (Nat.div_mul_le_self n r)
  have hmul_s : (j + 1) * s ≤ n := (Nat.mul_le_mul_right s hj).trans (Nat.div_mul_le_self n s)
  rw [Finset.mem_coe, mem_latticeBox2D]
  dsimp only
  refine ⟨⟨Int.natCast_nonneg _, ?_⟩, Int.natCast_nonneg _, ?_⟩
  · have : i * r + r = (i + 1) * r := by ring
    exact_mod_cast (show i * r + a < n by omega)
  · have : j * s + s = (j + 1) * s := by ring
    exact_mod_cast (show j * s + b < n by omega)

/-- Saturation probability lower bound for a single vertical line in `setBer(Set.univ, p')`. -/
private lemma prob_isVertLineSaturated_ge {s n : ℕ} (hs : 1 ≤ s) (x₁ : ℤ) (p' : unitInterval) :
    min (((n / s : ℕ) : ℝ) * (p' : ℝ) ^ s) 1 / 2 ≤
      (setBer((Set.univ : Set (ℤ × ℤ)), p')).real {S | IsVertLineSaturated s n x₁ S} := by
  let B : ℕ → Finset (ℤ × ℤ) :=
    fun j ↦ (Finset.range s).image fun b ↦ (x₁, ((j * s + b : ℕ) : ℤ))
  have hcard : ∀ j ∈ Finset.range (n / s), #(B j) = s := fun j _ ↦ by
    rw [Finset.card_image_of_injective _ (fun a b h ↦ by
      injection h with _ h2
      have hnat : j * s + a = j * s + b := by exact_mod_cast h2
      omega), Finset.card_range]
  have hdisj : ((Finset.range (n / s) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      fun j ↦ (B j : Set (ℤ × ℤ)) := by
    simpa [B] using pairwiseDisjoint_vertBlock hs (off := 0) (len := s) (by omega) x₁ _
  have hsub : {S : Set (ℤ × ℤ) | ∃ j ∈ Finset.range (n / s), (B j : Set (ℤ × ℤ)) ⊆ S} ⊆
      {S : Set (ℤ × ℤ) | IsVertLineSaturated s n x₁ S} := by
    rintro S ⟨j, hj, hBj⟩
    rw [Set.mem_ofPred_eq, isVertLineSaturated_def]
    refine ⟨j, Finset.mem_range.mp hj, fun b hb ↦ hBj ?_⟩
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨b, Finset.mem_range.mpr hb, rfl⟩)
  have hge := setBernoulli_real_exists_subset_ge (Finset.range (n / s)) B p' hdisj hcard
  rw [Finset.card_range] at hge
  exact hge.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub))

/-- Multiplicative Chernoff bound for the initial vertical half-step `asymUpperInitVertStep`. -/
private lemma prob_initVertStep_le_exp {r s n m : ℕ} (hs : 1 ≤ s) (hm : m ≤ r)
    (p' : unitInterval) :
    let q : ℝ := (min (((n / s : ℕ) : ℝ) * (p' : ℝ) ^ s) 1 / 2) ^ m
    (setBer((Set.univ : Set (ℤ × ℤ)), p')).real
        {S | ((((Finset.range (n / r)).filter fun i ↦
          m ≤ (asymUpperInitVertStep r s n S).vert i).card : ℕ) : ℝ) ≤
          ((n / r : ℕ) : ℝ) * q / 2} ≤
      Real.exp (-(((n / r : ℕ) : ℝ) * q) / 8) := by
  classical
  intro q
  let μ := setBer((Set.univ : Set (ℤ × ℤ)), p')
  let V : ℕ → Set (ℤ × ℤ) :=
    fun i ↦ {x : ℤ × ℤ | ((i * r : ℕ) : ℤ) ≤ x.1 ∧ x.1 < (((i + 1) * r : ℕ) : ℤ)}
  let E : ℕ → Set (Set (ℤ × ℤ)) := fun i ↦ {S | m ≤ (asymUpperInitVertStep r s n S).vert i}
  have hdisj : ((Finset.range (n / r) : Finset ℕ) : Set ℕ).PairwiseDisjoint V := by
    intro i₁ _ i₂ _ hne
    refine Set.disjoint_left.mpr ?_
    rintro x ⟨h1l, h1u⟩ ⟨h2l, h2u⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (i₁ + 1) * r ≤ i₂ * r := Nat.mul_le_mul_right r hlt
      omega
    · have : (i₂ + 1) * r ≤ i₁ * r := Nat.mul_le_mul_right r hgt
      omega
  have hmLine : ∀ x₁ : ℤ, MeasurableSet {S : Set (ℤ × ℤ) | IsVertLineSaturated s n x₁ S} := by
    intro x₁
    let F : Finset (ℤ × ℤ) :=
      (Finset.range (n / s)).biUnion fun j ↦
        (Finset.range s).image fun b ↦ (x₁, ((j * s + b : ℕ) : ℤ))
    refine measurableSet_of_dependsOn_finset F fun S ↦ ?_
    simp only [isVertLineSaturated_def]
    refine ⟨fun ⟨j, hj, hb⟩ ↦ ⟨j, hj, fun b hlt ↦ ⟨hb b hlt, Finset.mem_coe.mpr ?_⟩⟩,
      fun ⟨j, hj, hb⟩ ↦ ⟨j, hj, fun b hlt ↦ (hb b hlt).1⟩⟩
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj,
      Finset.mem_image.mpr ⟨b, Finset.mem_range.mpr hlt, rfl⟩⟩
  have hE_eq : ∀ i ∈ Finset.range (n / r),
      E i = ⋂ a ∈ Finset.range m,
        {S : Set (ℤ × ℤ) | IsVertLineSaturated s n ((i * r + a : ℕ) : ℤ) S} := fun i hi ↦ by
    ext S
    simp only [E, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range]
    exact le_asymUpperInitVertStep_vert_iff S (Finset.mem_range.mp hi) hm
  have hmE : ∀ i ∈ Finset.range (n / r), MeasurableSet (E i) := fun i hi ↦ by
    rw [hE_eq i hi]
    exact (Finset.range m).measurableSet_biInter fun a _ ↦ hmLine _
  have hdep : ∀ i ∈ Finset.range (n / r), ∀ S : Set (ℤ × ℤ), S ∈ E i ↔ S ∩ V i ∈ E i := by
    intro i hi S
    rw [hE_eq i hi]
    simp only [Set.mem_iInter, Finset.mem_range, Set.mem_ofPred_eq, isVertLineSaturated_def]
    refine forall₂_congr fun a ha ↦ ?_
    have har : a < r := lt_of_lt_of_le ha hm
    have hxV : ((i * r : ℕ) : ℤ) ≤ ((i * r + a : ℕ) : ℤ) ∧
        ((i * r + a : ℕ) : ℤ) < (((i + 1) * r : ℕ) : ℤ) := by
      constructor
      · exact_mod_cast Nat.le_add_right (i * r) a
      · exact_mod_cast (by nlinarith : i * r + a < (i + 1) * r)
    exact ⟨fun ⟨j, hj, hb⟩ ↦ ⟨j, hj, fun b hlt ↦ ⟨hb b hlt, hxV⟩⟩,
      fun ⟨j, hj, hb⟩ ↦ ⟨j, hj, fun b hlt ↦ (hb b hlt).1⟩⟩
  have hq0 : 0 ≤ q := by
    dsimp only [q]
    refine pow_nonneg (div_nonneg (le_min ?_ zero_le_one) (by norm_num)) m
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg p'.2.1 s)
  have hq_ge : ∀ i ∈ Finset.range (n / r), q ≤ μ.real (E i) := fun i hi ↦ by
    rw [hE_eq i hi]
    let L : ℕ → Set (ℤ × ℤ) := fun a ↦ {x : ℤ × ℤ | x.1 = ((i * r + a : ℕ) : ℤ)}
    have hLdisj : ((Finset.range m : Finset ℕ) : Set ℕ).PairwiseDisjoint L := by
      intro a₁ _ a₂ _ hne
      refine Set.disjoint_left.mpr fun x h1 h2 ↦ ?_
      have hEq : ((i * r + a₁ : ℕ) : ℤ) = ((i * r + a₂ : ℕ) : ℤ) := h1.symm.trans h2
      have hnat : i * r + a₁ = i * r + a₂ := by exact_mod_cast hEq
      exact hne (by omega)
    have hLdep : ∀ a ∈ Finset.range m, ∀ S : Set (ℤ × ℤ),
        IsVertLineSaturated s n ((i * r + a : ℕ) : ℤ) S ↔
          IsVertLineSaturated s n ((i * r + a : ℕ) : ℤ) (S ∩ L a) := fun a _ S ↦ by
      simp only [isVertLineSaturated_def]
      exact ⟨fun ⟨j, hj, hb⟩ ↦ ⟨j, hj, fun b hlt ↦ ⟨hb b hlt, rfl⟩⟩,
        fun ⟨j, hj, hb⟩ ↦ ⟨j, hj, fun b hlt ↦ (hb b hlt).1⟩⟩
    rw [setBernoulli_real_biInter_eq_prod_of_pairwise_disjoint Set.univ p' (Finset.range m)
      hLdisj (fun a _ ↦ hmLine _) hLdep]
    have hbase_nn : 0 ≤ min (((n / s : ℕ) : ℝ) * (p' : ℝ) ^ s) 1 / 2 :=
      div_nonneg (le_min (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg p'.2.1 s)) zero_le_one)
        (by norm_num)
    calc
      q = ∏ _a ∈ Finset.range m, (min (((n / s : ℕ) : ℝ) * (p' : ℝ) ^ s) 1 / 2) := by
            rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ a ∈ Finset.range m, μ.real {S | IsVertLineSaturated s n ((i * r + a : ℕ) : ℤ) S} :=
            Finset.prod_le_prod₀ (fun _ _ ↦ hbase_nn)
              (fun a _ ↦ prob_isVertLineSaturated_ge hs _ p')
  have hch := setBernoulli_real_sum_indicator_le_half_mean (Finset.range (n / r)) p'
    hdisj hmE hdep hq0 hq_ge
  have hsum_eq : ∀ S : Set (ℤ × ℤ),
      ∑ i ∈ Finset.range (n / r), (E i).indicator (1 : Set (ℤ × ℤ) → ℝ) S =
        ((((Finset.range (n / r)).filter fun i ↦
          m ≤ (asymUpperInitVertStep r s n S).vert i).card : ℕ) : ℝ) := fun S ↦ by
    rw [Finset.sum_indicator_eq_sum_filter]
    simp [E]
  simpa only [Finset.card_range, hsum_eq] using hch

/-- Multiplicative Chernoff bound for the horizontal half-step `asymUpperHorizHalfStep` starting
from a fixed state `st`. -/
theorem prob_horizHalfStep_le_exp {r s n : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (p' : unitInterval) {st : AsymUpperState} (hst : ∀ j, st.horiz j ≤ s) :
    let I1 := (Finset.range (n / r)).filter fun i ↦ r - 1 ≤ st.vert i
    let q : ℝ := min ((#I1 : ℝ) * (p' : ℝ)) 1 / 2
    let mean : ℝ := ((n / s : ℕ) : ℝ) / 2 * q
    (setBer((Set.univ : Set (ℤ × ℤ)), p')).real
        {S | ((∑ j ∈ Finset.range (n / s),
          (asymUpperHorizHalfStep r s n S st).horiz j : ℕ) : ℝ) ≤ mean / 2} ≤
      Real.exp (-mean / 8) := by
  classical
  intro I1 q mean
  let μ := setBer((Set.univ : Set (ℤ × ℤ)), p')
  have hq0 : 0 ≤ q :=
    div_nonneg (le_min (mul_nonneg (Nat.cast_nonneg _) p'.2.1) zero_le_one) (by norm_num)
  have hq_le : q ≤ 1 / 2 :=
    div_le_div_of_nonneg_right (min_le_right _ 1) (by norm_num)
  have hmean0 : 0 ≤ mean := mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num)) hq0
  by_cases hmean_eq : mean = 0
  · rw [hmean_eq]; norm_num
  have hmean_pos : 0 < mean := lt_of_le_of_ne hmean0 (Ne.symm hmean_eq)
  let J_full : Finset ℕ := (Finset.range (n / s)).filter fun j ↦ st.horiz j = s
  let J_open : Finset ℕ := (Finset.range (n / s)).filter fun j ↦ st.horiz j < s
  have hcard_sum : #J_full + #J_open = n / s := by
    have hunion : J_full ∪ J_open = Finset.range (n / s) := by
      ext j
      simp only [J_full, J_open, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro hj
        rcases eq_or_lt_of_le (hst j) with heq | hlt
        · exact Or.inl ⟨hj, heq⟩
        · exact Or.inr ⟨hj, hlt⟩
    have hdisj : Disjoint J_full J_open := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [J_full, J_open, Finset.mem_filter] at hj1 hj2
      omega
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]
  by_cases hfull : ((n / s : ℕ) : ℝ) / 2 ≤ (#J_full : ℝ)
  · have hemp : {S : Set (ℤ × ℤ) | ((∑ j ∈ Finset.range (n / s),
        (asymUpperHorizHalfStep r s n S st).horiz j : ℕ) : ℝ) ≤ mean / 2} = ∅ := by
      ext S
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      have hsum_ge : (#J_full : ℕ) ≤ ∑ j ∈ Finset.range (n / s),
          (asymUpperHorizHalfStep r s n S st).horiz j := by
        calc
          #J_full = ∑ _j ∈ J_full, 1 := by simp
          _ ≤ ∑ j ∈ J_full, (asymUpperHorizHalfStep r s n S st).horiz j := by
                refine Finset.sum_le_sum fun j hj ↦ ?_
                have hstj : st.horiz j = s := (Finset.mem_filter.mp hj).2
                have hle :=
                  ((asymUpperState_le_def _ _).mp (asymUpperHorizHalfStep_le_self r s n S st)).2 j
                omega
          _ ≤ ∑ j ∈ Finset.range (n / s), (asymUpperHorizHalfStep r s n S st).horiz j :=
                Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      have hsum_ge' : ((n / s : ℕ) : ℝ) / 2 ≤ ((∑ j ∈ Finset.range (n / s),
          (asymUpperHorizHalfStep r s n S st).horiz j : ℕ) : ℝ) :=
        hfull.trans (by exact_mod_cast hsum_ge)
      have hmean_le : mean ≤ ((n / s : ℕ) : ℝ) / 2 := by
        dsimp only [mean]
        have h1 : ((n / s : ℕ) : ℝ) / 2 * q ≤ ((n / s : ℕ) : ℝ) / 2 * 1 :=
          mul_le_mul_of_nonneg_left (hq_le.trans (by norm_num))
            (div_nonneg (Nat.cast_nonneg _) (by norm_num))
        linarith
      linarith
    rw [hemp, measureReal_empty]
    exact (Real.exp_pos _).le
  · have hopen_ge : ((n / s : ℕ) : ℝ) / 2 ≤ (#J_open : ℝ) := by
      have hsumR : (#J_full : ℝ) + (#J_open : ℝ) = ((n / s : ℕ) : ℝ) := by
        exact_mod_cast hcard_sum
      linarith
    let y : ℕ → ℤ := fun j ↦ ((j * s + st.horiz j : ℕ) : ℤ)
    let V : ℕ → Set (ℤ × ℤ) := fun j ↦ {x : ℤ × ℤ | x.2 = y j}
    let B : ℕ → ℕ → Finset (ℤ × ℤ) := fun j i ↦ {(((i * r + (r - 1) : ℕ) : ℤ), y j)}
    let E : ℕ → Set (Set (ℤ × ℤ)) :=
      fun j ↦ {S | ∃ i ∈ I1, (B j i : Set (ℤ × ℤ)) ⊆ S}
    have hVdisj : (J_open : Set ℕ).PairwiseDisjoint V := by
      intro j₁ hj₁ j₂ hj₂ hne
      refine Set.disjoint_left.mpr fun x h1 h2 ↦ ?_
      have hEq : y j₁ = y j₂ := h1.symm.trans h2
      have hnat : j₁ * s + st.horiz j₁ = j₂ * s + st.horiz j₂ := by
        dsimp only [y] at hEq; exact_mod_cast hEq
      have hj₁_lt : st.horiz j₁ < s := (Finset.mem_filter.mp hj₁).2
      have hj₂_lt : st.horiz j₂ < s := (Finset.mem_filter.mp hj₂).2
      have hdiv : (j₁ * s + st.horiz j₁) / s = (j₂ * s + st.horiz j₂) / s :=
        congrArg (· / s) hnat
      rw [mul_comm j₁ s, mul_comm j₂ s, Nat.mul_add_div hs, Nat.mul_add_div hs,
        Nat.div_eq_of_lt hj₁_lt, Nat.div_eq_of_lt hj₂_lt, Nat.add_zero, Nat.add_zero] at hdiv
      exact hne hdiv
    have hmE : ∀ j ∈ J_open, MeasurableSet (E j) := fun j _ ↦ by
      convert I1.measurableSet_biUnion (fun i _ ↦ measurableSet_subset_finset (B j i)) using 1
      ext S; simp [E]
    have hEdep : ∀ j ∈ J_open, ∀ S : Set (ℤ × ℤ), S ∈ E j ↔ S ∩ V j ∈ E j := fun j _ S ↦ by
      simp only [E, B, Finset.coe_singleton, Set.singleton_subset_iff, Set.mem_inter_iff, V,
        Set.mem_ofPred_eq, and_true]
    have hEq_ge : ∀ j ∈ J_open, q ≤ μ.real (E j) := fun j _ ↦ by
      have hBdisj : (I1 : Set ℕ).PairwiseDisjoint fun i ↦ (B j i : Set (ℤ × ℤ)) := by
        intro i₁ _ i₂ _ hne
        simp only [Function.onFun, B, Finset.coe_singleton, Set.disjoint_singleton]
        intro hEq
        injection hEq with h1 _
        have hnat : i₁ * r + (r - 1) = i₂ * r + (r - 1) := by exact_mod_cast h1
        have hmul : i₁ * r = i₂ * r := by omega
        exact hne (Nat.eq_of_mul_eq_mul_right hr hmul)
      have hBcard : ∀ i ∈ I1, #(B j i) = 1 := fun _ _ ↦ Finset.card_singleton _
      simpa [q, pow_one] using setBernoulli_real_exists_subset_ge I1 (B j) p' hBdisj hBcard
    have hch :=
      setBernoulli_real_sum_indicator_le_half_mean J_open p' hVdisj hmE hEdep hq0 hEq_ge
    have hsub : {S : Set (ℤ × ℤ) | ((∑ j ∈ Finset.range (n / s),
          (asymUpperHorizHalfStep r s n S st).horiz j : ℕ) : ℝ) ≤ mean / 2} ⊆
        {S : Set (ℤ × ℤ) | ∑ j ∈ J_open, (E j).indicator (1 : Set (ℤ × ℤ) → ℝ) S ≤
          (#J_open : ℝ) * q / 2} := by
      intro S hS
      have hind_le : ∑ j ∈ J_open, (E j).indicator (1 : Set (ℤ × ℤ) → ℝ) S ≤
          ((∑ j ∈ Finset.range (n / s),
            (asymUpperHorizHalfStep r s n S st).horiz j : ℕ) : ℝ) := by
        rw [Nat.cast_sum]
        refine (Finset.sum_le_sum fun j hj ↦ ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ Nat.cast_nonneg _)
        by_cases hEj : S ∈ E j
        · simp only [hEj, Set.indicator_of_mem, Pi.one_apply]
          have hj_range : j < n / s := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
          have hj_lt : st.horiz j < s := (Finset.mem_filter.mp hj).2
          obtain ⟨i, hiI, hiB⟩ := hEj
          have hi_range : i < n / r := Finset.mem_range.mp (Finset.mem_filter.mp hiI).1
          have hi_vert : r - 1 ≤ st.vert i := (Finset.mem_filter.mp hiI).2
          have hsat : IsHorizLineSaturated r n (y j) (asymUpperOccupied r s n st ∪ S) := by
            rw [isHorizLineSaturated_def]
            refine ⟨i, hi_range, fun a ha ↦ ?_⟩
            by_cases ha_eq : a = r - 1
            · subst ha_eq
              exact Or.inr (hiB (Finset.mem_coe.mpr (Finset.mem_singleton_self _)))
            · refine Or.inl ?_
              rw [asymUpperOccupied_def]
              refine ⟨mem_latticeBox2D_of_strip_lt hi_range hj_range ha hj_lt,
                Or.inl ⟨i, hi_range, a, lt_min (by omega) ha, rfl⟩⟩
          have hinc : (asymUpperHorizHalfStep r s n S st).horiz j = st.horiz j + 1 := by
            rw [asymUpperHorizHalfStep_horiz_apply]
            split_ifs with h
            · rfl
            · exact absurd ⟨hj_range, hj_lt, hsat⟩ h
          rw [hinc]
          exact_mod_cast (Nat.succ_pos (st.horiz j))
        · simp only [hEj, not_false_eq_true, Set.indicator_of_notMem]
          exact Nat.cast_nonneg _
      have hmean_le : mean / 2 ≤ (#J_open : ℝ) * q / 2 := by
        dsimp only [mean]
        have := mul_le_mul_of_nonneg_right hopen_ge hq0
        linarith
      exact hind_le.trans (hS.trans hmean_le)
    refine (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)).trans
      (hch.trans (Real.exp_le_exp.mpr ?_))
    have := mul_le_mul_of_nonneg_right hopen_ge hq0
    dsimp only [mean]
    linarith

/-- Multiplicative Chernoff bound for the vertical half-step `asymUpperVertHalfStep` advancing
strips with $r - 2$ occupied lines to $r - 1$ occupied lines using occupied horizontal strips. -/
theorem prob_vertHalfStep_le_exp {r s n : ℕ} (hs : 2 ≤ s) (hsr : s < r)
    (p' : unitInterval) {st : AsymUpperState} :
    let I2 := (Finset.range (n / r)).filter fun i ↦ r - 2 ≤ st.vert i
    let J1 := (Finset.range (n / s)).filter fun j ↦ 1 ≤ st.horiz j
    let q : ℝ := min ((#J1 : ℝ) * (p' : ℝ) ^ (s - 1)) 1 / 2
    let mean : ℝ := (#I2 : ℝ) / 2 * q
    (setBer((Set.univ : Set (ℤ × ℤ)), p')).real
        {S | ((((Finset.range (n / r)).filter fun i ↦
          r - 1 ≤ (asymUpperVertHalfStep r s n S st).vert i).card : ℕ) : ℝ) ≤ mean / 2} ≤
      Real.exp (-mean / 8) := by
  classical
  intro I2 J1 q mean
  let μ := setBer((Set.univ : Set (ℤ × ℤ)), p')
  have hs1 : 1 ≤ s := by omega
  have hr1 : 1 ≤ r := by omega
  have hq0 : 0 ≤ q :=
    div_nonneg (le_min (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg p'.2.1 (s - 1))) zero_le_one)
      (by norm_num)
  have hq_le : q ≤ 1 / 2 :=
    div_le_div_of_nonneg_right (min_le_right _ 1) (by norm_num)
  have hmean0 : 0 ≤ mean := mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num)) hq0
  by_cases hmean_eq : mean = 0
  · rw [hmean_eq]
    have h1 : Real.exp (-(0 : ℝ) / 8) = 1 := by norm_num
    rw [h1]
    exact measureReal_le_one
  have hmean_pos : 0 < mean := lt_of_le_of_ne hmean0 (Ne.symm hmean_eq)
  let I_ge : Finset ℕ := I2.filter fun i ↦ r - 1 ≤ st.vert i
  let I_eq : Finset ℕ := I2.filter fun i ↦ st.vert i = r - 2
  have hcard_sum : #I_ge + #I_eq = #I2 := by
    have hunion : I_ge ∪ I_eq = I2 := by
      ext i
      simp only [I_ge, I_eq, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro hi
        have hge2 : r - 2 ≤ st.vert i := (Finset.mem_filter.mp hi).2
        by_cases hge1 : r - 1 ≤ st.vert i
        · exact Or.inl ⟨hi, hge1⟩
        · exact Or.inr ⟨hi, by omega⟩
    have hdisj : Disjoint I_ge I_eq := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [I_ge, I_eq, Finset.mem_filter] at hi1 hi2
      omega
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  by_cases hge_half : (#I2 : ℝ) / 2 ≤ (#I_ge : ℝ)
  · have hemp : {S : Set (ℤ × ℤ) | ((((Finset.range (n / r)).filter fun i ↦
        r - 1 ≤ (asymUpperVertHalfStep r s n S st).vert i).card : ℕ) : ℝ) ≤ mean / 2} = ∅ := by
      ext S
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      have hsub_ge : I_ge ⊆ (Finset.range (n / r)).filter fun i ↦
          r - 1 ≤ (asymUpperVertHalfStep r s n S st).vert i := by
        intro i hi
        simp only [I_ge, I2, Finset.mem_filter] at hi ⊢
        exact ⟨hi.1.1, hi.2.trans
          (((asymUpperState_le_def _ _).mp (asymUpperVertHalfStep_le_self r s n S st)).1 i)⟩
      have hcard_ge : (#I2 : ℝ) / 2 ≤ ((((Finset.range (n / r)).filter fun i ↦
          r - 1 ≤ (asymUpperVertHalfStep r s n S st).vert i).card : ℕ) : ℝ) :=
        hge_half.trans (by exact_mod_cast Finset.card_le_card hsub_ge)
      have hmean_le : mean ≤ (#I2 : ℝ) / 2 := by
        dsimp only [mean]
        have h1 : (#I2 : ℝ) / 2 * q ≤ (#I2 : ℝ) / 2 * 1 :=
          mul_le_mul_of_nonneg_left (hq_le.trans (by norm_num))
            (div_nonneg (Nat.cast_nonneg _) (by norm_num))
        linarith
      linarith
    rw [hemp, measureReal_empty]
    exact (Real.exp_pos _).le
  · have heq_ge : (#I2 : ℝ) / 2 ≤ (#I_eq : ℝ) := by
      have hsumR : (#I_ge : ℝ) + (#I_eq : ℝ) = (#I2 : ℝ) := by exact_mod_cast hcard_sum
      linarith
    let x : ℕ → ℤ := fun i ↦ ((i * r + (r - 2) : ℕ) : ℤ)
    let V : ℕ → Set (ℤ × ℤ) := fun i ↦ {z : ℤ × ℤ | z.1 = x i}
    let B : ℕ → ℕ → Finset (ℤ × ℤ) :=
      fun i j ↦ (Finset.range (s - 1)).image fun b ↦ (x i, ((j * s + (b + 1) : ℕ) : ℤ))
    let E : ℕ → Set (Set (ℤ × ℤ)) :=
      fun i ↦ {S | ∃ j ∈ J1, (B i j : Set (ℤ × ℤ)) ⊆ S}
    have hVdisj : (I_eq : Set ℕ).PairwiseDisjoint V := by
      intro i₁ _ i₂ _ hne
      refine Set.disjoint_left.mpr fun z h1 h2 ↦ ?_
      have hEq : x i₁ = x i₂ := h1.symm.trans h2
      have hnat : i₁ * r + (r - 2) = i₂ * r + (r - 2) := by
        dsimp only [x] at hEq; exact_mod_cast hEq
      exact hne (Nat.eq_of_mul_eq_mul_right hr1 (by omega))
    have hmE : ∀ i ∈ I_eq, MeasurableSet (E i) := fun i _ ↦ by
      convert J1.measurableSet_biUnion (fun j _ ↦ measurableSet_subset_finset (B i j)) using 1
      ext S; simp [E]
    have hEdep : ∀ i ∈ I_eq, ∀ S : Set (ℤ × ℤ), S ∈ E i ↔ S ∩ V i ∈ E i := fun i _ S ↦ by
      simp only [E, Set.mem_ofPred_eq]
      refine exists_congr fun j ↦ and_congr_right fun _ ↦ ⟨fun hB z hz ↦ ⟨hB hz, ?_⟩,
        fun hB ↦ hB.trans Set.inter_subset_left⟩
      simp only [B, Finset.mem_coe, Finset.mem_image] at hz
      rcases hz with ⟨b, _, rfl⟩
      rfl
    have hEq_ge : ∀ i ∈ I_eq, q ≤ μ.real (E i) := fun i _ ↦ by
      have hBdisj : (J1 : Set ℕ).PairwiseDisjoint fun j ↦ (B i j : Set (ℤ × ℤ)) := by
        simpa [B, add_comm] using
          pairwiseDisjoint_vertBlock hs1 (off := 1) (len := s - 1) (by omega) (x i) (J1 : Set ℕ)
      have hBcard : ∀ j ∈ J1, #(B i j) = s - 1 := fun j _ ↦ by
        rw [Finset.card_image_of_injective _ (fun a b h ↦ by
          injection h with _ h2
          have hnat : j * s + (a + 1) = j * s + (b + 1) := by exact_mod_cast h2
          omega), Finset.card_range]
      exact setBernoulli_real_exists_subset_ge J1 (B i) p' hBdisj hBcard
    have hch :=
      setBernoulli_real_sum_indicator_le_half_mean I_eq p' hVdisj hmE hEdep hq0 hEq_ge
    have hsub : {S : Set (ℤ × ℤ) | ((((Finset.range (n / r)).filter fun i ↦
          r - 1 ≤ (asymUpperVertHalfStep r s n S st).vert i).card : ℕ) : ℝ) ≤ mean / 2} ⊆
        {S : Set (ℤ × ℤ) | ∑ i ∈ I_eq, (E i).indicator (1 : Set (ℤ × ℤ) → ℝ) S ≤
          (#I_eq : ℝ) * q / 2} := by
      intro S hS
      have hind_le : ∑ i ∈ I_eq, (E i).indicator (1 : Set (ℤ × ℤ) → ℝ) S ≤
          ((((Finset.range (n / r)).filter fun i ↦
            r - 1 ≤ (asymUpperVertHalfStep r s n S st).vert i).card : ℕ) : ℝ) := by
        rw [Finset.sum_indicator_eq_sum_filter]
        simp only [Pi.one_apply, Finset.sum_const, nsmul_eq_mul, mul_one]
        refine Nat.cast_le.mpr (Finset.card_le_card fun i hi ↦ ?_)
        rw [Finset.mem_filter] at hi ⊢
        have hi_range : i < n / r := Finset.mem_range.mp (Finset.mem_filter.mp
          (Finset.mem_filter.mp hi.1).1).1
        have hi_vert : st.vert i = r - 2 := (Finset.mem_filter.mp hi.1).2
        refine ⟨Finset.mem_range.mpr hi_range, ?_⟩
        obtain ⟨j, hjJ, hjB⟩ := hi.2
        have hj_range : j < n / s := Finset.mem_range.mp (Finset.mem_filter.mp hjJ).1
        have hj_horiz : 1 ≤ st.horiz j := (Finset.mem_filter.mp hjJ).2
        have hsat : IsVertLineSaturated s n ((i * r + st.vert i : ℕ) : ℤ)
            (asymUpperOccupied r s n st ∪ S) := by
          rw [hi_vert, isVertLineSaturated_def]
          refine ⟨j, hj_range, fun b hb ↦ ?_⟩
          cases b with
          | zero =>
            refine Or.inl ?_
            rw [asymUpperOccupied_def]
            refine ⟨mem_latticeBox2D_of_strip_lt hi_range hj_range (by omega) hb,
              Or.inr ⟨j, hj_range, 0, lt_min hj_horiz hs1, rfl⟩⟩
          | succ b' =>
            exact Or.inr (hjB (Finset.mem_coe.mpr (Finset.mem_image.mpr
              ⟨b', Finset.mem_range.mpr (by omega), rfl⟩)))
        have hinc : (asymUpperVertHalfStep r s n S st).vert i = st.vert i + 1 := by
          rw [asymUpperVertHalfStep_vert_apply]
          split_ifs with h
          · rfl
          · exact absurd ⟨hi_range, by omega, hsat⟩ h
        omega
      have hmean_le : mean / 2 ≤ (#I_eq : ℝ) * q / 2 := by
        dsimp only [mean]
        have := mul_le_mul_of_nonneg_right heq_ge hq0
        linarith
      exact hind_le.trans (hS.trans hmean_le)
    refine (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)).trans
      (hch.trans (Real.exp_le_exp.mpr ?_))
    have := mul_le_mul_of_nonneg_right heq_ge hq0
    dsimp only [mean]
    linarith

/-- All-miss exponential bound for the final vertical half-step completing a full strip from
strips with $r - 1$ occupied lines. -/
theorem prob_finalVertHalfStep_no_full_le_exp {r s n : ℕ} (hs : 2 ≤ s) (hsr : s < r)
    (p' : unitInterval) {st : AsymUpperState} :
    let I1 := (Finset.range (n / r)).filter fun i ↦ r - 1 ≤ st.vert i
    let J1 := (Finset.range (n / s)).filter fun j ↦ 1 ≤ st.horiz j
    let q : ℝ := min ((#J1 : ℝ) * (p' : ℝ) ^ (s - 1)) 1 / 2
    (setBer((Set.univ : Set (ℤ × ℤ)), p')).real
        {S | ∀ i < n / r, (asymUpperVertHalfStep r s n S st).vert i < r} ≤
      Real.exp (-((#I1 : ℝ) * q)) := by
  classical
  intro I1 J1 q
  let μ := setBer((Set.univ : Set (ℤ × ℤ)), p')
  have hs1 : 1 ≤ s := by omega
  have hr1 : 1 ≤ r := by omega
  by_cases halready : ∃ i ∈ I1, r ≤ st.vert i
  · obtain ⟨i, hiI, hi_full⟩ := halready
    have hi_range : i < n / r := Finset.mem_range.mp (Finset.mem_filter.mp hiI).1
    have hemp : {S : Set (ℤ × ℤ) |
        ∀ i < n / r, (asymUpperVertHalfStep r s n S st).vert i < r} = ∅ := by
      ext S
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall, not_lt]
      exact ⟨i, hi_range, hi_full.trans
        (((asymUpperState_le_def _ _).mp (asymUpperVertHalfStep_le_self r s n S st)).1 i)⟩
    rw [hemp, measureReal_empty]
    exact (Real.exp_pos _).le
  · push Not at halready
    let x : ℕ → ℤ := fun i ↦ ((i * r + (r - 1) : ℕ) : ℤ)
    let V : ℕ → Set (ℤ × ℤ) := fun i ↦ {z : ℤ × ℤ | z.1 = x i}
    let B : ℕ → ℕ → Finset (ℤ × ℤ) :=
      fun i j ↦ (Finset.range (s - 1)).image fun b ↦ (x i, ((j * s + (b + 1) : ℕ) : ℤ))
    let E : ℕ → Set (Set (ℤ × ℤ)) :=
      fun i ↦ {S | ∃ j ∈ J1, (B i j : Set (ℤ × ℤ)) ⊆ S}
    have hVdisj : (I1 : Set ℕ).PairwiseDisjoint V := by
      intro i₁ _ i₂ _ hne
      refine Set.disjoint_left.mpr fun z h1 h2 ↦ ?_
      have hEq : x i₁ = x i₂ := h1.symm.trans h2
      have hnat : i₁ * r + (r - 1) = i₂ * r + (r - 1) := by
        dsimp only [x] at hEq; exact_mod_cast hEq
      exact hne (Nat.eq_of_mul_eq_mul_right hr1 (by omega))
    have hmE : ∀ i ∈ I1, MeasurableSet (E i) := fun i _ ↦ by
      convert J1.measurableSet_biUnion (fun j _ ↦ measurableSet_subset_finset (B i j)) using 1
      ext S; simp [E]
    have hEdep : ∀ i ∈ I1, ∀ S : Set (ℤ × ℤ), S ∈ E i ↔ S ∩ V i ∈ E i := fun i _ S ↦ by
      simp only [E, Set.mem_ofPred_eq]
      refine exists_congr fun j ↦ and_congr_right fun _ ↦ ⟨fun hB z hz ↦ ⟨hB hz, ?_⟩,
        fun hB ↦ hB.trans Set.inter_subset_left⟩
      simp only [B, Finset.mem_coe, Finset.mem_image] at hz
      rcases hz with ⟨b, _, rfl⟩
      rfl
    have hEq_ge : ∀ i ∈ I1, q ≤ μ.real (E i) := fun i _ ↦ by
      have hBdisj : (J1 : Set ℕ).PairwiseDisjoint fun j ↦ (B i j : Set (ℤ × ℤ)) := by
        simpa [B, add_comm] using
          pairwiseDisjoint_vertBlock hs1 (off := 1) (len := s - 1) (by omega) (x i) (J1 : Set ℕ)
      have hBcard : ∀ j ∈ J1, #(B i j) = s - 1 := fun j _ ↦ by
        rw [Finset.card_image_of_injective _ (fun a b h ↦ by
          injection h with _ h2
          have hnat : j * s + (a + 1) = j * s + (b + 1) := by exact_mod_cast h2
          omega), Finset.card_range]
      exact setBernoulli_real_exists_subset_ge J1 (B i) p' hBdisj hBcard
    have hsub : {S : Set (ℤ × ℤ) |
        ∀ i < n / r, (asymUpperVertHalfStep r s n S st).vert i < r} ⊆
        {S : Set (ℤ × ℤ) | ∀ i ∈ I1, S ∉ E i} := by
      intro S hS i hiI hEi
      have hi_range : i < n / r := Finset.mem_range.mp (Finset.mem_filter.mp hiI).1
      have hi_ge : r - 1 ≤ st.vert i := (Finset.mem_filter.mp hiI).2
      have hi_lt : st.vert i < r := halready i hiI
      have hi_eq : st.vert i = r - 1 := by omega
      obtain ⟨j, hjJ, hjB⟩ := hEi
      have hj_range : j < n / s := Finset.mem_range.mp (Finset.mem_filter.mp hjJ).1
      have hj_horiz : 1 ≤ st.horiz j := (Finset.mem_filter.mp hjJ).2
      have hsat : IsVertLineSaturated s n ((i * r + st.vert i : ℕ) : ℤ)
          (asymUpperOccupied r s n st ∪ S) := by
        rw [hi_eq, isVertLineSaturated_def]
        refine ⟨j, hj_range, fun b hb ↦ ?_⟩
        cases b with
        | zero =>
          refine Or.inl ?_
          rw [asymUpperOccupied_def]
          refine ⟨mem_latticeBox2D_of_strip_lt hi_range hj_range (by omega) hb,
            Or.inr ⟨j, hj_range, 0, lt_min hj_horiz hs1, rfl⟩⟩
        | succ b' =>
          exact Or.inr (hjB (Finset.mem_coe.mpr (Finset.mem_image.mpr
            ⟨b', Finset.mem_range.mpr (by omega), rfl⟩)))
      have hinc : (asymUpperVertHalfStep r s n S st).vert i = st.vert i + 1 := by
        rw [asymUpperVertHalfStep_vert_apply]
        split_ifs with h
        · rfl
        · exact absurd ⟨hi_range, hi_lt, hsat⟩ h
      have hlt_r := hS i hi_range
      omega
    exact (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)).trans
      (setBernoulli_real_all_notMem_le_exp I1 p' hVdisj hmE hEdep hEq_ge)

end SingleLayerBounds

/-! ### 2. Sprinkled layer utilities and base vertical step on `Measure.pi` -/

section SprinkledBase

/-- Extend a finite family `S : Fin K → Set (ℤ × ℤ)` of sprinkled layers to `ℕ → Set (ℤ × ℤ)`
by padding with `∅` beyond `K`. -/
def extendLayers {K : ℕ} (S : Fin K → Set (ℤ × ℤ)) (k : ℕ) : Set (ℤ × ℤ) :=
  if h : k < K then S ⟨k, h⟩ else ∅

/-- Definitional equation for `extendLayers`. -/
theorem extendLayers_def {K : ℕ} (S : Fin K → Set (ℤ × ℤ)) :
    extendLayers S = fun k ↦ if h : k < K then S ⟨k, h⟩ else ∅ := by
  rfl

/-- Evaluation of `extendLayers` at an index `k < K`. -/
@[simp]
theorem extendLayers_of_lt {K : ℕ} (S : Fin K → Set (ℤ × ℤ)) {k : ℕ} (hk : k < K) :
    extendLayers S k = S ⟨k, hk⟩ := by
  dsimp only [extendLayers]
  exact dite_eq_left hk

/-- Every extended layer is contained in the finite union of the layers. -/
theorem extendLayers_subset_iUnion {K : ℕ} (S : Fin K → Set (ℤ × ℤ)) (k : ℕ) :
    extendLayers S k ⊆ ⋃ i : Fin K, S i := by
  dsimp only [extendLayers]
  split_ifs with h
  · exact Set.subset_iUnion S ⟨k, h⟩
  · exact Set.empty_subset _

/-- Updating coordinate `idx` does not change `asymUpperHalfState` at any time `t ≤ idx`. -/
theorem asymUpperHalfState_extendLayers_update_of_le {r s n K : ℕ}
    (S : Fin K → Set (ℤ × ℤ)) (idx : Fin K) (X : Set (ℤ × ℤ)) {t : ℕ} (ht : t ≤ idx.1) :
    asymUpperHalfState r s n (extendLayers (Function.update S idx X)) t =
      asymUpperHalfState r s n (extendLayers S) t := by
  refine asymUpperHalfState_congr_box t fun k hk ↦ ?_
  have hk_lt : k < K := lt_of_lt_of_le hk (ht.trans idx.2.le)
  have hne : (⟨k, hk_lt⟩ : Fin K) ≠ idx := fun h ↦ by
    have : k = idx.1 := congrArg Fin.val h
    omega
  simp [extendLayers, hk_lt, Function.update_of_ne hne]

/-- The comparison state `asymUpperHalfState` depends on each layer only through its intersection
with `latticeBox2D n`. -/
theorem asymUpperHalfState_extendLayers_congr_box {r s n K : ℕ}
    (S : Fin K → Set (ℤ × ℤ)) (t : ℕ) :
    asymUpperHalfState r s n (extendLayers S) t =
      asymUpperHalfState r s n
        (extendLayers fun k ↦ S k ∩ (latticeBox2D n : Set (ℤ × ℤ))) t := by
  refine asymUpperHalfState_congr_box t fun k _ ↦ ?_
  dsimp only [extendLayers]
  split_ifs with h
  · rw [Set.inter_assoc, Set.inter_self]
  · simp

/-- Lower bound `n / (2 * d) ≤ ⌊n / d⌋` whenever `2 * d ≤ n`. -/
theorem nat_div_ge_half_of_le {n d : ℕ} (hd : 1 ≤ d) (hnd : 2 * d ≤ n) :
    (n : ℝ) / (2 * (d : ℝ)) ≤ ((n / d : ℕ) : ℝ) := by
  have hdiv1 : 1 ≤ n / d := Nat.div_pos (by omega) hd
  have hmod := Nat.div_add_mod n d
  have hlt := Nat.mod_lt n hd
  have hnat : n ≤ 2 * d * (n / d) := by nlinarith
  rw [div_le_iff₀ (by positivity)]
  have hnat' : (n : ℝ) ≤ ((n / d : ℕ) : ℝ) * (2 * (d : ℝ)) := by
    exact_mod_cast (by linarith : n ≤ (n / d) * (2 * d))
  exact hnat'

/-- Bounding the total horizontal line count by `s` times the number of nonempty horizontal
strips. -/
theorem sum_horiz_le_mul_card_pos {s n : ℕ} {st : AsymUpperState}
    (hst : ∀ j, st.horiz j ≤ s) :
    ∑ j ∈ Finset.range (n / s), st.horiz j ≤
      s * ((Finset.range (n / s)).filter fun j ↦ 1 ≤ st.horiz j).card := by
  classical
  have hsplit : ∑ j ∈ Finset.range (n / s), st.horiz j =
      ∑ j ∈ (Finset.range (n / s)).filter (fun j ↦ 1 ≤ st.horiz j), st.horiz j := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with h
    · rfl
    · omega
  rw [hsplit]
  calc
    ∑ j ∈ (Finset.range (n / s)).filter (fun j ↦ 1 ≤ st.horiz j), st.horiz j
      ≤ ∑ _j ∈ (Finset.range (n / s)).filter (fun j ↦ 1 ≤ st.horiz j), s :=
        Finset.sum_le_sum fun j _ ↦ hst j
    _ = s * ((Finset.range (n / s)).filter fun j ↦ 1 ≤ st.horiz j).card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- If $p^{-\gamma} = o(n(p))$, then $n(p) p^{\gamma} \ge B$ eventually along `smallProbFilter`
for any threshold $B \in \mathbb{R}$. -/
theorem eventually_mul_rpow_ge_of_isLittleO {γ : ℝ} {n : unitInterval → ℕ}
    (hn : (fun p : unitInterval ↦ (p : ℝ) ^ (-γ)) =o[smallProbFilter] (fun p ↦ (n p : ℝ)))
    (B : ℝ) :
    ∀ᶠ p : unitInterval in smallProbFilter, B ≤ (n p : ℝ) * (p : ℝ) ^ γ := by
  let B' : ℝ := max B 1
  have hB' : 0 < B' := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  filter_upwards [eventually_pos_smallProbFilter, hn.bound (inv_pos.mpr hB')] with p hp hb
  have hrpow_pos : 0 < (p : ℝ) ^ (-γ) := Real.rpow_pos_of_pos hp (-γ)
  rw [Real.norm_of_nonneg hrpow_pos.le, Real.norm_of_nonneg (Nat.cast_nonneg _)] at hb
  have hmul : B' * (p : ℝ) ^ (-γ) ≤ (n p : ℝ) := (le_inv_mul_iff₀ hB').mp hb
  have hpos_g : 0 < (p : ℝ) ^ γ := Real.rpow_pos_of_pos hp γ
  have hcancel : (p : ℝ) ^ (-γ) * (p : ℝ) ^ γ = 1 := by
    rw [← Real.rpow_add hp, neg_add_cancel, Real.rpow_zero]
  have hstep : B' ≤ (n p : ℝ) * (p : ℝ) ^ γ := by
    have := mul_le_mul_of_nonneg_right hmul hpos_g.le
    rwa [mul_assoc, hcancel, mul_one] at this
  exact (le_max_left B 1).trans hstep

/-- If $p^{-\gamma} = o(n(p))$ with $\gamma > 0$, then $n(p) \to \infty$ along
`smallProbFilter`. -/
theorem tendsto_nat_atTop_of_isLittleO_rpow {γ : ℝ} (hγ : 0 < γ) {n : unitInterval → ℕ}
    (hn : (fun p : unitInterval ↦ (p : ℝ) ^ (-γ)) =o[smallProbFilter] (fun p ↦ (n p : ℝ))) :
    Tendsto n smallProbFilter atTop := by
  rw [tendsto_atTop]
  intro N
  filter_upwards [eventually_pos_smallProbFilter, hn.bound zero_lt_one,
    (tendsto_rpow_neg_atTop_smallProbFilter hγ).eventually_ge_atTop (N : ℝ)] with p hp hb hge
  have hrpow_pos : 0 < (p : ℝ) ^ (-γ) := Real.rpow_pos_of_pos hp (-γ)
  rw [one_mul, Real.norm_of_nonneg hrpow_pos.le, Real.norm_of_nonneg (Nat.cast_nonneg _)] at hb
  exact_mod_cast hge.trans hb

/-- Exponential decay $\exp(-c_0 p^{-\alpha}) \to 0$ along `smallProbFilter` for
$\alpha, c_0 > 0$. -/
theorem tendsto_exp_neg_rpow_zero {α c₀ : ℝ} (hα : 0 < α) (hc₀ : 0 < c₀) :
    Tendsto (fun p : unitInterval ↦ Real.exp (-(c₀ * (p : ℝ) ^ (-α))))
      smallProbFilter (nhds 0) := by
  have h1 : Tendsto (fun p : unitInterval ↦ c₀ * (p : ℝ) ^ (-α)) smallProbFilter atTop :=
    (tendsto_rpow_neg_atTop_smallProbFilter hα).const_mul_atTop hc₀
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)

/-- Base case (`t = 1`) on the `(K + 1)`-layer product measure for any `m ≤ r` whose base exponent
$\beta(m) = (\gamma + \varepsilon) + m (-s / r + \varepsilon)$ is strictly positive. -/
theorem pi_base_vert_tendsto_zero {r s K m : ℕ} (hs : 2 ≤ s) (hsr : s < r) (hm : m ≤ r)
    {ε c : ℝ} (hε : 0 < ε) (hε_small : 2 * (r : ℝ) * ε < 1 - (s : ℝ) / (r : ℝ)) (hc : 0 < c)
    {n : unitInterval → ℕ}
    (hn : (fun p : unitInterval ↦ (p : ℝ) ^ (-(asymLineGamma r s + ε))) =o[smallProbFilter]
      (fun p ↦ (n p : ℝ)))
    {β : ℝ} (hβ_eq : β = (asymLineGamma r s + ε) + (m : ℝ) * (-(s : ℝ) / (r : ℝ) + ε))
    (hβ_pos : 0 < β) (M : ℝ) (hM : 0 < M) :
    Tendsto (fun p : unitInterval ↦
      (Measure.pi (fun _ : Fin (K + 1) ↦
        setBer((Set.univ : Set (ℤ × ℤ)), scaleUnit c p))).real
          {S | ((((Finset.range (n p / r)).filter fun i ↦
            m ≤ (asymUpperHalfState r s (n p) (extendLayers S) 1).vert i).card : ℕ) : ℝ) ≤
            M * (p : ℝ) ^ (-β)})
      smallProbFilter (nhds 0) := by
  have hs1 : 1 ≤ s := by omega
  have hr1 : 1 ≤ r := by omega
  have hγ_pos : 0 < asymLineGamma r s + ε := add_pos (asymLineGamma_pos hs hsr) hε
  have hβ_le : β ≤ asymLineGamma r s + ε :=
    hβ_eq ▸ asymUpper_base_exp_le_gamma_add hs hsr hε hε_small m
  have hn_top := tendsto_nat_atTop_of_isLittleO_rpow hγ_pos hn
  let B₁ : ℝ := 2 * M * (2 * (r : ℝ)) * (2 : ℝ) ^ m * (2 * (s : ℝ) / c ^ s) ^ m + 1
  let B₂ : ℝ := 2 * M * (2 * (r : ℝ)) * (2 : ℝ) ^ m + 1
  have hB : ∀ᶠ p : unitInterval in smallProbFilter,
      max B₁ B₂ ≤ (n p : ℝ) * (p : ℝ) ^ (asymLineGamma r s + ε) :=
    eventually_mul_rpow_ge_of_isLittleO hn (max B₁ B₂)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_exp_neg_rpow_zero hβ_pos (c₀ := M / 4) (by positivity))
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_pos_smallProbFilter, eventually_coe_scaleUnit_eq hc,
    hn_top.eventually_ge_atTop (max (2 * r) (2 * s)), hB] with p hp hsc hnge hBp
  let p' := scaleUnit c p
  let μ := setBer((Set.univ : Set (ℤ × ℤ)), p')
  let P := Measure.pi (fun _ : Fin (K + 1) ↦ μ)
  let Bad : Set (Fin (K + 1) → Set (ℤ × ℤ)) :=
    {S | ((((Finset.range (n p / r)).filter fun i ↦
      m ≤ (asymUpperHalfState r s (n p) (extendLayers S) 1).vert i).card : ℕ) : ℝ) ≤
      M * (p : ℝ) ^ (-β)}
  have hmBad : MeasurableSet Bad := by
    refine measurableSet_pi_of_dependsOn_finset (K + 1) (latticeBox2D (n p)) fun S ↦ ?_
    simp only [← asymUpperHalfState_extendLayers_congr_box S 1]
  let idx : Fin (K + 1) := ⟨0, Nat.succ_pos K⟩
  have hnr : (n p : ℝ) / (2 * (r : ℝ)) ≤ ((n p / r : ℕ) : ℝ) :=
    nat_div_ge_half_of_le hr1 ((le_max_left _ _).trans hnge)
  have hns : (n p : ℝ) / (2 * (s : ℝ)) ≤ ((n p / s : ℕ) : ℝ) :=
    nat_div_ge_half_of_le hs1 ((le_max_right _ _).trans hnge)
  let q : ℝ := (min (((n p / s : ℕ) : ℝ) * (p' : ℝ) ^ s) 1 / 2) ^ m
  have hmean_ge : 2 * M * (p : ℝ) ^ (-β) ≤ ((n p / r : ℕ) : ℝ) * q := by
    have hnp_ge1 : (1 : ℝ) ≤ (n p : ℝ) * (p : ℝ) ^ (asymLineGamma r s + ε) := by
      have hB2_ge1 : (1 : ℝ) ≤ B₂ := by
        dsimp only [B₂]
        have : (0 : ℝ) ≤ 2 * M * (2 * (r : ℝ)) * (2 : ℝ) ^ m := by positivity
        linarith
      exact hB2_ge1.trans ((le_max_right B₁ B₂).trans hBp)
    by_cases hmin : ((n p / s : ℕ) : ℝ) * (p' : ℝ) ^ s ≤ 1
    · have hq_eq : q = (((n p / s : ℕ) : ℝ) * (c * (p : ℝ)) ^ s / 2) ^ m := by
        dsimp only [q, p']; rw [min_eq_left hmin, hsc]
      have hbase : (n p : ℝ) * (c ^ s / (2 * (s : ℝ))) * (p : ℝ) ^ s / 2 ≤
          ((n p / s : ℕ) : ℝ) * (c * (p : ℝ)) ^ s / 2 := by
        rw [mul_pow]
        have hmul := mul_le_mul_of_nonneg_right hns (by positivity : 0 ≤ c ^ s * (p : ℝ) ^ s)
        have hid : (n p : ℝ) / (2 * (s : ℝ)) * (c ^ s * (p : ℝ) ^ s) =
            (n p : ℝ) * (c ^ s / (2 * (s : ℝ))) * (p : ℝ) ^ s := by ring
        linarith
      have hpow_ge :
          ((n p : ℝ) * (p : ℝ) ^ s) ^ m * (c ^ s / (2 * (s : ℝ)) / 2) ^ m ≤ q := by
        rw [hq_eq, ← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ m
        linarith [hbase]
      have hpow_id : ((n p : ℝ) * (p : ℝ) ^ (asymLineGamma r s + ε)) ^ (m + 1) *
          (p : ℝ) ^ (-β) = (n p : ℝ) * ((n p : ℝ) * (p : ℝ) ^ s) ^ m := by
        rw [mul_pow, mul_pow, ← Real.rpow_natCast (p : ℝ) s,
          ← Real.rpow_natCast ((p : ℝ) ^ (s : ℝ)) m,
          ← Real.rpow_natCast ((p : ℝ) ^ (asymLineGamma r s + ε)) (m + 1),
          ← Real.rpow_mul hp.le, ← Real.rpow_mul hp.le,
          mul_assoc, ← Real.rpow_add hp, pow_succ', mul_assoc]
        congr 1
        have hexp : (asymLineGamma r s + ε) * ((m + 1 : ℕ) : ℝ) + -β =
            (s : ℝ) * (m : ℝ) := by
          rw [hβ_eq, ← asymUpper_base_exp_eq (by omega : r ≠ 0) ε m]
          push_cast; ring
        rw [hexp]
      have hB1_le : B₁ ≤ ((n p : ℝ) * (p : ℝ) ^ (asymLineGamma r s + ε)) ^ (m + 1) := by
        have h1 := (le_max_left B₁ B₂).trans hBp
        calc
          B₁ ≤ (n p : ℝ) * (p : ℝ) ^ (asymLineGamma r s + ε) := h1
          _ = ((n p : ℝ) * (p : ℝ) ^ (asymLineGamma r s + ε)) ^ 1 := (pow_one _).symm
          _ ≤ ((n p : ℝ) * (p : ℝ) ^ (asymLineGamma r s + ε)) ^ (m + 1) :=
              pow_le_pow_right₀ hnp_ge1 (Nat.succ_pos m)
      have hcoeff_pos : 0 < (c ^ s / (2 * (s : ℝ)) / 2) ^ m / (2 * (r : ℝ)) := by positivity
      have hstep : 2 * M * (p : ℝ) ^ (-β) ≤
          (n p : ℝ) / (2 * (r : ℝ)) *
            (((n p : ℝ) * (p : ℝ) ^ s) ^ m * (c ^ s / (2 * (s : ℝ)) / 2) ^ m) := by
        have hprod : 2 * M ≤ B₁ * ((c ^ s / (2 * (s : ℝ)) / 2) ^ m / (2 * (r : ℝ))) := by
          have hc0 : c ^ s ≠ 0 := pow_ne_zero s hc.ne'
          have hs0 : (s : ℝ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
          have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
          have hinv : (2 * (s : ℝ) / c ^ s) ^ m * (2 : ℝ) ^ m *
              (c ^ s / (2 * (s : ℝ)) / 2) ^ m = 1 := by
            rw [← mul_pow, ← mul_pow]
            have h1 : 2 * (s : ℝ) / c ^ s * 2 * (c ^ s / (2 * (s : ℝ)) / 2) = 1 := by
              field_simp
            rw [h1, one_pow]
          have hB1_eq : (2 * M * (2 * (r : ℝ)) * (2 : ℝ) ^ m * (2 * (s : ℝ) / c ^ s) ^ m) *
              ((c ^ s / (2 * (s : ℝ)) / 2) ^ m / (2 * (r : ℝ))) = 2 * M := by
            calc
              (2 * M * (2 * (r : ℝ)) * (2 : ℝ) ^ m * (2 * (s : ℝ) / c ^ s) ^ m) *
                  ((c ^ s / (2 * (s : ℝ)) / 2) ^ m / (2 * (r : ℝ)))
                = 2 * M * ((2 * (r : ℝ)) / (2 * (r : ℝ))) *
                    ((2 * (s : ℝ) / c ^ s) ^ m * (2 : ℝ) ^ m *
                      (c ^ s / (2 * (s : ℝ)) / 2) ^ m) := by ring
              _ = 2 * M := by rw [div_self (by positivity), hinv, mul_one, mul_one]
          dsimp only [B₁]
          nlinarith
        have hmul1 := mul_le_mul_of_nonneg_right hB1_le hcoeff_pos.le
        have hmul2 := mul_le_mul_of_nonneg_right (hprod.trans hmul1)
          (Real.rpow_pos_of_pos hp (-β)).le
        calc
          2 * M * (p : ℝ) ^ (-β)
            ≤ ((n p : ℝ) * (p : ℝ) ^ (asymLineGamma r s + ε)) ^ (m + 1) *
                ((c ^ s / (2 * (s : ℝ)) / 2) ^ m / (2 * (r : ℝ))) * (p : ℝ) ^ (-β) := hmul2
          _ = (((n p : ℝ) * (p : ℝ) ^ (asymLineGamma r s + ε)) ^ (m + 1) * (p : ℝ) ^ (-β)) *
                ((c ^ s / (2 * (s : ℝ)) / 2) ^ m / (2 * (r : ℝ))) := by ring
          _ = ((n p : ℝ) * ((n p : ℝ) * (p : ℝ) ^ s) ^ m) *
                ((c ^ s / (2 * (s : ℝ)) / 2) ^ m / (2 * (r : ℝ))) := by rw [hpow_id]
          _ = (n p : ℝ) / (2 * (r : ℝ)) *
                (((n p : ℝ) * (p : ℝ) ^ s) ^ m * (c ^ s / (2 * (s : ℝ)) / 2) ^ m) := by ring
      exact hstep.trans (mul_le_mul hnr hpow_ge (by positivity) (Nat.cast_nonneg _))
    · have hq_eq : q = (1 / 2 : ℝ) ^ m := by
        dsimp only [q, p']; rw [min_eq_right (le_of_not_ge hmin)]
      have hrpow_le : (p : ℝ) ^ (-β) ≤ (p : ℝ) ^ (-(asymLineGamma r s + ε)) :=
        Real.rpow_le_rpow_of_exponent_ge hp (unitInterval.le_one p) (neg_le_neg hβ_le)
      have hB2_le : B₂ ≤ (n p : ℝ) * (p : ℝ) ^ (asymLineGamma r s + ε) :=
        (le_max_right B₁ B₂).trans hBp
      have hstep : 2 * M * (p : ℝ) ^ (-(asymLineGamma r s + ε)) ≤
          (n p : ℝ) / (2 * (r : ℝ)) * (1 / 2 : ℝ) ^ m := by
        have h1 : 2 * M * (2 * (r : ℝ)) * (2 : ℝ) ^ m ≤
            (n p : ℝ) * (p : ℝ) ^ (asymLineGamma r s + ε) := by
          dsimp only [B₂] at hB2_le; linarith
        have hpos_r : 0 < (p : ℝ) ^ (-(asymLineGamma r s + ε)) := Real.rpow_pos_of_pos hp _
        have h2 := mul_le_mul_of_nonneg_right h1 hpos_r.le
        have hcancel : (p : ℝ) ^ (asymLineGamma r s + ε) *
            (p : ℝ) ^ (-(asymLineGamma r s + ε)) = 1 := by
          rw [← Real.rpow_add hp, add_neg_cancel, Real.rpow_zero]
        rw [mul_assoc (n p : ℝ), hcancel, mul_one] at h2
        have hdiv : (2 * M * (2 * (r : ℝ)) * (2 : ℝ) ^ m *
            (p : ℝ) ^ (-(asymLineGamma r s + ε))) / ((2 * (r : ℝ)) * (2 : ℝ) ^ m) =
            2 * M * (p : ℝ) ^ (-(asymLineGamma r s + ε)) := by
          have hr0 : (2 * (r : ℝ)) ≠ 0 := by positivity
          have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
          field_simp
        have hdiv_rhs : (n p : ℝ) / ((2 * (r : ℝ)) * (2 : ℝ) ^ m) =
            (n p : ℝ) / (2 * (r : ℝ)) * (1 / 2 : ℝ) ^ m := by
          rw [one_div, inv_pow]; ring
        rw [← hdiv, ← hdiv_rhs]
        exact div_le_div_of_nonneg_right h2 (by positivity)
      calc
        2 * M * (p : ℝ) ^ (-β) ≤ 2 * M * (p : ℝ) ^ (-(asymLineGamma r s + ε)) :=
          mul_le_mul_of_nonneg_left hrpow_le (by positivity)
        _ ≤ (n p : ℝ) / (2 * (r : ℝ)) * (1 / 2 : ℝ) ^ m := hstep
        _ ≤ ((n p / r : ℕ) : ℝ) * q := by
          rw [hq_eq]
          exact mul_le_mul_of_nonneg_right hnr (by positivity)
  have hpi := pi_measureReal_bad_le_compl_good_add μ idx hmBad MeasurableSet.univ
    (fun _ _ ↦ Iff.rfl) (δ := Real.exp (-(M / 4 * (p : ℝ) ^ (-β)))) (Real.exp_pos _).le
    (fun S _ ↦ ?_)
  · simpa only [Set.compl_univ, measureReal_empty, zero_add] using hpi
  · have hslice_sub : {X : Set (ℤ × ℤ) | Function.update S idx X ∈ Bad} ⊆
        {X : Set (ℤ × ℤ) | ((((Finset.range (n p / r)).filter fun i ↦
          m ≤ (asymUpperInitVertStep r s (n p) X).vert i).card : ℕ) : ℝ) ≤
          ((n p / r : ℕ) : ℝ) * q / 2} := by
      intro X hX
      have heq0 : extendLayers (Function.update S idx X) 0 = X := by
        rw [extendLayers_of_lt _ (Nat.succ_pos K)]
        exact Function.update_self idx X S
      have hst1 : asymUpperHalfState r s (n p) (extendLayers (Function.update S idx X)) 1 =
          asymUpperInitVertStep r s (n p) X := by
        rw [asymUpperHalfState_one, heq0]
      change ((((Finset.range (n p / r)).filter fun i ↦
        m ≤ (asymUpperHalfState r s (n p) (extendLayers (Function.update S idx X)) 1).vert i).card :
        ℕ) : ℝ) ≤ M * (p : ℝ) ^ (-β) at hX
      rw [Set.mem_ofPred_eq]
      rw [hst1] at hX
      exact hX.trans (by linarith)
    refine (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hslice_sub)).trans ?_
    refine (prob_initVertStep_le_exp hs1 hm p').trans (Real.exp_le_exp.mpr ?_)
    linarith

end SprinkledBase

end Papers.arxiv_2305_04378
