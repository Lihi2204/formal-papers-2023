module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ragesh Jaiswal, Amit Kumar, "Universal Weak
   Coreset", arXiv:2305.16890, https://arxiv.org/abs/2305.16890. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import CslibFrontier.Probability.Product
public import CslibFrontier.MachineLearning.PACLearning.GrowthFunction

import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Foundations.Data.BitString.Sign
import CslibFrontier.MachineLearning.Rademacher.GrowthFunction
import CslibFrontier.MachineLearning.Rademacher.Generalization
import CslibFrontier.Probability.PMF.Event
import Papers.arxiv_2305_16890.WeightedPMF

/-!
# Uniform Convergence for Bounded Union-of-Sublevel Classes

This module proves a self-contained uniform convergence theorem (`uniform_conv_bounded_sublevel`)
for families `ℱ : Set (Z → ℝ)` of `[-B, B]`-bounded functions whose sublevel sets `{z | h z ≤ t}`
are `k`-fold unions of sublevel sets of `k` fixed functions. It directly reuses the upstream
`CslibFrontier` growth-function and Rademacher generalization theorems:
- `Cslib.MachineLearning.PACLearning.growthFunction`
- `Cslib.MachineLearning.rademacherComplexity_signClass_le`
- `Cslib.MachineLearning.rademacherComplexity_generalization_bound`
-/

public section

namespace Papers.arxiv_2305_16890

open scoped BigOperators NNReal ENNReal

/-- Concept class of `k`-fold unions of sublevel sets `x ↦ ∃ i : Fin k, g i x ≤ θ i`. -/
noncomputable def unionSublevelClass {α : Type*} {k : ℕ} (g : Fin k → α → ℝ) :
    Cslib.MachineLearning.PACLearning.ConceptClass α Bool :=
  { c : α → Bool | ∃ θ : Fin k → ℝ, ∀ x : α,
    c x = @decide (∃ i : Fin k, g i x ≤ θ i) (Classical.propDecidable _) }

theorem mem_unionSublevelClass_iff {α : Type*} {k : ℕ} {g : Fin k → α → ℝ} {c : α → Bool} :
    c ∈ unionSublevelClass g ↔
      ∃ θ : Fin k → ℝ, ∀ x : α,
        c x = @decide (∃ i : Fin k, g i x ≤ θ i) (Classical.propDecidable _) := by rfl

/-- Growth function of a `k`-fold union of threshold sublevel sets is at most `(m + 1)^k`. -/
theorem growthFunction_unionSublevelClass_le {α : Type*} {k : ℕ} (g : Fin k → α → ℝ) (m : ℕ) :
    Cslib.MachineLearning.PACLearning.growthFunction (unionSublevelClass g) m ≤ (m + 1) ^ k := by
  classical
  refine Cslib.MachineLearning.PACLearning.growthFunction_le fun x ↦ ?_
  -- For each coordinate `i : Fin k`, threshold patterns on `x : Fin m → α` have card `≤ m + 1`
  let singlePat : Fin k → Finset (Fin m → Bool) := fun i ↦
    Finset.univ.filter fun v : Fin m → Bool ↦ ∃ θ : ℝ, ∀ j : Fin m, v j = decide (g i (x j) ≤ θ)
  have hsingle_card : ∀ i : Fin k, (singlePat i).card ≤ m + 1 := by
    intro i
    let cnt : (Fin m → Bool) → ℕ := fun v ↦ (Finset.univ.filter fun j : Fin m ↦ v j = true).card
    have hcard_le : (singlePat i).card ≤ (Finset.range (m + 1)).card := by
      refine Finset.card_le_card_of_injOn cnt ?_ ?_
      · intro v _
        simp only [Finset.mem_coe, Finset.mem_range, cnt]
        have hle : (Finset.univ.filter fun j : Fin m ↦ v j = true).card ≤ m := by
          simpa [Fintype.card_fin] using Finset.card_filter_le (Finset.univ : Finset (Fin m))
            (fun j ↦ v j = true)
        omega
      · intro v₁ hv₁ v₂ hv₂ hcnt
        obtain ⟨θ₁, hθ₁⟩ := (Finset.mem_filter.mp hv₁).2
        obtain ⟨θ₂, hθ₂⟩ := (Finset.mem_filter.mp hv₂).2
        have hsub_eq : ∀ {a b : Fin m → Bool} {t₁ t₂ : ℝ},
            (∀ j, a j = decide (g i (x j) ≤ t₁)) → (∀ j, b j = decide (g i (x j) ≤ t₂)) →
            t₁ ≤ t₂ → cnt a = cnt b → a = b := by
          intro a b t₁ t₂ ha hb hle hceq
          have hsub : (Finset.univ.filter fun j : Fin m ↦ a j = true) ⊆
              (Finset.univ.filter fun j : Fin m ↦ b j = true) := by
            intro j hj
            have haj : a j = true := (Finset.mem_filter.mp hj).2
            rw [ha j, decide_eq_true_iff] at haj
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ j,
              by rw [hb j, decide_eq_true_iff]; exact haj.trans hle⟩
          have heq := Finset.eq_of_subset_of_card_le hsub hceq.ge
          funext j
          have hiff : a j = true ↔ b j = true := by
            have := Finset.ext_iff.mp heq j
            simpa using this
          cases ha' : a j <;> cases hb' : b j <;> rw [ha', hb'] at hiff <;> simp at hiff ⊢
        rcases le_total θ₁ θ₂ with hle | hle
        · exact hsub_eq hθ₁ hθ₂ hle hcnt
        · exact (hsub_eq hθ₂ hθ₁ hle hcnt.symm).symm
    simpa using hcard_le
  -- Every restriction pattern of `unionSublevelClass g` is an OR of a tuple in `Fintype.piFinset
  -- singlePat`
  let allComb : Finset (Fin m → Bool) :=
    (Fintype.piFinset singlePat).image fun w j ↦ decide (∃ i : Fin k, w i j = true)
  have hsub_rest : Cslib.MachineLearning.PACLearning.restriction (unionSublevelClass g) x ⊆
      (allComb : Set (Fin m → Bool)) := by
    intro v hv
    rw [Cslib.MachineLearning.PACLearning.mem_restriction] at hv
    obtain ⟨c, ⟨θ, hθ⟩, hcv⟩ := hv
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨fun i j ↦ decide (g i (x j) ≤ θ i), ?_, ?_⟩)
    · exact Fintype.mem_piFinset.mpr fun i ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨θ i, fun _ ↦ rfl⟩⟩
    · funext j
      rw [← hcv j, hθ (x j)]
      simp
  calc
    (Cslib.MachineLearning.PACLearning.restriction (unionSublevelClass g) x).ncard
        ≤ (allComb : Set (Fin m → Bool)).ncard :=
      Set.ncard_le_ncard hsub_rest (Finset.finite_toSet allComb)
    _ = allComb.card := Set.ncard_coe_finset allComb
    _ ≤ (Fintype.piFinset singlePat).card := Finset.card_image_le
    _ = ∏ i : Fin k, (singlePat i).card := Fintype.card_piFinset singlePat
    _ ≤ ∏ _i : Fin k, (m + 1) := by
      have := Finset.prod_le_prod (s := (Finset.univ : Finset (Fin k)))
        (f := fun i ↦ (singlePat i).card) (g := fun _ ↦ m + 1)
        (fun i _ ↦ hsingle_card i)
      exact this
    _ = (m + 1) ^ k := by simp

/-- Negating a binary concept class preserves its growth function. -/
private theorem growthFunction_negClass_le {α : Type*}
    (C : Cslib.MachineLearning.PACLearning.ConceptClass α Bool) (m : ℕ) :
    Cslib.MachineLearning.PACLearning.growthFunction
      ((fun c x ↦ !(c x)) '' C) m ≤
    Cslib.MachineLearning.PACLearning.growthFunction C m := by
  refine Cslib.MachineLearning.PACLearning.growthFunction_le fun x ↦ ?_
  have hsub : Cslib.MachineLearning.PACLearning.restriction ((fun c x ↦ !(c x)) '' C) x ⊆
      (fun v j ↦ !(v j)) '' Cslib.MachineLearning.PACLearning.restriction C x := by
    intro v hv
    rw [Cslib.MachineLearning.PACLearning.mem_restriction] at hv
    obtain ⟨_, ⟨c, hc, rfl⟩, hcv⟩ := hv
    refine ⟨fun j ↦ c (x j),
      Cslib.MachineLearning.PACLearning.mem_restriction.mpr ⟨c, hc, fun _ ↦ rfl⟩, ?_⟩
    funext j
    exact hcv j
  calc
    _ ≤ ((fun v : Fin m → Bool ↦ fun j ↦ !(v j)) ''
          Cslib.MachineLearning.PACLearning.restriction C x).ncard :=
      Set.ncard_le_ncard hsub ((Set.toFinite _).image _)
    _ ≤ (Cslib.MachineLearning.PACLearning.restriction C x).ncard :=
      Set.ncard_image_le (Set.toFinite _)
    _ ≤ Cslib.MachineLearning.PACLearning.growthFunction C m :=
      Cslib.MachineLearning.PACLearning.ncard_restriction_le_growthFunction C x

/-- Elementary bound `log (m + 1) ≤ 2 * √m` for every `m : ℕ`. -/
theorem real_log_add_one_le_two_sqrt (m : ℕ) :
    Real.log ((m : ℝ) + 1) ≤ 2 * Real.sqrt (m : ℝ) := by
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hpos : 0 < Real.sqrt ((m : ℝ) + 1) := Real.sqrt_pos.mpr (by linarith)
  have hsq : Real.sqrt ((m : ℝ) + 1) ^ 2 = (m : ℝ) + 1 := Real.sq_sqrt (by linarith)
  have hlog : Real.log ((m : ℝ) + 1) = 2 * Real.log (Real.sqrt ((m : ℝ) + 1)) := by
    conv_lhs => rw [← hsq]
    rw [Real.log_pow]
    ring
  have h1 : Real.log (Real.sqrt ((m : ℝ) + 1)) ≤ Real.sqrt ((m : ℝ) + 1) - 1 :=
    Real.log_le_sub_one_of_pos hpos
  have h2 : Real.sqrt ((m : ℝ) + 1) - 1 ≤ Real.sqrt (m : ℝ) := by
    have hsq2 : Real.sqrt ((m : ℝ) + 1) ^ 2 ≤ (Real.sqrt (m : ℝ) + 1) ^ 2 := by
      rw [hsq, add_sq, Real.sq_sqrt hm_nn]
      linarith [Real.sqrt_nonneg (m : ℝ)]
    nlinarith [Real.sqrt_nonneg ((m : ℝ) + 1), Real.sqrt_nonneg (m : ℝ)]
  linarith

/-- Two-sided uniform convergence for binary indicators `ind c x = if c x then 1 else 0` over a
concept class `C` whose growth function satisfies `growthFunction C m ≤ (m + 1)^k`. -/
private theorem two_sided_ind_uniform_conv {Z : Type*} [Fintype Z] (D : PMF Z) {k m : ℕ}
    (hm : 0 < m) {C : Cslib.MachineLearning.PACLearning.ConceptClass Z Bool}
    (hgrowth : Cslib.MachineLearning.PACLearning.growthFunction C m ≤ (m + 1) ^ k)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    let rad : ℝ := Real.sqrt (2 * ((k : ℝ) * Real.log ((m : ℝ) + 1)) / (m : ℝ))
    let dev : ℝ := Real.sqrt (Real.log (2 / δ₀) / (2 * (m : ℝ)))
    let ind : (Z → Bool) → Z → ℝ := fun c z ↦ if c z then 1 else 0
    ((Cslib.Probability.PMF.pi fun _ : Fin m ↦ D).toOuterMeasure
      { S : Fin m → Z | ∃ c ∈ C,
        rad + dev < |(∑ z : Z, (D z).toReal * ind c z) -
          (∑ i : Fin m, ind c (S i)) / (m : ℝ)| }).toReal
      ≤ δ₀ := by
  intro rad dev ind
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hrad_bound : ∀ C' : Cslib.MachineLearning.PACLearning.ConceptClass Z Bool,
      Cslib.MachineLearning.PACLearning.growthFunction C' m ≤ (m + 1) ^ k →
      Cslib.MachineLearning.rademacherComplexity D (Cslib.MachineLearning.signClass C') m ≤
        rad := by
    intro C' hgr'
    refine (Cslib.MachineLearning.rademacherComplexity_signClass_le D C' m).trans ?_
    refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ hm_pos.le)
    have hlog_le : Real.log (Cslib.MachineLearning.PACLearning.growthFunction C' m : ℝ) ≤
        (k : ℝ) * Real.log ((m : ℝ) + 1) := by
      have h1_le : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ k := one_le_pow₀ (by linarith)
      rw [← Real.log_pow]
      rcases Nat.eq_zero_or_pos
          (Cslib.MachineLearning.PACLearning.growthFunction C' m) with h0 | hpos
      · rw [h0, Nat.cast_zero, Real.log_zero]
        exact Real.log_nonneg h1_le
      · refine Real.log_le_log (Nat.cast_pos.mpr hpos) ?_
        exact_mod_cast hgr'
    linarith
  -- Relate `ind c` to `signVal (c ·)`: `ind c z = (1 - signVal (c z)) / 2`
  have hind_sign : ∀ (c : Z → Bool) (z : Z), ind c z = (1 - Cslib.BitString.signVal (c z)) / 2 := by
    intro c z
    cases hc : c z <;>
      simp [ind, hc, Cslib.BitString.signVal_true, Cslib.BitString.signVal_false]
  have hsumD1 : ∑ z : Z, (D z).toReal = 1 := by
    have h1 := finset_sum_pmf_toReal_eq_one (s := Finset.univ) (p :=
      D) (fun _ _ ↦ Finset.mem_univ _)
    exact h1
  have hdiff_sign : ∀ (c : Z → Bool) (S : Fin m → Z),
      (∑ z : Z, (D z).toReal * ind c z) - (∑ i : Fin m, ind c (S i)) / (m : ℝ) =
        (1 / 2 : ℝ) * ((𝔼 i : Fin m, Cslib.BitString.signVal (c (S i))) -
          ∑ z : Z, (D z).toReal * Cslib.BitString.signVal (c z)) := by
    intro c S
    have hE1 : ∑ z : Z, (D z).toReal * ind c z =
        (1 - ∑ z : Z, (D z).toReal * Cslib.BitString.signVal (c z)) / 2 := by
      simp_rw [hind_sign, mul_div_assoc', ← Finset.sum_div, mul_sub, mul_one,
        Finset.sum_sub_distrib, hsumD1]
    have hE2 : (∑ i : Fin m, ind c (S i)) / (m : ℝ) =
        (1 - 𝔼 i : Fin m, Cslib.BitString.signVal (c (S i))) / 2 := by
      rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
      simp_rw [hind_sign, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      field_simp [hm_pos.ne']
    rw [hE1, hE2]
    ring
  -- One-sided bound 1: apply Rademacher bound to `signClass C`
  have hbound1 := Cslib.MachineLearning.rademacherComplexity_generalization_bound D hm
    (F := Cslib.MachineLearning.signClass C) (a := -1) (b := 1) (by norm_num)
    (fun f hf z ↦ abs_le.mp (Cslib.MachineLearning.abs_le_one_of_mem_signClass hf z))
    (half_pos hδ₀)
  -- One-sided bound 2: apply Rademacher bound to `signClass (negClass C)`
  let negC : Cslib.MachineLearning.PACLearning.ConceptClass Z Bool := (fun c z ↦ !(c z)) '' C
  have hbound2 := Cslib.MachineLearning.rademacherComplexity_generalization_bound D hm
    (F := Cslib.MachineLearning.signClass negC) (a := -1) (b := 1) (by norm_num)
    (fun f hf z ↦ abs_le.mp (Cslib.MachineLearning.abs_le_one_of_mem_signClass hf z))
    (half_pos hδ₀)
  have h12 : (1 : ℝ) / (δ₀ / 2) = 2 / δ₀ := by field_simp [hδ₀.ne']
  rw [h12] at hbound1 hbound2
  have hrad1 := hrad_bound C hgrowth
  have hrad2 := hrad_bound negC ((growthFunction_negClass_le C m).trans hgrowth)
  -- Inclusion of bad two-sided event in union of the two one-sided events
  let E1 : Set (Fin m → Z) := { S | ∃ f ∈ Cslib.MachineLearning.signClass C,
    (𝔼 i : Fin m, f (S i)) +
      2 * Cslib.MachineLearning.rademacherComplexity D (Cslib.MachineLearning.signClass C) m +
      (1 - -1) * dev < ∑ z : Z, (D z).toReal * f z }
  let E2 : Set (Fin m → Z) := { S | ∃ f ∈ Cslib.MachineLearning.signClass negC,
    (𝔼 i : Fin m, f (S i)) +
      2 * Cslib.MachineLearning.rademacherComplexity D (Cslib.MachineLearning.signClass negC) m +
      (1 - -1) * dev < ∑ z : Z, (D z).toReal * f z }
  have hsub : { S : Fin m → Z | ∃ c ∈ C,
      rad + dev < |(∑ z : Z, (D z).toReal * ind c z) - (∑ i : Fin m, ind c (S i)) / (m : ℝ)| } ⊆
      E1 ∪ E2 := by
    rintro S ⟨c, hc, hgt⟩
    rw [hdiff_sign c S] at hgt
    rcases lt_abs.mp hgt with hpos | hneg
    · -- `(1/2) * (𝔼 sign - ∑ D sign) > rad + dev` → use `negC` (`signVal (!c) = -signVal c`)!
      right
      refine ⟨fun z ↦ Cslib.BitString.signVal (!(c z)),
        Cslib.MachineLearning.mem_signClass.mpr ⟨fun z ↦ !(c z), ⟨c, hc, rfl⟩, rfl⟩, ?_⟩
      simp_rw [Cslib.BitString.signVal_not, mul_neg, Finset.sum_neg_distrib]
      have hnegE : (𝔼 i : Fin m, -Cslib.BitString.signVal (c (S i))) =
          -(𝔼 i : Fin m, Cslib.BitString.signVal (c (S i))) := by
        rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
          Finset.sum_neg_distrib, neg_div]
      rw [hnegE]
      linarith
    · -- `(1/2) * (∑ D sign - 𝔼 sign) > rad + dev` → use `C`!
      left
      refine ⟨fun z ↦ Cslib.BitString.signVal (c z),
        Cslib.MachineLearning.mem_signClass.mpr ⟨c, hc, rfl⟩, ?_⟩
      linarith
  have hunion := MeasureTheory.OuterMeasure.mono
    (Cslib.Probability.PMF.pi fun _ : Fin m ↦ D).toOuterMeasure hsub
  have hadd := MeasureTheory.measure_union_le
    (μ := (Cslib.Probability.PMF.pi fun _ : Fin m ↦ D).toOuterMeasure) E1 E2
  have htoR := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨Cslib.Probability.PMF.toOuterMeasure_ne_top _ _,
      Cslib.Probability.PMF.toOuterMeasure_ne_top _ _⟩)
    (hunion.trans hadd)
  rw [ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)] at htoR
  have hb1 : ((Cslib.Probability.PMF.pi fun _ : Fin m ↦ D).toOuterMeasure E1).toReal ≤ δ₀ / 2 :=
    hbound1
  have hb2 : ((Cslib.Probability.PMF.pi fun _ : Fin m ↦ D).toOuterMeasure E2).toReal ≤ δ₀ / 2 :=
    hbound2
  exact htoR.trans (by linarith [hb1, hb2])

/-- Layer-cake step approximation on `[-B, B]` with `M` uniform buckets of width `Δ = 2 B / M`. -/
private noncomputable def layerCakeStep (B : ℝ) (M : ℕ) (y : ℝ) : ℝ :=
  let Δ : ℝ := 2 * B / (M : ℝ)
  B - Δ * ∑ r : Fin M, if y ≤ -B + ((r.1 + 1 : ℕ) : ℝ) * Δ then (1 : ℝ) else 0

/-- For every `y ∈ [-B, B]` and `M > 0`, `|y - layerCakeStep B M y| ≤ 2 * B / M`. -/
private theorem abs_sub_layerCakeStep_le {B : ℝ} (hB : 0 < B) {M : ℕ} (hM : 0 < M)
    {y : ℝ} (hy : y ∈ Set.Icc (-B) B) :
    |y - layerCakeStep B M y| ≤ 2 * B / (M : ℝ) := by
  classical
  set Δ : ℝ := 2 * B / (M : ℝ)
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hΔpos : 0 < Δ := by positivity
  let t : Fin M → ℝ := fun r ↦ -B + ((r.1 + 1 : ℕ) : ℝ) * Δ
  have ht_mono : ∀ r₁ r₂ : Fin M, r₁.1 ≤ r₂.1 → t r₁ ≤ t r₂ := fun r₁ r₂ hle ↦ by
    dsimp only [t]
    have hnat : ((r₁.1 + 1 : ℕ) : ℝ) ≤ ((r₂.1 + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_right hle 1
    nlinarith
  have ht_last : t ⟨M - 1, by omega⟩ = B := by
    dsimp only [t, Δ]
    have hM1 : ((M - 1 + 1 : ℕ) : ℝ) = (M : ℝ) := by
      have : M - 1 + 1 = M := by omega
      rw [this]
    rw [hM1]
    field_simp [hMpos.ne']
    ring
  let hits : Finset (Fin M) := Finset.univ.filter fun r : Fin M ↦ y ≤ t r
  have hstep_eq : layerCakeStep B M y = -B + (((M - hits.card : ℕ) : ℝ)) * Δ := by
    dsimp only [layerCakeStep]
    have hsum : (∑ r : Fin M, if y ≤ t r then (1 : ℝ) else 0) = (hits.card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard_le : hits.card ≤ M := by
      simpa [Fintype.card_fin] using Finset.card_filter_le (Finset.univ : Finset (Fin M)) _
    change B - Δ * (∑ r : Fin M, if y ≤ t r then (1 : ℝ) else 0) =
      -B + ((M - hits.card : ℕ) : ℝ) * Δ
    rw [hsum, Nat.cast_sub hcard_le]
    dsimp only [Δ]
    field_simp [hMpos.ne']
    ring
  have hlast_mem : (⟨M - 1, by omega⟩ : Fin M) ∈ hits :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [ht_last]; exact hy.2⟩
  have hcard_pos : 0 < hits.card := Finset.card_pos.mpr ⟨_, hlast_mem⟩
  have hcard_le : hits.card ≤ M := by
    simpa [Fintype.card_fin] using Finset.card_filter_le (Finset.univ : Finset (Fin M)) _
  -- Since `t` is monotone, `hits` is precisely the suffix `{ r : Fin M | M - hits.card ≤ r.1 }`!
  have hhits_eq : hits = Finset.univ.filter fun r : Fin M ↦ M - hits.card ≤ r.1 := by
    have hsuf_card : (Finset.univ.filter fun r : Fin M ↦ M - hits.card ≤ r.1).card = hits.card := by
      let f : Fin M → ℕ := fun r ↦ r.1
      have hbi : (Finset.univ.filter fun r : Fin M ↦ M - hits.card ≤ r.1).image f =
          Finset.Ico (M - hits.card) M := by
        ext a
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico,
          f]
        constructor
        · rintro ⟨r, hr, rfl⟩; exact ⟨hr, r.2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨a, h2⟩, h1, rfl⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, hbi, Nat.card_Ico]
      omega
    -- Wait: `hits` is upward-closed (`r₁ ∈ hits ∧ r₁ ≤ r₂ → r₂ ∈ hits`), so its minimum element
    -- `r_min` has `hits = { r | r_min.1 ≤ r.1 }`!
    obtain ⟨rmin, hrmin_mem, hrmin_le⟩ := Finset.exists_min_image hits (fun r : Fin M ↦ r.1)
      (Finset.card_pos.mp hcard_pos)
    have hhits_suf : hits = Finset.univ.filter fun r : Fin M ↦ rmin.1 ≤ r.1 := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hr; exact hrmin_le r hr
      · intro hle
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ r,
          (Finset.mem_filter.mp hrmin_mem).2.trans (ht_mono rmin r hle)⟩
    have hrmin_card : hits.card = M - rmin.1 := by
      rw [hhits_suf]
      have hbi : (Finset.univ.filter fun r : Fin M ↦ rmin.1 ≤ r.1).image Fin.val =
          Finset.Ico rmin.1 M := by
        ext a
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
        constructor
        · rintro ⟨r, hr, rfl⟩; exact ⟨hr, r.2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨a, h2⟩, h1, rfl⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, hbi, Nat.card_Ico]
    have hrmin_eq : rmin.1 = M - hits.card := by omega
    rw [hrmin_eq] at hhits_suf
    exact hhits_suf
  -- Deduce `layerCakeStep B M y ≤ y ≤ layerCakeStep B M y + Δ`!
  have hupper : y ≤ layerCakeStep B M y + Δ := by
    have hmem : (⟨M - hits.card, by omega⟩ : Fin M) ∈ hits :=
      (Finset.ext_iff.mp hhits_eq ⟨M - hits.card, by omega⟩).mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩)
    have hyt : y ≤ t ⟨M - hits.card, by omega⟩ := (Finset.mem_filter.mp hmem).2
    rw [hstep_eq]
    dsimp only [t] at hyt
    push_cast at hyt ⊢
    linarith
  have hlower : layerCakeStep B M y ≤ y := by
    by_cases hall : hits.card = M
    · rw [hstep_eq, hall, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
      exact hy.1
    · have hnot : (⟨M - hits.card - 1, by omega⟩ : Fin M) ∉ hits := by
        rw [Finset.ext_iff.mp hhits_eq ⟨M - hits.card - 1, by omega⟩, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and]
        omega
      have hgt : t ⟨M - hits.card - 1, by omega⟩ < y := by
        by_contra hle; push Not at hle
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
      rw [hstep_eq]
      dsimp only [t] at hgt
      have hadd1 : M - hits.card - 1 + 1 = M - hits.card := by omega
      rw [hadd1] at hgt
      linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Uniform Convergence for Bounded Union-of-Sublevel Classes**:
If every `h ∈ ℱ` takes values in `[-B, B]` and for every threshold `t ∈ ℝ` the sublevel indicators
`{z ↦ decide (h z ≤ t) | h ∈ ℱ}` lie inside a `k`-fold union-of-sublevel class
`unionSublevelClass g`, then `m` IID draws from `D` achieve uniform error `≤ η · B` across all
`h ∈ ℱ` with probability at least `1 - δ₀`, provided `m` satisfies the explicit
polynomial-in-`(k, 1/η, log(1/δ₀))` thresholds. -/
theorem uniform_conv_bounded_sublevel {Z : Type*} [Fintype Z] (D : PMF Z) {k m : ℕ} (hm : 0 < m)
    {ℱ : Set (Z → ℝ)} {B η δ₀ : ℝ} (hB : 0 < B) (hη0 : 0 < η) (hδ₀ : 0 < δ₀)
    (hbound : ∀ h ∈ ℱ, ∀ z : Z, h z ∈ Set.Icc (-B) B)
    (hsublevel : ∀ t : ℝ, ∃ g : Fin k → Z → ℝ, ∀ h ∈ ℱ,
      (fun z ↦ @decide (h z ≤ t) (Classical.propDecidable _)) ∈ unionSublevelClass g)
    (hm_rad : let M := Nat.ceil (8 / η) + 1
      Real.sqrt (2 * ((k : ℝ) * Real.log ((m : ℝ) + 1)) / (m : ℝ)) ≤ η / 8 ∧
      Real.sqrt (Real.log (2 * (M : ℝ) / δ₀) / (2 * (m : ℝ))) ≤ η / 8) :
    ((Cslib.Probability.PMF.pi fun _ : Fin m ↦ D).toOuterMeasure
      { S : Fin m → Z | ∃ h ∈ ℱ,
        η * B < |(∑ z : Z, (D z).toReal * h z) - (∑ i : Fin m, h (S i)) / (m : ℝ)| }).toReal ≤
      δ₀ := by
  classical
  set M : ℕ := Nat.ceil (8 / η) + 1
  have hMpos : 0 < M := Nat.succ_pos _
  have hMreal : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
  have hM_ge : 8 / η ≤ (M : ℝ) := by
    have := Nat.le_ceil (8 / η)
    dsimp only [M]; push_cast; linarith
  set Δ : ℝ := 2 * B / (M : ℝ)
  have hΔpos : 0 < Δ := by positivity
  have h2Δ : 2 * Δ ≤ (η / 2) * B := by
    dsimp only [Δ]
    have h1 : 4 / (M : ℝ) ≤ η / 2 := by
      rw [div_le_iff₀ hMreal]
      have := (div_le_iff₀ hη0).mp hM_ge
      linarith
    have hrew : 2 * (2 * B / (M : ℝ)) = (4 / (M : ℝ)) * B := by ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_right h1 hB.le
  let t : Fin M → ℝ := fun r ↦ -B + ((r.1 + 1 : ℕ) : ℝ) * Δ
  choose g hg using fun r : Fin M ↦ hsublevel (t r)
  let ind : (Z → Bool) → Z → ℝ := fun c z ↦ if c z then 1 else 0
  set rad : ℝ := Real.sqrt (2 * ((k : ℝ) * Real.log ((m : ℝ) + 1)) / (m : ℝ))
  set dev : ℝ := Real.sqrt (Real.log (2 / (δ₀ / (M : ℝ))) / (2 * (m : ℝ)))
  have hdev_eq : 2 / (δ₀ / (M : ℝ)) = 2 * (M : ℝ) / δ₀ := by field_simp [hδ₀.ne', hMreal.ne']
  have hrad_dev_le : rad + dev ≤ η / 4 := by
    dsimp only [rad, dev]
    rw [hdev_eq]
    linarith [hm_rad.1, hm_rad.2]
  let BadR : Fin M → Set (Fin m → Z) := fun r ↦
    { S : Fin m → Z | ∃ c ∈ unionSublevelClass (g r),
      rad + dev < |(∑ z : Z, (D z).toReal * ind c z) - (∑ i : Fin m, ind c (S i)) / (m : ℝ)| }
  have hsumD1 : ∑ z : Z, (D z).toReal = 1 :=
    finset_sum_pmf_toReal_eq_one (s := Finset.univ) (p := D) (fun _ _ ↦ Finset.mem_univ _)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  -- Show bad event for `ℱ` is contained in `⋃ r : Fin M, BadR r`
  have hsub : { S : Fin m → Z | ∃ h ∈ ℱ,
      η * B < |(∑ z : Z, (D z).toReal * h z) - (∑ i : Fin m, h (S i)) / (m : ℝ)| } ⊆
      ⋃ r : Fin M, BadR r := by
    rintro S ⟨h, hh, hgt⟩
    by_contra hnot
    simp only [Set.mem_iUnion, BadR, Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hnot
    -- Bound approximation error between `h` and `layerCakeStep B M ∘ h`
    have hD_step : |(∑ z : Z, (D z).toReal * h z) -
        (∑ z : Z, (D z).toReal * layerCakeStep B M (h z))| ≤ Δ := by
      rw [← Finset.sum_sub_distrib]
      calc
        |∑ z : Z, ((D z).toReal * h z - (D z).toReal * layerCakeStep B M (h z))|
            ≤ ∑ z : Z, |(D z).toReal * h z - (D z).toReal * layerCakeStep B M (h z)| :=
          Finset.abs_sum_le_sum_abs ..
        _ = ∑ z : Z, (D z).toReal * |h z - layerCakeStep B M (h z)| := by
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        _ ≤ ∑ z : Z, (D z).toReal * Δ :=
          Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left
            (abs_sub_layerCakeStep_le hB hMpos (hbound h hh z)) ENNReal.toReal_nonneg
        _ = Δ := by rw [← Finset.sum_mul, hsumD1, one_mul]
    have hS_step : |(∑ i : Fin m, h (S i)) / (m : ℝ) -
        (∑ i : Fin m, layerCakeStep B M (h (S i))) / (m : ℝ)| ≤ Δ := by
      rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hm_pos]
      calc
        |∑ i : Fin m, (h (S i) - layerCakeStep B M (h (S i)))| / (m : ℝ)
            ≤ (∑ i : Fin m, |h (S i) - layerCakeStep B M (h (S i))|) / (m : ℝ) :=
          div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs ..) hm_pos.le
        _ ≤ (∑ _i : Fin m, Δ) / (m : ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦
            abs_sub_layerCakeStep_le hB hMpos (hbound h hh (S i))) hm_pos.le
        _ = Δ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_div_cancel_left₀ _ hm_pos.ne']
    -- Bound step-function discrepancy using the `M` threshold bounds!
    have hstep_diff : |(∑ z : Z, (D z).toReal * layerCakeStep B M (h z)) -
        (∑ i : Fin m, layerCakeStep B M (h (S i))) / (m : ℝ)| ≤ (η / 2) * B := by
      have hD_exp : ∑ z : Z, (D z).toReal * layerCakeStep B M (h z) =
          B - Δ * ∑ r : Fin M, ∑ z : Z,
            (D z).toReal * ind (fun z ↦ decide (h z ≤ t r)) z := by
        unfold layerCakeStep
        simp_rw [show 2 * B / (M : ℝ) = Δ from rfl, mul_sub, Finset.sum_sub_distrib,
          ← Finset.sum_mul, hsumD1, one_mul]
        congr 1
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
        have : (if h z ≤ t r then (1 : ℝ) else 0) = ind (fun z ↦ decide (h z ≤ t r)) z := by
          simp [ind]
        dsimp only [t] at this
        rw [this]; ring
      have hS_exp : (∑ i : Fin m, layerCakeStep B M (h (S i))) / (m : ℝ) =
          B - Δ * ∑ r : Fin M,
            (∑ i : Fin m, ind (fun z ↦ decide (h z ≤ t r)) (S i)) / (m : ℝ) := by
        unfold layerCakeStep
        simp_rw [show 2 * B / (M : ℝ) = Δ from rfl, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sub_div,
          mul_div_cancel_left₀ _ hm_pos.ne']
        congr 1
        rw [← Finset.mul_sum, mul_div_assoc, Finset.sum_comm, Finset.sum_div]
        congr 1
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [ind, t]
      rw [hD_exp, hS_exp]
      have hsub_eq : (B - Δ * ∑ r : Fin M, ∑ z : Z,
            (D z).toReal * ind (fun z ↦ decide (h z ≤ t r)) z) -
          (B - Δ * ∑ r : Fin M,
            (∑ i : Fin m, ind (fun z ↦ decide (h z ≤ t r)) (S i)) / (m : ℝ)) =
          -(Δ * ∑ r : Fin M, ((∑ z : Z, (D z).toReal * ind (fun z ↦ decide (h z ≤ t r)) z) -
            (∑ i : Fin m, ind (fun z ↦ decide (h z ≤ t r)) (S i)) / (m : ℝ))) := by
        rw [Finset.sum_sub_distrib]; ring
      rw [hsub_eq, abs_neg, abs_mul, abs_of_pos hΔpos]
      calc
        Δ * |∑ r : Fin M, ((∑ z : Z, (D z).toReal * ind (fun z ↦ decide (h z ≤ t r)) z) -
              (∑ i : Fin m, ind (fun z ↦ decide (h z ≤ t r)) (S i)) / (m : ℝ))|
            ≤ Δ * ∑ r : Fin M, |(∑ z : Z, (D z).toReal * ind (fun z ↦ decide (h z ≤ t r)) z) -
                (∑ i : Fin m, ind (fun z ↦ decide (h z ≤ t r)) (S i)) / (m : ℝ)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) hΔpos.le
        _ ≤ Δ * ∑ _r : Fin M, (η / 4) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ ?_) hΔpos.le
          exact (hnot r _ (hg r h hh)).trans hrad_dev_le
        _ = (η / 2) * B := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          dsimp only [Δ]
          field_simp [hMreal.ne']
          ring
    -- Triangle inequality contradicts `hgt`!
    have htri : |(∑ z : Z, (D z).toReal * h z) - (∑ i : Fin m, h (S i)) / (m : ℝ)| ≤
        |(∑ z : Z, (D z).toReal * h z) - (∑ z : Z, (D z).toReal * layerCakeStep B M (h z))| +
        |(∑ z : Z, (D z).toReal * layerCakeStep B M (h z)) -
          (∑ i : Fin m, layerCakeStep B M (h (S i))) / (m : ℝ)| +
        |(∑ i : Fin m, h (S i)) / (m : ℝ) -
          (∑ i : Fin m, layerCakeStep B M (h (S i))) / (m : ℝ)| := by
      have h1 := abs_sub_le (∑ z : Z, (D z).toReal * h z)
        (∑ z : Z, (D z).toReal * layerCakeStep B M (h z)) ((∑ i : Fin m, h (S i)) / (m : ℝ))
      have h2 := abs_sub_le (∑ z : Z, (D z).toReal * layerCakeStep B M (h z))
        ((∑ i : Fin m, layerCakeStep B M (h (S i))) / (m : ℝ)) ((∑ i : Fin m, h (S i)) / (m : ℝ))
      rw [abs_sub_comm ((∑ i : Fin m, layerCakeStep B M (h (S i))) / (m : ℝ))] at h2
      linarith
    linarith
  -- Union bound over `r : Fin M`, applying `two_sided_ind_uniform_conv` with `δ₀ / M`
  have hunion : (Cslib.Probability.PMF.pi fun _ : Fin m ↦ D).toOuterMeasure
      { S : Fin m → Z | ∃ h ∈ ℱ,
        η * B < |(∑ z : Z, (D z).toReal * h z) - (∑ i : Fin m, h (S i)) / (m : ℝ)| } ≤
      ∑ r : Fin M, (Cslib.Probability.PMF.pi fun _ : Fin m ↦ D).toOuterMeasure (BadR r) := by
    calc
      _ ≤ (Cslib.Probability.PMF.pi fun _ : Fin m ↦ D).toOuterMeasure (⋃ r : Fin M, BadR r) :=
        MeasureTheory.OuterMeasure.mono _ hsub
      _ ≤ ∑' r : Fin M, (Cslib.Probability.PMF.pi fun _ : Fin m ↦ D).toOuterMeasure (BadR r) :=
        MeasureTheory.measure_iUnion_le _
      _ = _ := tsum_fintype _
  have htoR : ((Cslib.Probability.PMF.pi fun _ : Fin m ↦ D).toOuterMeasure
      { S : Fin m → Z | ∃ h ∈ ℱ,
        η * B < |(∑ z : Z, (D z).toReal * h z) - (∑ i : Fin m, h (S i)) / (m : ℝ)| }).toReal ≤
      ∑ r : Fin M,
        ((Cslib.Probability.PMF.pi fun _ : Fin m ↦ D).toOuterMeasure (BadR r)).toReal := by
    calc
      _ ≤ (∑ r : Fin M,
            (Cslib.Probability.PMF.pi fun _ : Fin m ↦ D).toOuterMeasure (BadR r)).toReal :=
        ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦
          Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hunion
      _ = _ := ENNReal.toReal_sum fun _ _ ↦ Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
  calc
    _ ≤ ∑ _r : Fin M, δ₀ / (M : ℝ) :=
      htoR.trans (Finset.sum_le_sum fun r _ ↦
        two_sided_ind_uniform_conv D hm (growthFunction_unionSublevelClass_le (g r) m)
          (div_pos hδ₀ hMreal))
    _ = (M : ℝ) * (δ₀ / (M : ℝ)) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = δ₀ := mul_div_cancel₀ δ₀ hMreal.ne'

end Papers.arxiv_2305_16890
