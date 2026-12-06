module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Kadets, O. Zavarzina, "Plastic pairs of
   metric spaces", arXiv:2301.06589, https://arxiv.org/abs/2301.06589v1, DOI:
   https://doi.org/10.1016/j.jmaa.2023.127435. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.Plasticity
public import Mathlib.Data.Set.Card

/-!
# Plasticity in Finite Metric Spaces and Proper Measurements

This module formalizes the finite-cardinality plasticity regimes and pairwise-distance-sum results
for pairs of finite metric spaces from `arXiv:2301.06589v1` (Section 2, up to Problem 2.4). All
results are proved under standard Lean axioms.

## Main declarations

- `isUniformlyStronglyPlasticPair_of_card_lt`,
  `isStronglyPlasticPair_iff_isECPlasticPair_of_card_eq`,
  `isStronglyPlasticPair_iff_forall_set_ncard_eq_isECPlasticPair`,
  `plasticityModulus_eq_top_of_card_ne`: finite-cardinality plasticity regimes.
- `pairwiseDistSum`, `finsetPairwiseDistSum`, `setPairwiseDistSum`: pairwise distance sum `σ` and
  its monotonicity, `1`-Lipschitz image, injective image, and point-insertion API.
- `ofReal_le_plasticityModulus_of_pairwiseDistSum_le`,
  `isUniformlyECPlasticPair_of_pairwiseDistSum_le`, `isECPlasticPair_of_pairwiseDistSum_le`:
  quantitative uniform EC-plasticity of equal-cardinality finite metric spaces with `σ(Y) ≤ σ(X)`.
- `FinitePointMetricSpace`, `IsProperMeasurement`, `isECPlasticPair_of_isProperMeasurement`,
  `transformedPairwiseDistSum`, `isProperMeasurement_transformedPairwiseDistSum`,
  `pairwiseDistSum_eq_of_isECPlasticPair_of_exists_bijective_isNoncontractive`: proper
  measurements on `N`-point metric spaces and equality `σ(Y) = σ(X)` under a noncontractive
  bijection on an EC-plastic pair.

## Source correspondence

- Section 2 (`main.tex`, lines 167–173): `not_injective_of_card_lt`,
  `not_exists_isNoncontractive_of_card_lt`, `isUniformlyStronglyPlasticPair_of_card_lt`,
  `isStronglyPlasticPair_of_card_lt`, `isECPlasticPair_of_card_lt`,
  `isStronglyPlasticPair_iff_isECPlasticPair_of_card_eq`,
  `isStronglyPlasticPair_iff_forall_finset_card_eq_isECPlasticPair`,
  `isStronglyPlasticPair_iff_forall_set_ncard_eq_isECPlasticPair`,
  `plasticityModulus_eq_top_of_card_ne`, `isUniformlyECPlasticPair_of_card_ne`,
  `isECPlasticPair_of_card_ne`
- Subsection 2.1, Eq. (2.1) (`main.tex`, lines 175–183): `pairwiseDistSum`,
  `finsetPairwiseDistSum`, `setPairwiseDistSum`
- Theorem 2.1 (`main.tex`, lines 185–206): `ofReal_le_plasticityModulus_of_pairwiseDistSum_le`,
  `plasticityModulus_eq_top_of_pairwiseDistSum_le_of_card_le_two`,
  `isUniformlyECPlasticPair_of_pairwiseDistSum_le`, `isECPlasticPair_of_pairwiseDistSum_le`
- Definition 2.2 (`main.tex`, lines 210–211): `FinitePointMetricSpace`, `IsProperMeasurement`
- Proposition 2.3 (`main.tex`, lines 215–217): `isECPlasticPair_of_isProperMeasurement`
- Display defining `σ_g` (`main.tex`, lines 220–223): `transformedPairwiseDistSum`,
  `isProperMeasurement_transformedPairwiseDistSum`, `isProperMeasurement_pairwiseDistSum`
- Remark after Problem 2.4 (`main.tex`, lines 231–233):
  `pairwiseDistSum_eq_of_isECPlasticPair_of_exists_bijective_isNoncontractive`

## Formalization Notes

- In Eq. (2.1) (`main.tex`, line 182), `\sigma(A) = \sum_{a, b \in A} d(a, b)` denotes the
  unordered pairwise distance sum `(∑ a ∈ A, ∑ b ∈ A, dist a b) / 2` (equivalently
  `(∑ p ∈ A.offDiag, dist p.1 p.2) / 2`, summing each unordered pair `{a, b}` once), matching
  the term count `N(N - 1) / 2 - 1` in Theorem 2.1 (line 203) and all calculations in
  Section 3 (`main.tex`, lines 446, 473, 503–506, 555–575).
- In Theorem 2.1 (`ofReal_le_plasticityModulus_of_pairwiseDistSum_le`), `3 ≤ N` guards positivity
  of the denominator `N(N - 1) / 2 - 1`; the `N ≤ 2` boundary case is proved separately in
  `plasticityModulus_eq_top_of_pairwiseDistSum_le_of_card_le_two` (`= ⊤`), and
  `isUniformlyECPlasticPair_of_pairwiseDistSum_le` holds for all `N : ℕ`.
-/

public section

namespace Papers.arxiv_2301_06589

open Function Set
open scoped ENNReal

universe u

/-! ### Finite-cardinality plasticity regimes -/

section FiniteCardinalityRegimes

/-- No map from a finite type into a finite type of strictly smaller cardinality is injective. -/
theorem not_injective_of_card_lt {X Y : Type*} [Fintype X] [Fintype Y]
    (hcard : Fintype.card Y < Fintype.card X) (f : X → Y) : ¬ Injective f :=
  fun hf ↦ (Fintype.card_le_of_injective f hf).not_gt hcard

/-- No noncontractive map exists from a finite metric space `X` into a finite pseudometric space
`Y` when `Fintype.card Y < Fintype.card X`. -/
theorem not_exists_isNoncontractive_of_card_lt {X Y : Type*} [MetricSpace X]
    [PseudoMetricSpace Y] [Fintype X] [Fintype Y] (hcard : Fintype.card Y < Fintype.card X) :
    ¬ ∃ f : X → Y, Metric.IsNoncontractive f :=
  fun ⟨f, hf⟩ ↦ not_injective_of_card_lt hcard f hf.injective

/-- If `X` is a finite metric space and `Y` is a finite pseudometric space with strictly smaller
cardinality, then `(X, Y)` is uniformly strongly plastic. -/
theorem isUniformlyStronglyPlasticPair_of_card_lt {X Y : Type*} [MetricSpace X]
    [PseudoMetricSpace Y] [Fintype X] [Fintype Y] (hcard : Fintype.card Y < Fintype.card X) :
    Metric.IsUniformlyStronglyPlasticPair X Y := by
  classical
  rw [Metric.isUniformlyStronglyPlasticPair_iff]
  intro ε _
  by_cases hX1 : Fintype.card X ≤ 1
  · have hY : IsEmpty Y := Fintype.card_eq_zero_iff.mp (by omega)
    simp [Metric.strongPlasticityModulus_eq_top_of_forall_le fun f x _ ↦ hY.elim (f x)]
  · have hnt : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    let S : Finset ℝ := (Finset.univ : Finset X).offDiag.image fun p : X × X ↦ dist p.1 p.2
    have hSne : S.Nonempty := by
      obtain ⟨a, b, hab⟩ := hnt.exists_pair_ne
      exact ⟨dist a b, Finset.mem_image.mpr
        ⟨(a, b), Finset.mem_offDiag.mpr ⟨Finset.mem_univ a, Finset.mem_univ b, hab⟩, rfl⟩⟩
    have hmin_pos : 0 < S.min' hSne := by
      obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp (Finset.min'_mem S hSne)
      exact hpeq ▸ dist_pos.mpr (Finset.mem_offDiag.mp hp).2.2
    rw [Metric.strongPlasticityModulus_pos_iff]
    refine ⟨S.min' hSne / 2, half_pos hmin_pos,
      Metric.isAdmissibleStrongPlasticityDefect_iff.mpr ⟨(half_pos hmin_pos).le, fun f _ ↦ ?_⟩⟩
    have hni : ¬ Injective f := not_injective_of_card_lt hcard f
    unfold Injective at hni; push Not at hni
    obtain ⟨a, b, hfab, hab⟩ := hni
    have hle : S.min' hSne ≤ dist a b := Finset.min'_le S _ (Finset.mem_image.mpr
      ⟨(a, b), Finset.mem_offDiag.mpr ⟨Finset.mem_univ a, Finset.mem_univ b, hab⟩, rfl⟩)
    exact ⟨a, b, by simp [hfab]; linarith⟩

/-- If `X` is a finite metric space and `Y` is a finite pseudometric space with strictly smaller
cardinality, then `(X, Y)` is strongly plastic. -/
theorem isStronglyPlasticPair_of_card_lt {X Y : Type*} [MetricSpace X] [PseudoMetricSpace Y]
    [Fintype X] [Fintype Y] (hcard : Fintype.card Y < Fintype.card X) :
    Metric.IsStronglyPlasticPair X Y :=
  Metric.isStronglyPlasticPair_iff.mpr fun f hf ↦
    (not_exists_isNoncontractive_of_card_lt hcard ⟨f, hf⟩).elim

/-- If `X` is a finite metric space and `Y` is a finite pseudometric space with strictly smaller
cardinality, then `(X, Y)` is expand-contract plastic. -/
theorem isECPlasticPair_of_card_lt {X Y : Type*} [MetricSpace X] [PseudoMetricSpace Y]
    [Fintype X] [Fintype Y] (hcard : Fintype.card Y < Fintype.card X) :
    Metric.IsECPlasticPair X Y :=
  (isStronglyPlasticPair_of_card_lt hcard).isECPlasticPair

/-- For finite spaces of equal cardinality with `X` a metric space, strong plasticity of `(X, Y)`
coincides with expand-contract plasticity. -/
theorem isStronglyPlasticPair_iff_isECPlasticPair_of_card_eq {X Y : Type*}
    [MetricSpace X] [PseudoMetricSpace Y] [Fintype X] [Fintype Y]
    (hcard : Fintype.card X = Fintype.card Y) :
    Metric.IsStronglyPlasticPair X Y ↔ Metric.IsECPlasticPair X Y := by
  refine ⟨Metric.IsStronglyPlasticPair.isECPlasticPair, fun hEC ↦ ?_⟩
  rw [Metric.isStronglyPlasticPair_iff_exists_lt]
  intro f hexp
  by_cases hbij : Bijective f
  · exact (Metric.isECPlasticPair_iff_exists_lt.mp hEC) f hbij hexp
  · have hni : ¬ Injective f := fun hinj ↦
      hbij ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩)
    unfold Injective at hni; push Not at hni
    obtain ⟨a, b, hfab, hab⟩ := hni
    exact ⟨a, b, by simp [hfab, dist_pos.mpr hab]⟩

/-- For a finite metric space `X` and any pseudometric space `Y`, `(X, Y)` is strongly plastic if
and only if `(X, E)` is EC-plastic for every `E : Finset Y` with `E.card = Fintype.card X`. -/
theorem isStronglyPlasticPair_iff_forall_finset_card_eq_isECPlasticPair {X Y : Type*}
    [MetricSpace X] [Fintype X] [PseudoMetricSpace Y] :
    Metric.IsStronglyPlasticPair X Y ↔
      ∀ E : Finset Y, E.card = Fintype.card X → Metric.IsECPlasticPair X E := by
  rw [Metric.isStronglyPlasticPair_iff]
  refine ⟨fun hSP E _ ↦ Metric.isECPlasticPair_iff.mpr fun f _ hfnc ↦ ?_, fun hE f hfnc ↦ ?_⟩
  · have hiso := hSP ((Subtype.val : E → Y) ∘ f)
      ((Metric.isNoncontractive_of_isometry isometry_subtype_coe).comp hfnc)
    exact Isometry.of_dist_eq fun x₁ x₂ ↦ hiso.dist_eq x₁ x₂
  · classical
    let E : Finset Y := Finset.univ.image f
    have hcard : E.card = Fintype.card X := by
      rw [Finset.card_image_of_injective _ hfnc.injective, Finset.card_univ]
    let g : X → E := fun x ↦ ⟨f x, Finset.mem_image_of_mem f (Finset.mem_univ x)⟩
    have hg_bij : Bijective g :=
      ⟨fun _ _ h ↦ hfnc.injective (congrArg Subtype.val h),
        fun ⟨_, hy⟩ ↦ let ⟨x, _, hx⟩ := Finset.mem_image.mp hy; ⟨x, Subtype.ext hx⟩⟩
    have hg_nc : Metric.IsNoncontractive g :=
      Metric.isNoncontractive_iff.mpr fun x₁ x₂ ↦ Metric.isNoncontractive_iff.mp hfnc x₁ x₂
    exact Isometry.of_dist_eq (Metric.isECPlasticPair_iff.mp (hE E hcard) g hg_bij hg_nc).dist_eq

/-- For a finite metric space `X` and any pseudometric space `Y`, `(X, Y)` is strongly plastic if
and only if `(X, E)` is EC-plastic for every `E : Set Y` with `E.ncard = Fintype.card X`. -/
theorem isStronglyPlasticPair_iff_forall_set_ncard_eq_isECPlasticPair {X Y : Type*}
    [MetricSpace X] [Fintype X] [PseudoMetricSpace Y] :
    Metric.IsStronglyPlasticPair X Y ↔
      ∀ E : Set Y, E.ncard = Fintype.card X → Metric.IsECPlasticPair X E := by
  rw [Metric.isStronglyPlasticPair_iff]
  refine ⟨fun hSP E _ ↦ Metric.isECPlasticPair_iff.mpr fun f _ hfnc ↦ ?_, fun hE f hfnc ↦ ?_⟩
  · have hiso := hSP ((Subtype.val : E → Y) ∘ f)
      ((Metric.isNoncontractive_of_isometry isometry_subtype_coe).comp hfnc)
    exact Isometry.of_dist_eq fun x₁ x₂ ↦ hiso.dist_eq x₁ x₂
  · have hcard : (Set.range f).ncard = Fintype.card X := by
      rw [← Set.image_univ, Set.ncard_image_of_injective _ hfnc.injective, Set.ncard_univ,
        Nat.card_eq_fintype_card]
    let g : X → Set.range f := Set.rangeFactorization f
    have hg_bij : Bijective g :=
      ⟨fun _ _ h ↦ hfnc.injective (congrArg Subtype.val h), fun ⟨_, x, rfl⟩ ↦ ⟨x, rfl⟩⟩
    have hg_nc : Metric.IsNoncontractive g :=
      Metric.isNoncontractive_iff.mpr fun x₁ x₂ ↦ Metric.isNoncontractive_iff.mp hfnc x₁ x₂
    exact Isometry.of_dist_eq
      (Metric.isECPlasticPair_iff.mp (hE (Set.range f) hcard) g hg_bij hg_nc).dist_eq

/-- When two finite pseudometric spaces have distinct cardinalities, `plasticityModulus = ⊤`. -/
theorem plasticityModulus_eq_top_of_card_ne {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [Fintype X] [Fintype Y]
    (hcard : Fintype.card X ≠ Fintype.card Y) (ε : ℝ) :
    Metric.plasticityModulus X Y ε = ⊤ :=
  Metric.plasticityModulus_eq_top_of_forall_le fun _ hf _ _ ↦
    (hcard (Fintype.card_of_bijective hf)).elim

/-- Finite pseudometric spaces of distinct cardinalities form a uniformly EC-plastic pair. -/
theorem isUniformlyECPlasticPair_of_card_ne {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [Fintype X] [Fintype Y] (hcard : Fintype.card X ≠ Fintype.card Y) :
    Metric.IsUniformlyECPlasticPair X Y :=
  Metric.isUniformlyECPlasticPair_iff.mpr fun ε _ ↦ by
    simp [plasticityModulus_eq_top_of_card_ne hcard ε]

/-- Finite pseudometric spaces of distinct cardinalities form an EC-plastic pair. -/
theorem isECPlasticPair_of_card_ne {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [Fintype X] [Fintype Y] (hcard : Fintype.card X ≠ Fintype.card Y) :
    Metric.IsECPlasticPair X Y :=
  (isUniformlyECPlasticPair_of_card_ne hcard).isECPlasticPair

end FiniteCardinalityRegimes

/-! ### Pairwise distance sum functional -/

section PairwiseDistSum

/-- The sum `σ(X) = (∑_{a, b ∈ X} d(a, b)) / 2` of unordered pairwise distances in a finite
space `X`. -/
noncomputable def pairwiseDistSum (X : Type*) [PseudoMetricSpace X] [Fintype X] : ℝ :=
  (∑ a : X, ∑ b : X, dist a b) / 2

theorem pairwiseDistSum_def (X : Type*) [PseudoMetricSpace X] [Fintype X] :
    pairwiseDistSum X = (∑ a : X, ∑ b : X, dist a b) / 2 := by rfl

/-- The sum `σ(A) = (∑_{a ∈ A} ∑_{b ∈ A} d(a, b)) / 2` of unordered pairwise distances in `A`. -/
noncomputable def finsetPairwiseDistSum {X : Type*} [PseudoMetricSpace X] (A : Finset X) : ℝ :=
  (∑ a ∈ A, ∑ b ∈ A, dist a b) / 2

theorem finsetPairwiseDistSum_def {X : Type*} [PseudoMetricSpace X] (A : Finset X) :
    finsetPairwiseDistSum A = (∑ a ∈ A, ∑ b ∈ A, dist a b) / 2 := by rfl

/-- The sum `σ(A)` of unordered pairwise distances on `A : Set X`, equal to
`finsetPairwiseDistSum hA.toFinset` when `A` is finite and `0` otherwise. -/
noncomputable def setPairwiseDistSum {X : Type*} [PseudoMetricSpace X] (A : Set X) : ℝ := by
  classical
  exact if hA : A.Finite then finsetPairwiseDistSum hA.toFinset else 0

theorem setPairwiseDistSum_def {X : Type*} [PseudoMetricSpace X] (A : Set X) :
    setPairwiseDistSum A =
      @dite ℝ A.Finite (Classical.propDecidable _)
        (fun hA ↦ finsetPairwiseDistSum hA.toFinset) (fun _ ↦ 0) := by
  classical
  unfold setPairwiseDistSum
  congr!

/-- `pairwiseDistSum X` coincides with `finsetPairwiseDistSum Finset.univ`. -/
theorem pairwiseDistSum_eq_finsetPairwiseDistSum_univ (X : Type*) [PseudoMetricSpace X]
    [Fintype X] : pairwiseDistSum X = finsetPairwiseDistSum (Finset.univ : Finset X) := by rfl

@[simp] theorem finsetPairwiseDistSum_empty {X : Type*} [PseudoMetricSpace X] :
    finsetPairwiseDistSum (∅ : Finset X) = 0 := by simp [finsetPairwiseDistSum]

@[simp] theorem finsetPairwiseDistSum_singleton {X : Type*} [PseudoMetricSpace X] (x : X) :
    finsetPairwiseDistSum ({x} : Finset X) = 0 := by simp [finsetPairwiseDistSum]

/-- On a `Finset` of cardinality at most `1`, the pairwise distance sum vanishes. -/
theorem finsetPairwiseDistSum_eq_zero_of_card_le_one {X : Type*} [PseudoMetricSpace X]
    {A : Finset X} (hA : A.card ≤ 1) : finsetPairwiseDistSum A = 0 := by
  rw [finsetPairwiseDistSum_def]
  have hsum : ∑ a ∈ A, ∑ b ∈ A, dist a b = 0 :=
    Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦ by
      simp [Finset.card_le_one_iff.mp hA ha hb]
  rw [hsum, zero_div]

/-- If `0 < finsetPairwiseDistSum A`, then `2 ≤ A.card`. -/
theorem two_le_card_of_finsetPairwiseDistSum_pos {X : Type*} [PseudoMetricSpace X]
    {A : Finset X} (hpos : 0 < finsetPairwiseDistSum A) : 2 ≤ A.card := by
  by_contra hlt
  linarith [finsetPairwiseDistSum_eq_zero_of_card_le_one (A := A) (by omega)]

/-- On `{x, y}` with `x ≠ y`, `finsetPairwiseDistSum {x, y} = dist x y`. -/
theorem finsetPairwiseDistSum_pair {X : Type*} [DecidableEq X] [PseudoMetricSpace X] {x y : X}
    (hxy : x ≠ y) : finsetPairwiseDistSum ({x, y} : Finset X) = dist x y := by
  simp only [finsetPairwiseDistSum_def, Finset.sum_pair hxy, dist_self, dist_comm y x]; ring

private lemma sum_offDiag_dist_comp {X Y : Type*} [PseudoMetricSpace Y]
    (A : Finset X) (f : X → Y) :
    ∑ p ∈ A.offDiag, dist (f p.1) (f p.2) = ∑ a ∈ A, ∑ b ∈ A, dist (f a) (f b) := by
  classical
  rw [← Finset.sum_product']
  refine Finset.sum_subset
    (fun p hp ↦ Finset.mem_product.mpr ⟨(Finset.mem_offDiag.mp hp).1,
      (Finset.mem_offDiag.mp hp).2.1⟩) fun p hp hnot ↦ ?_
  have heq : p.1 = p.2 := by
    by_contra hne
    exact hnot (Finset.mem_offDiag.mpr ⟨(Finset.mem_product.mp hp).1,
      (Finset.mem_product.mp hp).2, hne⟩)
  simp [heq]

/-- `finsetPairwiseDistSum A` equals `(∑ p ∈ A.offDiag, dist p.1 p.2) / 2`. -/
theorem finsetPairwiseDistSum_eq_sum_offDiag {X : Type*} [PseudoMetricSpace X]
    (A : Finset X) : finsetPairwiseDistSum A = (∑ p ∈ A.offDiag, dist p.1 p.2) / 2 := by
  rw [finsetPairwiseDistSum_def]
  exact congrArg (· / 2) (sum_offDiag_dist_comp A id).symm

/-- The pairwise distance sum of any `Finset` is nonnegative. -/
theorem finsetPairwiseDistSum_nonneg {X : Type*} [PseudoMetricSpace X] (A : Finset X) :
    0 ≤ finsetPairwiseDistSum A :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ dist_nonneg) (by norm_num)

/-- The pairwise distance sum of any finite pseudometric space is nonnegative. -/
theorem pairwiseDistSum_nonneg (X : Type*) [PseudoMetricSpace X] [Fintype X] :
    0 ≤ pairwiseDistSum X :=
  finsetPairwiseDistSum_nonneg Finset.univ

/-- `finsetPairwiseDistSum` is monotone with respect to `Finset` inclusion. -/
theorem finsetPairwiseDistSum_mono {X : Type*} [PseudoMetricSpace X] {A B : Finset X}
    (hAB : A ⊆ B) : finsetPairwiseDistSum A ≤ finsetPairwiseDistSum B := by
  rw [finsetPairwiseDistSum_def, finsetPairwiseDistSum_def]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  refine (Finset.sum_le_sum_of_subset_of_nonneg hAB fun _ _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ dist_nonneg).trans ?_
  exact Finset.sum_le_sum fun _ _ ↦
    Finset.sum_le_sum_of_subset_of_nonneg hAB fun _ _ _ ↦ dist_nonneg

/-- Inserting `x ∉ A` increases `finsetPairwiseDistSum A` by `∑ a ∈ A, dist a x`. -/
theorem finsetPairwiseDistSum_insert_of_notMem {X : Type*} [DecidableEq X] [PseudoMetricSpace X]
    {x : X} {A : Finset X} (hx : x ∉ A) :
    finsetPairwiseDistSum (insert x A) = finsetPairwiseDistSum A + ∑ a ∈ A, dist a x := by
  simp only [finsetPairwiseDistSum_def, Finset.sum_insert hx, dist_self, zero_add,
    Finset.sum_add_distrib]
  linarith [Finset.sum_congr (s₁ := A) rfl fun a _ ↦ dist_comm x a]

/-- For any `f : X → Y`,
`finsetPairwiseDistSum (A.image f) ≤ (∑ a ∈ A, ∑ b ∈ A, dist (f a) (f b)) / 2`. -/
theorem finsetPairwiseDistSum_image_le_sum {X Y : Type*}
    [PseudoMetricSpace Y] [DecidableEq Y] (A : Finset X) (f : X → Y) :
    finsetPairwiseDistSum (A.image f) ≤ (∑ a ∈ A, ∑ b ∈ A, dist (f a) (f b)) / 2 := by
  classical
  let s : {y // y ∈ A.image f} → X := fun y ↦ (Finset.mem_image.mp y.2).choose
  have hs_mem : ∀ y, s y ∈ A := fun y ↦ (Finset.mem_image.mp y.2).choose_spec.1
  have hs_eq : ∀ y, f (s y) = y.1 := fun y ↦ (Finset.mem_image.mp y.2).choose_spec.2
  have hs_inj : Injective s := fun y₁ y₂ h ↦ Subtype.ext (by rw [← hs_eq y₁, ← hs_eq y₂, h])
  let B : Finset X := (A.image f).attach.map ⟨s, hs_inj⟩
  have hBA : B ⊆ A := fun _ hx ↦ let ⟨y, _, hy⟩ := Finset.mem_map.mp hx; hy ▸ hs_mem y
  have himg_eq :
      finsetPairwiseDistSum (A.image f) = (∑ a ∈ B, ∑ b ∈ B, dist (f a) (f b)) / 2 := by
    rw [finsetPairwiseDistSum_def, ← Finset.sum_attach (A.image f)]
    congr 1
    simp only [B, Finset.sum_map, Function.Embedding.coeFn_mk]
    refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
    rw [← Finset.sum_attach (A.image f)]
    exact Finset.sum_congr rfl fun y₂ _ ↦ by rw [hs_eq y₁, hs_eq y₂]
  rw [himg_eq]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  refine (Finset.sum_le_sum_of_subset_of_nonneg hBA fun _ _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ dist_nonneg).trans ?_
  exact Finset.sum_le_sum fun _ _ ↦
    Finset.sum_le_sum_of_subset_of_nonneg hBA fun _ _ _ ↦ dist_nonneg

/-- Every `1`-Lipschitz map `f : X → Y` does not increase `finsetPairwiseDistSum`. -/
theorem finsetPairwiseDistSum_image_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [DecidableEq Y] (A : Finset X) {f : X → Y} (hf : LipschitzWith 1 f) :
    finsetPairwiseDistSum (A.image f) ≤ finsetPairwiseDistSum A :=
  (finsetPairwiseDistSum_image_le_sum A f).trans <| by
    rw [finsetPairwiseDistSum_def]
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    exact Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ by
      simpa using hf.dist_le_mul a b

/-- If `f` is injective on `A`, `finsetPairwiseDistSum (A.image f)` equals half the double sum
over `A`. -/
theorem finsetPairwiseDistSum_image_eq_of_injOn {X Y : Type*}
    [PseudoMetricSpace Y] [DecidableEq Y] {A : Finset X} {f : X → Y}
    (hf : Set.InjOn f (A : Set X)) :
    finsetPairwiseDistSum (A.image f) = (∑ a ∈ A, ∑ b ∈ A, dist (f a) (f b)) / 2 := by
  rw [finsetPairwiseDistSum_def, Finset.sum_image fun a ha b hb h ↦ hf ha hb h]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_image fun _ hb₁ _ hb₂ h ↦ hf hb₁ hb₂ h

/-- Off-diagonal expansion-contraction balance on a `Finset`: if `a₁ ≠ a₂` in `A` satisfies
`dist a₁ a₂ < dist (f a₁) (f a₂) - c` and every pair satisfies `dist a b ≤ dist (f a) (f b) + δ`,
then `σ(A) < (∑_{a,b ∈ A} d(f a, f b)) / 2 - c + (|A|(|A| - 1) / 2 - 1) δ`. -/
theorem finsetPairwiseDistSum_lt_of_pair_lt_of_forall_le_add {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {A : Finset X} {f : X → Y} {a₁ a₂ : X}
    (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (hne : a₁ ≠ a₂) {c δ : ℝ}
    (hpair : dist a₁ a₂ < dist (f a₁) (f a₂) - c)
    (hall : ∀ a ∈ A, ∀ b ∈ A, dist a b ≤ dist (f a) (f b) + δ) :
    finsetPairwiseDistSum A <
      (∑ a ∈ A, ∑ b ∈ A, dist (f a) (f b)) / 2 - c +
        ((A.card : ℝ) * ((A.card : ℝ) - 1) / 2 - 1) * δ := by
  classical
  let U : Finset (X × X) := A.offDiag
  let P : Finset (X × X) := {(a₁, a₂), (a₂, a₁)}
  have hp_ne : (a₁, a₂) ≠ (a₂, a₁) := fun h ↦ hne (Prod.mk.inj h).1
  have hPU : P ⊆ U := fun p hp ↦ by
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact Finset.mem_offDiag.mpr ⟨ha₁, ha₂, hne⟩
    · rw [Finset.mem_singleton.mp hp']; exact Finset.mem_offDiag.mpr ⟨ha₂, ha₁, hne.symm⟩
  let R : Finset (X × X) := U \ P
  have hP_card : P.card = 2 := Finset.card_pair hp_ne
  have h2leU : 2 ≤ U.card := hP_card ▸ Finset.card_le_card hPU
  have h1leA : 1 ≤ A.card := Finset.card_pos.mpr ⟨a₁, ha₁⟩
  have hU_card : (U.card : ℝ) = (A.card : ℝ) * ((A.card : ℝ) - 1) := by
    have hnat : U.card = A.card * (A.card - 1) := by
      rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
    rw [hnat, Nat.cast_mul, Nat.cast_sub h1leA]; norm_num
  have hR_card : (R.card : ℝ) = (A.card : ℝ) * ((A.card : ℝ) - 1) - 2 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hPU, hP_card, Nat.cast_sub h2leU, hU_card]
    norm_num
  have hP_sum : ∑ p ∈ P, dist p.1 p.2 < ∑ p ∈ P, dist (f p.1) (f p.2) - 2 * c := by
    simp only [P, Finset.sum_pair hp_ne, dist_comm a₂ a₁, dist_comm (f a₂) (f a₁)]; linarith
  have hR_sum : ∑ p ∈ R, dist p.1 p.2 ≤ ∑ p ∈ R, dist (f p.1) (f p.2) + (R.card : ℝ) * δ := by
    have hstep : ∑ p ∈ R, dist p.1 p.2 ≤ ∑ p ∈ R, (dist (f p.1) (f p.2) + δ) :=
      Finset.sum_le_sum fun p hp ↦
        hall p.1 (Finset.mem_offDiag.mp (Finset.sdiff_subset hp)).1
          p.2 (Finset.mem_offDiag.mp (Finset.sdiff_subset hp)).2.1
    simpa [Finset.sum_add_distrib] using hstep
  have hsplit_id : ∑ p ∈ U, dist p.1 p.2 = ∑ p ∈ P, dist p.1 p.2 + ∑ p ∈ R, dist p.1 p.2 := by
    rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hPU]
  have hsplit_f :
      ∑ p ∈ U, dist (f p.1) (f p.2) =
        ∑ p ∈ P, dist (f p.1) (f p.2) + ∑ p ∈ R, dist (f p.1) (f p.2) := by
    rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hPU]
  rw [finsetPairwiseDistSum_eq_sum_offDiag, ← sum_offDiag_dist_comp A f]
  change (∑ p ∈ U, dist p.1 p.2) / 2 <
    (∑ p ∈ U, dist (f p.1) (f p.2)) / 2 - c + ((A.card : ℝ) * ((A.card : ℝ) - 1) / 2 - 1) * δ
  have hmul : ((A.card : ℝ) * ((A.card : ℝ) - 1) / 2 - 1) * δ = (R.card : ℝ) * δ / 2 := by
    rw [hR_card]; ring
  rw [hmul]
  linarith

/-- On a finite subset `A : Set X`, `setPairwiseDistSum A = finsetPairwiseDistSum hA.toFinset`. -/
theorem setPairwiseDistSum_of_finite {X : Type*} [PseudoMetricSpace X] {A : Set X}
    (hA : A.Finite) : setPairwiseDistSum A = finsetPairwiseDistSum hA.toFinset := by
  rw [setPairwiseDistSum_def]; split_ifs; rfl

/-- On an infinite subset `A : Set X`, `setPairwiseDistSum A = 0`. -/
theorem setPairwiseDistSum_of_infinite {X : Type*} [PseudoMetricSpace X] {A : Set X}
    (hA : A.Infinite) : setPairwiseDistSum A = 0 := by
  rw [setPairwiseDistSum_def]; split_ifs with h
  · exact (hA h).elim
  · rfl

@[simp] theorem setPairwiseDistSum_coe_finset {X : Type*} [PseudoMetricSpace X] (A : Finset X) :
    setPairwiseDistSum (A : Set X) = finsetPairwiseDistSum A := by
  rw [setPairwiseDistSum_of_finite A.finite_toSet]
  exact congrArg finsetPairwiseDistSum (Finset.coe_injective (by simp))

@[simp] theorem setPairwiseDistSum_empty {X : Type*} [PseudoMetricSpace X] :
    setPairwiseDistSum (∅ : Set X) = 0 := by simpa using setPairwiseDistSum_coe_finset ∅

@[simp] theorem setPairwiseDistSum_singleton {X : Type*} [PseudoMetricSpace X] (x : X) :
    setPairwiseDistSum ({x} : Set X) = 0 := by simpa using setPairwiseDistSum_coe_finset {x}

/-- `setPairwiseDistSum A` is nonnegative for every `A : Set X`. -/
theorem setPairwiseDistSum_nonneg {X : Type*} [PseudoMetricSpace X] (A : Set X) :
    0 ≤ setPairwiseDistSum A := by
  by_cases hA : A.Finite
  · rw [setPairwiseDistSum_of_finite hA]; exact finsetPairwiseDistSum_nonneg _
  · rw [setPairwiseDistSum_of_infinite hA]

/-- If `0 < setPairwiseDistSum A`, then `2 ≤ A.ncard`. -/
theorem two_le_ncard_of_setPairwiseDistSum_pos {X : Type*} [PseudoMetricSpace X] {A : Set X}
    (hpos : 0 < setPairwiseDistSum A) : 2 ≤ A.ncard := by
  have hA : A.Finite := by
    by_contra hinf; rw [setPairwiseDistSum_of_infinite hinf] at hpos; exact lt_irrefl 0 hpos
  rw [setPairwiseDistSum_of_finite hA] at hpos
  rw [Set.ncard_eq_toFinset_card A hA]
  exact two_le_card_of_finsetPairwiseDistSum_pos hpos

/-- Inserting `x ∉ A` into a finite `A : Set X` increases `σ(A)` by `∑ a ∈ A, dist a x`. -/
theorem setPairwiseDistSum_insert_of_notMem {X : Type*} [PseudoMetricSpace X] {x : X}
    {A : Set X} (hA : A.Finite) (hx : x ∉ A) :
    setPairwiseDistSum (insert x A) = setPairwiseDistSum A + ∑ a ∈ hA.toFinset, dist a x := by
  classical
  have hins : (insert x A).Finite := hA.insert x
  have hto : hins.toFinset = insert x hA.toFinset := by ext; simp
  rw [setPairwiseDistSum_of_finite hins, setPairwiseDistSum_of_finite hA, hto,
    finsetPairwiseDistSum_insert_of_notMem (by simpa using hx)]

/-- A noncontractive map out of a metric space does not decrease `setPairwiseDistSum` on finite
sets. -/
theorem setPairwiseDistSum_le_image_of_isNoncontractive {X Y : Type*} [MetricSpace X]
    [PseudoMetricSpace Y] {A : Set X} (hA : A.Finite) {f : X → Y}
    (hf : Metric.IsNoncontractive f) :
    setPairwiseDistSum A ≤ setPairwiseDistSum (f '' A) := by
  classical
  have hfA : (f '' A).Finite := hA.image f
  have hto : hfA.toFinset = hA.toFinset.image f := by ext; simp
  rw [setPairwiseDistSum_of_finite hA, setPairwiseDistSum_of_finite hfA, hto,
    finsetPairwiseDistSum_image_eq_of_injOn hf.injective.injOn, finsetPairwiseDistSum_def]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  exact Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
    Metric.isNoncontractive_iff.mp hf a b

end PairwiseDistSum

/-! ### Quantitative uniform EC-plasticity of finite pairs via pairwise distance sums -/

section FinitePairPlasticity

/-- Quantitative uniform plasticity bound for finite metric spaces of equal cardinality `N ≥ 3`:
if `pairwiseDistSum Y ≤ pairwiseDistSum X`, then for every `ε > 0`,
`ENNReal.ofReal (ε / (N(N - 1)/2 - 1)) ≤ Metric.plasticityModulus X Y ε`. -/
theorem ofReal_le_plasticityModulus_of_pairwiseDistSum_le {X Y : Type*}
    [MetricSpace X] [Fintype X] [MetricSpace Y] [Fintype Y] {N : ℕ}
    (hX : Fintype.card X = N) (_hY : Fintype.card Y = N)
    (hσ : pairwiseDistSum Y ≤ pairwiseDistSum X) (hN : 3 ≤ N) {ε : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal (ε / ((N : ℝ) * ((N : ℝ) - 1) / 2 - 1)) ≤
      Metric.plasticityModulus X Y ε := by
  classical
  let den : ℝ := (N : ℝ) * ((N : ℝ) - 1) / 2 - 1
  have hNreal : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hden_pos : 0 < den := by dsimp [den]; nlinarith
  let δ : ℝ := ε / den
  refine (Metric.isAdmissiblePlasticityDefect_iff.mpr ⟨div_nonneg hε.le hden_pos.le, ?_⟩)
      |>.ofReal_le_plasticityModulus
  intro f hbij ⟨x, y, hxy⟩
  have hne : x ≠ y := by rintro rfl; simp only [dist_self, zero_add] at hxy; linarith
  by_contra! hcontr
  let e : X ≃ Y := Equiv.ofBijective f hbij
  have hσY : pairwiseDistSum Y = (∑ a : X, ∑ b : X, dist (f a) (f b)) / 2 := by
    rw [pairwiseDistSum_def, ← e.sum_comp]
    congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [← e.sum_comp]; rfl
  have hlt := finsetPairwiseDistSum_lt_of_pair_lt_of_forall_le_add
    (A := (Finset.univ : Finset X)) (f := f) (c := ε) (δ := δ)
    (Finset.mem_univ x) (Finset.mem_univ y) hne (by linarith)
    (fun a _ b _ ↦ by linarith [hcontr a b])
  rw [← pairwiseDistSum_eq_finsetPairwiseDistSum_univ, Finset.card_univ, hX, ← hσY] at hlt
  have hcancel : ((N : ℝ) * ((N : ℝ) - 1) / 2 - 1) * δ = ε := by
    change den * (ε / den) = ε
    exact mul_div_cancel₀ ε hden_pos.ne'
  linarith

/-- When `Fintype.card X = Fintype.card Y = N ≤ 2` and `pairwiseDistSum Y ≤ pairwiseDistSum X`,
`Metric.plasticityModulus X Y ε = ⊤` for every `ε > 0`. -/
theorem plasticityModulus_eq_top_of_pairwiseDistSum_le_of_card_le_two {X Y : Type*}
    [MetricSpace X] [Fintype X] [MetricSpace Y] [Fintype Y] {N : ℕ}
    (hX : Fintype.card X = N) (hY : Fintype.card Y = N)
    (hσ : pairwiseDistSum Y ≤ pairwiseDistSum X) (hN : N ≤ 2) {ε : ℝ} (hε : 0 < ε) :
    Metric.plasticityModulus X Y ε = ⊤ := by
  classical
  refine Metric.plasticityModulus_eq_top_of_forall_le fun f hbij x y ↦ ?_
  by_cases hxy : x = y
  · simp [hxy, hε.le]
  · have hcard2 : ({x, y} : Finset X).card = 2 := Finset.card_pair hxy
    have hN2 : N = 2 := by
      have hle : ({x, y} : Finset X).card ≤ Fintype.card X := Finset.card_le_univ _; omega
    have hunivX : ({x, y} : Finset X) = Finset.univ := Finset.eq_univ_of_card _ (by omega)
    have hfxy : f x ≠ f y := hbij.injective.ne hxy
    have hunivY : ({f x, f y} : Finset Y) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Finset.card_pair hfxy, hY, hN2])
    have hσX : pairwiseDistSum X = dist x y := by
      rw [pairwiseDistSum_eq_finsetPairwiseDistSum_univ, ← hunivX, finsetPairwiseDistSum_pair hxy]
    have hσY : pairwiseDistSum Y = dist (f x) (f y) := by
      rw [pairwiseDistSum_eq_finsetPairwiseDistSum_univ, ← hunivY,
        finsetPairwiseDistSum_pair hfxy]
    linarith

/-- Any two finite metric spaces `X` and `Y` of equal cardinality `N : ℕ` satisfying
`pairwiseDistSum Y ≤ pairwiseDistSum X` form a uniformly EC-plastic pair. -/
theorem isUniformlyECPlasticPair_of_pairwiseDistSum_le {X Y : Type*}
    [MetricSpace X] [Fintype X] [MetricSpace Y] [Fintype Y] {N : ℕ}
    (hX : Fintype.card X = N) (hY : Fintype.card Y = N)
    (hσ : pairwiseDistSum Y ≤ pairwiseDistSum X) :
    Metric.IsUniformlyECPlasticPair X Y := by
  rw [Metric.isUniformlyECPlasticPair_iff]
  intro ε hε
  by_cases hN : 3 ≤ N
  · have hNreal : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hden_pos : 0 < (N : ℝ) * ((N : ℝ) - 1) / 2 - 1 := by nlinarith
    exact (ENNReal.ofReal_pos.mpr (div_pos hε hden_pos)).trans_le
      (ofReal_le_plasticityModulus_of_pairwiseDistSum_le hX hY hσ hN hε)
  · simp [plasticityModulus_eq_top_of_pairwiseDistSum_le_of_card_le_two hX hY hσ (by omega) hε]

/-- Any two finite metric spaces `X` and `Y` of equal cardinality `N : ℕ` satisfying
`pairwiseDistSum Y ≤ pairwiseDistSum X` form an EC-plastic pair. -/
theorem isECPlasticPair_of_pairwiseDistSum_le {X Y : Type*}
    [MetricSpace X] [Fintype X] [MetricSpace Y] [Fintype Y] {N : ℕ}
    (hX : Fintype.card X = N) (hY : Fintype.card Y = N)
    (hσ : pairwiseDistSum Y ≤ pairwiseDistSum X) :
    Metric.IsECPlasticPair X Y :=
  (isUniformlyECPlasticPair_of_pairwiseDistSum_le hX hY hσ).isECPlasticPair

end FinitePairPlasticity

/-! ### Proper measurements on N-point metric spaces -/

section ProperMeasurements

/-- Bundled `N`-point metric space `X ∈ M_N` in universe `u`. -/
structure FinitePointMetricSpace (N : ℕ) : Type (u + 1) where
  /-- The underlying carrier type of the `N`-point metric space. -/
  carrier : Type u
  /-- The metric space structure on `carrier`. -/
  [instMetricSpace : MetricSpace carrier]
  /-- The finite type structure on `carrier`. -/
  [instFintype : Fintype carrier]
  /-- The cardinality of `carrier` equals `N`. -/
  card_eq : Fintype.card carrier = N

instance instCoeSortFinitePointMetricSpace (N : ℕ) :
    CoeSort (FinitePointMetricSpace.{u} N) (Type u) := ⟨FinitePointMetricSpace.carrier⟩

instance instMetricSpaceFinitePointMetricSpace {N : ℕ} (X : FinitePointMetricSpace.{u} N) :
    MetricSpace X := X.instMetricSpace

instance instFintypeFinitePointMetricSpace {N : ℕ} (X : FinitePointMetricSpace.{u} N) :
    Fintype X := X.instFintype

@[simp] theorem card_finitePointMetricSpace {N : ℕ} (X : FinitePointMetricSpace.{u} N) :
    Fintype.card X = N := X.card_eq

/-- A functional `ψ : M_N → ℝ` on `N`-point metric spaces is a proper measurement if it is
nonnegative and strictly increases along every metric expansion `f : X → Y`. -/
def IsProperMeasurement (N : ℕ) (ψ : FinitePointMetricSpace.{u} N → ℝ) : Prop :=
  (∀ X, 0 ≤ ψ X) ∧
    ∀ X Y : FinitePointMetricSpace.{u} N, (∃ f : X → Y, Metric.IsMetricExpansion f) → ψ X < ψ Y

theorem isProperMeasurement_def (N : ℕ) (ψ : FinitePointMetricSpace.{u} N → ℝ) :
    IsProperMeasurement N ψ ↔
      (∀ X, 0 ≤ ψ X) ∧
        ∀ X Y : FinitePointMetricSpace.{u} N,
          (∃ f : X → Y, Metric.IsMetricExpansion f) → ψ X < ψ Y := by rfl

@[simp, grind =] theorem isProperMeasurement_iff {N : ℕ} {ψ : FinitePointMetricSpace.{u} N → ℝ} :
    IsProperMeasurement N ψ ↔
      (∀ X, 0 ≤ ψ X) ∧
        ∀ X Y : FinitePointMetricSpace.{u} N,
          (∃ f : X → Y, Metric.IsMetricExpansion f) → ψ X < ψ Y := by rfl

/-- If `ψ` is a proper measurement on `M_N`, every pair `X, Y ∈ M_N` with `ψ Y ≤ ψ X` is
expand-contract plastic. -/
theorem isECPlasticPair_of_isProperMeasurement {N : ℕ}
    {ψ : FinitePointMetricSpace.{u} N → ℝ} (hψ : IsProperMeasurement N ψ)
    {X Y : FinitePointMetricSpace.{u} N} (hle : ψ Y ≤ ψ X) :
    Metric.IsECPlasticPair X Y := by
  rw [Metric.isECPlasticPair_iff]
  intro f _ hfnc
  by_contra hni
  exact (hψ.2 X Y ⟨f, hfnc.not_isometry_iff_isMetricExpansion.mp hni⟩).not_ge hle

/-- The transformed pairwise distance sum `σ_g(X) = (∑_{a, b ∈ X} g(d(a, b))) / 2`. -/
noncomputable def transformedPairwiseDistSum (g : ℝ → ℝ) (X : Type*) [PseudoMetricSpace X]
    [Fintype X] : ℝ :=
  (∑ a : X, ∑ b : X, g (dist a b)) / 2

theorem transformedPairwiseDistSum_def (g : ℝ → ℝ) (X : Type*) [PseudoMetricSpace X]
    [Fintype X] :
    transformedPairwiseDistSum g X = (∑ a : X, ∑ b : X, g (dist a b)) / 2 := by rfl

@[simp] theorem transformedPairwiseDistSum_id (X : Type*) [PseudoMetricSpace X] [Fintype X] :
    transformedPairwiseDistSum id X = pairwiseDistSum X := by rfl

/-- For every `g : ℝ → ℝ` with `g 0 = 0` that is strictly increasing on `[0, +∞)`,
`X ↦ transformedPairwiseDistSum g X` is a proper measurement on `M_N`. -/
theorem isProperMeasurement_transformedPairwiseDistSum (N : ℕ) {g : ℝ → ℝ}
    (hg0 : g 0 = 0) (hg_mono : StrictMonoOn g (Set.Ici 0)) :
    IsProperMeasurement N (fun X : FinitePointMetricSpace.{u} N ↦
      transformedPairwiseDistSum g X) := by
  refine ⟨fun X ↦ div_nonneg (Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ ?_)
    (by norm_num), fun X Y ⟨f, hf⟩ ↦ ?_⟩
  · rw [← hg0]
    exact hg_mono.monotoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr dist_nonneg) dist_nonneg
  · dsimp only
    let e : X ≃ Y :=
      Equiv.ofBijective f (hf.bijective_of_card_eq (X.card_eq.trans Y.card_eq.symm))
    have hYeq :
        transformedPairwiseDistSum g Y = (∑ a : X, ∑ b : X, g (dist (f a) (f b))) / 2 := by
      rw [transformedPairwiseDistSum_def, ← e.sum_comp]
      congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [← e.sum_comp]; rfl
    rw [transformedPairwiseDistSum_def, hYeq]
    obtain ⟨a₀, b₀, hlt₀⟩ := hf.exists_lt
    have hfnc := Metric.isNoncontractive_iff.mp hf.isNoncontractive
    refine div_lt_div_of_pos_right ?_ (by norm_num)
    refine Finset.sum_lt_sum (fun a _ ↦ Finset.sum_le_sum fun b _ ↦
      hg_mono.monotoneOn (Set.mem_Ici.mpr dist_nonneg) (Set.mem_Ici.mpr dist_nonneg)
        (hfnc a b)) ⟨a₀, Finset.mem_univ a₀, ?_⟩
    exact Finset.sum_lt_sum (fun b _ ↦
      hg_mono.monotoneOn (Set.mem_Ici.mpr dist_nonneg) (Set.mem_Ici.mpr dist_nonneg) (hfnc a₀ b))
      ⟨b₀, Finset.mem_univ b₀,
        hg_mono (Set.mem_Ici.mpr dist_nonneg) (Set.mem_Ici.mpr dist_nonneg) hlt₀⟩

/-- The ordinary pairwise distance sum `σ` is a proper measurement on `M_N`. -/
theorem isProperMeasurement_pairwiseDistSum (N : ℕ) :
    IsProperMeasurement N (fun X : FinitePointMetricSpace.{u} N ↦ pairwiseDistSum X) := by
  simpa using isProperMeasurement_transformedPairwiseDistSum N (g := id) rfl
    (strictMono_id.strictMonoOn _)

/-- If `(X, Y)` is an EC-plastic pair of finite pseudometric spaces admitting a noncontractive
bijection `f : X → Y`, then `pairwiseDistSum Y = pairwiseDistSum X`. -/
theorem pairwiseDistSum_eq_of_isECPlasticPair_of_exists_bijective_isNoncontractive
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [Fintype X] [Fintype Y]
    (hEC : Metric.IsECPlasticPair X Y)
    (hex : ∃ f : X → Y, Bijective f ∧ Metric.IsNoncontractive f) :
    pairwiseDistSum Y = pairwiseDistSum X := by
  obtain ⟨f, hbij, hfnc⟩ := hex
  have hiso : Isometry f := Metric.isECPlasticPair_iff.mp hEC f hbij hfnc
  let e : X ≃ Y := Equiv.ofBijective f hbij
  rw [pairwiseDistSum_def, pairwiseDistSum_def, ← e.sum_comp]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← e.sum_comp]
  exact Finset.sum_congr rfl fun y _ ↦ hiso.dist_eq x y

end ProperMeasurements

end Papers.arxiv_2301_06589
