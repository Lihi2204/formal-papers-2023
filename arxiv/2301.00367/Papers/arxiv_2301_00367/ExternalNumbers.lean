module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karel Hrbacek, Mikhail G. Katz,
   "Constructing nonstandard hulls and Loeb measures in internal set theories",
   arXiv:2301.00367, https://arxiv.org/abs/2301.00367, DOI: https://doi.org/10.1017/bsl.2022.43.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_00367.MetricHulls

import Mathlib.Algebra.Order.Field.Basic

/-!
# Minkowski Multiplication on Neutrices and External Numbers (Subsection 4.7)

This module completes the formalization of Subsection 4.7 (`main.tex:1186–1225`) of Hrbacek and
Katz (`arXiv:2301.00367`) by equipping neutrices `IsNeutrix` and external numbers
`ExternalNumber U` (defined in `Papers.arxiv_2301_00367.MetricHulls`) with Minkowski
multiplication:

- `Papers.arxiv_2301_00367.IsNeutrix.smul` : Scaling of a neutrix `a • N = { a * x | x ∈ N }`
  is a neutrix.
- `Papers.arxiv_2301_00367.IsNeutrix.mul` : Minkowski product `N₁ * N₂ = { x * y | x ∈ N₁, y ∈ N₂ }`
  of two neutrices is a neutrix.
- `Papers.arxiv_2301_00367.ExternalNumber.mul`,
  `Papers.arxiv_2301_00367.instCommMonoidExternalNumber` : Minkowski multiplication on
  `ExternalNumber U`, forming a commutative monoid with identity `1 = ofGerm U 1`.
- `Papers.arxiv_2301_00367.ofNeutrix_mul` : Explicit formula
  `(a + N₁) * (b + N₂) = (a * b) + (a • N₂ ∪ b • N₁ ∪ N₁ * N₂)`.
- `Papers.arxiv_2301_00367.externalNumber_mul_add_subset` and
  `Papers.arxiv_2301_00367.exists_externalNumber_not_distrib` : Subdistributivity
  `A * (B + C) ⊆ A * B + A * C` and a counterexample showing strictness (non-distributivity) for
  any countably incomplete ultrafilter `U`.

## Source correspondence

- `main.tex` (`arXiv:2301.00367`, §4.7, lines 1186–1225): Minkowski operations `+` and `×` on
  `ExternalNumber U`.
-/

public section

namespace Papers.arxiv_2301_00367

open Filter

universe u

section MinkowskiMultiplication

variable {I : Type u}

/-- Scaling a neutrix `N` by a hyperreal `a : Filter.Germ (U : Filter I) ℝ` yields a neutrix
`{ z | ∃ x ∈ N, z = a * x }`. -/
theorem IsNeutrix.smul {U : Ultrafilter I} (a : Filter.Germ (U : Filter I) ℝ)
    {N : Set (Filter.Germ (U : Filter I) ℝ)} (hN : IsNeutrix U N) :
    IsNeutrix U { z | ∃ x ∈ N, z = a * x } := by
  rw [isNeutrix_iff]
  refine ⟨⟨0, hN.zero_mem, (mul_zero a).symm⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact ⟨x + y, hN.add_mem hx hy, (mul_add a x y).symm⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨-x, hN.neg_mem hx, (mul_neg a x).symm⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨z, hz, rfl⟩ y hxy hyz
    rcases eq_or_ne a 0 with rfl | ha
    · simp only [zero_mul] at hxy hyz
      exact ⟨0, hN.zero_mem, by rw [le_antisymm hyz hxy, zero_mul]⟩
    · refine ⟨y / a, ?_, (mul_div_cancel₀ y ha).symm⟩
      rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
      · have h1 : y / a ≤ x := (div_le_iff_of_neg ha_neg).mpr (by simpa [mul_comm] using hxy)
        have h2 : z ≤ y / a := (le_div_iff_of_neg ha_neg).mpr (by simpa [mul_comm] using hyz)
        exact hN.mem_of_le_of_le hz hx h2 h1
      · have h1 : x ≤ y / a := (le_div_iff₀ ha_pos).mpr (by simpa [mul_comm] using hxy)
        have h2 : y / a ≤ z := (div_le_iff₀ ha_pos).mpr (by simpa [mul_comm] using hyz)
        exact hN.mem_of_le_of_le hx hz h1 h2

private lemma IsNeutrix.abs_mem {U : Ultrafilter I}
    {N : Set (Filter.Germ (U : Filter I) ℝ)} (hN : IsNeutrix U N)
    {x : Filter.Germ (U : Filter I) ℝ} (hx : x ∈ N) : |x| ∈ N :=
  (abs_choice x).elim (fun h ↦ h.symm ▸ hx) (fun h ↦ h.symm ▸ hN.neg_mem hx)

private lemma IsNeutrix.mem_of_abs_le {U : Ultrafilter I}
    {N : Set (Filter.Germ (U : Filter I) ℝ)} (hN : IsNeutrix U N)
    {x y : Filter.Germ (U : Filter I) ℝ} (hx : x ∈ N) (hyx : |y| ≤ x) : y ∈ N :=
  hN.mem_of_le_of_le (hN.neg_mem hx) hx (neg_le.mpr ((neg_le_abs y).trans hyx))
    ((le_abs_self y).trans hyx)

private lemma mem_mul_neutrix_of_abs_le {U : Ultrafilter I}
    {N₁ N₂ : Set (Filter.Germ (U : Filter I) ℝ)}
    (hN₁ : IsNeutrix U N₁) (hN₂ : IsNeutrix U N₂)
    {u : Filter.Germ (U : Filter I) ℝ} (hu : u ∈ N₁) (hu0 : 0 ≤ u)
    {v : Filter.Germ (U : Filter I) ℝ} (hv : v ∈ N₂)
    {y : Filter.Germ (U : Filter I) ℝ} (hy : |y| ≤ u * v) :
    y ∈ { z | ∃ x ∈ N₁, ∃ w ∈ N₂, z = x * w } := by
  rcases eq_or_lt_of_le hu0 with rfl | hu_pos
  · simp only [zero_mul, abs_nonpos_iff] at hy
    exact ⟨0, hN₁.zero_mem, 0, hN₂.zero_mem, by rw [hy, zero_mul]⟩
  · have hy_div : |y / u| ≤ v := by
      rw [abs_div, abs_of_pos hu_pos]
      exact (div_le_iff₀ hu_pos).mpr (by simpa [mul_comm] using hy)
    exact ⟨u, hu, y / u, hN₂.mem_of_abs_le hv hy_div, (mul_div_cancel₀ y hu_pos.ne').symm⟩

/-- The Minkowski product `{ z | ∃ x ∈ N₁, ∃ y ∈ N₂, z = x * y }` of two neutrices is a
neutrix. -/
theorem IsNeutrix.mul {U : Ultrafilter I} {N₁ N₂ : Set (Filter.Germ (U : Filter I) ℝ)}
    (hN₁ : IsNeutrix U N₁) (hN₂ : IsNeutrix U N₂) :
    IsNeutrix U { z | ∃ x ∈ N₁, ∃ y ∈ N₂, z = x * y } := by
  rw [isNeutrix_iff]
  refine ⟨⟨0, hN₁.zero_mem, 0, hN₂.zero_mem, (zero_mul 0).symm⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨u₁, hu₁, v₁, hv₁, rfl⟩ _ ⟨u₂, hu₂, v₂, hv₂, rfl⟩
    let Umax := |u₁| + |u₂|
    let Vmax := max |v₁| |v₂|
    have hU : Umax ∈ N₁ := hN₁.add_mem (hN₁.abs_mem hu₁) (hN₁.abs_mem hu₂)
    have hV : Vmax ∈ N₂ :=
      (le_total |v₁| |v₂|).elim (fun h ↦ by simpa [Vmax, max_eq_right h] using hN₂.abs_mem hv₂)
        (fun h ↦ by simpa [Vmax, max_eq_left h] using hN₂.abs_mem hv₁)
    have hbound : |u₁ * v₁ + u₂ * v₂| ≤ Umax * Vmax := by
      have h1 : |u₁ * v₁| ≤ |u₁| * Vmax := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg u₁)
      have h2 : |u₂ * v₂| ≤ |u₂| * Vmax := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg u₂)
      calc |u₁ * v₁ + u₂ * v₂|
          ≤ |u₁ * v₁| + |u₂ * v₂| := abs_add_le _ _
        _ ≤ |u₁| * Vmax + |u₂| * Vmax := add_le_add h1 h2
        _ = Umax * Vmax := by ring
    exact mem_mul_neutrix_of_abs_le hN₁ hN₂ hU
      (add_nonneg (abs_nonneg u₁) (abs_nonneg u₂)) hV hbound
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    exact ⟨-x, hN₁.neg_mem hx, y, hy, (neg_mul x y).symm⟩
  · rintro _ ⟨u₁, hu₁, v₁, hv₁, rfl⟩ _ ⟨u₂, hu₂, v₂, hv₂, rfl⟩ y hxy hyz
    let Umax := max |u₁| |u₂|
    let Vmax := max |v₁| |v₂|
    have hU : Umax ∈ N₁ :=
      (le_total |u₁| |u₂|).elim (fun h ↦ by simpa [Umax, max_eq_right h] using hN₁.abs_mem hu₂)
        (fun h ↦ by simpa [Umax, max_eq_left h] using hN₁.abs_mem hu₁)
    have hV : Vmax ∈ N₂ :=
      (le_total |v₁| |v₂|).elim (fun h ↦ by simpa [Vmax, max_eq_right h] using hN₂.abs_mem hv₂)
        (fun h ↦ by simpa [Vmax, max_eq_left h] using hN₂.abs_mem hv₁)
    have h1 : |u₁ * v₁| ≤ Umax * Vmax := by
      rw [abs_mul]
      exact mul_le_mul (le_max_left _ _) (le_max_left _ _) (abs_nonneg v₁)
        (le_trans (abs_nonneg u₁) (le_max_left _ _))
    have h2 : |u₂ * v₂| ≤ Umax * Vmax := by
      rw [abs_mul]
      exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg v₂)
        (le_trans (abs_nonneg u₁) (le_max_left _ _))
    have hy_le : |y| ≤ Umax * Vmax :=
      abs_le.mpr ⟨(neg_le.mp ((neg_le_abs _).trans h1)).trans hxy,
        hyz.trans ((le_abs_self _).trans h2)⟩
    exact mem_mul_neutrix_of_abs_le hN₁ hN₂ hU
      (le_trans (abs_nonneg u₁) (le_max_left _ _)) hV hy_le

private lemma ofNeutrix_mul_eq_union {U : Ultrafilter I}
    (a b : Filter.Germ (U : Filter I) ℝ)
    {N₁ N₂ : Set (Filter.Germ (U : Filter I) ℝ)} (hN₁ : IsNeutrix U N₁) (hN₂ : IsNeutrix U N₂) :
    { z | ∃ x, x - a ∈ N₁ ∧ ∃ y, y - b ∈ N₂ ∧ z = x * y } =
      { z | z - a * b ∈
        { w | ∃ v ∈ N₂, w = a * v } ∪ { w | ∃ u ∈ N₁, w = b * u } ∪
          { w | ∃ u ∈ N₁, ∃ v ∈ N₂, w = u * v } } := by
  let M₁ : Set (Filter.Germ (U : Filter I) ℝ) := { w | ∃ v ∈ N₂, w = a * v }
  let M₂ : Set (Filter.Germ (U : Filter I) ℝ) := { w | ∃ u ∈ N₁, w = b * u }
  let M₃ : Set (Filter.Germ (U : Filter I) ℝ) := { w | ∃ u ∈ N₁, ∃ v ∈ N₂, w = u * v }
  have hM₁ : IsNeutrix U M₁ := hN₂.smul a
  have hM₂ : IsNeutrix U M₂ := hN₁.smul b
  have hM₃ : IsNeutrix U M₃ := hN₁.mul hN₂
  have hM₁₂ : IsNeutrix U (M₁ ∪ M₂) := by
    rcases hM₁.subset_or_subset hM₂ with h | h
    · rwa [Set.union_eq_right.mpr h]
    · rwa [Set.union_eq_left.mpr h]
  have hN : IsNeutrix U (M₁ ∪ M₂ ∪ M₃) := by
    rcases hM₁₂.subset_or_subset hM₃ with h | h
    · rwa [Set.union_eq_right.mpr h]
    · rwa [Set.union_eq_left.mpr h]
  ext z
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    have hdiff : x * y - a * b = a * (y - b) + b * (x - a) + (x - a) * (y - b) := by ring
    rw [hdiff]
    have h1 : a * (y - b) ∈ M₁ ∪ M₂ ∪ M₃ := Or.inl (Or.inl ⟨y - b, hy, rfl⟩)
    have h2 : b * (x - a) ∈ M₁ ∪ M₂ ∪ M₃ := Or.inl (Or.inr ⟨x - a, hx, rfl⟩)
    have h3 : (x - a) * (y - b) ∈ M₁ ∪ M₂ ∪ M₃ := Or.inr ⟨x - a, hx, y - b, hy, rfl⟩
    exact hN.add_mem (hN.add_mem h1 h2) h3
  · intro hz
    by_cases h31 : M₃ ⊆ M₁
    · rcases hM₁.subset_or_subset hM₂ with h12 | h21
      · have htot : M₁ ∪ M₂ ∪ M₃ ⊆ M₂ := Set.union_subset (Set.union_subset h12 Set.Subset.rfl)
          (h31.trans h12)
        obtain ⟨u, hu, hu_eq⟩ := htot hz
        refine ⟨a + u, by simpa using hu, b, by simpa using hN₂.zero_mem, ?_⟩
        linear_combination hu_eq
      · have htot : M₁ ∪ M₂ ∪ M₃ ⊆ M₁ := Set.union_subset (Set.union_subset Set.Subset.rfl h21) h31
        obtain ⟨v, hv, hv_eq⟩ := htot hz
        refine ⟨a, by simpa using hN₁.zero_mem, b + v, by simpa using hv, ?_⟩
        linear_combination hv_eq
    · by_cases h32 : M₃ ⊆ M₂
      · rcases hM₁.subset_or_subset hM₂ with h12 | h21
        · have htot : M₁ ∪ M₂ ∪ M₃ ⊆ M₂ :=
            Set.union_subset (Set.union_subset h12 Set.Subset.rfl) h32
          obtain ⟨u, hu, hu_eq⟩ := htot hz
          refine ⟨a + u, by simpa using hu, b, by simpa using hN₂.zero_mem, ?_⟩
          linear_combination hu_eq
        · have htot : M₁ ∪ M₂ ∪ M₃ ⊆ M₁ :=
            Set.union_subset (Set.union_subset Set.Subset.rfl h21) (h32.trans h21)
          obtain ⟨v, hv, hv_eq⟩ := htot hz
          refine ⟨a, by simpa using hN₁.zero_mem, b + v, by simpa using hv, ?_⟩
          linear_combination hv_eq
      · have h13 : M₁ ⊆ M₃ := (hM₁.subset_or_subset hM₃).resolve_right h31
        have h23 : M₂ ⊆ M₃ := (hM₂.subset_or_subset hM₃).resolve_right h32
        have htot : M₁ ∪ M₂ ∪ M₃ ⊆ M₃ := Set.union_subset (Set.union_subset h13 h23) Set.Subset.rfl
        obtain ⟨_, ⟨u₀, hu₀, v₀, hv₀, rfl⟩, huv₀⟩ := Set.not_subset.mp h31
        have haN₁ : a ∈ N₁ := by
          have hgt : |a * v₀| < |u₀ * v₀| := by
            by_contra! hle
            exact huv₀ (hM₁.mem_of_abs_le (hM₁.abs_mem ⟨v₀, hv₀, rfl⟩) hle)
          rw [abs_mul, abs_mul] at hgt
          have hv₀_pos : 0 < |v₀| := by
            by_contra! hv0
            have : |v₀| = 0 := le_antisymm hv0 (abs_nonneg v₀)
            simp [this] at hgt
          have ha_lt : |a| < |u₀| := lt_of_mul_lt_mul_right hgt (abs_nonneg v₀)
          exact hN₁.mem_of_abs_le (hN₁.abs_mem hu₀) ha_lt.le
        obtain ⟨_, ⟨u₁, hu₁, v₁, hv₁, rfl⟩, huv₁⟩ := Set.not_subset.mp h32
        have hbN₂ : b ∈ N₂ := by
          have hgt : |b * u₁| < |u₁ * v₁| := by
            by_contra! hle
            exact huv₁ (hM₂.mem_of_abs_le (hM₂.abs_mem ⟨u₁, hu₁, rfl⟩) hle)
          rw [abs_mul, abs_mul, mul_comm |u₁| |v₁|] at hgt
          have hu₁_pos : 0 < |u₁| := by
            by_contra! hu0
            have : |u₁| = 0 := le_antisymm hu0 (abs_nonneg u₁)
            simp [this] at hgt
          have hb_lt : |b| < |v₁| := lt_of_mul_lt_mul_right hgt (abs_nonneg u₁)
          exact hN₂.mem_of_abs_le (hN₂.abs_mem hv₁) hb_lt.le
        have habN : a * b ∈ M₃ := ⟨a, haN₁, b, hbN₂, rfl⟩
        have hzM₃ : z ∈ M₃ := by
          have hsub : z - a * b ∈ M₃ := htot hz
          simpa using hM₃.add_mem hsub habN
        obtain ⟨u, hu, v, hv, rfl⟩ := hzM₃
        exact ⟨u, hN₁.sub_mem hu haN₁, v, hN₂.sub_mem hv hbN₂, rfl⟩

/-- Minkowski multiplication of two external numbers. -/
noncomputable def ExternalNumber.mul {U : Ultrafilter I} (A B : ExternalNumber U) :
    ExternalNumber U where
  carrier := { z | ∃ x ∈ A, ∃ y ∈ B, z = x * y }
  exists_repr := by
    obtain ⟨a, N₁, hN₁, hA⟩ := A.exists_repr
    obtain ⟨b, N₂, hN₂, hB⟩ := B.exists_repr
    let M₁ : Set (Filter.Germ (U : Filter I) ℝ) := { w | ∃ v ∈ N₂, w = a * v }
    let M₂ : Set (Filter.Germ (U : Filter I) ℝ) := { w | ∃ u ∈ N₁, w = b * u }
    let M₃ : Set (Filter.Germ (U : Filter I) ℝ) := { w | ∃ u ∈ N₁, ∃ v ∈ N₂, w = u * v }
    have hM₁ : IsNeutrix U M₁ := hN₂.smul a
    have hM₂ : IsNeutrix U M₂ := hN₁.smul b
    have hM₃ : IsNeutrix U M₃ := hN₁.mul hN₂
    have hM₁₂ : IsNeutrix U (M₁ ∪ M₂) := by
      rcases hM₁.subset_or_subset hM₂ with h | h
      · rwa [Set.union_eq_right.mpr h]
      · rwa [Set.union_eq_left.mpr h]
    have hN : IsNeutrix U (M₁ ∪ M₂ ∪ M₃) := by
      rcases hM₁₂.subset_or_subset hM₃ with h | h
      · rwa [Set.union_eq_right.mpr h]
      · rwa [Set.union_eq_left.mpr h]
    refine ⟨a * b, M₁ ∪ M₂ ∪ M₃, hN, ?_⟩
    simpa [mem_externalNumber_iff, hA, hB, M₁, M₂, M₃] using ofNeutrix_mul_eq_union a b hN₁ hN₂

noncomputable instance instCommMonoidExternalNumber (U : Ultrafilter I) :
    CommMonoid (ExternalNumber U) where
  one := ExternalNumber.ofGerm U 1
  mul := ExternalNumber.mul
  mul_assoc A B C := by
    ext z
    change z ∈ ExternalNumber.mul (ExternalNumber.mul A B) C ↔
      z ∈ ExternalNumber.mul A (ExternalNumber.mul B C)
    simp only [ExternalNumber.mul, mem_externalNumber_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, ⟨a, ha, b, hb, hab⟩, c, hc, hzc⟩ ↦
        ⟨a, ha, b * c, ⟨b, hb, c, hc, rfl⟩, by rw [hzc, hab, mul_assoc]⟩,
      fun ⟨a, ha, _, ⟨b, hb, c, hc, hbc⟩, hza⟩ ↦
        ⟨a * b, ⟨a, ha, b, hb, rfl⟩, c, hc, by rw [hza, hbc, mul_assoc]⟩⟩
  one_mul A := by
    ext z
    change z ∈ ExternalNumber.mul (ExternalNumber.ofGerm U 1) A ↔ z ∈ A
    simp only [ExternalNumber.mul, mem_externalNumber_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨x, hx, y, hy, hxy⟩ ↦ by simpa [hxy, mem_ofGerm_iff.mp hx] using hy,
      fun hz ↦ ⟨1, mem_ofGerm_iff.mpr rfl, z, hz, (one_mul z).symm⟩⟩
  mul_one A := by
    ext z
    change z ∈ ExternalNumber.mul A (ExternalNumber.ofGerm U 1) ↔ z ∈ A
    simp only [ExternalNumber.mul, mem_externalNumber_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨x, hx, y, hy, hxy⟩ ↦ by simpa [hxy, mem_ofGerm_iff.mp hy] using hx,
      fun hz ↦ ⟨z, hz, 1, mem_ofGerm_iff.mpr rfl, (mul_one z).symm⟩⟩
  mul_comm A B := by
    ext z
    change z ∈ ExternalNumber.mul A B ↔ z ∈ ExternalNumber.mul B A
    simp only [ExternalNumber.mul, mem_externalNumber_iff, Set.mem_ofPred_eq]
    constructor <;> rintro ⟨x, hx, y, hy, rfl⟩ <;> exact ⟨y, hy, x, hx, mul_comm x y⟩

@[simp]
lemma mem_mul_externalNumber_iff {U : Ultrafilter I} {A B : ExternalNumber U}
    {z : Filter.Germ (U : Filter I) ℝ} :
    z ∈ A * B ↔ ∃ x ∈ A, ∃ y ∈ B, z = x * y := by rfl

@[simp]
theorem zero_mul_externalNumber {U : Ultrafilter I} (A : ExternalNumber U) : 0 * A = 0 := by
  ext z
  change z ∈ (0 : ExternalNumber U) * A ↔ z ∈ (0 : ExternalNumber U)
  simp only [mem_mul_externalNumber_iff]
  change (∃ x ∈ ExternalNumber.ofGerm U 0, ∃ y ∈ A, z = x * y) ↔ z ∈ ExternalNumber.ofGerm U 0
  simp only [mem_ofGerm_iff]
  constructor
  · rintro ⟨x, rfl, y, _, rfl⟩
    simp
  · rintro rfl
    obtain ⟨a, N, hN, hA⟩ := A.exists_repr
    refine ⟨0, rfl, a, ?_, (zero_mul a).symm⟩
    rw [mem_externalNumber_iff, hA]
    simpa using hN.zero_mem

@[simp]
theorem mul_zero_externalNumber {U : Ultrafilter I} (A : ExternalNumber U) : A * 0 = 0 := by
  rw [mul_comm A 0, zero_mul_externalNumber A]

/-- Minkowski multiplication of `(a + N₁)` and `(b + N₂)` equals
`(a * b) + (a • N₂ ∪ b • N₁ ∪ N₁ * N₂)`. -/
theorem ofNeutrix_mul (U : Ultrafilter I) (a b : Filter.Germ (U : Filter I) ℝ)
    {N₁ N₂ : Set (Filter.Germ (U : Filter I) ℝ)} (hN₁ : IsNeutrix U N₁) (hN₂ : IsNeutrix U N₂) :
    ExternalNumber.ofNeutrix U a N₁ hN₁ * ExternalNumber.ofNeutrix U b N₂ hN₂ =
      ExternalNumber.ofNeutrix U (a * b)
        ({ w | ∃ v ∈ N₂, w = a * v } ∪ { w | ∃ u ∈ N₁, w = b * u } ∪
          { w | ∃ u ∈ N₁, ∃ v ∈ N₂, w = u * v }) (by
        have hM₁ : IsNeutrix U { w | ∃ v ∈ N₂, w = a * v } := hN₂.smul a
        have hM₂ : IsNeutrix U { w | ∃ u ∈ N₁, w = b * u } := hN₁.smul b
        have hM₃ : IsNeutrix U { w | ∃ u ∈ N₁, ∃ v ∈ N₂, w = u * v } := hN₁.mul hN₂
        have hM₁₂ : IsNeutrix U
            ({ w | ∃ v ∈ N₂, w = a * v } ∪ { w | ∃ u ∈ N₁, w = b * u }) := by
          rcases hM₁.subset_or_subset hM₂ with h | h
          · rwa [Set.union_eq_right.mpr h]
          · rwa [Set.union_eq_left.mpr h]
        rcases hM₁₂.subset_or_subset hM₃ with h | h
        · rwa [Set.union_eq_right.mpr h]
        · rwa [Set.union_eq_left.mpr h]) := by
  ext z
  change z ∈ ExternalNumber.ofNeutrix U a N₁ hN₁ * ExternalNumber.ofNeutrix U b N₂ hN₂ ↔
    z ∈ ExternalNumber.ofNeutrix U (a * b) _ _
  simp only [mem_mul_externalNumber_iff, mem_ofNeutrix_iff]
  exact Set.ext_iff.mp (ofNeutrix_mul_eq_union a b hN₁ hN₂) z

/-- Subdistributivity of Minkowski multiplication over Minkowski addition on `ExternalNumber U`. -/
theorem externalNumber_mul_add_subset {U : Ultrafilter I} (A B C : ExternalNumber U)
    {z : Filter.Germ (U : Filter I) ℝ} (hz : z ∈ A * (B + C)) :
    z ∈ A * B + A * C := by
  rw [mem_mul_externalNumber_iff] at hz
  obtain ⟨x, hx, _, hyz, rfl⟩ := hz
  rw [mem_add_externalNumber_iff] at hyz
  obtain ⟨y, hy, w, hw, rfl⟩ := hyz
  rw [mem_add_externalNumber_iff]
  exact ⟨x * y, mem_mul_externalNumber_iff.mpr ⟨x, hx, y, hy, rfl⟩,
    x * w, mem_mul_externalNumber_iff.mpr ⟨x, hx, w, hw, rfl⟩, mul_add x y w⟩

/-- Full distributivity fails for external numbers whenever `U` is countably incomplete:
`(1 + M(0)) * (1 + (-1)) = {0}`, whereas `(1 + M(0)) * 1 + (1 + M(0)) * (-1) = M(0)`. -/
theorem exists_externalNumber_not_distrib {U : Ultrafilter I}
    (hU : (U : Filter I).IsCountablyIncomplete) :
    ∃ A B C : ExternalNumber U, A * (B + C) ≠ A * B + A * C := by
  classical
  let M0 := ExternalNumber.ofNeutrix U 1 (U.monadSet (0 : ℝ)) (isNeutrix_monad_zero U)
  let B := ExternalNumber.ofGerm U 1
  let C := ExternalNumber.ofGerm U (-1)
  refine ⟨M0, B, C, fun hEq ↦ ?_⟩
  have hBC : B + C = 0 := by
    ext z
    change z ∈ ExternalNumber.ofGerm U 1 + ExternalNumber.ofGerm U (-1) ↔
      z ∈ ExternalNumber.ofGerm U 0
    simp [mem_add_externalNumber_iff]
  obtain ⟨S, hSanti, hSmem, hSinter⟩ :=
    Ultrafilter.isCountablyIncomplete_iff_exists_antitone_seq.mp hU
  have hnot : ∀ i : I, ∃ n : ℕ, i ∉ S n := fun i ↦ by
    by_contra! hall
    have hi : i ∈ ⋂ n, S n := Set.mem_iInter.mpr hall
    rw [hSinter] at hi
    exact hi
  let eps : I → ℝ := fun i ↦ 1 / ((Nat.find (hnot i) : ℝ) + 1)
  have heps_mem : (eps : Filter.Germ (U : Filter I) ℝ) ∈ U.monadSet (0 : ℝ) := by
    rw [U.coe_mem_monadSet_iff_tendsto_nhds, Metric.tendsto_nhds]
    intro δ hδ
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    refine Filter.mem_of_superset (hSmem k) fun i hi ↦ ?_
    have hk_lt : k < Nat.find (hnot i) := by
      by_contra! hle
      exact Nat.find_spec (hnot i) (hSanti hle hi)
    change dist (eps i) 0 < δ
    have hpos : 0 < eps i := by positivity
    rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
    have hden : (k : ℝ) + 1 ≤ (Nat.find (hnot i) : ℝ) + 1 := by
      exact_mod_cast Nat.succ_le_succ hk_lt.le
    exact (one_div_le_one_div_of_le (by positivity) hden).trans_lt hk
  have heps_ne : (eps : Filter.Germ (U : Filter I) ℝ) ≠ 0 := by
    intro h0
    have hev : ∀ᶠ i in (U : Filter I), eps i = 0 := Filter.Germ.coe_eq.mp h0
    obtain ⟨i, hi⟩ := hev.exists
    have hpos : 0 < eps i := by positivity
    exact hpos.ne' hi
  have hrhs : (eps : Filter.Germ (U : Filter I) ℝ) ∈ M0 * B + M0 * C := by
    have h1 : 1 + (eps : Filter.Germ (U : Filter I) ℝ) ∈ M0 * B :=
      mem_mul_externalNumber_iff.mpr
        ⟨1 + (eps : Filter.Germ (U : Filter I) ℝ), by simpa [M0] using heps_mem,
          1, mem_ofGerm_iff.mpr rfl, (mul_one _).symm⟩
    have h2 : (-1 : Filter.Germ (U : Filter I) ℝ) ∈ M0 * C :=
      mem_mul_externalNumber_iff.mpr
        ⟨1, by simp [M0, (isNeutrix_monad_zero U).zero_mem], -1,
          mem_ofGerm_iff.mpr rfl, (mul_neg_one 1).symm⟩
    exact mem_add_externalNumber_iff.mpr ⟨1 + (eps : Filter.Germ (U : Filter I) ℝ), h1, -1, h2,
      by ring⟩
  rw [← hEq, hBC, mul_zero_externalNumber] at hrhs
  change (eps : Filter.Germ (U : Filter I) ℝ) ∈ ExternalNumber.ofGerm U 0 at hrhs
  rw [mem_ofGerm_iff] at hrhs
  exact heps_ne hrhs

end MinkowskiMultiplication

end Papers.arxiv_2301_00367
