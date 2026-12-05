module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Efe A. Ok, "Monotonic Extensions of
   Lipschitz Maps", arXiv:2305.00511 (v1), https://arxiv.org/abs/2305.00511v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.CompactProjection
public import Papers.arxiv_2305_00511.Defs

import Papers.arxiv_2305_00511.LipschitzExtension

/-!
# Monotone Uniformly Continuous Extensions on Radial Metric Posets

This module formalizes Section 5.1 of `arXiv:2305.00511v1`: maps that are Lipschitz for large
distances, their affine-majorant characterization via the `[0, ∞]`-valued modulus of continuity
(reusing `Metric.eModulusOfContinuity`), Beer's concave modulus remetrization, and monotone
uniformly continuous extension theorems on radial partially ordered metric spaces, including
bounded and compact specializations, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2305_00511.IsLipschitzForLargeDistances`,
  `Papers.arxiv_2305_00511.IsLipschitzForLargeDistancesOn`,
  `Papers.arxiv_2305_00511.isLipschitzForLargeDistances_of_isBounded`:
  maps that are Lipschitz for large distances and boundedness sufficiency.
* `Papers.arxiv_2305_00511.modulusOfContinuity`,
  `Papers.arxiv_2305_00511.ofReal_abs_sub_le_modulusOfContinuity`,
  `Papers.arxiv_2305_00511.modulusOfContinuity_mono`,
  `Papers.arxiv_2305_00511.modulusOfContinuity_zero`,
  `Papers.arxiv_2305_00511.modulusOfContinuity_le_iff`,
  `Papers.arxiv_2305_00511.isLipschitzForLargeDistances_iff_affine_majorant`:
  `[0, ∞]`-valued modulus of continuity (via `Metric.eModulusOfContinuity`) and affine-majorant
  characterization of uniformly continuous real-valued maps that are Lipschitz for large distances.
* `exists_monotone_uniformContinuous_extension_of_lipschitzForLargeDistances`,
  `exists_monotone_uniformContinuous_extension_of_lipschitzForLargeDistancesOn`,
  `Papers.arxiv_2305_00511.exists_monotone_uniformContinuous_extension_of_isBounded`,
  `Papers.arxiv_2305_00511.exists_monotone_bounded_uniformContinuous_extension_of_isBounded`,
  `Papers.arxiv_2305_00511.exists_monotone_uniformContinuous_extension_of_isCompact`,
  `Papers.arxiv_2305_00511.exists_monotone_uniformContinuous_extension_of_isCompact_eqOn`,
  `Papers.arxiv_2305_00511.exists_unbounded_monotone_uniformContinuous_extension_witness`:
  monotone uniformly continuous extension on radial partially ordered metric spaces for maps that
  are Lipschitz for large distances, bounded uniformly continuous maps, continuous maps on compact
  subsets, and an unbounded non-degenerate witness.

## Source correspondence

* `arXiv:2305.00511v1`, Section 5.1, Lemma 11:
  `IsLipschitzForLargeDistances`, `isLipschitzForLargeDistances_of_isBounded`.
* `arXiv:2305.00511v1`, Section 5.1, Lemma 12:
  `modulusOfContinuity`, `isLipschitzForLargeDistances_iff_affine_majorant`.
* `arXiv:2305.00511v1`, Section 5.1, Theorem 13:
  `exists_monotone_uniformContinuous_extension_of_lipschitzForLargeDistances`,
  `exists_monotone_uniformContinuous_extension_of_lipschitzForLargeDistancesOn`,
  `exists_unbounded_monotone_uniformContinuous_extension_witness`.
* `arXiv:2305.00511v1`, Section 5.1, Corollaries 14–15:
  `exists_monotone_uniformContinuous_extension_of_isBounded`,
  `exists_monotone_bounded_uniformContinuous_extension_of_isBounded`,
  `exists_monotone_uniformContinuous_extension_of_isCompact`,
  `exists_monotone_uniformContinuous_extension_of_isCompact_eqOn`.
-/

public section

namespace Papers.arxiv_2305_00511

open scoped NNReal ENNReal

/-! ### 1. Lipschitz for Large Distances and Boundedness Sufficiency -/

section LipschitzForLargeDistances

variable {X Y : Type*}

/-- A map `f : X → Y` between pseudometric spaces is Lipschitz for large distances if for every
`δ > 0` there exists `K > 0` such that `dist (f x) (f y) ≤ K * dist x y` whenever
`δ ≤ dist x y`. -/
def IsLipschitzForLargeDistances [PseudoMetricSpace X] [PseudoMetricSpace Y] (f : X → Y) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 < K ∧ ∀ x y : X, δ ≤ dist x y → dist (f x) (f y) ≤ K * dist x y

/-- Unfolding characterization of `IsLipschitzForLargeDistances`. -/
theorem isLipschitzForLargeDistances_def [PseudoMetricSpace X] [PseudoMetricSpace Y] (f : X → Y) :
    IsLipschitzForLargeDistances f ↔
      ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 < K ∧
        ∀ x y : X, δ ≤ dist x y → dist (f x) (f y) ≤ K * dist x y :=
  Iff.rfl

/-- Simp characterization of `IsLipschitzForLargeDistances`. -/
@[simp, grind =]
theorem isLipschitzForLargeDistances_iff [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → Y} :
    IsLipschitzForLargeDistances f ↔
      ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 < K ∧
        ∀ x y : X, δ ≤ dist x y → dist (f x) (f y) ≤ K * dist x y :=
  Iff.rfl

/-- Subset-restricted predicate for maps that are Lipschitz for large distances on `S : Set X`. -/
def IsLipschitzForLargeDistancesOn [PseudoMetricSpace X] [PseudoMetricSpace Y] (f : X → Y)
    (S : Set X) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 < K ∧
    ∀ ⦃x : X⦄, x ∈ S → ∀ ⦃y : X⦄, y ∈ S → δ ≤ dist x y → dist (f x) (f y) ≤ K * dist x y

/-- Unfolding characterization of `IsLipschitzForLargeDistancesOn`. -/
theorem isLipschitzForLargeDistancesOn_def [PseudoMetricSpace X] [PseudoMetricSpace Y] (f : X → Y)
    (S : Set X) :
    IsLipschitzForLargeDistancesOn f S ↔
      ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 < K ∧
        ∀ ⦃x : X⦄, x ∈ S → ∀ ⦃y : X⦄, y ∈ S → δ ≤ dist x y → dist (f x) (f y) ≤ K * dist x y :=
  Iff.rfl

/-- `IsLipschitzForLargeDistancesOn f S` is equivalent to `IsLipschitzForLargeDistances` on
`S.domRestrict f`. -/
theorem isLipschitzForLargeDistancesOn_iff_domRestrict [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} {S : Set X} :
    IsLipschitzForLargeDistancesOn f S ↔ IsLipschitzForLargeDistances (S.domRestrict f) :=
  ⟨fun h δ hδ ↦
      let ⟨K, hK, hbound⟩ := h δ hδ
      ⟨K, hK, fun a b hab ↦ hbound a.2 b.2 hab⟩,
    fun h δ hδ ↦
      let ⟨K, hK, hbound⟩ := h δ hδ
      ⟨K, hK, fun x hx y hy hxy ↦ hbound ⟨x, hx⟩ ⟨y, hy⟩ hxy⟩⟩

/-- Every globally `K`-Lipschitz map is Lipschitz for large distances. -/
theorem IsKLipschitz.isLipschitzForLargeDistances [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {K : ℝ} {f : X → Y} (hf : IsKLipschitz K f) : IsLipschitzForLargeDistances f := by
  intro _ _
  refine ⟨max K 1, lt_of_lt_of_le zero_lt_one (le_max_right K 1), fun x y _ ↦ ?_⟩
  exact ((isKLipschitz_def K f).mp hf x y).trans
    (mul_le_mul_of_nonneg_right (le_max_left K 1) dist_nonneg)

/-- Every bounded real-valued map on a pseudometric space is Lipschitz for large distances. -/
theorem isLipschitzForLargeDistances_of_isBounded [PseudoMetricSpace X] {f : X → ℝ}
    (hf : Bornology.IsBounded (Set.range f)) : IsLipschitzForLargeDistances f := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hf
  intro δ hδ
  let M : ℝ := 2 * max C 0 + 1
  have hM_pos : 0 < M := by positivity
  refine ⟨M / δ, div_pos hM_pos hδ, fun x y hxy ↦ ?_⟩
  have hfx : |f x| ≤ max C 0 :=
    (Real.norm_eq_abs (f x) ▸ hC (f x) (Set.mem_range_self x)).trans (le_max_left C 0)
  have hfy : |f y| ≤ max C 0 :=
    (Real.norm_eq_abs (f y) ▸ hC (f y) (Set.mem_range_self y)).trans (le_max_left C 0)
  have hdiff : dist (f x) (f y) ≤ M := by
    rw [Real.dist_eq]
    calc |f x - f y| ≤ |f x| + |f y| := abs_sub (f x) (f y)
      _ ≤ 2 * max C 0 + 1 := by linarith
  calc dist (f x) (f y) ≤ M := hdiff
    _ = (M / δ) * δ := (div_mul_cancel₀ M hδ.ne').symm
    _ ≤ (M / δ) * dist x y := mul_le_mul_of_nonneg_left hxy (div_nonneg hM_pos.le hδ.le)

end LipschitzForLargeDistances

/-! ### 2. Modulus of Continuity and Affine-Majorant Characterization -/

section ModulusOfContinuity

variable {X : Type*}

/-- The `[0, ∞]`-valued modulus of continuity of a real-valued function `f` on a pseudometric
space, reusing `Metric.eModulusOfContinuity`. -/
noncomputable abbrev modulusOfContinuity [PseudoMetricSpace X] (f : X → ℝ) (t : ℝ) : ℝ≥0∞ :=
  Metric.eModulusOfContinuity f t

/-- Unfolding definition of `modulusOfContinuity`. -/
theorem modulusOfContinuity_def [PseudoMetricSpace X] (f : X → ℝ) (t : ℝ) :
    modulusOfContinuity f t = Metric.eModulusOfContinuity f t :=
  rfl

/-- Pointwise bound `ENNReal.ofReal |f x - f y| ≤ modulusOfContinuity f t` when `dist x y ≤ t`. -/
theorem ofReal_abs_sub_le_modulusOfContinuity [PseudoMetricSpace X] {f : X → ℝ} {x y : X} {t : ℝ}
    (h : dist x y ≤ t) : ENNReal.ofReal |f x - f y| ≤ modulusOfContinuity f t := by
  rw [← Real.dist_eq]
  exact Metric.ofReal_dist_le_eModulusOfContinuity h

/-- The modulus of continuity is monotone in the distance threshold `t`. -/
theorem modulusOfContinuity_mono [PseudoMetricSpace X] {f : X → ℝ} {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    modulusOfContinuity f t₁ ≤ modulusOfContinuity f t₂ :=
  Metric.eModulusOfContinuity_mono f ht

/-- On a metric space, the modulus of continuity vanishes at `0`. -/
theorem modulusOfContinuity_zero [MetricSpace X] (f : X → ℝ) : modulusOfContinuity f 0 = 0 := by
  refine le_antisymm ?_ bot_le
  rw [Metric.eModulusOfContinuity_le_iff, max_self]
  intro x y hxy
  rw [dist_le_zero.mp hxy, edist_self]

/-- For `0 ≤ t` and `0 ≤ M`, `modulusOfContinuity f t ≤ ENNReal.ofReal M` holds if and only if
`|f x - f y| ≤ M` whenever `dist x y ≤ t`. -/
theorem modulusOfContinuity_le_iff [PseudoMetricSpace X] {f : X → ℝ} {t M : ℝ} (ht : 0 ≤ t)
    (hM : 0 ≤ M) :
    modulusOfContinuity f t ≤ ENNReal.ofReal M ↔
      ∀ x y : X, dist x y ≤ t → |f x - f y| ≤ M := by
  rw [Metric.eModulusOfContinuity_le_iff, max_eq_right ht]
  constructor
  · intro hm x y hxy
    have hle := hm x y hxy
    rw [edist_dist, Real.dist_eq, ENNReal.ofReal_le_ofReal_iff hM] at hle
    exact hle
  · intro h x y hxy
    rw [edist_dist, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (h x y hxy)

/-- Any real-valued map whose modulus of continuity admits a nonnegative affine majorant on
`[0, ∞)` is Lipschitz for large distances. -/
theorem isLipschitzForLargeDistances_of_affine_majorant [PseudoMetricSpace X] {f : X → ℝ}
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hMaj : ∀ t : ℝ, 0 ≤ t → modulusOfContinuity f t ≤ ENNReal.ofReal (a * t + b)) :
    IsLipschitzForLargeDistances f := by
  intro δ hδ
  have hb1_pos : 0 < b + 1 := by linarith
  let K : ℝ := a + (b + 1) / δ
  refine ⟨K, add_pos_of_nonneg_of_pos ha (div_pos hb1_pos hδ), fun x y hxy ↦ ?_⟩
  have hMaj_xy : |f x - f y| ≤ a * dist x y + b :=
    (modulusOfContinuity_le_iff dist_nonneg (by positivity)).mp
      (hMaj (dist x y) dist_nonneg) x y le_rfl
  have hb_le : b ≤ ((b + 1) / δ) * dist x y := by
    calc b ≤ (b + 1) * 1 := by linarith
      _ ≤ (b + 1) * (dist x y / δ) := mul_le_mul_of_nonneg_left ((one_le_div hδ).mpr hxy) hb1_pos.le
      _ = ((b + 1) / δ) * dist x y := by ring
  rw [Real.dist_eq]
  calc |f x - f y| ≤ a * dist x y + b := hMaj_xy
    _ ≤ a * dist x y + ((b + 1) / δ) * dist x y := add_le_add_right hb_le (a * dist x y)
    _ = K * dist x y := by dsimp [K]; ring

/-- A uniformly continuous real-valued map on a pseudometric space is Lipschitz for large distances
if and only if its modulus of continuity admits a nonnegative affine majorant `a * t + b` for all
`t ≥ 0`. -/
theorem isLipschitzForLargeDistances_iff_affine_majorant [PseudoMetricSpace X] {f : X → ℝ}
    (hf : UniformContinuous f) :
    IsLipschitzForLargeDistances f ↔
      ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
        ∀ t : ℝ, 0 ≤ t → modulusOfContinuity f t ≤ ENNReal.ofReal (a * t + b) := by
  constructor
  · intro hLip
    obtain ⟨δ₀, hδ₀, huc⟩ := Metric.uniformContinuous_iff.mp hf 1 zero_lt_one
    obtain ⟨K, hK_pos, hK⟩ := hLip (δ₀ / 2) (half_pos hδ₀)
    refine ⟨K, 1, hK_pos.le, zero_le_one, fun t ht ↦ ?_⟩
    refine (modulusOfContinuity_le_iff ht (by positivity)).mpr fun x y hxy ↦ ?_
    by_cases hd : dist x y < δ₀ / 2
    · have hlt : dist (f x) (f y) < 1 := huc (hd.trans (half_lt_self hδ₀))
      rw [Real.dist_eq] at hlt
      linarith [mul_nonneg hK_pos.le ht]
    · have hle : dist (f x) (f y) ≤ K * dist x y := hK x y (le_of_not_gt hd)
      rw [Real.dist_eq] at hle
      linarith [mul_le_mul_of_nonneg_left hxy hK_pos.le]
  · rintro ⟨a, b, ha, hb, hMaj⟩
    exact isLipschitzForLargeDistances_of_affine_majorant ha hb hMaj

end ModulusOfContinuity

/-! ### 3. Beer's Concave Remetrization and Monotone Uniformly Continuous Extensions -/

section BeerRemetrization

private def affineMajorants {X : Type*} [PseudoMetricSpace X] (f : X → ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧
    ∀ t : ℝ, 0 ≤ t → modulusOfContinuity f t ≤ ENNReal.ofReal (p.1 * t + p.2)}

private noncomputable def beerModulus {X : Type*} [PseudoMetricSpace X] (f : X → ℝ) (t : ℝ) : ℝ :=
  if 0 ≤ t then sInf ((fun p : ℝ × ℝ ↦ p.1 * t + p.2) '' affineMajorants f) else 0

private theorem affineMajorants_nonempty {X : Type*} [PseudoMetricSpace X] {f : X → ℝ}
    (hf_uc : UniformContinuous f) (hf_lip : IsLipschitzForLargeDistances f) :
    (affineMajorants f).Nonempty := by
  obtain ⟨a, b, ha, hb, hMaj⟩ := (isLipschitzForLargeDistances_iff_affine_majorant hf_uc).mp hf_lip
  exact ⟨(a, b), ha, hb, hMaj⟩

private theorem bddBelow_affineMajorants_eval {X : Type*} [PseudoMetricSpace X] (f : X → ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    BddBelow ((fun p : ℝ × ℝ ↦ p.1 * t + p.2) '' affineMajorants f) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨p, ⟨hp1, hp2, _⟩, rfl⟩
  positivity

private theorem beerModulus_le_of_mem {X : Type*} [PseudoMetricSpace X] {f : X → ℝ} {t : ℝ}
    (ht : 0 ≤ t) {p : ℝ × ℝ} (hp : p ∈ affineMajorants f) :
    beerModulus f t ≤ p.1 * t + p.2 := by
  dsimp [beerModulus]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]
  exact csInf_le (bddBelow_affineMajorants_eval f ht) ⟨p, hp, rfl⟩

private theorem le_beerModulus {X : Type*} [PseudoMetricSpace X] {f : X → ℝ}
    (hNe : (affineMajorants f).Nonempty) {t c : ℝ} (ht : 0 ≤ t)
    (h : ∀ p ∈ affineMajorants f, c ≤ p.1 * t + p.2) :
    c ≤ beerModulus f t := by
  dsimp [beerModulus]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]
  refine le_csInf (hNe.image _) ?_
  rintro _ ⟨p, hp, rfl⟩
  exact h p hp

private theorem beerModulus_nonneg {X : Type*} [PseudoMetricSpace X] {f : X → ℝ}
    (hNe : (affineMajorants f).Nonempty) (t : ℝ) :
    0 ≤ beerModulus f t := by
  by_cases ht : 0 ≤ t
  · exact le_beerModulus hNe ht fun p ⟨hp1, hp2, _⟩ ↦ by positivity
  · dsimp [beerModulus]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht]

private theorem beerModulus_small {X : Type*} [PseudoMetricSpace X] {f : X → ℝ}
    (hf_uc : UniformContinuous f) (hf_lip : IsLipschitzForLargeDistances f) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 ≤ t → t < δ → beerModulus f t < ε := by
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨δ₀, hδ₀, huc⟩ := Metric.uniformContinuous_iff.mp hf_uc (ε / 2) hε2
  obtain ⟨K, hK_pos, hK⟩ := hf_lip (δ₀ / 2) (half_pos hδ₀)
  have hp : (K, ε / 2) ∈ affineMajorants f := by
    refine ⟨hK_pos.le, hε2.le, fun t ht ↦ ?_⟩
    refine (modulusOfContinuity_le_iff ht (by positivity)).mpr fun x y hxy ↦ ?_
    by_cases hd : dist x y < δ₀ / 2
    · have hlt : dist (f x) (f y) < ε / 2 := huc (hd.trans (half_lt_self hδ₀))
      rw [Real.dist_eq] at hlt
      linarith [mul_nonneg hK_pos.le ht]
    · have hle : dist (f x) (f y) ≤ K * dist x y := hK x y (le_of_not_gt hd)
      rw [Real.dist_eq] at hle
      linarith [mul_le_mul_of_nonneg_left hxy hK_pos.le]
  refine ⟨(ε / 2) / K, div_pos hε2 hK_pos, fun t ht htδ ↦ ?_⟩
  have hle : beerModulus f t ≤ K * t + ε / 2 := beerModulus_le_of_mem ht hp
  have hKt : K * t < ε / 2 := by
    calc K * t < K * ((ε / 2) / K) := mul_lt_mul_of_pos_left htδ hK_pos
      _ = ε / 2 := mul_div_cancel₀ (ε / 2) hK_pos.ne'
  linarith

private theorem beerModulus_zero {X : Type*} [PseudoMetricSpace X] {f : X → ℝ}
    (hf_uc : UniformContinuous f) (hf_lip : IsLipschitzForLargeDistances f) :
    beerModulus f 0 = 0 := by
  have hNe := affineMajorants_nonempty hf_uc hf_lip
  refine le_antisymm ?_ (beerModulus_nonneg hNe 0)
  by_contra! hpos
  obtain ⟨δ, hδ_pos, hsmall⟩ := beerModulus_small hf_uc hf_lip (beerModulus f 0) hpos
  exact (lt_irrefl _) (hsmall 0 le_rfl hδ_pos)

private theorem beerModulus_mono {X : Type*} [PseudoMetricSpace X] {f : X → ℝ}
    (hNe : (affineMajorants f).Nonempty) :
    Monotone (beerModulus f) := by
  intro t₁ t₂ ht₁₂
  by_cases ht₁ : 0 ≤ t₁
  · refine le_beerModulus hNe (ht₁.trans ht₁₂) fun p hp ↦ ?_
    linarith [beerModulus_le_of_mem ht₁ hp, mul_le_mul_of_nonneg_left ht₁₂ hp.1]
  · have h1 : beerModulus f t₁ = 0 := by
      dsimp [beerModulus]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h ht₁
    rw [h1]
    exact beerModulus_nonneg hNe t₂

private theorem beerModulus_concave {X : Type*} [PseudoMetricSpace X] {f : X → ℝ}
    (hNe : (affineMajorants f).Nonempty) {u v α β : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1) :
    α * beerModulus f u + β * beerModulus f v ≤ beerModulus f (α * u + β * v) := by
  refine le_beerModulus hNe (by positivity) fun p hp ↦ ?_
  have hpu : beerModulus f u ≤ p.1 * u + p.2 := beerModulus_le_of_mem hu hp
  have hpv : beerModulus f v ≤ p.1 * v + p.2 := beerModulus_le_of_mem hv hp
  calc α * beerModulus f u + β * beerModulus f v
      ≤ α * (p.1 * u + p.2) + β * (p.1 * v + p.2) :=
        add_le_add (mul_le_mul_of_nonneg_left hpu hα) (mul_le_mul_of_nonneg_left hpv hβ)
    _ = p.1 * (α * u + β * v) + (α + β) * p.2 := by ring
    _ = p.1 * (α * u + β * v) + p.2 := by rw [hαβ, one_mul]

private theorem beerModulus_subadd {X : Type*} [PseudoMetricSpace X] {f : X → ℝ}
    (hf_uc : UniformContinuous f) (hf_lip : IsLipschitzForLargeDistances f)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    beerModulus f (u + v) ≤ beerModulus f u + beerModulus f v := by
  have hNe := affineMajorants_nonempty hf_uc hf_lip
  have h0 : beerModulus f 0 = 0 := beerModulus_zero hf_uc hf_lip
  by_cases huv_zero : u + v = 0
  · have hu0 : u = 0 := by linarith
    have hv0 : v = 0 := by linarith
    simp [hu0, hv0, h0]
  · have huv_pos : 0 < u + v := lt_of_le_of_ne (add_nonneg hu hv) (Ne.symm huv_zero)
    have h1 : (u / (u + v)) * beerModulus f (u + v) ≤ beerModulus f u := by
      have hc := beerModulus_concave hNe (add_nonneg hu hv) le_rfl
        (div_nonneg hu huv_pos.le) (div_nonneg hv huv_pos.le)
        (by rw [← add_div, div_self huv_pos.ne'])
      rw [h0, mul_zero, add_zero, add_zero, div_mul_cancel₀ u huv_pos.ne'] at hc
      exact hc
    have h2 : (v / (u + v)) * beerModulus f (u + v) ≤ beerModulus f v := by
      have hc := beerModulus_concave hNe (add_nonneg hu hv) le_rfl
        (div_nonneg hv huv_pos.le) (div_nonneg hu huv_pos.le)
        (by rw [← add_div, add_comm v u, div_self huv_pos.ne'])
      rw [h0, mul_zero, add_zero, add_zero, div_mul_cancel₀ v huv_pos.ne'] at hc
      exact hc
    calc beerModulus f (u + v)
        = ((u + v) / (u + v)) * beerModulus f (u + v) := by rw [div_self huv_pos.ne', one_mul]
      _ = (u / (u + v)) * beerModulus f (u + v) + (v / (u + v)) * beerModulus f (u + v) := by ring
      _ ≤ beerModulus f u + beerModulus f v := add_le_add h1 h2

private theorem abs_sub_le_beerModulus_dist {X : Type*} [PseudoMetricSpace X] {f : X → ℝ}
    (hNe : (affineMajorants f).Nonempty) (x y : X) :
    |f x - f y| ≤ beerModulus f (dist x y) := by
  refine le_beerModulus hNe dist_nonneg fun p ⟨hp1, hp2, hMaj⟩ ↦ ?_
  exact (modulusOfContinuity_le_iff dist_nonneg (by positivity)).mp
    (hMaj (dist x y) dist_nonneg) x y le_rfl

private theorem beerModulus_pos_of_ne {X : Type*} [PseudoMetricSpace X] {f : X → ℝ}
    (hf_uc : UniformContinuous f) (hf_lip : IsLipschitzForLargeDistances f)
    {s₁ s₂ : X} (hne : f s₁ ≠ f s₂) {t : ℝ} (ht : 0 < t) :
    0 < beerModulus f t := by
  have hNe := affineMajorants_nonempty hf_uc hf_lip
  have h0 : beerModulus f 0 = 0 := beerModulus_zero hf_uc hf_lip
  let t₀ : ℝ := dist s₁ s₂
  have hφt₀_pos : 0 < beerModulus f t₀ :=
    lt_of_lt_of_le (abs_sub_pos.mpr hne) (abs_sub_le_beerModulus_dist hNe s₁ s₂)
  have ht₀_pos : 0 < t₀ := by
    refine lt_of_le_of_ne dist_nonneg fun hEq ↦ ?_
    rw [← hEq, h0] at hφt₀_pos
    exact lt_irrefl 0 hφt₀_pos
  rcases le_or_gt t₀ t with hle | hlt
  · exact hφt₀_pos.trans_le (beerModulus_mono hNe hle)
  · have hα_pos : 0 < t / t₀ := div_pos ht ht₀_pos
    have hβ_nonneg : 0 ≤ 1 - t / t₀ := sub_nonneg.mpr ((div_le_one ht₀_pos).mpr hlt.le)
    have hc := beerModulus_concave hNe ht₀_pos.le le_rfl hα_pos.le hβ_nonneg (add_sub_cancel _ _)
    rw [h0, mul_zero, add_zero, add_zero, div_mul_cancel₀ t ht₀_pos.ne'] at hc
    exact (mul_pos hα_pos hφt₀_pos).trans_le hc

private structure ConcaveGauge where
  toFun : ℝ → ℝ
  map_zero : toFun 0 = 0
  mono : Monotone toFun
  subadd : ∀ ⦃u v : ℝ⦄, 0 ≤ u → 0 ≤ v → toFun (u + v) ≤ toFun u + toFun v
  pos_of_pos : ∀ ⦃t : ℝ⦄, 0 < t → 0 < toFun t

@[ext]
private structure Remetrized (g : ConcaveGauge) (X : Type*) where
  ofOrig ::
  toOrig : X

private instance instPartialOrderRemetrized (g : ConcaveGauge) (X : Type*) [PartialOrder X] :
    PartialOrder (Remetrized g X) where
  le u v := u.toOrig ≤ v.toOrig
  lt u v := u.toOrig < v.toOrig
  le_refl u := le_refl u.toOrig
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge u v := lt_iff_le_not_ge (a := u.toOrig) (b := v.toOrig)
  le_antisymm _ _ huv hvu := Remetrized.ext (le_antisymm huv hvu)

private noncomputable instance instMetricSpaceRemetrized (g : ConcaveGauge) (X : Type*)
    [MetricSpace X] : MetricSpace (Remetrized g X) where
  dist u v := g.toFun (dist u.toOrig v.toOrig)
  dist_self u := by rw [dist_self, g.map_zero]
  dist_comm u v := by rw [dist_comm]
  dist_triangle u v w :=
    (g.mono (dist_triangle u.toOrig v.toOrig w.toOrig)).trans (g.subadd dist_nonneg dist_nonneg)
  eq_of_dist_eq_zero {u v} h := by
    refine Remetrized.ext ?_
    by_contra huv
    exact (g.pos_of_pos (dist_pos.mpr huv)).ne' h

private theorem isRadial_remetrized (g : ConcaveGauge) {X : Type*} [MetricSpace X]
    [PartialOrder X] (hX : IsRadial X) : IsRadial (Remetrized g X) := by
  rw [isRadial_iff]
  refine ⟨?_, ?_⟩
  · rw [isRadialCondition1_def]
    exact fun _ _ _ huv hwv ↦ g.mono (hX.condition1 huv hwv)
  · rw [isRadialCondition2_def]
    exact fun _ _ _ hvu hvw ↦ g.mono (hX.condition2 hvu hvw)

/-- On any radial partially ordered metric space `X`, every monotone uniformly continuous map
`f : S → ℝ` on a subset `S ⊆ X` that is Lipschitz for large distances extends to a monotone
uniformly continuous map `F : X → ℝ`. -/
theorem exists_monotone_uniformContinuous_extension_of_lipschitzForLargeDistances {X : Type*}
    [MetricSpace X] [PartialOrder X] (hX : IsRadial X) {S : Set X} {f : S → ℝ}
    (hf_mono : Monotone f) (hf_uc : UniformContinuous f)
    (hf_lip : IsLipschitzForLargeDistances f) :
    ∃ F : X → ℝ, Monotone F ∧ UniformContinuous F ∧ ∀ s : S, F s = f s := by
  by_cases hNonConst : ∃ s₁ s₂ : S, f s₁ ≠ f s₂
  · obtain ⟨s₁, s₂, hs₁₂⟩ := hNonConst
    have hNe := affineMajorants_nonempty hf_uc hf_lip
    let g : ConcaveGauge :=
      { toFun := beerModulus f
        map_zero := beerModulus_zero hf_uc hf_lip
        mono := beerModulus_mono hNe
        subadd := fun _ _ hu hv ↦ beerModulus_subadd hf_uc hf_lip hu hv
        pos_of_pos := fun _ ht ↦ beerModulus_pos_of_ne hf_uc hf_lip hs₁₂ ht }
    let S' : Set (Remetrized g X) := {u | u.toOrig ∈ S}
    let f' : S' → ℝ := fun u ↦ f ⟨u.1.toOrig, u.2⟩
    have hf'_mono : Monotone f' := fun _ _ hab ↦ hf_mono hab
    have hf'_lip : IsKLipschitz 1 f' := by
      rw [isKLipschitz_def]
      intro a b
      rw [one_mul, Real.dist_eq]
      exact abs_sub_le_beerModulus_dist hNe ⟨a.1.toOrig, a.2⟩ ⟨b.1.toOrig, b.2⟩
    obtain ⟨F', hF', hF'_eq⟩ :=
      (isRadial_remetrized g hX).exists_monotone_lipschitz_extension zero_le_one
        (isMonotoneKLipschitz_iff.mpr ⟨hf'_mono, hf'_lip⟩)
    obtain ⟨hF'_mono, hF'_lip⟩ := isMonotoneKLipschitz_iff.mp hF'
    let F : X → ℝ := fun x ↦ F' ⟨x⟩
    refine ⟨F, fun _ _ hxy ↦ hF'_mono hxy, ?_, fun s ↦ hF'_eq ⟨⟨s.1⟩, s.2⟩⟩
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    obtain ⟨δ, hδ_pos, hsmall⟩ := beerModulus_small hf_uc hf_lip ε hε
    refine ⟨δ, hδ_pos, fun {x y} hxy ↦ ?_⟩
    have hlip_xy : dist (F x) (F y) ≤ 1 * dist (⟨x⟩ : Remetrized g X) ⟨y⟩ :=
      (isKLipschitz_def 1 F').mp hF'_lip ⟨x⟩ ⟨y⟩
    rw [one_mul] at hlip_xy
    exact hlip_xy.trans_lt (hsmall (dist x y) dist_nonneg hxy)
  · push Not at hNonConst
    rcases S.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
    · exact ⟨fun _ ↦ 0, monotone_const, uniformContinuous_const, fun s ↦ s.2.elim⟩
    · exact ⟨fun _ ↦ f ⟨s₀, hs₀⟩, monotone_const, uniformContinuous_const,
        fun s ↦ hNonConst ⟨s₀, hs₀⟩ s⟩

/-- Unbundled `Set.EqOn` / `UniformContinuousOn` / `IsLipschitzForLargeDistancesOn` form of the
monotone uniformly continuous extension theorem on radial partially ordered metric spaces. -/
theorem exists_monotone_uniformContinuous_extension_of_lipschitzForLargeDistancesOn {X : Type*}
    [MetricSpace X] [PartialOrder X] (hX : IsRadial X) {S : Set X} {f : X → ℝ}
    (hf_mono : MonotoneOn f S) (hf_uc : UniformContinuousOn f S)
    (hf_lip : IsLipschitzForLargeDistancesOn f S) :
    ∃ F : X → ℝ, Monotone F ∧ UniformContinuous F ∧ Set.EqOn F f S := by
  have hf_sub_uc : UniformContinuous (S.domRestrict f) := by
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.mp hf_uc ε hε
    exact ⟨δ, hδ, fun {a b} hab ↦ h a.1 a.2 b.1 b.2 hab⟩
  obtain ⟨F, hF_mono, hF_uc, hF_eq⟩ :=
    exists_monotone_uniformContinuous_extension_of_lipschitzForLargeDistances hX
      (fun a b hab ↦ hf_mono a.2 b.2 hab) hf_sub_uc
      (isLipschitzForLargeDistancesOn_iff_domRestrict.mp hf_lip)
  exact ⟨F, hF_mono, hF_uc, fun x hx ↦ hF_eq ⟨x, hx⟩⟩

/-- Clamping a real-valued map into `[m, M]` preserves uniform continuity. -/
theorem uniformContinuous_clampRange {X : Type*} [PseudoMetricSpace X] (m M : ℝ) {F : X → ℝ}
    (hF : UniformContinuous F) : UniformContinuous (clampRange m M F) :=
  (lipschitzWith_clampRange m M LipschitzWith.id).uniformContinuous.comp hF

/-- On any radial partially ordered metric space `X`, every bounded monotone uniformly continuous
map `f : S → ℝ` on a subset `S ⊆ X` extends to a monotone uniformly continuous map `F : X → ℝ`. -/
theorem exists_monotone_uniformContinuous_extension_of_isBounded {X : Type*} [MetricSpace X]
    [PartialOrder X] (hX : IsRadial X) {S : Set X} {f : S → ℝ} (hf_mono : Monotone f)
    (hf_bdd : Bornology.IsBounded (Set.range f)) (hf_uc : UniformContinuous f) :
    ∃ F : X → ℝ, Monotone F ∧ UniformContinuous F ∧ ∀ s : S, F s = f s :=
  exists_monotone_uniformContinuous_extension_of_lipschitzForLargeDistances hX hf_mono hf_uc
    (isLipschitzForLargeDistances_of_isBounded hf_bdd)

/-- Bounded-range refinement: on any radial partially ordered metric space `X`, every bounded
monotone uniformly continuous map `f : S → ℝ` extends to a bounded monotone uniformly continuous
map `F : X → ℝ`. -/
theorem exists_monotone_bounded_uniformContinuous_extension_of_isBounded {X : Type*}
    [MetricSpace X] [PartialOrder X] (hX : IsRadial X) {S : Set X} {f : S → ℝ}
    (hf_mono : Monotone f) (hf_bdd : Bornology.IsBounded (Set.range f))
    (hf_uc : UniformContinuous f) :
    ∃ F : X → ℝ, Monotone F ∧ Bornology.IsBounded (Set.range F) ∧ UniformContinuous F ∧
      ∀ s : S, F s = f s := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
  · refine ⟨fun _ ↦ 0, monotone_const, ?_, uniformContinuous_const, fun s ↦ s.2.elim⟩
    refine isBounded_iff_forall_norm_le.mpr ⟨0, ?_⟩
    rintro _ ⟨_, rfl⟩
    simp
  · obtain ⟨F₀, hF₀_mono, hF₀_uc, hF₀_eq⟩ :=
      exists_monotone_uniformContinuous_extension_of_isBounded hX hf_mono hf_bdd hf_uc
    let m : ℝ := sInf (Set.range f)
    let M : ℝ := sSup (Set.range f)
    have hne_range : (Set.range f).Nonempty := ⟨f ⟨s₀, hs₀⟩, ⟨s₀, hs₀⟩, rfl⟩
    have hmM : m ≤ M := csInf_le_csSup hne_range hf_bdd.bddBelow hf_bdd.bddAbove
    let F : X → ℝ := clampRange m M F₀
    refine ⟨F, monotone_clampRange m M hF₀_mono, ?_, uniformContinuous_clampRange m M hF₀_uc,
      fun s ↦ ?_⟩
    · refine isBounded_iff_forall_norm_le.mpr ⟨max |m| |M|, ?_⟩
      rintro _ ⟨x, rfl⟩
      have hx : F x ∈ Set.Icc m M := clampRange_mem_Icc hmM F₀ x
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [le_abs_self (-m), abs_neg m, le_max_left |m| |M|, hx.1],
        hx.2.trans ((le_abs_self M).trans (le_max_right |m| |M|))⟩
    · have hs_mem : F₀ s ∈ Set.Icc m M := by
        rw [hF₀_eq s]
        exact ⟨csInf_le hf_bdd.bddBelow ⟨s, rfl⟩, le_csSup hf_bdd.bddAbove ⟨s, rfl⟩⟩
      exact (clampRange_eq_of_mem_Icc hs_mem).trans (hF₀_eq s)

/-- On any radial partially ordered metric space `X`, every continuous monotone map `f : S → ℝ` on
a compact subset `S ⊆ X` extends to a monotone uniformly continuous map `F : X → ℝ`. -/
theorem exists_monotone_uniformContinuous_extension_of_isCompact {X : Type*} [MetricSpace X]
    [PartialOrder X] (hX : IsRadial X) {S : Set X} (hS : IsCompact S) {f : S → ℝ}
    (hf_mono : Monotone f) (hf_cont : Continuous f) :
    ∃ F : X → ℝ, Monotone F ∧ UniformContinuous F ∧ ∀ s : S, F s = f s := by
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS
  exact exists_monotone_uniformContinuous_extension_of_isBounded hX hf_mono
    (isCompact_range hf_cont).isBounded (CompactSpace.uniformContinuous_of_continuous hf_cont)

/-- Unbundled `Set.EqOn` / `ContinuousOn` form of compact monotone uniformly continuous extension
on radial partially ordered metric spaces. -/
theorem exists_monotone_uniformContinuous_extension_of_isCompact_eqOn {X : Type*} [MetricSpace X]
    [PartialOrder X] (hX : IsRadial X) {S : Set X} (hS : IsCompact S) {f : X → ℝ}
    (hf_mono : MonotoneOn f S) (hf_cont : ContinuousOn f S) :
    ∃ F : X → ℝ, Monotone F ∧ UniformContinuous F ∧ Set.EqOn F f S := by
  obtain ⟨F, hF_mono, hF_uc, hF_eq⟩ :=
    exists_monotone_uniformContinuous_extension_of_isCompact hX hS
      (fun a b hab ↦ hf_mono a.2 b.2 hab) (continuousOn_iff_continuous_domRestrict.mp hf_cont)
  exact ⟨F, hF_mono, hF_uc, fun x hx ↦ hF_eq ⟨x, hx⟩⟩

/-- Non-degenerate unbounded witness for monotone uniformly continuous extension: on the closed
ray `S = Set.Ici (0 : ℝ)` inside the radial space `ℝ`, the inclusion `f(s) = s` is unbounded,
monotone, uniformly continuous, and Lipschitz for large distances, and extends to a monotone
uniformly continuous map `F : ℝ → ℝ`. -/
theorem exists_unbounded_monotone_uniformContinuous_extension_witness :
    let S : Set ℝ := Set.Ici 0
    let f : S → ℝ := fun s ↦ (s : ℝ)
    IsRadial ℝ ∧ ¬ Bornology.IsBounded (Set.range f) ∧ Monotone f ∧ UniformContinuous f ∧
      IsLipschitzForLargeDistances f ∧
      ∃ F : ℝ → ℝ, Monotone F ∧ UniformContinuous F ∧ ∀ s : S, F s = f s := by
  intro S f
  have hUnbdd : ¬ Bornology.IsBounded (Set.range f) := by
    intro hBdd
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hBdd
    let s : S := ⟨max C 0 + 1, Set.mem_Ici.mpr (by linarith [le_max_right C 0])⟩
    have hle : ‖f s‖ ≤ C := hC (f s) (Set.mem_range_self s)
    have hs_nonneg : (0 : ℝ) ≤ (s : ℝ) := Set.mem_Ici.mp s.2
    rw [Real.norm_eq_abs, abs_of_nonneg hs_nonneg] at hle
    change max C 0 + 1 ≤ C at hle
    linarith [le_max_left C 0]
  have hf_mono : Monotone f := fun _ _ hab ↦ hab
  have hf_uc : UniformContinuous f := uniformContinuous_subtype_val
  have hf_lip : IsLipschitzForLargeDistances f := by
    have h1 : IsKLipschitz 1 f := by
      rw [isKLipschitz_def]
      intro a b
      rw [one_mul, Subtype.dist_eq]
    exact h1.isLipschitzForLargeDistances
  exact ⟨isRadial_real, hUnbdd, hf_mono, hf_uc, hf_lip,
    exists_monotone_uniformContinuous_extension_of_lipschitzForLargeDistances isRadial_real
      hf_mono hf_uc hf_lip⟩

end BeerRemetrization

end Papers.arxiv_2305_00511
