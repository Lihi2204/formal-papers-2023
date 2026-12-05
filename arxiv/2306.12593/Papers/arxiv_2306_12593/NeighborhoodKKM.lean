module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason Vander Woude, Peter Dixon, A. Pavan,
   Jamie Radcliffe, N. V. Vinodchandran, "Neighborhood Variants of the KKM Lemma, Lebesgue
   Covering Theorem, and Sperner's Lemma on the Cube", arXiv:2306.12593v1,
   https://arxiv.org/abs/2306.12593v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12593.BrunnMinkowskiLemmas
public import Papers.arxiv_2306_12593.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Linarith
import Papers.arxiv_2306_12593.MeasureMultiplicity

/-!
# Neighborhood KKM-Lebesgue Theorem and Its Covering Corollaries

This module formalizes the main result of Vander Woude, Dixon, Pavan, Radcliffe, and
Vinodchandran, *Neighborhood Variants of the KKM Lemma, Lebesgue Covering Theorem, and Sperner's
Lemma on the Cube* (`arXiv:2306.12593`): the Neighborhood KKM-Lebesgue Theorem, together with
the clamping extension onto the extended cube, the four Brunn-Minkowski subclaims, the
Neighborhood Lebesgue Theorem and Neighborhood KKM Theorem corollaries, the large-radius `2 ^ d`
bound, and the asymptotic remark inequalities.

## Main declarations

- `clampHalf`, `clampHalfVec`, `extendedCube`: coordinatewise clamping onto `[-1 / 2, 1 / 2]^d`,
  its non-expansiveness in `ℓ_∞`, and the extended cube `[-1 / 2 - ε, 1 / 2 + ε]^d` with volume
  `ENNReal.ofReal ((1 + 2 * ε) ^ d)`.
- `extendedColoring`, `kkm_lebesgue_subclaim_1`, `kkm_lebesgue_subclaim_2`,
  `kkm_lebesgue_subclaim_3`, `kkm_lebesgue_subclaim_4`: the extended coloring on `extendedCube`
  and all four subclaims of the main proof.
- `neighborhood_kkm_lebesgue_theorem`, `neighborhood_kkm_lebesgue_theorem_finset`,
  `neighborhood_kkm_lebesgue_theorem_half`, `neighborhood_kkm_lebesgue_full`,
  `neighborhood_kkm_lebesgue_two_pow`: the Neighborhood KKM-Lebesgue Theorem (handling `d = 0`,
  infinite color sets via compactness, and finite color sets via continuous multi-pigeonhole)
  and its `1 / 2 < ε` midpoint `2 ^ d` bound.
- `neighborhood_lebesgue_theorem`, `neighborhood_lebesgue_theorem_half`,
  `neighborhood_kkm_theorem`, `neighborhood_kkm_theorem_half`: Neighborhood Lebesgue and KKM
  corollaries derived from `neighborhood_kkm_lebesgue_theorem`.
- `tendsto_one_add_div_pow_exp`, `half_mul_le_log_one_add`, `eps_le_three_log_div_dim`:
  asymptotic remarks comparing `⌈(1 + 2 / 3 * ε) ^ d⌉` with `d + 1`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2306_12593

open MeasureTheory Set CubicalKKM
open scoped ENNReal Pointwise

section ClampingExtension

/-- Coordinatewise clamping map projecting `ℝ` onto `[-1 / 2, 1 / 2]`. -/
noncomputable def clampHalf (x : ℝ) : ℝ :=
  max (-1 / 2) (min (1 / 2) x)

/-- Unfolding identity for `clampHalf`. -/
theorem clampHalf_def :
    clampHalf = fun x : ℝ ↦ max (-1 / 2) (min (1 / 2) x) := (rfl)

/-- Pointwise evaluation of `clampHalf`. -/
theorem clampHalf_apply (x : ℝ) :
    clampHalf x = max (-1 / 2) (min (1 / 2) x) := (rfl)

/-- Every value of `clampHalf` lies in `[-1 / 2, 1 / 2]`. -/
theorem clampHalf_mem (x : ℝ) : -1 / 2 ≤ clampHalf x ∧ clampHalf x ≤ 1 / 2 := by
  rw [clampHalf_apply]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- `clampHalf x = -1 / 2` whenever `x ≤ -1 / 2`. -/
theorem clampHalf_eq_neg_half {x : ℝ} (hx : x ≤ -1 / 2) : clampHalf x = -1 / 2 := by
  rw [clampHalf_apply, min_eq_right (le_trans hx (by norm_num)), max_eq_left hx]

/-- `clampHalf x = 1 / 2` whenever `1 / 2 ≤ x`. -/
theorem clampHalf_eq_half {x : ℝ} (hx : 1 / 2 ≤ x) : clampHalf x = 1 / 2 := by
  rw [clampHalf_apply, min_eq_left hx, max_eq_right (by norm_num)]

/-- `clampHalf` acts as the identity on `[-1 / 2, 1 / 2]`. -/
theorem clampHalf_eq_self {x : ℝ} (hx₀ : -1 / 2 ≤ x) (hx₁ : x ≤ 1 / 2) : clampHalf x = x := by
  rw [clampHalf_apply, min_eq_right hx₁, max_eq_right hx₀]

private lemma abs_max_sub_max_le (c u v : ℝ) : |max c u - max c v| ≤ |u - v| := by
  have h : ∀ x y : ℝ, max c x - max c y ≤ |x - y| := fun x y ↦
    sub_le_iff_le_add.mpr (max_le
      ((le_max_left c y).trans (le_add_of_nonneg_left (abs_nonneg _)))
      (by linarith [le_max_right c y, le_abs_self (x - y)]))
  exact abs_sub_le_iff.mpr ⟨h u v, by rw [abs_sub_comm]; exact h v u⟩

private lemma abs_min_sub_min_le (c u v : ℝ) : |min c u - min c v| ≤ |u - v| := by
  have h : ∀ x y : ℝ, min c x - min c y ≤ |x - y| := fun x y ↦ by
    rw [sub_le_iff_le_add, add_comm |x - y|, min_add]
    exact le_min
      ((min_le_left c x).trans (le_add_of_nonneg_right (abs_nonneg _)))
      (by linarith [min_le_right c x, le_abs_self (x - y)])
  exact abs_sub_le_iff.mpr ⟨h u v, by rw [abs_sub_comm]; exact h v u⟩

/-- Clamping onto `[-1 / 2, 1 / 2]` is `1`-Lipschitz. -/
theorem abs_clampHalf_sub_le (a b : ℝ) : |clampHalf a - clampHalf b| ≤ |a - b| := by
  rw [clampHalf_apply, clampHalf_apply]
  exact (abs_max_sub_max_le _ _ _).trans (abs_min_sub_min_le _ _ _)

/-- Coordinatewise clamping map `clampHalfVec : (Fin d → ℝ) → (Fin d → ℝ)` onto
`[-1 / 2, 1 / 2]^d`. -/
noncomputable def clampHalfVec {d : ℕ} (y : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ clampHalf (y i)

/-- Unfolding identity for `clampHalfVec`. -/
theorem clampHalfVec_def {d : ℕ} (y : Fin d → ℝ) :
    clampHalfVec y = fun i ↦ clampHalf (y i) := (rfl)

/-- Coordinatewise evaluation of `clampHalfVec`. -/
@[simp, grind =]
theorem clampHalfVec_apply {d : ℕ} (y : Fin d → ℝ) (i : Fin d) :
    clampHalfVec y i = clampHalf (y i) := (rfl)

/-- `clampHalfVec y` always belongs to `centeredCube d`. -/
theorem clampHalfVec_mem_centeredCube {d : ℕ} (y : Fin d → ℝ) :
    clampHalfVec y ∈ centeredCube d :=
  mem_centeredCube_iff.mpr fun i ↦ clampHalf_mem (y i)

/-- `clampHalfVec` is `1`-Lipschitz in the `ℓ_∞` metric on `Fin d → ℝ`. -/
theorem dist_clampHalfVec_le {d : ℕ} (y p : Fin d → ℝ) :
    dist (clampHalfVec y) (clampHalfVec p) ≤ dist y p := by
  rw [dist_pi_le_iff dist_nonneg]
  intro i
  rw [Real.dist_eq, clampHalfVec_apply, clampHalfVec_apply]
  exact (abs_clampHalf_sub_le (y i) (p i)).trans
    (by simpa [Real.dist_eq] using dist_le_pi_dist y p i)

/-- `clampHalfVec` acts as the identity on `centeredCube d`. -/
theorem clampHalfVec_eq_self {d : ℕ} {x : Fin d → ℝ} (hx : x ∈ centeredCube d) :
    clampHalfVec x = x := by
  ext i
  have hxi := mem_centeredCube_iff.mp hx i
  exact clampHalf_eq_self hxi.1 hxi.2

/-- The extended cube `[-1 / 2 - ε, 1 / 2 + ε]^d` in `Fin d → ℝ`. -/
noncomputable def extendedCube (d : ℕ) (ε : ℝ) : Set (Fin d → ℝ) :=
  Set.Icc (fun _ ↦ (-1 / 2 - ε : ℝ)) (fun _ ↦ (1 / 2 + ε : ℝ))

/-- Unfolding identity for `extendedCube`. -/
theorem extendedCube_def (d : ℕ) (ε : ℝ) :
    extendedCube d ε = Set.Icc (fun _ ↦ (-1 / 2 - ε : ℝ)) (fun _ ↦ (1 / 2 + ε : ℝ)) := (rfl)

/-- Coordinatewise characterization of membership in `extendedCube d ε`. -/
@[simp, grind =]
theorem mem_extendedCube_iff {d : ℕ} {ε : ℝ} {y : Fin d → ℝ} :
    y ∈ extendedCube d ε ↔ ∀ i : Fin d, -1 / 2 - ε ≤ y i ∧ y i ≤ 1 / 2 + ε := by
  rw [extendedCube_def, Set.mem_Icc, Pi.le_def, Pi.le_def]
  exact ⟨fun h i ↦ ⟨h.1 i, h.2 i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩

/-- Product-box presentation of `extendedCube d ε`. -/
theorem extendedCube_eq_pi_Icc (d : ℕ) (ε : ℝ) :
    extendedCube d ε = Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-1 / 2 - ε) (1 / 2 + ε) := by
  ext y
  simp only [mem_extendedCube_iff, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]

/-- For `0 ≤ ε`, `centeredCube d` is contained in `extendedCube d ε`. -/
theorem centeredCube_subset_extendedCube {d : ℕ} {ε : ℝ} (hε : 0 ≤ ε) :
    centeredCube d ⊆ extendedCube d ε := by
  intro y hy
  refine mem_extendedCube_iff.mpr fun i ↦ ?_
  have hyi := mem_centeredCube_iff.mp hy i
  exact ⟨by linarith, by linarith⟩

/-- `extendedCube d ε` is measurable. -/
theorem measurableSet_extendedCube (d : ℕ) (ε : ℝ) : MeasurableSet (extendedCube d ε) := by
  rw [extendedCube_def]
  exact measurableSet_Icc

/-- Alias for `measurableSet_extendedCube`. -/
theorem isMeasurableSet_extendedCube (d : ℕ) (ε : ℝ) : MeasurableSet (extendedCube d ε) :=
  measurableSet_extendedCube d ε

/-- For `0 ≤ ε`, the Lebesgue measure of `extendedCube d ε` is
`ENNReal.ofReal ((1 + 2 * ε) ^ d)`. -/
theorem volume_extendedCube {d : ℕ} {ε : ℝ} (hε : 0 ≤ ε) :
    volume (extendedCube d ε) = ENNReal.ofReal ((1 + 2 * ε) ^ d) := by
  rw [extendedCube_def, Real.volume_Icc_pi]
  have hsub : (1 / 2 + ε) - (-1 / 2 - ε) = 1 + 2 * ε := by ring
  simp only [hsub, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (ENNReal.ofReal_pow (by linarith) d).symm

end ClampingExtension

section ProofSubclaims

/-- Extended coloring `extendedCube d ε → C'` defined by `γ y = χ (clampHalfVec y)`. -/
noncomputable def extendedColoring {d : ℕ} {C' : Type*} (χ : centeredCube d → C')
    (ε : ℝ) : extendedCube d ε → C' :=
  fun y ↦ χ ⟨clampHalfVec y.1, clampHalfVec_mem_centeredCube y.1⟩

/-- Unfolding identity for `extendedColoring`. -/
theorem extendedColoring_def {d : ℕ} {C' : Type*} (χ : centeredCube d → C') (ε : ℝ) :
    extendedColoring χ ε = fun y ↦ χ ⟨clampHalfVec y.1, clampHalfVec_mem_centeredCube y.1⟩ :=
  (rfl)

/-- Pointwise evaluation of `extendedColoring`. -/
@[simp, grind =]
theorem extendedColoring_apply {d : ℕ} {C' : Type*} (χ : centeredCube d → C') (ε : ℝ)
    (y : extendedCube d ε) :
    extendedColoring χ ε y = χ ⟨clampHalfVec y.1, clampHalfVec_mem_centeredCube y.1⟩ :=
  (rfl)

private lemma mem_extendedColoring_preimage_iff {d : ℕ} {C' : Type*} (χ : centeredCube d → C')
    (ε : ℝ) (c : C') (y : Fin d → ℝ) :
    y ∈ Subtype.val '' ((extendedColoring χ ε) ⁻¹' {c}) ↔
      y ∈ extendedCube d ε ∧ χ ⟨clampHalfVec y, clampHalfVec_mem_centeredCube y⟩ = c := by
  simp only [Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff, extendedColoring_apply,
    Subtype.exists, exists_and_right, exists_eq_right]
  exact ⟨fun ⟨h, h'⟩ ↦ ⟨h, h'⟩, fun ⟨h, h'⟩ ↦ ⟨h, h'⟩⟩

private lemma mem_centeredColor_preimage_iff {d : ℕ} {C' : Type*} (χ : centeredCube d → C')
    (c : C') (x : Fin d → ℝ) :
    x ∈ Subtype.val '' (χ ⁻¹' {c}) ↔ ∃ hx : x ∈ centeredCube d, χ ⟨x, hx⟩ = c := by
  simp only [Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff, Subtype.exists,
    exists_and_right, exists_eq_right]

private lemma clampHalfVec_mem_of_mem_extended {d : ℕ} {C' : Type*} {χ : centeredCube d → C'}
    {ε : ℝ} {c : C'} {y : Fin d → ℝ}
    (hy : y ∈ Subtype.val '' ((extendedColoring χ ε) ⁻¹' {c})) :
    clampHalfVec y ∈ Subtype.val '' (χ ⁻¹' {c}) := by
  obtain ⟨_, hcy⟩ := (mem_extendedColoring_preimage_iff χ ε c y).mp hy
  exact (mem_centeredColor_preimage_iff χ c _).mpr ⟨clampHalfVec_mem_centeredCube y, hcy⟩

private lemma centered_ne_of_coord_extremal {d : ℕ} {C' : Type*} {χ : centeredCube d → C'}
    (hχ : IsSLKKMColoring (unitCube d)
      (fun x ↦ χ ⟨unitToCentered x.1, mem_centeredCube_unitToCentered_iff.mpr x.2⟩))
    {y₀ y₁ : centeredCube d} {i : Fin d} (h0 : y₀.1 i = -1 / 2) (h1 : y₁.1 i = 1 / 2) :
    χ y₀ ≠ χ y₁ := by
  let x₀ : unitCube d := ⟨centeredToUnit y₀.1, mem_unitCube_centeredToUnit_iff.mpr y₀.2⟩
  let x₁ : unitCube d := ⟨centeredToUnit y₁.1, mem_unitCube_centeredToUnit_iff.mpr y₁.2⟩
  have hx₀ : x₀.1 i = 0 := by
    change centeredToUnit y₀.1 i = 0
    rw [centeredToUnit_apply, h0]
    ring
  have hx₁ : x₁.1 i = 1 := by
    change centeredToUnit y₁.1 i = 1
    rw [centeredToUnit_apply, h1]
    ring
  have hne := hχ.ne_of_coord_zero_one x₀.2 x₁.2 hx₀ hx₁
  have h₀_eq : (⟨unitToCentered x₀.1, mem_centeredCube_unitToCentered_iff.mpr x₀.2⟩ :
      centeredCube d) = y₀ := Subtype.ext (unitToCentered_centeredToUnit y₀.1)
  have h₁_eq : (⟨unitToCentered x₁.1, mem_centeredCube_unitToCentered_iff.mpr x₁.2⟩ :
      centeredCube d) = y₁ := Subtype.ext (unitToCentered_centeredToUnit y₁.1)
  simpa only [h₀_eq, h₁_eq] using hne

private lemma smul_Ioc_mem_pos {a b t : ℝ} :
    t ∈ (1 : ℝ) • Set.Ioc a b ↔ a < t ∧ t ≤ b := by
  rw [one_smul, Set.mem_Ioc]

private lemma smul_Ioc_mem_neg {a b t : ℝ} :
    t ∈ (-1 : ℝ) • Set.Ioc a b ↔ -b ≤ t ∧ t < -a := by
  rw [Set.mem_smul_set]
  constructor
  · rintro ⟨u, ⟨hau, hub⟩, rfl⟩
    simp only [smul_eq_mul, neg_one_mul]
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨htb, hta⟩
    refine ⟨-t, ⟨by linarith, by linarith⟩, by simp⟩

/-- **Coordinate-avoidance subclaim (`kkm-lebesgue-variant-subclaim-1`)**: for each color `c`,
every coordinate projection of the extended color class `Y_c` avoids either `-1 / 2` or `1 / 2`,
so `Y_c` lies in a product box `∏ i, v i • (-1 / 2, 1 / 2 + ε]` for some orientation
`v ∈ {-1, 1}^d`. -/
theorem kkm_lebesgue_subclaim_1 {d : ℕ} {C' : Type*} {χ : centeredCube d → C'}
    (hχ : IsSLKKMColoring (unitCube d)
      (fun x ↦ χ ⟨unitToCentered x.1, mem_centeredCube_unitToCentered_iff.mpr x.2⟩))
    (ε : ℝ) (c : C') :
    ∃ v : Fin d → ℝ, (∀ i, v i = -1 ∨ v i = 1) ∧
      Subtype.val '' ((extendedColoring χ ε) ⁻¹' {c}) ⊆
        Set.pi Set.univ fun i ↦ v i • Set.Ioc (-1 / 2 : ℝ) (1 / 2 + ε) := by
  classical
  let Y := Subtype.val '' ((extendedColoring χ ε) ⁻¹' {c})
  have hcoord : ∀ i : Fin d,
      (∀ y ∈ Y, -1 / 2 < y i) ∨ (∀ y ∈ Y, y i < 1 / 2) := by
    intro i
    by_contra h
    push Not at h
    rcases h with ⟨⟨y₀, hy₀, hy₀_le⟩, ⟨y₁, hy₁, hy₁_ge⟩⟩
    obtain ⟨_, hc₀⟩ := (mem_extendedColoring_preimage_iff χ ε c y₀).mp hy₀
    obtain ⟨_, hc₁⟩ := (mem_extendedColoring_preimage_iff χ ε c y₁).mp hy₁
    have h0 : clampHalfVec y₀ i = -1 / 2 := by
      rw [clampHalfVec_apply]
      exact clampHalf_eq_neg_half hy₀_le
    have h1 : clampHalfVec y₁ i = 1 / 2 := by
      rw [clampHalfVec_apply]
      exact clampHalf_eq_half hy₁_ge
    exact centered_ne_of_coord_extremal hχ h0 h1 (hc₀.trans hc₁.symm)
  let v : Fin d → ℝ := fun i ↦ if ∀ y ∈ Y, -1 / 2 < y i then 1 else -1
  refine ⟨v, fun i ↦ ?_, fun y hy i _ ↦ ?_⟩
  · dsimp only [v]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  · obtain ⟨hy_ext, _⟩ := (mem_extendedColoring_preimage_iff χ ε c y).mp hy
    have hyi := (mem_extendedCube_iff.mp hy_ext) i
    dsimp only [v]
    split_ifs with hgt
    · rw [smul_Ioc_mem_pos]
      exact ⟨hgt y hy, hyi.2⟩
    · have hlt : y i < 1 / 2 := (hcoord i).resolve_left hgt y hy
      rw [smul_Ioc_mem_neg]
      exact ⟨by linarith, by linarith⟩

/-- **Extended-cube containment subclaim (`subclaim-2`)**: for each color `c`, there exists an
orientation `v ∈ {-1, 1}^d` such that `Y_c + orthantBall v ε ⊆ extendedCube d ε`. -/
theorem kkm_lebesgue_subclaim_2 {d : ℕ} {C' : Type*} {χ : centeredCube d → C'}
    (hχ : IsSLKKMColoring (unitCube d)
      (fun x ↦ χ ⟨unitToCentered x.1, mem_centeredCube_unitToCentered_iff.mpr x.2⟩))
    {ε : ℝ} (hε : 0 < ε) (c : C') :
    ∃ v : Fin d → ℝ, (∀ i, v i = -1 ∨ v i = 1) ∧
      Subtype.val '' ((extendedColoring χ ε) ⁻¹' {c}) + orthantBall v ε ⊆ extendedCube d ε := by
  obtain ⟨v, hv, hsub⟩ := kkm_lebesgue_subclaim_1 hχ ε c
  refine ⟨v, hv, ?_⟩
  rintro z ⟨y, hy, b, hb, rfl⟩
  refine mem_extendedCube_iff.mpr fun i ↦ ?_
  have hyi : y i ∈ v i • Set.Ioc (-1 / 2 : ℝ) (1 / 2 + ε) := hsub hy i trivial
  have hbi := (mem_orthantBall_iff hv hε b).mp hb i
  change -1 / 2 - ε ≤ y i + b i ∧ y i + b i ≤ 1 / 2 + ε
  rcases hv i with hvi | hvi
  · rw [hvi] at hyi
    rw [smul_Ioc_mem_neg] at hyi
    have hb_mem := hbi.2 hvi
    rw [Set.mem_Ioo] at hb_mem
    exact ⟨by linarith, by linarith⟩
  · rw [hvi] at hyi
    rw [smul_Ioc_mem_pos] at hyi
    have hb_mem := hbi.1 hvi
    rw [Set.mem_Ioo] at hb_mem
    exact ⟨by linarith, by linarith⟩

/-- **Measure-growth subclaim (`subclaim-3`)**: for `1 ≤ d`, `0 < ε`, any color `c`, and any
orientation `v`, `Y_c + orthantBall v ε` is open (hence measurable) and has Lebesgue measure at
least `volume Y_c * ENNReal.ofReal ((1 + ε / (1 + ε)) ^ d)`. -/
theorem kkm_lebesgue_subclaim_3 {d : ℕ} (hd : 1 ≤ d) {C' : Type*} {χ : centeredCube d → C'}
    (hχ : IsSLKKMColoring (unitCube d)
      (fun x ↦ χ ⟨unitToCentered x.1, mem_centeredCube_unitToCentered_iff.mpr x.2⟩))
    {ε : ℝ} (hε : 0 < ε) (c : C') (v : Fin d → ℝ) :
    IsOpen (Subtype.val '' ((extendedColoring χ ε) ⁻¹' {c}) + orthantBall v ε) ∧
      volume (Subtype.val '' ((extendedColoring χ ε) ⁻¹' {c})) *
          ENNReal.ofReal ((1 + ε / (1 + ε)) ^ d) ≤
        volume (Subtype.val '' ((extendedColoring χ ε) ⁻¹' {c}) + orthantBall v ε) := by
  let Y := Subtype.val '' ((extendedColoring χ ε) ⁻¹' {c})
  refine ⟨isOpen_add_orthantBall Y v ε, ?_⟩
  by_cases hY : Y.Nonempty
  · obtain ⟨v', hv', hsub⟩ := kkm_lebesgue_subclaim_1 hχ ε c
    let a : Fin d → ℝ := fun i ↦ if v' i = 1 then -1 / 2 else -1 / 2 - ε
    let b : Fin d → ℝ := fun i ↦ if v' i = 1 then 1 / 2 + ε else 1 / 2
    have hY_sub : Y ⊆ Set.Icc a b := by
      intro y hy
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · have hyi : y i ∈ v' i • Set.Ioc (-1 / 2 : ℝ) (1 / 2 + ε) := hsub hy i trivial
        rcases hv' i with hvi | hvi
        · have hne : v' i ≠ 1 := by rw [hvi]; norm_num
          rw [hvi, smul_Ioc_mem_neg] at hyi
          dsimp only [a]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
          linarith
        · rw [hvi, smul_Ioc_mem_pos] at hyi
          dsimp only [a]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hvi h]
          exact hyi.1.le
      · have hyi : y i ∈ v' i • Set.Ioc (-1 / 2 : ℝ) (1 / 2 + ε) := hsub hy i trivial
        rcases hv' i with hvi | hvi
        · have hne : v' i ≠ 1 := by rw [hvi]; norm_num
          rw [hvi, smul_Ioc_mem_neg] at hyi
          dsimp only [b]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
          linarith
        · rw [hvi, smul_Ioc_mem_pos] at hyi
          dsimp only [b]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hvi h]
          exact hyi.2
    have hvol_ab : volume (Set.Icc a b) = ENNReal.ofReal ((1 + ε) ^ d) := by
      rw [Real.volume_Icc_pi]
      have hdiff : ∀ i : Fin d, b i - a i = 1 + ε := by
        intro i
        dsimp only [a, b]
        split_ifs <;> ring
      simp only [hdiff, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact (ENNReal.ofReal_pow (by linarith) d).symm
    have hvol_le : volume Y ≤ ENNReal.ofReal ((1 + ε) ^ d) :=
      (measure_mono hY_sub).trans hvol_ab.le
    have hpow_eq : ENNReal.ofReal ((1 + ε / (1 + ε)) ^ d) =
        (ENNReal.ofReal (1 + ε / (1 + ε))) ^ d :=
      ENNReal.ofReal_pow (by positivity) d
    calc
      volume Y * ENNReal.ofReal ((1 + ε / (1 + ε)) ^ d)
        = volume Y * (ENNReal.ofReal (1 + ε / (1 + ε))) ^ d := by rw [hpow_eq]
      _ ≤ (volume Y ^ ((d : ℝ)⁻¹) + ENNReal.ofReal ε) ^ d :=
          ennreal_mul_one_add_div_pow_le hd (by linarith) hvol_le hε.le
      _ ≤ volume (Y + orthantBall v ε) := volume_add_orthantBall_ge hd hY v hε
  · have hY_eq : Y = ∅ := Set.not_nonempty_iff_eq_empty.mp hY
    change volume Y * ENNReal.ofReal ((1 + ε / (1 + ε)) ^ d) ≤ volume (Y + orthantBall v ε)
    rw [hY_eq, measure_empty, zero_mul]
    exact zero_le

/-- **Clamping-ball pullback subclaim (`kkm-lebesgue-variant-subclaim-4`)**: if the open `ℓ_∞`
`ε`-ball at `p` meets the extended color class `Y_c`, then the open `ℓ_∞` `ε`-ball at
`clampHalfVec p` meets the original centered color class `X_c`. -/
theorem kkm_lebesgue_subclaim_4 {d : ℕ} {C' : Type*} {χ : centeredCube d → C'}
    {ε : ℝ} (p : Fin d → ℝ) (c : C')
    (hp : (Metric.ball p ε ∩ Subtype.val '' ((extendedColoring χ ε) ⁻¹' {c})).Nonempty) :
    (Metric.ball (clampHalfVec p) ε ∩ Subtype.val '' (χ ⁻¹' {c})).Nonempty := by
  obtain ⟨y, hy_ball, hy_Y⟩ := hp
  refine ⟨clampHalfVec y, ?_, clampHalfVec_mem_of_mem_extended hy_Y⟩
  rw [Metric.mem_ball] at hy_ball ⊢
  exact (dist_clampHalfVec_le y p).trans_lt hy_ball

end ProofSubclaims

section MainTheorem

private lemma one_add_two_thirds_mul_le {d : ℕ} {ε : ℝ} (hε : 0 < ε) (hε_half : ε ≤ 1 / 2) :
    (1 + 2 / 3 * ε) ^ d ≤ (1 + ε / (1 + ε)) ^ d := by
  have hdiv : 2 / 3 * ε ≤ ε / (1 + ε) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have hbase : 1 + 2 / 3 * ε ≤ 1 + ε / (1 + ε) := by linarith
  exact pow_le_pow_left₀ (by positivity) hbase d

private lemma neighborhood_kkm_lebesgue_finite {d : ℕ} (hd : 1 ≤ d) {C : Type*}
    {χ : unitCube d → C} (hχ : IsSLKKMColoring (unitCube d) χ) (hfin : (Set.range χ).Finite)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p ∈ unitCube d,
      (Nat.ceil ((1 + ε / (1 + ε)) ^ d) : ℕ∞) ≤ (openBallColors χ p ε).encard := by
  classical
  let C' := Set.range χ
  have : Finite C' := hfin.to_subtype
  have : Fintype C' := Fintype.ofFinite C'
  let χc : centeredCube d → C' := fun y ↦
    Set.rangeFactorization χ ⟨centeredToUnit y.1, mem_unitCube_centeredToUnit_iff.mpr y.2⟩
  have hχc : IsSLKKMColoring (unitCube d)
      (fun x ↦ χc ⟨unitToCentered x.1, mem_centeredCube_unitToCentered_iff.mpr x.2⟩) := by
    have h_eq : (fun x : unitCube d ↦
        χc ⟨unitToCentered x.1, mem_centeredCube_unitToCentered_iff.mpr x.2⟩) =
        Set.rangeFactorization χ := by
      funext x
      apply Subtype.ext
      change χ ⟨centeredToUnit (unitToCentered x.1), _⟩ = χ x
      congr 1
      exact Subtype.ext (centeredToUnit_unitToCentered x.1)
    rw [h_eq]
    exact hχ.rangeRestrict
  let Y : C' → Set (Fin d → ℝ) := fun c ↦ Subtype.val '' ((extendedColoring χc ε) ⁻¹' {c})
  have hsub2 : ∀ c : C', ∃ v : Fin d → ℝ,
      (∀ i, v i = -1 ∨ v i = 1) ∧ Y c + orthantBall v ε ⊆ extendedCube d ε :=
    fun c ↦ kkm_lebesgue_subclaim_2 hχc hε c
  let v : C' → (Fin d → ℝ) := fun c ↦ Classical.choose (hsub2 c)
  have hv_sign : ∀ c : C', ∀ i, v c i = -1 ∨ v c i = 1 :=
    fun c ↦ (Classical.choose_spec (hsub2 c)).1
  have hv_sub : ∀ c : C', Y c + orthantBall (v c) ε ⊆ extendedCube d ε :=
    fun c ↦ (Classical.choose_spec (hsub2 c)).2
  let A : C' → Set (Fin d → ℝ) := fun c ↦ Y c + orthantBall (v c) ε
  have hAm : ∀ c : C', MeasurableSet (A c) :=
    fun c ↦ (kkm_lebesgue_subclaim_3 hd hχc hε c (v c)).1.measurableSet
  have hS : MeasurableSet (extendedCube d ε) := measurableSet_extendedCube d ε
  have hS_vol : volume (extendedCube d ε) = ENNReal.ofReal ((1 + 2 * ε) ^ d) :=
    volume_extendedCube hε.le
  have hS_pos : 0 < volume (extendedCube d ε) := by
    rw [hS_vol]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  have hS_lt : volume (extendedCube d ε) < ⊤ := by
    rw [hS_vol]
    exact ENNReal.ofReal_lt_top
  have hsum_lt : ∑' c : C', volume (A c) < ⊤ := by
    rw [tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun c _ ↦ (measure_mono (hv_sub c)).trans_lt hS_lt
  obtain ⟨q, -, hq_card⟩ := continuous_multi_pigeonhole_encard hS hS_pos hS_lt hAm hv_sub hsum_lt
  let K : ℝ≥0∞ := ENNReal.ofReal ((1 + ε / (1 + ε)) ^ d)
  have hY_union : extendedCube d ε ⊆ ⋃ c : C', Y c := by
    intro y hy
    refine Set.mem_iUnion.mpr ⟨extendedColoring χc ε ⟨y, hy⟩, ?_⟩
    exact (mem_extendedColoring_preimage_iff χc ε _ y).mpr ⟨hy, rfl⟩
  have hvol_le_sumY : volume (extendedCube d ε) ≤ ∑' c : C', volume (Y c) :=
    (measure_mono hY_union).trans (measure_iUnion_le Y)
  have hvol_mul_le : volume (extendedCube d ε) * K ≤ ∑' c : C', volume (A c) := by
    calc
      volume (extendedCube d ε) * K ≤ (∑' c : C', volume (Y c)) * K :=
          mul_le_mul_of_nonneg_right hvol_le_sumY zero_le
      _ = ∑' c : C', volume (Y c) * K := ENNReal.tsum_mul_right.symm
      _ ≤ ∑' c : C', volume (A c) :=
          tsum_le_tsum fun c ↦ (kkm_lebesgue_subclaim_3 hd hχc hε c (v c)).2
  have h_toReal_le : (volume (extendedCube d ε) * K).toReal ≤ (∑' c : C', volume (A c)).toReal :=
    ENNReal.toReal_mono hsum_lt.ne hvol_mul_le
  rw [ENNReal.toReal_mul] at h_toReal_le
  have hS_real_pos : 0 < (volume (extendedCube d ε)).toReal :=
    ENNReal.toReal_pos hS_pos.ne' hS_lt.ne
  have hK_real : K.toReal = (1 + ε / (1 + ε)) ^ d :=
    ENNReal.toReal_ofReal (by positivity)
  have hdiv_le : (1 + ε / (1 + ε)) ^ d ≤
      (∑' c : C', volume (A c)).toReal / (volume (extendedCube d ε)).toReal := by
    rw [← hK_real, le_div_iff₀ hS_real_pos]
    linarith
  have hceil_le : (Nat.ceil ((1 + ε / (1 + ε)) ^ d) : ℕ∞) ≤
      (Nat.ceil ((∑' c : C', volume (A c)).toReal /
        (volume (extendedCube d ε)).toReal) : ℕ∞) :=
    Nat.cast_le.mpr (Nat.ceil_mono hdiv_le)
  let yp := clampHalfVec q
  let p := centeredToUnit yp
  have hyp_mem : yp ∈ centeredCube d := clampHalfVec_mem_centeredCube q
  have hp_mem : p ∈ unitCube d := mem_unitCube_centeredToUnit_iff.mpr hyp_mem
  refine ⟨p, hp_mem, hceil_le.trans (hq_card.trans ?_)⟩
  refine Set.encard_le_encard_of_injOn (f := Subtype.val) ?_ Subtype.val_injective.injOn
  intro c hcA
  have hq_ballY : q ∈ Y c + Metric.ball (0 : Fin d → ℝ) ε :=
    Set.add_subset_add_left (orthantBall_subset_ball (hv_sign c) hε) hcA
  have hne_Y : (Metric.ball q ε ∩ Y c).Nonempty :=
    (ball_inter_nonempty_iff_mem_add (Y c) q ε).mpr hq_ballY
  obtain ⟨z, hz_ball, hz_X⟩ := kkm_lebesgue_subclaim_4 q c hne_Y
  obtain ⟨hz_cube, hzc⟩ := (mem_centeredColor_preimage_iff χc c z).mp hz_X
  refine (mem_openBallColors_iff χ p ε c.1).mpr
    ⟨⟨centeredToUnit z, mem_unitCube_centeredToUnit_iff.mpr hz_cube⟩, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_centeredToUnit]
    exact Metric.mem_ball.mp hz_ball
  · have hval := congrArg Subtype.val hzc
    simpa only [χc, Set.rangeFactorization_coe] using hval

/-- **Neighborhood KKM-Lebesgue Theorem (`kkm-lebesgue-variant`)**: for any SLKKM coloring
`χ : unitCube d → C` and any `ε > 0`, there exists `p ∈ unitCube d` whose open `ℓ_∞` `ε`-ball
intersects at least `⌈(1 + ε / (1 + ε)) ^ d⌉₊` distinct colors. -/
theorem neighborhood_kkm_lebesgue_theorem {d : ℕ} {C : Type*} {χ : unitCube d → C}
    (hχ : IsSLKKMColoring (unitCube d) χ) {ε : ℝ} (hε : 0 < ε) :
    ∃ p ∈ unitCube d,
      (Nat.ceil ((1 + ε / (1 + ε)) ^ d) : ℕ∞) ≤ (openBallColors χ p ε).encard := by
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨0, zero_mem_unitCube 0, ?_⟩
    have hmem : χ ⟨0, zero_mem_unitCube 0⟩ ∈ openBallColors χ 0 ε :=
      (mem_openBallColors_iff χ 0 ε _).mpr
        ⟨⟨0, zero_mem_unitCube 0⟩, Metric.mem_ball_self hε, rfl⟩
    have hpos : (1 : ℕ∞) ≤ (openBallColors χ 0 ε).encard :=
      Order.one_le_iff_pos.mpr (Set.encard_pos.mpr ⟨_, hmem⟩)
    simpa only [pow_zero, Nat.ceil_one, Nat.cast_one] using hpos
  · have hd : 1 ≤ d := Nat.pos_of_ne_zero hd0
    by_cases hfin : (Set.range χ).Finite
    · exact neighborhood_kkm_lebesgue_finite hd hχ hfin hε
    · obtain ⟨t, ht_cov⟩ :=
        (isCompact_unitCube d).elim_finite_subcover
          (fun p : unitCube d ↦ Metric.ball p.1 ε)
          (fun _ ↦ Metric.isOpen_ball)
          (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self hε⟩)
      have hrange_sub : Set.range χ ⊆ ⋃ p ∈ t, openBallColors χ p.1 ε := by
        rintro c ⟨x, rfl⟩
        obtain ⟨p, hp_mem, hx_ball⟩ := Set.mem_iUnion₂.mp (ht_cov x.2)
        exact Set.mem_iUnion₂.mpr ⟨p, hp_mem, (mem_openBallColors_iff χ p.1 ε (χ x)).mpr
          ⟨x, hx_ball, rfl⟩⟩
      have hex_inf : ∃ p ∈ t, (openBallColors χ p.1 ε).Infinite := by
        by_contra hall
        push Not at hall
        have hunion_fin : (⋃ p ∈ t, openBallColors χ p.1 ε).Finite :=
          t.finite_toSet.biUnion fun p hp ↦ hall p hp
        exact hfin (hunion_fin.subset hrange_sub)
      obtain ⟨p, -, hp_inf⟩ := hex_inf
      refine ⟨p.1, p.2, ?_⟩
      rw [hp_inf.encard_eq]
      exact le_top

/-- Finset-witness variant of `neighborhood_kkm_lebesgue_theorem`. -/
theorem neighborhood_kkm_lebesgue_theorem_finset {d : ℕ} {C : Type*} {χ : unitCube d → C}
    (hχ : IsSLKKMColoring (unitCube d) χ) {ε : ℝ} (hε : 0 < ε) :
    ∃ p ∈ unitCube d, ∃ s : Finset C,
      Nat.ceil ((1 + ε / (1 + ε)) ^ d) ≤ s.card ∧ ∀ c ∈ s, c ∈ openBallColors χ p ε := by
  obtain ⟨p, hp, hcard⟩ := neighborhood_kkm_lebesgue_theorem hχ hε
  obtain ⟨u, hu_sub, hu_card⟩ := Set.exists_subset_encard_eq hcard
  have hu_fin : u.Finite := Set.finite_of_encard_eq_coe hu_card
  refine ⟨p, hp, hu_fin.toFinset, ?_, fun c hc ↦ hu_sub ((hu_fin.mem_toFinset).mp hc)⟩
  have h_eq := hu_fin.encard_eq_coe_toFinset_card
  rw [hu_card] at h_eq
  exact (Nat.cast_injective h_eq).le

/-- Combined form of the **Neighborhood KKM-Lebesgue Theorem (`kkm-lebesgue-variant`)**, giving
both the general `1 + ε / (1 + ε)` bound and the `ε ≤ 1 / 2` specialization `1 + 2 / 3 * ε` at
the same point `p ∈ unitCube d`. -/
theorem neighborhood_kkm_lebesgue_full {d : ℕ} {C : Type*} {χ : unitCube d → C}
    (hχ : IsSLKKMColoring (unitCube d) χ) {ε : ℝ} (hε : 0 < ε) :
    ∃ p ∈ unitCube d,
      (Nat.ceil ((1 + ε / (1 + ε)) ^ d) : ℕ∞) ≤ (openBallColors χ p ε).encard ∧
        (ε ≤ 1 / 2 → (Nat.ceil ((1 + 2 / 3 * ε) ^ d) : ℕ∞) ≤ (openBallColors χ p ε).encard) := by
  obtain ⟨p, hp, hcard⟩ := neighborhood_kkm_lebesgue_theorem hχ hε
  refine ⟨p, hp, hcard, fun hε_half ↦ ?_⟩
  exact (Nat.cast_le.mpr (Nat.ceil_mono (one_add_two_thirds_mul_le hε hε_half))).trans hcard

/-- Specialization of `neighborhood_kkm_lebesgue_theorem` for `ε ≤ 1 / 2` with the cleaner
`1 + 2 / 3 * ε` base. -/
theorem neighborhood_kkm_lebesgue_theorem_half {d : ℕ} {C : Type*} {χ : unitCube d → C}
    (hχ : IsSLKKMColoring (unitCube d) χ) {ε : ℝ} (hε : 0 < ε) (hε_half : ε ≤ 1 / 2) :
    ∃ p ∈ unitCube d,
      (Nat.ceil ((1 + 2 / 3 * ε) ^ d) : ℕ∞) ≤ (openBallColors χ p ε).encard := by
  obtain ⟨p, hp, _, hhalf⟩ := neighborhood_kkm_lebesgue_full hχ hε
  exact ⟨p, hp, hhalf hε_half⟩

/-- Tight `2 ^ d` color lower bound for `1 / 2 < ε` achieved at the midpoint
`fun _ ↦ 1 / 2 ∈ unitCube d`. -/
theorem neighborhood_kkm_lebesgue_two_pow {d : ℕ} {C : Type*} {χ : unitCube d → C}
    (hχ : IsSLKKMColoring (unitCube d) χ) {ε : ℝ} (hε : 1 / 2 < ε) :
    let p : Fin d → ℝ := fun _ ↦ 1 / 2
    p ∈ unitCube d ∧ (2 ^ d : ℕ∞) ≤ (openBallColors χ p ε).encard := by
  let p : Fin d → ℝ := fun _ ↦ 1 / 2
  have hp_mem : p ∈ unitCube d := mem_unitCube_iff.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩
  refine ⟨hp_mem, ?_⟩
  let f : (Fin d → Bool) → C := fun v ↦ χ ⟨vertexVec v, vertexVec_mem_unitCube v⟩
  have hf_inj : Function.Injective f := by
    intro u v huv
    by_contra hne
    exact hχ.ne_of_onOppositeFaces (onOppositeFaces_vertexVec_of_ne hne) huv
  have hsub : Set.range f ⊆ openBallColors χ p ε := by
    rintro c ⟨v, rfl⟩
    refine (mem_openBallColors_iff χ p ε _).mpr ⟨⟨vertexVec v, vertexVec_mem_unitCube v⟩, ?_, rfl⟩
    rw [Metric.mem_ball, dist_pi_lt_iff (by linarith)]
    intro i
    change |vertexVec v i - 1 / 2| < ε
    rw [vertexVec_apply]
    cases v i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> norm_num <;> exact hε
  have henc : (Set.range f).encard = (2 ^ d : ℕ∞) := by
    rw [← Set.image_univ, hf_inj.encard_image, Set.encard_univ, ENat.card_eq_coe_natCard,
      Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_bool, Nat.card_eq_fintype_card,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  exact henc ▸ Set.encard_le_encard hsub

end MainTheorem

section Corollaries

/-- **Neighborhood Lebesgue Theorem (`corollary:neighborhood-lebesgue`)**: for any finite
Lebesgue cover `C : ι → Set (Fin d → ℝ)` and `ε > 0`, there exists `p ∈ unitCube d` whose open
`ℓ_∞` `ε`-ball intersects at least `⌈(1 + ε / (1 + ε)) ^ d⌉₊` sets in the cover. -/
theorem neighborhood_lebesgue_theorem {d : ℕ} {ι : Type*} [Finite ι]
    {C : ι → Set (Fin d → ℝ)} (hC : IsLebesgueCover C) {ε : ℝ} (hε : 0 < ε) :
    ∃ p ∈ unitCube d,
      (Nat.ceil ((1 + ε / (1 + ε)) ^ d) : ℕ∞) ≤
        {i : ι | (Metric.ball p ε ∩ C i).Nonempty}.encard := by
  classical
  let e : ι ≃ Fin (Nat.card ι) := Finite.equivFin ι
  rcases isLebesgueCover_iff.mp hC with ⟨_, hC_cov, hC_opp⟩
  let S : unitCube d → Finset (Fin (Nat.card ι)) := fun x ↦
    Finset.univ.filter fun n : Fin (Nat.card ι) ↦ x.1 ∈ C (e.symm n)
  have hS_ne : ∀ x : unitCube d, (S x).Nonempty := by
    intro x
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hC_cov x.2)
    exact ⟨e i, Finset.mem_filter.mpr ⟨Finset.mem_univ (e i), by simpa using hi⟩⟩
  let χ : unitCube d → Fin (Nat.card ι) := fun x ↦ (S x).min' (hS_ne x)
  have hχ_mem : ∀ x : unitCube d, x.1 ∈ C (e.symm (χ x)) := fun x ↦
    (Finset.mem_filter.mp (Finset.min'_mem (S x) (hS_ne x))).2
  have hχ : IsSLKKMColoring (unitCube d) χ := by
    refine isSLKKMColoring_iff.mpr fun x y hxy hEq ↦ ?_
    exact hC_opp (e.symm (χ x)) x.1 (hχ_mem x) y.1 (hEq ▸ hχ_mem y) hxy
  obtain ⟨p, hp, hcard⟩ := neighborhood_kkm_lebesgue_theorem hχ hε
  refine ⟨p, hp, hcard.trans ?_⟩
  refine Set.encard_le_encard_of_injOn (f := e.symm) ?_ e.symm.injective.injOn
  intro n hn
  obtain ⟨x, hx_ball, rfl⟩ := (mem_openBallColors_iff χ p ε n).mp hn
  exact ⟨x.1, hx_ball, hχ_mem x⟩

/-- Specialization of `neighborhood_lebesgue_theorem` for `ε ≤ 1 / 2`. -/
theorem neighborhood_lebesgue_theorem_half {d : ℕ} {ι : Type*} [Finite ι]
    {C : ι → Set (Fin d → ℝ)} (hC : IsLebesgueCover C) {ε : ℝ} (hε : 0 < ε)
    (hε_half : ε ≤ 1 / 2) :
    ∃ p ∈ unitCube d,
      (Nat.ceil ((1 + 2 / 3 * ε) ^ d) : ℕ∞) ≤
        {i : ι | (Metric.ball p ε ∩ C i).Nonempty}.encard := by
  obtain ⟨p, hp, hcard⟩ := neighborhood_lebesgue_theorem hC hε
  exact ⟨p, hp, (Nat.cast_le.mpr (Nat.ceil_mono (one_add_two_thirds_mul_le hε hε_half))).trans
    hcard⟩

/-- **Neighborhood KKM Theorem (`corollary:neighborhood-kkm`)**: for any cubical KKM cover
`C : (Fin d → Bool) → Set (Fin d → ℝ)` and `ε > 0`, there exists `p ∈ unitCube d` whose open
`ℓ_∞` `ε`-ball intersects at least `⌈(1 + ε / (1 + ε)) ^ d⌉₊` sets in the cover. -/
theorem neighborhood_kkm_theorem {d : ℕ} {C : (Fin d → Bool) → Set (Fin d → ℝ)}
    (hC : IsKKMCover C) {ε : ℝ} (hε : 0 < ε) :
    ∃ p ∈ unitCube d,
      (Nat.ceil ((1 + ε / (1 + ε)) ^ d) : ℕ∞) ≤
        {v : Fin d → Bool | (Metric.ball p ε ∩ C v).Nonempty}.encard := by
  classical
  rcases isKKMCover_iff.mp hC with ⟨_, hC_cov⟩
  let S : unitCube d → Finset (Lex (Fin d → Bool)) := fun x ↦
    (Finset.univ.filter fun v : Fin d → Bool ↦
      vertexVec v ∈ smallestFace x.1 ∧ x.1 ∈ C v).image toLex
  have hS_ne : ∀ x : unitCube d, (S x).Nonempty := by
    intro x
    have hx_sub := hC_cov (smallestFace x.1) (isCubeFace_smallestFace x.1)
    obtain ⟨v, hv_face, hxv⟩ := Set.mem_iUnion₂.mp (hx_sub (mem_smallestFace_self x.2))
    exact ⟨toLex v, Finset.mem_image_of_mem toLex (Finset.mem_filter.mpr
      ⟨Finset.mem_univ v, hv_face, hxv⟩)⟩
  let χ : unitCube d → (Fin d → Bool) := fun x ↦ ofLex ((S x).min' (hS_ne x))
  have hχ_prop : ∀ x : unitCube d, vertexVec (χ x) ∈ smallestFace x.1 ∧ x.1 ∈ C (χ x) := by
    intro x
    have hmem := Finset.min'_mem (S x) (hS_ne x)
    rcases Finset.mem_image.mp hmem with ⟨v, hv_filt, hv_eq⟩
    have hv_spec := (Finset.mem_filter.mp hv_filt).2
    have hveq : χ x = v := by
      dsimp only [χ]
      rw [← hv_eq, ofLex_toLex]
    exact hveq ▸ hv_spec
  have hχ : IsSLKKMColoring (unitCube d) χ := by
    refine isSLKKMColoring_iff.mpr fun x y hxy hEq ↦ ?_
    obtain ⟨F₀, F₁, hOpp, hxF₀, hyF₁⟩ := onOppositeFaces_iff_exists_oppositeFaces.mp hxy
    have hsub₀ : smallestFace x.1 ⊆ F₀ :=
      smallestFace_subset_of_mem (isCubeFace_of_oppositeFaces_left hOpp) hxF₀
    have hsub₁ : smallestFace y.1 ⊆ F₁ :=
      smallestFace_subset_of_mem (isCubeFace_of_oppositeFaces_right hOpp) hyF₁
    have hv₀ : vertexVec (χ x) ∈ F₀ := hsub₀ (hχ_prop x).1
    have hv₁ : vertexVec (χ x) ∈ F₁ := hEq ▸ hsub₁ (hχ_prop y).1
    exact Set.disjoint_left.mp (disjoint_of_oppositeFaces hOpp) hv₀ hv₁
  obtain ⟨p, hp, hcard⟩ := neighborhood_kkm_lebesgue_theorem hχ hε
  refine ⟨p, hp, hcard.trans (Set.encard_le_encard fun v hv ↦ ?_)⟩
  obtain ⟨x, hx_ball, rfl⟩ := (mem_openBallColors_iff χ p ε v).mp hv
  exact ⟨x.1, hx_ball, (hχ_prop x).2⟩

/-- Specialization of `neighborhood_kkm_theorem` for `ε ≤ 1 / 2`. -/
theorem neighborhood_kkm_theorem_half {d : ℕ} {C : (Fin d → Bool) → Set (Fin d → ℝ)}
    (hC : IsKKMCover C) {ε : ℝ} (hε : 0 < ε) (hε_half : ε ≤ 1 / 2) :
    ∃ p ∈ unitCube d,
      (Nat.ceil ((1 + 2 / 3 * ε) ^ d) : ℕ∞) ≤
        {v : Fin d → Bool | (Metric.ball p ε ∩ C v).Nonempty}.encard := by
  obtain ⟨p, hp, hcard⟩ := neighborhood_kkm_theorem hC hε
  exact ⟨p, hp, (Nat.cast_le.mpr (Nat.ceil_mono (one_add_two_thirds_mul_le hε hε_half))).trans
    hcard⟩

end Corollaries

section AsymptoticRemarks

/-- Limit `(1 + c / d) ^ d → Real.exp c` as `d → ∞`, witnessing the `O(1)` regime when
`ε ∈ O(1 / d)`. -/
theorem tendsto_one_add_div_pow_exp (c : ℝ) :
    Filter.Tendsto (fun d : ℕ ↦ (1 + c / (d : ℝ)) ^ d) Filter.atTop (nhds (Real.exp c)) :=
  Real.tendsto_one_add_div_pow_exp c

/-- For `0 ≤ x ≤ 1 / 3`, `x / 2 ≤ Real.log (1 + x)`. -/
theorem half_mul_le_log_one_add {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1 / 3) :
    x / 2 ≤ Real.log (1 + x) := by
  have h1 : x / 2 ≤ 2 * x / (x + 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  exact h1.trans (Real.le_log_one_add_of_nonneg hx₀)

/-- For `1 ≤ d`, `0 < ε ≤ 1 / 2`, and `k = (1 + 2 / 3 * ε) ^ d`, we have
`ε ≤ 3 * Real.log k / d`, showing super-polynomial growth when `ε ∈ ω(log d / d)`. -/
theorem eps_le_three_log_div_dim {d : ℕ} (hd : 1 ≤ d) {ε k : ℝ} (hε : 0 < ε)
    (hε_half : ε ≤ 1 / 2) (hk : k = (1 + 2 / 3 * ε) ^ d) :
    ε ≤ 3 * Real.log k / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hlog_bd : (2 / 3 * ε) / 2 ≤ Real.log (1 + 2 / 3 * ε) :=
    half_mul_le_log_one_add (by positivity) (by linarith)
  have hlog_k : Real.log k = (d : ℝ) * Real.log (1 + 2 / 3 * ε) := by
    rw [hk, Real.log_pow]
  rw [le_div_iff₀ hd_pos, hlog_k]
  nlinarith

end AsymptoticRemarks

end Papers.arxiv_2306_12593
