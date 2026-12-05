module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ofek Eliyahu, "On non-parallel cylinder
   packings", arXiv:2310.06943, https://arxiv.org/abs/2310.06943. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_06943.Defs
public import Papers.arxiv_2310_06943.DualDensity
public import Papers.arxiv_2310_06943.Section3Geometry

import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Basic.Countable.Defs
import Mathlib.Basic.Denumerable
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Upper Density Main Theorems and Kuperberg's Conjecture (`arXiv:2310.06943`)

This module formalizes the main upper-density results of Section 3 of Ofek Eliyahu,
*On non-parallel cylinder packings* (`arXiv:2310.06943`), under standard Lean axioms:

* **Theorem 3.3** (`result_two`): for any `1`-separated planar lattice `L` and any `ε > 0`, there
  exists a non-parallel cylinder packing whose axes intersect the `(x, y)`-plane in `L` and whose
  3D upper density is at least `latticeDensity L * (π / 4) * (1 - ε)`.
* **Disproof of literal Theorem 3.8** (`thm_3_8_literal_refuted`): without the `1`-separation
  hypothesis on `L`, the lattice `(1/2) ℤ²` satisfies `latticeDensity L * (π / 4) = π > 1`, so no
  cylinder packing can achieve upper density `latticeDensity L * (π / 4)`.
* **Repaired Theorem 3.8** (`thm_3_8_repaired`): for any `1`-separated planar lattice `L`, there
  exists a non-parallel packing of radius-`1/2` cylinders with axes perpendicular to `OA` and
  `(x, y)`-intersections in `⋃_{n ≥ 10} (1 / (1 - 1/n)) L` achieving exact 3D upper density
  `latticeDensity L * (π / 4)`.
* **Corollary 3.9** (`kuperberg_conjecture_upper_density`): applying `thm_3_8_repaired` to the
  unit hexagonal lattice produces a non-parallel cylinder packing of 3D upper density `π / √12`.

## Main declarations

* `Papers.arxiv_2310_06943.result_two`
* `Papers.arxiv_2310_06943.thm_3_8_literal_refuted`
* `Papers.arxiv_2310_06943.thm_3_8_repaired`
* `Papers.arxiv_2310_06943.kuperberg_conjecture_upper_density`
-/

public section

namespace Papers.arxiv_2310_06943

open MeasureTheory Metric Filter Real
open scoped Topology

/-! ### Section 1: Recursive Thinned Shells and Angular Bad-Set Decay -/

/-- Recursively thinned shell subsets `Ω'_k ⊆ Ω_k ∩ L`: empty for `k ≤ M₀`, and for `k > M₀`
keeping all `x ∈ Ω_k ∩ L` that satisfy `AngleCond y x` against every previously selected
`y ∈ Ω'_j` (`j < k`). -/
private def thinnedOmega (L : Submodule ℤ R2) (M₀ : ℕ) : ℕ → Set R2
  | k =>
    if k ≤ M₀ then ∅
    else {x ∈ omegaSet k ∩ (L : Set R2) | ∀ j < k, ∀ y ∈ thinnedOmega L M₀ j, AngleCond y x}
termination_by k => k

private lemma thinnedOmega_eq_empty_of_le (L : Submodule ℤ R2) {M₀ k : ℕ} (hk : k ≤ M₀) :
    thinnedOmega L M₀ k = ∅ := by
  conv_lhs => rw [thinnedOmega]
  simp [hk]

private lemma mem_thinnedOmega_of_gt (L : Submodule ℤ R2) {M₀ k : ℕ} (hk : M₀ < k) {x : R2} :
    x ∈ thinnedOmega L M₀ k ↔
      x ∈ omegaSet k ∧ x ∈ L ∧ ∀ j < k, ∀ y ∈ thinnedOmega L M₀ j, AngleCond y x := by
  conv_lhs => rw [thinnedOmega]
  simp only [not_le.mpr hk, ↓reduceIte, Set.mem_ofPred_eq, Set.mem_inter_iff, SetLike.mem_coe,
    and_assoc]

private lemma thinnedOmega_subset_omegaSet (L : Submodule ℤ R2) (M₀ k : ℕ) :
    thinnedOmega L M₀ k ⊆ omegaSet k := by
  intro x hx
  by_cases hk : k ≤ M₀
  · rw [thinnedOmega_eq_empty_of_le L hk] at hx; exact hx.elim
  · exact ((mem_thinnedOmega_of_gt L (Nat.lt_of_not_ge hk)).mp hx).1

private lemma thinnedOmega_subset_lattice (L : Submodule ℤ R2) (M₀ k : ℕ) :
    thinnedOmega L M₀ k ⊆ (L : Set R2) := by
  intro x hx
  by_cases hk : k ≤ M₀
  · rw [thinnedOmega_eq_empty_of_le L hk] at hx; exact hx.elim
  · exact ((mem_thinnedOmega_of_gt L (Nat.lt_of_not_ge hk)).mp hx).2.1

private lemma gt_of_mem_thinnedOmega {L : Submodule ℤ R2} {M₀ k : ℕ} {x : R2}
    (hx : x ∈ thinnedOmega L M₀ k) : M₀ < k := by
  by_contra hle
  rw [thinnedOmega_eq_empty_of_le L (not_lt.mp hle)] at hx
  exact hx

private lemma thinnedOmega_disjoint (L : Submodule ℤ R2) {M₀ : ℕ} (hM₀ : 1 ≤ M₀)
    {k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) :
    Disjoint (thinnedOmega L M₀ k₁) (thinnedOmega L M₀ k₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have hk₁ : 1 ≤ k₁ := by have := gt_of_mem_thinnedOmega hx₁; omega
  have hk₂ : 1 ≤ k₂ := by have := gt_of_mem_thinnedOmega hx₂; omega
  exact Set.disjoint_left.mp (omegaSet_disjoint hk₁ hk₂ hne)
    (thinnedOmega_subset_omegaSet L M₀ k₁ hx₁) (thinnedOmega_subset_omegaSet L M₀ k₂ hx₂)

private lemma finite_inter_lattice (L : Submodule ℤ R2) [DiscreteTopology L] [IsZLattice ℝ L]
    {S : Set R2} (hS : Bornology.IsBounded S) : (S ∩ (L : Set R2)).Finite := by
  have : Module.Free ℤ L := ZLattice.module_free ℝ L
  have : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  let b := (Module.Free.chooseBasis ℤ L).ofZLatticeBasis ℝ
  have hL : Submodule.span ℤ (Set.range b) = L :=
    (Module.Free.chooseBasis ℤ L).ofZLatticeBasis_span ℝ
  rw [← hL]
  exact ZSpan.setFinite_inter b hS

private lemma omegaSet_inter_lattice_finite (L : Submodule ℤ R2) [DiscreteTopology L]
    [IsZLattice ℝ L] (k : ℕ) : (omegaSet k ∩ (L : Set R2)).Finite := by
  refine (finite_inter_lattice L (Metric.isBounded_ball (x := (0 : R2))
    (r := (2 : ℝ) ^ (2 * seqA k) + 1))).subset ?_
  intro x ⟨hx, hxL⟩
  refine ⟨?_, hxL⟩
  rw [Metric.mem_ball, dist_zero_right]
  linarith [(mem_omegaSet_iff.mp hx).2]

private lemma thinnedOmega_finite (L : Submodule ℤ R2) [DiscreteTopology L] [IsZLattice ℝ L]
    (M₀ k : ℕ) : (thinnedOmega L M₀ k).Finite :=
  (omegaSet_inter_lattice_finite L k).subset fun _ hx =>
    ⟨thinnedOmega_subset_omegaSet L M₀ k hx, thinnedOmega_subset_lattice L M₀ k hx⟩

private lemma ncard_biUnion_finset_le {α β : Type*} (s : Finset α)
    (f : α → Set β) : (⋃ a ∈ s, f a).ncard ≤ ∑ a ∈ s, (f a).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (Set.ncard_union_le (f a) (⋃ x ∈ s, f x)).trans (Nat.add_le_add_left ih _)

private lemma cos_angle_eq_cos_polarAngle_sub {y x : R2} (hy : y ≠ 0) (hx : x ≠ 0) :
    Real.cos (InnerProductGeometry.angle y x) = Real.cos (polarAngle x - polarAngle y) := by
  rw [InnerProductGeometry.cos_angle, inner_R2]
  have hy0 : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have h0y := norm_mul_cos_polarAngle y
  have h1y := norm_mul_sin_polarAngle y
  have h0x := norm_mul_cos_polarAngle x
  have h1x := norm_mul_sin_polarAngle x
  rw [← h0y, ← h1y, ← h0x, ← h1x, Real.cos_sub]
  have hnum :
      ‖y‖ * Real.cos (polarAngle y) * (‖x‖ * Real.cos (polarAngle x)) +
          ‖y‖ * Real.sin (polarAngle y) * (‖x‖ * Real.sin (polarAngle x)) =
        (‖y‖ * ‖x‖) * (Real.cos (polarAngle x) * Real.cos (polarAngle y) +
          Real.sin (polarAngle x) * Real.sin (polarAngle y)) := by ring
  rw [hnum, mul_div_cancel_left₀ _ (mul_ne_zero hy0 hx0)]

/-- Clamped left endpoint of a length-`w` subinterval of `[0, 2π]` covering `[a, a + w] ∩ [0, 2π]`.
-/
private noncomputable def clampLeft (a w : ℝ) : ℝ :=
  max 0 (min a (2 * Real.pi - w))

private lemma clampLeft_spec {a w α : ℝ} (hw : w ≤ 2 * Real.pi)
    (hα0 : 0 ≤ α) (hα2 : α ≤ 2 * Real.pi) (ha1 : a ≤ α) (ha2 : α ≤ a + w) :
    0 ≤ clampLeft a w ∧ clampLeft a w + w ≤ 2 * Real.pi ∧
      clampLeft a w ≤ α ∧ α ≤ clampLeft a w + w := by
  refine ⟨le_max_left _ _, ?_, ?_, ?_⟩
  · simp only [clampLeft]
    rw [← le_sub_iff_add_le]
    exact max_le (by linarith) (min_le_right a (2 * Real.pi - w))
  · exact max_le hα0 (le_trans (min_le_left _ _) ha1)
  · simp only [clampLeft]
    rcases le_total a (2 * Real.pi - w) with hle | hge
    · have : a ≤ max 0 (min a (2 * Real.pi - w)) :=
        le_trans (by rw [min_eq_left hle]) (le_max_right _ _)
      linarith
    · have : 2 * Real.pi - w ≤ max 0 (min a (2 * Real.pi - w)) :=
        le_trans (by rw [min_eq_right hge]) (le_max_right _ _)
      linarith

private noncomputable def quarterShift (m : Fin 4) : ℝ :=
  match m with
  | 0 => -(3 * Real.pi / 2)
  | 1 => -(Real.pi / 2)
  | 2 => Real.pi / 2
  | 3 => 3 * Real.pi / 2

private lemma abs_cos_eq_abs_sin_sub_quarterShift (θ : ℝ) (m : Fin 4) :
    |Real.cos θ| = |Real.sin (θ - quarterShift m)| := by
  fin_cases m <;> simp only [quarterShift]
  · have h : θ = (θ - -(3 * Real.pi / 2)) + Real.pi / 2 - 2 * Real.pi := by ring
    conv_lhs => rw [h, Real.cos_sub_two_pi, Real.cos_add_pi_div_two]
    rw [abs_neg]
  · have h : θ = (θ - -(Real.pi / 2)) - Real.pi / 2 := by ring
    conv_lhs => rw [h, Real.cos_sub_pi_div_two]
  · have h : θ = (θ - Real.pi / 2) + Real.pi / 2 := by ring
    conv_lhs => rw [h, Real.cos_add_pi_div_two, abs_neg]
  · have h : θ = (θ - 3 * Real.pi / 2) - Real.pi / 2 + 2 * Real.pi := by ring
    conv_lhs => rw [h, Real.cos_add_two_pi, Real.cos_sub_pi_div_two]

private lemma exists_quarter_shift_mem_Icc {θ : ℝ}
    (hlo : -(2 * Real.pi) ≤ θ) (hhi : θ ≤ 2 * Real.pi) :
    ∃ m : Fin 4, |θ - quarterShift m| ≤ Real.pi / 2 := by
  by_cases h1 : θ ≤ -Real.pi
  · exact ⟨0, abs_le.mpr ⟨by simp only [quarterShift]; linarith,
      by simp only [quarterShift]; linarith⟩⟩
  · by_cases h2 : θ ≤ 0
    · exact ⟨1, abs_le.mpr ⟨by simp only [quarterShift]; linarith,
        by simp only [quarterShift]; linarith⟩⟩
    · by_cases h3 : θ ≤ Real.pi
      · exact ⟨2, abs_le.mpr ⟨by simp only [quarterShift]; linarith,
          by simp only [quarterShift]; linarith⟩⟩
      · exact ⟨3, abs_le.mpr ⟨by simp only [quarterShift]; linarith,
          by simp only [quarterShift]; linarith⟩⟩

private lemma exists_clamped_sector_of_abs_cos_lt {α β δ : ℝ}
    (hα0 : 0 ≤ α) (hα2 : α ≤ 2 * Real.pi) (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2 * Real.pi)
    (hδ_pos : 0 < δ) (h4δ : 4 * δ ≤ 2 * Real.pi) (hcos : |Real.cos (α - β)| < δ) :
    ∃ m : Fin 4,
      let L := clampLeft (β + quarterShift m - 2 * δ) (4 * δ)
      0 ≤ L ∧ L + 4 * δ ≤ 2 * Real.pi ∧ L ≤ α ∧ α ≤ L + 4 * δ := by
  obtain ⟨m, hm⟩ := exists_quarter_shift_mem_Icc (θ := α - β) (by linarith) (by linarith)
  set c : ℝ := quarterShift m
  set t : ℝ := (α - β) - c
  have ht_abs : |t| ≤ Real.pi / 2 := hm
  have hsin_eq : |Real.cos (α - β)| = |Real.sin t| :=
    abs_cos_eq_abs_sin_sub_quarterShift (α - β) m
  have hsin_ge : (2 / Real.pi) * |t| ≤ |Real.sin t| := by
    rcases le_total 0 t with hnn | hnp
    · rw [abs_of_nonneg hnn] at ht_abs ⊢
      have hpos : 0 ≤ Real.sin t :=
        Real.sin_nonneg_of_nonneg_of_le_pi hnn (by linarith [Real.pi_pos])
      rw [abs_of_nonneg hpos]
      exact Real.mul_le_sin hnn ht_abs
    · rw [abs_of_nonpos hnp] at ht_abs ⊢
      have hpos : 0 ≤ Real.sin (-t) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
      rw [← abs_neg (Real.sin t), ← Real.sin_neg, abs_of_nonneg hpos]
      exact Real.mul_le_sin (by linarith) ht_abs
  have ht_lt : |t| < 2 * δ := by
    have h1 : (2 / Real.pi) * |t| < δ := by linarith
    have h2 : |t| < (Real.pi / 2) * δ := by
      have hpi : 0 < Real.pi := Real.pi_pos
      have := mul_lt_mul_of_pos_left h1 (show 0 < Real.pi / 2 by positivity)
      have hsimp : Real.pi / 2 * (2 / Real.pi * |t|) = |t| := by field_simp [hpi.ne']
      linarith
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    nlinarith only [h2, hpi4, hδ_pos]
  have ha1 : β + c - 2 * δ ≤ α := by
    have := (abs_lt.mp ht_lt).1
    linarith
  have ha2 : α ≤ (β + c - 2 * δ) + 4 * δ := by
    have := (abs_lt.mp ht_lt).2
    linarith
  exact ⟨m, clampLeft_spec h4δ hα0 hα2 ha1 ha2⟩

private lemma rpow_neg_0975_le_inv_pow {k : ℕ} (hk : 2 ≤ k) {x : R2} (hx : x ∈ omegaSet k) :
    ‖x‖ ^ (-(0.975 : ℝ)) ≤ ((2 : ℝ) ^ (97 * seqA (k - 1)))⁻¹ := by
  set m : ℕ := seqA (k - 1)
  have ha_eq : seqA k = 100 * m := by
    have hk1 : 1 ≤ k - 1 := by omega
    have := seqA_succ hk1
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)] at this
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ seqA k := by positivity
  have hx_gt : (2 : ℝ) ^ seqA k < ‖x‖ := (mem_omegaSet_iff.mp hx).1
  have h1 : ‖x‖ ^ (-(0.975 : ℝ)) ≤ ((2 : ℝ) ^ seqA k) ^ (-(0.975 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hpow_pos hx_gt.le (by norm_num)
  have h2 : ((2 : ℝ) ^ seqA k) ^ (-(0.975 : ℝ)) =
      (2 : ℝ) ^ ((seqA k : ℝ) * (-(0.975 : ℝ))) := by
    rw [← Real.rpow_natCast (2 : ℝ) (seqA k), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hexp : (seqA k : ℝ) * (-(0.975 : ℝ)) ≤ -((97 * m : ℕ) : ℝ) := by
    rw [ha_eq]
    push_cast
    linarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]
  have h3 : (2 : ℝ) ^ ((seqA k : ℝ) * (-(0.975 : ℝ))) ≤ (2 : ℝ) ^ (-((97 * m : ℕ) : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  have h4 : (2 : ℝ) ^ (-((97 * m : ℕ) : ℝ)) = ((2 : ℝ) ^ (97 * m))⁻¹ := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
  exact h1.trans (h2.le.trans (h3.trans h4.le))

private lemma bad_points_per_y_bound (L : Submodule ℤ R2) [DiscreteTopology L] [IsZLattice ℝ L]
    {g : ℝ → ℝ}
    (hg : ∀ r > 0, ∀ θ₁ θ₂ : ℝ, 0 ≤ θ₁ → θ₁ < θ₂ → θ₂ ≤ 2 * Real.pi →
      1 / (2 * Real.sqrt r) ≤ θ₂ - θ₁ →
      |(((sectorSet r θ₁ θ₂ ∩ (L : Set R2)).ncard : ℝ) -
          latticeDensity L * Real.pi * r ^ 2 * ((θ₂ - θ₁) / (2 * Real.pi)))| ≤
        latticeDensity L * Real.pi * r ^ 2 * ((θ₂ - θ₁) / (2 * Real.pi)) * g r)
    {k : ℕ} (hk : 2 ≤ k) {y : R2} (hy : y ≠ 0) :
    let R := (2 : ℝ) ^ (2 * seqA k) + 1
    let δ := ((2 : ℝ) ^ (97 * seqA (k - 1)))⁻¹
    (({x ∈ omegaSet k ∩ (L : Set R2) | ¬ AngleCond y x}).ncard : ℝ) ≤
      8 * latticeDensity L * R ^ 2 * δ * (1 + |g R|) := by
  intro R δ
  set m : ℕ := seqA (k - 1)
  have hm_ge1 : 1 ≤ m := one_le_seqA (k - 1)
  have ha_eq : seqA k = 100 * m := by
    have := seqA_succ (by omega : 1 ≤ k - 1)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)] at this
  have hR_pos : 0 < R := by positivity
  have hδ_pos : 0 < δ := by positivity
  have h4δ_le : 4 * δ ≤ 2 * Real.pi := by
    have h2pow : (4 : ℝ) ≤ (2 : ℝ) ^ (97 * m) := by
      have : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (97 * m) := pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at this; exact this
    have h4δ_le1 : 4 * δ ≤ 1 := by
      change 4 * ((2 : ℝ) ^ (97 * m))⁻¹ ≤ 1
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      exact h2pow
    linarith [Real.pi_gt_three]
  have hlen : 1 / (2 * Real.sqrt R) ≤ 4 * δ := by
    have hR_ge : ((2 : ℝ) ^ (100 * m)) ^ 2 ≤ R := by
      have hsq : ((2 : ℝ) ^ (100 * m)) ^ 2 = (2 : ℝ) ^ (2 * seqA k) := by
        rw [← pow_mul, ha_eq]; congr 1; ring
      dsimp only [R]; linarith
    have hsqrt_ge : (2 : ℝ) ^ (100 * m) ≤ Real.sqrt R := by
      have := Real.sqrt_le_sqrt hR_ge
      rwa [Real.sqrt_sq (by positivity)] at this
    have hpow_le : (2 : ℝ) ^ (97 * m) ≤ (2 : ℝ) ^ (100 * m) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hmul : (2 : ℝ) ^ (97 * m) ≤ 8 * Real.sqrt R := by
      linarith [hpow_le, hsqrt_ge, Real.sqrt_nonneg R]
    change 1 / (2 * Real.sqrt R) ≤ 4 * ((2 : ℝ) ^ (97 * m))⁻¹
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  let leftPt : Fin 4 → ℝ := fun idx =>
    clampLeft (polarAngle y + quarterShift idx - 2 * δ) (4 * δ)
  let S : Fin 4 → Set R2 := fun idx => sectorSet R (leftPt idx) (leftPt idx + 4 * δ) ∩ (L : Set R2)
  have hsub : {x ∈ omegaSet k ∩ (L : Set R2) | ¬ AngleCond y x} ⊆ ⋃ idx : Fin 4, S idx := by
    intro x ⟨⟨hxΩ, hxL⟩, hnot⟩
    rw [angleCond_iff, not_le] at hnot
    have hxΩ' := mem_omegaSet_iff.mp hxΩ
    have hx_ne : x ≠ 0 := by
      intro h0
      have hpos : (0 : ℝ) < (2 : ℝ) ^ seqA k := by positivity
      linarith [hxΩ'.1, h0 ▸ norm_zero (E := R2)]
    have hcos_lt : |Real.cos (polarAngle x - polarAngle y)| < δ := by
      rw [← cos_angle_eq_cos_polarAngle_sub hy hx_ne]
      exact lt_of_lt_of_le hnot (rpow_neg_0975_le_inv_pow hk hxΩ)
    obtain ⟨idx, _, _, hlo, hhi⟩ := exists_clamped_sector_of_abs_cos_lt
      (polarAngle_nonneg x) (polarAngle_lt_two_pi x).le
      (polarAngle_nonneg y) (polarAngle_lt_two_pi y).le hδ_pos h4δ_le hcos_lt
    refine Set.mem_iUnion.mpr ⟨idx, mem_sectorSet_iff.mpr ⟨hx_ne, ?_, hlo, hhi⟩, hxL⟩
    dsimp only [R]; linarith [hxΩ'.2]
  have hS_fin : ∀ idx : Fin 4, (S idx).Finite := fun idx =>
    finite_inter_lattice L (Metric.isBounded_ball.subset fun _ hx => by
      rw [Metric.mem_ball, dist_zero_right]; exact (mem_sectorSet_iff.mp hx).2.1)
  have hcard_le :
      ({x ∈ omegaSet k ∩ (L : Set R2) | ¬ AngleCond y x}).ncard ≤ ∑ idx : Fin 4, (S idx).ncard := by
    have h1 := Set.ncard_le_ncard hsub (Set.finite_iUnion hS_fin)
    have h2 : (⋃ idx : Fin 4, S idx).ncard ≤ ∑ idx : Fin 4, (S idx).ncard := by
      have hu : (⋃ idx : Fin 4, S idx) = ⋃ idx ∈ (Finset.univ : Finset (Fin 4)), S idx := by
        ext x; simp
      rw [hu]
      exact ncard_biUnion_finset_le Finset.univ S
    exact h1.trans h2
  have hterm : ∀ idx : Fin 4,
      ((S idx).ncard : ℝ) ≤ 2 * latticeDensity L * R ^ 2 * δ * (1 + |g R|) := by
    intro idx
    have hL0 : 0 ≤ leftPt idx := le_max_left _ _
    have hL2 : leftPt idx + 4 * δ ≤ 2 * Real.pi := by
      simp only [leftPt, clampLeft]
      rw [← le_sub_iff_add_le]
      exact max_le (by linarith) (min_le_right _ _)
    have huni := hg R hR_pos (leftPt idx) (leftPt idx + 4 * δ) hL0 (by linarith) hL2
      (by linarith)
    have hmain : latticeDensity L * Real.pi * R ^ 2 *
        ((leftPt idx + 4 * δ - leftPt idx) / (2 * Real.pi)) =
        2 * latticeDensity L * R ^ 2 * δ := by
      field_simp [Real.pi_pos.ne']; ring
    rw [hmain] at huni
    have hle := (abs_le.mp huni).2
    have hcoef_nn : 0 ≤ 2 * latticeDensity L * R ^ 2 * δ := by
      have := latticeDensity_pos L; positivity
    have hgle : g R ≤ |g R| := le_abs_self (g R)
    nlinarith only [hle, hcoef_nn, hgle]
  have hcast : (({x ∈ omegaSet k ∩ (L : Set R2) | ¬ AngleCond y x}).ncard : ℝ) ≤
      ∑ idx : Fin 4, ((S idx).ncard : ℝ) := by
    exact_mod_cast hcard_le
  have hsum : ∑ idx : Fin 4, ((S idx).ncard : ℝ) ≤
      ∑ _idx : Fin 4, (2 * latticeDensity L * R ^ 2 * δ * (1 + |g R|)) :=
    Finset.sum_le_sum fun idx _ => hterm idx
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at hsum
  linarith

private lemma tendsto_badSet_div_sq (L : Submodule ℤ R2) [DiscreteTopology L] [IsZLattice ℝ L]
    (M₀ : ℕ) :
    Filter.Tendsto
      (fun k : ℕ =>
        (((omegaSet k ∩ (L : Set R2)) \ thinnedOmega L M₀ k).ncard : ℝ) /
          ((2 : ℝ) ^ (2 * seqA k)) ^ 2)
      Filter.atTop (nhds 0) := by
  obtain ⟨g, hg_lim, hg⟩ := uniform_distribution_of_lattice L
  obtain ⟨R₁, hR₁⟩ := (Metric.tendsto_atTop.mp hg_lim) 1 zero_lt_one
  obtain ⟨R₂, hR₂⟩ := (Metric.tendsto_atTop.mp (latticeDensity_tendsto L)) 1 zero_lt_one
  have hd_pos : 0 < latticeDensity L := latticeDensity_pos L
  set C : ℝ := 256 * (latticeDensity L + 1) * Real.pi * latticeDensity L
  have hC_nn : 0 ≤ C := by positivity
  have hdecay : Filter.Tendsto (fun k : ℕ => C * ((2 : ℝ) ^ (93 * seqA (k - 1)))⁻¹)
      Filter.atTop (nhds 0) := by
    have hseq : Filter.Tendsto (fun k : ℕ => (2 : ℝ) ^ (93 * seqA (k - 1)))
        Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_atTop.mpr fun B => ?_
      refine ⟨Nat.ceil (max B 0) + 2, fun k hk => ?_⟩
      have hk1 : 1 ≤ k - 1 := by omega
      have h1 : k - 1 ≤ seqA (k - 1) := le_seqA hk1
      have h2 : k - 1 ≤ 2 ^ (93 * seqA (k - 1)) :=
        le_trans (le_trans (by omega : k - 1 ≤ 93 * seqA (k - 1))
          (Nat.le_of_lt Nat.lt_two_pow_self)) le_rfl
      have h3 : B ≤ (k - 1 : ℕ) := by
        have hceil : max B 0 ≤ (Nat.ceil (max B 0) : ℝ) := Nat.le_ceil _
        have hnat : Nat.ceil (max B 0) ≤ k - 1 := by omega
        have hnat' : (Nat.ceil (max B 0) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        exact le_trans (le_max_left B 0) (le_trans hceil hnat')
      exact le_trans h3 (by exact_mod_cast h2)
    simpa using (tendsto_inv_atTop_zero.comp hseq).const_mul C
  refine squeeze_zero' ?_ ?_ hdecay
  · exact Filter.Eventually.of_forall fun k => by positivity
  · rw [Filter.eventually_atTop]
    refine ⟨max (max (M₀ + 1) 2) (Nat.ceil (max (max R₁ R₂) 0) + 2), fun k hk => ?_⟩
    have hk_gt : M₀ < k := by
      have : M₀ + 1 ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
      omega
    have hk2 : 2 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
    have hk_ceil : Nat.ceil (max (max R₁ R₂) 0) + 2 ≤ k := le_trans (le_max_right _ _) hk
    set m : ℕ := seqA (k - 1)
    set R := (2 : ℝ) ^ (2 * seqA k) + 1
    set r_prev := (2 : ℝ) ^ (2 * m) + 1
    set δ := ((2 : ℝ) ^ (97 * m))⁻¹
    have hprev_ge : max R₁ R₂ ≤ r_prev := by
      have hm_ge : k - 1 ≤ m := le_seqA (by omega)
      have hpow : k - 1 ≤ 2 ^ (2 * m) :=
        le_trans (by omega : k - 1 ≤ 2 * m) (Nat.le_of_lt Nat.lt_two_pow_self)
      have hceil : max (max R₁ R₂) 0 ≤ (Nat.ceil (max (max R₁ R₂) 0) : ℝ) := Nat.le_ceil _
      have hnat : (Nat.ceil (max (max R₁ R₂) 0) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show Nat.ceil (max (max R₁ R₂) 0) ≤ k - 1 by omega)
      have hpow' : ((k - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * m) := by exact_mod_cast hpow
      dsimp only [r_prev]
      linarith [le_max_left (max R₁ R₂) 0]
    have hR_ge_rprev : r_prev ≤ R := by
      dsimp only [r_prev, R, m]
      have : seqA (k - 1) ≤ seqA k := seqA_mono (by omega)
      have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
        (by omega : 2 * seqA (k - 1) ≤ 2 * seqA k)
      linarith
    have hgR : |g R| ≤ 1 := by
      have := hR₁ R (le_trans (le_max_left R₁ R₂) (le_trans hprev_ge hR_ge_rprev))
      rw [Real.dist_eq, sub_zero] at this
      exact this.le
    have hprev_card :
        ((Metric.ball (0 : R2) r_prev ∩ (L : Set R2)).ncard : ℝ) ≤
          (latticeDensity L + 1) * Real.pi * r_prev ^ 2 := by
      have hlim := hR₂ r_prev (le_trans (le_max_right R₁ R₂) hprev_ge)
      rw [Real.dist_eq, ← latticeDensity_eq_inv_covolume L] at hlim
      have := (div_le_iff₀ (show 0 < Real.pi * r_prev ^ 2 by positivity)).mp
        (by linarith [(abs_lt.mp hlim).2] :
          ((Metric.ball (0 : R2) r_prev ∩ (L : Set R2)).ncard : ℝ) / (Real.pi * r_prev ^ 2) ≤
            latticeDensity L + 1)
      linarith
    let prevSet : Set R2 := ⋃ j ∈ Finset.range k, thinnedOmega L M₀ j
    have hprev_sub : prevSet ⊆ Metric.ball (0 : R2) r_prev ∩ (L : Set R2) := by
      intro y hy
      simp only [prevSet, Set.mem_iUnion, Finset.mem_range] at hy
      obtain ⟨j, hjk, hyj⟩ := hy
      refine ⟨?_, thinnedOmega_subset_lattice L M₀ j hyj⟩
      rw [Metric.mem_ball, dist_zero_right]
      have hj_le : seqA j ≤ m := seqA_mono (by omega)
      have hpow : (2 : ℝ) ^ (2 * seqA j) ≤ (2 : ℝ) ^ (2 * m) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      dsimp only [r_prev]
      linarith [(mem_omegaSet_iff.mp (thinnedOmega_subset_omegaSet L M₀ j hyj)).2]
    have hprev_fin : prevSet.Finite :=
      (finite_inter_lattice L Metric.isBounded_ball).subset hprev_sub
    have hbad_sub :
        (omegaSet k ∩ (L : Set R2)) \ thinnedOmega L M₀ k ⊆
          ⋃ y ∈ hprev_fin.toFinset, {x ∈ omegaSet k ∩ (L : Set R2) | ¬ AngleCond y x} := by
      intro x ⟨⟨hxΩ, hxL⟩, hnot⟩
      rw [mem_thinnedOmega_of_gt L hk_gt] at hnot
      push Not at hnot
      obtain ⟨j, hjk, y, hyj, hna⟩ := hnot hxΩ hxL
      refine Set.mem_iUnion₂.mpr ⟨y, hprev_fin.mem_toFinset.mpr ?_, ⟨hxΩ, hxL⟩, hna⟩
      exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hjk, hyj⟩
    have hbad_card :
        (((omegaSet k ∩ (L : Set R2)) \ thinnedOmega L M₀ k).ncard : ℝ) ≤
          (hprev_fin.toFinset.card : ℝ) * (8 * latticeDensity L * R ^ 2 * δ * (1 + |g R|)) := by
      have hfin_u : (⋃ y ∈ hprev_fin.toFinset,
          {x ∈ omegaSet k ∩ (L : Set R2) | ¬ AngleCond y x}).Finite :=
        hprev_fin.toFinset.finite_toSet.biUnion fun _ _ =>
          (omegaSet_inter_lattice_finite L k).subset fun _ hx => hx.1
      have h1 := Set.ncard_le_ncard hbad_sub hfin_u
      have h2 := ncard_biUnion_finset_le hprev_fin.toFinset
        (fun y => {x ∈ omegaSet k ∩ (L : Set R2) | ¬ AngleCond y x})
      have hcast : (((omegaSet k ∩ (L : Set R2)) \ thinnedOmega L M₀ k).ncard : ℝ) ≤
          ∑ y ∈ hprev_fin.toFinset,
            (({x ∈ omegaSet k ∩ (L : Set R2) | ¬ AngleCond y x}).ncard : ℝ) := by
        exact_mod_cast (h1.trans h2)
      have hsum :
          ∑ y ∈ hprev_fin.toFinset,
            (({x ∈ omegaSet k ∩ (L : Set R2) | ¬ AngleCond y x}).ncard : ℝ) ≤
          ∑ _y ∈ hprev_fin.toFinset, (8 * latticeDensity L * R ^ 2 * δ * (1 + |g R|)) := by
        refine Finset.sum_le_sum fun y hy => ?_
        have hy_prev : y ∈ prevSet := hprev_fin.mem_toFinset.mp hy
        simp only [prevSet, Set.mem_iUnion, Finset.mem_range] at hy_prev
        obtain ⟨j, _, hyj⟩ := hy_prev
        have hy_ne : y ≠ 0 := by
          intro h0
          have hpos : (0 : ℝ) < (2 : ℝ) ^ seqA j := by positivity
          have hyΩ := mem_omegaSet_iff.mp (thinnedOmega_subset_omegaSet L M₀ j hyj)
          linarith [hyΩ.1, h0 ▸ norm_zero (E := R2)]
        exact bad_points_per_y_bound L hg hk2 hy_ne
      rw [Finset.sum_const, nsmul_eq_mul] at hsum
      exact hcast.trans hsum
    have hprev_card_le : (hprev_fin.toFinset.card : ℝ) ≤
        (latticeDensity L + 1) * Real.pi * r_prev ^ 2 := by
      have hle := Set.ncard_le_ncard hprev_sub (finite_inter_lattice L Metric.isBounded_ball)
      rw [Set.ncard_eq_toFinset_card prevSet hprev_fin] at hle
      exact (show (hprev_fin.toFinset.card : ℝ) ≤ _ by exact_mod_cast hle).trans hprev_card
    have hrprev_sq : r_prev ^ 2 ≤ 4 * (2 : ℝ) ^ (4 * m) := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * m) := one_le_pow₀ (by norm_num)
      have hsq : r_prev ^ 2 ≤ (2 * (2 : ℝ) ^ (2 * m)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by dsimp only [r_prev]; linarith) 2
      have hrew : (2 * (2 : ℝ) ^ (2 * m)) ^ 2 = 4 * (2 : ℝ) ^ (4 * m) := by
        rw [mul_pow, ← pow_mul]; ring_nf
      linarith
    have hR_sq : R ^ 2 ≤ 4 * ((2 : ℝ) ^ (2 * seqA k)) ^ 2 := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * seqA k) := one_le_pow₀ (by norm_num)
      have hsq : R ^ 2 ≤ (2 * (2 : ℝ) ^ (2 * seqA k)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by dsimp only [R]; linarith) 2
      linarith [mul_pow (2 : ℝ) ((2 : ℝ) ^ (2 * seqA k)) 2]
    have hpow_ratio : (2 : ℝ) ^ (4 * m) * δ = ((2 : ℝ) ^ (93 * m))⁻¹ := by
      dsimp only [δ]
      have hsplit : (2 : ℝ) ^ (97 * m) = (2 : ℝ) ^ (4 * m) * (2 : ℝ) ^ (93 * m) := by
        rw [← pow_add]; congr 1; omega
      rw [hsplit, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    rw [div_le_iff₀ (show 0 < ((2 : ℝ) ^ (2 * seqA k)) ^ 2 by positivity)]
    have hstep1 : (hprev_fin.toFinset.card : ℝ) * (8 * latticeDensity L * R ^ 2 * δ * (1 + |g R|)) ≤
        ((latticeDensity L + 1) * Real.pi * (4 * (2 : ℝ) ^ (4 * m))) *
          (8 * latticeDensity L * (4 * ((2 : ℝ) ^ (2 * seqA k)) ^ 2) * δ * 2) := by
      refine mul_le_mul
        (hprev_card_le.trans (mul_le_mul_of_nonneg_left hrprev_sq (by positivity)))
        (mul_le_mul (by gcongr) (by linarith : 1 + |g R| ≤ 2) (by positivity) (by positivity))
        (by positivity) (by positivity)
    have hstep2 :
        ((latticeDensity L + 1) * Real.pi * (4 * (2 : ℝ) ^ (4 * m))) *
          (8 * latticeDensity L * (4 * ((2 : ℝ) ^ (2 * seqA k)) ^ 2) * δ * 2) =
        C * ((2 : ℝ) ^ (93 * m))⁻¹ * ((2 : ℝ) ^ (2 * seqA k)) ^ 2 := by
      dsimp only [C]; rw [← hpow_ratio]; ring
    exact hbad_card.trans (hstep1.trans_eq hstep2)

private lemma tendsto_two_pow_two_seqA :
    Filter.Tendsto (fun k : ℕ => (2 : ℝ) ^ (2 * seqA k)) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_atTop.mpr fun B => ⟨Nat.ceil (max B 0) + 1, fun k hk => ?_⟩
  have h1 : k ≤ seqA k := le_seqA (by omega)
  have h2 : k ≤ 2 ^ (2 * seqA k) :=
    le_trans (by omega : k ≤ 2 * seqA k) (Nat.le_of_lt Nat.lt_two_pow_self)
  have hnat : (Nat.ceil (max B 0) : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (show Nat.ceil (max B 0) ≤ k by omega)
  exact le_trans (le_trans (le_max_left B 0) (le_trans (Nat.le_ceil _) hnat)) (by exact_mod_cast h2)

private lemma tendsto_inner_ball_div_outer_sq (L : Submodule ℤ R2) [DiscreteTopology L]
    [IsZLattice ℝ L] :
    Filter.Tendsto
      (fun k : ℕ =>
        ((Metric.ball (0 : R2) ((2 : ℝ) ^ seqA k + 1) ∩ (L : Set R2)).ncard : ℝ) /
          ((2 : ℝ) ^ (2 * seqA k)) ^ 2)
      Filter.atTop (nhds 0) := by
  obtain ⟨R₀, hR₀⟩ := (Metric.tendsto_atTop.mp (latticeDensity_tendsto L)) 1 zero_lt_one
  have hd_pos : 0 < latticeDensity L := latticeDensity_pos L
  set C : ℝ := 4 * (latticeDensity L + 1) * Real.pi
  have hlim : Filter.Tendsto (fun k : ℕ => C * ((2 : ℝ) ^ (2 * seqA k))⁻¹)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_two_pow_two_seqA).const_mul C
  refine squeeze_zero' (Filter.Eventually.of_forall fun k => by positivity) ?_ hlim
  rw [Filter.eventually_atTop]
  refine ⟨Nat.ceil (max R₀ 0) + 1, fun k hk => ?_⟩
  set r := (2 : ℝ) ^ seqA k + 1
  have hr_ge : R₀ ≤ r := by
    have h1 : k ≤ seqA k := le_seqA (by omega)
    have h2 : k ≤ 2 ^ seqA k := le_trans h1 (Nat.le_of_lt Nat.lt_two_pow_self)
    have hnat : (Nat.ceil (max R₀ 0) : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (show Nat.ceil (max R₀ 0) ≤ k by omega)
    have h2' : (k : ℝ) ≤ (2 : ℝ) ^ seqA k := by exact_mod_cast h2
    dsimp only [r]; linarith [le_max_left R₀ 0, Nat.le_ceil (max R₀ 0)]
  have hcard : ((Metric.ball (0 : R2) r ∩ (L : Set R2)).ncard : ℝ) ≤
      (latticeDensity L + 1) * Real.pi * r ^ 2 := by
    have h := hR₀ r hr_ge
    rw [Real.dist_eq, ← latticeDensity_eq_inv_covolume L] at h
    have := (div_le_iff₀ (show 0 < Real.pi * r ^ 2 by positivity)).mp
      (by linarith [(abs_lt.mp h).2] :
        ((Metric.ball (0 : R2) r ∩ (L : Set R2)).ncard : ℝ) / (Real.pi * r ^ 2) ≤
          latticeDensity L + 1)
    linarith
  have hr_sq : r ^ 2 ≤ 4 * (2 : ℝ) ^ (2 * seqA k) := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ seqA k := one_le_pow₀ (by norm_num)
    have hsq := pow_le_pow_left₀ (by positivity)
      (by dsimp only [r]; linarith : r ≤ 2 * (2 : ℝ) ^ seqA k) 2
    have hrew : (2 * (2 : ℝ) ^ seqA k) ^ 2 = 4 * (2 : ℝ) ^ (2 * seqA k) := by
      rw [mul_pow, ← pow_mul]; ring_nf
    linarith
  rw [div_le_iff₀ (show 0 < ((2 : ℝ) ^ (2 * seqA k)) ^ 2 by positivity)]
  have h1 : ((Metric.ball (0 : R2) r ∩ (L : Set R2)).ncard : ℝ) ≤ C * (2 : ℝ) ^ (2 * seqA k) := by
    have hmul := mul_le_mul_of_nonneg_left hr_sq
      (show 0 ≤ (latticeDensity L + 1) * Real.pi by positivity)
    dsimp only [C]; linarith
  have h2 : C * ((2 : ℝ) ^ (2 * seqA k))⁻¹ * ((2 : ℝ) ^ (2 * seqA k)) ^ 2 =
      C * (2 : ℝ) ^ (2 * seqA k) := by
    field_simp [(show (2 : ℝ) ^ (2 * seqA k) ≠ 0 by positivity)]
  linarith

private lemma eventually_thinnedOmega_nonempty (L : Submodule ℤ R2) [DiscreteTopology L]
    [IsZLattice ℝ L] (M₀ : ℕ) :
    ∃ K : ℕ, M₀ < K ∧ ∀ k ≥ K, (thinnedOmega L M₀ k).Nonempty := by
  have hd_pos : 0 < latticeDensity L := latticeDensity_pos L
  set δ := latticeDensity L * Real.pi / 5
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨R₁, hR₁⟩ := (Metric.tendsto_atTop.mp (latticeDensity_tendsto L))
    (latticeDensity L / 2) (by positivity)
  obtain ⟨K₁, hK₁⟩ := (Metric.tendsto_atTop.mp (tendsto_badSet_div_sq L M₀)) δ hδ_pos
  obtain ⟨K₂, hK₂⟩ := (Metric.tendsto_atTop.mp (tendsto_inner_ball_div_outer_sq L)) δ hδ_pos
  obtain ⟨K₃, hK₃⟩ := Filter.eventually_atTop.mp
    (tendsto_two_pow_two_seqA.eventually_ge_atTop (max R₁ 1))
  refine ⟨max (M₀ + 1) (max K₁ (max K₂ K₃)), by omega, fun k hk => ?_⟩
  have hB_ge : max R₁ 1 ≤ (2 : ℝ) ^ (2 * seqA k) := hK₃ k (by omega)
  set B : ℝ := (2 : ℝ) ^ (2 * seqA k)
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right R₁ 1) hB_ge)
  have houter : (latticeDensity L / 2) * Real.pi * B ^ 2 ≤
      ((Metric.ball (0 : R2) B ∩ (L : Set R2)).ncard : ℝ) := by
    have h := hR₁ B (le_trans (le_max_left R₁ 1) hB_ge)
    rw [Real.dist_eq, ← latticeDensity_eq_inv_covolume L] at h
    have := (le_div_iff₀ (show 0 < Real.pi * B ^ 2 by positivity)).mp
      (by linarith [(abs_lt.mp h).1] : latticeDensity L / 2 ≤
        ((Metric.ball (0 : R2) B ∩ (L : Set R2)).ncard : ℝ) / (Real.pi * B ^ 2))
    linarith
  have hbad : (((omegaSet k ∩ (L : Set R2)) \ thinnedOmega L M₀ k).ncard : ℝ) ≤ δ * B ^ 2 := by
    have h := hK₁ k (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact (div_le_iff₀ (by positivity)).mp h.le
  have hinner : ((Metric.ball (0 : R2) ((2 : ℝ) ^ seqA k + 1) ∩ (L : Set R2)).ncard : ℝ) ≤
      δ * B ^ 2 := by
    have h := hK₂ k (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact (div_le_iff₀ (by positivity)).mp h.le
  have hsub : Metric.ball (0 : R2) B ∩ (L : Set R2) ⊆
      thinnedOmega L M₀ k ∪
        ((Metric.ball (0 : R2) ((2 : ℝ) ^ seqA k + 1) ∩ (L : Set R2)) ∪
          ((omegaSet k ∩ (L : Set R2)) \ thinnedOmega L M₀ k)) := by
    intro x ⟨hxB, hxL⟩
    rw [Metric.mem_ball, dist_zero_right] at hxB
    by_cases hle : ‖x‖ ≤ (2 : ℝ) ^ seqA k
    · exact Or.inr (Or.inl ⟨by rw [Metric.mem_ball, dist_zero_right]; linarith, hxL⟩)
    · push Not at hle
      by_cases hmem : x ∈ thinnedOmega L M₀ k
      · exact Or.inl hmem
      · exact Or.inr (Or.inr ⟨⟨mem_omegaSet_iff.mpr ⟨hle, hxB.le⟩, hxL⟩, hmem⟩)
  have hfin_rhs :
      (thinnedOmega L M₀ k ∪
        ((Metric.ball (0 : R2) ((2 : ℝ) ^ seqA k + 1) ∩ (L : Set R2)) ∪
          ((omegaSet k ∩ (L : Set R2)) \ thinnedOmega L M₀ k))).Finite :=
    (thinnedOmega_finite L M₀ k).union <|
      (finite_inter_lattice L Metric.isBounded_ball).union
        ((omegaSet_inter_lattice_finite L k).sdiff)
  have hnc := Set.ncard_le_ncard hsub hfin_rhs
  have hu1 := Set.ncard_union_le (thinnedOmega L M₀ k)
    ((Metric.ball (0 : R2) ((2 : ℝ) ^ seqA k + 1) ∩ (L : Set R2)) ∪
      ((omegaSet k ∩ (L : Set R2)) \ thinnedOmega L M₀ k))
  have hu2 := Set.ncard_union_le
    (Metric.ball (0 : R2) ((2 : ℝ) ^ seqA k + 1) ∩ (L : Set R2))
    ((omegaSet k ∩ (L : Set R2)) \ thinnedOmega L M₀ k)
  have hcard_pos : 0 < (thinnedOmega L M₀ k).ncard := by
    by_contra h0
    have hz : (thinnedOmega L M₀ k).ncard = 0 := Nat.eq_zero_of_not_pos h0
    have hnat : (Metric.ball (0 : R2) B ∩ (L : Set R2)).ncard ≤
        (Metric.ball (0 : R2) ((2 : ℝ) ^ seqA k + 1) ∩ (L : Set R2)).ncard +
          ((omegaSet k ∩ (L : Set R2)) \ thinnedOmega L M₀ k).ncard := by
      have htot := hnc.trans (hu1.trans (Nat.add_le_add_left hu2 _))
      rw [hz, zero_add] at htot
      exact htot
    have hreal : ((Metric.ball (0 : R2) B ∩ (L : Set R2)).ncard : ℝ) ≤
        ((Metric.ball (0 : R2) ((2 : ℝ) ^ seqA k + 1) ∩ (L : Set R2)).ncard : ℝ) +
          (((omegaSet k ∩ (L : Set R2)) \ thinnedOmega L M₀ k).ncard : ℝ) := by
      exact_mod_cast hnat
    have hstrict : 2 * δ * B ^ 2 < (latticeDensity L / 2) * Real.pi * B ^ 2 := by
      have hpos : 0 < latticeDensity L * Real.pi * B ^ 2 := by positivity
      dsimp only [δ]; linarith
    linarith
  exact (Set.ncard_pos (thinnedOmega_finite L M₀ k)).mp hcard_pos

private lemma exists_enum_thinnedOmega (L : Submodule ℤ R2) [DiscreteTopology L] [IsZLattice ℝ L]
    (M₀ : ℕ) (hM₀ : 1 ≤ M₀) :
    ∃ (k : ℕ → ℕ) (x : ℕ → R2),
      (∀ i, x i ∈ thinnedOmega L M₀ (k i)) ∧
      Function.Injective x ∧
      (∀ m > M₀, ∀ y ∈ thinnedOmega L M₀ m, ∃ i, k i = m ∧ x i = y) := by
  let U : Set R2 := ⋃ m : ℕ, thinnedOmega L M₀ m
  have hcnt : U.Countable := Set.countable_iUnion fun m => (thinnedOmega_finite L M₀ m).countable
  obtain ⟨K, _, hK⟩ := eventually_thinnedOmega_nonempty L M₀
  have hinf : U.Infinite := by
    let f : ℕ → R2 := fun n => Classical.choose (hK (K + n) (Nat.le_add_right K n))
    have hf_mem : ∀ n, f n ∈ thinnedOmega L M₀ (K + n) := fun n =>
      Classical.choose_spec (hK (K + n) (Nat.le_add_right K n))
    refine Set.infinite_of_injective_forall_mem (f := f) ?_ fun n =>
      Set.mem_iUnion.mpr ⟨K + n, hf_mem n⟩
    intro n₁ n₂ heq
    by_contra hne
    have hdisj := thinnedOmega_disjoint L hM₀ (show K + n₁ ≠ K + n₂ by omega)
    exact Set.disjoint_left.mp hdisj (hf_mem n₁) (heq ▸ hf_mem n₂)
  have : Countable U := hcnt.to_subtype
  have : Infinite U := hinf.to_subtype
  have : Encodable U := Encodable.ofCountable U
  let e : ℕ ≃ U := (Denumerable.ofEncodableOfInfinite U).eqv.symm
  let x : ℕ → R2 := fun i => (e i).1
  let k : ℕ → ℕ := fun i => Classical.choose (Set.mem_iUnion.mp (e i).2)
  have hxk : ∀ i, x i ∈ thinnedOmega L M₀ (k i) := fun i =>
    Classical.choose_spec (Set.mem_iUnion.mp (e i).2)
  refine ⟨k, x, hxk, ?_, ?_⟩
  · intro i j hij
    exact e.injective (Subtype.ext hij)
  · intro m _ y hy
    let i := e.symm ⟨y, Set.mem_iUnion.mpr ⟨m, hy⟩⟩
    have hxi : x i = y := by simp [x, i]
    have hki : k i = m := by
      by_contra hne
      exact Set.disjoint_left.mp (thinnedOmega_disjoint L hM₀ hne) (hxk i) (hxi ▸ hy)
    exact ⟨i, hki, hxi⟩

/-! ### Section 2: Unified Dual Circle Packing Lower Bound on Wide Annuli -/

private lemma upperDensity3_ge_of_thinnedOmega
    (L : Submodule ℤ R2) [DiscreteTopology L] [IsZLattice ℝ L] (M₀ : ℕ)
    (P : CylinderPacking) (A : ℕ → R2)
    (hA : ∀ i, AxisPerpOA (P.cyl i).axis (A i))
    (s : ℕ → ℝ) (hs_ge : ∀ k, 1 ≤ s k)
    (hs_lim : Filter.Tendsto s Filter.atTop (nhds 1))
    (hcov : ∀ k > M₀, ∀ x ∈ thinnedOmega L M₀ k, ∃ i, A i = s k • x) :
    latticeDensity L * (Real.pi * P.radius ^ 2) ≤ upperDensity3 P := by
  set P2 := dualCirclePacking P A (fun i => (hA i).intersects)
  set ρ := P.radius
  have hρ_pos : 0 < ρ := P.radius_pos
  have hd_pos : 0 < latticeDensity L := latticeDensity_pos L
  refine upperDensity3_ge_of_wide_annuli P A hA fun ε hε η hη R => ?_
  set cη : ℝ := Real.sqrt (1 - (1 - η) ^ 2)
  have hcη_pos : 0 < cη := Real.sqrt_pos.mpr (by nlinarith only [hη.1, hη.2])
  set d₀ : ℝ := latticeDensity L * (Real.pi * ρ ^ 2)
  have hd₀_nn : 0 ≤ d₀ := by positivity
  set τ : ℝ := min (1 / 2) (ε / (6 * (d₀ + Real.pi * ρ ^ 2 + 1)))
  have hτ_pos : 0 < τ := lt_min (by norm_num) (by positivity)
  have hτ_le_half : τ ≤ 1 / 2 := min_le_left _ _
  have hτ_small : 6 * τ * (d₀ + Real.pi * ρ ^ 2 + 1) ≤ ε := by
    have h := (le_div_iff₀ (show 0 < 6 * (d₀ + Real.pi * ρ ^ 2 + 1) by positivity)).mp
      (min_le_right (1 / 2 : ℝ) (ε / (6 * (d₀ + Real.pi * ρ ^ 2 + 1))))
    linarith
  set δ_cnt : ℝ := ε * cη ^ 2 / (6 * (ρ ^ 2 + 1))
  have hδ_cnt_pos : 0 < δ_cnt := by positivity
  obtain ⟨R₁, hR₁⟩ := (Metric.tendsto_atTop.mp (latticeDensity_tendsto L))
    (τ * latticeDensity L) (by positivity)
  obtain ⟨K₁, hK₁⟩ := (Metric.tendsto_atTop.mp (tendsto_badSet_div_sq L M₀)) δ_cnt hδ_cnt_pos
  obtain ⟨K₂, hK₂⟩ := (Metric.tendsto_atTop.mp (tendsto_inner_ball_div_outer_sq L)) δ_cnt hδ_cnt_pos
  obtain ⟨K₃, hK₃⟩ := (Metric.tendsto_atTop.mp hs_lim) (τ / 2) (by positivity)
  set B_req : ℝ := max (max R 1) (max ((max R₁ 0 + ρ) / cη + 1) (ρ / (cη * τ) + 1))
  obtain ⟨K₄, hK₄⟩ := Filter.eventually_atTop.mp
    (tendsto_two_pow_two_seqA.eventually_ge_atTop B_req)
  set k : ℕ := max (M₀ + 1) (max K₁ (max K₂ (max K₃ K₄)))
  have hk_gt : M₀ < k := by omega
  set B : ℝ := (2 : ℝ) ^ (2 * seqA k)
  have hB_ge : B_req ≤ B := hK₄ k (by omega)
  have hB_ge_R : R ≤ B := le_trans (le_trans (le_max_left R 1) (le_max_left _ _)) hB_ge
  have hB_ge_1 : 1 ≤ B := le_trans (le_trans (le_max_right R 1) (le_max_left _ _)) hB_ge
  have hB_pos : 0 < B := by linarith
  have hsk_ge1 : 1 ≤ s k := hs_ge k
  have hsk_pos : 0 < s k := by linarith
  have hsk_le : s k ≤ 1 + τ / 2 := by
    have := hK₃ k (by omega)
    rw [Real.dist_eq] at this
    linarith [(abs_lt.mp this).2]
  have hsk_sq_inv : 1 - τ ≤ (s k)⁻¹ ^ 2 := by
    have hsq_le : (s k) ^ 2 ≤ (1 + τ / 2) ^ 2 := pow_le_pow_left₀ hsk_pos.le hsk_le 2
    have h1 : (1 - τ) * (1 + τ / 2) ^ 2 ≤ 1 := by
      nlinarith only [hτ_pos, hτ_le_half, sq_nonneg τ]
    have h2 : (1 - τ) * (s k) ^ 2 ≤ 1 :=
      (mul_le_mul_of_nonneg_left hsq_le (by linarith)).trans h1
    rw [inv_pow, ← one_div, le_div_iff₀ (sq_pos_of_pos hsk_pos)]
    exact h2
  refine ⟨s k * B, by nlinarith only [hB_ge_R, hsk_ge1, hB_pos], by positivity, fun u hu => ?_⟩
  set q : ℝ := Real.sqrt (1 - u ^ 2)
  have hq_ge : cη ≤ q := Real.sqrt_le_sqrt (by nlinarith only [hu.1, hu.2, hη.1, hη.2])
  have hq_pos : 0 < q := lt_of_lt_of_le hcη_pos hq_ge
  have hq_le1 : q ≤ 1 :=
    (Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg u])).trans_eq Real.sqrt_one
  set r_u : ℝ := s k * B * q
  have hru_pos : 0 < r_u := by positivity
  set R_u : ℝ := B * q - ρ / s k
  have hρ_div : ρ / s k ≤ ρ := (div_le_iff₀ hsk_pos).mpr (by nlinarith only [hρ_pos, hsk_ge1])
  have hBq_ge_Bc : B * cη ≤ B * q := mul_le_mul_of_nonneg_left hq_ge hB_pos.le
  have hBc_ge : max R₁ 0 + ρ + cη ≤ B * cη := by
    have h1 : (max R₁ 0 + ρ) / cη + 1 ≤ B :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hB_ge
    have h2 := (div_le_iff₀ hcη_pos).mp (by linarith : (max R₁ 0 + ρ) / cη ≤ B - 1)
    nlinarith only [h2, hcη_pos]
  have hRu_ge_R1 : R₁ ≤ R_u := by dsimp only [R_u]; linarith [le_max_left R₁ 0, hcη_pos]
  have hRu_pos : 0 < R_u := by dsimp only [R_u]; linarith [le_max_right R₁ 0, hcη_pos]
  have hRu_le_B : R_u ≤ B := by
    have h1 : B * q ≤ B * 1 := mul_le_mul_of_nonneg_left hq_le1 hB_pos.le
    have h2 : 0 ≤ ρ / s k := by positivity
    dsimp only [R_u]; linarith
  have hRu_ratio : 1 - τ ≤ R_u / (B * q) := by
    have h1 : ρ / (cη * τ) + 1 ≤ B :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hB_ge
    have h2 := (div_le_iff₀ (show 0 < cη * τ by positivity)).mp (by linarith : ρ / (cη * τ) ≤ B)
    have h3 : B * (cη * τ) ≤ B * (q * τ) := by gcongr
    exact (le_div_iff₀ (by positivity)).mpr (by dsimp only [R_u]; linarith)
  classical
  let S_good : Set R2 := thinnedOmega L M₀ k ∩ Metric.ball (0 : R2) R_u
  have hS_good_fin : S_good.Finite := (thinnedOmega_finite L M₀ k).subset Set.inter_subset_left
  let ι : R2 → ℕ := fun x =>
    if hx : x ∈ thinnedOmega L M₀ k then Classical.choose (hcov k hk_gt x hx) else 0
  have hι_spec : ∀ x ∈ S_good, A (ι x) = s k • x := fun x hx => by
    simp only [ι, hx.1, ↓reduceDIte]
    exact Classical.choose_spec (hcov k hk_gt x hx.1)
  have hι_inj : Set.InjOn ι (hS_good_fin.toFinset : Set R2) := by
    intro x₁ hx₁ x₂ hx₂ heq
    have hA_eq : s k • x₁ = s k • x₂ := by
      rw [← hι_spec x₁ (hS_good_fin.mem_toFinset.mp hx₁),
        ← hι_spec x₂ (hS_good_fin.mem_toFinset.mp hx₂), heq]
    exact smul_right_injective R2 hsk_pos.ne' hA_eq
  let I : Finset ℕ := hS_good_fin.toFinset.image ι
  have hI_card : I.card = S_good.ncard := by
    rw [Finset.card_image_of_injOn hι_inj, Set.ncard_eq_toFinset_card S_good hS_good_fin]
  have hballs_sub :
      (⋃ i ∈ I, Metric.ball (P2.center i) P2.radius) ⊆ Metric.ball (0 : R2) r_u ∩ P2.union := by
    intro z hz
    simp only [Set.mem_iUnion] at hz
    obtain ⟨i, hiI, hzb⟩ := hz
    refine ⟨?_, by rw [CirclePacking.union_def]; exact Set.mem_iUnion.mpr ⟨i, hzb⟩⟩
    obtain ⟨x, hxF, rfl⟩ := Finset.mem_image.mp hiI
    have hx_good : x ∈ S_good := hS_good_fin.mem_toFinset.mp hxF
    rw [dualCirclePacking_center, hι_spec x hx_good, dualCirclePacking_radius, Metric.mem_ball]
      at hzb
    rw [Metric.mem_ball, dist_zero_right]
    have hx_norm : ‖x‖ < R_u := by have := hx_good.2; rwa [Metric.mem_ball, dist_zero_right] at this
    have htri : ‖z‖ ≤ dist z (s k • x) + ‖s k • x‖ := by
      simpa [dist_zero_right] using dist_triangle z (s k • x) (0 : R2)
    have hsnorm : ‖s k • x‖ = s k * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg hsk_pos.le]
    have hRu_mul : s k * R_u + ρ = r_u := by
      dsimp only [R_u, r_u]; field_simp [hsk_pos.ne']; ring
    have hmul_lt : s k * ‖x‖ < s k * R_u := mul_lt_mul_of_pos_left hx_norm hsk_pos
    linarith
  have hvol_ge : (S_good.ncard : ℝ) * (Real.pi * ρ ^ 2) ≤
      volume.real (Metric.ball (0 : R2) r_u ∩ P2.union) := by
    have hmono : volume.real (⋃ i ∈ I, Metric.ball (P2.center i) P2.radius) ≤
        volume.real (Metric.ball (0 : R2) r_u ∩ P2.union) :=
      measureReal_mono hballs_sub
        ((measure_mono Set.inter_subset_left).trans_lt measure_ball_lt_top).ne
    have hbi : volume.real (⋃ i ∈ I, Metric.ball (P2.center i) P2.radius) =
        ∑ i ∈ I, volume.real (Metric.ball (P2.center i) P2.radius) :=
      measureReal_biUnion_finset (fun i _ j _ hij => P2.pairwise_disjoint hij)
        (fun _ _ => isOpen_ball.measurableSet) (fun _ _ => measure_ball_lt_top.ne)
    have hrad : P2.radius = ρ := dualCirclePacking_radius P A _
    have hsum : ∑ i ∈ I, volume.real (Metric.ball (P2.center i) P2.radius) =
        (S_good.ncard : ℝ) * (Real.pi * ρ ^ 2) := by
      simp_rw [hrad, volume_real_ball_R2 _ hρ_pos.le, Finset.sum_const, nsmul_eq_mul, hI_card]
    linarith
  have hsub_cnt : Metric.ball (0 : R2) R_u ∩ (L : Set R2) ⊆
      S_good ∪ ((Metric.ball (0 : R2) ((2 : ℝ) ^ seqA k + 1) ∩ (L : Set R2)) ∪
        ((omegaSet k ∩ (L : Set R2)) \ thinnedOmega L M₀ k)) := by
    intro x ⟨hxR, hxL⟩
    have hx_norm : ‖x‖ < R_u := by rwa [Metric.mem_ball, dist_zero_right] at hxR
    by_cases hle : ‖x‖ ≤ (2 : ℝ) ^ seqA k
    · exact Or.inr (Or.inl ⟨by rw [Metric.mem_ball, dist_zero_right]; linarith, hxL⟩)
    · push Not at hle
      by_cases hmem : x ∈ thinnedOmega L M₀ k
      · exact Or.inl ⟨hmem, hxR⟩
      · exact Or.inr (Or.inr ⟨⟨mem_omegaSet_iff.mpr ⟨hle, hx_norm.le.trans hRu_le_B⟩, hxL⟩, hmem⟩)
  have hfin_rhs :
      (S_good ∪ ((Metric.ball (0 : R2) ((2 : ℝ) ^ seqA k + 1) ∩ (L : Set R2)) ∪
        ((omegaSet k ∩ (L : Set R2)) \ thinnedOmega L M₀ k))).Finite :=
    hS_good_fin.union <|
      (finite_inter_lattice L Metric.isBounded_ball).union
        ((omegaSet_inter_lattice_finite L k).sdiff)
  have hcnt_le :
      ((Metric.ball (0 : R2) R_u ∩ (L : Set R2)).ncard : ℝ) ≤
        (S_good.ncard : ℝ) +
        ((Metric.ball (0 : R2) ((2 : ℝ) ^ seqA k + 1) ∩ (L : Set R2)).ncard : ℝ) +
        (((omegaSet k ∩ (L : Set R2)) \ thinnedOmega L M₀ k).ncard : ℝ) := by
    have h1 := Set.ncard_le_ncard hsub_cnt hfin_rhs
    have h2 := Set.ncard_union_le S_good
      ((Metric.ball (0 : R2) ((2 : ℝ) ^ seqA k + 1) ∩ (L : Set R2)) ∪
        ((omegaSet k ∩ (L : Set R2)) \ thinnedOmega L M₀ k))
    have h3 := Set.ncard_union_le
      (Metric.ball (0 : R2) ((2 : ℝ) ^ seqA k + 1) ∩ (L : Set R2))
      ((omegaSet k ∩ (L : Set R2)) \ thinnedOmega L M₀ k)
    have hnat := h1.trans (h2.trans (Nat.add_le_add_left h3 _))
    rw [← Nat.add_assoc] at hnat
    exact_mod_cast hnat
  have hmain_cnt :
      (1 - τ) * latticeDensity L * Real.pi * R_u ^ 2 ≤
        ((Metric.ball (0 : R2) R_u ∩ (L : Set R2)).ncard : ℝ) := by
    have h := hR₁ R_u hRu_ge_R1
    rw [Real.dist_eq, ← latticeDensity_eq_inv_covolume L] at h
    have := (le_div_iff₀ (show 0 < Real.pi * R_u ^ 2 by positivity)).mp
      (by linarith [(abs_lt.mp h).1] :
        (1 - τ) * latticeDensity L ≤
          ((Metric.ball (0 : R2) R_u ∩ (L : Set R2)).ncard : ℝ) / (Real.pi * R_u ^ 2))
    linarith
  have hbad_cnt :
      (((omegaSet k ∩ (L : Set R2)) \ thinnedOmega L M₀ k).ncard : ℝ) ≤ δ_cnt * B ^ 2 := by
    have h := hK₁ k (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact (div_le_iff₀ (by positivity)).mp h.le
  have hinner_cnt :
      ((Metric.ball (0 : R2) ((2 : ℝ) ^ seqA k + 1) ∩ (L : Set R2)).ncard : ℝ) ≤ δ_cnt * B ^ 2 := by
    have h := hK₂ k (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact (div_le_iff₀ (by positivity)).mp h.le
  rw [ballRatio2_def, volume_real_ball_R2 0 hru_pos.le]
  have hbr_ge : (S_good.ncard : ℝ) * ρ ^ 2 / r_u ^ 2 ≤
      volume.real (Metric.ball (0 : R2) r_u ∩ P2.union) / (Real.pi * r_u ^ 2) := by
    have h1 := div_le_div_of_nonneg_right hvol_ge (show 0 ≤ Real.pi * r_u ^ 2 by positivity)
    have h2 : (S_good.ncard : ℝ) * (Real.pi * ρ ^ 2) / (Real.pi * r_u ^ 2) =
        (S_good.ncard : ℝ) * ρ ^ 2 / r_u ^ 2 := by field_simp [Real.pi_pos.ne', hru_pos.ne']
    linarith
  have hru_sq : r_u ^ 2 = (s k) ^ 2 * (B * q) ^ 2 := by dsimp only [r_u]; ring
  have hterm_main :
      (1 - τ) ^ 4 * d₀ ≤
        ((Metric.ball (0 : R2) R_u ∩ (L : Set R2)).ncard : ℝ) * ρ ^ 2 / r_u ^ 2 := by
    have h1 : (1 - τ) * latticeDensity L * Real.pi * R_u ^ 2 * ρ ^ 2 / r_u ^ 2 ≤
        ((Metric.ball (0 : R2) R_u ∩ (L : Set R2)).ncard : ℝ) * ρ ^ 2 / r_u ^ 2 := by gcongr
    have h2 : (1 - τ) * latticeDensity L * Real.pi * R_u ^ 2 * ρ ^ 2 / r_u ^ 2 =
        d₀ * ((1 - τ) * (s k)⁻¹ ^ 2 * (R_u / (B * q)) ^ 2) := by
      dsimp only [d₀]; rw [hru_sq]; field_simp [hsk_pos.ne', (show 0 < B * q by positivity).ne']
    have h1mτ : 0 ≤ 1 - τ := by linarith
    have h3 : (1 - τ) ^ 2 ≤ (R_u / (B * q)) ^ 2 := pow_le_pow_left₀ h1mτ hRu_ratio 2
    have h4 : (1 - τ) ^ 4 ≤ (1 - τ) * (s k)⁻¹ ^ 2 * (R_u / (B * q)) ^ 2 := by
      have h4a := mul_le_mul_of_nonneg_left hsk_sq_inv h1mτ
      have h4b := mul_le_mul h4a h3 (by positivity) (by positivity)
      linarith [show (1 - τ) * (1 - τ) * (1 - τ) ^ 2 = (1 - τ) ^ 4 by ring]
    have h5 : (1 - τ) ^ 4 * d₀ ≤ d₀ * ((1 - τ) * (s k)⁻¹ ^ 2 * (R_u / (B * q)) ^ 2) := by
      simpa only [mul_comm d₀] using mul_le_mul_of_nonneg_right h4 hd₀_nn
    linarith
  have hterm_err :
      (((Metric.ball (0 : R2) ((2 : ℝ) ^ seqA k + 1) ∩ (L : Set R2)).ncard : ℝ) +
        (((omegaSet k ∩ (L : Set R2)) \ thinnedOmega L M₀ k).ncard : ℝ)) * ρ ^ 2 / r_u ^ 2 ≤
      ε / 3 := by
    have h1 : (((Metric.ball (0 : R2) ((2 : ℝ) ^ seqA k + 1) ∩ (L : Set R2)).ncard : ℝ) +
        (((omegaSet k ∩ (L : Set R2)) \ thinnedOmega L M₀ k).ncard : ℝ)) ≤ 2 * δ_cnt * B ^ 2 := by
      linarith
    have h2 : (B * cη) ^ 2 ≤ r_u ^ 2 := by
      rw [hru_sq]
      have hsq1 : (1 : ℝ) ≤ (s k) ^ 2 := by nlinarith only [hsk_ge1]
      have hsq2 : (B * cη) ^ 2 ≤ (B * q) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hBq_ge_Bc 2
      nlinarith only [hsq1, hsq2, sq_nonneg (B * cη)]
    have h3 : (2 * δ_cnt * B ^ 2) * ρ ^ 2 / r_u ^ 2 ≤
        (2 * δ_cnt * B ^ 2) * ρ ^ 2 / (B * cη) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) h2
    have h4 : (2 * δ_cnt * B ^ 2) * ρ ^ 2 / (B * cη) ^ 2 = (ε / 3) * (ρ ^ 2 / (ρ ^ 2 + 1)) := by
      dsimp only [δ_cnt]; field_simp [hB_pos.ne', hcη_pos.ne']; ring
    have h5 : ρ ^ 2 / (ρ ^ 2 + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have h6 : (((Metric.ball (0 : R2) ((2 : ℝ) ^ seqA k + 1) ∩ (L : Set R2)).ncard : ℝ) +
        (((omegaSet k ∩ (L : Set R2)) \ thinnedOmega L M₀ k).ncard : ℝ)) * ρ ^ 2 / r_u ^ 2 ≤
        (2 * δ_cnt * B ^ 2) * ρ ^ 2 / r_u ^ 2 := by gcongr
    have h7 : (ε / 3) * (ρ ^ 2 / (ρ ^ 2 + 1)) ≤ ε / 3 := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h5 (by positivity)
    linarith
  have hpow4 : 1 - 4 * τ ≤ (1 - τ) ^ 4 := by
    have h2 : 1 - 2 * τ ≤ (1 - τ) ^ 2 := by nlinarith only [sq_nonneg τ]
    have h4 : (1 - 2 * τ) ^ 2 ≤ ((1 - τ) ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
    nlinarith only [h4, sq_nonneg (2 * τ), show ((1 - τ) ^ 2) ^ 2 = (1 - τ) ^ 4 by ring]
  have h4τd : 4 * τ * d₀ ≤ 2 * ε / 3 := by
    have : 4 * τ * d₀ ≤ 4 * τ * (d₀ + Real.pi * ρ ^ 2 + 1) :=
      mul_le_mul_of_nonneg_left (by linarith [show 0 ≤ Real.pi * ρ ^ 2 by positivity])
        (by positivity)
    linarith
  have hsplit :
      ((Metric.ball (0 : R2) R_u ∩ (L : Set R2)).ncard : ℝ) * ρ ^ 2 / r_u ^ 2 -
        (((Metric.ball (0 : R2) ((2 : ℝ) ^ seqA k + 1) ∩ (L : Set R2)).ncard : ℝ) +
          (((omegaSet k ∩ (L : Set R2)) \ thinnedOmega L M₀ k).ncard : ℝ)) * ρ ^ 2 / r_u ^ 2 ≤
      (S_good.ncard : ℝ) * ρ ^ 2 / r_u ^ 2 := by
    rw [← sub_div, ← sub_mul]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ρ)) (sq_nonneg r_u)
  have hmain_lb : d₀ - 2 * ε / 3 ≤ (1 - τ) ^ 4 * d₀ := by
    have := mul_le_mul_of_nonneg_right hpow4 hd₀_nn
    linarith
  linarith

/-! ### Section 3: Theorem 3.3 -/

/-- **Theorem 3.3**: For every `1`-separated planar lattice `L` and every `ε > 0`, there exists a
non-parallel cylinder packing `P` whose axes intersect the `(x, y)`-plane in `L` and whose 3D upper
density satisfies `latticeDensity L * (π / 4) * (1 - ε) ≤ upperDensity3 P`. -/
theorem result_two (L : Submodule ℤ R2) [DiscreteTopology L] [IsZLattice ℝ L]
    (hsep : ∀ x₁ ∈ L, ∀ x₂ ∈ L, x₁ ≠ x₂ → 1 ≤ dist x₁ x₂)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (P : CylinderPacking) (A : ℕ → R2),
      P.IsNonParallel ∧
      (∀ i, AxisIntersectsXYAt (P.cyl i).axis (A i) ∧ A i ∈ L) ∧
      latticeDensity L * (Real.pi / 4) * (1 - ε) ≤ upperDensity3 P := by
  set ε' : ℝ := min (1 / 2) (ε / 2)
  have hε'_pos : 0 < ε' := lt_min (by norm_num) (by positivity)
  have hε'_le_half : ε' ≤ 1 / 2 := min_le_left _ _
  have hε'_le_eps : ε' ≤ ε / 2 := min_le_right _ _
  obtain ⟨M, hM1, hM⟩ := distance_between_axes_outside_ball hε'_pos
  set M₀ : ℕ := max M 2
  have hM₀1 : 1 ≤ M₀ := by omega
  obtain ⟨k, x, hxk, hx_inj, hcov⟩ := exists_enum_thinnedOmega L M₀ hM₀1
  have hk_gt : ∀ i, M < k i := fun i =>
    lt_of_le_of_lt (le_max_left M 2) (gt_of_mem_thinnedOmega (hxk i))
  have hk_ge1 : ∀ i, 1 ≤ k i := fun i => by have := hk_gt i; omega
  let c : ℕ → Cylinder := fun i => ⟨sec3Line (k i) (x i), (1 - ε') / 2, by linarith⟩
  let P : CylinderPacking := {
    cyl := c
    radius := (1 - ε') / 2
    radius_pos := by linarith
    radius_eq := fun _ => rfl
    pairwise_disjoint := by
      intro i j hij
      refine (disjoint_cylinder_iff_lineDist (C₁ := c i) (C₂ := c j) rfl).mpr ?_
      dsimp only [c]
      have h2r : 2 * ((1 - ε') / 2) = 1 - ε' := by ring
      rw [h2r]
      have hx₁ : x i ∈ omegaSet (k i) := thinnedOmega_subset_omegaSet L M₀ (k i) (hxk i)
      have hx₂ : x j ∈ omegaSet (k j) := thinnedOmega_subset_omegaSet L M₀ (k j) (hxk j)
      refine hM (hk_gt i) (hk_gt j) hx₁ hx₂ ?_
      rcases lt_trichotomy (k i) (k j) with hlt | heq | hgt
      · right; left
        exact ⟨hlt, ((mem_thinnedOmega_of_gt L (gt_of_mem_thinnedOmega (hxk j))).mp (hxk j)).2.2
          (k i) hlt (x i) (hxk i)⟩
      · left
        refine ⟨heq, hsep (x i) (thinnedOmega_subset_lattice L M₀ (k i) (hxk i))
          (x j) (thinnedOmega_subset_lattice L M₀ (k j) (hxk j)) (fun h => hij (hx_inj h))⟩
      · right; right
        exact ⟨hgt, ((mem_thinnedOmega_of_gt L (gt_of_mem_thinnedOmega (hxk i))).mp (hxk i)).2.2
          (k j) hgt (x j) (hxk j)⟩
  }
  refine ⟨P, x, ?_, ?_, ?_⟩
  · rw [CylinderPacking.isNonParallel_iff]
    intro i j hij
    exact not_parallel_axes (hk_ge1 i) (hk_ge1 j)
      (thinnedOmega_subset_omegaSet L M₀ (k i) (hxk i))
      (thinnedOmega_subset_omegaSet L M₀ (k j) (hxk j))
      (fun h => hij (hx_inj h))
  · intro i
    exact ⟨(sec3Line_axisPerpOA (k i) (x i)).intersects,
      thinnedOmega_subset_lattice L M₀ (k i) (hxk i)⟩
  · have hlb := upperDensity3_ge_of_thinnedOmega L M₀ P x
      (fun i => sec3Line_axisPerpOA (k i) (x i))
      (fun _ => 1) (fun _ => le_rfl) tendsto_const_nhds
      (fun m hm y hy => by
        obtain ⟨i, _, hxi⟩ := hcov m hm y hy
        exact ⟨i, by rw [one_smul, hxi]⟩)
    have hrad : P.radius = (1 - ε') / 2 := rfl
    rw [hrad] at hlb
    have hsq : 1 - ε ≤ (1 - ε') ^ 2 := by nlinarith only [hε'_le_eps, sq_nonneg ε']
    have hd_pos : 0 < latticeDensity L := latticeDensity_pos L
    have hcmp : latticeDensity L * (Real.pi / 4) * (1 - ε) ≤
        latticeDensity L * (Real.pi * ((1 - ε') / 2) ^ 2) := by
      have hrew : latticeDensity L * (Real.pi * ((1 - ε') / 2) ^ 2) =
          latticeDensity L * (Real.pi / 4) * (1 - ε') ^ 2 := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
    exact hcmp.trans hlb

/-! ### Section 4: Planar Lattice Basis, Literal Theorem 3.8 Disproof, and Repaired Theorem 3.8 -/

/-- Build an `ℝ`-basis of `R2` from two vectors with nonzero determinant. -/
private noncomputable def mkR2Basis (v₀ v₁ : R2) (hdet : v₀ 0 * v₁ 1 - v₀ 1 * v₁ 0 ≠ 0) :
    Module.Basis (Fin 2) ℝ R2 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![v₀ 0, v₁ 0], ![v₀ 1, v₁ 1]]
  have hMdet : M.det = v₀ 0 * v₁ 1 - v₀ 1 * v₁ 0 := by
    simp [M, Matrix.det_fin_two]; ring
  let eM : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) := Matrix.toLin' M |>.equivOfDetNeZero (by
    rw [LinearMap.det_toLin']; exact hMdet.symm ▸ hdet)
  let e : (Fin 2 → ℝ) ≃ₗ[ℝ] R2 := eM.trans (EuclideanSpace.equiv (Fin 2) ℝ).symm.toLinearEquiv
  exact (Pi.basisFun ℝ (Fin 2)).map e

private lemma mkR2Basis_apply_zero (v₀ v₁ : R2) (hdet : v₀ 0 * v₁ 1 - v₀ 1 * v₁ 0 ≠ 0) :
    mkR2Basis v₀ v₁ hdet 0 = v₀ := by
  ext i; fin_cases i <;> simp [mkR2Basis, Matrix.toLin'_apply]

private lemma mkR2Basis_apply_one (v₀ v₁ : R2) (hdet : v₀ 0 * v₁ 1 - v₀ 1 * v₁ 0 ≠ 0) :
    mkR2Basis v₀ v₁ hdet 1 = v₁ := by
  ext i; fin_cases i <;> simp [mkR2Basis, Matrix.toLin'_apply]

private lemma covolume_span_mkR2Basis (v₀ v₁ : R2) (hdet : v₀ 0 * v₁ 1 - v₀ 1 * v₁ 0 ≠ 0) :
    let b := mkR2Basis v₀ v₁ hdet
    let L : Submodule ℤ R2 := Submodule.span ℤ (Set.range b)
    ZLattice.covolume L volume = |v₀ 0 * v₁ 1 - v₀ 1 * v₁ 0| := by
  intro b L
  have hfd : IsAddFundamentalDomain L (ZSpan.fundamentalDomain b) volume :=
    ZSpan.isAddFundamentalDomain b volume
  rw [ZLattice.covolume_eq_measure_fundamentalDomain L volume hfd]
  have hmeas : volume (ZSpan.fundamentalDomain b) =
      ENNReal.ofReal |(EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det b| := by
    rw [measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped b volume),
      ← (EuclideanSpace.basisFun (Fin 2) ℝ).addHaar_eq_volume,
      MeasureTheory.Measure.addHaar_parallelepiped]
  rw [Measure.real, hmeas, ENNReal.toReal_ofReal (abs_nonneg _)]
  congr 1; rw [Module.Basis.det_apply]
  have hmat : (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.toMatrix b =
      Matrix.of ![![v₀ 0, v₁ 0], ![v₀ 1, v₁ 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Module.Basis.toMatrix_apply, b, mkR2Basis_apply_zero, mkR2Basis_apply_one]
  rw [hmat, Matrix.det_fin_two]; simp; ring

/-- **Disproof of literal Theorem 3.8**: Without the `1`-separation hypothesis on the lattice `L`,
the literal statement of Theorem 3.8 is false: for `L = (1/2) ℤ²`,
`latticeDensity L * (π / 4) = π > 1`, whereas every cylinder packing has `upperDensity3 P ≤ 1`. -/
theorem thm_3_8_literal_refuted :
    ∃ (L : Submodule ℤ R2) (_ : DiscreteTopology L), IsZLattice ℝ L ∧
      ∀ P : CylinderPacking, upperDensity3 P < latticeDensity L * (Real.pi / 4) := by
  let v₀ : R2 := mkR2 (1 / 2) 0
  let v₁ : R2 := mkR2 0 (1 / 2)
  have hdet : v₀ 0 * v₁ 1 - v₀ 1 * v₁ 0 ≠ 0 := by simp [v₀, v₁]
  let b := mkR2Basis v₀ v₁ hdet
  let L : Submodule ℤ R2 := Submodule.span ℤ (Set.range b)
  refine ⟨L, inferInstance, inferInstance, fun P => ?_⟩
  have hcov : ZLattice.covolume L volume = 1 / 4 := by
    rw [covolume_span_mkR2Basis v₀ v₁ hdet]; simp [v₀, v₁]; norm_num
  have hdens : latticeDensity L * (Real.pi / 4) = Real.pi := by
    rw [latticeDensity_eq_inv_covolume L, hcov]; ring
  rw [hdens]
  exact lt_of_le_of_lt (upperDensity3_le_one P) (by linarith [Real.pi_gt_three])

private lemma sec3Line_smul_axisPerpOA (k : ℕ) (x : R2) {c : ℝ} (hc : c ≠ 0) :
    AxisPerpOA ((sec3Line k x).smul c hc) (c • x) := by
  rw [axisPerpOA_iff, axisIntersectsXYAt_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have hb : ((sec3Line k x).smul c hc).base = embedXY (c • x) := by
      simp [Line3.smul_base, sec3Line_base, embedXY_smul]
    rw [← hb]
    exact ((sec3Line k x).smul c hc).base_mem_carrier
  · simp only [Line3.smul_dir, sec3Line_dir, mkR3_apply_two]
    exact (Nat.cast_pos.mpr (seqT_pos k)).ne'
  · rw [embedXY_smul, inner_smul_left, Line3.smul_dir]
    simp only [conj_trivial, (sec3Line_axisPerpOA k x).inner_eq_zero, mul_zero]

private lemma line3_eq {ℓ₁ ℓ₂ : Line3} (hb : ℓ₁.base = ℓ₂.base) (hd : ℓ₁.dir = ℓ₂.dir) :
    ℓ₁ = ℓ₂ := by
  cases ℓ₁
  cases ℓ₂
  simp only [Line3.mk.injEq]
  exact ⟨hb, hd⟩

private lemma line3_smul_eq_smul_translate {c₁ c₂ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (ℓ : Line3) :
    ℓ.smul c₁ hc₁ = (ℓ.translate ((c₁ / c₂ - 1) • ℓ.base)).smul c₂ hc₂ := by
  refine line3_eq ?_ ?_
  · rw [Line3.smul_base, Line3.smul_base, Line3.translate_base, smul_add, smul_smul, mul_sub,
      mul_div_cancel₀ _ hc₂, mul_one, sub_smul]
    abel
  · rw [Line3.smul_dir, Line3.smul_dir, Line3.translate_dir]

/-- **Repaired Theorem 3.8**: For every `1`-separated planar lattice `L`, there exists a
non-parallel cylinder packing `P` of radius `1 / 2` whose axes are perpendicular to `OA_i` at
`(x, y)`-plane intersections `A_i` in `⋃_{n ≥ 10} (1 / (1 - 1 / n)) L`, with exact 3D upper density
`latticeDensity L * (π / 4)`. -/
theorem thm_3_8_repaired (L : Submodule ℤ R2) [DiscreteTopology L] [IsZLattice ℝ L]
    (hsep : ∀ x₁ ∈ L, ∀ x₂ ∈ L, x₁ ≠ x₂ → 1 ≤ dist x₁ x₂) :
    ∃ (P : CylinderPacking) (A : ℕ → R2),
      P.IsNonParallel ∧
      P.radius = 1 / 2 ∧
      (∀ i, AxisPerpOA (P.cyl i).axis (A i)) ∧
      (∀ i, ∃ n : ℕ, n ≥ 10 ∧ ∃ x ∈ L, A i = (1 / (1 - 1 / (n : ℝ))) • x) ∧
      upperDensity3 P = latticeDensity L * (Real.pi / 4) := by
  obtain ⟨k₀, hk₀, hcross⟩ := distance_between_axes
  obtain ⟨m₁₀, hm₁₀⟩ := hcross (1 / 10) (by norm_num)
  let εs : ℕ → ℝ := fun j => 1 / ((j + 10 : ℕ) : ℝ)
  have hεs_pos : ∀ j, 0 < εs j := fun j => by
    dsimp only [εs]; positivity
  have hεs_le : ∀ j, εs j ≤ 1 / 10 := fun j => by
    dsimp only [εs]
    have h10 : (10 : ℝ) ≤ ((j + 10 : ℕ) : ℝ) := by exact_mod_cast (show 10 ≤ j + 10 by omega)
    exact one_div_le_one_div_of_le (by norm_num) h10
  have hεs_anti : Antitone εs := fun j₁ j₂ hle => by
    dsimp only [εs]
    exact one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast (show j₁ + 10 ≤ j₂ + 10 by omega))
  let p : ℕ → ℕ := fun j => Classical.choose (distance_between_axes_outside_ball (hεs_pos j))
  have hp_spec : ∀ j, 1 ≤ p j ∧ ∀ {k₁ k₂ : ℕ}, p j < k₁ → p j < k₂ →
      ∀ {x₁ x₂ : R2}, x₁ ∈ omegaSet k₁ → x₂ ∈ omegaSet k₂ →
      ((k₁ = k₂ ∧ 1 ≤ dist x₁ x₂) ∨ (k₁ < k₂ ∧ AngleCond x₁ x₂) ∨ (k₂ < k₁ ∧ AngleCond x₂ x₁)) →
        1 - εs j ≤ lineDist (sec3Line k₁ x₁) (sec3Line k₂ x₂) :=
    fun j => Classical.choose_spec (distance_between_axes_outside_ball (hεs_pos j))
  let M₀ : ℕ := max (max k₀ m₁₀) (max 2 (p 0))
  have hM₀1 : 1 ≤ M₀ := by omega
  let seqM : ℕ → ℕ := Nat.rec M₀ (fun j prev => max (prev + 1) (p (j + 1)))
  have hseqM_zero : seqM 0 = M₀ := rfl
  have hseqM_succ : ∀ j, seqM (j + 1) = max (seqM j + 1) (p (j + 1)) := fun _ => rfl
  have hseqM_strict : StrictMono seqM :=
    strictMono_nat_of_lt_succ fun j => by
      rw [hseqM_succ]
      exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hseqM_ge_id : ∀ j, j ≤ seqM j := fun j => hseqM_strict.id_le j
  have hseqM_ge_p : ∀ j, p j ≤ seqM j := by
    intro j
    cases j with
    | zero => exact le_trans (le_max_right 2 (p 0)) (le_max_right _ _)
    | succ j' => exact le_max_right _ _
  have hex_j : ∀ k : ℕ, ∃ j : ℕ, k ≤ seqM (j + 1) := fun k =>
    ⟨k, le_trans (Nat.le_succ k) (hseqM_ge_id (k + 1))⟩
  classical
  let jIdx : ℕ → ℕ := fun k => Nat.find (hex_j k)
  have hjIdx_le : ∀ k, k ≤ seqM (jIdx k + 1) := fun k => Nat.find_spec (hex_j k)
  have hjIdx_gt : ∀ {k}, M₀ < k → seqM (jIdx k) < k := by
    intro k hk
    cases h : jIdx k with
    | zero => simpa [hseqM_zero] using hk
    | succ j' =>
      have hlt' : j' < Nat.find (hex_j k) := by
        change j' < jIdx k; omega
      have hmin : ¬ (k ≤ seqM (j' + 1)) := Nat.find_min (hex_j k) hlt'
      exact Nat.lt_of_not_ge hmin
  have hjIdx_mono : Monotone jIdx := fun k₁ k₂ hle =>
    Nat.find_min' (hex_j k₁) (hle.trans (hjIdx_le k₂))
  have hjIdx_tendsto : Filter.Tendsto jIdx Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun N => ⟨seqM N + 1, fun k hk => ?_⟩
    have hlt : seqM N < seqM (jIdx k + 1) := lt_of_lt_of_le (by omega) (hjIdx_le k)
    have : N < jIdx k + 1 := hseqM_strict.lt_iff_lt.mp hlt
    omega
  let s : ℕ → ℝ := fun k => 1 / (1 - εs (jIdx k))
  have hs_ge1 : ∀ k, 1 ≤ s k := fun k => by
    dsimp only [s]
    have h1 : 0 < 1 - εs (jIdx k) := by linarith [hεs_le (jIdx k)]
    exact (one_le_div h1).mpr (by linarith [hεs_pos (jIdx k)])
  have hs_le : ∀ k, s k ≤ 10 / 9 := fun k => by
    dsimp only [s]
    have h1 : (9 / 10 : ℝ) ≤ 1 - εs (jIdx k) := by linarith [hεs_le (jIdx k)]
    have h2 : 1 / (1 - εs (jIdx k)) ≤ 1 / (9 / 10 : ℝ) :=
      one_div_le_one_div_of_le (by norm_num) h1
    linarith
  have hs_anti : Antitone s := fun k₁ k₂ hle => by
    dsimp only [s]
    have h1 : 0 < 1 - εs (jIdx k₁) := by linarith [hεs_le (jIdx k₁)]
    have h2 : 1 - εs (jIdx k₁) ≤ 1 - εs (jIdx k₂) := by linarith [hεs_anti (hjIdx_mono hle)]
    exact one_div_le_one_div_of_le h1 h2
  have hs_pos : ∀ k, 0 < s k := fun k => lt_of_lt_of_le zero_lt_one (hs_ge1 k)
  have hs_lim : Filter.Tendsto s Filter.atTop (nhds 1) := by
    have hε_lim : Filter.Tendsto (fun k => εs (jIdx k)) Filter.atTop (nhds 0) := by
      have hplus : Filter.Tendsto (fun k : ℕ => jIdx k + 10) Filter.atTop Filter.atTop := by
        refine Filter.tendsto_atTop_atTop.mpr fun N => ?_
        obtain ⟨K, hK⟩ := Filter.tendsto_atTop_atTop.mp hjIdx_tendsto N
        exact ⟨K, fun k hk => le_trans (hK k hk) (Nat.le_add_right _ 10)⟩
      have hcast : Filter.Tendsto (fun k : ℕ => ((jIdx k + 10 : ℕ) : ℝ))
          Filter.atTop Filter.atTop := tendsto_natCast_atTop_atTop.comp hplus
      have hinv := tendsto_inv_atTop_zero.comp hcast
      refine hinv.congr fun k => ?_
      simp [εs, one_div]
    have hsub : Filter.Tendsto (fun k => 1 - εs (jIdx k)) Filter.atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub hε_lim
    rw [sub_zero] at hsub
    simpa [s, one_div] using hsub.inv₀ one_ne_zero
  obtain ⟨k, x, hxk, hx_inj, hcov⟩ := exists_enum_thinnedOmega L M₀ hM₀1
  have hk_gtM₀ : ∀ i, M₀ < k i := fun i => gt_of_mem_thinnedOmega (hxk i)
  have hk_ge1 : ∀ i, 1 ≤ k i := fun i => by have := hk_gtM₀ i; omega
  let A : ℕ → R2 := fun i => s (k i) • x i
  let c : ℕ → Cylinder := fun i =>
    ⟨(sec3Line (k i) (x i)).smul (s (k i)) (hs_pos (k i)).ne', 1 / 2, by norm_num⟩
  let P : CylinderPacking := {
    cyl := c
    radius := 1 / 2
    radius_pos := by norm_num
    radius_eq := fun _ => rfl
    pairwise_disjoint := by
      intro i j hij
      refine (disjoint_cylinder_iff_lineDist (C₁ := c i) (C₂ := c j) rfl).mpr ?_
      dsimp only [c]
      have h2r : (2 : ℝ) * (1 / 2 : ℝ) = 1 := by ring
      rw [h2r]
      have hx₁ : x i ∈ omegaSet (k i) := thinnedOmega_subset_omegaSet L M₀ (k i) (hxk i)
      have hx₂ : x j ∈ omegaSet (k j) := thinnedOmega_subset_omegaSet L M₀ (k j) (hxk j)
      have hcross_step : ∀ {a b : ℕ}, k a < k b →
          1 ≤ lineDist ((sec3Line (k a) (x a)).smul (s (k a)) (hs_pos (k a)).ne')
            ((sec3Line (k b) (x b)).smul (s (k b)) (hs_pos (k b)).ne') := by
        intro a b hlt
        have haΩ := thinnedOmega_subset_omegaSet L M₀ (k a) (hxk a)
        have hbΩ := thinnedOmega_subset_omegaSet L M₀ (k b) (hxk b)
        have hang : AngleCond (x a) (x b) :=
          ((mem_thinnedOmega_of_gt L (hk_gtM₀ b)).mp (hxk b)).2.2 (k a) hlt (x a) (hxk a)
        have hk₀_lt : k₀ < k a :=
          lt_of_le_of_lt (le_trans (le_max_left k₀ m₁₀) (le_max_left _ _)) (hk_gtM₀ a)
        have hm₁₀_lt : m₁₀ < k b :=
          lt_of_le_of_lt (le_trans (le_max_right k₀ m₁₀) (le_max_left _ _)) (hk_gtM₀ b)
        have hld := hm₁₀ hk₀_lt hm₁₀_lt hlt haΩ hbΩ hang
        set α : ℝ := s (k a) / s (k b)
        have hα_ge1 : 1 ≤ α := (one_le_div (hs_pos (k b))).mpr (hs_anti hlt.le)
        have hα_le : α ≤ 10 / 9 := by
          dsimp only [α]
          exact (div_le_iff₀ (hs_pos (k b))).mpr (by nlinarith only [hs_le (k a), hs_ge1 (k b)])
        rw [line3_smul_eq_smul_translate (hs_pos (k a)).ne' (hs_pos (k b)).ne',
          lineDist_smul (hs_pos (k b))]
        have htr := lineDist_translate_ge ((α - 1) • (sec3Line (k a) (x a)).base)
          (sec3Line (k a) (x a)) (sec3Line (k b) (x b))
        have hnorm_base : ‖(sec3Line (k a) (x a)).base‖ = ‖x a‖ := by
          rw [sec3Line_base, norm_embedXY]
        have hnorm_w : ‖(α - 1) • (sec3Line (k a) (x a)).base‖ = (α - 1) * ‖x a‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by linarith), hnorm_base]
        have hxa_ge2 : 2 ≤ ‖x a‖ := by
          have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ seqA (k a) := by
            simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (one_le_seqA (k a))
          linarith [(mem_omegaSet_iff.mp haΩ).1]
        have hdiff_ge1 : 1 ≤ lineDist ((sec3Line (k a) (x a)).translate
            ((α - 1) • (sec3Line (k a) (x a)).base)) (sec3Line (k b) (x b)) := by
          rw [hnorm_w] at htr
          nlinarith only [hld, htr, hα_le, hxa_ge2]
        nlinarith only [hs_ge1 (k b), hdiff_ge1]
      rcases lt_trichotomy (k i) (k j) with hlt | heq | hgt
      · exact hcross_step hlt
      · rw [heq, lineDist_smul (hs_pos (k j))]
        have hp_lt : p (jIdx (k j)) < k j :=
          lt_of_le_of_lt (hseqM_ge_p (jIdx (k j))) (hjIdx_gt (hk_gtM₀ j))
        have hdist1 : 1 ≤ dist (x i) (x j) :=
          hsep (x i) (thinnedOmega_subset_lattice L M₀ (k i) (hxk i))
            (x j) (thinnedOmega_subset_lattice L M₀ (k j) (hxk j)) (fun h => hij (hx_inj h))
        have hld := (hp_spec (jIdx (k j))).2 hp_lt hp_lt (heq ▸ hx₁) hx₂ (Or.inl ⟨rfl, hdist1⟩)
        have h1m_pos : 0 < 1 - εs (jIdx (k j)) := by linarith [hεs_le (jIdx (k j))]
        have hmul : s (k j) * (1 - εs (jIdx (k j))) = 1 := by
          dsimp only [s]; field_simp [h1m_pos.ne']
        nlinarith only [hs_pos (k j), hld, hmul]
      · rw [lineDist_comm]; exact hcross_step hgt
  }
  have hA_perp : ∀ i, AxisPerpOA (P.cyl i).axis (A i) := fun i =>
    sec3Line_smul_axisPerpOA (k i) (x i) (hs_pos (k i)).ne'
  refine ⟨P, A, ?_, rfl, hA_perp, ?_, ?_⟩
  · rw [CylinderPacking.isNonParallel_iff]
    intro i j hij hpar
    rw [Line3.isParallel_iff] at hpar
    simp only [P, c, Line3.smul_dir] at hpar
    exact not_parallel_axes (hk_ge1 i) (hk_ge1 j)
      (thinnedOmega_subset_omegaSet L M₀ (k i) (hxk i))
      (thinnedOmega_subset_omegaSet L M₀ (k j) (hxk j))
      (fun h => hij (hx_inj h)) ((Line3.isParallel_iff _ _).mpr hpar)
  · intro i
    exact ⟨jIdx (k i) + 10, Nat.le_add_left 10 _, x i,
      thinnedOmega_subset_lattice L M₀ (k i) (hxk i), by simp only [A, s, εs]⟩
  · apply le_antisymm
    · set P2 := dualCirclePacking P A (fun i => (hA_perp i).intersects)
      refine (dual_density_bounds P A hA_perp).2.2.trans ?_
      rw [upperDensity2_def]
      set f : ℝ → ℝ := fun r =>
        (((Metric.ball (0 : R2) (r + 1 / 2) ∩ (L : Set R2)).ncard : ℝ) /
          (Real.pi * (r + 1 / 2) ^ 2)) * ((r + 1 / 2) / r) ^ 2 * (Real.pi / 4)
      have hf_lim : Filter.Tendsto f Filter.atTop (nhds (latticeDensity L * (Real.pi / 4))) := by
        have h1 : Filter.Tendsto
            (fun r : ℝ => ((Metric.ball (0 : R2) (r + 1 / 2) ∩ (L : Set R2)).ncard : ℝ) /
              (Real.pi * (r + 1 / 2) ^ 2)) Filter.atTop (nhds (latticeDensity L)) := by
          rw [latticeDensity_eq_inv_covolume L]
          exact (latticeDensity_tendsto L).comp
            (Filter.tendsto_atTop_add_const_right Filter.atTop (1 / 2 : ℝ) tendsto_id)
        have h2 : Filter.Tendsto (fun r : ℝ => ((r + 1 / 2) / r) ^ 2) Filter.atTop (nhds 1) := by
          have hr : Filter.Tendsto (fun r : ℝ => (1 : ℝ) + (1 / 2 : ℝ) * r⁻¹)
              Filter.atTop (nhds (1 + 0)) :=
            tendsto_const_nhds.add (by simpa using tendsto_inv_atTop_zero.const_mul (1 / 2 : ℝ))
          rw [add_zero] at hr
          have hr' : Filter.Tendsto (fun r : ℝ => (r + 1 / 2) / r) Filter.atTop (nhds 1) :=
            hr.congr' <| by
              filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr0
              field_simp [hr0.ne']
          simpa using hr'.pow 2
        simpa [f] using (h1.mul h2).mul tendsto_const_nhds
      have hle_ev : ∀ᶠ r : ℝ in Filter.atTop, ballRatio2 P2.union r ≤ f r := by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr
        let F : Set ℕ := {i : ℕ | (Metric.ball (0 : R2) r ∩ Metric.ball (A i) (1 / 2)).Nonempty}
        have hF_maps : Set.MapsTo x F (Metric.ball (0 : R2) (r + 1 / 2) ∩ (L : Set R2)) := by
          intro i ⟨z, hzr, hzA⟩
          refine ⟨?_, thinnedOmega_subset_lattice L M₀ (k i) (hxk i)⟩
          rw [Metric.mem_ball, dist_zero_right] at hzr ⊢
          rw [Metric.mem_ball, dist_comm] at hzA
          have htri : ‖A i‖ ≤ dist (A i) z + ‖z‖ := by
            simpa [dist_zero_right] using dist_triangle (A i) z (0 : R2)
          have hnorm_Ai : ‖A i‖ = s (k i) * ‖x i‖ := by
            dsimp only [A]; rw [norm_smul, Real.norm_of_nonneg (hs_pos (k i)).le]
          have hxi_le : ‖x i‖ ≤ ‖A i‖ := by
            rw [hnorm_Ai]; nlinarith only [hs_ge1 (k i), norm_nonneg (x i)]
          linarith
        have hballL_fin := finite_inter_lattice L
          (Metric.isBounded_ball (x := (0 : R2)) (r := r + 1 / 2))
        have hF_fin : F.Finite :=
          Set.Finite.of_finite_image (hballL_fin.subset hF_maps.image_subset) hx_inj.injOn
        have hF_card : F.ncard ≤ (Metric.ball (0 : R2) (r + 1 / 2) ∩ (L : Set R2)).ncard :=
          Set.ncard_le_ncard_of_injOn x hF_maps hx_inj.injOn hballL_fin
        have hsub : Metric.ball (0 : R2) r ∩ P2.union ⊆
            ⋃ i ∈ hF_fin.toFinset, Metric.ball (A i) (1 / 2) := by
          intro z ⟨hzr, hzU⟩
          rw [CirclePacking.union_def, Set.mem_iUnion] at hzU
          obtain ⟨i, hzi⟩ := hzU
          rw [dualCirclePacking_center, dualCirclePacking_radius] at hzi
          change z ∈ Metric.ball (A i) (1 / 2) at hzi
          exact Set.mem_iUnion₂.mpr ⟨i, hF_fin.mem_toFinset.mpr ⟨z, hzr, hzi⟩, hzi⟩
        have hvol_le : volume.real (Metric.ball (0 : R2) r ∩ P2.union) ≤
            (F.ncard : ℝ) * (Real.pi / 4) := by
          have hfin_u : volume (⋃ i ∈ hF_fin.toFinset, Metric.ball (A i) (1 / 2)) ≠ ⊤ :=
            ((measure_biUnion_finset_le _ _).trans_lt
              (ENNReal.sum_lt_top.mpr fun _ _ => measure_ball_lt_top)).ne
          have h1 := measureReal_mono hsub hfin_u
          have h2 : volume.real (⋃ i ∈ hF_fin.toFinset, Metric.ball (A i) (1 / 2)) ≤
              ∑ i ∈ hF_fin.toFinset, volume.real (Metric.ball (A i) (1 / 2)) := by
            simp_rw [Measure.real]
            rw [← ENNReal.toReal_sum fun _ _ => measure_ball_lt_top.ne]
            exact ENNReal.toReal_mono
              (ENNReal.sum_lt_top.mpr fun _ _ => measure_ball_lt_top).ne
              (measure_biUnion_finset_le _ _)
          have hsum : ∑ i ∈ hF_fin.toFinset, volume.real (Metric.ball (A i) (1 / 2)) =
              (F.ncard : ℝ) * (Real.pi / 4) := by
            have hrad : ∀ i, volume.real (Metric.ball (A i) (1 / 2)) = Real.pi / 4 := fun i => by
              rw [volume_real_ball_R2 (A i) (by norm_num)]; ring
            simp_rw [hrad, Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card F hF_fin]
          linarith
        rw [ballRatio2_def, volume_real_ball_R2 0 hr.le]
        have hcard_r : (F.ncard : ℝ) ≤
            ((Metric.ball (0 : R2) (r + 1 / 2) ∩ (L : Set R2)).ncard : ℝ) := by
          exact_mod_cast hF_card
        have hstep := div_le_div_of_nonneg_right
          (hvol_le.trans (mul_le_mul_of_nonneg_right hcard_r (by positivity)))
          (show 0 ≤ Real.pi * r ^ 2 by positivity)
        have hfeq : ((Metric.ball (0 : R2) (r + 1 / 2) ∩ (L : Set R2)).ncard : ℝ) * (Real.pi / 4) /
            (Real.pi * r ^ 2) = f r := by
          dsimp only [f]; field_simp [Real.pi_pos.ne', hr.ne', (show r + 1 / 2 ≠ 0 by linarith)]
        linarith
      have hls := Filter.limsup_le_limsup hle_ev
        (isCoboundedUnder_le_of_le Filter.atTop fun r => ballRatio2_nonneg P2.union r)
        hf_lim.isBoundedUnder_le
      rwa [hf_lim.limsup_eq] at hls
    · have hlb := upperDensity3_ge_of_thinnedOmega L M₀ P A hA_perp s hs_ge1 hs_lim
        (fun m hm y hy => by
          obtain ⟨i, hki, hxi⟩ := hcov m hm y hy
          exact ⟨i, by dsimp only [A]; rw [hki, hxi]⟩)
      have hrad : P.radius = 1 / 2 := rfl
      rw [hrad] at hlb
      linarith [show latticeDensity L * (Real.pi * (1 / 2 : ℝ) ^ 2) =
        latticeDensity L * (Real.pi / 4) by ring]

/-! ### Section 5: Corollary 3.9 — Kuperberg's Conjecture for Upper Density -/

/-- **Corollary 3.9**: There exists a non-parallel cylinder packing in `ℝ³` with 3D upper density
equal to `π / √12` (confirming Kuperberg's upper-density conjecture). -/
theorem kuperberg_conjecture_upper_density :
    ∃ P : CylinderPacking, P.IsNonParallel ∧ upperDensity3 P = Real.pi / Real.sqrt 12 := by
  let v₀ : R2 := mkR2 1 0
  let v₁ : R2 := mkR2 (1 / 2) (Real.sqrt 3 / 2)
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hdet : v₀ 0 * v₁ 1 - v₀ 1 * v₁ 0 ≠ 0 := by
    simp only [v₀, v₁, mkR2_apply_zero, mkR2_apply_one, one_mul, zero_mul, sub_zero]; positivity
  let b := mkR2Basis v₀ v₁ hdet
  let L : Submodule ℤ R2 := Submodule.span ℤ (Set.range b)
  have hsep : ∀ x₁ ∈ L, ∀ x₂ ∈ L, x₁ ≠ x₂ → 1 ≤ dist x₁ x₂ := by
    intro x₁ hx₁ x₂ hx₂ hne
    have hdiff : x₁ - x₂ ∈ L := L.sub_mem hx₁ hx₂
    rw [Submodule.mem_span_range_iff_exists_fun] at hdiff
    obtain ⟨c, hc⟩ := hdiff
    have hsum : (c 0 : ℝ) • v₀ + (c 1 : ℝ) • v₁ = x₁ - x₂ := by
      rw [Fin.sum_univ_two, mkR2Basis_apply_zero, mkR2Basis_apply_one] at hc
      rw [← hc]; ext i; simp [zsmul_eq_mul]
    have hc_ne : c 0 ≠ 0 ∨ c 1 ≠ 0 := by
      by_contra h0; push Not at h0; apply hne
      rw [h0.1, h0.2, Int.cast_zero, zero_smul, zero_smul, add_zero] at hsum
      exact sub_eq_zero.mp hsum.symm
    have hsq_int : (1 : ℤ) ≤ c 0 ^ 2 + c 0 * c 1 + c 1 ^ 2 := by
      have h4 : 4 * (c 0 ^ 2 + c 0 * c 1 + c 1 ^ 2) = (2 * c 0 + c 1) ^ 2 + 3 * c 1 ^ 2 := by ring
      rcases eq_or_ne (c 1) 0 with hc1 | hc1
      · have hc0 : c 0 ≠ 0 := hc_ne.resolve_right (not_not.mpr hc1)
        rw [hc1]; nlinarith only [sq_pos_of_ne_zero hc0]
      · have hc1_sq : 1 ≤ c 1 ^ 2 := by nlinarith only [sq_pos_of_ne_zero hc1]
        have hsq0 : 0 ≤ (2 * c 0 + c 1) ^ 2 := sq_nonneg _
        omega
    have hdist_sq : dist x₁ x₂ ^ 2 = ((c 0 : ℝ) ^ 2 + (c 0 : ℝ) * (c 1 : ℝ) + (c 1 : ℝ) ^ 2) := by
      rw [dist_eq_norm, ← hsum, norm_sq_R2]
      simp only [v₀, v₁, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkR2_apply_zero,
        mkR2_apply_one]
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith only [h3]
    have hsq_real : (1 : ℝ) ≤ dist x₁ x₂ ^ 2 := by rw [hdist_sq]; exact_mod_cast hsq_int
    nlinarith only [hsq_real, dist_nonneg (x := x₁) (y := x₂)]
  obtain ⟨P, _, hnp, _, _, _, hdens⟩ := thm_3_8_repaired L hsep
  refine ⟨P, hnp, ?_⟩
  have hcov : ZLattice.covolume L volume = Real.sqrt 3 / 2 := by
    rw [covolume_span_mkR2Basis v₀ v₁ hdet]
    simp only [v₀, v₁, mkR2_apply_zero, mkR2_apply_one, one_mul, zero_mul, sub_zero]
    exact abs_of_pos (by positivity)
  have hsqrt12 : Real.sqrt 12 = 2 * Real.sqrt 3 := by
    rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [hdens, latticeDensity_eq_inv_covolume L, hcov, hsqrt12]
  field_simp [hsqrt3_pos.ne']; ring

end Papers.arxiv_2310_06943
