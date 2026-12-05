module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bodo Manthey, Jesse van Rhijn,
   "Approximation Ineffectiveness of a Tour-Untangling Heuristic", arXiv:2302.11264 (v1),
   https://arxiv.org/abs/2302.11264. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_11264.Defs

import PaperLib.Geometry.Euclidean.AnnulusTrilateration

/-!
# Seven-Point Noncrossing Tour Counterexample and Section 3 Proof Errata

This module formalizes Section 3's seven-point noncrossing extension counterexample
(`\label{lemma:counterexample}`, lines 452–553) of Bodo Manthey and Jesse van Rhijn,
*"Approximation Ineffectiveness of a Tour-Untangling Heuristic"* (`arXiv:2302.11264v1`), together
with compiling Lean counterexamples and repaired bounds for proof discrepancies in Section 3, in
Lean with standard axioms:

* **Non-monotonicity of worst noncrossing tours** (`theorem_counterexample`): an explicit
  injective configuration `x : Fin 7 → EuclideanSpace ℝ (Fin 2)` (with `x 0` at the centroid of an
  equilateral triangle `x 1, x 2, x 3` of side `1`, and three outer points `x 4, x 5, x 6` obtained
  by $120^\circ$ rotation from `x 4 = x 2 + (100, -1)`), a six-point noncrossing tour `σ₆` on
  `{x 1, ..., x 6}` of length `3 * √10001 + 3 * √9802 > 597`, and a proof that every seven-point
  noncrossing tour `τ` has length strictly less than `597`, hence strictly less than that of `σ₆`.
* **Section 3 proof errata witnesses and repaired bounds**:
  - `counterexample_dist_center_far`: shows that in the `7`-point construction (`L = 100`), the
    central distance satisfies `dist (x 0) (x 4) < 100 - 1 / (4 * Real.sqrt 3)` (contradicting the
    paper's formula `L - 1/(4√3) + o(1)`), and proves the sharp asymptotic `L - 1 / 2 + o(1)`.
  - `counterexample_strip_width_gap`: shows that for `n = 15`, `α = 10`, `c = 1 / 10`, and
    `k = n / 10 = 1`, strips of width `α * (1 - 2 * c) / n = 8 / 15` leave a nonempty uncovered
    sub-rectangle `[19/30, 9/10] × [1/10, 1] ⊆ C₆` of positive area `6 / 25`, while strip width
    `(1 - 2 * c) / k` partitions `C₆` completely for every `k ≥ 1`.
  - `counterexample_conditioning_n155`: shows that for `n = 155` and `c = 1 / 10`, conditioning
    on at least `31` points in each of the five pairwise-disjoint interior regions `C₁°, ..., C₅°`
    forces `C₆` to contain `0` points, so the `C₆` strip pair distance vanishes identically.

## Main declarations

* `Papers.arxiv_2302_11264.theorem_counterexample`.
* `Papers.arxiv_2302_11264.counterexample_dist_center_far`.
* `Papers.arxiv_2302_11264.counterexample_strip_width_gap`.
* `Papers.arxiv_2302_11264.counterexample_conditioning_n155`.

## Source correspondence

* `main.tex`, Section 3 (`Average Case`, `arXiv:2302.11264v1`):
  - `\label{lemma:counterexample}` (lines 452–553): `theorem_counterexample`.
  - Lines 473 and 547–548 (`d(x, u) = L - 1/(4√3) + o(1)`): `counterexample_dist_center_far`.
  - Lines 863–866 (strip width `α (1 - 2c) / n` with `k = ⌊n / α⌋`):
    `counterexample_strip_width_gap`.
  - Lines 869–886 and 921–955 (conditioning on `≥ 31` points in `C₁, ..., C₅` for `n = 155`):
    `counterexample_conditioning_n155`.

## Formalization Notes

* Line 473 (and lines 483, 547–548) of `main.tex`
  (`arXiv:2302.11264v1`) states `d(x, u) = L - 1/(4√3) + o(1)` instead of `L - 1/2 + o(1)`
  (`counterexample_dist_center_far`); the inequality `< 6L - 3 + o(1)` remains true for large `L`
  since `6L - 3.5 - 1/2 + 1/√3 = 6L - 4 + 1/√3 < 6L - 3`.
* Lines 863–866 state `k = ⌊n / α⌋` strips of width `α (1 - 2c) / n`, which under-covers `C₆` when
  `α ∤ n` (`counterexample_strip_width_gap`); using width `(1 - 2c) / k` fixes this.
* Lines 869–886 condition on `|Cᵢ ∩ X| ≥ 31` for `i = 1, ..., 5`, which forces `C₆ ∩ X = ∅` at
  `n = 155` (`counterexample_conditioning_n155`), and is benign for large `n`.
-/

@[expose] public section

namespace Papers.arxiv_2302_11264

/-! ### 1. Seven-point planar geometry and $120^\circ$ rotation symmetry -/

section CounterexampleGeometry

/-- Auxiliary shorthand for `Real.sqrt 3`. -/
noncomputable def s3 : ℝ := Real.sqrt 3

private lemma s3_sq : s3 ^ 2 = 3 := by
  dsimp [s3]
  exact Real.sq_sqrt (by norm_num)

private lemma s3_pos : 0 < s3 := by
  dsimp [s3]
  exact Real.sqrt_pos.mpr (by norm_num)

private lemma s3_gt : (1.732 : ℝ) < s3 := by
  dsimp [s3]
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.732)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma s3_lt : s3 < 1.733 := by
  dsimp [s3]
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.733)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma fin2_dist_sq (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

private noncomputable def ceCoordLin (c₀ c₁ : ℝ) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ where
  toFun p := c₀ * p 0 + c₁ * p 1
  map_add' p q := by simp only [PiLp.add_apply]; ring
  map_smul' r p := by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private lemma ceCoordLin_apply (c₀ c₁ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    ceCoordLin c₀ c₁ p = c₀ * p 0 + c₁ * p 1 := rfl

/-- Counterclockwise rotation by `2π / 3` (`120°`) about the origin in `ℝ²`. -/
noncomputable def rot120Lin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := WithLp.toLp 2 ![-(1 / 2 : ℝ) * p 0 - s3 / 2 * p 1, s3 / 2 * p 0 - (1 / 2 : ℝ) * p 1]
  map_add' p q := by
    ext i
    fin_cases i <;> simp [PiLp.add_apply] <;> ring
  map_smul' r p := by
    ext i
    fin_cases i <;> simp [PiLp.smul_apply, smul_eq_mul] <;> ring

private lemma rot120Lin_apply0 (p : EuclideanSpace ℝ (Fin 2)) :
    rot120Lin p 0 = -(1 / 2 : ℝ) * p 0 - s3 / 2 * p 1 := by
  simp [rot120Lin]

private lemma rot120Lin_apply1 (p : EuclideanSpace ℝ (Fin 2)) :
    rot120Lin p 1 = s3 / 2 * p 0 - (1 / 2 : ℝ) * p 1 := by
  simp [rot120Lin]

private lemma dist_rot120Lin (p q : EuclideanSpace ℝ (Fin 2)) :
    dist (rot120Lin p) (rot120Lin q) = dist p q := by
  have hs := s3_sq
  have hsq : dist (rot120Lin p) (rot120Lin q) ^ 2 = dist p q ^ 2 := by
    rw [fin2_dist_sq, fin2_dist_sq, rot120Lin_apply0, rot120Lin_apply0,
      rot120Lin_apply1, rot120Lin_apply1]
    linear_combination (((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) / 4) * hs
  nlinarith [dist_nonneg (x := rot120Lin p) (y := rot120Lin q), dist_nonneg (x := p) (y := q)]

private lemma rot120Lin_cubed (p : EuclideanSpace ℝ (Fin 2)) :
    rot120Lin (rot120Lin (rot120Lin p)) = p := by
  have hs := s3_sq
  rw [PiLp.ext_iff]
  intro i
  fin_cases i
  · change rot120Lin (rot120Lin (rot120Lin p)) 0 = p 0
    simp only [rot120Lin_apply0, rot120Lin_apply1]
    linear_combination ((3 / 8 : ℝ) * p 0 + (1 / 8 : ℝ) * s3 * p 1) * hs
  · change rot120Lin (rot120Lin (rot120Lin p)) 1 = p 1
    simp only [rot120Lin_apply0, rot120Lin_apply1]
    linear_combination (-(1 / 8 : ℝ) * s3 * p 0 + (3 / 8 : ℝ) * p 1) * hs

private lemma rot120Lin_injective : Function.Injective rot120Lin := by
  intro p q hpq
  have h3 := congrArg (fun z ↦ rot120Lin (rot120Lin z)) hpq
  simpa [rot120Lin_cubed] using h3

private lemma rot120Lin_image_segment (u v : EuclideanSpace ℝ (Fin 2)) :
    rot120Lin '' segment ℝ u v = segment ℝ (rot120Lin u) (rot120Lin v) := by
  ext y
  simp only [Set.mem_image, segment_eq_image, Set.mem_Icc]
  constructor
  · rintro ⟨p, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨t, ht, ?_⟩
    rw [map_add, map_smul, map_smul]
  · rintro ⟨t, ht, rfl⟩
    refine ⟨(1 - t) • u + t • v, ⟨t, ht, rfl⟩, ?_⟩
    rw [map_add, map_smul, map_smul]

private lemma segmentsNoncrossing_rot120Lin {u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin 2)} :
    EuclideanGeometry.SegmentsNoncrossing (rot120Lin u₁) (rot120Lin v₁)
        (rot120Lin u₂) (rot120Lin v₂) ↔
      EuclideanGeometry.SegmentsNoncrossing u₁ v₁ u₂ v₂ := by
  rw [EuclideanGeometry.segmentsNoncrossing_iff, EuclideanGeometry.segmentsNoncrossing_iff]
  constructor
  · intro h p ⟨hp₁, hp₂⟩
    have himg : rot120Lin p ∈ segment ℝ (rot120Lin u₁) (rot120Lin v₁) ∩
        segment ℝ (rot120Lin u₂) (rot120Lin v₂) := by
      rw [← rot120Lin_image_segment, ← rot120Lin_image_segment]
      exact ⟨⟨p, hp₁, rfl⟩, ⟨p, hp₂, rfl⟩⟩
    rcases h himg with ⟨h1, h2⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2 ⊢
    exact ⟨h1.elim (fun e ↦ Or.inl (rot120Lin_injective e))
        (fun e ↦ Or.inr (rot120Lin_injective e)),
      h2.elim (fun e ↦ Or.inl (rot120Lin_injective e))
        (fun e ↦ Or.inr (rot120Lin_injective e))⟩
  · intro h p ⟨hp₁, hp₂⟩
    have hp₁' : p ∈ rot120Lin '' segment ℝ u₁ v₁ := by
      rw [rot120Lin_image_segment]; exact hp₁
    have hp₂' : p ∈ rot120Lin '' segment ℝ u₂ v₂ := by
      rw [rot120Lin_image_segment]; exact hp₂
    rcases hp₁' with ⟨p₁, hp₁s, rfl⟩
    rcases hp₂' with ⟨p₂, hp₂s, hp2eq⟩
    have hpeq : p₁ = p₂ := rot120Lin_injective hp2eq.symm
    subst hpeq
    rcases h ⟨hp₁s, hp₂s⟩ with ⟨h1, h2⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2 ⊢
    exact ⟨h1.elim (fun e ↦ Or.inl (congrArg rot120Lin e)) (fun e ↦ Or.inr (congrArg rot120Lin e)),
      h2.elim (fun e ↦ Or.inl (congrArg rot120Lin e)) (fun e ↦ Or.inr (congrArg rot120Lin e))⟩

/-- Far point `u(L) = (L - 1/2, -1 - 1/(2√3))` in the seven-point counterexample construction. -/
noncomputable def ceU (L : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![L - 1 / 2, -(1 : ℝ) - 1 / (2 * s3)]

/-- The seven planar points `x, a, b, c, u, v, w` (`Fin 7`) of Manthey–van Rhijn
(`main.tex`, lines 459–475) with `L = 100`. -/
noncomputable def cePt : Fin 7 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![0, 0]
  | 1 => WithLp.toLp 2 ![0, 1 / s3]
  | 2 => WithLp.toLp 2 ![-(1 / 2 : ℝ), -(1 / (2 * s3))]
  | 3 => WithLp.toLp 2 ![(1 / 2 : ℝ), -(1 / (2 * s3))]
  | 4 => ceU 100
  | 5 => rot120Lin (ceU 100)
  | 6 => rot120Lin (rot120Lin (ceU 100))

private def rotPerm : Equiv.Perm (Fin 7) where
  toFun
    | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 1 | 4 => 5 | 5 => 6 | 6 => 4
  invFun
    | 0 => 0 | 1 => 3 | 2 => 1 | 3 => 2 | 4 => 6 | 5 => 4 | 6 => 5
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private lemma cePt_rotPerm (i : Fin 7) : cePt (rotPerm i) = rot120Lin (cePt i) := by
  have hs := s3_sq
  have hsne : s3 ≠ 0 := s3_pos.ne'
  fin_cases i
  · rw [PiLp.ext_iff]; intro k; fin_cases k
    · change cePt 0 0 = rot120Lin (cePt 0) 0; rw [rot120Lin_apply0]; simp [cePt]
    · change cePt 0 1 = rot120Lin (cePt 0) 1; rw [rot120Lin_apply1]; simp [cePt]
  · rw [PiLp.ext_iff]; intro k; fin_cases k
    · change cePt 2 0 = rot120Lin (cePt 1) 0
      rw [rot120Lin_apply0]; simp [cePt]; field_simp [hsne]
    · change cePt 2 1 = rot120Lin (cePt 1) 1
      rw [rot120Lin_apply1]; simp [cePt]; field_simp [hsne]
  · rw [PiLp.ext_iff]; intro k; fin_cases k
    · change cePt 3 0 = rot120Lin (cePt 2) 0
      rw [rot120Lin_apply0]; simp [cePt]; field_simp [hsne]; ring
    · change cePt 3 1 = rot120Lin (cePt 2) 1
      rw [rot120Lin_apply1]; simp [cePt]; field_simp [hsne]; linarith
  · rw [PiLp.ext_iff]; intro k; fin_cases k
    · change cePt 1 0 = rot120Lin (cePt 3) 0
      rw [rot120Lin_apply0]; simp [cePt]; field_simp [hsne]; ring
    · change cePt 1 1 = rot120Lin (cePt 3) 1
      rw [rot120Lin_apply1]; simp [cePt]; field_simp [hsne]; linarith
  · rfl
  · rfl
  · change cePt 4 = rot120Lin (rot120Lin (rot120Lin (cePt 4)))
    exact (rot120Lin_cubed (cePt 4)).symm

private lemma cePt_4_coords :
    cePt 4 0 = (199 / 2 : ℝ) ∧ cePt 4 1 = -(1 : ℝ) - 1 / (2 * s3) := by
  simp [cePt, ceU]; norm_num

private lemma cePt_5_coords :
    cePt 5 0 = -(199 / 4 : ℝ) + s3 / 2 + 1 / 4 ∧
    cePt 5 1 = (199 / 4 : ℝ) * s3 + 1 / 2 + 1 / (4 * s3) := by
  have hs := s3_sq
  have hsne : s3 ≠ 0 := s3_pos.ne'
  change rot120Lin (cePt 4) 0 = _ ∧ rot120Lin (cePt 4) 1 = _
  rw [rot120Lin_apply0, rot120Lin_apply1, cePt_4_coords.1, cePt_4_coords.2]
  constructor
  · field_simp [hsne]; linarith
  · ring

private lemma cePt_6_coords :
    cePt 6 0 = -(100 : ℝ) / 2 - s3 / 2 ∧
    cePt 6 1 = -(397 / 8 : ℝ) * s3 + 1 / 2 - 1 / (8 * s3) := by
  have hs := s3_sq
  have hsne : s3 ≠ 0 := s3_pos.ne'
  change rot120Lin (cePt 5) 0 = _ ∧ rot120Lin (cePt 5) 1 = _
  rw [rot120Lin_apply0, rot120Lin_apply1, cePt_5_coords.1, cePt_5_coords.2]
  constructor
  · field_simp [hsne]; linarith
  · linear_combination (1 / 4 : ℝ) * hs

end CounterexampleGeometry

/-! ### 2. Six-point noncrossing tour `σ₆`, lower bound, and distance bounds -/

section SixPointTourAndDistances

private lemma cePt_dist_01 : dist (cePt 0) (cePt 1) = 1 / s3 := by
  have hsq : dist (cePt 0) (cePt 1) ^ 2 = (1 / s3) ^ 2 := by
    rw [fin2_dist_sq]; simp [cePt]
  nlinarith [dist_nonneg (x := cePt 0) (y := cePt 1), div_pos one_pos s3_pos]

private lemma cePt_dist_23 : dist (cePt 2) (cePt 3) = 1 := by
  have hsq : dist (cePt 2) (cePt 3) ^ 2 = 1 ^ 2 := by
    rw [fin2_dist_sq]; simp [cePt]; norm_num
  nlinarith [dist_nonneg (x := cePt 2) (y := cePt 3)]

private lemma cePt_dist_24_sq : dist (cePt 2) (cePt 4) ^ 2 = 10001 := by
  rw [fin2_dist_sq, cePt_4_coords.1, cePt_4_coords.2]
  have h20 : cePt 2 0 = -(1 / 2 : ℝ) := by simp [cePt]
  have h21 : cePt 2 1 = -(1 / (2 * s3)) := by simp [cePt]
  rw [h20, h21]
  ring

private lemma cePt_dist_34_sq : dist (cePt 3) (cePt 4) ^ 2 = 9802 := by
  rw [fin2_dist_sq, cePt_4_coords.1, cePt_4_coords.2]
  have h30 : cePt 3 0 = (1 / 2 : ℝ) := by simp [cePt]
  have h31 : cePt 3 1 = -(1 / (2 * s3)) := by simp [cePt]
  rw [h30, h31]
  ring

private lemma cePt_dist_14_sq : dist (cePt 1) (cePt 4) ^ 2 = 9902 + s3 := by
  have hs := s3_sq
  have hs3 : s3 ^ 3 = 3 * s3 := by linear_combination s3 * hs
  have hsne : s3 ≠ 0 := s3_pos.ne'
  rw [fin2_dist_sq, cePt_4_coords.1, cePt_4_coords.2]
  have h10 : cePt 1 0 = 0 := by simp [cePt]
  have h11 : cePt 1 1 = 1 / s3 := by simp [cePt]
  rw [h10, h11]
  field_simp [hsne]
  linarith

private lemma cePt_dist_04_sq : dist (cePt 0) (cePt 4) ^ 2 = 9901 + 1 / 3 + s3 / 3 := by
  have hs := s3_sq
  have hs3 : s3 ^ 3 = 3 * s3 := by linear_combination s3 * hs
  have hsne : s3 ≠ 0 := s3_pos.ne'
  rw [fin2_dist_sq, cePt_4_coords.1, cePt_4_coords.2]
  have h00 : cePt 0 0 = 0 := by simp [cePt]
  have h01 : cePt 0 1 = 0 := by simp [cePt]
  rw [h00, h01]
  field_simp [hsne]
  linarith

private lemma cePt_dist_04_lt : dist (cePt 0) (cePt 4) < 99.52 := by
  have hlt : dist (cePt 0) (cePt 4) ^ 2 < 99.52 ^ 2 := by
    rw [cePt_dist_04_sq]
    linarith [s3_lt]
  nlinarith [dist_nonneg (x := cePt 0) (y := cePt 4)]

private lemma cePt_dist_14_lt : dist (cePt 1) (cePt 4) < 99.52 := by
  have hlt : dist (cePt 1) (cePt 4) ^ 2 < 99.52 ^ 2 := by
    rw [cePt_dist_14_sq]
    linarith [s3_lt]
  nlinarith [dist_nonneg (x := cePt 1) (y := cePt 4)]

private lemma cePt_dist_24_gt : (100 : ℝ) < dist (cePt 2) (cePt 4) := by
  have hgt : (100 : ℝ) ^ 2 < dist (cePt 2) (cePt 4) ^ 2 := by
    rw [cePt_dist_24_sq]; norm_num
  nlinarith [dist_nonneg (x := cePt 2) (y := cePt 4)]

private lemma cePt_dist_24_lt : dist (cePt 2) (cePt 4) < 100.01 := by
  have hlt : dist (cePt 2) (cePt 4) ^ 2 < 100.01 ^ 2 := by
    rw [cePt_dist_24_sq]; norm_num
  nlinarith [dist_nonneg (x := cePt 2) (y := cePt 4)]

private lemma cePt_dist_34_gt : (99 : ℝ) < dist (cePt 3) (cePt 4) := by
  have hgt : (99 : ℝ) ^ 2 < dist (cePt 3) (cePt 4) ^ 2 := by
    rw [cePt_dist_34_sq]; norm_num
  nlinarith [dist_nonneg (x := cePt 3) (y := cePt 4)]

private lemma cePt_dist_34_lt : dist (cePt 3) (cePt 4) < 99.01 := by
  have hlt : dist (cePt 3) (cePt 4) ^ 2 < 99.01 ^ 2 := by
    rw [cePt_dist_34_sq]; norm_num
  nlinarith [dist_nonneg (x := cePt 3) (y := cePt 4)]

private lemma cePt_dist_01_lt : dist (cePt 0) (cePt 1) < 0.58 := by
  rw [cePt_dist_01, div_lt_iff₀ s3_pos]
  nlinarith [s3_gt]

private lemma cePt_dist_45_sq : dist (cePt 4) (cePt 5) ^ 2 = 3 * dist (cePt 0) (cePt 4) ^ 2 := by
  have hs := s3_sq
  have h5 : cePt 5 = rot120Lin (cePt 4) := rfl
  have h00 : cePt 0 0 = 0 := by simp [cePt]
  have h01 : cePt 0 1 = 0 := by simp [cePt]
  rw [h5, fin2_dist_sq, fin2_dist_sq, rot120Lin_apply0, rot120Lin_apply1, h00, h01]
  linear_combination ((1 / 4 : ℝ) * ((cePt 4 0) ^ 2 + (cePt 4 1) ^ 2)) * hs

private lemma cePt_dist_45_lt : dist (cePt 4) (cePt 5) < 173 := by
  have h04 : dist (cePt 0) (cePt 4) < 99.52 := cePt_dist_04_lt
  have hsq_lt : dist (cePt 4) (cePt 5) ^ 2 < 173 ^ 2 := by
    rw [cePt_dist_45_sq]
    nlinarith [dist_nonneg (x := cePt 0) (y := cePt 4)]
  nlinarith [dist_nonneg (x := cePt 4) (y := cePt 5)]

private lemma cePt_dist_rotPerm (i j : Fin 7) :
    dist (cePt (rotPerm i)) (cePt (rotPerm j)) = dist (cePt i) (cePt j) := by
  rw [cePt_rotPerm, cePt_rotPerm, dist_rot120Lin]

private lemma cePt_dist_eq_of_rot {a b a' b' : Fin 7}
    (ha : rotPerm a = a') (hb : rotPerm b = b') :
    dist (cePt a') (cePt b') = dist (cePt a) (cePt b) := by
  rw [← ha, ← hb, cePt_dist_rotPerm]

private lemma cePt_dist_04_pos : 0 < dist (cePt 0) (cePt 4) := by
  have := cePt_dist_04_sq
  have := s3_pos
  nlinarith [dist_nonneg (x := cePt 0) (y := cePt 4)]

private lemma cePt_dist_45_pos : 0 < dist (cePt 4) (cePt 5) := by
  have h04 := cePt_dist_04_pos
  have hsq := cePt_dist_45_sq
  nlinarith [dist_nonneg (x := cePt 4) (y := cePt 5)]

private lemma cePt_injective : Function.Injective cePt := by
  intro i j hij
  have hr01 : dist (cePt 0) (cePt 1) = 1 / s3 := cePt_dist_01
  have hr02 : dist (cePt 0) (cePt 2) = 1 / s3 :=
    (cePt_dist_eq_of_rot (a := 0) (b := 1) (a' := 0) (b' := 2) rfl rfl).trans hr01
  have hr03 : dist (cePt 0) (cePt 3) = 1 / s3 :=
    (cePt_dist_eq_of_rot (a := 0) (b := 2) (a' := 0) (b' := 3) rfl rfl).trans hr02
  have hr04 : 99 < dist (cePt 0) (cePt 4) := by
    have hgt : (99 : ℝ) ^ 2 < dist (cePt 0) (cePt 4) ^ 2 := by
      rw [cePt_dist_04_sq]; linarith [s3_pos]
    nlinarith [dist_nonneg (x := cePt 0) (y := cePt 4)]
  have hr05 : 99 < dist (cePt 0) (cePt 5) := by
    rwa [cePt_dist_eq_of_rot (a := 0) (b := 4) (a' := 0) (b' := 5) rfl rfl]
  have hr06 : 99 < dist (cePt 0) (cePt 6) := by
    rwa [cePt_dist_eq_of_rot (a := 0) (b := 5) (a' := 0) (b' := 6) rfl rfl]
  have hs_lt : 1 / s3 < 1 := by rw [div_lt_one s3_pos]; linarith [s3_gt]
  have hs_pos : 0 < 1 / s3 := div_pos one_pos s3_pos
  have h13 : dist (cePt 1) (cePt 3) = 1 :=
    (dist_comm (cePt 1) (cePt 3)).trans
      ((cePt_dist_eq_of_rot (a := 2) (b := 3) (a' := 3) (b' := 1) rfl rfl).trans cePt_dist_23)
  have h12 : dist (cePt 1) (cePt 2) = 1 :=
    (cePt_dist_eq_of_rot (a := 3) (b := 1) (a' := 1) (b' := 2) rfl rfl).trans
      ((dist_comm (cePt 3) (cePt 1)).trans h13)
  have h56 : 0 < dist (cePt 5) (cePt 6) := by
    rw [cePt_dist_eq_of_rot (a := 4) (b := 5) (a' := 5) (b' := 6) rfl rfl]; exact cePt_dist_45_pos
  have h46 : 0 < dist (cePt 4) (cePt 6) := by
    rw [cePt_dist_eq_of_rot (a := 6) (b := 5) (a' := 4) (b' := 6) rfl rfl, dist_comm]; exact h56
  have hd : dist (cePt 0) (cePt i) = dist (cePt 0) (cePt j) := congrArg (dist (cePt 0)) hij
  generalize hP : cePt = P at hij
  fin_cases i <;> fin_cases j
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hij hd ⊢
  all_goals first
    | (exfalso; simp only [dist_self] at hd; linarith)
    | (exfalso; subst hP
       have hzero := dist_eq_zero.mpr hij
       have hsymm : _ = (0 : ℝ) := (dist_comm _ _).trans hzero
       linarith [cePt_dist_23, cePt_dist_45_pos])

private noncomputable def cePt6 : Fin 6 → EuclideanSpace ℝ (Fin 2) :=
  fun i ↦ cePt i.succ

private lemma cePt_comp_succAbove_zero : cePt ∘ (0 : Fin 7).succAbove = cePt6 := by
  ext i k
  rfl

private def σ₆ : Equiv.Perm (Fin 6) where
  toFun
    | 0 => 0 | 1 => 4 | 2 => 2 | 3 => 3 | 4 => 1 | 5 => 5
  invFun
    | 0 => 0 | 1 => 4 | 2 => 2 | 3 => 3 | 4 => 1 | 5 => 5
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private lemma cePt_nc_rotPerm {a b c d : Fin 7}
    (h : EuclideanGeometry.SegmentsNoncrossing (cePt a) (cePt b) (cePt c) (cePt d)) :
    EuclideanGeometry.SegmentsNoncrossing
      (cePt (rotPerm a)) (cePt (rotPerm b)) (cePt (rotPerm c)) (cePt (rotPerm d)) := by
  rw [cePt_rotPerm, cePt_rotPerm, cePt_rotPerm, cePt_rotPerm]
  exact segmentsNoncrossing_rot120Lin.mpr h

private lemma cePt_nc_15_53 :
    EuclideanGeometry.SegmentsNoncrossing (cePt 1) (cePt 5) (cePt 5) (cePt 3) := by
  have hcross : EuclideanGeometry.planarCross (cePt 1 - cePt 5) (cePt 3 - cePt 5) ≠ 0 := by
    intro hzero
    rw [EuclideanGeometry.planarCross_def] at hzero
    simp only [PiLp.sub_apply] at hzero
    have h10 : cePt 1 0 = 0 := by simp [cePt]
    have h11 : cePt 1 1 = 1 / s3 := by simp [cePt]
    have h30 : cePt 3 0 = 1 / 2 := by simp [cePt]
    have h31 : cePt 3 1 = -(1 / (2 * s3)) := by simp [cePt]
    rw [h10, h11, h30, h31, cePt_5_coords.1, cePt_5_coords.2] at hzero
    have hsne : s3 ≠ 0 := s3_pos.ne'
    have hmul : 8 * s3 *
        ((0 - (-(199 / 4 : ℝ) + s3 / 2 + 1 / 4)) *
            (-(1 / (2 * s3)) - ((199 / 4 : ℝ) * s3 + 1 / 2 + 1 / (4 * s3))) -
          (1 / s3 - ((199 / 4 : ℝ) * s3 + 1 / 2 + 1 / (4 * s3))) *
            (1 / 2 - (-(199 / 4 : ℝ) + s3 / 2 + 1 / 4))) = 0 := by
      rw [hzero, mul_zero]
    field_simp [hsne] at hmul
    have hlin : 512 * s3 = 0 := by linear_combination hmul - (12736 : ℝ) * s3_sq
    linarith [s3_pos]
  exact (EuclideanGeometry.segmentsNoncrossing_of_not_collinear_shared
    ((EuclideanGeometry.planarCross_ne_zero_iff_not_collinear _ _ _).mp hcross)).2.swap_left

private lemma cePt_nc_53_34 :
    EuclideanGeometry.SegmentsNoncrossing (cePt 5) (cePt 3) (cePt 3) (cePt 4) := by
  have h4 : ceCoordLin 0 1 (cePt 4) < ceCoordLin 0 1 (cePt 3) := by
    rw [ceCoordLin_apply, ceCoordLin_apply, cePt_4_coords.2]
    have h31 : cePt 3 1 = -(1 / (2 * s3)) := by simp [cePt]
    rw [h31]; linarith
  have h5 : ceCoordLin 0 1 (cePt 3) < ceCoordLin 0 1 (cePt 5) := by
    rw [ceCoordLin_apply, ceCoordLin_apply, cePt_5_coords.2]
    have h31 : cePt 3 1 = -(1 / (2 * s3)) := by simp [cePt]
    rw [h31]
    have hpos1 : 0 < 1 / (2 * s3) := div_pos one_pos (mul_pos two_pos s3_pos)
    have hpos2 : 0 < 1 / (4 * s3) := div_pos one_pos (mul_pos (by norm_num) s3_pos)
    linarith [s3_pos]
  exact (EuclideanGeometry.segmentsNoncrossing_of_linearFunctional_lt_shared
    (ceCoordLin 0 1) h4 h5).2.symm.swap_left

private lemma cePt_nc_15_34 :
    EuclideanGeometry.SegmentsNoncrossing (cePt 1) (cePt 5) (cePt 3) (cePt 4) := by
  refine (EuclideanGeometry.segmentsNoncrossing_of_linearFunctional_lt (ceCoordLin 1 0) ?_).2
  rw [ceCoordLin_apply, ceCoordLin_apply, ceCoordLin_apply, ceCoordLin_apply,
    cePt_5_coords.1, cePt_4_coords.1]
  have h10 : cePt 1 0 = 0 := by simp [cePt]
  have h30 : cePt 3 0 = 1 / 2 := by simp [cePt]
  rw [h10, h30]
  simp only [one_mul, zero_mul, add_zero]
  have hlt : -(199 / 4 : ℝ) + s3 / 2 + 1 / 4 < 0 := by linarith [s3_lt]
  rw [max_eq_left hlt.le, min_eq_left (by norm_num)]
  norm_num

private lemma cePt_nc_42_15 :
    EuclideanGeometry.SegmentsNoncrossing (cePt 4) (cePt 2) (cePt 1) (cePt 5) := by
  refine (EuclideanGeometry.segmentsNoncrossing_of_linearFunctional_lt (ceCoordLin 0 1) ?_).2
  rw [ceCoordLin_apply, ceCoordLin_apply, ceCoordLin_apply, ceCoordLin_apply,
    cePt_4_coords.2, cePt_5_coords.2]
  have h21 : cePt 2 1 = -(1 / (2 * s3)) := by simp [cePt]
  have h11 : cePt 1 1 = 1 / s3 := by simp [cePt]
  rw [h21, h11]
  simp only [zero_mul, one_mul, zero_add]
  have hpos1 : 0 < 1 / (2 * s3) := div_pos one_pos (mul_pos two_pos s3_pos)
  have hpos2 : 0 < 1 / s3 := div_pos one_pos s3_pos
  have hpos3 : 0 < 1 / (4 * s3) := div_pos one_pos (mul_pos (by norm_num) s3_pos)
  have hlt1 : -(1 : ℝ) - 1 / (2 * s3) < -(1 / (2 * s3)) := by linarith
  have hlt2 : 1 / s3 < (199 / 4 : ℝ) * s3 + 1 / 2 + 1 / (4 * s3) := by
    have : 1 / s3 < 1 := by rw [div_lt_one s3_pos]; linarith [s3_gt]
    linarith [s3_gt]
  rw [max_eq_right hlt1.le, min_eq_left hlt2.le]
  linarith

private lemma cePt_nc_42_53 :
    EuclideanGeometry.SegmentsNoncrossing (cePt 4) (cePt 2) (cePt 5) (cePt 3) := by
  refine (EuclideanGeometry.segmentsNoncrossing_of_linearFunctional_lt (ceCoordLin 1 100) ?_).2
  rw [ceCoordLin_apply, ceCoordLin_apply, ceCoordLin_apply, ceCoordLin_apply,
    cePt_4_coords.1, cePt_4_coords.2, cePt_5_coords.1, cePt_5_coords.2]
  have h20 : cePt 2 0 = -(1 / 2 : ℝ) := by simp [cePt]
  have h21 : cePt 2 1 = -(1 / (2 * s3)) := by simp [cePt]
  have h30 : cePt 3 0 = 1 / 2 := by simp [cePt]
  have h31 : cePt 3 1 = -(1 / (2 * s3)) := by simp [cePt]
  rw [h20, h21, h30, h31]
  have hpos3 : 0 < 1 / (4 * s3) := div_pos one_pos (mul_pos (by norm_num) s3_pos)
  have hlt : 1 / 2 + 100 * -(1 / (2 * s3)) <
      -(199 / 4 : ℝ) + s3 / 2 + 1 / 4 + 100 * ((199 / 4 : ℝ) * s3 + 1 / 2 + 1 / (4 * s3)) := by
    have : 100 * -(1 / (2 * s3)) < 0 := by
      have : 0 < 1 / (2 * s3) := div_pos one_pos (mul_pos two_pos s3_pos)
      linarith
    linarith [s3_gt]
  have heq : 1 * (199 / 2 : ℝ) + 100 * (-(1 : ℝ) - 1 / (2 * s3)) =
      1 * -(1 / 2 : ℝ) + 100 * -(1 / (2 * s3)) := by ring
  rw [heq, max_self, min_eq_right (by linarith)]
  linarith

private def edge6 (i : Fin 6) : Fin 7 × Fin 7 :=
  ((σ₆ i).succ, (σ₆ ⟨(i.1 + 1) % 6, Nat.mod_lt _ (by omega)⟩).succ)

private lemma cePt_nc_of_rot {a b c d a' b' c' d' : Fin 7}
    (h : EuclideanGeometry.SegmentsNoncrossing (cePt a) (cePt b) (cePt c) (cePt d))
    (ha : rotPerm a = a') (hb : rotPerm b = b') (hc : rotPerm c = c') (hd : rotPerm d = d') :
    EuclideanGeometry.SegmentsNoncrossing (cePt a') (cePt b') (cePt c') (cePt d') := by
  rw [← ha, ← hb, ← hc, ← hd]
  exact cePt_nc_rotPerm h

private lemma cePt_nc_26_61 :
    EuclideanGeometry.SegmentsNoncrossing (cePt 2) (cePt 6) (cePt 6) (cePt 1) :=
  cePt_nc_of_rot cePt_nc_15_53 rfl rfl rfl rfl

private lemma cePt_nc_34_42 :
    EuclideanGeometry.SegmentsNoncrossing (cePt 3) (cePt 4) (cePt 4) (cePt 2) :=
  cePt_nc_of_rot cePt_nc_26_61 rfl rfl rfl rfl

private lemma cePt_nc_61_15 :
    EuclideanGeometry.SegmentsNoncrossing (cePt 6) (cePt 1) (cePt 1) (cePt 5) :=
  cePt_nc_of_rot cePt_nc_53_34 rfl rfl rfl rfl

private lemma cePt_nc_42_26 :
    EuclideanGeometry.SegmentsNoncrossing (cePt 4) (cePt 2) (cePt 2) (cePt 6) :=
  cePt_nc_of_rot cePt_nc_61_15 rfl rfl rfl rfl

private lemma cePt_nc_26_15 :
    EuclideanGeometry.SegmentsNoncrossing (cePt 2) (cePt 6) (cePt 1) (cePt 5) :=
  cePt_nc_of_rot cePt_nc_15_34 rfl rfl rfl rfl

private lemma cePt_nc_34_26 :
    EuclideanGeometry.SegmentsNoncrossing (cePt 3) (cePt 4) (cePt 2) (cePt 6) :=
  cePt_nc_of_rot cePt_nc_26_15 rfl rfl rfl rfl

private lemma cePt_nc_53_26 :
    EuclideanGeometry.SegmentsNoncrossing (cePt 5) (cePt 3) (cePt 2) (cePt 6) :=
  cePt_nc_of_rot cePt_nc_42_15 rfl rfl rfl rfl

private lemma cePt_nc_61_34 :
    EuclideanGeometry.SegmentsNoncrossing (cePt 6) (cePt 1) (cePt 3) (cePt 4) :=
  cePt_nc_of_rot cePt_nc_53_26 rfl rfl rfl rfl

private lemma cePt_nc_61_53 :
    EuclideanGeometry.SegmentsNoncrossing (cePt 6) (cePt 1) (cePt 5) (cePt 3) :=
  cePt_nc_of_rot cePt_nc_42_53.symm (by decide) (by decide) (by decide) (by decide)

private lemma cePt_nc_42_61 :
    EuclideanGeometry.SegmentsNoncrossing (cePt 4) (cePt 2) (cePt 6) (cePt 1) :=
  cePt_nc_of_rot cePt_nc_61_53 (by decide) (by decide) (by decide) (by decide)

private lemma edge6_nc_0 (j : Fin 6) (hj : (0 : Fin 6) ≠ j) :
    EuclideanGeometry.SegmentsNoncrossing
      (cePt (edge6 0).1) (cePt (edge6 0).2) (cePt (edge6 j).1) (cePt (edge6 j).2) := by
  generalize hP : cePt = P
  fin_cases j
  · exact absurd rfl hj
  · change EuclideanGeometry.SegmentsNoncrossing (P 1) (P 5) (P 5) (P 3)
    subst hP; exact cePt_nc_15_53
  · change EuclideanGeometry.SegmentsNoncrossing (P 1) (P 5) (P 3) (P 4)
    subst hP; exact cePt_nc_15_34
  · change EuclideanGeometry.SegmentsNoncrossing (P 1) (P 5) (P 4) (P 2)
    subst hP; exact cePt_nc_42_15.symm
  · change EuclideanGeometry.SegmentsNoncrossing (P 1) (P 5) (P 2) (P 6)
    subst hP; exact cePt_nc_26_15.symm
  · change EuclideanGeometry.SegmentsNoncrossing (P 1) (P 5) (P 6) (P 1)
    subst hP; exact cePt_nc_61_15.symm

private lemma edge6_nc_1 (j : Fin 6) (hj : (1 : Fin 6) ≠ j) :
    EuclideanGeometry.SegmentsNoncrossing
      (cePt (edge6 1).1) (cePt (edge6 1).2) (cePt (edge6 j).1) (cePt (edge6 j).2) := by
  generalize hP : cePt = P
  fin_cases j
  · change EuclideanGeometry.SegmentsNoncrossing (P 5) (P 3) (P 1) (P 5)
    subst hP; exact cePt_nc_15_53.symm
  · exact absurd rfl hj
  · change EuclideanGeometry.SegmentsNoncrossing (P 5) (P 3) (P 3) (P 4)
    subst hP; exact cePt_nc_53_34
  · change EuclideanGeometry.SegmentsNoncrossing (P 5) (P 3) (P 4) (P 2)
    subst hP; exact cePt_nc_42_53.symm
  · change EuclideanGeometry.SegmentsNoncrossing (P 5) (P 3) (P 2) (P 6)
    subst hP; exact cePt_nc_53_26
  · change EuclideanGeometry.SegmentsNoncrossing (P 5) (P 3) (P 6) (P 1)
    subst hP; exact cePt_nc_61_53.symm

private lemma edge6_nc_2 (j : Fin 6) (hj : (2 : Fin 6) ≠ j) :
    EuclideanGeometry.SegmentsNoncrossing
      (cePt (edge6 2).1) (cePt (edge6 2).2) (cePt (edge6 j).1) (cePt (edge6 j).2) := by
  generalize hP : cePt = P
  fin_cases j
  · change EuclideanGeometry.SegmentsNoncrossing (P 3) (P 4) (P 1) (P 5)
    subst hP; exact cePt_nc_15_34.symm
  · change EuclideanGeometry.SegmentsNoncrossing (P 3) (P 4) (P 5) (P 3)
    subst hP; exact cePt_nc_53_34.symm
  · exact absurd rfl hj
  · change EuclideanGeometry.SegmentsNoncrossing (P 3) (P 4) (P 4) (P 2)
    subst hP; exact cePt_nc_34_42
  · change EuclideanGeometry.SegmentsNoncrossing (P 3) (P 4) (P 2) (P 6)
    subst hP; exact cePt_nc_34_26
  · change EuclideanGeometry.SegmentsNoncrossing (P 3) (P 4) (P 6) (P 1)
    subst hP; exact cePt_nc_61_34.symm

private lemma edge6_nc_3 (j : Fin 6) (hj : (3 : Fin 6) ≠ j) :
    EuclideanGeometry.SegmentsNoncrossing
      (cePt (edge6 3).1) (cePt (edge6 3).2) (cePt (edge6 j).1) (cePt (edge6 j).2) := by
  generalize hP : cePt = P
  fin_cases j
  · change EuclideanGeometry.SegmentsNoncrossing (P 4) (P 2) (P 1) (P 5)
    subst hP; exact cePt_nc_42_15
  · change EuclideanGeometry.SegmentsNoncrossing (P 4) (P 2) (P 5) (P 3)
    subst hP; exact cePt_nc_42_53
  · change EuclideanGeometry.SegmentsNoncrossing (P 4) (P 2) (P 3) (P 4)
    subst hP; exact cePt_nc_34_42.symm
  · exact absurd rfl hj
  · change EuclideanGeometry.SegmentsNoncrossing (P 4) (P 2) (P 2) (P 6)
    subst hP; exact cePt_nc_42_26
  · change EuclideanGeometry.SegmentsNoncrossing (P 4) (P 2) (P 6) (P 1)
    subst hP; exact cePt_nc_42_61

private lemma edge6_nc_4 (j : Fin 6) (hj : (4 : Fin 6) ≠ j) :
    EuclideanGeometry.SegmentsNoncrossing
      (cePt (edge6 4).1) (cePt (edge6 4).2) (cePt (edge6 j).1) (cePt (edge6 j).2) := by
  generalize hP : cePt = P
  fin_cases j
  · change EuclideanGeometry.SegmentsNoncrossing (P 2) (P 6) (P 1) (P 5)
    subst hP; exact cePt_nc_26_15
  · change EuclideanGeometry.SegmentsNoncrossing (P 2) (P 6) (P 5) (P 3)
    subst hP; exact cePt_nc_53_26.symm
  · change EuclideanGeometry.SegmentsNoncrossing (P 2) (P 6) (P 3) (P 4)
    subst hP; exact cePt_nc_34_26.symm
  · change EuclideanGeometry.SegmentsNoncrossing (P 2) (P 6) (P 4) (P 2)
    subst hP; exact cePt_nc_42_26.symm
  · exact absurd rfl hj
  · change EuclideanGeometry.SegmentsNoncrossing (P 2) (P 6) (P 6) (P 1)
    subst hP; exact cePt_nc_26_61

private lemma edge6_nc_5 (j : Fin 6) (hj : (5 : Fin 6) ≠ j) :
    EuclideanGeometry.SegmentsNoncrossing
      (cePt (edge6 5).1) (cePt (edge6 5).2) (cePt (edge6 j).1) (cePt (edge6 j).2) := by
  generalize hP : cePt = P
  fin_cases j
  · change EuclideanGeometry.SegmentsNoncrossing (P 6) (P 1) (P 1) (P 5)
    subst hP; exact cePt_nc_61_15
  · change EuclideanGeometry.SegmentsNoncrossing (P 6) (P 1) (P 5) (P 3)
    subst hP; exact cePt_nc_61_53
  · change EuclideanGeometry.SegmentsNoncrossing (P 6) (P 1) (P 3) (P 4)
    subst hP; exact cePt_nc_61_34
  · change EuclideanGeometry.SegmentsNoncrossing (P 6) (P 1) (P 4) (P 2)
    subst hP; exact cePt_nc_42_61.symm
  · change EuclideanGeometry.SegmentsNoncrossing (P 6) (P 1) (P 2) (P 6)
    subst hP; exact cePt_nc_26_61.symm
  · exact absurd rfl hj

private lemma isXOptLocalOptimum_cePt6_σ₆ : isXOptLocalOptimum cePt6 σ₆ := by
  refine ⟨cePt_injective.comp (Fin.succ_injective 6), fun i j hij ↦ ?_⟩
  fin_cases i
  · exact edge6_nc_0 j hij
  · exact edge6_nc_1 j hij
  · exact edge6_nc_2 j hij
  · exact edge6_nc_3 j hij
  · exact edge6_nc_4 j hij
  · exact edge6_nc_5 j hij

private lemma cycleTourLength_cePt6_σ₆_gt :
    (597 : ℝ) < ProbabilityTheory.cycleTourLength cePt6 σ₆ := by
  rw [ProbabilityTheory.cycleTourLength_def, Fin.sum_univ_six]
  change (597 : ℝ) < dist (cePt 1) (cePt 5) + dist (cePt 5) (cePt 3) +
    dist (cePt 3) (cePt 4) + dist (cePt 4) (cePt 2) +
    dist (cePt 2) (cePt 6) + dist (cePt 6) (cePt 1)
  have h15 : dist (cePt 1) (cePt 5) = dist (cePt 3) (cePt 4) :=
    cePt_dist_eq_of_rot (a := 3) (b := 4) (a' := 1) (b' := 5) rfl rfl
  have h26 : dist (cePt 2) (cePt 6) = dist (cePt 3) (cePt 4) :=
    (cePt_dist_eq_of_rot (a := 1) (b := 5) (a' := 2) (b' := 6) rfl rfl).trans h15
  have h53 : dist (cePt 5) (cePt 3) = dist (cePt 2) (cePt 4) :=
    (dist_comm _ _).trans
      (cePt_dist_eq_of_rot (a := 2) (b := 4) (a' := 3) (b' := 5) rfl rfl)
  have h42 : dist (cePt 4) (cePt 2) = dist (cePt 2) (cePt 4) := dist_comm _ _
  have h61 : dist (cePt 6) (cePt 1) = dist (cePt 2) (cePt 4) :=
    (dist_comm _ _).trans
      ((cePt_dist_eq_of_rot (a := 3) (b := 5) (a' := 1) (b' := 6) rfl rfl).trans
        (cePt_dist_eq_of_rot (a := 2) (b := 4) (a' := 3) (b' := 5) rfl rfl))
  rw [h15, h26, h53, h42, h61]
  linarith [cePt_dist_24_gt, cePt_dist_34_gt]

end SixPointTourAndDistances

/-! ### 3. Crossing pairs, rational distance bounds, and seven-point tour upper bound -/

section SevenPointUpperBound

private lemma not_segmentsNoncrossing_of_openSegment_inter
    {a b c d : EuclideanSpace ℝ (Fin 2)}
    (hdisj : ({a, b} : Set (EuclideanSpace ℝ (Fin 2))) ∩ {c, d} = ∅)
    {t s : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (heq : (1 - t) • a + t • b = (1 - s) • c + s • d) :
    ¬ EuclideanGeometry.SegmentsNoncrossing a b c d := by
  intro hnc
  have hp1 : (1 - t) • a + t • b ∈ segment ℝ a b :=
    ⟨1 - t, t, sub_nonneg.mpr ht1, ht0, sub_add_cancel 1 t, rfl⟩
  have hp2 : (1 - t) • a + t • b ∈ segment ℝ c d :=
    ⟨1 - s, s, sub_nonneg.mpr hs1, hs0, sub_add_cancel 1 s, heq.symm⟩
  have hmem := hnc ⟨hp1, hp2⟩
  rw [hdisj] at hmem
  exact hmem

private lemma cePt_endpoints_disj {a b c d : Fin 7}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    ({cePt a, cePt b} : Set (EuclideanSpace ℝ (Fin 2))) ∩ {cePt c, cePt d} = ∅ := by
  ext p
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_empty_iff_false, iff_false]
  rintro ⟨h1 | h1, h2 | h2⟩
  · exact hac (cePt_injective (h1.symm.trans h2))
  · exact had (cePt_injective (h1.symm.trans h2))
  · exact hbc (cePt_injective (h1.symm.trans h2))
  · exact hbd (cePt_injective (h1.symm.trans h2))

private lemma cePt_not_nc_rotPerm {a b c d : Fin 7}
    (h : ¬ EuclideanGeometry.SegmentsNoncrossing (cePt a) (cePt b) (cePt c) (cePt d)) :
    ¬ EuclideanGeometry.SegmentsNoncrossing
      (cePt (rotPerm a)) (cePt (rotPerm b)) (cePt (rotPerm c)) (cePt (rotPerm d)) := by
  intro hnc
  rw [cePt_rotPerm, cePt_rotPerm, cePt_rotPerm, cePt_rotPerm] at hnc
  exact h (segmentsNoncrossing_rot120Lin.mp hnc)

private lemma s3_cubed : s3 ^ 3 = 3 * s3 := by
  have hs := s3_sq
  linear_combination s3 * hs

private lemma cePt_not_nc_of_params {a b c d : Fin 7}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    {t s : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hs0 : 0 < s) (hs1 : s < 1)
    (heq : (1 - t) • cePt a + t • cePt b = (1 - s) • cePt c + s • cePt d) :
    ¬ EuclideanGeometry.SegmentsNoncrossing (cePt a) (cePt b) (cePt c) (cePt d) :=
  not_segmentsNoncrossing_of_openSegment_inter
    (cePt_endpoints_disj hac had hbc hbd) ht0.le ht1.le hs0.le hs1.le heq

private lemma cePt_not_nc_04_13 :
    ¬ EuclideanGeometry.SegmentsNoncrossing (cePt 0) (cePt 4) (cePt 1) (cePt 3) := by
  have hs := s3_sq; have hs3 := s3_cubed; have hsne := s3_pos.ne'
  refine cePt_not_nc_of_params (by decide) (by decide) (by decide) (by decide)
    (t := (298 + s3) / 88801) (s := (59302 + 199 * s3) / 88801)
    (by linarith [s3_pos]) (by linarith [s3_lt]) (by linarith [s3_pos]) (by linarith [s3_lt]) ?_
  rw [PiLp.ext_iff]
  intro k
  fin_cases k
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta]
    rw [cePt_4_coords.1]
    have h00 : cePt 0 0 = 0 := by simp [cePt]
    have h10 : cePt 1 0 = 0 := by simp [cePt]
    have h30 : cePt 3 0 = 1 / 2 := by simp [cePt]
    rw [h00, h10, h30]; ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.mk_one]
    rw [cePt_4_coords.2]
    have h01 : cePt 0 1 = 0 := by simp [cePt]
    have h11 : cePt 1 1 = 1 / s3 := by simp [cePt]
    have h31 : cePt 3 1 = -(1 / (2 * s3)) := by simp [cePt]
    rw [h01, h11, h31]
    field_simp [hsne]
    linarith

private lemma cePt_not_nc_04_35 :
    ¬ EuclideanGeometry.SegmentsNoncrossing (cePt 0) (cePt 4) (cePt 3) (cePt 5) := by
  have hs := s3_sq; have hs3 := s3_cubed; have hsne := s3_pos.ne'
  refine cePt_not_nc_of_params (by decide) (by decide) (by decide) (by decide)
    (t := (100 + s3) / 29803) (s := (99 - s3) / 29803)
    (by linarith [s3_pos]) (by linarith [s3_lt]) (by linarith [s3_lt]) (by linarith [s3_pos]) ?_
  rw [PiLp.ext_iff]
  intro k
  fin_cases k
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta]
    rw [cePt_4_coords.1, cePt_5_coords.1]
    have h00 : cePt 0 0 = 0 := by simp [cePt]
    have h30 : cePt 3 0 = 1 / 2 := by simp [cePt]
    rw [h00, h30]; linarith
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.mk_one]
    rw [cePt_4_coords.2, cePt_5_coords.2]
    have h01 : cePt 0 1 = 0 := by simp [cePt]
    have h31 : cePt 3 1 = -(1 / (2 * s3)) := by simp [cePt]
    rw [h01, h31]
    field_simp [hsne]
    linarith

private lemma cePt_not_nc_14_35 :
    ¬ EuclideanGeometry.SegmentsNoncrossing (cePt 1) (cePt 4) (cePt 3) (cePt 5) := by
  have hs := s3_sq; have hs3 := s3_cubed; have hsne := s3_pos.ne'
  refine cePt_not_nc_of_params (by decide) (by decide) (by decide) (by decide)
    (t := (-1 + 9901 * s3) / 147044701) (s := (1470299 - 5000 * s3) / 147044701)
    (by linarith [s3_gt]) (by linarith [s3_lt]) (by linarith [s3_lt]) (by linarith [s3_pos]) ?_
  rw [PiLp.ext_iff]
  intro k
  fin_cases k
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta]
    rw [cePt_4_coords.1, cePt_5_coords.1]
    have h10 : cePt 1 0 = 0 := by simp [cePt]
    have h30 : cePt 3 0 = 1 / 2 := by simp [cePt]
    rw [h10, h30]; linarith
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.mk_one]
    rw [cePt_4_coords.2, cePt_5_coords.2]
    have h11 : cePt 1 1 = 1 / s3 := by simp [cePt]
    have h31 : cePt 3 1 = -(1 / (2 * s3)) := by simp [cePt]
    rw [h11, h31]
    field_simp [hsne]
    linarith

private def distUB (i j : Fin 7) : ℚ :=
  if i = j then 0
  else if (i = 0 ∧ (j = 1 ∨ j = 2 ∨ j = 3)) ∨ (j = 0 ∧ (i = 1 ∨ i = 2 ∨ i = 3)) then 58 / 100
  else if (i = 1 ∨ i = 2 ∨ i = 3) ∧ (j = 1 ∨ j = 2 ∨ j = 3) then 1
  else if (i = 0 ∧ (j = 4 ∨ j = 5 ∨ j = 6)) ∨ (j = 0 ∧ (i = 4 ∨ i = 5 ∨ i = 6)) then 9952 / 100
  else if (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) ∨ (i = 1 ∧ j = 5) ∨ (i = 5 ∧ j = 1) ∨
      (i = 2 ∧ j = 6) ∨ (i = 6 ∧ j = 2) then 9901 / 100
  else if (i = 1 ∧ j = 4) ∨ (i = 4 ∧ j = 1) ∨ (i = 2 ∧ j = 5) ∨ (i = 5 ∧ j = 2) ∨
      (i = 3 ∧ j = 6) ∨ (i = 6 ∧ j = 3) then 9952 / 100
  else if (i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 2) ∨ (i = 3 ∧ j = 5) ∨ (i = 5 ∧ j = 3) ∨
      (i = 1 ∧ j = 6) ∨ (i = 6 ∧ j = 1) then 10001 / 100
  else 173

private lemma cePt_dist_le_distUB (i j : Fin 7) :
    dist (cePt i) (cePt j) ≤ (distUB i j : ℝ) := by
  have h01 : dist (cePt 0) (cePt 1) ≤ (29 / 50 : ℝ) := by linarith [cePt_dist_01_lt]
  have h02 : dist (cePt 0) (cePt 2) ≤ (29 / 50 : ℝ) := by
    rw [cePt_dist_eq_of_rot (a := 0) (b := 1) (a' := 0) (b' := 2) rfl rfl]; exact h01
  have h03 : dist (cePt 0) (cePt 3) ≤ (29 / 50 : ℝ) := by
    rw [cePt_dist_eq_of_rot (a := 0) (b := 2) (a' := 0) (b' := 3) rfl rfl]; exact h02
  have h23 : dist (cePt 2) (cePt 3) ≤ (1 : ℝ) := by linarith [cePt_dist_23]
  have h13 : dist (cePt 1) (cePt 3) ≤ (1 : ℝ) := by
    calc dist (cePt 1) (cePt 3) = dist (cePt 3) (cePt 1) := dist_comm (cePt 1) (cePt 3)
      _ = dist (cePt 2) (cePt 3) :=
        cePt_dist_eq_of_rot (a := 2) (b := 3) (a' := 3) (b' := 1) rfl rfl
      _ ≤ 1 := h23
  have h12 : dist (cePt 1) (cePt 2) ≤ (1 : ℝ) := by
    calc dist (cePt 1) (cePt 2) = dist (cePt 3) (cePt 1) :=
        cePt_dist_eq_of_rot (a := 3) (b := 1) (a' := 1) (b' := 2) rfl rfl
      _ = dist (cePt 1) (cePt 3) := dist_comm (cePt 3) (cePt 1)
      _ ≤ 1 := h13
  have h04 : dist (cePt 0) (cePt 4) ≤ (2488 / 25 : ℝ) := by linarith [cePt_dist_04_lt]
  have h05 : dist (cePt 0) (cePt 5) ≤ (2488 / 25 : ℝ) := by
    rw [cePt_dist_eq_of_rot (a := 0) (b := 4) (a' := 0) (b' := 5) rfl rfl]; exact h04
  have h06 : dist (cePt 0) (cePt 6) ≤ (2488 / 25 : ℝ) := by
    rw [cePt_dist_eq_of_rot (a := 0) (b := 5) (a' := 0) (b' := 6) rfl rfl]; exact h05
  have h14 : dist (cePt 1) (cePt 4) ≤ (2488 / 25 : ℝ) := by linarith [cePt_dist_14_lt]
  have h25 : dist (cePt 2) (cePt 5) ≤ (2488 / 25 : ℝ) := by
    rw [cePt_dist_eq_of_rot (a := 1) (b := 4) (a' := 2) (b' := 5) rfl rfl]; exact h14
  have h36 : dist (cePt 3) (cePt 6) ≤ (2488 / 25 : ℝ) := by
    rw [cePt_dist_eq_of_rot (a := 2) (b := 5) (a' := 3) (b' := 6) rfl rfl]; exact h25
  have h24 : dist (cePt 2) (cePt 4) ≤ (10001 / 100 : ℝ) := by linarith [cePt_dist_24_lt]
  have h35 : dist (cePt 3) (cePt 5) ≤ (10001 / 100 : ℝ) := by
    rw [cePt_dist_eq_of_rot (a := 2) (b := 4) (a' := 3) (b' := 5) rfl rfl]; exact h24
  have h16 : dist (cePt 1) (cePt 6) ≤ (10001 / 100 : ℝ) := by
    rw [cePt_dist_eq_of_rot (a := 3) (b := 5) (a' := 1) (b' := 6) rfl rfl]; exact h35
  have h34 : dist (cePt 3) (cePt 4) ≤ (9901 / 100 : ℝ) := by linarith [cePt_dist_34_lt]
  have h15 : dist (cePt 1) (cePt 5) ≤ (9901 / 100 : ℝ) := by
    rw [cePt_dist_eq_of_rot (a := 3) (b := 4) (a' := 1) (b' := 5) rfl rfl]; exact h34
  have h26 : dist (cePt 2) (cePt 6) ≤ (9901 / 100 : ℝ) := by
    rw [cePt_dist_eq_of_rot (a := 1) (b := 5) (a' := 2) (b' := 6) rfl rfl]; exact h15
  have h45 : dist (cePt 4) (cePt 5) ≤ (173 : ℝ) := by linarith [cePt_dist_45_lt]
  have h56 : dist (cePt 5) (cePt 6) ≤ (173 : ℝ) := by
    rw [cePt_dist_eq_of_rot (a := 4) (b := 5) (a' := 5) (b' := 6) rfl rfl]; exact h45
  have h46 : dist (cePt 4) (cePt 6) ≤ (173 : ℝ) := by
    rw [dist_comm, cePt_dist_eq_of_rot (a := 5) (b := 6) (a' := 6) (b' := 4) rfl rfl]; exact h56
  generalize hP : cePt = P
  fin_cases i <;> fin_cases j
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, distUB]
  all_goals norm_num
  all_goals subst hP
  · exact h01
  · exact h02
  · exact h03
  · exact h04
  · exact h05
  · exact h06
  · rw [dist_comm]; exact h01
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · rw [dist_comm]; exact h02
  · rw [dist_comm]; exact h12
  · exact h23
  · exact h24
  · exact h25
  · exact h26
  · rw [dist_comm]; exact h03
  · rw [dist_comm]; exact h13
  · rw [dist_comm]; exact h23
  · exact h34
  · exact h35
  · exact h36
  · rw [dist_comm]; exact h04
  · rw [dist_comm]; exact h14
  · rw [dist_comm]; exact h24
  · rw [dist_comm]; exact h34
  · exact h45
  · exact h46
  · rw [dist_comm]; exact h05
  · rw [dist_comm]; exact h15
  · rw [dist_comm]; exact h25
  · rw [dist_comm]; exact h35
  · rw [dist_comm]; exact h45
  · exact h56
  · rw [dist_comm]; exact h06
  · rw [dist_comm]; exact h16
  · rw [dist_comm]; exact h26
  · rw [dist_comm]; exact h36
  · rw [dist_comm]; exact h46
  · rw [dist_comm]; exact h56

private def distUB100 (i j : Fin 7) : ℕ :=
  if i = j then 0
  else if (i = 0 ∧ (j = 1 ∨ j = 2 ∨ j = 3)) ∨ (j = 0 ∧ (i = 1 ∨ i = 2 ∨ i = 3)) then 58
  else if (i = 1 ∨ i = 2 ∨ i = 3) ∧ (j = 1 ∨ j = 2 ∨ j = 3) then 100
  else if (i = 0 ∧ (j = 4 ∨ j = 5 ∨ j = 6)) ∨ (j = 0 ∧ (i = 4 ∨ i = 5 ∨ i = 6)) then 9952
  else if (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) ∨ (i = 1 ∧ j = 5) ∨ (i = 5 ∧ j = 1) ∨
      (i = 2 ∧ j = 6) ∨ (i = 6 ∧ j = 2) then 9901
  else if (i = 1 ∧ j = 4) ∨ (i = 4 ∧ j = 1) ∨ (i = 2 ∧ j = 5) ∨ (i = 5 ∧ j = 2) ∨
      (i = 3 ∧ j = 6) ∨ (i = 6 ∧ j = 3) then 9952
  else if (i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 2) ∨ (i = 3 ∧ j = 5) ∨ (i = 5 ∧ j = 3) ∨
      (i = 1 ∧ j = 6) ∨ (i = 6 ∧ j = 1) then 10001
  else 17300

private lemma distUB_eq_div100 (i j : Fin 7) :
    distUB i j = (distUB100 i j : ℚ) / 100 := by
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, distUB, distUB100] <;> norm_num

private def fins6 : List (Fin 6) := [0, 1, 2, 3, 4, 5]

private def fins7 : List (Fin 7) := [0, 1, 2, 3, 4, 5, 6]

private def next7 (k : Fin 7) : Fin 7 :=
  ⟨(k.1 + 1) % 7, Nat.mod_lt _ (by omega)⟩

private def rot7 (c : Fin 7) : Equiv.Perm (Fin 7) where
  toFun k := ⟨(k.1 + c.1) % 7, Nat.mod_lt _ (by omega)⟩
  invFun k := ⟨(k.1 + (7 - c.1)) % 7, Nat.mod_lt _ (by omega)⟩
  left_inv k := by fin_cases c <;> fin_cases k <;> decide
  right_inv k := by fin_cases c <;> fin_cases k <;> decide

private lemma rot7_next7 (c k : Fin 7) : rot7 c (next7 k) = next7 (rot7 c k) := by
  fin_cases c <;> fin_cases k <;> decide

private def extendZero (σ : Equiv.Perm (Fin 6)) : Fin 7 → Fin 7 :=
  Fin.cases 0 (fun i ↦ (σ i).succ)

private def extendListZero (L : List (Fin 6)) (k : Fin 7) : Fin 7 :=
  if k.1 = 0 then 0 else (L.getD (k.1 - 1) 0).succ

private def hasTourEdge (f : Fin 7 → Fin 7) (u v : Fin 7) : Bool :=
  fins7.any fun k ↦
    (decide (f k = u) && decide (f (next7 k) = v)) ||
      (decide (f k = v) && decide (f (next7 k) = u))

private def hasNineCrossingPair (f : Fin 7 → Fin 7) : Bool :=
  (hasTourEdge f 0 4 && hasTourEdge f 1 3) ||
  (hasTourEdge f 0 5 && hasTourEdge f 2 1) ||
  (hasTourEdge f 0 6 && hasTourEdge f 3 2) ||
  (hasTourEdge f 0 4 && hasTourEdge f 3 5) ||
  (hasTourEdge f 0 5 && hasTourEdge f 1 6) ||
  (hasTourEdge f 0 6 && hasTourEdge f 2 4) ||
  (hasTourEdge f 1 4 && hasTourEdge f 3 5) ||
  (hasTourEdge f 2 5 && hasTourEdge f 1 6) ||
  (hasTourEdge f 3 6 && hasTourEdge f 2 4)

private def insertAll {α : Type} (x : α) : List α → List (List α)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (insertAll x ys).map (y :: ·)

private def permsOf {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (permsOf xs).flatMap (insertAll x)

private lemma mem_insertAll {α : Type} (x : α) (l₁ l₂ : List α) :
    l₁ ++ x :: l₂ ∈ insertAll x (l₁ ++ l₂) := by
  induction l₁ with
  | nil =>
    cases l₂ <;> simp [insertAll]
  | cons y ys ih =>
    simp only [List.cons_append, insertAll, List.mem_cons, List.mem_map]
    exact Or.inr ⟨ys ++ x :: l₂, ih, rfl⟩

private lemma mem_permsOf_of_perm {α : Type} {xs L : List α} (h : L.Perm xs) :
    L ∈ permsOf xs := by
  induction xs generalizing L with
  | nil =>
    rw [List.perm_nil] at h
    subst h
    simp [permsOf]
  | cons x ys ih =>
    have hx : x ∈ L := h.mem_iff.mpr List.mem_cons_self
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hx
    have hperm' : (l₁ ++ l₂).Perm ys :=
      (List.perm_cons x).mp (List.perm_middle.symm.trans h)
    rw [permsOf, List.mem_flatMap]
    exact ⟨l₁ ++ l₂, ih hperm', mem_insertAll x l₁ l₂⟩

private def listTourUB100 (L : List (Fin 6)) : ℕ :=
  (fins7.map fun k ↦ distUB100 (extendListZero L k) (extendListZero L (next7 k))).sum

private lemma list_perms6_bound_or_crossing :
    (permsOf fins6).all (fun L ↦
      decide (listTourUB100 L < 59700) || hasNineCrossingPair (extendListZero L)) = true := by
  rw [fins6, permsOf, List.all_flatMap]
  decide

private lemma sum_distUB100_eq_listTourUB100 (L : List (Fin 6)) :
    (∑ k : Fin 7, distUB100 (extendListZero L k) (extendListZero L (next7 k))) =
      listTourUB100 L := by
  simp [Fin.sum_univ_seven, listTourUB100, fins7]
  omega

private lemma perm6_bound_or_crossing (σ : Equiv.Perm (Fin 6)) :
    (decide ((∑ k : Fin 7, distUB100 (extendZero σ k) (extendZero σ (next7 k))) < 59700) ||
      hasNineCrossingPair (extendZero σ)) = true := by
  have hfin6 : ∀ x : Fin 6, x ∈ fins6 := by
    intro x
    fin_cases x <;> decide
  have hmem : fins6.map σ ∈ permsOf fins6 := by
    refine mem_permsOf_of_perm ?_
    have hnodup : fins6.Nodup := by decide
    refine (List.perm_ext_iff_of_nodup (hnodup.map σ.injective) hnodup).mpr fun a ↦ ?_
    simp only [List.mem_map]
    exact ⟨fun _ ↦ hfin6 a, fun _ ↦ ⟨σ.symm a, hfin6 (σ.symm a), σ.apply_symm_apply a⟩⟩
  have hall := List.all_eq_true.mp list_perms6_bound_or_crossing _ hmem
  rw [← sum_distUB100_eq_listTourUB100] at hall
  have hext : extendListZero (fins6.map σ) = extendZero σ := by
    ext k
    refine Fin.cases ?_ ?_ k
    · rfl
    · intro i
      fin_cases i <;> rfl
  rwa [hext] at hall

private lemma cePt_not_nc_of_rot {a b c d a' b' c' d' : Fin 7}
    (ha : rotPerm a = a') (hb : rotPerm b = b') (hc : rotPerm c = c') (hd : rotPerm d = d')
    (h : ¬ EuclideanGeometry.SegmentsNoncrossing (cePt a) (cePt b) (cePt c) (cePt d)) :
    ¬ EuclideanGeometry.SegmentsNoncrossing (cePt a') (cePt b') (cePt c') (cePt d') := by
  rw [← ha, ← hb, ← hc, ← hd]
  exact cePt_not_nc_rotPerm h

private lemma cePt_tour_no_crossing_of_noncrossing {τ : Equiv.Perm (Fin 7)}
    (hτ : EuclideanGeometry.IsNoncrossingTour cePt τ) :
    hasNineCrossingPair τ = false := by
  have h05_21 : ¬ EuclideanGeometry.SegmentsNoncrossing (cePt 0) (cePt 5) (cePt 2) (cePt 1) :=
    cePt_not_nc_of_rot (a' := 0) (b' := 5) (c' := 2) (d' := 1) rfl rfl rfl rfl cePt_not_nc_04_13
  have h06_32 : ¬ EuclideanGeometry.SegmentsNoncrossing (cePt 0) (cePt 6) (cePt 3) (cePt 2) :=
    cePt_not_nc_of_rot (a' := 0) (b' := 6) (c' := 3) (d' := 2) rfl rfl rfl rfl h05_21
  have h05_16 : ¬ EuclideanGeometry.SegmentsNoncrossing (cePt 0) (cePt 5) (cePt 1) (cePt 6) :=
    cePt_not_nc_of_rot (a' := 0) (b' := 5) (c' := 1) (d' := 6) rfl rfl rfl rfl cePt_not_nc_04_35
  have h06_24 : ¬ EuclideanGeometry.SegmentsNoncrossing (cePt 0) (cePt 6) (cePt 2) (cePt 4) :=
    cePt_not_nc_of_rot (a' := 0) (b' := 6) (c' := 2) (d' := 4) rfl rfl rfl rfl h05_16
  have h25_16 : ¬ EuclideanGeometry.SegmentsNoncrossing (cePt 2) (cePt 5) (cePt 1) (cePt 6) :=
    cePt_not_nc_of_rot (a' := 2) (b' := 5) (c' := 1) (d' := 6) rfl rfl rfl rfl cePt_not_nc_14_35
  have h36_24 : ¬ EuclideanGeometry.SegmentsNoncrossing (cePt 3) (cePt 6) (cePt 2) (cePt 4) :=
    cePt_not_nc_of_rot (a' := 3) (b' := 6) (c' := 2) (d' := 4) rfl rfl rfl rfl h25_16
  have hedge : ∀ u v a b : Fin 7, u ≠ a → u ≠ b → v ≠ a → v ≠ b →
      ¬ EuclideanGeometry.SegmentsNoncrossing (cePt u) (cePt v) (cePt a) (cePt b) →
      hasTourEdge τ u v = true → hasTourEdge τ a b = true → False := by
    intro u v a b hua hub hva hvb hnot he1 he2
    simp only [hasTourEdge, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at he1 he2
    obtain ⟨k₁, _, hk₁⟩ := he1
    obtain ⟨k₂, _, hk₂⟩ := he2
    have hkne : k₁ ≠ k₂ := by
      rintro rfl
      rcases hk₁ with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases hk₂ with ⟨h2, _⟩ | ⟨h2, _⟩
      · exact hua (h1.symm.trans h2)
      · exact hub (h1.symm.trans h2)
      · exact hva (h1.symm.trans h2)
      · exact hvb (h1.symm.trans h2)
    have hnc := hτ.2 k₁ k₂ hkne
    change EuclideanGeometry.SegmentsNoncrossing
      (cePt (τ k₁)) (cePt (τ (next7 k₁))) (cePt (τ k₂)) (cePt (τ (next7 k₂))) at hnc
    rcases hk₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hk₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hnot hnc
    · exact hnot hnc.swap_right
    · exact hnot hnc.swap_left
    · exact hnot hnc.swap_left.swap_right
  by_contra htrue
  rw [Bool.not_eq_false] at htrue
  simp only [hasNineCrossingPair, Bool.or_eq_true, Bool.and_eq_true] at htrue
  rcases htrue with (((((((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) |
    ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩
  · exact hedge 0 4 1 3 (by decide) (by decide) (by decide) (by decide) cePt_not_nc_04_13 h1 h2
  · exact hedge 0 5 2 1 (by decide) (by decide) (by decide) (by decide) h05_21 h1 h2
  · exact hedge 0 6 3 2 (by decide) (by decide) (by decide) (by decide) h06_32 h1 h2
  · exact hedge 0 4 3 5 (by decide) (by decide) (by decide) (by decide) cePt_not_nc_04_35 h1 h2
  · exact hedge 0 5 1 6 (by decide) (by decide) (by decide) (by decide) h05_16 h1 h2
  · exact hedge 0 6 2 4 (by decide) (by decide) (by decide) (by decide) h06_24 h1 h2
  · exact hedge 1 4 3 5 (by decide) (by decide) (by decide) (by decide) cePt_not_nc_14_35 h1 h2
  · exact hedge 2 5 1 6 (by decide) (by decide) (by decide) (by decide) h25_16 h1 h2
  · exact hedge 3 6 2 4 (by decide) (by decide) (by decide) (by decide) h36_24 h1 h2

private lemma cycleTourLength_cePt_lt_of_zero {τ : Equiv.Perm (Fin 7)}
    (hτ : EuclideanGeometry.IsNoncrossingTour cePt τ) (h0 : τ 0 = 0) :
    ProbabilityTheory.cycleTourLength cePt τ < 597 := by
  let σ : Equiv.Perm (Fin 6) :=
    { toFun := fun i ↦ (τ i.succ).pred (fun h ↦
        Fin.succ_ne_zero i (τ.injective (h.trans h0.symm)))
      invFun := fun j ↦ (τ.symm j.succ).pred (fun h ↦ by
        have h' : τ 0 = j.succ := by simpa [h] using τ.apply_symm_apply j.succ
        exact Fin.succ_ne_zero j (h'.symm.trans h0))
      left_inv := fun i ↦ by
        ext
        simp only [Fin.val_pred, Fin.succ_pred, Equiv.symm_apply_apply, Fin.val_succ]
        omega
      right_inv := fun j ↦ by
        ext
        simp only [Fin.val_pred, Fin.succ_pred, Equiv.apply_symm_apply, Fin.val_succ]
        omega }
  have hτ_eq : (τ : Fin 7 → Fin 7) = extendZero σ := by
    ext k
    refine Fin.cases ?_ ?_ k
    · simpa [extendZero] using h0
    · intro i
      simp [extendZero, σ]
  have hnocross : hasNineCrossingPair (extendZero σ) = false := by
    rw [← hτ_eq]
    exact cePt_tour_no_crossing_of_noncrossing hτ
  have hub_nat : (∑ k : Fin 7, distUB100 (extendZero σ k) (extendZero σ (next7 k))) < 59700 := by
    have hdec := perm6_bound_or_crossing σ
    rw [hnocross, Bool.or_false, decide_eq_true_eq] at hdec
    exact hdec
  have hub_q : (∑ k : Fin 7, distUB (extendZero σ k) (extendZero σ (next7 k))) < 597 := by
    have hsum : (∑ k : Fin 7, distUB (extendZero σ k) (extendZero σ (next7 k))) =
        ((∑ k : Fin 7, distUB100 (extendZero σ k) (extendZero σ (next7 k)) : ℕ) : ℚ) / 100 := by
      simp_rw [distUB_eq_div100, ← Finset.sum_div]
      push_cast
      rfl
    rw [hsum]
    have hnat_q : ((∑ k : Fin 7, distUB100 (extendZero σ k) (extendZero σ (next7 k)) : ℕ) : ℚ) <
        59700 := by exact_mod_cast hub_nat
    linarith
  have hub_r : ((∑ k : Fin 7, distUB (extendZero σ k) (extendZero σ (next7 k)) : ℚ) : ℝ) <
      (597 : ℝ) := by
    exact_mod_cast hub_q
  rw [ProbabilityTheory.cycleTourLength_def]
  calc
    ∑ k : Fin 7, dist (cePt (τ k)) (cePt (τ (next7 k)))
        ≤ ∑ k : Fin 7, (distUB (extendZero σ k) (extendZero σ (next7 k)) : ℝ) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [hτ_eq]
          exact cePt_dist_le_distUB _ _
    _ = ((∑ k : Fin 7, distUB (extendZero σ k) (extendZero σ (next7 k)) : ℚ) : ℝ) := by
          push_cast; rfl
    _ < 597 := hub_r

private lemma cycleTourLength_cePt_lt {τ : Equiv.Perm (Fin 7)}
    (hτ : EuclideanGeometry.IsNoncrossingTour cePt τ) :
    ProbabilityTheory.cycleTourLength cePt τ < 597 := by
  generalize hc : τ.symm 0 = c
  let τ' : Equiv.Perm (Fin 7) := (rot7 c).trans τ
  have hτ'0 : τ' 0 = 0 := by
    change τ (rot7 c 0) = 0
    have hr0 : rot7 c 0 = c := by fin_cases c <;> decide
    rw [hr0, ← hc]
    exact τ.apply_symm_apply 0
  have hτ'_nc : EuclideanGeometry.IsNoncrossingTour cePt τ' := by
    refine ⟨hτ.1, fun i j hij ↦ ?_⟩
    have hne : rot7 c i ≠ rot7 c j := (rot7 c).injective.ne hij
    have hnc := hτ.2 (rot7 c i) (rot7 c j) hne
    change EuclideanGeometry.SegmentsNoncrossing
      (cePt (τ (rot7 c i))) (cePt (τ (next7 (rot7 c i))))
      (cePt (τ (rot7 c j))) (cePt (τ (next7 (rot7 c j)))) at hnc
    rw [← rot7_next7, ← rot7_next7] at hnc
    exact hnc
  have hlen : ProbabilityTheory.cycleTourLength cePt τ =
      ProbabilityTheory.cycleTourLength cePt τ' := by
    rw [ProbabilityTheory.cycleTourLength_def, ProbabilityTheory.cycleTourLength_def]
    refine Equiv.sum_comp (rot7 c)
      (fun k ↦ dist (cePt (τ k)) (cePt (τ (next7 k)))) |>.symm.trans ?_
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change dist (cePt (τ (rot7 c k))) (cePt (τ (next7 (rot7 c k)))) =
      dist (cePt (τ (rot7 c k))) (cePt (τ (rot7 c (next7 k))))
    rw [rot7_next7]
  rw [hlen]
  exact cycleTourLength_cePt_lt_of_zero hτ'_nc hτ'0

end SevenPointUpperBound

/-! ### 4. Main counterexample theorem and Section 3 errata witnesses -/

section PublicTheorems

/-- **Seven-point noncrossing tour counterexample** (`main.tex`,
lines 452–553): there exist seven distinct planar points `x : Fin 7 → EuclideanSpace ℝ (Fin 2)`,
an omitted point `i₀ : Fin 7`, and a six-point X-opt local optimum `σ₆ : Equiv.Perm (Fin 6)` on
`x ∘ i₀.succAbove` whose tour length strictly exceeds the tour length of every seven-point
X-opt local optimum `τ : Equiv.Perm (Fin 7)` on `x`. -/
theorem theorem_counterexample :
    ∃ (x : Fin 7 → EuclideanSpace ℝ (Fin 2)) (i₀ : Fin 7) (σ₆ : Equiv.Perm (Fin 6)),
      Function.Injective x ∧
      isXOptLocalOptimum (x ∘ i₀.succAbove) σ₆ ∧
      ∀ τ : Equiv.Perm (Fin 7), isXOptLocalOptimum x τ →
        ProbabilityTheory.cycleTourLength x τ <
          ProbabilityTheory.cycleTourLength (x ∘ i₀.succAbove) σ₆ := by
  refine ⟨cePt, 0, σ₆, cePt_injective, ?_, fun τ hτ ↦ ?_⟩
  · rw [cePt_comp_succAbove_zero]
    exact isXOptLocalOptimum_cePt6_σ₆
  · rw [cePt_comp_succAbove_zero]
    exact (cycleTourLength_cePt_lt hτ).trans cycleTourLength_cePt6_σ₆_gt

/-- **Section 3 central-distance discrepancy and sharp asymptotic** (`main.tex`, lines 473, 483,
and 547–548): in the seven-point construction with `L = 100`, `dist (cePt 0) (cePt 4)` is
strictly less than `100 - 1 / (4 * Real.sqrt 3)` (contradicting `d(x, u) = L - 1/(4√3) + o(1)`),
and for every `L > 1 / 2`, `dist (cePt 0) (ceU L)` lies in
`[L - 1 / 2, (L - 1 / 2) + 1 / (L - 1 / 2)]`. -/
theorem counterexample_dist_center_far :
    dist (cePt 0) (cePt 4) < 100 - 1 / (4 * Real.sqrt 3) ∧
      ∀ L : ℝ, 1 / 2 < L →
        L - 1 / 2 ≤ dist (cePt 0) (ceU L) ∧
          dist (cePt 0) (ceU L) ≤ (L - 1 / 2) + 1 / (L - 1 / 2) := by
  refine ⟨?_, fun L hL ↦ ?_⟩
  · have h1 : 1 / (4 * Real.sqrt 3) < (0.15 : ℝ) := by
      have hs : (1.732 : ℝ) < Real.sqrt 3 := s3_gt
      have hpos : 0 < 4 * Real.sqrt 3 := by positivity
      rw [div_lt_iff₀ hpos]
      linarith
    have h04 : dist (cePt 0) (cePt 4) < 99.52 := cePt_dist_04_lt
    generalize hx : 1 / (4 * Real.sqrt 3) = x at h1 ⊢
    generalize hd04 : dist (cePt 0) (cePt 4) = d04 at h04 ⊢
    linarith
  · set a : ℝ := L - 1 / 2
    have ha : 0 < a := sub_pos.mpr hL
    have hsq : dist (cePt 0) (ceU L) ^ 2 = a ^ 2 + (1 + 1 / (2 * s3)) ^ 2 := by
      rw [fin2_dist_sq]
      have h00 : cePt 0 0 = 0 := by simp [cePt]
      have h01 : cePt 0 1 = 0 := by simp [cePt]
      have hu0 : ceU L 0 = a := by simp [ceU, a]
      have hu1 : ceU L 1 = -(1 : ℝ) - 1 / (2 * s3) := by simp [ceU]
      rw [h00, h01, hu0, hu1]
      ring
    have herr : (1 + 1 / (2 * s3)) ^ 2 < 2 := by
      have hs : (3 / 2 : ℝ) < s3 := by linarith [s3_gt]
      have hdiv : 1 / (2 * s3) < (1 / 3 : ℝ) := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have hpos : 0 < 1 + 1 / (2 * s3) := by positivity
      nlinarith
    have hd_nonneg : 0 ≤ dist (cePt 0) (ceU L) := dist_nonneg
    generalize hd : dist (cePt 0) (ceU L) = d at hsq hd_nonneg ⊢
    have ha_nonneg : 0 ≤ a := ha.le
    refine ⟨?_, ?_⟩
    · have hge_sq : a ^ 2 ≤ d ^ 2 := by
        rw [hsq]; linarith [sq_nonneg (1 + 1 / (2 * s3))]
      by_contra hlt
      have hlt' : d < a := lt_of_not_ge hlt
      have hsq_lt : d ^ 2 < a ^ 2 := by nlinarith
      linarith
    · have hmul_le : a * d ≤ a ^ 2 + 1 := by
        have hmul_sq : (a * d) ^ 2 ≤ (a ^ 2 + 1) ^ 2 := by
          calc
            (a * d) ^ 2 = a ^ 2 * d ^ 2 := by ring
            _ ≤ a ^ 2 * (a ^ 2 + 2) := by
              nlinarith [sq_nonneg a]
            _ ≤ (a ^ 2 + 1) ^ 2 := by nlinarith
        nlinarith [sq_nonneg a]
      have hdiv_le : d ≤ (a ^ 2 + 1) / a :=
        (le_div_iff₀' ha).mpr hmul_le
      have hsplit : (a ^ 2 + 1) / a = a + 1 / a := by
        field_simp [ha.ne']
      rw [hsplit] at hdiv_le
      exact hdiv_le

/-- **Section 3 strip-width coverage discrepancy and repair** (`main.tex`, lines 863–866): for
`n = 15`, `α = 10`, `c = 1 / 10`, and `k = n / 10 = 1`, strips of width `α * (1 - 2 * c) / n`
cover only `[1 / 10, 19 / 30] × [1 / 10, 1]`, leaving the sub-rectangle
`[19 / 30, 9 / 10] × [1 / 10, 1] ⊆ [1 / 10, 9 / 10] × [1 / 10, 1]` uncovered with positive
area `6 / 25`, whereas strip width `(1 - 2 * c) / k` partitions `[c, 1 - c] × [c, 1]` completely
for every `k ≥ 1` and `0 < c < 1 / 2`. -/
theorem counterexample_strip_width_gap :
    (let n : ℕ := 15
     let α : ℝ := 10
     let c : ℝ := 1 / 10
     let k : ℕ := n / 10
     let w : ℝ := α * (1 - 2 * c) / (n : ℝ)
     let C6 : EuclideanGeometry.PlanarBox :=
       ⟨c, 1 - c, c, 1, by norm_num [c], by norm_num [c]⟩
     let covered : EuclideanGeometry.PlanarBox :=
       ⟨c, c + (k : ℝ) * w, c, 1, by norm_num [c, k, n, w, α], by norm_num [c]⟩
     let uncovered : EuclideanGeometry.PlanarBox :=
       ⟨c + (k : ℝ) * w, 1 - c, c, 1, by norm_num [c, k, n, w, α], by norm_num [c]⟩
     (uncovered : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (C6 : Set (EuclideanSpace ℝ (Fin 2))) ∧
       {p : EuclideanSpace ℝ (Fin 2) |
         p 0 ∈ Set.Ioo uncovered.xMin uncovered.xMax ∧
           p 1 ∈ Set.Ioo uncovered.yMin uncovered.yMax} ∩
         (covered : Set (EuclideanSpace ℝ (Fin 2))) = ∅ ∧
       uncovered.area = 6 / 25) ∧
    (∀ (k : ℕ) (hk : 1 ≤ k) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2),
      let w' : ℝ := (1 - 2 * c) / (k : ℝ)
      let C6 : EuclideanGeometry.PlanarBox :=
        ⟨c, 1 - c, c, 1, by linarith, by linarith⟩
      let strip : Fin k → EuclideanGeometry.PlanarBox := fun j ↦
        ⟨c + (j.1 : ℝ) * w', c + ((j.1 + 1 : ℕ) : ℝ) * w', c, 1,
          by
            have hw' : 0 < w' := div_pos (by linarith) (Nat.cast_pos.mpr hk)
            push_cast; linarith,
          by linarith⟩
      ∀ p ∈ C6, ∃ j : Fin k, p ∈ strip j) := by
  refine ⟨?_, fun k hk c hc0 hc1 ↦ ?_⟩
  · dsimp only
    refine ⟨fun p hp ↦ ?_, ?_, ?_⟩
    · rw [SetLike.mem_coe, EuclideanGeometry.PlanarBox.mem_iff] at hp ⊢
      exact ⟨⟨by linarith [hp.1.1], hp.1.2⟩, hp.2⟩
    · ext p
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hp1, hp2⟩
      rw [Set.mem_ofPred_eq, Set.mem_Ioo] at hp1
      rw [SetLike.mem_coe, EuclideanGeometry.PlanarBox.mem_iff, Set.mem_Icc] at hp2
      linarith [hp1.1.1, hp2.1.2]
    · rw [EuclideanGeometry.PlanarBox.area_def]
      norm_num
  · dsimp only
    intro p hp
    rw [EuclideanGeometry.PlanarBox.mem_iff] at hp
    dsimp only at hp
    let w' : ℝ := (1 - 2 * c) / (k : ℝ)
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hw'_pos : 0 < w' := div_pos (by linarith) hk_pos
    have hkw' : (k : ℝ) * w' = 1 - 2 * c := mul_div_cancel₀ _ hk_pos.ne'
    have hle_k : p 0 - c ≤ (k : ℝ) * w' := by linarith [hp.1.2]
    have hdiv_nonneg : 0 ≤ (p 0 - c) / w' := div_nonneg (by linarith [hp.1.1]) hw'_pos.le
    have hdiv_le_k : (p 0 - c) / w' ≤ (k : ℝ) := (div_le_iff₀ hw'_pos).mpr hle_k
    let m : ℕ := min (k - 1) ⌊(p 0 - c) / w'⌋₊
    have hm_lt : m < k := Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt hk zero_lt_one)
    refine ⟨⟨m, hm_lt⟩, ?_, hp.2⟩
    constructor
    · have hm_le : (m : ℝ) ≤ (p 0 - c) / w' :=
        (Nat.cast_le.mpr (Nat.min_le_right _ _)).trans (Nat.floor_le hdiv_nonneg)
      have hmul : (m : ℝ) * w' ≤ p 0 - c := (le_div_iff₀ hw'_pos).mp hm_le
      linarith
    · by_cases htop : k - 1 ≤ ⌊(p 0 - c) / w'⌋₊
      · have hm_eq : m = k - 1 := Nat.min_eq_left htop
        have hm1 : ((m + 1 : ℕ) : ℝ) = (k : ℝ) := by
          rw [hm_eq, Nat.sub_add_cancel hk]
        have h_eq : c + ((m + 1 : ℕ) : ℝ) * w' = 1 - c := by
          rw [hm1, hkw']; ring
        linarith [hp.1.2, h_eq]
      · have hlt_top : ⌊(p 0 - c) / w'⌋₊ < k - 1 := Nat.lt_of_not_ge htop
        have hm_eq : m = ⌊(p 0 - c) / w'⌋₊ := Nat.min_eq_right hlt_top.le
        have hlt_m1 : (p 0 - c) / w' < ((m + 1 : ℕ) : ℝ) := by
          rw [hm_eq]
          push_cast
          exact Nat.lt_floor_add_one _
        have hmul : p 0 - c ≤ ((m + 1 : ℕ) : ℝ) * w' :=
          ((div_lt_iff₀ hw'_pos).mp hlt_m1).le
        linarith

/-- **Section 3 conditioning-event degeneracy at `n = 155`** (`main.tex`, lines 869–886 and
921–955): for `n = 155` and `c = 1 / 10`, if each of the five pairwise-disjoint interior regions
`C₁°, ..., C₅°` contains at least `31` points of `x : Fin 155 → EuclideanSpace ℝ (Fin 2)`, then
`C₆ = [1 / 10, 9 / 10] × [1 / 10, 1]` contains `0` points of `x`. -/
theorem counterexample_conditioning_n155 (x : Fin 155 → EuclideanSpace ℝ (Fin 2))
    (h1 : 31 ≤ (Finset.univ.filter fun i ↦
      x i 0 ∈ Set.Ioo (0 : ℝ) (1 / 10) ∧ x i 1 ∈ Set.Ioo (0 : ℝ) (1 / 10)).card)
    (h2 : 31 ≤ (Finset.univ.filter fun i ↦
      x i 0 ∈ Set.Ioo (9 / 10 : ℝ) 1 ∧ x i 1 ∈ Set.Ioo (0 : ℝ) (1 / 10)).card)
    (h3 : 31 ≤ (Finset.univ.filter fun i ↦
      x i 0 ∈ Set.Ioo (1 / 10 : ℝ) (9 / 10) ∧ x i 1 ∈ Set.Ioo (0 : ℝ) (1 / 10)).card)
    (h4 : 31 ≤ (Finset.univ.filter fun i ↦
      x i 0 ∈ Set.Ioo (0 : ℝ) (1 / 10) ∧ x i 1 ∈ Set.Ioo (1 / 10 : ℝ) 1).card)
    (h5 : 31 ≤ (Finset.univ.filter fun i ↦
      x i 0 ∈ Set.Ioo (9 / 10 : ℝ) 1 ∧ x i 1 ∈ Set.Ioo (1 / 10 : ℝ) 1).card) :
    (Finset.univ.filter fun i ↦
      x i 0 ∈ Set.Icc (1 / 10 : ℝ) (9 / 10) ∧ x i 1 ∈ Set.Icc (1 / 10 : ℝ) 1).card = 0 := by
  let S : Fin 6 → Finset (Fin 155)
    | 0 => Finset.univ.filter fun i ↦
        x i 0 ∈ Set.Ioo (0 : ℝ) (1 / 10) ∧ x i 1 ∈ Set.Ioo (0 : ℝ) (1 / 10)
    | 1 => Finset.univ.filter fun i ↦
        x i 0 ∈ Set.Ioo (9 / 10 : ℝ) 1 ∧ x i 1 ∈ Set.Ioo (0 : ℝ) (1 / 10)
    | 2 => Finset.univ.filter fun i ↦
        x i 0 ∈ Set.Ioo (1 / 10 : ℝ) (9 / 10) ∧ x i 1 ∈ Set.Ioo (0 : ℝ) (1 / 10)
    | 3 => Finset.univ.filter fun i ↦
        x i 0 ∈ Set.Ioo (0 : ℝ) (1 / 10) ∧ x i 1 ∈ Set.Ioo (1 / 10 : ℝ) 1
    | 4 => Finset.univ.filter fun i ↦
        x i 0 ∈ Set.Ioo (9 / 10 : ℝ) 1 ∧ x i 1 ∈ Set.Ioo (1 / 10 : ℝ) 1
    | 5 => Finset.univ.filter fun i ↦
        x i 0 ∈ Set.Icc (1 / 10 : ℝ) (9 / 10) ∧ x i 1 ∈ Set.Icc (1 / 10 : ℝ) 1
  have hdisj : Pairwise fun a b ↦ Disjoint (S a) (S b) := by
    intro a b hab
    rw [Finset.disjoint_left]
    intro i hia hib
    fin_cases a <;> fin_cases b
    all_goals try exact absurd rfl hab
    all_goals
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_Ioo, Set.mem_Icc] at hia hib
      linarith [hia.1.1, hia.1.2, hia.2.1, hia.2.2, hib.1.1, hib.1.2, hib.2.1, hib.2.2]
  have hcard_union : (Finset.univ.biUnion S).card = ∑ r : Fin 6, (S r).card :=
    Finset.card_biUnion fun a _ b _ hab ↦ hdisj hab
  have hle_univ : (Finset.univ.biUnion S).card ≤ (Finset.univ : Finset (Fin 155)).card :=
    Finset.card_le_card (Finset.subset_univ _)
  rw [hcard_union, Finset.card_univ, Fintype.card_fin, Fin.sum_univ_six] at hle_univ
  change (S 5).card = 0
  have hs0 : 31 ≤ (S 0).card := h1
  have hs1 : 31 ≤ (S 1).card := h2
  have hs2 : 31 ≤ (S 2).card := h3
  have hs3 : 31 ≤ (S 3).card := h4
  have hs4 : 31 ≤ (S 4).card := h5
  omega

end PublicTheorems

end Papers.arxiv_2302_11264
