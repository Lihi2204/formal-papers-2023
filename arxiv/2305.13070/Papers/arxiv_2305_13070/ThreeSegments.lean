module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Mushkarov, Nikolai Nikolov, "Areas
   associated to a quadrilateral", arXiv:2305.13070 (v1), https://arxiv.org/abs/2305.13070, DOI:
   https://doi.org/10.53656/math2023-5-1-are. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_13070.QuadrilateralArea

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Three-Segment Area-Attainable Sets in `ℝ³`

Formalization of Section 2 (`main.tex`, Proposition `PON1`, Corollaries `CON1` and `CON2`, and
accompanying Remarks) of Mushkarov and Nikolov, *Areas associated to a quadrilateral*
(`arXiv:2305.13070v1`).

## Main declarations

* `Papers.arxiv_2305_13070.delta3`: the determinant invariant `Δ` of Proposition 1.
* `Papers.arxiv_2305_13070.scalarTriple`: `3 × 3` row-determinant / scalar triple product on
  `EuclideanSpace ℝ (Fin 3)`, with `scalarTriple_v1_v2_v3` (`det M₁ = -Δ`) and
  `scalarTriple_v1_v2_v4` (`det M₂ = Δ`).
* `Papers.arxiv_2305_13070.prop_one_a`, `Papers.arxiv_2305_13070.prop_one_a_single_ray_ne`,
  `Papers.arxiv_2305_13070.prop_one_b`: complete geometric classification of
  `AreaAttainableFin 3 p p'` for `Δ ≠ 0` and `Δ = 0`, together with the universal refutation of
  the literal single-ray description when `Δ ≠ 0`.
* `Papers.arxiv_2305_13070.cor_one_parallel_iff`,
  `Papers.arxiv_2305_13070.cor_one_parallelogram_iff`,
  `Papers.arxiv_2305_13070.cor_one_converse`,
  `Papers.arxiv_2305_13070.cor_one_forward_counterexample`: exact characterizations of
  opposite-side parallelism and parallelograms when `Δ ≠ 0`, the literal converse `(3) → AB ∥ CD`,
  and the explicit trapezoid counterexample to the literal forward claim `AB ∥ CD → (3)`.
* `Papers.arxiv_2305_13070.remark_a_proportional`,
  `Papers.arxiv_2305_13070.remark_b_delta_zero`: single-pair area proportionality when
  `p₁ : p₂ : p₃ = p'₁ : p'₂ : p'₃`, and non-parallel realizations of `(3)` when `Δ = 0` with
  `p₁ : p'₁ ≠ p₃ : p'₃`.
* `Papers.arxiv_2305_13070.cor_two`: explicit linear-inequality characterization of
  `AreaAttainableFin 3 p p'` when `p₁ : p₂ : p₃ = p'₁ : p'₂ : p'₃`.
-/

@[expose] public section

namespace Papers.arxiv_2305_13070

open scoped BigOperators

/-! ### Three-segment weights and the determinant invariant `Δ` -/

theorem prefixWeight_three_zero (p p' : Fin 3 → ℝ) :
    prefixWeight p p' 0 = p 0 * p' 0 := by
  have hfilt : Finset.univ.filter (fun j : Fin 3 ↦ j ≤ 0) = {0} := by
    ext j; fin_cases j <;> simp
  simp only [prefixWeight_def, hfilt, Finset.sum_singleton]; ring

theorem prefixWeight_three_one (p p' : Fin 3 → ℝ) :
    prefixWeight p p' 1 = p 1 * p' 1 + p 1 * p' 0 + p' 1 * p 0 := by
  have hfilt : Finset.univ.filter (fun j : Fin 3 ↦ j ≤ 1) = {0, 1} := by
    ext j; fin_cases j <;> simp
  simp only [prefixWeight_def, hfilt, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]; ring

theorem prefixWeight_three_two (p p' : Fin 3 → ℝ) :
    prefixWeight p p' 2 =
      p 2 * p' 2 + p 2 * (p' 0 + p' 1) + p' 2 * (p 0 + p 1) := by
  have hfilt : Finset.univ.filter (fun j : Fin 3 ↦ j ≤ 2) = {0, 1, 2} := by
    ext j; fin_cases j <;> simp
  have hsum (f : Fin 3 → ℝ) : ∑ j ∈ ({0, 1, 2} : Finset (Fin 3)), f j = f 0 + f 1 + f 2 := by
    simp [Finset.sum_insert, add_assoc]
  simp only [prefixWeight_def, hfilt, hsum]; ring

theorem suffixWeight_three_zero (p p' : Fin 3 → ℝ) :
    suffixWeight p p' 0 =
      p 0 * p' 0 + p 0 * (p' 1 + p' 2) + p' 0 * (p 1 + p 2) := by
  have hfilt : Finset.univ.filter (fun j : Fin 3 ↦ (0 : Fin 3) ≤ j) = {0, 1, 2} := by
    ext j; fin_cases j <;> simp
  have hsum (f : Fin 3 → ℝ) : ∑ j ∈ ({0, 1, 2} : Finset (Fin 3)), f j = f 0 + f 1 + f 2 := by
    simp [Finset.sum_insert, add_assoc]
  simp only [suffixWeight_def, hfilt, hsum]; ring

theorem suffixWeight_three_one (p p' : Fin 3 → ℝ) :
    suffixWeight p p' 1 = p 1 * p' 1 + p 1 * p' 2 + p' 1 * p 2 := by
  have hfilt : Finset.univ.filter (fun j : Fin 3 ↦ (1 : Fin 3) ≤ j) = {1, 2} := by
    ext j; fin_cases j <;> simp
  simp only [suffixWeight_def, hfilt, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]; ring

theorem suffixWeight_three_two (p p' : Fin 3 → ℝ) :
    suffixWeight p p' 2 = p 2 * p' 2 := by
  have hfilt : Finset.univ.filter (fun j : Fin 3 ↦ (2 : Fin 3) ≤ j) = {2} := by
    ext j; fin_cases j <;> simp
  simp only [suffixWeight_def, hfilt, Finset.sum_singleton]; ring

private theorem sum_fin_three (f : Fin 3 → ℝ) :
    ∑ j : Fin 3, f j = f 0 + f 1 + f 2 := by
  simp [Fin.sum_univ_three, add_assoc]

/-- The determinant invariant
`Δ = (p₁ + p₂ + p₃) p'₁ p'₃ p₂ - (p'₁ + p'₂ + p'₃) p₁ p₃ p'₂`
from Proposition 1 (`PON1`). -/
def delta3 (p p' : Fin 3 → ℝ) : ℝ :=
  (p 0 + p 1 + p 2) * p' 0 * p' 2 * p 1 -
  (p' 0 + p' 1 + p' 2) * p 0 * p 2 * p' 1

theorem delta3_def (p p' : Fin 3 → ℝ) :
    delta3 p p' =
      (p 0 + p 1 + p 2) * p' 0 * p' 2 * p 1 -
      (p' 0 + p' 1 + p' 2) * p 0 * p 2 * p' 1 := rfl

theorem delta3_swap (p p' : Fin 3 → ℝ) :
    delta3 p' p = -delta3 p p' := by
  simp only [delta3_def]; ring

/-- Note after Proposition 1: if any two of the three ratio equalities
`p₁ : p'₁ = p₂ : p'₂`, `p₂ : p'₂ = p₃ : p'₃`, `p₁ : p'₁ = p₃ : p'₃` hold for positive triples,
then all three hold and `Δ = 0`. -/
theorem eq_ratios_of_two_eq {p p' : Fin 3 → ℝ}
    (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i)
    (h : (p 0 * p' 1 = p 1 * p' 0 ∧ p 1 * p' 2 = p 2 * p' 1) ∨
         (p 0 * p' 1 = p 1 * p' 0 ∧ p 0 * p' 2 = p 2 * p' 0) ∨
         (p 1 * p' 2 = p 2 * p' 1 ∧ p 0 * p' 2 = p 2 * p' 0)) :
    p 0 * p' 1 = p 1 * p' 0 ∧ p 1 * p' 2 = p 2 * p' 1 ∧ p 0 * p' 2 = p 2 * p' 0 ∧
      delta3 p p' = 0 := by
  have h01 : p 0 * p' 1 = p 1 * p' 0 := by
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact h1
    · exact h1
    · have hmul : (p 2 * p' 2) * (p 0 * p' 1 - p 1 * p' 0) = 0 := by
        linear_combination p' 1 * p 2 * h2 - p' 0 * p 2 * h1
      have hpos : p 2 * p' 2 ≠ 0 := mul_ne_zero (ne_of_gt (hp 2)) (ne_of_gt (hp' 2))
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hpos)
  have h12 : p 1 * p' 2 = p 2 * p' 1 := by
    rcases h with ⟨_, h2⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact h2
    · have hmul : (p 0 * p' 0) * (p 1 * p' 2 - p 2 * p' 1) = 0 := by
        linear_combination p' 0 * p 1 * h2 - p' 0 * p 2 * h1
      have hpos : p 0 * p' 0 ≠ 0 := mul_ne_zero (ne_of_gt (hp 0)) (ne_of_gt (hp' 0))
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hpos)
    · exact h1
  have h02 : p 0 * p' 2 = p 2 * p' 0 := by
    have hmul : (p 1 * p' 1) * (p 0 * p' 2 - p 2 * p' 0) = 0 := by
      linear_combination p' 1 * p 0 * h12 + p' 1 * p 2 * h01
    have hpos : p 1 * p' 1 ≠ 0 := mul_ne_zero (ne_of_gt (hp 1)) (ne_of_gt (hp' 1))
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hpos)
  refine ⟨h01, h12, h02, ?_⟩
  simp only [delta3_def]
  linear_combination -(p 1 * p' 2 + p 2 * p' 2) * h01 + (p 0 * p' 0 + p 0 * p' 1) * h12

/-- Note after Proposition 1: when `Δ = 0` and two of `p₁ : p'₁`, `p₂ : p'₂`, `p₃ : p'₃` are
equal, the third is equal as well. -/
theorem delta3_eq_zero_of_two_ratios {p p' : Fin 3 → ℝ}
    (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i) (hΔ : delta3 p p' = 0)
    (h : p 0 * p' 1 = p 1 * p' 0 ∨ p 1 * p' 2 = p 2 * p' 1 ∨ p 0 * p' 2 = p 2 * p' 0) :
    p 0 * p' 1 = p 1 * p' 0 ∧ p 1 * p' 2 = p 2 * p' 1 ∧ p 0 * p' 2 = p 2 * p' 0 := by
  have hd : (p 0 + p 1 + p 2) * p' 0 * p' 2 * p 1 -
      (p' 0 + p' 1 + p' 2) * p 0 * p 2 * p' 1 = 0 := hΔ
  rcases h with h01 | h12 | h02
  · have hmul : (p' 0 * (p 0 + p 1)) * (p 1 * p' 2 - p 2 * p' 1) = 0 := by
      linear_combination hd + p 2 * (p' 1 + p' 2) * h01
    have hcof : 0 < p' 0 * (p 0 + p 1) := mul_pos (hp' 0) (add_pos (hp 0) (hp 1))
    have h12 : p 1 * p' 2 = p 2 * p' 1 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (ne_of_gt hcof))
    rcases eq_ratios_of_two_eq hp hp' (Or.inl ⟨h01, h12⟩) with ⟨h1, h2, h3, _⟩
    exact ⟨h1, h2, h3⟩
  · have hmul : (p' 2 * (p 1 + p 2)) * (p 0 * p' 1 - p 1 * p' 0) = 0 := by
      linear_combination -hd + p 0 * (p' 0 + p' 1) * h12
    have hcof : 0 < p' 2 * (p 1 + p 2) := mul_pos (hp' 2) (add_pos (hp 1) (hp 2))
    have h01 : p 0 * p' 1 = p 1 * p' 0 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (ne_of_gt hcof))
    rcases eq_ratios_of_two_eq hp hp' (Or.inl ⟨h01, h12⟩) with ⟨h1, h2, h3, _⟩
    exact ⟨h1, h2, h3⟩
  · have hmul : (p 0 * (p 0 * p' 2 + p 1 * p' 2 + p 2 * p' 1 + p 2 * p' 2)) *
        (p 1 * p' 2 - p 2 * p' 1) = 0 := by
      linear_combination p 2 * hd +
        ((p 0 + p 1 + p 2) * p' 2 * p 1 - p 0 * p 2 * p' 1) * h02
    have hcof : 0 < p 0 * (p 0 * p' 2 + p 1 * p' 2 + p 2 * p' 1 + p 2 * p' 2) :=
      mul_pos (hp 0) (by nlinarith [hp 0, hp 1, hp 2, hp' 1, hp' 2])
    have h12 : p 1 * p' 2 = p 2 * p' 1 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (ne_of_gt hcof))
    rcases eq_ratios_of_two_eq hp hp' (Or.inr (Or.inr ⟨h12, h02⟩)) with ⟨h1, h2, h3, _⟩
    exact ⟨h1, h2, h3⟩

/-! ### `3 × 3` determinant / scalar triple product and trihedral disjointness -/

/-- The `3 × 3` row-determinant `det [u; v; w]` (scalar triple product `u · (v × w)`) in
`EuclideanSpace ℝ (Fin 3)`. -/
def scalarTriple (u v w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  u 0 * (v 1 * w 2 - v 2 * w 1) -
  u 1 * (v 0 * w 2 - v 2 * w 0) +
  u 2 * (v 0 * w 1 - v 1 * w 0)

theorem scalarTriple_def (u v w : EuclideanSpace ℝ (Fin 3)) :
    scalarTriple u v w =
      u 0 * (v 1 * w 2 - v 2 * w 1) -
      u 1 * (v 0 * w 2 - v 2 * w 0) +
      u 2 * (v 0 * w 1 - v 1 * w 0) := rfl

theorem scalarTriple_add_right (u v w₁ w₂ : EuclideanSpace ℝ (Fin 3)) :
    scalarTriple u v (w₁ + w₂) = scalarTriple u v w₁ + scalarTriple u v w₂ := by
  simp only [scalarTriple_def, PiLp.add_apply]; ring

theorem scalarTriple_sub_right (u v w₁ w₂ : EuclideanSpace ℝ (Fin 3)) :
    scalarTriple u v (w₁ - w₂) = scalarTriple u v w₁ - scalarTriple u v w₂ := by
  simp only [scalarTriple_def, PiLp.sub_apply]; ring

@[simp]
theorem scalarTriple_smul_right (c : ℝ) (u v w : EuclideanSpace ℝ (Fin 3)) :
    scalarTriple u v (c • w) = c * scalarTriple u v w := by
  simp only [scalarTriple_def, PiLp.smul_apply, smul_eq_mul]; ring

@[simp]
theorem scalarTriple_self_left (u v : EuclideanSpace ℝ (Fin 3)) :
    scalarTriple u v u = 0 := by
  simp only [scalarTriple_def]; ring

@[simp]
theorem scalarTriple_self_right (u v : EuclideanSpace ℝ (Fin 3)) :
    scalarTriple u v v = 0 := by
  simp only [scalarTriple_def]; ring

/-- `det M₁ = -Δ`, where `M₁` has rows `v₁, v₂, v₃`. -/
theorem scalarTriple_v1_v2_v3 (p p' : Fin 3 → ℝ) :
    scalarTriple (vecV1Fin p) (vecV2Fin p') (vecV3Fin p p') = -delta3 p p' := by
  simp only [scalarTriple_def, vecV1Fin_apply, vecV2Fin_apply, vecV3Fin_apply,
    prefixWeight_three_zero, prefixWeight_three_one, prefixWeight_three_two, delta3_def]
  ring

/-- `det M₂ = Δ`, where `M₂` has rows `v₁, v₂, v₄`. -/
theorem scalarTriple_v1_v2_v4 (p p' : Fin 3 → ℝ) :
    scalarTriple (vecV1Fin p) (vecV2Fin p') (vecV4Fin p p') = delta3 p p' := by
  simp only [scalarTriple_def, vecV1Fin_apply, vecV2Fin_apply, vecV4Fin_apply,
    suffixWeight_three_zero, suffixWeight_three_one, suffixWeight_three_two, delta3_def]
  ring

/-- When `Δ ≠ 0`, `v₁, v₂, v₃` and `v₁, v₂, v₄` have opposite orientations in `ℝ³`, so the two
open trihedral angles `OpenTrihedralAngle v₁ v₂ v₃` and `OpenTrihedralAngle v₁ v₂ v₄` are
disjoint. -/
theorem openTrihedralAngle_disjoint_of_delta3_ne_zero {p p' : Fin 3 → ℝ}
    (hΔ : delta3 p p' ≠ 0) :
    Disjoint (OpenTrihedralAngle (vecV1Fin p) (vecV2Fin p') (vecV3Fin p p'))
      (OpenTrihedralAngle (vecV1Fin p) (vecV2Fin p') (vecV4Fin p p')) := by
  rw [Set.disjoint_left]
  rintro x ⟨a₁, b₁, c₁, _, _, hc₁, hx1⟩ ⟨a₂, b₂, c₂, _, _, hc₂, hx2⟩
  have hst1 : scalarTriple (vecV1Fin p) (vecV2Fin p') x = c₁ * (-delta3 p p') := by
    rw [hx1, scalarTriple_add_right, scalarTriple_add_right, scalarTriple_smul_right,
      scalarTriple_smul_right, scalarTriple_smul_right, scalarTriple_self_left,
      scalarTriple_self_right, scalarTriple_v1_v2_v3]
    ring
  have hst2 : scalarTriple (vecV1Fin p) (vecV2Fin p') x = c₂ * delta3 p p' := by
    rw [hx2, scalarTriple_add_right, scalarTriple_add_right, scalarTriple_smul_right,
      scalarTriple_smul_right, scalarTriple_smul_right, scalarTriple_self_left,
      scalarTriple_self_right, scalarTriple_v1_v2_v4]
    ring
  have hmul : (c₁ + c₂) * delta3 p p' = 0 := by linarith
  exact hΔ ((mul_eq_zero.mp hmul).resolve_left (ne_of_gt (add_pos hc₁ hc₂)))

theorem openRay_add_disjoint_left {p p' : Fin 3 → ℝ} (hΔ : delta3 p p' ≠ 0) :
    Disjoint (OpenRay (vecV1Fin p + vecV2Fin p')) (OpenRay (vecV1Fin p)) := by
  rw [Set.disjoint_left]
  rintro x ⟨t, ht, hx1⟩ ⟨s, _, hx2⟩
  have hst : scalarTriple (vecV1Fin p) (vecV2Fin p') (vecV3Fin p p') = 0 := by
    have hv : t • vecV2Fin p' = (s - t) • vecV1Fin p := by
      have h1 : t • (vecV1Fin p + vecV2Fin p') = s • vecV1Fin p := hx1.symm.trans hx2
      rw [smul_add] at h1
      calc t • vecV2Fin p' = (t • vecV1Fin p + t • vecV2Fin p') - t • vecV1Fin p := by module
        _ = s • vecV1Fin p - t • vecV1Fin p := by rw [h1]
        _ = (s - t) • vecV1Fin p := by module
    have hcomp : ∀ i, t * p' i = (s - t) * p i := fun i ↦ by
      simpa [PiLp.smul_apply, smul_eq_mul] using congr_fun (congr_arg WithLp.ofLp hv) i
    have h0 := hcomp 0; have h1 := hcomp 1; have h2 := hcomp 2
    have hmul : t * scalarTriple (vecV1Fin p) (vecV2Fin p') (vecV3Fin p p') = 0 := by
      simp only [scalarTriple_def, vecV1Fin_apply, vecV2Fin_apply, vecV3Fin_apply]
      linear_combination -(p 1 * prefixWeight p p' 2 - p 2 * prefixWeight p p' 1) * h0 +
        (p 0 * prefixWeight p p' 2 - p 2 * prefixWeight p p' 0) * h1 -
        (p 0 * prefixWeight p p' 1 - p 1 * prefixWeight p p' 0) * h2
    exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt ht)
  rw [scalarTriple_v1_v2_v3] at hst
  exact hΔ (neg_eq_zero.mp hst)

theorem openRay_add_disjoint_right {p p' : Fin 3 → ℝ} (hΔ : delta3 p p' ≠ 0) :
    Disjoint (OpenRay (vecV1Fin p + vecV2Fin p')) (OpenRay (vecV2Fin p')) := by
  rw [Set.disjoint_left]
  rintro x ⟨t, ht, hx1⟩ ⟨s, _, hx2⟩
  have hst : scalarTriple (vecV1Fin p) (vecV2Fin p') (vecV3Fin p p') = 0 := by
    have hv : t • vecV1Fin p = (s - t) • vecV2Fin p' := by
      have h1 : t • (vecV1Fin p + vecV2Fin p') = s • vecV2Fin p' := hx1.symm.trans hx2
      rw [smul_add] at h1
      calc t • vecV1Fin p = (t • vecV1Fin p + t • vecV2Fin p') - t • vecV2Fin p' := by module
        _ = s • vecV2Fin p' - t • vecV2Fin p' := by rw [h1]
        _ = (s - t) • vecV2Fin p' := by module
    have hcomp : ∀ i, t * p i = (s - t) * p' i := fun i ↦ by
      simpa [PiLp.smul_apply, smul_eq_mul] using congr_fun (congr_arg WithLp.ofLp hv) i
    have h0 := hcomp 0; have h1 := hcomp 1; have h2 := hcomp 2
    have hmul : t * scalarTriple (vecV1Fin p) (vecV2Fin p') (vecV3Fin p p') = 0 := by
      simp only [scalarTriple_def, vecV1Fin_apply, vecV2Fin_apply, vecV3Fin_apply]
      linear_combination (p' 1 * prefixWeight p p' 2 - p' 2 * prefixWeight p p' 1) * h0 -
        (p' 0 * prefixWeight p p' 2 - p' 2 * prefixWeight p p' 0) * h1 +
        (p' 0 * prefixWeight p p' 1 - p' 1 * prefixWeight p p' 0) * h2
    exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt ht)
  rw [scalarTriple_v1_v2_v3] at hst
  exact hΔ (neg_eq_zero.mp hst)

/-! ### Proposition 1 (`PON1`) -/

private theorem vecV1Fin_mem_openAngle_v3_v4_of_delta3_eq_zero {p p' : Fin 3 → ℝ}
    (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i) (hΔ : delta3 p p' = 0) :
    vecV1Fin p ∈ OpenAngle (vecV3Fin p p') (vecV4Fin p p') := by
  by_cases h02 : p 0 * p' 2 = p 2 * p' 0
  · rcases delta3_eq_zero_of_two_ratios hp hp' hΔ (Or.inr (Or.inr h02)) with ⟨h01, h12, _⟩
    set P' := ∑ j : Fin 3, p' j
    have hP' : 0 < P' := Finset.sum_pos (fun j _ ↦ hp' j) ⟨0, Finset.mem_univ 0⟩
    refine ⟨1 / (2 * P'), 1 / (2 * P'), by positivity, by positivity, ?_⟩
    ext i
    have hsum : prefixWeight p p' i + suffixWeight p p' i =
        P' * p i + (∑ j : Fin 3, p j) * p' i := prefixWeight_add_suffixWeight p p' i
    have hp_rel : (∑ j : Fin 3, p j) * p' i = P' * p i := by
      dsimp [P']; simp only [sum_fin_three]
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · linear_combination -h01 - h02
      · linear_combination h01 - h12
      · linear_combination h02 + h12
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vecV1Fin_apply,
      vecV3Fin_apply, vecV4Fin_apply]
    have hP'_ne : P' ≠ 0 := ne_of_gt hP'
    calc p i = (2 * P' * p i) / (2 * P') :=
          (mul_div_cancel_left₀ (p i) (mul_ne_zero two_ne_zero hP'_ne)).symm
      _ = (prefixWeight p p' i + suffixWeight p p' i) / (2 * P') := by
            rw [hsum, hp_rel]; ring
      _ = 1 / (2 * P') * prefixWeight p p' i + 1 / (2 * P') * suffixWeight p p' i := by ring
  · set P := p 0 + p 1 + p 2
    set α := p 2 * (p 0 * p' 1 + P * p' 0)
    set β := p 0 * (p 2 * p' 1 + P * p' 2)
    set γ := p' 0 * α + ((p 0 * p' 0 + p 0 * (p' 1 + p' 2) + p' 0 * (p 1 + p 2)) / p 0) * β
    have hα : 0 < α := mul_pos (hp 2) (add_pos (mul_pos (hp 0) (hp' 1))
      (mul_pos (by dsimp [P]; linarith [hp 0, hp 1, hp 2]) (hp' 0)))
    have hβ : 0 < β := mul_pos (hp 0) (add_pos (mul_pos (hp 2) (hp' 1))
      (mul_pos (by dsimp [P]; linarith [hp 0, hp 1, hp 2]) (hp' 2)))
    have hterm : 0 < (p 0 * p' 0 + p 0 * (p' 1 + p' 2) + p' 0 * (p 1 + p 2)) / p 0 := by
      have := hp 0; have := hp 1; have := hp 2
      have := hp' 0; have := hp' 1; have := hp' 2
      positivity
    have hγ : 0 < γ := add_pos (mul_pos (hp' 0) hα) (mul_pos hterm hβ)
    have hp0_ne : p 0 ≠ 0 := ne_of_gt (hp 0)
    set diff := α • vecV3Fin p p' + β • vecV4Fin p p' - γ • vecV1Fin p
    have hd0 : diff 0 = 0 := by
      simp only [diff, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        vecV1Fin_apply, vecV3Fin_apply, vecV4Fin_apply,
        prefixWeight_three_zero, suffixWeight_three_zero]
      unfold γ; field_simp [hp0_ne]; ring
    have hd2 : diff 2 = 0 := by
      simp only [diff, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        vecV1Fin_apply, vecV3Fin_apply, vecV4Fin_apply,
        prefixWeight_three_two, suffixWeight_three_two]
      unfold γ α β P; field_simp [hp0_ne]; ring
    have hst : scalarTriple (vecV1Fin p) (vecV2Fin p') diff = 0 := by
      simp only [diff, scalarTriple_sub_right, scalarTriple_add_right, scalarTriple_smul_right,
        scalarTriple_self_left, scalarTriple_v1_v2_v3, scalarTriple_v1_v2_v4, hΔ]
      ring
    have hd1 : diff 1 = 0 := by
      have hst_simp : scalarTriple (vecV1Fin p) (vecV2Fin p') diff =
          -diff 1 * (p 0 * p' 2 - p 2 * p' 0) := by
        simp only [scalarTriple_def, vecV1Fin_apply, vecV2Fin_apply, hd0, hd2]; ring
      rw [hst_simp] at hst
      have hdiff_ne : p 0 * p' 2 - p 2 * p' 0 ≠ 0 := sub_ne_zero.mpr h02
      exact neg_eq_zero.mp ((mul_eq_zero.mp hst).resolve_right hdiff_ne)
    refine ⟨α / γ, β / γ, div_pos hα hγ, div_pos hβ hγ, ?_⟩
    ext i
    have hdi : diff i = 0 := by fin_cases i <;> assumption
    simp only [diff, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      vecV1Fin_apply, vecV3Fin_apply, vecV4Fin_apply] at hdi
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vecV1Fin_apply,
      vecV3Fin_apply, vecV4Fin_apply]
    have hγ_ne : γ ≠ 0 := ne_of_gt hγ
    calc p i = (γ * p i) / γ := (mul_div_cancel_left₀ (p i) hγ_ne).symm
      _ = (α * prefixWeight p p' i + β * suffixWeight p p' i) / γ := by
            rw [sub_eq_zero.mp hdi]
      _ = α / γ * prefixWeight p p' i + β / γ * suffixWeight p p' i := by ring

private theorem vecV2Fin_mem_openAngle_v3_v4_of_delta3_eq_zero {p p' : Fin 3 → ℝ}
    (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i) (hΔ : delta3 p p' = 0) :
    vecV2Fin p' ∈ OpenAngle (vecV3Fin p p') (vecV4Fin p p') := by
  have hΔ' : delta3 p' p = 0 := by rw [delta3_swap, hΔ, neg_zero]
  rcases vecV1Fin_mem_openAngle_v3_v4_of_delta3_eq_zero hp' hp hΔ' with ⟨a, b, ha, hb, hv⟩
  refine ⟨a, b, ha, hb, ?_⟩
  ext i
  have hvi := congr_fun (congr_arg WithLp.ofLp hv) i
  have hpw : prefixWeight p' p i = prefixWeight p p' i := by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      prefixWeight_three_zero, prefixWeight_three_one, prefixWeight_three_two] <;> ring
  have hsw : suffixWeight p' p i = suffixWeight p p' i := by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      suffixWeight_three_zero, suffixWeight_three_one, suffixWeight_three_two] <;> ring
  simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vecV1Fin_apply,
    vecV2Fin_apply, vecV3Fin_apply, vecV4Fin_apply, hpw, hsw] using hvi

/-- Proposition 1(a) (`PON1` a): when `Δ ≠ 0`, `AreaAttainableFin 3 p p'` is the union of two
disjoint open trihedral angles sharing the open face `OpenAngle v₁ v₂` (which equals
`AreaAttainableParallelFin 3 p p'` and contains the open ray `OpenRay (v₁ + v₂)` distinct from
`OpenRay v₁` and `OpenRay v₂`). -/
theorem prop_one_a {p p' : Fin 3 → ℝ} (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i)
    (hΔ : delta3 p p' ≠ 0) :
    AreaAttainableFin 3 p p' =
      OpenAngle (vecV1Fin p) (vecV2Fin p') ∪
      OpenTrihedralAngle (vecV1Fin p) (vecV2Fin p') (vecV3Fin p p') ∪
      OpenTrihedralAngle (vecV1Fin p) (vecV2Fin p') (vecV4Fin p p') ∧
    Disjoint (OpenTrihedralAngle (vecV1Fin p) (vecV2Fin p') (vecV3Fin p p'))
      (OpenTrihedralAngle (vecV1Fin p) (vecV2Fin p') (vecV4Fin p p')) ∧
    AreaAttainableParallelFin 3 p p' = OpenAngle (vecV1Fin p) (vecV2Fin p') ∧
    OpenRay (vecV1Fin p + vecV2Fin p') ⊆ OpenAngle (vecV1Fin p) (vecV2Fin p') ∧
    Disjoint (OpenRay (vecV1Fin p + vecV2Fin p')) (OpenRay (vecV1Fin p)) ∧
    Disjoint (OpenRay (vecV1Fin p + vecV2Fin p')) (OpenRay (vecV2Fin p')) :=
  ⟨areaAttainableFin_eq_union hp hp',
   openTrihedralAngle_disjoint_of_delta3_ne_zero hΔ,
   areaAttainableParallelFin_eq_openAngle hp hp',
   openRay_add_subset_openAngle (vecV1Fin p) (vecV2Fin p'),
   openRay_add_disjoint_left hΔ,
   openRay_add_disjoint_right hΔ⟩

/-- Universal refutation of the literal single-ray description in Proposition 1(a) (`PON1`,
`main.tex`, lines 127–130, 191): whenever `Δ ≠ 0`, `AreaAttainableFin 3 p p'` is never equal
to the union of any single open ray `OpenRay w` with the two open trihedral angles
`OpenTrihedralAngle v₁ v₂ v₃` and `OpenTrihedralAngle v₁ v₂ v₄`, because trapezoids with
`AB ∥ CD` realize the entire open face `OpenAngle v₁ v₂`. -/
theorem prop_one_a_single_ray_ne {p p' : Fin 3 → ℝ} (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i)
    (hΔ : delta3 p p' ≠ 0) (w : EuclideanSpace ℝ (Fin 3)) :
    AreaAttainableFin 3 p p' ≠
      OpenRay w ∪
      OpenTrihedralAngle (vecV1Fin p) (vecV2Fin p') (vecV3Fin p p') ∪
      OpenTrihedralAngle (vecV1Fin p) (vecV2Fin p') (vecV4Fin p p') := by
  intro heq
  have hmem_ray : ∀ a b : ℝ, 0 < a → 0 < b →
      a • vecV1Fin p + b • vecV2Fin p' ∈ OpenRay w := by
    intro a b ha hb
    have hx : a • vecV1Fin p + b • vecV2Fin p' ∈ AreaAttainableFin 3 p p' := by
      rw [(prop_one_a hp hp' hΔ).1]
      exact Or.inl (Or.inl ⟨a, b, ha, hb, rfl⟩)
    rw [heq] at hx
    rcases hx with (hray | ⟨a', b', c', _, _, hc', htri⟩) | ⟨a', b', c', _, _, hc', htri⟩
    · exact hray
    · have hst := congr_arg (scalarTriple (vecV1Fin p) (vecV2Fin p')) htri
      simp only [scalarTriple_add_right, scalarTriple_smul_right, scalarTriple_self_left,
        scalarTriple_self_right, scalarTriple_v1_v2_v3] at hst
      have hmul : c' * delta3 p p' = 0 := by linarith
      exact absurd ((mul_eq_zero.mp hmul).resolve_left (ne_of_gt hc')) hΔ
    · have hst := congr_arg (scalarTriple (vecV1Fin p) (vecV2Fin p')) htri
      simp only [scalarTriple_add_right, scalarTriple_smul_right, scalarTriple_self_left,
        scalarTriple_self_right, scalarTriple_v1_v2_v4] at hst
      have hmul : c' * delta3 p p' = 0 := by linarith
      exact absurd ((mul_eq_zero.mp hmul).resolve_left (ne_of_gt hc')) hΔ
  rcases hmem_ray 1 1 zero_lt_one zero_lt_one with ⟨t₁, ht₁, hx₁⟩
  rcases hmem_ray 1 2 zero_lt_one (by norm_num) with ⟨t₂, ht₂, hx₂⟩
  have hlin : (t₂ - t₁) • vecV1Fin p + (t₂ - 2 * t₁) • vecV2Fin p' = 0 := by
    have h12 : t₂ • ((1 : ℝ) • vecV1Fin p + (1 : ℝ) • vecV2Fin p') =
        t₁ • ((1 : ℝ) • vecV1Fin p + (2 : ℝ) • vecV2Fin p') := by
      rw [hx₁, hx₂, smul_smul, smul_smul, mul_comm]
    calc (t₂ - t₁) • vecV1Fin p + (t₂ - 2 * t₁) • vecV2Fin p'
        = t₂ • ((1 : ℝ) • vecV1Fin p + (1 : ℝ) • vecV2Fin p') -
          t₁ • ((1 : ℝ) • vecV1Fin p + (2 : ℝ) • vecV2Fin p') := by module
      _ = 0 := sub_eq_zero.mpr h12
  have hcomp : ∀ i, (t₂ - t₁) * p i + (t₂ - 2 * t₁) * p' i = 0 := fun i ↦ by
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
      congr_fun (congr_arg WithLp.ofLp hlin) i
  have hdet_ne : p 0 * p' 1 - p 1 * p' 0 ≠ 0 ∨ p 0 * p' 2 - p 2 * p' 0 ≠ 0 := by
    by_contra hboth
    rw [not_or, not_ne_iff, not_ne_iff] at hboth
    exact hΔ (eq_ratios_of_two_eq hp hp'
      (Or.inr (Or.inl ⟨sub_eq_zero.mp hboth.1, sub_eq_zero.mp hboth.2⟩))).2.2.2
  have hzero : t₂ - t₁ = 0 ∧ t₂ - 2 * t₁ = 0 := by
    rcases hdet_ne with h01 | h02
    · have ha : (t₂ - t₁) * (p 0 * p' 1 - p 1 * p' 0) = 0 := by
        linear_combination p' 1 * hcomp 0 - p' 0 * hcomp 1
      have ha0 : t₂ - t₁ = 0 := (mul_eq_zero.mp ha).resolve_right h01
      have hb0 : t₂ - 2 * t₁ = 0 :=
        (mul_eq_zero.mp (by simpa [ha0] using hcomp 0)).resolve_right (ne_of_gt (hp' 0))
      exact ⟨ha0, hb0⟩
    · have ha : (t₂ - t₁) * (p 0 * p' 2 - p 2 * p' 0) = 0 := by
        linear_combination p' 2 * hcomp 0 - p' 0 * hcomp 2
      have ha0 : t₂ - t₁ = 0 := (mul_eq_zero.mp ha).resolve_right h02
      have hb0 : t₂ - 2 * t₁ = 0 :=
        (mul_eq_zero.mp (by simpa [ha0] using hcomp 0)).resolve_right (ne_of_gt (hp' 0))
      exact ⟨ha0, hb0⟩
  linarith

/-- Proposition 1(b) (`PON1` b): when `Δ = 0`, `AreaAttainableFin 3 p p'` is the open angle
`OpenAngle v₃ v₄`, lying in the plane `(1)` when `p₁ : p'₁ ≠ p₃ : p'₃` and in the plane `(2)`
when `p₁ : p'₁ = p₃ : p'₃`. -/
theorem prop_one_b {p p' : Fin 3 → ℝ} (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i)
    (hΔ : delta3 p p' = 0) :
    AreaAttainableFin 3 p p' = OpenAngle (vecV3Fin p p') (vecV4Fin p p') ∧
    (p 0 * p' 2 ≠ p 2 * p' 0 →
      ∀ x ∈ AreaAttainableFin 3 p p',
        (p 1 * p' 2 - p 2 * p' 1) * x 0 +
        (p 2 * p' 0 - p 0 * p' 2) * x 1 +
        (p 0 * p' 1 - p 1 * p' 0) * x 2 = 0) ∧
    (p 0 * p' 2 = p 2 * p' 0 →
      ∀ x ∈ AreaAttainableFin 3 p p',
        ((p 1 + p 2) / p 0) * x 0 -
        ((p 0 + 2 * p 1 + p 2) / p 1) * x 1 +
        ((p 0 + p 1) / p 2) * x 2 = 0) := by
  have hatt : AreaAttainableFin 3 p p' = OpenAngle (vecV3Fin p p') (vecV4Fin p p') := by
    apply Set.Subset.antisymm
    · rw [areaAttainableFin_eq_union hp hp']
      rcases vecV1Fin_mem_openAngle_v3_v4_of_delta3_eq_zero hp hp' hΔ with ⟨a₁, b₁, ha₁, hb₁, hv1⟩
      rcases vecV2Fin_mem_openAngle_v3_v4_of_delta3_eq_zero hp hp' hΔ with ⟨a₂, b₂, ha₂, hb₂, hv2⟩
      rintro x ((⟨a, b, ha, hb, rfl⟩ | ⟨a, b, c, ha, hb, hc, rfl⟩) |
        ⟨a, b, c, ha, hb, hc, rfl⟩)
      · refine ⟨a * a₁ + b * a₂, a * b₁ + b * b₂, by positivity, by positivity, ?_⟩
        rw [hv1, hv2]; module
      · refine ⟨a * a₁ + b * a₂ + c, a * b₁ + b * b₂, by positivity, by positivity, ?_⟩
        rw [hv1, hv2]; module
      · refine ⟨a * a₁ + b * a₂, a * b₁ + b * b₂ + c, by positivity, by positivity, ?_⟩
        rw [hv1, hv2]; module
    · set P := ∑ j : Fin 3, p j
      set P' := ∑ j : Fin 3, p' j
      have hP : 0 < P := Finset.sum_pos (fun j _ ↦ hp j) ⟨0, Finset.mem_univ 0⟩
      have hP' : 0 < P' := Finset.sum_pos (fun j _ ↦ hp' j) ⟨0, Finset.mem_univ 0⟩
      rw [areaAttainableFin_eq_union hp hp']
      exact openAngle_subset_union_trihedral hP' hP (vecV3Fin_add_vecV4Fin p p')
  refine ⟨hatt, ?_, ?_⟩
  · intro _ x hx
    rw [hatt] at hx
    rcases hx with ⟨a, b, _, _, rfl⟩
    have h3 : (p 1 * p' 2 - p 2 * p' 1) * vecV3Fin p p' 0 +
        (p 2 * p' 0 - p 0 * p' 2) * vecV3Fin p p' 1 +
        (p 0 * p' 1 - p 1 * p' 0) * vecV3Fin p p' 2 = 0 := by
      have hst := scalarTriple_v1_v2_v3 p p'
      rw [hΔ, neg_zero] at hst
      simp only [scalarTriple_def, vecV1Fin_apply, vecV2Fin_apply] at hst
      linear_combination hst
    have h4 : (p 1 * p' 2 - p 2 * p' 1) * vecV4Fin p p' 0 +
        (p 2 * p' 0 - p 0 * p' 2) * vecV4Fin p p' 1 +
        (p 0 * p' 1 - p 1 * p' 0) * vecV4Fin p p' 2 = 0 := by
      have hst := scalarTriple_v1_v2_v4 p p'
      rw [hΔ] at hst
      simp only [scalarTriple_def, vecV1Fin_apply, vecV2Fin_apply] at hst
      linear_combination hst
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination a * h3 + b * h4
  · intro h02 x hx
    rw [hatt] at hx
    rcases hx with ⟨a, b, _, _, rfl⟩
    rcases delta3_eq_zero_of_two_ratios hp hp' hΔ (Or.inr (Or.inr h02)) with ⟨h01, _, _⟩
    have hp0_ne : p 0 ≠ 0 := ne_of_gt (hp 0)
    have hp1_ne : p 1 ≠ 0 := ne_of_gt (hp 1)
    have hp2_ne : p 2 ≠ 0 := ne_of_gt (hp 2)
    have hp'1 : p' 1 = (p' 0 / p 0) * p 1 := by
      calc p' 1 = (p 0 * p' 1) / p 0 := (mul_div_cancel_left₀ _ hp0_ne).symm
        _ = (p 1 * p' 0) / p 0 := by rw [h01]
        _ = (p' 0 / p 0) * p 1 := by ring
    have hp'2 : p' 2 = (p' 0 / p 0) * p 2 := by
      calc p' 2 = (p 0 * p' 2) / p 0 := (mul_div_cancel_left₀ _ hp0_ne).symm
        _ = (p 2 * p' 0) / p 0 := by rw [h02]
        _ = (p' 0 / p 0) * p 2 := by ring
    have h3 : ((p 1 + p 2) / p 0) * vecV3Fin p p' 0 -
        ((p 0 + 2 * p 1 + p 2) / p 1) * vecV3Fin p p' 1 +
        ((p 0 + p 1) / p 2) * vecV3Fin p p' 2 = 0 := by
      simp only [vecV3Fin_apply, prefixWeight_three_zero, prefixWeight_three_one,
        prefixWeight_three_two, hp'1, hp'2]
      field_simp [hp0_ne, hp1_ne, hp2_ne]
      ring
    have h4 : ((p 1 + p 2) / p 0) * vecV4Fin p p' 0 -
        ((p 0 + 2 * p 1 + p 2) / p 1) * vecV4Fin p p' 1 +
        ((p 0 + p 1) / p 2) * vecV4Fin p p' 2 = 0 := by
      simp only [vecV4Fin_apply, suffixWeight_three_zero, suffixWeight_three_one,
        suffixWeight_three_two, hp'1, hp'2]
      field_simp [hp0_ne, hp1_ne, hp2_ne]
      ring
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination a * h3 + b * h4

/-! ### Corollary 1 (`CON1`) and trapezoid counterexample -/

/-- Exact opposite-side parallelism characterization when `Δ ≠ 0`: for a convex quadrilateral
`ABCD`, `AB ∥ CD` holds if and only if `(𝒜₁, 𝒜₂, 𝒜₃)` lies in the open angle `OpenAngle v₁ v₂`. -/
theorem cor_one_parallel_iff {A B C D : E2} (hconv : IsConvexQuad A B C D)
    {p p' : Fin 3 → ℝ} (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i)
    (hΔ : delta3 p p' ≠ 0) :
    AreParallelOpposite A B C D ↔
      stripAreaVec A B C D p p' ∈ OpenAngle (vecV1Fin p) (vecV2Fin p') := by
  constructor
  · intro hpar
    rw [← areaAttainableParallelFin_eq_openAngle hp hp']
    exact ⟨A, B, C, D, hconv, hpar, rfl⟩
  · intro hmem
    by_contra hnotpar
    rcases hmem with ⟨a, b, _, _, hvec⟩
    have hregime : InRegimeQ1 A B C D ∨ InRegimeQ2 A B C D := by
      rcases hconv with h1 | h2
      · rcases lt_trichotomy (planarDet (B - A) (C - D)) 0 with hlt | heq | hgt
        · exact Or.inr (Or.inl ⟨h1, hlt⟩)
        · exact absurd heq hnotpar
        · exact Or.inl (Or.inl ⟨h1, hgt⟩)
      · rcases lt_trichotomy (planarDet (C - D) (B - A)) 0 with hlt | heq | hgt
        · exact Or.inr (Or.inr ⟨h2, hlt⟩)
        · apply absurd _ hnotpar
          rw [areParallelOpposite_def, planarDet_swap, heq, neg_zero]
        · exact Or.inl (Or.inr ⟨h2, hgt⟩)
    rcases hregime with hq1 | hq2
    · have hmem1 : stripAreaVec A B C D p p' ∈
          OpenTrihedralAngle (vecV1Fin p) (vecV2Fin p') (vecV3Fin p p') := by
        rw [← areaAttainableQ1Fin_eq_openTrihedralAngle hp hp']
        exact ⟨A, B, C, D, hq1, rfl⟩
      rcases hmem1 with ⟨a', b', c', _, _, hc', hvec'⟩
      have hst := congr_arg (scalarTriple (vecV1Fin p) (vecV2Fin p')) (hvec.symm.trans hvec')
      simp only [scalarTriple_add_right, scalarTriple_smul_right, scalarTriple_self_left,
        scalarTriple_self_right, scalarTriple_v1_v2_v3] at hst
      have hmul : c' * delta3 p p' = 0 := by linarith
      exact hΔ ((mul_eq_zero.mp hmul).resolve_left (ne_of_gt hc'))
    · have hmem2 : stripAreaVec A B C D p p' ∈
          OpenTrihedralAngle (vecV1Fin p) (vecV2Fin p') (vecV4Fin p p') := by
        rw [← areaAttainableQ2Fin_eq_openTrihedralAngle hp hp']
        exact ⟨A, B, C, D, hq2, rfl⟩
      rcases hmem2 with ⟨a', b', c', _, _, hc', hvec'⟩
      have hst := congr_arg (scalarTriple (vecV1Fin p) (vecV2Fin p')) (hvec.symm.trans hvec')
      simp only [scalarTriple_add_right, scalarTriple_smul_right, scalarTriple_self_left,
        scalarTriple_self_right, scalarTriple_v1_v2_v4] at hst
      have hmul : c' * delta3 p p' = 0 := by linarith
      exact hΔ ((mul_eq_zero.mp hmul).resolve_left (ne_of_gt hc'))

/-- General parallelogram characterization when `Δ ≠ 0` (without assuming `∑ p = ∑ p'`): `ABCD`
is a parallelogram if and only if `(𝒜₁, 𝒜₂, 𝒜₃)` lies on the open ray generated by
`(∑ p)⁻¹ • v₁ + (∑ p')⁻¹ • v₂`. -/
theorem cor_one_parallelogram_iff_general {A B C D : E2} (hconv : IsConvexQuad A B C D)
    {p p' : Fin 3 → ℝ} (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i)
    (hΔ : delta3 p p' ≠ 0) :
    IsParallelogram A B C D ↔
      stripAreaVec A B C D p p' ∈
        OpenRay ((1 / (p 0 + p 1 + p 2)) • vecV1Fin p +
          (1 / (p' 0 + p' 1 + p' 2)) • vecV2Fin p') := by
  set P := p 0 + p 1 + p 2
  set P' := p' 0 + p' 1 + p' 2
  have hP : 0 < P := by dsimp [P]; linarith [hp 0, hp 1, hp 2]
  have hP' : 0 < P' := by dsimp [P']; linarith [hp' 0, hp' 1, hp' 2]
  have hsum_eq : ∑ j : Fin 3, p j = P := sum_fin_three p
  have hsum'_eq : ∑ j : Fin 3, p' j = P' := sum_fin_three p'
  have hlin_indep : ∀ a b : ℝ, a • vecV1Fin p + b • vecV2Fin p' = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    have hcomp : ∀ i, a * p i + b * p' i = 0 := fun i ↦ by
      simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
        congr_fun (congr_arg WithLp.ofLp hab) i
    have hdet_ne : p 0 * p' 1 - p 1 * p' 0 ≠ 0 ∨ p 0 * p' 2 - p 2 * p' 0 ≠ 0 := by
      by_contra hboth
      rw [not_or, not_ne_iff, not_ne_iff] at hboth
      exact hΔ (eq_ratios_of_two_eq hp hp'
        (Or.inr (Or.inl ⟨sub_eq_zero.mp hboth.1, sub_eq_zero.mp hboth.2⟩))).2.2.2
    rcases hdet_ne with h01 | h02
    · have ha : a * (p 0 * p' 1 - p 1 * p' 0) = 0 := by
        linear_combination p' 1 * hcomp 0 - p' 0 * hcomp 1
      have ha0 : a = 0 := (mul_eq_zero.mp ha).resolve_right h01
      have hb0 : b = 0 := (mul_eq_zero.mp (by simpa [ha0] using hcomp 0)).resolve_right
        (ne_of_gt (hp' 0))
      exact ⟨ha0, hb0⟩
    · have ha : a * (p 0 * p' 2 - p 2 * p' 0) = 0 := by
        linear_combination p' 2 * hcomp 0 - p' 0 * hcomp 2
      have ha0 : a = 0 := (mul_eq_zero.mp ha).resolve_right h02
      have hb0 : b = 0 := (mul_eq_zero.mp (by simpa [ha0] using hcomp 0)).resolve_right
        (ne_of_gt (hp' 0))
      exact ⟨ha0, hb0⟩
  have hformula : ∀ A' B' C' D' : E2, IsCCWConvexQuad A' B' C' D' →
      AreParallelOpposite A' B' C' D' →
      stripAreaVec A' B' C' D' p p' =
        (planarDet (B' - A') (D' - A') / (2 * P)) • vecV1Fin p +
        (planarDet (C' - D') (D' - A') / (2 * P')) • vecV2Fin p' := by
    intro A' B' C' D' hccw hpar
    ext i
    have h2 := two_mul_stripArea_eq hccw hp hp' i
    rw [hpar, zero_div, zero_mul, add_zero, hsum_eq, hsum'_eq] at h2
    simp only [stripAreaVec_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      vecV1Fin_apply, vecV2Fin_apply]
    have hP_ne : P ≠ 0 := ne_of_gt hP
    have hP'_ne : P' ≠ 0 := ne_of_gt hP'
    field_simp [hP_ne, hP'_ne] at h2 ⊢
    linarith
  constructor
  · intro hpara
    suffices hccw : ∀ A' B' C' D' : E2, IsCCWConvexQuad A' B' C' D' →
        IsParallelogram A' B' C' D' →
        stripAreaVec A' B' C' D' p p' ∈
          OpenRay ((1 / P) • vecV1Fin p + (1 / P') • vecV2Fin p') by
      rcases hconv with h1 | h2
      · exact hccw A B C D h1 hpara
      · rw [← stripAreaVec_reflectY]
        refine hccw _ _ _ _ h2.rev_reflectY ?_
        rw [isParallelogram_def, ← reflectY_sub, ← reflectY_sub, hpara]
    intro A' B' C' D' h1 hpara'
    rcases (isCCWConvexQuad_iff_cross A' B' C' D').mp h1 with ⟨hc1, _, _, _⟩
    refine ⟨planarDet (B' - A') (D' - A') / 2, by linarith, ?_⟩
    have hs1 : planarDet (C' - D') (D' - A') / (2 * P) =
        (planarDet (C' - D') (D' - A') / 2) * (1 / P) := by
      field_simp [ne_of_gt hP]
    have hs2 : planarDet (C' - D') (D' - A') / (2 * P') =
        (planarDet (C' - D') (D' - A') / 2) * (1 / P') := by
      field_simp [ne_of_gt hP']
    rw [hformula A' B' C' D' h1 hpara'.areParallelOpposite, hpara', smul_add,
      ← mul_smul, ← mul_smul, hs1, hs2]
  · intro hray
    rcases hray with ⟨t, _, hvec⟩
    have hang : stripAreaVec A B C D p p' ∈ OpenAngle (vecV1Fin p) (vecV2Fin p') :=
      ⟨t * (1 / P), t * (1 / P'), by positivity, by positivity, by
        rw [hvec, smul_add, mul_smul, mul_smul]⟩
    have hpar : AreParallelOpposite A B C D :=
      (cor_one_parallel_iff hconv hp hp' hΔ).mpr hang
    suffices hccw : ∀ A' B' C' D' : E2, IsCCWConvexQuad A' B' C' D' →
        AreParallelOpposite A' B' C' D' →
        stripAreaVec A' B' C' D' p p' =
          t • ((1 / P) • vecV1Fin p + (1 / P') • vecV2Fin p') →
        IsParallelogram A' B' C' D' by
      rcases hconv with h1 | h2
      · exact hccw A B C D h1 hpar hvec
      · have hpar' : AreParallelOpposite (reflectY A) (reflectY B) (reflectY C) (reflectY D) := by
          rw [areParallelOpposite_def, ← reflectY_sub, ← reflectY_sub, planarDet_reflectY]
          rw [areParallelOpposite_def] at hpar
          rw [hpar, neg_zero]
        have hpara' := hccw _ _ _ _ h2.rev_reflectY hpar'
          (by rw [stripAreaVec_reflectY]; exact hvec)
        rw [isParallelogram_def] at hpara' ⊢
        have hsub : reflectY (B - A) = reflectY (C - D) := by
          rw [reflectY_sub, reflectY_sub]; exact hpara'
        have hsub0 := congr_arg (fun v : E2 ↦ v 0) hsub
        have hsub1 := congr_arg (fun v : E2 ↦ v 1) hsub
        simp only [reflectY_zero, reflectY_one, PiLp.sub_apply] at hsub0 hsub1
        ext i; fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, PiLp.sub_apply] <;> linarith
    intro A' B' C' D' h1 hpar' hvec'
    rw [hformula A' B' C' D' h1 hpar', smul_add, smul_smul, smul_smul] at hvec'
    have hzero : (planarDet (B' - A') (D' - A') / (2 * P) - t * (1 / P)) • vecV1Fin p +
        (planarDet (C' - D') (D' - A') / (2 * P') - t * (1 / P')) • vecV2Fin p' = 0 := by
      have hsub :
          (planarDet (B' - A') (D' - A') / (2 * P) - t * (1 / P)) • vecV1Fin p +
            (planarDet (C' - D') (D' - A') / (2 * P') - t * (1 / P')) • vecV2Fin p' =
          ((planarDet (B' - A') (D' - A') / (2 * P)) • vecV1Fin p +
            (planarDet (C' - D') (D' - A') / (2 * P')) • vecV2Fin p') -
          ((t * (1 / P)) • vecV1Fin p + (t * (1 / P')) • vecV2Fin p') := by module
      rw [hsub, sub_eq_zero]
      exact hvec'
    rcases hlin_indep _ _ hzero with ⟨hc1_eq, hc2_eq⟩
    have hP_ne : P ≠ 0 := ne_of_gt hP
    have hP'_ne : P' ≠ 0 := ne_of_gt hP'
    have hdet_eq : planarDet (B' - A') (D' - A') = planarDet (C' - D') (D' - A') := by
      have h1' : planarDet (B' - A') (D' - A') = 2 * t := by
        have hsub0 := sub_eq_zero.mp hc1_eq
        field_simp [hP_ne] at hsub0; linarith
      have h2' : planarDet (C' - D') (D' - A') = 2 * t := by
        have hsub0 := sub_eq_zero.mp hc2_eq
        field_simp [hP'_ne] at hsub0; linarith
      linarith
    rcases (isCCWConvexQuad_iff_cross A' B' C' D').mp h1 with ⟨hc1_pos, _, _, _⟩
    have hcol : (B' - A') 0 * (C' - D') 1 = (B' - A') 1 * (C' - D') 0 :=
      sub_eq_zero.mp hpar'
    have hdet_diff : ((B' - A') - (C' - D')) 0 * (D' - A') 1 -
        ((B' - A') - (C' - D')) 1 * (D' - A') 0 = 0 := by
      simp only [PiLp.sub_apply, planarDet_def] at hdet_eq ⊢; linarith
    simp only [PiLp.sub_apply, planarDet_def] at hcol hdet_diff hc1_pos
    have hdet_ne : (B' 0 - A' 0) * (D' 1 - A' 1) - (B' 1 - A' 1) * (D' 0 - A' 0) ≠ 0 :=
      ne_of_gt hc1_pos
    rw [isParallelogram_def]
    ext i; fin_cases i <;> simp only [PiLp.sub_apply]
    · have hmul : ((B' 0 - A' 0) - (C' 0 - D' 0)) *
          ((B' 0 - A' 0) * (D' 1 - A' 1) - (B' 1 - A' 1) * (D' 0 - A' 0)) = 0 := by
        linear_combination (B' 0 - A' 0) * hdet_diff - (D' 0 - A' 0) * hcol
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hdet_ne)
    · have hmul : ((B' 1 - A' 1) - (C' 1 - D' 1)) *
          ((B' 0 - A' 0) * (D' 1 - A' 1) - (B' 1 - A' 1) * (D' 0 - A' 0)) = 0 := by
        linear_combination (B' 1 - A' 1) * hdet_diff - (D' 1 - A' 1) * hcol
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hdet_ne)

/-- Corollary 1 (`CON1`, exact parallelogram characterization under equal ratio sums): when
`Δ ≠ 0` and `p₁ + p₂ + p₃ = p'₁ + p'₂ + p'₃`, a convex quadrilateral `ABCD` is a parallelogram if
and only if `(𝒜₁, 𝒜₂, 𝒜₃)` satisfies `(3)`, i.e. lies on `OpenRay (v₁ + v₂)`. -/
theorem cor_one_parallelogram_iff {A B C D : E2} (hconv : IsConvexQuad A B C D)
    {p p' : Fin 3 → ℝ} (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i)
    (hsum : p 0 + p 1 + p 2 = p' 0 + p' 1 + p' 2) (hΔ : delta3 p p' ≠ 0) :
    IsParallelogram A B C D ↔
      stripAreaVec A B C D p p' ∈ OpenRay (vecV1Fin p + vecV2Fin p') := by
  rw [cor_one_parallelogram_iff_general hconv hp hp' hΔ]
  set P := p 0 + p 1 + p 2
  have hP : 0 < P := by dsimp [P]; linarith [hp 0, hp 1, hp 2]
  have hP_ne : P ≠ 0 := ne_of_gt hP
  have hvec : (1 / P) • vecV1Fin p + (1 / (p' 0 + p' 1 + p' 2)) • vecV2Fin p' =
      (1 / P) • (vecV1Fin p + vecV2Fin p') := by
    rw [← hsum, ← smul_add]
  rw [hvec]
  constructor
  · rintro ⟨t, ht, hmem⟩
    exact ⟨t * (1 / P), by positivity, by rw [hmem, mul_smul]⟩
  · rintro ⟨t, ht, hmem⟩
    exact ⟨t * P, by positivity, by
      rw [hmem, ← mul_smul, mul_assoc, mul_one_div_cancel hP_ne, mul_one]⟩

/-- Literal converse of Corollary 1 (`CON1`, `main.tex`, lines 269–270): when `Δ ≠ 0` and
`(𝒜₁, 𝒜₂, 𝒜₃)` satisfies `(3)`, i.e. lies on `OpenRay (v₁ + v₂)`, the opposite sides `AB` and `CD`
are parallel. -/
theorem cor_one_converse {A B C D : E2} (hconv : IsConvexQuad A B C D)
    {p p' : Fin 3 → ℝ} (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i)
    (hΔ : delta3 p p' ≠ 0)
    (hray : stripAreaVec A B C D p p' ∈ OpenRay (vecV1Fin p + vecV2Fin p')) :
    AreParallelOpposite A B C D :=
  (cor_one_parallel_iff hconv hp hp' hΔ).mpr (openRay_add_subset_openAngle _ _ hray)

/-- Explicit trapezoid counterexample to the literal forward claim `AB ∥ CD → (3)` in `CON1`:
for `A = (0, 0)`, `B = (1, 0)`, `C = (2, 1)`, `D = (0, 1)`, `p = (1, 2, 1)`, and `p' = (1, 1, 2)`,
`ABCD` is a convex trapezoid (`IsConvexQuad`, `AreParallelOpposite`) with `Δ = 12 ≠ 0`, while
`(𝒜₁, 𝒜₂, 𝒜₃) = (3/8, 4/8, 5/8)` is not proportional to `(p₁ + p'₁, p₂ + p'₂, p₃ + p'₃) =
(2, 3, 3)`. -/
theorem cor_one_forward_counterexample :
    let A := mkE2 0 0
    let B := mkE2 1 0
    let C := mkE2 2 1
    let D := mkE2 0 1
    let p : Fin 3 → ℝ := ![1, 2, 1]
    let p' : Fin 3 → ℝ := ![1, 1, 2]
    (∀ i, 0 < p i) ∧
    (∀ i, 0 < p' i) ∧
    IsConvexQuad A B C D ∧
    AreParallelOpposite A B C D ∧
    delta3 p p' = 12 ∧
    delta3 p p' ≠ 0 ∧
    stripArea A B C D p p' = ![3 / 8, 4 / 8, 5 / 8] ∧
    stripAreaVec A B C D p p' ∉ OpenRay (vecV1Fin p + vecV2Fin p') := by
  dsimp only
  have hccw : IsCCWConvexQuad (mkE2 0 0) (mkE2 1 0) (mkE2 2 1) (mkE2 0 1) := by
    rw [isCCWConvexQuad_iff_cross]
    simp only [planarDet_def, PiLp.sub_apply, mkE2_zero, mkE2_one]
    norm_num
  have hpar : AreParallelOpposite (mkE2 0 0) (mkE2 1 0) (mkE2 2 1) (mkE2 0 1) := by
    simp only [areParallelOpposite_def, planarDet_def, PiLp.sub_apply, mkE2_zero, mkE2_one]
    norm_num
  have hΔ : delta3 (![1, 2, 1] : Fin 3 → ℝ) (![1, 1, 2] : Fin 3 → ℝ) = 12 := by
    simp only [delta3_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
  have hp : ∀ i : Fin 3, 0 < (![1, 2, 1] : Fin 3 → ℝ) i := fun i ↦ by fin_cases i <;> norm_num
  have hp' : ∀ i : Fin 3, 0 < (![1, 1, 2] : Fin 3 → ℝ) i := fun i ↦ by fin_cases i <;> norm_num
  have harea : stripArea (mkE2 0 0) (mkE2 1 0) (mkE2 2 1) (mkE2 0 1)
      ![1, 2, 1] ![1, 1, 2] = ![3 / 8, 4 / 8, 5 / 8] := by
    ext i
    have h2 := two_mul_stripArea_eq hccw hp hp' i
    rw [hpar, zero_div, zero_mul, add_zero] at h2
    have hdet1 : planarDet (mkE2 1 0 - mkE2 0 0) (mkE2 0 1 - mkE2 0 0) = 1 := by
      simp only [planarDet_def, PiLp.sub_apply, mkE2_zero, mkE2_one]; norm_num
    have hdet2 : planarDet (mkE2 2 1 - mkE2 0 1) (mkE2 0 1 - mkE2 0 0) = 2 := by
      simp only [planarDet_def, PiLp.sub_apply, mkE2_zero, mkE2_one]; norm_num
    have hP : ∑ j : Fin 3, (![1, 2, 1] : Fin 3 → ℝ) j = 4 := by
      simp [sum_fin_three]; norm_num
    have hP' : ∑ j : Fin 3, (![1, 1, 2] : Fin 3 → ℝ) j = 4 := by
      simp [sum_fin_three]; norm_num
    rw [hdet1, hdet2, hP, hP'] at h2
    fin_cases i <;> simp at h2 ⊢ <;> linarith
  refine ⟨hp, hp', hccw.isConvexQuad, hpar, hΔ, by norm_num [hΔ], harea, ?_⟩
  rintro ⟨t, _, hvec⟩
  have h0 := congr_fun (congr_arg WithLp.ofLp hvec) 0
  have h1 := congr_fun (congr_arg WithLp.ofLp hvec) 1
  simp only [stripAreaVec_apply, harea, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    vecV1Fin_apply, vecV2Fin_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  linarith

/-! ### Remarks (a) and (b) after Corollary 1 -/

/-- Remark (a): when `p₁ : p₂ : p₃ = p'₁ : p'₂ : p'₃`, any single pair proportion
`𝒜₁ : 𝒜₂ = p₁ : p₂`, `𝒜₂ : 𝒜₃ = p₂ : p₃`, or `𝒜₃ : 𝒜₁ = p₃ : p₁` implies `AB ∥ CD`. -/
theorem remark_a_proportional {A B C D : E2} (hconv : IsConvexQuad A B C D)
    {p p' : Fin 3 → ℝ} (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i)
    (h01 : p 0 * p' 1 = p 1 * p' 0) (h12 : p 1 * p' 2 = p 2 * p' 1)
    (hprop : stripArea A B C D p p' 0 * p 1 = stripArea A B C D p p' 1 * p 0 ∨
             stripArea A B C D p p' 1 * p 2 = stripArea A B C D p p' 2 * p 1 ∨
             stripArea A B C D p p' 2 * p 0 = stripArea A B C D p p' 0 * p 2) :
    AreParallelOpposite A B C D := by
  rcases eq_ratios_of_two_eq hp hp' (Or.inl ⟨h01, h12⟩) with ⟨_, _, h02, _⟩
  suffices hccw : ∀ A' B' C' D' : E2, IsCCWConvexQuad A' B' C' D' →
      (stripArea A' B' C' D' p p' 0 * p 1 = stripArea A' B' C' D' p p' 1 * p 0 ∨
       stripArea A' B' C' D' p p' 1 * p 2 = stripArea A' B' C' D' p p' 2 * p 1 ∨
       stripArea A' B' C' D' p p' 2 * p 0 = stripArea A' B' C' D' p p' 0 * p 2) →
      AreParallelOpposite A' B' C' D' by
    rcases hconv with h1 | h2
    · exact hccw A B C D h1 hprop
    · have hprop' :
          stripArea (reflectY A) (reflectY B) (reflectY C) (reflectY D) p p' 0 * p 1 =
            stripArea (reflectY A) (reflectY B) (reflectY C) (reflectY D) p p' 1 * p 0 ∨
          stripArea (reflectY A) (reflectY B) (reflectY C) (reflectY D) p p' 1 * p 2 =
            stripArea (reflectY A) (reflectY B) (reflectY C) (reflectY D) p p' 2 * p 1 ∨
          stripArea (reflectY A) (reflectY B) (reflectY C) (reflectY D) p p' 2 * p 0 =
            stripArea (reflectY A) (reflectY B) (reflectY C) (reflectY D) p p' 0 * p 2 := by
        have hst (i : Fin 3) :
            stripArea (reflectY A) (reflectY B) (reflectY C) (reflectY D) p p' i =
              stripArea A B C D p p' i :=
          congr_fun (congr_arg WithLp.ofLp (stripAreaVec_reflectY A B C D p p')) i
        simpa only [hst] using hprop
      have hpar' := hccw _ _ _ _ h2.rev_reflectY hprop'
      rw [areParallelOpposite_def, ← reflectY_sub, ← reflectY_sub, planarDet_reflectY] at hpar'
      rw [areParallelOpposite_def]
      exact neg_eq_zero.mp hpar'
  intro A' B' C' D' h1 hprop'
  set P := ∑ j : Fin 3, p j
  set P' := ∑ j : Fin 3, p' j
  have hP : 0 < P := Finset.sum_pos (fun j _ ↦ hp j) ⟨0, Finset.mem_univ 0⟩
  have hP' : 0 < P' := Finset.sum_pos (fun j _ ↦ hp' j) ⟨0, Finset.mem_univ 0⟩
  have hPP'_ne : P * P' ≠ 0 := mul_ne_zero (ne_of_gt hP) (ne_of_gt hP')
  have hcross (i j : Fin 3) :
      2 * (stripArea A' B' C' D' p p' i * p j - stripArea A' B' C' D' p p' j * p i) =
        (planarDet (B' - A') (C' - D') / (P * P')) *
          (prefixWeight p p' i * p j - prefixWeight p p' j * p i) := by
    have hi := two_mul_stripArea_eq h1 hp hp' i
    have hj := two_mul_stripArea_eq h1 hp hp' j
    have hp_ij : p' i * p j = p' j * p i := by
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
    calc 2 * (stripArea A' B' C' D' p p' i * p j - stripArea A' B' C' D' p p' j * p i)
        = (2 * stripArea A' B' C' D' p p' i) * p j -
            (2 * stripArea A' B' C' D' p p' j) * p i := by ring
      _ = ((planarDet (B' - A') (D' - A') / P) * p i +
            (planarDet (C' - D') (D' - A') / P') * p' i +
            (planarDet (B' - A') (C' - D') / (P * P')) * prefixWeight p p' i) * p j -
          ((planarDet (B' - A') (D' - A') / P) * p j +
            (planarDet (C' - D') (D' - A') / P') * p' j +
            (planarDet (B' - A') (C' - D') / (P * P')) * prefixWeight p p' j) * p i := by
          rw [hi, hj]
      _ = (planarDet (C' - D') (D' - A') / P') * (p' i * p j - p' j * p i) +
          (planarDet (B' - A') (C' - D') / (P * P')) *
            (prefixWeight p p' i * p j - prefixWeight p p' j * p i) := by ring
      _ = (planarDet (B' - A') (C' - D') / (P * P')) *
            (prefixWeight p p' i * p j - prefixWeight p p' j * p i) := by
          rw [hp_ij, sub_self, mul_zero, zero_add]
  rw [areParallelOpposite_def]
  rcases hprop' with hprop01 | hprop12 | hprop20
  · have hc := hcross 0 1
    rw [sub_eq_zero.mpr hprop01, mul_zero] at hc
    have hsw : prefixWeight p p' 0 * p 1 - prefixWeight p p' 1 * p 0 =
        -(p 0 * p 1 * p' 1 + p 0 ^ 2 * p' 1) := by
      simp only [prefixWeight_three_zero, prefixWeight_three_one]; ring
    have hsw_ne : prefixWeight p p' 0 * p 1 - prefixWeight p p' 1 * p 0 ≠ 0 := by
      rw [hsw]
      have hpos : 0 < p 0 * p 1 * p' 1 + p 0 ^ 2 * p' 1 := by
        have := hp 0; have := hp 1; have := hp' 1; positivity
      linarith
    have hdiv := (mul_eq_zero.mp hc.symm).resolve_right hsw_ne
    exact (div_eq_zero_iff.mp hdiv).resolve_right hPP'_ne
  · have hc := hcross 1 2
    rw [sub_eq_zero.mpr hprop12, mul_zero] at hc
    have hsw : prefixWeight p p' 1 * p 2 - prefixWeight p p' 2 * p 1 =
        -(p 1 * p 2 * p' 2 + p 1 * (p 2 * p' 1)) := by
      simp only [prefixWeight_three_one, prefixWeight_three_two]
      linear_combination -p 0 * h12 - p 1 * h12
    have hsw_ne : prefixWeight p p' 1 * p 2 - prefixWeight p p' 2 * p 1 ≠ 0 := by
      rw [hsw]
      have hpos : 0 < p 1 * p 2 * p' 2 + p 1 * (p 2 * p' 1) :=
        add_pos (mul_pos (mul_pos (hp 1) (hp 2)) (hp' 2))
          (mul_pos (hp 1) (mul_pos (hp 2) (hp' 1)))
      linarith
    have hdiv := (mul_eq_zero.mp hc.symm).resolve_right hsw_ne
    exact (div_eq_zero_iff.mp hdiv).resolve_right hPP'_ne
  · have hc := hcross 2 0
    rw [sub_eq_zero.mpr hprop20, mul_zero] at hc
    have hsw : prefixWeight p p' 2 * p 0 - prefixWeight p p' 0 * p 2 =
        p 0 * (p 2 * p' 2 + p 2 * p' 1 + p 0 * p' 2 + p 1 * p' 2) := by
      simp only [prefixWeight_three_zero, prefixWeight_three_two]; ring
    have hsw_ne : prefixWeight p p' 2 * p 0 - prefixWeight p p' 0 * p 2 ≠ 0 := by
      rw [hsw]
      have hpos : 0 < p 0 * (p 2 * p' 2 + p 2 * p' 1 + p 0 * p' 2 + p 1 * p' 2) :=
        mul_pos (hp 0) (add_pos (add_pos (add_pos (mul_pos (hp 2) (hp' 2))
          (mul_pos (hp 2) (hp' 1))) (mul_pos (hp 0) (hp' 2))) (mul_pos (hp 1) (hp' 2)))
      linarith
    have hdiv := (mul_eq_zero.mp hc.symm).resolve_right hsw_ne
    exact (div_eq_zero_iff.mp hdiv).resolve_right hPP'_ne

/-- Remark (b): when `Δ = 0` and `p₁ : p'₁ ≠ p₃ : p'₃`, there exist convex quadrilaterals in
both non-parallel regimes `𝒬₁` and `𝒬₂` whose strip area vector `(𝒜₁, 𝒜₂, 𝒜₃)` satisfies
`(3)`, i.e. lies on `OpenRay (v₁ + v₂)`. -/
theorem remark_b_delta_zero {p p' : Fin 3 → ℝ}
    (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i)
    (hΔ : delta3 p p' = 0) (h02 : p 0 * p' 2 ≠ p 2 * p' 0) :
    (∃ A B C D : E2, InRegimeQ1 A B C D ∧
      stripAreaVec A B C D p p' ∈ OpenRay (vecV1Fin p + vecV2Fin p')) ∧
    (∃ A B C D : E2, InRegimeQ2 A B C D ∧
      stripAreaVec A B C D p p' ∈ OpenRay (vecV1Fin p + vecV2Fin p')) := by
  set v₁ := vecV1Fin p
  set v₂ := vecV2Fin p'
  set v₃ := vecV3Fin p p'
  set v₄ := vecV4Fin p p'
  set P := ∑ j : Fin 3, p j
  set P' := ∑ j : Fin 3, p' j
  have hP : 0 < P := Finset.sum_pos (fun j _ ↦ hp j) ⟨0, Finset.mem_univ 0⟩
  have hP' : 0 < P' := Finset.sum_pos (fun j _ ↦ hp' j) ⟨0, Finset.mem_univ 0⟩
  rcases vecV1Fin_mem_openAngle_v3_v4_of_delta3_eq_zero hp hp' hΔ with ⟨a₁, b₁, ha₁, hb₁, hv1⟩
  rcases vecV2Fin_mem_openAngle_v3_v4_of_delta3_eq_zero hp hp' hΔ with ⟨a₂, b₂, ha₂, hb₂, hv2⟩
  have hsum : v₃ + v₄ = P' • v₁ + P • v₂ := vecV3Fin_add_vecV4Fin p p'
  have hdet_ne : a₁ * b₂ - a₂ * b₁ ≠ 0 := by
    intro hdet0
    have hrel : b₂ • v₁ = b₁ • v₂ := by
      dsimp [v₁, v₂]
      rw [hv1, hv2]
      have hmul : a₁ * b₂ = b₁ * a₂ := by linear_combination hdet0
      calc b₂ • (a₁ • vecV3Fin p p' + b₁ • vecV4Fin p p')
          = (a₁ * b₂) • vecV3Fin p p' + (b₁ * b₂) • vecV4Fin p p' := by module
        _ = (b₁ * a₂) • vecV3Fin p p' + (b₁ * b₂) • vecV4Fin p p' := by rw [hmul]
        _ = b₁ • (a₂ • vecV3Fin p p' + b₂ • vecV4Fin p p') := by module
    have h0 := congr_fun (congr_arg WithLp.ofLp hrel) 0
    have h2 := congr_fun (congr_arg WithLp.ofLp hrel) 2
    simp only [PiLp.smul_apply, smul_eq_mul, v₁, v₂, vecV1Fin_apply, vecV2Fin_apply] at h0 h2
    have hmul : b₂ * (p 0 * p' 2 - p 2 * p' 0) = 0 := by
      linear_combination p' 2 * h0 - p' 0 * h2
    exact h02 (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (ne_of_gt hb₂)))
  suffices hboth : v₁ + v₂ ∈ OpenTrihedralAngle v₁ v₂ v₃ ∧
      v₁ + v₂ ∈ OpenTrihedralAngle v₁ v₂ v₄ by
    rcases hboth with ⟨hq1_mem, hq2_mem⟩
    rw [← areaAttainableQ1Fin_eq_openTrihedralAngle hp hp'] at hq1_mem
    rw [← areaAttainableQ2Fin_eq_openTrihedralAngle hp hp'] at hq2_mem
    rcases hq1_mem with ⟨A₁, B₁, C₁, D₁, hq1, heq1⟩
    rcases hq2_mem with ⟨A₂, B₂, C₂, D₂, hq2, heq2⟩
    exact ⟨⟨A₁, B₁, C₁, D₁, hq1, ⟨1, zero_lt_one, by rw [heq1, one_smul]⟩⟩,
      ⟨A₂, B₂, C₂, D₂, hq2, ⟨1, zero_lt_one, by rw [heq2, one_smul]⟩⟩⟩
  have hspan : ∃ c₁ c₂ d₁ d₂ : ℝ, v₃ = c₁ • v₁ + c₂ • v₂ ∧ v₄ = d₁ • v₁ + d₂ • v₂ := by
    set d := a₁ * b₂ - a₂ * b₁
    have hd_ne : d ≠ 0 := hdet_ne
    refine ⟨P' + a₂ / d, P - a₁ / d, P' - b₂ / d, P + b₁ / d, ?_, ?_⟩
    · have hv4 : v₄ = (a₁ / d) • v₂ - (a₂ / d) • v₁ := by
        dsimp [v₁, v₂, v₄]
        rw [hv1, hv2]
        ext i
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hd_ne]; dsimp [d]; ring
      calc v₃ = (v₃ + v₄) - v₄ := by module
        _ = (P' • v₁ + P • v₂) - ((a₁ / d) • v₂ - (a₂ / d) • v₁) := by rw [hsum, hv4]
        _ = (P' + a₂ / d) • v₁ + (P - a₁ / d) • v₂ := by module
    · have hv3 : v₃ = (b₂ / d) • v₁ - (b₁ / d) • v₂ := by
        dsimp [v₁, v₂, v₃]
        rw [hv1, hv2]
        ext i
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hd_ne]; dsimp [d]; ring
      calc v₄ = (v₃ + v₄) - v₃ := by module
        _ = (P' • v₁ + P • v₂) - ((b₂ / d) • v₁ - (b₁ / d) • v₂) := by rw [hsum, hv3]
        _ = (P' - b₂ / d) • v₁ + (P + b₁ / d) • v₂ := by module
  rcases hspan with ⟨c₁, c₂, d₁, d₂, hv3_eq, hv4_eq⟩
  have hpert (u : EuclideanSpace ℝ (Fin 3)) (e₁ e₂ : ℝ) (hu : u = e₁ • v₁ + e₂ • v₂) :
      v₁ + v₂ ∈ OpenTrihedralAngle v₁ v₂ u := by
    set t := 1 / (2 * (|e₁| + |e₂| + 1))
    have ht_pos : 0 < t := by positivity
    have hle1 : t * |e₁| < 1 := by
      dsimp [t]
      rw [one_div_mul_eq_div, div_lt_one (by positivity)]
      linarith [abs_nonneg e₁, abs_nonneg e₂]
    have hle2 : t * |e₂| < 1 := by
      dsimp [t]
      rw [one_div_mul_eq_div, div_lt_one (by positivity)]
      linarith [abs_nonneg e₁, abs_nonneg e₂]
    refine ⟨1 - t * e₁, 1 - t * e₂, t, ?_, ?_, ht_pos, ?_⟩
    · have := le_abs_self e₁
      nlinarith [abs_nonneg e₁]
    · have := le_abs_self e₂
      nlinarith [abs_nonneg e₂]
    · rw [hu]; module
  exact ⟨hpert v₃ c₁ c₂ hv3_eq, hpert v₄ d₁ d₂ hv4_eq⟩

/-! ### Corollary 2 (`CON2`) -/

/-- Corollary 2 (`CON2`): when `p₁ : p₂ : p₃ = p'₁ : p'₂ : p'₃`, a point `(x₁, x₂, x₃) ∈ ℝ³` is
area attainable if and only if it satisfies the plane equation `(2)`, `x₁ > 0`, and the ratio
inequalities `(4)`:
`p₃² / (p₁ (p₁ + 2 p₂ + 2 p₃)) < x₃ / x₁ < p₃ (2 p₁ + 2 p₂ + p₃) / p₁²`. -/
theorem cor_two {p p' : Fin 3 → ℝ} (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i)
    (h01 : p 0 * p' 1 = p 1 * p' 0) (h12 : p 1 * p' 2 = p 2 * p' 1)
    (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ AreaAttainableFin 3 p p' ↔
      ((p 1 + p 2) / p 0) * x 0 -
        ((p 0 + 2 * p 1 + p 2) / p 1) * x 1 +
        ((p 0 + p 1) / p 2) * x 2 = 0 ∧
      0 < x 0 ∧
      p 2 ^ 2 / (p 0 * (p 0 + 2 * p 1 + 2 * p 2)) < x 2 / x 0 ∧
      x 2 / x 0 < p 2 * (2 * p 0 + 2 * p 1 + p 2) / p 0 ^ 2 := by
  rcases eq_ratios_of_two_eq hp hp' (Or.inl ⟨h01, h12⟩) with ⟨_, _, h02, hΔ⟩
  rw [(prop_one_b hp hp' hΔ).1]
  set r := p' 0 / p 0
  have hr : 0 < r := div_pos (hp' 0) (hp 0)
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have hp0_ne : p 0 ≠ 0 := ne_of_gt (hp 0)
  have hp1_ne : p 1 ≠ 0 := ne_of_gt (hp 1)
  have hp2_ne : p 2 ≠ 0 := ne_of_gt (hp 2)
  have hp'_rel : ∀ i : Fin 3, p' i = r * p i := by
    intro i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · dsimp [r]; rw [div_mul_cancel₀ _ hp0_ne]
    · calc p' 1 = (p 0 * p' 1) / p 0 := (mul_div_cancel_left₀ _ hp0_ne).symm
        _ = (p 1 * p' 0) / p 0 := by rw [h01]
        _ = r * p 1 := by dsimp [r]; ring
    · calc p' 2 = (p 0 * p' 2) / p 0 := (mul_div_cancel_left₀ _ hp0_ne).symm
        _ = (p 2 * p' 0) / p 0 := by rw [h02]
        _ = r * p 2 := by dsimp [r]; ring
  have hv3_0 : vecV3Fin p p' 0 = r * p 0 ^ 2 := by
    simp only [vecV3Fin_apply, prefixWeight_three_zero, hp'_rel 0]; ring
  have hv3_1 : vecV3Fin p p' 1 = r * (p 1 * (p 1 + 2 * p 0)) := by
    simp only [vecV3Fin_apply, prefixWeight_three_one, hp'_rel 0, hp'_rel 1]; ring
  have hv3_2 : vecV3Fin p p' 2 = r * (p 2 * (2 * p 0 + 2 * p 1 + p 2)) := by
    simp only [vecV3Fin_apply, prefixWeight_three_two, hp'_rel 0, hp'_rel 1, hp'_rel 2]; ring
  have hv4_0 : vecV4Fin p p' 0 = r * (p 0 * (p 0 + 2 * p 1 + 2 * p 2)) := by
    simp only [vecV4Fin_apply, suffixWeight_three_zero, hp'_rel 0, hp'_rel 1, hp'_rel 2]; ring
  have hv4_1 : vecV4Fin p p' 1 = r * (p 1 * (p 1 + 2 * p 2)) := by
    simp only [vecV4Fin_apply, suffixWeight_three_one, hp'_rel 1, hp'_rel 2]; ring
  have hv4_2 : vecV4Fin p p' 2 = r * p 2 ^ 2 := by
    simp only [vecV4Fin_apply, suffixWeight_three_two, hp'_rel 2]; ring
  set A := p 0 ^ 2
  set B := p 0 * (p 0 + 2 * p 1 + 2 * p 2)
  set C := p 2 * (2 * p 0 + 2 * p 1 + p 2)
  set D := p 2 ^ 2
  have hA : 0 < A := sq_pos_of_pos (hp 0)
  have hB : 0 < B := mul_pos (hp 0) (by linarith [hp 0, hp 1, hp 2])
  have hC : 0 < C := mul_pos (hp 2) (by linarith [hp 0, hp 1, hp 2])
  have hD : 0 < D := sq_pos_of_pos (hp 2)
  set Δ₀ := B * C - A * D
  have hΔ₀ : 0 < Δ₀ := by
    have hid : Δ₀ = p 0 * p 2 *
        (2 * p 0 ^ 2 + 6 * p 0 * p 1 + 4 * p 0 * p 2 +
          4 * p 1 ^ 2 + 6 * p 1 * p 2 + 2 * p 2 ^ 2) := by
      dsimp [Δ₀, A, B, C, D]; ring
    rw [hid]
    have h0 := hp 0; have h1 := hp 1; have h2 := hp 2
    have hsq0 : 0 < p 0 ^ 2 := sq_pos_of_pos h0
    have hsq1 : 0 < p 1 ^ 2 := sq_pos_of_pos h1
    have hsq2 : 0 < p 2 ^ 2 := sq_pos_of_pos h2
    have hinner : 0 < 2 * p 0 ^ 2 + 6 * p 0 * p 1 + 4 * p 0 * p 2 +
        4 * p 1 ^ 2 + 6 * p 1 * p 2 + 2 * p 2 ^ 2 := by
      nlinarith
    exact mul_pos (mul_pos h0 h2) hinner
  constructor
  · rintro ⟨lam, mu, hlam, hmu, rfl⟩
    set lam' := lam * r
    set mu' := mu * r
    have hlam' : 0 < lam' := mul_pos hlam hr
    have hmu' : 0 < mu' := mul_pos hmu hr
    have hx0 : (lam • vecV3Fin p p' + mu • vecV4Fin p p') 0 = lam' * A + mu' * B := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hv3_0, hv4_0]
      dsimp [lam', mu', A, B]; ring
    have hx1 : (lam • vecV3Fin p p' + mu • vecV4Fin p p') 1 =
        lam' * (p 1 * (p 1 + 2 * p 0)) + mu' * (p 1 * (p 1 + 2 * p 2)) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hv3_1, hv4_1]
      dsimp [lam', mu']; ring
    have hx2 : (lam • vecV3Fin p p' + mu • vecV4Fin p p') 2 = lam' * C + mu' * D := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hv3_2, hv4_2]
      dsimp [lam', mu', C, D]; ring
    have hx0_pos : 0 < (lam • vecV3Fin p p' + mu • vecV4Fin p p') 0 := by
      rw [hx0]; positivity
    refine ⟨?_, hx0_pos, ?_, ?_⟩
    · rw [hx0, hx1, hx2]
      dsimp [A, B, C, D]
      field_simp [hp0_ne, hp1_ne, hp2_ne]
      ring
    · rw [div_lt_div_iff₀ hB hx0_pos, hx0, hx2]
      have hdiff : (lam' * C + mu' * D) * B - D * (lam' * A + mu' * B) = lam' * Δ₀ := by
        dsimp [Δ₀]; ring
      linarith [mul_pos hlam' hΔ₀]
    · rw [div_lt_div_iff₀ hx0_pos hA, hx0, hx2]
      have hdiff : C * (lam' * A + mu' * B) - (lam' * C + mu' * D) * A = mu' * Δ₀ := by
        dsimp [Δ₀]; ring
      linarith [mul_pos hmu' hΔ₀]
  · rintro ⟨hplane, hx0, hlow, hhigh⟩
    rw [div_lt_div_iff₀ hB hx0] at hlow
    rw [div_lt_div_iff₀ hx0 hA] at hhigh
    set lam' := (B * x 2 - D * x 0) / Δ₀
    set mu' := (C * x 0 - A * x 2) / Δ₀
    have hlam' : 0 < lam' := div_pos (by linarith) hΔ₀
    have hmu' : 0 < mu' := div_pos (by linarith) hΔ₀
    refine ⟨lam' / r, mu' / r, div_pos hlam' hr, div_pos hmu' hr, ?_⟩
    have hΔ₀_ne : Δ₀ ≠ 0 := ne_of_gt hΔ₀
    have hx0_eq : lam' * A + mu' * B = x 0 := by
      dsimp [lam', mu']
      field_simp [hΔ₀_ne]
      dsimp [Δ₀]; ring
    have hx2_eq : lam' * C + mu' * D = x 2 := by
      dsimp [lam', mu']
      field_simp [hΔ₀_ne]
      dsimp [Δ₀]; ring
    have hx1_eq : lam' * (p 1 * (p 1 + 2 * p 0)) + mu' * (p 1 * (p 1 + 2 * p 2)) = x 1 := by
      have hplane' : ((p 1 + p 2) / p 0) * (lam' * A + mu' * B) -
          ((p 0 + 2 * p 1 + p 2) / p 1) * x 1 +
          ((p 0 + p 1) / p 2) * (lam' * C + mu' * D) = 0 := by
        rw [hx0_eq, hx2_eq]; exact hplane
      have ht1 : p 1 * (((p 1 + p 2) / p 0) * (lam' * A + mu' * B)) =
          p 1 * (p 1 + p 2) * (lam' * p 0 + mu' * (p 0 + 2 * p 1 + 2 * p 2)) := by
        dsimp [A, B]
        calc p 1 * (((p 1 + p 2) / p 0) *
                (lam' * p 0 ^ 2 + mu' * (p 0 * (p 0 + 2 * p 1 + 2 * p 2))))
            = p 1 * (p 1 + p 2) *
                ((p 0 * (lam' * p 0 + mu' * (p 0 + 2 * p 1 + 2 * p 2))) / p 0) := by ring
          _ = p 1 * (p 1 + p 2) * (lam' * p 0 + mu' * (p 0 + 2 * p 1 + 2 * p 2)) := by
                rw [mul_div_cancel_left₀ _ hp0_ne]
      have ht2 : p 1 * (((p 0 + 2 * p 1 + p 2) / p 1) * x 1) = (p 0 + 2 * p 1 + p 2) * x 1 := by
        calc p 1 * (((p 0 + 2 * p 1 + p 2) / p 1) * x 1)
            = (p 1 * ((p 0 + 2 * p 1 + p 2) / p 1)) * x 1 := by ring
          _ = (p 0 + 2 * p 1 + p 2) * x 1 := by rw [mul_div_cancel₀ _ hp1_ne]
      have ht3 : p 1 * (((p 0 + p 1) / p 2) * (lam' * C + mu' * D)) =
          p 1 * (p 0 + p 1) * (lam' * (2 * p 0 + 2 * p 1 + p 2) + mu' * p 2) := by
        dsimp [C, D]
        calc p 1 * (((p 0 + p 1) / p 2) *
                (lam' * (p 2 * (2 * p 0 + 2 * p 1 + p 2)) + mu' * p 2 ^ 2))
            = p 1 * (p 0 + p 1) *
                ((p 2 * (lam' * (2 * p 0 + 2 * p 1 + p 2) + mu' * p 2)) / p 2) := by ring
          _ = p 1 * (p 0 + p 1) * (lam' * (2 * p 0 + 2 * p 1 + p 2) + mu' * p 2) := by
                rw [mul_div_cancel_left₀ _ hp2_ne]
      have hplane'' : p 1 * (p 1 + p 2) * (lam' * p 0 + mu' * (p 0 + 2 * p 1 + 2 * p 2)) -
          (p 0 + 2 * p 1 + p 2) * x 1 +
          p 1 * (p 0 + p 1) * (lam' * (2 * p 0 + 2 * p 1 + p 2) + mu' * p 2) = 0 := by
        have hp1_mul : p 1 * (((p 1 + p 2) / p 0) * (lam' * A + mu' * B)) -
            p 1 * (((p 0 + 2 * p 1 + p 2) / p 1) * x 1) +
            p 1 * (((p 0 + p 1) / p 2) * (lam' * C + mu' * D)) = 0 := by
          linear_combination p 1 * hplane'
        rw [ht1, ht2, ht3] at hp1_mul
        exact hp1_mul
      have hcoef_ne : p 0 + 2 * p 1 + p 2 ≠ 0 := by linarith [hp 0, hp 1, hp 2]
      have hmul : (p 0 + 2 * p 1 + p 2) *
          (lam' * (p 1 * (p 1 + 2 * p 0)) + mu' * (p 1 * (p 1 + 2 * p 2)) - x 1) = 0 := by
        linear_combination hplane''
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hcoef_ne)
    ext i
    symm
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [hv3_0, hv4_0]
      have hsimp : (lam' / r) * (r * p 0 ^ 2) +
          (mu' / r) * (r * (p 0 * (p 0 + 2 * p 1 + 2 * p 2))) = lam' * A + mu' * B := by
        dsimp [A, B]; field_simp [hr_ne]
      exact hsimp.trans hx0_eq
    · rw [hv3_1, hv4_1]
      have hsimp : (lam' / r) * (r * (p 1 * (p 1 + 2 * p 0))) +
          (mu' / r) * (r * (p 1 * (p 1 + 2 * p 2))) =
          lam' * (p 1 * (p 1 + 2 * p 0)) + mu' * (p 1 * (p 1 + 2 * p 2)) := by
        field_simp [hr_ne]
      exact hsimp.trans hx1_eq
    · rw [hv3_2, hv4_2]
      have hsimp : (lam' / r) * (r * (p 2 * (2 * p 0 + 2 * p 1 + p 2))) +
          (mu' / r) * (r * p 2 ^ 2) = lam' * C + mu' * D := by
        dsimp [C, D]; field_simp [hr_ne]
      exact hsimp.trans hx2_eq

end Papers.arxiv_2305_13070
