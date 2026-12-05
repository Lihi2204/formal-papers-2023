module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Parzer, Peter Filzmoser, Laura
   Vana-Gür, "Sparse Data-Driven Random Projection in Regression for High-Dimensional Data",
   arXiv:2312.00130 (v1), https://arxiv.org/abs/2312.00130, DOI:
   https://doi.org/10.52933/jdssv.v5i5.138. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2312_00130.BinomialMoments
public import Papers.arxiv_2312_00130.Defs
public import Papers.arxiv_2312_00130.RidgeAndProjection

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Expected CW Random-Sign Projection Error and Theorem 1 Sharpness (`arXiv:2312.00130v1`)

This module computes the first and second moments of the Clarkson--Woodruff orthogonal projection
under Rademacher diagonal signs (`Matrix.countSketchSignMeasure p`) for both the surjective
fixed-dimension matrix `Matrix.countSketchMatrix h d` and the empty-bin-discarding matrix
`effectiveCWMatrix h d`, evaluates the resulting expected squared projection error `‖β - P_Φ β‖₂²`
under `surjectiveHashMeasure` and `Matrix.countSketchHashMeasure`, and proves the sharpness and
positivity bounds comparing `cTh1Sharp`, `cTh1Main`, and the `O(p⁻²)` remainder from Lemma 4.

## Main declarations

- `Papers.arxiv_2312_00130.integral_cwProjMatrix_apply_rademacher_countSketch`,
  `integral_cwProjMatrix_apply_rademacher_effective`,
  `integral_cwProjMatrix_apply_sq_rademacher_countSketch`,
  `integral_cwProjMatrix_apply_sq_rademacher_effective`: coordinatewise first and second moments
  of `P_Φ β` over Rademacher signs.
- `Papers.arxiv_2312_00130.integral_sq_sub_cwProjMatrix_rademacher_countSketch`,
  `integral_sq_sub_cwProjMatrix_rademacher_effective`,
  `integral_sq_sub_cwProjMatrix_surjective`, `integral_sq_sub_cwProjMatrix_iid`,
  `cTh1Sharp_le_lamP_mul_integral_sq_sub_cwProjMatrix_iid`: exact expected squared norm error
  under surjective and i.i.d. hash laws.
- `Papers.arxiv_2312_00130.cTh1Sharp_pos`, `cTh1Main_lt_cTh1Sharp`,
  `cTh1Main_pos_of_two_mul_lt`, `cTh1ExactRemainder`, `cTh1ExactRemainder_isBigO`,
  `cTh1Main_add_exactRemainder_le_cTh1Sharp`: sharpness of `cTh1Sharp` over `cTh1Main` and the
  `O(p⁻²)` asymptotic remainder bound.

## Source correspondence

From `ArxivParzerSPAR.tex` (`arXiv:2312.00130v1`):

- Proof of `Theorem 1` (`\label{proof:Th1}`, `L1039-1072`): Rademacher first/second moments,
  `integral_sq_sub_cwProjMatrix_surjective`, `integral_sq_sub_cwProjMatrix_iid`.
- Statement of `Theorem 1` (`\label{theorem:1}`, `L357-360`): `cTh1Sharp_pos`,
  `cTh1Main_lt_cTh1Sharp`, `cTh1Main_pos_of_two_mul_lt`, `cTh1Main_add_exactRemainder_le_cTh1Sharp`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Finset
open scoped Matrix Topology

namespace Papers.arxiv_2312_00130

/-! ### Rademacher Projection Moments for Fixed Hash Assignment -/

section RademacherProjection

private lemma fiber_sum_sq_eq_card {m p : ℕ} (h : Fin p → Fin m) {d : Fin p → ℝ}
    (hd : ∀ k : Fin p, d k ^ 2 = 1) (i : Fin m) :
    ∑ k ∈ fiber h i, d k ^ 2 = ((fiber h i).card : ℝ) := by
  calc
    ∑ k ∈ fiber h i, d k ^ 2 = ∑ _k ∈ fiber h i, (1 : ℝ) :=
      Finset.sum_congr rfl fun k _ ↦ hd k
    _ = ((fiber h i).card : ℝ) := by simp

private lemma cwProjMatrix_countSketchMatrix_mulVec_apply_of_sq_eq_one {m p : ℕ}
    (h : Fin p → Fin m) (hsurj : h.Surjective) {d : Fin p → ℝ} (hd : ∀ k : Fin p, d k ^ 2 = 1)
    (β : Fin p → ℝ) (j : Fin p) :
    (cwProjMatrix (Matrix.countSketchMatrix h d) *ᵥ β) j =
      d j * (∑ k ∈ fiber h (h j), d k * β k) / ((fiber h (h j)).card : ℝ) := by
  have hne : ∀ i : Fin m, ∑ k ∈ fiber h i, d k ^ 2 ≠ 0 := fun i ↦ by
    obtain ⟨k₀, hk₀⟩ := hsurj i
    rw [fiber_sum_sq_eq_card h hd i]
    exact_mod_cast (Finset.card_pos.mpr ⟨k₀, (mem_fiber_iff h i k₀).mpr hk₀⟩).ne'
  rw [cwProjMatrix_countSketchMatrix_mulVec_apply h d hne β j, fiber_sum_sq_eq_card h hd]

private lemma cwProjMatrix_effectiveCWMatrix_mulVec_apply_of_sq_eq_one {m p : ℕ}
    (h : Fin p → Fin m) {d : Fin p → ℝ} (hd : ∀ k : Fin p, d k ^ 2 = 1) (β : Fin p → ℝ)
    (j : Fin p) :
    (cwProjMatrix (effectiveCWMatrix h d) *ᵥ β) j =
      d j * (∑ k ∈ fiber h (h j), d k * β k) / ((fiber h (h j)).card : ℝ) := by
  have hne : ∀ i ∈ effectiveImage h, ∑ k ∈ fiber h i, d k ^ 2 ≠ 0 := fun i hi ↦ by
    rw [effectiveImage_def, Finset.mem_image] at hi
    obtain ⟨k₀, _, rfl⟩ := hi
    rw [fiber_sum_sq_eq_card h hd]
    exact_mod_cast (Finset.card_pos.mpr ⟨k₀, mem_fiber_self h k₀⟩).ne'
  rw [cwProjMatrix_effectiveCWMatrix_mulVec_apply h d hne β j, fiber_sum_sq_eq_card h hd]

private lemma integral_rademacher_fiber_mul_div (m p : ℕ) (h : Fin p → Fin m) (β : Fin p → ℝ)
    (j : Fin p) :
    ∫ d : Fin p → ℝ,
        d j * (∑ k ∈ fiber h (h j), d k * β k) / ((fiber h (h j)).card : ℝ)
        ∂Matrix.countSketchSignMeasure p =
      β j / ((fiber h (h j)).card : ℝ) := by
  have hrew :
      (fun d : Fin p → ℝ ↦
        d j * (∑ k ∈ fiber h (h j), d k * β k) / ((fiber h (h j)).card : ℝ)) =
      fun d ↦ ∑ k ∈ fiber h (h j), (β k / ((fiber h (h j)).card : ℝ)) * (d j * d k) := by
    funext d
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hrew, integral_finsetSum (fiber h (h j)) fun k _ ↦ integrable_countSketchSignMeasure p _]
  calc
    ∑ k ∈ fiber h (h j),
        ∫ d : Fin p → ℝ, (β k / ((fiber h (h j)).card : ℝ)) * (d j * d k)
          ∂Matrix.countSketchSignMeasure p
        = ∑ k ∈ fiber h (h j),
            (β k / ((fiber h (h j)).card : ℝ)) * (if j = k then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [integral_const_mul, integral_countSketchSignMeasure_mul_self]
    _ = β j / ((fiber h (h j)).card : ℝ) := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hkj; simp [Ne.symm hkj]
          · intro hj; exact (hj (mem_fiber_self h j)).elim

private lemma integral_rademacher_fiber_sq_div (m p : ℕ) (h : Fin p → Fin m) (β : Fin p → ℝ)
    (j : Fin p) :
    ∫ d : Fin p → ℝ,
        (∑ k ∈ fiber h (h j), d k * β k) ^ 2 / ((fiber h (h j)).card : ℝ) ^ 2
        ∂Matrix.countSketchSignMeasure p =
      (∑ k ∈ fiber h (h j), β k ^ 2) / ((fiber h (h j)).card : ℝ) ^ 2 := by
  have hrew :
      (fun d : Fin p → ℝ ↦
        (∑ k ∈ fiber h (h j), d k * β k) ^ 2 / ((fiber h (h j)).card : ℝ) ^ 2) =
      fun d ↦ ∑ k ∈ fiber h (h j), ∑ l ∈ fiber h (h j),
        ((β k * β l) / ((fiber h (h j)).card : ℝ) ^ 2) * (d k * d l) := by
    funext d
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hrew, integral_finsetSum (fiber h (h j)) fun k _ ↦ integrable_countSketchSignMeasure p _]
  calc
    ∑ k ∈ fiber h (h j),
        ∫ d : Fin p → ℝ, ∑ l ∈ fiber h (h j),
          ((β k * β l) / ((fiber h (h j)).card : ℝ) ^ 2) * (d k * d l)
          ∂Matrix.countSketchSignMeasure p
        = ∑ k ∈ fiber h (h j), ∑ l ∈ fiber h (h j),
            ((β k * β l) / ((fiber h (h j)).card : ℝ) ^ 2) *
              (if k = l then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [integral_finsetSum (fiber h (h j)) fun l _ ↦ integrable_countSketchSignMeasure p _]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [integral_const_mul, integral_countSketchSignMeasure_mul_self]
    _ = ∑ k ∈ fiber h (h j), β k ^ 2 / ((fiber h (h j)).card : ℝ) ^ 2 := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [Finset.sum_eq_single k]
          · simp [sq]
          · intro l _ hlk; simp [Ne.symm hlk]
          · intro hk'; exact (hk' hk).elim
    _ = (∑ k ∈ fiber h (h j), β k ^ 2) / ((fiber h (h j)).card : ℝ) ^ 2 :=
          (Finset.sum_div _ _ _).symm

/-- First moment of `(P_Φ β)_j` over Rademacher signs for surjective `h`:
`E[(P_Φ β)_j] = β_j / |h⁻¹(h(j))|`. -/
theorem integral_cwProjMatrix_apply_rademacher_countSketch {m p : ℕ} (h : Fin p → Fin m)
    (hsurj : h.Surjective) (β : Fin p → ℝ) (j : Fin p) :
    ∫ d : Fin p → ℝ, (cwProjMatrix (Matrix.countSketchMatrix h d) *ᵥ β) j
        ∂Matrix.countSketchSignMeasure p =
      β j / ((fiber h (h j)).card : ℝ) := by
  have hae :
      (fun d : Fin p → ℝ ↦ (cwProjMatrix (Matrix.countSketchMatrix h d) *ᵥ β) j) =ᵐ[
          Matrix.countSketchSignMeasure p]
        fun d ↦ d j * (∑ k ∈ fiber h (h j), d k * β k) / ((fiber h (h j)).card : ℝ) := by
    filter_upwards [ae_sq_eq_one_countSketchSignMeasure p] with d hd
    exact cwProjMatrix_countSketchMatrix_mulVec_apply_of_sq_eq_one h hsurj hd β j
  rw [integral_congr_ae hae]
  exact integral_rademacher_fiber_mul_div m p h β j

/-- First moment of `(P_Φ β)_j` over Rademacher signs for `effectiveCWMatrix h d` (no surjectivity
required): `E[(P_Φ β)_j] = β_j / |h⁻¹(h(j))|`. -/
theorem integral_cwProjMatrix_apply_rademacher_effective {m p : ℕ} (h : Fin p → Fin m)
    (β : Fin p → ℝ) (j : Fin p) :
    ∫ d : Fin p → ℝ, (cwProjMatrix (effectiveCWMatrix h d) *ᵥ β) j
        ∂Matrix.countSketchSignMeasure p =
      β j / ((fiber h (h j)).card : ℝ) := by
  have hae :
      (fun d : Fin p → ℝ ↦ (cwProjMatrix (effectiveCWMatrix h d) *ᵥ β) j) =ᵐ[
          Matrix.countSketchSignMeasure p]
        fun d ↦ d j * (∑ k ∈ fiber h (h j), d k * β k) / ((fiber h (h j)).card : ℝ) := by
    filter_upwards [ae_sq_eq_one_countSketchSignMeasure p] with d hd
    exact cwProjMatrix_effectiveCWMatrix_mulVec_apply_of_sq_eq_one h hd β j
  rw [integral_congr_ae hae]
  exact integral_rademacher_fiber_mul_div m p h β j

/-- Second moment of `(P_Φ β)_j` over Rademacher signs for surjective `h`:
`E[(P_Φ β)_j²] = (∑_{k ∈ h⁻¹(h(j))} β_k²) / |h⁻¹(h(j))|²`. -/
theorem integral_cwProjMatrix_apply_sq_rademacher_countSketch {m p : ℕ} (h : Fin p → Fin m)
    (hsurj : h.Surjective) (β : Fin p → ℝ) (j : Fin p) :
    ∫ d : Fin p → ℝ, (cwProjMatrix (Matrix.countSketchMatrix h d) *ᵥ β) j ^ 2
        ∂Matrix.countSketchSignMeasure p =
      (∑ k ∈ fiber h (h j), β k ^ 2) / ((fiber h (h j)).card : ℝ) ^ 2 := by
  have hae :
      (fun d : Fin p → ℝ ↦ (cwProjMatrix (Matrix.countSketchMatrix h d) *ᵥ β) j ^ 2) =ᵐ[
          Matrix.countSketchSignMeasure p]
        fun d ↦ (∑ k ∈ fiber h (h j), d k * β k) ^ 2 / ((fiber h (h j)).card : ℝ) ^ 2 := by
    filter_upwards [ae_sq_eq_one_countSketchSignMeasure p] with d hd
    rw [cwProjMatrix_countSketchMatrix_mulVec_apply_of_sq_eq_one h hsurj hd β j, div_pow, mul_pow,
      hd j, one_mul]
  rw [integral_congr_ae hae]
  exact integral_rademacher_fiber_sq_div m p h β j

/-- Second moment of `(P_Φ β)_j` over Rademacher signs for `effectiveCWMatrix h d`:
`E[(P_Φ β)_j²] = (∑_{k ∈ h⁻¹(h(j))} β_k²) / |h⁻¹(h(j))|²`. -/
theorem integral_cwProjMatrix_apply_sq_rademacher_effective {m p : ℕ} (h : Fin p → Fin m)
    (β : Fin p → ℝ) (j : Fin p) :
    ∫ d : Fin p → ℝ, (cwProjMatrix (effectiveCWMatrix h d) *ᵥ β) j ^ 2
        ∂Matrix.countSketchSignMeasure p =
      (∑ k ∈ fiber h (h j), β k ^ 2) / ((fiber h (h j)).card : ℝ) ^ 2 := by
  have hae :
      (fun d : Fin p → ℝ ↦ (cwProjMatrix (effectiveCWMatrix h d) *ᵥ β) j ^ 2) =ᵐ[
          Matrix.countSketchSignMeasure p]
        fun d ↦ (∑ k ∈ fiber h (h j), d k * β k) ^ 2 / ((fiber h (h j)).card : ℝ) ^ 2 := by
    filter_upwards [ae_sq_eq_one_countSketchSignMeasure p] with d hd
    rw [cwProjMatrix_effectiveCWMatrix_mulVec_apply_of_sq_eq_one h hd β j, div_pow, mul_pow,
      hd j, one_mul]
  rw [integral_congr_ae hae]
  exact integral_rademacher_fiber_sq_div m p h β j

private lemma sum_fiber_sq_div_card_sq {m p : ℕ} (h : Fin p → Fin m) (β : Fin p → ℝ) :
    ∑ j : Fin p, (∑ k ∈ fiber h (h j), β k ^ 2) / ((fiber h (h j)).card : ℝ) ^ 2 =
      ∑ j : Fin p, β j ^ 2 / ((fiber h (h j)).card : ℝ) := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := h)
    (fun _ _ ↦ Finset.mem_univ _),
    ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := h)
      (fun _ _ ↦ Finset.mem_univ _)
      (f := fun j ↦ β j ^ 2 / ((fiber h (h j)).card : ℝ))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfilt : Finset.univ.filter (fun j : Fin p ↦ h j = i) = fiber h i := by
    ext k; simp [mem_fiber_iff]
  rw [hfilt]
  by_cases hne : (fiber h i).Nonempty
  · have hc : ((fiber h i).card : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.mpr hne).ne'
    calc
      ∑ j ∈ fiber h i, (∑ k ∈ fiber h (h j), β k ^ 2) / ((fiber h (h j)).card : ℝ) ^ 2
          = ∑ _j ∈ fiber h i, (∑ k ∈ fiber h i, β k ^ 2) / ((fiber h i).card : ℝ) ^ 2 :=
            Finset.sum_congr rfl fun j hj ↦ by rw [(mem_fiber_iff h i j).mp hj]
      _ = ((fiber h i).card : ℝ) *
            ((∑ k ∈ fiber h i, β k ^ 2) / ((fiber h i).card : ℝ) ^ 2) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = (∑ k ∈ fiber h i, β k ^ 2) / ((fiber h i).card : ℝ) := by field_simp [hc]
      _ = ∑ k ∈ fiber h i, β k ^ 2 / ((fiber h i).card : ℝ) := Finset.sum_div _ _ _
      _ = ∑ j ∈ fiber h i, β j ^ 2 / ((fiber h (h j)).card : ℝ) :=
          Finset.sum_congr rfl fun j hj ↦ by rw [(mem_fiber_iff h i j).mp hj]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [hne]

private lemma integral_sq_sub_of_moments {m p : ℕ} (h : Fin p → Fin m) (β : Fin p → ℝ)
    (P : (Fin p → ℝ) → Fin p → ℝ)
    (h1 : ∀ j : Fin p,
      ∫ d, P d j ∂Matrix.countSketchSignMeasure p = β j / ((fiber h (h j)).card : ℝ))
    (h2 : ∀ j : Fin p,
      ∫ d, P d j ^ 2 ∂Matrix.countSketchSignMeasure p =
        (∑ k ∈ fiber h (h j), β k ^ 2) / ((fiber h (h j)).card : ℝ) ^ 2) :
    ∫ d : Fin p → ℝ, (β - P d) ⬝ᵥ (β - P d) ∂Matrix.countSketchSignMeasure p =
      ∑ j : Fin p, β j ^ 2 * (1 - ((fiber h (h j)).card : ℝ)⁻¹) := by
  have hdot :
      (fun d : Fin p → ℝ ↦ (β - P d) ⬝ᵥ (β - P d)) =
        fun d ↦ ∑ j : Fin p, (β j ^ 2 - 2 * β j * P d j + P d j ^ 2) := by
    funext d
    rw [dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Pi.sub_apply]; ring
  rw [hdot, integral_finsetSum Finset.univ fun j _ ↦ integrable_countSketchSignMeasure p _]
  have hterm : ∀ j : Fin p,
      (∫ d : Fin p → ℝ, (β j ^ 2 - 2 * β j * P d j + P d j ^ 2)
          ∂Matrix.countSketchSignMeasure p) =
        β j ^ 2 - 2 * β j ^ 2 / ((fiber h (h j)).card : ℝ) +
          (∑ k ∈ fiber h (h j), β k ^ 2) / ((fiber h (h j)).card : ℝ) ^ 2 := fun j ↦ by
    have hi1 : Integrable (fun d : Fin p → ℝ ↦ β j ^ 2 - 2 * β j * P d j)
        (Matrix.countSketchSignMeasure p) := integrable_countSketchSignMeasure p _
    have hi2 : Integrable (fun d : Fin p → ℝ ↦ P d j ^ 2) (Matrix.countSketchSignMeasure p) :=
      integrable_countSketchSignMeasure p _
    have hi0 : Integrable (fun _ : Fin p → ℝ ↦ β j ^ 2) (Matrix.countSketchSignMeasure p) :=
      integrable_countSketchSignMeasure p _
    have hi_m : Integrable (fun d : Fin p → ℝ ↦ 2 * β j * P d j)
        (Matrix.countSketchSignMeasure p) := integrable_countSketchSignMeasure p _
    rw [integral_add hi1 hi2, integral_sub hi0 hi_m, integral_const, probReal_univ, one_smul,
      integral_const_mul, h1 j, h2 j]
    ring
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_fiber_sq_div_card_sq h β]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [div_eq_mul_inv]; ring

/-- Exact Rademacher expected squared projection error `E_d[‖β - P_Φ β‖₂²]` for surjective `h`:
`∑_j β_j² (1 - |h⁻¹(h(j))|⁻¹)`. -/
theorem integral_sq_sub_cwProjMatrix_rademacher_countSketch {m p : ℕ} (h : Fin p → Fin m)
    (hsurj : h.Surjective) (β : Fin p → ℝ) :
    ∫ d : Fin p → ℝ,
        (β - cwProjMatrix (Matrix.countSketchMatrix h d) *ᵥ β) ⬝ᵥ
          (β - cwProjMatrix (Matrix.countSketchMatrix h d) *ᵥ β)
        ∂Matrix.countSketchSignMeasure p =
      ∑ j : Fin p, β j ^ 2 * (1 - ((fiber h (h j)).card : ℝ)⁻¹) :=
  integral_sq_sub_of_moments h β (fun d ↦ cwProjMatrix (Matrix.countSketchMatrix h d) *ᵥ β)
    (integral_cwProjMatrix_apply_rademacher_countSketch h hsurj β)
    (integral_cwProjMatrix_apply_sq_rademacher_countSketch h hsurj β)

/-- Exact Rademacher expected squared projection error `E_d[‖β - P_Φ β‖₂²]` for
`effectiveCWMatrix h d` without surjectivity: `∑_j β_j² (1 - |h⁻¹(h(j))|⁻¹)`. -/
theorem integral_sq_sub_cwProjMatrix_rademacher_effective {m p : ℕ} (h : Fin p → Fin m)
    (β : Fin p → ℝ) :
    ∫ d : Fin p → ℝ,
        (β - cwProjMatrix (effectiveCWMatrix h d) *ᵥ β) ⬝ᵥ
          (β - cwProjMatrix (effectiveCWMatrix h d) *ᵥ β) ∂Matrix.countSketchSignMeasure p =
      ∑ j : Fin p, β j ^ 2 * (1 - ((fiber h (h j)).card : ℝ)⁻¹) :=
  integral_sq_sub_of_moments h β (fun d ↦ cwProjMatrix (effectiveCWMatrix h d) *ᵥ β)
    (integral_cwProjMatrix_apply_rademacher_effective h β)
    (integral_cwProjMatrix_apply_sq_rademacher_effective h β)

end RademacherProjection

/-! ### Hash-Averaged Expected Squared Norm Errors -/

section HashAveraging

/-- Exact unconditional expected squared projection error under `surjectiveHashMeasure m p`:
`E_{h,d}[‖β - P_Φ β‖₂²] = ‖β‖₂² (1 - m / p)`. -/
theorem integral_sq_sub_cwProjMatrix_surjective {m p : ℕ} (hm : 1 ≤ m) (hmp : m ≤ p)
    (β : Fin p → ℝ) :
    ∫ h : Fin p → Fin m,
        ∫ d : Fin p → ℝ,
          (β - cwProjMatrix (Matrix.countSketchMatrix h d) *ᵥ β) ⬝ᵥ
            (β - cwProjMatrix (Matrix.countSketchMatrix h d) *ᵥ β)
          ∂Matrix.countSketchSignMeasure p ∂surjectiveHashMeasure m p =
      (β ⬝ᵥ β) * (1 - (m : ℝ) / p) := by
  have : IsProbabilityMeasure (surjectiveHashMeasure m p) :=
    isProbabilityMeasure_surjectiveHashMeasure hm hmp
  have hae :
      (fun h : Fin p → Fin m ↦
        ∫ d : Fin p → ℝ,
          (β - cwProjMatrix (Matrix.countSketchMatrix h d) *ᵥ β) ⬝ᵥ
            (β - cwProjMatrix (Matrix.countSketchMatrix h d) *ᵥ β)
          ∂Matrix.countSketchSignMeasure p) =ᵐ[surjectiveHashMeasure m p]
      fun h ↦ ∑ j : Fin p, β j ^ 2 * (1 - ((fiber h (h j)).card : ℝ)⁻¹) := by
    filter_upwards [ae_surjective_surjectiveHashMeasure m p] with h hh
    exact integral_sq_sub_cwProjMatrix_rademacher_countSketch h hh β
  rw [integral_congr_ae hae,
    integral_finsetSum Finset.univ fun j _ ↦ integrable_surjectiveHashMeasure m p _]
  have hterm : ∀ j : Fin p,
      (∫ h : Fin p → Fin m, β j ^ 2 * (1 - ((fiber h (h j)).card : ℝ)⁻¹)
          ∂surjectiveHashMeasure m p) =
        β j ^ 2 * (1 - (m : ℝ) / p) := fun j ↦ by
    rw [integral_const_mul, integral_sub (integrable_surjectiveHashMeasure m p _)
      (integrable_surjectiveHashMeasure m p _), integral_const, probReal_univ, one_smul,
      integral_inv_fiberCard_surjective hm hmp j]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.sum_mul, dotProduct]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [sq]

/-- Exact unconditional expected squared projection error under `Matrix.countSketchHashMeasure` with
empty bins discarded (`effectiveCWMatrix`):
`E_{h,d}[‖β - P_Φ β‖₂²] = ‖β‖₂² (1 - (m / p) (1 - ((m - 1) / m)^p))`. -/
theorem integral_sq_sub_cwProjMatrix_iid {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p)
    (β : Fin p → ℝ) :
    ∫ h : Fin p → Fin m,
        ∫ d : Fin p → ℝ,
          (β - cwProjMatrix (effectiveCWMatrix h d) *ᵥ β) ⬝ᵥ
            (β - cwProjMatrix (effectiveCWMatrix h d) *ᵥ β)
          ∂Matrix.countSketchSignMeasure p
          ∂Matrix.countSketchHashMeasure m p (Nat.pos_of_ne_zero (by omega)) =
      (β ⬝ᵥ β) * (1 - (m : ℝ) / p * (1 - ((m - 1 : ℝ) / m) ^ p)) := by
  have hm0 : 0 < m := by omega
  simp_rw [integral_sq_sub_cwProjMatrix_rademacher_effective]
  rw [integral_finsetSum Finset.univ fun j _ ↦ integrable_countSketchHashMeasure hm0 _]
  have hterm : ∀ j : Fin p,
      (∫ h : Fin p → Fin m, β j ^ 2 * (1 - ((fiber h (h j)).card : ℝ)⁻¹)
          ∂Matrix.countSketchHashMeasure m p hm0) =
        β j ^ 2 * (1 - (m : ℝ) / p * (1 - ((m - 1 : ℝ) / m) ^ p)) := fun j ↦ by
    rw [integral_const_mul, integral_sub (integrable_countSketchHashMeasure hm0 _)
      (integrable_countSketchHashMeasure hm0 _), integral_const, probReal_univ, one_smul,
      integral_inv_fiberCard_iid hm hp j]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.sum_mul, dotProduct]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [sq]

/-- The sharp Theorem 1 constant `cTh1Sharp` lower-bounds `λ_p` times the i.i.d. expected squared
projection error for all `1 ≤ m`, `1 ≤ p`, and `0 ≤ λ_p`. -/
theorem cTh1Sharp_le_lamP_mul_integral_sq_sub_cwProjMatrix_iid {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p)
    {lamP : ℝ} (hlam : 0 ≤ lamP) (β : Fin p → ℝ) :
    cTh1Sharp p m lamP (β ⬝ᵥ β) ≤
      lamP * ∫ h : Fin p → Fin m,
        ∫ d : Fin p → ℝ,
          (β - cwProjMatrix (effectiveCWMatrix h d) *ᵥ β) ⬝ᵥ
            (β - cwProjMatrix (effectiveCWMatrix h d) *ᵥ β)
          ∂Matrix.countSketchSignMeasure p
          ∂Matrix.countSketchHashMeasure m p (Nat.pos_of_ne_zero (by omega)) := by
  rw [integral_sq_sub_cwProjMatrix_iid hm hp β, cTh1Sharp_def]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hpow : 0 ≤ ((m - 1 : ℝ) / m) ^ p := pow_nonneg (div_nonneg (by linarith) (by linarith)) p
  have hle : (1 : ℝ) - (m : ℝ) / p ≤ 1 - (m : ℝ) / p * (1 - ((m - 1 : ℝ) / m) ^ p) := by
    nlinarith [div_nonneg (show (0 : ℝ) ≤ m by positivity) (show (0 : ℝ) ≤ p by positivity)]
  have hnorm : 0 ≤ β ⬝ᵥ β := dotProduct_self_star_nonneg β
  calc
    (β ⬝ᵥ β) * lamP * (1 - (m : ℝ) / p)
        = lamP * ((β ⬝ᵥ β) * (1 - (m : ℝ) / p)) := by ring
    _ ≤ lamP * ((β ⬝ᵥ β) * (1 - (m : ℝ) / p * (1 - ((m - 1 : ℝ) / m) ^ p))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle hnorm) hlam

end HashAveraging

/-! ### Sharpness and Asymptotic Remainder Bounds for `cTh1Main` and `cTh1Sharp` -/

section SharpnessAndAsymptotics

/-- Strict positivity of `cTh1Sharp` whenever `λ_p > 0`, `‖β‖² > 0`, and `m < p`. -/
theorem cTh1Sharp_pos {p m : ℕ} {lamP normSqBeta : ℝ} (hlam : 0 < lamP)
    (hbeta : 0 < normSqBeta) (hmp : m < p) :
    0 < cTh1Sharp p m lamP normSqBeta := by
  rw [cTh1Sharp_def]
  have hmp' : (m : ℝ) < (p : ℝ) := by exact_mod_cast hmp
  have hp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le m) hmp
  have h1 : 0 < 1 - (m : ℝ) / (p : ℝ) := by rw [sub_pos, div_lt_one hp]; exact hmp'
  exact mul_pos (mul_pos hbeta hlam) h1

/-- `cTh1Sharp` strictly dominates `cTh1Main` for every `p ≥ 2`, `m ≥ 1`, `λ_p > 0`, and `β ≠ 0`,
without requiring `2 * m < p`. -/
theorem cTh1Main_lt_cTh1Sharp {p m : ℕ} (hp : 2 ≤ p) (hm : 1 ≤ m) {lamP : ℝ} (hlam : 0 < lamP)
    {β : Fin p → ℝ} (hβ : β ≠ 0) :
    cTh1Main p m (activeCount β) lamP (β ⬝ᵥ β) (minActiveAbs β ^ 2) <
      cTh1Sharp p m lamP (β ⬝ᵥ β) := by
  have hp_ge : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < p := by linarith
  have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hfrac :
      ((1 : ℝ) / ((p : ℝ) - 1)) * (1 - ((m : ℝ) + 1) / ((p : ℝ) - 1)) < 1 / (p : ℝ) := by
    have hid :
        1 / (p : ℝ) - ((1 : ℝ) / ((p : ℝ) - 1)) * (1 - ((m : ℝ) + 1) / ((p : ℝ) - 1)) =
          ((p : ℝ) * m + 1) / ((p : ℝ) * ((p : ℝ) - 1) ^ 2) := by
      field_simp [hp_pos.ne', hpm1.ne']; ring
    linarith [show 0 < ((p : ℝ) * m + 1) / ((p : ℝ) * ((p : ℝ) - 1) ^ 2) by positivity]
  have hact_le : (activeCount β : ℝ) * minActiveAbs β ^ 2 ≤ β ⬝ᵥ β :=
    activeCount_mul_sq_minActiveAbs_le_dotProduct β
  have hact_pos : 0 < (activeCount β : ℝ) * minActiveAbs β ^ 2 :=
    mul_pos (by exact_mod_cast activeCount_pos_of_ne_zero hβ) (sq_pos_of_pos (minActiveAbs_pos hβ))
  have hterm :
      ((activeCount β : ℝ) / ((p : ℝ) - 1)) * (m : ℝ) * lamP * minActiveAbs β ^ 2 *
          (1 - ((m : ℝ) + 1) / ((p : ℝ) - 1)) <
        (β ⬝ᵥ β) * lamP * ((m : ℝ) / (p : ℝ)) := by
    calc
      ((activeCount β : ℝ) / ((p : ℝ) - 1)) * (m : ℝ) * lamP * minActiveAbs β ^ 2 *
            (1 - ((m : ℝ) + 1) / ((p : ℝ) - 1))
          = ((activeCount β : ℝ) * minActiveAbs β ^ 2) * (m : ℝ) * lamP *
              (((1 : ℝ) / ((p : ℝ) - 1)) * (1 - ((m : ℝ) + 1) / ((p : ℝ) - 1))) := by ring
      _ < ((activeCount β : ℝ) * minActiveAbs β ^ 2) * (m : ℝ) * lamP * (1 / (p : ℝ)) :=
          mul_lt_mul_of_pos_left hfrac (mul_pos (mul_pos hact_pos hm_pos) hlam)
      _ ≤ (β ⬝ᵥ β) * lamP * ((m : ℝ) / (p : ℝ)) := by
          have hcoeff : 0 ≤ (m : ℝ) * lamP * (1 / (p : ℝ)) := by positivity
          calc
            ((activeCount β : ℝ) * minActiveAbs β ^ 2) * (m : ℝ) * lamP * (1 / (p : ℝ))
                = ((activeCount β : ℝ) * minActiveAbs β ^ 2) *
                    ((m : ℝ) * lamP * (1 / (p : ℝ))) := by ring
            _ ≤ (β ⬝ᵥ β) * ((m : ℝ) * lamP * (1 / (p : ℝ))) :=
                mul_le_mul_of_nonneg_right hact_le hcoeff
            _ = (β ⬝ᵥ β) * lamP * ((m : ℝ) / (p : ℝ)) := by ring
  have hcomb :
      (β ⬝ᵥ β) * (lamP * (1 - 2 * (m : ℝ) / (p : ℝ))) + (β ⬝ᵥ β) * lamP * ((m : ℝ) / (p : ℝ)) =
        (β ⬝ᵥ β) * lamP * (1 - (m : ℝ) / (p : ℝ)) := by ring
  rw [cTh1Main_def, cTh1Sharp_def]
  linarith

/-- Under the regime condition `2 * m < p`, `cTh1Main` is strictly positive whenever `m ≥ 1`,
`λ_p > 0`, `‖β‖² > 0`, and `τ² ≥ 0`. -/
theorem cTh1Main_pos_of_two_mul_lt {p m a : ℕ} (hm : 1 ≤ m) (h2mp : 2 * m < p)
    {lamP normSqBeta tauSq : ℝ} (hlam : 0 < lamP) (hbeta : 0 < normSqBeta)
    (htau : 0 ≤ tauSq) :
    0 < cTh1Main p m a lamP normSqBeta tauSq := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hp_ge : (2 : ℝ) ≤ p := by exact_mod_cast (by omega : 2 ≤ p)
  have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hfirst : 0 < normSqBeta * (lamP * (1 - 2 * (m : ℝ) / (p : ℝ))) := by
    have h1 : 0 < 1 - 2 * (m : ℝ) / (p : ℝ) := by
      rw [sub_pos, div_lt_one hp_pos]
      exact_mod_cast h2mp
    exact mul_pos hbeta (mul_pos hlam h1)
  have hsecond : 0 ≤ ((a : ℝ) / ((p : ℝ) - 1)) * (m : ℝ) * lamP * tauSq *
      (1 - ((m : ℝ) + 1) / ((p : ℝ) - 1)) := by
    have hm_le : (m : ℝ) + 1 ≤ (p : ℝ) - 1 := by
      have h' : (m : ℝ) + 2 ≤ (p : ℝ) := by exact_mod_cast (by omega : m + 2 ≤ p)
      linarith
    have h1 : 0 ≤ 1 - ((m : ℝ) + 1) / ((p : ℝ) - 1) := by
      rw [sub_nonneg, div_le_one hpm1]
      exact hm_le
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (div_nonneg (Nat.cast_nonneg a) hpm1.le) (Nat.cast_nonneg m)) hlam.le) htau) h1
  rw [cTh1Main_def]
  linarith

/-- Normalized `O(p⁻²)` remainder `(p - 1) * expBinomRemainder m p` appearing inside the
parenthesis `(1 - (m + 1) / (p - 1) + O(p⁻²))` of Theorem 1 equation `(10)`. -/
def cTh1ExactRemainder (m p : ℕ) : ℝ :=
  if 2 ≤ p then ((p : ℝ) - 1) * expBinomRemainder m p else 0

lemma cTh1ExactRemainder_def (m p : ℕ) :
    cTh1ExactRemainder m p = if 2 ≤ p then ((p : ℝ) - 1) * expBinomRemainder m p else 0 := by
  rfl

/-- `cTh1ExactRemainder m p = O(p⁻²)` as `p → ∞` for every `m ≥ 1`. -/
theorem cTh1ExactRemainder_isBigO (m : ℕ) (hm : 1 ≤ m) :
    cTh1ExactRemainder m =O[Filter.atTop] fun p : ℕ ↦ ((p : ℝ) ^ 2)⁻¹ := by
  have hmul := (Asymptotics.isBigO_refl (fun p : ℕ ↦ (p : ℝ)) Filter.atTop).mul
    (expBinomRemainder_isBigO m hm)
  have hnorm : (fun p : ℕ ↦ (p : ℝ) * expBinomRemainder m p) =O[Filter.atTop]
      fun p : ℕ ↦ ((p : ℝ) ^ 2)⁻¹ := by
    refine hmul.congr' EventuallyEq.rfl ?_
    filter_upwards [eventually_ge_atTop 1] with p hp1
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp1
    field_simp [hp_pos.ne']
  refine (Asymptotics.IsBigO.of_bound 1 ?_).trans hnorm
  filter_upwards [eventually_ge_atTop 2] with p hp2
  have hp_ge : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  simp only [cTh1ExactRemainder_def, hp2, ↓reduceIte, norm_mul,
    Real.norm_of_nonneg (by linarith : 0 ≤ (p : ℝ) - 1),
    Real.norm_of_nonneg (by linarith : 0 ≤ (p : ℝ)), one_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

private lemma expBinomUnitSecond_nonneg_and_le {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) :
    0 ≤ expBinomUnitSecond m p ∧
      expBinomUnitSecond m p ≤ (m : ℝ) / p * (1 - ((m - 1 : ℝ) / m) ^ p) := by
  have hm0 : 0 < m := by omega
  let j₀ : Fin p := ⟨0, hp⟩
  have hrew : expBinomUnitSecond m p =
      ∫ h, (((fiber h (h j₀)).card : ℝ) - 1) / ((fiber h (h j₀)).card : ℝ) ^ 2
        ∂Matrix.countSketchHashMeasure m p hm0 :=
    (integral_fiberCard_sub_one_div_sq_iid hm0 hp j₀).symm
  have hnn : 0 ≤ expBinomUnitSecond m p := by
    rw [hrew]
    refine integral_nonneg fun h ↦ ?_
    have hc : (1 : ℝ) ≤ (fiber h (h j₀)).card := by
      exact_mod_cast Finset.card_pos.mpr ⟨j₀, mem_fiber_self h j₀⟩
    exact div_nonneg (by linarith) (sq_nonneg _)
  have hle : expBinomUnitSecond m p ≤ (m : ℝ) / p * (1 - ((m - 1 : ℝ) / m) ^ p) := by
    rw [hrew, ← integral_inv_fiberCard_iid hm hp j₀]
    refine integral_mono (integrable_countSketchHashMeasure hm0 _)
      (integrable_countSketchHashMeasure hm0 _) fun h ↦ ?_
    have hc : (1 : ℝ) ≤ (fiber h (h j₀)).card := by
      exact_mod_cast Finset.card_pos.mpr ⟨j₀, mem_fiber_self h j₀⟩
    have hc_pos : (0 : ℝ) < (fiber h (h j₀)).card := by linarith
    rw [div_le_iff₀ (sq_pos_of_pos hc_pos)]
    calc
      ((fiber h (h j₀)).card : ℝ) - 1 ≤ ((fiber h (h j₀)).card : ℝ) := by linarith
      _ = ((fiber h (h j₀)).card : ℝ)⁻¹ * ((fiber h (h j₀)).card : ℝ) ^ 2 := by
          field_simp [hc_pos.ne']
  exact ⟨hnn, hle⟩

/-- For every `p ≥ 2`, `m ≥ 1`, `λ_p ≥ 0`, and `β`, the asymptotic Theorem 1 expression with
`cTh1ExactRemainder m p` is bounded above by `cTh1Sharp`. -/
theorem cTh1Main_add_exactRemainder_le_cTh1Sharp {p m : ℕ} (hp : 2 ≤ p) (hm : 1 ≤ m)
    {lamP : ℝ} (hlam : 0 ≤ lamP) (β : Fin p → ℝ) :
    cTh1Main p m (activeCount β) lamP (β ⬝ᵥ β) (minActiveAbs β ^ 2) +
        ((activeCount β : ℝ) / ((p : ℝ) - 1)) * (m : ℝ) * lamP * (minActiveAbs β ^ 2) *
          cTh1ExactRemainder m p ≤
      cTh1Sharp p m lamP (β ⬝ᵥ β) := by
  have hp_ge : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < p := by linarith
  have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have ⟨_, hub⟩ := expBinomUnitSecond_nonneg_and_le hm (by omega : 1 ≤ p)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hpow : 0 ≤ ((m - 1 : ℝ) / m) ^ p := pow_nonneg (div_nonneg (by linarith) (by linarith)) p
  have hub' : expBinomUnitSecond m p ≤ (m : ℝ) / p := by
    have : (m : ℝ) / p * (1 - ((m - 1 : ℝ) / m) ^ p) ≤ (m : ℝ) / p * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hrem_eq :
      ((1 : ℝ) / ((p : ℝ) - 1)) *
          (1 - ((m : ℝ) + 1) / ((p : ℝ) - 1) + cTh1ExactRemainder m p) =
        expBinomUnitSecond m p / (m : ℝ) := by
    simp only [cTh1ExactRemainder_def, expBinomRemainder_def, hp, ↓reduceIte]
    field_simp [hpm1.ne', hm_pos.ne']
    ring
  have hfrac :
      ((1 : ℝ) / ((p : ℝ) - 1)) *
          (1 - ((m : ℝ) + 1) / ((p : ℝ) - 1) + cTh1ExactRemainder m p) ≤ 1 / (p : ℝ) := by
    rw [hrem_eq, div_le_iff₀ hm_pos]
    calc
      expBinomUnitSecond m p ≤ (m : ℝ) / p := hub'
      _ = 1 / (p : ℝ) * m := by ring
  have hact_le : (activeCount β : ℝ) * minActiveAbs β ^ 2 ≤ β ⬝ᵥ β :=
    activeCount_mul_sq_minActiveAbs_le_dotProduct β
  have hact_nn : 0 ≤ (activeCount β : ℝ) * minActiveAbs β ^ 2 := by positivity
  have hterm :
      ((activeCount β : ℝ) / ((p : ℝ) - 1)) * (m : ℝ) * lamP * (minActiveAbs β ^ 2) *
          (1 - ((m : ℝ) + 1) / ((p : ℝ) - 1) + cTh1ExactRemainder m p) ≤
        (β ⬝ᵥ β) * lamP * ((m : ℝ) / (p : ℝ)) := by
    calc
      ((activeCount β : ℝ) / ((p : ℝ) - 1)) * (m : ℝ) * lamP * (minActiveAbs β ^ 2) *
            (1 - ((m : ℝ) + 1) / ((p : ℝ) - 1) + cTh1ExactRemainder m p)
          = ((activeCount β : ℝ) * minActiveAbs β ^ 2) * (m : ℝ) * lamP *
              (((1 : ℝ) / ((p : ℝ) - 1)) *
                (1 - ((m : ℝ) + 1) / ((p : ℝ) - 1) + cTh1ExactRemainder m p)) := by ring
      _ ≤ ((activeCount β : ℝ) * minActiveAbs β ^ 2) * (m : ℝ) * lamP * (1 / (p : ℝ)) :=
          mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ ≤ (β ⬝ᵥ β) * lamP * ((m : ℝ) / (p : ℝ)) := by
          have hcoeff : 0 ≤ (m : ℝ) * lamP * (1 / (p : ℝ)) := by positivity
          calc
            ((activeCount β : ℝ) * minActiveAbs β ^ 2) * (m : ℝ) * lamP * (1 / (p : ℝ))
                = ((activeCount β : ℝ) * minActiveAbs β ^ 2) *
                    ((m : ℝ) * lamP * (1 / (p : ℝ))) := by ring
            _ ≤ (β ⬝ᵥ β) * ((m : ℝ) * lamP * (1 / (p : ℝ))) :=
                mul_le_mul_of_nonneg_right hact_le hcoeff
            _ = (β ⬝ᵥ β) * lamP * ((m : ℝ) / (p : ℝ)) := by ring
  have hcomb :
      (β ⬝ᵥ β) * (lamP * (1 - 2 * (m : ℝ) / (p : ℝ))) + (β ⬝ᵥ β) * lamP * ((m : ℝ) / (p : ℝ)) =
        (β ⬝ᵥ β) * lamP * (1 - (m : ℝ) / (p : ℝ)) := by ring
  rw [cTh1Main_def, cTh1Sharp_def]
  linarith

end SharpnessAndAsymptotics

end Papers.arxiv_2312_00130
