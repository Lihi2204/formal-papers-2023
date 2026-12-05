/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rich\'ard Gr\"unwald and Zsolt P\'ales, "On
   the invariance of the arithmetic mean with respect to generalized Bajraktarevi\'c means",
   arXiv:2303.10997 (v1), https://arxiv.org/abs/2303.10997v1 (DOI:
   https://doi.org/10.1007/s10474-022-01230-5). Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_10997.PartialDerivatives

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Fourth-Order Mixed Partial Derivative of Generalized Bajraktarević Means

Formalization of the fourth-order mixed partial derivative formula `∂₁²∂₂²` along the diagonal for
$2$-variable generalized Bajraktarević means `bajraktarevicMean2 I f p` on nonempty open real
intervals `Real.IsOpenInterval` (Theorem 5, part (iv) of `arXiv:2303.10997v1`),
proved under standard Lean axioms together with the derivative formula for the Schwarzian
derivative `Dynamics.schwarzian`.

## Main declarations

- `hasDerivAt_schwarzian_on`: derivative formula for `Dynamics.schwarzian f` on an open interval
  under fourth-order differentiability (`DiffOrderOn 4`) and nonvanishing first derivative.
- `theorem5_part_iv_diffOrderOn`: fourth-order mixed partial derivative `∂₁²∂₂²` of
  `bajraktarevicMean2 I f p` along the diagonal under `DiffOrderOn 2` weights.
- `theorem5_part_iv`: fourth-order mixed partial derivative `∂₁²∂₂²` of `bajraktarevicMean2 I f p`
  along the diagonal under `ContDiffOn ℝ 2` weights.

## Source correspondence

- `main.tex` (`arXiv:2303.10997v1`):
  - Section 5 (Theorem 5, ), part (iv):
    `theorem5_part_iv_diffOrderOn`, `theorem5_part_iv`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2303_10997

open Filter PaperLib Set Topology

public section

/-! ### 1. Second-Order Vertical Slice Formula and Horizontal Regularity -/

private lemma y2_prod_eq_zero {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f : ℝ → ℝ} (hf : DiffOrderOn 4 f I) (hf' : ∀ z ∈ I, deriv f z ≠ 0)
    {p : Fin 2 → ℝ → ℝ} (hp : ∀ k, ∀ z ∈ I, 0 < p k z)
    (hp0 : DiffOrderOn 2 (p 0) I) (hp1 : DiffOrderOn 2 (p 1) I)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    iteratedDeriv 2 (p 1) y * f (bajraktarevicMean2 I f p (x, y)) +
        2 * deriv (p 1) y *
          (deriv f (bajraktarevicMean2 I f p (x, y)) *
            _root_.partialSnd (bajraktarevicMean2 I f p) (x, y)) +
        (p 0 x + p 1 y) *
          (iteratedDeriv 2 f (bajraktarevicMean2 I f p (x, y)) *
              _root_.partialSnd (bajraktarevicMean2 I f p) (x, y) ^ 2 +
            deriv f (bajraktarevicMean2 I f p (x, y)) *
              (_root_.partialSnd^[2] (bajraktarevicMean2 I f p)) (x, y)) -
        (iteratedDeriv 2 (p 1) y * f y + 2 * deriv (p 1) y * deriv f y +
          p 1 y * iteratedDeriv 2 f y) = 0 := by
  let M := bajraktarevicMean2 I f p
  have hM2 : ∀ a ∈ I, DiffOrderOn 2 (fun t ↦ M (a, t)) I := fun a ha ↦
    diffOrderOn_mean_snd hI (by omega) (hf.of_le (by omega)) hf' hp hp0 hp1 ha
  have hM1_snd : ∀ a ∈ I, DiffOrderOn 1 (fun t ↦ M (a, t)) I := fun a ha ↦
    (hM2 a ha).of_le (by omega)
  have hdp1 := hasDerivAt_deriv_on hI hp1 hy
  have hfM : HasDerivAt (fun t ↦ f (M (x, t)))
      (deriv f (M (x, y)) * _root_.partialSnd M (x, y)) y :=
    hasDerivAt_f_mean_snd hI (hf.of_le (by omega)) hp hM1_snd hx hy
  have hdfM : HasDerivAt (fun t ↦ deriv f (M (x, t)))
      (iteratedDeriv 2 f (M (x, y)) * _root_.partialSnd M (x, y)) y :=
    hasDerivAt_deriv_f_mean_snd hI (hf.of_le (by omega)) hp hM1_snd hx hy
  have hS1 := hasDerivAt_partialSnd_slice hI (hM2 x hx) hy
  have hden : HasDerivAt (fun t ↦ p 0 x + p 1 t) (deriv (p 1) y) y := by
    simpa using (hasDerivAt_const y (p 0 x)).fun_add (hp1.hasDerivAt hI (by omega) hy)
  have ht1 := hdp1.fun_mul hfM
  have ht2 := hden.fun_mul (hdfM.fun_mul hS1)
  have hrhs : HasDerivAt (fun t ↦ deriv (p 1) t * f t + p 1 t * deriv f t)
      (iteratedDeriv 2 (p 1) y * f y + deriv (p 1) y * deriv f y +
        (deriv (p 1) y * deriv f y + p 1 y * iteratedDeriv 2 f y)) y := by
    have ha := hdp1.fun_mul (hf.hasDerivAt hI (by omega) hy)
    have hb := (hp1.hasDerivAt hI (by omega) hy).fun_mul
      (hasDerivAt_deriv_on hI (hf.of_le (by omega)) hy)
    exact ha.fun_add hb
  have hd := eq_zero_of_hasDerivAt_eq_zero_on hI
    (fun t ht ↦ y1_prod_eq_zero hI (hf.of_le (by omega)) hf' hp
      (hp0.of_le (by omega)) (hp1.of_le (by omega)) hx ht) hy
    ((ht1.fun_add ht2).fun_sub hrhs)
  linear_combination hd

private lemma partialSnd_two_mean_eq {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f : ℝ → ℝ} (hf : DiffOrderOn 4 f I) (hf' : ∀ z ∈ I, deriv f z ≠ 0)
    {p : Fin 2 → ℝ → ℝ} (hp : ∀ k, ∀ z ∈ I, 0 < p k z)
    (hp0 : DiffOrderOn 2 (p 0) I) (hp1 : DiffOrderOn 2 (p 1) I)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    (_root_.partialSnd^[2] (bajraktarevicMean2 I f p)) (x, y) =
      (iteratedDeriv 2 (p 1) y * (f y - f (bajraktarevicMean2 I f p (x, y))) +
          2 * deriv (p 1) y *
            (deriv f y -
              deriv f (bajraktarevicMean2 I f p (x, y)) *
                _root_.partialSnd (bajraktarevicMean2 I f p) (x, y)) +
          p 1 y * iteratedDeriv 2 f y -
          (p 0 x + p 1 y) * iteratedDeriv 2 f (bajraktarevicMean2 I f p (x, y)) *
            _root_.partialSnd (bajraktarevicMean2 I f p) (x, y) ^ 2) /
        ((p 0 x + p 1 y) * deriv f (bajraktarevicMean2 I f p (x, y))) := by
  have hy2 := y2_prod_eq_zero hI hf hf' hp hp0 hp1 hx hy
  have hden : (p 0 x + p 1 y) * deriv f (bajraktarevicMean2 I f p (x, y)) ≠ 0 :=
    mul_ne_zero (add_pos (hp 0 x hx) (hp 1 y hy)).ne'
      (hf' _ (bajraktarevicMean2_mem hI hf.continuousOn hp hx hy))
  rw [eq_div_iff hden]
  linear_combination hy2

private lemma diffOrderOn_partialSnd_two_mean_fst {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f : ℝ → ℝ} (hf : DiffOrderOn 4 f I) (hf' : ∀ z ∈ I, deriv f z ≠ 0)
    {p : Fin 2 → ℝ → ℝ} (hp : ∀ k, ∀ z ∈ I, 0 < p k z)
    (hp0 : DiffOrderOn 2 (p 0) I) (hp1 : DiffOrderOn 2 (p 1) I) {y : ℝ} (hy : y ∈ I) :
    DiffOrderOn 2 (fun x ↦ (_root_.partialSnd^[2] (bajraktarevicMean2 I f p)) (x, y)) I := by
  let M := bajraktarevicMean2 I f p
  have hM1 : DiffOrderOn 2 (fun x ↦ M (x, y)) I :=
    diffOrderOn_mean_fst hI (by omega) (hf.of_le (by omega)) hf' hp hp0 hp1 hy
  have hS1 : DiffOrderOn 2 (fun x ↦ _root_.partialSnd M (x, y)) I :=
    diffOrderOn_partialSnd_mean_fst hI (by omega) (hf.of_le (by omega)) hf' hp hp0 hp1 hy
  have hmaps : MapsTo (fun x ↦ M (x, y)) I I := fun x hx ↦
    bajraktarevicMean2_mem hI hf.continuousOn hp hx hy
  have hfM : DiffOrderOn 2 (fun x ↦ f (M (x, y))) I := (hf.of_le (by omega)).comp hI hM1 hI hmaps
  have hdfM : DiffOrderOn 2 (fun x ↦ deriv f (M (x, y))) I :=
    (hf.deriv.of_le (by omega)).comp hI hM1 hI hmaps
  have hf2 : DiffOrderOn 2 (iteratedDeriv 2 f) I := by
    refine hf.deriv.deriv.congrOn hI fun t _ ↦ ?_
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hddfM : DiffOrderOn 2 (fun x ↦ iteratedDeriv 2 f (M (x, y))) I :=
    hf2.comp hI hM1 hI hmaps
  have ht1 : DiffOrderOn 2 (fun x ↦ iteratedDeriv 2 (p 1) y * (f y - f (M (x, y)))) I :=
    ((DiffOrderOn.const 2 (f y) I).sub hI hfM).smul (iteratedDeriv 2 (p 1) y)
  have ht2 : DiffOrderOn 2
      (fun x ↦ 2 * deriv (p 1) y *
        (deriv f y - deriv f (M (x, y)) * _root_.partialSnd M (x, y))) I :=
    ((DiffOrderOn.const 2 (deriv f y) I).sub hI (hdfM.mul hI hS1)).smul (2 * deriv (p 1) y)
  have ht3 : DiffOrderOn 2 (fun x ↦ p 1 y * iteratedDeriv 2 f y) I :=
    DiffOrderOn.const 2 (p 1 y * iteratedDeriv 2 f y) I
  have hS1_sq : DiffOrderOn 2 (fun x ↦ _root_.partialSnd M (x, y) ^ 2) I :=
    (hS1.mul hI hS1).congrOn hI fun x _ ↦ (sq (_root_.partialSnd M (x, y))).symm
  have ht4 : DiffOrderOn 2
      (fun x ↦ (p 0 x + p 1 y) * iteratedDeriv 2 f (M (x, y)) * _root_.partialSnd M (x, y) ^ 2)
      I :=
    ((hp0.add hI (DiffOrderOn.const 2 (p 1 y) I)).mul hI hddfM).mul hI hS1_sq
  have hnum : DiffOrderOn 2
      (fun x ↦ iteratedDeriv 2 (p 1) y * (f y - f (M (x, y))) +
        2 * deriv (p 1) y * (deriv f y - deriv f (M (x, y)) * _root_.partialSnd M (x, y)) +
        p 1 y * iteratedDeriv 2 f y -
        (p 0 x + p 1 y) * iteratedDeriv 2 f (M (x, y)) * _root_.partialSnd M (x, y) ^ 2) I :=
    ((ht1.add hI ht2).add hI ht3).sub hI ht4
  have hden : DiffOrderOn 2 (fun x ↦ (p 0 x + p 1 y) * deriv f (M (x, y))) I :=
    (hp0.add hI (DiffOrderOn.const 2 (p 1 y) I)).mul hI hdfM
  have hquot := hnum.div hI hden fun x hx ↦
    mul_ne_zero (add_pos (hp 0 x hx) (hp 1 y hy)).ne' (hf' _ (hmaps hx))
  refine hquot.congrOn hI fun x hx ↦ ?_
  exact (partialSnd_two_mean_eq hI hf hf' hp hp0 hp1 hx hy).symm

/-! ### 2. Diagonal Evaluations of `∂₂²`, `∂₁∂₂²`, and `∂₁²∂₂²` -/

private lemma partialSnd_two_mean_diag {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f : ℝ → ℝ} (hf : DiffOrderOn 4 f I) (hf' : ∀ z ∈ I, deriv f z ≠ 0)
    {p : Fin 2 → ℝ → ℝ} (hp : ∀ k, ∀ z ∈ I, 0 < p k z)
    (hp0 : DiffOrderOn 2 (p 0) I) (hp1 : DiffOrderOn 2 (p 1) I) {x : ℝ} (hx : x ∈ I) :
    (_root_.partialSnd^[2] (bajraktarevicMean2 I f p)) (diagMap x) =
      (2 * deriv (p 1) x * p 0 x * deriv f x + p 0 x * p 1 x * iteratedDeriv 2 f x) /
        (weightSum p x ^ 2 * deriv f x) := by
  have hm_self := bajraktarevicMean2_diag_self hI (hf.differentiableOn (by omega)) hf' hp hx
  have hs1 := (theorem5_part_i_snd hI (hf.of_le (by omega)) hf' hp hp1.continuousOn x hx).2
  have hs2 := partialSnd_two_mean_eq hI hf hf' hp hp0 hp1 hx hx
  rw [diagMap_apply] at hs1 ⊢
  rw [hm_self, hs1] at hs2
  have hdf : deriv f x ≠ 0 := hf' x hx
  have hws : weightSum p x ≠ 0 := weightSum_ne_zero hp hx
  rw [weightSum_apply] at hws hs2 ⊢
  field_simp at hs2 ⊢
  linear_combination hs2

private lemma xyy_prod_eq_zero {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f : ℝ → ℝ} (hf : DiffOrderOn 4 f I) (hf' : ∀ z ∈ I, deriv f z ≠ 0)
    {p : Fin 2 → ℝ → ℝ} (hp : ∀ k, ∀ z ∈ I, 0 < p k z)
    (hp0 : DiffOrderOn 2 (p 0) I) (hp1 : DiffOrderOn 2 (p 1) I)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    iteratedDeriv 2 (p 1) y *
        (deriv f (bajraktarevicMean2 I f p (x, y)) *
          _root_.partialFst (bajraktarevicMean2 I f p) (x, y)) +
      2 * deriv (p 1) y *
        (iteratedDeriv 2 f (bajraktarevicMean2 I f p (x, y)) *
            _root_.partialFst (bajraktarevicMean2 I f p) (x, y) *
            _root_.partialSnd (bajraktarevicMean2 I f p) (x, y) +
          deriv f (bajraktarevicMean2 I f p (x, y)) *
            _root_.partialFst (_root_.partialSnd (bajraktarevicMean2 I f p)) (x, y)) +
      deriv (p 0) x *
        (iteratedDeriv 2 f (bajraktarevicMean2 I f p (x, y)) *
            _root_.partialSnd (bajraktarevicMean2 I f p) (x, y) ^ 2 +
          deriv f (bajraktarevicMean2 I f p (x, y)) *
            (_root_.partialSnd^[2] (bajraktarevicMean2 I f p)) (x, y)) +
      (p 0 x + p 1 y) *
        (iteratedDeriv 3 f (bajraktarevicMean2 I f p (x, y)) *
            _root_.partialFst (bajraktarevicMean2 I f p) (x, y) *
            _root_.partialSnd (bajraktarevicMean2 I f p) (x, y) ^ 2 +
          iteratedDeriv 2 f (bajraktarevicMean2 I f p (x, y)) *
            (2 * _root_.partialSnd (bajraktarevicMean2 I f p) (x, y) *
                _root_.partialFst (_root_.partialSnd (bajraktarevicMean2 I f p)) (x, y) +
              _root_.partialFst (bajraktarevicMean2 I f p) (x, y) *
                (_root_.partialSnd^[2] (bajraktarevicMean2 I f p)) (x, y)) +
          deriv f (bajraktarevicMean2 I f p (x, y)) *
            _root_.partialFst (_root_.partialSnd^[2] (bajraktarevicMean2 I f p)) (x, y)) = 0 := by
  let M := bajraktarevicMean2 I f p
  have hM1 : ∀ b ∈ I, DiffOrderOn 1 (fun t ↦ M (t, b)) I := fun b hb ↦
    diffOrderOn_mean_fst hI le_rfl (hf.of_le (by omega)) hf' hp
      (hp0.of_le (by omega)) (hp1.of_le (by omega)) hb
  have hS1 : DiffOrderOn 1 (fun t ↦ _root_.partialSnd M (t, y)) I :=
    diffOrderOn_partialSnd_mean_fst hI le_rfl (hf.of_le (by omega)) hf' hp
      (hp0.of_le (by omega)) (hp1.of_le (by omega)) hy
  have hS2 : DiffOrderOn 1 (fun t ↦ (_root_.partialSnd^[2] M) (t, y)) I :=
    (diffOrderOn_partialSnd_two_mean_fst hI hf hf' hp hp0 hp1 hy).of_le (by omega)
  have hfM := hasDerivAt_f_mean_fst hI (hf.of_le (by omega)) hp hM1 hx hy
  have hdfM := hasDerivAt_deriv_f_mean_fst hI (hf.of_le (by omega)) hp hM1 hx hy
  have hddfM := hasDerivAt_iteratedDeriv_two_f_mean_fst hI (hf.of_le (by omega)) hp hM1 hx hy
  have hS1d := hasDerivAt_slice_fst hI hS1 hx
  have hS2d := hasDerivAt_slice_fst hI hS2 hx
  have hS1sq : HasDerivAt (fun t ↦ _root_.partialSnd M (t, y) ^ 2)
      (2 * _root_.partialSnd M (x, y) * _root_.partialFst (_root_.partialSnd M) (x, y)) x := by
    simpa [mul_comm, mul_assoc] using hS1d.fun_pow 2
  have hden : HasDerivAt (fun t ↦ p 0 t + p 1 y) (deriv (p 0) x) x := by
    simpa using (hp0.hasDerivAt hI (by omega) hx).fun_add (hasDerivAt_const x (p 1 y))
  have ht1 := hfM.const_mul (iteratedDeriv 2 (p 1) y)
  have ht2 := (hdfM.fun_mul hS1d).const_mul (2 * deriv (p 1) y)
  have ht3 := hden.fun_mul ((hddfM.fun_mul hS1sq).fun_add (hdfM.fun_mul hS2d))
  have hrhs := hasDerivAt_const x
    (iteratedDeriv 2 (p 1) y * f y + 2 * deriv (p 1) y * deriv f y +
      p 1 y * iteratedDeriv 2 f y)
  have hd := eq_zero_of_hasDerivAt_eq_zero_on hI
    (fun t ht ↦ y2_prod_eq_zero hI hf hf' hp hp0 hp1 ht hy) hx
    (((ht1.fun_add ht2).fun_add ht3).fun_sub hrhs)
  linear_combination hd

private lemma partialFst_partialSnd_two_mean_diag_raw {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f : ℝ → ℝ} (hf : DiffOrderOn 4 f I) (hf' : ∀ z ∈ I, deriv f z ≠ 0)
    {p : Fin 2 → ℝ → ℝ} (hp : ∀ k, ∀ z ∈ I, 0 < p k z)
    (hp0 : DiffOrderOn 2 (p 0) I) (hp1 : DiffOrderOn 2 (p 1) I) {x : ℝ} (hx : x ∈ I) :
    _root_.partialFst (_root_.partialSnd^[2] (bajraktarevicMean2 I f p)) (diagMap x) =
      ((2 * deriv (p 1) x * (deriv (p 0) x * p 1 x + p 0 x * deriv (p 1) x -
          deriv (p 0) x * p 0 x) -
          iteratedDeriv 2 (p 1) x * p 0 x * weightSum p x) / weightSum p x ^ 3) -
        ((2 * deriv (p 1) x * p 0 x + deriv (p 0) x * p 1 x) * (p 0 x - p 1 x) /
          weightSum p x ^ 3) * (iteratedDeriv 2 f x / deriv f x) -
        (p 0 x * p 1 x * (p 0 x - 2 * p 1 x) / weightSum p x ^ 3) *
          (iteratedDeriv 2 f x / deriv f x) ^ 2 -
        (p 0 x * p 1 x ^ 2 / weightSum p x ^ 3) * (iteratedDeriv 3 f x / deriv f x) := by
  have hm_self := bajraktarevicMean2_diag_self hI (hf.differentiableOn (by omega)) hf' hp hx
  have hf1 := (theorem5_part_i_fst hI (hf.of_le (by omega)) hf' hp hp0.continuousOn x hx).2
  have hs1 := (theorem5_part_i_snd hI (hf.of_le (by omega)) hf' hp hp1.continuousOn x hx).2
  have hs2 := partialSnd_two_mean_diag hI hf hf' hp hp0 hp1 hx
  have h12 := partialFst_partialSnd_mean_diag hI (hf.of_le (by omega)) hf' hp
    (hp0.of_le (by omega)) (hp1.of_le (by omega)) hx
  have h122 := xyy_prod_eq_zero hI hf hf' hp hp0 hp1 hx hx
  rw [diagMap_apply] at hf1 hs1 hs2 h12 ⊢
  rw [hm_self, hf1, hs1, hs2, h12, weightSum_apply] at h122
  have hdf : deriv f x ≠ 0 := hf' x hx
  have hws : weightSum p x ≠ 0 := weightSum_ne_zero hp hx
  rw [weightSum_apply] at hws ⊢
  field_simp at h122 ⊢
  linear_combination h122

private lemma xxyy_prod_eq_zero {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f : ℝ → ℝ} (hf : DiffOrderOn 4 f I) (hf' : ∀ z ∈ I, deriv f z ≠ 0)
    {p : Fin 2 → ℝ → ℝ} (hp : ∀ k, ∀ z ∈ I, 0 < p k z)
    (hp0 : DiffOrderOn 2 (p 0) I) (hp1 : DiffOrderOn 2 (p 1) I)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    iteratedDeriv 2 (p 1) y *
        (iteratedDeriv 2 f (bajraktarevicMean2 I f p (x, y)) *
            _root_.partialFst (bajraktarevicMean2 I f p) (x, y) ^ 2 +
          deriv f (bajraktarevicMean2 I f p (x, y)) *
            (_root_.partialFst^[2] (bajraktarevicMean2 I f p)) (x, y)) +
      2 * deriv (p 1) y *
        (iteratedDeriv 3 f (bajraktarevicMean2 I f p (x, y)) *
            _root_.partialFst (bajraktarevicMean2 I f p) (x, y) ^ 2 *
            _root_.partialSnd (bajraktarevicMean2 I f p) (x, y) +
          iteratedDeriv 2 f (bajraktarevicMean2 I f p (x, y)) *
            ((_root_.partialFst^[2] (bajraktarevicMean2 I f p)) (x, y) *
                _root_.partialSnd (bajraktarevicMean2 I f p) (x, y) +
              2 * _root_.partialFst (bajraktarevicMean2 I f p) (x, y) *
                _root_.partialFst (_root_.partialSnd (bajraktarevicMean2 I f p)) (x, y)) +
          deriv f (bajraktarevicMean2 I f p (x, y)) *
            (_root_.partialFst^[2] (_root_.partialSnd (bajraktarevicMean2 I f p))) (x, y)) +
      iteratedDeriv 2 (p 0) x *
        (iteratedDeriv 2 f (bajraktarevicMean2 I f p (x, y)) *
            _root_.partialSnd (bajraktarevicMean2 I f p) (x, y) ^ 2 +
          deriv f (bajraktarevicMean2 I f p (x, y)) *
            (_root_.partialSnd^[2] (bajraktarevicMean2 I f p)) (x, y)) +
      2 * deriv (p 0) x *
        (iteratedDeriv 3 f (bajraktarevicMean2 I f p (x, y)) *
            _root_.partialFst (bajraktarevicMean2 I f p) (x, y) *
            _root_.partialSnd (bajraktarevicMean2 I f p) (x, y) ^ 2 +
          iteratedDeriv 2 f (bajraktarevicMean2 I f p (x, y)) *
            (2 * _root_.partialSnd (bajraktarevicMean2 I f p) (x, y) *
                _root_.partialFst (_root_.partialSnd (bajraktarevicMean2 I f p)) (x, y) +
              _root_.partialFst (bajraktarevicMean2 I f p) (x, y) *
                (_root_.partialSnd^[2] (bajraktarevicMean2 I f p)) (x, y)) +
          deriv f (bajraktarevicMean2 I f p (x, y)) *
            _root_.partialFst (_root_.partialSnd^[2] (bajraktarevicMean2 I f p)) (x, y)) +
      (p 0 x + p 1 y) *
        (iteratedDeriv 4 f (bajraktarevicMean2 I f p (x, y)) *
            _root_.partialFst (bajraktarevicMean2 I f p) (x, y) ^ 2 *
            _root_.partialSnd (bajraktarevicMean2 I f p) (x, y) ^ 2 +
          iteratedDeriv 3 f (bajraktarevicMean2 I f p (x, y)) *
            ((_root_.partialFst^[2] (bajraktarevicMean2 I f p)) (x, y) *
                _root_.partialSnd (bajraktarevicMean2 I f p) (x, y) ^ 2 +
              _root_.partialSnd^[2] (bajraktarevicMean2 I f p) (x, y) *
                _root_.partialFst (bajraktarevicMean2 I f p) (x, y) ^ 2 +
              4 * _root_.partialFst (_root_.partialSnd (bajraktarevicMean2 I f p)) (x, y) *
                _root_.partialFst (bajraktarevicMean2 I f p) (x, y) *
                _root_.partialSnd (bajraktarevicMean2 I f p) (x, y)) +
          iteratedDeriv 2 f (bajraktarevicMean2 I f p (x, y)) *
            ((_root_.partialFst^[2] (bajraktarevicMean2 I f p)) (x, y) *
                (_root_.partialSnd^[2] (bajraktarevicMean2 I f p)) (x, y) +
              2 * _root_.partialFst (_root_.partialSnd (bajraktarevicMean2 I f p)) (x, y) ^ 2 +
              2 * (_root_.partialFst^[2] (_root_.partialSnd (bajraktarevicMean2 I f p))) (x, y) *
                _root_.partialSnd (bajraktarevicMean2 I f p) (x, y) +
              2 * _root_.partialFst (_root_.partialSnd^[2] (bajraktarevicMean2 I f p)) (x, y) *
                _root_.partialFst (bajraktarevicMean2 I f p) (x, y)) +
          deriv f (bajraktarevicMean2 I f p (x, y)) *
            (_root_.partialFst^[2]
              (_root_.partialSnd^[2] (bajraktarevicMean2 I f p))) (x, y)) = 0 := by
  let M := bajraktarevicMean2 I f p
  have hM2 : ∀ b ∈ I, DiffOrderOn 2 (fun t ↦ M (t, b)) I := fun b hb ↦
    diffOrderOn_mean_fst hI (by omega) (hf.of_le (by omega)) hf' hp hp0 hp1 hb
  have hM1 : ∀ b ∈ I, DiffOrderOn 1 (fun t ↦ M (t, b)) I := fun b hb ↦
    (hM2 b hb).of_le (by omega)
  have hS1 : DiffOrderOn 2 (fun t ↦ _root_.partialSnd M (t, y)) I :=
    diffOrderOn_partialSnd_mean_fst hI (by omega) (hf.of_le (by omega)) hf' hp hp0 hp1 hy
  have hS2 : DiffOrderOn 2 (fun t ↦ (_root_.partialSnd^[2] M) (t, y)) I :=
    diffOrderOn_partialSnd_two_mean_fst hI hf hf' hp hp0 hp1 hy
  have hdp0 := hasDerivAt_deriv_on hI hp0 hx
  have hdfM := hasDerivAt_deriv_f_mean_fst hI (hf.of_le (by omega)) hp hM1 hx hy
  have hddfM := hasDerivAt_iteratedDeriv_two_f_mean_fst hI (hf.of_le (by omega)) hp hM1 hx hy
  have hdddfM : HasDerivAt (fun t ↦ iteratedDeriv 3 f (M (t, y)))
      (iteratedDeriv 4 f (M (x, y)) * _root_.partialFst M (x, y)) x :=
    hasDerivAt_iteratedDeriv_comp_fst hI hp hf (k := 3) (by omega) hM1 hx hy
  have hM1d := hasDerivAt_partialFst_slice hI (hM2 y hy) hx
  have hS1d := hasDerivAt_slice_fst hI (hS1.of_le (by omega)) hx
  have hS1dd := hasDerivAt_partialFst_slice hI hS1 hx
  have hS2d := hasDerivAt_slice_fst hI (hS2.of_le (by omega)) hx
  have hS2dd := hasDerivAt_partialFst_slice hI hS2 hx
  have hS1sq : HasDerivAt (fun t ↦ _root_.partialSnd M (t, y) ^ 2)
      (2 * _root_.partialSnd M (x, y) * _root_.partialFst (_root_.partialSnd M) (x, y)) x := by
    simpa [mul_comm, mul_assoc] using hS1d.fun_pow 2
  have hden : HasDerivAt (fun t ↦ p 0 t + p 1 y) (deriv (p 0) x) x := by
    simpa using (hp0.hasDerivAt hI (by omega) hx).fun_add (hasDerivAt_const x (p 1 y))
  have ht1 := (hdfM.fun_mul hM1d).const_mul (iteratedDeriv 2 (p 1) y)
  have ht2 := (((hddfM.fun_mul hM1d).fun_mul hS1d).fun_add (hdfM.fun_mul hS1dd)).const_mul
    (2 * deriv (p 1) y)
  have hE2 := (hddfM.fun_mul hS1sq).fun_add (hdfM.fun_mul hS2d)
  have ht3 := hdp0.fun_mul hE2
  have hE3_1 := (hdddfM.fun_mul hM1d).fun_mul hS1sq
  have hE3_2a := ((hS1d.const_mul 2).fun_mul hS1dd).fun_add (hM1d.fun_mul hS2d)
  have hE3_2 := hddfM.fun_mul hE3_2a
  have hE3_3 := hdfM.fun_mul hS2dd
  have ht4 := hden.fun_mul ((hE3_1.fun_add hE3_2).fun_add hE3_3)
  have hd := eq_zero_of_hasDerivAt_eq_zero_on hI
    (fun t ht ↦ xyy_prod_eq_zero hI hf hf' hp hp0 hp1 ht hy) hx
    (((ht1.fun_add ht2).fun_add ht3).fun_add ht4)
  linear_combination hd

private lemma partialFst_two_partialSnd_two_mean_diag_raw {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f : ℝ → ℝ} (hf : DiffOrderOn 4 f I) (hf' : ∀ z ∈ I, deriv f z ≠ 0)
    {p : Fin 2 → ℝ → ℝ} (hp : ∀ k, ∀ z ∈ I, 0 < p k z)
    (hp0 : DiffOrderOn 2 (p 0) I) (hp1 : DiffOrderOn 2 (p 1) I) {x : ℝ} (hx : x ∈ I) :
    (_root_.partialFst^[2] (_root_.partialSnd^[2] (bajraktarevicMean2 I f p))) (diagMap x) =
      2 * ((iteratedDeriv 2 (p 0) x * p 1 x + 2 * deriv (p 0) x * deriv (p 1) x +
            p 0 x * iteratedDeriv 2 (p 1) x) * (deriv (p 0) x + deriv (p 1) x) * weightSum p x -
          (iteratedDeriv 2 (p 0) x + iteratedDeriv 2 (p 1) x) *
            (deriv (p 0) x * p 1 x + p 0 x * deriv (p 1) x) * weightSum p x -
          6 * deriv (p 0) x * deriv (p 1) x * (deriv (p 0) x * p 1 x + p 0 x * deriv (p 1) x)) /
        weightSum p x ^ 4 +
      ((iteratedDeriv 2 (p 0) x * p 1 x + 2 * deriv (p 0) x * deriv (p 1) x +
            p 0 x * iteratedDeriv 2 (p 1) x) * weightSum p x ^ 2 -
          2 * (iteratedDeriv 2 (p 0) x + iteratedDeriv 2 (p 1) x) * weightSum p x *
            (p 0 x * p 1 x) +
          deriv (p 0) x * deriv (p 1) x * (2 * weightSum p x ^ 2 - 24 * (p 0 x * p 1 x)) +
          deriv (p 0) x ^ 2 * p 1 x * (2 * weightSum p x - 6 * p 1 x) +
          deriv (p 1) x ^ 2 * p 0 x * (2 * weightSum p x - 6 * p 0 x)) / weightSum p x ^ 4 *
        (iteratedDeriv 2 f x / deriv f x) +
      ((deriv (p 0) x * p 1 x + p 0 x * deriv (p 1) x) *
            (4 * weightSum p x ^ 2 - 18 * (p 0 x * p 1 x)) -
          2 * (deriv (p 0) x + deriv (p 1) x) * weightSum p x * (p 0 x * p 1 x)) /
        weightSum p x ^ 4 * (iteratedDeriv 2 f x / deriv f x) ^ 2 +
      (p 0 x * p 1 x * (2 * weightSum p x ^ 2 - 15 * (p 0 x * p 1 x)) / weightSum p x ^ 4) *
        (iteratedDeriv 2 f x / deriv f x) ^ 3 +
      ((deriv (p 0) x * p 1 x + p 0 x * deriv (p 1) x) * (6 * (p 0 x * p 1 x) -
            2 * weightSum p x ^ 2) +
          2 * (deriv (p 0) x + deriv (p 1) x) * weightSum p x * (p 0 x * p 1 x)) /
        weightSum p x ^ 4 * (iteratedDeriv 3 f x / deriv f x) +
      (p 0 x * p 1 x * (10 * (p 0 x * p 1 x) - weightSum p x ^ 2) / weightSum p x ^ 4) *
        (iteratedDeriv 2 f x * iteratedDeriv 3 f x / deriv f x ^ 2) -
      ((p 0 x * p 1 x) ^ 2 / weightSum p x ^ 4) * (iteratedDeriv 4 f x / deriv f x) := by
  have hm_self := bajraktarevicMean2_diag_self hI (hf.differentiableOn (by omega)) hf' hp hx
  have hf1 := (theorem5_part_i_fst hI (hf.of_le (by omega)) hf' hp hp0.continuousOn x hx).2
  have hs1 := (theorem5_part_i_snd hI (hf.of_le (by omega)) hf' hp hp1.continuousOn x hx).2
  have hf2 := partialFst_two_mean_diag hI (hf.of_le (by omega)) hf' hp hp0 hp1 hx
  have hs2 := partialSnd_two_mean_diag hI hf hf' hp hp0 hp1 hx
  have h12 := partialFst_partialSnd_mean_diag hI (hf.of_le (by omega)) hf' hp
    (hp0.of_le (by omega)) (hp1.of_le (by omega)) hx
  have h21 := partialFst_two_partialSnd_mean_diag_raw hI (hf.of_le (by omega)) hf' hp hp0 hp1 hx
  have h122 := partialFst_partialSnd_two_mean_diag_raw hI hf hf' hp hp0 hp1 hx
  have h22 := xxyy_prod_eq_zero hI hf hf' hp hp0 hp1 hx hx
  rw [diagMap_apply] at hf1 hs1 hf2 hs2 h12 h21 h122 ⊢
  rw [hm_self, hf1, hs1, hf2, hs2, h12, h21, h122, weightSum_apply] at h22
  have hdf : deriv f x ≠ 0 := hf' x hx
  have hws : weightSum p x ≠ 0 := weightSum_ne_zero hp hx
  rw [weightSum_apply] at hws ⊢
  field_simp at h22 ⊢
  linear_combination h22

/-! ### 3. Derivative of the Schwarzian and Fourth-Order Formula -/

private lemma iteratedDeriv_two_weightProd_div_weightSum_sq {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {p : Fin 2 → ℝ → ℝ} (hp : ∀ k, ∀ z ∈ I, 0 < p k z)
    (hp0 : DiffOrderOn 2 (p 0) I) (hp1 : DiffOrderOn 2 (p 1) I) {x : ℝ} (hx : x ∈ I) :
    iteratedDeriv 2 (fun t ↦ p 0 t * p 1 t / weightSum p t ^ 2) x =
      (((iteratedDeriv 2 (p 0) x * p 1 x + 2 * deriv (p 0) x * deriv (p 1) x +
            p 0 x * iteratedDeriv 2 (p 1) x) * weightSum p x +
          (deriv (p 0) x * p 1 x + p 0 x * deriv (p 1) x) * (deriv (p 0) x + deriv (p 1) x) -
          2 * (deriv (p 0) x * p 1 x + p 0 x * deriv (p 1) x) * (deriv (p 0) x + deriv (p 1) x) -
          2 * (p 0 x * p 1 x) * (iteratedDeriv 2 (p 0) x + iteratedDeriv 2 (p 1) x)) *
          weightSum p x ^ 3 -
        ((deriv (p 0) x * p 1 x + p 0 x * deriv (p 1) x) * weightSum p x -
          2 * (p 0 x * p 1 x) * (deriv (p 0) x + deriv (p 1) x)) *
          (3 * weightSum p x ^ 2 * (deriv (p 0) x + deriv (p 1) x))) / weightSum p x ^ 6 := by
  have hev : deriv (fun t ↦ p 0 t * p 1 t / weightSum p t ^ 2) =ᶠ[𝓝 x]
      fun t ↦ ((deriv (p 0) t * p 1 t + p 0 t * deriv (p 1) t) * weightSum p t -
        2 * (p 0 t * p 1 t) * (deriv (p 0) t + deriv (p 1) t)) / weightSum p t ^ 3 := by
    filter_upwards [isOpenInterval_mem_nhds hI hx] with t ht
    exact (hasDerivAt_weightProd_div_weightSum_sq hI hp
      (hp0.of_le (by omega)) (hp1.of_le (by omega)) ht).deriv
  have hdp0 := hasDerivAt_deriv_on hI hp0 hx
  have hdp1 := hasDerivAt_deriv_on hI hp1 hx
  have hp0d := hp0.hasDerivAt hI (by omega) hx
  have hp1d := hp1.hasDerivAt hI (by omega) hx
  have hws : HasDerivAt (weightSum p) (deriv (p 0) x + deriv (p 1) x) x := by
    rw [weightSum_def]
    exact hp0d.fun_add hp1d
  have hdq : HasDerivAt (fun t ↦ deriv (p 0) t * p 1 t + p 0 t * deriv (p 1) t)
      (iteratedDeriv 2 (p 0) x * p 1 x + 2 * deriv (p 0) x * deriv (p 1) x +
        p 0 x * iteratedDeriv 2 (p 1) x) x := by
    refine ((hdp0.fun_mul hp1d).fun_add (hp0d.fun_mul hdp1)).congr_deriv ?_
    ring
  have hnum := (hdq.fun_mul hws).fun_sub
    (((hp0d.fun_mul hp1d).const_mul 2).fun_mul (hdp0.fun_add hdp1))
  have hden : HasDerivAt (fun t ↦ weightSum p t ^ 3)
      (3 * weightSum p x ^ 2 * (deriv (p 0) x + deriv (p 1) x)) x := by
    simpa using hws.fun_pow 3
  have hq := hnum.fun_div hden (pow_ne_zero 3 (weightSum_ne_zero hp hx))
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, hq.deriv]
  have hws0 : weightSum p x ≠ 0 := weightSum_ne_zero hp hx
  field_simp
  ring

/-- Derivative formula for the Schwarzian derivative `Dynamics.schwarzian f` at a point of an open
interval where `f` is four times differentiable (`DiffOrderOn 4`) with nonvanishing first
derivative. -/
theorem hasDerivAt_schwarzian_on {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f : ℝ → ℝ} (hf : DiffOrderOn 4 f I) (hf' : ∀ z ∈ I, deriv f z ≠ 0)
    {x : ℝ} (hx : x ∈ I) :
    HasDerivAt (Dynamics.schwarzian f)
      ((iteratedDeriv 4 f x * deriv f x - iteratedDeriv 3 f x * iteratedDeriv 2 f x) /
          deriv f x ^ 2 -
        3 * (iteratedDeriv 2 f x / deriv f x) *
          ((iteratedDeriv 3 f x * deriv f x - iteratedDeriv 2 f x ^ 2) / deriv f x ^ 2)) x := by
  have h1 := hasDerivAt_deriv_on hI (hf.of_le (by omega)) hx
  have h2 := hf.iteratedDeriv_succ hI (k := 2) (by omega) hx
  have h3 := hf.iteratedDeriv_succ hI (k := 3) (by omega) hx
  rw [show (2 + 1 : ℕ) = 3 by rfl] at h2
  rw [show (3 + 1 : ℕ) = 4 by rfl] at h3
  have hq1 := h3.fun_div h1 (hf' x hx)
  have hq2 := h2.fun_div h1 (hf' x hx)
  have hsq : HasDerivAt (fun t ↦ (iteratedDeriv 2 f t / deriv f t) ^ 2)
      (2 * (iteratedDeriv 2 f x / deriv f x) *
        ((iteratedDeriv 3 f x * deriv f x - iteratedDeriv 2 f x ^ 2) / deriv f x ^ 2)) x :=
    (hq2.fun_pow 2).congr_deriv (by ring)
  have hfun : Dynamics.schwarzian f =
      fun t ↦ iteratedDeriv 3 f t / deriv f t -
        (3 / 2 : ℝ) * (iteratedDeriv 2 f t / deriv f t) ^ 2 := by
    ext t
    exact Dynamics.schwarzian_def f t
  rw [hfun]
  refine (hq1.fun_sub (hsq.const_mul (3 / 2 : ℝ))).congr_deriv ?_
  have hdf : deriv f x ≠ 0 := hf' x hx
  field_simp

/-- Fourth-order mixed partial derivative `∂₁²∂₂²` of `bajraktarevicMean2 I f p` along the diagonal
under twice differentiability (`DiffOrderOn 2`) of `p 0` and `p 1`. -/
theorem theorem5_part_iv_diffOrderOn {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f : ℝ → ℝ} (hf : DiffOrderOn 4 f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0)
    {p : Fin 2 → ℝ → ℝ} (hp : ∀ k, ∀ x ∈ I, 0 < p k x)
    (hp0 : DiffOrderOn 2 (p 0) I) (hp1 : DiffOrderOn 2 (p 1) I) :
    HasPartialOrdOn 2 2 (bajraktarevicMean2 I f p) (I ×ˢ I) ∧
      ∀ x ∈ I,
        _root_.partialFst^[2] (_root_.partialSnd^[2] (bajraktarevicMean2 I f p)) (diagMap x) =
          (iteratedDeriv 2 (fun t ↦ p 0 t * p 1 t / weightSum p t ^ 2) x +
              (3 / 8 : ℝ) * (6 - weightSum p x ^ 2 / (p 0 x * p 1 x)) *
                (deriv (fun t ↦ (p 0 t - p 1 t) / weightSum p t) x) ^ 2) *
            (deriv (fun t ↦ p 0 t * p 1 t) x / (p 0 x * p 1 x) +
              iteratedDeriv 2 f x / deriv f x) -
            deriv (fun t ↦ p 0 t * p 1 t / weightSum p t ^ 2) x *
              deriv (fun t ↦ deriv (fun s ↦ p 0 s * p 1 s) t / (p 0 t * p 1 t) +
                iteratedDeriv 2 f t / deriv f t) x -
            (1 / 2 : ℝ) * (p 0 x * p 1 x / weightSum p x ^ 2) ^ 2 *
              (6 - weightSum p x ^ 2 / (p 0 x * p 1 x)) *
              (deriv (fun t ↦ p 0 t * p 1 t) x / (p 0 x * p 1 x) +
                iteratedDeriv 2 f x / deriv f x) ^ 3 +
            (p 0 x * p 1 x / weightSum p x ^ 2) ^ 2 *
              (6 - weightSum p x ^ 2 / (p 0 x * p 1 x)) *
              (deriv (fun t ↦ p 0 t * p 1 t) x / (p 0 x * p 1 x) +
                iteratedDeriv 2 f x / deriv f x) * Dynamics.schwarzian f x -
            (p 0 x * p 1 x / weightSum p x ^ 2) ^ 2 * deriv (Dynamics.schwarzian f) x := by
  refine ⟨(hasPartialOrdOn_prod_iff 2 2 (bajraktarevicMean2 I f p) I).mpr ⟨?_, ?_⟩,
    fun x hx ↦ ?_⟩
  · intro x hx
    exact diffOrderOn_mean_snd hI (by omega) (hf.of_le (by omega)) hf' hp hp0 hp1 hx
  · intro y hy
    exact diffOrderOn_partialSnd_two_mean_fst hI hf hf' hp hp0 hp1 hy
  · have h_lhs := partialFst_two_partialSnd_two_mean_diag_raw hI hf hf' hp hp0 hp1 hx
    have hdd_w := iteratedDeriv_two_weightProd_div_weightSum_sq hI hp hp0 hp1 hx
    have hd_w := (hasDerivAt_weightProd_div_weightSum_sq hI hp
      (hp0.of_le (by omega)) (hp1.of_le (by omega)) hx).deriv
    have hd_sub := (hasDerivAt_p_sub_div_weightSum hI hp
      (hp0.of_le (by omega)) (hp1.of_le (by omega)) hx).deriv
    have hd_prod := ((hp0.hasDerivAt hI (by omega) hx).fun_mul
      (hp1.hasDerivAt hI (by omega) hx)).deriv
    have hd_log := (hasDerivAt_logDeriv_combo hI (hf.of_le (by omega)) hf' hp hp0 hp1 hx).deriv
    have hd_schw := (hasDerivAt_schwarzian_on hI hf hf' hx).deriv
    rw [h_lhs, hdd_w, hd_w, hd_sub, hd_prod, hd_log, hd_schw,
      Dynamics.schwarzian_def, weightSum_apply]
    have hp00 : p 0 x ≠ 0 := (hp 0 x hx).ne'
    have hp10 : p 1 x ≠ 0 := (hp 1 x hx).ne'
    have hdf : deriv f x ≠ 0 := hf' x hx
    have hws : weightSum p x ≠ 0 := weightSum_ne_zero hp hx
    rw [weightSum_apply] at hws
    field_simp
    ring

/-- Fourth-order mixed partial derivative `∂₁²∂₂²` of `bajraktarevicMean2 I f p` along the diagonal
under twice continuous differentiability (`ContDiffOn ℝ 2`) of `p 0` and `p 1`. -/
theorem theorem5_part_iv {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f : ℝ → ℝ} (hf : DiffOrderOn 4 f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0)
    {p : Fin 2 → ℝ → ℝ} (hp : ∀ k, ∀ x ∈ I, 0 < p k x)
    (hp0 : ContDiffOn ℝ 2 (p 0) I) (hp1 : ContDiffOn ℝ 2 (p 1) I) :
    HasPartialOrdOn 2 2 (bajraktarevicMean2 I f p) (I ×ˢ I) ∧
      ∀ x ∈ I,
        _root_.partialFst^[2] (_root_.partialSnd^[2] (bajraktarevicMean2 I f p)) (diagMap x) =
          (iteratedDeriv 2 (fun t ↦ p 0 t * p 1 t / weightSum p t ^ 2) x +
              (3 / 8 : ℝ) * (6 - weightSum p x ^ 2 / (p 0 x * p 1 x)) *
                (deriv (fun t ↦ (p 0 t - p 1 t) / weightSum p t) x) ^ 2) *
            (deriv (fun t ↦ p 0 t * p 1 t) x / (p 0 x * p 1 x) +
              iteratedDeriv 2 f x / deriv f x) -
            deriv (fun t ↦ p 0 t * p 1 t / weightSum p t ^ 2) x *
              deriv (fun t ↦ deriv (fun s ↦ p 0 s * p 1 s) t / (p 0 t * p 1 t) +
                iteratedDeriv 2 f t / deriv f t) x -
            (1 / 2 : ℝ) * (p 0 x * p 1 x / weightSum p x ^ 2) ^ 2 *
              (6 - weightSum p x ^ 2 / (p 0 x * p 1 x)) *
              (deriv (fun t ↦ p 0 t * p 1 t) x / (p 0 x * p 1 x) +
                iteratedDeriv 2 f x / deriv f x) ^ 3 +
            (p 0 x * p 1 x / weightSum p x ^ 2) ^ 2 *
              (6 - weightSum p x ^ 2 / (p 0 x * p 1 x)) *
              (deriv (fun t ↦ p 0 t * p 1 t) x / (p 0 x * p 1 x) +
                iteratedDeriv 2 f x / deriv f x) * Dynamics.schwarzian f x -
            (p 0 x * p 1 x / weightSum p x ^ 2) ^ 2 * deriv (Dynamics.schwarzian f) x :=
  theorem5_part_iv_diffOrderOn hI hf hf' hp
    (diffOrderOn_of_contDiffOn hp0 hI) (diffOrderOn_of_contDiffOn hp1 hI)

end

end Papers.arxiv_2303_10997
