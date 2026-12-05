module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinlu Li, Li Cheng, Lishan Liu, Linsen Xie,
   "Directional Differentiability of the Metric Projection Operator in Hilbert Spaces and
   Hilbertian Bochner Spaces", arXiv:2310.16254v1, https://arxiv.org/abs/2310.16254v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Papers.arxiv_2310_16254.BallsAndBases

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Directional Differentiability of the Metric Projection in `L^2([-\pi, \pi])`

Formalization of Section 6 (Subsections 6.1 and 6.2) of
Jinlu Li, Li Cheng, Lishan Liu, and Linsen Xie,
*Directional Differentiability of the Metric Projection Operator in Hilbert Spaces and
Hilbertian Bochner Spaces* (`arXiv:2310.16254`):

* **Subsection 6.1 (`(6.1)`–`(6.2)`, `Proposition 6.1`)**: Real trigonometric orthonormal basis
  `trigHilbertBasis` on `Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))` (indexed
  0-based: `n = 0` corresponds to `e_1 = 1/√(2π)`, `n = 2m - 1` (`m ≥ 1`) to
  `e_{2m} = cos(m t)/√π`, and `n = 2m` (`m ≥ 1`) to `e_{2m+1} = sin(m t)/√π`), Fourier-series
  and Parseval identities, and Gateaux directional derivatives of the closed-unit-ball projection
  `P_B` (repairing `P'_C` to `P'_B` in `Proposition 6.1(ii)(c)`).
* **Subsection 6.2 (`(6.3)`, `Corollary 6.1`, `(I)`–`(II)`, `Lemma 6.1`, `Corollary 6.2`,
  `Corollary 6.3`)**: Trigonometric positive cone `trigPosCone` and dual cone `trigDualCone`,
  empty interiors and non-open quasi-interiors (`Corollary 6.1`), odd and even `L^2` subspaces
  `oddL2Submodule` and `evenL2Submodule`, repaired fiber characterizations (`Lemma 6.1`),
  repaired odd/even positive-part projection expansions (`Corollary 6.2`), and directional
  derivatives of `P_K` (`Corollary 6.3`).
-/

public section

namespace Papers.arxiv_2310_16254

open Filter MeasureTheory Set Topology Metric
open scoped InnerProductSpace ENNReal

section TrigonometricBasis

/-! ### Subsection 6.1: The Trigonometric Orthonormal Basis in `L^2([-\pi, \pi])` -/

/-- **Subsection 6.1 (`(6.1)`, `(6.3)`)**: The `n`-th (`n : ℕ`, 0-indexed) real trigonometric
basis function on `[-π, π]`: `trigFun 0 t = 1 / √(2π)` (`e_1`),
`trigFun (2m - 1) t = cos(m t) / √π` (`e_{2m}`, `m ≥ 1`), and
`trigFun (2m) t = sin(m t) / √π` (`e_{2m+1}`, `m ≥ 1`). -/
@[expose] noncomputable def trigFun (n : ℕ) (t : ℝ) : ℝ :=
  if n = 0 then 1 / Real.sqrt (2 * Real.pi)
  else if Odd n then Real.cos (((n + 1) / 2 : ℕ) * t) / Real.sqrt Real.pi
  else Real.sin ((n / 2 : ℕ) * t) / Real.sqrt Real.pi

lemma trigFun_def (n : ℕ) (t : ℝ) :
    trigFun n t =
      if n = 0 then 1 / Real.sqrt (2 * Real.pi)
      else if Odd n then Real.cos (((n + 1) / 2 : ℕ) * t) / Real.sqrt Real.pi
      else Real.sin ((n / 2 : ℕ) * t) / Real.sqrt Real.pi :=
  rfl

@[simp]
theorem trigFun_zero (t : ℝ) : trigFun 0 t = 1 / Real.sqrt (2 * Real.pi) := by
  simp [trigFun_def]

@[simp]
theorem trigFun_two_mul_sub_one {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    trigFun (2 * m - 1) t = Real.cos ((m : ℝ) * t) / Real.sqrt Real.pi := by
  have hne : 2 * m - 1 ≠ 0 := by omega
  have hodd : Odd (2 * m - 1) := ⟨m - 1, by omega⟩
  have hdiv : (2 * m - 1 + 1) / 2 = m := by omega
  simp [trigFun_def, hne, hodd, hdiv]

@[simp]
theorem trigFun_two_mul {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    trigFun (2 * m) t = Real.sin ((m : ℝ) * t) / Real.sqrt Real.pi := by
  have hne : 2 * m ≠ 0 := by omega
  have hnot_odd : ¬ Odd (2 * m) := by
    rintro ⟨k, hk⟩
    omega
  have hdiv : (2 * m) / 2 = m := by omega
  simp [trigFun_def, hne, hnot_odd, hdiv]

private lemma continuous_trigFun (n : ℕ) : Continuous (trigFun n) := by
  unfold trigFun
  split_ifs
  · exact continuous_const
  · exact (Real.continuous_cos.comp (continuous_const.mul continuous_id)).div_const _
  · exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).div_const _

/-- Square-integrability of `trigFun n` on `Ioc (-π) π`. -/
theorem memLp_trigFun (n : ℕ) :
    MemLp (trigFun n) 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := by
  refine MemLp.of_bound (continuous_trigFun n).aestronglyMeasurable
    (max (1 / Real.sqrt (2 * Real.pi)) (1 / Real.sqrt Real.pi))
    (Filter.Eventually.of_forall fun t => ?_)
  rw [trigFun_def]
  split_ifs
  · rw [Real.norm_of_nonneg (by positivity)]
    exact le_max_left _ _
  · rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.sqrt_pos.2 Real.pi_pos)]
    exact (div_le_div_of_nonneg_right (Real.abs_cos_le_one _)
      (Real.sqrt_nonneg _)).trans (le_max_right _ _)
  · rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.sqrt_pos.2 Real.pi_pos)]
    exact (div_le_div_of_nonneg_right (Real.abs_sin_le_one _)
      (Real.sqrt_nonneg _)).trans (le_max_right _ _)

/-- The `n`-th trigonometric basis vector in
`Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))`. -/
@[expose] noncomputable def trigLp (n : ℕ) :
    Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) :=
  (memLp_trigFun n).toLp (trigFun n)

lemma trigLp_def (n : ℕ) :
    trigLp n = (memLp_trigFun n).toLp (trigFun n) :=
  rfl

theorem trigLp_coeFn (n : ℕ) :
    (trigLp n : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc (-Real.pi) Real.pi)] trigFun n :=
  MemLp.coeFn_toLp (memLp_trigFun n)

private lemma lp2_trig_inner_eq_intervalIntegral
    (f g : Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) :
    ⟪f, g⟫_ℝ = ∫ s in (-Real.pi)..Real.pi, f s * g s := by
  rw [L2.inner_def, intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  exact integral_congr_ae (Filter.Eventually.of_forall fun s => mul_comm (g s) (f s))

/-- **Subsection 6.1**: First Fourier coefficient `⟪f, e_1⟫ = (1 / √(2π)) ∫_{-π}^π f(s) ds`. -/
theorem inner_trigLp_zero (f : Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) :
    ⟪f, trigLp 0⟫_ℝ = (1 / Real.sqrt (2 * Real.pi)) * ∫ s in (-Real.pi)..Real.pi, f s := by
  rw [lp2_trig_inner_eq_intervalIntegral]
  have hcongr : (fun s => f s * trigLp 0 s) =ᵐ[volume.restrict (Set.Ioc (-Real.pi) Real.pi)]
      fun s => (1 / Real.sqrt (2 * Real.pi)) * f s := by
    filter_upwards [trigLp_coeFn 0] with s hs
    rw [hs, trigFun_zero, mul_comm]
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    integral_congr_ae hcongr, integral_const_mul]

/-- **Subsection 6.1**: Cosine Fourier coefficient
`⟪f, e_{2m}⟫ = (1 / √π) ∫_{-π}^π cos(m s) f(s) ds` for `m ≥ 1`. -/
theorem inner_trigLp_two_mul_sub_one (f : Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi)))
    {m : ℕ} (hm : 1 ≤ m) :
    ⟪f, trigLp (2 * m - 1)⟫_ℝ =
      (1 / Real.sqrt Real.pi) * ∫ s in (-Real.pi)..Real.pi, Real.cos ((m : ℝ) * s) * f s := by
  rw [lp2_trig_inner_eq_intervalIntegral]
  have hcongr :
      (fun s => f s * trigLp (2 * m - 1) s) =ᵐ[volume.restrict (Set.Ioc (-Real.pi) Real.pi)]
        fun s => (1 / Real.sqrt Real.pi) * (Real.cos ((m : ℝ) * s) * f s) := by
    filter_upwards [trigLp_coeFn (2 * m - 1)] with s hs
    rw [hs, trigFun_two_mul_sub_one hm]
    ring
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    integral_congr_ae hcongr, integral_const_mul]

/-- **Subsection 6.1**: Sine Fourier coefficient
`⟪f, e_{2m+1}⟫ = (1 / √π) ∫_{-π}^π sin(m s) f(s) ds` for `m ≥ 1`. -/
theorem inner_trigLp_two_mul (f : Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi)))
    {m : ℕ} (hm : 1 ≤ m) :
    ⟪f, trigLp (2 * m)⟫_ℝ =
      (1 / Real.sqrt Real.pi) * ∫ s in (-Real.pi)..Real.pi, Real.sin ((m : ℝ) * s) * f s := by
  rw [lp2_trig_inner_eq_intervalIntegral]
  have hcongr :
      (fun s => f s * trigLp (2 * m) s) =ᵐ[volume.restrict (Set.Ioc (-Real.pi) Real.pi)]
        fun s => (1 / Real.sqrt Real.pi) * (Real.sin ((m : ℝ) * s) * f s) := by
    filter_upwards [trigLp_coeFn (2 * m)] with s hs
    rw [hs, trigFun_two_mul hm]
    ring
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    integral_congr_ae hcongr, integral_const_mul]

private lemma integral_cos_nat_mul_pi {k : ℕ} (hk : k ≠ 0) :
    ∫ s in (-Real.pi)..Real.pi, Real.cos ((k : ℝ) * s) = 0 := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
  have hcomp := intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hk_ne
    (a := -Real.pi) (b := Real.pi)
  rw [integral_cos, Real.sin_nat_mul_pi,
    show (k : ℝ) * -Real.pi = -((k : ℝ) * Real.pi) by ring,
    Real.sin_neg, Real.sin_nat_mul_pi] at hcomp
  simp only [neg_zero, sub_self, smul_zero] at hcomp
  exact hcomp

private lemma integral_sin_nat_mul_pi (k : ℕ) :
    ∫ s in (-Real.pi)..Real.pi, Real.sin ((k : ℝ) * s) = 0 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
    have hcomp := intervalIntegral.integral_comp_mul_left (fun x => Real.sin x) hk_ne
      (a := -Real.pi) (b := Real.pi)
    rw [integral_sin, show (k : ℝ) * -Real.pi = -((k : ℝ) * Real.pi) by ring,
      Real.cos_neg, sub_self, smul_zero] at hcomp
    exact hcomp

private lemma integral_cos_sq_nat_mul_pi {m : ℕ} (hm : 1 ≤ m) :
    ∫ s in (-Real.pi)..Real.pi, Real.cos ((m : ℝ) * s) ^ 2 = Real.pi := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hcomp := intervalIntegral.integral_comp_mul_left (fun x => Real.cos x ^ 2) hm_ne
    (a := -Real.pi) (b := Real.pi)
  rw [integral_cos_sq, Real.sin_nat_mul_pi,
    show (m : ℝ) * -Real.pi = -((m : ℝ) * Real.pi) by ring,
    Real.sin_neg, Real.sin_nat_mul_pi] at hcomp
  simp only [mul_zero, neg_zero, sub_zero, smul_eq_mul] at hcomp
  rw [hcomp]
  field_simp [hm_ne]
  ring

private lemma integral_sin_sq_nat_mul_pi {m : ℕ} (hm : 1 ≤ m) :
    ∫ s in (-Real.pi)..Real.pi, Real.sin ((m : ℝ) * s) ^ 2 = Real.pi := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hcomp := intervalIntegral.integral_comp_mul_left (fun x => Real.sin x ^ 2) hm_ne
    (a := -Real.pi) (b := Real.pi)
  rw [integral_sin_sq, Real.sin_nat_mul_pi,
    show (m : ℝ) * -Real.pi = -((m : ℝ) * Real.pi) by ring,
    Real.sin_neg, Real.sin_nat_mul_pi] at hcomp
  simp only [zero_mul, neg_zero, sub_zero, smul_eq_mul] at hcomp
  rw [hcomp]
  field_simp [hm_ne]
  ring

private lemma integral_cos_mul_cos_eq_zero {m k : ℕ} (hmk : m ≠ k) :
    ∫ s in (-Real.pi)..Real.pi, Real.cos ((m : ℝ) * s) * Real.cos ((k : ℝ) * s) = 0 := by
  wlog hlt : k < m
  · have hgt : m < k := lt_of_le_of_ne (not_lt.1 hlt) hmk
    simpa [mul_comm] using this hmk.symm hgt
  let f1 : ℝ → ℝ := fun s => (1 / 2 : ℝ) * Real.cos (((m - k : ℕ) : ℝ) * s)
  let f2 : ℝ → ℝ := fun s => (1 / 2 : ℝ) * Real.cos (((m + k : ℕ) : ℝ) * s)
  have hf1 : IntervalIntegrable f1 volume (-Real.pi) Real.pi :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).const_mul _).intervalIntegrable
      _ _
  have hf2 : IntervalIntegrable f2 volume (-Real.pi) Real.pi :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).const_mul _).intervalIntegrable
      _ _
  have hfn : (fun s => Real.cos ((m : ℝ) * s) * Real.cos ((k : ℝ) * s)) = fun s => f1 s + f2 s := by
    ext s
    have h1 := Real.two_mul_cos_mul_cos ((m : ℝ) * s) ((k : ℝ) * s)
    have hsub : (m : ℝ) * s - (k : ℝ) * s = ((m - k : ℕ) : ℝ) * s := by
      rw [Nat.cast_sub (le_of_lt hlt)]
      ring
    have hadd : (m : ℝ) * s + (k : ℝ) * s = ((m + k : ℕ) : ℝ) * s := by
      rw [Nat.cast_add]
      ring
    rw [hsub, hadd] at h1
    dsimp [f1, f2]
    linarith
  rw [hfn, intervalIntegral.integral_add hf1 hf2]
  dsimp [f1, f2]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_nat_mul_pi (by omega), integral_cos_nat_mul_pi (by omega)]
  ring

private lemma integral_sin_mul_sin_eq_zero {m k : ℕ} (hmk : m ≠ k) :
    ∫ s in (-Real.pi)..Real.pi, Real.sin ((m : ℝ) * s) * Real.sin ((k : ℝ) * s) = 0 := by
  wlog hlt : k < m
  · have hgt : m < k := lt_of_le_of_ne (not_lt.1 hlt) hmk
    simpa [mul_comm] using this hmk.symm hgt
  let f1 : ℝ → ℝ := fun s => (1 / 2 : ℝ) * Real.cos (((m - k : ℕ) : ℝ) * s)
  let f2 : ℝ → ℝ := fun s => (1 / 2 : ℝ) * Real.cos (((m + k : ℕ) : ℝ) * s)
  have hf1 : IntervalIntegrable f1 volume (-Real.pi) Real.pi :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).const_mul _).intervalIntegrable
      _ _
  have hf2 : IntervalIntegrable f2 volume (-Real.pi) Real.pi :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).const_mul _).intervalIntegrable
      _ _
  have hfn : (fun s => Real.sin ((m : ℝ) * s) * Real.sin ((k : ℝ) * s)) = fun s => f1 s - f2 s := by
    ext s
    have h1 := Real.two_mul_sin_mul_sin ((m : ℝ) * s) ((k : ℝ) * s)
    have hsub : (m : ℝ) * s - (k : ℝ) * s = ((m - k : ℕ) : ℝ) * s := by
      rw [Nat.cast_sub (le_of_lt hlt)]
      ring
    have hadd : (m : ℝ) * s + (k : ℝ) * s = ((m + k : ℕ) : ℝ) * s := by
      rw [Nat.cast_add]
      ring
    rw [hsub, hadd] at h1
    dsimp [f1, f2]
    linarith
  rw [hfn, intervalIntegral.integral_sub hf1 hf2]
  dsimp [f1, f2]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_nat_mul_pi (by omega), integral_cos_nat_mul_pi (by omega)]
  ring

private lemma integral_sin_mul_cos_eq_zero (m k : ℕ) :
    ∫ s in (-Real.pi)..Real.pi, Real.sin ((m : ℝ) * s) * Real.cos ((k : ℝ) * s) = 0 := by
  let f1 : ℝ → ℝ := fun s => (1 / 2 : ℝ) * Real.sin ((m : ℝ) * s - (k : ℝ) * s)
  let f2 : ℝ → ℝ := fun s => (1 / 2 : ℝ) * Real.sin (((m + k : ℕ) : ℝ) * s)
  have hf1 : IntervalIntegrable f1 volume (-Real.pi) Real.pi :=
    ((Real.continuous_sin.comp
      ((continuous_const.mul continuous_id).sub (continuous_const.mul continuous_id))).const_mul
        _).intervalIntegrable _ _
  have hf2 : IntervalIntegrable f2 volume (-Real.pi) Real.pi :=
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).const_mul _).intervalIntegrable
      _ _
  have hfn : (fun s => Real.sin ((m : ℝ) * s) * Real.cos ((k : ℝ) * s)) = fun s => f1 s + f2 s := by
    ext s
    have h1 := Real.two_mul_sin_mul_cos ((m : ℝ) * s) ((k : ℝ) * s)
    have hadd : (m : ℝ) * s + (k : ℝ) * s = ((m + k : ℕ) : ℝ) * s := by
      rw [Nat.cast_add]
      ring
    rw [hadd] at h1
    dsimp [f1, f2]
    linarith
  have hsub_zero : ∫ s in (-Real.pi)..Real.pi, Real.sin ((m : ℝ) * s - (k : ℝ) * s) = 0 := by
    rcases lt_trichotomy m k with hlt | rfl | hgt
    · have h1 : (fun s => Real.sin ((m : ℝ) * s - (k : ℝ) * s)) =
          fun s => -Real.sin (((k - m : ℕ) : ℝ) * s) := by
        ext s
        have : (m : ℝ) * s - (k : ℝ) * s = -(((k - m : ℕ) : ℝ) * s) := by
          rw [Nat.cast_sub (le_of_lt hlt)]
          ring
        rw [this, Real.sin_neg]
      rw [h1, intervalIntegral.integral_neg, integral_sin_nat_mul_pi, neg_zero]
    · simp
    · have h1 : (fun s => Real.sin ((m : ℝ) * s - (k : ℝ) * s)) =
          fun s => Real.sin (((m - k : ℕ) : ℝ) * s) := by
        ext s
        congr 1
        rw [Nat.cast_sub (le_of_lt hgt)]
        ring
      rw [h1, integral_sin_nat_mul_pi]
  rw [hfn, intervalIntegral.integral_add hf1 hf2]
  dsimp [f1, f2]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hsub_zero, integral_sin_nat_mul_pi]
  ring

private lemma nat_cases_trig (n : ℕ) :
    n = 0 ∨ (∃ m : ℕ, 1 ≤ m ∧ n = 2 * m - 1) ∨ (∃ m : ℕ, 1 ≤ m ∧ n = 2 * m) := by
  rcases eq_or_ne n 0 with rfl | hne
  · exact Or.inl rfl
  · rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact Or.inr (Or.inr ⟨m, by omega, by omega⟩)
    · exact Or.inr (Or.inl ⟨m + 1, by omega, by omega⟩)

private lemma inner_trigLp_zero_trigLp (j : ℕ) :
    ⟪trigLp 0, trigLp j⟫_ℝ = if 0 = j then 1 else 0 := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  rcases nat_cases_trig j with rfl | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
  · simp only [↓reduceIte]
    rw [inner_trigLp_zero, intervalIntegral.integral_of_le (by linarith)]
    have hcongr : (fun s => trigLp 0 s) =ᵐ[volume.restrict (Set.Ioc (-Real.pi) Real.pi)]
        fun _ => 1 / Real.sqrt (2 * Real.pi) := by
      filter_upwards [trigLp_coeFn 0] with s hs
      rw [hs, trigFun_zero]
    rw [integral_congr_ae hcongr, integral_const, Measure.real, Measure.restrict_apply_univ,
      Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
    have hsq : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt h2pi.le
    calc (1 / Real.sqrt (2 * Real.pi)) * ((Real.pi - -Real.pi) * (1 / Real.sqrt (2 * Real.pi)))
        = (2 * Real.pi) / Real.sqrt (2 * Real.pi) ^ 2 := by ring
      _ = 1 := by rw [hsq, div_self h2pi.ne']
  · have hne : (0 : ℕ) ≠ 2 * k - 1 := by omega
    simp only [hne, ↓reduceIte]
    rw [real_inner_comm, inner_trigLp_zero]
    have hcongr : (fun s => trigLp (2 * k - 1) s) =ᵐ[volume.restrict (Set.Ioc (-Real.pi) Real.pi)]
        fun s => (1 / Real.sqrt Real.pi) * Real.cos ((k : ℝ) * s) := by
      filter_upwards [trigLp_coeFn (2 * k - 1)] with s hs
      rw [hs, trigFun_two_mul_sub_one hk, div_eq_inv_mul, one_div]
    rw [intervalIntegral.integral_of_le (by linarith), integral_congr_ae hcongr,
      integral_const_mul, ← intervalIntegral.integral_of_le (by linarith),
      integral_cos_nat_mul_pi (by omega)]
    ring
  · have hne : (0 : ℕ) ≠ 2 * k := by omega
    simp only [hne, ↓reduceIte]
    rw [real_inner_comm, inner_trigLp_zero]
    have hcongr : (fun s => trigLp (2 * k) s) =ᵐ[volume.restrict (Set.Ioc (-Real.pi) Real.pi)]
        fun s => (1 / Real.sqrt Real.pi) * Real.sin ((k : ℝ) * s) := by
      filter_upwards [trigLp_coeFn (2 * k)] with s hs
      rw [hs, trigFun_two_mul hk, div_eq_inv_mul, one_div]
    rw [intervalIntegral.integral_of_le (by linarith), integral_congr_ae hcongr,
      integral_const_mul, ← intervalIntegral.integral_of_le (by linarith), integral_sin_nat_mul_pi]
    ring

private lemma inner_trigLp_cos_trigLp {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    ⟪trigLp (2 * m - 1), trigLp j⟫_ℝ = if 2 * m - 1 = j then 1 else 0 := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  rcases nat_cases_trig j with rfl | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
  · have hne : 2 * m - 1 ≠ 0 := by omega
    rw [real_inner_comm, inner_trigLp_zero_trigLp]
    simp [hne, hne.symm]
  · rw [inner_trigLp_two_mul_sub_one _ hk]
    have hcongr :
        (fun s => Real.cos ((k : ℝ) * s) * trigLp (2 * m - 1) s)
          =ᵐ[volume.restrict (Set.Ioc (-Real.pi) Real.pi)]
          fun s => (1 / Real.sqrt Real.pi) * (Real.cos ((m : ℝ) * s) * Real.cos ((k : ℝ) * s)) := by
      filter_upwards [trigLp_coeFn (2 * m - 1)] with s hs
      rw [hs, trigFun_two_mul_sub_one hm]
      ring
    rw [intervalIntegral.integral_of_le (by linarith), integral_congr_ae hcongr,
      integral_const_mul, ← intervalIntegral.integral_of_le (by linarith)]
    by_cases hmk : m = k
    · subst hmk
      simp only [↓reduceIte]
      have hsq : ∀ s,
          Real.cos ((m : ℝ) * s) * Real.cos ((m : ℝ) * s) = Real.cos ((m : ℝ) * s) ^ 2 :=
        fun s => (sq _).symm
      simp_rw [hsq, integral_cos_sq_nat_mul_pi hm]
      have hpisq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt hpi.le
      calc (1 / Real.sqrt Real.pi) * ((1 / Real.sqrt Real.pi) * Real.pi)
          = Real.pi / Real.sqrt Real.pi ^ 2 := by ring
        _ = 1 := by rw [hpisq, div_self hpi.ne']
    · have hne : 2 * m - 1 ≠ 2 * k - 1 := by omega
      simp [hne, integral_cos_mul_cos_eq_zero hmk]
  · have hne : 2 * m - 1 ≠ 2 * k := by omega
    rw [ite_eq_right_iff.mpr (fun h => absurd h hne), inner_trigLp_two_mul _ hk]
    have hcongr :
        (fun s => Real.sin ((k : ℝ) * s) * trigLp (2 * m - 1) s)
          =ᵐ[volume.restrict (Set.Ioc (-Real.pi) Real.pi)]
          fun s => (1 / Real.sqrt Real.pi) * (Real.sin ((k : ℝ) * s) * Real.cos ((m : ℝ) * s)) := by
      filter_upwards [trigLp_coeFn (2 * m - 1)] with s hs
      rw [hs, trigFun_two_mul_sub_one hm]
      ring
    rw [intervalIntegral.integral_of_le (by linarith), integral_congr_ae hcongr,
      integral_const_mul, ← intervalIntegral.integral_of_le (by linarith),
      integral_sin_mul_cos_eq_zero]
    ring

private lemma inner_trigLp_sin_trigLp {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    ⟪trigLp (2 * m), trigLp j⟫_ℝ = if 2 * m = j then 1 else 0 := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  rcases nat_cases_trig j with rfl | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
  · have hne : 2 * m ≠ 0 := by omega
    rw [real_inner_comm, inner_trigLp_zero_trigLp]
    simp [hne, hne.symm]
  · have hne : 2 * m ≠ 2 * k - 1 := by omega
    rw [real_inner_comm, inner_trigLp_cos_trigLp hk]
    simp [hne, hne.symm]
  · rw [inner_trigLp_two_mul _ hk]
    have hcongr :
        (fun s => Real.sin ((k : ℝ) * s) * trigLp (2 * m) s)
          =ᵐ[volume.restrict (Set.Ioc (-Real.pi) Real.pi)]
          fun s => (1 / Real.sqrt Real.pi) * (Real.sin ((m : ℝ) * s) * Real.sin ((k : ℝ) * s)) := by
      filter_upwards [trigLp_coeFn (2 * m)] with s hs
      rw [hs, trigFun_two_mul hm]
      ring
    rw [intervalIntegral.integral_of_le (by linarith), integral_congr_ae hcongr,
      integral_const_mul, ← intervalIntegral.integral_of_le (by linarith)]
    by_cases hmk : m = k
    · subst hmk
      simp only [↓reduceIte]
      have hsq : ∀ s,
          Real.sin ((m : ℝ) * s) * Real.sin ((m : ℝ) * s) = Real.sin ((m : ℝ) * s) ^ 2 :=
        fun s => (sq _).symm
      simp_rw [hsq, integral_sin_sq_nat_mul_pi hm]
      have hpisq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt hpi.le
      calc (1 / Real.sqrt Real.pi) * ((1 / Real.sqrt Real.pi) * Real.pi)
          = Real.pi / Real.sqrt Real.pi ^ 2 := by ring
        _ = 1 := by rw [hpisq, div_self hpi.ne']
    · have hne : 2 * m ≠ 2 * k := by omega
      simp [hne, integral_sin_mul_sin_eq_zero hmk]

/-- **Subsection 6.1**: The trigonometric system `{e_n}` (`n : ℕ`) is orthonormal in
`Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))`. -/
theorem orthonormal_trigLp : Orthonormal ℝ trigLp := by
  rw [orthonormal_iff_ite]
  intro i j
  rcases nat_cases_trig i with rfl | ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
  · exact inner_trigLp_zero_trigLp j
  · exact inner_trigLp_cos_trigLp hm j
  · exact inner_trigLp_sin_trigLp hm j

/-- **Subsection 6.1**: Completeness of `{trigLp n}` in
`Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))`. -/
theorem orthogonal_span_trigLp_eq_bot :
    (Submodule.span ℝ (Set.range trigLp))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  rw [Submodule.mem_orthogonal] at hf
  have horth : ∀ n : ℕ, ⟪f, trigLp n⟫_ℝ = 0 := fun n => by
    rw [real_inner_comm]
    exact hf (trigLp n) (Submodule.subset_span ⟨n, rfl⟩)
  have hf_int : ∫ s in (-Real.pi)..Real.pi, f s = 0 := by
    have h1 := inner_trigLp_zero f
    rw [horth 0] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left (by positivity)
  have hf_cos : ∀ m : ℕ, 1 ≤ m → ∫ s in (-Real.pi)..Real.pi, Real.cos ((m : ℝ) * s) * f s = 0 := by
    intro m hm
    have h1 := inner_trigLp_two_mul_sub_one f hm
    rw [horth (2 * m - 1)] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left (by positivity)
  have hf_sin : ∀ m : ℕ, 1 ≤ m → ∫ s in (-Real.pi)..Real.pi, Real.sin ((m : ℝ) * s) * f s = 0 := by
    intro m hm
    have h1 := inner_trigLp_two_mul f hm
    rw [horth (2 * m)] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left (by positivity)
  let fC : ℝ → ℂ := fun s => Complex.ofRealCLM (f s)
  have hfC_mem : MemLp fC 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) :=
    Complex.ofRealCLM.comp_memLp' (Lp.memLp f)
  have h2pi_eq : -Real.pi + 2 * Real.pi = Real.pi := by ring
  have hfC_mem' : MemLp fC 2 (volume.restrict (Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi))) := by
    rwa [h2pi_eq]
  have h2pi_fact : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let F_fun : AddCircle (2 * Real.pi) → ℂ := AddCircle.liftIoc (2 * Real.pi) (-Real.pi) fC
  have hF_mem : MemLp F_fun 2 (@AddCircle.haarAddCircle (2 * Real.pi) h2pi_fact) :=
    MeasureTheory.memLp_haarAddCircle_iff.mpr hfC_mem'.memLp_liftIoc
  let F : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) h2pi_fact) := hF_mem.toLp F_fun
  have hcoeff_zero : ∀ k : ℤ, fourierCoeff F k = 0 := by
    intro k
    rw [fourierCoeff_congr_ae (MemLp.coeFn_toLp hF_mem),
      fourierCoeff_liftIoc_eq, fourierCoeffOn_eq_integral]
    simp only [h2pi_eq, sub_neg_eq_add]
    have hint0 :
        ∫ x in (-Real.pi)..Real.pi,
          fourier (T := -Real.pi + 2 * Real.pi - -Real.pi) (-k)
            (x : AddCircle (-Real.pi + 2 * Real.pi - -Real.pi)) • fC x = 0 := by
      have h_integrand :
          (fun x : ℝ => fourier (T := -Real.pi + 2 * Real.pi - -Real.pi) (-k)
            (x : AddCircle (-Real.pi + 2 * Real.pi - -Real.pi)) • fC x) =
            fun x : ℝ =>
              Complex.ofRealCLM (Real.cos ((k : ℝ) * x) * f x) -
                Complex.I * Complex.ofRealCLM (Real.sin ((k : ℝ) * x) * f x) := by
        ext x
        rw [smul_eq_mul, fourier_coe_apply]
        have harg : 2 * (Real.pi : ℂ) * Complex.I * ((-k : ℤ) : ℂ) * (x : ℂ) /
            ((-Real.pi + 2 * Real.pi - -Real.pi : ℝ) : ℂ) = (-((k : ℝ) * x) : ℝ) * Complex.I := by
          have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
          push_cast
          field_simp [hpi_ne]
          ring
        rw [harg, Complex.exp_mul_I]
        push_cast
        rw [Complex.cos_neg, Complex.sin_neg]
        simp only [fC, Complex.ofRealCLM_apply, Complex.ofReal_cos, Complex.ofReal_sin,
          Complex.ofReal_mul, Complex.ofReal_intCast]
        ring
      rw [h_integrand]
      have hint_cos_I : IntervalIntegrable (fun x : ℝ => Real.cos ((k : ℝ) * x) * f x) volume
          (-Real.pi) Real.pi := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos])]
        exact (((Lp.memLp f).integrable one_le_two).bdd_mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun x => Real.abs_cos_le_one _))
      have hint_sin_I : IntervalIntegrable (fun x : ℝ => Real.sin ((k : ℝ) * x) * f x) volume
          (-Real.pi) Real.pi := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos])]
        exact (((Lp.memLp f).integrable one_le_two).bdd_mul
          (Real.continuous_sin.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun x => Real.abs_sin_le_one _))
      have hint_cos_C :
          IntervalIntegrable (fun x : ℝ => Complex.ofRealCLM (Real.cos ((k : ℝ) * x) * f x))
            volume (-Real.pi) Real.pi := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le
          (by linarith [Real.pi_pos])] at hint_cos_I ⊢
        exact Complex.ofRealCLM.integrable_comp hint_cos_I
      have hint_sin_C :
          IntervalIntegrable (fun x : ℝ => Complex.ofRealCLM (Real.sin ((k : ℝ) * x) * f x))
            volume (-Real.pi) Real.pi := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le
          (by linarith [Real.pi_pos])] at hint_sin_I ⊢
        exact Complex.ofRealCLM.integrable_comp hint_sin_I
      rw [intervalIntegral.integral_sub hint_cos_C (hint_sin_C.const_mul Complex.I),
        intervalIntegral.integral_const_mul,
        Complex.ofRealCLM.intervalIntegral_comp_comm hint_cos_I,
        Complex.ofRealCLM.intervalIntegral_comp_comm hint_sin_I]
      have hcos_k : ∫ x in (-Real.pi)..Real.pi, Real.cos ((k : ℝ) * x) * f x = 0 := by
        rcases lt_trichotomy k 0 with hlt | rfl | hgt
        · set m := k.natAbs
          have hm : 1 ≤ m := Int.natAbs_pos.2 (ne_of_lt hlt)
          have hkm : (k : ℝ) = -(m : ℝ) := by
            have : k = -(m : ℤ) :=
              neg_eq_iff_eq_neg.mp (Int.ofNat_natAbs_of_nonpos (le_of_lt hlt)).symm
            exact_mod_cast this
          simp_rw [hkm, neg_mul, Real.cos_neg]
          exact hf_cos m hm
        · simp [hf_int]
        · set m := k.natAbs
          have hm : 1 ≤ m := Int.natAbs_pos.2 (ne_of_gt hgt)
          have hkm : (k : ℝ) = (m : ℝ) := by
            have : k = (m : ℤ) := (Int.natAbs_of_nonneg (le_of_lt hgt)).symm
            exact_mod_cast this
          simp_rw [hkm]
          exact hf_cos m hm
      have hsin_k : ∫ x in (-Real.pi)..Real.pi, Real.sin ((k : ℝ) * x) * f x = 0 := by
        rcases lt_trichotomy k 0 with hlt | rfl | hgt
        · set m := k.natAbs
          have hm : 1 ≤ m := Int.natAbs_pos.2 (ne_of_lt hlt)
          have hkm : (k : ℝ) = -(m : ℝ) := by
            have : k = -(m : ℤ) :=
              neg_eq_iff_eq_neg.mp (Int.ofNat_natAbs_of_nonpos (le_of_lt hlt)).symm
            exact_mod_cast this
          simp_rw [hkm, neg_mul, Real.sin_neg, neg_mul]
          rw [intervalIntegral.integral_neg, hf_sin m hm, neg_zero]
        · simp
        · set m := k.natAbs
          have hm : 1 ≤ m := Int.natAbs_pos.2 (ne_of_gt hgt)
          have hkm : (k : ℝ) = (m : ℝ) := by
            have : k = (m : ℤ) := (Int.natAbs_of_nonneg (le_of_lt hgt)).symm
            exact_mod_cast this
          simp_rw [hkm]
          exact hf_sin m hm
      rw [hcos_k, hsin_k]
      simp
    have hsmul : (1 / (Real.pi + Real.pi)) • ∫ s in (-Real.pi)..Real.pi,
        fourier (T := -Real.pi + 2 * Real.pi - -Real.pi) (-k)
          (s : AddCircle (-Real.pi + 2 * Real.pi - -Real.pi)) • fC s =
        (1 / (Real.pi + Real.pi)) • (0 : ℂ) :=
      congrArg ((1 / (Real.pi + Real.pi)) • ·) hint0
    rwa [smul_zero] at hsmul
  have hF_sq : ∫ t : AddCircle (2 * Real.pi), ‖F t‖ ^ 2 ∂AddCircle.haarAddCircle = 0 := by
    have hsum0 : HasSum (fun k : ℤ => ‖fourierCoeff F k‖ ^ 2) 0 := by
      convert hasSum_zero (α := ℝ) (β := ℤ) using 2 with k
      rw [hcoeff_zero k, norm_zero, sq, zero_mul]
    exact (hasSum_sq_fourierCoeff F).unique hsum0
  have hF_congr : (fun t : AddCircle (2 * Real.pi) => ‖F t‖ ^ 2) =ᵐ[AddCircle.haarAddCircle]
      fun t => AddCircle.liftIoc (2 * Real.pi) (-Real.pi) (fun s => ‖fC s‖ ^ 2) t := by
    filter_upwards [MemLp.coeFn_toLp hF_mem] with t ht
    rw [ht]
    rfl
  rw [integral_congr_ae hF_congr, AddCircle.integral_haarAddCircle, smul_eq_mul] at hF_sq
  have hF_int0 : ∫ t : AddCircle (2 * Real.pi),
      AddCircle.liftIoc (2 * Real.pi) (-Real.pi) (fun s => ‖fC s‖ ^ 2) t = 0 :=
    (mul_eq_zero.mp hF_sq).resolve_left (inv_ne_zero (by positivity))
  rw [AddCircle.integral_liftIoc_eq_intervalIntegral, h2pi_eq,
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos])] at hF_int0
  have hf_norm_sq : ‖f‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine Eq.trans ?_ hF_int0
    refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    dsimp only
    rw [real_inner_self_eq_norm_sq]
    simp [fC]
  exact norm_eq_zero.1 (sq_eq_zero_iff.1 hf_norm_sq)

/-- **Subsection 6.1 (`(6.1)`, `(6.3)`)**: The real trigonometric orthonormal Hilbert basis
`trigHilbertBasis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi)))`. -/
@[expose] noncomputable def trigHilbertBasis :
    HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_trigLp orthogonal_span_trigLp_eq_bot

@[simp]
theorem trigHilbertBasis_apply (n : ℕ) : trigHilbertBasis n = trigLp n :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot orthonormal_trigLp orthogonal_span_trigLp_eq_bot) n

/-- **Subsection 6.1 (`(6.2)`)**: `L^2` Fourier expansion `f = ∑'_{n : ℕ} ⟪f, trigLp n⟫ • trigLp n`.
-/
theorem hasSum_trigHilbertBasis (f : Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) :
    HasSum (fun n : ℕ => ⟪f, trigLp n⟫_ℝ • trigLp n) f := by
  convert trigHilbertBasis.hasSum_repr f using 2 with n
  rw [trigHilbertBasis.repr_apply_apply, trigHilbertBasis_apply, real_inner_comm]

private lemma sum_range_two_mul_add_one {E : Type*} [AddCommMonoid E] (u : ℕ → E) (N : ℕ) :
    ∑ k ∈ Finset.range (2 * N + 1), u k =
      u 0 + ∑ m ∈ Finset.Icc 1 N, (u (2 * m - 1) + u (2 * m)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
    have h1 : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
    have h2 : 2 * (n + 1) = 2 * n + 2 := by omega
    rw [h1, h2]
    abel

/-- **Subsection 6.1 (`(6.2)`)**: Grouped symmetric partial sums of the trigonometric Fourier
series converge to `f` in `Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))`. -/
theorem tendsto_trig_partialSum (f : Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) :
    Tendsto (fun N : ℕ =>
      ((1 / Real.sqrt (2 * Real.pi)) * ∫ s in (-Real.pi)..Real.pi, f s) • trigLp 0 +
      ∑ m ∈ Finset.Icc 1 N,
        (((1 / Real.sqrt Real.pi) *
              ∫ s in (-Real.pi)..Real.pi, Real.cos ((m : ℝ) * s) * f s) •
            trigLp (2 * m - 1) +
          ((1 / Real.sqrt Real.pi) *
              ∫ s in (-Real.pi)..Real.pi, Real.sin ((m : ℝ) * s) * f s) •
            trigLp (2 * m)))
      atTop (nhds f) := by
  have ht := (hasSum_trigHilbertBasis f).tendsto_sum_nat
  have hcomp : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range (2 * N + 1),
      ⟪f, trigLp k⟫_ℝ • trigLp k) atTop (nhds f) :=
    ht.comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩)
  refine hcomp.congr fun N => ?_
  rw [sum_range_two_mul_add_one _ N, inner_trigLp_zero f]
  congr 1
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  rw [inner_trigLp_two_mul_sub_one f hm1, inner_trigLp_two_mul f hm1]

/-- **Subsection 6.1 (`(6.2)` Parseval identity)**:
`‖f‖^2 = (1 / (2π)) (∫ f)^2 + (1 / π) ∑_{m ≥ 1} (∫ cos(m s) f(s))^2 +`
`(1 / π) ∑_{m ≥ 1} (∫ sin(m s) f(s))^2`. -/
theorem norm_sq_l2_trig_eq_tsum (f : Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) :
    ‖f‖ ^ 2 =
      (1 / (2 * Real.pi)) * (∫ s in (-Real.pi)..Real.pi, f s) ^ 2 +
        (1 / Real.pi) *
          ∑' m : ℕ, (∫ s in (-Real.pi)..Real.pi, Real.cos (((m + 1 : ℕ) : ℝ) * s) * f s) ^ 2 +
        (1 / Real.pi) *
          ∑' m : ℕ, (∫ s in (-Real.pi)..Real.pi, Real.sin (((m + 1 : ℕ) : ℝ) * s) * f s) ^ 2 := by
  have hsum_all : Summable (fun n : ℕ => ⟪f, trigLp n⟫_ℝ ^ 2) := by
    simpa [trigHilbertBasis_apply, real_inner_comm, sq] using
      trigHilbertBasis.summable_inner_mul_inner f f
  have hsum_tail : Summable (fun n : ℕ => ⟪f, trigLp (n + 1)⟫_ℝ ^ 2) :=
    (summable_nat_add_iff 1).mpr hsum_all
  have hsum_even : Summable (fun m : ℕ => ⟪f, trigLp (2 * m + 1)⟫_ℝ ^ 2) :=
    hsum_tail.comp_injective fun a b hab => by omega
  have hsum_odd : Summable (fun m : ℕ => ⟪f, trigLp (2 * m + 2)⟫_ℝ ^ 2) :=
    hsum_tail.comp_injective fun a b hab => by omega
  have hparseval := norm_sq_eq_tsum_inner_basis trigHilbertBasis f
  simp_rw [trigHilbertBasis_apply] at hparseval
  rw [hparseval, hsum_all.tsum_eq_zero_add,
    ← tsum_even_add_odd hsum_even hsum_odd, ← add_assoc]
  have h0 : ⟪f, trigLp 0⟫_ℝ ^ 2 =
      (1 / (2 * Real.pi)) * (∫ s in (-Real.pi)..Real.pi, f s) ^ 2 := by
    rw [inner_trigLp_zero f, mul_pow, div_pow, one_pow, Real.sq_sqrt (by positivity)]
  have hcos_term :
      (∑' m : ℕ, ⟪f, trigLp (2 * m + 1)⟫_ℝ ^ 2) =
        (1 / Real.pi) *
          ∑' m : ℕ, (∫ s in (-Real.pi)..Real.pi, Real.cos (((m + 1 : ℕ) : ℝ) * s) * f s) ^ 2 := by
    rw [← tsum_mul_left]
    refine tsum_congr fun m => ?_
    have heq : 2 * m + 1 = 2 * (m + 1) - 1 := by omega
    rw [heq, inner_trigLp_two_mul_sub_one f (by omega : 1 ≤ m + 1), mul_pow, div_pow, one_pow,
      Real.sq_sqrt Real.pi_pos.le]
  have hsin_term :
      (∑' m : ℕ, ⟪f, trigLp (2 * m + 2)⟫_ℝ ^ 2) =
        (1 / Real.pi) *
          ∑' m : ℕ, (∫ s in (-Real.pi)..Real.pi, Real.sin (((m + 1 : ℕ) : ℝ) * s) * f s) ^ 2 := by
    rw [← tsum_mul_left]
    refine tsum_congr fun m => ?_
    have heq : 2 * m + 2 = 2 * (m + 1) := by omega
    rw [heq, inner_trigLp_two_mul f (by omega : 1 ≤ m + 1), mul_pow, div_pow, one_pow,
      Real.sq_sqrt Real.pi_pos.le]
  rw [h0, hcos_term, hsin_term]

/-! ### Proposition 6.1: Directional Differentiability of `P_B` on `L^2([-\pi, \pi])` -/

/-- **Proposition 6.1(i)(a)**: For `‖f‖ < 1` and `g ≠ 0`, `P'_B(f)(g) = g`. -/
theorem proposition_6_1_i_a {f g : Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))}
    (hf : ‖f‖ < 1) (_hg : g ≠ 0) :
    HasGateauxDirDerivAt
      (metricProj (Metric.closedBall (0 : Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) 1)
        (Metric.nonempty_closedBall.mpr zero_le_one)
        Metric.isClosed_closedBall
        (convex_closedBall (0 : Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) 1))
      f g g :=
  hasGateauxDirDerivAt_metricProj_unitBall_of_mem_ball _ _ _
    (by simpa [Metric.mem_ball] using hf)

/-- **Proposition 6.1(i)(b)**: For `0 < ‖f‖ < 1`, `P'_B(f)(f) = f`. -/
theorem proposition_6_1_i_b {f : Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))}
    (hf : ‖f‖ < 1) (hf0 : f ≠ 0) :
    HasGateauxDirDerivAt
      (metricProj (Metric.closedBall (0 : Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) 1)
        (Metric.nonempty_closedBall.mpr zero_le_one)
        Metric.isClosed_closedBall
        (convex_closedBall (0 : Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) 1))
      f f f :=
  proposition_6_1_i_a hf hf0

/-- **Proposition 6.1(ii)(a)**: For `1 < ‖f‖` and `g ≠ 0`,
`P'_B(f)(g) = (1 / ‖f‖^3) • (‖f‖^2 • g - (∑'_{n : ℕ} ⟪f, e_n⟫ ⟪g, e_n⟫) • f)`. -/
theorem proposition_6_1_ii_a {f g : Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))}
    (hf : 1 < ‖f‖) (_hg : g ≠ 0) :
    HasGateauxDirDerivAt
      (metricProj (Metric.closedBall (0 : Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) 1)
        (Metric.nonempty_closedBall.mpr zero_le_one)
        Metric.isClosed_closedBall
        (convex_closedBall (0 : Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) 1)) f g
      ((1 / ‖f‖ ^ 3) •
        (‖f‖ ^ 2 • g - (∑' n : ℕ, ⟪f, trigLp n⟫_ℝ * ⟪g, trigLp n⟫_ℝ) • f)) := by
  have h1 : 1 < ∑' n : ℕ, ⟪f, trigHilbertBasis n⟫_ℝ ^ 2 := by
    rw [← norm_sq_eq_tsum_inner_basis trigHilbertBasis f]
    nlinarith [norm_nonneg f]
  simpa [trigHilbertBasis_apply] using
    hasGateauxDirDerivAt_metricProj_unitBall_of_one_lt_tsum trigHilbertBasis _ _ _ h1 (v := g)

/-- **Proposition 6.1(ii)(b)**: For `1 < ‖f‖`, `g ≠ 0`, and `∑'_{n : ℕ} ⟪f, e_n⟫ ⟪g, e_n⟫ = 0`,
`P'_B(f)(g) = (1 / ‖f‖) • g`. -/
theorem proposition_6_1_ii_b {f g : Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))}
    (hf : 1 < ‖f‖) (_hg : g ≠ 0) (horth : ∑' n : ℕ, ⟪f, trigLp n⟫_ℝ * ⟪g, trigLp n⟫_ℝ = 0) :
    HasGateauxDirDerivAt
      (metricProj (Metric.closedBall (0 : Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) 1)
        (Metric.nonempty_closedBall.mpr zero_le_one)
        Metric.isClosed_closedBall
        (convex_closedBall (0 : Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) 1))
      f g ((1 / ‖f‖) • g) := by
  have h1 : 1 < ∑' n : ℕ, ⟪f, trigHilbertBasis n⟫_ℝ ^ 2 := by
    rw [← norm_sq_eq_tsum_inner_basis trigHilbertBasis f]
    nlinarith [norm_nonneg f]
  simpa [trigHilbertBasis_apply] using
    hasGateauxDirDerivAt_metricProj_unitBall_of_one_lt_tsum_of_tsum_eq_zero trigHilbertBasis
      _ _ _ h1 (by simpa [trigHilbertBasis_apply] using horth)

/-- **Proposition 6.1(ii)(c)** (repairing `P'_C` to `P'_B`): For `1 < ‖f‖`, `P'_B(f)(f) = 0`. -/
theorem proposition_6_1_ii_c {f : Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))}
    (hf : 1 < ‖f‖) :
    HasGateauxDirDerivAt
      (metricProj (Metric.closedBall (0 : Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) 1)
        (Metric.nonempty_closedBall.mpr zero_le_one)
        Metric.isClosed_closedBall
        (convex_closedBall (0 : Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) 1))
      f f 0 :=
  hasGateauxDirDerivAt_metricProj_unitBall_self_of_notMem _ _ _
    (by simpa [Metric.mem_closedBall] using hf)

/-- **Proposition 6.1(iii)(a)**: For `‖f‖ = 1` and `g ∈ f^↑`,
`P'_B(f)(g) = g - (∑'_{n : ℕ} ⟪f, e_n⟫ ⟪g, e_n⟫) • f`. -/
theorem proposition_6_1_iii_a {f g : Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))}
    (hf : ‖f‖ = 1) (hg : g ∈ outwardDirs 0 1 f) :
    HasGateauxDirDerivAt
      (metricProj (Metric.closedBall (0 : Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) 1)
        (Metric.nonempty_closedBall.mpr zero_le_one)
        Metric.isClosed_closedBall
        (convex_closedBall (0 : Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) 1)) f g
      (g - (∑' n : ℕ, ⟪f, trigLp n⟫_ℝ * ⟪g, trigLp n⟫_ℝ) • f) := by
  have h1 : ∑' n : ℕ, ⟪f, trigHilbertBasis n⟫_ℝ ^ 2 = 1 := by
    rw [← norm_sq_eq_tsum_inner_basis trigHilbertBasis f, hf, one_pow]
  simpa [trigHilbertBasis_apply] using
    hasGateauxDirDerivAt_metricProj_unitBall_of_tsum_eq_one_of_outwardDirs trigHilbertBasis
      _ _ _ h1 hg

/-- **Proposition 6.1(iii)(b)**: For `‖f‖ = 1`, `g ∈ f^↑`, and
`∑'_{n : ℕ} ⟪f, e_n⟫ ⟪g, e_n⟫ = 0`, `P'_B(f)(g) = g`. -/
theorem proposition_6_1_iii_b {f g : Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))}
    (hf : ‖f‖ = 1) (hg : g ∈ outwardDirs 0 1 f)
    (horth : ∑' n : ℕ, ⟪f, trigLp n⟫_ℝ * ⟪g, trigLp n⟫_ℝ = 0) :
    HasGateauxDirDerivAt
      (metricProj (Metric.closedBall (0 : Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) 1)
        (Metric.nonempty_closedBall.mpr zero_le_one)
        Metric.isClosed_closedBall
        (convex_closedBall (0 : Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) 1))
      f g g := by
  have h1 : ∑' n : ℕ, ⟪f, trigHilbertBasis n⟫_ℝ ^ 2 = 1 := by
    rw [← norm_sq_eq_tsum_inner_basis trigHilbertBasis f, hf, one_pow]
  simpa [trigHilbertBasis_apply] using
    hasGateauxDirDerivAt_metricProj_unitBall_of_tsum_eq_one_of_outwardDirs_of_tsum_eq_zero
      trigHilbertBasis _ _ _ h1 hg (by simpa [trigHilbertBasis_apply] using horth)

/-- **Proposition 6.1(iii)(c)**: For `‖f‖ = 1` and `g ∈ f^↓`, `P'_B(f)(g) = g`. -/
theorem proposition_6_1_iii_c {f g : Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))}
    (hf : ‖f‖ = 1) (hg : g ∈ inwardDirs 0 1 f) :
    HasGateauxDirDerivAt
      (metricProj (Metric.closedBall (0 : Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) 1)
        (Metric.nonempty_closedBall.mpr zero_le_one)
        Metric.isClosed_closedBall
        (convex_closedBall (0 : Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) 1))
      f g g :=
  hasGateauxDirDerivAt_metricProj_unitBall_of_inwardDirs _ _ _
    (by simpa [Metric.mem_sphere] using hf) hg

/-- **Proposition 6.1**: `P_B` is Gateaux directionally differentiable everywhere on
`Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))`. -/
theorem proposition_6_1_diffOn :
    IsGateauxDirDifferentiableOn
      (metricProj (Metric.closedBall (0 : Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) 1)
        (Metric.nonempty_closedBall.mpr zero_le_one)
        Metric.isClosed_closedBall
        (convex_closedBall (0 : Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) 1))
      Set.univ :=
  isGateauxDirDifferentiableOn_metricProj_unitBall _ _ _

end TrigonometricBasis

end Papers.arxiv_2310_16254
