module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helen W.J. Zhang, Ying Zhong, "Asymptotics
   for k-crank of k-colored partitions", arXiv:2304.06316, https://arxiv.org/abs/2304.06316,
   DOI: https://doi.org/10.1016/j.jmaa.2025.129447. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2304_06316.BesselLaplace

import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Contour.Primitive

/-!
# Circle-Method Chord Bessel Integrals and Explicit Small-Arc Error Bounds

This module defines the Hardy--Ramanujan--Rademacher circle-method chord Bessel integral
`Papers.«arxiv-2304.06316».chordBesselIntegral`, its leading modified-Bessel main term
`Papers.«arxiv-2304.06316».mainBesselTerm`, and proves the explicit small-arc contour-deformation
remainder bound `Papers.«arxiv-2304.06316».norm_chordBesselError_le` for $k$-colored partition
$k$-cranks (`main.tex`, `arXiv:2304.06316v1`) under standard Lean
axioms. It re-exports `Papers.«arxiv-2304.06316».BesselLaplace`.

## Main declarations

- `Papers.«arxiv-2304.06316».chordBesselIntegral`,
  `Papers.«arxiv-2304.06316».chordBesselIntegral_def`
- `Papers.«arxiv-2304.06316».mainBesselTerm`, `Papers.«arxiv-2304.06316».mainBesselTerm_def`
- `Papers.«arxiv-2304.06316».chordBesselError`, `Papers.«arxiv-2304.06316».chordBesselError_def`
- `Papers.«arxiv-2304.06316».norm_chordBesselError_le`,
  `Papers.«arxiv-2304.06316».norm_chordBesselError_le_rpow_quarter`

## Source correspondence

- `main.tex` (`arXiv:2304.06316v1`):
  - `\label{hatS11-1}`, `\label{b-error-3}`:
    `Papers.«arxiv-2304.06316».chordBesselIntegral`,
    `Papers.«arxiv-2304.06316».mainBesselTerm`,
    `Papers.«arxiv-2304.06316».chordBesselError`,
    `Papers.«arxiv-2304.06316».norm_chordBesselError_le`,
    `Papers.«arxiv-2304.06316».norm_chordBesselError_le_rpow_quarter`.

-/

public section

namespace Papers.arxiv_2304_06316

open Complex Filter MeasureTheory Set
open scoped BigOperators Nat Real Topology

/-! ### Circle-Method Chord Integral $I_{p, t}$ and Explicit Small-Arc Error Bound -/

private lemma one_add_mul_I_ne_zero (u : ℝ) :
    (1 : ℂ) + (u : ℂ) * Complex.I ≠ 0 :=
  Complex.slitPlane_ne_zero (Complex.mem_slitPlane_iff.mpr (Or.inl (by simp)))

private lemma integrable_one_add_sq_rpow_neg {s : ℝ} (hs : 0 < s) :
    Integrable (fun u : ℝ ↦ (1 + u ^ 2) ^ (-(s + 1) / 2)) := by
  have hcont : Continuous (fun u : ℝ ↦ (1 + u ^ 2) ^ (-(s + 1) / 2)) :=
    Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity)
  have hIoi : IntegrableOn (fun u : ℝ ↦ (1 + u ^ 2) ^ (-(s + 1) / 2)) (Ioi 1) := by
    refine (integrableOn_Ioi_rpow_of_lt (a := -(s + 1)) (by linarith) zero_lt_one).mono'
      hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 1 < u)
    have hu0 : 0 < u := zero_lt_one.trans hu
    rw [Real.norm_of_nonneg (by positivity)]
    calc (1 + u ^ 2) ^ (-(s + 1) / 2)
        ≤ (u ^ 2) ^ (-(s + 1) / 2) :=
          Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hu0) (by linarith) (by linarith)
      _ = u ^ (-(s + 1)) := by
          rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu0.le]
          congr 1; ring
  have hIio : IntegrableOn (fun u : ℝ ↦ (1 + u ^ 2) ^ (-(s + 1) / 2)) (Iio (-1)) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ), ← Homeomorph.coe_neg,
      (Homeomorph.neg ℝ).measurableEmbedding.integrableOn_map_iff]
    have hpre : (Homeomorph.neg ℝ) ⁻¹' Iio (-1 : ℝ) = Ioi 1 := by
      ext u; simp only [mem_preimage, Homeomorph.coe_neg, mem_Iio, mem_Ioi]
      constructor <;> intro h <;> linarith
    rw [Homeomorph.coe_neg, show Neg.neg ⁻¹' Iio (-1 : ℝ) = Ioi 1 from hpre]
    exact hIoi.congr_fun (fun u _ ↦ by simp [Function.comp_apply]) measurableSet_Ioi
  rw [← integrableOn_univ]
  have hunion : (univ : Set ℝ) = Iio (-1) ∪ Icc (-1) 1 ∪ Ioi 1 := by
    ext u
    simp only [mem_univ, mem_union, mem_Iio, mem_Icc, mem_Ioi, true_iff]
    rcases lt_or_ge u (-1) with h1 | h1
    · exact Or.inl (Or.inl h1)
    · rcases le_or_gt u 1 with h2 | h2
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr h2
  rw [hunion]
  exact (hIio.union hcont.integrableOn_Icc).union hIoi

/-- Circle-method chord integral
$I_{p, t} := \int_{-1/(pN)}^{1/(pN)} z^{k/2 - 1}
\exp\left(\frac{2\pi}{p}\left(z(n - k/24) + \frac{t}{z}\right)\right) d\Phi$
with $z = \frac{p}{n} - i p \Phi$. -/
noncomputable def chordBesselIntegral (k p n N : ℕ) (t : ℝ) : ℂ :=
  ∫ Φ in (-(1 / ((p : ℝ) * (N : ℝ))))..(1 / ((p : ℝ) * (N : ℝ))),
    (((p : ℂ) / (n : ℂ) - Complex.I * (p : ℂ) * (Φ : ℂ)) ^ ((k : ℂ) / 2 - 1)) *
      Complex.exp (2 * Real.pi / (p : ℂ) *
        (((p : ℂ) / (n : ℂ) - Complex.I * (p : ℂ) * (Φ : ℂ)) * ((n : ℂ) - (k : ℂ) / 24) +
          (t : ℂ) / ((p : ℂ) / (n : ℂ) - Complex.I * (p : ℂ) * (Φ : ℂ))))

/-- Definitional unfolding of `chordBesselIntegral`. -/
theorem chordBesselIntegral_def (k p n N : ℕ) (t : ℝ) :
    chordBesselIntegral k p n N t =
      ∫ Φ in (-(1 / ((p : ℝ) * (N : ℝ))))..(1 / ((p : ℝ) * (N : ℝ))),
        (((p : ℂ) / (n : ℂ) - Complex.I * (p : ℂ) * (Φ : ℂ)) ^ ((k : ℂ) / 2 - 1)) *
          Complex.exp (2 * Real.pi / (p : ℂ) *
            (((p : ℂ) / (n : ℂ) - Complex.I * (p : ℂ) * (Φ : ℂ)) * ((n : ℂ) - (k : ℂ) / 24) +
              (t : ℂ) / ((p : ℂ) / (n : ℂ) - Complex.I * (p : ℂ) * (Φ : ℂ)))) := by rfl

/-- Leading modified-Bessel main term
$\frac{2\pi}{p}\left(\frac{24 t}{24 n - k}\right)^{k/4}
I_{k/2}\left(\frac{\pi}{p}\sqrt{\frac{2 t (24 n - k)}{3}}\right)$ of `chordBesselIntegral`. -/
noncomputable def mainBesselTerm (k p n : ℕ) (t : ℝ) : ℂ :=
  ((2 * Real.pi / (p : ℝ) * (24 * t / (24 * (n : ℝ) - (k : ℝ))) ^ ((k : ℝ) / 4) *
    Real.besselI ((k : ℝ) / 2)
      (Real.pi / (p : ℝ) * Real.sqrt (2 * t * (24 * (n : ℝ) - (k : ℝ)) / 3)) : ℝ) : ℂ)

/-- Definitional unfolding of `mainBesselTerm`. -/
theorem mainBesselTerm_def (k p n : ℕ) (t : ℝ) :
    mainBesselTerm k p n t =
      ((2 * Real.pi / (p : ℝ) * (24 * t / (24 * (n : ℝ) - (k : ℝ))) ^ ((k : ℝ) / 4) *
        Real.besselI ((k : ℝ) / 2)
          (Real.pi / (p : ℝ) * Real.sqrt (2 * t * (24 * (n : ℝ) - (k : ℝ)) / 3)) : ℝ) : ℂ) := by rfl

/-- Remainder `chordBesselIntegral k p n N t - mainBesselTerm k p n t` from replacing the chord by
the full Hankel--Laplace contour. -/
noncomputable def chordBesselError (k p n N : ℕ) (t : ℝ) : ℂ :=
  chordBesselIntegral k p n N t - mainBesselTerm k p n t

/-- Definitional unfolding of `chordBesselError`. -/
theorem chordBesselError_def (k p n N : ℕ) (t : ℝ) :
    chordBesselError k p n N t = chordBesselIntegral k p n N t - mainBesselTerm k p n t := by rfl

private lemma ofReal_pos_mul_cpow {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ≠ 0) (s : ℂ) :
    ((r : ℂ) * z) ^ s = (r : ℂ) ^ s * z ^ s := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hrC hz), Complex.log_ofReal_mul hr hz,
    add_mul, Complex.exp_add, ← Complex.cpow_def_of_ne_zero hz, Complex.cpow_def_of_ne_zero hrC]
  congr 2
  rw [Complex.ofReal_log hr.le]

private lemma inv_re_pos_of_re_pos {z : ℂ} (hz : 0 < z.re) : 0 < (z⁻¹).re := by
  rw [Complex.inv_re]
  exact div_pos hz (Complex.normSq_pos.mpr (by rintro rfl; simp at hz))

private lemma chord_eq_vertical_segment {k p n N : ℕ} (hp1 : 1 ≤ p) (hn1 : 1 ≤ n) (hN1 : 1 ≤ N)
    (t : ℝ) :
    let d : ℝ := ((p : ℝ) / (n : ℝ)) ^ 2 + (1 / (N : ℝ)) ^ 2
    let γ : ℝ := ((p : ℝ) / (n : ℝ)) / d
    let V₀ : ℝ := (1 / (N : ℝ)) / d
    let c₁ : ℝ := 2 * Real.pi / (p : ℝ) * ((n : ℝ) - (k : ℝ) / 24)
    let c₂ : ℝ := 2 * Real.pi * t / (p : ℝ)
    let F : ℂ → ℂ := fun w ↦
      Complex.exp ((c₂ : ℂ) * w + (c₁ : ℂ) / w) * w ^ (-((k : ℂ) / 2 + 1))
    chordBesselIntegral k p n N t =
      (1 / (p : ℂ)) * ∫ v in (-V₀)..V₀, F ((γ : ℂ) + (v : ℂ) * Complex.I) := by
  intro d γ V₀ c₁ c₂ F
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hd_pos : 0 < d := by dsimp [d]; positivity
  have hγ_pos : 0 < γ := div_pos (div_pos hp hn) hd_pos
  have hpC : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  -- Step 1: Substitute Φ ↦ -Φ and y = p * Φ in `chordBesselIntegral`
  have hneg := intervalIntegral.integral_comp_neg
    (a := -(1 / ((p : ℝ) * (N : ℝ)))) (b := 1 / ((p : ℝ) * (N : ℝ)))
    (fun Φ : ℝ ↦
      (((p : ℂ) / (n : ℂ) + Complex.I * (p : ℂ) * (Φ : ℂ)) ^ ((k : ℂ) / 2 - 1)) *
        Complex.exp (2 * Real.pi / (p : ℂ) *
          (((p : ℂ) / (n : ℂ) + Complex.I * (p : ℂ) * (Φ : ℂ)) * ((n : ℂ) - (k : ℂ) / 24) +
            (t : ℂ) / ((p : ℂ) / (n : ℂ) + Complex.I * (p : ℂ) * (Φ : ℂ)))))
  rw [neg_neg] at hneg
  have hchord1 : chordBesselIntegral k p n N t =
      ∫ Φ in (-(1 / ((p : ℝ) * (N : ℝ))))..(1 / ((p : ℝ) * (N : ℝ))),
        (((p : ℂ) / (n : ℂ) + Complex.I * (p : ℂ) * (Φ : ℂ)) ^ ((k : ℂ) / 2 - 1)) *
          Complex.exp (2 * Real.pi / (p : ℂ) *
            (((p : ℂ) / (n : ℂ) + Complex.I * (p : ℂ) * (Φ : ℂ)) * ((n : ℂ) - (k : ℂ) / 24) +
              (t : ℂ) / ((p : ℂ) / (n : ℂ) + Complex.I * (p : ℂ) * (Φ : ℂ)))) := by
    rw [chordBesselIntegral_def, ← hneg]
    refine intervalIntegral.integral_congr fun Φ _ ↦ ?_
    push_cast
    simp only [sub_eq_add_neg, mul_neg]
  have hmul := intervalIntegral.integral_comp_mul_left
    (a := -(1 / ((p : ℝ) * (N : ℝ)))) (b := 1 / ((p : ℝ) * (N : ℝ)))
    (f := fun y : ℝ ↦
      (((p : ℂ) / (n : ℂ) + Complex.I * (y : ℂ)) ^ ((k : ℂ) / 2 - 1)) *
        Complex.exp ((c₁ : ℂ) * ((p : ℂ) / (n : ℂ) + Complex.I * (y : ℂ)) +
          (c₂ : ℂ) / ((p : ℂ) / (n : ℂ) + Complex.I * (y : ℂ)))) hp.ne'
  have hb1 : (p : ℝ) * -(1 / ((p : ℝ) * (N : ℝ))) = -(1 / (N : ℝ)) := by
    field_simp [hp.ne', hN.ne']
  have hb2 : (p : ℝ) * (1 / ((p : ℝ) * (N : ℝ))) = 1 / (N : ℝ) := by
    field_simp [hp.ne', hN.ne']
  rw [hb1, hb2, Complex.real_smul, Complex.ofReal_inv] at hmul
  have hchord2 : chordBesselIntegral k p n N t =
      (1 / (p : ℂ)) * ∫ y in (-(1 / (N : ℝ)))..(1 / (N : ℝ)),
        (((p : ℂ) / (n : ℂ) + Complex.I * (y : ℂ)) ^ ((k : ℂ) / 2 - 1)) *
          Complex.exp ((c₁ : ℂ) * ((p : ℂ) / (n : ℂ) + Complex.I * (y : ℂ)) +
            (c₂ : ℂ) / ((p : ℂ) / (n : ℂ) + Complex.I * (y : ℂ))) := by
    rw [hchord1, one_div]
    have hmul' :
        ∫ Φ in (-(1 / ((p : ℝ) * (N : ℝ))))..(1 / ((p : ℝ) * (N : ℝ))),
          (((p : ℂ) / (n : ℂ) + Complex.I * (p : ℂ) * (Φ : ℂ)) ^ ((k : ℂ) / 2 - 1)) *
            Complex.exp (2 * Real.pi / (p : ℂ) *
              (((p : ℂ) / (n : ℂ) + Complex.I * (p : ℂ) * (Φ : ℂ)) * ((n : ℂ) - (k : ℂ) / 24) +
                (t : ℂ) / ((p : ℂ) / (n : ℂ) + Complex.I * (p : ℂ) * (Φ : ℂ)))) =
        ((p : ℝ)⁻¹ : ℂ) * ∫ y in (-(1 / (N : ℝ)))..(1 / (N : ℝ)),
          (((p : ℂ) / (n : ℂ) + Complex.I * (y : ℂ)) ^ ((k : ℂ) / 2 - 1)) *
            Complex.exp ((c₁ : ℂ) * ((p : ℂ) / (n : ℂ) + Complex.I * (y : ℂ)) +
              (c₂ : ℂ) / ((p : ℂ) / (n : ℂ) + Complex.I * (y : ℂ))) := by
      rw [← hmul]
      refine intervalIntegral.integral_congr fun Φ _ ↦ ?_
      dsimp only [c₁, c₂]
      push_cast
      congr 1
      · congr 2; ring
      · congr 1
        field_simp [hpC]
    simpa [Complex.ofReal_inv, Complex.ofReal_natCast] using hmul'
  let Ω : Set ℂ := {w : ℂ | 0 < w.re}
  have hΩ_open : IsOpen Ω := isOpen_lt continuous_const Complex.continuous_re
  have hΩ_star : StarConvex ℝ (1 : ℂ) Ω :=
    (convex_halfSpace_re_gt 0).starConvex (by simp)
  have hF_diff : DifferentiableOn ℂ F Ω := by
    intro w (hw : 0 < w.re)
    have hw0 : w ≠ 0 := by rintro rfl; simp at hw
    have hw_slit : w ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hw)
    dsimp only [F]
    refine DifferentiableAt.differentiableWithinAt ?_
    exact (((differentiableAt_id.const_mul (c₂ : ℂ)).add
      (differentiableAt_const (c₁ : ℂ) |>.div differentiableAt_id hw0)).cexp).mul
      (differentiableAt_id.cpow_const hw_slit)
  obtain ⟨G, hG⟩ := TauCeti.Contour.isExactOn_of_starConvex hΩ_open hΩ_star hF_diff
  let σ : ℝ → ℂ := fun y ↦ ((p : ℂ) / (n : ℂ) + Complex.I * (y : ℂ))⁻¹
  have hz_re : ∀ y : ℝ, 0 < ((p : ℂ) / (n : ℂ) + Complex.I * (y : ℂ)).re := fun y ↦ by
    have hre : ((p : ℂ) / (n : ℂ) + Complex.I * (y : ℂ)).re = (p : ℝ) / (n : ℝ) := by
      rw [show (p : ℂ) / (n : ℂ) = (((p : ℝ) / (n : ℝ) : ℝ) : ℂ) by push_cast; rfl]
      simp
    rw [hre]
    positivity
  have hσ_mem : ∀ y : ℝ, σ y ∈ Ω := fun y ↦ inv_re_pos_of_re_pos (hz_re y)
  have hGσ_deriv : ∀ y : ℝ,
      HasDerivAt (fun u : ℝ ↦ Complex.I * G (σ u))
        ((((p : ℂ) / (n : ℂ) + Complex.I * (y : ℂ)) ^ ((k : ℂ) / 2 - 1)) *
          Complex.exp ((c₁ : ℂ) * ((p : ℂ) / (n : ℂ) + Complex.I * (y : ℂ)) +
            (c₂ : ℂ) / ((p : ℂ) / (n : ℂ) + Complex.I * (y : ℂ)))) y := by
    intro y
    set z : ℂ := (p : ℂ) / (n : ℂ) + Complex.I * (y : ℂ)
    have hz0 : z ≠ 0 := by
      intro h0
      have hzy := hz_re y
      change 0 < z.re at hzy
      rw [h0] at hzy
      simp at hzy
    have hd_z : HasDerivAt (fun u : ℝ ↦ (p : ℂ) / (n : ℂ) + Complex.I * (u : ℂ))
        Complex.I y := by
      have hd0 := ((Complex.ofRealCLM.hasDerivAt (x := y)).const_mul Complex.I).const_add
        ((p : ℂ) / (n : ℂ))
      exact hd0.congr_deriv (by simp)
    have hd_σ : HasDerivAt σ (-Complex.I / z ^ 2) y := by
      have hinv := hd_z.inv hz0
      convert hinv using 1
    have hd_comp : HasDerivAt (fun u : ℝ ↦ Complex.I * G (σ u))
        (Complex.I * (F (σ y) * (-Complex.I / z ^ 2))) y :=
      ((hG (σ y) (hσ_mem y)).comp y hd_σ).const_mul Complex.I
    refine hd_comp.congr_deriv ?_
    have hσz : σ y = z⁻¹ := by rfl
    have hz_arg : z.arg ≠ Real.pi :=
      Complex.slitPlane_arg_ne_pi (Complex.mem_slitPlane_iff.mpr (Or.inl (hz_re y)))
    have hpow : (z⁻¹) ^ (-((k : ℂ) / 2 + 1)) * (z ^ 2)⁻¹ = z ^ ((k : ℂ) / 2 - 1) := by
      rw [Complex.inv_cpow z _ hz_arg, ← Complex.cpow_neg, ← Complex.cpow_ofNat z 2,
        ← Complex.cpow_neg, ← Complex.cpow_add _ _ hz0]
      congr 1
      ring
    dsimp only [F]
    rw [hσz, div_inv_eq_mul, ← div_eq_mul_inv (c₂ : ℂ)]
    have hI : Complex.I * (-Complex.I) = 1 := by simp
    calc Complex.I *
          (Complex.exp ((c₂ : ℂ) / z + (c₁ : ℂ) * z) * (z⁻¹) ^ (-((k : ℂ) / 2 + 1)) *
            (-Complex.I / z ^ 2))
        = (Complex.I * (-Complex.I)) *
            (((z⁻¹) ^ (-((k : ℂ) / 2 + 1)) * (z ^ 2)⁻¹) *
              Complex.exp ((c₁ : ℂ) * z + (c₂ : ℂ) / z)) := by
          rw [div_eq_mul_inv (-Complex.I), add_comm ((c₂ : ℂ) / z)]
          ring
      _ = z ^ ((k : ℂ) / 2 - 1) * Complex.exp ((c₁ : ℂ) * z + (c₂ : ℂ) / z) := by
          rw [hI, one_mul, hpow]
  have hint_chord : IntervalIntegrable
      (fun y : ℝ ↦ (((p : ℂ) / (n : ℂ) + Complex.I * (y : ℂ)) ^ ((k : ℂ) / 2 - 1)) *
        Complex.exp ((c₁ : ℂ) * ((p : ℂ) / (n : ℂ) + Complex.I * (y : ℂ)) +
          (c₂ : ℂ) / ((p : ℂ) / (n : ℂ) + Complex.I * (y : ℂ))))
      volume (-(1 / (N : ℝ))) (1 / (N : ℝ)) := by
    refine ContinuousOn.intervalIntegrable fun y _ ↦ ContinuousAt.continuousWithinAt ?_
    have hz_re_y : 0 < ((p : ℂ) / (n : ℂ) + Complex.I * (y : ℂ)).re := hz_re y
    have hz_slit : (p : ℂ) / (n : ℂ) + Complex.I * (y : ℂ) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl hz_re_y)
    have hz0 : (p : ℂ) / (n : ℂ) + Complex.I * (y : ℂ) ≠ 0 :=
      Complex.slitPlane_ne_zero hz_slit
    have hlin : Continuous fun u : ℝ ↦ (p : ℂ) / (n : ℂ) + Complex.I * (u : ℂ) :=
      continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
    exact (ContinuousAt.cpow hlin.continuousAt continuousAt_const (Or.inl hz_re_y)).mul
      (ContinuousAt.cexp (((continuous_const.mul hlin).continuousAt).add
        (continuousAt_const.div hlin.continuousAt hz0)))
  have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ ↦ hGσ_deriv y) hint_chord
  have hτ_mem : ∀ v : ℝ, (γ : ℂ) + (v : ℂ) * Complex.I ∈ Ω := fun v ↦ by
    change 0 < ((γ : ℂ) + (v : ℂ) * Complex.I).re
    simp [hγ_pos]
  have hGτ_deriv : ∀ v : ℝ,
      HasDerivAt (fun u : ℝ ↦ -Complex.I * G ((γ : ℂ) + (u : ℂ) * Complex.I))
        (F ((γ : ℂ) + (v : ℂ) * Complex.I)) v := fun v ↦ by
    have hd_τ : HasDerivAt (fun u : ℝ ↦ (γ : ℂ) + (u : ℂ) * Complex.I) Complex.I v := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := v)).mul_const Complex.I).const_add (γ : ℂ)
    have hd := ((hG _ (hτ_mem v)).comp v hd_τ).const_mul (-Complex.I)
    exact hd.congr_deriv (by
      calc -Complex.I * (F ((γ : ℂ) + (v : ℂ) * Complex.I) * Complex.I)
          = (-Complex.I * Complex.I) * F ((γ : ℂ) + (v : ℂ) * Complex.I) := by ring
        _ = F ((γ : ℂ) + (v : ℂ) * Complex.I) := by simp)
  have hint_vert : IntervalIntegrable
      (fun v : ℝ ↦ F ((γ : ℂ) + (v : ℂ) * Complex.I)) volume (-V₀) V₀ := by
    refine ContinuousOn.intervalIntegrable fun v _ ↦ ContinuousAt.continuousWithinAt ?_
    have hw_re : 0 < ((γ : ℂ) + (v : ℂ) * Complex.I).re := hτ_mem v
    have hw0 : (γ : ℂ) + (v : ℂ) * Complex.I ≠ 0 := by intro h0; rw [h0] at hw_re; simp at hw_re
    have hlin : Continuous fun u : ℝ ↦ (γ : ℂ) + (u : ℂ) * Complex.I :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    dsimp only [F]
    exact (ContinuousAt.cexp (((continuous_const.mul hlin).continuousAt).add
      (continuousAt_const.div hlin.continuousAt hw0))).mul
      (ContinuousAt.cpow hlin.continuousAt continuousAt_const (Or.inl hw_re))
  have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v _ ↦ hGτ_deriv v) hint_vert
  have hend_pos : σ (1 / (N : ℝ)) = (γ : ℂ) + ((-V₀ : ℝ) : ℂ) * Complex.I := by
    dsimp only [σ, γ, V₀, d]
    have hdC : (((p : ℝ) / (n : ℝ)) ^ 2 + (1 / (N : ℝ)) ^ 2 : ℂ) ≠ 0 := by
      exact_mod_cast hd_pos.ne'
    have hprod : ((p : ℂ) / (n : ℂ) + Complex.I * ((1 / (N : ℝ) : ℝ) : ℂ)) *
        ((((p : ℝ) / (n : ℝ)) - (1 / (N : ℝ)) * Complex.I) /
          (((p : ℝ) / (n : ℝ)) ^ 2 + (1 / (N : ℝ)) ^ 2)) = 1 := by
      push_cast
      have hnC : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn.ne'
      have hNC : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN.ne'
      have hdC'' : (p : ℂ) ^ 2 * (N : ℂ) ^ 2 + (n : ℂ) ^ 2 ≠ 0 := by
        have hposR : 0 < (p : ℝ) ^ 2 * (N : ℝ) ^ 2 + (n : ℝ) ^ 2 := by positivity
        exact_mod_cast hposR.ne'
      have hsub_eq :
          ((p : ℂ) / (n : ℂ) + Complex.I * (1 / (N : ℂ))) *
            (((p : ℂ) / (n : ℂ) - 1 / (N : ℂ) * Complex.I) /
              (((p : ℂ) / (n : ℂ)) ^ 2 + (1 / (N : ℂ)) ^ 2)) =
            (((p : ℂ) * (N : ℂ) + (n : ℂ) * Complex.I) *
              ((p : ℂ) * (N : ℂ) - (n : ℂ) * Complex.I)) /
              ((p : ℂ) ^ 2 * (N : ℂ) ^ 2 + (n : ℂ) ^ 2) := by
        field_simp [hnC, hNC, hdC'']
      rw [hsub_eq, div_eq_one_iff_eq hdC'']
      calc ((p : ℂ) * (N : ℂ) + (n : ℂ) * Complex.I) *
            ((p : ℂ) * (N : ℂ) - (n : ℂ) * Complex.I)
          = (p : ℂ) ^ 2 * (N : ℂ) ^ 2 - (n : ℂ) ^ 2 * Complex.I ^ 2 := by ring
        _ = (p : ℂ) ^ 2 * (N : ℂ) ^ 2 + (n : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
    rw [inv_eq_of_mul_eq_one_right hprod]
    push_cast
    ring
  have hend_neg : σ (-(1 / (N : ℝ))) = (γ : ℂ) + (V₀ : ℂ) * Complex.I := by
    dsimp only [σ, γ, V₀, d]
    have hdC : (((p : ℝ) / (n : ℝ)) ^ 2 + (1 / (N : ℝ)) ^ 2 : ℂ) ≠ 0 := by
      exact_mod_cast hd_pos.ne'
    have hprod : ((p : ℂ) / (n : ℂ) + Complex.I * ((-(1 / (N : ℝ)) : ℝ) : ℂ)) *
        ((((p : ℝ) / (n : ℝ)) + (1 / (N : ℝ)) * Complex.I) /
          (((p : ℝ) / (n : ℝ)) ^ 2 + (1 / (N : ℝ)) ^ 2)) = 1 := by
      push_cast
      have hnC : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn.ne'
      have hNC : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN.ne'
      have hdC'' : (p : ℂ) ^ 2 * (N : ℂ) ^ 2 + (n : ℂ) ^ 2 ≠ 0 := by
        have hposR : 0 < (p : ℝ) ^ 2 * (N : ℝ) ^ 2 + (n : ℝ) ^ 2 := by positivity
        exact_mod_cast hposR.ne'
      have hsub_eq :
          ((p : ℂ) / (n : ℂ) + Complex.I * (-(1 / (N : ℂ)))) *
            (((p : ℂ) / (n : ℂ) + 1 / (N : ℂ) * Complex.I) /
              (((p : ℂ) / (n : ℂ)) ^ 2 + (1 / (N : ℂ)) ^ 2)) =
            (((p : ℂ) * (N : ℂ) - (n : ℂ) * Complex.I) *
              ((p : ℂ) * (N : ℂ) + (n : ℂ) * Complex.I)) /
              ((p : ℂ) ^ 2 * (N : ℂ) ^ 2 + (n : ℂ) ^ 2) := by
        field_simp [hnC, hNC, hdC'']
        ring
      rw [hsub_eq, div_eq_one_iff_eq hdC'']
      calc ((p : ℂ) * (N : ℂ) - (n : ℂ) * Complex.I) *
            ((p : ℂ) * (N : ℂ) + (n : ℂ) * Complex.I)
          = (p : ℂ) ^ 2 * (N : ℂ) ^ 2 - (n : ℂ) ^ 2 * Complex.I ^ 2 := by ring
        _ = (p : ℂ) ^ 2 * (N : ℂ) ^ 2 + (n : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
    rw [inv_eq_of_mul_eq_one_right hprod]
    push_cast
    ring
  rw [hchord2, hftc1, hftc2, hend_pos, hend_neg]
  ring

private lemma vertical_line_eq_mainBesselTerm {k p n : ℕ} (hk1 : 1 ≤ k) (hk12 : k ≤ 12)
    (hn1 : 1 ≤ n) (hp1 : 1 ≤ p) {γ t : ℝ} (hγ : 0 < γ) (ht : 0 < t) :
    let c₁ : ℝ := 2 * Real.pi / (p : ℝ) * ((n : ℝ) - (k : ℝ) / 24)
    let c₂ : ℝ := 2 * Real.pi * t / (p : ℝ)
    let F : ℂ → ℂ := fun w ↦
      Complex.exp ((c₂ : ℂ) * w + (c₁ : ℂ) / w) * w ^ (-((k : ℂ) / 2 + 1))
    (1 / (p : ℂ)) * (∫ v : ℝ, F ((γ : ℂ) + (v : ℂ) * Complex.I)) =
      mainBesselTerm k p n t := by
  intro c₁ c₂ F
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) / 2 := by
    have : (1 : ℝ) ≤ k := mod_cast hk1
    linarith
  have hnk : 0 < 24 * (n : ℝ) - (k : ℝ) := by
    have hnR : (1 : ℝ) ≤ n := mod_cast hn1
    have hkR : (k : ℝ) ≤ 12 := mod_cast hk12
    linarith
  have hc₁ : 0 < c₁ := by
    dsimp [c₁]
    have : 0 < (n : ℝ) - (k : ℝ) / 24 := by linarith
    positivity
  have hc₂ : 0 < c₂ := by dsimp [c₂]; positivity
  set A : ℝ := c₂ * γ
  set B : ℝ := c₁ / γ
  have hA : 0 < A := mul_pos hc₂ hγ
  have hB : 0 < B := div_pos hc₁ hγ
  have hsub := Measure.integral_comp_mul_left
    (g := fun u : ℝ ↦
      Complex.exp ((A : ℂ) * (1 + (u : ℂ) * Complex.I) +
          (B : ℂ) / (1 + (u : ℂ) * Complex.I)) *
        ((1 : ℂ) + (u : ℂ) * Complex.I) ^ (-((((k : ℝ) / 2 : ℝ) : ℂ) + 1))) γ⁻¹
  rw [inv_inv, abs_of_pos hγ, Complex.real_smul] at hsub
  have hcongr :
      (∫ v : ℝ, F ((γ : ℂ) + (v : ℂ) * Complex.I)) =
        ((γ ^ (-(k : ℝ) / 2) : ℝ) : ℂ) *
          ∫ u : ℝ,
            Complex.exp ((A : ℂ) * (1 + (u : ℂ) * Complex.I) +
                (B : ℂ) / (1 + (u : ℂ) * Complex.I)) *
              ((1 : ℂ) + (u : ℂ) * Complex.I) ^ (-((((k : ℝ) / 2 : ℝ) : ℂ) + 1)) := by
    have hmul_γ :
        ((γ ^ (-(k : ℝ) / 2) : ℝ) : ℂ) *
          ∫ u : ℝ,
            Complex.exp ((A : ℂ) * (1 + (u : ℂ) * Complex.I) +
                (B : ℂ) / (1 + (u : ℂ) * Complex.I)) *
              ((1 : ℂ) + (u : ℂ) * Complex.I) ^ (-((((k : ℝ) / 2 : ℝ) : ℂ) + 1)) =
        ((γ ^ (-((k : ℝ) / 2 + 1)) : ℝ) : ℂ) *
          ((γ : ℂ) * ∫ u : ℝ,
            Complex.exp ((A : ℂ) * (1 + (u : ℂ) * Complex.I) +
                (B : ℂ) / (1 + (u : ℂ) * Complex.I)) *
              ((1 : ℂ) + (u : ℂ) * Complex.I) ^ (-((((k : ℝ) / 2 : ℝ) : ℂ) + 1))) := by
      rw [← mul_assoc]
      congr 1
      rw [← Complex.ofReal_mul, show -(k : ℝ) / 2 = -((k : ℝ) / 2 + 1) + 1 by ring,
        Real.rpow_add hγ, Real.rpow_one]
    rw [hmul_γ, ← hsub, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    dsimp only [F, A, B]
    have hγC : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ.ne'
    have hw_eq : (γ : ℂ) + (v : ℂ) * Complex.I =
        (γ : ℂ) * (1 + ((γ⁻¹ * v : ℝ) : ℂ) * Complex.I) := by
      push_cast
      field_simp [hγC]
    have hpow_γ : ((γ : ℂ) + (v : ℂ) * Complex.I) ^ (-((k : ℂ) / 2 + 1)) =
        ((γ ^ (-((k : ℝ) / 2 + 1)) : ℝ) : ℂ) *
          ((1 : ℂ) + ((γ⁻¹ * v : ℝ) : ℂ) * Complex.I) ^ (-((((k : ℝ) / 2 : ℝ) : ℂ) + 1)) := by
      rw [hw_eq, ofReal_pos_mul_cpow hγ (one_add_mul_I_ne_zero _)]
      have hexp : -((k : ℂ) / 2 + 1) = ((-((k : ℝ) / 2 + 1) : ℝ) : ℂ) := by push_cast; ring
      have hexp2 : -((((k : ℝ) / 2 : ℝ) : ℂ) + 1) = -((k : ℂ) / 2 + 1) := by push_cast; ring
      rw [hexp2, hexp, Complex.ofReal_cpow hγ.le]
    rw [hpow_γ]
    have hexp_eq :
        (c₂ : ℂ) * ((γ : ℂ) + (v : ℂ) * Complex.I) +
            (c₁ : ℂ) / ((γ : ℂ) + (v : ℂ) * Complex.I) =
          ((c₂ * γ : ℝ) : ℂ) * (1 + ((γ⁻¹ * v : ℝ) : ℂ) * Complex.I) +
            ((c₁ / γ : ℝ) : ℂ) / (1 + ((γ⁻¹ * v : ℝ) : ℂ) * Complex.I) := by
      rw [hw_eq]
      push_cast
      field_simp [hγC, one_add_mul_I_ne_zero (γ⁻¹ * v)]
    rw [hexp_eq]
    ring
  rw [hcongr, integral_cexp_add_inv_div_one_add_mul_I_cpow hk_pos hA hB, mainBesselTerm_def]
  have hp_cast : (1 / (p : ℂ)) = ((1 / (p : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  rw [hp_cast, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  have hAB_ratio :
      γ ^ (-(k : ℝ) / 2) * (A / B) ^ (((k : ℝ) / 2) / 2) =
        (24 * t / (24 * (n : ℝ) - (k : ℝ))) ^ ((k : ℝ) / 4) := by
    have hAB_eq : A / B = γ ^ 2 * (24 * t / (24 * (n : ℝ) - (k : ℝ))) := by
      dsimp [A, B, c₁, c₂]
      field_simp [hp.ne', hγ.ne', hnk.ne',
        show (n : ℝ) - (k : ℝ) / 24 ≠ 0 by linarith]
    rw [hAB_eq, show ((k : ℝ) / 2) / 2 = (k : ℝ) / 4 by ring,
      Real.mul_rpow (sq_nonneg γ) (by positivity), ← Real.rpow_natCast γ 2,
      ← Real.rpow_mul hγ.le, show (2 : ℕ) = (2 : ℝ) by norm_num,
      show (2 : ℝ) * ((k : ℝ) / 4) = (k : ℝ) / 2 by ring,
      ← mul_assoc, ← Real.rpow_add hγ, show -(k : ℝ) / 2 + (k : ℝ) / 2 = 0 by ring,
      Real.rpow_zero, one_mul]
  have hAB_prod :
      2 * Real.sqrt (A * B) =
        Real.pi / (p : ℝ) * Real.sqrt (2 * t * (24 * (n : ℝ) - (k : ℝ)) / 3) := by
    have hprod_eq : 4 * (A * B) =
        (Real.pi / (p : ℝ)) ^ 2 * (2 * t * (24 * (n : ℝ) - (k : ℝ)) / 3) := by
      dsimp [A, B, c₁, c₂]
      field_simp [hp.ne', hγ.ne']
      ring
    calc 2 * Real.sqrt (A * B)
        = Real.sqrt 4 * Real.sqrt (A * B) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      _ = Real.sqrt (4 * (A * B)) := by rw [← Real.sqrt_mul (by norm_num)]
      _ = Real.sqrt ((Real.pi / (p : ℝ)) ^ 2 * (2 * t * (24 * (n : ℝ) - (k : ℝ)) / 3)) := by
          rw [hprod_eq]
      _ = Real.pi / (p : ℝ) * Real.sqrt (2 * t * (24 * (n : ℝ) - (k : ℝ)) / 3) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  rw [hAB_prod]
  calc 1 / (p : ℝ) *
        (γ ^ (-(k : ℝ) / 2) *
          (2 * Real.pi * (A / B) ^ (((k : ℝ) / 2) / 2) *
            Real.besselI ((k : ℝ) / 2)
              (Real.pi / (p : ℝ) * Real.sqrt (2 * t * (24 * (n : ℝ) - (k : ℝ)) / 3))))
      = 2 * Real.pi / (p : ℝ) * (γ ^ (-(k : ℝ) / 2) * (A / B) ^ (((k : ℝ) / 2) / 2)) *
          Real.besselI ((k : ℝ) / 2)
            (Real.pi / (p : ℝ) * Real.sqrt (2 * t * (24 * (n : ℝ) - (k : ℝ)) / 3)) := by ring
    _ = 2 * Real.pi / (p : ℝ) * (24 * t / (24 * (n : ℝ) - (k : ℝ))) ^ ((k : ℝ) / 4) *
          Real.besselI ((k : ℝ) / 2)
            (Real.pi / (p : ℝ) * Real.sqrt (2 * t * (24 * (n : ℝ) - (k : ℝ)) / 3)) := by
          rw [hAB_ratio]

private lemma alpha_mul_div_le_two_rpow {p n : ℕ} (hn1 : 1 ≤ n) (hp1 : 1 ≤ p)
    (hpN : p ≤ Nat.sqrt n) :
    (((p : ℝ) / (n : ℝ) + (n : ℝ) / ((Nat.sqrt n : ℝ) ^ 2 * (p : ℝ))) *
      ((p : ℝ) / (n : ℝ))) ≤ 2 * (n : ℝ) ^ (-(1 : ℝ) / 2) := by
  set N : ℕ := Nat.sqrt n
  have hN_sq : N ^ 2 ≤ n := by simpa [sq] using Nat.sqrt_le n
  have hN_lt : n < (N + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt n
  have hN1 : 1 ≤ N := by nlinarith
  set r : ℕ := n - N ^ 2
  have hn_eq : n = N ^ 2 + r := (Nat.add_sub_cancel' hN_sq).symm
  have hr_le : r ≤ 2 * N := by
    have : N ^ 2 + r < N ^ 2 + (2 * N + 1) := by
      rw [← hn_eq]
      calc n < (N + 1) ^ 2 := hN_lt
        _ = N ^ 2 + (2 * N + 1) := by ring
    omega
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hp_le_N : (p : ℝ) ≤ (N : ℝ) := mod_cast hpN
  have hprod_eq :
      ((p : ℝ) / (n : ℝ) + (n : ℝ) / ((N : ℝ) ^ 2 * (p : ℝ))) * ((p : ℝ) / (n : ℝ)) =
        (p : ℝ) ^ 2 / (n : ℝ) ^ 2 + 1 / (N : ℝ) ^ 2 := by
    field_simp [hp.ne', hn.ne', hN.ne']
  have hstep1 :
      (p : ℝ) ^ 2 / (n : ℝ) ^ 2 + 1 / (N : ℝ) ^ 2 ≤
        ((N : ℝ) ^ 4 + (n : ℝ) ^ 2) / ((N : ℝ) ^ 2 * (n : ℝ) ^ 2) := by
    have hp2 : (p : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ hp.le hp_le_N 2
    calc (p : ℝ) ^ 2 / (n : ℝ) ^ 2 + 1 / (N : ℝ) ^ 2
        ≤ (N : ℝ) ^ 2 / (n : ℝ) ^ 2 + 1 / (N : ℝ) ^ 2 := by gcongr
      _ = ((N : ℝ) ^ 4 + (n : ℝ) ^ 2) / ((N : ℝ) ^ 2 * (n : ℝ) ^ 2) := by
          field_simp [hn.ne', hN.ne']
  rw [hprod_eq]
  refine hstep1.trans ?_
  have hrpow_eq : 2 * (n : ℝ) ^ (-(1 : ℝ) / 2) = 2 / Real.sqrt (n : ℝ) := by
    rw [show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring, Real.rpow_neg hn.le, ← Real.sqrt_eq_rpow,
      div_eq_mul_inv]
  rw [hrpow_eq, div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr hn)]
  refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt hn.le]
  have hpoly_nat : ((N : ℝ) ^ 4 + (n : ℝ) ^ 2) ^ 2 ≤ 4 * (N : ℝ) ^ 4 * (n : ℝ) ^ 3 := by
    set u : ℝ := (N : ℝ) ^ 2
    have hu1 : 1 ≤ u := by
      have : (1 : ℝ) ≤ N := mod_cast hN1
      dsimp [u]
      nlinarith
    have hnR : (n : ℝ) = u + (r : ℝ) := by
      have := congrArg (Nat.cast (R := ℝ)) hn_eq
      push_cast at this
      dsimp [u]
      linarith
    have hrR_nn : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have hr2_le : (r : ℝ) ^ 2 ≤ 4 * u := by
      have hrN : (r : ℝ) ≤ 2 * (N : ℝ) := mod_cast hr_le
      dsimp [u]
      nlinarith
    rw [show (N : ℝ) ^ 4 = u ^ 2 by dsimp [u]; ring, hnR]
    have hident :
        4 * u ^ 2 * (u + (r : ℝ)) ^ 3 - (u ^ 2 + (u + (r : ℝ)) ^ 2) ^ 2 =
          4 * u ^ 4 * (u - 1) + 4 * u ^ 3 * (r : ℝ) * (3 * u - 2) +
            4 * u * (r : ℝ) ^ 2 * (u - 1) * (3 * u + 1) +
            (r : ℝ) ^ 2 * (4 * u - (r : ℝ) ^ 2) +
            4 * u * (r : ℝ) ^ 3 * (u - 1) := by ring
    have hdiff_nn : 0 ≤ 4 * u ^ 2 * (u + (r : ℝ)) ^ 3 - (u ^ 2 + (u + (r : ℝ)) ^ 2) ^ 2 := by
      rw [hident]
      have hu_sub : 0 ≤ u - 1 := by linarith
      have h3u : 0 ≤ 3 * u - 2 := by linarith
      have h4u : 0 ≤ 4 * u - (r : ℝ) ^ 2 := by linarith
      positivity
    linarith
  have hcalc_sq :
      ((N : ℝ) ^ 4 + (n : ℝ) ^ 2) ^ 2 * (n : ℝ) ≤
        (2 * ((N : ℝ) ^ 2 * (n : ℝ) ^ 2)) ^ 2 := by
    calc ((N : ℝ) ^ 4 + (n : ℝ) ^ 2) ^ 2 * (n : ℝ)
        ≤ (4 * (N : ℝ) ^ 4 * (n : ℝ) ^ 3) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right hpoly_nat hn.le
      _ = (2 * ((N : ℝ) ^ 2 * (n : ℝ) ^ 2)) ^ 2 := by ring
  simpa [mul_pow, Real.sq_sqrt hn.le] using hcalc_sq

private lemma tail_rpow_integral_le {k : ℕ} (hk1 : 1 ≤ k) {γ V₀ : ℝ} (hγ : 0 < γ) (hγV : γ ≤ V₀) :
    (∫ v in Ioi V₀, (γ ^ 2 + v ^ 2) ^ (-((k : ℝ) + 2) / 4)) ≤
      4 * γ / ((k : ℝ) + 2) * (γ ^ 2 + V₀ ^ 2) ^ (-((k : ℝ) + 2) / 4) +
        2 / (k : ℝ) * (γ ^ 2 + V₀ ^ 2) ^ (-(k : ℝ) / 4) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hV₀ : 0 < V₀ := hγ.trans_le hγV
  let g : ℝ → ℝ := fun v ↦
    2 * γ * v * (γ ^ 2 + v ^ 2) ^ (-((k : ℝ) + 6) / 4) +
      v * (γ ^ 2 + v ^ 2) ^ (-((k : ℝ) + 4) / 4)
  let G : ℝ → ℝ := fun v ↦
    -(4 * γ / ((k : ℝ) + 2) * (γ ^ 2 + v ^ 2) ^ (-((k : ℝ) + 2) / 4) +
      2 / (k : ℝ) * (γ ^ 2 + v ^ 2) ^ (-(k : ℝ) / 4))
  have hderiv : ∀ v ∈ Ici V₀, HasDerivAt G (g v) v := fun v _ ↦ by
    have hv_pos : 0 < γ ^ 2 + v ^ 2 := by positivity
    have hd_sq : HasDerivAt (fun u : ℝ ↦ γ ^ 2 + u ^ 2) (2 * v) v := by
      simpa using (hasDerivAt_pow 2 v).const_add (γ ^ 2)
    have hd1 := (hd_sq.rpow_const (p := -((k : ℝ) + 2) / 4) (Or.inl hv_pos.ne')).const_mul
      (4 * γ / ((k : ℝ) + 2))
    have hd2 := (hd_sq.rpow_const (p := -(k : ℝ) / 4) (Or.inl hv_pos.ne')).const_mul
      (2 / (k : ℝ))
    refine (hd1.add hd2).neg.congr_deriv ?_
    dsimp only [g]
    rw [show -((k : ℝ) + 2) / 4 - 1 = -((k : ℝ) + 6) / 4 by ring,
      show -(k : ℝ) / 4 - 1 = -((k : ℝ) + 4) / 4 by ring]
    field_simp [hk_pos.ne', show (k : ℝ) + 2 ≠ 0 by positivity]
    ring
  have htop : Tendsto G atTop (𝓝 0) := by
    have hsq_top : Tendsto (fun v : ℝ ↦ γ ^ 2 + v ^ 2) atTop atTop :=
      Filter.tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop (by decide : 2 ≠ 0))
    have ht1 : Tendsto (fun v : ℝ ↦ (γ ^ 2 + v ^ 2) ^ (-((k : ℝ) + 2) / 4)) atTop (𝓝 0) := by
      rw [show -((k : ℝ) + 2) / 4 = -(((k : ℝ) + 2) / 4) by ring]
      exact (tendsto_rpow_neg_atTop (by positivity)).comp hsq_top
    have ht2 : Tendsto (fun v : ℝ ↦ (γ ^ 2 + v ^ 2) ^ (-(k : ℝ) / 4)) atTop (𝓝 0) := by
      rw [show -(k : ℝ) / 4 = -((k : ℝ) / 4) by ring]
      exact (tendsto_rpow_neg_atTop (by positivity)).comp hsq_top
    simpa [G] using ((ht1.const_mul _).add (ht2.const_mul _)).neg
  have hg_int : IntegrableOn g (Ioi V₀) := by
    refine integrableOn_Ioi_deriv_of_nonneg' hderiv (fun v (hv : V₀ < v) ↦ ?_) htop
    have hv0 : 0 < v := hV₀.trans hv
    dsimp only [g]
    positivity
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hg_int htop
  have hval : ∫ v in Ioi V₀, g v =
      4 * γ / ((k : ℝ) + 2) * (γ ^ 2 + V₀ ^ 2) ^ (-((k : ℝ) + 2) / 4) +
        2 / (k : ℝ) * (γ ^ 2 + V₀ ^ 2) ^ (-(k : ℝ) / 4) := by
    rw [hftc]
    dsimp [G]
    ring
  have hp_le : ∀ v ∈ Ioi V₀, (γ ^ 2 + v ^ 2) ^ (-((k : ℝ) + 2) / 4) ≤ g v := fun v hv ↦ by
    have hv_ge : γ ≤ v := hγV.trans (le_of_lt hv)
    have hv_pos : 0 < v := hγ.trans_le hv_ge
    have hsq_pos : 0 < γ ^ 2 + v ^ 2 := by positivity
    have hbase : γ ^ 2 + v ^ 2 ≤ 2 * γ * v + v * Real.sqrt (γ ^ 2 + v ^ 2) := by
      have h1 : (v - γ) ^ 2 ≤ v ^ 2 := by nlinarith
      have h2 : v ≤ Real.sqrt (γ ^ 2 + v ^ 2) :=
        Real.le_sqrt_of_sq_le (by linarith [sq_nonneg γ])
      have h3 : v ^ 2 ≤ v * Real.sqrt (γ ^ 2 + v ^ 2) := by nlinarith
      linarith [show γ ^ 2 + v ^ 2 - 2 * γ * v = (v - γ) ^ 2 by ring]
    have hmul := mul_le_mul_of_nonneg_right hbase
      (Real.rpow_nonneg hsq_pos.le (-((k : ℝ) + 6) / 4))
    have hlhs : (γ ^ 2 + v ^ 2) * (γ ^ 2 + v ^ 2) ^ (-((k : ℝ) + 6) / 4) =
        (γ ^ 2 + v ^ 2) ^ (-((k : ℝ) + 2) / 4) := by
      nth_rw 1 [← Real.rpow_one (γ ^ 2 + v ^ 2)]
      rw [← Real.rpow_add hsq_pos]
      congr 1
      ring
    have hrhs : (2 * γ * v + v * Real.sqrt (γ ^ 2 + v ^ 2)) *
          (γ ^ 2 + v ^ 2) ^ (-((k : ℝ) + 6) / 4) = g v := by
      dsimp only [g]
      rw [add_mul, mul_assoc v, Real.sqrt_eq_rpow, ← Real.rpow_add hsq_pos,
        show (1 / 2 : ℝ) + -((k : ℝ) + 6) / 4 = -((k : ℝ) + 4) / 4 by ring]
    rwa [hlhs, hrhs] at hmul
  have hint_lhs : IntegrableOn (fun v : ℝ ↦ (γ ^ 2 + v ^ 2) ^ (-((k : ℝ) + 2) / 4)) (Ioi V₀) := by
    refine hg_int.mono' ?_ ?_
    · exact (Continuous.rpow_const (by fun_prop) fun v ↦
        Or.inl (by positivity)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      rw [Real.norm_of_nonneg (by positivity)]
      exact hp_le v hv
  rw [← hval]
  exact setIntegral_mono_on hint_lhs hg_int measurableSet_Ioi hp_le

private lemma norm_chordBesselError_le_d {k p n : ℕ} (hk1 : 1 ≤ k) (hk12 : k ≤ 12)
    (hn : 1 ≤ n) (hp1 : 1 ≤ p) (hpN : p ≤ Nat.sqrt n) {t : ℝ} (ht : 0 < t) :
    ‖chordBesselError k p n (Nat.sqrt n) t‖ ≤
      (2 / (p : ℝ)) * Real.exp (2 * Real.pi + 2 * Real.pi * t) *
        (4 / ((k : ℝ) + 2) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) *
            (((p : ℝ) / (n : ℝ)) ^ 2 + (1 / (Nat.sqrt n : ℝ)) ^ 2) ^ ((k : ℝ) / 4) +
          2 / (k : ℝ) *
            (((p : ℝ) / (n : ℝ)) ^ 2 + (1 / (Nat.sqrt n : ℝ)) ^ 2) ^ ((k : ℝ) / 4)) := by
  set N : ℕ := Nat.sqrt n
  have hN_sq : N ^ 2 ≤ n := by simpa [sq] using Nat.sqrt_le n
  have hN1 : 1 ≤ N := le_trans hp1 hpN
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  set d : ℝ := ((p : ℝ) / (n : ℝ)) ^ 2 + (1 / (N : ℝ)) ^ 2
  set γ : ℝ := ((p : ℝ) / (n : ℝ)) / d
  set V₀ : ℝ := (1 / (N : ℝ)) / d
  set c₁ : ℝ := 2 * Real.pi / (p : ℝ) * ((n : ℝ) - (k : ℝ) / 24)
  set c₂ : ℝ := 2 * Real.pi * t / (p : ℝ)
  let F : ℂ → ℂ := fun w ↦
    Complex.exp ((c₂ : ℂ) * w + (c₁ : ℂ) / w) * w ^ (-((k : ℂ) / 2 + 1))
  have hd_pos : 0 < d := by dsimp [d]; positivity
  have hγ_pos : 0 < γ := div_pos (div_pos hp hnR) hd_pos
  have hV₀_pos : 0 < V₀ := div_pos (by positivity) hd_pos
  have hγV : γ ≤ V₀ := by
    dsimp [γ, V₀]
    refine div_le_div_of_nonneg_right ?_ hd_pos.le
    rw [div_le_div_iff₀ hnR hN, one_mul]
    have hpN_R : (p : ℝ) ≤ (N : ℝ) := mod_cast hpN
    have hN2_R : (N : ℝ) ^ 2 ≤ (n : ℝ) := mod_cast hN_sq
    nlinarith
  have hc₁_pos : 0 < c₁ := by
    dsimp [c₁]
    have : (1 : ℝ) ≤ n := mod_cast hn
    have : (k : ℝ) ≤ 12 := mod_cast hk12
    have : 0 < (n : ℝ) - (k : ℝ) / 24 := by linarith
    positivity
  have hc₂_pos : 0 < c₂ := by dsimp [c₂]; positivity
  have hchord := chord_eq_vertical_segment (k := k) hp1 hn hN1 t
  have hmain := vertical_line_eq_mainBesselTerm hk1 hk12 hn hp1 hγ_pos ht
  have hF_norm_all : ∀ v : ℝ,
      ‖F ((γ : ℂ) + (v : ℂ) * Complex.I)‖ ≤
        Real.exp (c₂ * γ + c₁ / γ) * (γ ^ 2 + v ^ 2) ^ (-((k : ℝ) + 2) / 4) := fun v ↦ by
    dsimp only [F]
    have hw_re : ((γ : ℂ) + (v : ℂ) * Complex.I).re = γ := by simp
    have hw_norm : ‖(γ : ℂ) + (v : ℂ) * Complex.I‖ = Real.sqrt (γ ^ 2 + v ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply]; simp [sq]
    have hexp_re :
        ((c₂ : ℂ) * ((γ : ℂ) + (v : ℂ) * Complex.I) +
          (c₁ : ℂ) / ((γ : ℂ) + (v : ℂ) * Complex.I)).re =
        c₂ * γ + c₁ * (γ / (γ ^ 2 + v ^ 2)) := by
      rw [Complex.add_re, Complex.re_ofReal_mul, hw_re, div_eq_mul_inv,
        Complex.re_ofReal_mul, Complex.inv_re, hw_re, Complex.normSq_apply]
      simp [sq]
    have hcpow_norm :
        ‖((γ : ℂ) + (v : ℂ) * Complex.I) ^ (-((k : ℂ) / 2 + 1))‖ =
          (γ ^ 2 + v ^ 2) ^ (-((k : ℝ) + 2) / 4) := by
      rw [show -((k : ℂ) / 2 + 1) = ((-((k : ℝ) + 2) / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_cpow_real, hw_norm, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    rw [norm_mul, Complex.norm_exp, hexp_re, hcpow_norm]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
    have hdiv_le : γ / (γ ^ 2 + v ^ 2) ≤ 1 / γ := by
      rw [div_le_div_iff₀ (by positivity) hγ_pos]
      nlinarith [sq_nonneg v]
    have := mul_le_mul_of_nonneg_left hdiv_le hc₁_pos.le
    linarith [show c₁ * (1 / γ) = c₁ / γ by ring]
  have hF_int : Integrable (fun v : ℝ ↦ F ((γ : ℂ) + (v : ℂ) * Complex.I)) := by
    have hdom : Integrable (fun v : ℝ ↦
        Real.exp (c₂ * γ + c₁ / γ) * (γ ^ 2 + v ^ 2) ^ (-((k : ℝ) + 2) / 4)) := by
      have h1 := (integrable_one_add_sq_rpow_neg (s := (k : ℝ) / 2) (by positivity)).comp_mul_left'
        (inv_ne_zero hγ_pos.ne')
      refine (h1.const_mul (Real.exp (c₂ * γ + c₁ / γ) * γ ^ (-((k : ℝ) + 2) / 2))).congr
        (Eventually.of_forall fun v ↦ ?_)
      dsimp only [Function.comp_apply]
      have hsq : γ ^ 2 + v ^ 2 = γ ^ 2 * (1 + (γ⁻¹ * v) ^ 2) := by
        field_simp [hγ_pos.ne']
      rw [show -((k : ℝ) / 2 + 1) / 2 = -((k : ℝ) + 2) / 4 by ring, hsq,
        Real.mul_rpow (sq_nonneg γ) (by positivity), ← Real.rpow_natCast γ 2,
        ← Real.rpow_mul hγ_pos.le, show ((2 : ℕ) : ℝ) * (-((k : ℝ) + 2) / 4) =
          -((k : ℝ) + 2) / 2 by norm_num; ring]
      ring
    refine hdom.mono' ?_ (Eventually.of_forall hF_norm_all)
    refine (continuous_iff_continuousAt.mpr fun v ↦ ?_).aestronglyMeasurable
    have hw_re : 0 < ((γ : ℂ) + (v : ℂ) * Complex.I).re := by simp [hγ_pos]
    have hw0 : (γ : ℂ) + (v : ℂ) * Complex.I ≠ 0 := by intro h0; rw [h0] at hw_re; simp at hw_re
    have hlin : Continuous fun u : ℝ ↦ (γ : ℂ) + (u : ℂ) * Complex.I :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    dsimp only [F]
    exact (ContinuousAt.cexp (((continuous_const.mul hlin).continuousAt).add
      (continuousAt_const.div hlin.continuousAt hw0))).mul
      (ContinuousAt.cpow hlin.continuousAt continuousAt_const (Or.inl hw_re))
  have hsplit_univ :
      (∫ v : ℝ, F ((γ : ℂ) + (v : ℂ) * Complex.I)) =
        (∫ v in Iio (-V₀), F ((γ : ℂ) + (v : ℂ) * Complex.I)) +
          (∫ v in (-V₀)..V₀, F ((γ : ℂ) + (v : ℂ) * Complex.I)) +
          (∫ v in Ioi V₀, F ((γ : ℂ) + (v : ℂ) * Complex.I)) := by
    rw [← setIntegral_univ, ← Iic_union_Ioi (a := -V₀),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hF_int.integrableOn hF_int.integrableOn,
      integral_Iic_eq_integral_Iio,
      ← Ioc_union_Ioi_eq_Ioi (by linarith : -V₀ ≤ V₀),
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        hF_int.integrableOn hF_int.integrableOn,
      ← intervalIntegral.integral_of_le (by linarith : -V₀ ≤ V₀), add_assoc]
  have herr_eq :
      chordBesselError k p n N t =
        -(1 / (p : ℂ)) *
          ((∫ v in Iio (-V₀), F ((γ : ℂ) + (v : ℂ) * Complex.I)) +
            (∫ v in Ioi V₀, F ((γ : ℂ) + (v : ℂ) * Complex.I))) := by
    rw [chordBesselError_def, hchord, ← hmain, hsplit_univ]
    ring
  have hγ_lt_p : γ < (p : ℝ) := by
    dsimp [γ, d]
    rw [div_lt_iff₀ hd_pos]
    have hN2_le_n : (N : ℝ) ^ 2 ≤ (n : ℝ) := mod_cast hN_sq
    have h1 : 1 ≤ (n : ℝ) / (N : ℝ) ^ 2 := (one_le_div (sq_pos_of_pos hN)).mpr hN2_le_n
    have hp3 : 0 < (p : ℝ) * ((p : ℝ) / (n : ℝ)) ^ 2 := by positivity
    have hmid : (p : ℝ) / (n : ℝ) ≤ (p : ℝ) * (1 / (N : ℝ) ^ 2) := by
      rw [div_le_iff₀ hnR]
      calc (p : ℝ) ≤ (p : ℝ) * ((n : ℝ) / (N : ℝ) ^ 2) :=
            le_mul_of_one_le_right hp.le h1
        _ = (p : ℝ) * (1 / (N : ℝ) ^ 2) * (n : ℝ) := by ring
    calc (p : ℝ) / (n : ℝ)
        ≤ (p : ℝ) * (1 / (N : ℝ) ^ 2) := hmid
      _ < (p : ℝ) * ((p : ℝ) / (n : ℝ)) ^ 2 + (p : ℝ) * (1 / (N : ℝ) ^ 2) :=
          lt_add_of_pos_left _ hp3
      _ = (p : ℝ) * d := by dsimp [d]; ring
  have htail_norm : ∀ {v : ℝ}, V₀ ≤ |v| →
      ‖F ((γ : ℂ) + (v : ℂ) * Complex.I)‖ ≤
        Real.exp (2 * Real.pi + 2 * Real.pi * t) * (γ ^ 2 + v ^ 2) ^ (-((k : ℝ) + 2) / 4) := by
    intro v hv
    dsimp only [F]
    have hw_re : ((γ : ℂ) + (v : ℂ) * Complex.I).re = γ := by simp
    have hw_norm : ‖(γ : ℂ) + (v : ℂ) * Complex.I‖ = Real.sqrt (γ ^ 2 + v ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply]; simp [sq]
    have hexp_re :
        ((c₂ : ℂ) * ((γ : ℂ) + (v : ℂ) * Complex.I) +
          (c₁ : ℂ) / ((γ : ℂ) + (v : ℂ) * Complex.I)).re =
        c₂ * γ + c₁ * (γ / (γ ^ 2 + v ^ 2)) := by
      rw [Complex.add_re, Complex.re_ofReal_mul, hw_re, div_eq_mul_inv,
        Complex.re_ofReal_mul, Complex.inv_re, hw_re, Complex.normSq_apply]
      simp [sq]
    have hcpow_norm :
        ‖((γ : ℂ) + (v : ℂ) * Complex.I) ^ (-((k : ℂ) / 2 + 1))‖ =
          (γ ^ 2 + v ^ 2) ^ (-((k : ℝ) + 2) / 4) := by
      rw [show -((k : ℂ) / 2 + 1) = ((-((k : ℝ) + 2) / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_cpow_real, hw_norm, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    rw [norm_mul, Complex.norm_exp, hexp_re, hcpow_norm]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
    have hv_sq : V₀ ^ 2 ≤ v ^ 2 := by
      rw [← sq_abs v]
      exact pow_le_pow_left₀ hV₀_pos.le hv 2
    have hγV_eq : γ ^ 2 + V₀ ^ 2 = 1 / d := by
      dsimp [γ, V₀, d]
      field_simp [hd_pos.ne', hnR.ne', hN.ne']
    have hx_le : γ / (γ ^ 2 + v ^ 2) ≤ (p : ℝ) / (n : ℝ) := by
      calc γ / (γ ^ 2 + v ^ 2)
          ≤ γ / (γ ^ 2 + V₀ ^ 2) :=
            div_le_div_of_nonneg_left hγ_pos.le (by positivity) (by linarith)
        _ = (p : ℝ) / (n : ℝ) := by
            rw [hγV_eq]; dsimp [γ]; field_simp [hd_pos.ne']
    have hc₁_x : c₁ * (γ / (γ ^ 2 + v ^ 2)) ≤ 2 * Real.pi := by
      calc c₁ * (γ / (γ ^ 2 + v ^ 2))
          ≤ c₁ * ((p : ℝ) / (n : ℝ)) := mul_le_mul_of_nonneg_left hx_le hc₁_pos.le
        _ = 2 * Real.pi * (1 - (k : ℝ) / (24 * (n : ℝ))) := by
            dsimp [c₁]; field_simp [hp.ne', hnR.ne']
        _ ≤ 2 * Real.pi * 1 := by
            have hkn : 0 ≤ (k : ℝ) / (24 * (n : ℝ)) := by positivity
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 2 * Real.pi := mul_one _
    have hc₂_γ : c₂ * γ ≤ 2 * Real.pi * t := by
      calc c₂ * γ ≤ c₂ * (p : ℝ) := mul_le_mul_of_nonneg_left hγ_lt_p.le hc₂_pos.le
        _ = 2 * Real.pi * t := by dsimp [c₂]; field_simp [hp.ne']
    linarith
  have hrpow_int : IntegrableOn
      (fun v : ℝ ↦ Real.exp (2 * Real.pi + 2 * Real.pi * t) *
        (γ ^ 2 + v ^ 2) ^ (-((k : ℝ) + 2) / 4)) (Ioi V₀) := by
    have h1 := (integrable_one_add_sq_rpow_neg (s := (k : ℝ) / 2) (by positivity)).comp_mul_left'
      (inv_ne_zero hγ_pos.ne')
    refine ((h1.const_mul (Real.exp (2 * Real.pi + 2 * Real.pi * t) *
      γ ^ (-((k : ℝ) + 2) / 2))).integrableOn).congr_fun (fun v _ ↦ ?_) measurableSet_Ioi
    dsimp only [Function.comp_apply]
    have hsq : γ ^ 2 + v ^ 2 = γ ^ 2 * (1 + (γ⁻¹ * v) ^ 2) := by field_simp [hγ_pos.ne']
    rw [show -((k : ℝ) / 2 + 1) / 2 = -((k : ℝ) + 2) / 4 by ring, hsq,
      Real.mul_rpow (sq_nonneg γ) (by positivity), ← Real.rpow_natCast γ 2,
      ← Real.rpow_mul hγ_pos.le, show ((2 : ℕ) : ℝ) * (-((k : ℝ) + 2) / 4) =
        -((k : ℝ) + 2) / 2 by norm_num; ring]
    ring
  have htail_pos_bd :
      ‖∫ v in Ioi V₀, F ((γ : ℂ) + (v : ℂ) * Complex.I)‖ ≤
        Real.exp (2 * Real.pi + 2 * Real.pi * t) *
          ∫ v in Ioi V₀, (γ ^ 2 + v ^ 2) ^ (-((k : ℝ) + 2) / 4) := by
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le hrpow_int ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : V₀ < v)
    exact htail_norm ((le_of_lt hv).trans (le_abs_self v))
  have htail_neg_bd :
      ‖∫ v in Iio (-V₀), F ((γ : ℂ) + (v : ℂ) * Complex.I)‖ ≤
        Real.exp (2 * Real.pi + 2 * Real.pi * t) *
          ∫ v in Ioi V₀, (γ ^ 2 + v ^ 2) ^ (-((k : ℝ) + 2) / 4) := by
    have hneg_eq :
        (∫ v in Iio (-V₀), F ((γ : ℂ) + (v : ℂ) * Complex.I)) =
          ∫ v in Ioi V₀, F ((γ : ℂ) + ((-v : ℝ) : ℂ) * Complex.I) := by
      have hsub := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
        (Homeomorph.neg ℝ).measurableEmbedding
        (fun v : ℝ ↦ F ((γ : ℂ) + (v : ℂ) * Complex.I)) (Iio (-V₀))
      have hpre : (Homeomorph.neg ℝ) ⁻¹' Iio (-V₀) = Ioi V₀ := by
        ext v; simp only [mem_preimage, Homeomorph.coe_neg, mem_Iio, mem_Ioi]
        constructor <;> intro h <;> linarith
      rw [Homeomorph.coe_neg] at hpre
      rw [hpre] at hsub
      simpa using hsub.symm
    rw [hneg_eq, ← integral_const_mul]
    refine norm_integral_le_of_norm_le hrpow_int ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : V₀ < v)
    simpa only [neg_sq] using htail_norm (v := -v)
      (by rw [abs_neg, abs_of_pos (hV₀_pos.trans hv)]; exact hv.le)
  have hnorm_err :
      ‖chordBesselError k p n N t‖ ≤
        (2 / (p : ℝ)) * Real.exp (2 * Real.pi + 2 * Real.pi * t) *
          (4 * γ / ((k : ℝ) + 2) * (γ ^ 2 + V₀ ^ 2) ^ (-((k : ℝ) + 2) / 4) +
            2 / (k : ℝ) * (γ ^ 2 + V₀ ^ 2) ^ (-(k : ℝ) / 4)) := by
    rw [herr_eq, norm_mul, norm_neg, norm_div, norm_one, Complex.norm_natCast]
    calc 1 / (p : ℝ) *
          ‖(∫ v in Iio (-V₀), F ((γ : ℂ) + (v : ℂ) * Complex.I)) +
            (∫ v in Ioi V₀, F ((γ : ℂ) + (v : ℂ) * Complex.I))‖
        ≤ 1 / (p : ℝ) *
            (‖∫ v in Iio (-V₀), F ((γ : ℂ) + (v : ℂ) * Complex.I)‖ +
              ‖∫ v in Ioi V₀, F ((γ : ℂ) + (v : ℂ) * Complex.I)‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
      _ ≤ 1 / (p : ℝ) *
            (2 * (Real.exp (2 * Real.pi + 2 * Real.pi * t) *
              ∫ v in Ioi V₀, (γ ^ 2 + v ^ 2) ^ (-((k : ℝ) + 2) / 4))) := by
          gcongr; linarith
      _ = (2 / (p : ℝ)) * Real.exp (2 * Real.pi + 2 * Real.pi * t) *
            ∫ v in Ioi V₀, (γ ^ 2 + v ^ 2) ^ (-((k : ℝ) + 2) / 4) := by ring
      _ ≤ (2 / (p : ℝ)) * Real.exp (2 * Real.pi + 2 * Real.pi * t) *
            (4 * γ / ((k : ℝ) + 2) * (γ ^ 2 + V₀ ^ 2) ^ (-((k : ℝ) + 2) / 4) +
              2 / (k : ℝ) * (γ ^ 2 + V₀ ^ 2) ^ (-(k : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_left (tail_rpow_integral_le hk1 hγ_pos hγV) (by positivity)
  set α : ℝ := (p : ℝ) / (n : ℝ) + (n : ℝ) / ((N : ℝ) ^ 2 * (p : ℝ))
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hd_eq : d = α * ((p : ℝ) / (n : ℝ)) := by
    dsimp [d, α]; field_simp [hp.ne', hnR.ne', hN.ne']
  have hγ_eq : γ = α⁻¹ := by
    dsimp [γ]; rw [hd_eq]; field_simp [hα_pos.ne', hp.ne', hnR.ne']
  have hγV_inv : γ ^ 2 + V₀ ^ 2 = d⁻¹ := by
    dsimp [γ, V₀, d]; field_simp [hd_pos.ne', hnR.ne', hN.ne']
  have hpn_div_α : ((p : ℝ) / (n : ℝ)) / α ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hα_pos two_pos, one_mul]
    dsimp [α]
    have hp_le_N : (p : ℝ) ≤ (N : ℝ) := mod_cast hpN
    have hN2_le_n : (N : ℝ) ^ 2 ≤ (n : ℝ) := mod_cast hN_sq
    have hpN_le : (p : ℝ) ^ 2 * (N : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
      have hp2 : (p : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ hp.le hp_le_N 2
      nlinarith
    have hfrac : (p : ℝ) / (n : ℝ) ≤ (n : ℝ) / ((N : ℝ) ^ 2 * (p : ℝ)) := by
      rw [div_le_div_iff₀ hnR (by positivity)]; linarith
    linarith
  have htermB_d :
      2 / (k : ℝ) * (γ ^ 2 + V₀ ^ 2) ^ (-(k : ℝ) / 4) = 2 / (k : ℝ) * d ^ ((k : ℝ) / 4) := by
    rw [hγV_inv, Real.inv_rpow hd_pos.le, ← Real.rpow_neg hd_pos.le,
      show -(-(k : ℝ) / 4) = (k : ℝ) / 4 by ring]
  have htermA_d :
      4 * γ / ((k : ℝ) + 2) * (γ ^ 2 + V₀ ^ 2) ^ (-((k : ℝ) + 2) / 4) ≤
        4 / ((k : ℝ) + 2) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) * d ^ ((k : ℝ) / 4) := by
    rw [hγV_inv, Real.inv_rpow hd_pos.le, ← Real.rpow_neg hd_pos.le,
      show -(-((k : ℝ) + 2) / 4) = (k : ℝ) / 4 + 1 / 2 by ring,
      Real.rpow_add hd_pos, hγ_eq]
    have hfac_half : α⁻¹ * d ^ (1 / 2 : ℝ) =
        (((p : ℝ) / (n : ℝ)) / α) ^ (1 / 2 : ℝ) * d ^ (0 : ℝ) := by
      rw [Real.rpow_zero, mul_one, hd_eq, Real.mul_rpow hα_pos.le (by positivity),
        Real.div_rpow (by positivity) hα_pos.le]
      have hα_half : α⁻¹ * α ^ (1 / 2 : ℝ) = (α ^ (1 / 2 : ℝ))⁻¹ := by
        rw [← Real.rpow_neg_one α, ← Real.rpow_add hα_pos,
          show (-1 : ℝ) + 1 / 2 = -(1 / 2 : ℝ) by ring, Real.rpow_neg hα_pos.le]
      calc α⁻¹ * (α ^ (1 / 2 : ℝ) * ((p : ℝ) / (n : ℝ)) ^ (1 / 2 : ℝ))
          = (α⁻¹ * α ^ (1 / 2 : ℝ)) * ((p : ℝ) / (n : ℝ)) ^ (1 / 2 : ℝ) := by ring
        _ = ((p : ℝ) / (n : ℝ)) ^ (1 / 2 : ℝ) / α ^ (1 / 2 : ℝ) := by
            rw [hα_half, mul_comm, ← div_eq_mul_inv]
    have hhalf_le : α⁻¹ * d ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [hfac_half, Real.rpow_zero, mul_one]
      calc (((p : ℝ) / (n : ℝ)) / α) ^ (1 / 2 : ℝ)
          ≤ (1 / 2 : ℝ) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hpn_div_α (by positivity)
        _ = (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
            rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two]
    calc 4 * α⁻¹ / ((k : ℝ) + 2) * (d ^ ((k : ℝ) / 4) * d ^ (1 / 2 : ℝ))
        = 4 / ((k : ℝ) + 2) * (α⁻¹ * d ^ (1 / 2 : ℝ)) * d ^ ((k : ℝ) / 4) := by ring
      _ ≤ 4 / ((k : ℝ) + 2) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) * d ^ ((k : ℝ) / 4) := by gcongr
  refine hnorm_err.trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add htermA_d (le_of_eq htermB_d)) (by positivity)

/-- Explicit upper bound on the circle-method small-arc error `chordBesselError`:
for $1 \le k \le 12$, $n \ge 1$, $1 \le p \le \lfloor\sqrt{n}\rfloor$, and $t > 0$,
$\|\mathrm{chordBesselError}(k, p, n, \lfloor\sqrt{n}\rfloor, t)\|
\le \frac{2}{p} e^{2\pi + 2\pi t}\left(\frac{2^{(k + 6)/4}}{k + 2} +
\frac{2^{(k + 4)/4}}{k}\right) n^{-k/8}$. -/
theorem norm_chordBesselError_le {k p n : ℕ} (hk1 : 1 ≤ k) (hk12 : k ≤ 12)
    (hn : 1 ≤ n) (hp1 : 1 ≤ p) (hpN : p ≤ Nat.sqrt n) {t : ℝ} (ht : 0 < t) :
    ‖chordBesselError k p n (Nat.sqrt n) t‖ ≤
      (2 / (p : ℝ)) * Real.exp (2 * Real.pi + 2 * Real.pi * t) *
        (2 ^ (((k : ℝ) + 6) / 4) / ((k : ℝ) + 2) + 2 ^ (((k : ℝ) + 4) / 4) / (k : ℝ)) *
        (n : ℝ) ^ (-(k : ℝ) / 8) := by
  set N : ℕ := Nat.sqrt n
  have hN1 : 1 ≤ N := le_trans hp1 hpN
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  set d : ℝ := ((p : ℝ) / (n : ℝ)) ^ 2 + (1 / (N : ℝ)) ^ 2
  have hd_pos : 0 < d := by dsimp [d]; positivity
  have hd_eq : d = ((p : ℝ) / (n : ℝ) + (n : ℝ) / ((N : ℝ) ^ 2 * (p : ℝ))) *
      ((p : ℝ) / (n : ℝ)) := by dsimp [d]; field_simp [hp.ne', hnR.ne', hN.ne']
  have hd_le : d ≤ 2 * (n : ℝ) ^ (-(1 : ℝ) / 2) := hd_eq ▸ alpha_mul_div_le_two_rpow hn hp1 hpN
  have hd_pow : d ^ ((k : ℝ) / 4) ≤ (2 : ℝ) ^ ((k : ℝ) / 4) * (n : ℝ) ^ (-(k : ℝ) / 8) := by
    calc d ^ ((k : ℝ) / 4)
        ≤ (2 * (n : ℝ) ^ (-(1 : ℝ) / 2)) ^ ((k : ℝ) / 4) :=
          Real.rpow_le_rpow hd_pos.le hd_le (by positivity)
      _ = (2 : ℝ) ^ ((k : ℝ) / 4) * (n : ℝ) ^ (-(k : ℝ) / 8) := by
          rw [Real.mul_rpow zero_le_two (by positivity), ← Real.rpow_mul hnR.le,
            show -(1 : ℝ) / 2 * ((k : ℝ) / 4) = -(k : ℝ) / 8 by ring]
  have h2_A : (4 : ℝ) * ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ ((k : ℝ) / 4)) =
      (2 : ℝ) ^ (((k : ℝ) + 6) / 4) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← mul_assoc, ← Real.rpow_add two_pos,
      ← Real.rpow_add two_pos]
    congr 1; ring
  have h2_B : (2 : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 4) = (2 : ℝ) ^ (((k : ℝ) + 4) / 4) := by
    nth_rw 1 [← Real.rpow_one (2 : ℝ)]
    rw [← Real.rpow_add two_pos]; congr 1; ring
  refine (norm_chordBesselError_le_d hk1 hk12 hn hp1 hpN ht).trans ?_
  calc (2 / (p : ℝ)) * Real.exp (2 * Real.pi + 2 * Real.pi * t) *
        (4 / ((k : ℝ) + 2) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) * d ^ ((k : ℝ) / 4) +
          2 / (k : ℝ) * d ^ ((k : ℝ) / 4))
      ≤ (2 / (p : ℝ)) * Real.exp (2 * Real.pi + 2 * Real.pi * t) *
          (4 / ((k : ℝ) + 2) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) *
              ((2 : ℝ) ^ ((k : ℝ) / 4) * (n : ℝ) ^ (-(k : ℝ) / 8)) +
            2 / (k : ℝ) * ((2 : ℝ) ^ ((k : ℝ) / 4) * (n : ℝ) ^ (-(k : ℝ) / 8))) := by gcongr
    _ = (2 / (p : ℝ)) * Real.exp (2 * Real.pi + 2 * Real.pi * t) *
          ((4 * ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ ((k : ℝ) / 4))) / ((k : ℝ) + 2) +
            (2 * (2 : ℝ) ^ ((k : ℝ) / 4)) / (k : ℝ)) *
          (n : ℝ) ^ (-(k : ℝ) / 8) := by ring
    _ = _ := by rw [h2_A, h2_B]

/-- Sharpened `n^{-k/4}` bound on the circle-method small-arc error `chordBesselError`:
for $1 \le k \le 12$, $n \ge 1$, $1 \le p \le \lfloor\sqrt{n}\rfloor$, and $t > 0$,
$\|\mathrm{chordBesselError}(k, p, n, \lfloor\sqrt{n}\rfloor, t)\|
\le \frac{2}{p} e^{2\pi + 2\pi t}
\left(\frac{2^{3/2}}{k + 2} + \frac{2}{k}\right) 5^{k/4} n^{-k/4}$. -/
theorem norm_chordBesselError_le_rpow_quarter {k p n : ℕ} (hk1 : 1 ≤ k) (hk12 : k ≤ 12)
    (hn : 1 ≤ n) (hp1 : 1 ≤ p) (hpN : p ≤ Nat.sqrt n) {t : ℝ} (ht : 0 < t) :
    ‖chordBesselError k p n (Nat.sqrt n) t‖ ≤
      (2 / (p : ℝ)) * Real.exp (2 * Real.pi + 2 * Real.pi * t) *
        ((2 : ℝ) ^ (3 / 2 : ℝ) / ((k : ℝ) + 2) + 2 / (k : ℝ)) *
        (5 : ℝ) ^ ((k : ℝ) / 4) * (n : ℝ) ^ (-(k : ℝ) / 4) := by
  set N : ℕ := Nat.sqrt n
  have hN_sq : N ^ 2 ≤ n := by simpa [sq] using Nat.sqrt_le n
  have hN_lt : n < (N + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt n
  have hN1 : 1 ≤ N := le_trans hp1 hpN
  have hn_lt_four : n < 4 * N ^ 2 := by
    have h1 : (N + 1) ^ 2 ≤ 4 * N ^ 2 := by nlinarith
    exact lt_of_lt_of_le hN_lt h1
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  set d : ℝ := ((p : ℝ) / (n : ℝ)) ^ 2 + (1 / (N : ℝ)) ^ 2
  have hd_pos : 0 < d := by dsimp [d]; positivity
  have hd_le_five : d ≤ 5 / (n : ℝ) := by
    have h1 : ((p : ℝ) / (n : ℝ)) ^ 2 ≤ 1 / (n : ℝ) := by
      have hp_le_N : (p : ℝ) ≤ (N : ℝ) := mod_cast hpN
      have hN2_le_n : (N : ℝ) ^ 2 ≤ (n : ℝ) := mod_cast hN_sq
      have hp2_le_n : (p : ℝ) ^ 2 ≤ (n : ℝ) := (pow_le_pow_left₀ hp.le hp_le_N 2).trans hN2_le_n
      rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hnR) hnR, one_mul]
      nlinarith [sq_nonneg (n : ℝ)]
    have h2 : (1 / (N : ℝ)) ^ 2 ≤ 4 / (n : ℝ) := by
      have hn_le_4N2 : (n : ℝ) ≤ 4 * (N : ℝ) ^ 2 := mod_cast hn_lt_four.le
      rw [div_pow, one_pow, div_le_div_iff₀ (sq_pos_of_pos hN) hnR, one_mul]
      linarith
    dsimp [d]
    calc ((p : ℝ) / (n : ℝ)) ^ 2 + (1 / (N : ℝ)) ^ 2
        ≤ 1 / (n : ℝ) + 4 / (n : ℝ) := add_le_add h1 h2
      _ = 5 / (n : ℝ) := by ring
  have hd_pow : d ^ ((k : ℝ) / 4) ≤ (5 : ℝ) ^ ((k : ℝ) / 4) * (n : ℝ) ^ (-(k : ℝ) / 4) := by
    calc d ^ ((k : ℝ) / 4)
        ≤ (5 / (n : ℝ)) ^ ((k : ℝ) / 4) :=
          Real.rpow_le_rpow hd_pos.le hd_le_five (by positivity)
      _ = (5 : ℝ) ^ ((k : ℝ) / 4) * (n : ℝ) ^ (-(k : ℝ) / 4) := by
          rw [Real.div_rpow (by norm_num) hnR.le, div_eq_mul_inv,
            ← Real.rpow_neg hnR.le, neg_div]
  have h2_32 : (4 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) = (2 : ℝ) ^ (3 / 2 : ℝ) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_add two_pos]
    congr 1; norm_num
  refine (norm_chordBesselError_le_d hk1 hk12 hn hp1 hpN ht).trans ?_
  calc (2 / (p : ℝ)) * Real.exp (2 * Real.pi + 2 * Real.pi * t) *
        (4 / ((k : ℝ) + 2) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) * d ^ ((k : ℝ) / 4) +
          2 / (k : ℝ) * d ^ ((k : ℝ) / 4))
      ≤ (2 / (p : ℝ)) * Real.exp (2 * Real.pi + 2 * Real.pi * t) *
          (4 / ((k : ℝ) + 2) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) *
              ((5 : ℝ) ^ ((k : ℝ) / 4) * (n : ℝ) ^ (-(k : ℝ) / 4)) +
            2 / (k : ℝ) * ((5 : ℝ) ^ ((k : ℝ) / 4) * (n : ℝ) ^ (-(k : ℝ) / 4))) := by gcongr
    _ = (2 / (p : ℝ)) * Real.exp (2 * Real.pi + 2 * Real.pi * t) *
          (((4 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ))) / ((k : ℝ) + 2) + 2 / (k : ℝ)) *
          (5 : ℝ) ^ ((k : ℝ) / 4) * (n : ℝ) ^ (-(k : ℝ) / 4) := by ring
    _ = _ := by rw [h2_32]

end Papers.arxiv_2304_06316
