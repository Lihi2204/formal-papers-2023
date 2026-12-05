module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Farmakis, Jing Kang, Peter J. Olver,
   Changzheng Qu, Zihan Yin, "New Revival Phenomena for Bidirectional Dispersive Hyperbolic
   Equations", arXiv:2309.14890, https://arxiv.org/abs/2309.14890, DOI:
   https://doi.org/10.1007/s00332-025-10136-9. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_14890.Defs
public import PaperLib.Analysis.Fourier.Summability.PeriodicDirichletJordan
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Uniform Dirichlet-Kernel and Step-Series Partial-Sum Bounds

This module establishes uniform bounds on integrals of the $2\pi$-periodic Dirichlet kernel over
intervals of length $\pi$ and deduces uniform $L^\infty$ bounds on the symmetric Fourier partial
sums of the unit step datum $\tilde{\sigma}$, enabling dominated convergence in term-by-term
integrations.

## Main declarations

* `Papers.«arxiv-2309.14890».norm_integral_dirichletKernel_length_pi`: uniform bound
  $\|\int_c^{c+\pi} D_M(s)\,ds\| \le 16 + 2\pi$ for all $M \in \mathbb{N}$ and $c \in \mathbb{R}$.
* `Papers.«arxiv-2309.14890».norm_symmFourierPartialSum_unitStepDatum_le`: uniform bound on all
  symmetric Fourier partial sums of `unitStepDatum` over all $M \in \mathbb{N}$ and
  $x \in \mathbb{R}$.

## Source correspondence

* Supports Lemma 2.2 (`\label{beam-le1}`) and the term-by-term integration in Equation `(2.12)`
  (`\label{II(1)-t1}`) and Corollary 3.3 (`fkoqy.tex:265-289, 385-389, 781-795`) of
  `arXiv:2309.14890`.

## Source notes

None. All declarations are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2309_14890

noncomputable section

open Filter Topology MeasureTheory
open scoped Real

local instance instFactTwoPiPosDB : Fact (0 < 2 * Real.pi) :=
  ⟨Real.two_pi_pos⟩

private lemma abs_inv_sin_sub_inv_le_one {u : ℝ} (hu₀ : 0 < u) (hu_pi : u ≤ Real.pi / 2) :
    |(Real.sin u)⁻¹ - u⁻¹| ≤ 1 := by
  have hsin_ge : 2 / Real.pi * u ≤ Real.sin u := Real.mul_le_sin hu₀.le hu_pi
  have hsin_pos : 0 < Real.sin u := (mul_pos (div_pos two_pos Real.pi_pos) hu₀).trans_le hsin_ge
  have hdiff : (Real.sin u)⁻¹ - u⁻¹ = (u - Real.sin u) / (u * Real.sin u) := by
    field_simp [hu₀.ne', hsin_pos.ne']
  rw [hdiff, abs_div, abs_of_pos (mul_pos hu₀ hsin_pos)]
  have hnum : |u - Real.sin u| ≤ u ^ 3 / 6 := by
    simpa [abs_of_pos hu₀] using Real.abs_sub_sin_le u
  have hden : 2 / Real.pi * u ^ 2 ≤ u * Real.sin u := by nlinarith
  have hquot : |u - Real.sin u| / (u * Real.sin u) ≤ (u ^ 3 / 6) / (2 / Real.pi * u ^ 2) :=
    (div_le_div_of_nonneg_right hnum (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
  have hsimp : (u ^ 3 / 6) / (2 / Real.pi * u ^ 2) = Real.pi * u / 12 := by
    field_simp [hu₀.ne', Real.pi_ne_zero]; ring
  rw [hsimp] at hquot
  exact hquot.trans (by nlinarith [Real.pi_lt_four, Real.pi_pos])

private lemma norm_integral_dirichletKernel_Icc_zero_pi (M : ℕ) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ Real.pi) :
    ‖∫ s in a..b,
        AddCircle.circleDirichletKernel (T := 2 * Real.pi) M (s : AddCircle (2 * Real.pi))‖ ≤
      8 + Real.pi := by
  let f₁ : ℝ → ℝ := fun s ↦
    (AddCircle.circleDirichletKernel (T := 2 * Real.pi) M (s : AddCircle (2 * Real.pi))).re
  let ω : ℝ := (2 * (M : ℝ) + 1) / 2
  have hω : 0 ≤ ω := by dsimp [ω]; positivity
  let f₂ : ℝ → ℝ := fun s ↦ 2 * (ω * Real.sinc (ω * s))
  let f₃ : ℝ → ℝ := fun s ↦ f₁ s - f₂ s
  have hf₁_cont : Continuous f₁ :=
    Complex.continuous_re.comp
      ((AddCircle.continuous_circleDirichletKernel M).comp (AddCircle.continuous_mk' (2 * Real.pi)))
  have hf₂_cont : Continuous f₂ := by dsimp [f₂]; fun_prop
  have hf₃_cont : Continuous f₃ := hf₁_cont.sub hf₂_cont
  have hcoe_int :
      (∫ s in a..b,
          AddCircle.circleDirichletKernel (T := 2 * Real.pi) M (s : AddCircle (2 * Real.pi))) =
        ((∫ s in a..b, f₁ s : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    exact (AddCircle.ofReal_re_circleDirichletKernel M (s : AddCircle (2 * Real.pi))).symm
  rw [hcoe_int, Complex.norm_real, Real.norm_eq_abs]
  have hsplit : ∫ s in a..b, f₁ s = (∫ s in a..b, f₂ s) + ∫ s in a..b, f₃ s := by
    rw [← intervalIntegral.integral_add (hf₂_cont.intervalIntegrable a b)
      (hf₃_cont.intervalIntegrable a b)]
    exact intervalIntegral.integral_congr fun s _ ↦ by dsimp [f₃]; ring
  rw [hsplit]
  have hf₂_bound : |∫ s in a..b, f₂ s| ≤ 8 := by
    have hae : (fun s : ℝ ↦ ω * Real.sinc (ω * s)) =ᵐ[volume] fun s : ℝ ↦ Real.sin (ω * s) / s := by
      filter_upwards [mem_ae_iff.mpr (by simp : volume ({0} : Set ℝ)ᶜᶜ = 0)] with s hs
      have hω_pos : 0 < ω := by dsimp [ω]; positivity
      rw [Real.sinc_of_ne_zero (mul_ne_zero hω_pos.ne' hs)]
      field_simp [hω_pos.ne', hs]
    have heq : ∫ s in a..b, f₂ s = 2 * ∫ s in a..b, Real.sin (ω * s) / s := by
      dsimp only [f₂]
      rw [intervalIntegral.integral_const_mul]
      congr 1
      exact intervalIntegral.integral_congr_ae (hae.mono fun s hs _ ↦ hs)
    rw [heq, abs_mul, abs_of_pos two_pos]
    linarith [MeasureTheory.abs_integral_sin_mul_div_le_four ha hab hω]
  have hf₃_bound : |∫ s in a..b, f₃ s| ≤ Real.pi := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := 1)
      (f := f₃) fun s hs ↦ by
        rw [Set.uIoc_of_le hab] at hs
        have hs_pos : 0 < s := ha.trans_lt hs.1
        have hs_le : s ≤ Real.pi := hs.2.trans hb
        have hu_pos : 0 < s / 2 := half_pos hs_pos
        have hu_le : s / 2 ≤ Real.pi / 2 := by linarith
        have hsin_pos : 0 < Real.sin (s / 2) :=
          Real.sin_pos_of_pos_of_lt_pi hu_pos (by linarith [Real.pi_pos])
        have harg : Real.pi * s / (2 * Real.pi) = s / 2 := by
          field_simp [Real.pi_ne_zero]
        have hsin_ne : Real.sin (Real.pi * s / (2 * Real.pi)) ≠ 0 := by
          rw [harg]; exact hsin_pos.ne'
        have hf₁_eq : f₁ s = Real.sin ((2 * (M : ℝ) + 1) * (s / 2)) / Real.sin (s / 2) := by
          dsimp only [f₁]
          rw [AddCircle.circleDirichletKernel_coe_of_sin_ne_zero M hsin_ne, Complex.ofReal_re,
            harg]
          congr 2
          field_simp [Real.pi_ne_zero]
        have hf₂_eq : f₂ s = Real.sin ((2 * (M : ℝ) + 1) * (s / 2)) / (s / 2) := by
          dsimp only [f₂, ω]
          have hne : (2 * (M : ℝ) + 1) / 2 * s ≠ 0 := by positivity
          rw [Real.sinc_of_ne_zero hne]
          field_simp [hs_pos.ne']
        have hf₃_eq :
            f₃ s = Real.sin ((2 * (M : ℝ) + 1) * (s / 2)) *
              ((Real.sin (s / 2))⁻¹ - (s / 2)⁻¹) := by
          dsimp only [f₃]
          rw [hf₁_eq, hf₂_eq]
          ring
        rw [Real.norm_eq_abs, hf₃_eq, abs_mul]
        calc
          |Real.sin ((2 * (M : ℝ) + 1) * (s / 2))| * |(Real.sin (s / 2))⁻¹ - (s / 2)⁻¹|
            ≤ 1 * 1 := mul_le_mul (Real.abs_sin_le_one _)
              (abs_inv_sin_sub_inv_le_one hu_pos hu_le) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
    rw [Real.norm_eq_abs, one_mul, abs_of_nonneg (sub_nonneg.mpr hab)] at hnorm
    linarith
  exact (abs_add_le _ _).trans (add_le_add hf₂_bound hf₃_bound)

private lemma norm_integral_dirichletKernel_Icc_neg_pi_zero (M : ℕ) {a b : ℝ}
    (ha : -Real.pi ≤ a) (hab : a ≤ b) (hb : b ≤ 0) :
    ‖∫ s in a..b,
        AddCircle.circleDirichletKernel (T := 2 * Real.pi) M (s : AddCircle (2 * Real.pi))‖ ≤
      8 + Real.pi := by
  have hneg :
      (∫ s in a..b,
          AddCircle.circleDirichletKernel (T := 2 * Real.pi) M (s : AddCircle (2 * Real.pi))) =
        ∫ s in (-b)..(-a),
          AddCircle.circleDirichletKernel (T := 2 * Real.pi) M (s : AddCircle (2 * Real.pi)) := by
    have h := intervalIntegral.integral_comp_neg
      (fun s : ℝ ↦ AddCircle.circleDirichletKernel (T := 2 * Real.pi) M
        (s : AddCircle (2 * Real.pi))) (a := a) (b := b)
    rw [← h]
    exact intervalIntegral.integral_congr fun s _ ↦ by
      rw [AddCircle.coe_neg, AddCircle.circleDirichletKernel_neg]
  rw [hneg]
  exact norm_integral_dirichletKernel_Icc_zero_pi M (by linarith) (by linarith) (by linarith)

/-- Uniform bound $\|\int_c^{c+\pi} D_M(s)\,ds\| \le 16 + 2\pi$ on the $2\pi$-periodic Dirichlet
kernel over any interval of length $\pi$. -/
theorem norm_integral_dirichletKernel_length_pi (M : ℕ) (c : ℝ) :
    ‖∫ s in c..(c + Real.pi),
        AddCircle.circleDirichletKernel (T := 2 * Real.pi) M (s : AddCircle (2 * Real.pi))‖ ≤
      16 + 2 * Real.pi := by
  let D : ℝ → ℂ := fun s ↦
    AddCircle.circleDirichletKernel (T := 2 * Real.pi) M (s : AddCircle (2 * Real.pi))
  have hD_cont : Continuous D :=
    (AddCircle.continuous_circleDirichletKernel M).comp (AddCircle.continuous_mk' (2 * Real.pi))
  have hD_per : Function.Periodic D (2 * Real.pi) := fun s ↦ by
    dsimp only [D]
    rw [AddCircle.coe_add_period]
  let k : ℤ := ⌊(c + Real.pi) / (2 * Real.pi)⌋
  let c' : ℝ := c - (k : ℝ) * (2 * Real.pi)
  have hshift : ∫ s in c..(c + Real.pi), D s = ∫ s in c'..(c' + Real.pi), D s := by
    have hcomp := intervalIntegral.integral_comp_sub_right D ((k : ℝ) * (2 * Real.pi))
      (a := c) (b := c + Real.pi)
    rw [show c + Real.pi - (k : ℝ) * (2 * Real.pi) = c' + Real.pi by dsimp [c']; ring] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simpa [zsmul_eq_mul] using (hD_per.sub_zsmul_eq k (x := s)).symm
  rw [show ∫ s in c..(c + Real.pi),
      AddCircle.circleDirichletKernel (T := 2 * Real.pi) M (s : AddCircle (2 * Real.pi)) =
      ∫ s in c'..(c' + Real.pi), D s from hshift]
  have hc'_ge : -Real.pi ≤ c' := by
    have hfl := Int.floor_le ((c + Real.pi) / (2 * Real.pi))
    have hmul : (k : ℝ) * (2 * Real.pi) ≤ c + Real.pi := (le_div_iff₀ Real.two_pi_pos).mp hfl
    dsimp only [c']; linarith
  have hc'_lt : c' < Real.pi := by
    have hfl := Int.lt_floor_add_one ((c + Real.pi) / (2 * Real.pi))
    have hmul : c + Real.pi < ((k : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ Real.two_pi_pos).mp hfl
    dsimp only [c']; linarith
  rcases le_or_gt c' 0 with hc'0 | hc'0
  · rw [← intervalIntegral.integral_add_adjacent_intervals
      (hD_cont.intervalIntegrable c' 0) (hD_cont.intervalIntegrable 0 (c' + Real.pi))]
    refine (norm_add_le _ _).trans ?_
    have h1 := norm_integral_dirichletKernel_Icc_neg_pi_zero M hc'_ge hc'0 le_rfl
    have h2 := norm_integral_dirichletKernel_Icc_zero_pi M (a := 0) (b := c' + Real.pi)
      le_rfl (by linarith) (by linarith)
    linarith
  · rw [← intervalIntegral.integral_add_adjacent_intervals
      (hD_cont.intervalIntegrable c' Real.pi) (hD_cont.intervalIntegrable Real.pi (c' + Real.pi))]
    refine (norm_add_le _ _).trans ?_
    have h1 := norm_integral_dirichletKernel_Icc_zero_pi M hc'0.le hc'_lt.le le_rfl
    have hshift2 : ∫ s in Real.pi..(c' + Real.pi), D s =
        ∫ s in (-Real.pi)..(c' - Real.pi), D s := by
      have hcomp := intervalIntegral.integral_comp_sub_right D (2 * Real.pi)
        (a := Real.pi) (b := c' + Real.pi)
      rw [show Real.pi - 2 * Real.pi = -Real.pi by ring,
        show c' + Real.pi - 2 * Real.pi = c' - Real.pi by ring] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      simpa using (hD_per.sub_eq s).symm
    rw [hshift2]
    have h2 := norm_integral_dirichletKernel_Icc_neg_pi_zero M (a := -Real.pi) (b := c' - Real.pi)
      le_rfl (by linarith) (by linarith)
    linarith

/-- Uniform boundedness of all symmetric Fourier partial sums of `unitStepDatum` over all
truncation orders `M : ℕ` and spatial points `x : ℝ`. -/
theorem norm_symmFourierPartialSum_unitStepDatum_le (M : ℕ) (x : ℝ) :
    ‖symmFourierPartialSum (periodicFourierCoeff (fun t : ℝ ↦ (unitStepDatum t : ℂ))) M x‖ ≤
      (16 + 2 * Real.pi) / (2 * Real.pi) := by
  have hcoeff (k : ℤ) :
      periodicFourierCoeff (fun t : ℝ ↦ (unitStepDatum t : ℂ)) k =
        (1 / (2 * Real.pi : ℂ)) *
          ∫ y in Real.pi..(2 * Real.pi), Complex.exp (-Complex.I * (k : ℂ) * (y : ℂ)) := by
    rw [periodicFourierCoeff_eq_integral]
    congr 1
    let E : ℝ → ℂ := fun y ↦ Complex.exp (-Complex.I * (k : ℂ) * (y : ℂ))
    have hE_cont : Continuous E := by dsimp [E]; fun_prop
    have hi₁ : IntervalIntegrable (fun y : ℝ ↦ (unitStepDatum y : ℂ) * E y) volume 0 Real.pi :=
      (boundedVariationOn_complex_unitStepDatum.intervalIntegrable (by
        rw [Set.uIcc_of_le Real.pi_pos.le]
        exact fun y hy ↦ ⟨hy.1, by linarith [hy.2, Real.pi_pos]⟩)).mul_continuousOn
          hE_cont.continuousOn
    have hi₂ : IntervalIntegrable (fun y : ℝ ↦ (unitStepDatum y : ℂ) * E y)
        volume Real.pi (2 * Real.pi) :=
      (boundedVariationOn_complex_unitStepDatum.intervalIntegrable (by
        rw [Set.uIcc_of_le (by linarith [Real.pi_pos])]
        exact fun y hy ↦ ⟨by linarith [hy.1, Real.pi_pos], hy.2⟩)).mul_continuousOn
          hE_cont.continuousOn
    have hae₁ : ∀ᵐ y ∂volume, y ∈ Set.uIoc 0 Real.pi → (unitStepDatum y : ℂ) * E y = 0 := by
      rw [Set.uIoc_of_le Real.pi_pos.le]
      have hne : ∀ᵐ y ∂volume, y ≠ Real.pi := ae_iff.mpr (by simp)
      filter_upwards [hne] with y hy hmem
      have hlt : y < Real.pi := lt_of_le_of_ne hmem.2 hy
      simp [unitStepDatum_of_mem_Ico_zero_pi ⟨hmem.1.le, hlt⟩]
    have hae₂ : ∀ᵐ y ∂volume, y ∈ Set.uIoc Real.pi (2 * Real.pi) →
        (unitStepDatum y : ℂ) * E y = E y := by
      rw [Set.uIoc_of_le (by linarith [Real.pi_pos])]
      have hne : ∀ᵐ y ∂volume, y ≠ 2 * Real.pi := ae_iff.mpr (by simp)
      filter_upwards [hne] with y hy hmem
      have hlt : y < 2 * Real.pi := lt_of_le_of_ne hmem.2 hy
      simp [unitStepDatum_of_mem_Ico_pi_two_pi ⟨hmem.1.le, hlt⟩]
    rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂,
      intervalIntegral.integral_congr_ae hae₁, intervalIntegral.integral_congr_ae hae₂,
      intervalIntegral.integral_zero, zero_add]
  have hrepr :
      symmFourierPartialSum (periodicFourierCoeff (fun t : ℝ ↦ (unitStepDatum t : ℂ))) M x =
        (1 / (2 * Real.pi : ℂ)) *
          ∫ s in (x - 2 * Real.pi)..(x - 2 * Real.pi + Real.pi),
            AddCircle.circleDirichletKernel (T := 2 * Real.pi) M (s : AddCircle (2 * Real.pi)) := by
    rw [symmFourierPartialSum_apply]
    have hterm (k : ℤ) :
        periodicFourierCoeff (fun t : ℝ ↦ (unitStepDatum t : ℂ)) k *
            Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) =
          (1 / (2 * Real.pi : ℂ)) *
            ∫ y in Real.pi..(2 * Real.pi),
              fourier k ((x - y : ℝ) : AddCircle (2 * Real.pi)) := by
      rw [hcoeff k, mul_assoc]
      congr 1
      rw [← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      rw [fourier_two_pi_apply, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, ← Finset.mul_sum]
    congr 1
    have hcont_k (k : ℤ) :
        Continuous (fun y : ℝ ↦
          fourier (T := 2 * Real.pi) k ((x - y : ℝ) : AddCircle (2 * Real.pi))) :=
      (fourier (T := 2 * Real.pi) k).continuous.comp
        ((AddCircle.continuous_mk' (2 * Real.pi)).comp (continuous_const.sub continuous_id))
    rw [← intervalIntegral.integral_finsetSum fun k _ ↦ (hcont_k k).intervalIntegrable _ _]
    have hD_eq :
        (∫ y in Real.pi..(2 * Real.pi),
            ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
              fourier (T := 2 * Real.pi) k ((x - y : ℝ) : AddCircle (2 * Real.pi))) =
          ∫ y in Real.pi..(2 * Real.pi),
            AddCircle.circleDirichletKernel (T := 2 * Real.pi) M
              ((x - y : ℝ) : AddCircle (2 * Real.pi)) :=
      intervalIntegral.integral_congr fun y _ ↦ by rw [AddCircle.circleDirichletKernel_def]
    rw [hD_eq]
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun s : ℝ ↦ AddCircle.circleDirichletKernel (T := 2 * Real.pi) M
        (s : AddCircle (2 * Real.pi))) x (a := Real.pi) (b := 2 * Real.pi)
    rw [show x - Real.pi = x - 2 * Real.pi + Real.pi by ring] at hcomp
    exact hcomp
  rw [hrepr, norm_mul, one_div, norm_inv]
  have hnorm2pi : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
    rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg Real.two_pi_pos.le]
  rw [hnorm2pi, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right
    (norm_integral_dirichletKernel_length_pi M (x - 2 * Real.pi)) Real.two_pi_pos.le

end

end Papers.arxiv_2309_14890
