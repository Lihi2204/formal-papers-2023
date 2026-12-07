module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Aguilar-Sanchez, J. A. Mendez-Bermudez,
   Jose M. Rodriguez, Jose M. Sigarreta, "Multiplicative topological indices: Analytical
   properties and application to random networks", arXiv:2306.02511,
   https://arxiv.org/abs/2306.02511. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Convexity and Mean Inequalities for Topological Index Bounds

Formalization of the analytic inequalities used to establish bounds between additive and
multiplicative topological indices:
1. A Jensen-type reflection inequality on probability spaces for convex functions on `[a, b]`.
2. Kober's lower and upper bounds between the squared sum of square roots, the sum, and the
   geometric mean of positive reals.
3. Petrović's weighted and unweighted inequalities for convex functions on `[0, a]`.

## Main declarations

- `Papers.«arxiv-2306.02511».jensen_reflection_integral_le`
- `Papers.«arxiv-2306.02511».kober_le_sq_sum_sqrt`
- `Papers.«arxiv-2306.02511».kober_sq_sum_sqrt_le`
- `Papers.«arxiv-2306.02511».weighted_petrovic_le`
- `Papers.«arxiv-2306.02511».unweighted_petrovic_le`

## Source correspondence

Corresponds to `multiplicative_v5.tex` (`arXiv:2306.02511v1`):
- `\label{t:Jensen3}` (Section 2, Theorem 2): `jensen_reflection_integral_le`.
- `\label{l:Kober}` (Section 2, Lemma 1): `kober_le_sq_sum_sqrt`, `kober_sq_sum_sqrt_le`.
- `\label{t:Petrovic0}` (Section 2, Theorem 5): `weighted_petrovic_le`.
- `\label{p:Petrovic0}` (Section 2, Proposition 6): `unweighted_petrovic_le`.
-/

@[expose] public section

open MeasureTheory Set
open scoped Finset

namespace Papers.arxiv_2306_02511

section JensenReflection

private lemma measurable_comp_convexOn_Icc {X : Type*} [MeasurableSpace X] {a b : ℝ}
    {f : X → ℝ} (hf_meas : Measurable f) (hf_mem : ∀ x, f x ∈ Icc a b)
    {φ : ℝ → ℝ} (hφ : ConvexOn ℝ (Icc a b) φ) :
    Measurable (φ ∘ f) := by
  refine measurable_of_Iio fun c ↦ ?_
  let S : Set ℝ := {t ∈ Icc a b | φ t < c}
  have hS_conv : Convex ℝ S := by
    intro x hx y hy u v hu hv huv
    refine ⟨(convex_Icc a b) hx.1 hy.1 hu hv huv, ?_⟩
    calc φ (u • x + v • y) ≤ u • φ x + v • φ y := hφ.2 hx.1 hy.1 hu hv huv
      _ = u * φ x + v * φ y := by rw [smul_eq_mul, smul_eq_mul]
      _ < u * c + v * c := by
          rcases hu.eq_or_lt with rfl | hu_pos
          · have hv1 : v = 1 := by linarith
            subst hv1; simpa using hy.2
          · rcases hv.eq_or_lt with rfl | hv_pos
            · have hu1 : u = 1 := by linarith
              subst hu1; simpa using hx.2
            · exact add_lt_add (mul_lt_mul_of_pos_left hx.2 hu_pos)
                (mul_lt_mul_of_pos_left hy.2 hv_pos)
      _ = c := by linear_combination c * huv
  have hpre : (φ ∘ f) ⁻¹' Iio c = f ⁻¹' S := by
    ext x
    simp [S, (hf_mem x).1, (hf_mem x).2]
  rw [hpre]
  exact hf_meas hS_conv.ordConnected.measurableSet

private lemma convexOn_Icc_bdd {a b : ℝ} (hab : a < b) {φ : ℝ → ℝ}
    (hφ : ConvexOn ℝ (Icc a b) φ) :
    ∃ C : ℝ, ∀ t ∈ Icc a b, ‖φ t‖ ≤ C := by
  have hba : 0 < b - a := sub_pos.mpr hab
  set M := max (φ a) (φ b)
  have hupper : ∀ t ∈ Icc a b, φ t ≤ M := by
    intro t ht
    set w₁ := (b - t) / (b - a)
    set w₂ := (t - a) / (b - a)
    have hw₁ : 0 ≤ w₁ := div_nonneg (sub_nonneg.mpr ht.2) hba.le
    have hw₂ : 0 ≤ w₂ := div_nonneg (sub_nonneg.mpr ht.1) hba.le
    have hw : w₁ + w₂ = 1 := by dsimp [w₁, w₂]; field_simp [hba.ne']; ring
    have hcomb : w₁ • a + w₂ • b = t := by
      dsimp [w₁, w₂]; field_simp [hba.ne']; ring
    have hcvx := @hφ.2 a (left_mem_Icc.mpr hab.le) b (right_mem_Icc.mpr hab.le) w₁ w₂ hw₁ hw₂ hw
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hcvx
    calc φ t ≤ w₁ * φ a + w₂ * φ b := hcvx
      _ ≤ w₁ * M + w₂ * M := add_le_add
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hw₁)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hw₂)
      _ = M := by linear_combination M * hw
  set m := (a + b) / 2
  have hm : m ∈ Icc a b := by dsimp [m]; constructor <;> linarith
  set L := 2 * φ m - M
  have hlower : ∀ t ∈ Icc a b, L ≤ φ t := by
    intro t ht
    have ht' : a + b - t ∈ Icc a b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hcomb : (1 / 2 : ℝ) • t + (1 / 2 : ℝ) • (a + b - t) = m := by
      dsimp [m]; ring
    have hcvx := @hφ.2 t ht (a + b - t) ht' (1 / 2) (1 / 2) (by norm_num) (by norm_num)
      (by norm_num)
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hcvx
    have hup' := hupper (a + b - t) ht'
    dsimp [L]
    linarith
  refine ⟨max |M| |L|, fun t ht ↦ ?_⟩
  rw [Real.norm_eq_abs, abs_le]
  refine ⟨?_, ?_⟩
  · have h1 : -max |M| |L| ≤ -|L| := neg_le_neg (le_max_right _ _)
    have h2 : -|L| ≤ L := neg_abs_le L
    linarith [hlower t ht]
  · exact (hupper t ht).trans ((le_abs_self M).trans (le_max_left _ _))

private lemma convexOn_Icc_pointwise_reflection {a b : ℝ} (hab : a < b) {φ : ℝ → ℝ}
    (hφ : ConvexOn ℝ (Icc a b) φ) {t : ℝ} (ht : t ∈ Icc a b) :
    φ (a + b - t) + φ t ≤ φ a + φ b := by
  have hba : 0 < b - a := sub_pos.mpr hab
  set w₁ := (b - t) / (b - a)
  set w₂ := (t - a) / (b - a)
  have hw₁ : 0 ≤ w₁ := div_nonneg (sub_nonneg.mpr ht.2) hba.le
  have hw₂ : 0 ≤ w₂ := div_nonneg (sub_nonneg.mpr ht.1) hba.le
  have hw : w₁ + w₂ = 1 := by dsimp [w₁, w₂]; field_simp [hba.ne']; ring
  have hcomb₁ : w₁ • a + w₂ • b = t := by
    dsimp [w₁, w₂]; field_simp [hba.ne']; ring
  have hcomb₂ : w₂ • a + w₁ • b = a + b - t := by
    dsimp [w₁, w₂]; field_simp [hba.ne']; ring
  have h1 := @hφ.2 a (left_mem_Icc.mpr hab.le) b (right_mem_Icc.mpr hab.le) w₁ w₂ hw₁ hw₂ hw
  have h2 := @hφ.2 a (left_mem_Icc.mpr hab.le) b (right_mem_Icc.mpr hab.le) w₂ w₁ hw₂ hw₁
    (by linarith)
  rw [hcomb₁, smul_eq_mul, smul_eq_mul] at h1
  rw [hcomb₂, smul_eq_mul, smul_eq_mul] at h2
  calc φ (a + b - t) + φ t ≤ (w₂ * φ a + w₁ * φ b) + (w₁ * φ a + w₂ * φ b) := add_le_add h2 h1
    _ = (w₁ + w₂) * (φ a + φ b) := by ring
    _ = φ a + φ b := by rw [hw, one_mul]

private lemma convexOn_Icc_supporting_line {a b : ℝ} {φ : ℝ → ℝ}
    (hφ : ConvexOn ℝ (Icc a b) φ) {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo a b) :
    ∃ c : ℝ, ∀ t ∈ Icc a b, φ x₀ + c * (t - x₀) ≤ φ t := by
  let S : Set ℝ := {s : ℝ | ∃ y ∈ Icc a b, y < x₀ ∧ s = (φ x₀ - φ y) / (x₀ - y)}
  have hSne : S.Nonempty :=
    ⟨(φ x₀ - φ a) / (x₀ - a), a, ⟨le_rfl, (hx₀.1.trans hx₀.2).le⟩, hx₀.1, rfl⟩
  have hSbdd : BddAbove S := by
    refine ⟨(φ b - φ x₀) / (b - x₀), ?_⟩
    rintro s ⟨y, hy, hyx, rfl⟩
    have hbb : b ∈ Icc a b := ⟨(hx₀.1.trans hx₀.2).le, le_rfl⟩
    exact hφ.slope_mono_adjacent hy hbb hyx hx₀.2
  refine ⟨sSup S, fun t ht ↦ ?_⟩
  rcases lt_trichotomy t x₀ with htx | rfl | hxt
  · have hle : (φ x₀ - φ t) / (x₀ - t) ≤ sSup S :=
      le_csSup hSbdd ⟨t, ht, htx, rfl⟩
    have hpos : 0 < x₀ - t := sub_pos.mpr htx
    have hmul := (div_le_iff₀ hpos).mp hle
    linarith
  · simp
  · have hle : sSup S ≤ (φ t - φ x₀) / (t - x₀) := by
      refine csSup_le hSne ?_
      rintro s ⟨y, hy, hyx, rfl⟩
      exact hφ.slope_mono_adjacent hy ht hyx hxt
    have hpos : 0 < t - x₀ := sub_pos.mpr hxt
    have hmul := (le_div_iff₀ hpos).mp hle
    linarith

/-- **Jensen-type reflection inequality on probability spaces**: if `μ` is a probability measure
on `X`, `a ≤ b`, `f : X → ℝ` is measurable with values in `[a, b]`, and `φ` is convex on `[a, b]`,
then `f` and `φ ∘ f` are `μ`-integrable and
`φ (a + b - ∫ x, f x ∂μ) ≤ φ a + φ b - ∫ x, φ (f x) ∂μ`. -/
theorem jensen_reflection_integral_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {a b : ℝ} (hab : a ≤ b) {f : X → ℝ} (hf_meas : Measurable f)
    (hf_mem : ∀ x, f x ∈ Icc a b) {φ : ℝ → ℝ} (hφ : ConvexOn ℝ (Icc a b) φ) :
    Integrable f μ ∧ Integrable (φ ∘ f) μ ∧
      φ (a + b - ∫ x, f x ∂μ) ≤ φ a + φ b - ∫ x, φ (f x) ∂μ := by
  have hf_int : Integrable f μ := by
    refine (integrable_const (max |a| |b|)).mono' hf_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, ?_⟩
    · exact (neg_le_neg (le_max_left _ _)).trans ((neg_abs_le a).trans (hf_mem x).1)
    · exact (hf_mem x).2.trans ((le_abs_self b).trans (le_max_right _ _))
  rcases hab.eq_or_lt with rfl | hlt
  · have hfeq : ∀ x, f x = a := fun x ↦ le_antisymm (hf_mem x).2 (hf_mem x).1
    have hcomp : (φ ∘ f) = fun _ ↦ φ a := funext fun x ↦ by simp [hfeq x]
    have hcomp_int : Integrable (φ ∘ f) μ := by rw [hcomp]; exact integrable_const (φ a)
    have hint_f : ∫ x, f x ∂μ = a := by simp [hfeq]
    have hint_comp : ∫ x, φ (f x) ∂μ = φ a := by simp [hfeq]
    refine ⟨hf_int, hcomp_int, ?_⟩
    rw [hint_f, hint_comp]
    ring_nf
    exact le_rfl
  · obtain ⟨C, hC⟩ := convexOn_Icc_bdd hlt hφ
    have hcomp_meas : Measurable (φ ∘ f) := measurable_comp_convexOn_Icc hf_meas hf_mem hφ
    have hcomp_int : Integrable (φ ∘ f) μ :=
      (integrable_const C).mono' hcomp_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ hC (f x) (hf_mem x))
    have hint_ge : a ≤ ∫ x, f x ∂μ := by
      calc a = ∫ _x, a ∂μ := by simp
        _ ≤ ∫ x, f x ∂μ := integral_mono (integrable_const a) hf_int fun x ↦ (hf_mem x).1
    have hint_le : ∫ x, f x ∂μ ≤ b := by
      calc ∫ x, f x ∂μ ≤ ∫ _x, b ∂μ :=
            integral_mono hf_int (integrable_const b) fun x ↦ (hf_mem x).2
        _ = b := by simp
    set x₀ := a + b - ∫ x, f x ∂μ
    have hx₀_mem : x₀ ∈ Icc a b := ⟨by linarith, by linarith⟩
    refine ⟨hf_int, hcomp_int, ?_⟩
    rcases hx₀_mem.1.eq_or_lt with hxa | hxa_lt
    · have hint_eq_b : ∫ x, f x ∂μ = b := by dsimp [x₀] at hxa; linarith
      have hae_b : ∀ᵐ x ∂μ, f x = b := by
        have hnonneg : 0 ≤ᵐ[μ] fun x ↦ b - f x :=
          Filter.Eventually.of_forall fun x ↦ sub_nonneg.mpr (hf_mem x).2
        have hint0 : ∫ x, (b - f x) ∂μ = 0 := by
          rw [integral_sub (integrable_const b) hf_int, integral_const, probReal_univ,
            one_smul, hint_eq_b, sub_self]
        filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnonneg
          ((integrable_const b).sub hf_int)).mp hint0] with x hx
        simp only [Pi.zero_apply] at hx
        linarith
      have hint_comp_b : ∫ x, φ (f x) ∂μ = φ b := by
        calc ∫ x, φ (f x) ∂μ = ∫ _x, φ b ∂μ :=
              integral_congr_ae (hae_b.mono fun x hx ↦ by simp [hx])
          _ = φ b := by simp
      rw [← hxa, hint_comp_b]
      linarith
    · rcases hx₀_mem.2.eq_or_lt with hxb | hxb_lt
      · have hint_eq_a : ∫ x, f x ∂μ = a := by dsimp [x₀] at hxb; linarith
        have hae_a : ∀ᵐ x ∂μ, f x = a := by
          have hnonneg : 0 ≤ᵐ[μ] fun x ↦ f x - a :=
            Filter.Eventually.of_forall fun x ↦ sub_nonneg.mpr (hf_mem x).1
          have hint0 : ∫ x, (f x - a) ∂μ = 0 := by
            rw [integral_sub hf_int (integrable_const a), integral_const, probReal_univ,
              one_smul, hint_eq_a, sub_self]
          filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnonneg
            (hf_int.sub (integrable_const a))).mp hint0] with x hx
          simp only [Pi.zero_apply] at hx
          linarith
        have hint_comp_a : ∫ x, φ (f x) ∂μ = φ a := by
          calc ∫ x, φ (f x) ∂μ = ∫ _x, φ a ∂μ :=
                integral_congr_ae (hae_a.mono fun x hx ↦ by simp [hx])
            _ = φ a := by simp
        rw [hxb, hint_comp_a]
        linarith
      · obtain ⟨c, hc⟩ := convexOn_Icc_supporting_line hφ ⟨hxa_lt, hxb_lt⟩
        have hrefl_int : Integrable (fun x ↦ a + b - f x) μ :=
          (integrable_const (a + b)).sub hf_int
        have hcomp_refl_int : Integrable (fun x ↦ φ (a + b - f x)) μ := by
          have hmeas2 : Measurable (fun x ↦ φ (a + b - f x)) :=
            measurable_comp_convexOn_Icc (measurable_const.sub hf_meas)
              (fun x ↦ ⟨by dsimp only [Pi.sub_apply]; linarith [(hf_mem x).2],
                by dsimp only [Pi.sub_apply]; linarith [(hf_mem x).1]⟩) hφ
          exact (integrable_const C).mono' hmeas2.aestronglyMeasurable
            (Filter.Eventually.of_forall fun x ↦
              hC (a + b - f x) ⟨by linarith [(hf_mem x).2], by linarith [(hf_mem x).1]⟩)
        have hline_int : Integrable (fun x ↦ φ x₀ + c * (a + b - f x - x₀)) μ :=
          (integrable_const (φ x₀)).add
            ((hrefl_int.sub (integrable_const x₀)).const_mul c)
        have hstep1 : φ x₀ ≤ ∫ x, φ (a + b - f x) ∂μ := by
          have hint_eq : ∫ x, (φ x₀ + c * (a + b - f x - x₀)) ∂μ = φ x₀ := by
            rw [integral_add (f := fun _ ↦ φ x₀) (g := fun x ↦ c * (a + b - f x - x₀))
              (integrable_const (φ x₀)) ((hrefl_int.sub (integrable_const x₀)).const_mul c),
              integral_const_mul,
              integral_sub (f := fun x ↦ a + b - f x) (g := fun _ ↦ x₀)
                hrefl_int (integrable_const x₀),
              integral_sub (f := fun _ ↦ a + b) (g := f) (integrable_const (a + b)) hf_int]
            simp [x₀]
          calc φ x₀ = ∫ x, (φ x₀ + c * (a + b - f x - x₀)) ∂μ := hint_eq.symm
            _ ≤ ∫ x, φ (a + b - f x) ∂μ :=
                integral_mono hline_int hcomp_refl_int fun x ↦
                  hc (a + b - f x) ⟨by linarith [(hf_mem x).2], by linarith [(hf_mem x).1]⟩
        have hstep2 : ∫ x, φ (a + b - f x) ∂μ ≤ φ a + φ b - ∫ x, φ (f x) ∂μ := by
          have hsum_le : ∫ x, (φ (a + b - f x) + φ (f x)) ∂μ ≤ φ a + φ b := by
            calc ∫ x, (φ (a + b - f x) + φ (f x)) ∂μ
                ≤ ∫ _x, (φ a + φ b) ∂μ :=
                  integral_mono (hcomp_refl_int.add hcomp_int) (integrable_const _) fun x ↦
                    convexOn_Icc_pointwise_reflection hlt hφ (hf_mem x)
              _ = φ a + φ b := by simp
          rw [integral_add (f := fun x ↦ φ (a + b - f x)) (g := fun x ↦ φ (f x))
            hcomp_refl_int hcomp_int] at hsum_le
          linarith
        exact hstep1.trans hstep2

end JensenReflection

section Kober

private lemma prod_offDiag_mul_eq {ι : Type*} (s : Finset ι) (b : ι → ℝ) :
    ∏ p ∈ s.offDiag, b p.1 * b p.2 = (∏ j ∈ s, b j) ^ (2 * (s.card - 1)) := by
  classical
  rw [Finset.prod_mul_distrib]
  have h1 : ∏ p ∈ s.offDiag, b p.1 = (∏ j ∈ s, b j) ^ (s.card - 1) := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := fun p : ι × ι ↦ p.1) (t := s)
      (fun p hp ↦ (Finset.mem_offDiag.mp hp).1), ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hcard : #{p ∈ s.offDiag | p.1 = j} = s.card - 1 := by
      rw [← Finset.card_erase_of_mem hj]
      refine Finset.card_bij (fun p _ ↦ p.2)
        (fun p hp ↦ by
          rcases Finset.mem_filter.mp hp with ⟨hoff, rfl⟩
          rcases Finset.mem_offDiag.mp hoff with ⟨_, hp2, hne⟩
          exact Finset.mem_erase.mpr ⟨hne.symm, hp2⟩)
        (fun p₁ hp₁ p₂ hp₂ h2 ↦ by
          have h1 : p₁.1 = j := (Finset.mem_filter.mp hp₁).2
          have h1' : p₂.1 = j := (Finset.mem_filter.mp hp₂).2
          ext <;> simp [h1, h1', h2])
        (fun y hy ↦ ⟨(j, y), Finset.mem_filter.mpr
          ⟨Finset.mem_offDiag.mpr ⟨hj, (Finset.mem_erase.mp hy).2,
            (Finset.mem_erase.mp hy).1.symm⟩, rfl⟩, rfl⟩)
    rw [Finset.prod_congr rfl (fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]),
      Finset.prod_const, hcard]
  have h2 : ∏ p ∈ s.offDiag, b p.2 = (∏ j ∈ s, b j) ^ (s.card - 1) := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := fun p : ι × ι ↦ p.2) (t := s)
      (fun p hp ↦ (Finset.mem_offDiag.mp hp).2.1), ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hcard : #{p ∈ s.offDiag | p.2 = j} = s.card - 1 := by
      rw [← Finset.card_erase_of_mem hj]
      refine Finset.card_bij (fun p _ ↦ p.1)
        (fun p hp ↦ by
          rcases Finset.mem_filter.mp hp with ⟨hoff, rfl⟩
          rcases Finset.mem_offDiag.mp hoff with ⟨hp1, _, hne⟩
          exact Finset.mem_erase.mpr ⟨hne, hp1⟩)
        (fun p₁ hp₁ p₂ hp₂ h1 ↦ by
          have h2 : p₁.2 = j := (Finset.mem_filter.mp hp₁).2
          have h2' : p₂.2 = j := (Finset.mem_filter.mp hp₂).2
          ext <;> simp [h1, h2, h2'])
        (fun x hx ↦ ⟨(x, j), Finset.mem_filter.mpr
          ⟨Finset.mem_offDiag.mpr ⟨(Finset.mem_erase.mp hx).2, hj,
            (Finset.mem_erase.mp hx).1⟩, rfl⟩, rfl⟩)
    rw [Finset.prod_congr rfl (fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]),
      Finset.prod_const, hcard]
  rw [h1, h2, ← pow_add, two_mul]

private lemma sq_sum_eq_sum_sq_add_offDiag {ι : Type*} (s : Finset ι) (b : ι → ℝ) :
    (∑ j ∈ s, b j) ^ 2 = ∑ j ∈ s, b j ^ 2 + ∑ p ∈ s.offDiag, b p.1 * b p.2 := by
  classical
  rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
  rw [← Finset.sum_filter_add_sum_filter_not (s ×ˢ s) (fun p : ι × ι ↦ p.1 = p.2)
    (fun p ↦ b p.1 * b p.2)]
  congr 1
  · refine Finset.sum_bij (fun p _ ↦ p.1)
      (fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
      (fun p₁ hp₁ p₂ hp₂ h1 ↦ by
        have e1 : p₁.1 = p₁.2 := (Finset.mem_filter.mp hp₁).2
        have e2 : p₂.1 = p₂.2 := (Finset.mem_filter.mp hp₂).2
        ext <;> simp [h1, ← e1, ← e2])
      (fun j hj ↦ ⟨(j, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hj, hj⟩, rfl⟩, rfl⟩)
      (fun p hp ↦ by
        have e : p.1 = p.2 := (Finset.mem_filter.mp hp).2
        rw [← e, sq])
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext ⟨x, y⟩
    simp [Finset.mem_offDiag, and_assoc]

/-- **Kober's lower inequality**: for positive reals `a j` (`j ∈ s`) with `k = s.card`,
`∑ j ∈ s, a j + k (k - 1) (∏ j ∈ s, a j) ^ (1 / k) ≤ (∑ j ∈ s, √(a j)) ^ 2`. -/
theorem kober_le_sq_sum_sqrt {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha : ∀ j ∈ s, 0 < a j) :
    ∑ j ∈ s, a j +
      (s.card : ℝ) * ((s.card : ℝ) - 1) * (∏ j ∈ s, a j) ^ (1 / (s.card : ℝ)) ≤
      (∑ j ∈ s, Real.sqrt (a j)) ^ 2 := by
  classical
  rcases lt_trichotomy s.card 1 with hlt1 | heq1 | hgt1
  · rw [Finset.card_eq_zero.mp (Nat.lt_one_iff.mp hlt1)]
    simp
  · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp heq1
    simp [Real.sq_sqrt (ha j (Finset.mem_singleton_self j)).le]
  · have hcard2 : 2 ≤ s.card := Nat.succ_le_of_lt hgt1
    let b : ι → ℝ := fun j ↦ Real.sqrt (a j)
    have hb_pos : ∀ j ∈ s, 0 < b j := fun j hj ↦ Real.sqrt_pos.mpr (ha j hj)
    have hb_sq : ∀ j ∈ s, b j ^ 2 = a j := fun j hj ↦ Real.sq_sqrt (ha j hj).le
    have hsum_a : ∑ j ∈ s, a j = ∑ j ∈ s, b j ^ 2 :=
      Finset.sum_congr rfl fun j hj ↦ (hb_sq j hj).symm
    have hprod_a : ∏ j ∈ s, a j = (∏ j ∈ s, b j) ^ 2 := by
      rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl fun j hj ↦ (hb_sq j hj).symm
    set k : ℝ := (s.card : ℝ)
    have hk_ge2 : (2 : ℝ) ≤ k := by dsimp [k]; exact_mod_cast hcard2
    have hk_pos : 0 < k := by linarith
    have hk1_pos : 0 < k - 1 := by linarith
    have hoff_card : (s.offDiag.card : ℝ) = k * (k - 1) := by
      rw [Finset.offDiag_card, Nat.cast_sub (Nat.le_mul_self s.card), Nat.cast_mul]
      dsimp [k]; ring
    have hoff_pos : 0 < k * (k - 1) := mul_pos hk_pos hk1_pos
    have hamgm := Real.geom_mean_le_arith_mean s.offDiag (fun _ ↦ (1 : ℝ))
      (fun p ↦ b p.1 * b p.2)
      (fun _ _ ↦ zero_le_one)
      (by simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hoff_card]; exact hoff_pos)
      (fun p hp ↦ by
        rcases Finset.mem_offDiag.mp hp with ⟨hp1, hp2, _⟩
        exact mul_nonneg (hb_pos p.1 hp1).le (hb_pos p.2 hp2).le)
    simp only [Real.rpow_one, one_mul, Finset.sum_const, nsmul_eq_mul, mul_one,
      hoff_card] at hamgm
    rw [prod_offDiag_mul_eq] at hamgm
    set P := ∏ j ∈ s, b j
    have hP_pos : 0 < P := Finset.prod_pos hb_pos
    have hpow_eq : (P ^ (2 * (s.card - 1))) ^ (k * (k - 1))⁻¹ = (∏ j ∈ s, a j) ^ (1 / k) := by
      rw [hprod_a, ← Real.rpow_natCast P (2 * (s.card - 1)), ← Real.rpow_mul hP_pos.le,
        ← Real.rpow_natCast P 2, ← Real.rpow_mul hP_pos.le]
      congr 1
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ s.card), Nat.cast_one]
      change 2 * (k - 1) * (k * (k - 1))⁻¹ = 2 * (1 / k)
      field_simp [hk_pos.ne', hk1_pos.ne']
    rw [hpow_eq, le_div_iff₀ hoff_pos] at hamgm
    rw [sq_sum_eq_sum_sq_add_offDiag, ← hsum_a]
    linarith

/-- **Kober's upper inequality**: for positive reals `a j` (`j ∈ s`) with `k = s.card`,
`(∑ j ∈ s, √(a j)) ^ 2 ≤ (k - 1) ∑ j ∈ s, a j + k (∏ j ∈ s, a j) ^ (1 / k)`. -/
theorem kober_sq_sum_sqrt_le {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha : ∀ j ∈ s, 0 < a j) :
    (∑ j ∈ s, Real.sqrt (a j)) ^ 2 ≤
      ((s.card : ℝ) - 1) * ∑ j ∈ s, a j +
        (s.card : ℝ) * (∏ j ∈ s, a j) ^ (1 / (s.card : ℝ)) := by
  classical
  have hgen : ∀ (n : ℕ) (s : Finset ι), s.card = n → ∀ {a : ι → ℝ}, (∀ j ∈ s, 0 < a j) →
      (∑ j ∈ s, Real.sqrt (a j)) ^ 2 ≤
        ((s.card : ℝ) - 1) * ∑ j ∈ s, a j +
          (s.card : ℝ) * (∏ j ∈ s, a j) ^ (1 / (s.card : ℝ)) := by
    intro n
    induction n with
    | zero =>
      intro s hs _ _
      rw [Finset.card_eq_zero.mp hs]
      simp
    | succ m ih =>
      intro s hs a ha
      rcases eq_or_ne m 0 with rfl | hm0
      · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hs
        simp [Real.sq_sqrt (ha j (Finset.mem_singleton_self j)).le]
      · have hcard2 : 2 ≤ s.card := by omega
        let b : ι → ℝ := fun j ↦ Real.sqrt (a j)
        have hb_pos : ∀ j ∈ s, 0 < b j := fun j hj ↦ Real.sqrt_pos.mpr (ha j hj)
        have hb_sq : ∀ j ∈ s, b j ^ 2 = a j := fun j hj ↦ Real.sq_sqrt (ha j hj).le
        have hsum_a : ∑ j ∈ s, a j = ∑ j ∈ s, b j ^ 2 :=
          Finset.sum_congr rfl fun j hj ↦ (hb_sq j hj).symm
        have hprod_a : ∏ j ∈ s, a j = (∏ j ∈ s, b j) ^ 2 := by
          rw [← Finset.prod_pow]
          exact Finset.prod_congr rfl fun j hj ↦ (hb_sq j hj).symm
        have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨j₀, hj₀_mem, hj₀_min⟩ := Finset.exists_min_image s b hs_ne
        set s' := s.erase j₀
        have hs'_card_nat : s'.card = m := by
          rw [Finset.card_erase_of_mem hj₀_mem, hs, Nat.succ_sub_one]
        set k : ℝ := (s.card : ℝ)
        have hk_ge2 : (2 : ℝ) ≤ k := by dsimp [k]; exact_mod_cast hcard2
        have hk_pos : 0 < k := by linarith
        have hk1_pos : 0 < k - 1 := by linarith
        have hk2_nonneg : 0 ≤ k - 2 := by linarith
        have hs'_card : (s'.card : ℝ) = k - 1 := by
          rw [hs'_card_nat]; dsimp [k]; rw [hs, Nat.cast_succ]; ring
        set y := b j₀
        have hy_pos : 0 < y := hb_pos j₀ hj₀_mem
        set S' := ∑ j ∈ s', b j
        set Q' := ∑ j ∈ s', b j ^ 2
        set P' := ∏ j ∈ s', b j
        have hP'_pos : 0 < P' := Finset.prod_pos fun j hj ↦ hb_pos j (Finset.mem_of_mem_erase hj)
        set g := P' ^ (1 / (k - 1))
        have hg_pos : 0 < g := Real.rpow_pos_of_pos hP'_pos _
        have hih := ih s' hs'_card_nat (a := a)
          (fun j hj ↦ ha j (Finset.mem_of_mem_erase hj))
        have hsqrt_s' : ∑ j ∈ s', Real.sqrt (a j) = S' := rfl
        have hsum_s' : ∑ j ∈ s', a j = Q' :=
          Finset.sum_congr rfl fun j hj ↦ (hb_sq j (Finset.mem_of_mem_erase hj)).symm
        have hprod_s' : (∏ j ∈ s', a j) ^ (1 / (s'.card : ℝ)) = g ^ 2 := by
          have hp : ∏ j ∈ s', a j = P' ^ 2 := by
            rw [← Finset.prod_pow]
            exact Finset.prod_congr rfl fun j hj ↦ (hb_sq j (Finset.mem_of_mem_erase hj)).symm
          rw [hp, hs'_card, ← Real.rpow_natCast P' 2, ← Real.rpow_mul hP'_pos.le,
            ← Real.rpow_natCast g 2, ← Real.rpow_mul hP'_pos.le]
          congr 1; ring
        rw [hs'_card] at hih hprod_s'
        rw [hsqrt_s', hsum_s', hprod_s'] at hih
        have hcs : S' ^ 2 ≤ (k - 1) * Q' := by
          have h := Finset.sum_mul_sq_le_sq_mul_sq s' (fun _ ↦ (1 : ℝ)) b
          simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hs'_card] at h
          exact h
        have hamgm_s' := Real.geom_mean_le_arith_mean s' (fun _ ↦ (1 : ℝ)) b
          (fun _ _ ↦ zero_le_one)
          (by simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hs'_card]; exact hk1_pos)
          (fun j hj ↦ (hb_pos j (Finset.mem_of_mem_erase hj)).le)
        simp only [Real.rpow_one, one_mul, Finset.sum_const, nsmul_eq_mul, mul_one,
          hs'_card] at hamgm_s'
        rw [le_div_iff₀ hk1_pos, mul_comm, ← one_div] at hamgm_s'
        change (k - 1) * g ≤ S' at hamgm_s'
        have hy_le_g : y ≤ g := by
          have hprod_le : y ^ s'.card ≤ P' := by
            dsimp [P']
            have hsub : ∀ j ∈ s', y ≤ b j := fun j hj ↦ hj₀_min j (Finset.mem_of_mem_erase hj)
            revert hsub
            induction s' using Finset.induction_on with
            | empty => intro _; simp
            | @insert j t hj ih =>
              intro hsub
              rw [Finset.card_insert_of_notMem hj, pow_succ', Finset.prod_insert hj]
              exact mul_le_mul (hsub j (Finset.mem_insert_self j t))
                (ih (fun x hx ↦ hsub x (Finset.mem_insert_of_mem hx)))
                (pow_nonneg hy_pos.le _)
                (hy_pos.le.trans (hsub j (Finset.mem_insert_self j t)))
          have hy_rpow : (y ^ s'.card : ℝ) = y ^ (k - 1) := by
            rw [← Real.rpow_natCast, hs'_card]
          rw [hy_rpow] at hprod_le
          have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hy_pos.le _) hprod_le
            (one_div_nonneg.mpr hk1_pos.le)
          rw [← Real.rpow_mul hy_pos.le, mul_one_div_cancel hk1_pos.ne', Real.rpow_one] at hrpow
          exact hrpow
        have hsq_diff : (k - 1) * (g - y) ^ 2 ≤ Q' - 2 * y * S' + (k - 1) * y ^ 2 := by
          have hlin : 0 ≤ (k - 1) * (g - y) := mul_nonneg hk1_pos.le (sub_nonneg.mpr hy_le_g)
          have hlin2 : (k - 1) * (g - y) ≤ S' - (k - 1) * y := by linarith
          have hsq := pow_le_pow_left₀ hlin hlin2 2
          have hmul_cs : (S' - (k - 1) * y) ^ 2 ≤
              (k - 1) * (Q' - 2 * y * S' + (k - 1) * y ^ 2) := by nlinarith
          have hid : ((k - 1) * (g - y)) ^ 2 = (k - 1) * ((k - 1) * (g - y) ^ 2) := by ring
          rw [hid] at hsq
          exact (mul_le_mul_iff_of_pos_left hk1_pos).mp (hsq.trans hmul_cs)
        have hprod_a_eq : (∏ j ∈ s, a j) ^ (1 / k) = (y * g ^ (k - 1)) ^ (2 / k) := by
          have hP_eq : ∏ j ∈ s, b j = y * g ^ (k - 1) := by
            rw [← Finset.mul_prod_erase s b hj₀_mem]
            congr 1
            dsimp [g, P']
            rw [← Real.rpow_mul hP'_pos.le, one_div_mul_cancel hk1_pos.ne', Real.rpow_one]
          rw [hprod_a, hP_eq, ← Real.rpow_natCast (y * g ^ (k - 1)) 2,
            ← Real.rpow_mul (mul_nonneg hy_pos.le (Real.rpow_nonneg hg_pos.le _))]
          have hexp : ((2 : ℕ) : ℝ) * (1 / k) = 2 / k := by norm_num; ring
          rw [hexp]
        have hamgm_u := Real.geom_mean_le_arith_mean2_weighted
          (w₁ := (k - 2) / (2 * (k - 1))) (w₂ := k / (2 * (k - 1)))
          (p₁ := y ^ 2) (p₂ := (y * g ^ (k - 1)) ^ (2 / k))
          (div_nonneg hk2_nonneg (by positivity))
          (div_nonneg hk_pos.le (by positivity))
          (sq_nonneg y)
          (Real.rpow_nonneg (mul_nonneg hy_pos.le (Real.rpow_nonneg hg_pos.le _)) _)
          (by field_simp [hk1_pos.ne']; ring)
        have hgeom_u : (y ^ 2) ^ ((k - 2) / (2 * (k - 1))) *
            ((y * g ^ (k - 1)) ^ (2 / k)) ^ (k / (2 * (k - 1))) = g * y := by
          rw [Real.mul_rpow hy_pos.le (Real.rpow_nonneg hg_pos.le _),
            Real.mul_rpow (Real.rpow_nonneg hy_pos.le _)
              (Real.rpow_nonneg (Real.rpow_nonneg hg_pos.le _) _),
            ← Real.rpow_natCast y 2, ← Real.rpow_mul hy_pos.le,
            ← Real.rpow_mul hy_pos.le,
            ← Real.rpow_mul hg_pos.le, ← Real.rpow_mul hg_pos.le,
            ← mul_assoc, ← Real.rpow_add hy_pos]
          have hexp_y : ((2 : ℕ) : ℝ) * ((k - 2) / (2 * (k - 1))) +
              2 / k * (k / (2 * (k - 1))) = 1 := by
            norm_num
            field_simp [hk_pos.ne', hk1_pos.ne']
            ring
          have hexp_g : (k - 1) * (2 / k) * (k / (2 * (k - 1))) = 1 := by
            field_simp [hk_pos.ne', hk1_pos.ne']
          rw [hexp_y, hexp_g, Real.rpow_one, Real.rpow_one, mul_comm]
        rw [hgeom_u] at hamgm_u
        have hmul_u := mul_le_mul_of_nonneg_left hamgm_u (by positivity : (0 : ℝ) ≤ 2 * (k - 1))
        have hrhs_u : 2 * (k - 1) *
            ((k - 2) / (2 * (k - 1)) * y ^ 2 +
              k / (2 * (k - 1)) * (y * g ^ (k - 1)) ^ (2 / k)) =
            (k - 2) * y ^ 2 + k * (y * g ^ (k - 1)) ^ (2 / k) := by
          field_simp [hk1_pos.ne']
        rw [hrhs_u] at hmul_u
        have hsum_all : ∑ j ∈ s, Real.sqrt (a j) = y + S' :=
          (Finset.add_sum_erase s b hj₀_mem).symm
        have hsum_a_all : ∑ j ∈ s, a j = y ^ 2 + Q' := by
          rw [hsum_a]
          exact (Finset.add_sum_erase s (fun j ↦ b j ^ 2) hj₀_mem).symm
        rw [hsum_all, hsum_a_all, hprod_a_eq]
        change (y + S') ^ 2 ≤ (k - 1) * (y ^ 2 + Q') + k * (y * g ^ (k - 1)) ^ (2 / k)
        nlinarith
  exact hgen s.card s rfl ha

end Kober

section Petrovic

/-- **Petrović's weighted inequality**: if `φ` is convex on `[0, a]`, `w i ≥ 0`, `t i ∈ [0, a]`,
and `T = ∑ i ∈ s, t i * w i` satisfies `0 < T ≤ a` and `t j ≤ T` for all `j ∈ s`, then
`∑ i ∈ s, φ (t i) * w i ≤ φ T + (∑ i ∈ s, w i - 1) * φ 0`. -/
theorem weighted_petrovic_le {ι : Type*} (s : Finset ι) {a : ℝ} {φ : ℝ → ℝ}
    (hφ : ConvexOn ℝ (Icc 0 a) φ) {w t : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    (ht_mem : ∀ i ∈ s, t i ∈ Icc 0 a) (hsum_pos : 0 < ∑ i ∈ s, t i * w i)
    (hsum_le_a : ∑ i ∈ s, t i * w i ≤ a) (hsum_ge : ∀ j ∈ s, t j ≤ ∑ i ∈ s, t i * w i) :
    ∑ i ∈ s, φ (t i) * w i ≤
      φ (∑ i ∈ s, t i * w i) + (∑ i ∈ s, w i - 1) * φ 0 := by
  set T := ∑ i ∈ s, t i * w i with hT_def
  have hT_mem : T ∈ Icc 0 a := ⟨hsum_pos.le, hsum_le_a⟩
  have h0_mem : (0 : ℝ) ∈ Icc 0 a := ⟨le_rfl, hsum_pos.le.trans hsum_le_a⟩
  have hterm : ∀ j ∈ s, φ (t j) * w j ≤
      (t j * w j / T) * φ T + (w j - t j * w j / T) * φ 0 := by
    intro j hj
    have ha : 0 ≤ t j / T := div_nonneg (ht_mem j hj).1 hsum_pos.le
    have hb : 0 ≤ 1 - t j / T := sub_nonneg.mpr ((div_le_one hsum_pos).mpr (hsum_ge j hj))
    have hcomb : (t j / T) • T + (1 - t j / T) • (0 : ℝ) = t j := by
      simp only [smul_eq_mul, mul_zero, add_zero]
      exact div_mul_cancel₀ (t j) hsum_pos.ne'
    have hcvx := @hφ.2 T hT_mem 0 h0_mem (t j / T) (1 - t j / T) ha hb (by ring)
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hcvx
    have hmul := mul_le_mul_of_nonneg_right hcvx (hw j hj)
    have hrhs : ((t j / T) * φ T + (1 - t j / T) * φ 0) * w j =
        (t j * w j / T) * φ T + (w j - t j * w j / T) * φ 0 := by ring
    linarith
  calc ∑ j ∈ s, φ (t j) * w j
      ≤ ∑ j ∈ s, ((t j * w j / T) * φ T + (w j - t j * w j / T) * φ 0) :=
        Finset.sum_le_sum hterm
    _ = (∑ j ∈ s, t j * w j) / T * φ T +
          (∑ j ∈ s, w j - (∑ j ∈ s, t j * w j) / T) * φ 0 := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
          Finset.sum_sub_distrib, ← Finset.sum_div]
    _ = φ T + (∑ i ∈ s, w i - 1) * φ 0 := by
        simp only [← hT_def, div_self hsum_pos.ne', one_mul]

/-- **Petrović's unweighted inequality**: if `φ` is convex on `[0, a]` and `t i ∈ [0, a]` satisfy
`0 < ∑ i ∈ s, t i ≤ a`, then
`∑ i ∈ s, φ (t i) ≤ φ (∑ i ∈ s, t i) + ((s.card : ℝ) - 1) * φ 0`. -/
theorem unweighted_petrovic_le {ι : Type*} (s : Finset ι) {a : ℝ} {φ : ℝ → ℝ}
    (hφ : ConvexOn ℝ (Icc 0 a) φ) {t : ι → ℝ} (ht_mem : ∀ i ∈ s, t i ∈ Icc 0 a)
    (hsum_pos : 0 < ∑ i ∈ s, t i) (hsum_le_a : ∑ i ∈ s, t i ≤ a) :
    ∑ i ∈ s, φ (t i) ≤ φ (∑ i ∈ s, t i) + ((s.card : ℝ) - 1) * φ 0 := by
  have h := weighted_petrovic_le s hφ (w := fun _ ↦ (1 : ℝ)) (t := t)
    (fun _ _ ↦ zero_le_one) ht_mem
    (by simpa using hsum_pos)
    (by simpa using hsum_le_a)
    (fun j hj ↦ by
      simpa using Finset.single_le_sum (fun i hi ↦ (ht_mem i hi).1) hj)
  simpa [Finset.sum_const, nsmul_eq_mul] using h

end Petrovic

end Papers.arxiv_2306_02511
