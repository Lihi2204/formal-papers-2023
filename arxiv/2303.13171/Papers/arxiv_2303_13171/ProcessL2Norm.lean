module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Łukasz Stępień, "Adaptive step-size control
   for global approximation of SDEs driven by countably dimensional Wiener process",
   arXiv:2303.13171 (v1), https://arxiv.org/abs/2303.13171. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13171.Basic
public import Mathlib.MeasureTheory.Integral.Prod

import Mathlib.MeasureTheory.Function.L2Space

/-!
# Product $L^2(\Omega \times [0, T])$ Process Norm

This module formalizes the global product $L^2(\Omega \times [0, T])$ norm $\|X\|_2$ used
throughout Sections 1, 3, and 4 of Łukasz Stępień, *Adaptive step-size control for global
approximation of SDEs driven by countably dimensional Wiener process* (`arXiv:2303.13171`,
submitted 2023-03-23) under standard Lean axioms:

1. **Definitions (`l2ProcessNormSq`, `l2ProcessNorm`)**: defines
   $\|X\|_2^2 = \mathbb{E}\int_0^T |X(t)|^2\,\mathrm{d}t$ and $\|X\|_2 = (\|X\|_2^2)^{1/2}$.
2. **Fubini and pointwise-supremum bounds**: proves product-measure Fubini representations on
   $\Omega \times (0, T]$ and $\Omega \times [0, T]$, nonnegativity, symmetry, and the uniform
   slice bound $\|X\|_2 \le T^{1/2} B$ whenever $\mathbb{E}[X(t)^2] \le B^2$ on $(0, T]$.
3. **Minkowski and reverse triangle inequalities**: proves `l2ProcessNorm_add_le`,
   `l2ProcessNorm_sub_le`, and `l2ProcessNorm_sub_ge_abs_sub`.

## Main declarations

* `Papers.arxiv_2303_13171.l2ProcessNormSq`, `Papers.arxiv_2303_13171.l2ProcessNorm`,
  `Papers.arxiv_2303_13171.l2ProcessNormSq_def`, `Papers.arxiv_2303_13171.l2ProcessNorm_def`,
  `Papers.arxiv_2303_13171.l2ProcessNorm_nonneg`,
  `Papers.arxiv_2303_13171.l2ProcessNormSq_nonneg`,
  `Papers.arxiv_2303_13171.l2ProcessNorm_sq`,
  `Papers.arxiv_2303_13171.l2ProcessNormSq_eq_integral_prod`,
  `Papers.arxiv_2303_13171.l2ProcessNormSq_eq_integral_prod_Icc`,
  `Papers.arxiv_2303_13171.l2ProcessNormSq_le_of_forall_Ioc`,
  `Papers.arxiv_2303_13171.l2ProcessNorm_le_of_forall_Ioc`,
  `Papers.arxiv_2303_13171.l2ProcessNorm_sub_comm`,
  `Papers.arxiv_2303_13171.l2ProcessNorm_add_le`,
  `Papers.arxiv_2303_13171.l2ProcessNorm_sub_le`,
  `Papers.arxiv_2303_13171.l2ProcessNorm_sub_ge_abs_sub`.

## Source correspondence

* `main.tex` (`arXiv:2303.13171`, submitted 2023-03-23):
  * Section 1 (`\|X - Y\|_2`), Section 3, and Section 4.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2303_13171

section ProductL2Norm

/-- Squared product $L^2(\Omega \times [0, T])$ norm
$\mathbb{E}\int_0^T |X(t)|^2\,\mathrm{d}t$. -/
noncomputable def l2ProcessNormSq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (T : ℝ) (X : ℝ → Ω → ℝ) : ℝ :=
  ∫ ω, (∫ t in (0 : ℝ)..T, (X t ω) ^ 2) ∂P

/-- Definitional expansion of `l2ProcessNormSq`. -/
theorem l2ProcessNormSq_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (T : ℝ) (X : ℝ → Ω → ℝ) :
    l2ProcessNormSq P T X = ∫ ω, (∫ t in (0 : ℝ)..T, (X t ω) ^ 2) ∂P := by
  rfl

/-- Product $L^2(\Omega \times [0, T])$ norm
$\|X\|_2 = \left(\mathbb{E}\int_0^T |X(t)|^2\,\mathrm{d}t\right)^{1/2}$. -/
noncomputable def l2ProcessNorm {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (T : ℝ) (X : ℝ → Ω → ℝ) : ℝ :=
  Real.sqrt (l2ProcessNormSq P T X)

/-- Definitional expansion of `l2ProcessNorm`. -/
theorem l2ProcessNorm_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (T : ℝ) (X : ℝ → Ω → ℝ) :
    l2ProcessNorm P T X = Real.sqrt (l2ProcessNormSq P T X) := by
  rfl

/-- Nonnegativity of `l2ProcessNorm`. -/
theorem l2ProcessNorm_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (T : ℝ) (X : ℝ → Ω → ℝ) :
    0 ≤ l2ProcessNorm P T X :=
  Real.sqrt_nonneg _

/-- Nonnegativity of `l2ProcessNormSq` for `0 ≤ T`. -/
theorem l2ProcessNormSq_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {T : ℝ} (hT : 0 ≤ T) (X : ℝ → Ω → ℝ) :
    0 ≤ l2ProcessNormSq P T X := by
  rw [l2ProcessNormSq_def]
  exact integral_nonneg fun _ ↦ intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _

/-- Squaring `l2ProcessNorm` recovers `l2ProcessNormSq` for `0 ≤ T`. -/
theorem l2ProcessNorm_sq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {T : ℝ} (hT : 0 ≤ T) (X : ℝ → Ω → ℝ) :
    (l2ProcessNorm P T X) ^ 2 = l2ProcessNormSq P T X :=
  Real.sq_sqrt (l2ProcessNormSq_nonneg P hT X)

/-- Product-measure Fubini representation of `l2ProcessNormSq` on `Ω × (0, T]`. -/
theorem l2ProcessNormSq_eq_integral_prod {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [SFinite P] {T : ℝ} (hT : 0 ≤ T) {X : ℝ → Ω → ℝ}
    (hX : MemLp (fun p : Ω × ℝ ↦ X p.2 p.1) 2 (P.prod (volume.restrict (Ioc 0 T)))) :
    l2ProcessNormSq P T X = ∫ p, (X p.2 p.1) ^ 2 ∂(P.prod (volume.restrict (Ioc 0 T))) := by
  rw [l2ProcessNormSq_def, integral_prod _ hX.integrable_sq]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [intervalIntegral.integral_of_le hT]

/-- Product-measure Fubini representation of `l2ProcessNormSq` on `Ω × [0, T]`. -/
theorem l2ProcessNormSq_eq_integral_prod_Icc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [SFinite P] {T : ℝ} (hT : 0 ≤ T) {X : ℝ → Ω → ℝ}
    (hX : MemLp (fun p : Ω × ℝ ↦ X p.2 p.1) 2 (P.prod (volume.restrict (Icc 0 T)))) :
    l2ProcessNormSq P T X = ∫ p, (X p.2 p.1) ^ 2 ∂(P.prod (volume.restrict (Icc 0 T))) := by
  have hres : volume.restrict (Icc (0 : ℝ) T) = volume.restrict (Ioc (0 : ℝ) T) :=
    Measure.restrict_congr_set Ioc_ae_eq_Icc.symm
  rw [hres] at hX ⊢
  exact l2ProcessNormSq_eq_integral_prod hT hX

/-- Uniform time-slice bound on `l2ProcessNormSq`: if `∫ ω, (X t ω) ^ 2 ∂P ≤ B` on `(0, T]`, then
`l2ProcessNormSq P T X ≤ T * B`. -/
theorem l2ProcessNormSq_le_of_forall_Ioc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [SFinite P] {T B : ℝ} (hT : 0 ≤ T) {X : ℝ → Ω → ℝ}
    (hX : MemLp (fun p : Ω × ℝ ↦ X p.2 p.1) 2 (P.prod (volume.restrict (Ioc 0 T))))
    (hslice : ∀ t ∈ Ioc 0 T, ∫ ω, (X t ω) ^ 2 ∂P ≤ B) :
    l2ProcessNormSq P T X ≤ T * B := by
  rw [l2ProcessNormSq_eq_integral_prod hT hX, integral_prod_symm _ hX.integrable_sq]
  let ν : Measure ℝ := volume.restrict (Ioc 0 T)
  have hν_fin : IsFiniteMeasure ν := inferInstance
  have hint_const : Integrable (fun _ : ℝ ↦ B) ν := integrable_const B
  have hint_lhs : Integrable (fun t : ℝ ↦ ∫ ω, (X t ω) ^ 2 ∂P) ν :=
    hX.integrable_sq.integral_prod_right
  calc ∫ t, (∫ ω, (X t ω) ^ 2 ∂P) ∂ν
      ≤ ∫ _ : ℝ, B ∂ν := by
        refine integral_mono_ae hint_lhs hint_const ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact hslice t ht
    _ = T * B := by
        rw [integral_const, smul_eq_mul]
        simp [ν, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal hT]

/-- Uniform time-slice bound on `l2ProcessNorm`: if `∫ ω, (X t ω) ^ 2 ∂P ≤ B ^ 2` on `(0, T]`
with `0 ≤ B`, then `l2ProcessNorm P T X ≤ Real.sqrt T * B`. -/
theorem l2ProcessNorm_le_of_forall_Ioc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [SFinite P] {T B : ℝ} (hT : 0 ≤ T) (hB : 0 ≤ B) {X : ℝ → Ω → ℝ}
    (hX : MemLp (fun p : Ω × ℝ ↦ X p.2 p.1) 2 (P.prod (volume.restrict (Ioc 0 T))))
    (hslice : ∀ t ∈ Ioc 0 T, ∫ ω, (X t ω) ^ 2 ∂P ≤ B ^ 2) :
    l2ProcessNorm P T X ≤ Real.sqrt T * B := by
  calc l2ProcessNorm P T X = Real.sqrt (l2ProcessNormSq P T X) := rfl
    _ ≤ Real.sqrt (T * B ^ 2) := Real.sqrt_le_sqrt (l2ProcessNormSq_le_of_forall_Ioc hT hX hslice)
    _ = Real.sqrt T * B := by
        rw [Real.sqrt_mul hT, Real.sqrt_sq hB]

/-- Symmetry `l2ProcessNorm P T (X - Y) = l2ProcessNorm P T (Y - X)`. -/
theorem l2ProcessNorm_sub_comm {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (T : ℝ) (X Y : ℝ → Ω → ℝ) :
    l2ProcessNorm P T (fun t ω ↦ X t ω - Y t ω) =
      l2ProcessNorm P T (fun t ω ↦ Y t ω - X t ω) := by
  simp only [l2ProcessNorm_def, l2ProcessNormSq_def]
  congr 1
  refine integral_congr_ae (.of_forall fun _ ↦ ?_)
  refine intervalIntegral.integral_congr fun _ _ ↦ ?_
  ring

/-- Minkowski triangle inequality for `l2ProcessNorm` on `L²(Ω × (0, T])`. -/
theorem l2ProcessNorm_add_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [SFinite P] {T : ℝ} (hT : 0 ≤ T) {X Y : ℝ → Ω → ℝ}
    (hX : MemLp (fun p : Ω × ℝ ↦ X p.2 p.1) 2 (P.prod (volume.restrict (Ioc 0 T))))
    (hY : MemLp (fun p : Ω × ℝ ↦ Y p.2 p.1) 2 (P.prod (volume.restrict (Ioc 0 T)))) :
    l2ProcessNorm P T (fun t ω ↦ X t ω + Y t ω) ≤
      l2ProcessNorm P T X + l2ProcessNorm P T Y := by
  set μ : Measure (Ω × ℝ) := P.prod (volume.restrict (Ioc 0 T))
  have hXY : MemLp (fun p : Ω × ℝ ↦ X p.2 p.1 + Y p.2 p.1) 2 μ := hX.add hY
  set a : ℝ := l2ProcessNorm P T X
  set b : ℝ := l2ProcessNorm P T Y
  have ha_nn : 0 ≤ a := l2ProcessNorm_nonneg P T X
  have hb_nn : 0 ≤ b := l2ProcessNorm_nonneg P T Y
  have ha_sq : a ^ 2 = ∫ p, (X p.2 p.1) ^ 2 ∂μ := by
    rw [l2ProcessNorm_sq P hT X, l2ProcessNormSq_eq_integral_prod hT hX]
  have hb_sq : b ^ 2 = ∫ p, (Y p.2 p.1) ^ 2 ∂μ := by
    rw [l2ProcessNorm_sq P hT Y, l2ProcessNormSq_eq_integral_prod hT hY]
  have hab_sq : (l2ProcessNorm P T (fun t ω ↦ X t ω + Y t ω)) ^ 2 ≤ (a + b) ^ 2 := by
    rw [l2ProcessNorm_sq P hT _, l2ProcessNormSq_eq_integral_prod hT hXY]
    change ∫ p, (X p.2 p.1 + Y p.2 p.1) ^ 2 ∂μ ≤ (a + b) ^ 2
    have hmul_int : Integrable (fun p : Ω × ℝ ↦ X p.2 p.1 * Y p.2 p.1) μ :=
      hX.integrable_mul hY
    have hsum_int : Integrable (fun p : Ω × ℝ ↦
        (X p.2 p.1) ^ 2 + (2 * (X p.2 p.1 * Y p.2 p.1) + (Y p.2 p.1) ^ 2)) μ :=
      hX.integrable_sq.add ((hmul_int.const_mul 2).add hY.integrable_sq)
    have hint_split : ∫ p, (X p.2 p.1 + Y p.2 p.1) ^ 2 ∂μ =
        a ^ 2 + (2 * ∫ p, X p.2 p.1 * Y p.2 p.1 ∂μ + b ^ 2) := by
      have hexp : (fun p : Ω × ℝ ↦ (X p.2 p.1 + Y p.2 p.1) ^ 2) =
          fun p ↦ (X p.2 p.1) ^ 2 + (2 * (X p.2 p.1 * Y p.2 p.1) + (Y p.2 p.1) ^ 2) := by
        ext p; ring
      have h1 := integral_add (μ := μ) hX.integrable_sq
        ((hmul_int.const_mul 2).add hY.integrable_sq)
      have h2 := integral_add (μ := μ) (hmul_int.const_mul 2) hY.integrable_sq
      dsimp only [Pi.add_apply] at h1 h2
      rw [hexp, h1, h2, integral_const_mul, ← ha_sq, ← hb_sq]
    rw [hint_split]
    rcases eq_or_lt_of_le ha_nn with ha0 | ha_pos
    · have hX0 : (fun p : Ω × ℝ ↦ (X p.2 p.1) ^ 2) =ᵐ[μ] 0 := by
        rw [← integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hX.integrable_sq, ← ha_sq,
          ← ha0]
        ring
      have hcross0 : ∫ p, X p.2 p.1 * Y p.2 p.1 ∂μ = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hX0] with p hp
        have hxp : X p.2 p.1 = 0 := sq_eq_zero_iff.mp hp
        simp [hxp]
      rw [← ha0, hcross0]
      nlinarith
    · rcases eq_or_lt_of_le hb_nn with hb0 | hb_pos
      · have hY0 : (fun p : Ω × ℝ ↦ (Y p.2 p.1) ^ 2) =ᵐ[μ] 0 := by
          rw [← integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hY.integrable_sq, ← hb_sq,
            ← hb0]
          ring
        have hcross0 : ∫ p, X p.2 p.1 * Y p.2 p.1 ∂μ = 0 := by
          refine integral_eq_zero_of_ae ?_
          filter_upwards [hY0] with p hp
          have hyp : Y p.2 p.1 = 0 := sq_eq_zero_iff.mp hp
          simp [hyp]
        rw [← hb0, hcross0]
        nlinarith
      · have hyoung : 2 * ∫ p, X p.2 p.1 * Y p.2 p.1 ∂μ ≤
            (b / a) * (∫ p, (X p.2 p.1) ^ 2 ∂μ) + (a / b) * (∫ p, (Y p.2 p.1) ^ 2 ∂μ) := by
          rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
            ← integral_add (hX.integrable_sq.const_mul _) (hY.integrable_sq.const_mul _)]
          refine integral_mono (hmul_int.const_mul 2)
            ((hX.integrable_sq.const_mul _).add (hY.integrable_sq.const_mul _)) fun p ↦ ?_
          dsimp only [Pi.add_apply]
          have hprod_pos : 0 < a * b := mul_pos ha_pos hb_pos
          have hnonneg : 0 ≤ (b * X p.2 p.1 - a * Y p.2 p.1) ^ 2 / (a * b) :=
            div_nonneg (sq_nonneg _) hprod_pos.le
          have hid_eq : (b / a) * (X p.2 p.1) ^ 2 + (a / b) * (Y p.2 p.1) ^ 2 -
              2 * (X p.2 p.1 * Y p.2 p.1) =
              (b * X p.2 p.1 - a * Y p.2 p.1) ^ 2 / (a * b) := by
            field_simp [ha_pos.ne', hb_pos.ne']
            ring
          linarith
        rw [← ha_sq, ← hb_sq] at hyoung
        have hba : (b / a) * a ^ 2 = a * b := by field_simp [ha_pos.ne']
        have hab : (a / b) * b ^ 2 = a * b := by field_simp [hb_pos.ne']
        linarith
  nlinarith [l2ProcessNorm_nonneg P T (fun t ω ↦ X t ω + Y t ω)]

/-- Triangle inequality for differences in `l2ProcessNorm`. -/
theorem l2ProcessNorm_sub_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [SFinite P] {T : ℝ} (hT : 0 ≤ T) {X Y Z : ℝ → Ω → ℝ}
    (hXY : MemLp (fun p : Ω × ℝ ↦ X p.2 p.1 - Y p.2 p.1) 2 (P.prod (volume.restrict (Ioc 0 T))))
    (hYZ : MemLp (fun p : Ω × ℝ ↦ Y p.2 p.1 - Z p.2 p.1) 2 (P.prod (volume.restrict (Ioc 0 T)))) :
    l2ProcessNorm P T (fun t ω ↦ X t ω - Z t ω) ≤
      l2ProcessNorm P T (fun t ω ↦ X t ω - Y t ω) +
        l2ProcessNorm P T (fun t ω ↦ Y t ω - Z t ω) := by
  have heq : (fun t ω ↦ X t ω - Z t ω) =
      fun t ω ↦ (X t ω - Y t ω) + (Y t ω - Z t ω) := by
    ext t ω; ring
  rw [heq]
  exact l2ProcessNorm_add_le hT hXY hYZ

/-- Reverse triangle inequality `|‖X - Z‖₂ - ‖Y - Z‖₂| ≤ ‖X - Y‖₂` for `l2ProcessNorm`. -/
theorem l2ProcessNorm_sub_ge_abs_sub {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [SFinite P] {T : ℝ} (hT : 0 ≤ T) {X Y Z : ℝ → Ω → ℝ}
    (hXY : MemLp (fun p : Ω × ℝ ↦ X p.2 p.1 - Y p.2 p.1) 2 (P.prod (volume.restrict (Ioc 0 T))))
    (hYZ : MemLp (fun p : Ω × ℝ ↦ Y p.2 p.1 - Z p.2 p.1) 2 (P.prod (volume.restrict (Ioc 0 T)))) :
    |l2ProcessNorm P T (fun t ω ↦ X t ω - Z t ω) -
        l2ProcessNorm P T (fun t ω ↦ Y t ω - Z t ω)| ≤
      l2ProcessNorm P T (fun t ω ↦ X t ω - Y t ω) := by
  have hYX : MemLp (fun p : Ω × ℝ ↦ Y p.2 p.1 - X p.2 p.1) 2
      (P.prod (volume.restrict (Ioc 0 T))) := by
    have heq : (fun p : Ω × ℝ ↦ Y p.2 p.1 - X p.2 p.1) =
        -(fun p : Ω × ℝ ↦ X p.2 p.1 - Y p.2 p.1) := by
      ext p; simp
    rw [heq]
    exact hXY.neg
  have hXZ : MemLp (fun p : Ω × ℝ ↦ X p.2 p.1 - Z p.2 p.1) 2
      (P.prod (volume.restrict (Ioc 0 T))) := by
    have heq : (fun p : Ω × ℝ ↦ X p.2 p.1 - Z p.2 p.1) =
        (fun p : Ω × ℝ ↦ X p.2 p.1 - Y p.2 p.1) + (fun p : Ω × ℝ ↦ Y p.2 p.1 - Z p.2 p.1) := by
      ext p; simp
    rw [heq]
    exact hXY.add hYZ
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · linarith [l2ProcessNorm_sub_le hT hXY hYZ]
  · have h2 := l2ProcessNorm_sub_le hT hYX hXZ
    rw [l2ProcessNorm_sub_comm P T Y X] at h2
    linarith

end ProductL2Norm

end Papers.arxiv_2303_13171
