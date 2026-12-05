module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muneya Matsui, Toshiro Watanabe, "On
   convolution closure properties of subexponentiality approaching from densities",
   arXiv:2308.16727, https://arxiv.org/abs/2308.16727. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.ExtremeValue.Subexponential.Defs

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Piecewise-Linear Block Density Helpers for `arXiv:2308.16727`

Reusable paper-internal helper toolkit for continuous piecewise-linear densities supported on
$[0, \infty)$ constructed on strictly increasing exponential blocks $(a_n, a_{n+1}]$ in Section 3
of Muneya Matsui and Toshiro Watanabe, *On convolution closure properties of subexponentiality
approaching from densities* (`arXiv:2308.16727`).

## Main declarations

* **Segment linear interpolation**: `segLerp`, `segLerp_def`, `segLerp_left`, `segLerp_right`,
  `segLerp_const`, `continuous_segLerp`, `measurable_segLerp`, `segLerp_ge_min`, `segLerp_le_max`,
  `segLerp_nonneg`, `segLerp_pos`, `segLerp_antitoneOn`, `segLerp_monotoneOn`,
  `abs_segLerp_sub_le`, `integrableOn_segLerp_Icc`, `integrableOn_segLerp_Ioc`,
  `setIntegral_Ioc_segLerp`, `setIntegral_Icc_segLerp`, `segLerp_add_half`.
* **Normalization & block integrability**: `normalizeDensity`, `normalizeDensity_def`,
  `normalizeDensity_eq_const_mul`, `normalizeDensity_zero`, `normalizeDensity_nonneg`,
  `normalizeDensity_pos`, `isPosProbDensity_normalizeDensity`, `setIntegral_Ioc_le_integral`,
  `integral_pos_of_setIntegral_Ioc_pos`, `exists_block_mem_Ioc`, `integrable_of_block_sum`,
  `integral_eq_init_add_tsum`, `isProbDensity_of_block_sum`,
  `isLongTailedFn_normalizeDensity_iff`, `isInsensitive_normalizeDensity_iff`,
  `isAlmostDecreasing_normalizeDensity_iff`, `isAsymptoticNonIncreasing_normalizeDensity_iff`,
  `tendsto_middle_normalizeDensity`.
* **Local Lipschitz & slope-ratio criteria**: `abs_sub_le_of_Icc_union`,
  `isLongTailedFn_of_block_lipschitz`, `isInsensitive_of_block_lipschitz`.
* **Subexponentiality & non-subexponentiality criteria on $\mathbb{R}_+$**:
  `isSubexpDensity_of_insensitive_and_middle`, `not_isSubexpDensity_of_tendsto_atTop`,
  `not_isSubexpDensity_of_subinterval_lb`, `ellFn`, `ellFn_def`, `ellFn_zero_left`, `ellFn_exp`,
  `ellFn_nonneg`, `ellFn_pos`, `antitoneOn_ellFn_Ioi_one`, `antitoneOn_ellFn`,
  `upperEnvelope_bound_middle_integral`, `eventually_upperEnvelope_bound_middle_integral`,
  `not_isAlmostDecreasing_of_ratio_atTop`.

## Source correspondence

Supports the piecewise-linear density constructions and verification steps across Section 3
(Examples 1, 2, 3, 4, and 6) of `main.tex` (`arXiv:2308.16727`).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory Filter Set
open scoped Topology Convolution ENNReal MeasureTheory

namespace Papers.arxiv_2308_16727

/-! ### 1. Segment Linear Interpolation (`segLerp`) -/

section SegLerp

/-- Affine linear interpolation between `(a, va)` and `(b, vb)` evaluated at `x`. -/
noncomputable def segLerp (a b va vb x : ℝ) : ℝ :=
  va + (vb - va) / (b - a) * (x - a)

theorem segLerp_def (a b va vb x : ℝ) :
    segLerp a b va vb x = va + (vb - va) / (b - a) * (x - a) := by
  rfl

@[simp] theorem segLerp_left (a b va vb : ℝ) : segLerp a b va vb a = va := by
  simp [segLerp_def]

theorem segLerp_right {a b : ℝ} (hab : a ≠ b) (va vb : ℝ) : segLerp a b va vb b = vb := by
  rw [segLerp_def, div_mul_cancel₀ _ (sub_ne_zero.mpr hab.symm), add_sub_cancel]

@[simp] theorem segLerp_const (a b v x : ℝ) : segLerp a b v v x = v := by
  simp [segLerp_def]

/-- `segLerp a b va vb` is continuous on `ℝ`. -/
theorem continuous_segLerp (a b va vb : ℝ) : Continuous (segLerp a b va vb) := by
  have h : segLerp a b va vb = fun x ↦ va + (vb - va) / (b - a) * (x - a) := by
    ext x
    exact segLerp_def a b va vb x
  rw [h]
  fun_prop

/-- `segLerp a b va vb` is Borel measurable on `ℝ`. -/
theorem measurable_segLerp (a b va vb : ℝ) : Measurable (segLerp a b va vb) :=
  (continuous_segLerp a b va vb).measurable

private lemma segLerp_eq_convex {a b : ℝ} (hab : a < b) (va vb x : ℝ) :
    segLerp a b va vb x =
      ((b - x) / (b - a)) * va + ((x - a) / (b - a)) * vb := by
  have hne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  rw [segLerp_def]
  field_simp [hne]
  ring

private lemma convex_weights_sum {a b x : ℝ} (hab : a < b) :
    (b - x) / (b - a) + (x - a) / (b - a) = 1 := by
  rw [← add_div, sub_add_sub_cancel, div_self (sub_pos.mpr hab).ne']

/-- On `[a, b]` (`a < b`), `segLerp a b va vb x` is bounded below by `min va vb`. -/
theorem segLerp_ge_min {a b va vb x : ℝ} (hab : a < b) (hx : x ∈ Icc a b) :
    min va vb ≤ segLerp a b va vb x := by
  rw [segLerp_eq_convex hab]
  have hba : 0 < b - a := sub_pos.mpr hab
  have h1 : 0 ≤ (b - x) / (b - a) := div_nonneg (sub_nonneg.mpr hx.2) hba.le
  have h2 : 0 ≤ (x - a) / (b - a) := div_nonneg (sub_nonneg.mpr hx.1) hba.le
  calc min va vb = ((b - x) / (b - a) + (x - a) / (b - a)) * min va vb := by
        rw [convex_weights_sum hab, one_mul]
    _ = ((b - x) / (b - a)) * min va vb + ((x - a) / (b - a)) * min va vb := add_mul _ _ _
    _ ≤ ((b - x) / (b - a)) * va + ((x - a) / (b - a)) * vb :=
      add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) h1)
        (mul_le_mul_of_nonneg_left (min_le_right _ _) h2)

/-- On `[a, b]` (`a < b`), `segLerp a b va vb x` is bounded above by `max va vb`. -/
theorem segLerp_le_max {a b va vb x : ℝ} (hab : a < b) (hx : x ∈ Icc a b) :
    segLerp a b va vb x ≤ max va vb := by
  rw [segLerp_eq_convex hab]
  have hba : 0 < b - a := sub_pos.mpr hab
  have h1 : 0 ≤ (b - x) / (b - a) := div_nonneg (sub_nonneg.mpr hx.2) hba.le
  have h2 : 0 ≤ (x - a) / (b - a) := div_nonneg (sub_nonneg.mpr hx.1) hba.le
  calc ((b - x) / (b - a)) * va + ((x - a) / (b - a)) * vb
      ≤ ((b - x) / (b - a)) * max va vb + ((x - a) / (b - a)) * max va vb :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) h1)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) h2)
    _ = ((b - x) / (b - a) + (x - a) / (b - a)) * max va vb := (add_mul _ _ _).symm
    _ = max va vb := by rw [convex_weights_sum hab, one_mul]

/-- If both endpoint values are nonnegative, `segLerp a b va vb` is nonnegative on `[a, b]`. -/
theorem segLerp_nonneg {a b va vb x : ℝ} (hab : a < b) (hva : 0 ≤ va) (hvb : 0 ≤ vb)
    (hx : x ∈ Icc a b) : 0 ≤ segLerp a b va vb x :=
  (le_min hva hvb).trans (segLerp_ge_min hab hx)

/-- If both endpoint values are strictly positive, `segLerp a b va vb` is positive on `[a, b]`. -/
theorem segLerp_pos {a b va vb x : ℝ} (hab : a < b) (hva : 0 < va) (hvb : 0 < vb)
    (hx : x ∈ Icc a b) : 0 < segLerp a b va vb x :=
  (lt_min hva hvb).trans_le (segLerp_ge_min hab hx)

/-- When `a < b` and `vb ≤ va`, `segLerp a b va vb` is antitone on `[a, b]`. -/
theorem segLerp_antitoneOn {a b va vb : ℝ} (hab : a < b) (hv : vb ≤ va) :
    AntitoneOn (segLerp a b va vb) (Icc a b) := by
  intro x _ y _ hxy
  rw [segLerp_def, segLerp_def]
  have hslope : (vb - va) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hv)
    (sub_pos.mpr hab).le
  exact add_le_add le_rfl (mul_le_mul_of_nonpos_left (sub_le_sub_right hxy a) hslope)

/-- When `a < b` and `va ≤ vb`, `segLerp a b va vb` is monotone on `[a, b]`. -/
theorem segLerp_monotoneOn {a b va vb : ℝ} (hab : a < b) (hv : va ≤ vb) :
    MonotoneOn (segLerp a b va vb) (Icc a b) := by
  intro x _ y _ hxy
  rw [segLerp_def, segLerp_def]
  have hslope : 0 ≤ (vb - va) / (b - a) := div_nonneg (sub_nonneg.mpr hv) (sub_pos.mpr hab).le
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub_right hxy a) hslope)

/-- Exact Lipschitz bound for `segLerp a b va vb` with slope constant `|(vb - va) / (b - a)|`. -/
theorem abs_segLerp_sub_le (a b va vb x y : ℝ) :
    |segLerp a b va vb x - segLerp a b va vb y| ≤ |(vb - va) / (b - a)| * |x - y| := by
  have h : segLerp a b va vb x - segLerp a b va vb y = (vb - va) / (b - a) * (x - y) := by
    rw [segLerp_def, segLerp_def]
    ring
  rw [h, abs_mul]

/-- `segLerp a b va vb` is Lebesgue integrable on `[a, b]`. -/
theorem integrableOn_segLerp_Icc (a b va vb : ℝ) :
    IntegrableOn (segLerp a b va vb) (Icc a b) volume :=
  (continuous_segLerp a b va vb).continuousOn.integrableOn_Icc

/-- `segLerp a b va vb` is Lebesgue integrable on `(a, b]`. -/
theorem integrableOn_segLerp_Ioc (a b va vb : ℝ) :
    IntegrableOn (segLerp a b va vb) (Ioc a b) volume :=
  (integrableOn_segLerp_Icc a b va vb).mono_set Ioc_subset_Icc_self

/-- Exact trapezoid integral of `segLerp a b va vb` over `(a, b]` for `a < b`. -/
theorem setIntegral_Ioc_segLerp {a b : ℝ} (hab : a < b) (va vb : ℝ) :
    ∫ x in Ioc a b, segLerp a b va vb x = (va + vb) * (b - a) / 2 := by
  rw [← intervalIntegral.integral_of_le hab.le]
  let F : ℝ → ℝ := fun x ↦ va * (x - a) + (vb - va) / (b - a) * ((x - a) ^ 2 / 2)
  have hderiv : ∀ x ∈ uIcc a b, HasDerivAt F (segLerp a b va vb x) x := by
    intro x _
    have h1 : HasDerivAt (fun t ↦ t - a) 1 x := (hasDerivAt_id x).sub_const a
    have h2 : HasDerivAt (fun t ↦ va * (t - a)) (va * 1) x := h1.const_mul va
    have h3 : HasDerivAt (fun t ↦ (t - a) ^ 2 / 2) ((2 * (x - a) ^ 1 * 1) / 2) x :=
      (h1.pow 2).div_const 2
    have h4 : HasDerivAt (fun t ↦ (vb - va) / (b - a) * ((t - a) ^ 2 / 2))
        ((vb - va) / (b - a) * ((2 * (x - a) ^ 1 * 1) / 2)) x := h3.const_mul _
    convert h2.add h4 using 1
    rw [segLerp_def]
    ring
  have hint : IntervalIntegrable (segLerp a b va vb) volume a b :=
    (continuous_segLerp a b va vb).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  dsimp only [F]
  field_simp [hne]
  ring

/-- Exact trapezoid integral of `segLerp a b va vb` over `[a, b]` for `a < b`. -/
theorem setIntegral_Icc_segLerp {a b : ℝ} (hab : a < b) (va vb : ℝ) :
    ∫ x in Icc a b, segLerp a b va vb x = (va + vb) * (b - a) / 2 := by
  rw [integral_Icc_eq_integral_Ioc, setIntegral_Ioc_segLerp hab va vb]

/-- Pointwise average of two `segLerp` segments on `[a, b]` equals `segLerp` of the averaged
endpoint values. -/
theorem segLerp_add_half (a b va₁ vb₁ va₂ vb₂ x : ℝ) :
    (segLerp a b va₁ vb₁ x + segLerp a b va₂ vb₂ x) / 2 =
      segLerp a b ((va₁ + va₂) / 2) ((vb₁ + vb₂) / 2) x := by
  rw [segLerp_def, segLerp_def, segLerp_def]
  ring

end SegLerp

/-! ### 2. Normalization & Block Integrability (`normalizeDensity`) -/

section Normalization

/-- The normalized density `x ↦ (∫ t, f t)⁻¹ * f x` associated to an unnormalized function `f`. -/
noncomputable def normalizeDensity (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ t, f t)⁻¹ * f x

theorem normalizeDensity_def (f : ℝ → ℝ) (x : ℝ) :
    normalizeDensity f x = (∫ t, f t)⁻¹ * f x := by
  rfl

theorem normalizeDensity_eq_const_mul (f : ℝ → ℝ) :
    normalizeDensity f = fun x ↦ (∫ t, f t)⁻¹ * f x := by
  rfl

@[simp] theorem normalizeDensity_zero (x : ℝ) : normalizeDensity 0 x = 0 := by
  simp [normalizeDensity_def]

/-- `normalizeDensity f` is pointwise nonnegative when `f` is pointwise nonnegative. -/
theorem normalizeDensity_nonneg {f : ℝ → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (x : ℝ) :
    0 ≤ normalizeDensity f x := by
  rw [normalizeDensity_def]
  exact mul_nonneg (inv_nonneg.mpr (integral_nonneg hf_nn)) (hf_nn x)

/-- `normalizeDensity f x` is strictly positive when `0 < ∫ t, f t` and `0 < f x`. -/
theorem normalizeDensity_pos {f : ℝ → ℝ} (hint : 0 < ∫ t, f t) {x : ℝ} (hfx : 0 < f x) :
    0 < normalizeDensity f x := by
  rw [normalizeDensity_def]
  exact mul_pos (inv_pos.mpr hint) hfx

/-- Normalizing a nonnegative Borel measurable Lebesgue-integrable function supported on `[0, ∞)`
with positive total integral produces a positive-half probability density. -/
theorem isPosProbDensity_normalizeDensity {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x) (hf_zero : ∀ x < 0, f x = 0)
    (hf_int : Integrable f volume) (hpos : 0 < ∫ t, f t) :
    IsPosProbDensity (normalizeDensity f) := by
  rw [isPosProbDensity_iff, isProbDensity_iff]
  refine ⟨⟨?_, normalizeDensity_nonneg hf_nn, ?_, ?_⟩, fun x hx ↦ ?_⟩
  · rw [normalizeDensity_eq_const_mul]
    exact hf_meas.const_mul _
  · rw [normalizeDensity_eq_const_mul]
    exact hf_int.const_mul _
  · rw [normalizeDensity_eq_const_mul, integral_const_mul, inv_mul_cancel₀ hpos.ne']
  · rw [normalizeDensity_def, hf_zero x hx, mul_zero]

/-- For a nonnegative integrable function `f`, any set integral over `(u, v]` is bounded above by
the total integral `∫ t, f t`. -/
theorem setIntegral_Ioc_le_integral {f : ℝ → ℝ} (hf_nn : ∀ x, 0 ≤ f x)
    (hf_int : Integrable f volume) (u v : ℝ) :
    ∫ x in Ioc u v, f x ≤ ∫ t, f t :=
  setIntegral_le_integral hf_int (Eventually.of_forall hf_nn)

/-- Strict positivity of `∫ x in Ioc u v, f x` implies strict positivity of `∫ t, f t` for any
nonnegative integrable `f`. -/
theorem integral_pos_of_setIntegral_Ioc_pos {f : ℝ → ℝ} (hf_nn : ∀ x, 0 ≤ f x)
    (hf_int : Integrable f volume) {u v : ℝ} (hpos : 0 < ∫ x in Ioc u v, f x) :
    0 < ∫ t, f t :=
  hpos.trans_le (setIntegral_Ioc_le_integral hf_nn hf_int u v)

/-- For any strictly increasing sequence `a : ℕ → ℝ` diverging to `+∞`, every `x > a N` belongs
to a block `(a n, a (n + 1)]` with `n ≥ N`. -/
theorem exists_block_mem_Ioc {a : ℕ → ℝ} (ha_mono : StrictMono a)
    (ha_top : Tendsto a atTop atTop) (N : ℕ) {x : ℝ} (hx : a N < x) :
    ∃ n ≥ N, x ∈ Ioc (a n) (a (n + 1)) := by
  classical
  have hex : ∃ k : ℕ, x ≤ a k := (tendsto_atTop.mp ha_top x).exists
  let m : ℕ := Nat.find hex
  have hm_spec : x ≤ a m := Nat.find_spec hex
  have hNm : N < m := by
    by_contra! hle
    exact (hx.trans_le hm_spec).not_ge (ha_mono.monotone hle)
  refine ⟨m - 1, Nat.le_sub_one_of_lt hNm, ?_, ?_⟩
  · have hlt : m - 1 < m := Nat.sub_lt (Nat.zero_lt_of_lt hNm) Nat.one_pos
    exact lt_of_not_ge (Nat.find_min hex hlt)
  · rwa [Nat.sub_add_cancel (Nat.one_le_of_lt hNm)]

private lemma Ici_eq_Icc_union_iUnion_Ioc {a : ℕ → ℝ} {n₀ : ℕ}
    (ha_mono : StrictMono a) (ha_top : Tendsto a atTop atTop) (ha0 : 0 ≤ a n₀) :
    Ici (0 : ℝ) = Icc 0 (a n₀) ∪ ⋃ n : ℕ, Ioc (a (n + n₀)) (a (n + n₀ + 1)) := by
  ext x
  simp only [mem_Ici, mem_union, mem_Icc, mem_iUnion, mem_Ioc]
  constructor
  · intro hx0
    by_cases hle : x ≤ a n₀
    · exact Or.inl ⟨hx0, hle⟩
    · push Not at hle
      obtain ⟨m, hm_ge, hxm⟩ := exists_block_mem_Ioc ha_mono ha_top n₀ hle
      refine Or.inr ⟨m - n₀, ?_⟩
      rwa [Nat.sub_add_cancel hm_ge]
  · rintro (⟨hx0, _⟩ | ⟨n, hx1, _⟩)
    · exact hx0
    · exact ha0.trans ((ha_mono.monotone (Nat.le_add_left n₀ n)).trans hx1.le)

private lemma lintegral_ofReal_eq_init_add_tsum {f : ℝ → ℝ} {a : ℕ → ℝ} {n₀ : ℕ}
    (hf_nn : ∀ x, 0 ≤ f x) (hf_zero : ∀ x < 0, f x = 0)
    (ha_mono : StrictMono a) (ha_top : Tendsto a atTop atTop) (ha0 : 0 ≤ a n₀)
    (hint_init : IntegrableOn f (Icc 0 (a n₀)) volume)
    (hint_blk : ∀ n ≥ n₀, IntegrableOn f (Ioc (a n) (a (n + 1))) volume)
    (hsumm : Summable (fun n ↦ ∫ x in Ioc (a (n + n₀)) (a (n + n₀ + 1)), f x)) :
    ∫⁻ x, ENNReal.ofReal (f x) =
      ENNReal.ofReal ((∫ x in Icc 0 (a n₀), f x) +
        ∑' n, ∫ x in Ioc (a (n + n₀)) (a (n + n₀ + 1)), f x) := by
  have hIci : ∫⁻ x, ENNReal.ofReal (f x) = ∫⁻ x in Ici (0 : ℝ), ENNReal.ofReal (f x) := by
    rw [← lintegral_indicator measurableSet_Ici]
    congr 1 with x
    by_cases hx : 0 ≤ x
    · rw [indicator_of_mem hx]
    · push Not at hx
      rw [indicator_of_notMem (not_le.mpr hx), hf_zero x hx, ENNReal.ofReal_zero]
  have hdisj_init : Disjoint (Icc 0 (a n₀)) (⋃ n : ℕ, Ioc (a (n + n₀)) (a (n + n₀ + 1))) := by
    rw [disjoint_iUnion_right]
    intro n
    refine disjoint_left.mpr fun x hx1 hx2 ↦ ?_
    exact hx2.1.not_ge (hx1.2.trans (ha_mono.monotone (Nat.le_add_left n₀ n)))
  have hdisj_blk :
      Pairwise (Function.onFun Disjoint fun n : ℕ ↦ Ioc (a (n + n₀)) (a (n + n₀ + 1))) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    refine disjoint_left.mpr fun x hxi hxj ↦ ?_
    have hle : i + n₀ + 1 ≤ j + n₀ := by omega
    exact hxj.1.not_ge (hxi.2.trans (ha_mono.monotone hle))
  rw [hIci, Ici_eq_Icc_union_iUnion_Ioc ha_mono ha_top ha0,
    lintegral_union (MeasurableSet.iUnion fun _ ↦ measurableSet_Ioc) hdisj_init,
    lintegral_iUnion (fun _ ↦ measurableSet_Ioc) hdisj_blk]
  rw [← ofReal_integral_eq_lintegral_ofReal hint_init
    (ae_restrict_of_ae (Eventually.of_forall hf_nn))]
  have hblk_eq : ∀ n : ℕ,
      ∫⁻ x in Ioc (a (n + n₀)) (a (n + n₀ + 1)), ENNReal.ofReal (f x) =
        ENNReal.ofReal (∫ x in Ioc (a (n + n₀)) (a (n + n₀ + 1)), f x) := fun n ↦
    (ofReal_integral_eq_lintegral_ofReal (hint_blk (n + n₀) (Nat.le_add_left n₀ n))
      (ae_restrict_of_ae (Eventually.of_forall hf_nn))).symm
  simp_rw [hblk_eq]
  have hblk_nn : ∀ n : ℕ, 0 ≤ ∫ x in Ioc (a (n + n₀)) (a (n + n₀ + 1)), f x := fun n ↦
    setIntegral_nonneg measurableSet_Ioc fun x _ ↦ hf_nn x
  have hinit_nn : 0 ≤ ∫ x in Icc 0 (a n₀), f x :=
    setIntegral_nonneg measurableSet_Icc fun x _ ↦ hf_nn x
  rw [← ENNReal.ofReal_tsum_of_nonneg hblk_nn hsumm,
    ← ENNReal.ofReal_add hinit_nn (tsum_nonneg hblk_nn)]

/-- A nonnegative Borel measurable function vanishing on `(-∞, 0)` that is integrable on
`[0, a n₀]` and on each block `(a n, a (n + 1)]` (`n ≥ n₀`) with summable block integrals is
Lebesgue integrable on `ℝ`. -/
theorem integrable_of_block_sum {f : ℝ → ℝ} {a : ℕ → ℝ} {n₀ : ℕ}
    (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x) (hf_zero : ∀ x < 0, f x = 0)
    (ha_mono : StrictMono a) (ha_top : Tendsto a atTop atTop) (ha0 : 0 ≤ a n₀)
    (hint_init : IntegrableOn f (Icc 0 (a n₀)) volume)
    (hint_blk : ∀ n ≥ n₀, IntegrableOn f (Ioc (a n) (a (n + 1))) volume)
    (hsumm : Summable (fun n ↦ ∫ x in Ioc (a (n + n₀)) (a (n + n₀ + 1)), f x)) :
    Integrable f volume := by
  refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have heq : ∫⁻ x, ‖f x‖ₑ = ∫⁻ x, ENNReal.ofReal (f x) :=
    lintegral_congr fun x ↦ Real.eNorm_eq_ofReal (hf_nn x)
  rw [heq, lintegral_ofReal_eq_init_add_tsum hf_nn hf_zero ha_mono ha_top ha0 hint_init hint_blk
    hsumm]
  exact ENNReal.ofReal_lt_top

/-- Exact decomposition of `∫ x, f x` as the initial integral on `[0, a n₀]` plus the series of
block integrals over `(a (n + n₀), a (n + n₀ + 1)]`. -/
theorem integral_eq_init_add_tsum {f : ℝ → ℝ} {a : ℕ → ℝ} {n₀ : ℕ}
    (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x) (hf_zero : ∀ x < 0, f x = 0)
    (ha_mono : StrictMono a) (ha_top : Tendsto a atTop atTop) (ha0 : 0 ≤ a n₀)
    (hint_init : IntegrableOn f (Icc 0 (a n₀)) volume)
    (hint_blk : ∀ n ≥ n₀, IntegrableOn f (Ioc (a n) (a (n + 1))) volume)
    (hsumm : Summable (fun n ↦ ∫ x in Ioc (a (n + n₀)) (a (n + n₀ + 1)), f x)) :
    ∫ x, f x =
      (∫ x in Icc 0 (a n₀), f x) + ∑' n, ∫ x in Ioc (a (n + n₀)) (a (n + n₀ + 1)), f x := by
  have hint : Integrable f volume :=
    integrable_of_block_sum hf_meas hf_nn hf_zero ha_mono ha_top ha0 hint_init hint_blk hsumm
  have hof : ENNReal.ofReal (∫ x, f x) =
      ENNReal.ofReal ((∫ x in Icc 0 (a n₀), f x) +
        ∑' n, ∫ x in Ioc (a (n + n₀)) (a (n + n₀ + 1)), f x) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hf_nn),
      lintegral_ofReal_eq_init_add_tsum hf_nn hf_zero ha_mono ha_top ha0 hint_init hint_blk hsumm]
  have hrhs_nn : 0 ≤ (∫ x in Icc 0 (a n₀), f x) +
      ∑' n, ∫ x in Ioc (a (n + n₀)) (a (n + n₀ + 1)), f x :=
    add_nonneg (setIntegral_nonneg measurableSet_Icc fun x _ ↦ hf_nn x)
      (tsum_nonneg fun n ↦ setIntegral_nonneg measurableSet_Ioc fun x _ ↦ hf_nn x)
  have htr := congr_arg ENNReal.toReal hof
  rwa [ENNReal.toReal_ofReal (integral_nonneg hf_nn), ENNReal.toReal_ofReal hrhs_nn] at htr

/-- Block-sum criterion yielding `IsPosProbDensity (normalizeDensity f)` when the initial segment
`[0, a n₀]` carries positive mass and the block integrals over `(a n, a (n + 1)]` (`n ≥ n₀`) are
summable. -/
theorem isProbDensity_of_block_sum {f : ℝ → ℝ} {a : ℕ → ℝ} {n₀ : ℕ}
    (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x) (hf_zero : ∀ x < 0, f x = 0)
    (ha_mono : StrictMono a) (ha_top : Tendsto a atTop atTop) (ha0 : 0 ≤ a n₀)
    (hint_init : IntegrableOn f (Icc 0 (a n₀)) volume)
    (hinit_pos : 0 < ∫ x in Icc 0 (a n₀), f x)
    (hint_blk : ∀ n ≥ n₀, IntegrableOn f (Ioc (a n) (a (n + 1))) volume)
    (hsumm : Summable (fun n ↦ ∫ x in Ioc (a (n + n₀)) (a (n + n₀ + 1)), f x)) :
    IsPosProbDensity (normalizeDensity f) := by
  have hint : Integrable f volume :=
    integrable_of_block_sum hf_meas hf_nn hf_zero ha_mono ha_top ha0 hint_init hint_blk hsumm
  exact isPosProbDensity_normalizeDensity hf_meas hf_nn hf_zero hint
    (hinit_pos.trans_le (setIntegral_le_integral hint (Eventually.of_forall hf_nn)))

private lemma mul_normalizeDensity_eq {f : ℝ → ℝ} (hpos : 0 < ∫ t, f t) :
    (fun x ↦ (∫ t, f t) * normalizeDensity f x) = f := by
  ext x
  rw [normalizeDensity_def, mul_inv_cancel_left₀ hpos.ne']

/-- Normalization preserves membership in `IsLongTailedFn` (`ℒ`) whenever `0 < ∫ t, f t`. -/
theorem isLongTailedFn_normalizeDensity_iff {f : ℝ → ℝ} (hpos : 0 < ∫ t, f t) :
    IsLongTailedFn (normalizeDensity f) ↔ IsLongTailedFn f :=
  ⟨fun h ↦ by simpa only [mul_normalizeDensity_eq hpos] using h.const_mul hpos,
    fun h ↦ by rw [normalizeDensity_eq_const_mul]; exact h.const_mul (inv_pos.mpr hpos)⟩

/-- Normalization preserves `α`-insensitivity whenever `0 < ∫ t, f t`. -/
theorem isInsensitive_normalizeDensity_iff {f α : ℝ → ℝ} (hpos : 0 < ∫ t, f t) :
    IsInsensitive (normalizeDensity f) α ↔ IsInsensitive f α :=
  ⟨fun h ↦ by simpa only [mul_normalizeDensity_eq hpos] using h.const_mul hpos,
    fun h ↦ by rw [normalizeDensity_eq_const_mul]; exact h.const_mul (inv_pos.mpr hpos)⟩

/-- Normalization preserves membership in `IsAlmostDecreasing` (`𝒟`) whenever `0 < ∫ t, f t`. -/
theorem isAlmostDecreasing_normalizeDensity_iff {f : ℝ → ℝ} (hpos : 0 < ∫ t, f t) :
    IsAlmostDecreasing (normalizeDensity f) ↔ IsAlmostDecreasing f :=
  ⟨fun h ↦ by simpa only [mul_normalizeDensity_eq hpos] using h.const_mul hpos,
    fun h ↦ by rw [normalizeDensity_eq_const_mul]; exact h.const_mul (inv_pos.mpr hpos)⟩

/-- Normalization preserves membership in `IsAsymptoticNonIncreasing` (`𝒜`) whenever
`0 < ∫ t, f t`. -/
theorem isAsymptoticNonIncreasing_normalizeDensity_iff {f : ℝ → ℝ} (hpos : 0 < ∫ t, f t) :
    IsAsymptoticNonIncreasing (normalizeDensity f) ↔ IsAsymptoticNonIncreasing f :=
  ⟨fun h ↦ by simpa only [mul_normalizeDensity_eq hpos] using h.const_mul hpos,
    fun h ↦ by rw [normalizeDensity_eq_const_mul]; exact h.const_mul (inv_pos.mpr hpos)⟩

/-- Normalization preserves vanishing of the middle convolution ratio whenever `0 < ∫ t, f t`. -/
theorem tendsto_middle_normalizeDensity {f α : ℝ → ℝ} (hpos : 0 < ∫ t, f t)
    (hmid : Tendsto (fun x ↦ (∫ y in Icc (α x) (x - α x), f (x - y) * f y) / f x)
      atTop (𝓝 0)) :
    Tendsto (fun x ↦
      (∫ y in Icc (α x) (x - α x), normalizeDensity f (x - y) * normalizeDensity f y) /
        normalizeDensity f x) atTop (𝓝 0) := by
  have hc : (∫ t, f t)⁻¹ ≠ 0 := (inv_pos.mpr hpos).ne'
  have hscaled : Tendsto (fun x ↦
      (∫ t, f t)⁻¹ * ((∫ y in Icc (α x) (x - α x), f (x - y) * f y) / f x)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hmid.const_mul (∫ t, f t)⁻¹
  refine hscaled.congr fun x ↦ ?_
  have hrew : (fun y ↦ normalizeDensity f (x - y) * normalizeDensity f y) =
      fun y ↦ (∫ t, f t)⁻¹ * ((∫ t, f t)⁻¹ * (f (x - y) * f y)) := by
    ext y
    rw [normalizeDensity_def, normalizeDensity_def]
    ring
  rw [hrew, integral_const_mul, integral_const_mul, normalizeDensity_def,
    mul_div_mul_left _ _ hc, mul_div_assoc]

end Normalization

/-! ### 3. Local Lipschitz and Slope-Ratio Criteria for `ℒ` and `α`-Insensitivity -/

section LipschitzCriteria

/-- Gluing a Lipschitz bound across two adjacent closed intervals `[a, b]` and `[b, c]`. -/
theorem abs_sub_le_of_Icc_union {f : ℝ → ℝ} {a b c L : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, |f u - f v| ≤ L * |u - v|)
    (h2 : ∀ u ∈ Icc b c, ∀ v ∈ Icc b c, |f u - f v| ≤ L * |u - v|) :
    ∀ u ∈ Icc a c, ∀ v ∈ Icc a c, |f u - f v| ≤ L * |u - v| := by
  intro u hu v hv
  wlog huv : u ≤ v generalizing u v
  · rw [abs_sub_comm (f u), abs_sub_comm u]
    exact this v hv u hu (le_of_not_ge huv)
  rcases le_total v b with hvb | hbv
  · exact h1 u ⟨hu.1, huv.trans hvb⟩ v ⟨hv.1, hvb⟩
  · rcases le_total b u with hbu | hub
    · exact h2 u ⟨hbu, hu.2⟩ v ⟨hbu.trans huv, hv.2⟩
    · have h1' := h1 u ⟨hu.1, hub⟩ b ⟨hab, le_rfl⟩
      have h2' := h2 b ⟨le_rfl, hbc⟩ v ⟨hbv, hv.2⟩
      have habs : |u - b| + |b - v| = |u - v| := by
        rw [abs_of_nonpos (sub_nonpos.mpr hub), abs_of_nonpos (sub_nonpos.mpr hbv),
          abs_of_nonpos (sub_nonpos.mpr huv)]
        ring
      calc |f u - f v| = |(f u - f b) + (f b - f v)| := by ring_nf
        _ ≤ |f u - f b| + |f b - f v| := abs_add_le _ _
        _ ≤ L * |u - b| + L * |b - v| := add_le_add h1' h2'
        _ = L * (|u - b| + |b - v|) := (mul_add L _ _).symm
        _ = L * |u - v| := by rw [habs]

/-- Block Lipschitz slope-ratio criterion for `IsLongTailedFn`: if block widths diverge to `+∞`,
`f` is bounded below by `m n > 0` on `(a n, a (n + 1)]`, `f` is `L n`-Lipschitz on
`[a (n - 1), a (n + 2)]`, and `L n / m n → 0`, then `f ∈ ℒ`. -/
theorem isLongTailedFn_of_block_lipschitz {f : ℝ → ℝ} {a L m : ℕ → ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (ha_mono : StrictMono a) (ha_top : Tendsto a atTop atTop)
    (hgap : Tendsto (fun n ↦ a (n + 1) - a n) atTop atTop)
    (hm_pos : ∀ᶠ n in atTop, 0 < m n)
    (hLm : Tendsto (fun n ↦ L n / m n) atTop (𝓝 0))
    (hm_lb : ∀ᶠ n in atTop, ∀ x ∈ Ioc (a n) (a (n + 1)), m n ≤ f x)
    (hlip : ∀ᶠ n in atTop, ∀ u ∈ Icc (a (n - 1)) (a (n + 2)),
      ∀ v ∈ Icc (a (n - 1)) (a (n + 2)), |f u - f v| ≤ L n * |u - v|) :
    IsLongTailedFn f := by
  rw [isLongTailedFn_iff]
  refine ⟨hf_meas, hf_nn, fun y ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  have hleft : ∀ᶠ n in atTop, |y| ≤ a n - a (n - 1) := by
    have hsub : Tendsto (fun n : ℕ ↦ n - 1) atTop atTop :=
      tendsto_atTop_mono (fun _ ↦ le_rfl) (tendsto_sub_atTop_nat 1)
    filter_upwards [(hgap.comp hsub).eventually (eventually_ge_atTop |y|),
      eventually_ge_atTop 1] with n hn h1
    simpa only [Function.comp_apply, Nat.sub_add_cancel h1] using hn
  have hright : ∀ᶠ n in atTop, |y| ≤ a (n + 2) - a (n + 1) := by
    have hadd : Tendsto (fun n : ℕ ↦ n + 1) atTop atTop := tendsto_add_atTop_nat 1
    filter_upwards [(hgap.comp hadd).eventually (eventually_ge_atTop |y|)] with n hn
    simpa only [Function.comp_apply] using hn
  have hratio : Tendsto (fun n ↦ (L n / m n) * |y|) atTop (𝓝 0) := by
    simpa only [zero_mul] using hLm.mul_const |y|
  have hsmall : ∀ᶠ n in atTop, (L n / m n) * |y| < ε :=
    hratio.eventually (Iio_mem_nhds hε)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hm_pos.and (hm_lb.and (hlip.and (hleft.and (hright.and hsmall)))))
  refine ⟨a N + 1, fun x hx ↦ ?_⟩
  obtain ⟨n, hnN, hxn⟩ := exists_block_mem_Ioc ha_mono ha_top N (by linarith)
  obtain ⟨hm_n, hlb_n, hlip_n, hleft_n, hright_n, hsmall_n⟩ := hN n hnN
  have hfx_ge : m n ≤ f x := hlb_n x hxn
  have hfx_pos : 0 < f x := hm_n.trans_le hfx_ge
  have hx_mem : x ∈ Icc (a (n - 1)) (a (n + 2)) :=
    ⟨(ha_mono.monotone (Nat.sub_le n 1)).trans hxn.1.le,
      hxn.2.trans (ha_mono.monotone (by omega))⟩
  have hxy_mem : x - y ∈ Icc (a (n - 1)) (a (n + 2)) := by
    constructor
    · have : y ≤ |y| := le_abs_self y
      linarith [hxn.1, hleft_n]
    · have : -y ≤ |y| := neg_le_abs y
      linarith [hxn.2, hright_n]
  have hdiff : |f (x - y) - f x| ≤ L n * |y| := by
    simpa only [sub_sub_cancel_left, abs_neg] using hlip_n (x - y) hxy_mem x hx_mem
  rw [Real.dist_eq, show f (x - y) / f x - 1 = (f (x - y) - f x) / f x by
    field_simp [hfx_pos.ne'], abs_div, abs_of_pos hfx_pos]
  calc |f (x - y) - f x| / f x
      ≤ |f (x - y) - f x| / m n :=
        div_le_div_of_nonneg_left (abs_nonneg _) hm_n hfx_ge
    _ ≤ (L n * |y|) / m n := div_le_div_of_nonneg_right hdiff hm_n.le
    _ = (L n / m n) * |y| := by ring
    _ < ε := hsmall_n

/-- Block Lipschitz criterion for `α`-insensitivity: if on each block `(a n, a (n + 1)]`,
`α x ≤ B n`, `B n` fits inside both neighboring block widths, `m n ≤ f x`, `f` is `L n`-Lipschitz
on `[a (n - 1), a (n + 2)]`, and `L n * B n / m n → 0`, then `IsInsensitive f α`. -/
theorem isInsensitive_of_block_lipschitz {f α : ℝ → ℝ} {a B L m : ℕ → ℝ}
    (ha_mono : StrictMono a) (ha_top : Tendsto a atTop atTop)
    (hα_top : Tendsto α atTop atTop) (hα_half : ∀ᶠ x in atTop, α x < x / 2)
    (hα_le : ∀ᶠ n in atTop, ∀ x ∈ Ioc (a n) (a (n + 1)), α x ≤ B n)
    (hB_left : ∀ᶠ n in atTop, B n ≤ a n - a (n - 1))
    (hB_right : ∀ᶠ n in atTop, B n ≤ a (n + 2) - a (n + 1))
    (hm_pos : ∀ᶠ n in atTop, 0 < m n)
    (hm_lb : ∀ᶠ n in atTop, ∀ x ∈ Ioc (a n) (a (n + 1)), m n ≤ f x)
    (hlip : ∀ᶠ n in atTop, ∀ u ∈ Icc (a (n - 1)) (a (n + 2)),
      ∀ v ∈ Icc (a (n - 1)) (a (n + 2)), |f u - f v| ≤ L n * |u - v|)
    (hLBm : Tendsto (fun n ↦ L n * B n / m n) atTop (𝓝 0)) :
    IsInsensitive f α := by
  rw [isInsensitive_iff]
  refine ⟨hα_top, hα_half, fun ε hε ↦ ?_⟩
  have hsmall : ∀ᶠ n in atTop, L n * B n / m n ≤ ε :=
    (hLBm.eventually (Iio_mem_nhds hε)).mono fun _ h ↦ h.le
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hα_le.and (hB_left.and (hB_right.and (hm_pos.and (hm_lb.and (hlip.and hsmall))))))
  filter_upwards [eventually_gt_atTop (a N)] with x hx y hy
  obtain ⟨n, hnN, hxn⟩ := exists_block_mem_Ioc ha_mono ha_top N hx
  obtain ⟨hα_n, hBl_n, hBr_n, hm_n, hlb_n, hlip_n, hsmall_n⟩ := hN n hnN
  have hyB : |y| ≤ B n := hy.trans (hα_n x hxn)
  have hfx_ge : m n ≤ f x := hlb_n x hxn
  have hfx_pos : 0 < f x := hm_n.trans_le hfx_ge
  have hx_mem : x ∈ Icc (a (n - 1)) (a (n + 2)) :=
    ⟨(ha_mono.monotone (Nat.sub_le n 1)).trans hxn.1.le,
      hxn.2.trans (ha_mono.monotone (by omega))⟩
  have hxy_mem : x - y ∈ Icc (a (n - 1)) (a (n + 2)) := by
    constructor
    · linarith [le_abs_self y, hxn.1, hBl_n]
    · linarith [neg_le_abs y, hxn.2, hBr_n]
  have hLn_nn : 0 ≤ L n := by
    have han_mem : a n ∈ Icc (a (n - 1)) (a (n + 2)) :=
      ⟨ha_mono.monotone (Nat.sub_le n 1), ha_mono.monotone (by omega)⟩
    have han1_mem : a (n + 1) ∈ Icc (a (n - 1)) (a (n + 2)) :=
      ⟨ha_mono.monotone (by omega), ha_mono.monotone (by omega)⟩
    have hgap_pos : 0 < |a (n + 1) - a n| :=
      abs_pos.mpr (sub_pos.mpr (ha_mono (Nat.lt_succ_self n))).ne'
    have h0 : 0 ≤ L n * |a (n + 1) - a n| :=
      (abs_nonneg _).trans (hlip_n (a (n + 1)) han1_mem (a n) han_mem)
    exact nonneg_of_mul_nonneg_left h0 hgap_pos
  have hdiff : |f (x - y) - f x| ≤ L n * B n := by
    have h1 : |f (x - y) - f x| ≤ L n * |y| := by
      simpa only [sub_sub_cancel_left, abs_neg] using hlip_n (x - y) hxy_mem x hx_mem
    exact h1.trans (mul_le_mul_of_nonneg_left hyB hLn_nn)
  rw [show f (x - y) / f x - 1 = (f (x - y) - f x) / f x by field_simp [hfx_pos.ne'],
    abs_div, abs_of_pos hfx_pos]
  calc |f (x - y) - f x| / f x
      ≤ |f (x - y) - f x| / m n := div_le_div_of_nonneg_left (abs_nonneg _) hm_n hfx_ge
    _ ≤ (L n * B n) / m n := div_le_div_of_nonneg_right hdiff hm_n.le
    _ ≤ ε := hsmall_n

end LipschitzCriteria

/-! ### 4. Direct Subexponentiality and Non-Subexponentiality Criteria on $\mathbb{R}_+$ -/

section SubexpCriteria

private lemma eventually_le_two_of_isInsensitive {f α : ℝ → ℝ}
    (hf : IsPosProbDensity f) (hlt : IsLongTailedFn f) (hins : IsInsensitive f α) :
    ∀ᶠ z in atTop, f z ≤ 2 := by
  filter_upwards [hins.tendsto_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    hlt.eventually_pos,
    hins.eventually_abs_sub_le (by norm_num : (0 : ℝ) < 1 / 2)] with z hz1 hfz hbound
  have hpt : ∀ y ∈ Icc (0 : ℝ) 1, (1 / 2) * f z ≤ f (z - y) := by
    intro y hy
    have habs : |y| ≤ α z := by
      rw [abs_of_nonneg hy.1]
      exact hy.2.trans hz1
    have hle : 1 / 2 ≤ f (z - y) / f z := by linarith [(abs_le.mp (hbound y habs)).1]
    exact (le_div_iff₀ hfz).mp hle
  have hint_shift : Integrable (fun y ↦ f (z - y)) volume :=
    hf.isProbDensity.integrable.comp_sub_left z
  have hmono : ∫ _ in Icc (0 : ℝ) 1, (1 / 2) * f z ≤ ∫ y in Icc (0 : ℝ) 1, f (z - y) :=
    setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne)) hint_shift.integrableOn
      measurableSet_Icc hpt
  have hconst : ∫ _ in Icc (0 : ℝ) 1, (1 / 2) * f z = (1 / 2) * f z := by
    rw [setIntegral_const, Measure.real, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
      ENNReal.toReal_one, smul_eq_mul, one_mul]
  have hle1 : ∫ y in Icc (0 : ℝ) 1, f (z - y) ≤ 1 := by
    calc ∫ y in Icc (0 : ℝ) 1, f (z - y)
        ≤ ∫ y, f (z - y) := setIntegral_le_integral hint_shift
          (Eventually.of_forall fun y ↦ hf.isProbDensity.nonneg (z - y))
      _ = ∫ y, f y := integral_sub_left_eq_self f volume z
      _ = 1 := hf.isProbDensity.integral_eq_one
  linarith

private lemma tendsto_setIntegral_Icc_zero_of_isPosProbDensity {f : ℝ → ℝ}
    (hf : IsPosProbDensity f) :
    Tendsto (fun a : ℝ ↦ ∫ y in Icc 0 a, f y) atTop (𝓝 1) := by
  have hdom : Tendsto (fun a : ℝ ↦ ∫ y, (Iic a).indicator f y) atTop (𝓝 (∫ y, f y)) := by
    refine tendsto_integral_filter_of_dominated_convergence f
      (Eventually.of_forall fun a ↦
        (hf.isProbDensity.measurable.indicator measurableSet_Iic).aestronglyMeasurable)
      (Eventually.of_forall fun a ↦ Eventually.of_forall fun y ↦ ?_)
      hf.isProbDensity.integrable
      (Eventually.of_forall fun y ↦ ?_)
    · by_cases hy : y ∈ Iic a
      · rw [indicator_of_mem hy, Real.norm_of_nonneg (hf.isProbDensity.nonneg y)]
      · rw [indicator_of_notMem hy, norm_zero]
        exact hf.isProbDensity.nonneg y
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop y] with a ha
      rw [indicator_of_mem ha]
  rw [hf.isProbDensity.integral_eq_one] at hdom
  refine hdom.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with a ha
  rw [integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Icc,
    ← integral_indicator measurableSet_Iic]
  congr 1 with y
  by_cases hy0 : 0 ≤ y
  · by_cases hya : y ≤ a
    · rw [indicator_of_mem (mem_Iic.mpr hya), indicator_of_mem (mem_Icc.mpr ⟨hy0, hya⟩)]
    · rw [indicator_of_notMem (by simpa [mem_Iic] using hya),
        indicator_of_notMem (by simp [mem_Icc, hya])]
  · push Not at hy0
    by_cases hya : y ≤ a
    · rw [indicator_of_mem (mem_Iic.mpr hya),
        indicator_of_notMem (by simp [mem_Icc, hy0.not_ge]), hf.eq_zero_of_neg hy0]
    · rw [indicator_of_notMem (by simpa [mem_Iic] using hya),
        indicator_of_notMem (by simp [mem_Icc, hy0.not_ge])]

private lemma setIntegral_Icc_sub_symm (f : ℝ → ℝ) {x a : ℝ} (ha : 0 ≤ a) :
    ∫ y in Icc (x - a) x, f (x - y) * f y = ∫ u in Icc 0 a, f (x - u) * f u := by
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (sub_le_self x ha),
    ← intervalIntegral.integral_of_le ha]
  have h := intervalIntegral.integral_comp_sub_left
    (fun t ↦ f t * f (x - t)) x (a := x - a) (b := x)
  simp only [sub_self, sub_sub_cancel] at h
  rw [h]
  simp_rw [mul_comm]

private lemma tendsto_left_integral_div_of_isInsensitive {f α : ℝ → ℝ}
    (hf : IsPosProbDensity f) (hlt : IsLongTailedFn f) (hins : IsInsensitive f α)
    (hint_left : ∀ᶠ x in atTop, IntegrableOn (fun y ↦ f (x - y) * f y) (Icc 0 (α x)) volume) :
    Tendsto (fun x ↦ (∫ y in Icc 0 (α x), f (x - y) * f y) / f x) atTop (𝓝 1) := by
  have htail_mass : Tendsto (fun x ↦ ∫ y in Icc 0 (α x), f y) atTop (𝓝 1) :=
    (tendsto_setIntegral_Icc_zero_of_isPosProbDensity hf).comp hins.tendsto_atTop
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η : ℝ := min (ε / 4) (1 / 2)
  have hη_pos : 0 < η := lt_min (by positivity) (by norm_num)
  have hη_eps : η ≤ ε / 4 := min_le_left _ _
  have hη_half : η ≤ 1 / 2 := min_le_right _ _
  have hmass_ev : ∀ᶠ x in atTop, |(∫ y in Icc 0 (α x), f y) - 1| < η :=
    (Metric.tendsto_nhds.mp htail_mass η hη_pos).mono fun x hx ↦ by
      simpa [Real.dist_eq] using hx
  filter_upwards [hins.eventually_pos_alpha, hlt.eventually_pos,
    hins.eventually_abs_sub_le hη_pos, hint_left, hmass_ev] with x hαx hfx hbound hint_l hmass
  have hlo : (1 - η) * f x * ∫ y in Icc 0 (α x), f y ≤ ∫ y in Icc 0 (α x), f (x - y) * f y := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hf.isProbDensity.integrable.const_mul _).integrableOn hint_l
      measurableSet_Icc fun y hy ↦ ?_
    have habs : |y| ≤ α x := by rw [abs_of_nonneg hy.1]; exact hy.2
    have h1 : (1 - η) * f x ≤ f (x - y) :=
      (le_div_iff₀ hfx).mp (by linarith [(abs_le.mp (hbound y habs)).1])
    exact mul_le_mul_of_nonneg_right h1 (hf.isProbDensity.nonneg y)
  have hhi : ∫ y in Icc 0 (α x), f (x - y) * f y ≤ (1 + η) * f x * ∫ y in Icc 0 (α x), f y := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hint_l (hf.isProbDensity.integrable.const_mul _).integrableOn
      measurableSet_Icc fun y hy ↦ ?_
    have habs : |y| ≤ α x := by rw [abs_of_nonneg hy.1]; exact hy.2
    have h1 : f (x - y) ≤ (1 + η) * f x :=
      (div_le_iff₀ hfx).mp (by linarith [(abs_le.mp (hbound y habs)).2])
    exact mul_le_mul_of_nonneg_right h1 (hf.isProbDensity.nonneg y)
  have hdiv_lo : (1 - η) * ∫ y in Icc 0 (α x), f y ≤
      (∫ y in Icc 0 (α x), f (x - y) * f y) / f x := by
    rw [le_div_iff₀ hfx]; linarith
  have hdiv_hi : (∫ y in Icc 0 (α x), f (x - y) * f y) / f x ≤
      (1 + η) * ∫ y in Icc 0 (α x), f y := by
    rw [div_le_iff₀ hfx]; linarith
  have hm1 : 1 - η < ∫ y in Icc 0 (α x), f y := by linarith [(abs_lt.mp hmass).1]
  have hm2 : ∫ y in Icc 0 (α x), f y < 1 + η := by linarith [(abs_lt.mp hmass).2]
  rw [Real.dist_eq, abs_lt]
  constructor <;> nlinarith

/-- Direct subexponentiality criterion on `ℝ_+`: if `f` is a positive-half probability density in
`ℒ` that is `α`-insensitive and satisfies
`(∫ y in Icc (α x) (x - α x), f (x - y) * f y) / f x → 0` as `x → ∞`, then `f ∈ 𝒮`. -/
theorem isSubexpDensity_of_insensitive_and_middle {f α : ℝ → ℝ}
    (hf : IsPosProbDensity f) (hlt : IsLongTailedFn f) (hins : IsInsensitive f α)
    (hmid : Tendsto (fun x ↦ (∫ y in Icc (α x) (x - α x), f (x - y) * f y) / f x)
      atTop (𝓝 0)) :
    IsSubexpDensity f := by
  rw [isSubexpDensity_iff]
  refine ⟨hf.isProbDensity, hlt, ?_⟩
  obtain ⟨M, hM⟩ := eventually_atTop.mp (eventually_le_two_of_isInsensitive hf hlt hins)
  have hmeas_prod : ∀ x, AEStronglyMeasurable (fun y ↦ f (x - y) * f y) volume := fun x ↦
    ((hf.isProbDensity.measurable.comp (measurable_const.sub measurable_id)).mul
      hf.isProbDensity.measurable).aestronglyMeasurable
  have hint_left : ∀ᶠ x in atTop,
      IntegrableOn (fun y ↦ f (x - y) * f y) (Icc 0 (α x)) volume := by
    filter_upwards [hins.eventually_pos_alpha, hlt.eventually_pos,
      hins.eventually_abs_sub_le zero_lt_one] with x _ hfx hbound
    refine (hf.isProbDensity.integrable.const_mul (2 * f x)).integrableOn.mono'
      (hmeas_prod x).restrict (ae_restrict_of_forall_mem measurableSet_Icc fun y hy ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hf.isProbDensity.nonneg _) (hf.isProbDensity.nonneg _))]
    have habs : |y| ≤ α x := by rw [abs_of_nonneg hy.1]; exact hy.2
    have hle : f (x - y) ≤ 2 * f x :=
      (div_le_iff₀ hfx).mp (by linarith [(abs_le.mp (hbound y habs)).2])
    exact mul_le_mul_of_nonneg_right hle (hf.isProbDensity.nonneg y)
  have hint_right : ∀ᶠ x in atTop,
      IntegrableOn (fun y ↦ f (x - y) * f y) (Icc (x - α x) x) volume := by
    filter_upwards [hins.eventually_pos_alpha, hlt.eventually_pos,
      hins.eventually_abs_sub_le zero_lt_one] with x _ hfx hbound
    refine ((hf.isProbDensity.integrable.comp_sub_left x).const_mul (2 * f x)).integrableOn.mono'
      (hmeas_prod x).restrict (ae_restrict_of_forall_mem measurableSet_Icc fun y hy ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hf.isProbDensity.nonneg _) (hf.isProbDensity.nonneg _))]
    have habs : |x - y| ≤ α x := by rw [abs_of_nonneg (sub_nonneg.mpr hy.2)]; linarith [hy.1]
    have hle : f y ≤ 2 * f x := by
      have : f (x - (x - y)) / f x ≤ 2 := by linarith [(abs_le.mp (hbound (x - y) habs)).2]
      rw [sub_sub_cancel] at this
      exact (div_le_iff₀ hfx).mp this
    calc f (x - y) * f y ≤ f (x - y) * (2 * f x) :=
          mul_le_mul_of_nonneg_left hle (hf.isProbDensity.nonneg _)
      _ = 2 * f x * f (x - y) := by ring
  have hint_mid : ∀ᶠ x in atTop,
      IntegrableOn (fun y ↦ f (x - y) * f y) (Icc (α x) (x - α x)) volume := by
    filter_upwards [hins.tendsto_atTop.eventually (eventually_ge_atTop M)] with x hαM
    refine (hf.isProbDensity.integrable.const_mul 2).integrableOn.mono' (hmeas_prod x).restrict
      (ae_restrict_of_forall_mem measurableSet_Icc fun y hy ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hf.isProbDensity.nonneg _) (hf.isProbDensity.nonneg _))]
    exact mul_le_mul_of_nonneg_right (hM (x - y) (by linarith [hy.2])) (hf.isProbDensity.nonneg y)
  have hJ1 := tendsto_left_integral_div_of_isInsensitive hf hlt hins hint_left
  have hsum : Tendsto (fun x ↦ (∫ y in Icc 0 (α x), f (x - y) * f y) / f x +
      (1 / 2) * ((∫ y in Icc (α x) (x - α x), f (x - y) * f y) / f x)) atTop (𝓝 1) := by
    simpa only [mul_zero, add_zero] using hJ1.add (hmid.const_mul (1 / 2))
  refine hsum.congr' ?_
  filter_upwards [hins.eventually_pos_alpha, hins.eventually_lt_half, hlt.eventually_pos,
    hint_left, hint_mid, hint_right] with x hαx hα_half hfx hint_l hint_m hint_r
  have h1 : α x ≤ x - α x := by linarith
  have h2 : x - α x ≤ x := by linarith
  have hint_l' := hint_l.mono_set Ioc_subset_Icc_self
  have hint_m' := hint_m.mono_set Ioc_subset_Icc_self
  have hint_r' := hint_r.mono_set Ioc_subset_Icc_self
  have hsplit : (f ⋆ f) x =
      2 * (∫ y in Icc 0 (α x), f (x - y) * f y) +
        ∫ y in Icc (α x) (x - α x), f (x - y) * f y := by
    rw [convolution_eq_setIntegral_Ioc_of_pos (isPosProbDensity_iff.mp hf).2
        (isPosProbDensity_iff.mp hf).2 x,
      ← Ioc_union_Ioc_eq_Ioc (hαx.le.trans h1) h2,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (by rw [← Ioc_union_Ioc_eq_Ioc hαx.le h1]; exact hint_l'.union hint_m') hint_r',
      ← Ioc_union_Ioc_eq_Ioc hαx.le h1,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hint_l' hint_m',
      ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc,
      ← integral_Icc_eq_integral_Ioc, setIntegral_Icc_sub_symm f hαx.le]
    ring
  rw [hsplit]
  field_simp [hfx.ne']

/-- Divergence of `(f ⋆ f)(x n) / f (x n)` along a sequence `x n → ∞` rules out
`IsSubexpDensity f`. -/
theorem not_isSubexpDensity_of_tendsto_atTop {f : ℝ → ℝ} {x : ℕ → ℝ}
    (hx : Tendsto x atTop atTop)
    (hdiv : Tendsto (fun n ↦ (f ⋆ f) (x n) / f (x n)) atTop atTop) :
    ¬ IsSubexpDensity f := by
  intro hsub
  have hconv : Tendsto (fun n ↦ (f ⋆ f) (x n) / (2 * f (x n))) atTop (𝓝 1) :=
    (isSubexpDensity_iff.mp hsub).2.2.comp hx
  have h2 : Tendsto (fun n ↦ (f ⋆ f) (x n) / f (x n)) atTop (𝓝 2) := by
    have hmul : Tendsto (fun n ↦ 2 * ((f ⋆ f) (x n) / (2 * f (x n)))) atTop (𝓝 (2 * 1)) :=
      hconv.const_mul 2
    rw [mul_one] at hmul
    refine hmul.congr fun n ↦ ?_
    by_cases h0 : f (x n) = 0
    · simp [h0]
    · field_simp [h0]
  have hlt : ∀ᶠ n in atTop, (f ⋆ f) (x n) / f (x n) < 3 :=
    h2.eventually (Iio_mem_nhds (by norm_num))
  have hge : ∀ᶠ n in atTop, (3 : ℝ) ≤ (f ⋆ f) (x n) / f (x n) :=
    hdiv.eventually (eventually_ge_atTop 3)
  obtain ⟨n, hn1, hn2⟩ := (hlt.and hge).exists
  linarith

/-- Subinterval lower-bound criterion for `¬ IsSubexpDensity f`: if on subintervals
`[u n, v n] ⊆ [0, x n]` (`x n → ∞`), `f (x n - y) ≥ c n * f (x n)` and
`c n * ∫ y in Icc (u n) (v n), f y → ∞`, then `f ∉ 𝒮`. -/
theorem not_isSubexpDensity_of_subinterval_lb {f : ℝ → ℝ} {x u v c : ℕ → ℝ}
    (hf : IsPosProbDensity f)
    (hx : Tendsto x atTop atTop)
    (hsub_int : ∀ᶠ n in atTop, 0 ≤ u n ∧ u n ≤ v n ∧ v n ≤ x n)
    (hfx_pos : ∀ᶠ n in atTop, 0 < f (x n))
    (hlb : ∀ᶠ n in atTop, ∀ y ∈ Icc (u n) (v n), c n * f (x n) ≤ f (x n - y))
    (hdiv : Tendsto (fun n ↦ c n * ∫ y in Icc (u n) (v n), f y) atTop atTop) :
    ¬ IsSubexpDensity f := by
  intro hsub
  have hconv : Tendsto (fun n ↦ (f ⋆ f) (x n) / (2 * f (x n))) atTop (𝓝 1) :=
    (isSubexpDensity_iff.mp hsub).2.2.comp hx
  have hpos_ratio : ∀ᶠ n in atTop, (1 / 2 : ℝ) < (f ⋆ f) (x n) / (2 * f (x n)) :=
    hconv.eventually (Ioi_mem_nhds (by norm_num))
  have hub_ratio : ∀ᶠ n in atTop, (f ⋆ f) (x n) / (2 * f (x n)) < 2 :=
    hconv.eventually (Iio_mem_nhds (by norm_num))
  have hge4 : ∀ᶠ n in atTop, (4 : ℝ) ≤ c n * ∫ y in Icc (u n) (v n), f y :=
    hdiv.eventually (eventually_ge_atTop 4)
  obtain ⟨n, ⟨hu0, _, hvx⟩, hfx, hlb_n, hpos_r, hub_r, hge4_n⟩ :=
    (hsub_int.and (hfx_pos.and (hlb.and (hpos_ratio.and (hub_ratio.and hge4))))).exists
  have hconv_pos : 0 < (f ⋆ f) (x n) := by
    have : 0 < (f ⋆ f) (x n) / (2 * f (x n)) := lt_trans (by norm_num) hpos_r
    exact (div_pos_iff_of_pos_right (by positivity)).mp this
  rw [convolution_eq_setIntegral_Icc_of_pos (isPosProbDensity_iff.mp hf).2
      (isPosProbDensity_iff.mp hf).2 (x n)] at hconv_pos
  have hint_full : IntegrableOn (fun y ↦ f (x n - y) * f y) (Icc 0 (x n)) volume := by
    by_contra hnot
    rw [integral_undef hnot] at hconv_pos
    exact lt_irrefl 0 hconv_pos
  have hIcc_sub : Icc (u n) (v n) ⊆ Icc 0 (x n) := Icc_subset_Icc hu0 hvx
  have hint_uv : IntegrableOn (fun y ↦ f (x n - y) * f y) (Icc (u n) (v n)) volume :=
    hint_full.mono_set hIcc_sub
  have hchain : (c n * f (x n)) * ∫ y in Icc (u n) (v n), f y ≤ (f ⋆ f) (x n) := by
    rw [convolution_eq_setIntegral_Icc_of_pos (isPosProbDensity_iff.mp hf).2
        (isPosProbDensity_iff.mp hf).2 (x n), ← integral_const_mul]
    calc ∫ y in Icc (u n) (v n), (c n * f (x n)) * f y
        ≤ ∫ y in Icc (u n) (v n), f (x n - y) * f y :=
          setIntegral_mono_on (hf.isProbDensity.integrable.const_mul _).integrableOn hint_uv
            measurableSet_Icc fun y hy ↦
              mul_le_mul_of_nonneg_right (hlb_n y hy) (hf.isProbDensity.nonneg y)
      _ ≤ ∫ y in Icc 0 (x n), f (x n - y) * f y :=
          setIntegral_mono_set hint_full
            (Eventually.of_forall fun y ↦
              mul_nonneg (hf.isProbDensity.nonneg _) (hf.isProbDensity.nonneg _))
            (Eventually.of_forall hIcc_sub)
  have hbound : c n * ∫ y in Icc (u n) (v n), f y ≤ (f ⋆ f) (x n) / f (x n) := by
    rw [le_div_iff₀ hfx]
    linarith
  have hlt4 : (f ⋆ f) (x n) / f (x n) < 4 := by
    have : (f ⋆ f) (x n) < 4 * f (x n) := by
      have h := (div_lt_iff₀ (by positivity : 0 < 2 * f (x n))).mp hub_r
      linarith
    exact (div_lt_iff₀ hfx).mpr this
  linarith

/-- The upper-envelope function `ℓ(x) = C * x⁻¹ * (log x)⁻²` used to dominate middle convolution
integrals on `(1, ∞)`. -/
noncomputable def ellFn (C x : ℝ) : ℝ :=
  C * x⁻¹ * (Real.log x)⁻¹ ^ 2

theorem ellFn_def (C x : ℝ) : ellFn C x = C * x⁻¹ * (Real.log x)⁻¹ ^ 2 := by
  rfl

@[simp] theorem ellFn_zero_left (x : ℝ) : ellFn 0 x = 0 := by
  simp [ellFn_def]

/-- Evaluation of `ellFn C` at an exponential point `Real.exp t`. -/
theorem ellFn_exp (C t : ℝ) : ellFn C (Real.exp t) = C * Real.exp (-t) * t⁻¹ ^ 2 := by
  rw [ellFn_def, Real.log_exp, Real.exp_neg]

/-- `ellFn C x` is nonnegative whenever `0 ≤ C` and `0 ≤ x`. -/
theorem ellFn_nonneg {C x : ℝ} (hC : 0 ≤ C) (hx : 0 ≤ x) : 0 ≤ ellFn C x := by
  rw [ellFn_def]
  positivity

/-- `ellFn C x` is strictly positive whenever `0 < C` and `1 < x`. -/
theorem ellFn_pos {C x : ℝ} (hC : 0 < C) (hx : 1 < x) : 0 < ellFn C x := by
  rw [ellFn_def]
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hx0 : 0 < x := zero_lt_one.trans hx
  positivity

/-- For `0 ≤ C`, `ellFn C` is antitone on `(1, ∞)`. -/
theorem antitoneOn_ellFn_Ioi_one {C : ℝ} (hC : 0 ≤ C) : AntitoneOn (ellFn C) (Ioi 1) := by
  intro x hx y hy hxy
  rw [ellFn_def, ellFn_def]
  have hx1 : (1 : ℝ) < x := hx
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have hinv_x : y⁻¹ ≤ x⁻¹ := inv_anti₀ hx0 hxy
  have hinv_log : (Real.log y)⁻¹ ≤ (Real.log x)⁻¹ :=
    inv_anti₀ hlogx (Real.log_le_log hx0 hxy)
  have hsq : (Real.log y)⁻¹ ^ 2 ≤ (Real.log x)⁻¹ ^ 2 :=
    pow_le_pow_left₀ (inv_nonneg.mpr (Real.log_pos hy).le) hinv_log 2
  exact mul_le_mul (mul_le_mul_of_nonneg_left hinv_x hC) hsq (by positivity) (by positivity)

/-- For `0 ≤ C`, `ellFn C` is antitone on `(e, ∞)`. -/
theorem antitoneOn_ellFn {C : ℝ} (hC : 0 ≤ C) : AntitoneOn (ellFn C) (Ioi (Real.exp 1)) :=
  (antitoneOn_ellFn_Ioi_one hC).mono
    (Ioi_subset_Ioi (Real.one_lt_exp_iff.mpr zero_lt_one).le)

/-- Pointwise bound on the middle convolution integral when `f` is dominated by `ellFn C` on
`[R, ∞)` (`R > 1`): for `R ≤ a` and `0 ≤ x`,
`∫ y in Icc a (x - a), f (x - y) * f y ≤ (ellFn C a) ^ 2 * x`. -/
theorem upperEnvelope_bound_middle_integral {f : ℝ → ℝ} {C R a x : ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ t, 0 ≤ f t)
    (hC : 0 ≤ C) (hR : 1 < R) (hdom : ∀ t ≥ R, f t ≤ ellFn C t)
    (ha : R ≤ a) (hx : 0 ≤ x) :
    ∫ y in Icc a (x - a), f (x - y) * f y ≤ (ellFn C a) ^ 2 * x := by
  by_cases hle : a ≤ x - a
  · have ha1 : 1 < a := hR.trans_le ha
    have hpt : ∀ y ∈ Icc a (x - a), f (x - y) * f y ≤ (ellFn C a) ^ 2 := by
      intro y hy
      have hy_ge : R ≤ y := ha.trans hy.1
      have hxy_ge : R ≤ x - y := ha.trans (by linarith [hy.2])
      have hfy : f y ≤ ellFn C a :=
        (hdom y hy_ge).trans (antitoneOn_ellFn_Ioi_one hC ha1 (hR.trans_le hy_ge) hy.1)
      have hfxy : f (x - y) ≤ ellFn C a :=
        (hdom (x - y) hxy_ge).trans
          (antitoneOn_ellFn_Ioi_one hC ha1 (hR.trans_le hxy_ge) (by linarith [hy.2]))
      rw [sq]
      exact mul_le_mul hfxy hfy (hf_nn y) (ellFn_nonneg hC (zero_lt_one.trans ha1).le)
    have hint : IntegrableOn (fun y ↦ f (x - y) * f y) (Icc a (x - a)) volume := by
      refine (integrableOn_const (C := (ellFn C a) ^ 2) (hs := measure_Icc_lt_top.ne)).mono'
        (((hf_meas.comp (measurable_const.sub measurable_id)).mul
          hf_meas).aestronglyMeasurable)
        (ae_restrict_of_forall_mem measurableSet_Icc fun y hy ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hf_nn _) (hf_nn _))]
      exact hpt y hy
    calc ∫ y in Icc a (x - a), f (x - y) * f y
        ≤ ∫ _ in Icc a (x - a), (ellFn C a) ^ 2 :=
          setIntegral_mono_on hint
            (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc hpt
      _ = (x - a - a) * (ellFn C a) ^ 2 := by
          rw [setIntegral_const, Measure.real, Real.volume_Icc,
            ENNReal.toReal_ofReal (sub_nonneg.mpr hle), smul_eq_mul]
      _ ≤ x * (ellFn C a) ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith [zero_lt_one.trans ha1]) (sq_nonneg _)
      _ = (ellFn C a) ^ 2 * x := mul_comm _ _
  · rw [Icc_eq_empty hle, setIntegral_empty]
    positivity

/-- Eventual version of `upperEnvelope_bound_middle_integral` for any scale `α x → ∞`. -/
theorem eventually_upperEnvelope_bound_middle_integral {f α : ℝ → ℝ} {C R : ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ t, 0 ≤ f t)
    (hC : 0 ≤ C) (hR : 1 < R) (hdom : ∀ t ≥ R, f t ≤ ellFn C t)
    (hα_top : Tendsto α atTop atTop) :
    ∀ᶠ x in atTop, ∫ y in Icc (α x) (x - α x), f (x - y) * f y ≤ (ellFn C (α x)) ^ 2 * x := by
  filter_upwards [hα_top.eventually (eventually_ge_atTop R), eventually_ge_atTop (0 : ℝ)]
    with x hαx hx
  exact upperEnvelope_bound_middle_integral hf_meas hf_nn hC hR hdom hαx hx

/-- Divergence of `f (x n + y n) / f (x n)` along sequences with `x n → ∞`, eventually `y n > 0`,
and eventually `f (x n) > 0` rules out `IsAlmostDecreasing f`. -/
theorem not_isAlmostDecreasing_of_ratio_atTop {f : ℝ → ℝ} {x y : ℕ → ℝ}
    (hx : Tendsto x atTop atTop)
    (hy : ∀ᶠ n in atTop, 0 < y n)
    (hf_pos : ∀ᶠ n in atTop, 0 < f (x n))
    (hdiv : Tendsto (fun n ↦ f (x n + y n) / f (x n)) atTop atTop) :
    ¬ IsAlmostDecreasing f := by
  intro hald
  rcases isAlmostDecreasing_iff.mp hald with ⟨_, x₀, _, K, _, hbound⟩
  obtain ⟨n, hxn, hyn, hfn, hgt⟩ :=
    ((hx.eventually (eventually_gt_atTop x₀)).and
      (hy.and (hf_pos.and (hdiv.eventually (eventually_gt_atTop K))))).exists
  have hle : f (x n + y n) / f (x n) ≤ K :=
    (div_le_iff₀ hfn).mpr (hbound (x n) hxn (y n) hyn)
  linarith

end SubexpCriteria

end Papers.arxiv_2308_16727
