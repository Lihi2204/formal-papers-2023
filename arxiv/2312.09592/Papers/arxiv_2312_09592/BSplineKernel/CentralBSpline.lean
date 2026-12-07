module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaozhou Li, "Efficient Time Discretization
   for Exploring Spatial Superconvergence of Discontinuous Galerkin Methods", arXiv:2312.09592
   (v2), https://arxiv.org/abs/2312.09592. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Central B-Splines and Iterated Convolution Equivalence

This module formalizes under standard Lean axioms the recursive Cox–de Boor central B-splines
$\psi^{(\ell)}$ (`centralBSpline`), their iterated convolution representation (`iterConvBSpline`),
compact support, nonnegativity, even symmetry, almost-everywhere equivalence, and unit integral
normalization from Section 3 of Xiaozhou Li, *Efficient Time Discretization for Exploring Spatial
Superconvergence of Discontinuous Galerkin Methods* (`arXiv:2312.09592v2`).

## Main declarations

- `centralBSpline`, `centralBSpline_zero_apply`, `centralBSpline_one_apply`,
  `centralBSpline_succ_succ_apply`, `centralBSpline_succ_of_one_le`.
- `iterConvBSpline`, `iterConvBSpline_zero_apply`, `iterConvBSpline_one_apply`,
  `iterConvBSpline_succ_succ_apply`, `iterConvBSpline_nonneg`, `iterConvBSpline_le_one`,
  `measurable_iterConvBSpline`, `continuous_iterConvBSpline`, `integrable_iterConvBSpline`,
  `iterConvBSpline_neg`, `iterConvBSpline_eq_zero_of_abs_gt`.
- `centralBSpline_eq_zero_of_abs_gt`, `centralBSpline_nonneg`, `centralBSpline_neg`,
  `measurable_centralBSpline`, `centralBSpline_ae_eq_iterConvBSpline`,
  `integrable_centralBSpline`, `centralBSpline_ae_le_one`, `integral_iterConvBSpline`,
  `integral_centralBSpline`.

## Source correspondence

`TimeDG_PP2023.tex` (Section 3, lines 170–171):
- Central B-spline Cox–de Boor recurrence and iterated convolution characterization.
-/

@[expose] public section

namespace Papers.arxiv_2312_09592

open MeasureTheory Set Filter
open scoped Interval Topology

/-- Recursive central B-spline $\psi^{(\ell)} : \mathbb{R} \to \mathbb{R}$ for $\ell \ge 1$
(with $\psi^{(0)} = 0$), defined by $\psi^{(1)} = \chi_{[-1/2, 1/2]}$ and the Cox–de Boor
recurrence $\psi^{(\ell+1)}(x) = \frac{1}{\ell}((\frac{\ell+1}{2}+x)\psi^{(\ell)}(x+\frac{1}{2}) +
(\frac{\ell+1}{2}-x)\psi^{(\ell)}(x-\frac{1}{2}))$. -/
noncomputable def centralBSpline : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, x => Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun _ ↦ 1) x
  | m + 2, x =>
      (1 / ((m + 1 : ℕ) : ℝ)) *
        (((((m + 1 : ℕ) : ℝ) + 1) / 2 + x) * centralBSpline (m + 1) (x + 1 / 2) +
          ((((m + 1 : ℕ) : ℝ) + 1) / 2 - x) * centralBSpline (m + 1) (x - 1 / 2))

/-- Value of the zeroth central B-spline `centralBSpline 0`. -/
@[simp, grind =]
theorem centralBSpline_zero_apply (x : ℝ) : centralBSpline 0 x = 0 := rfl

/-- Explicit indicator formula for the first-order central B-spline $\psi^{(1)}$. -/
theorem centralBSpline_one_apply (x : ℝ) :
    centralBSpline 1 x = Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun _ ↦ 1) x := rfl

/-- Cox–de Boor recurrence relation for $\psi^{(\ell+1)}$ with $\ell = m + 1 \ge 1$. -/
theorem centralBSpline_succ_succ_apply (m : ℕ) (x : ℝ) :
    centralBSpline (m + 2) x =
      (1 / ((m + 1 : ℕ) : ℝ)) *
        (((((m + 1 : ℕ) : ℝ) + 1) / 2 + x) * centralBSpline (m + 1) (x + 1 / 2) +
          ((((m + 1 : ℕ) : ℝ) + 1) / 2 - x) * centralBSpline (m + 1) (x - 1 / 2)) := rfl

/-- Central B-spline recurrence written for arbitrary `ℓ ≥ 1`. -/
theorem centralBSpline_succ_of_one_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (x : ℝ) :
    centralBSpline (ℓ + 1) x =
      (1 / (ℓ : ℝ)) *
        ((((ℓ : ℝ) + 1) / 2 + x) * centralBSpline ℓ (x + 1 / 2) +
          (((ℓ : ℝ) + 1) / 2 - x) * centralBSpline ℓ (x - 1 / 2)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hℓ)
  exact centralBSpline_succ_succ_apply m x

/-- Iterated convolution companion $\widetilde{\psi}^{(\ell)}$ for $\ell \ge 1$, defined by
$\widetilde{\psi}^{(1)} = \chi_{[-1/2, 1/2]}$ and $\widetilde{\psi}^{(\ell+1)}(x) =
\int_{-1/2}^{1/2} \widetilde{\psi}^{(\ell)}(x - y)\,dy$. -/
noncomputable def iterConvBSpline : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, x => Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun _ ↦ 1) x
  | m + 2, x => ∫ y in (-1 / 2 : ℝ)..(1 / 2), iterConvBSpline (m + 1) (x - y)

/-- Value of `iterConvBSpline 0`. -/
@[simp, grind =]
theorem iterConvBSpline_zero_apply (x : ℝ) : iterConvBSpline 0 x = 0 := rfl

/-- Explicit indicator formula for `iterConvBSpline 1`. -/
theorem iterConvBSpline_one_apply (x : ℝ) :
    iterConvBSpline 1 x = Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun _ ↦ 1) x := rfl

/-- Iterated convolution unfolding for `iterConvBSpline (m + 2)`. -/
theorem iterConvBSpline_succ_succ_apply (m : ℕ) (x : ℝ) :
    iterConvBSpline (m + 2) x =
      ∫ y in (-1 / 2 : ℝ)..(1 / 2), iterConvBSpline (m + 1) (x - y) := rfl

/-- Compact support of `centralBSpline (m + 1)`: vanishes for $|x| > (m + 1)/2$. -/
theorem centralBSpline_eq_zero_of_abs_gt :
    ∀ (m : ℕ) {x : ℝ}, ((m + 1 : ℕ) : ℝ) / 2 < |x| → centralBSpline (m + 1) x = 0
  | 0, x, hx => by
    rw [centralBSpline_one_apply, Set.indicator_of_notMem]
    rintro ⟨h1, h2⟩
    simp only [Nat.zero_add, Nat.cast_one] at hx
    exact not_lt_of_ge (abs_le.mpr ⟨by linarith, by linarith⟩) hx
  | m + 1, x, hx => by
    rw [centralBSpline_succ_succ_apply]
    have hxabs : ((m : ℝ) + 2) / 2 < |x| := by
      have : (((m + 1 + 1 : ℕ) : ℝ)) = (m : ℝ) + 2 := by push_cast; ring
      rwa [← this]
    have hlt1 : ((m + 1 : ℕ) : ℝ) / 2 < |x + 1 / 2| := by
      push_cast
      have hsub := abs_sub_abs_le_abs_sub x (-1 / 2 : ℝ)
      rw [show x - (-1 / 2 : ℝ) = x + 1 / 2 by ring] at hsub
      have hhalf : |(-1 / 2 : ℝ)| = 1 / 2 := by norm_num
      linarith
    have hlt2 : ((m + 1 : ℕ) : ℝ) / 2 < |x - 1 / 2| := by
      push_cast
      have hsub := abs_sub_abs_le_abs_sub x (1 / 2)
      have hhalf : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
      linarith
    rw [centralBSpline_eq_zero_of_abs_gt m hlt1, centralBSpline_eq_zero_of_abs_gt m hlt2]
    ring

/-- Compact support of `iterConvBSpline (m + 1)`: vanishes for $|x| > (m + 1)/2$. -/
theorem iterConvBSpline_eq_zero_of_abs_gt :
    ∀ (m : ℕ) {x : ℝ}, ((m + 1 : ℕ) : ℝ) / 2 < |x| → iterConvBSpline (m + 1) x = 0
  | 0, x, hx => by
    rw [iterConvBSpline_one_apply, Set.indicator_of_notMem]
    rintro ⟨h1, h2⟩
    simp only [Nat.zero_add, Nat.cast_one] at hx
    exact not_lt_of_ge (abs_le.mpr ⟨by linarith, by linarith⟩) hx
  | m + 1, x, hx => by
    rw [iterConvBSpline_succ_succ_apply]
    apply intervalIntegral.integral_zero_ae
    filter_upwards with y hy
    have hy' : y ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
      rw [Set.uIoc_of_le (by norm_num)] at hy
      exact Set.Ioc_subset_Icc_self hy
    have hxabs : ((m : ℝ) + 2) / 2 < |x| := by
      have : (((m + 1 + 1 : ℕ) : ℝ)) = (m : ℝ) + 2 := by push_cast; ring
      rwa [← this]
    have hgt : ((m + 1 : ℕ) : ℝ) / 2 < |x - y| := by
      push_cast
      have hsub := abs_sub_abs_le_abs_sub x y
      have hyabs : |y| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hy'.1], by linarith [hy'.2]⟩
      linarith
    exact iterConvBSpline_eq_zero_of_abs_gt m hgt

/-- Nonnegativity of `centralBSpline`. -/
theorem centralBSpline_nonneg : ∀ (ℓ : ℕ) (x : ℝ), 0 ≤ centralBSpline ℓ x
  | 0, _ => le_rfl
  | 1, x => Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  | m + 2, x => by
    rw [centralBSpline_succ_succ_apply]
    refine mul_nonneg (by positivity) (add_nonneg ?_ ?_)
    · by_cases h1 : |x + 1 / 2| ≤ ((m + 1 : ℕ) : ℝ) / 2
      · refine mul_nonneg ?_ (centralBSpline_nonneg (m + 1) _)
        have := (abs_le.mp h1).1
        push_cast at this ⊢
        linarith
      · rw [centralBSpline_eq_zero_of_abs_gt m (lt_of_not_ge h1), mul_zero]
    · by_cases h2 : |x - 1 / 2| ≤ ((m + 1 : ℕ) : ℝ) / 2
      · refine mul_nonneg ?_ (centralBSpline_nonneg (m + 1) _)
        have := (abs_le.mp h2).2
        push_cast at this ⊢
        linarith
      · rw [centralBSpline_eq_zero_of_abs_gt m (lt_of_not_ge h2), mul_zero]

/-- Even symmetry of `centralBSpline`: $\psi^{(\ell)}(-x) = \psi^{(\ell)}(x)$. -/
theorem centralBSpline_neg : ∀ (ℓ : ℕ) (x : ℝ), centralBSpline ℓ (-x) = centralBSpline ℓ x
  | 0, _ => rfl
  | 1, x => by
    simp only [centralBSpline_one_apply, Set.indicator_apply, Set.mem_Icc]
    split_ifs with h1 h2 h2
    · rfl
    · exfalso; exact h2 ⟨by linarith [h1.2], by linarith [h1.1]⟩
    · exfalso; exact h1 ⟨by linarith [h2.2], by linarith [h2.1]⟩
    · rfl
  | m + 2, x => by
    rw [centralBSpline_succ_succ_apply, centralBSpline_succ_succ_apply]
    have h1 : -x + 1 / 2 = -(x - 1 / 2) := by ring
    have h2 : -x - 1 / 2 = -(x + 1 / 2) := by ring
    rw [h1, h2, centralBSpline_neg (m + 1), centralBSpline_neg (m + 1)]
    ring

/-- Measurability of `centralBSpline ℓ`. -/
theorem measurable_centralBSpline : ∀ (ℓ : ℕ), Measurable (centralBSpline ℓ)
  | 0 => measurable_const
  | 1 => measurable_const.indicator measurableSet_Icc
  | m + 2 => by
    have ih := measurable_centralBSpline (m + 1)
    change Measurable fun x ↦
      (1 / ((m + 1 : ℕ) : ℝ)) *
        (((((m + 1 : ℕ) : ℝ) + 1) / 2 + x) * centralBSpline (m + 1) (x + 1 / 2) +
          ((((m + 1 : ℕ) : ℝ) + 1) / 2 - x) * centralBSpline (m + 1) (x - 1 / 2))
    fun_prop

/-- Boundedness and explicit upper bound for `iterConvBSpline`:
$0 \le \widetilde{\psi}^{(\ell)}(x) \le 1$, along with measurability and continuity
for $\ell \ge 2$. -/
private lemma iterConvBSpline_props :
    ∀ (m : ℕ),
      (∀ x : ℝ, 0 ≤ iterConvBSpline (m + 1) x) ∧
      (∀ x : ℝ, iterConvBSpline (m + 1) x ≤ 1) ∧
      Measurable (iterConvBSpline (m + 1)) ∧
      (1 ≤ m → Continuous (iterConvBSpline (m + 1)))
  | 0 => by
    refine ⟨fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x, fun x ↦ ?_,
      measurable_const.indicator measurableSet_Icc, fun h ↦ by omega⟩
    rw [iterConvBSpline_one_apply]
    by_cases hx : x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]; exact zero_le_one
  | m + 1 => by
    have ih := iterConvBSpline_props m
    have hmeas : Measurable (iterConvBSpline (m + 1)) := ih.2.2.1
    have hbdd : ∀ x, |iterConvBSpline (m + 1) x| ≤ 1 := fun x ↦
      abs_le.mpr ⟨by linarith [ih.1 x], ih.2.1 x⟩
    have hint : ∀ x : ℝ, IntervalIntegrable (fun y ↦ iterConvBSpline (m + 1) (x - y))
        volume (-1 / 2 : ℝ) (1 / 2) := fun x ↦ by
      refine IntervalIntegrable.mono_fun'
        (intervalIntegrable_const (c := (1 : ℝ))) ?_ ?_
      · exact (hmeas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      · exact ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hbdd (x - y)
    have hcont : Continuous (iterConvBSpline (m + 2)) := by
      refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
      have hdom : ∀ x, ∀ᵐ y ∂volume, y ∈ Set.uIoc (-1 / 2 : ℝ) (1 / 2) →
          ‖iterConvBSpline (m + 1) (x - y)‖ ≤ (1 : ℝ) := fun x ↦
        ae_of_all _ fun y _ ↦ by simpa [Real.norm_eq_abs] using hbdd (x - y)
      have hlim : ∀ᵐ y ∂volume, y ∈ Set.uIoc (-1 / 2 : ℝ) (1 / 2) →
          Tendsto (fun x ↦ iterConvBSpline (m + 1) (x - y)) (𝓝 x₀)
            (𝓝 (iterConvBSpline (m + 1) (x₀ - y))) := by
        by_cases hm : 1 ≤ m
        · exact ae_of_all _ fun y _ ↦ ((ih.2.2.2 hm).continuousAt.comp
            (continuousAt_id.sub continuousAt_const)).tendsto
        · obtain rfl : m = 0 := by omega
          have h3 : ∀ᵐ y : ℝ, y ≠ x₀ + 1 / 2 := MeasureTheory.volume.ae_ne (x₀ + 1 / 2)
          have h4 : ∀ᵐ y : ℝ, y ≠ x₀ - 1 / 2 := MeasureTheory.volume.ae_ne (x₀ - 1 / 2)
          filter_upwards [h3, h4] with y hy1 hy2 _
          change Tendsto (fun x ↦ iterConvBSpline 1 (x - y)) (𝓝 x₀)
            (𝓝 (iterConvBSpline 1 (x₀ - y)))
          by_cases hx : x₀ - y ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)
          · have h_ev : ∀ᶠ x in 𝓝 x₀, x - y ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) :=
              (continuousAt_id.sub continuousAt_const).preimage_mem_nhds
                (isOpen_Ioo.mem_nhds hx)
            rw [iterConvBSpline_one_apply, Set.indicator_of_mem (Ioo_subset_Icc_self hx)]
            refine Tendsto.congr' ?_ tendsto_const_nhds
            filter_upwards [h_ev] with x hxx
            rw [iterConvBSpline_one_apply, Set.indicator_of_mem (Ioo_subset_Icc_self hxx)]
          · have hnot : x₀ - y ∉ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
              intro hmem
              rcases eq_or_lt_of_le hmem.1 with h | h
              · exact hy1 (by linarith)
              rcases eq_or_lt_of_le hmem.2 with h' | h'
              · exact hy2 (by linarith)
              · exact hx ⟨h, h'⟩
            have h_ev : ∀ᶠ x in 𝓝 x₀, x - y ∉ Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
              (continuousAt_id.sub continuousAt_const).preimage_mem_nhds
                (isClosed_Icc.isOpen_compl.mem_nhds hnot)
            rw [iterConvBSpline_one_apply, Set.indicator_of_notMem hnot]
            refine Tendsto.congr' ?_ tendsto_const_nhds
            filter_upwards [h_ev] with x hxx
            rw [iterConvBSpline_one_apply, Set.indicator_of_notMem hxx]
      change Tendsto (fun x ↦ iterConvBSpline (m + 2) x) (𝓝 x₀)
        (𝓝 (iterConvBSpline (m + 2) x₀))
      simp only [iterConvBSpline_succ_succ_apply]
      have hmeas_ev : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable
          (fun y ↦ iterConvBSpline (m + 1) (x - y))
          (volume.restrict (Set.uIoc (-1 / 2 : ℝ) (1 / 2))) :=
        Eventually.of_forall fun x ↦ by
          rw [Set.uIoc_of_le (by norm_num)]
          exact (hint x).1.aestronglyMeasurable
      exact intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 1)
        hmeas_ev (Eventually.of_forall hdom) intervalIntegrable_const hlim
    refine ⟨fun x ↦ ?_, fun x ↦ ?_, hcont.measurable, fun _ ↦ hcont⟩
    · rw [iterConvBSpline_succ_succ_apply]
      exact intervalIntegral.integral_nonneg (by norm_num) fun y _ ↦ ih.1 (x - y)
    · rw [iterConvBSpline_succ_succ_apply]
      calc ∫ y in (-1 / 2 : ℝ)..(1 / 2), iterConvBSpline (m + 1) (x - y)
          ≤ ∫ _ in (-1 / 2 : ℝ)..(1 / 2), (1 : ℝ) :=
            intervalIntegral.integral_mono_on (by norm_num) (hint x) intervalIntegrable_const
              fun y _ ↦ ih.2.1 (x - y)
        _ = 1 := by simp; norm_num

/-- Nonnegativity of `iterConvBSpline`. -/
theorem iterConvBSpline_nonneg (m : ℕ) (x : ℝ) : 0 ≤ iterConvBSpline (m + 1) x :=
  (iterConvBSpline_props m).1 x

/-- Upper bound `iterConvBSpline (m + 1) x ≤ 1`. -/
theorem iterConvBSpline_le_one (m : ℕ) (x : ℝ) : iterConvBSpline (m + 1) x ≤ 1 :=
  (iterConvBSpline_props m).2.1 x

/-- Measurability of `iterConvBSpline ℓ`. -/
theorem measurable_iterConvBSpline : ∀ (ℓ : ℕ), Measurable (iterConvBSpline ℓ)
  | 0 => measurable_const
  | m + 1 => (iterConvBSpline_props m).2.2.1

/-- Continuity of `iterConvBSpline (m + 2)` for all `m : ℕ`. -/
theorem continuous_iterConvBSpline (m : ℕ) : Continuous (iterConvBSpline (m + 2)) :=
  (iterConvBSpline_props (m + 1)).2.2.2 (by omega)

/-- Global Lebesgue integrability of `iterConvBSpline (m + 1)`. -/
theorem integrable_iterConvBSpline (m : ℕ) : Integrable (iterConvBSpline (m + 1)) := by
  have hsupp : ∀ x ∉ Set.Icc (-(((m + 1 : ℕ) : ℝ) / 2)) (((m + 1 : ℕ) : ℝ) / 2),
      iterConvBSpline (m + 1) x = 0 := fun x hx ↦ by
    apply iterConvBSpline_eq_zero_of_abs_gt m
    by_contra hle
    rw [not_lt, abs_le] at hle
    exact hx hle
  have h1 : IntegrableOn (iterConvBSpline (m + 1))
      (Set.Icc (-(((m + 1 : ℕ) : ℝ) / 2)) (((m + 1 : ℕ) : ℝ) / 2)) volume := by
    refine (integrableOn_const (by simp) : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) _ volume).mono'
      (measurable_iterConvBSpline (m + 1)).aestronglyMeasurable ?_
    exact ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (iterConvBSpline_nonneg m x)]
      exact iterConvBSpline_le_one m x
  exact h1.integrable_of_forall_notMem_eq_zero hsupp

/-- Even symmetry of `iterConvBSpline`:
$\widetilde{\psi}^{(\ell)}(-x) = \widetilde{\psi}^{(\ell)}(x)$. -/
theorem iterConvBSpline_neg : ∀ (ℓ : ℕ) (x : ℝ), iterConvBSpline ℓ (-x) = iterConvBSpline ℓ x
  | 0, _ => rfl
  | 1, x => centralBSpline_neg 1 x
  | m + 2, x => by
    rw [iterConvBSpline_succ_succ_apply, iterConvBSpline_succ_succ_apply]
    have hcomp := intervalIntegral.integral_comp_neg
      (fun y ↦ iterConvBSpline (m + 1) (-x - y)) (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    have hsub :
        (∫ y in (-1 / 2 : ℝ)..(1 / 2), iterConvBSpline (m + 1) (-x - -y)) =
        ∫ y in (-1 / 2 : ℝ)..(1 / 2), iterConvBSpline (m + 1) (-x - y) := by
      convert hcomp using 2 <;> norm_num
    rw [← hsub]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    have heq : -x - -y = -(x - y) := by ring
    rw [heq, iterConvBSpline_neg (m + 1)]

/-- Change-of-variables rewriting `iterConvBSpline (m + 2) x` as an interval integral from
`x - 1/2` to `x + 1/2`. -/
private lemma iterConvBSpline_succ_succ_eq_interval (m : ℕ) (x : ℝ) :
    iterConvBSpline (m + 2) x =
      ∫ z in (x - 1 / 2)..(x + 1 / 2), iterConvBSpline (m + 1) z := by
  rw [iterConvBSpline_succ_succ_apply]
  have h := intervalIntegral.integral_comp_sub_left
    (fun z ↦ iterConvBSpline (m + 1) z) x (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
  have ha : x - (1 / 2 : ℝ) = x - 1 / 2 := rfl
  have hb : x - (-1 / 2 : ℝ) = x + 1 / 2 := by ring
  rw [h, ha, hb]

/-- Explicit piecewise formula for `iterConvBSpline 2`:
$\widetilde{\psi}^{(2)}(x) = \max(0, 1 - |x|)$. -/
lemma iterConvBSpline_two_apply (x : ℝ) :
    iterConvBSpline 2 x = max 0 (1 - |x|) := by
  rw [iterConvBSpline_succ_succ_eq_interval 0 x]
  have h_eq : (fun z ↦ iterConvBSpline 1 z) =
      Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun _ ↦ 1) := rfl
  rw [h_eq]
  have hsplit : ∀ a b : ℝ, a ≤ b →
      ∫ z in a..b, Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun _ ↦ (1 : ℝ)) z =
      if b ≤ -1 / 2 ∨ 1 / 2 ≤ a then 0
      else min (1 / 2) b - max (-1 / 2) a := by
    intro a b hab
    by_cases hdisj : b ≤ -1 / 2 ∨ 1 / 2 ≤ a
    · simp only [hdisj, ↓reduceIte]
      refine intervalIntegral.integral_zero_ae ?_
      filter_upwards [MeasureTheory.volume.ae_ne (-1 / 2 : ℝ),
        MeasureTheory.volume.ae_ne (1 / 2 : ℝ)] with z hz1 hz2 hz_mem
      rw [Set.uIoc_of_le hab] at hz_mem
      rw [Set.indicator_of_notMem]
      rintro ⟨hz_ge, hz_le⟩
      rcases hdisj with h | h
      · exact hz1 (by linarith [hz_mem.2])
      · exact hz2 (by linarith [hz_mem.1])
    · simp only [hdisj, ↓reduceIte]
      push Not at hdisj
      let c := max (-1 / 2) a
      let d := min (1 / 2) b
      have hcd : c ≤ d := by
        simp only [c, d, le_min_iff, max_le_iff]
        exact ⟨⟨by norm_num, hdisj.2.le⟩, ⟨hdisj.1.le, hab⟩⟩
      have h_int_all : ∀ p q : ℝ, IntervalIntegrable
          (Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun _ ↦ (1 : ℝ))) volume p q := by
        intro p q
        refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' ?_ ?_
        · exact (measurable_const.indicator measurableSet_Icc).aestronglyMeasurable
        · exact ae_of_all _ fun z ↦ by
            dsimp only
            rw [Real.norm_eq_abs, Set.indicator_apply]
            split_ifs <;> norm_num
      rw [← intervalIntegral.integral_add_adjacent_intervals (h_int_all a c)
          ((h_int_all c d).trans (h_int_all d b)),
        ← intervalIntegral.integral_add_adjacent_intervals (h_int_all c d) (h_int_all d b)]
      have hi1 : ∫ z in a..c,
          Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun _ ↦ (1 : ℝ)) z = 0 := by
        rcases le_or_gt (-1 / 2) a with ha | ha
        · simp [c, max_eq_right ha]
        · have hc_eq : c = -1 / 2 := max_eq_left ha.le
          rw [hc_eq]
          refine intervalIntegral.integral_zero_ae ?_
          filter_upwards [MeasureTheory.volume.ae_ne (-1 / 2 : ℝ)] with z hz hz_mem
          rw [Set.uIoc_of_le ha.le] at hz_mem
          rw [Set.indicator_of_notMem]
          rintro ⟨hz1, _⟩
          exact hz (le_antisymm hz_mem.2 hz1)
      have hi3 : ∫ z in d..b,
          Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun _ ↦ (1 : ℝ)) z = 0 := by
        rcases le_or_gt b (1 / 2) with hb | hb
        · simp [d, min_eq_right hb]
        · have hd_eq : d = 1 / 2 := min_eq_left hb.le
          rw [hd_eq]
          refine intervalIntegral.integral_zero_ae ?_
          filter_upwards [MeasureTheory.volume.ae_ne (1 / 2 : ℝ)] with z hz hz_mem
          rw [Set.uIoc_of_le hb.le] at hz_mem
          rw [Set.indicator_of_notMem]
          rintro ⟨_, hz2⟩
          exact hz (le_antisymm hz2 hz_mem.1.le)
      have hi2 : ∫ z in c..d,
          Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun _ ↦ (1 : ℝ)) z = d - c := by
        have hcongr : ∫ z in c..d,
            Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun _ ↦ (1 : ℝ)) z =
            ∫ _ in c..d, (1 : ℝ) := by
          refine intervalIntegral.integral_congr fun z hz ↦ ?_
          rw [Set.uIcc_of_le hcd] at hz
          rw [Set.indicator_of_mem]
          exact ⟨le_trans (le_max_left _ _) hz.1, le_trans hz.2 (min_le_left _ _)⟩
        rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]
      rw [hi1, hi2, hi3, zero_add, add_zero]
  rw [hsplit (x - 1 / 2) (x + 1 / 2) (by linarith)]
  split_ifs with h
  · symm
    refine max_eq_left ?_
    rcases le_or_gt 0 x with hx | hx <;> rcases h with h | h
    · rw [abs_of_nonneg hx]; linarith
    · rw [abs_of_nonneg hx]; linarith
    · rw [abs_of_neg hx]; linarith
    · rw [abs_of_neg hx]; linarith
  · push Not at h
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx, min_eq_left (by linarith), max_eq_right (by linarith),
        max_eq_right (by linarith)]
      ring
    · rw [abs_of_neg hx, min_eq_right (by linarith), max_eq_left (by linarith),
        max_eq_right (by linarith)]
      ring

/-- Almost-everywhere agreement of `centralBSpline 2` and `iterConvBSpline 2`. -/
private lemma centralBSpline_two_ae_eq :
    centralBSpline 2 =ᵐ[volume] iterConvBSpline 2 := by
  have h_ae : ∀ᵐ x : ℝ, x ≠ 0 := MeasureTheory.volume.ae_ne (0 : ℝ)
  filter_upwards [h_ae] with x hx
  rw [iterConvBSpline_two_apply, centralBSpline_succ_succ_apply]
  simp only [Nat.zero_add, Nat.cast_one, div_one, one_mul]
  rw [centralBSpline_one_apply, centralBSpline_one_apply]
  rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
  · have h1 : x + 1 / 2 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) ↔ -1 ≤ x := by
      simp only [Set.mem_Icc]
      exact ⟨fun h ↦ by linarith [h.1], fun h ↦ ⟨by linarith, by linarith⟩⟩
    have h2 : ¬(x - 1 / 2 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
      simp only [Set.mem_Icc, not_and, not_le]
      intro _; linarith
    rw [Set.indicator_of_notMem h2, mul_zero, add_zero, abs_of_neg hx_neg]
    by_cases hge : -1 ≤ x
    · rw [Set.indicator_of_mem (h1.mpr hge), mul_one, max_eq_right (by linarith)]
      ring
    · rw [Set.indicator_of_notMem (mt h1.mp hge), mul_zero, max_eq_left (by linarith)]
  · have h1 : ¬(x + 1 / 2 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
      simp only [Set.mem_Icc, not_and, not_le]
      intro _; linarith
    have h2 : x - 1 / 2 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) ↔ x ≤ 1 := by
      simp only [Set.mem_Icc]
      exact ⟨fun h ↦ by linarith [h.2], fun h ↦ ⟨by linarith, by linarith⟩⟩
    rw [Set.indicator_of_notMem h1, mul_zero, zero_add, abs_of_pos hx_pos]
    by_cases hle : x ≤ 1
    · rw [Set.indicator_of_mem (h2.mpr hle), mul_one, max_eq_right (by linarith)]
      ring
    · rw [Set.indicator_of_notMem (mt h2.mp hle), mul_zero, max_eq_left (by linarith)]

/-- Derivative of `iterConvBSpline (m + 2)` at any point `x` when `m ≥ 1`. -/
private lemma hasDerivAt_iterConvBSpline (m : ℕ) (hm : 1 ≤ m) (x : ℝ) :
    HasDerivAt (iterConvBSpline (m + 2))
      (iterConvBSpline (m + 1) (x + 1 / 2) - iterConvBSpline (m + 1) (x - 1 / 2)) x := by
  have hcont : Continuous (iterConvBSpline (m + 1)) := (iterConvBSpline_props m).2.2.2 hm
  have h_eq : iterConvBSpline (m + 2) =
      fun u ↦ (∫ z in (0 : ℝ)..(u + 1 / 2), iterConvBSpline (m + 1) z) -
        ∫ z in (0 : ℝ)..(u - 1 / 2), iterConvBSpline (m + 1) z := by
    ext u
    rw [iterConvBSpline_succ_succ_eq_interval]
    exact (intervalIntegral.integral_interval_sub_left
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  rw [h_eq]
  have hd1 : HasDerivAt (fun u : ℝ ↦ ∫ z in (0 : ℝ)..(u + 1 / 2), iterConvBSpline (m + 1) z)
      (iterConvBSpline (m + 1) (x + 1 / 2)) x := by
    have h0 := (hcont.integral_hasStrictDerivAt (0 : ℝ) (x + 1 / 2)).hasDerivAt
    have h1 : HasDerivAt (fun u : ℝ ↦ u + 1 / 2) 1 x := (hasDerivAt_id x).add_const (1 / 2 : ℝ)
    simpa [Function.comp_def] using h0.comp x h1
  have hd2 : HasDerivAt (fun u : ℝ ↦ ∫ z in (0 : ℝ)..(u - 1 / 2), iterConvBSpline (m + 1) z)
      (iterConvBSpline (m + 1) (x - 1 / 2)) x := by
    have h0 := (hcont.integral_hasStrictDerivAt (0 : ℝ) (x - 1 / 2)).hasDerivAt
    have h1 : HasDerivAt (fun u : ℝ ↦ u - 1 / 2) 1 x := (hasDerivAt_id x).sub_const (1 / 2 : ℝ)
    simpa [Function.comp_def] using h0.comp x h1
  exact hd1.fun_sub hd2

/-- Derivative of `iterConvBSpline 2` away from `{-1, 0, 1}`. -/
private lemma hasDerivAt_iterConvBSpline_two {x : ℝ}
    (hx1 : x ≠ -1) (hx0 : x ≠ 0) (hx2 : x ≠ 1) :
    HasDerivAt (iterConvBSpline 2)
      (iterConvBSpline 1 (x + 1 / 2) - iterConvBSpline 1 (x - 1 / 2)) x := by
  rcases lt_or_gt_of_ne hx0 with hx_neg | hx_pos
  · rcases lt_or_gt_of_ne hx1 with hlt | hgt
    · have h0 : iterConvBSpline 2 =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hlt] with u hu
        have hu' : u < -1 := hu
        rw [iterConvBSpline_two_apply, abs_of_neg (by linarith), max_eq_left (by linarith)]
      have hrhs : iterConvBSpline 1 (x + 1 / 2) - iterConvBSpline 1 (x - 1 / 2) = 0 := by
        rw [iterConvBSpline_one_apply, iterConvBSpline_one_apply,
          Set.indicator_of_notMem, Set.indicator_of_notMem]
        · ring
        · simp only [Set.mem_Icc, not_and, not_le]; intro _; linarith
        · simp only [Set.mem_Icc, not_and, not_le]; intro _; linarith
      rw [hrhs]
      exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h0
    · have h1 : iterConvBSpline 2 =ᶠ[𝓝 x] fun u ↦ 1 + u := by
        filter_upwards [Ioo_mem_nhds hgt hx_neg] with u hu
        rw [iterConvBSpline_two_apply, abs_of_neg hu.2, max_eq_right (by linarith [hu.1])]
        ring
      have hrhs : iterConvBSpline 1 (x + 1 / 2) - iterConvBSpline 1 (x - 1 / 2) = 1 := by
        rw [iterConvBSpline_one_apply, iterConvBSpline_one_apply,
          Set.indicator_of_mem (by constructor <;> linarith),
          Set.indicator_of_notMem (by simp only [Set.mem_Icc, not_and, not_le]; intro _; linarith)]
        ring
      rw [hrhs]
      have h_add : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id x)
      exact h_add.congr_of_eventuallyEq h1
  · rcases lt_or_gt_of_ne hx2 with hlt | hgt
    · have h1 : iterConvBSpline 2 =ᶠ[𝓝 x] fun u ↦ 1 - u := by
        filter_upwards [Ioo_mem_nhds hx_pos hlt] with u hu
        rw [iterConvBSpline_two_apply, abs_of_pos hu.1, max_eq_right (by linarith [hu.2])]
      have hrhs : iterConvBSpline 1 (x + 1 / 2) - iterConvBSpline 1 (x - 1 / 2) = -1 := by
        rw [iterConvBSpline_one_apply, iterConvBSpline_one_apply,
          Set.indicator_of_notMem (by simp only [Set.mem_Icc, not_and, not_le]; intro _; linarith),
          Set.indicator_of_mem (by constructor <;> linarith)]
        ring
      rw [hrhs]
      have h_sub : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
      exact h_sub.congr_of_eventuallyEq h1
    · have h0 : iterConvBSpline 2 =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hgt] with u hu
        have hu' : 1 < u := hu
        rw [iterConvBSpline_two_apply, abs_of_pos (by linarith), max_eq_left (by linarith)]
      have hrhs : iterConvBSpline 1 (x + 1 / 2) - iterConvBSpline 1 (x - 1 / 2) = 0 := by
        rw [iterConvBSpline_one_apply, iterConvBSpline_one_apply,
          Set.indicator_of_notMem, Set.indicator_of_notMem]
        · ring
        · simp only [Set.mem_Icc, not_and, not_le]; intro _; linarith
        · simp only [Set.mem_Icc, not_and, not_le]; intro _; linarith
      rw [hrhs]
      exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h0

/-- Exact closed-form evaluation of `iterConvBSpline 3` on `ℝ`, derived from `iterConvBSpline 2`. -/
private lemma iterConvBSpline_three_apply (x : ℝ) :
    iterConvBSpline 3 x =
      ((3 / 2 + x) * iterConvBSpline 2 (x + 1 / 2) +
        (3 / 2 - x) * iterConvBSpline 2 (x - 1 / 2)) / 2 := by
  let R : ℝ → ℝ := fun u ↦
    ((3 / 2 + u) * iterConvBSpline 2 (u + 1 / 2) +
      (3 / 2 - u) * iterConvBSpline 2 (u - 1 / 2)) / 2
  have hL_cont : Continuous (iterConvBSpline 3) := continuous_iterConvBSpline 1
  have hR_cont : Continuous R := by
    have hc2 := continuous_iterConvBSpline 0
    dsimp [R]; fun_prop
  have h2p : ∀ z, iterConvBSpline 2 (z + 1 / 2) = max 0 (1 - |z + 1 / 2|) :=
    fun z ↦ iterConvBSpline_two_apply (z + 1 / 2)
  have h2m : ∀ z, iterConvBSpline 2 (z - 1 / 2) = max 0 (1 - |z - 1 / 2|) :=
    fun z ↦ iterConvBSpline_two_apply (z - 1 / 2)
  have h_deriv_R : ∀ z : ℝ,
      z ∉ ({-3 / 2, -1 / 2, 1 / 2, 3 / 2} : Set ℝ) →
      HasDerivAt R (iterConvBSpline 2 (z + 1 / 2) - iterConvBSpline 2 (z - 1 / 2)) z := by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
    rcases hz with ⟨hz1, hz2, hz3, hz4⟩
    rcases lt_or_gt_of_ne hz1 with h1 | h1
    · have h_ev : R =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds h1] with u hu
        have hu' : u < -3 / 2 := hu
        dsimp [R]; rw [h2p, h2m]
        rw [abs_of_neg (by linarith), abs_of_neg (by linarith),
          max_eq_left (by linarith), max_eq_left (by linarith)]
        ring
      have hrhs : iterConvBSpline 2 (z + 1 / 2) - iterConvBSpline 2 (z - 1 / 2) = 0 := by
        rw [h2p, h2m, abs_of_neg (by linarith), abs_of_neg (by linarith),
          max_eq_left (by linarith), max_eq_left (by linarith)]
        ring
      rw [hrhs]
      exact (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq h_ev
    · rcases lt_or_gt_of_ne hz2 with h2 | h2
      · have h_ev : R =ᶠ[𝓝 z] fun u ↦ (3 / 2 + u) ^ 2 / 2 := by
          filter_upwards [Ioo_mem_nhds h1 h2] with u hu
          dsimp [R]; rw [h2p, h2m]
          rw [abs_of_neg (by linarith [hu.2]), abs_of_neg (by linarith [hu.2]),
            max_eq_right (by linarith [hu.1]), max_eq_left (by linarith [hu.2])]
          ring
        have hrhs : iterConvBSpline 2 (z + 1 / 2) - iterConvBSpline 2 (z - 1 / 2) = 3 / 2 + z := by
          rw [h2p, h2m, abs_of_neg (by linarith), abs_of_neg (by linarith),
            max_eq_right (by linarith), max_eq_left (by linarith)]
          ring
        rw [hrhs]
        have hlin : HasDerivAt (fun u : ℝ ↦ 3 / 2 + u) 1 z := by
          simpa using (hasDerivAt_const z (3 / 2 : ℝ)).fun_add (hasDerivAt_id z)
        have hd : HasDerivAt (fun u : ℝ ↦ (3 / 2 + u) ^ 2 / 2) (3 / 2 + z) z := by
          convert (hlin.fun_pow 2).div_const (2 : ℝ) using 1
          simp
        exact hd.congr_of_eventuallyEq h_ev
      · rcases lt_or_gt_of_ne hz3 with h3 | h3
        · have h_ev : R =ᶠ[𝓝 z] fun u ↦ 3 / 4 - u ^ 2 := by
            filter_upwards [Ioo_mem_nhds h2 h3] with u hu
            dsimp [R]; rw [h2p, h2m]
            rw [abs_of_pos (by linarith [hu.1]), abs_of_neg (by linarith [hu.2]),
              max_eq_right (by linarith [hu.2]), max_eq_right (by linarith [hu.1])]
            ring
          have hrhs : iterConvBSpline 2 (z + 1 / 2) - iterConvBSpline 2 (z - 1 / 2) = -2 * z := by
            rw [h2p, h2m, abs_of_pos (by linarith), abs_of_neg (by linarith),
              max_eq_right (by linarith), max_eq_right (by linarith)]
            ring
          rw [hrhs]
          have hd : HasDerivAt (fun u : ℝ ↦ 3 / 4 - u ^ 2) (-2 * z) z := by
            have hd_sq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * z) z := by
              simpa using hasDerivAt_pow 2 z
            convert (hasDerivAt_const z (3 / 4 : ℝ)).fun_sub hd_sq using 1
            ring
          exact hd.congr_of_eventuallyEq h_ev
        · rcases lt_or_gt_of_ne hz4 with h4 | h4
          · have h_ev : R =ᶠ[𝓝 z] fun u ↦ (3 / 2 - u) ^ 2 / 2 := by
              filter_upwards [Ioo_mem_nhds h3 h4] with u hu
              dsimp [R]; rw [h2p, h2m]
              rw [abs_of_pos (by linarith [hu.1]), abs_of_pos (by linarith [hu.1]),
                max_eq_left (by linarith [hu.1]), max_eq_right (by linarith [hu.2])]
              ring
            have hrhs :
                iterConvBSpline 2 (z + 1 / 2) - iterConvBSpline 2 (z - 1 / 2) = -(3 / 2 - z) := by
              rw [h2p, h2m, abs_of_pos (by linarith), abs_of_pos (by linarith),
                max_eq_left (by linarith), max_eq_right (by linarith)]
              ring
            rw [hrhs]
            have hsub : HasDerivAt (fun u : ℝ ↦ 3 / 2 - u) (-1) z := by
              simpa using (hasDerivAt_const z (3 / 2 : ℝ)).fun_sub (hasDerivAt_id z)
            have hd : HasDerivAt (fun u : ℝ ↦ (3 / 2 - u) ^ 2 / 2) (-(3 / 2 - z)) z := by
              convert (hsub.fun_pow 2).div_const (2 : ℝ) using 1
              simp; ring
            exact hd.congr_of_eventuallyEq h_ev
          · have h_ev : R =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
              filter_upwards [Ioi_mem_nhds h4] with u hu
              have hu' : 3 / 2 < u := hu
              dsimp [R]; rw [h2p, h2m]
              rw [abs_of_pos (by linarith), abs_of_pos (by linarith),
                max_eq_left (by linarith), max_eq_left (by linarith)]
              ring
            have hrhs : iterConvBSpline 2 (z + 1 / 2) - iterConvBSpline 2 (z - 1 / 2) = 0 := by
              rw [h2p, h2m, abs_of_pos (by linarith), abs_of_pos (by linarith),
                max_eq_left (by linarith), max_eq_left (by linarith)]
              ring
            rw [hrhs]
            exact (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq h_ev
  let D : ℝ → ℝ := fun u ↦ iterConvBSpline 3 u - R u
  have hD_cont : Continuous D := hL_cont.sub hR_cont
  have hD_deriv : ∀ z : ℝ, z ∉ ({-3 / 2, -1 / 2, 1 / 2, 3 / 2} : Set ℝ) →
      HasDerivAt D 0 z := fun z hz ↦ by
    have h1 := hasDerivAt_iterConvBSpline 1 le_rfl z
    have h2 := h_deriv_R z hz
    simpa [D] using h1.fun_sub h2
  have hD_supp : ∀ u ≤ (-2 : ℝ), D u = 0 := fun u hu ↦ by
    dsimp [D, R]
    rw [iterConvBSpline_eq_zero_of_abs_gt 2 (by rw [abs_of_neg (by linarith)]; norm_num; linarith),
      iterConvBSpline_eq_zero_of_abs_gt 1 (by rw [abs_of_neg (by linarith)]; norm_num; linarith),
      iterConvBSpline_eq_zero_of_abs_gt 1 (by rw [abs_of_neg (by linarith)]; norm_num; linarith)]
    ring
  have hseg : ∀ a b : ℝ, a ≤ b → (∀ z ∈ Set.Ioo a b, HasDerivAt D 0 z) → D b = D a := by
    intro a b hab hd
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hD_cont.continuousOn
      hd (intervalIntegrable_const (c := (0 : ℝ)))
    rw [intervalIntegral.integral_zero] at hftc
    linarith
  have hm32 : D (-3 / 2) = 0 := by
    rw [hseg (-2) (-3 / 2) (by norm_num) (fun z hz ↦ hD_deriv z (by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨by linarith [hz.2], by linarith [hz.2], by linarith [hz.2], by linarith [hz.2]⟩)),
      hD_supp (-2) le_rfl]
  have hm12 : D (-1 / 2) = 0 := by
    rw [hseg (-3 / 2) (-1 / 2) (by norm_num) (fun z hz ↦ hD_deriv z (by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨by linarith [hz.1], by linarith [hz.2], by linarith [hz.2], by linarith [hz.2]⟩)),
      hm32]
  have h12 : D (1 / 2) = 0 := by
    rw [hseg (-1 / 2) (1 / 2) (by norm_num) (fun z hz ↦ hD_deriv z (by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨by linarith [hz.1], by linarith [hz.1], by linarith [hz.2], by linarith [hz.2]⟩)),
      hm12]
  have h32 : D (3 / 2) = 0 := by
    rw [hseg (1 / 2) (3 / 2) (by norm_num) (fun z hz ↦ hD_deriv z (by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨by linarith [hz.1], by linarith [hz.1], by linarith [hz.1], by linarith [hz.2]⟩)),
      h12]
  have hD_zero : D x = 0 := by
    rcases le_or_gt x (-2) with hx0 | hx0
    · exact hD_supp x hx0
    · rcases le_or_gt x (-3 / 2) with hx1 | hx1
      · rw [hseg (-2) x hx0.le (fun z hz ↦ hD_deriv z (by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          exact ⟨by linarith [hz.2], by linarith [hz.2], by linarith [hz.2],
            by linarith [hz.2]⟩)),
          hD_supp (-2) le_rfl]
      · rcases le_or_gt x (-1 / 2) with hx2 | hx2
        · rw [hseg (-3 / 2) x hx1.le (fun z hz ↦ hD_deriv z (by
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
            exact ⟨by linarith [hz.1], by linarith [hz.2], by linarith [hz.2],
              by linarith [hz.2]⟩)),
            hm32]
        · rcases le_or_gt x (1 / 2) with hx3 | hx3
          · rw [hseg (-1 / 2) x hx2.le (fun z hz ↦ hD_deriv z (by
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
              exact ⟨by linarith [hz.1], by linarith [hz.1], by linarith [hz.2],
                by linarith [hz.2]⟩)),
              hm12]
          · rcases le_or_gt x (3 / 2) with hx4 | hx4
            · rw [hseg (1 / 2) x hx3.le (fun z hz ↦ hD_deriv z (by
                simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
                exact ⟨by linarith [hz.1], by linarith [hz.1], by linarith [hz.1],
                  by linarith [hz.2]⟩)),
                h12]
            · rw [hseg (3 / 2) x hx4.le (fun z hz ↦ hD_deriv z (by
                simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
                exact ⟨by linarith [hz.1], by linarith [hz.1], by linarith [hz.1],
                  by linarith [hz.1]⟩)),
                h32]
  exact sub_eq_zero.mp hD_zero

/-- The iterated convolution B-spline `iterConvBSpline` satisfies the exact Cox–de Boor recurrence
everywhere for all $\ell = m + 2 \ge 2$. -/
private lemma iterConvBSpline_cox_de_boor :
    ∀ (m : ℕ) (x : ℝ),
      ((m + 2 : ℕ) : ℝ) * iterConvBSpline (m + 3) x =
        ((((m + 2 : ℕ) : ℝ) + 1) / 2 + x) * iterConvBSpline (m + 2) (x + 1 / 2) +
          ((((m + 2 : ℕ) : ℝ) + 1) / 2 - x) * iterConvBSpline (m + 2) (x - 1 / 2)
  | 0, x => by
    have h3 := iterConvBSpline_three_apply x
    push_cast
    linarith
  | m + 1, x => by
    let D : ℝ → ℝ := fun u ↦
      ((m + 3 : ℕ) : ℝ) * iterConvBSpline (m + 4) u -
        (((((m + 3 : ℕ) : ℝ) + 1) / 2 + u) * iterConvBSpline (m + 3) (u + 1 / 2) +
          ((((m + 3 : ℕ) : ℝ) + 1) / 2 - u) * iterConvBSpline (m + 3) (u - 1 / 2))
    have hD_deriv : ∀ u : ℝ, HasDerivAt D 0 u := by
      intro u
      have hd4 := hasDerivAt_iterConvBSpline (m + 2) (by omega) u
      have hd3p : HasDerivAt (fun z : ℝ ↦ iterConvBSpline (m + 3) (z + 1 / 2))
          (iterConvBSpline (m + 2) (u + 1 / 2 + 1 / 2) -
            iterConvBSpline (m + 2) (u + 1 / 2 - 1 / 2)) u := by
        have h0 := (hasDerivAt_iterConvBSpline (m + 1) (by omega) (u + 1 / 2)).comp u
          ((hasDerivAt_id u).add_const (1 / 2 : ℝ))
        simpa [Function.comp_def] using h0
      have hd3m : HasDerivAt (fun z : ℝ ↦ iterConvBSpline (m + 3) (z - 1 / 2))
          (iterConvBSpline (m + 2) (u - 1 / 2 + 1 / 2) -
            iterConvBSpline (m + 2) (u - 1 / 2 - 1 / 2)) u := by
        have h0 := (hasDerivAt_iterConvBSpline (m + 1) (by omega) (u - 1 / 2)).comp u
          ((hasDerivAt_id u).sub_const (1 / 2 : ℝ))
        simpa [Function.comp_def] using h0
      have hd_left : HasDerivAt (fun z : ℝ ↦ ((((m + 3 : ℕ) : ℝ) + 1) / 2 + z)) 1 u := by
        simpa using (hasDerivAt_const u ((((m + 3 : ℕ) : ℝ) + 1) / 2)).fun_add (hasDerivAt_id u)
      have hd_right : HasDerivAt (fun z : ℝ ↦ ((((m + 3 : ℕ) : ℝ) + 1) / 2 - z)) (-1) u := by
        simpa using (hasDerivAt_const u ((((m + 3 : ℕ) : ℝ) + 1) / 2)).fun_sub (hasDerivAt_id u)
      have hderiv := (hd4.const_mul ((m + 3 : ℕ) : ℝ)).fun_sub
        ((hd_left.fun_mul hd3p).fun_add (hd_right.fun_mul hd3m))
      have ih_p := iterConvBSpline_cox_de_boor m (u + 1 / 2)
      have ih_m := iterConvBSpline_cox_de_boor m (u - 1 / 2)
      have hc1 : u + 1 / 2 - 1 / 2 = u - 1 / 2 + 1 / 2 := by ring
      have h_alg :
          ((((m + 3 : ℕ) : ℝ) + 1) / 2 + u) *
              (iterConvBSpline (m + 2) (u + 1 / 2 + 1 / 2) -
                iterConvBSpline (m + 2) (u + 1 / 2 - 1 / 2)) +
            ((((m + 3 : ℕ) : ℝ) + 1) / 2 - u) *
              (iterConvBSpline (m + 2) (u - 1 / 2 + 1 / 2) -
                iterConvBSpline (m + 2) (u - 1 / 2 - 1 / 2)) =
            ((m + 2 : ℕ) : ℝ) * iterConvBSpline (m + 3) (u + 1 / 2) -
              ((m + 2 : ℕ) : ℝ) * iterConvBSpline (m + 3) (u - 1 / 2) := by
        calc ((((m + 3 : ℕ) : ℝ) + 1) / 2 + u) *
                (iterConvBSpline (m + 2) (u + 1 / 2 + 1 / 2) -
                  iterConvBSpline (m + 2) (u + 1 / 2 - 1 / 2)) +
              ((((m + 3 : ℕ) : ℝ) + 1) / 2 - u) *
                (iterConvBSpline (m + 2) (u - 1 / 2 + 1 / 2) -
                  iterConvBSpline (m + 2) (u - 1 / 2 - 1 / 2))
            = ((((m + 2 : ℕ) : ℝ) + 1) / 2 + (u + 1 / 2)) *
                  iterConvBSpline (m + 2) (u + 1 / 2 + 1 / 2) +
                ((((m + 2 : ℕ) : ℝ) + 1) / 2 - (u + 1 / 2)) *
                  iterConvBSpline (m + 2) (u + 1 / 2 - 1 / 2) -
              (((((m + 2 : ℕ) : ℝ) + 1) / 2 + (u - 1 / 2)) *
                  iterConvBSpline (m + 2) (u - 1 / 2 + 1 / 2) +
                ((((m + 2 : ℕ) : ℝ) + 1) / 2 - (u - 1 / 2)) *
                  iterConvBSpline (m + 2) (u - 1 / 2 - 1 / 2)) := by
              rw [hc1]; push_cast; ring
          _ = ((m + 2 : ℕ) : ℝ) * iterConvBSpline (m + 3) (u + 1 / 2) -
                ((m + 2 : ℕ) : ℝ) * iterConvBSpline (m + 3) (u - 1 / 2) := by
              rw [← ih_p, ← ih_m]
      have h_zero :
          ((m + 3 : ℕ) : ℝ) *
              (iterConvBSpline (m + 3) (u + 1 / 2) - iterConvBSpline (m + 3) (u - 1 / 2)) -
            ((1 * iterConvBSpline (m + 3) (u + 1 / 2) +
                ((((m + 3 : ℕ) : ℝ) + 1) / 2 + u) *
                  (iterConvBSpline (m + 2) (u + 1 / 2 + 1 / 2) -
                    iterConvBSpline (m + 2) (u + 1 / 2 - 1 / 2))) +
              ((-1) * iterConvBSpline (m + 3) (u - 1 / 2) +
                ((((m + 3 : ℕ) : ℝ) + 1) / 2 - u) *
                  (iterConvBSpline (m + 2) (u - 1 / 2 + 1 / 2) -
                    iterConvBSpline (m + 2) (u - 1 / 2 - 1 / 2)))) = 0 := by
        have hsum :
            ((m + 3 : ℕ) : ℝ) *
                (iterConvBSpline (m + 3) (u + 1 / 2) - iterConvBSpline (m + 3) (u - 1 / 2)) -
              ((1 * iterConvBSpline (m + 3) (u + 1 / 2) +
                  (((m + 2 : ℕ) : ℝ) * iterConvBSpline (m + 3) (u + 1 / 2) -
                    ((m + 2 : ℕ) : ℝ) * iterConvBSpline (m + 3) (u - 1 / 2))) +
                ((-1) * iterConvBSpline (m + 3) (u - 1 / 2))) = 0 := by
          push_cast; ring
        rw [← h_alg] at hsum
        linear_combination hsum
      have hderiv' : HasDerivAt D
          (((m + 3 : ℕ) : ℝ) *
              (iterConvBSpline (m + 3) (u + 1 / 2) - iterConvBSpline (m + 3) (u - 1 / 2)) -
            ((1 * iterConvBSpline (m + 3) (u + 1 / 2) +
                ((((m + 3 : ℕ) : ℝ) + 1) / 2 + u) *
                  (iterConvBSpline (m + 2) (u + 1 / 2 + 1 / 2) -
                    iterConvBSpline (m + 2) (u + 1 / 2 - 1 / 2))) +
              ((-1) * iterConvBSpline (m + 3) (u - 1 / 2) +
                ((((m + 3 : ℕ) : ℝ) + 1) / 2 - u) *
                  (iterConvBSpline (m + 2) (u - 1 / 2 + 1 / 2) -
                    iterConvBSpline (m + 2) (u - 1 / 2 - 1 / 2))))) u := by
        simpa [D] using hderiv
      rw [h_zero] at hderiv'
      exact hderiv'
    have hD_const : D x = D (-(((m + 4 : ℕ) : ℝ))) :=
      is_const_of_deriv_eq_zero (fun u ↦ (hD_deriv u).differentiableAt)
        (fun u ↦ (hD_deriv u).deriv) x (-(((m + 4 : ℕ) : ℝ)))
    have hD_van : D (-(((m + 4 : ℕ) : ℝ))) = 0 := by
      dsimp [D]
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hlt3 : ((m + 4 : ℕ) : ℝ) / 2 < |-(((m + 4 : ℕ) : ℝ))| := by
        rw [abs_neg, abs_of_pos (by positivity)]; push_cast; linarith [hm0]
      have hlt2p : ((m + 3 : ℕ) : ℝ) / 2 < |-(((m + 4 : ℕ) : ℝ)) + 1 / 2| := by
        rw [abs_of_neg (by push_cast; linarith [hm0])]; push_cast; linarith [hm0]
      have hlt2m : ((m + 3 : ℕ) : ℝ) / 2 < |-(((m + 4 : ℕ) : ℝ)) - 1 / 2| := by
        rw [abs_of_neg (by push_cast; linarith [hm0])]; push_cast; linarith [hm0]
      rw [iterConvBSpline_eq_zero_of_abs_gt (m + 3) hlt3,
        iterConvBSpline_eq_zero_of_abs_gt (m + 2) hlt2p,
        iterConvBSpline_eq_zero_of_abs_gt (m + 2) hlt2m]
      ring
    exact sub_eq_zero.mp (hD_const.trans hD_van)

/-- Almost-everywhere equivalence between `centralBSpline (m + 1)` and `iterConvBSpline (m + 1)`. -/
theorem centralBSpline_ae_eq_iterConvBSpline :
    ∀ (m : ℕ), centralBSpline (m + 1) =ᵐ[volume] iterConvBSpline (m + 1)
  | 0 => EventuallyEq.rfl
  | 1 => centralBSpline_two_ae_eq
  | m + 2 => by
    have ih := centralBSpline_ae_eq_iterConvBSpline (m + 1)
    have hshift_p : (fun x : ℝ ↦ centralBSpline (m + 2) (x + 1 / 2)) =ᵐ[volume]
        fun x ↦ iterConvBSpline (m + 2) (x + 1 / 2) := by
      have hmp : MeasurePreserving (fun x : ℝ ↦ x + 1 / 2) volume volume :=
        measurePreserving_add_right volume (1 / 2 : ℝ)
      exact hmp.quasiMeasurePreserving.ae_eq_comp ih
    have hshift_m : (fun x : ℝ ↦ centralBSpline (m + 2) (x - 1 / 2)) =ᵐ[volume]
        fun x ↦ iterConvBSpline (m + 2) (x - 1 / 2) := by
      have hmp : MeasurePreserving (fun x : ℝ ↦ x - 1 / 2) volume volume :=
        measurePreserving_sub_right volume (1 / 2 : ℝ)
      exact hmp.quasiMeasurePreserving.ae_eq_comp ih
    filter_upwards [hshift_p, hshift_m] with x hp hm
    rw [centralBSpline_succ_succ_apply, hp, hm]
    have hrec := iterConvBSpline_cox_de_boor m x
    have hpos : (((m + 2 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc (1 / ((m + 2 : ℕ) : ℝ)) *
          (((((m + 2 : ℕ) : ℝ) + 1) / 2 + x) * iterConvBSpline (m + 2) (x + 1 / 2) +
            ((((m + 2 : ℕ) : ℝ) + 1) / 2 - x) * iterConvBSpline (m + 2) (x - 1 / 2))
        = (1 / ((m + 2 : ℕ) : ℝ)) * (((m + 2 : ℕ) : ℝ) * iterConvBSpline (m + 3) x) := by
          rw [hrec]
      _ = iterConvBSpline (m + 3) x := by field_simp [hpos]

/-- Global Lebesgue integrability of `centralBSpline (m + 1)`. -/
theorem integrable_centralBSpline (m : ℕ) : Integrable (centralBSpline (m + 1)) :=
  (integrable_iterConvBSpline m).congr (centralBSpline_ae_eq_iterConvBSpline m).symm

/-- Explicit upper bound `centralBSpline (m + 1) x ≤ 1` for a.e. `x`. -/
theorem centralBSpline_ae_le_one (m : ℕ) :
    ∀ᵐ x : ℝ, centralBSpline (m + 1) x ≤ 1 := by
  filter_upwards [centralBSpline_ae_eq_iterConvBSpline m] with x hx
  rw [hx]
  exact iterConvBSpline_le_one m x

/-- Integral of `iterConvBSpline (m + 1)` over `ℝ` equals `1`. -/
theorem integral_iterConvBSpline : ∀ (m : ℕ), ∫ x : ℝ, iterConvBSpline (m + 1) x = 1
  | 0 => by
    have h_eq : iterConvBSpline 1 =
        Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun _ ↦ (1 : ℝ)) := rfl
    have h_one : Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun _ ↦ (1 : ℝ)) =
        Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (1 : ℝ → ℝ) := rfl
    rw [h_eq, h_one, integral_indicator_one measurableSet_Icc,
      Real.volume_real_Icc_of_le (by norm_num)]
    norm_num
  | m + 1 => by
    have h_ind : ∀ x, iterConvBSpline (m + 2) x =
        ∫ y : ℝ, Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun _ ↦ (1 : ℝ)) y *
          iterConvBSpline (m + 1) (x - y) := by
      intro x
      rw [iterConvBSpline_succ_succ_apply]
      have hint_ind : ∀ y : ℝ,
          Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun _ ↦ (1 : ℝ)) y *
            iterConvBSpline (m + 1) (x - y) =
          Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2))
            (fun y ↦ iterConvBSpline (m + 1) (x - y)) y := by
        intro y
        by_cases hy : y ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, one_mul]
        · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, zero_mul]
      simp_rw [hint_ind]
      rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
    simp_rw [h_ind]
    have h1 : Integrable (Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun _ ↦ (1 : ℝ))) :=
      (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
    have h2 : Integrable (iterConvBSpline (m + 1)) := integrable_iterConvBSpline m
    have h_prod : Integrable
        (fun p : ℝ × ℝ ↦
          Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun _ ↦ (1 : ℝ)) p.2 *
            iterConvBSpline (m + 1) (p.1 - p.2)) (volume.prod volume) := by
      simpa [ContinuousLinearMap.mul_apply'] using h1.convolution_integrand
        (ContinuousLinearMap.mul ℝ ℝ) h2
    rw [← integral_prod _ h_prod, integral_prod_symm _ h_prod]
    have h_inner : ∀ y : ℝ,
        (∫ x : ℝ,
          Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun _ ↦ (1 : ℝ)) y *
            iterConvBSpline (m + 1) (x - y)) =
        Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun _ ↦ (1 : ℝ)) y *
          ∫ z : ℝ, iterConvBSpline (m + 1) z := by
      intro y
      rw [integral_const_mul, integral_sub_right_eq_self]
    simp_rw [h_inner, integral_mul_const, integral_iterConvBSpline m, mul_one]
    have h_one : Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun _ ↦ (1 : ℝ)) =
        Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (1 : ℝ → ℝ) := rfl
    rw [h_one, integral_indicator_one measurableSet_Icc, Real.volume_real_Icc_of_le (by norm_num)]
    norm_num

/-- Unit integral of the central B-spline: $\int_{-\infty}^\infty \psi^{(m+1)}(x)\,dx = 1$. -/
theorem integral_centralBSpline (m : ℕ) : ∫ x : ℝ, centralBSpline (m + 1) x = 1 := by
  rw [integral_congr_ae (centralBSpline_ae_eq_iterConvBSpline m)]
  exact integral_iterConvBSpline m

end Papers.arxiv_2312_09592
