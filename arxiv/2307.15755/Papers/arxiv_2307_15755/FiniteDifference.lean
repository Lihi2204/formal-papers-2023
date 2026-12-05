module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hector Carmenate, Paul Bosch, Juan E.
   Nápoles, José M. Sigarreta, "Generalized Bernoulli Differential Equation", arXiv:2307.15755
   (v1), https://arxiv.org/abs/2307.15755. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Finite-Difference Schemes and Truncation Error Bounds for Generalized Bernoulli Equations

Formalization of Section 2.2 of Carmenate, Bosch, Nápoles, and Sigarreta, *Generalized Bernoulli
Differential Equation* (`arXiv:2307.15755v1`), developing the uniform mesh on $[a, b]$, exact
finite-difference remainder identities and quantitative truncation error bounds for all five
difference stencils, and the five discrete Bernoulli finite-difference schemes together with their
local consistency error bounds.

## Main declarations

* Uniform mesh: `fdStep`, `fdGrid`, `fdStep_pos`, `fdGrid_zero`, `fdGrid_succ`, `fdGrid_add`,
  `fdGrid_sub`, `fdGrid_last`, `fdGrid_mem_Icc`, `fdGrid_strictMono`.
* Truncation error formulas and quantitative bounds:
  `derivWithin_eq_forwardDiff_sub_remainder`, `deriv_eq_forwardDiff_sub_remainder`,
  `abs_deriv_sub_forwardDiff_le`, `derivWithin_eq_backwardDiff_add_remainder`,
  `deriv_eq_backwardDiff_add_remainder`, `abs_deriv_sub_backwardDiff_le`,
  `deriv_eq_midpointDiff_sub_remainder`, `abs_deriv_sub_midpointDiff_le`,
  `derivWithin_eq_backwardThreeDiff_add_remainder`, `deriv_eq_backwardThreeDiff_add_remainder`,
  `abs_deriv_sub_backwardThreeDiff_le`, `derivWithin_eq_backwardFiveDiff_add_remainder`,
  `deriv_eq_backwardFiveDiff_add_remainder`, `abs_deriv_sub_backwardFiveDiff_le`.
* Discrete Bernoulli schemes and local consistency bounds: `eulerForwardStep`, `eulerForwardSeq`,
  `eulerBackwardResidual`, `midpointStep`, `midpointSeq`, `bdf2Residual`, `bdf2LiteralResidual`,
  `bdf4Residual`, `eulerForwardStep_consistency`, `eulerBackwardResidual_consistency`,
  `midpointStep_consistency`, `bdf2Residual_consistency`, `bdf4Residual_consistency`.
* Source-erratum witnesses: `bdf2LiteralResidual_sub_bdf2Residual`,
  `backwardThreeDiff_printed_sign_ne`, `backwardFiveDiff_printed_sign_ne`.

## Source correspondence

* Uniform mesh on $[a, b]$ (`main.tex`, Section 2.2): `fdStep`,
  `fdGrid`.
* Generalized Bernoulli initial-value problem (`\label{eq:FB}`): consistency hypotheses
  `deriv y t + p t / T t α * y t = q t / T t α * y t ^ n`.
* Two-point forward scheme (`\label{O1}`): `eulerForwardStep`, `eulerForwardSeq`,
  `eulerForwardStep_consistency`.
* Two-point backward implicit scheme (`\label{O2}`): `eulerBackwardResidual`,
  `eulerBackwardResidual_consistency`.
* Three-point midpoint scheme (`\label{O3}`): `midpointStep`, `midpointSeq`,
  `midpointStep_consistency`.
* Three-point backward implicit BDF2 scheme (`\label{O4}`): `bdf2Residual` (repaired `2 * h`
  factor), `bdf2LiteralResidual` (literal printed formula), `bdf2Residual_consistency`.
* Five-point backward implicit BDF4 scheme (`\label{O5}`): `bdf4Residual`,
  `bdf4Residual_consistency`.

## Notes

* In `main.tex` (`arXiv:2307.15755v1`), the printed three-point
  backward differentiation formula writes $-\frac{h^2}{3} y^{(3)}(\xi_1)$ with
  $t_i < \xi_1 < t_i + 2h$; the true remainder is $+\frac{h^2}{3} y^{(3)}(\xi_1)$ with
  $\xi_1 \in (t_i - 2h, t_i)$ (`deriv_eq_backwardThreeDiff_add_remainder`,
  `backwardThreeDiff_printed_sign_ne`).
* In `\eqref{O4}`, the factor of `2` multiplying $h$ in the $p(t_i)$ and $q(t_i)$ terms is omitted;
  `bdf2Residual` supplies the consistent $2h$ coefficient while `bdf2LiteralResidual` records the
  printed expression (`bdf2LiteralResidual_sub_bdf2Residual`).
* In the printed five-point backward differentiation formula, the remainder is written
  $-\frac{h^4}{5} y^{(3)}(\xi_2)$ with $t_i < \xi_2 < t_i + 4h$; the true remainder is
  $+\frac{h^4}{5} y^{(5)}(\xi_2)$ with $\xi_2 \in (t_i - 4h, t_i)$
  (`deriv_eq_backwardFiveDiff_add_remainder`, `backwardFiveDiff_printed_sign_ne`).
-/

@[expose] public section

namespace Papers.arxiv_2307_15755

open scoped Interval Nat

/-! ### Uniform Mesh on `[a, b]` -/

/-- Uniform mesh step size `(b - a) / (N + 1)` dividing `[a, b]` into `N + 1` equal
subintervals. -/
noncomputable def fdStep (a b : ℝ) (N : ℕ) : ℝ :=
  (b - a) / ((N : ℝ) + 1)

/-- Uniform mesh node `a + i * fdStep a b N` on `[a, b]`. -/
noncomputable def fdGrid (a b : ℝ) (N i : ℕ) : ℝ :=
  a + (i : ℝ) * fdStep a b N

/-- If `a < b`, the uniform mesh step `fdStep a b N` is strictly positive. -/
lemma fdStep_pos {a b : ℝ} (hab : a < b) (N : ℕ) : 0 < fdStep a b N := by
  unfold fdStep
  positivity

/-- If `a ≤ b`, the uniform mesh step `fdStep a b N` is nonnegative. -/
lemma fdStep_nonneg {a b : ℝ} (hab : a ≤ b) (N : ℕ) : 0 ≤ fdStep a b N := by
  unfold fdStep
  exact div_nonneg (sub_nonneg.mpr hab) (by positivity)

/-- The initial mesh point `fdGrid a b N 0` equals `a`. -/
@[simp]
lemma fdGrid_zero (a b : ℝ) (N : ℕ) : fdGrid a b N 0 = a := by
  simp [fdGrid]

/-- Advancing one grid index increases `fdGrid` by `fdStep a b N`. -/
lemma fdGrid_succ (a b : ℝ) (N i : ℕ) :
    fdGrid a b N (i + 1) = fdGrid a b N i + fdStep a b N := by
  simp only [fdGrid, Nat.cast_add, Nat.cast_one]
  ring

/-- Advancing `k` grid indices adds `k * fdStep a b N` to `fdGrid`. -/
lemma fdGrid_add (a b : ℝ) (N i k : ℕ) :
    fdGrid a b N (i + k) = fdGrid a b N i + (k : ℝ) * fdStep a b N := by
  simp only [fdGrid, Nat.cast_add]
  ring

/-- Stepping back `k ≤ i` grid indices subtracts `k * fdStep a b N` from `fdGrid`. -/
lemma fdGrid_sub {a b : ℝ} (N : ℕ) {i k : ℕ} (hki : k ≤ i) :
    fdGrid a b N (i - k) = fdGrid a b N i - (k : ℝ) * fdStep a b N := by
  simp only [fdGrid, Nat.cast_sub hki]
  ring

/-- The final mesh point `fdGrid a b N (N + 1)` equals `b`. -/
@[simp]
lemma fdGrid_last (a b : ℝ) (N : ℕ) : fdGrid a b N (N + 1) = b := by
  simp only [fdGrid, fdStep, Nat.cast_add, Nat.cast_one]
  have hden : (N : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hden]
  ring

/-- Every mesh node `fdGrid a b N i` with `i ≤ N + 1` lies in `[a, b]` when `a ≤ b`. -/
lemma fdGrid_mem_Icc {a b : ℝ} (hab : a ≤ b) (N : ℕ) {i : ℕ} (hi : i ≤ N + 1) :
    fdGrid a b N i ∈ Set.Icc a b := by
  have hstep : 0 ≤ fdStep a b N := fdStep_nonneg hab N
  refine ⟨?_, ?_⟩
  · unfold fdGrid
    have : 0 ≤ (i : ℝ) * fdStep a b N := mul_nonneg (Nat.cast_nonneg i) hstep
    linarith
  · calc fdGrid a b N i
        = a + (i : ℝ) * fdStep a b N := rfl
      _ ≤ a + ((N + 1 : ℕ) : ℝ) * fdStep a b N := by gcongr
      _ = fdGrid a b N (N + 1) := rfl
      _ = b := fdGrid_last a b N

/-- When `a < b`, the uniform mesh `fdGrid a b N` is strictly increasing in the index `i`. -/
lemma fdGrid_strictMono {a b : ℝ} (hab : a < b) (N : ℕ) : StrictMono (fdGrid a b N) := by
  intro i j hij
  unfold fdGrid
  have hstep : 0 < fdStep a b N := fdStep_pos hab N
  have hijR : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  linarith [mul_lt_mul_of_pos_right hijR hstep]

/-! ### Peano Kernel and Taylor Helpers -/

private lemma exists_Ioo_integral_mul_eq_mul_integral {a b : ℝ} (hab : a < b)
    {w g : ℝ → ℝ} (hw_int : IntervalIntegrable w MeasureTheory.volume a b)
    (hw_le : ∀ s ∈ Set.Icc a b, w s ≤ 0) (hw_neg : ∫ s in a..b, w s < 0)
    (hg : ContinuousOn g (Set.Icc a b)) :
    ∃ ξ ∈ Set.Ioo a b, ∫ s in a..b, w s * g s = g ξ * ∫ s in a..b, w s := by
  let Iw : ℝ := ∫ s in a..b, w s
  let Iwg : ℝ := ∫ s in a..b, w s * g s
  let c : ℝ := Iwg / Iw
  have hIw_ne : ∫ s in a..b, w s ≠ 0 := hw_neg.ne
  have hwg_int : IntervalIntegrable (fun s ↦ w s * g s) MeasureTheory.volume a b :=
    hw_int.mul_continuousOn ((Set.uIcc_of_le hab.le).symm ▸ hg)
  have hwc_int : IntervalIntegrable (fun s ↦ w s * c) MeasureTheory.volume a b :=
    hw_int.mul_const c
  have hzero : ∫ s in a..b, w s * (g s - c) = 0 := by
    have hsub : (fun s ↦ w s * (g s - c)) = fun s ↦ w s * g s - w s * c := by
      ext s
      ring
    rw [hsub, intervalIntegral.integral_sub hwg_int hwc_int, intervalIntegral.integral_mul_const]
    change Iwg - Iw * c = 0
    dsimp [c, Iwg, Iw]
    field_simp [hIw_ne]
    ring
  by_contra! hne
  have hne' : ∀ s ∈ Set.Ioo a b, g s ≠ c := by
    intro s hs heq
    apply hne s hs
    rw [heq]
    dsimp [c, Iwg, Iw]
    field_simp [hIw_ne]
  have hnot_cross : (∀ s ∈ Set.Ioo a b, g s < c) ∨ (∀ s ∈ Set.Ioo a b, c < g s) := by
    let x₀ : ℝ := (a + b) / 2
    have hx₀ : x₀ ∈ Set.Ioo a b := ⟨by dsimp [x₀]; linarith, by dsimp [x₀]; linarith⟩
    rcases lt_or_gt_of_ne (hne' x₀ hx₀) with hlt | hgt
    · left
      intro s hs
      by_contra! hle
      have hlt_s : c < g s := lt_of_le_of_ne hle (hne' s hs).symm
      have hsub : Set.uIcc x₀ s ⊆ Set.Icc a b :=
        Set.uIcc_subset_Icc (Set.Ioo_subset_Icc_self hx₀) (Set.Ioo_subset_Icc_self hs)
      have hc_mem : c ∈ Set.Icc (g x₀) (g s) := ⟨hlt.le, hlt_s.le⟩
      have hmem_img : c ∈ g '' Set.uIcc x₀ s :=
        intermediate_value_uIcc (hg.mono hsub) (Set.Icc_subset_uIcc hc_mem)
      rcases hmem_img with ⟨ξ, hξ_mem, hξ_eq⟩
      have hξ_Ioo : ξ ∈ Set.Ioo a b := by
        rw [Set.uIcc] at hξ_mem
        exact ⟨lt_of_lt_of_le (lt_min hx₀.1 hs.1) hξ_mem.1,
          lt_of_le_of_lt hξ_mem.2 (max_lt hx₀.2 hs.2)⟩
      exact hne' ξ hξ_Ioo hξ_eq
    · right
      intro s hs
      by_contra! hle
      have hlt_s : g s < c := lt_of_le_of_ne hle (hne' s hs)
      have hsub : Set.uIcc s x₀ ⊆ Set.Icc a b :=
        Set.uIcc_subset_Icc (Set.Ioo_subset_Icc_self hs) (Set.Ioo_subset_Icc_self hx₀)
      have hc_mem : c ∈ Set.Icc (g s) (g x₀) := ⟨hlt_s.le, hgt.le⟩
      have hmem_img : c ∈ g '' Set.uIcc s x₀ :=
        intermediate_value_uIcc (hg.mono hsub) (Set.Icc_subset_uIcc hc_mem)
      rcases hmem_img with ⟨ξ, hξ_mem, hξ_eq⟩
      have hξ_Ioo : ξ ∈ Set.Ioo a b := by
        rw [Set.uIcc] at hξ_mem
        exact ⟨lt_of_lt_of_le (lt_min hs.1 hx₀.1) hξ_mem.1,
          lt_of_le_of_lt hξ_mem.2 (max_lt hs.2 hx₀.2)⟩
      exact hne' ξ hξ_Ioo hξ_eq
  have hint_Ioo : MeasureTheory.IntegrableOn (fun s ↦ w s * (g s - c))
      (Set.Ioo a b) MeasureTheory.volume := by
    have hdiff : IntervalIntegrable (fun s ↦ w s * (g s - c)) MeasureTheory.volume a b := by
      have hsub : (fun s ↦ w s * (g s - c)) = fun s ↦ w s * g s - w s * c := by
        ext s
        ring
      rw [hsub]
      exact hwg_int.sub hwc_int
    have hIoc : MeasureTheory.IntegrableOn (fun s ↦ w s * (g s - c))
        (Set.Ioc a b) MeasureTheory.volume := by
      simpa [Set.uIoc_of_le hab.le] using hdiff.1
    exact hIoc.mono_set Set.Ioo_subset_Ioc_self
  have hIoo_zero : ∫ s in Set.Ioo a b, w s * (g s - c) = 0 := by
    rw [intervalIntegral.integral_of_le hab.le,
      MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc.symm] at hzero
    exact hzero
  have hw_ae_zero : w =ᵐ[MeasureTheory.volume.restrict (Set.Ioo a b)] 0 := by
    rcases hnot_cross with hlt | hgt
    · have hnonneg : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioo a b)]
          fun s ↦ w s * (g s - c) := by
        change ∀ᵐ s ∂(MeasureTheory.volume.restrict (Set.Ioo a b)), 0 ≤ w s * (g s - c)
        rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioo]
        refine Filter.Eventually.of_forall fun s hs ↦ ?_
        exact mul_nonneg_of_nonpos_of_nonpos
          (hw_le s (Set.Ioo_subset_Icc_self hs)) (sub_nonpos.mpr (hlt s hs).le)
      have hae : (fun s ↦ w s * (g s - c)) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo a b)] 0 :=
        (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae hnonneg hint_Ioo).mp hIoo_zero
      refine hae.mp ((MeasureTheory.ae_restrict_iff' measurableSet_Ioo).mpr ?_)
      refine Filter.Eventually.of_forall fun s hs hmul ↦ ?_
      exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr (hlt s hs).ne)
    · have hneg_zero : ∫ s in Set.Ioo a b, -(w s * (g s - c)) = 0 := by
        rw [MeasureTheory.integral_neg, hIoo_zero, neg_zero]
      have hnonneg : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioo a b)]
          fun s ↦ -(w s * (g s - c)) := by
        change ∀ᵐ s ∂(MeasureTheory.volume.restrict (Set.Ioo a b)), 0 ≤ -(w s * (g s - c))
        rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioo]
        refine Filter.Eventually.of_forall fun s hs ↦ ?_
        have hpos : 0 ≤ (-w s) * (g s - c) :=
          mul_nonneg (neg_nonneg.mpr (hw_le s (Set.Ioo_subset_Icc_self hs)))
            (sub_nonneg.mpr (hgt s hs).le)
        linarith
      have hae : (fun s ↦ -(w s * (g s - c))) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo a b)]
          0 :=
        (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae hnonneg hint_Ioo.neg).mp hneg_zero
      refine hae.mp ((MeasureTheory.ae_restrict_iff' measurableSet_Ioo).mpr ?_)
      refine Filter.Eventually.of_forall fun s hs hmul ↦ ?_
      have hmul' : w s * (g s - c) = 0 := by simpa using hmul
      exact (mul_eq_zero.mp hmul').resolve_right (sub_ne_zero.mpr (hgt s hs).ne')
  have hIw_zero : Iw = 0 := by
    change ∫ s in a..b, w s = 0
    rw [intervalIntegral.integral_of_le hab.le,
      MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc.symm]
    exact MeasureTheory.integral_eq_zero_of_ae hw_ae_zero
  exact hw_neg.ne hIw_zero

private lemma iteratedDerivWithin_Icc_eq {y : ℝ → ℝ} {a b c d : ℝ} {n k : ℕ}
    (hab : a < b) (hsub : Set.Icc a b ⊆ Set.Icc c d)
    (hy : ContDiffOn ℝ n y (Set.Icc c d)) (hkn : k ≤ n) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    iteratedDerivWithin k y (Set.Icc a b) x = iteratedDerivWithin k y (Set.Icc c d) x := by
  have hcd : c < d := lt_of_lt_of_le (lt_of_le_of_lt (hsub (Set.left_mem_Icc.mpr hab.le)).1
    (lt_of_lt_of_le hab (hsub (Set.right_mem_Icc.mpr hab.le)).2)) le_rfl
  have hk : (k : WithTop ℕ∞) ≤ n := by exact_mod_cast hkn
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin,
    iteratedFDerivWithin_subset hsub (uniqueDiffOn_Icc hab) (uniqueDiffOn_Icc hcd)
      (hy.of_le hk) hx]

private lemma iteratedDerivWithin_Icc_eq_iteratedDeriv {y : ℝ → ℝ} {a b : ℝ} {n : ℕ}
    (hab : a < b) (hy : ContDiffOn ℝ n y (Set.Icc a b)) {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    iteratedDerivWithin n y (Set.Icc a b) x = iteratedDeriv n y x := by
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDerivWithin_eq_iteratedFDerivWithin,
    iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Icc hab)
      (hy.contDiffAt (Icc_mem_nhds hx.1 hx.2)) (Set.Ioo_subset_Icc_self hx)]

private lemma derivWithin_Icc_eq_deriv {y : ℝ → ℝ} (a b : ℝ) {t : ℝ} (hab : a < b)
    (ht : t ∈ Set.Icc a b) (hy_diff : DifferentiableAt ℝ y t) :
    derivWithin y (Set.Icc a b) t = deriv y t :=
  (hy_diff.hasDerivAt.hasDerivWithinAt.mono (Set.Subset.refl _)).derivWithin
    (uniqueDiffOn_Icc hab t ht)

private lemma integral_max_sub_zero_pow_mul {a b c : ℝ} (m : ℕ) (hm : 0 < m)
    (hac : a ≤ c) (hcb : c ≤ b) {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc a b)) :
    ∫ s in a..b, (max (s - c) 0) ^ m * g s = ∫ s in c..b, (s - c) ^ m * g s := by
  have hc_cont : Continuous fun s ↦ (max (s - c) 0) ^ m := by fun_prop
  have hint_ac : IntervalIntegrable (fun s ↦ (max (s - c) 0) ^ m * g s)
      MeasureTheory.volume a c :=
    (hc_cont.continuousOn.mul
      (hg.mono (Set.Icc_subset_Icc_right hcb))).intervalIntegrable_of_Icc hac
  have hint_cb : IntervalIntegrable (fun s ↦ (max (s - c) 0) ^ m * g s)
      MeasureTheory.volume c b :=
    (hc_cont.continuousOn.mul
      (hg.mono (Set.Icc_subset_Icc_left hac))).intervalIntegrable_of_Icc hcb
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_ac hint_cb]
  have hzero : ∫ s in a..c, (max (s - c) 0) ^ m * g s = 0 := by
    calc ∫ s in a..c, (max (s - c) 0) ^ m * g s
        = ∫ _ in a..c, (0 : ℝ) := by
            refine intervalIntegral.integral_congr fun s hs ↦ ?_
            rw [Set.uIcc_of_le hac] at hs
            have hmax : max (s - c) 0 = 0 := max_eq_right (sub_nonpos.mpr hs.2)
            rw [hmax, zero_pow hm.ne', zero_mul]
      _ = 0 := intervalIntegral.integral_zero
  rw [hzero, zero_add]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le hcb] at hs
  rw [max_eq_left (sub_nonneg.mpr hs.1)]

private lemma integral_max_sub_zero_pow {a b c : ℝ} (m : ℕ) (hm : 0 < m)
    (hac : a ≤ c) (hcb : c ≤ b) :
    ∫ s in a..b, (max (s - c) 0) ^ m = (b - c) ^ (m + 1) / ((m : ℝ) + 1) := by
  have h1 := integral_max_sub_zero_pow_mul m hm hac hcb (g := fun _ ↦ 1) continuousOn_const
  simp only [mul_one] at h1
  rw [h1]
  have hderiv : ∀ s ∈ Set.uIcc c b,
      HasDerivAt (fun x ↦ (x - c) ^ (m + 1) / ((m : ℝ) + 1)) ((s - c) ^ m) s := by
    intro s _
    have hpow := ((hasDerivAt_id s).sub_const c).pow (m + 1)
    have hdiv := hpow.div_const ((m : ℝ) + 1)
    refine hdiv.congr_deriv ?_
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    simp only [id_eq, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    field_simp [hm1]
  have hint : IntervalIntegrable (fun s ↦ (s - c) ^ m) MeasureTheory.volume c b :=
    (by fun_prop : Continuous fun s ↦ (s - c) ^ m).intervalIntegrable c b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [hm.ne']

/-! ### Five Finite-Difference Truncation Error Formulas and Quantitative Bounds -/

/-- Two-point forward difference remainder formula on `[t, t + h]` using `derivWithin`. -/
theorem derivWithin_eq_forwardDiff_sub_remainder {y : ℝ → ℝ} {t h : ℝ} (hh : 0 < h)
    (hy : ContDiffOn ℝ 2 y (Set.Icc t (t + h))) :
    ∃ ξ₀ ∈ Set.Ioo t (t + h),
      derivWithin y (Set.Icc t (t + h)) t =
        (y (t + h) - y t) / h - h / 2 * iteratedDeriv 2 y ξ₀ := by
  have hne : t ≠ t + h := by linarith
  have hu : Set.uIcc t (t + h) = Set.Icc t (t + h) := Set.uIcc_of_le (by linarith)
  have huoo : Set.uIoo t (t + h) = Set.Ioo t (t + h) := Set.uIoo_of_lt (by linarith)
  obtain ⟨ξ₀, hξ₀_mem, hξ₀⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hne
    (hu ▸ hy)
  rw [hu] at hξ₀
  rw [huoo] at hξ₀_mem
  have hpoly : taylorWithinEval y 1 (Set.Icc t (t + h)) t (t + h) =
      y t + h * derivWithin y (Set.Icc t (t + h)) t := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, pow_one,
      mul_one, smul_eq_mul, iteratedDerivWithin_zero, iteratedDerivWithin_one]
    ring
  rw [hpoly] at hξ₀
  have hfac : ((1 + 1 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [hfac] at hξ₀
  refine ⟨ξ₀, hξ₀_mem, ?_⟩
  have hh_ne : h ≠ 0 := hh.ne'
  field_simp [hh_ne]
  linarith

/-- Two-point forward difference remainder formula on `[t, t + h]`. -/
theorem deriv_eq_forwardDiff_sub_remainder {y : ℝ → ℝ} {t h : ℝ} (hh : 0 < h)
    (hy : ContDiffOn ℝ 2 y (Set.Icc t (t + h))) (hy_diff : DifferentiableAt ℝ y t) :
    ∃ ξ₀ ∈ Set.Ioo t (t + h),
      deriv y t = (y (t + h) - y t) / h - h / 2 * iteratedDeriv 2 y ξ₀ := by
  obtain ⟨ξ₀, hξ₀_mem, hξ₀⟩ := derivWithin_eq_forwardDiff_sub_remainder hh hy
  rw [derivWithin_Icc_eq_deriv t (t + h) (by linarith)
    (Set.left_mem_Icc.mpr (by linarith)) hy_diff] at hξ₀
  exact ⟨ξ₀, hξ₀_mem, hξ₀⟩

/-- Quantitative $\mathcal{O}(h)$ truncation bound for two-point forward differentiation
(`derivWithin`). -/
theorem abs_derivWithin_sub_forwardDiff_le {y : ℝ → ℝ} {t h M₂ : ℝ} (hh : 0 < h)
    (hy : ContDiffOn ℝ 2 y (Set.Icc t (t + h)))
    (hM : ∀ s ∈ Set.Icc t (t + h), |iteratedDeriv 2 y s| ≤ M₂) :
    |derivWithin y (Set.Icc t (t + h)) t - (y (t + h) - y t) / h| ≤ M₂ / 2 * h := by
  obtain ⟨ξ₀, hξ₀_mem, hξ₀⟩ := derivWithin_eq_forwardDiff_sub_remainder hh hy
  rw [hξ₀, sub_sub_cancel_left, abs_neg, abs_mul, abs_div, abs_of_pos hh,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hbd : |iteratedDeriv 2 y ξ₀| ≤ M₂ := hM ξ₀ (Set.Ioo_subset_Icc_self hξ₀_mem)
  nlinarith

/-- Quantitative $\mathcal{O}(h)$ truncation bound for two-point forward differentiation. -/
theorem abs_deriv_sub_forwardDiff_le {y : ℝ → ℝ} {t h M₂ : ℝ} (hh : 0 < h)
    (hy : ContDiffOn ℝ 2 y (Set.Icc t (t + h))) (hy_diff : DifferentiableAt ℝ y t)
    (hM : ∀ s ∈ Set.Icc t (t + h), |iteratedDeriv 2 y s| ≤ M₂) :
    |deriv y t - (y (t + h) - y t) / h| ≤ M₂ / 2 * h := by
  rw [← derivWithin_Icc_eq_deriv t (t + h) (by linarith)
    (Set.left_mem_Icc.mpr (by linarith)) hy_diff]
  exact abs_derivWithin_sub_forwardDiff_le hh hy hM

/-- Two-point backward difference remainder formula on `[t - h, t]` using `derivWithin`. -/
theorem derivWithin_eq_backwardDiff_add_remainder {y : ℝ → ℝ} {t h : ℝ} (hh : 0 < h)
    (hy : ContDiffOn ℝ 2 y (Set.Icc (t - h) t)) :
    ∃ ξ₀ ∈ Set.Ioo (t - h) t,
      derivWithin y (Set.Icc (t - h) t) t =
        (y t - y (t - h)) / h + h / 2 * iteratedDeriv 2 y ξ₀ := by
  have hne : t ≠ t - h := by linarith
  have hu : Set.uIcc t (t - h) = Set.Icc (t - h) t := Set.uIcc_of_ge (by linarith)
  have huoo : Set.uIoo t (t - h) = Set.Ioo (t - h) t := Set.uIoo_of_gt (by linarith)
  obtain ⟨ξ₀, hξ₀_mem, hξ₀⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hne
    (hu ▸ hy)
  rw [hu] at hξ₀
  rw [huoo] at hξ₀_mem
  have hpoly : taylorWithinEval y 1 (Set.Icc (t - h) t) t (t - h) =
      y t - h * derivWithin y (Set.Icc (t - h) t) t := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, pow_one,
      mul_one, smul_eq_mul, iteratedDerivWithin_zero, iteratedDerivWithin_one]
    ring
  rw [hpoly] at hξ₀
  have hfac : ((1 + 1 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [hfac] at hξ₀
  refine ⟨ξ₀, hξ₀_mem, ?_⟩
  have hh_ne : h ≠ 0 := hh.ne'
  have hsub : (t - h - t) ^ (1 + 1) = h ^ 2 := by ring
  rw [hsub] at hξ₀
  field_simp [hh_ne]
  linarith

/-- Two-point backward difference remainder formula on `[t - h, t]`. -/
theorem deriv_eq_backwardDiff_add_remainder {y : ℝ → ℝ} {t h : ℝ} (hh : 0 < h)
    (hy : ContDiffOn ℝ 2 y (Set.Icc (t - h) t)) (hy_diff : DifferentiableAt ℝ y t) :
    ∃ ξ₀ ∈ Set.Ioo (t - h) t,
      deriv y t = (y t - y (t - h)) / h + h / 2 * iteratedDeriv 2 y ξ₀ := by
  obtain ⟨ξ₀, hξ₀_mem, hξ₀⟩ := derivWithin_eq_backwardDiff_add_remainder hh hy
  rw [derivWithin_Icc_eq_deriv (t - h) t (by linarith)
    (Set.right_mem_Icc.mpr (by linarith)) hy_diff] at hξ₀
  exact ⟨ξ₀, hξ₀_mem, hξ₀⟩

/-- Quantitative $\mathcal{O}(h)$ truncation bound for two-point backward differentiation
(`derivWithin`). -/
theorem abs_derivWithin_sub_backwardDiff_le {y : ℝ → ℝ} {t h M₂ : ℝ} (hh : 0 < h)
    (hy : ContDiffOn ℝ 2 y (Set.Icc (t - h) t))
    (hM : ∀ s ∈ Set.Icc (t - h) t, |iteratedDeriv 2 y s| ≤ M₂) :
    |derivWithin y (Set.Icc (t - h) t) t - (y t - y (t - h)) / h| ≤ M₂ / 2 * h := by
  obtain ⟨ξ₀, hξ₀_mem, hξ₀⟩ := derivWithin_eq_backwardDiff_add_remainder hh hy
  rw [hξ₀, add_sub_cancel_left, abs_mul, abs_div, abs_of_pos hh,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hbd : |iteratedDeriv 2 y ξ₀| ≤ M₂ := hM ξ₀ (Set.Ioo_subset_Icc_self hξ₀_mem)
  nlinarith

/-- Quantitative $\mathcal{O}(h)$ truncation bound for two-point backward differentiation. -/
theorem abs_deriv_sub_backwardDiff_le {y : ℝ → ℝ} {t h M₂ : ℝ} (hh : 0 < h)
    (hy : ContDiffOn ℝ 2 y (Set.Icc (t - h) t)) (hy_diff : DifferentiableAt ℝ y t)
    (hM : ∀ s ∈ Set.Icc (t - h) t, |iteratedDeriv 2 y s| ≤ M₂) :
    |deriv y t - (y t - y (t - h)) / h| ≤ M₂ / 2 * h := by
  rw [← derivWithin_Icc_eq_deriv (t - h) t (by linarith)
    (Set.right_mem_Icc.mpr (by linarith)) hy_diff]
  exact abs_derivWithin_sub_backwardDiff_le hh hy hM

/-- Three-point midpoint difference remainder formula on `[t - h, t + h]`. -/
theorem deriv_eq_midpointDiff_sub_remainder {y : ℝ → ℝ} {t h : ℝ} (hh : 0 < h)
    (hy : ContDiffOn ℝ 3 y (Set.Icc (t - h) (t + h))) :
    ∃ ξ₁ ∈ Set.Ioo (t - h) (t + h),
      deriv y t = (y (t + h) - y (t - h)) / (2 * h) - h ^ 2 / 6 * iteratedDeriv 3 y ξ₁ := by
  have ht_at : ContDiffAt ℝ 3 y t :=
    hy.contDiffAt (Icc_mem_nhds (by linarith) (by linarith))
  have hsub_p : Set.Icc t (t + h) ⊆ Set.Icc (t - h) (t + h) :=
    Set.Icc_subset_Icc (by linarith) le_rfl
  have hsub_m : Set.Icc (t - h) t ⊆ Set.Icc (t - h) (t + h) :=
    Set.Icc_subset_Icc le_rfl (by linarith)
  have hup : Set.uIcc t (t + h) = Set.Icc t (t + h) := Set.uIcc_of_le (by linarith)
  have hum : Set.uIcc t (t - h) = Set.Icc (t - h) t := Set.uIcc_of_ge (by linarith)
  obtain ⟨η₁, hη₁_mem, hη₁⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2)
    (by linarith : t ≠ t + h) (hy.mono (hup ▸ hsub_p))
  obtain ⟨η₂, hη₂_mem, hη₂⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2)
    (by linarith : t ≠ t - h) (hy.mono (hum ▸ hsub_m))
  rw [hup] at hη₁
  rw [hum] at hη₂
  rw [Set.uIoo_of_lt (by linarith)] at hη₁_mem
  rw [Set.uIoo_of_gt (by linarith)] at hη₂_mem
  have hid : ∀ {a b : ℝ} (hab : a < b) (htab : t ∈ Set.Icc a b)
      (hsub : Set.Icc a b ⊆ Set.Icc (t - h) (t + h)) (k : ℕ) (hk : k ≤ 2),
      iteratedDerivWithin k y (Set.Icc a b) t = iteratedDeriv k y t := by
    intro a b hab htab hsub k hk
    have hki : k ≤ 3 := by omega
    rw [iteratedDerivWithin_Icc_eq hab hsub hy hki htab]
    rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Icc (by linarith : t - h < t + h))
        (ht_at.of_le (by exact_mod_cast hki)) ⟨by linarith, by linarith⟩]
  have hpoly_p : taylorWithinEval y 2 (Set.Icc t (t + h)) t (t + h) =
      y t + h * deriv y t + h ^ 2 / 2 * iteratedDeriv 2 y t := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    rw [hid (by linarith) (Set.left_mem_Icc.mpr (by linarith)) hsub_p 0 (by omega),
      hid (by linarith) (Set.left_mem_Icc.mpr (by linarith)) hsub_p 1 (by omega),
      hid (by linarith) (Set.left_mem_Icc.mpr (by linarith)) hsub_p 2 (by omega)]
    simp only [Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one,
      Nat.cast_ofNat, inv_one, pow_zero, pow_one, smul_eq_mul, iteratedDeriv_zero,
      iteratedDeriv_one]
    ring
  have hpoly_m : taylorWithinEval y 2 (Set.Icc (t - h) t) t (t - h) =
      y t - h * deriv y t + h ^ 2 / 2 * iteratedDeriv 2 y t := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    rw [hid (by linarith) (Set.right_mem_Icc.mpr (by linarith)) hsub_m 0 (by omega),
      hid (by linarith) (Set.right_mem_Icc.mpr (by linarith)) hsub_m 1 (by omega),
      hid (by linarith) (Set.right_mem_Icc.mpr (by linarith)) hsub_m 2 (by omega)]
    simp only [Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one,
      Nat.cast_ofNat, inv_one, pow_zero, pow_one, smul_eq_mul, iteratedDeriv_zero,
      iteratedDeriv_one]
    ring
  rw [hpoly_p] at hη₁
  rw [hpoly_m] at hη₂
  have hfac : ((2 + 1 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [hfac] at hη₁ hη₂
  have hη_lt : η₂ < η₁ := lt_trans hη₂_mem.2 hη₁_mem.1
  let g : ℝ → ℝ := iteratedDerivWithin 3 y (Set.Icc (t - h) (t + h))
  have hg_cont : ContinuousOn g (Set.Icc (t - h) (t + h)) :=
    hy.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc (by linarith))
  have hg₁ : g η₁ = iteratedDeriv 3 y η₁ :=
    iteratedDerivWithin_Icc_eq_iteratedDeriv (by linarith) hy
      ⟨by linarith [hη₁_mem.1], hη₁_mem.2⟩
  have hg₂ : g η₂ = iteratedDeriv 3 y η₂ :=
    iteratedDerivWithin_Icc_eq_iteratedDeriv (by linarith) hy
      ⟨hη₂_mem.1, by linarith [hη₂_mem.2]⟩
  let avg : ℝ := (g η₁ + g η₂) / 2
  have hsub_η : Set.Icc η₂ η₁ ⊆ Set.Icc (t - h) (t + h) :=
    Set.Icc_subset_Icc hη₂_mem.1.le hη₁_mem.2.le
  have havg_mem : avg ∈ Set.uIcc (g η₂) (g η₁) := by
    rcases le_total (g η₂) (g η₁) with hle | hle
    · rw [Set.uIcc_of_le hle]
      exact ⟨by dsimp [avg]; linarith, by dsimp [avg]; linarith⟩
    · rw [Set.uIcc_of_ge hle]
      exact ⟨by dsimp [avg]; linarith, by dsimp [avg]; linarith⟩
  have hmem_img : avg ∈ g '' Set.Icc η₂ η₁ := by
    have h := intermediate_value_uIcc (a := η₂) (b := η₁)
      (hg_cont.mono (by rwa [Set.uIcc_of_le hη_lt.le]))
    rw [Set.uIcc_of_le hη_lt.le] at h
    exact h havg_mem
  rcases hmem_img with ⟨ξ₁, hξ₁_mem, hξ₁_eq⟩
  have hξ₁_Ioo : ξ₁ ∈ Set.Ioo (t - h) (t + h) :=
    ⟨lt_of_lt_of_le hη₂_mem.1 hξ₁_mem.1, lt_of_le_of_lt hξ₁_mem.2 hη₁_mem.2⟩
  have hgξ : g ξ₁ = iteratedDeriv 3 y ξ₁ :=
    iteratedDerivWithin_Icc_eq_iteratedDeriv (by linarith) hy hξ₁_Ioo
  refine ⟨ξ₁, hξ₁_Ioo, ?_⟩
  have hh_ne : h ≠ 0 := hh.ne'
  have hsum : y (t + h) - y (t - h) - 2 * h * deriv y t =
      h ^ 3 / 6 * (iteratedDeriv 3 y η₁ + iteratedDeriv 3 y η₂) := by
    have h1 : (t + h - t) ^ (2 + 1) = h ^ 3 := by ring
    have h2 : (t - h - t) ^ (2 + 1) = -h ^ 3 := by ring
    rw [h1] at hη₁
    rw [h2] at hη₂
    linarith
  have havg_eq : iteratedDeriv 3 y η₁ + iteratedDeriv 3 y η₂ = 2 * iteratedDeriv 3 y ξ₁ := by
    rw [← hg₁, ← hg₂, ← hgξ, hξ₁_eq]
    dsimp [avg]
    ring
  rw [havg_eq] at hsum
  field_simp [hh_ne]
  linarith

/-- Quantitative $\mathcal{O}(h^2)$ truncation bound for three-point midpoint differentiation. -/
theorem abs_deriv_sub_midpointDiff_le {y : ℝ → ℝ} {t h M₃ : ℝ} (hh : 0 < h)
    (hy : ContDiffOn ℝ 3 y (Set.Icc (t - h) (t + h)))
    (hM : ∀ s ∈ Set.Icc (t - h) (t + h), |iteratedDeriv 3 y s| ≤ M₃) :
    |deriv y t - (y (t + h) - y (t - h)) / (2 * h)| ≤ M₃ / 6 * h ^ 2 := by
  obtain ⟨ξ₁, hξ₁_mem, hξ₁⟩ := deriv_eq_midpointDiff_sub_remainder hh hy
  rw [hξ₁, sub_sub_cancel_left, abs_neg, abs_mul, abs_div, abs_pow, abs_of_pos hh,
    abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  have hbd : |iteratedDeriv 3 y ξ₁| ≤ M₃ := hM ξ₁ (Set.Ioo_subset_Icc_self hξ₁_mem)
  nlinarith

private lemma taylor_backward_two_integral {y : ℝ → ℝ} {t h k : ℝ} (hh : 0 < h)
    (hk₀ : 0 < k) (hk₂ : k ≤ 2) (hy : ContDiffOn ℝ 3 y (Set.Icc (t - 2 * h) t)) :
    y (t - k * h) - (y t - k * h * derivWithin y (Set.Icc (t - 2 * h) t) t +
        (k * h) ^ 2 / 2 * iteratedDerivWithin 2 y (Set.Icc (t - 2 * h) t) t) =
      - ∫ s in (t - 2 * h)..t, (max (s - (t - k * h)) 0) ^ 2 / 2 *
          iteratedDerivWithin 3 y (Set.Icc (t - 2 * h) t) s := by
  have hlt : t - k * h < t := by nlinarith
  have hu : Set.uIcc t (t - k * h) = Set.Icc (t - k * h) t := Set.uIcc_of_ge hlt.le
  have hsub : Set.Icc (t - k * h) t ⊆ Set.Icc (t - 2 * h) t :=
    Set.Icc_subset_Icc (by nlinarith) le_rfl
  have hrem := taylor_integral_remainder (n := 2) (hu ▸ hy.mono hsub)
  rw [hu] at hrem
  have hpoly : taylorWithinEval y 2 (Set.Icc (t - k * h) t) t (t - k * h) =
      y t - k * h * derivWithin y (Set.Icc (t - 2 * h) t) t +
        (k * h) ^ 2 / 2 * iteratedDerivWithin 2 y (Set.Icc (t - 2 * h) t) t := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one,
      Nat.cast_ofNat, inv_one, pow_zero, pow_one, smul_eq_mul, iteratedDerivWithin_zero,
      iteratedDerivWithin_one]
    rw [iteratedDerivWithin_Icc_eq (n := 3) (k := 2) hlt hsub hy (by omega)
      (Set.right_mem_Icc.mpr hlt.le)]
    have h1 : derivWithin y (Set.Icc (t - k * h) t) t =
        derivWithin y (Set.Icc (t - 2 * h) t) t := by
      rw [← iteratedDerivWithin_one, ← iteratedDerivWithin_one]
      exact iteratedDerivWithin_Icc_eq (n := 3) (k := 1) hlt hsub hy (by omega)
        (Set.right_mem_Icc.mpr hlt.le)
    rw [h1]
    ring
  rw [hpoly] at hrem
  rw [hrem, intervalIntegral.integral_symm]
  congr 1
  have hg_cont : ContinuousOn (iteratedDerivWithin 3 y (Set.Icc (t - 2 * h) t))
      (Set.Icc (t - 2 * h) t) :=
    hy.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc (by linarith))
  have hm := integral_max_sub_zero_pow_mul (a := t - 2 * h) (b := t) (c := t - k * h)
    2 (by omega) (by nlinarith) hlt.le hg_cont
  have hmul : ∫ s in (t - 2 * h)..t, (max (s - (t - k * h)) 0) ^ 2 / 2 *
        iteratedDerivWithin 3 y (Set.Icc (t - 2 * h) t) s =
      (1 / 2 : ℝ) * ∫ s in (t - 2 * h)..t, (max (s - (t - k * h)) 0) ^ 2 *
        iteratedDerivWithin 3 y (Set.Icc (t - 2 * h) t) s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ by ring
  rw [hmul, hm, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_uIoo fun s hs ↦ ?_
  rw [Set.uIoo_of_lt hlt] at hs
  have hiter := iteratedDerivWithin_Icc_eq (n := 3) (k := 3) hlt hsub hy le_rfl
    (Set.Ioo_subset_Icc_self hs)
  rw [hiter]
  simp only [Nat.factorial_two, Nat.cast_ofNat, smul_eq_mul]
  ring

/-- Three-point backward difference remainder formula on `[t - 2 * h, t]` using
`derivWithin`. -/
theorem derivWithin_eq_backwardThreeDiff_add_remainder {y : ℝ → ℝ} {t h : ℝ} (hh : 0 < h)
    (hy : ContDiffOn ℝ 3 y (Set.Icc (t - 2 * h) t)) :
    ∃ ξ₁ ∈ Set.Ioo (t - 2 * h) t,
      derivWithin y (Set.Icc (t - 2 * h) t) t =
        (3 * y t - 4 * y (t - h) + y (t - 2 * h)) / (2 * h) +
          h ^ 2 / 3 * iteratedDeriv 3 y ξ₁ := by
  have hk1 := taylor_backward_two_integral (k := 1) hh one_pos (by norm_num) hy
  have hk2 := taylor_backward_two_integral (k := 2) hh two_pos le_rfl hy
  simp only [one_mul] at hk1
  let I : Set ℝ := Set.Icc (t - 2 * h) t
  let g : ℝ → ℝ := iteratedDerivWithin 3 y I
  let K₃ : ℝ → ℝ := fun s ↦
    2 * (max (s - (t - h)) 0) ^ 2 - (max (s - (t - 2 * h)) 0) ^ 2 / 2
  have hg_cont : ContinuousOn g I :=
    hy.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc (by linarith))
  have hw₁_cont : Continuous fun s ↦ 2 * (max (s - (t - h)) 0) ^ 2 := by fun_prop
  have hw₂_cont : Continuous fun s ↦ (max (s - (t - 2 * h)) 0) ^ 2 / 2 := by fun_prop
  have hK₃_cont : Continuous K₃ := by fun_prop
  have hw₁g_int : IntervalIntegrable (fun s ↦ 2 * (max (s - (t - h)) 0) ^ 2 * g s)
      MeasureTheory.volume (t - 2 * h) t :=
    (hw₁_cont.continuousOn.mul hg_cont).intervalIntegrable_of_Icc (by linarith)
  have hw₂g_int : IntervalIntegrable (fun s ↦ (max (s - (t - 2 * h)) 0) ^ 2 / 2 * g s)
      MeasureTheory.volume (t - 2 * h) t :=
    (hw₂_cont.continuousOn.mul hg_cont).intervalIntegrable_of_Icc (by linarith)
  have hmain : 3 * y t - 4 * y (t - h) + y (t - 2 * h) - 2 * h * derivWithin y I t =
      ∫ s in (t - 2 * h)..t, K₃ s * g s := by
    have halg : 3 * y t - 4 * y (t - h) + y (t - 2 * h) - 2 * h * derivWithin y I t =
        (y (t - 2 * h) - (y t - 2 * h * derivWithin y I t +
            (2 * h) ^ 2 / 2 * iteratedDerivWithin 2 y I t)) -
          4 * (y (t - h) - (y t - h * derivWithin y I t +
            h ^ 2 / 2 * iteratedDerivWithin 2 y I t)) := by
      ring
    have hk1' : y (t - h) - (y t - h * derivWithin y I t +
          h ^ 2 / 2 * iteratedDerivWithin 2 y I t) =
        -(∫ s in (t - 2 * h)..t, (max (s - (t - h)) 0) ^ 2 / 2 * g s) := hk1
    have hk2' : y (t - 2 * h) - (y t - 2 * h * derivWithin y I t +
          (2 * h) ^ 2 / 2 * iteratedDerivWithin 2 y I t) =
        -(∫ s in (t - 2 * h)..t, (max (s - (t - 2 * h)) 0) ^ 2 / 2 * g s) := hk2
    rw [halg, hk2', hk1']
    have hrewrite :
        -(∫ s in (t - 2 * h)..t, (max (s - (t - 2 * h)) 0) ^ 2 / 2 * g s) -
          4 * (-(∫ s in (t - 2 * h)..t, (max (s - (t - h)) 0) ^ 2 / 2 * g s)) =
        (∫ s in (t - 2 * h)..t, 2 * (max (s - (t - h)) 0) ^ 2 * g s) -
          (∫ s in (t - 2 * h)..t, (max (s - (t - 2 * h)) 0) ^ 2 / 2 * g s) := by
      have h4 : 4 * (∫ s in (t - 2 * h)..t, (max (s - (t - h)) 0) ^ 2 / 2 * g s) =
          ∫ s in (t - 2 * h)..t, 2 * (max (s - (t - h)) 0) ^ 2 * g s := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s _ ↦ by ring
      linarith
    rw [hrewrite, ← intervalIntegral.integral_sub hw₁g_int hw₂g_int]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp [K₃]
    ring
  have hK₃_nonpos : ∀ s ∈ I, K₃ s ≤ 0 := by
    intro s hs
    dsimp [K₃]
    by_cases hsh : t - h ≤ s
    · rw [max_eq_left (sub_nonneg.mpr hsh), max_eq_left (sub_nonneg.mpr hs.1)]
      have hsub_le : s ≤ t := hs.2
      nlinarith
    · push Not at hsh
      rw [max_eq_right (sub_nonpos.mpr hsh.le)]
      have hsq : 0 ≤ (max (s - (t - 2 * h)) 0) ^ 2 / 2 := by positivity
      linarith
  have hK₃_int : ∫ s in (t - 2 * h)..t, K₃ s = -(2 / 3 : ℝ) * h ^ 3 := by
    have h1 : IntervalIntegrable (fun s ↦ 2 * (max (s - (t - h)) 0) ^ 2)
        MeasureTheory.volume (t - 2 * h) t := hw₁_cont.intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun s ↦ (max (s - (t - 2 * h)) 0) ^ 2 / 2)
        MeasureTheory.volume (t - 2 * h) t := hw₂_cont.intervalIntegrable _ _
    change ∫ s in (t - 2 * h)..t,
        (2 * (max (s - (t - h)) 0) ^ 2 - (max (s - (t - 2 * h)) 0) ^ 2 / 2) = _
    rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_div]
    rw [integral_max_sub_zero_pow 2 (by omega) (by linarith) (by linarith),
      integral_max_sub_zero_pow 2 (by omega) le_rfl (by linarith)]
    ring
  have hK₃_neg : ∫ s in (t - 2 * h)..t, K₃ s < 0 := by
    rw [hK₃_int]
    nlinarith [pow_pos hh 3]
  obtain ⟨ξ₁, hξ₁_mem, hξ₁⟩ := exists_Ioo_integral_mul_eq_mul_integral (by linarith : t - 2 * h < t)
    (hK₃_cont.intervalIntegrable _ _) hK₃_nonpos hK₃_neg hg_cont
  rw [hK₃_int] at hξ₁
  rw [hξ₁] at hmain
  have hgξ : g ξ₁ = iteratedDeriv 3 y ξ₁ :=
    iteratedDerivWithin_Icc_eq_iteratedDeriv (by linarith) hy hξ₁_mem
  rw [hgξ] at hmain
  refine ⟨ξ₁, hξ₁_mem, ?_⟩
  have h2 : 2 * h ≠ 0 := by positivity
  rw [div_add' _ _ _ h2, eq_div_iff h2]
  dsimp only [I] at hmain
  have hmul_eq : h ^ 2 / 3 * iteratedDeriv 3 y ξ₁ * (2 * h) =
      2 / 3 * h ^ 3 * iteratedDeriv 3 y ξ₁ := by ring
  linarith [hmain, hmul_eq]

/-- Three-point backward difference remainder formula on `[t - 2 * h, t]`. -/
theorem deriv_eq_backwardThreeDiff_add_remainder {y : ℝ → ℝ} {t h : ℝ} (hh : 0 < h)
    (hy : ContDiffOn ℝ 3 y (Set.Icc (t - 2 * h) t)) (hy_diff : DifferentiableAt ℝ y t) :
    ∃ ξ₁ ∈ Set.Ioo (t - 2 * h) t,
      deriv y t =
        (3 * y t - 4 * y (t - h) + y (t - 2 * h)) / (2 * h) +
          h ^ 2 / 3 * iteratedDeriv 3 y ξ₁ := by
  obtain ⟨ξ₁, hξ₁_mem, hξ₁⟩ := derivWithin_eq_backwardThreeDiff_add_remainder hh hy
  rw [derivWithin_Icc_eq_deriv (t - 2 * h) t (by linarith)
    (Set.right_mem_Icc.mpr (by linarith)) hy_diff] at hξ₁
  exact ⟨ξ₁, hξ₁_mem, hξ₁⟩

/-- Quantitative $\mathcal{O}(h^2)$ truncation bound for three-point backward differentiation
(`derivWithin`). -/
theorem abs_derivWithin_sub_backwardThreeDiff_le {y : ℝ → ℝ} {t h M₃ : ℝ} (hh : 0 < h)
    (hy : ContDiffOn ℝ 3 y (Set.Icc (t - 2 * h) t))
    (hM : ∀ s ∈ Set.Icc (t - 2 * h) t, |iteratedDeriv 3 y s| ≤ M₃) :
    |derivWithin y (Set.Icc (t - 2 * h) t) t -
        (3 * y t - 4 * y (t - h) + y (t - 2 * h)) / (2 * h)| ≤ M₃ / 3 * h ^ 2 := by
  obtain ⟨ξ₁, hξ₁_mem, hξ₁⟩ := derivWithin_eq_backwardThreeDiff_add_remainder hh hy
  rw [hξ₁, add_sub_cancel_left, abs_mul, abs_div, abs_pow, abs_of_pos hh,
    abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  have hbd : |iteratedDeriv 3 y ξ₁| ≤ M₃ := hM ξ₁ (Set.Ioo_subset_Icc_self hξ₁_mem)
  nlinarith

/-- Quantitative $\mathcal{O}(h^2)$ truncation bound for three-point backward differentiation. -/
theorem abs_deriv_sub_backwardThreeDiff_le {y : ℝ → ℝ} {t h M₃ : ℝ} (hh : 0 < h)
    (hy : ContDiffOn ℝ 3 y (Set.Icc (t - 2 * h) t)) (hy_diff : DifferentiableAt ℝ y t)
    (hM : ∀ s ∈ Set.Icc (t - 2 * h) t, |iteratedDeriv 3 y s| ≤ M₃) :
    |deriv y t - (3 * y t - 4 * y (t - h) + y (t - 2 * h)) / (2 * h)| ≤ M₃ / 3 * h ^ 2 := by
  rw [← derivWithin_Icc_eq_deriv (t - 2 * h) t (by linarith)
    (Set.right_mem_Icc.mpr (by linarith)) hy_diff]
  exact abs_derivWithin_sub_backwardThreeDiff_le hh hy hM

private lemma taylor_backward_four_integral {y : ℝ → ℝ} {t h k : ℝ} (hh : 0 < h)
    (hk₀ : 0 < k) (hk₄ : k ≤ 4) (hy : ContDiffOn ℝ 5 y (Set.Icc (t - 4 * h) t)) :
    y (t - k * h) - (y t - k * h * derivWithin y (Set.Icc (t - 4 * h) t) t +
        (k * h) ^ 2 / 2 * iteratedDerivWithin 2 y (Set.Icc (t - 4 * h) t) t -
        (k * h) ^ 3 / 6 * iteratedDerivWithin 3 y (Set.Icc (t - 4 * h) t) t +
        (k * h) ^ 4 / 24 * iteratedDerivWithin 4 y (Set.Icc (t - 4 * h) t) t) =
      - ∫ s in (t - 4 * h)..t, (max (s - (t - k * h)) 0) ^ 4 / 24 *
          iteratedDerivWithin 5 y (Set.Icc (t - 4 * h) t) s := by
  have hlt : t - k * h < t := by nlinarith
  have hu : Set.uIcc t (t - k * h) = Set.Icc (t - k * h) t := Set.uIcc_of_ge hlt.le
  have hsub : Set.Icc (t - k * h) t ⊆ Set.Icc (t - 4 * h) t :=
    Set.Icc_subset_Icc (by nlinarith) le_rfl
  have hrem := taylor_integral_remainder (n := 4) (hu ▸ hy.mono hsub)
  rw [hu] at hrem
  have hpoly : taylorWithinEval y 4 (Set.Icc (t - k * h) t) t (t - k * h) =
      y t - k * h * derivWithin y (Set.Icc (t - 4 * h) t) t +
        (k * h) ^ 2 / 2 * iteratedDerivWithin 2 y (Set.Icc (t - 4 * h) t) t -
        (k * h) ^ 3 / 6 * iteratedDerivWithin 3 y (Set.Icc (t - 4 * h) t) t +
        (k * h) ^ 4 / 24 * iteratedDerivWithin 4 y (Set.Icc (t - 4 * h) t) t := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have hpt := Set.right_mem_Icc.mpr hlt.le
    simp only [Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one,
      Nat.cast_ofNat, inv_one, pow_zero, pow_one, smul_eq_mul, iteratedDerivWithin_zero,
      iteratedDerivWithin_one]
    rw [iteratedDerivWithin_Icc_eq (n := 5) (k := 2) hlt hsub hy (by omega) hpt,
      iteratedDerivWithin_Icc_eq (n := 5) (k := 3) hlt hsub hy (by omega) hpt,
      iteratedDerivWithin_Icc_eq (n := 5) (k := 4) hlt hsub hy (by omega) hpt]
    have h1 : derivWithin y (Set.Icc (t - k * h) t) t =
        derivWithin y (Set.Icc (t - 4 * h) t) t := by
      rw [← iteratedDerivWithin_one, ← iteratedDerivWithin_one]
      exact iteratedDerivWithin_Icc_eq (n := 5) (k := 1) hlt hsub hy (by omega) hpt
    rw [h1]
    have hfac3 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
    have hfac4 : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [hfac3, hfac4]
    ring
  rw [hpoly] at hrem
  rw [hrem, intervalIntegral.integral_symm]
  congr 1
  have hg_cont : ContinuousOn (iteratedDerivWithin 5 y (Set.Icc (t - 4 * h) t))
      (Set.Icc (t - 4 * h) t) :=
    hy.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc (by linarith))
  have hm := integral_max_sub_zero_pow_mul (a := t - 4 * h) (b := t) (c := t - k * h)
    4 (by omega) (by nlinarith) hlt.le hg_cont
  have hmul : ∫ s in (t - 4 * h)..t, (max (s - (t - k * h)) 0) ^ 4 / 24 *
        iteratedDerivWithin 5 y (Set.Icc (t - 4 * h) t) s =
      (1 / 24 : ℝ) * ∫ s in (t - 4 * h)..t, (max (s - (t - k * h)) 0) ^ 4 *
        iteratedDerivWithin 5 y (Set.Icc (t - 4 * h) t) s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ by ring
  rw [hmul, hm, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_uIoo fun s hs ↦ ?_
  rw [Set.uIoo_of_lt hlt] at hs
  have hiter := iteratedDerivWithin_Icc_eq (n := 5) (k := 5) hlt hsub hy le_rfl
    (Set.Ioo_subset_Icc_self hs)
  rw [hiter]
  have hfac4 : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hfac4, smul_eq_mul]
  ring

/-- Five-point backward difference remainder formula on `[t - 4 * h, t]` using
`derivWithin`. -/
theorem derivWithin_eq_backwardFiveDiff_add_remainder {y : ℝ → ℝ} {t h : ℝ} (hh : 0 < h)
    (hy : ContDiffOn ℝ 5 y (Set.Icc (t - 4 * h) t)) :
    ∃ ξ₂ ∈ Set.Ioo (t - 4 * h) t,
      derivWithin y (Set.Icc (t - 4 * h) t) t =
        (25 * y t - 48 * y (t - h) + 36 * y (t - 2 * h) -
          16 * y (t - 3 * h) + 3 * y (t - 4 * h)) / (12 * h) +
          h ^ 4 / 5 * iteratedDeriv 5 y ξ₂ := by
  have hk1 := taylor_backward_four_integral (k := 1) hh one_pos (by norm_num) hy
  have hk2 := taylor_backward_four_integral (k := 2) hh two_pos (by norm_num) hy
  have hk3 := taylor_backward_four_integral (k := 3) hh (by norm_num) (by norm_num) hy
  have hk4 := taylor_backward_four_integral (k := 4) hh (by norm_num) le_rfl hy
  simp only [one_mul] at hk1
  let I : Set ℝ := Set.Icc (t - 4 * h) t
  let g : ℝ → ℝ := iteratedDerivWithin 5 y I
  let u₁ : ℝ → ℝ := fun s ↦ (max (s - (t - h)) 0) ^ 4 / 24
  let u₂ : ℝ → ℝ := fun s ↦ (max (s - (t - 2 * h)) 0) ^ 4 / 24
  let u₃ : ℝ → ℝ := fun s ↦ (max (s - (t - 3 * h)) 0) ^ 4 / 24
  let u₄ : ℝ → ℝ := fun s ↦ (max (s - (t - 4 * h)) 0) ^ 4 / 24
  let K₅ : ℝ → ℝ := fun s ↦ 48 * u₁ s - 36 * u₂ s + 16 * u₃ s - 3 * u₄ s
  have hg_cont : ContinuousOn g I :=
    hy.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc (by linarith))
  have hu₁_cont : Continuous u₁ := by dsimp [u₁]; fun_prop
  have hu₂_cont : Continuous u₂ := by dsimp [u₂]; fun_prop
  have hu₃_cont : Continuous u₃ := by dsimp [u₃]; fun_prop
  have hu₄_cont : Continuous u₄ := by dsimp [u₄]; fun_prop
  have hK₅_cont : Continuous K₅ := by dsimp [K₅]; fun_prop
  have hint_g : ∀ (c : ℝ) (psi : ℝ → ℝ), Continuous psi →
      IntervalIntegrable (fun s ↦ c * psi s * g s) MeasureTheory.volume (t - 4 * h) t := by
    intro c psi hpsi
    exact ((continuousOn_const.mul hpsi.continuousOn).mul hg_cont).intervalIntegrable_of_Icc
      (by linarith)
  have hmain : 25 * y t - 48 * y (t - h) + 36 * y (t - 2 * h) - 16 * y (t - 3 * h) +
      3 * y (t - 4 * h) - 12 * h * derivWithin y I t =
      ∫ s in (t - 4 * h)..t, K₅ s * g s := by
    have halg : 25 * y t - 48 * y (t - h) + 36 * y (t - 2 * h) - 16 * y (t - 3 * h) +
        3 * y (t - 4 * h) - 12 * h * derivWithin y I t =
        (-48) * (y (t - h) - (y t - h * derivWithin y I t +
            h ^ 2 / 2 * iteratedDerivWithin 2 y I t -
            h ^ 3 / 6 * iteratedDerivWithin 3 y I t +
            h ^ 4 / 24 * iteratedDerivWithin 4 y I t)) +
          36 * (y (t - 2 * h) - (y t - 2 * h * derivWithin y I t +
            (2 * h) ^ 2 / 2 * iteratedDerivWithin 2 y I t -
            (2 * h) ^ 3 / 6 * iteratedDerivWithin 3 y I t +
            (2 * h) ^ 4 / 24 * iteratedDerivWithin 4 y I t)) -
          16 * (y (t - 3 * h) - (y t - 3 * h * derivWithin y I t +
            (3 * h) ^ 2 / 2 * iteratedDerivWithin 2 y I t -
            (3 * h) ^ 3 / 6 * iteratedDerivWithin 3 y I t +
            (3 * h) ^ 4 / 24 * iteratedDerivWithin 4 y I t)) +
          3 * (y (t - 4 * h) - (y t - 4 * h * derivWithin y I t +
            (4 * h) ^ 2 / 2 * iteratedDerivWithin 2 y I t -
            (4 * h) ^ 3 / 6 * iteratedDerivWithin 3 y I t +
            (4 * h) ^ 4 / 24 * iteratedDerivWithin 4 y I t)) := by
      ring
    have hk1' : y (t - h) - (y t - h * derivWithin y I t +
          h ^ 2 / 2 * iteratedDerivWithin 2 y I t -
          h ^ 3 / 6 * iteratedDerivWithin 3 y I t +
          h ^ 4 / 24 * iteratedDerivWithin 4 y I t) =
        -(∫ s in (t - 4 * h)..t, u₁ s * g s) := hk1
    have hk2' : y (t - 2 * h) - (y t - 2 * h * derivWithin y I t +
          (2 * h) ^ 2 / 2 * iteratedDerivWithin 2 y I t -
          (2 * h) ^ 3 / 6 * iteratedDerivWithin 3 y I t +
          (2 * h) ^ 4 / 24 * iteratedDerivWithin 4 y I t) =
        -(∫ s in (t - 4 * h)..t, u₂ s * g s) := hk2
    have hk3' : y (t - 3 * h) - (y t - 3 * h * derivWithin y I t +
          (3 * h) ^ 2 / 2 * iteratedDerivWithin 2 y I t -
          (3 * h) ^ 3 / 6 * iteratedDerivWithin 3 y I t +
          (3 * h) ^ 4 / 24 * iteratedDerivWithin 4 y I t) =
        -(∫ s in (t - 4 * h)..t, u₃ s * g s) := hk3
    have hk4' : y (t - 4 * h) - (y t - 4 * h * derivWithin y I t +
          (4 * h) ^ 2 / 2 * iteratedDerivWithin 2 y I t -
          (4 * h) ^ 3 / 6 * iteratedDerivWithin 3 y I t +
          (4 * h) ^ 4 / 24 * iteratedDerivWithin 4 y I t) =
        -(∫ s in (t - 4 * h)..t, u₄ s * g s) := hk4
    rw [halg, hk1', hk2', hk3', hk4']
    have hmul : ∀ c (psi : ℝ → ℝ),
        c * (∫ s in (t - 4 * h)..t, psi s * g s) = ∫ s in (t - 4 * h)..t, c * psi s * g s := by
      intro c psi
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ by ring
    have hsplit : (-48) * (-(∫ s in (t - 4 * h)..t, u₁ s * g s)) +
          36 * (-(∫ s in (t - 4 * h)..t, u₂ s * g s)) -
          16 * (-(∫ s in (t - 4 * h)..t, u₃ s * g s)) +
          3 * (-(∫ s in (t - 4 * h)..t, u₄ s * g s)) =
        (48 * (∫ s in (t - 4 * h)..t, u₁ s * g s)) -
          (36 * (∫ s in (t - 4 * h)..t, u₂ s * g s)) +
          (16 * (∫ s in (t - 4 * h)..t, u₃ s * g s)) -
          (3 * (∫ s in (t - 4 * h)..t, u₄ s * g s)) := by ring
    rw [hsplit, hmul 48 u₁, hmul 36 u₂, hmul 16 u₃, hmul 3 u₄]
    rw [← intervalIntegral.integral_sub (hint_g 48 u₁ hu₁_cont) (hint_g 36 u₂ hu₂_cont),
      ← intervalIntegral.integral_add
        ((hint_g 48 u₁ hu₁_cont).sub (hint_g 36 u₂ hu₂_cont)) (hint_g 16 u₃ hu₃_cont),
      ← intervalIntegral.integral_sub
        (((hint_g 48 u₁ hu₁_cont).sub (hint_g 36 u₂ hu₂_cont)).add (hint_g 16 u₃ hu₃_cont))
        (hint_g 3 u₄ hu₄_cont)]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp [K₅]
    ring
  have hK₅_nonpos : ∀ s ∈ I, K₅ s ≤ 0 := by
    intro s hs
    have hle : 24 * K₅ s ≤ 0 := by
      dsimp [K₅, u₁, u₂, u₃, u₄]
      by_cases hs3 : s ≤ t - 3 * h
      · have hs2 : s ≤ t - 2 * h := by linarith
        have hs1 : s ≤ t - h := by linarith
        rw [max_eq_right (sub_nonpos.mpr hs1), max_eq_right (sub_nonpos.mpr hs2),
          max_eq_right (sub_nonpos.mpr hs3), max_eq_left (sub_nonneg.mpr hs.1)]
        have hnonneg4 : 0 ≤ (s - (t - 4 * h)) ^ 4 := by positivity
        linarith
      · push Not at hs3
        by_cases hs2 : s ≤ t - 2 * h
        · have hs1 : s ≤ t - h := by linarith
          rw [max_eq_right (sub_nonpos.mpr hs1), max_eq_right (sub_nonpos.mpr hs2),
            max_eq_left (sub_nonneg.mpr hs3.le), max_eq_left (sub_nonneg.mpr hs.1)]
          have hw_nonneg : 0 ≤ s - (t - 3 * h) := sub_nonneg.mpr hs3.le
          have hw_le : 2 * (s - (t - 3 * h)) ≤ s - (t - 4 * h) := by linarith
          have hpow4 : (2 * (s - (t - 3 * h))) ^ 4 ≤ (s - (t - 4 * h)) ^ 4 := by
            gcongr
          have h16 : 16 * (s - (t - 3 * h)) ^ 4 ≤ (s - (t - 4 * h)) ^ 4 := by
            linarith
          have hnonneg4 : 0 ≤ (s - (t - 4 * h)) ^ 4 := by positivity
          linarith
        · push Not at hs2
          by_cases hs1 : s ≤ t - h
          · rw [max_eq_right (sub_nonpos.mpr hs1), max_eq_left (sub_nonneg.mpr hs2.le),
              max_eq_left (sub_nonneg.mpr hs3.le), max_eq_left (sub_nonneg.mpr hs.1)]
            let u : ℝ := s - (t - 2 * h)
            have hu0 : 0 ≤ u := sub_nonneg.mpr hs2.le
            have huh : u ≤ h := by dsimp [u]; linarith
            have hident : 24 * (48 * (0 ^ 4 / 24) - 36 * (u ^ 4 / 24) +
                16 * ((s - (t - 3 * h)) ^ 4 / 24) - 3 * ((s - (t - 4 * h)) ^ 4 / 24)) =
                -(23 * u ^ 4 + 40 * h * u ^ 2 * (h - u) +
                  32 * h ^ 2 * (h - u) * (h + 2 * u)) := by
              have h3u : s - (t - 3 * h) = u + h := by dsimp [u]; ring
              have h4u : s - (t - 4 * h) = u + 2 * h := by dsimp [u]; ring
              rw [h3u, h4u]
              ring
            rw [hident]
            have hp1 : 0 ≤ 23 * u ^ 4 := by positivity
            have hp2 : 0 ≤ 40 * h * u ^ 2 * (h - u) :=
              mul_nonneg (by positivity) (sub_nonneg.mpr huh)
            have hp3 : 0 ≤ 32 * h ^ 2 * (h - u) * (h + 2 * u) :=
              mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr huh)) (by linarith)
            linarith
          · push Not at hs1
            rw [max_eq_left (sub_nonneg.mpr hs1.le), max_eq_left (sub_nonneg.mpr hs2.le),
              max_eq_left (sub_nonneg.mpr hs3.le), max_eq_left (sub_nonneg.mpr hs.1)]
            let v : ℝ := t - s
            have hv0 : 0 ≤ v := sub_nonneg.mpr hs.2
            have hvh : v ≤ h := by dsimp [v]; linarith
            have hident : 24 * (48 * ((s - (t - h)) ^ 4 / 24) - 36 * ((s - (t - 2 * h)) ^ 4 / 24) +
                16 * ((s - (t - 3 * h)) ^ 4 / 24) - 3 * ((s - (t - 4 * h)) ^ 4 / 24)) =
                -v ^ 3 * (48 * h - 25 * v) := by
              have h1v : s - (t - h) = h - v := by dsimp [v]; ring
              have h2v : s - (t - 2 * h) = 2 * h - v := by dsimp [v]; ring
              have h3v : s - (t - 3 * h) = 3 * h - v := by dsimp [v]; ring
              have h4v : s - (t - 4 * h) = 4 * h - v := by dsimp [v]; ring
              rw [h1v, h2v, h3v, h4v]
              ring
            rw [hident]
            have hp : 0 ≤ v ^ 3 * (48 * h - 25 * v) :=
              mul_nonneg (pow_nonneg hv0 3) (by linarith)
            linarith
    linarith
  have hK₅_int : ∫ s in (t - 4 * h)..t, K₅ s = -(12 / 5 : ℝ) * h ^ 5 := by
    have hi : ∀ c (psi : ℝ → ℝ), Continuous psi →
        IntervalIntegrable (fun s ↦ c * psi s) MeasureTheory.volume (t - 4 * h) t :=
      fun _ _ hpsi ↦ (continuous_const.mul hpsi).intervalIntegrable _ _
    change ∫ s in (t - 4 * h)..t, (48 * u₁ s - 36 * u₂ s + 16 * u₃ s - 3 * u₄ s) = _
    rw [intervalIntegral.integral_sub
        (((hi 48 u₁ hu₁_cont).sub (hi 36 u₂ hu₂_cont)).add (hi 16 u₃ hu₃_cont)) (hi 3 u₄ hu₄_cont),
      intervalIntegral.integral_add ((hi 48 u₁ hu₁_cont).sub (hi 36 u₂ hu₂_cont))
        (hi 16 u₃ hu₃_cont),
      intervalIntegral.integral_sub (hi 48 u₁ hu₁_cont) (hi 36 u₂ hu₂_cont)]
    simp only [intervalIntegral.integral_const_mul]
    have hu_int : ∀ k : ℝ, 0 ≤ k → k ≤ 4 →
        ∫ s in (t - 4 * h)..t, (max (s - (t - k * h)) 0) ^ 4 / 24 =
          (k * h) ^ 5 / 120 := by
      intro k hk0 hk4
      rw [intervalIntegral.integral_div,
        integral_max_sub_zero_pow 4 (by omega) (by nlinarith) (by nlinarith)]
      ring
    have h1 := hu_int 1 (by norm_num) (by norm_num)
    have h2 := hu_int 2 (by norm_num) (by norm_num)
    have h3 := hu_int 3 (by norm_num) (by norm_num)
    have h4 := hu_int 4 (by norm_num) le_rfl
    simp only [one_mul] at h1
    change 48 * (∫ s in (t - 4 * h)..t, (max (s - (t - h)) 0) ^ 4 / 24) -
        36 * (∫ s in (t - 4 * h)..t, (max (s - (t - 2 * h)) 0) ^ 4 / 24) +
        16 * (∫ s in (t - 4 * h)..t, (max (s - (t - 3 * h)) 0) ^ 4 / 24) -
        3 * (∫ s in (t - 4 * h)..t, (max (s - (t - 4 * h)) 0) ^ 4 / 24) = _
    rw [h1, h2, h3, h4]
    ring
  have hK₅_neg : ∫ s in (t - 4 * h)..t, K₅ s < 0 := by
    rw [hK₅_int]
    have h5 : 0 < h ^ 5 := pow_pos hh 5
    linarith
  obtain ⟨ξ₂, hξ₂_mem, hξ₂⟩ := exists_Ioo_integral_mul_eq_mul_integral (by linarith : t - 4 * h < t)
    (hK₅_cont.intervalIntegrable _ _) hK₅_nonpos hK₅_neg hg_cont
  rw [hK₅_int] at hξ₂
  rw [hξ₂] at hmain
  have hgξ : g ξ₂ = iteratedDeriv 5 y ξ₂ :=
    iteratedDerivWithin_Icc_eq_iteratedDeriv (by linarith) hy hξ₂_mem
  rw [hgξ] at hmain
  refine ⟨ξ₂, hξ₂_mem, ?_⟩
  have h12 : 12 * h ≠ 0 := by positivity
  rw [div_add' _ _ _ h12, eq_div_iff h12]
  dsimp only [I] at hmain
  have hmul_eq : h ^ 4 / 5 * iteratedDeriv 5 y ξ₂ * (12 * h) =
      12 / 5 * h ^ 5 * iteratedDeriv 5 y ξ₂ := by ring
  linarith [hmain, hmul_eq]

/-- Five-point backward difference remainder formula on `[t - 4 * h, t]`. -/
theorem deriv_eq_backwardFiveDiff_add_remainder {y : ℝ → ℝ} {t h : ℝ} (hh : 0 < h)
    (hy : ContDiffOn ℝ 5 y (Set.Icc (t - 4 * h) t)) (hy_diff : DifferentiableAt ℝ y t) :
    ∃ ξ₂ ∈ Set.Ioo (t - 4 * h) t,
      deriv y t =
        (25 * y t - 48 * y (t - h) + 36 * y (t - 2 * h) -
          16 * y (t - 3 * h) + 3 * y (t - 4 * h)) / (12 * h) +
          h ^ 4 / 5 * iteratedDeriv 5 y ξ₂ := by
  obtain ⟨ξ₂, hξ₂_mem, hξ₂⟩ := derivWithin_eq_backwardFiveDiff_add_remainder hh hy
  rw [derivWithin_Icc_eq_deriv (t - 4 * h) t (by linarith)
    (Set.right_mem_Icc.mpr (by linarith)) hy_diff] at hξ₂
  exact ⟨ξ₂, hξ₂_mem, hξ₂⟩

/-- Quantitative $\mathcal{O}(h^4)$ truncation bound for five-point backward differentiation
(`derivWithin`). -/
theorem abs_derivWithin_sub_backwardFiveDiff_le {y : ℝ → ℝ} {t h M₅ : ℝ} (hh : 0 < h)
    (hy : ContDiffOn ℝ 5 y (Set.Icc (t - 4 * h) t))
    (hM : ∀ s ∈ Set.Icc (t - 4 * h) t, |iteratedDeriv 5 y s| ≤ M₅) :
    |derivWithin y (Set.Icc (t - 4 * h) t) t -
        (25 * y t - 48 * y (t - h) + 36 * y (t - 2 * h) -
          16 * y (t - 3 * h) + 3 * y (t - 4 * h)) / (12 * h)| ≤ M₅ / 5 * h ^ 4 := by
  obtain ⟨ξ₂, hξ₂_mem, hξ₂⟩ := derivWithin_eq_backwardFiveDiff_add_remainder hh hy
  rw [hξ₂, add_sub_cancel_left, abs_mul, abs_div, abs_pow, abs_of_pos hh,
    abs_of_pos (by norm_num : (0 : ℝ) < 5)]
  have hbd : |iteratedDeriv 5 y ξ₂| ≤ M₅ := hM ξ₂ (Set.Ioo_subset_Icc_self hξ₂_mem)
  calc h ^ 4 / 5 * |iteratedDeriv 5 y ξ₂|
      ≤ h ^ 4 / 5 * M₅ := by gcongr
    _ = M₅ / 5 * h ^ 4 := by ring

/-- Quantitative $\mathcal{O}(h^4)$ truncation bound for five-point backward differentiation. -/
theorem abs_deriv_sub_backwardFiveDiff_le {y : ℝ → ℝ} {t h M₅ : ℝ} (hh : 0 < h)
    (hy : ContDiffOn ℝ 5 y (Set.Icc (t - 4 * h) t)) (hy_diff : DifferentiableAt ℝ y t)
    (hM : ∀ s ∈ Set.Icc (t - 4 * h) t, |iteratedDeriv 5 y s| ≤ M₅) :
    |deriv y t -
        (25 * y t - 48 * y (t - h) + 36 * y (t - 2 * h) -
          16 * y (t - 3 * h) + 3 * y (t - 4 * h)) / (12 * h)| ≤ M₅ / 5 * h ^ 4 := by
  rw [← derivWithin_Icc_eq_deriv (t - 4 * h) t (by linarith)
    (Set.right_mem_Icc.mpr (by linarith)) hy_diff]
  exact abs_derivWithin_sub_backwardFiveDiff_le hh hy hM

/-! ### Five Discrete Bernoulli Finite-Difference Schemes and Consistency Bounds -/

/-- Explicit Euler forward step for the generalized Bernoulli equation
$y' + \frac{p(t)}{T(t, \alpha)} y = \frac{q(t)}{T(t, \alpha)} y^n$. -/
noncomputable def eulerForwardStep (T : ℝ → ℝ → ℝ) (α : ℝ) (p q : ℝ → ℝ)
    (n h t y : ℝ) : ℝ :=
  (-h * p t / T t α) * y + (h * q t / T t α) * y ^ n + y

/-- Explicit Euler forward mesh sequence generated from `y₀ = β` on `fdGrid a b N`. -/
noncomputable def eulerForwardSeq (T : ℝ → ℝ → ℝ) (α : ℝ) (p q : ℝ → ℝ)
    (n a b β : ℝ) (N : ℕ) : ℕ → ℝ
  | 0 => β
  | i + 1 => eulerForwardStep T α p q n (fdStep a b N) (fdGrid a b N i)
      (eulerForwardSeq T α p q n a b β N i)

/-- Initial value of `eulerForwardSeq`. -/
@[simp]
lemma eulerForwardSeq_zero (T : ℝ → ℝ → ℝ) (α : ℝ) (p q : ℝ → ℝ)
    (n a b β : ℝ) (N : ℕ) :
    eulerForwardSeq T α p q n a b β N 0 = β := rfl

/-- Step recurrence for `eulerForwardSeq`. -/
@[simp]
lemma eulerForwardSeq_succ (T : ℝ → ℝ → ℝ) (α : ℝ) (p q : ℝ → ℝ)
    (n a b β : ℝ) (N i : ℕ) :
    eulerForwardSeq T α p q n a b β N (i + 1) =
      eulerForwardStep T α p q n (fdStep a b N) (fdGrid a b N i)
        (eulerForwardSeq T α p q n a b β N i) := rfl

/-- Implicit Euler backward residual at step `t` with values `yPrev ≈ y(t - h)` and
`yCurr ≈ y(t)`. -/
noncomputable def eulerBackwardResidual (T : ℝ → ℝ → ℝ) (α : ℝ) (p q : ℝ → ℝ)
    (n h t yPrev yCurr : ℝ) : ℝ :=
  yCurr - yPrev + (h * p t / T t α) * yCurr - (h * q t / T t α) * yCurr ^ n

/-- Explicit three-point midpoint step updating `yPrev ≈ y(t - h)` to `y(t + h)` using
`yCurr ≈ y(t)`. -/
noncomputable def midpointStep (T : ℝ → ℝ → ℝ) (α : ℝ) (p q : ℝ → ℝ)
    (n h t yPrev yCurr : ℝ) : ℝ :=
  (-2 * h * p t / T t α) * yCurr + (2 * h * q t / T t α) * yCurr ^ n + yPrev

/-- Three-point midpoint mesh sequence initialized at `y₀ = β` and `y₁`. -/
noncomputable def midpointSeq (T : ℝ → ℝ → ℝ) (α : ℝ) (p q : ℝ → ℝ)
    (n a b β y₁ : ℝ) (N : ℕ) : ℕ → ℝ
  | 0 => β
  | 1 => y₁
  | i + 2 => midpointStep T α p q n (fdStep a b N) (fdGrid a b N (i + 1))
      (midpointSeq T α p q n a b β y₁ N i)
      (midpointSeq T α p q n a b β y₁ N (i + 1))

/-- Zeroth iterate of `midpointSeq`. -/
@[simp]
lemma midpointSeq_zero (T : ℝ → ℝ → ℝ) (α : ℝ) (p q : ℝ → ℝ)
    (n a b β y₁ : ℝ) (N : ℕ) :
    midpointSeq T α p q n a b β y₁ N 0 = β := rfl

/-- First iterate of `midpointSeq`. -/
@[simp]
lemma midpointSeq_one (T : ℝ → ℝ → ℝ) (α : ℝ) (p q : ℝ → ℝ)
    (n a b β y₁ : ℝ) (N : ℕ) :
    midpointSeq T α p q n a b β y₁ N 1 = y₁ := rfl

/-- Two-step recurrence for `midpointSeq`. -/
@[simp]
lemma midpointSeq_succ_succ (T : ℝ → ℝ → ℝ) (α : ℝ) (p q : ℝ → ℝ)
    (n a b β y₁ : ℝ) (N i : ℕ) :
    midpointSeq T α p q n a b β y₁ N (i + 2) =
      midpointStep T α p q n (fdStep a b N) (fdGrid a b N (i + 1))
        (midpointSeq T α p q n a b β y₁ N i)
        (midpointSeq T α p q n a b β y₁ N (i + 1)) := rfl

/-- Implicit three-point backward (BDF2) residual with the consistent `2 * h` factor. -/
noncomputable def bdf2Residual (T : ℝ → ℝ → ℝ) (α : ℝ) (p q : ℝ → ℝ)
    (n h t y₂ y₁ y₀ : ℝ) : ℝ :=
  3 * y₀ - 4 * y₁ + y₂ + (2 * h * p t / T t α) * y₀ - (2 * h * q t / T t α) * y₀ ^ n

/-- Literal printed expression of the three-point backward (BDF2) residual with coefficient `h`
instead of `2 * h`. -/
noncomputable def bdf2LiteralResidual (T : ℝ → ℝ → ℝ) (α : ℝ) (p q : ℝ → ℝ)
    (n h t y₂ y₁ y₀ : ℝ) : ℝ :=
  3 * y₀ - 4 * y₁ + y₂ + (h * p t / T t α) * y₀ - (h * q t / T t α) * y₀ ^ n

/-- Implicit five-point backward (BDF4) residual with `yₖ ≈ y(t - k * h)`. -/
noncomputable def bdf4Residual (T : ℝ → ℝ → ℝ) (α : ℝ) (p q : ℝ → ℝ)
    (n h t y₄ y₃ y₂ y₁ y₀ : ℝ) : ℝ :=
  25 * y₀ - 48 * y₁ + 36 * y₂ - 16 * y₃ + 3 * y₄ +
    (12 * h * p t / T t α) * y₀ - (12 * h * q t / T t α) * y₀ ^ n

/-- Consistency bound for the explicit Euler forward step on an exact solution of the
generalized Bernoulli ODE. -/
theorem eulerForwardStep_consistency {T : ℝ → ℝ → ℝ} {α : ℝ} {p q y : ℝ → ℝ}
    {n t h M₂ : ℝ} (hh : 0 < h) (hy : ContDiffOn ℝ 2 y (Set.Icc t (t + h)))
    (hy_diff : DifferentiableAt ℝ y t)
    (hM : ∀ s ∈ Set.Icc t (t + h), |iteratedDeriv 2 y s| ≤ M₂)
    (hode : deriv y t + p t / T t α * y t = q t / T t α * y t ^ n) :
    |y (t + h) - eulerForwardStep T α p q n h t (y t)| ≤ M₂ / 2 * h ^ 2 := by
  have htrunc := abs_deriv_sub_forwardDiff_le hh hy hy_diff hM
  have hh_ne : h ≠ 0 := hh.ne'
  have hid : y (t + h) - eulerForwardStep T α p q n h t (y t) =
      -h * (deriv y t - (y (t + h) - y t) / h) := by
    unfold eulerForwardStep
    have hode' : p t / T t α * y t - q t / T t α * y t ^ n = -deriv y t := by linarith
    have halg : y (t + h) - ((-h * p t / T t α) * y t + (h * q t / T t α) * y t ^ n + y t) =
        (y (t + h) - y t) + h * (p t / T t α * y t - q t / T t α * y t ^ n) := by ring
    rw [halg, hode']
    field_simp [hh_ne]
    ring
  rw [hid, abs_mul, abs_neg, abs_of_pos hh]
  nlinarith

/-- Consistency bound for the implicit Euler backward residual on an exact solution of the
generalized Bernoulli ODE. -/
theorem eulerBackwardResidual_consistency {T : ℝ → ℝ → ℝ} {α : ℝ} {p q y : ℝ → ℝ}
    {n t h M₂ : ℝ} (hh : 0 < h) (hy : ContDiffOn ℝ 2 y (Set.Icc (t - h) t))
    (hy_diff : DifferentiableAt ℝ y t)
    (hM : ∀ s ∈ Set.Icc (t - h) t, |iteratedDeriv 2 y s| ≤ M₂)
    (hode : deriv y t + p t / T t α * y t = q t / T t α * y t ^ n) :
    |eulerBackwardResidual T α p q n h t (y (t - h)) (y t)| ≤ M₂ / 2 * h ^ 2 := by
  have htrunc := abs_deriv_sub_backwardDiff_le hh hy hy_diff hM
  have hh_ne : h ≠ 0 := hh.ne'
  have hid : eulerBackwardResidual T α p q n h t (y (t - h)) (y t) =
      -h * (deriv y t - (y t - y (t - h)) / h) := by
    unfold eulerBackwardResidual
    have hode' : p t / T t α * y t - q t / T t α * y t ^ n = -deriv y t := by linarith
    have halg : y t - y (t - h) + (h * p t / T t α) * y t - (h * q t / T t α) * y t ^ n =
        (y t - y (t - h)) + h * (p t / T t α * y t - q t / T t α * y t ^ n) := by ring
    rw [halg, hode']
    field_simp [hh_ne]
    ring
  rw [hid, abs_mul, abs_neg, abs_of_pos hh]
  nlinarith

/-- Consistency bound for the explicit three-point midpoint step on an exact solution of the
generalized Bernoulli ODE. -/
theorem midpointStep_consistency {T : ℝ → ℝ → ℝ} {α : ℝ} {p q y : ℝ → ℝ}
    {n t h M₃ : ℝ} (hh : 0 < h) (hy : ContDiffOn ℝ 3 y (Set.Icc (t - h) (t + h)))
    (hM : ∀ s ∈ Set.Icc (t - h) (t + h), |iteratedDeriv 3 y s| ≤ M₃)
    (hode : deriv y t + p t / T t α * y t = q t / T t α * y t ^ n) :
    |y (t + h) - midpointStep T α p q n h t (y (t - h)) (y t)| ≤ M₃ / 3 * h ^ 3 := by
  have htrunc := abs_deriv_sub_midpointDiff_le hh hy hM
  have hh_ne : h ≠ 0 := hh.ne'
  have hid : y (t + h) - midpointStep T α p q n h t (y (t - h)) (y t) =
      -(2 * h) * (deriv y t - (y (t + h) - y (t - h)) / (2 * h)) := by
    unfold midpointStep
    have hode' : p t / T t α * y t - q t / T t α * y t ^ n = -deriv y t := by linarith
    have halg : y (t + h) - ((-2 * h * p t / T t α) * y t +
          (2 * h * q t / T t α) * y t ^ n + y (t - h)) =
        (y (t + h) - y (t - h)) + (2 * h) * (p t / T t α * y t - q t / T t α * y t ^ n) := by
      ring
    rw [halg, hode']
    field_simp [hh_ne]
    ring
  rw [hid, abs_mul, abs_neg, abs_of_pos (by linarith : 0 < 2 * h)]
  nlinarith

/-- Consistency bound for the repaired implicit BDF2 residual on an exact solution of the
generalized Bernoulli ODE. -/
theorem bdf2Residual_consistency {T : ℝ → ℝ → ℝ} {α : ℝ} {p q y : ℝ → ℝ}
    {n t h M₃ : ℝ} (hh : 0 < h) (hy : ContDiffOn ℝ 3 y (Set.Icc (t - 2 * h) t))
    (hy_diff : DifferentiableAt ℝ y t)
    (hM : ∀ s ∈ Set.Icc (t - 2 * h) t, |iteratedDeriv 3 y s| ≤ M₃)
    (hode : deriv y t + p t / T t α * y t = q t / T t α * y t ^ n) :
    |bdf2Residual T α p q n h t (y (t - 2 * h)) (y (t - h)) (y t)| ≤ 2 * M₃ / 3 * h ^ 3 := by
  have htrunc := abs_deriv_sub_backwardThreeDiff_le hh hy hy_diff hM
  have hh_ne : h ≠ 0 := hh.ne'
  have hid : bdf2Residual T α p q n h t (y (t - 2 * h)) (y (t - h)) (y t) =
      -(2 * h) * (deriv y t - (3 * y t - 4 * y (t - h) + y (t - 2 * h)) / (2 * h)) := by
    unfold bdf2Residual
    have hode' : p t / T t α * y t - q t / T t α * y t ^ n = -deriv y t := by linarith
    have halg : 3 * y t - 4 * y (t - h) + y (t - 2 * h) +
          (2 * h * p t / T t α) * y t - (2 * h * q t / T t α) * y t ^ n =
        (3 * y t - 4 * y (t - h) + y (t - 2 * h)) +
          (2 * h) * (p t / T t α * y t - q t / T t α * y t ^ n) := by ring
    rw [halg, hode']
    field_simp [hh_ne]
    ring
  rw [hid, abs_mul, abs_neg, abs_of_pos (by linarith : 0 < 2 * h)]
  nlinarith

/-- Consistency bound for the implicit BDF4 residual on an exact solution of the
generalized Bernoulli ODE. -/
theorem bdf4Residual_consistency {T : ℝ → ℝ → ℝ} {α : ℝ} {p q y : ℝ → ℝ}
    {n t h M₅ : ℝ} (hh : 0 < h) (hy : ContDiffOn ℝ 5 y (Set.Icc (t - 4 * h) t))
    (hy_diff : DifferentiableAt ℝ y t)
    (hM : ∀ s ∈ Set.Icc (t - 4 * h) t, |iteratedDeriv 5 y s| ≤ M₅)
    (hode : deriv y t + p t / T t α * y t = q t / T t α * y t ^ n) :
    |bdf4Residual T α p q n h t
        (y (t - 4 * h)) (y (t - 3 * h)) (y (t - 2 * h)) (y (t - h)) (y t)| ≤
      12 * M₅ / 5 * h ^ 5 := by
  have htrunc := abs_deriv_sub_backwardFiveDiff_le hh hy hy_diff hM
  have hh_ne : h ≠ 0 := hh.ne'
  have hid : bdf4Residual T α p q n h t
        (y (t - 4 * h)) (y (t - 3 * h)) (y (t - 2 * h)) (y (t - h)) (y t) =
      -(12 * h) * (deriv y t -
        (25 * y t - 48 * y (t - h) + 36 * y (t - 2 * h) -
          16 * y (t - 3 * h) + 3 * y (t - 4 * h)) / (12 * h)) := by
    unfold bdf4Residual
    have hode' : p t / T t α * y t - q t / T t α * y t ^ n = -deriv y t := by linarith
    have halg : 25 * y t - 48 * y (t - h) + 36 * y (t - 2 * h) -
          16 * y (t - 3 * h) + 3 * y (t - 4 * h) +
          (12 * h * p t / T t α) * y t - (12 * h * q t / T t α) * y t ^ n =
        (25 * y t - 48 * y (t - h) + 36 * y (t - 2 * h) -
          16 * y (t - 3 * h) + 3 * y (t - 4 * h)) +
          (12 * h) * (p t / T t α * y t - q t / T t α * y t ^ n) := by ring
    rw [halg, hode']
    field_simp [hh_ne]
    ring
  rw [hid, abs_mul, abs_neg, abs_of_pos (by linarith : 0 < 12 * h)]
  nlinarith

/-! ### Source-Erratum Witnesses for Section 2.2 -/

/-- Exact discrepancy between the literal printed BDF2 residual and the repaired `2 * h` BDF2
residual. -/
lemma bdf2LiteralResidual_sub_bdf2Residual (T : ℝ → ℝ → ℝ) (α : ℝ) (p q : ℝ → ℝ)
    (n h t y₂ y₁ y₀ : ℝ) :
    bdf2LiteralResidual T α p q n h t y₂ y₁ y₀ - bdf2Residual T α p q n h t y₂ y₁ y₀ =
      -((h * p t / T t α) * y₀ - (h * q t / T t α) * y₀ ^ n) := by
  unfold bdf2LiteralResidual bdf2Residual
  ring

/-- Counterexample showing that the printed minus-sign remainder in the three-point backward
formula fails for $y(x) = x^3$ at $t = 0$, $h = 1$ for every $\xi_1 \in \mathbb{R}$. -/
theorem backwardThreeDiff_printed_sign_ne (ξ₁ : ℝ) :
    let y : ℝ → ℝ := fun x ↦ x ^ 3
    deriv y 0 ≠ (3 * y 0 - 4 * y (0 - 1) + y (0 - 2 * 1)) / (2 * 1) -
      1 ^ 2 / 3 * iteratedDeriv 3 y ξ₁ := by
  intro y
  have hy0 : deriv y 0 = 0 := by
    have hd : HasDerivAt y (3 * (0 : ℝ) ^ 2) 0 := by
      simpa using (hasDerivAt_pow 3 (0 : ℝ))
    rw [hd.deriv]
    ring
  have hy3 : iteratedDeriv 3 y ξ₁ = 6 := by
    have h1 : iteratedDeriv 1 y = fun x : ℝ ↦ 3 * x ^ 2 := by
      ext x
      rw [iteratedDeriv_one]
      have hd : HasDerivAt y (3 * x ^ 2) x := by simpa using hasDerivAt_pow 3 x
      exact hd.deriv
    have h2 : iteratedDeriv 2 y = fun x : ℝ ↦ 6 * x := by
      ext x
      rw [iteratedDeriv_succ, h1]
      have hd : HasDerivAt (fun z : ℝ ↦ 3 * z ^ 2) (6 * x) x := by
        simpa using ((hasDerivAt_pow 2 x).const_mul 3).congr_deriv (by ring)
      exact hd.deriv
    rw [iteratedDeriv_succ, h2]
    have hd : HasDerivAt (fun z : ℝ ↦ 6 * z) 6 ξ₁ := by
      simpa using (hasDerivAt_id ξ₁).const_mul 6
    exact hd.deriv
  rw [hy0, hy3]
  dsimp [y]
  norm_num

/-- Counterexample showing that the printed minus-sign remainder (even with the corrected fifth
derivative) in the five-point backward formula fails for $y(x) = x^5$ at $t = 0$, $h = 1$ for
every $\xi_2 \in \mathbb{R}$. -/
theorem backwardFiveDiff_printed_sign_ne (ξ₂ : ℝ) :
    let y : ℝ → ℝ := fun x ↦ x ^ 5
    deriv y 0 ≠
      (25 * y 0 - 48 * y (0 - 1) + 36 * y (0 - 2 * 1) - 16 * y (0 - 3 * 1) +
        3 * y (0 - 4 * 1)) / (12 * 1) - 1 ^ 4 / 5 * iteratedDeriv 5 y ξ₂ := by
  intro y
  have hy0 : deriv y 0 = 0 := by
    have hd : HasDerivAt y (5 * (0 : ℝ) ^ 4) 0 := by
      simpa using (hasDerivAt_pow 5 (0 : ℝ))
    rw [hd.deriv]
    ring
  have hy5 : iteratedDeriv 5 y ξ₂ = 120 := by
    have h1 : iteratedDeriv 1 y = fun x : ℝ ↦ 5 * x ^ 4 := by
      ext x
      rw [iteratedDeriv_one]
      have hd : HasDerivAt y (5 * x ^ 4) x := by simpa using hasDerivAt_pow 5 x
      exact hd.deriv
    have h2 : iteratedDeriv 2 y = fun x : ℝ ↦ 20 * x ^ 3 := by
      ext x
      rw [iteratedDeriv_succ, h1]
      have hd : HasDerivAt (fun z : ℝ ↦ 5 * z ^ 4) (20 * x ^ 3) x := by
        simpa using ((hasDerivAt_pow 4 x).const_mul 5).congr_deriv (by ring)
      exact hd.deriv
    have h3 : iteratedDeriv 3 y = fun x : ℝ ↦ 60 * x ^ 2 := by
      ext x
      rw [iteratedDeriv_succ, h2]
      have hd : HasDerivAt (fun z : ℝ ↦ 20 * z ^ 3) (60 * x ^ 2) x := by
        simpa using ((hasDerivAt_pow 3 x).const_mul 20).congr_deriv (by ring)
      exact hd.deriv
    have h4 : iteratedDeriv 4 y = fun x : ℝ ↦ 120 * x := by
      ext x
      rw [iteratedDeriv_succ, h3]
      have hd : HasDerivAt (fun z : ℝ ↦ 60 * z ^ 2) (120 * x) x := by
        simpa using ((hasDerivAt_pow 2 x).const_mul 60).congr_deriv (by ring)
      exact hd.deriv
    rw [iteratedDeriv_succ, h4]
    have hd : HasDerivAt (fun z : ℝ ↦ 120 * z) 120 ξ₂ := by
      simpa using (hasDerivAt_id ξ₂).const_mul 120
    exact hd.deriv
  rw [hy0, hy5]
  dsimp [y]
  norm_num

end Papers.arxiv_2307_15755
