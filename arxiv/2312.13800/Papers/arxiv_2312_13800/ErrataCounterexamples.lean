module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Kern, Leonard Pleschberger,
   "Parabolic Fractal Geometry of Stable L\'evy Processes with Drift", arXiv:2312.13800,
   https://arxiv.org/abs/2312.13800, DOI: https://doi.org/10.4171/jfg/152. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13800.Basic
public import Mathlib.Topology.MetricSpace.Holder

import PaperLib.Dynamics.IntervalMap.AffineCantorSet
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProductMeasure
import TauCeti.Topology.MetricSpace.Holder

/-!
# Errata Counterexamples Refuting the `(d + 1)` Parabolic Cap (`arXiv:2312.13800`, Section 7)

This module constructs compiling genuine-carrier counterexamples under standard Lean axioms that
refute the erroneous `∧ (d + 1)` ambient cap in Section 7 of Kern–Pleschberger
(`arXiv:2312.13800v1`), and exports the explicit global `C^{2/9}` drift `errataHolderDrift`
used downstream for the Brownian-with-drift upper-bound counterexample.

## Main declarations

- `Papers.arxiv_2312_13800.parabolicHausdorffDim_const_zero_three_eq_three`,
  `Papers.arxiv_2312_13800.errata_refute_cap_const_zero_three`: constant-function counterexample
  (`d = 1`, `α = 3`, `β = 1`, `T = Icc 0 1`, `f = 0`) with `parabolicHausdorffDim 1 3 = 3 > 2`,
  refuting the `d + 1` cap in `eq:estimates_1` (`α ≥ 1`) and Regime (iii) (`α ≥ 1 / β`) of
  `thm:ph_Upper_bounds`.
- `Papers.arxiv_2312_13800.errataHolderDrift`: explicit dyadic self-affine `C^{2/9}` drift
  `ℝ → EuclideanSpace ℝ (Fin 1)` constructed via a gap-separated Cantor digit parametrization
  (`A = 64`, `B = 4`, `N = 512`) and McShane inf-convolution extension.
- `Papers.arxiv_2312_13800.holderWith_errataHolderDrift`,
  `Papers.arxiv_2312_13800.continuous_errataHolderDrift`,
  `Papers.arxiv_2312_13800.measurable_errataHolderDrift`: global `(2 / 9)`-Hölder regularity,
  continuity, and Borel measurability of `errataHolderDrift`.
- `Papers.arxiv_2312_13800.five_thirds_le_dimH_graphOn_errataHolderDrift`: mass-distribution
  lower bound `(5 : ℝ) / 3 ≤ (dimH (graphOn errataHolderDrift (Icc 0 1))).toReal`.
- `Papers.arxiv_2312_13800.three_le_parabolicHausdorffDim_inv_three_errataHolderDrift`,
  `Papers.arxiv_2312_13800.seven_thirds_le_parabolicHausdorffDim_two_errataHolderDrift`:
  parabolic Hausdorff dimension lower bounds `3 > 2` at `α = 1 / 3` and `7 / 3 > 2` at `α = 2`,
  refuting the `d + 1` cap in `eq:estimates_1`, `eq:estimates_3`, and Regimes (i) and (ii) of
  `thm:ph_Upper_bounds`.

## Source correspondence

- `\label{thm:estimates_ph_alpha}` (`main.tex:1005-1026`): counterexamples
  `errata_refute_cap_const_zero_three`,
  `errata_refute_cap_inv_three_errataHolderDrift`, and `errata_refute_cap_two_errataHolderDrift`.
- `\label{thm:ph_Upper_bounds}` (`main.tex:1034-1044`): counterexamples in all three regimes
  (`α ∈ (0, 1]`, `α ∈ [1, 1 / β]`, and `α ∈ [1 / β, ∞)`).

## Formalization Notes

Documents and proves explicit counterexamples to the `∧ (d + 1)` cap in
`\label{eq:estimates_1}`, and `\label{thm:ph_Upper_bounds}` of `arXiv:2312.13800v1`:
1. For `d = 1`, `T = [0, 1]`, `f = 0` (`1`-Hölder with constant `0`), and `α = 3`, the exact
   constant-function formula gives `φ_3 = 3 > 2 = d + 1`.
2. For `d = 1`, `T = [0, 1]`, and `f = errataHolderDrift ∈ C^{2/9}(ℝ, ℝ^1)`, a uniform product
   mass distribution on `(ℕ → Fin 64 × Fin 4)` gives `dimH 𝒢_{[0,1]}(f) ≥ 5 / 3`, whence
   `φ_{1/3} ≥ 3 > 2 = d + 1` (refuting `eq:estimates_1`, `eq:estimates_3`, and Regime (i) of
   `thm:ph_Upper_bounds`) and `φ_2 ≥ 7 / 3 > 2 = d + 1` (refuting `eq:estimates_1` and Regime (ii)
   of `thm:ph_Upper_bounds`).
-/

public section

namespace Papers.arxiv_2312_13800

open Dynamics Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

/-! ### Constant-Function Counterexample (`d = 1`, `α = 3`, `β = 1`, `f = 0`) -/

private lemma dimH_unit_Icc : dimH (Icc (0 : ℝ) 1) = 1 := by
  rw [Real.dimH_of_nonempty_interior
      (by rw [interior_Icc]; exact ⟨1 / 2, by norm_num, by norm_num⟩),
    Module.finrank_self, Nat.cast_one]

/-- On `T = Icc 0 1` in spatial dimension `d = 1`, the zero function is globally `1`-Hölder with
constant `0` and its graph has `3`-parabolic Hausdorff dimension equal to `3`. -/
theorem parabolicHausdorffDim_const_zero_three_eq_three :
    HolderWith 0 1 (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 1))) ∧
      parabolicHausdorffDim 1 3
        (graphOn (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 1))) (Icc 0 1)) = 3 ∧
      (parabolicHausdorffDim 1 3
        (graphOn (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 1))) (Icc 0 1))).toReal = 3 := by
  have hhold : HolderWith 0 1 (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 1))) := by
    intro x y
    simp
  have hdim : parabolicHausdorffDim 1 3
      (graphOn (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 1))) (Icc 0 1)) = 3 := by
    rw [graphOn_zero_eq_image_const,
      parabolicHausdorffDim_image_const (by norm_num : (0 : ℝ) < 3), dimH_unit_Icc, mul_one]
    norm_num
  exact ⟨hhold, hdim, by rw [hdim]; norm_num⟩

/-- Counterexample refuting the `d + 1` cap at `d = 1`, `α = 3`, `β = 1`, `T = Icc 0 1`:
`f = 0` satisfies `HolderOnWith 0 1 f (Icc 0 1)` with `1 / (1 : ℝ) ≤ 3`, yet
`(parabolicHausdorffDim 1 3 (graphOn f (Icc 0 1))).toReal = 3 > 1 + 1`. -/
theorem errata_refute_cap_const_zero_three :
    HolderOnWith 0 1 (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 1))) (Icc 0 1) ∧
      (1 : ℝ) + 1 < (parabolicHausdorffDim 1 3
        (graphOn (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 1))) (Icc 0 1))).toReal := by
  obtain ⟨hhold, _, htoReal⟩ := parabolicHausdorffDim_const_zero_three_eq_three
  exact ⟨hhold.holderOnWith (Icc 0 1), by rw [htoReal]; norm_num⟩

/-! ### Dyadic Self-Affine Cantor Digit Parametrization (`A = 64`, `B = 4`, `N = 512`) -/

private abbrev CantorCode := ℕ → Fin 64 × Fin 4

private def timeDigit (p : Fin 64 × Fin 4) : ℕ :=
  2 * (p.1.val * 4 + p.2.val)

private lemma timeDigit_le (p : Fin 64 × Fin 4) : timeDigit p ≤ 510 := by
  dsimp [timeDigit]
  omega

private lemma timeDigit_inj : Function.Injective timeDigit := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  dsimp [timeDigit] at h
  have h1 : a₁.val = a₂.val := by omega
  have h2 : b₁.val = b₂.val := by omega
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

private lemma two_le_abs_timeDigit_sub {p q : Fin 64 × Fin 4} (hne : p ≠ q) :
    (2 : ℝ) ≤ |(timeDigit p : ℝ) - (timeDigit q : ℝ)| := by
  have hne_nat : timeDigit p ≠ timeDigit q := fun h ↦ hne (timeDigit_inj h)
  rcases lt_or_gt_of_ne hne_nat with hlt | hgt
  · have hle : timeDigit p + 2 ≤ timeDigit q := by
      dsimp [timeDigit] at hlt ⊢
      omega
    have hle_r : (timeDigit p : ℝ) + 2 ≤ (timeDigit q : ℝ) := by exact_mod_cast hle
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  · have hle : timeDigit q + 2 ≤ timeDigit p := by
      dsimp [timeDigit] at hgt ⊢
      omega
    have hle_r : (timeDigit q : ℝ) + 2 ≤ (timeDigit p : ℝ) := by exact_mod_cast hle
    rw [abs_of_nonneg (by linarith)]
    linarith

private noncomputable def cantorTime (ω : CantorCode) : ℝ :=
  ∑' k : ℕ, (timeDigit (ω k) : ℝ) / (512 : ℝ) ^ (k + 1)

private noncomputable def cantorVal (ω : CantorCode) : ℝ :=
  ∑' k : ℕ, ((ω k).2.val : ℝ) / (4 : ℝ) ^ (k + 1)

private lemma summable_geom_div (R C : ℝ) (hR : 1 < R) :
    Summable (fun k : ℕ ↦ C / R ^ (k + 1)) := by
  have h0 : 0 < R := zero_lt_one.trans hR
  have hlt : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR
  have heq : (fun k : ℕ ↦ C / R ^ (k + 1)) = fun k : ℕ ↦ (C / R) * (R⁻¹) ^ k := by
    ext k
    rw [pow_succ', inv_pow]
    ring
  rw [heq]
  exact (summable_geometric_of_lt_one (by positivity) hlt).mul_left (C / R)

private lemma tsum_geom_div_shift (R C : ℝ) (hR : 1 < R) (m : ℕ) :
    (∑' j : ℕ, C / R ^ (m + j + 1)) = (C / (R - 1)) / R ^ m := by
  have h0 : 0 < R := zero_lt_one.trans hR
  have hR1 : R - 1 ≠ 0 := sub_ne_zero.2 hR.ne'
  have hlt : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR
  have heq : (fun j : ℕ ↦ C / R ^ (m + j + 1)) = fun j : ℕ ↦ (C / R ^ (m + 1)) * (R⁻¹) ^ j := by
    ext j
    rw [show m + j + 1 = (m + 1) + j by omega, pow_add, inv_pow]
    ring
  rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hlt, pow_succ]
  field_simp [h0.ne', hR1, (pow_pos h0 m).ne']

private lemma summable_cantorTime_term (ω : CantorCode) :
    Summable (fun k : ℕ ↦ (timeDigit (ω k) : ℝ) / (512 : ℝ) ^ (k + 1)) := by
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
    (summable_geom_div 512 510 (by norm_num))
  gcongr
  exact_mod_cast timeDigit_le (ω k)

private lemma summable_cantorVal_term (ω : CantorCode) :
    Summable (fun k : ℕ ↦ ((ω k).2.val : ℝ) / (4 : ℝ) ^ (k + 1)) := by
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
    (summable_geom_div 4 3 (by norm_num))
  gcongr
  have hle : (ω k).2.val ≤ 3 := by omega
  exact_mod_cast hle

private lemma cantorTime_mem_Icc (ω : CantorCode) : cantorTime ω ∈ Icc (0 : ℝ) 1 := by
  refine ⟨tsum_nonneg fun k ↦ by positivity, ?_⟩
  have h0 := tsum_geom_div_shift 512 510 (by norm_num) 0
  simp only [zero_add, pow_zero, div_one] at h0
  calc cantorTime ω ≤ ∑' k : ℕ, (510 : ℝ) / (512 : ℝ) ^ (k + 1) :=
        (summable_cantorTime_term ω).tsum_le_tsum
          (fun k ↦ by gcongr; exact_mod_cast timeDigit_le (ω k))
          (summable_geom_div 512 510 (by norm_num))
    _ = (510 : ℝ) / (512 - 1) := h0
    _ ≤ 1 := by norm_num

private lemma cantorTime_tail_le (ω : CantorCode) (m : ℕ) :
    (∑' j : ℕ, (timeDigit (ω (m + j)) : ℝ) / (512 : ℝ) ^ (m + j + 1)) ≤
      ((510 : ℝ) / 511) / (512 : ℝ) ^ m := by
  have hs1 : Summable (fun j : ℕ ↦ (timeDigit (ω (m + j)) : ℝ) / (512 : ℝ) ^ (m + j + 1)) :=
    (summable_cantorTime_term ω).comp_injective (add_right_injective m)
  have hs2 : Summable (fun j : ℕ ↦ (510 : ℝ) / (512 : ℝ) ^ (m + j + 1)) :=
    (summable_geom_div 512 510 (by norm_num)).comp_injective (add_right_injective m)
  calc (∑' j : ℕ, (timeDigit (ω (m + j)) : ℝ) / (512 : ℝ) ^ (m + j + 1))
      ≤ ∑' j : ℕ, (510 : ℝ) / (512 : ℝ) ^ (m + j + 1) :=
        hs1.tsum_le_tsum (fun j ↦ by gcongr; exact_mod_cast timeDigit_le (ω (m + j))) hs2
    _ = ((510 : ℝ) / (512 - 1)) / (512 : ℝ) ^ m := tsum_geom_div_shift 512 510 (by norm_num) m
    _ = ((510 : ℝ) / 511) / (512 : ℝ) ^ m := by norm_num

private lemma cantorVal_tail_le (ω : CantorCode) (m : ℕ) :
    (∑' j : ℕ, ((ω (m + j)).2.val : ℝ) / (4 : ℝ) ^ (m + j + 1)) ≤ 1 / (4 : ℝ) ^ m := by
  have hs1 : Summable (fun j : ℕ ↦ ((ω (m + j)).2.val : ℝ) / (4 : ℝ) ^ (m + j + 1)) :=
    (summable_cantorVal_term ω).comp_injective (add_right_injective m)
  have hs2 : Summable (fun j : ℕ ↦ (3 : ℝ) / (4 : ℝ) ^ (m + j + 1)) :=
    (summable_geom_div 4 3 (by norm_num)).comp_injective (add_right_injective m)
  calc (∑' j : ℕ, ((ω (m + j)).2.val : ℝ) / (4 : ℝ) ^ (m + j + 1))
      ≤ ∑' j : ℕ, (3 : ℝ) / (4 : ℝ) ^ (m + j + 1) :=
        hs1.tsum_le_tsum (fun j ↦ by
          gcongr
          have hle : (ω (m + j)).2.val ≤ 3 := by omega
          exact_mod_cast hle) hs2
    _ = ((3 : ℝ) / (4 - 1)) / (4 : ℝ) ^ m := tsum_geom_div_shift 4 3 (by norm_num) m
    _ = 1 / (4 : ℝ) ^ m := by norm_num

private lemma tsum_split_at {f : ℕ → ℝ} (hf : Summable f) (m : ℕ) :
    (∑' k : ℕ, f k) = (∑ k ∈ Finset.range m, f k) + ∑' j : ℕ, f (m + j) := by
  simpa [add_comm] using (hf.sum_add_tsum_nat_add m).symm

private lemma cantorTime_sub_le_of_eq_lt {ω ω' : CantorCode} {m : ℕ}
    (heq : ∀ j < m, ω j = ω' j) :
    |cantorTime ω - cantorTime ω'| ≤ 1 / (512 : ℝ) ^ m := by
  rw [cantorTime, cantorTime, tsum_split_at (summable_cantorTime_term ω) m,
    tsum_split_at (summable_cantorTime_term ω') m]
  have hsum_eq : (∑ k ∈ Finset.range m, (timeDigit (ω k) : ℝ) / (512 : ℝ) ^ (k + 1)) =
      ∑ k ∈ Finset.range m, (timeDigit (ω' k) : ℝ) / (512 : ℝ) ^ (k + 1) :=
    Finset.sum_congr rfl fun k hk ↦ by rw [heq k (Finset.mem_range.1 hk)]
  rw [hsum_eq, add_sub_add_left_eq_sub]
  have h1 : 0 ≤ ∑' j : ℕ, (timeDigit (ω (m + j)) : ℝ) / (512 : ℝ) ^ (m + j + 1) :=
    tsum_nonneg fun _ ↦ by positivity
  have h2 : 0 ≤ ∑' j : ℕ, (timeDigit (ω' (m + j)) : ℝ) / (512 : ℝ) ^ (m + j + 1) :=
    tsum_nonneg fun _ ↦ by positivity
  have ht1 := cantorTime_tail_le ω m
  have ht2 := cantorTime_tail_le ω' m
  have h511 : ((510 : ℝ) / 511) / (512 : ℝ) ^ m ≤ 1 / (512 : ℝ) ^ m := by
    gcongr; norm_num
  exact abs_le.2 ⟨by linarith, by linarith⟩

private lemma cantorVal_sub_le_of_eq_lt {ω ω' : CantorCode} {m : ℕ}
    (heq : ∀ j < m, ω j = ω' j) :
    |cantorVal ω - cantorVal ω'| ≤ 1 / (4 : ℝ) ^ m := by
  rw [cantorVal, cantorVal, tsum_split_at (summable_cantorVal_term ω) m,
    tsum_split_at (summable_cantorVal_term ω') m]
  have hsum_eq : (∑ k ∈ Finset.range m, ((ω k).2.val : ℝ) / (4 : ℝ) ^ (k + 1)) =
      ∑ k ∈ Finset.range m, ((ω' k).2.val : ℝ) / (4 : ℝ) ^ (k + 1) :=
    Finset.sum_congr rfl fun k hk ↦ by rw [heq k (Finset.mem_range.1 hk)]
  rw [hsum_eq, add_sub_add_left_eq_sub]
  have h1 : 0 ≤ ∑' j : ℕ, ((ω (m + j)).2.val : ℝ) / (4 : ℝ) ^ (m + j + 1) :=
    tsum_nonneg fun _ ↦ by positivity
  have h2 : 0 ≤ ∑' j : ℕ, ((ω' (m + j)).2.val : ℝ) / (4 : ℝ) ^ (m + j + 1) :=
    tsum_nonneg fun _ ↦ by positivity
  have hv1 := cantorVal_tail_le ω m
  have hv2 := cantorVal_tail_le ω' m
  exact abs_le.2 ⟨by linarith, by linarith⟩

private lemma gap_cantorTime_of_first_diff {ω ω' : CantorCode} {k : ℕ}
    (heq : ∀ j < k, ω j = ω' j) (hne : ω k ≠ ω' k) :
    1 / (512 : ℝ) ^ (k + 1) < |cantorTime ω - cantorTime ω'| := by
  have hsplit : ∀ ν : CantorCode, cantorTime ν =
      (∑ j ∈ Finset.range k, (timeDigit (ν j) : ℝ) / (512 : ℝ) ^ (j + 1)) +
        (timeDigit (ν k) : ℝ) / (512 : ℝ) ^ (k + 1) +
        ∑' j : ℕ, (timeDigit (ν (k + 1 + j)) : ℝ) / (512 : ℝ) ^ (k + 1 + j + 1) := fun ν ↦ by
    rw [cantorTime, tsum_split_at (summable_cantorTime_term ν) (k + 1), Finset.sum_range_succ]
  rw [hsplit ω, hsplit ω']
  have hpref : (∑ j ∈ Finset.range k, (timeDigit (ω j) : ℝ) / (512 : ℝ) ^ (j + 1)) =
      ∑ j ∈ Finset.range k, (timeDigit (ω' j) : ℝ) / (512 : ℝ) ^ (j + 1) :=
    Finset.sum_congr rfl fun j hj ↦ by rw [heq j (Finset.mem_range.1 hj)]
  let D : ℝ := ((timeDigit (ω k) : ℝ) - (timeDigit (ω' k) : ℝ)) / (512 : ℝ) ^ (k + 1)
  let R₁ : ℝ := ∑' j : ℕ, (timeDigit (ω (k + 1 + j)) : ℝ) / (512 : ℝ) ^ (k + 1 + j + 1)
  let R₂ : ℝ := ∑' j : ℕ, (timeDigit (ω' (k + 1 + j)) : ℝ) / (512 : ℝ) ^ (k + 1 + j + 1)
  have hdiff : ((∑ j ∈ Finset.range k, (timeDigit (ω j) : ℝ) / (512 : ℝ) ^ (j + 1)) +
        (timeDigit (ω k) : ℝ) / (512 : ℝ) ^ (k + 1) + R₁) -
      ((∑ j ∈ Finset.range k, (timeDigit (ω' j) : ℝ) / (512 : ℝ) ^ (j + 1)) +
        (timeDigit (ω' k) : ℝ) / (512 : ℝ) ^ (k + 1) + R₂) = D + (R₁ - R₂) := by
    rw [hpref]; dsimp [D]; ring
  rw [hdiff]
  have hD : 2 / (512 : ℝ) ^ (k + 1) ≤ |D| := by
    dsimp [D]
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (512 : ℝ) ^ (k + 1))]
    exact div_le_div_of_nonneg_right (two_le_abs_timeDigit_sub hne) (by positivity)
  have hR₁_0 : 0 ≤ R₁ := tsum_nonneg fun _ ↦ by positivity
  have hR₂_0 : 0 ≤ R₂ := tsum_nonneg fun _ ↦ by positivity
  have hR₁_le : R₁ ≤ ((510 : ℝ) / 511) / (512 : ℝ) ^ (k + 1) := cantorTime_tail_le ω (k + 1)
  have hR₂_le : R₂ ≤ ((510 : ℝ) / 511) / (512 : ℝ) ^ (k + 1) := cantorTime_tail_le ω' (k + 1)
  have hR_abs : |R₁ - R₂| < 1 / (512 : ℝ) ^ (k + 1) := by
    have hlt : ((510 : ℝ) / 511) / (512 : ℝ) ^ (k + 1) < 1 / (512 : ℝ) ^ (k + 1) :=
      div_lt_div_of_pos_right (by norm_num) (by positivity)
    exact (abs_le.2 ⟨by linarith, by linarith⟩).trans_lt hlt
  have htri : |D| ≤ |D + (R₁ - R₂)| + |R₁ - R₂| := by
    have h := abs_add_le (D + (R₁ - R₂)) (R₂ - R₁)
    have heqD : D + (R₁ - R₂) + (R₂ - R₁) = D := by ring
    rw [heqD, abs_sub_comm R₂ R₁] at h
    exact h
  have htwo : 1 / (512 : ℝ) ^ (k + 1) + 1 / (512 : ℝ) ^ (k + 1) = 2 / (512 : ℝ) ^ (k + 1) := by
    ring
  linarith

private lemma cantorVal_holder_on_codes (ω ω' : CantorCode) :
    |cantorVal ω - cantorVal ω'| ≤ 4 * |cantorTime ω - cantorTime ω'| ^ (2 / 9 : ℝ) := by
  classical
  by_cases h : ω = ω'
  · subst h; simp
  · have hex : ∃ k : ℕ, ω k ≠ ω' k := Function.ne_iff.1 h
    let k := Nat.find hex
    have hk_ne : ω k ≠ ω' k := Nat.find_spec hex
    have hk_eq : ∀ j < k, ω j = ω' j := fun j hj ↦ not_not.1 (Nat.find_min hex hj)
    have htime := (gap_cantorTime_of_first_diff hk_eq hk_ne).le
    have hval := cantorVal_sub_le_of_eq_lt hk_eq
    have hpow512 : (1 / (512 : ℝ) ^ (k + 1)) ^ (2 / 9 : ℝ) = 1 / (4 : ℝ) ^ (k + 1) := by
      have h512 : (512 : ℝ) = (2 : ℝ) ^ (9 : ℕ) := by norm_num
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h512, h4, ← pow_mul, ← pow_mul, Real.div_rpow zero_le_one (by positivity),
        Real.one_rpow, ← Real.rpow_natCast (2 : ℝ) (9 * (k + 1)), ← Real.rpow_mul zero_le_two,
        show ((9 * (k + 1) : ℕ) : ℝ) * (2 / 9 : ℝ) = ((2 * (k + 1) : ℕ) : ℝ) by
          push_cast; ring,
        Real.rpow_natCast]
    calc |cantorVal ω - cantorVal ω'| ≤ 1 / (4 : ℝ) ^ k := hval
      _ = 4 * (1 / (4 : ℝ) ^ (k + 1)) := by rw [pow_succ]; ring
      _ = 4 * (1 / (512 : ℝ) ^ (k + 1)) ^ (2 / 9 : ℝ) := by rw [hpow512]
      _ ≤ 4 * |cantorTime ω - cantorTime ω'| ^ (2 / 9 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) htime (by norm_num))
            (by norm_num)

/-! ### McShane Inf-Convolution Extension `errataHolderDrift` -/

private noncomputable def errataScalarDrift (t : ℝ) : ℝ :=
  ⨅ ω : CantorCode, (cantorVal ω + 4 * |t - cantorTime ω| ^ (2 / 9 : ℝ))

private lemma bddBelow_errataScalarDrift_range (t : ℝ) :
    BddBelow (range fun ω : CantorCode ↦ cantorVal ω + 4 * |t - cantorTime ω| ^ (2 / 9 : ℝ)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨ω, rfl⟩
  have h1 : 0 ≤ cantorVal ω := tsum_nonneg fun _ ↦ by positivity
  have h2 : 0 ≤ 4 * |t - cantorTime ω| ^ (2 / 9 : ℝ) :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg (abs_nonneg _) _)
  linarith

private lemma errataScalarDrift_cantorTime (ω : CantorCode) :
    errataScalarDrift (cantorTime ω) = cantorVal ω := by
  refine le_antisymm ?_ ?_
  · calc errataScalarDrift (cantorTime ω)
        ≤ cantorVal ω + 4 * |cantorTime ω - cantorTime ω| ^ (2 / 9 : ℝ) :=
          ciInf_le (bddBelow_errataScalarDrift_range (cantorTime ω)) ω
      _ = cantorVal ω := by simp [Real.zero_rpow (by norm_num : (2 / 9 : ℝ) ≠ 0)]
  · refine le_ciInf fun ω' ↦ ?_
    have h := cantorVal_holder_on_codes ω ω'
    have habs : cantorVal ω - cantorVal ω' ≤ |cantorVal ω - cantorVal ω'| := le_abs_self _
    linarith

private lemma abs_errataScalarDrift_sub_le (t s : ℝ) :
    |errataScalarDrift t - errataScalarDrift s| ≤ 4 * |t - s| ^ (2 / 9 : ℝ) := by
  have hle_dir : ∀ u v : ℝ, errataScalarDrift u - errataScalarDrift v ≤
      4 * |u - v| ^ (2 / 9 : ℝ) := fun u v ↦ by
    have hsub : errataScalarDrift u - 4 * |u - v| ^ (2 / 9 : ℝ) ≤ errataScalarDrift v := by
      refine le_ciInf fun ω ↦ ?_
      have htri : |u - cantorTime ω| ≤ |u - v| + |v - cantorTime ω| := by
        simpa using abs_sub_le u v (cantorTime ω)
      have hrpow : |u - cantorTime ω| ^ (2 / 9 : ℝ) ≤
          |u - v| ^ (2 / 9 : ℝ) + |v - cantorTime ω| ^ (2 / 9 : ℝ) :=
        (Real.rpow_le_rpow (abs_nonneg _) htri (by norm_num)).trans
          (Real.rpow_add_le_add_rpow (abs_nonneg _) (abs_nonneg _) (by norm_num) (by norm_num))
      have hinf : errataScalarDrift u ≤ cantorVal ω + 4 * |u - cantorTime ω| ^ (2 / 9 : ℝ) :=
        ciInf_le (bddBelow_errataScalarDrift_range u) ω
      linarith
    linarith
  refine abs_le.2 ⟨?_, hle_dir t s⟩
  have h := hle_dir s t
  rw [abs_sub_comm] at h
  linarith

/-- Explicit global `(2 / 9)`-Hölder drift `ℝ → EuclideanSpace ℝ (Fin 1)` whose graph over
`Icc 0 1` has Hausdorff dimension at least `5 / 3`, refuting the `(d + 1)` cap in Section 7. -/
noncomputable def errataHolderDrift (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ : Fin 1 ↦ errataScalarDrift t

/-- Global `HolderWith 4 (2 / 9)` regularity of `errataHolderDrift` on all of `ℝ`. -/
theorem holderWith_errataHolderDrift :
    HolderWith 4 (2 / 9 : ℝ≥0) errataHolderDrift := by
  have h := HolderOnWith.of_dist_le (s := univ) (C := 4) (r := (2 / 9 : ℝ≥0))
    (f := errataHolderDrift) fun t _ s _ ↦ by
      have hdist : dist (errataHolderDrift t) (errataHolderDrift s) =
          |errataScalarDrift t - errataScalarDrift s| := by
        rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.sqrt_sq dist_nonneg, Real.dist_eq]
        rfl
      rw [hdist, NNReal.coe_ofNat, NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_ofNat,
        Real.dist_eq]
      exact abs_errataScalarDrift_sub_le t s
  exact holderOnWith_univ.1 h

/-- Continuity of `errataHolderDrift` on `ℝ`. -/
theorem continuous_errataHolderDrift : Continuous errataHolderDrift :=
  holderWith_errataHolderDrift.continuous (by norm_num)

/-- Borel measurability of `errataHolderDrift` on `ℝ`. -/
theorem measurable_errataHolderDrift : Measurable errataHolderDrift :=
  continuous_errataHolderDrift.measurable

/-! ### Mass Distribution Lower Bound `(5 : ℝ) / 3 ≤ dimH (graphOn errataHolderDrift (Icc 0 1))` -/

private noncomputable def cantorGraphMap (ω : CantorCode) :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1)) :=
  WithLp.toLp 2 (cantorTime ω, errataHolderDrift (cantorTime ω))

private lemma continuous_cantorTime : Continuous cantorTime := by
  refine continuous_of_dist_le_mul_pow (L₀ := 1) (r := 1 / 512) (by norm_num) (by norm_num)
    fun ω ω' n h ↦ ?_
  rw [Real.dist_eq, one_mul, one_div, inv_pow, ← one_div]
  exact cantorTime_sub_le_of_eq_lt h

private lemma continuous_cantorGraphMap : Continuous cantorGraphMap :=
  (WithLp.prod_continuous_toLp 2 ℝ (EuclideanSpace ℝ (Fin 1))).comp
    (continuous_cantorTime.prodMk (continuous_errataHolderDrift.comp continuous_cantorTime))

private lemma cantorGraphMap_mem_graphOn (ω : CantorCode) :
    cantorGraphMap ω ∈ graphOn errataHolderDrift (Icc 0 1) := by
  rw [mem_graphOn_iff]
  exact ⟨cantorTime_mem_Icc ω, rfl⟩

private noncomputable def cantorCodeMeasure : Measure CantorCode :=
  Measure.infinitePi fun _ : ℕ ↦
    (PMF.ofFintype (fun _ : Fin 64 × Fin 4 ↦ (256 : ℝ≥0∞)⁻¹) (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))).toMeasure

private instance instIsProbabilityMeasureCantorCodeMeasure :
    IsProbabilityMeasure cantorCodeMeasure := by
  dsimp [cantorCodeMeasure]
  infer_instance

private lemma cantorCodeMeasure_cylinder (m : ℕ) (p : Fin m → Fin 64 × Fin 4) :
    cantorCodeMeasure {ω : CantorCode | ∀ j : Fin m, ω j.val = p j} =
      ((256 : ℝ≥0∞)⁻¹) ^ m := by
  let S : Set CantorCode :=
    Set.pi (Finset.range m) fun k : ℕ ↦
      if hk : k < m then ({p ⟨k, hk⟩} : Set (Fin 64 × Fin 4)) else univ
  have hS : {ω : CantorCode | ∀ j : Fin m, ω j.val = p j} = S := by
    ext ω
    simp only [S, mem_ofPred, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
    constructor
    · intro h k hk
      split_ifs
      exact h ⟨k, hk⟩
    · intro h ⟨k, hk⟩
      have hk' := h k hk
      split_ifs at hk'
      exact mem_singleton_iff.1 hk'
  rw [hS, cantorCodeMeasure,
    Measure.infinitePi_pi _ (fun k _ ↦ MeasurableSet.of_discrete)]
  have hterm : ∀ k ∈ Finset.range m,
      (PMF.ofFintype (fun _ : Fin 64 × Fin 4 ↦ (256 : ℝ≥0∞)⁻¹) (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul]
        exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))).toMeasure
        (if hk : k < m then ({p ⟨k, hk⟩} : Set (Fin 64 × Fin 4)) else univ) =
        (256 : ℝ≥0∞)⁻¹ := fun k hk ↦ by
    have hlt : k < m := Finset.mem_range.1 hk
    split_ifs
    simp
  rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range]

private def valPrefixNat : ∀ m : ℕ, (Fin m → Fin 4) → ℕ
  | 0, _ => 0
  | m + 1, b => 4 * valPrefixNat m (fun j : Fin m ↦ b j.castSucc) + (b (Fin.last m)).val

private lemma valPrefixNat_inj : ∀ m : ℕ, Function.Injective (valPrefixNat m)
  | 0 => fun b₁ b₂ _ ↦ Subsingleton.elim b₁ b₂
  | m + 1 => fun b₁ b₂ h ↦ by
    dsimp [valPrefixNat] at h
    have hl₁ : (b₁ (Fin.last m)).val < 4 := (b₁ (Fin.last m)).isLt
    have hl₂ : (b₂ (Fin.last m)).val < 4 := (b₂ (Fin.last m)).isLt
    have hq : valPrefixNat m (fun j : Fin m ↦ b₁ j.castSucc) =
        valPrefixNat m (fun j : Fin m ↦ b₂ j.castSucc) := by omega
    have hr : (b₁ (Fin.last m)).val = (b₂ (Fin.last m)).val := by omega
    have hinit := valPrefixNat_inj m hq
    funext j
    exact Fin.lastCases (motive := fun i ↦ b₁ i = b₂ i) (Fin.ext hr)
      (fun i ↦ congr_fun hinit i) j

private lemma valPrefixNat_cast_eq_sum : ∀ (m : ℕ) (b : Fin m → Fin 4),
    (valPrefixNat m b : ℝ) / (4 : ℝ) ^ m =
      ∑ j : Fin m, ((b j).val : ℝ) / (4 : ℝ) ^ (j.val + 1)
  | 0, _ => by simp [valPrefixNat]
  | m + 1, b => by
    have ih := valPrefixNat_cast_eq_sum m (fun j : Fin m ↦ b j.castSucc)
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← ih]
    dsimp [valPrefixNat]
    push_cast
    rw [pow_succ]
    field_simp [(pow_pos (by norm_num : (0 : ℝ) < 4) m).ne']

private lemma card_time_prefixes_le_one {k₁ : ℕ} {t₀ L : ℝ} (hL : L ≤ 1 / (512 : ℝ) ^ k₁)
    (P : Finset (Fin k₁ → Fin 64 × Fin 4))
    (hP : ∀ p ∈ P, ∃ ω : CantorCode,
      (∀ j : Fin k₁, ω j.val = p j) ∧ cantorTime ω ∈ Icc t₀ (t₀ + L)) :
    P.card ≤ 1 := by
  refine Finset.card_le_one.2 fun p₁ hp₁ p₂ hp₂ ↦ ?_
  by_contra hne
  obtain ⟨ω₁, hω₁_pref, hω₁_mem⟩ := hP p₁ hp₁
  obtain ⟨ω₂, hω₂_pref, hω₂_mem⟩ := hP p₂ hp₂
  have hex : ∃ j < k₁, ω₁ j ≠ ω₂ j := by
    by_contra! hall
    apply hne
    funext ⟨j, hj⟩
    rw [← hω₁_pref ⟨j, hj⟩, ← hω₂_pref ⟨j, hj⟩, hall j hj]
  classical
  let k := Nat.find hex
  have hk : k < k₁ ∧ ω₁ k ≠ ω₂ k := Nat.find_spec hex
  have hk_min : ∀ j < k, ω₁ j = ω₂ j := fun j hj ↦
    not_not.1 fun hneq ↦ Nat.find_min hex hj ⟨hj.trans hk.1, hneq⟩
  have hgap := gap_cantorTime_of_first_diff hk_min hk.2
  have hpow : 1 / (512 : ℝ) ^ k₁ ≤ 1 / (512 : ℝ) ^ (k + 1) := by
    gcongr
    · norm_num
    · omega
  have habs : |cantorTime ω₁ - cantorTime ω₂| ≤ L :=
    abs_le.2 ⟨by linarith [hω₁_mem.1, hω₂_mem.2], by linarith [hω₁_mem.2, hω₂_mem.1]⟩
  linarith

private lemma card_val_prefixes_le_three {k₂ : ℕ} {y₀ L : ℝ} (hL : L ≤ 1 / (4 : ℝ) ^ k₂)
    (B : Finset (Fin k₂ → Fin 4))
    (hB : ∀ b ∈ B, ∃ ω : CantorCode,
      (∀ j : Fin k₂, (ω j.val).2 = b j) ∧ cantorVal ω ∈ Icc y₀ (y₀ + L)) :
    B.card ≤ 3 := by
  let n₀ : ℤ := ⌊(4 : ℝ) ^ k₂ * y₀⌋ - 1
  let I_int : Finset ℤ := {n₀, n₀ + 1, n₀ + 2}
  have hcard_I : I_int.card ≤ 3 :=
    (Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
  have hmaps : ∀ b ∈ B, ((valPrefixNat k₂ b : ℕ) : ℤ) ∈ I_int := fun b hb ↦ by
    obtain ⟨ω, hω_pref, hω_mem⟩ := hB b hb
    have hsplit := tsum_split_at (summable_cantorVal_term ω) k₂
    have hpref_sum : (∑ k ∈ Finset.range k₂, ((ω k).2.val : ℝ) / (4 : ℝ) ^ (k + 1)) =
        (valPrefixNat k₂ b : ℝ) / (4 : ℝ) ^ k₂ := by
      rw [valPrefixNat_cast_eq_sum, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hω_pref j]
    have htail0 : 0 ≤ ∑' j : ℕ, ((ω (k₂ + j)).2.val : ℝ) / (4 : ℝ) ^ (k₂ + j + 1) :=
      tsum_nonneg fun _ ↦ by positivity
    have htail_le := cantorVal_tail_le ω k₂
    have hval_eq : cantorVal ω = (valPrefixNat k₂ b : ℝ) / (4 : ℝ) ^ k₂ +
        ∑' j : ℕ, ((ω (k₂ + j)).2.val : ℝ) / (4 : ℝ) ^ (k₂ + j + 1) := by
      rw [← hpref_sum, ← hsplit]; rfl
    have h4pos : 0 < (4 : ℝ) ^ k₂ := by positivity
    have hlow : (4 : ℝ) ^ k₂ * y₀ - 1 ≤ (valPrefixNat k₂ b : ℝ) := by
      have h1 : y₀ - 1 / (4 : ℝ) ^ k₂ ≤ (valPrefixNat k₂ b : ℝ) / (4 : ℝ) ^ k₂ := by
        linarith [hω_mem.1, hval_eq, htail_le]
      have h2 := mul_le_mul_of_nonneg_left h1 h4pos.le
      have h3 : (4 : ℝ) ^ k₂ * ((valPrefixNat k₂ b : ℝ) / (4 : ℝ) ^ k₂) =
          (valPrefixNat k₂ b : ℝ) := mul_div_cancel₀ _ h4pos.ne'
      have h4 : (4 : ℝ) ^ k₂ * (y₀ - 1 / (4 : ℝ) ^ k₂) = (4 : ℝ) ^ k₂ * y₀ - 1 := by
        field_simp [h4pos.ne']
      linarith
    have hhigh : (valPrefixNat k₂ b : ℝ) ≤ (4 : ℝ) ^ k₂ * y₀ + 1 := by
      have h1 : (valPrefixNat k₂ b : ℝ) / (4 : ℝ) ^ k₂ ≤ y₀ + 1 / (4 : ℝ) ^ k₂ := by
        linarith [hω_mem.2, hval_eq, htail0, hL]
      have h2 := mul_le_mul_of_nonneg_left h1 h4pos.le
      have h3 : (4 : ℝ) ^ k₂ * ((valPrefixNat k₂ b : ℝ) / (4 : ℝ) ^ k₂) =
          (valPrefixNat k₂ b : ℝ) := mul_div_cancel₀ _ h4pos.ne'
      have h4 : (4 : ℝ) ^ k₂ * (y₀ + 1 / (4 : ℝ) ^ k₂) = (4 : ℝ) ^ k₂ * y₀ + 1 := by
        field_simp [h4pos.ne']
      linarith
    have hfl_le : (⌊(4 : ℝ) ^ k₂ * y₀⌋ : ℝ) ≤ (4 : ℝ) ^ k₂ * y₀ := Int.floor_le _
    have hlt_fl : (4 : ℝ) ^ k₂ * y₀ < (⌊(4 : ℝ) ^ k₂ * y₀⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    let m_int : ℤ := (valPrefixNat k₂ b : ℕ)
    have hm_gt : ((n₀ - 1 : ℤ) : ℝ) < (m_int : ℝ) := by
      dsimp [n₀, m_int]
      push_cast
      linarith
    have hm_lt : (m_int : ℝ) < ((n₀ + 3 : ℤ) : ℝ) := by
      dsimp [n₀, m_int]
      push_cast
      linarith
    have hm_ge : n₀ ≤ m_int := by
      have : n₀ - 1 < m_int := by exact_mod_cast hm_gt
      omega
    have hm_le : m_int ≤ n₀ + 2 := by
      have : m_int < n₀ + 3 := by exact_mod_cast hm_lt
      omega
    have hcases : m_int = n₀ ∨ m_int = n₀ + 1 ∨ m_int = n₀ + 2 := by omega
    simpa [I_int, m_int] using hcases
  have hinj : Set.InjOn (fun b : Fin k₂ → Fin 4 ↦ ((valPrefixNat k₂ b : ℕ) : ℤ)) B :=
    fun b₁ _ b₂ _ h ↦ valPrefixNat_inj k₂ (Int.ofNat.inj h)
  exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans hcard_I

private lemma map_cantorCodeMeasure_le_box {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {t₀ y₀ L : ℝ}
    (hL1 : L ≤ 1 / (512 : ℝ) ^ k₁) (hL2 : L ≤ 1 / (4 : ℝ) ^ k₂) :
    cantorCodeMeasure {ω : CantorCode |
        cantorTime ω ∈ Icc t₀ (t₀ + L) ∧ cantorVal ω ∈ Icc y₀ (y₀ + L)} ≤
      3 * ((64 : ℝ≥0∞)⁻¹) ^ k₁ * ((4 : ℝ≥0∞)⁻¹) ^ k₂ := by
  classical
  let P : Finset (Fin k₁ → Fin 64 × Fin 4) :=
    Finset.univ.filter fun p ↦ ∃ ω : CantorCode,
      (∀ j : Fin k₁, ω j.val = p j) ∧ cantorTime ω ∈ Icc t₀ (t₀ + L)
  let B : Finset (Fin k₂ → Fin 4) :=
    Finset.univ.filter fun b ↦ ∃ ω : CantorCode,
      (∀ j : Fin k₂, (ω j.val).2 = b j) ∧ cantorVal ω ∈ Icc y₀ (y₀ + L)
  let Q : Finset (Fin k₂ → Fin 64 × Fin 4) :=
    Finset.univ.filter fun q ↦
      (fun j : Fin k₁ ↦ q ⟨j.val, j.isLt.trans_le hk⟩) ∈ P ∧ (fun j : Fin k₂ ↦ (q j).2) ∈ B
  have hsub : {ω : CantorCode |
        cantorTime ω ∈ Icc t₀ (t₀ + L) ∧ cantorVal ω ∈ Icc y₀ (y₀ + L)} ⊆
      ⋃ q ∈ Q, {ω : CantorCode | ∀ j : Fin k₂, ω j.val = q j} := by
    intro ω ⟨ht, hv⟩
    let q : Fin k₂ → Fin 64 × Fin 4 := fun j ↦ ω j.val
    have hqP : (fun j : Fin k₁ ↦ q ⟨j.val, j.isLt.trans_le hk⟩) ∈ P :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨ω, fun _ ↦ rfl, ht⟩⟩
    have hqB : (fun j : Fin k₂ ↦ (q j).2) ∈ B :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨ω, fun _ ↦ rfl, hv⟩⟩
    have hqQ : q ∈ Q := Finset.mem_filter.2 ⟨Finset.mem_univ _, hqP, hqB⟩
    exact mem_iUnion₂.2 ⟨q, hqQ, fun _ ↦ rfl⟩
  let buildQ : (Fin k₁ → Fin 64 × Fin 4) × (Fin k₂ → Fin 4) × (Fin (k₂ - k₁) → Fin 64) →
      (Fin k₂ → Fin 64 × Fin 4) := fun ⟨p, b, a⟩ j ↦
    if hj : j.val < k₁ then p ⟨j.val, hj⟩
    else (a ⟨j.val - k₁, by omega⟩, b j)
  let S_prod : Finset ((Fin k₁ → Fin 64 × Fin 4) × (Fin k₂ → Fin 4) ×
      (Fin (k₂ - k₁) → Fin 64)) := P ×ˢ (B ×ˢ Finset.univ)
  have hQ_sub : Q ⊆ S_prod.image buildQ := by
    intro q hq
    obtain ⟨_, hqP, hqB⟩ := Finset.mem_filter.1 hq
    let p : Fin k₁ → Fin 64 × Fin 4 := fun j ↦ q ⟨j.val, j.isLt.trans_le hk⟩
    let b : Fin k₂ → Fin 4 := fun j ↦ (q j).2
    let a : Fin (k₂ - k₁) → Fin 64 := fun i ↦ (q ⟨k₁ + i.val, by omega⟩).1
    refine Finset.mem_image.2 ⟨⟨p, b, a⟩, ?_, ?_⟩
    · exact Finset.mem_product.2 ⟨hqP, Finset.mem_product.2 ⟨hqB, Finset.mem_univ _⟩⟩
    · funext ⟨j, hj⟩
      dsimp [buildQ, p, b, a]
      split_ifs with hj1
      · rfl
      · have hidx : (⟨k₁ + (j - k₁), by omega⟩ : Fin k₂) = ⟨j, hj⟩ :=
          Fin.ext (Nat.add_sub_of_le (not_lt.1 hj1))
        rw [hidx]
  have hcard_Q : Q.card ≤ 3 * 64 ^ (k₂ - k₁) := by
    have hP_le := card_time_prefixes_le_one hL1 P fun p hp ↦ (Finset.mem_filter.1 hp).2
    have hB_le := card_val_prefixes_le_three hL2 B fun b hb ↦ (Finset.mem_filter.1 hb).2
    calc Q.card ≤ (S_prod.image buildQ).card := Finset.card_le_card hQ_sub
      _ ≤ S_prod.card := Finset.card_image_le
      _ = P.card * (B.card * (Finset.univ : Finset (Fin (k₂ - k₁) → Fin 64)).card) := by
          rw [Finset.card_product, Finset.card_product]
      _ = P.card * (B.card * 64 ^ (k₂ - k₁)) := by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      _ ≤ 1 * (3 * 64 ^ (k₂ - k₁)) :=
          Nat.mul_le_mul hP_le (Nat.mul_le_mul_right _ hB_le)
      _ = 3 * 64 ^ (k₂ - k₁) := one_mul _
  calc cantorCodeMeasure {ω : CantorCode |
          cantorTime ω ∈ Icc t₀ (t₀ + L) ∧ cantorVal ω ∈ Icc y₀ (y₀ + L)}
      ≤ cantorCodeMeasure (⋃ q ∈ Q, {ω : CantorCode | ∀ j : Fin k₂, ω j.val = q j}) :=
        measure_mono hsub
    _ ≤ ∑ q ∈ Q, cantorCodeMeasure {ω : CantorCode | ∀ j : Fin k₂, ω j.val = q j} :=
        measure_biUnion_finset_le Q _
    _ = (Q.card : ℝ≥0∞) * ((256 : ℝ≥0∞)⁻¹) ^ k₂ := by
        simp_rw [cantorCodeMeasure_cylinder, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3 * (64 : ℝ≥0∞) ^ (k₂ - k₁)) * ((256 : ℝ≥0∞)⁻¹) ^ k₂ := by
        gcongr
        exact_mod_cast hcard_Q
    _ = 3 * ((64 : ℝ≥0∞)⁻¹) ^ k₁ * ((4 : ℝ≥0∞)⁻¹) ^ k₂ := by
        have h256 : ((256 : ℝ≥0∞)⁻¹) ^ k₂ = ((64 : ℝ≥0∞)⁻¹) ^ k₂ * ((4 : ℝ≥0∞)⁻¹) ^ k₂ := by
          rw [← mul_pow, ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
          norm_num
        have h64 : (64 : ℝ≥0∞) ^ (k₂ - k₁) * ((64 : ℝ≥0∞)⁻¹) ^ k₂ = ((64 : ℝ≥0∞)⁻¹) ^ k₁ := by
          have hk_eq : k₂ = (k₂ - k₁) + k₁ := (Nat.sub_add_cancel hk).symm
          nth_rw 2 [hk_eq]
          rw [pow_add, ← mul_assoc, ← mul_pow,
            ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow, one_mul]
        rw [h256]
        calc 3 * (64 : ℝ≥0∞) ^ (k₂ - k₁) * (((64 : ℝ≥0∞)⁻¹) ^ k₂ * ((4 : ℝ≥0∞)⁻¹) ^ k₂)
            = 3 * ((64 : ℝ≥0∞) ^ (k₂ - k₁) * ((64 : ℝ≥0∞)⁻¹) ^ k₂) * ((4 : ℝ≥0∞)⁻¹) ^ k₂ := by
              ring
          _ = 3 * ((64 : ℝ≥0∞)⁻¹) ^ k₁ * ((4 : ℝ≥0∞)⁻¹) ^ k₂ := by rw [h64]

private lemma frostman_bound_cantorGraphMap (U : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1))))
    (hU : Metric.ediam U ≤ ENNReal.ofReal (1 / 4)) :
    (cantorCodeMeasure.map cantorGraphMap) U ≤
      ((6000 : ℝ≥0) : ℝ≥0∞) * Metric.ediam U ^ ((5 : ℝ) / 3) := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simp
  have htop : Metric.ediam U ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hU
  let r : ℝ := Metric.diam U
  have hr_nonneg : 0 ≤ r := Metric.diam_nonneg
  have hr_le : r ≤ 1 / 4 := ENNReal.toReal_le_of_le_ofReal (by norm_num) hU
  let Box : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1))) :=
    {p | p.fst ∈ Icc (p₀.fst - r) (p₀.fst - r + 2 * r) ∧
      p.snd 0 ∈ Icc (p₀.snd 0 - r) (p₀.snd 0 - r + 2 * r)}
  have hBox_closed : IsClosed Box := by
    have hcont1 : Continuous (fun p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1)) ↦ p.fst) :=
      WithLp.continuous_fst 2 ℝ (EuclideanSpace ℝ (Fin 1))
    have hcont2 : Continuous (fun p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1)) ↦ p.snd 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
        (WithLp.continuous_snd 2 ℝ (EuclideanSpace ℝ (Fin 1)))
    exact (isClosed_Icc.preimage hcont1).inter (isClosed_Icc.preimage hcont2)
  have hU_sub : U ⊆ Box := fun p hp ↦ by
    have hd : dist p p₀ ≤ r := Metric.dist_le_diam_of_mem' htop hp hp₀
    rw [WithLp.prod_dist_eq_of_L2] at hd
    have hfst : |p.fst - p₀.fst| ≤ r := by
      have h1 : dist p.fst p₀.fst ≤ √(dist p.fst p₀.fst ^ 2 + dist p.snd p₀.snd ^ 2) :=
        (Real.sqrt_sq (@dist_nonneg ℝ _ p.fst p₀.fst)).symm.trans_le
          (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
      simpa [Real.dist_eq] using h1.trans hd
    have hsnd : |p.snd 0 - p₀.snd 0| ≤ r := by
      have h1 : |p.snd 0 - p₀.snd 0| ≤ dist p.snd p₀.snd := by
        simpa [Real.norm_eq_abs, dist_eq_norm] using PiLp.norm_apply_le (p.snd - p₀.snd) 0
      have h2 : dist p.snd p₀.snd ≤ √(dist p.fst p₀.fst ^ 2 + dist p.snd p₀.snd ^ 2) :=
        (Real.sqrt_sq (@dist_nonneg (EuclideanSpace ℝ (Fin 1)) _ p.snd p₀.snd)).symm.trans_le
          (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))
      exact (h1.trans h2).trans hd
    exact ⟨⟨by linarith [(abs_le.1 hfst).1], by linarith [(abs_le.1 hfst).2]⟩,
      ⟨by linarith [(abs_le.1 hsnd).1], by linarith [(abs_le.1 hsnd).2]⟩⟩
  have hpre_eq : cantorGraphMap ⁻¹' Box = {ω : CantorCode |
      cantorTime ω ∈ Icc (p₀.fst - r) (p₀.fst - r + 2 * r) ∧
        cantorVal ω ∈ Icc (p₀.snd 0 - r) (p₀.snd 0 - r + 2 * r)} := by
    ext ω
    simp only [Box, mem_preimage, mem_ofPred, cantorGraphMap]
    have hval : errataHolderDrift (cantorTime ω) 0 = cantorVal ω :=
      errataScalarDrift_cantorTime ω
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, hval ▸ h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hval.symm ▸ h2⟩⟩
  have hmeas_le : (cantorCodeMeasure.map cantorGraphMap) U ≤
      cantorCodeMeasure (cantorGraphMap ⁻¹' Box) :=
    (measure_mono hU_sub).trans_eq
      (Measure.map_apply continuous_cantorGraphMap.measurable hBox_closed.measurableSet)
  rcases eq_or_lt_of_le hr_nonneg with hr0 | hr_pos
  · have hr_zero : r = 0 := hr0.symm
    have h0 : ∀ m : ℕ, cantorCodeMeasure (cantorGraphMap ⁻¹' Box) ≤
        3 * ((256 : ℝ≥0∞)⁻¹) ^ m := fun m ↦ by
      rw [hpre_eq, hr_zero, mul_zero]
      have hm := map_cantorCodeMeasure_le_box (le_refl m) (t₀ := p₀.fst - 0)
        (y₀ := p₀.snd 0 - 0) (L := 0) (by positivity) (by positivity)
      refine hm.trans_eq ?_
      rw [mul_assoc, ← mul_pow, ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      norm_num
    have htend : Tendsto (fun m : ℕ ↦ 3 * ((256 : ℝ≥0∞)⁻¹) ^ m) atTop (𝓝 0) := by
      have hinv_lt : (256 : ℝ≥0∞)⁻¹ < 1 := by
        rw [ENNReal.inv_lt_one]; norm_num
      simpa [mul_zero] using ENNReal.Tendsto.const_mul
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hinv_lt) (Or.inr (by norm_num))
    have hbox0 : cantorCodeMeasure (cantorGraphMap ⁻¹' Box) = 0 :=
      nonpos_iff_eq_zero.1 (ge_of_tendsto htend (Filter.Eventually.of_forall h0))
    exact (hmeas_le.trans_eq hbox0).trans bot_le
  · have h2r_pos : 0 < 2 * r := by linarith
    have h2r_lt : 2 * r < 1 := by linarith
    obtain ⟨k₁, hk₁_low, hk₁_high⟩ :=
      exists_pow_le_and_lt_pow (r := (1 : ℝ) / 512) (x := 2 * r) (by norm_num) (by norm_num)
        h2r_pos h2r_lt
    obtain ⟨k₂, hk₂_low, hk₂_high⟩ :=
      exists_pow_le_and_lt_pow (r := (1 : ℝ) / 4) (x := 2 * r) (by norm_num) (by norm_num)
        h2r_pos h2r_lt
    have hk₁_le_k₂ : k₁ ≤ k₂ := by
      by_contra! hgt
      have hk_succ : k₂ + 1 ≤ k₁ := hgt
      have hpow1 : (1 / 512 : ℝ) ^ k₁ ≤ (1 / 512 : ℝ) ^ (k₂ + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hk_succ
      have hpow2 : (1 / 512 : ℝ) ^ (k₂ + 1) < (1 / 4 : ℝ) ^ (k₂ + 1) :=
        pow_lt_pow_left₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero k₂)
      linarith
    have hL1 : 2 * r ≤ 1 / (512 : ℝ) ^ k₁ := by
      simpa [one_div_pow] using hk₁_high.le
    have hL2 : 2 * r ≤ 1 / (4 : ℝ) ^ k₂ := by
      simpa [one_div_pow] using hk₂_high.le
    have hbox_le := map_cantorCodeMeasure_le_box hk₁_le_k₂ (t₀ := p₀.fst - r)
      (y₀ := p₀.snd 0 - r) hL1 hL2
    rw [← hpre_eq] at hbox_le
    have hreal_bound : 3 * ((64 : ℝ)⁻¹) ^ k₁ * ((4 : ℝ)⁻¹) ^ k₂ ≤ 6000 * r ^ ((5 : ℝ) / 3) := by
      have h64 : ((64 : ℝ)⁻¹) ^ k₁ ≤ (1024 : ℝ) ^ ((2 : ℝ) / 3) * r ^ ((2 : ℝ) / 3) := by
        have h64_eq : ((64 : ℝ)⁻¹) ^ k₁ = (((512 : ℝ)⁻¹) ^ k₁) ^ ((2 : ℝ) / 3) := by
          have h512 : (512 : ℝ)⁻¹ = (2 : ℝ)⁻¹ ^ (9 : ℕ) := by norm_num
          have h64' : (64 : ℝ)⁻¹ = (2 : ℝ)⁻¹ ^ (6 : ℕ) := by norm_num
          rw [h512, h64', ← pow_mul, ← pow_mul, ← Real.rpow_natCast ((2 : ℝ)⁻¹) (9 * k₁),
            ← Real.rpow_mul (by norm_num),
            show ((9 * k₁ : ℕ) : ℝ) * ((2 : ℝ) / 3) = ((6 * k₁ : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_natCast]
        have h512_le : ((512 : ℝ)⁻¹) ^ k₁ ≤ 1024 * r := by
          have h1 : (1 / 512 : ℝ) ^ (k₁ + 1) = ((512 : ℝ)⁻¹) ^ k₁ / 512 := by
            rw [pow_succ, one_div]; ring
          linarith [hk₁_low, h1]
        rw [h64_eq, ← Real.mul_rpow (by norm_num) hr_pos.le]
        exact Real.rpow_le_rpow (by positivity) h512_le (by norm_num)
      have h4 : ((4 : ℝ)⁻¹) ^ k₂ ≤ 8 * r := by
        have h1 : (1 / 4 : ℝ) ^ (k₂ + 1) = ((4 : ℝ)⁻¹) ^ k₂ / 4 := by
          rw [pow_succ, one_div]; ring
        linarith [hk₂_low, h1]
      have h1024 : (1024 : ℝ) ^ ((2 : ℝ) / 3) ≤ 250 := by
        have hcube : ((1024 : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) ≤ (250 : ℝ) ^ (3 : ℕ) := by
          rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by norm_num),
            show ((2 : ℝ) / 3) * (3 : ℕ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
          norm_num
        by_contra! hgt
        have := pow_lt_pow_left₀ hgt (by positivity) (by norm_num : 3 ≠ 0)
        linarith
      have hr_prod : r ^ ((2 : ℝ) / 3) * r = r ^ ((5 : ℝ) / 3) := by
        nth_rw 2 [← Real.rpow_one r]
        rw [← Real.rpow_add hr_pos]
        norm_num
      calc 3 * ((64 : ℝ)⁻¹) ^ k₁ * ((4 : ℝ)⁻¹) ^ k₂
          ≤ 3 * (250 * r ^ ((2 : ℝ) / 3)) * (8 * r) := by
            have h64_250 : ((64 : ℝ)⁻¹) ^ k₁ ≤ 250 * r ^ ((2 : ℝ) / 3) :=
              h64.trans (mul_le_mul_of_nonneg_right h1024 (by positivity))
            have hstep1 : 3 * ((64 : ℝ)⁻¹) ^ k₁ ≤ 3 * (250 * r ^ ((2 : ℝ) / 3)) := by linarith
            exact mul_le_mul hstep1 h4 (by positivity) (by positivity)
        _ = 6000 * (r ^ ((2 : ℝ) / 3) * r) := by ring
        _ = 6000 * r ^ ((5 : ℝ) / 3) := by rw [hr_prod]
    have henn_eq : 3 * ((64 : ℝ≥0∞)⁻¹) ^ k₁ * ((4 : ℝ≥0∞)⁻¹) ^ k₂ =
        ENNReal.ofReal (3 * ((64 : ℝ)⁻¹) ^ k₁ * ((4 : ℝ)⁻¹) ^ k₂) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_ofNat, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_pow (by norm_num),
        ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num),
        ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
    have hrhs_eq : ENNReal.ofReal (6000 * r ^ ((5 : ℝ) / 3)) =
        ((6000 : ℝ≥0) : ℝ≥0∞) * Metric.ediam U ^ ((5 : ℝ) / 3) := by
      rw [ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_rpow_of_pos hr_pos]
      dsimp [r]
      rw [Metric.diam, ENNReal.ofReal_toReal htop]
      congr 1
      norm_num
    exact hmeas_le.trans (hbox_le.trans ((henn_eq.trans_le
      (ENNReal.ofReal_le_ofReal hreal_bound)).trans_eq hrhs_eq))

/-- Mass-distribution lower bound showing that the graph of the `(2 / 9)`-Hölder drift
`errataHolderDrift` over `Icc 0 1` has Hausdorff dimension at least `5 / 3`. -/
theorem five_thirds_le_dimH_graphOn_errataHolderDrift :
    ENNReal.ofReal ((5 : ℝ) / 3) ≤ dimH (graphOn errataHolderDrift (Icc 0 1)) ∧
      (5 : ℝ) / 3 ≤ (dimH (graphOn errataHolderDrift (Icc 0 1))).toReal := by
  let μ := cantorCodeMeasure.map cantorGraphMap
  have hμ_ne : μ (graphOn errataHolderDrift (Icc 0 1)) ≠ 0 := by
    have huniv : univ ⊆ cantorGraphMap ⁻¹' graphOn errataHolderDrift (Icc 0 1) :=
      fun ω _ ↦ cantorGraphMap_mem_graphOn ω
    have h1 : (1 : ℝ≥0∞) ≤ μ (graphOn errataHolderDrift (Icc 0 1)) := by
      have hcompact : IsCompact (graphOn errataHolderDrift (Icc 0 1)) :=
        isCompact_graphOn_of_continuousOn isCompact_Icc continuous_errataHolderDrift.continuousOn
      rw [Measure.map_apply continuous_cantorGraphMap.measurable hcompact.isClosed.measurableSet]
      calc (1 : ℝ≥0∞) = cantorCodeMeasure univ := measure_univ.symm
        _ ≤ cantorCodeMeasure (cantorGraphMap ⁻¹' graphOn errataHolderDrift (Icc 0 1)) :=
            measure_mono huniv
    exact (zero_lt_one.trans_le h1).ne'
  have hdim : ENNReal.ofReal ((5 : ℝ) / 3) ≤ dimH (graphOn errataHolderDrift (Icc 0 1)) :=
    le_dimH_of_forall_ediam_le (by norm_num) μ hμ_ne (C := 6000) (by norm_num)
      (ε := ENNReal.ofReal (1 / 4)) (ENNReal.ofReal_pos.2 (by norm_num))
      frostman_bound_cantorGraphMap
  refine ⟨hdim, ?_⟩
  have h := ENNReal.toReal_mono (dimH_lt_top_spacetime 1 _).ne hdim
  rwa [ENNReal.toReal_ofReal (by norm_num)] at h

/-! ### Parabolic Hausdorff Dimension Lower Bounds and Errata Refutations -/

/-- At `α = 1 / 3` and `d = 1`, the `(2 / 9)`-Hölder drift `errataHolderDrift` on `Icc 0 1`
satisfies `3 ≤ (parabolicHausdorffDim 1 (1 / 3) (graphOn errataHolderDrift (Icc 0 1))).toReal`. -/
theorem three_le_parabolicHausdorffDim_inv_three_errataHolderDrift :
    (3 : ℝ) ≤ (parabolicHausdorffDim 1 (1 / 3) (graphOn errataHolderDrift (Icc 0 1))).toReal := by
  have hdim := five_thirds_le_dimH_graphOn_errataHolderDrift.2
  have hbound := (general_upper_bound_hausdorff_le_one (d := 1) (α := 1 / 3) (by norm_num)
    (by norm_num) (graphOn errataHolderDrift (Icc 0 1))).1.trans (min_le_right _ _)
  linarith

/-- At `α = 2` and `d = 1`, the `(2 / 9)`-Hölder drift `errataHolderDrift` on `Icc 0 1` satisfies
`7 / 3 ≤ (parabolicHausdorffDim 1 2 (graphOn errataHolderDrift (Icc 0 1))).toReal`. -/
theorem seven_thirds_le_parabolicHausdorffDim_two_errataHolderDrift :
    (7 : ℝ) / 3 ≤ (parabolicHausdorffDim 1 2 (graphOn errataHolderDrift (Icc 0 1))).toReal := by
  have hdim := five_thirds_le_dimH_graphOn_errataHolderDrift.2
  have hbound := (general_upper_bound_hausdorff_one_le (d := 1) (α := 2) (by norm_num)
    (graphOn errataHolderDrift (Icc 0 1))).1.trans (min_le_right _ _)
  linarith

/-- Counterexample at `d = 1`, `α = 1 / 3 ∈ (0, 1]`, `β = 2 / 9 ∈ (0, 1]`, `T = Icc 0 1`:
`errataHolderDrift` is Borel measurable and `(2 / 9)`-Hölder on the Borel set `Icc 0 1 ⊆ Ici 0`,
yet `(parabolicHausdorffDim 1 (1 / 3) (graphOn errataHolderDrift (Icc 0 1))).toReal ≥ 3 > 1 + 1`,
simultaneously refuting the `d + 1` cap in `eq:estimates_1`, `eq:estimates_3`, and Regime (i) of
`thm:ph_Upper_bounds`. -/
theorem errata_refute_cap_inv_three_errataHolderDrift :
    MeasurableSet (Icc (0 : ℝ) 1) ∧ Icc (0 : ℝ) 1 ⊆ Ici 0 ∧ Measurable errataHolderDrift ∧
      HolderOnWith 4 (2 / 9 : ℝ≥0) errataHolderDrift (Icc 0 1) ∧
      (1 : ℝ) + 1 <
        (parabolicHausdorffDim 1 (1 / 3) (graphOn errataHolderDrift (Icc 0 1))).toReal :=
  ⟨measurableSet_Icc, fun _ ht ↦ ht.1, measurable_errataHolderDrift,
    holderWith_errataHolderDrift.holderOnWith (Icc 0 1),
    by linarith [three_le_parabolicHausdorffDim_inv_three_errataHolderDrift]⟩

/-- Counterexample at `d = 1`, `α = 2 ∈ [1, 9 / 2]`, `β = 2 / 9 ∈ (0, 1]`, `T = Icc 0 1`:
`errataHolderDrift` satisfies `HolderOnWith 4 (2 / 9) errataHolderDrift (Icc 0 1)` with
`1 ≤ 2 ≤ 1 / (2 / 9 : ℝ)`, yet
`(parabolicHausdorffDim 1 2 (graphOn errataHolderDrift (Icc 0 1))).toReal ≥ 7 / 3 > 1 + 1`,
simultaneously refuting the `d + 1` cap in `eq:estimates_1` (`α ≥ 1`) and Regime (ii) of
`thm:ph_Upper_bounds`. -/
theorem errata_refute_cap_two_errataHolderDrift :
    HolderOnWith 4 (2 / 9 : ℝ≥0) errataHolderDrift (Icc 0 1) ∧
      (1 : ℝ) + 1 < (parabolicHausdorffDim 1 2 (graphOn errataHolderDrift (Icc 0 1))).toReal :=
  ⟨holderWith_errataHolderDrift.holderOnWith (Icc 0 1),
    by linarith [seven_thirds_le_parabolicHausdorffDim_two_errataHolderDrift]⟩

end Papers.arxiv_2312_13800
