module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meera Pai, Nikhil Karamchandani,
   Jayakrishnan Nair, "Fixed confidence community mode estimation", arXiv:2309.12687v1,
   https://arxiv.org/abs/2309.12687. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12687.Model

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Common Lower-Bound Inequalities and Filtration Helpers

This module proves the binary KL monotonicity bound (`binaryKLDiv_ge_of_le_ge`), the sharp
Pinsker/Kaufmann–Cappé–Garivier lower bound `log (1 / (2.4 * δ)) ≤ binaryKLDiv δ (1 - δ)`
(`binaryKLDiv_ge_log_one_div_24`), canonical prefix-filtration invariance lemmas, and shared
rate/probability utilities for ordered partitions.

## Main declarations

- `binaryKLDiv_ge_of_le_ge`: monotonicity lower bound for `binaryKLDiv`.
- `binaryKLDiv_ge_log_one_div_24`: sharp `log (1 / (2.4 * δ)) ≤ binaryKLDiv δ (1 - δ)` bound.
- `prefixFiltration_le_comap_prefix`, `eq_mem_iff_of_measurableSet_prefixFiltration`: prefix
  measurability characterization for canonical coordinate filtrations.
- `ae_measure_singleton_ne_zero`, `ac_of_singleton_zero_imp`: countable-space measure helpers.
- `ordered_top_two_probs`, `gStar_eq_sum_log`: positivity/ordering and log-sum form of `gStar`.

## Source correspondence

Supports `lemma:lb_indentity-less`, `lemma:lb_identitybased`, and `lemma:comparison_of_LB` from
`arXiv:2309.12687` (`revised_identityless.tex`, `revised_identity.tex`, and
`revised_appendix_identitybased.tex`, `arXiv:2309.12687v1`).

## Formalization notes

None.
-/

@[expose] public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2309_12687

/-! ### Binary KL monotonicity and log(1 / (2.4 δ)) bound -/

section BinaryKLBounds

private lemma binaryKLDiv_one_sub_le_of_le {δ q : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hq0 : 0 < q) (hq1 : q ≤ δ) :
    binaryKLDiv δ (1 - δ) ≤ binaryKLDiv (1 - δ) q := by
  have h1δ : 0 < 1 - δ := by linarith
  have h1q : 0 < 1 - q := by linarith
  have hqδ_pos : 0 < q / δ := div_pos hq0 hδ0
  have h1qδ_pos : 0 < (1 - q) / (1 - δ) := div_pos h1q h1δ
  have hdiff : binaryKLDiv (1 - δ) q - binaryKLDiv (1 - δ) δ =
      -((1 - δ) * Real.log (q / δ) + δ * Real.log ((1 - q) / (1 - δ))) := by
    rw [binaryKLDiv_def, binaryKLDiv_def]
    simp only [sub_sub_cancel]
    have hlog1 : Real.log ((1 - δ) / q) - Real.log ((1 - δ) / δ) = -Real.log (q / δ) := by
      rw [Real.log_div h1δ.ne' hq0.ne', Real.log_div h1δ.ne' hδ0.ne',
        Real.log_div hq0.ne' hδ0.ne']
      ring
    have hlog2 : Real.log (δ / (1 - q)) - Real.log (δ / (1 - δ)) =
        -Real.log ((1 - q) / (1 - δ)) := by
      rw [Real.log_div hδ0.ne' h1q.ne', Real.log_div hδ0.ne' h1δ.ne',
        Real.log_div h1q.ne' h1δ.ne']
      ring
    linear_combination (1 - δ) * hlog1 + δ * hlog2
  have hlog_bd : (1 - δ) * Real.log (q / δ) + δ * Real.log ((1 - q) / (1 - δ)) ≤ 0 := by
    calc (1 - δ) * Real.log (q / δ) + δ * Real.log ((1 - q) / (1 - δ))
        ≤ (1 - δ) * (q / δ - 1) + δ * ((1 - q) / (1 - δ) - 1) :=
          add_le_add (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hqδ_pos) h1δ.le)
            (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h1qδ_pos) hδ0.le)
      _ = (q - δ) * (1 - 2 * δ) / (δ * (1 - δ)) := by
          field_simp [hδ0.ne', h1δ.ne']; ring
      _ ≤ 0 := div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hq1) (by linarith))
          (mul_pos hδ0 h1δ).le
  have hswap : binaryKLDiv δ (1 - δ) = binaryKLDiv (1 - δ) δ := by
    simpa [sub_sub_cancel] using (binaryKLDiv_one_sub δ (1 - δ)).symm
  linarith

/-- Monotonicity lower bound for `binaryKLDiv`: if `0 < δ < 1 / 2`, `1 - δ ≤ p ≤ 1`, and
`0 < q ≤ δ`, then `binaryKLDiv δ (1 - δ) ≤ binaryKLDiv p q`. -/
theorem binaryKLDiv_ge_of_le_ge {δ p q : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hp0 : 1 - δ ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q ≤ δ) :
    binaryKLDiv δ (1 - δ) ≤ binaryKLDiv p q := by
  have hp₀_mem : 1 - δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hq_mem : q ∈ Set.Ioo (0 : ℝ) 1 := ⟨hq0, by linarith⟩
  have hp_pos : 0 < p := by linarith
  have hp_mem : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp_pos.le, hp1⟩
  have h1δ : 0 < 1 - δ := hp₀_mem.1
  have h1q : 0 < 1 - q := sub_pos.mpr hq_mem.2
  have hdecomp : binaryKLDiv p q - binaryKLDiv (1 - δ) q - binaryKLDiv p (1 - δ) =
      (p - (1 - δ)) * Real.log ((1 - δ) * (1 - q) / (q * δ)) := by
    rw [binaryKLDiv_def, binaryKLDiv_def, binaryKLDiv_def]
    simp only [sub_sub_cancel]
    have hlogA : p * Real.log (p / q) - p * Real.log (p / (1 - δ)) =
        p * Real.log ((1 - δ) / q) := by
      rw [Real.log_div hp_pos.ne' hq0.ne', Real.log_div hp_pos.ne' h1δ.ne',
        Real.log_div h1δ.ne' hq0.ne']
      ring
    have hlogB : (1 - p) * Real.log ((1 - p) / (1 - q)) -
        (1 - p) * Real.log ((1 - p) / δ) =
        (1 - p) * Real.log (δ / (1 - q)) := by
      by_cases hpeq : p = 1
      · simp [hpeq]
      · have h1p_ne : 1 - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hpeq)
        rw [Real.log_div h1p_ne h1q.ne', Real.log_div h1p_ne hδ0.ne',
          Real.log_div hδ0.ne' h1q.ne']
        ring
    have hlogC : Real.log ((1 - δ) * (1 - q) / (q * δ)) =
        Real.log ((1 - δ) / q) - Real.log (δ / (1 - q)) := by
      rw [Real.log_div (mul_pos h1δ h1q).ne' (mul_pos hq0 hδ0).ne',
        Real.log_mul h1δ.ne' h1q.ne', Real.log_mul hq0.ne' hδ0.ne',
        Real.log_div h1δ.ne' hq0.ne', Real.log_div hδ0.ne' h1q.ne']
      ring
    linear_combination hlogA + hlogB - (p - (1 - δ)) * hlogC
  have hnonneg1 : 0 ≤ binaryKLDiv p (1 - δ) := binaryKLDiv_nonneg hp_mem hp₀_mem
  have hratio_ge : 1 ≤ (1 - δ) * (1 - q) / (q * δ) := by
    rw [one_le_div (mul_pos hq0 hδ0)]
    have h1 : q ≤ 1 - δ := by linarith
    have h2 : δ ≤ 1 - q := by linarith
    nlinarith
  have hnonneg2 : 0 ≤ (p - (1 - δ)) * Real.log ((1 - δ) * (1 - q) / (q * δ)) :=
    mul_nonneg (sub_nonneg.mpr hp0) (Real.log_nonneg hratio_ge)
  have hstep1 := binaryKLDiv_one_sub_le_of_le hδ0 hδ1 hq0 hq1
  linarith

private lemma kl_tangent_at_endpoints :
    0 ≤ Real.log (1 - (161 / 500 : ℝ)) + Real.log (12 / 5) - (161 / 500) / (1 - 161 / 500) ∧
      0 ≤ Real.log (1 - (161 / 500 : ℝ)) + 5 * Real.log (161 / 500) + 6 * Real.log (12 / 5) +
        6 * ((5 / 12 - 161 / 500) / (1 - 161 / 500)) := by
  let c : ℝ := 161 / 500
  have hc0 : (0 : ℝ) < c := by norm_num [c]
  have h1c : (0 : ℝ) < 1 - c := by norm_num [c]
  refine ⟨?_, ?_⟩
  · have hsum_exp : Real.exp (161 / 339 : ℝ) ≤ 1017 / 625 := by
      have hb := Real.exp_bound' (x := (161 / 339 : ℝ)) (by norm_num) (by norm_num)
        (n := 3) (by norm_num)
      have hnum : (∑ m ∈ Finset.range 3, (161 / 339 : ℝ) ^ m / m.factorial) +
          (161 / 339 : ℝ) ^ 3 * (3 + 1) / (Nat.factorial 3 * 3) ≤ 1017 / 625 := by
        norm_num [Finset.sum_range_succ, Nat.factorial]
      exact hb.trans hnum
    have hlog_ge : (161 / 339 : ℝ) ≤ Real.log (1017 / 625) :=
      (Real.le_log_iff_exp_le (by norm_num)).mpr hsum_exp
    have hprod : (1017 / 625 : ℝ) = (1 - c) * (12 / 5) := by norm_num [c]
    have hratio : c / (1 - c) = 161 / 339 := by norm_num [c]
    rw [hprod, Real.log_mul h1c.ne' (by norm_num)] at hlog_ge
    change 0 ≤ Real.log (1 - c) + Real.log (12 / 5) - c / (1 - c)
    linarith
  · have hsum_le := Real.sum_le_exp_of_nonneg (x := (284 / 339 : ℝ)) (by norm_num) 4
    have hnum : ((1 - c) * c ^ 5 * (12 / 5 : ℝ) ^ 6)⁻¹ ≤
        ∑ i ∈ Finset.range 4, (284 / 339 : ℝ) ^ i / i.factorial := by
      norm_num [c, Finset.sum_range_succ, Nat.factorial]
    have hexp_ge : ((1 - c) * c ^ 5 * (12 / 5 : ℝ) ^ 6)⁻¹ ≤ Real.exp (284 / 339) :=
      hnum.trans hsum_le
    have hpos_prod : 0 < (1 - c) * c ^ 5 * (12 / 5 : ℝ) ^ 6 := by positivity
    have hexp_neg : Real.exp (-(284 / 339 : ℝ)) ≤ (1 - c) * c ^ 5 * (12 / 5 : ℝ) ^ 6 := by
      rw [Real.exp_neg, ← inv_inv ((1 - c) * c ^ 5 * (12 / 5 : ℝ) ^ 6)]
      exact inv_anti₀ (inv_pos.mpr hpos_prod) hexp_ge
    have hlog_ge : -(284 / 339 : ℝ) ≤ Real.log ((1 - c) * c ^ 5 * (12 / 5 : ℝ) ^ 6) :=
      (Real.le_log_iff_exp_le hpos_prod).mpr hexp_neg
    have hlog_split : Real.log ((1 - c) * c ^ 5 * (12 / 5 : ℝ) ^ 6) =
        Real.log (1 - c) + 5 * Real.log c + 6 * Real.log (12 / 5) := by
      rw [Real.log_mul (mul_pos h1c (pow_pos hc0 5)).ne' (by norm_num),
        Real.log_mul h1c.ne' (pow_pos hc0 5).ne', Real.log_pow, Real.log_pow]
      ring
    have hconst : 6 * ((5 / 12 - c) / (1 - c)) = 284 / 339 := by norm_num [c]
    change 0 ≤ Real.log (1 - c) + 5 * Real.log c + 6 * Real.log (12 / 5) +
      6 * ((5 / 12 - c) / (1 - c))
    linarith

/-- Sharp Pinsker/Kaufmann–Cappé–Garivier lower bound:
`Real.log (1 / (2.4 * δ)) ≤ binaryKLDiv δ (1 - δ)` for all `δ ∈ Set.Ioo 0 1`. -/
theorem binaryKLDiv_ge_log_one_div_24 {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    Real.log (1 / (2.4 * δ)) ≤ binaryKLDiv δ (1 - δ) := by
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ.2
  by_cases hbig : 5 / 12 ≤ δ
  · have hle_one : 1 / (2.4 * δ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    exact (Real.log_nonpos (by positivity) hle_one).trans
      (binaryKLDiv_nonneg ⟨hδ.1.le, hδ.2.le⟩ ⟨h1δ, by linarith⟩)
  · push Not at hbig
    let f : ℝ → ℝ := fun x ↦ (1 - 2 * x) * Real.log (1 - x) + 2 * x * Real.log x +
      Real.log (12 / 5)
    let f' : ℝ → ℝ := fun x ↦ 2 * Real.log x - 2 * Real.log (1 - x) + 1 / (1 - x)
    have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (f' x) x := fun x hx ↦ by
      have h1x : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
      have hx0 : x ≠ 0 := hx.1.ne'
      have d1 : HasDerivAt (fun t : ℝ ↦ 1 - 2 * t) (-2) x :=
        ((hasDerivAt_const_mul (2 : ℝ)).const_sub (1 : ℝ))
      have d2 : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) ((-1) / (1 - x)) x := by
        convert (Real.hasDerivAt_log h1x).comp_const_sub 1 x using 1
        field_simp [h1x]
      have d3 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := hasDerivAt_const_mul 2
      have d4 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0
      have d12 : HasDerivAt (fun t : ℝ ↦ (1 - 2 * t) * Real.log (1 - t))
          (-2 * Real.log (1 - x) + (1 - 2 * x) * ((-1) / (1 - x))) x :=
        d1.mul d2
      have d34 : HasDerivAt (fun t : ℝ ↦ 2 * t * Real.log t) (2 * Real.log x + 2 * x * x⁻¹) x :=
        d3.mul d4
      have dsum := (d12.add d34).add (hasDerivAt_const x (Real.log (12 / 5)))
      convert dsum using 1
      dsimp only [f']
      field_simp [h1x, hx0]
      ring
    have hmono : ∀ {u v : ℝ}, u ∈ Set.Ioo 0 1 → v ∈ Set.Ioo 0 1 → u ≤ v → f' u ≤ f' v :=
      fun {u v} hu hv huv ↦ by
        dsimp only [f']
        have hlog1 : 2 * Real.log u ≤ 2 * Real.log v :=
          mul_le_mul_of_nonneg_left (Real.log_le_log hu.1 huv) zero_le_two
        have hlog2 : -2 * Real.log (1 - u) ≤ -2 * Real.log (1 - v) := by
          have := Real.log_le_log (sub_pos.mpr hv.2) (sub_le_sub_left huv 1)
          linarith
        have hinv : 1 / (1 - u) ≤ 1 / (1 - v) :=
          one_div_le_one_div_of_le (sub_pos.mpr hv.2) (sub_le_sub_left huv 1)
        linarith
    let c : ℝ := 161 / 500
    have hc_mem : c ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [c], by norm_num [c]⟩
    have htan_le : f c + f' c * (δ - c) ≤ f δ := by
      rcases lt_trichotomy δ c with hlt | rfl | hgt
      · have hcont : ContinuousOn f (Set.Icc δ c) := fun x hx ↦
          (hderiv x ⟨hδ.1.trans_le hx.1, hx.2.trans_lt hc_mem.2⟩).continuousAt.continuousWithinAt
        have hdiff : ∀ x ∈ Set.Ioo δ c, HasDerivAt f (f' x) x := fun x hx ↦
          hderiv x ⟨hδ.1.trans hx.1, hx.2.trans hc_mem.2⟩
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont hdiff
        have hξ_mem : ξ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hδ.1.trans hξ.1, hξ.2.trans hc_mem.2⟩
        have hle := hmono hξ_mem hc_mem hξ.2.le
        rw [hslope, div_le_iff₀ (sub_pos.mpr hlt)] at hle
        linarith
      · linarith
      · have hcont : ContinuousOn f (Set.Icc c δ) := fun x hx ↦
          (hderiv x ⟨hc_mem.1.trans_le hx.1, hx.2.trans_lt hδ.2⟩).continuousAt.continuousWithinAt
        have hdiff : ∀ x ∈ Set.Ioo c δ, HasDerivAt f (f' x) x := fun x hx ↦
          hderiv x ⟨hc_mem.1.trans hx.1, hx.2.trans hδ.2⟩
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' hgt hcont hdiff
        have hξ_mem : ξ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hc_mem.1.trans hξ.1, hξ.2.trans hδ.2⟩
        have hle := hmono hc_mem hξ_mem hξ.1.le
        rw [hslope, le_div_iff₀ (sub_pos.mpr hgt)] at hle
        linarith
    obtain ⟨hend0, hend1⟩ := kl_tangent_at_endpoints
    have htan0 : 0 ≤ f c + f' c * (0 - c) := by
      have hsim : f c + f' c * (0 - c) =
          Real.log (1 - (161 / 500 : ℝ)) + Real.log (12 / 5) -
            (161 / 500) / (1 - 161 / 500) := by
        dsimp only [f, f', c]; ring
      rw [hsim]
      exact hend0
    have htan1 : 0 ≤ f c + f' c * (5 / 12 - c) := by
      have hsim : 6 * (f c + f' c * (5 / 12 - c)) =
          Real.log (1 - (161 / 500 : ℝ)) + 5 * Real.log (161 / 500) +
            6 * Real.log (12 / 5) + 6 * ((5 / 12 - 161 / 500) / (1 - 161 / 500)) := by
        dsimp only [f, f', c]; ring
      have h6 : 0 ≤ 6 * (f c + f' c * (5 / 12 - c)) := hsim.symm ▸ hend1
      linarith
    have htan_nonneg : 0 ≤ f c + f' c * (δ - c) := by
      have hcomb : f c + f' c * (δ - c) =
          (1 - 12 / 5 * δ) * (f c + f' c * (0 - c)) +
            (12 / 5 * δ) * (f c + f' c * (5 / 12 - c)) := by ring
      rw [hcomb]
      exact add_nonneg (mul_nonneg (by linarith) htan0) (mul_nonneg (by linarith [hδ.1]) htan1)
    have hf_eq : f δ = binaryKLDiv δ (1 - δ) - Real.log (1 / (2.4 * δ)) := by
      dsimp only [f]
      rw [binaryKLDiv_def, sub_sub_cancel, Real.log_div hδ.1.ne' h1δ.ne',
        Real.log_div h1δ.ne' hδ.1.ne', show (2.4 : ℝ) = 12 / 5 by norm_num,
        one_div, Real.log_inv, Real.log_mul (by norm_num) hδ.1.ne']
      ring
    linarith [htan_nonneg.trans htan_le]

end BinaryKLBounds

/-! ### Prefix-measurability invariance and countable-measure helpers -/

section Helpers

/-- The coordinate `prefixFiltration` at time `t` is contained in the comap of the `Fin t` prefix
projection. -/
theorem prefixFiltration_le_comap_prefix {𝓧 : Type*} [MeasurableSpace 𝓧] (t : ℕ) :
    ProbabilityTheory.prefixFiltration (fun k (ω : ℕ → 𝓧) ↦ ω k) measurable_pi_apply t ≤
      MeasurableSpace.comap (fun ω (s : Fin t) ↦ ω s.1) inferInstance := by
  rw [ProbabilityTheory.prefixFiltration_def]
  refine iSup₂_le fun k hk ↦ ?_
  have hcomp : (fun ω : ℕ → 𝓧 ↦ ω k) =
      (fun w : Fin t → 𝓧 ↦ w ⟨k, hk⟩) ∘ (fun ω (s : Fin t) ↦ ω s.1) := rfl
  rw [hcomp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le

/-- Membership in a `prefixFiltration`-measurable event depends only on the length-`t` prefix. -/
theorem eq_mem_iff_of_measurableSet_prefixFiltration {𝓧 : Type*} [MeasurableSpace 𝓧]
    {t : ℕ} {A : Set (ℕ → 𝓧)}
    (hA : MeasurableSet[ProbabilityTheory.prefixFiltration
      (fun k (ω : ℕ → 𝓧) ↦ ω k) measurable_pi_apply t] A)
    {ω₁ ω₂ : ℕ → 𝓧} (hpre : (fun s : Fin t ↦ ω₁ s.1) = fun s : Fin t ↦ ω₂ s.1) :
    ω₁ ∈ A ↔ ω₂ ∈ A := by
  obtain ⟨S, -, rfl⟩ := prefixFiltration_le_comap_prefix t A hA
  simp only [Set.mem_preimage, hpre]

/-- Almost every point under a measure on a countable measurable space has nonzero
singleton mass. -/
theorem ae_measure_singleton_ne_zero {α : Type*} [Countable α] [MeasurableSpace α]
    (μ : Measure α) : ∀ᵐ x ∂μ, μ {x} ≠ 0 := by
  rw [ae_iff]
  have hset : {a : α | ¬μ {a} ≠ 0} = ⋃ x : {x : α // μ {x} = 0}, {(x : α)} := by
    ext x; simp
  rw [hset]
  exact measure_iUnion_null fun x ↦ x.2

/-- On a countable measurable space, singleton null-set preservation implies absolute continuity. -/
theorem ac_of_singleton_zero_imp {α : Type*} [Countable α] [MeasurableSpace α]
    {μ ν : Measure α} (h : ∀ x : α, ν {x} = 0 → μ {x} = 0) : μ ≪ ν := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
  have hs_eq : s = ⋃ x : s, {(x : α)} := by ext x; simp
  rw [hs_eq]
  exact measure_iUnion_null fun x ↦ h x.1 (measure_mono_null (Set.singleton_subset_iff.mpr x.2) hs)

/-- Positivity and strict ordering `p₁ < p₀` for the top two community probabilities of an ordered
partition. -/
theorem ordered_top_two_probs {K : ℕ} (hK : 2 ≤ K) {d : CommunityPartition K} (hd : IsOrdered d) :
    0 < d.prob ⟨0, by omega⟩ ∧ 0 < d.prob ⟨1, by omega⟩ ∧
      d.prob ⟨1, by omega⟩ < d.prob ⟨0, by omega⟩ := by
  have : NeZero K := ⟨by omega⟩
  refine ⟨d.prob_pos _, d.prob_pos _, ?_⟩
  have hmode : d.mode = ⟨0, by omega⟩ := Fin.ext hd.2
  have hne : (⟨1, by omega⟩ : Fin K) ≠ d.mode := by
    rw [hmode]; simp [Fin.ext_iff]
  simpa only [hmode] using d.prob_lt_prob_mode hne

/-- Log-sum expansion of the identityless information rate `gStar`. -/
theorem gStar_eq_sum_log {K : ℕ} (hK : 2 ≤ K) (d : CommunityPartition K) :
    let p₀ := d.prob ⟨0, by omega⟩
    let p₁ := d.prob ⟨1, by omega⟩
    gStar hK d.prob =
      p₀ * Real.log (p₀ / ((p₀ + p₁) / 2)) + p₁ * Real.log (p₁ / ((p₀ + p₁) / 2)) := by
  have : NeZero K := ⟨by omega⟩
  set p₀ := d.prob ⟨0, by omega⟩
  set p₁ := d.prob ⟨1, by omega⟩
  have hp0 : 0 < p₀ := d.prob_pos _
  have hp1 : 0 < p₁ := d.prob_pos _
  have hsum : 0 < p₀ + p₁ := add_pos hp0 hp1
  rw [gStar_def, binaryKLDiv_def]
  have hsub1 : 1 - p₀ / (p₀ + p₁) = p₁ / (p₀ + p₁) := by
    field_simp [hsum.ne']; ring
  have hsub2 : 1 - (1 / 2 : ℝ) = 1 / 2 := by norm_num
  have hdiv1 : p₀ / (p₀ + p₁) / (1 / 2) = p₀ / ((p₀ + p₁) / 2) := by
    field_simp [hsum.ne']
  have hdiv2 : p₁ / (p₀ + p₁) / (1 / 2) = p₁ / ((p₀ + p₁) / 2) := by
    field_simp [hsum.ne']
  rw [hsub1, hsub2, hdiv1, hdiv2, mul_add, ← mul_assoc, ← mul_assoc,
    mul_div_cancel₀ p₀ hsum.ne', mul_div_cancel₀ p₁ hsum.ne']

end Helpers

end Papers.arxiv_2309_12687
