module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Li, Zhanpeng Gu, Dunyan Yan, Zhongci
   Hang, "Sharp bounds for a class of integral operators in weighted-type spaces on Heisenberg
   group", arXiv:2304.08755, https://arxiv.org/abs/2304.08755. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08755.HilbertOperators

import Papers.arxiv_2304_08755.HardyLittlewoodPolya
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Sharp Weighted Bound for the $m$-Linear Hilbert Operator on $\mathbb{H}^n$

Formalization of the Bényi–Oh Beta/Gamma recursion (`benyiOhIntegral_eq`, `main.tex:510–530`) and
Section 4 Theorem 5 (`\label{thm2}`, `main.tex:403–412, 498–539`) of
`main.tex`, together with the joint parameter non-vacuity example
across Sections 3–4, proved completely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Bényi–Oh Beta/Gamma recursion & sharp constant evaluation**: `benyiOhIntegral_eq`,
   `hilbertSharpConst_eq`, and `integrable_hilbertIntegrand_iff` (characterizing
   `\mathcal{B}^{h*}_m < ∞`).
2. **Sharp weighted-space operator norm**:
   `integrable_hilbertKernel_extremal`, `aestronglyMeasurable_heisenbergHilbertOp`,
   `heisenbergHilbertOp_norm_le`, `heisenbergHilbertOp_sharp_bound`,
   `heisenbergHilbertOp_sharp_bound_of_integrable`, `paperHilbertConst_eq_two_pow_mul`, and
   `heisenbergHilbertOp_sharp_bound_ne_paperFormula` (disproving the `2^m`-inflated formula printed
   at `main.tex:410`).
3. **Joint non-vacuity sanity check**: `joint_nonvacuity_example` for `(n = 1, m = 2, α = ![1, 2])`.
-/

namespace Papers.arxiv_2304_08755

open MeasureTheory Set Filter
open scoped ENNReal NNReal

public section

section HilbertComputation

private theorem continuous_koranyiNorm_hilb {n : ℕ} :
    Continuous (HeisenbergGroupN.koranyiNorm : HeisenbergGroupN n → ℝ) := by
  have heq : (HeisenbergGroupN.koranyiNorm : HeisenbergGroupN n → ℝ) = fun η ↦ dist η 1 := by
    ext η; rw [HeisenbergGroupN.dist_one_right]
  rw [heq]; exact continuous_id.dist continuous_const

private instance instSigmaFiniteVolumeHeisenbergHilb (n : ℕ) :
    SigmaFinite (volume : Measure (HeisenbergGroupN n)) where
  out' := ⟨⟨fun k : ℕ ↦ Metric.closedBall (1 : HeisenbergGroupN n) (k : ℝ),
    fun _ ↦ Set.mem_univ _,
    fun k ↦ by
      rw [HeisenbergGroupN.volume_closedBall_eq (1 : HeisenbergGroupN n) (Nat.cast_nonneg k)]
      exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top
        (HeisenbergGroupN.unitKoranyiBallVol_lt_top n).ne ENNReal.ofReal_ne_top),
    Metric.iUnion_closedBall_nat (1 : HeisenbergGroupN n)⟩⟩

private theorem beta_one_dim_Ioi_eq {b s : ℝ} (hb : b < 1) (hs : 1 - b < s) :
    (∫ t : ℝ in Ioi (0 : ℝ), t ^ (-b) / (1 + t) ^ s) =
      (Real.Gamma (1 - b) * Real.Gamma (s + b - 1)) / Real.Gamma s := by
  let φ : ℝ → ℝ := fun u ↦ u / (1 - u)
  let ψ : ℝ → ℝ := fun t ↦ t ^ (-b) / (1 + t) ^ s
  have himg : φ '' Ioo (0 : ℝ) 1 = Ioi (0 : ℝ) := by
    ext t; simp only [mem_image, mem_Ioo, mem_Ioi, φ]
    refine ⟨fun ⟨u, ⟨hu0, hu1⟩, hut⟩ ↦ hut ▸ div_pos hu0 (sub_pos.mpr hu1), fun ht ↦ ?_⟩
    have h1t : 0 < 1 + t := by linarith
    refine ⟨t / (1 + t), ⟨div_pos ht h1t, (div_lt_one h1t).mpr (by linarith)⟩, ?_⟩
    field_simp [h1t.ne']; ring
  have hderiv : ∀ u ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt φ (1 / (1 - u) ^ 2) (Ioo 0 1) u := fun u hu ↦ by
    convert ((hasDerivAt_id' u).div ((hasDerivAt_id' u).const_sub 1)
      (sub_pos.mpr hu.2).ne').hasDerivWithinAt using 1; ring
  have hinj : InjOn φ (Ioo (0 : ℝ) 1) := fun x hx y hy hxy ↦ by
    dsimp only [φ] at hxy
    rw [div_eq_div_iff (sub_pos.mpr hx.2).ne' (sub_pos.mpr hy.2).ne'] at hxy; linarith
  have hsub_eq : (∫ u in Ioo (0 : ℝ) 1, |1 / (1 - u) ^ 2| • ψ (φ u)) =
      ∫ u in (0 : ℝ)..1, u ^ ((1 - b) - 1) * (1 - u) ^ ((s + b - 1) - 1) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hu0 : 0 < u := hu.1; have h1u : 0 < 1 - u := sub_pos.mpr hu.2
    have h1phi : 1 + u / (1 - u) = (1 - u)⁻¹ := by field_simp [h1u.ne']; ring
    simp only [smul_eq_mul, abs_of_pos (show 0 < 1 / (1 - u) ^ 2 by positivity), ψ, φ, h1phi]
    rw [Real.div_rpow hu0.le h1u.le, Real.inv_rpow h1u.le, ← Real.rpow_neg h1u.le,
      ← Real.rpow_natCast (1 - u) 2, one_div, ← Real.rpow_neg h1u.le,
      show u ^ (-b) / (1 - u) ^ (-b) = u ^ (-b) * (1 - u) ^ b by
        rw [div_eq_mul_inv, ← Real.rpow_neg h1u.le, neg_neg],
      div_eq_mul_inv, ← Real.rpow_neg h1u.le, show -b = (1 - b) - 1 by ring]
    calc (1 - u) ^ (-((2 : ℕ) : ℝ)) * (u ^ ((1 - b) - 1) * (1 - u) ^ b * (1 - u) ^ (- -s))
        = u ^ ((1 - b) - 1) *
            (((1 - u) ^ b * (1 - u) ^ (- -s)) * (1 - u) ^ (-((2 : ℕ) : ℝ))) := by ring
      _ = u ^ ((1 - b) - 1) * (1 - u) ^ ((s + b - 1) - 1) := by
          rw [← Real.rpow_add h1u, ← Real.rpow_add h1u]; congr 2; push_cast; ring
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj ψ, hsub_eq]
  let u₀ : ℂ := ((1 - b : ℝ) : ℂ); let v₀ : ℂ := ((s + b - 1 : ℝ) : ℂ)
  have hu₀_re : 0 < u₀.re := by change 0 < 1 - b; linarith
  have hv₀_re : 0 < v₀.re := by change 0 < s + b - 1; linarith
  have hcomm := Complex.reCLM.intervalIntegral_comp_comm
    (Complex.betaIntegral_convergent hu₀_re hv₀_re)
  have hre_beta : (Complex.betaIntegral u₀ v₀).re =
      ∫ u in (0 : ℝ)..1, u ^ ((1 - b) - 1) * (1 - u) ^ ((s + b - 1) - 1) := by
    change Complex.reCLM
      (∫ x : ℝ in (0 : ℝ)..1, (x : ℂ) ^ (u₀ - 1) * (1 - (x : ℂ)) ^ (v₀ - 1)) = _
    rw [← hcomm, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    simp only [Complex.reCLM_apply, u₀, v₀]
    have hcp1 : ((x : ℂ) ^ (((1 - b : ℝ) : ℂ) - 1)) = ((x ^ ((1 - b) - 1) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_cpow hx.1.le]
    have hcp2 : ((1 - (x : ℂ)) ^ (((s + b - 1 : ℝ) : ℂ) - 1)) =
        (((1 - x) ^ ((s + b - 1) - 1) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
        Complex.ofReal_cpow (sub_pos.mpr hx.2).le]
    rw [hcp1, hcp2, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [← hre_beta, Complex.betaIntegral_eq_Gamma_mul_div u₀ v₀ hu₀_re hv₀_re,
    show u₀ + v₀ = (s : ℂ) by simp only [u₀, v₀]; push_cast; ring,
    Complex.Gamma_ofReal (1 - b), Complex.Gamma_ofReal (s + b - 1),
    Complex.Gamma_ofReal s, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]

private theorem lintegral_beta_one_dim_Ioi_eq {b s : ℝ} (hb : b < 1) (hs : 1 - b < s) :
    (∫⁻ t : ℝ in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (-b) / (1 + t) ^ s)) =
      ENNReal.ofReal ((Real.Gamma (1 - b) * Real.Gamma (s + b - 1)) / Real.Gamma s) := by
  have hint_pos : 0 < (Real.Gamma (1 - b) * Real.Gamma (s + b - 1)) / Real.Gamma s :=
    div_pos (mul_pos (Real.Gamma_pos_of_pos (by linarith))
      (Real.Gamma_pos_of_pos (by linarith))) (Real.Gamma_pos_of_pos (by linarith))
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun t : ℝ ↦ t ^ (-b) / (1 + t) ^ s :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht ↦
      div_nonneg (Real.rpow_nonneg (le_of_lt ht) _)
        (Real.rpow_nonneg (by linarith [show (0 : ℝ) < t from ht]) _))
  have hint1 : IntegrableOn (fun t : ℝ ↦
      ((Real.Gamma (1 - b) * Real.Gamma (s + b - 1)) / Real.Gamma s)⁻¹ *
        (t ^ (-b) / (1 + t) ^ s)) (Ioi (0 : ℝ)) volume :=
    integrable_of_integral_eq_one (by
      rw [integral_const_mul, beta_one_dim_Ioi_eq hb hs, inv_mul_cancel₀ hint_pos.ne'])
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (-b) / (1 + t) ^ s) (Ioi (0 : ℝ)) volume :=
    IntegrableOn.congr_fun
      (hint1.const_mul ((Real.Gamma (1 - b) * Real.Gamma (s + b - 1)) / Real.Gamma s))
      (fun t _ ↦ by rw [← mul_assoc, mul_inv_cancel₀ hint_pos.ne', one_mul]) measurableSet_Ioi
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, beta_one_dim_Ioi_eq hb hs]

private theorem lintegral_beta_shifted_Ioi_eq {A b s : ℝ} (hA : 0 < A) (hb : b < 1)
    (hs : 1 - b < s) :
    (∫⁻ t : ℝ in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (-b) / (A + t) ^ s)) =
      ENNReal.ofReal (A ^ (-(s - 1 + b)) *
        ((Real.Gamma (1 - b) * Real.Gamma (s + b - 1)) / Real.Gamma s)) := by
  have hemb : MeasurableEmbedding (fun q : ℝ ↦ A * q) :=
    (Homeomorph.mulLeft₀ A hA.ne').measurableEmbedding
  have hmap : Measure.map (fun q : ℝ ↦ A * q) (volume : Measure ℝ) =
      ENNReal.ofReal A⁻¹ • volume := by
    rw [Real.map_volume_mul_left hA.ne', abs_of_pos (inv_pos.mpr hA)]
  let f_ind : ℝ → ℝ≥0∞ :=
    (Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ ENNReal.ofReal (t ^ (-b) / (A + t) ^ s))
  rw [← lintegral_indicator measurableSet_Ioi]
  change (∫⁻ t : ℝ, f_ind t) = _
  have hpush : (∫⁻ t : ℝ, f_ind t) =
      ∫⁻ q : ℝ, ENNReal.ofReal A * f_ind (A * q) := by
    calc (∫⁻ t : ℝ, f_ind t)
        = ∫⁻ t : ℝ, f_ind t ∂((ENNReal.ofReal A⁻¹)⁻¹ •
            Measure.map (fun q : ℝ ↦ A * q) volume) := by
          rw [hmap, smul_smul, ENNReal.inv_mul_cancel
            (ENNReal.ofReal_pos.mpr (inv_pos.mpr hA)).ne' ENNReal.ofReal_ne_top, one_smul]
      _ = ∫⁻ q : ℝ, ENNReal.ofReal A * f_ind (A * q) := by
          rw [lintegral_smul_measure, hemb.lintegral_map, smul_eq_mul,
            ENNReal.ofReal_inv_of_pos hA, inv_inv,
            ← lintegral_const_mul' (ENNReal.ofReal A) _ ENNReal.ofReal_ne_top]
  have hind : (fun q : ℝ ↦ ENNReal.ofReal A * f_ind (A * q)) =
      (Ioi (0 : ℝ)).indicator (fun q : ℝ ↦
        ENNReal.ofReal A * ENNReal.ofReal ((A * q) ^ (-b) / (A + A * q) ^ s)) := by
    ext q; dsimp only [f_ind]; by_cases hq : 0 < q
    · have h1 : q ∈ Ioi (0 : ℝ) := hq; have h2 : A * q ∈ Ioi (0 : ℝ) := mul_pos hA hq
      simp [h1, h2]
    · have h1 : q ∉ Ioi (0 : ℝ) := hq
      have h2 : A * q ∉ Ioi (0 : ℝ) := by simp [mul_pos_iff_of_pos_left hA, hq]
      simp [h1, h2]
  rw [hpush, hind, lintegral_indicator measurableSet_Ioi]
  have hcongr : (∫⁻ q : ℝ in Ioi (0 : ℝ),
      ENNReal.ofReal A * ENNReal.ofReal ((A * q) ^ (-b) / (A + A * q) ^ s)) =
      ENNReal.ofReal (A ^ (-(s - 1 + b))) *
        ∫⁻ q : ℝ in Ioi (0 : ℝ), ENNReal.ofReal (q ^ (-b) / (1 + q) ^ s) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun q hq ↦ ?_
    rw [← ENNReal.ofReal_mul hA.le, ← ENNReal.ofReal_mul (Real.rpow_nonneg hA.le _)]
    congr 1
    rw [show A + A * q = A * (1 + q) by ring, Real.mul_rpow hA.le (le_of_lt hq),
      Real.mul_rpow hA.le (by linarith [show (0 : ℝ) < q from hq])]
    calc A * (A ^ (-b) * q ^ (-b) / (A ^ s * (1 + q) ^ s))
        = (A ^ (1 : ℝ) * A ^ (-b) * A ^ (-s)) * (q ^ (-b) / (1 + q) ^ s) := by
          rw [Real.rpow_one, div_eq_mul_inv, mul_inv, ← Real.rpow_neg hA.le]; ring
      _ = A ^ (-(s - 1 + b)) * (q ^ (-b) / (1 + q) ^ s) := by
          rw [← Real.rpow_add hA, ← Real.rpow_add hA,
            show (1 : ℝ) + -b + -s = -(s - 1 + b) by ring]
  rw [hcongr, lintegral_beta_one_dim_Ioi_eq hb hs,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hA.le _)]

private noncomputable def benyiOhIntegrand (m : ℕ) (β : Fin m → ℝ) (s : ℝ)
    (t : Fin m → ℝ) : ℝ :=
  (∏ i : Fin m, if 0 < t i then t i ^ (-β i) else 0) /
    (1 + ∑ i : Fin m, if 0 < t i then t i else 0) ^ s

private theorem benyiOhIntegrand_nonneg (m : ℕ) (β : Fin m → ℝ) (s : ℝ)
    (t : Fin m → ℝ) : 0 ≤ benyiOhIntegrand m β s t := by
  refine div_nonneg (Finset.prod_nonneg fun i _ ↦ ?_) (Real.rpow_nonneg ?_ s)
  · split_ifs with h <;> [exact Real.rpow_nonneg h.le _; exact le_rfl]
  · refine add_nonneg zero_le_one (Finset.sum_nonneg fun i _ ↦ ?_)
    split_ifs with h <;> [exact h.le; exact le_rfl]

private theorem measurable_benyiOhIntegrand (m : ℕ) (β : Fin m → ℝ) (s : ℝ) :
    Measurable (benyiOhIntegrand m β s) :=
  (Finset.measurable_prod Finset.univ fun i _ ↦
    Measurable.ite (isOpen_lt continuous_const (continuous_apply (i : Fin m))).measurableSet
      ((continuous_apply (i : Fin m)).measurable.pow_const (-β i)) measurable_const).div
    (((Finset.measurable_sum Finset.univ fun i _ ↦
      Measurable.ite (isOpen_lt continuous_const (continuous_apply (i : Fin m))).measurableSet
        (continuous_apply (i : Fin m)).measurable measurable_const).const_add 1).pow_const s)

private theorem lintegral_benyiOhIntegrand_eq :
    ∀ {m : ℕ} (_ : 1 ≤ m) {β : Fin m → ℝ} {s : ℝ}
      (_ : ∀ i : Fin m, β i < 1) (_ : (m : ℝ) - ∑ i : Fin m, β i < s),
      (∫⁻ t : Fin m → ℝ, ENNReal.ofReal (benyiOhIntegrand m β s t)) =
        ENNReal.ofReal (((∏ i : Fin m, Real.Gamma (1 - β i)) *
          Real.Gamma (s - (m : ℝ) + ∑ i : Fin m, β i)) / Real.Gamma s)
  | 0, hm, _, _, _, _ => by omega
  | 1, _, β, s, hβ, hs => by
    let e := MeasurableEquiv.funUnique (Fin 1) ℝ
    have he : MeasurePreserving e volume volume := volume_preserving_funUnique (Fin 1) ℝ
    rw [← he.symm.lintegral_comp_emb e.symm.measurableEmbedding]
    have hsplit : (∫⁻ t : ℝ, ENNReal.ofReal (benyiOhIntegrand 1 β s (e.symm t))) =
        ∫⁻ t : ℝ in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (-β 0) / (1 + t) ^ s) := by
      rw [← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun t ↦ ?_
      by_cases ht : 0 < t
      · have hmem : t ∈ Ioi (0 : ℝ) := ht; simp [benyiOhIntegrand, e, ht, hmem]
      · have hnot : t ∉ Ioi (0 : ℝ) := ht; simp [benyiOhIntegrand, e, ht, hnot]
    rw [hsplit, lintegral_beta_one_dim_Ioi_eq (hβ 0) (by simpa using hs)]
    congr 1; simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton,
      Finset.sum_singleton, Nat.cast_one]
    rw [show s + β 0 - 1 = s - 1 + β 0 by ring]
  | k + 2, _, β, s, hβ, hs => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) ↦ ℝ) 0
    have he : MeasurePreserving e volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (k + 2) ↦ ℝ) 0
    let β' : Fin (k + 1) → ℝ := fun j ↦ β j.succ
    let s' : ℝ := s - 1 + β 0
    have hβ' : ∀ j : Fin (k + 1), β' j < 1 := fun j ↦ hβ j.succ
    have hs' : ((k + 1 : ℕ) : ℝ) - ∑ j : Fin (k + 1), β' j < s' := by
      have hsum : ∑ i : Fin (k + 2), β i = β 0 + ∑ j : Fin (k + 1), β' j := Fin.sum_univ_succ β
      push_cast at hs ⊢; dsimp only [s']; linarith
    have hs0 : 1 - β 0 < s := by
      have hlt_sum : ∑ j : Fin (k + 1), β' j < ((k + 1 : ℕ) : ℝ) := by
        have hlt := Finset.sum_lt_sum_of_nonempty
          (Finset.univ_nonempty : (Finset.univ : Finset (Fin (k + 1))).Nonempty)
          (fun j _ ↦ hβ' j)
        simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using hlt
      dsimp only [s'] at hs'; push_cast at hs' hlt_sum; linarith
    have hs_pos : 0 < s := by linarith [hβ 0]
    have hprod_meas : Measurable (fun p : ℝ × (Fin (k + 1) → ℝ) ↦
        ENNReal.ofReal (benyiOhIntegrand (k + 2) β s (e.symm p))) :=
      ((measurable_benyiOhIntegrand (k + 2) β s).comp e.symm.measurable).ennreal_ofReal
    rw [← he.symm.lintegral_comp_emb e.symm.measurableEmbedding, Measure.volume_eq_prod,
      lintegral_prod _ hprod_meas.aemeasurable, lintegral_lintegral_swap hprod_meas.aemeasurable]
    have hinner : ∀ t' : Fin (k + 1) → ℝ,
        (∫⁻ t₀ : ℝ, ENNReal.ofReal (benyiOhIntegrand (k + 2) β s (e.symm (t₀, t')))) =
          ENNReal.ofReal (((Real.Gamma (1 - β 0) * Real.Gamma (s + β 0 - 1)) / Real.Gamma s)) *
            ENNReal.ofReal (benyiOhIntegrand (k + 1) β' s' t') := fun t' ↦ by
      let W : ℝ := ∏ j : Fin (k + 1), if 0 < t' j then t' j ^ (-β' j) else 0
      let A : ℝ := 1 + ∑ j : Fin (k + 1), if 0 < t' j then t' j else 0
      have hW_nn : 0 ≤ W := Finset.prod_nonneg fun j _ ↦ by
        split_ifs with h <;> [exact Real.rpow_nonneg h.le _; exact le_rfl]
      have hA_pos : 0 < A := by
        have hsum_nn : 0 ≤ ∑ j : Fin (k + 1), if 0 < t' j then t' j else 0 :=
          Finset.sum_nonneg fun j _ ↦ by split_ifs with h <;> [exact h.le; exact le_rfl]
        linarith
      let sliceT0 : ℝ → ℝ≥0∞ := fun t₀ ↦ ENNReal.ofReal (t₀ ^ (-β 0) / (A + t₀) ^ s)
      have hsplit_t0 :
          (∫⁻ t₀ : ℝ, ENNReal.ofReal (benyiOhIntegrand (k + 2) β s (e.symm (t₀, t')))) =
          ENNReal.ofReal W * ∫⁻ t₀ : ℝ in Ioi (0 : ℝ), sliceT0 t₀ := by
        rw [← lintegral_indicator measurableSet_Ioi,
          ← lintegral_const_mul' (ENNReal.ofReal W) _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun t₀ ↦ ?_
        by_cases ht₀ : 0 < t₀
        · have he0 : e.symm (t₀, t') 0 = t₀ := by simp [e]
          have hes : ∀ j : Fin (k + 1), e.symm (t₀, t') j.succ = t' j := fun j ↦ by simp [e]
          rw [indicator_of_mem ht₀, ← ENNReal.ofReal_mul hW_nn]; congr 1
          dsimp only [benyiOhIntegrand, W, A, β', sliceT0]
          rw [Fin.prod_univ_succ, Fin.sum_univ_succ]; simp_rw [he0, hes]
          simp only [ht₀, ↓reduceIte]
          rw [show 1 + (t₀ + ∑ j : Fin (k + 1), if 0 < t' j then t' j else 0) =
            (1 + ∑ j : Fin (k + 1), if 0 < t' j then t' j else 0) + t₀ by ring]
          ring
        · rw [indicator_of_notMem ht₀, mul_zero,
            show benyiOhIntegrand (k + 2) β s (e.symm (t₀, t')) = 0 by
              dsimp only [benyiOhIntegrand]; rw [Fin.prod_univ_succ]; simp [e, ht₀],
            ENNReal.ofReal_zero]
      rw [hsplit_t0, lintegral_beta_shifted_Ioi_eq hA_pos (hβ 0) hs0, ← ENNReal.ofReal_mul hW_nn,
        ← ENNReal.ofReal_mul (div_nonneg (mul_nonneg
          (Real.Gamma_pos_of_pos (by linarith [hβ 0])).le
          (Real.Gamma_pos_of_pos (by linarith)).le) (Real.Gamma_pos_of_pos hs_pos).le)]
      congr 1
      have hbenyi : benyiOhIntegrand (k + 1) β' s' t' = W * A ^ (-s') := by
        dsimp only [benyiOhIntegrand, W, A]; rw [div_eq_mul_inv, ← Real.rpow_neg hA_pos.le]
      rw [hbenyi]; dsimp only [s']; ring
    simp_rw [hinner]
    rw [lintegral_const_mul _ (measurable_benyiOhIntegrand (k + 1) β' s').ennreal_ofReal,
      lintegral_benyiOhIntegrand_eq (by omega : 1 ≤ k + 1) hβ' hs',
      ← ENNReal.ofReal_mul (div_nonneg (mul_nonneg
        (Real.Gamma_pos_of_pos (by linarith [hβ 0])).le
        (Real.Gamma_pos_of_pos (by linarith)).le) (Real.Gamma_pos_of_pos hs_pos).le)]
    congr 1
    have hGs'_ne : Real.Gamma (s + β 0 - 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    rw [show s' = s + β 0 - 1 by dsimp only [s']; ring,
      Fin.prod_univ_succ (fun i : Fin (k + 2) ↦ Real.Gamma (1 - β i)), Fin.sum_univ_succ β]
    dsimp only [β']; field_simp [hGs'_ne]; congr 2; push_cast; ring

end HilbertComputation

/-- **Bényi–Oh recursive Beta/Gamma integral identity** (`arXiv:2304.08755v1`, Section 4,
equations at lines 510–530): for `1 ≤ m`, `β_i < 1`, and `m - ∑_{i=1}^m β_i < s`,
`∫_{(0,∞)^m} (∏_{i=1}^m t_i^{-β_i}) / (1 + ∑_{i=1}^m t_i)^s dt_1...dt_m
 = (∏_{i=1}^m Γ(1 - β_i)) Γ(s - m + ∑_{i=1}^m β_i) / Γ(s)`. -/
theorem benyiOhIntegral_eq {m : ℕ} (hm : 1 ≤ m) {β : Fin m → ℝ} {s : ℝ}
    (hβ : ∀ i : Fin m, β i < 1) (hs : (m : ℝ) - ∑ i : Fin m, β i < s) :
    (∫ t : Fin m → ℝ in Set.univ,
      (∏ i : Fin m, if 0 < t i then t i ^ (-β i) else 0) /
        (1 + ∑ i : Fin m, if 0 < t i then t i else 0) ^ s) =
      ((∏ i : Fin m, Real.Gamma (1 - β i)) *
        Real.Gamma (s - (m : ℝ) + ∑ i : Fin m, β i)) / Real.Gamma s := by
  have hrhs_pos : 0 < ((∏ i : Fin m, Real.Gamma (1 - β i)) *
      Real.Gamma (s - (m : ℝ) + ∑ i : Fin m, β i)) / Real.Gamma s :=
    div_pos (mul_pos (Finset.prod_pos fun i _ ↦ Real.Gamma_pos_of_pos (by linarith [hβ i]))
      (Real.Gamma_pos_of_pos (by linarith)))
      (Real.Gamma_pos_of_pos (by
        have hlt := Finset.sum_lt_sum_of_nonempty
          (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) (fun i _ ↦ hβ i)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one] at hlt
        linarith))
  rw [setIntegral_univ]
  change ∫ t : Fin m → ℝ, benyiOhIntegrand m β s t = _
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (benyiOhIntegrand_nonneg m β s))
    (measurable_benyiOhIntegrand m β s).aestronglyMeasurable,
    lintegral_benyiOhIntegrand_eq hm hβ hs, ENNReal.toReal_ofReal hrhs_pos.le]

section HilbertPolarAndIntegrand

private theorem lintegral_pi_comp_koranyiNorm {n : ℕ} (hn : 1 ≤ n) :
    ∀ {m : ℕ} (F : (Fin m → ℝ) → ℝ≥0∞) (_ : Measurable F),
      (∫⁻ y : Fin m → HeisenbergGroupN n, F (fun i ↦ HeisenbergGroupN.koranyiNorm (y i))) =
        ∫⁻ r : Fin m → ℝ in Set.univ.pi (fun _ : Fin m ↦ Ioi (0 : ℝ)),
          F r * ∏ i : Fin m, ENNReal.ofReal (sphereMeasureFormula n * r i ^ (2 * n + 1))
  | 0, F, _ => by
    have huniv : Set.univ.pi (fun _ : Fin 0 ↦ Ioi (0 : ℝ)) = Set.univ := by ext r; simp
    rw [huniv, setLIntegral_univ, lintegral_unique, lintegral_unique]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one,
      show (volume : Measure (Fin 0 → HeisenbergGroupN n)) = Measure.pi (fun _ ↦ volume) from rfl,
      show (volume : Measure (Fin 0 → ℝ)) = Measure.pi (fun _ ↦ volume) from rfl,
      Measure.pi_univ]
    congr 2; ext i; exact Fin.elim0 i
  | m + 1, F, hF => by
    let eH := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ HeisenbergGroupN n) 0
    have heH : MeasurePreserving eH volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ HeisenbergGroupN n) 0
    let eR := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
    have heR : MeasurePreserving eR volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
    have hF_succ : ∀ r₀ : ℝ, Measurable (fun r' : Fin m → ℝ ↦ F (eR.symm (r₀, r'))) := fun r₀ ↦
      hF.comp (eR.symm.measurable.comp (measurable_const.prodMk measurable_id))
    have hcomp_meas : Measurable (fun p : HeisenbergGroupN n × (Fin m → HeisenbergGroupN n) ↦
        F (fun i : Fin (m + 1) ↦ HeisenbergGroupN.koranyiNorm (eH.symm p i))) :=
      hF.comp (Measurable.of_eval fun i ↦ continuous_koranyiNorm_hilb.measurable.comp
        ((measurable_pi_apply (i : Fin (m + 1))).comp eH.symm.measurable))
    rw [← heH.symm.lintegral_comp_emb eH.symm.measurableEmbedding, Measure.volume_eq_prod,
      lintegral_prod _ hcomp_meas.aemeasurable]
    have hinner_H : ∀ η : HeisenbergGroupN n,
        (∫⁻ z : Fin m → HeisenbergGroupN n,
          F (fun i : Fin (m + 1) ↦ HeisenbergGroupN.koranyiNorm (eH.symm (η, z) i))) =
          ∫⁻ r' : Fin m → ℝ in Set.univ.pi (fun _ : Fin m ↦ Ioi (0 : ℝ)),
            F (eR.symm (HeisenbergGroupN.koranyiNorm η, r')) *
              ∏ j : Fin m, ENNReal.ofReal (sphereMeasureFormula n * r' j ^ (2 * n + 1)) :=
      fun η ↦ by
        have harg : (fun z : Fin m → HeisenbergGroupN n ↦
            F (fun i : Fin (m + 1) ↦ HeisenbergGroupN.koranyiNorm (eH.symm (η, z) i))) =
            fun z : Fin m → HeisenbergGroupN n ↦
              (fun r' : Fin m → ℝ ↦ F (eR.symm (HeisenbergGroupN.koranyiNorm η, r')))
                (fun j ↦ HeisenbergGroupN.koranyiNorm (z j)) := by
          funext z; congr 1; funext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [eH, eR]
        rw [harg, lintegral_pi_comp_koranyiNorm hn _ (hF_succ _)]
    simp_rw [hinner_H]
    let g_rad : ℝ → ℝ≥0∞ := fun r₀ ↦
      ∫⁻ r' : Fin m → ℝ in Set.univ.pi (fun _ : Fin m ↦ Ioi (0 : ℝ)),
        F (eR.symm (r₀, r')) *
          ∏ j : Fin m, ENNReal.ofReal (sphereMeasureFormula n * r' j ^ (2 * n + 1))
    have hg_rad_meas : Measurable g_rad :=
      ((hF.comp eR.symm.measurable).mul ((Finset.measurable_prod Finset.univ fun j _ ↦
        (measurable_const.mul ((measurable_pi_apply (j : Fin m)).pow_const
          (2 * n + 1))).ennreal_ofReal).comp measurable_snd)).lintegral_prod_right'
    change (∫⁻ x : HeisenbergGroupN n, g_rad (HeisenbergGroupN.koranyiNorm x)) = _
    rw [lintegral_comp_koranyiNorm hn hg_rad_meas]
    have hpreR : eR.symm ⁻¹' (Set.univ.pi (fun _ : Fin (m + 1) ↦ Ioi (0 : ℝ))) =
        (Ioi (0 : ℝ)) ×ˢ Set.univ.pi (fun _ : Fin m ↦ Ioi (0 : ℝ)) := by
      ext p; simp only [mem_preimage, mem_prod, mem_univ_pi, eR]
      exact ⟨fun h ↦ ⟨by simpa using h 0, fun j ↦ by simpa using h j.succ⟩,
        fun h i ↦ Fin.cases (by simpa using h.1) (fun j ↦ by simpa using h.2 j) i⟩
    let rhsFn : (Fin (m + 1) → ℝ) → ℝ≥0∞ := fun r ↦
      F r * ∏ i : Fin (m + 1), ENNReal.ofReal (sphereMeasureFormula n * r i ^ (2 * n + 1))
    have hrhs_meas : Measurable (fun p : ℝ × (Fin m → ℝ) ↦ rhsFn (eR.symm p)) :=
      (hF.comp eR.symm.measurable).mul (Finset.measurable_prod Finset.univ fun i _ ↦
        (measurable_const.mul (((measurable_pi_apply (i : Fin (m + 1))).comp
          eR.symm.measurable).pow_const (2 * n + 1))).ennreal_ofReal)
    change _ = ∫⁻ r : Fin (m + 1) → ℝ in Set.univ.pi (fun _ : Fin (m + 1) ↦ Ioi (0 : ℝ)),
      rhsFn r
    rw [← heR.symm.setLIntegral_comp_preimage_emb eR.symm.measurableEmbedding rhsFn, hpreR,
      Measure.volume_eq_prod, setLIntegral_prod _ hrhs_meas.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r₀ _ ↦ ?_
    have hterm : ∀ r' : Fin m → ℝ, rhsFn (eR.symm (r₀, r')) =
        ENNReal.ofReal (sphereMeasureFormula n * r₀ ^ (2 * n + 1)) *
          (F (eR.symm (r₀, r')) *
            ∏ j : Fin m, ENNReal.ofReal (sphereMeasureFormula n * r' j ^ (2 * n + 1))) :=
      fun r' ↦ by
        have h0 : eR.symm (r₀, r') 0 = r₀ := by simp [eR]
        have hs : ∀ j : Fin m, eR.symm (r₀, r') j.succ = r' j := fun j ↦ by simp [eR]
        dsimp only [rhsFn]; rw [Fin.prod_univ_succ]; simp_rw [h0, hs]; ring
    simp_rw [hterm]; dsimp only [g_rad]
    rw [mul_comm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

private theorem lintegral_pi_rpow_subst {Q : ℝ} (hQ : 0 < Q) :
    ∀ {m : ℕ} (G : (Fin m → ℝ) → ℝ≥0∞) (_ : Measurable G),
      (∫⁻ r : Fin m → ℝ in Set.univ.pi (fun _ : Fin m ↦ Ioi (0 : ℝ)), G r) =
        ∫⁻ t : Fin m → ℝ in Set.univ.pi (fun _ : Fin m ↦ Ioi (0 : ℝ)),
          G (fun i ↦ t i ^ (1 / Q)) *
            ∏ i : Fin m, ENNReal.ofReal ((1 / Q) * t i ^ (1 / Q - 1))
  | 0, G, _ => by
    have huniv : Set.univ.pi (fun _ : Fin 0 ↦ Ioi (0 : ℝ)) = Set.univ := by ext r; simp
    rw [huniv, setLIntegral_univ, setLIntegral_univ, lintegral_unique, lintegral_unique]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    congr 2; exact funext fun i ↦ Fin.elim0 i
  | m + 1, G, hG => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
    have he : MeasurePreserving e volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
    have hpre : e.symm ⁻¹' (Set.univ.pi (fun _ : Fin (m + 1) ↦ Ioi (0 : ℝ))) =
        (Ioi (0 : ℝ)) ×ˢ Set.univ.pi (fun _ : Fin m ↦ Ioi (0 : ℝ)) := by
      ext p; simp only [mem_preimage, mem_prod, mem_univ_pi, e]
      exact ⟨fun h ↦ ⟨by simpa using h 0, fun j ↦ by simpa using h j.succ⟩,
        fun h i ↦ Fin.cases (by simpa using h.1) (fun j ↦ by simpa using h.2 j) i⟩
    have hset : MeasurableSet ((Ioi (0 : ℝ)) ×ˢ Set.univ.pi (fun _ : Fin m ↦ Ioi (0 : ℝ))) :=
      (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ))).prod
        (MeasurableSet.univ_pi fun (_ : Fin m) ↦ measurableSet_Ioi)
    let φ : ℝ → ℝ := fun t ↦ t ^ (1 / Q)
    have himg : φ '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
      ext r; simp only [mem_image, mem_Ioi, φ]
      refine ⟨fun ⟨t, ht, htr⟩ ↦ htr ▸ Real.rpow_pos_of_pos ht _, fun hr ↦
        ⟨r ^ Q, Real.rpow_pos_of_pos hr _, ?_⟩⟩
      rw [← Real.rpow_mul hr.le, one_div, mul_inv_cancel₀ hQ.ne', Real.rpow_one]
    have hderiv : ∀ t ∈ Ioi (0 : ℝ),
        HasDerivWithinAt φ ((1 / Q) * t ^ (1 / Q - 1)) (Ioi 0) t := fun t ht ↦
      (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).hasDerivWithinAt
    have hmono : MonotoneOn φ (Ioi (0 : ℝ)) :=
      fun _ hx _ _ hxy ↦ Real.rpow_le_rpow hx.le hxy (by positivity)
    have houter_1d : ∀ r' : Fin m → ℝ,
        (∫⁻ r₀ : ℝ in Ioi (0 : ℝ), G (e.symm (r₀, r'))) =
          ∫⁻ t₀ : ℝ in Ioi (0 : ℝ),
            G (e.symm (t₀ ^ (1 / Q), r')) * ENNReal.ofReal ((1 / Q) * t₀ ^ (1 / Q - 1)) :=
      fun r' ↦ by
        nth_rw 1 [← himg]
        rw [lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioi
          hderiv hmono (fun r₀ ↦ G (e.symm (r₀, r')))]
        refine setLIntegral_congr_fun measurableSet_Ioi fun t₀ _ ↦ ?_
        dsimp only [φ]; rw [mul_comm]
    have hprod_meas : Measurable (fun p : ℝ × (Fin m → ℝ) ↦
        G (e.symm (p.1 ^ (1 / Q), p.2)) * ENNReal.ofReal ((1 / Q) * p.1 ^ (1 / Q - 1))) :=
      (hG.comp (e.symm.measurable.comp
        ((measurable_fst.pow_const (1 / Q)).prodMk measurable_snd))).mul
        ((measurable_const.mul (measurable_fst.pow_const (1 / Q - 1))).ennreal_ofReal)
    rw [← he.symm.setLIntegral_comp_preimage_emb e.symm.measurableEmbedding G, hpre,
      Measure.volume_eq_prod,
      setLIntegral_prod_symm (fun p ↦ G (e.symm p)) (hG.comp e.symm.measurable).aemeasurable,
      setLIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi)
        (fun r' _ ↦ houter_1d r'),
      ← setLIntegral_prod_symm _ hprod_meas.aemeasurable,
      setLIntegral_prod _ hprod_meas.aemeasurable,
      setLIntegral_congr_fun measurableSet_Ioi fun t₀ _ ↦
        lintegral_pi_rpow_subst hQ
          (fun r' : Fin m → ℝ ↦
            G (e.symm (t₀ ^ (1 / Q), r')) * ENNReal.ofReal ((1 / Q) * t₀ ^ (1 / Q - 1)))
          ((hG.comp (e.symm.measurable.comp (measurable_const.prodMk measurable_id))).mul_const _)]
    have hfin_meas : Measurable (fun p : ℝ × (Fin m → ℝ) ↦
        (G (e.symm (p.1 ^ (1 / Q), fun j ↦ p.2 j ^ (1 / Q))) *
          ENNReal.ofReal ((1 / Q) * p.1 ^ (1 / Q - 1))) *
          ∏ j : Fin m, ENNReal.ofReal ((1 / Q) * p.2 j ^ (1 / Q - 1))) :=
      ((hG.comp (e.symm.measurable.comp ((measurable_fst.pow_const (1 / Q)).prodMk
        (Measurable.of_eval fun j ↦
          ((measurable_pi_apply (j : Fin m)).comp measurable_snd).pow_const (1 / Q))))).mul
        ((measurable_const.mul (measurable_fst.pow_const (1 / Q - 1))).ennreal_ofReal)).mul
        (Finset.measurable_prod Finset.univ fun j _ ↦
          (measurable_const.mul (((measurable_pi_apply (j : Fin m)).comp measurable_snd).pow_const
            (1 / Q - 1))).ennreal_ofReal)
    let rhsT : (Fin (m + 1) → ℝ) → ℝ≥0∞ := fun t ↦
      G (fun i : Fin (m + 1) ↦ t i ^ (1 / Q)) *
        ∏ i : Fin (m + 1), ENNReal.ofReal ((1 / Q) * t i ^ (1 / Q - 1))
    change _ = ∫⁻ t : Fin (m + 1) → ℝ in Set.univ.pi (fun _ : Fin (m + 1) ↦ Ioi (0 : ℝ)), rhsT t
    rw [← setLIntegral_prod _ hfin_meas.aemeasurable,
      ← he.symm.setLIntegral_comp_preimage_emb e.symm.measurableEmbedding rhsT, hpre,
      Measure.volume_eq_prod]
    refine setLIntegral_congr_fun hset fun ⟨t₀, t'⟩ _ ↦ ?_
    have harg_eq : (e.symm (t₀ ^ (1 / Q), fun j : Fin m ↦ t' j ^ (1 / Q))) =
        fun i : Fin (m + 1) ↦ e.symm (t₀, t') i ^ (1 / Q) := by
      funext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [e]
    have h0 : e.symm (t₀, t') 0 = t₀ := by simp [e]
    have hs : ∀ j : Fin m, e.symm (t₀, t') j.succ = t' j := fun j ↦ by simp [e]
    dsimp only [rhsT]
    rw [harg_eq, Fin.prod_univ_succ]; simp_rw [h0, hs]; ring

private noncomputable def hilbertIntegrand (n m : ℕ) (α : Fin m → ℝ)
    (y : Fin m → HeisenbergGroupN n) : ℝ :=
  (∏ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ (-α i)) /
    (1 + ∑ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ homDim n) ^ m

private theorem hilbertIntegrand_nonneg (n m : ℕ) (α : Fin m → ℝ)
    (y : Fin m → HeisenbergGroupN n) : 0 ≤ hilbertIntegrand n m α y :=
  div_nonneg (Finset.prod_nonneg fun _ _ ↦
    Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg _) _)
    (pow_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦
      Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg _) _)) m)

private theorem measurable_hilbertIntegrand (n m : ℕ) (α : Fin m → ℝ) :
    Measurable (hilbertIntegrand n m α) :=
  (Finset.measurable_prod Finset.univ fun i _ ↦
    (continuous_koranyiNorm_hilb.comp
      (continuous_apply (i : Fin m))).measurable.pow_const (-α i)).div
    (((Finset.measurable_sum Finset.univ fun i _ ↦
      (continuous_koranyiNorm_hilb.comp
        (continuous_apply (i : Fin m))).measurable.pow_const (homDim n)).const_add 1).pow_const m)

private theorem lintegral_hilbertIntegrand_eq {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {α : Fin m → ℝ} (hα_pos : ∀ i : Fin m, 0 < α i) (hα_lt : ∀ i : Fin m, α i < homDim n) :
    (∫⁻ y : Fin m → HeisenbergGroupN n, ENNReal.ofReal (hilbertIntegrand n m α y)) =
      ENNReal.ofReal (unitBallVolFormula n ^ m *
        ((∏ i : Fin m, Real.Gamma (1 - α i / homDim n)) *
          Real.Gamma ((∑ i : Fin m, α i) / homDim n)) / Real.Gamma m) := by
  let Q : ℝ := homDim n
  have hQ : 0 < Q := homDim_pos n
  let F : (Fin m → ℝ) → ℝ≥0∞ := fun r ↦
    ENNReal.ofReal ((∏ i : Fin m, r i ^ (-α i)) / (1 + ∑ i : Fin m, r i ^ Q) ^ m)
  have hF_meas : Measurable F :=
    ((Finset.measurable_prod Finset.univ fun i _ ↦
      (measurable_pi_apply (i : Fin m)).pow_const (-α i)).div
      (((Finset.measurable_sum Finset.univ fun i _ ↦
        (measurable_pi_apply (i : Fin m)).pow_const Q).const_add 1).pow_const m)).ennreal_ofReal
  let G : (Fin m → ℝ) → ℝ≥0∞ := fun r ↦
    F r * ∏ i : Fin m, ENNReal.ofReal (sphereMeasureFormula n * r i ^ (2 * n + 1))
  have hG_meas : Measurable G :=
    hF_meas.mul (Finset.measurable_prod Finset.univ fun i _ ↦
      (measurable_const.mul ((measurable_pi_apply (i : Fin m)).pow_const
        (2 * n + 1))).ennreal_ofReal)
  change (∫⁻ y : Fin m → HeisenbergGroupN n,
      F (fun i ↦ HeisenbergGroupN.koranyiNorm (y i))) = _
  rw [lintegral_pi_comp_koranyiNorm hn F hF_meas, lintegral_pi_rpow_subst hQ G hG_meas]
  let β : Fin m → ℝ := fun i ↦ α i / Q
  have hβ_lt : ∀ i : Fin m, β i < 1 := fun i ↦ (div_lt_one hQ).mpr (hα_lt i)
  have hs_gt : (m : ℝ) - ∑ i : Fin m, β i < (m : ℝ) := by
    have hsum_pos : 0 < ∑ i : Fin m, β i :=
      Finset.sum_pos (fun i _ ↦ div_pos (hα_pos i) hQ) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
    linarith
  have hcongr_pos : (∫⁻ t : Fin m → ℝ in Set.univ.pi (fun _ : Fin m ↦ Ioi (0 : ℝ)),
      G (fun i ↦ t i ^ (1 / Q)) *
        ∏ i : Fin m, ENNReal.ofReal ((1 / Q) * t i ^ (1 / Q - 1))) =
      ENNReal.ofReal (unitBallVolFormula n ^ m) *
        ∫⁻ t : Fin m → ℝ, ENNReal.ofReal (benyiOhIntegrand m β m t) := by
    rw [← lintegral_const_mul _ (measurable_benyiOhIntegrand m β m).ennreal_ofReal,
      ← lintegral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi)]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht : t ∈ Set.univ.pi (fun _ : Fin m ↦ Ioi (0 : ℝ))
    · have ht_pos : ∀ i : Fin m, 0 < t i := fun i ↦ ht i trivial
      have hterm_nn : ∀ i : Fin m, 0 ≤ t i ^ (1 / Q) := fun i ↦
        (Real.rpow_pos_of_pos (ht_pos i) _).le
      have hnum_nn : 0 ≤ (∏ i : Fin m, (t i ^ (1 / Q)) ^ (-α i)) /
          (1 + ∑ i : Fin m, (t i ^ (1 / Q)) ^ Q) ^ m :=
        div_nonneg (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hterm_nn i) _)
          (pow_nonneg (add_nonneg zero_le_one
            (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hterm_nn i) _)) m)
      have hsphere_nn : ∀ i ∈ (Finset.univ : Finset (Fin m)),
          0 ≤ sphereMeasureFormula n * (t i ^ (1 / Q)) ^ (2 * n + 1) := fun i _ ↦
        mul_nonneg (sphereMeasureFormula_pos hn).le (pow_nonneg (hterm_nn i) _)
      rw [indicator_of_mem ht]
      dsimp only [G, F, benyiOhIntegrand, β]
      rw [← ENNReal.ofReal_prod_of_nonneg hsphere_nn,
        ← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ mul_nonneg (by positivity)
          (Real.rpow_nonneg (ht_pos i).le _)),
        ← ENNReal.ofReal_mul hnum_nn,
        ← ENNReal.ofReal_mul (mul_nonneg hnum_nn (Finset.prod_nonneg hsphere_nn)),
        ← ENNReal.ofReal_mul (pow_nonneg (unitBallVolFormula_pos hn).le m)]
      congr 1
      have hsum_t : (∑ i : Fin m, (t i ^ (1 / Q)) ^ Q) =
          ∑ i : Fin m, if 0 < t i then t i else 0 := Finset.sum_congr rfl fun i _ ↦ by
        simp only [ht_pos i, ↓reduceIte]
        rw [← Real.rpow_mul (ht_pos i).le, one_div_mul_cancel hQ.ne', Real.rpow_one]
      have hprod_t : (∏ i : Fin m, (t i ^ (1 / Q)) ^ (-α i)) *
          (∏ i : Fin m, sphereMeasureFormula n * (t i ^ (1 / Q)) ^ (2 * n + 1)) *
            ∏ i : Fin m, (1 / Q) * t i ^ (1 / Q - 1) =
          unitBallVolFormula n ^ m *
            ∏ i : Fin m, if 0 < t i then t i ^ (-(α i / Q)) else 0 := by
        have hterm : ∀ i ∈ (Finset.univ : Finset (Fin m)),
            (t i ^ (1 / Q)) ^ (-α i) *
              (sphereMeasureFormula n * (t i ^ (1 / Q)) ^ (2 * n + 1)) *
              ((1 / Q) * t i ^ (1 / Q - 1)) =
              unitBallVolFormula n * (if 0 < t i then t i ^ (-(α i / Q)) else 0) := fun i _ ↦ by
          simp only [ht_pos i, ↓reduceIte]
          have hvol : sphereMeasureFormula n * (1 / Q) = unitBallVolFormula n := by
            rw [sphereMeasureFormula_def]; dsimp only [Q]; field_simp [(homDim_pos n).ne']
          have hQ2n : ((2 * n + 1 : ℕ) : ℝ) = Q - 1 := by
            dsimp only [Q]; rw [homDim_def]; push_cast; ring
          rw [← Real.rpow_natCast (t i ^ (1 / Q)) (2 * n + 1),
            show (t i ^ (1 / Q)) ^ (-α i) *
              (sphereMeasureFormula n * (t i ^ (1 / Q)) ^ ((2 * n + 1 : ℕ) : ℝ)) *
              ((1 / Q) * t i ^ (1 / Q - 1)) = (sphereMeasureFormula n * (1 / Q)) *
                ((t i ^ (1 / Q)) ^ (-α i) *
                  (t i ^ (1 / Q)) ^ ((2 * n + 1 : ℕ) : ℝ) * t i ^ (1 / Q - 1)) by ring,
            hvol, hQ2n, ← Real.rpow_mul (ht_pos i).le, ← Real.rpow_mul (ht_pos i).le,
            ← Real.rpow_add (ht_pos i), ← Real.rpow_add (ht_pos i)]
          congr 2; field_simp [hQ.ne']; ring
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, Finset.prod_congr rfl hterm,
          Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hsum_t, Real.rpow_natCast, div_mul_eq_mul_div, div_mul_eq_mul_div, hprod_t, mul_div_assoc]
    · rw [indicator_of_notMem ht]
      simp only [mem_univ_pi, mem_Ioi, not_forall, not_lt] at ht
      obtain ⟨i₀, hi₀⟩ := ht
      have hzero : benyiOhIntegrand m β m t = 0 := by
        dsimp only [benyiOhIntegrand]
        rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [not_lt.mpr hi₀]), zero_div]
      rw [hzero, ENNReal.ofReal_zero, mul_zero]
  rw [hcongr_pos, lintegral_benyiOhIntegrand_eq hm hβ_lt hs_gt,
    ← ENNReal.ofReal_mul (pow_nonneg (unitBallVolFormula_pos hn).le m)]
  congr 1; dsimp only [β, Q]; rw [Finset.sum_div, sub_self, zero_add]; ring

private theorem hilbertConstFormula_pos {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {α : Fin m → ℝ}
    (hα_pos : ∀ i : Fin m, 0 < α i) (hα_lt : ∀ i : Fin m, α i < homDim n) :
    0 < unitBallVolFormula n ^ m *
      ((∏ i : Fin m, Real.Gamma (1 - α i / homDim n)) *
        Real.Gamma ((∑ i : Fin m, α i) / homDim n)) / Real.Gamma m := by
  refine div_pos (mul_pos (pow_pos (unitBallVolFormula_pos hn) m)
    (mul_pos (Finset.prod_pos fun i _ ↦ Real.Gamma_pos_of_pos ?_)
      (Real.Gamma_pos_of_pos (div_pos (Finset.sum_pos (fun i _ ↦ hα_pos i)
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)) (homDim_pos n)))))
    (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr hm))
  rw [sub_pos, div_lt_one (homDim_pos n)]; exact hα_lt i

end HilbertPolarAndIntegrand

/-- **Exact sharp constant `\mathcal{B}^{h*}_m`** (`arXiv:2304.08755v1`, Section 4 Theorem 5,
line 410): for `1 ≤ n`, `1 ≤ m`, and `0 < α_i < Q` (`Q = 2n + 2`),
`\mathcal{B}^{h*}_m = Ω_Q^m * (∏_{i=1}^m Γ(1 - α_i / Q)) Γ(α / Q) / Γ(m)`. -/
theorem hilbertSharpConst_eq {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {α : Fin m → ℝ}
    (hα_pos : ∀ i : Fin m, 0 < α i) (hα_lt : ∀ i : Fin m, α i < homDim n) :
    hilbertSharpConst n m α =
      unitBallVolFormula n ^ m *
        ((∏ i : Fin m, Real.Gamma (1 - α i / homDim n)) *
          Real.Gamma ((∑ i : Fin m, α i) / homDim n)) / Real.Gamma m := by
  rw [hilbertSharpConst_def]
  change ∫ y : Fin m → HeisenbergGroupN n, hilbertIntegrand n m α y = _
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (hilbertIntegrand_nonneg n m α))
    (measurable_hilbertIntegrand n m α).aestronglyMeasurable,
    lintegral_hilbertIntegrand_eq hn hm hα_pos hα_lt,
    ENNReal.toReal_ofReal (hilbertConstFormula_pos hn hm hα_pos hα_lt).le]

/-- Characterization of finiteness (`\mathcal{B}^{h*}_m < ∞`, `arXiv:2304.08755v1`, Section 4
Theorem 5, line 406): for `1 ≤ n`, `1 ≤ m`, `0 < α_i`, and `|e₁|_h = 1`, the defining integral of
`\mathcal{B}^{h*}_m` is integrable if and only if `α_i < Q` (`Q = 2n + 2`) for every `i`. -/
theorem integrable_hilbertIntegrand_iff {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {e₁ : HeisenbergGroupN n} (he₁ : HeisenbergGroupN.koranyiNorm e₁ = 1)
    {α : Fin m → ℝ} (hα_pos : ∀ i : Fin m, 0 < α i) :
    Integrable (fun y : Fin m → HeisenbergGroupN n ↦
      hilbertKernel m e₁ y * ∏ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ (-α i)) volume ↔
      ∀ i : Fin m, α i < homDim n := by
  have heq : (fun y : Fin m → HeisenbergGroupN n ↦
      hilbertKernel m e₁ y * ∏ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ (-α i)) =
      hilbertIntegrand n m α := by
    ext y; simp [hilbertKernel_apply, he₁, Real.one_rpow, hilbertIntegrand, div_eq_inv_mul]
  rw [heq]; constructor
  · intro hint i₀
    let B : Set (HeisenbergGroupN n) := {η | HeisenbergGroupN.koranyiNorm η ≤ 1}
    have hB_meas : MeasurableSet B :=
      (isClosed_le continuous_koranyiNorm_hilb continuous_const).measurableSet
    let unitBox : Set (Fin m → HeisenbergGroupN n) := Set.univ.pi fun _ ↦ B
    have hbox_meas : MeasurableSet unitBox := MeasurableSet.univ_pi fun _ ↦ hB_meas
    have hbox_fin : (∫⁻ y : Fin m → HeisenbergGroupN n in unitBox,
        ENNReal.ofReal (hilbertIntegrand n m α y)) < ⊤ :=
      (setLIntegral_le_lintegral unitBox _).trans_lt (by
        rw [← hasFiniteIntegral_iff_ofReal (Eventually.of_forall (hilbertIntegrand_nonneg n m α))]
        exact hint.hasFiniteIntegral)
    have hlow_box : ENNReal.ofReal (((1 + (m : ℝ)) ^ m)⁻¹) *
        (∏ i : Fin m, ∫⁻ η : HeisenbergGroupN n in B,
          ENNReal.ofReal (HeisenbergGroupN.koranyiNorm η ^ (-α i))) ≤
        ∫⁻ y : Fin m → HeisenbergGroupN n in unitBox,
          ENNReal.ofReal (hilbertIntegrand n m α y) := by
      rw [← lintegral_pi_prod _ (fun _ ↦ hB_meas) _
          (fun i ↦ (continuous_koranyiNorm_hilb.measurable.pow_const (-α i)).ennreal_ofReal),
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' hbox_meas fun y hy ↦ ?_
      have hsum_nn : 0 ≤ ∑ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ homDim n :=
        Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg _) _
      have hden_pos : 0 < (1 + ∑ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ homDim n) ^ m := by
        positivity
      have hden_le : (1 + ∑ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ homDim n) ^ m ≤
          (1 + (m : ℝ)) ^ m := by
        refine pow_le_pow_left₀ (add_nonneg zero_le_one hsum_nn) ?_ m
        have hsum_le : (∑ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ homDim n) ≤ (m : ℝ) :=
          (Finset.sum_le_sum fun i _ ↦ Real.rpow_le_one (HeisenbergGroupN.koranyiNorm_nonneg (y i))
            (hy i trivial) (homDim_pos n).le).trans (by simp)
        linarith
      rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦
          Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg (y i)) _,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg (by positivity) m))]
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp only [hilbertIntegrand]; rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hden_pos hden_le)
        (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg _) _)
    have hprod_fin : (∏ i : Fin m, ∫⁻ η : HeisenbergGroupN n in B,
        ENNReal.ofReal (HeisenbergGroupN.koranyiNorm η ^ (-α i))) < ⊤ := by
      have hconst_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (((1 + (m : ℝ)) ^ m)⁻¹) :=
        ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos (by positivity) m))
      have hmul_lt := hlow_box.trans_lt hbox_fin
      by_contra htop; rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.mul_top hconst_pos.ne'] at hmul_lt; exact lt_irrefl ⊤ hmul_lt
    have hpos_other : ∀ i : Fin m, (0 : ℝ≥0∞) < ∫⁻ η : HeisenbergGroupN n in B,
        ENNReal.ofReal (HeisenbergGroupN.koranyiNorm η ^ (-α i)) := fun i ↦ by
      let S_shell : Set (HeisenbergGroupN n) :=
        (HeisenbergGroupN.koranyiNorm : HeisenbergGroupN n → ℝ) ⁻¹' Ioc (1 / 2 : ℝ) 1
      have hrad : (∫⁻ η : HeisenbergGroupN n in S_shell,
            ENNReal.ofReal (HeisenbergGroupN.koranyiNorm η ^ (-α i))) =
          ∫⁻ r : ℝ in Ioc (1 / 2 : ℝ) 1,
            ENNReal.ofReal (sphereMeasureFormula n * r ^ (-α i + homDim n - 1)) :=
        lintegral_koranyi_radial_set hn measurableSet_Ioc
          (fun (_ : ℝ) hr ↦ lt_of_le_of_lt (by norm_num) hr.1) (-α i)
      have hpos_shell : (0 : ℝ≥0∞) < ∫⁻ r : ℝ in Ioc (1 / 2 : ℝ) 1,
          ENNReal.ofReal (sphereMeasureFormula n * r ^ (-α i + homDim n - 1)) := by
        rw [setLIntegral_pos_iff (by fun_prop)]
        have hvol_pos : (0 : ℝ≥0∞) < volume (Ioc (1 / 2 : ℝ) 1) := by
          rw [Real.volume_Ioc]; exact ENNReal.ofReal_pos.mpr (by norm_num)
        exact hvol_pos.trans_le (measure_mono fun r hr ↦
          ⟨(ENNReal.ofReal_pos.mpr (mul_pos (sphereMeasureFormula_pos hn)
            (Real.rpow_pos_of_pos (lt_of_le_of_lt (by norm_num) hr.1) _))).ne', hr⟩)
      exact hpos_shell.trans_le (hrad ▸ lintegral_mono_set
        (show S_shell ⊆ B from fun _ hη ↦ hη.2))
    have hi0_fin : (∫⁻ η : HeisenbergGroupN n in B,
        ENNReal.ofReal (HeisenbergGroupN.koranyiNorm η ^ (-α i₀))) < ⊤ := by
      by_contra htop; rw [not_lt, top_le_iff] at htop
      have hprod_ne : (∏ i ∈ Finset.univ.erase i₀, ∫⁻ η : HeisenbergGroupN n in B,
          ENNReal.ofReal (HeisenbergGroupN.koranyiNorm η ^ (-α i))) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hpos_other i).ne'
      have hprod_top : (∏ i : Fin m, ∫⁻ η : HeisenbergGroupN n in B,
          ENNReal.ofReal (HeisenbergGroupN.koranyiNorm η ^ (-α i))) = ⊤ := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), htop,
          ENNReal.top_mul hprod_ne]
      rw [hprod_top] at hprod_fin; exact lt_irrefl ⊤ hprod_fin
    let S_pos : Set (HeisenbergGroupN n) :=
      (HeisenbergGroupN.koranyiNorm : HeisenbergGroupN n → ℝ) ⁻¹' Ioc (0 : ℝ) 1
    have hrad_lt : (∫⁻ r : ℝ in Ioc (0 : ℝ) 1,
        ENNReal.ofReal (sphereMeasureFormula n * r ^ (-α i₀ + homDim n - 1))) < ⊤ := by
      rw [← lintegral_koranyi_radial_set hn measurableSet_Ioc Set.Ioc_subset_Ioi_self (-α i₀)]
      exact (lintegral_mono_set (show S_pos ⊆ B from fun _ hη ↦ hη.2)).trans_lt hi0_fin
    have hint_Ioc : IntegrableOn
        (fun r : ℝ ↦ sphereMeasureFormula n * r ^ (-α i₀ + homDim n - 1)) (Ioc 0 1) volume := by
      refine ⟨(measurable_const.mul (measurable_id.pow_const _)).aestronglyMeasurable, ?_⟩
      rwa [hasFiniteIntegral_iff_ofReal ((ae_restrict_iff' measurableSet_Ioc).mpr
        (Eventually.of_forall fun r hr ↦ mul_nonneg (sphereMeasureFormula_pos hn).le
          (Real.rpow_nonneg hr.1.le _)))]
    have hint_Ioo : IntegrableOn (fun r : ℝ ↦ r ^ (-α i₀ + homDim n - 1)) (Ioo 0 1) volume := by
      have heq_f : (fun r : ℝ ↦ r ^ (-α i₀ + homDim n - 1)) = fun r ↦
          (sphereMeasureFormula n)⁻¹ * (sphereMeasureFormula n * r ^ (-α i₀ + homDim n - 1)) := by
        ext r; field_simp [(sphereMeasureFormula_pos hn).ne']
      exact (integrableOn_Ioc_iff_integrableOn_Ioo).mp (heq_f ▸ hint_Ioc.const_mul _)
    have hexp_gt := (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp hint_Ioo
    linarith
  · intro hα_lt
    refine ⟨(measurable_hilbertIntegrand n m α).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, show (fun y ↦ ‖hilbertIntegrand n m α y‖ₑ) =
        fun y ↦ ENNReal.ofReal (hilbertIntegrand n m α y) by
      ext y; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hilbertIntegrand_nonneg n m α y)],
      lintegral_hilbertIntegrand_eq hn hm hα_pos hα_lt]
    exact ENNReal.ofReal_lt_top

/-- Integrability of `hilbertKernel m e₁ y * ∏ i, |y_i|_h^{-α_i}` for `1 ≤ n`, `1 ≤ m`,
`0 < α_i < Q`, and `|e₁|_h = 1`. -/
theorem integrable_hilbertKernel_extremal {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {e₁ : HeisenbergGroupN n} (he₁ : HeisenbergGroupN.koranyiNorm e₁ = 1)
    {α : Fin m → ℝ} (hα_pos : ∀ i : Fin m, 0 < α i) (hα_lt : ∀ i : Fin m, α i < homDim n) :
    Integrable (fun y : Fin m → HeisenbergGroupN n ↦
      hilbertKernel m e₁ y * ∏ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ (-α i)) volume :=
  (integrable_hilbertIntegrand_iff hn hm he₁ hα_pos).mpr hα_lt

private theorem measurable_hilbertKernel_e1 {n m : ℕ} (hn : 1 ≤ n) :
    Measurable (hilbertKernel m (koranyiUnitE1 hn)) :=
  (((Finset.measurable_sum (Finset.univ : Finset (Fin m)) fun i _ ↦
    (continuous_koranyiNorm_hilb.comp
      (continuous_apply (i : Fin m))).measurable.pow_const (homDim n)).const_add
    (HeisenbergGroupN.koranyiNorm (koranyiUnitE1 hn) ^ homDim n)).pow_const m).inv

/-- Measurability of `heisenbergHilbertOp m f` for any tuple of functions in
`∏ i, H^\infty_{\alpha_i}(\mathbb{H}^n)` (`1 ≤ n`). -/
theorem aestronglyMeasurable_heisenbergHilbertOp {n m : ℕ} (hn : 1 ≤ n)
    {α : Fin m → ℝ} {f : Fin m → HeisenbergGroupN n → ℝ}
    (hf : ∀ i : Fin m, MemHeisenbergWeightedInfty n (α i) (f i)) :
    AEStronglyMeasurable (heisenbergHilbertOp m f) volume := by
  rw [show heisenbergHilbertOp m f = multilinearIntegralOp m (hilbertKernel m) f from
    funext (heisenbergHilbertOp_eq_multilinearIntegralOp m f)]
  exact aestronglyMeasurable_multilinearIntegralOp_of_measurable (measurable_hilbertKernel_e1 hn) hf
    (hilbertKernel_hasDilationReduction m (koranyiNorm_koranyiUnitE1 hn) f)

/-- Boundedness of `heisenbergHilbertOp m` from
`∏_{i=1}^m H^\infty_{\alpha_i}(\mathbb{H}^n)` to `H^\infty_\alpha(\mathbb{H}^n)`
(`arXiv:2304.08755v1`, Section 4 Theorem 5). -/
theorem heisenbergHilbertOp_norm_le {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {α : Fin m → ℝ} (hα_pos : ∀ i : Fin m, 0 < α i) (hα_lt : ∀ i : Fin m, α i < homDim n)
    {f : Fin m → HeisenbergGroupN n → ℝ}
    (hf : ∀ i : Fin m, MemHeisenbergWeightedInfty n (α i) (f i)) :
    MemHeisenbergWeightedInfty n (∑ i : Fin m, α i) (heisenbergHilbertOp m f) ∧
      heisenbergWeightedNorm n (∑ i : Fin m, α i) (heisenbergHilbertOp m f) ≤
        (unitBallVolFormula n ^ m *
          ((∏ i : Fin m, Real.Gamma (1 - α i / homDim n)) *
            Real.Gamma ((∑ i : Fin m, α i) / homDim n)) / Real.Gamma m) *
          ∏ i : Fin m, heisenbergWeightedNorm n (α i) (f i) := by
  have heq : heisenbergHilbertOp m f = multilinearIntegralOp m (hilbertKernel m) f :=
    funext (heisenbergHilbertOp_eq_multilinearIntegralOp m f)
  rw [heq]
  have hK := hilbertKernel_isHomogeneousSphericalKernel m (koranyiNorm_koranyiUnitE1 hn)
  have hint := integrable_hilbertKernel_extremal hn hm (koranyiNorm_koranyiUnitE1 hn) hα_pos hα_lt
  have hbound := multilinearIntegralOp_norm_le (fun y ↦ hK.nonneg _ y)
    (measurable_hilbertKernel_e1 hn) hint hf (hK.hasDilationReduction f)
  rwa [multilinearSharpConst_hilbertKernel_eq (koranyiNorm_koranyiUnitE1 hn),
    hilbertSharpConst_eq hn hm hα_pos hα_lt] at hbound

/-- **Theorem 5 (`arXiv:2304.08755v1`, Section 4, line 410)**:
For `1 ≤ n`, `1 ≤ m`, and `0 < α_i < Q` (`Q = 2n + 2`), the sharp operator norm of the
$m$-linear Hilbert operator `P^{h*}_m` from
`∏_{i=1}^m H^\infty_{\alpha_i}(\mathbb{H}^n)` to `H^\infty_\alpha(\mathbb{H}^n)`
(`\alpha = \sum_{i=1}^m \alpha_i`) equals
`Ω_Q^m * (∏_{i=1}^m Γ(1 - α_i / Q)) Γ(α / Q) / Γ(m)`. -/
theorem heisenbergHilbertOp_sharp_bound {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {α : Fin m → ℝ} (hα_pos : ∀ i : Fin m, 0 < α i) (hα_lt : ∀ i : Fin m, α i < homDim n) :
    sSup { r : ℝ | ∃ f : Fin m → HeisenbergGroupN n → ℝ,
      (∀ i : Fin m, MemHeisenbergWeightedInfty n (α i) (f i) ∧
        heisenbergWeightedNorm n (α i) (f i) = 1) ∧
      r = heisenbergWeightedNorm n (∑ i : Fin m, α i) (heisenbergHilbertOp m f) } =
      unitBallVolFormula n ^ m *
        ((∏ i : Fin m, Real.Gamma (1 - α i / homDim n)) *
          Real.Gamma ((∑ i : Fin m, α i) / homDim n)) / Real.Gamma m := by
  have heq : ∀ f : Fin m → HeisenbergGroupN n → ℝ,
      heisenbergHilbertOp m f = multilinearIntegralOp m (hilbertKernel m) f :=
    fun f ↦ funext (heisenbergHilbertOp_eq_multilinearIntegralOp m f)
  simp_rw [heq]
  have hK := hilbertKernel_isHomogeneousSphericalKernel m (koranyiNorm_koranyiUnitE1 hn)
  have hint := integrable_hilbertKernel_extremal hn hm (koranyiNorm_koranyiUnitE1 hn) hα_pos hα_lt
  rw [multilinearIntegralOp_sharp_bound_of_isHomogeneousSphericalKernel hK
    (measurable_hilbertKernel_e1 hn) hint,
    multilinearSharpConst_hilbertKernel_eq (koranyiNorm_koranyiUnitE1 hn),
    hilbertSharpConst_eq hn hm hα_pos hα_lt]

/-- **Theorem 5 (integrability formulation, `arXiv:2304.08755v1`, Section 4,
lines 404–411)**: stated directly under the finiteness assumption `\mathcal{B}^{h*}_m < ∞`
(`Integrable` of the defining kernel integral at `koranyiUnitE1 hn`). -/
theorem heisenbergHilbertOp_sharp_bound_of_integrable {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {α : Fin m → ℝ} (hα_pos : ∀ i : Fin m, 0 < α i)
    (hint : Integrable (fun y : Fin m → HeisenbergGroupN n ↦
      hilbertKernel m (koranyiUnitE1 hn) y *
        ∏ i : Fin m, HeisenbergGroupN.koranyiNorm (y i) ^ (-α i)) volume) :
    0 < (∑ i : Fin m, α i) ∧
      (∀ f : Fin m → HeisenbergGroupN n → ℝ,
        (∀ i : Fin m, MemHeisenbergWeightedInfty n (α i) (f i)) →
          MemHeisenbergWeightedInfty n (∑ i : Fin m, α i) (heisenbergHilbertOp m f) ∧
          heisenbergWeightedNorm n (∑ i : Fin m, α i) (heisenbergHilbertOp m f) ≤
            (unitBallVolFormula n ^ m *
              ((∏ i : Fin m, Real.Gamma (1 - α i / homDim n)) *
                Real.Gamma ((∑ i : Fin m, α i) / homDim n)) / Real.Gamma m) *
              ∏ i : Fin m, heisenbergWeightedNorm n (α i) (f i)) ∧
      sSup { r : ℝ | ∃ f : Fin m → HeisenbergGroupN n → ℝ,
        (∀ i : Fin m, MemHeisenbergWeightedInfty n (α i) (f i) ∧
          heisenbergWeightedNorm n (α i) (f i) = 1) ∧
        r = heisenbergWeightedNorm n (∑ i : Fin m, α i) (heisenbergHilbertOp m f) } =
        unitBallVolFormula n ^ m *
          ((∏ i : Fin m, Real.Gamma (1 - α i / homDim n)) *
            Real.Gamma ((∑ i : Fin m, α i) / homDim n)) / Real.Gamma m := by
  have hα_lt :=
    (integrable_hilbertIntegrand_iff hn hm (koranyiNorm_koranyiUnitE1 hn) hα_pos).mp hint
  refine ⟨Finset.sum_pos (fun i _ ↦ hα_pos i) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩),
    fun f hf ↦ heisenbergHilbertOp_norm_le hn hm hα_pos hα_lt hf,
    heisenbergHilbertOp_sharp_bound hn hm hα_pos hα_lt⟩

/-- Comparison with the formula printed in `arXiv:2304.08755v1`, Section 4 Theorem 5, line 410:
replacing the true unit Korányi ball volume `unitBallVolFormula n` by `paperUnitBallVolFormula n`
(`= 2 * unitBallVolFormula n`) multiplies `hilbertSharpConst n m α` by `2 ^ m` and strictly
exceeds the true sharp operator norm for all `1 ≤ n`, `1 ≤ m`. -/
theorem paperHilbertConst_eq_two_pow_mul {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {α : Fin m → ℝ} (hα_pos : ∀ i : Fin m, 0 < α i) (hα_lt : ∀ i : Fin m, α i < homDim n) :
    paperUnitBallVolFormula n ^ m *
        ((∏ i : Fin m, Real.Gamma (1 - α i / homDim n)) *
          Real.Gamma ((∑ i : Fin m, α i) / homDim n)) / Real.Gamma m =
      (2 : ℝ) ^ m * hilbertSharpConst n m α ∧
      hilbertSharpConst n m α <
        paperUnitBallVolFormula n ^ m *
          ((∏ i : Fin m, Real.Gamma (1 - α i / homDim n)) *
            Real.Gamma ((∑ i : Fin m, α i) / homDim n)) / Real.Gamma m := by
  have heq : paperUnitBallVolFormula n ^ m *
      ((∏ i : Fin m, Real.Gamma (1 - α i / homDim n)) *
        Real.Gamma ((∑ i : Fin m, α i) / homDim n)) / Real.Gamma m =
      (2 : ℝ) ^ m * hilbertSharpConst n m α := by
    rw [hilbertSharpConst_eq hn hm hα_pos hα_lt, paperUnitBallVolFormula_def, mul_pow]; ring
  refine ⟨heq, ?_⟩; rw [heq]
  have hconst_pos : 0 < hilbertSharpConst n m α := by
    rw [hilbertSharpConst_eq hn hm hα_pos hα_lt]
    exact hilbertConstFormula_pos hn hm hα_pos hα_lt
  have h2m : (1 : ℝ) < (2 : ℝ) ^ m := one_lt_pow₀ one_lt_two (by omega)
  nlinarith

/-- Direct disproof of the sharp constant equality printed in `arXiv:2304.08755v1`, Section 4
Theorem 5, line 410: for all `1 ≤ n`, `1 ≤ m`, and `0 < α_i < Q`, the true sharp operator norm
of `heisenbergHilbertOp m` strictly differs from the formula using `paperUnitBallVolFormula n`
(`2 * Ω_Q`). -/
theorem heisenbergHilbertOp_sharp_bound_ne_paperFormula {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {α : Fin m → ℝ} (hα_pos : ∀ i : Fin m, 0 < α i) (hα_lt : ∀ i : Fin m, α i < homDim n) :
    sSup { r : ℝ | ∃ f : Fin m → HeisenbergGroupN n → ℝ,
      (∀ i : Fin m, MemHeisenbergWeightedInfty n (α i) (f i) ∧
        heisenbergWeightedNorm n (α i) (f i) = 1) ∧
      r = heisenbergWeightedNorm n (∑ i : Fin m, α i) (heisenbergHilbertOp m f) } ≠
      paperUnitBallVolFormula n ^ m *
        ((∏ i : Fin m, Real.Gamma (1 - α i / homDim n)) *
          Real.Gamma ((∑ i : Fin m, α i) / homDim n)) / Real.Gamma m := by
  rw [heisenbergHilbertOp_sharp_bound hn hm hα_pos hα_lt,
    ← hilbertSharpConst_eq hn hm hα_pos hα_lt]
  exact (paperHilbertConst_eq_two_pow_mul hn hm hα_pos hα_lt).2.ne

/-! ### 4. Joint Non-Vacuity Sanity Check (`n = 1`, `m = 2`, `α = ![1, 2]`) -/

/-- Explicit concrete instantiation `(n = 1, m = 2, α = ![1, 2])`: verifies `homDim 1 = 4`,
simultaneous validity of all parameter hypotheses across the Hardy, Hardy–Littlewood–Pólya, and
Hilbert operator theorems (`0 < α_i < Q` and `α_1 + α_2 = 3 < 2 Q`), evaluates
`hlpSharpConst 1 2 ![1, 2] = 16 * π^4 / 9`, and shows that all three sharp constants are finite
and strictly positive. -/
theorem joint_nonvacuity_example :
    let α : Fin 2 → ℝ := ![1, 2]
    homDim 1 = 4 ∧ (∀ i : Fin 2, 0 < α i ∧ α i < homDim 1) ∧
      (∑ i : Fin 2, α i) = 3 ∧ (∑ i : Fin 2, α i) < 2 * homDim 1 ∧
      hlpSharpConst 1 2 α = 16 * Real.pi ^ 4 / 9 ∧
      0 < hlpSharpConst 1 2 α ∧ 0 < hilbertSharpConst 1 2 α ∧
      0 < (2 * homDim 1 ^ 2 / (2 ^ 2 * (2 * homDim 1 - ∑ i : Fin 2, α i))) *
        ((∏ i : Fin 2, Real.Gamma (homDim 1 / 2 - α i / 2)) /
          Real.Gamma (2 * homDim 1 / 2 - (∑ i : Fin 2, α i) / 2)) := by
  dsimp only
  have hQ : homDim 1 = 4 := by rw [homDim_def]; norm_num
  have hα_cond : ∀ i : Fin 2, 0 < (![1, 2] : Fin 2 → ℝ) i ∧ (![1, 2] : Fin 2 → ℝ) i < homDim 1 :=
    fun i ↦ by fin_cases i <;> rw [hQ] <;> norm_num
  have hsum : (∑ i : Fin 2, (![1, 2] : Fin 2 → ℝ) i) = 3 := by simp [Fin.sum_univ_two]; norm_num
  have hvol1 : unitBallVolFormula 1 = Real.pi ^ 2 / 2 := by
    rw [← unitKoranyiBallVol_real_eq le_rfl, unitKoranyiBallVol_real_one]
  have hsphere1 : sphereMeasureFormula 1 = 2 * Real.pi ^ 2 := by
    rw [sphereMeasureFormula_def, hQ, hvol1]; ring
  have hhlp_val : hlpSharpConst 1 2 ![1, 2] = 16 * Real.pi ^ 4 / 9 := by
    rw [hlpSharpConst_two le_rfl (by norm_num) (by rw [hQ]; norm_num)
      (by norm_num) (by rw [hQ]; norm_num), hQ, hsphere1]; ring
  have hhlp_pos : 0 < hlpSharpConst 1 2 ![1, 2] := by
    rw [hhlp_val]; have hpi : 0 < Real.pi ^ 4 := pow_pos Real.pi_pos 4; positivity
  have hhilb_pos : 0 < hilbertSharpConst 1 2 ![1, 2] := by
    rw [hilbertSharpConst_eq le_rfl (by omega : 1 ≤ 2)
      (fun i ↦ (hα_cond i).1) (fun i ↦ (hα_cond i).2)]
    exact hilbertConstFormula_pos le_rfl (by omega : 1 ≤ 2)
      (fun i ↦ (hα_cond i).1) (fun i ↦ (hα_cond i).2)
  have hhardy_pos :
      0 < (2 * homDim 1 ^ 2 / (2 ^ 2 * (2 * homDim 1 - ∑ i : Fin 2, (![1, 2] : Fin 2 → ℝ) i))) *
        ((∏ i : Fin 2, Real.Gamma (homDim 1 / 2 - (![1, 2] : Fin 2 → ℝ) i / 2)) /
          Real.Gamma (2 * homDim 1 / 2 - (∑ i : Fin 2, (![1, 2] : Fin 2 → ℝ) i) / 2)) := by
    rw [hQ, hsum]
    refine mul_pos (by norm_num) (div_pos (Finset.prod_pos fun i _ ↦ Real.Gamma_pos_of_pos ?_)
      (Real.Gamma_pos_of_pos (by norm_num)))
    fin_cases i <;> norm_num
  exact ⟨hQ, hα_cond, hsum, by linarith, hhlp_val, hhlp_pos, hhilb_pos, hhardy_pos⟩

end

end Papers.arxiv_2304_08755
