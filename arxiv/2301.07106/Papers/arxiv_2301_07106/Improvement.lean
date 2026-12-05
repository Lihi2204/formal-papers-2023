module

/- Source paper attribution (adapted work): Tristram de Piro, "Non Oscillatory Functions and A
Fourier Inversion Theorem for Some Functions of Very Moderate Decrease", arXiv:2301.07106
(https://arxiv.org/abs/2301.07106), Copyright © 2023 Tristram de Piro, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/,
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5);
this Lean 4 formalization is an AI-generated adaptation without endorsement by the author. -/

public import Papers.arxiv_2301_07106.Defs
public import Papers.arxiv_2301_07106.L2Fourier

import Papers.arxiv_2301_07106.GeneralizedDecay
import Papers.arxiv_2301_07106.Inversion
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSpace.CompleteOfCompleteLp

/-!
# Improved Everywhere Fourier Inversion Without Non-Oscillatory Assumptions

This module formalizes `\label{improvement}` from Tristram de Piro's paper on non-oscillatory
functions of very moderate decrease. On the canonical $L^2(\mathbb{R}; \mathbb{C})$ Plancherel
Fourier representative `l2Fourier f hf`, both parts of `\label{improvement}` hold
strictly more generally whenever `f` is differentiable with `f` and `deriv f` of very moderate
decrease (`H¹(ℝ)` Plancherel + Cauchy--Schwarz). For completeness, we also record the
corresponding `improperFourier` inversion corollaries under the `riemannlebesgue5new` hypotheses,
together with the non-`L¹` rational witness `x ↦ x / (1 + x²)`.

## Main declarations

* `l2Fourier_deriv_eq_ae`: `(⇑(l2Fourier (deriv f) hf') : ℝ → ℂ) =ᵐ[volume] fun k ↦ (k * I) *
  (⇑(l2Fourier f hf) : ℝ → ℂ) k` whenever `f` is differentiable with `f` and `deriv f` of very
  moderate decrease.
* `improvement`: strictly generalizes both parts of `\label{improvement}`, proving
  `Integrable (⇑(l2Fourier f hf) : ℝ → ℂ)` and everywhere inversion `(f x : ℂ) =
  MeasureTheory.bochnerFourierInv (⇑(l2Fourier f hf) : ℝ → ℂ) x` whenever `f` is differentiable
  with `f` and `deriv f` of very moderate decrease.
* `improvement_part1_improper`, `improvement_part2_improper`: `improperFourier` inversion
  corollaries under the `riemannlebesgue5new` Part 1 and repaired Part 2 hypotheses.
* `improvement_witness_rational`: joint intended-domain witness `x ↦ x / (1 + x²)` with
  `f ∉ L¹(ℝ)`.

## Source correspondence

* `main.tex` (`arXiv:2301.07106`):
  * `\label{improvement}`: `improvement` (strictly generalizes both parts on `l2Fourier f hf`),
    `improvement_part1_improper`, `improvement_part2_improper`.
-/

public section
noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace Papers.arxiv_2301_07106

/-- Integration-by-parts multiplier identity in `L²(ℝ; ℂ)`: for a differentiable function `f`
with `f` and `deriv f` of very moderate decrease, the `L²` Plancherel Fourier transform of
`deriv f` agrees almost everywhere with `k ↦ ((k : ℂ) * Complex.I) * l2Fourier f hf k`. -/
theorem l2Fourier_deriv_eq_ae {f : ℝ → ℝ} (hf_diff : Differentiable ℝ f)
    (hf : IsVeryModerateDecrease f) (hf' : IsVeryModerateDecrease (deriv f)) :
    (⇑(l2Fourier (deriv f) hf') : ℝ → ℂ) =ᵐ[volume]
      fun k : ℝ ↦ ((k : ℂ) * Complex.I) * (⇑(l2Fourier f hf) : ℝ → ℂ) k := by
  let g₁ : ℕ → Lp (α := ℝ) ℂ 2 volume := fun n ↦
    (MeasureTheory.Integrable.memLp_bochnerFourier_two (truncOnIoo_integrable hf (n : ℝ))
      (truncOnIoo_memLp_two hf (n : ℝ))).toLp (MeasureTheory.bochnerFourier (truncOnIoo f (n : ℝ)))
  let g₂ : ℕ → Lp (α := ℝ) ℂ 2 volume := fun n ↦
    (MeasureTheory.Integrable.memLp_bochnerFourier_two (truncOnIoo_integrable hf' (n : ℝ))
      (truncOnIoo_memLp_two hf' (n : ℝ))).toLp
      (MeasureTheory.bochnerFourier (truncOnIoo (deriv f) (n : ℝ)))
  have hg₁ : Tendsto g₁ atTop (𝓝 (l2Fourier f hf)) :=
    (limit hf).2.1.comp tendsto_natCast_atTop_atTop
  have hg₂ : Tendsto g₂ atTop (𝓝 (l2Fourier (deriv f) hf')) :=
    (limit hf').2.1.comp tendsto_natCast_atTop_atTop
  obtain ⟨ns₁, hns₁, hae₁⟩ := (tendstoInMeasure_of_tendsto_Lp hg₁).exists_seq_tendsto_ae
  have hg₂_sub : Tendsto (fun m : ℕ ↦ g₂ (ns₁ m)) atTop (𝓝 (l2Fourier (deriv f) hf')) :=
    hg₂.comp hns₁.tendsto_atTop
  obtain ⟨ns₂, hns₂, hae₂⟩ := (tendstoInMeasure_of_tendsto_Lp hg₂_sub).exists_seq_tendsto_ae
  let ns : ℕ → ℕ := fun m ↦ ns₁ (ns₂ m)
  let R : ℕ → ℝ := fun m ↦ (ns m : ℝ)
  have hns_tend : Tendsto ns atTop atTop := hns₁.tendsto_atTop.comp hns₂.tendsto_atTop
  have hR_tend : Tendsto R atTop atTop := tendsto_natCast_atTop_atTop.comp hns_tend
  have hae_g₁ : ∀ᵐ k ∂volume, ∀ m : ℕ,
      (⇑(g₁ (ns m)) : ℝ → ℂ) k = symmTruncFourier (fun y : ℝ ↦ (f y : ℂ)) (R m) k := by
    refine ae_all_iff.mpr fun m ↦ ?_
    filter_upwards [MemLp.coeFn_toLp (MeasureTheory.Integrable.memLp_bochnerFourier_two
      (truncOnIoo_integrable hf (R m)) (truncOnIoo_memLp_two hf (R m)))] with k hk
    rw [hk, bochnerFourier_truncOnIoo_eq_symmTruncFourier (R m) (Nat.cast_nonneg _) k]
  have hae_g₂ : ∀ᵐ k ∂volume, ∀ m : ℕ,
      (⇑(g₂ (ns m)) : ℝ → ℂ) k =
        symmTruncFourier (fun y : ℝ ↦ ((deriv f y : ℝ) : ℂ)) (R m) k := by
    refine ae_all_iff.mpr fun m ↦ ?_
    filter_upwards [MemLp.coeFn_toLp (MeasureTheory.Integrable.memLp_bochnerFourier_two
      (truncOnIoo_integrable hf' (R m)) (truncOnIoo_memLp_two hf' (R m)))] with k hk
    rw [hk, bochnerFourier_truncOnIoo_eq_symmTruncFourier (R m) (Nat.cast_nonneg _) k]
  filter_upwards [hae₁, hae₂, hae_g₁, hae_g₂] with k hk₁ hk₂ hkg₁ hkg₂
  have htend₁ : Tendsto (fun m : ℕ ↦ symmTruncFourier (fun y : ℝ ↦ (f y : ℂ)) (R m) k) atTop
      (𝓝 ((⇑(l2Fourier f hf) : ℝ → ℂ) k)) := by
    have hcomp : Tendsto (fun m : ℕ ↦ (⇑(g₁ (ns m)) : ℝ → ℂ) k) atTop
        (𝓝 ((⇑(l2Fourier f hf) : ℝ → ℂ) k)) :=
      hk₁.comp hns₂.tendsto_atTop
    have heq : (fun m : ℕ ↦ (⇑(g₁ (ns m)) : ℝ → ℂ) k) =
        fun m : ℕ ↦ symmTruncFourier (fun y : ℝ ↦ (f y : ℂ)) (R m) k :=
      funext hkg₁
    rwa [heq] at hcomp
  have htend₂ : Tendsto
      (fun m : ℕ ↦ symmTruncFourier (fun y : ℝ ↦ ((deriv f y : ℝ) : ℂ)) (R m) k) atTop
      (𝓝 ((⇑(l2Fourier (deriv f) hf') : ℝ → ℂ) k)) := by
    have heq : (fun m : ℕ ↦ (⇑(g₂ (ns m)) : ℝ → ℂ) k) =
        fun m : ℕ ↦ symmTruncFourier (fun y : ℝ ↦ ((deriv f y : ℝ) : ℂ)) (R m) k :=
      funext hkg₂
    rwa [heq] at hk₂
  have hbdry : Tendsto (fun m : ℕ ↦
      ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) •
        ((f (R m) : ℂ) * Complex.exp (-(R m * k : ℂ) * Complex.I) -
          (f (-R m) : ℂ) * Complex.exp (-((-R m : ℝ) * k : ℂ) * Complex.I)))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let c₀ : ℝ := (2 * Real.pi) ^ (-(1 / 2 : ℝ))
    have hc₀_nn : 0 ≤ c₀ := by positivity
    refine squeeze_zero (g := fun m : ℕ ↦ c₀ * (|f (R m)| + |f (-R m)|))
      (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) ?_
    · rw [norm_smul, Real.norm_of_nonneg hc₀_nn]
      have hnorm_exp : ∀ x : ℝ, ‖Complex.exp (-(x * k : ℂ) * Complex.I)‖ = 1 := fun x ↦ by
        rw [show -(x * k : ℂ) * Complex.I = (((-(x * k) : ℝ) : ℂ) * Complex.I) by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      refine mul_le_mul_of_nonneg_left ?_ hc₀_nn
      calc ‖(f (R m) : ℂ) * Complex.exp (-(R m * k : ℂ) * Complex.I) -
              (f (-R m) : ℂ) * Complex.exp (-((-R m : ℝ) * k : ℂ) * Complex.I)‖
            ≤ ‖(f (R m) : ℂ) * Complex.exp (-(R m * k : ℂ) * Complex.I)‖ +
                ‖(f (-R m) : ℂ) * Complex.exp (-((-R m : ℝ) * k : ℂ) * Complex.I)‖ :=
              norm_sub_le _ _
        _ = |f (R m)| + |f (-R m)| := by
            simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, hnorm_exp, mul_one]
    · have htop : Tendsto (fun m : ℕ ↦ |f (R m)|) atTop (𝓝 0) := by
        simpa [Real.norm_eq_abs] using (hf.tendsto_zero_atTop.comp hR_tend).abs
      have hbot : Tendsto (fun m : ℕ ↦ |f (-R m)|) atTop (𝓝 0) := by
        have hb : Tendsto (fun m : ℕ ↦ f (-R m)) atTop (𝓝 0) :=
          hf.tendsto_zero_atBot.comp (tendsto_neg_atTop_atBot.comp hR_tend)
        simpa [Real.norm_eq_abs] using hb.abs
      simpa using (tendsto_const_nhds (x := c₀)).mul (htop.add hbot)
  have htend_rhs : Tendsto
      (fun m : ℕ ↦ symmTruncFourier (fun y : ℝ ↦ ((deriv f y : ℝ) : ℂ)) (R m) k) atTop
      (𝓝 (0 + ((k : ℂ) * Complex.I) * (⇑(l2Fourier f hf) : ℝ → ℂ) k)) := by
    have heq : (fun m : ℕ ↦ symmTruncFourier (fun y : ℝ ↦ ((deriv f y : ℝ) : ℂ)) (R m) k) =
        fun m : ℕ ↦
          ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) •
            ((f (R m) : ℂ) * Complex.exp (-(R m * k : ℂ) * Complex.I) -
              (f (-R m) : ℂ) * Complex.exp (-((-R m : ℝ) * k : ℂ) * Complex.I)) +
            ((k : ℂ) * Complex.I) * symmTruncFourier (fun y : ℝ ↦ (f y : ℂ)) (R m) k := by
      ext m
      exact symmTruncFourier_deriv_ibp (fun x ↦ (hf_diff x).hasDerivAt) hf'.continuous (R m) k
    rw [heq]
    exact hbdry.add ((tendsto_const_nhds (x := (k : ℂ) * Complex.I)).mul htend₁)
  have heq_lim := tendsto_nhds_unique htend₂ htend_rhs
  simpa using heq_lim

/-- **Lemma `improvement`** (`main.tex`,
strictly generalized on the canonical $L^2(\mathbb{R}; \mathbb{C})$ representative `l2Fourier f hf`
from `\label{ae}`): if `f : ℝ → ℝ` is differentiable and both `f` and `deriv f` are of very
moderate decrease, then `l2Fourier f hf ∈ L¹(ℝ; ℂ)` and
`(f x : ℂ) = bochnerFourierInv (⇑(l2Fourier f hf)) x` for every `x : ℝ`.
(This strictly generalizes both parts of `\label{improvement}` without needing `f ∈ C³(ℝ)`, decay
or boundedness of higher derivatives, or oscillation of `deriv f`.) -/
theorem improvement {f : ℝ → ℝ} (hf_diff : Differentiable ℝ f)
    (hf : IsVeryModerateDecrease f) (hf' : IsVeryModerateDecrease (deriv f)) :
    Integrable (⇑(l2Fourier f hf) : ℝ → ℂ) ∧
      ∀ x : ℝ, (f x : ℂ) = MeasureTheory.bochnerFourierInv (⇑(l2Fourier f hf) : ℝ → ℂ) x := by
  let F : ℝ → ℂ := ⇑(l2Fourier f hf)
  let F' : ℝ → ℂ := ⇑(l2Fourier (deriv f) hf')
  have hsum_mem : MemLp (fun k : ℝ ↦ F k + F' k) 2 := by
    have hadd : MemLp (⇑(l2Fourier f hf + l2Fourier (deriv f) hf') : ℝ → ℂ) 2 :=
      Lp.memLp (l2Fourier f hf + l2Fourier (deriv f) hf')
    exact hadd.ae_eq (Lp.coeFn_add (l2Fourier f hf) (l2Fourier (deriv f) hf'))
  have hsum_sq_int : Integrable (fun k : ℝ ↦ ‖F k + F' k‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hsum_mem.aestronglyMeasurable).mp hsum_mem
  have hdom_int : Integrable (fun k : ℝ ↦ (1 / 2 : ℝ) * ((1 + k ^ 2)⁻¹ + ‖F k + F' k‖ ^ 2)) :=
    (integrable_inv_one_add_sq.add hsum_sq_int).const_mul (1 / 2 : ℝ)
  have hint_F : Integrable F := by
    refine hdom_int.mono' (Lp.aestronglyMeasurable (l2Fourier f hf)) ?_
    filter_upwards [l2Fourier_deriv_eq_ae hf_diff hf hf'] with k hk_deriv
    have hnorm_sq : ‖(1 : ℂ) + (k : ℂ) * Complex.I‖ ^ 2 = 1 + k ^ 2 := by
      rw [Complex.sq_norm]
      have hre : ((1 : ℂ) + (k : ℂ) * Complex.I).re = 1 := by simp
      have him : ((1 : ℂ) + (k : ℂ) * Complex.I).im = k := by simp
      simp [Complex.normSq_apply, hre, him]
      ring
    have hpos : 0 < 1 + k ^ 2 := by positivity
    have hne : (1 : ℂ) + (k : ℂ) * Complex.I ≠ 0 := by
      intro h0
      rw [h0, norm_zero, zero_pow two_ne_zero] at hnorm_sq
      linarith
    have hmul_eq : F k + F' k = ((1 : ℂ) + (k : ℂ) * Complex.I) * F k := by
      dsimp [F, F']
      rw [hk_deriv]
      ring
    have hF_eq : F k = ((1 : ℂ) + (k : ℂ) * Complex.I)⁻¹ * (F k + F' k) := by
      rw [hmul_eq, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    have hnorm_F : ‖F k‖ = ‖(1 : ℂ) + (k : ℂ) * Complex.I‖⁻¹ * ‖F k + F' k‖ := by
      conv_lhs => rw [hF_eq, norm_mul, norm_inv]
    rw [hnorm_F]
    let a : ℝ := ‖(1 : ℂ) + (k : ℂ) * Complex.I‖⁻¹
    let b : ℝ := ‖F k + F' k‖
    have ha_sq : a ^ 2 = (1 + k ^ 2)⁻¹ := by
      dsimp [a]
      rw [inv_pow, hnorm_sq]
    have hamgm : 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (a - b)]
    change a * b ≤ (1 / 2 : ℝ) * ((1 + k ^ 2)⁻¹ + b ^ 2)
    rw [← ha_sq]
    linarith
  have hfC_cont : Continuous (fun x : ℝ ↦ (f x : ℂ)) := Complex.continuous_ofReal.comp hf.continuous
  have hfC₂ : MemLp (fun x : ℝ ↦ (f x : ℂ)) 2 := hf.memLp_two_ofReal_complex
  have hF_mem : MemLp F 2 := Lp.memLp (l2Fourier f hf)
  have hF_toLp : hF_mem.toLp F = l2Fourier f hf :=
    Lp.ext_iff.mpr (MemLp.coeFn_toLp hF_mem)
  have hsymm_eq : (MeasureTheory.Lp.bochnerPlancherelEquiv ℝ ℂ).symm (hF_mem.toLp F) =
      hfC₂.toLp (fun x : ℝ ↦ (f x : ℂ)) := by
    rw [hF_toLp]
    exact bochnerPlancherelEquiv_symm_l2Fourier hf
  have hae_inv1 :
      (⇑((MeasureTheory.Lp.bochnerPlancherelEquiv ℝ ℂ).symm (hF_mem.toLp F)) : ℝ → ℂ) =ᵐ[volume]
        MeasureTheory.bochnerFourierInv F :=
    hint_F.coeFn_bochnerPlancherelEquiv_symm_toLp hF_mem
  have hae_inv2 :
      (⇑((MeasureTheory.Lp.bochnerPlancherelEquiv ℝ ℂ).symm (hF_mem.toLp F)) : ℝ → ℂ) =ᵐ[volume]
        fun x : ℝ ↦ (f x : ℂ) := by
    rw [hsymm_eq]
    exact hfC₂.coeFn_toLp
  have hae_fx : (fun x : ℝ ↦ (f x : ℂ)) =ᵐ[volume] MeasureTheory.bochnerFourierInv F :=
    hae_inv2.symm.trans hae_inv1
  have hfun_eq : (fun x : ℝ ↦ (f x : ℂ)) = MeasureTheory.bochnerFourierInv F :=
    Measure.eq_of_ae_eq hae_fx hfC_cont (continuous_bochnerFourierInv hint_F)
  exact ⟨hint_F, fun x ↦ congrFun hfun_eq x⟩

private lemma bochnerFourierInv_congr_ae {g₁ g₂ : ℝ → ℂ} (hae : g₁ =ᵐ[volume] g₂) (x : ℝ) :
    MeasureTheory.bochnerFourierInv g₁ x = MeasureTheory.bochnerFourierInv g₂ x := by
  rw [MeasureTheory.bochnerFourierInv_eq_bochnerFourier_neg,
    MeasureTheory.bochnerFourierInv_eq_bochnerFourier_neg,
    MeasureTheory.bochnerFourier_def, MeasureTheory.bochnerFourier_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hae] with k hk
  rw [hk]

/-- Corollary of `improvement` and `riemannlebesgue5new_part1` stating everywhere Fourier inversion
directly in terms of `improperFourier f` under the `C²` decay hypotheses of Part 1. -/
theorem improvement_part1_improper {f : ℝ → ℝ} (hf_cd : ContDiff ℝ 2 f)
    (hf : IsVeryModerateDecrease f) (hf' : IsVeryModerateDecrease (deriv f))
    (hf'' : IsModerateDecrease (iteratedDeriv 2 f)) :
    Integrable (fun k : ℝ ↦ improperFourier (fun y : ℝ ↦ (f y : ℂ)) k) ∧
      ∀ x : ℝ, (f x : ℂ) =
        MeasureTheory.bochnerFourierInv
          (fun k : ℝ ↦ improperFourier (fun y : ℝ ↦ (f y : ℂ)) k) x := by
  obtain ⟨himp, _, hint⟩ := riemannlebesgue5new_part1 hf_cd hf hf' hf''
  have hf_diff : Differentiable ℝ f := hf_cd.differentiable (by norm_num)
  have hae := improperFourier_eq_l2Fourier_ae_of_tendsto hf fun k hk ↦ (himp k hk).1
  have ⟨_, hinv⟩ := improvement hf_diff hf hf'
  exact ⟨hint, fun x ↦ (hinv x).trans (bochnerFourierInv_congr_ae hae.symm x)⟩

/-- Corollary of `improvement` and `riemannlebesgue5new_part2` stating everywhere Fourier
inversion directly in terms of `improperFourier f` under the repaired `C¹` oscillatory
hypotheses of Part 2. -/
theorem improvement_part2_improper {f : ℝ → ℝ} (hf_cd : ContDiff ℝ 1 f)
    (hf : IsVeryModerateDecrease f) (hf'_mod : IsModerateDecrease (deriv f))
    (hf'_osc : IsOscillatory (deriv f)) :
    Integrable (fun k : ℝ ↦ improperFourier (fun y : ℝ ↦ (f y : ℂ)) k) ∧
      ∀ x : ℝ, (f x : ℂ) =
        MeasureTheory.bochnerFourierInv
          (fun k : ℝ ↦ improperFourier (fun y : ℝ ↦ (f y : ℂ)) k) x := by
  obtain ⟨himp, _, hint⟩ := riemannlebesgue5new_part2 hf_cd hf hf'_mod hf'_osc
  have hf_diff : Differentiable ℝ f := hf_cd.differentiable one_ne_zero
  have hae := improperFourier_eq_l2Fourier_ae_of_tendsto hf himp
  have ⟨_, hinv⟩ := improvement hf_diff hf hf'_mod.isVeryModerateDecrease
  exact ⟨hint, fun x ↦ (hinv x).trans (bochnerFourierInv_congr_ae hae.symm x)⟩

private def ratWitnessInv (x : ℝ) : ℝ := x / (1 + x ^ 2)

private lemma ratWitnessInv_diff : Differentiable ℝ ratWitnessInv :=
  differentiable_id.div ((differentiable_const (1 : ℝ)).add (differentiable_id.pow 2))
    fun x ↦ by positivity

private lemma ratWitnessInv_deriv :
    deriv ratWitnessInv = fun x : ℝ ↦ (1 - x ^ 2) / (1 + x ^ 2) ^ 2 := by
  ext x
  have hnum : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id x
  have hden : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * x) x := by
    have h1 := hasDerivAt_const x (1 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    convert h1.add h2 using 1
    ring
  have hdiv := hnum.div hden (by positivity : 1 + x ^ 2 ≠ 0)
  have hfn : ratWitnessInv = (fun t : ℝ ↦ t) / (fun t : ℝ ↦ 1 + t ^ 2) := rfl
  rw [hfn, hdiv.deriv]
  ring

private lemma ratWitnessInv_vmd : IsVeryModerateDecrease ratWitnessInv := by
  refine ⟨ratWitnessInv_diff.continuous, 1, zero_lt_one, fun x hx ↦ ?_⟩
  have hx_pos : 0 < |x| := zero_lt_one.trans hx
  rw [ratWitnessInv, abs_div, abs_of_pos (by positivity : 0 < 1 + x ^ 2),
    div_le_div_iff₀ (by positivity) hx_pos, ← sq_abs]
  nlinarith [sq_nonneg |x|]

private lemma ratWitnessInv_deriv_vmd : IsVeryModerateDecrease (deriv ratWitnessInv) := by
  have hcont : Continuous (deriv ratWitnessInv) := by
    rw [ratWitnessInv_deriv]
    exact Continuous.div (by fun_prop) (by fun_prop) fun x ↦ by positivity
  refine ⟨hcont, 1, zero_lt_one, fun x hx ↦ ?_⟩
  have hx_pos : 0 < |x| := zero_lt_one.trans hx
  have h1x : 1 < x ^ 2 := by rw [← sq_abs]; exact one_lt_pow₀ hx (by norm_num)
  rw [ratWitnessInv_deriv, abs_div, abs_of_pos (by positivity : 0 < (1 + x ^ 2) ^ 2),
    div_le_div_iff₀ (by positivity) hx_pos]
  have habs_le : |1 - x ^ 2| ≤ x ^ 2 := by rw [abs_of_neg (by linarith)]; linarith
  have h1 : |x| ≤ 1 + x ^ 2 := by nlinarith [sq_abs x, sq_nonneg (|x| - 1)]
  calc |1 - x ^ 2| * |x| ≤ x ^ 2 * (1 + x ^ 2) :=
        mul_le_mul habs_le h1 (abs_nonneg _) (by positivity)
    _ ≤ 1 * (1 + x ^ 2) ^ 2 := by nlinarith [sq_nonneg x]

private lemma ratWitnessInv_not_integrable : ¬ Integrable ratWitnessInv := by
  intro hint
  have hlog : ∀ N : ℕ, 1 ≤ N →
      (1 / 2 : ℝ) * Real.log (1 + (N : ℝ) ^ 2) ≤ ∫ x : ℝ, |ratWitnessInv x| := by
    intro N _
    have hint_on : IntegrableOn ratWitnessInv (Set.Ioc 0 (N : ℝ)) volume := hint.integrableOn
    have hle1 : ∫ x in (0 : ℝ)..(N : ℝ), ratWitnessInv x ≤ ∫ x : ℝ, |ratWitnessInv x| := by
      rw [intervalIntegral.integral_of_le (by positivity)]
      calc ∫ x in Set.Ioc 0 (N : ℝ), ratWitnessInv x
          ≤ ∫ x in Set.Ioc 0 (N : ℝ), |ratWitnessInv x| :=
            setIntegral_mono_on hint_on hint.abs.integrableOn measurableSet_Ioc
              fun x _ ↦ le_abs_self _
        _ ≤ ∫ x : ℝ, |ratWitnessInv x| :=
            setIntegral_le_integral hint.abs (.of_forall fun _ ↦ abs_nonneg _)
    let G : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * Real.log (1 + x ^ 2)
    have hG : ∀ x ∈ Set.uIcc (0 : ℝ) (N : ℝ), HasDerivAt G (ratWitnessInv x) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * x) x := by
        convert (hasDerivAt_const x (1 : ℝ)).add (by simpa using hasDerivAt_pow 2 x) using 1
        ring
      convert (h1.log (by positivity : 1 + x ^ 2 ≠ 0)).const_mul (1 / 2 : ℝ) using 1
      dsimp [ratWitnessInv]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG
      (ratWitnessInv_diff.continuous.intervalIntegrable 0 (N : ℝ))] at hle1
    simpa [G] using hle1
  have htend : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) * Real.log (1 + (N : ℝ) ^ 2)) atTop atTop :=
    Tendsto.const_mul_atTop (by positivity) (Real.tendsto_log_atTop.comp
      (tendsto_const_nhds.add_atTop
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)))
  obtain ⟨N, hNgt, hN1⟩ := ((htend.eventually_gt_atTop (∫ x : ℝ, |ratWitnessInv x|)).and
    (eventually_ge_atTop 1)).exists
  linarith [hlog N hN1, hNgt]

/-- Explicit non-`L¹` joint intended-domain witness `f(x) = x / (1 + x²)` satisfying every
hypothesis of `improvement` (`f ∉ L¹(ℝ)`, `f ∈ C¹`, `f` and `deriv f` of very moderate decrease),
yielding `l2Fourier f hf ∈ L¹(ℝ; ℂ)` and everywhere Fourier inversion. -/
theorem improvement_witness_rational :
    let f : ℝ → ℝ := fun x ↦ x / (1 + x ^ 2)
    ∃ (hf : IsVeryModerateDecrease f),
      Differentiable ℝ f ∧ IsVeryModerateDecrease (deriv f) ∧ ¬ Integrable f ∧
        Integrable (⇑(l2Fourier f hf) : ℝ → ℂ) ∧
        ∀ x : ℝ, (f x : ℂ) = MeasureTheory.bochnerFourierInv (⇑(l2Fourier f hf) : ℝ → ℂ) x :=
  have ⟨hint, hinv⟩ := improvement ratWitnessInv_diff ratWitnessInv_vmd ratWitnessInv_deriv_vmd
  ⟨ratWitnessInv_vmd, ratWitnessInv_diff, ratWitnessInv_deriv_vmd,
    ratWitnessInv_not_integrable, hint, hinv⟩

end Papers.arxiv_2301_07106
