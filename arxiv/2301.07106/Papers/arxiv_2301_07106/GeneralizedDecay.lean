module

/- Source paper attribution (adapted work): Tristram de Piro, "Non Oscillatory Functions and A
Fourier Inversion Theorem for Some Functions of Very Moderate Decrease", arXiv:2301.07106
(https://arxiv.org/abs/2301.07106), Copyright © 2023 Tristram de Piro, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/,
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5);
this Lean 4 formalization is an AI-generated adaptation without endorsement by the author. -/

public import Papers.arxiv_2301_07106.Defs

import Papers.arxiv_2301_07106.OscillatoryBounds
import Papers.arxiv_2301_07106.Inversion
import Papers.arxiv_2301_07106.L2Fourier
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Generalized Riemann--Lebesgue Decay Criteria

This module formalizes the two generalized Riemann--Lebesgue decay criteria: Part 1 under `C²(ℝ)`
with `f''` of moderate decrease, and the repaired Part 2 under `C¹(ℝ)` with `deriv f` oscillatory
and of moderate decrease.

## Main declarations

* `riemannlebesgue5new_part1`: `O(1 / |k|²)` Fourier decay and `L¹` integrability of
  `improperFourier f` under `C²`, very moderate decrease of `f` and `deriv f`, and moderate
  decrease of `iteratedDeriv 2 f`.
* `riemannlebesgue5new_part2`: repaired oscillatory-derivative criterion assuming
  `IsModerateDecrease (deriv f)`, yielding improper Fourier existence, `O(1 / |k|²)` decay, and
  `L¹` integrability.

## Source correspondence

* `main.tex` (`arXiv:2301.07106`):
  * `\label{riemannlebesgue5new}`: `riemannlebesgue5new_part1`, `riemannlebesgue5new_part2`
    (repaired).

## Formalization Notes

* `\label{riemannlebesgue5new}` Part 2 (`main.tex`,
  lines 877--882): the hypothesis "`df / dx` of very moderate decrease and oscillatory" is
  insufficient for `df / dx ∈ L¹(ℝ)` and improper-Fourier existence (see
  `erratum_riemannlebesgue5new_part2_counterexample` in
  `Papers.arxiv_2301_07106.ErrataOscillatoryWitness`). Strengthening decay of `deriv f` to
  `IsModerateDecrease (deriv f)` restores `deriv f ∈ L¹(ℝ)` and the `O(1 / |k|²)` estimate
  (`riemannlebesgue5new_part2`).
-/

public section
noncomputable section

open MeasureTheory Filter
open scoped Topology InnerProductSpace

namespace Papers.arxiv_2301_07106

private lemma improperFourier_of_deriv_hasImproperFourierAt {f f' : ℝ → ℝ}
    (hf_deriv : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hf : IsVeryModerateDecrease f) (hf'_cont : Continuous f')
    {k : ℝ} (hk : k ≠ 0) {L' : ℂ}
    (hf'_imp : HasImproperFourierAt (fun y : ℝ ↦ (f' y : ℂ)) k L') :
    HasImproperFourierAt (fun y : ℝ ↦ (f y : ℂ)) k ((((k : ℂ) * Complex.I)⁻¹) * L') ∧
      improperFourier (fun y : ℝ ↦ (f y : ℂ)) k = (((k : ℂ) * Complex.I)⁻¹) * L' := by
  have hbd_zero : Tendsto (fun r : ℝ ↦
      ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) •
        ((f r : ℂ) * Complex.exp (-(r * k : ℂ) * Complex.I) -
          (f (-r) : ℂ) * Complex.exp (-((-r : ℝ) * k : ℂ) * Complex.I))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let c₀ : ℝ := (2 * Real.pi) ^ (-(1 / 2 : ℝ))
    have hc₀_nn : 0 ≤ c₀ := by positivity
    refine squeeze_zero (g := fun r : ℝ ↦ c₀ * (|f r| + |f (-r)|))
      (fun _ ↦ norm_nonneg _) (fun r ↦ ?_) ?_
    · rw [norm_smul, Real.norm_of_nonneg hc₀_nn]
      have hnorm_exp : ∀ x : ℝ, ‖Complex.exp (-(x * k : ℂ) * Complex.I)‖ = 1 := fun x ↦ by
        rw [show -(x * k : ℂ) * Complex.I = (((-(x * k) : ℝ) : ℂ) * Complex.I) by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      refine mul_le_mul_of_nonneg_left ?_ hc₀_nn
      calc ‖(f r : ℂ) * Complex.exp (-(r * k : ℂ) * Complex.I) -
              (f (-r) : ℂ) * Complex.exp (-((-r : ℝ) * k : ℂ) * Complex.I)‖
            ≤ ‖(f r : ℂ) * Complex.exp (-(r * k : ℂ) * Complex.I)‖ +
                ‖(f (-r) : ℂ) * Complex.exp (-((-r : ℝ) * k : ℂ) * Complex.I)‖ := norm_sub_le _ _
        _ = |f r| + |f (-r)| := by
            simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, hnorm_exp, mul_one]
    · have h1 : Tendsto (fun r : ℝ ↦ |f r|) atTop (𝓝 0) := by
        simpa [Real.norm_eq_abs] using hf.tendsto_zero_atTop.abs
      have h2 : Tendsto (fun r : ℝ ↦ |f (-r)|) atTop (𝓝 0) := by
        have hbot : Tendsto (fun r : ℝ ↦ f (-r)) atTop (𝓝 0) :=
          hf.tendsto_zero_atBot.comp tendsto_neg_atTop_atBot
        simpa [Real.norm_eq_abs] using hbot.abs
      simpa using (tendsto_const_nhds (x := c₀)).mul (h1.add h2)
  have h_ik_ne : (k : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hk) Complex.I_ne_zero
  have hdiff : Tendsto (fun r : ℝ ↦
      ((k : ℂ) * Complex.I) * symmTruncFourier (fun y : ℝ ↦ (f y : ℂ)) r k) atTop (𝓝 L') := by
    have heq : (fun r : ℝ ↦ ((k : ℂ) * Complex.I) * symmTruncFourier (fun y : ℝ ↦ (f y : ℂ)) r k) =
        fun r : ℝ ↦ symmTruncFourier (fun y : ℝ ↦ (f' y : ℂ)) r k -
          ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) •
            ((f r : ℂ) * Complex.exp (-(r * k : ℂ) * Complex.I) -
              (f (-r) : ℂ) * Complex.exp (-((-r : ℝ) * k : ℂ) * Complex.I)) := by
      ext r
      rw [symmTruncFourier_deriv_ibp hf_deriv hf'_cont r k]
      ring
    rw [heq]
    rw [hasImproperFourierAt_def] at hf'_imp
    simpa using hf'_imp.sub hbd_zero
  have himp : HasImproperFourierAt (fun y : ℝ ↦ (f y : ℂ)) k ((((k : ℂ) * Complex.I)⁻¹) * L') := by
    rw [hasImproperFourierAt_def]
    have hmul := (tendsto_const_nhds (x := ((k : ℂ) * Complex.I)⁻¹)).mul hdiff
    have heq : (fun r : ℝ ↦ ((k : ℂ) * Complex.I)⁻¹ *
          (((k : ℂ) * Complex.I) * symmTruncFourier (fun y : ℝ ↦ (f y : ℂ)) r k)) =
        fun r : ℝ ↦ symmTruncFourier (fun y : ℝ ↦ (f y : ℂ)) r k := by
      ext r
      rw [← mul_assoc, inv_mul_cancel₀ h_ik_ne, one_mul]
    rw [← heq]
    exact hmul
  exact ⟨himp, himp.eq_improperFourier.symm⟩

private lemma bochnerFourier_deriv_eq_improperFourier {f f' : ℝ → ℝ}
    (hf_deriv : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hf : IsVeryModerateDecrease f) (hf'_cont : Continuous f') (hf'_int : Integrable f')
    {k : ℝ} (hk : k ≠ 0) :
    HasImproperFourierAt (fun y : ℝ ↦ (f y : ℂ)) k
        ((((k : ℂ) * Complex.I)⁻¹) * MeasureTheory.bochnerFourier (fun y : ℝ ↦ (f' y : ℂ)) k) ∧
      improperFourier (fun y : ℝ ↦ (f y : ℂ)) k =
        (((k : ℂ) * Complex.I)⁻¹) * MeasureTheory.bochnerFourier (fun y : ℝ ↦ (f' y : ℂ)) k :=
  improperFourier_of_deriv_hasImproperFourierAt hf_deriv hf hf'_cont hk
    (hasImproperFourierAt_bochnerFourier_of_integrable
      (Complex.ofRealCLM.integrable_comp hf'_int) k)

private lemma norm_bochnerFourier_le_const (g : ℝ → ℝ) :
    ∃ G > 0, ∀ k : ℝ, ‖MeasureTheory.bochnerFourier (fun y : ℝ ↦ (g y : ℂ)) k‖ ≤ G := by
  let c₀ : ℝ := (2 * Real.pi) ^ (-(1 / 2 : ℝ))
  have hc₀_pos : 0 < c₀ := by positivity
  have hint_nn : 0 ≤ ∫ y : ℝ, |g y| := integral_nonneg fun _ ↦ abs_nonneg _
  refine ⟨c₀ * ((∫ y : ℝ, |g y|) + 1), mul_pos hc₀_pos (by linarith), fun k ↦ ?_⟩
  rw [MeasureTheory.bochnerFourier_def, Module.finrank_self, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  have hnorm : ‖∫ x : ℝ, Complex.exp (-(⟪x, k⟫_ℝ : ℂ) * Complex.I) • (g x : ℂ)‖ ≤
      ∫ y : ℝ, |g y| := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    have hne : ‖Complex.exp (-(⟪x, k⟫_ℝ : ℂ) * Complex.I)‖ = 1 := by
      rw [show -(⟪x, k⟫_ℝ : ℂ) * Complex.I = (((-(⟪x, k⟫_ℝ) : ℝ) : ℂ) * Complex.I) by
        push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    dsimp only
    rw [norm_smul, hne, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hc : (2 * Real.pi) ^ (-(1 : ℝ) / 2) = c₀ := by
    dsimp [c₀]; norm_num
  simpa only [Nat.cast_one, hc] using
    mul_le_mul_of_nonneg_left (hnorm.trans (by linarith)) hc₀_pos.le

/-- **Lemma `riemannlebesgue5new`, Part 1** (`main.tex`,
`\label{riemannlebesgue5new}` lines 870--875):
if `f ∈ C²(ℝ)` has `f` and `deriv f` of very moderate decrease and `iteratedDeriv 2 f` of
moderate decrease, then `improperFourier f k` exists for every `k ≠ 0`, satisfies
`‖improperFourier f k‖ ≤ G / |k|²` for all `k ≠ 0` (in particular for `|k| > 1`), and
`improperFourier f ∈ L¹(ℝ; ℂ)`. -/
theorem riemannlebesgue5new_part1 {f : ℝ → ℝ} (hf_cd : ContDiff ℝ 2 f)
    (hf : IsVeryModerateDecrease f) (hf' : IsVeryModerateDecrease (deriv f))
    (hf'' : IsModerateDecrease (iteratedDeriv 2 f)) :
    (∀ k : ℝ, k ≠ 0 →
      HasImproperFourierAt (fun y : ℝ ↦ (f y : ℂ)) k (improperFourier (fun y : ℝ ↦ (f y : ℂ)) k) ∧
      HasImproperFourierAt (fun y : ℝ ↦ ((deriv f y : ℝ) : ℂ)) k
        (improperFourier (fun y : ℝ ↦ ((deriv f y : ℝ) : ℂ)) k)) ∧
    (∃ G > 0, ∀ k : ℝ, k ≠ 0 → ‖improperFourier (fun y : ℝ ↦ (f y : ℂ)) k‖ ≤ G / |k| ^ 2) ∧
    Integrable (fun k : ℝ ↦ improperFourier (fun y : ℝ ↦ (f y : ℂ)) k) := by
  have hf_diff : Differentiable ℝ f := hf_cd.differentiable (by norm_num)
  have hf'_cd : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf_cd).2.2
  have hf'_diff : Differentiable ℝ (deriv f) := hf'_cd.differentiable one_ne_zero
  have hf''_eq : deriv (deriv f) = iteratedDeriv 2 f := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hf''_int : Integrable (iteratedDeriv 2 f) := hf''.integrable
  have hf'_deriv_at : ∀ x : ℝ, HasDerivAt (deriv f) (iteratedDeriv 2 f x) x := fun x ↦ by
    rw [← hf''_eq]
    exact (hf'_diff x).hasDerivAt
  have hf'_imp_eq : ∀ k : ℝ, k ≠ 0 →
      HasImproperFourierAt (fun y : ℝ ↦ ((deriv f y : ℝ) : ℂ)) k
        ((((k : ℂ) * Complex.I)⁻¹) *
          MeasureTheory.bochnerFourier (fun y : ℝ ↦ ((iteratedDeriv 2 f y : ℝ) : ℂ)) k) ∧
      improperFourier (fun y : ℝ ↦ ((deriv f y : ℝ) : ℂ)) k =
        (((k : ℂ) * Complex.I)⁻¹) *
          MeasureTheory.bochnerFourier (fun y : ℝ ↦ ((iteratedDeriv 2 f y : ℝ) : ℂ)) k :=
    fun k hk ↦ bochnerFourier_deriv_eq_improperFourier hf'_deriv_at hf' hf''.continuous hf''_int hk
  have hf_imp_eq : ∀ k : ℝ, k ≠ 0 →
      HasImproperFourierAt (fun y : ℝ ↦ (f y : ℂ)) k
        ((((k : ℂ) * Complex.I)⁻¹) *
          ((((k : ℂ) * Complex.I)⁻¹) *
            MeasureTheory.bochnerFourier (fun y : ℝ ↦ ((iteratedDeriv 2 f y : ℝ) : ℂ)) k)) ∧
      improperFourier (fun y : ℝ ↦ (f y : ℂ)) k =
        (((k : ℂ) * Complex.I)⁻¹) *
          ((((k : ℂ) * Complex.I)⁻¹) *
            MeasureTheory.bochnerFourier (fun y : ℝ ↦ ((iteratedDeriv 2 f y : ℝ) : ℂ)) k) :=
    fun k hk ↦ improperFourier_of_deriv_hasImproperFourierAt (fun x ↦ (hf_diff x).hasDerivAt)
      hf hf'.continuous hk (hf'_imp_eq k hk).1
  have hf_imp : ∀ k : ℝ, k ≠ 0 →
      HasImproperFourierAt (fun y : ℝ ↦ (f y : ℂ)) k
        (improperFourier (fun y : ℝ ↦ (f y : ℂ)) k) := fun k hk ↦ by
    obtain ⟨h1, h2⟩ := hf_imp_eq k hk
    rwa [← h2] at h1
  have hf'_imp : ∀ k : ℝ, k ≠ 0 →
      HasImproperFourierAt (fun y : ℝ ↦ ((deriv f y : ℝ) : ℂ)) k
        (improperFourier (fun y : ℝ ↦ ((deriv f y : ℝ) : ℂ)) k) := fun k hk ↦ by
    obtain ⟨h1, h2⟩ := hf'_imp_eq k hk
    rwa [← h2] at h1
  obtain ⟨G, hG, hboch_bd⟩ := norm_bochnerFourier_le_const (iteratedDeriv 2 f)
  have hdecay : ∀ k : ℝ, k ≠ 0 →
      ‖improperFourier (fun y : ℝ ↦ (f y : ℂ)) k‖ ≤ G / |k| ^ 2 := fun k hk ↦ by
    rw [(hf_imp_eq k hk).2, norm_mul, norm_mul, norm_inv, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_I, mul_one]
    calc |k|⁻¹ * (|k|⁻¹ *
          ‖MeasureTheory.bochnerFourier (fun y : ℝ ↦ ((iteratedDeriv 2 f y : ℝ) : ℂ)) k‖)
        ≤ |k|⁻¹ * (|k|⁻¹ * G) := by gcongr; exact hboch_bd k
      _ = G / |k| ^ 2 := by ring
  have hae := improperFourier_eq_l2Fourier_ae_of_tendsto hf hf_imp
  have hm := improperFourier_meas_of_ae_eq hf hae
  have hint := integrable_of_ae_memLp_two_of_decay (Lp.memLp (l2Fourier f hf)) hae hm
    (R := 1) (G := G) le_rfl hG.le fun k hk ↦ hdecay k (abs_pos.mp (zero_lt_one.trans hk))
  exact ⟨fun k hk ↦ ⟨hf_imp k hk, hf'_imp k hk⟩, ⟨G, hG, hdecay⟩, hint⟩

private lemma add_nat_mul_le_of_step_pos_z {y : ℤ → ℝ} {δ : ℝ}
    (hstep : ∀ i : ℤ, δ ≤ y (i + 1) - y i) (i : ℤ) :
    ∀ n : ℕ, y i + (n : ℝ) * δ ≤ y (i + n)
  | 0 => by simp
  | n + 1 => by
    have ih := add_nat_mul_le_of_step_pos_z hstep i n
    have hs := hstep (i + n)
    push_cast
    rw [show i + ((n : ℤ) + 1) = (i + n) + 1 by omega]
    linarith

private lemma sub_nat_mul_le_of_step_pos_z {y : ℤ → ℝ} {δ : ℝ}
    (hstep : ∀ i : ℤ, δ ≤ y (i + 1) - y i) (i : ℤ) :
    ∀ n : ℕ, y (i - n) ≤ y i - (n : ℝ) * δ
  | 0 => by simp
  | n + 1 => by
    have ih := sub_nat_mul_le_of_step_pos_z hstep i n
    have hs := hstep (i - n - 1)
    rw [show (i - n - 1) + 1 = i - n by omega] at hs
    rw [show i - ((n + 1 : ℕ) : ℤ) = i - n - 1 by push_cast; omega]
    push_cast
    linarith

private lemma isPiecewiseMonotoneOn_Icc_of_Ioo_osc {g : ℝ → ℝ} {a b : ℝ}
    (hg_cont : Continuous g) (hg_pm : IsPiecewiseMonotoneOn g (Set.Ioo a b)) :
    IsPiecewiseMonotoneOn g (Set.Icc a b) := by
  have mono_icc : ∀ {h : ℝ → ℝ}, Continuous h → MonotoneOn h (Set.Ioo a b) →
      MonotoneOn h (Set.Icc a b) := fun {h} hh_cont hmono x hx y hy hxy ↦ by
    rcases hxy.eq_or_lt with rfl | hxy_lt
    · rfl
    let u : ℕ → ℝ := fun n ↦ x + (y - x) / ((n + 3 : ℕ) : ℝ)
    let v : ℕ → ℝ := fun n ↦ y - (y - x) / ((n + 3 : ℕ) : ℝ)
    have hdiv_tend : Tendsto (fun n : ℕ ↦ (y - x) / ((n + 3 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 3))
    have hle : ∀ n : ℕ, h (u n) ≤ h (v n) := fun n ↦ by
      have hn3 : (3 : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ n + 3)
      have hpos : 0 < (y - x) / ((n + 3 : ℕ) : ℝ) := div_pos (sub_pos.mpr hxy_lt) (by linarith)
      have hsmall : (y - x) / ((n + 3 : ℕ) : ℝ) ≤ (y - x) / 3 :=
        div_le_div_of_nonneg_left (sub_nonneg.mpr hxy_lt.le) (by norm_num) hn3
      exact hmono ⟨by dsimp [u]; linarith [hx.1], by dsimp [u]; linarith [hy.2]⟩
        ⟨by dsimp [v]; linarith [hx.1], by dsimp [v]; linarith [hy.2]⟩ (by dsimp [u, v]; linarith)
    exact le_of_tendsto_of_tendsto
      (hh_cont.continuousAt.tendsto.comp (by simpa [u] using tendsto_const_nhds.add hdiv_tend))
      (hh_cont.continuousAt.tendsto.comp (by simpa [v] using tendsto_const_nhds.sub hdiv_tend))
      (Eventually.of_forall hle)
  rcases hg_pm with hmono | hanti
  · exact Or.inl (mono_icc hg_cont hmono)
  · exact Or.inr fun x hx y hy hxy ↦
      neg_le_neg_iff.mp (mono_icc hg_cont.neg hanti.neg hx hy hxy)

private lemma norm_integral_piece_osc_bound {g : ℝ → ℝ} {C D k a b : ℝ}
    (hk : k ≠ 0) (hab : a ≤ b) (hg_cont : Continuous g)
    (hg_pm : IsPiecewiseMonotoneOn g (Set.Icc a b))
    (hC : ∀ x : ℝ, |g x| ≤ C)
    (hD : ∀ x : ℝ, 1 < |x| → |g x| ≤ D / |x| ^ 2) :
    (‖∫ x in a..b, (g x : ℂ) * Complex.exp (-(x * k : ℂ) * Complex.I)‖ ≤ (6 / |k|) * C) ∧
      (1 < a → ‖∫ x in a..b, (g x : ℂ) * Complex.exp (-(x * k : ℂ) * Complex.I)‖ ≤
        (6 * D / |k|) * (1 / a ^ 2)) ∧
      (b < -1 → ‖∫ x in a..b, (g x : ℂ) * Complex.exp (-(x * k : ℂ) * Complex.I)‖ ≤
        (6 * D / |k|) * (1 / b ^ 2)) := by
  have hpiece := norm_integral_mul_exp_neg_mul_I_le_of_isPiecewiseMonotoneOn
    hab hk hg_cont.continuousOn hg_pm
  have hgen : ∀ M : ℝ, |g a| ≤ M → |g b| ≤ M →
      ‖∫ x in a..b, (g x : ℂ) * Complex.exp (-(x * k : ℂ) * Complex.I)‖ ≤ (6 / |k|) * M := by
    intro M ha hb
    have hmax : max |g a| |g b| + |g b - g a| ≤ 3 * M := by
      have h1 := max_le ha hb; have h2 := abs_sub (g b) (g a); linarith
    exact hpiece.trans ((mul_le_mul_of_nonneg_left hmax (by positivity)).trans_eq (by ring))
  refine ⟨hgen C (hC a) (hC b), fun ha1 ↦ ?_, fun hb1 ↦ ?_⟩
  · have ha_pos : 0 < a := zero_lt_one.trans ha1
    have hb_pos : 0 < b := ha_pos.trans_le hab
    have hga : |g a| ≤ D / a ^ 2 := by
      simpa [abs_of_pos ha_pos] using hD a (by rwa [abs_of_pos ha_pos])
    have hgb : |g b| ≤ D / a ^ 2 := by
      refine (hD b (by rw [abs_of_pos hb_pos]; linarith)).trans ?_
      rw [abs_of_pos hb_pos]
      have hD_nn : 0 ≤ D := le_trans (by positivity)
        ((mul_le_mul_of_nonneg_right hga (sq_nonneg a)).trans_eq
          (div_mul_cancel₀ D (sq_pos_iff.mpr ha_pos.ne').ne'))
      exact div_le_div_of_nonneg_left hD_nn (sq_pos_iff.mpr ha_pos.ne')
        (pow_le_pow_left₀ ha_pos.le hab 2)
    have h1 := hgen (D / a ^ 2) hga hgb
    linarith [h1.trans_eq (by ring : (6 / |k|) * (D / a ^ 2) = (6 * D / |k|) * (1 / a ^ 2))]
  · have hb_neg : b < 0 := lt_trans hb1 (by norm_num)
    have ha_neg : a < 0 := hab.trans_lt hb_neg
    have hgb : |g b| ≤ D / b ^ 2 := by
      simpa [abs_of_neg hb_neg] using hD b (by rw [abs_of_neg hb_neg]; linarith)
    have hga : |g a| ≤ D / b ^ 2 := by
      refine (hD a (by rw [abs_of_neg ha_neg]; linarith)).trans ?_
      rw [abs_of_neg ha_neg]
      have hD_nn : 0 ≤ D := le_trans (by positivity)
        ((mul_le_mul_of_nonneg_right hgb (sq_nonneg b)).trans_eq
          (div_mul_cancel₀ D (sq_pos_iff.mpr hb_neg.ne).ne'))
      have hsq : b ^ 2 ≤ (-a) ^ 2 := by nlinarith
      exact div_le_div_of_nonneg_left hD_nn (sq_pos_iff.mpr hb_neg.ne) hsq
    have h1 := hgen (D / b ^ 2) hga hgb
    linarith [h1.trans_eq (by ring : (6 / |k|) * (D / b ^ 2) = (6 * D / |k|) * (1 / b ^ 2))]

private lemma sum_inv_linear_sq_le {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    ∑ n ∈ Finset.range N, (1 : ℝ) / (1 + (n : ℝ) * δ) ^ 2 ≤ 1 + (2 / δ ^ 2) := by
  have hterm_le : ∀ n : ℕ, (1 : ℝ) / (1 + (n : ℝ) * δ) ^ 2 ≤
      (if n = 0 then (1 : ℝ) else 0) +
        (2 / δ ^ 2) * (if n = 0 then (0 : ℝ) else (1 : ℝ) / ((n : ℝ) * ((n : ℝ) + 1))) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [ite_eq_right hn, ite_eq_right hn, zero_add]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have h1 : (1 : ℝ) / (1 + (n : ℝ) * δ) ^ 2 ≤ 1 / ((n : ℝ) * δ) ^ 2 :=
        div_le_div_of_nonneg_left zero_le_one (by positivity)
          (pow_le_pow_left₀ (by positivity) (by linarith) 2)
      have h2 : (1 : ℝ) / (n : ℝ) ^ 2 ≤ 2 / ((n : ℝ) * ((n : ℝ) + 1)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      calc (1 : ℝ) / (1 + (n : ℝ) * δ) ^ 2 ≤ 1 / ((n : ℝ) * δ) ^ 2 := h1
        _ = (2 / δ ^ 2) * ((1 / (n : ℝ) ^ 2) / 2) := by ring
        _ ≤ (2 / δ ^ 2) * ((2 / ((n : ℝ) * ((n : ℝ) + 1))) / 2) := by gcongr
        _ = (2 / δ ^ 2) * ((1 : ℝ) / ((n : ℝ) * ((n : ℝ) + 1))) := by ring
  have htele : ∀ M : ℕ,
      ∑ n ∈ Finset.range M, (if n = 0 then (0 : ℝ) else (1 : ℝ) / ((n : ℝ) * ((n : ℝ) + 1))) ≤
        1 := by
    intro M
    have heq : ∀ n : ℕ, n ≠ 0 →
        (1 : ℝ) / ((n : ℝ) * ((n : ℝ) + 1)) = 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) := by
      intro n hn0
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
      have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hn_ne, hn1_ne]
      ring
    have hsum_id : ∀ K : ℕ,
        ∑ n ∈ Finset.range (K + 1),
          (if n = 0 then (0 : ℝ) else (1 : ℝ) / ((n : ℝ) * ((n : ℝ) + 1))) =
          1 - 1 / ((K : ℝ) + 1) := by
      intro K
      induction K with
      | zero => simp
      | succ K ihK =>
        rw [Finset.sum_range_succ, ihK, ite_eq_right (Nat.succ_ne_zero K),
          heq (K + 1) (Nat.succ_ne_zero K)]
        push_cast
        ring
    cases M with
    | zero => simp
    | succ K =>
      rw [hsum_id K]
      have : (0 : ℝ) ≤ 1 / ((K : ℝ) + 1) := by positivity
      linarith
  have hsum_le : ∑ n ∈ Finset.range N, (1 : ℝ) / (1 + (n : ℝ) * δ) ^ 2 ≤
      (∑ n ∈ Finset.range N, (if n = 0 then (1 : ℝ) else 0)) +
        (2 / δ ^ 2) *
          ∑ n ∈ Finset.range N,
            (if n = 0 then (0 : ℝ) else (1 : ℝ) / ((n : ℝ) * ((n : ℝ) + 1))) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun n _ ↦ hterm_le n
  have h0_le : ∑ n ∈ Finset.range N, (if n = 0 then (1 : ℝ) else 0) ≤ 1 := by
    cases N with
    | zero => simp
    | succ M =>
      rw [Finset.sum_eq_single 0]
      · simp
      · intro n _ hn; simp [hn]
      · simp
  have ht := htele N
  nlinarith [show (0 : ℝ) ≤ 2 / δ ^ 2 by positivity]

private lemma norm_bochnerFourier_osc_moderate_le {g : ℝ → ℝ}
    (hg_mod : IsModerateDecrease g) (hg_osc : IsOscillatory g) :
    ∃ R > 0, ∀ k : ℝ, k ≠ 0 →
      ‖MeasureTheory.bochnerFourier (fun y : ℝ ↦ (g y : ℂ)) k‖ ≤ R / |k| := by
  have hg_cont : Continuous g := hg_mod.continuous
  obtain ⟨C, hC⟩ := hg_mod.isVeryModerateDecrease.bounded
  obtain ⟨D, _, hD_bd⟩ := hg_mod.exists_bound
  rcases hg_osc with ⟨_, y, δ, hδ_pos, hstep, hosc⟩
  have hy_strict := strictMono_of_step_pos hδ_pos hstep
  have hy_top := tendsto_atTop_of_step_pos hδ_pos hstep
  have hy_bot := tendsto_atBot_of_step_pos hδ_pos hstep
  obtain ⟨iR, hiR⟩ := (hy_top.eventually_gt_atTop (1 : ℝ)).exists
  obtain ⟨iL, hiL⟩ := (hy_bot.eventually_lt_atBot (-1 : ℝ)).exists
  have hi_lt : iL < iR := by
    by_contra hnot; push Not at hnot
    linarith [hy_strict.monotone hnot]
  let c₀ : ℝ := (2 * Real.pi) ^ (-(1 / 2 : ℝ))
  have hc₀_pos : 0 < c₀ := by positivity
  let M : ℕ := (iR - iL).toNat
  let R : ℝ :=
    c₀ * (6 * (M : ℝ) * max C 0 + 2 * (6 * max D 0 * (1 + 2 / δ ^ 2))) + 1
  have hC0 : ∀ x : ℝ, |g x| ≤ max C 0 := fun x ↦ (hC x).trans (le_max_left _ _)
  have hD0 : ∀ x : ℝ, 1 < |x| → |g x| ≤ max D 0 / |x| ^ 2 := fun x hx ↦
    (hD_bd x hx).trans (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  refine ⟨R, by positivity, fun k hk ↦ ?_⟩
  have hk_pos : 0 < |k| := abs_pos.mpr hk
  let φ : ℝ → ℂ := fun x ↦ Complex.exp (-(x * k : ℂ) * Complex.I) * (g x : ℂ)
  have hφ_cont : Continuous φ := (by fun_prop : Continuous fun x : ℝ ↦
    Complex.exp (-(x * k : ℂ) * Complex.I)).mul (Complex.continuous_ofReal.comp hg_cont)
  have hφ_int : Integrable φ := by
    refine hg_mod.integrable_ofReal_complex.bdd_mul (c := 1)
      (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun x ↦ ?_)
    rw [show -(x * k : ℂ) * Complex.I = (((-(x * k) : ℝ) : ℂ) * Complex.I) by push_cast; ring]
    exact (Complex.norm_exp_ofReal_mul_I _).le
  have hboch_eq : MeasureTheory.bochnerFourier (fun y : ℝ ↦ (g y : ℂ)) k =
      c₀ • ∫ x : ℝ, φ x := by
    rw [MeasureTheory.bochnerFourier_def, Module.finrank_self]
    congr 1
    · dsimp [c₀]; norm_num
    · refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp [φ, RCLike.inner_apply, smul_eq_mul, mul_comm]
  have hpiece_eq : ∀ a b : ℝ,
      ∫ x in a..b, φ x = ∫ x in a..b, (g x : ℂ) * Complex.exp (-(x * k : ℂ) * Complex.I) :=
    fun a b ↦ intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
  have hnorm_sum_tail : ∀ N : ℕ,
      ‖∫ x in (y (iL - N))..(y (iR + N)), φ x‖ ≤
        (6 * (M : ℝ) * max C 0 + 2 * (6 * max D 0 * (1 + 2 / δ ^ 2))) / |k| := by
    intro N
    have hsplit_all : ∫ x in (y (iL - N))..(y (iR + N)), φ x =
        (∑ n ∈ Finset.range N, ∫ x in (y (iL - (n + 1 : ℕ)))..(y (iL - n)), φ x) +
        (∑ j ∈ Finset.range M, ∫ x in (y (iL + j))..(y (iL + (j + 1 : ℕ))), φ x) +
        (∑ n ∈ Finset.range N, ∫ x in (y (iR + n))..(y (iR + (n + 1 : ℕ))), φ x) := by
      have h1 : ∫ x in (y (iL - N))..(y iL), φ x =
          ∑ n ∈ Finset.range N, ∫ x in (y (iL - (n + 1 : ℕ)))..(y (iL - n)), φ x := by
        induction N with
        | zero => simp
        | succ K ih =>
          rw [Finset.sum_range_succ, ← ih, add_comm (∫ x in (y (iL - K))..(y iL), φ x)]
          have hadd := intervalIntegral.integral_add_adjacent_intervals
            (hφ_cont.intervalIntegrable (μ := volume) (y (iL - ((K + 1 : ℕ) : ℤ))) (y (iL - K)))
            (hφ_cont.intervalIntegrable (μ := volume) (y (iL - K)) (y iL))
          rw [show (iL - ((K + 1 : ℕ) : ℤ)) = iL - (K + 1 : ℕ) by push_cast; ring] at hadd
          exact hadd.symm
      have h2 : ∫ x in (y iL)..(y iR), φ x =
          ∑ j ∈ Finset.range M, ∫ x in (y (iL + j))..(y (iL + (j + 1 : ℕ))), φ x := by
        have hsum := intervalIntegral.sum_integral_adjacent_intervals
          (f := φ) (a := fun j ↦ y (iL + j)) (n := M)
          fun j _ ↦ hφ_cont.intervalIntegrable (μ := volume) _ _
        have hM_eq : iL + (M : ℤ) = iR := by dsimp [M]; omega
        simpa [hM_eq] using hsum.symm
      have h3 : ∫ x in (y iR)..(y (iR + N)), φ x =
          ∑ n ∈ Finset.range N, ∫ x in (y (iR + n))..(y (iR + (n + 1 : ℕ))), φ x := by
        simpa using (intervalIntegral.sum_integral_adjacent_intervals
          (f := φ) (a := fun n ↦ y (iR + n)) (n := N)
          fun n _ ↦ hφ_cont.intervalIntegrable (μ := volume) _ _).symm
      have h_ab := intervalIntegral.integral_add_adjacent_intervals
        (hφ_cont.intervalIntegrable (μ := volume) (y (iL - N)) (y iL))
        (hφ_cont.intervalIntegrable (μ := volume) (y iL) (y iR))
      have h_abc := intervalIntegral.integral_add_adjacent_intervals
        (hφ_cont.intervalIntegrable (μ := volume) (y (iL - N)) (y iR))
        (hφ_cont.intervalIntegrable (μ := volume) (y iR) (y (iR + N)))
      rw [← h_ab, h1, h2, h3] at h_abc
      exact h_abc.symm
    rw [hsplit_all]
    have hmid_bd :
        ‖∑ j ∈ Finset.range M, ∫ x in (y (iL + j))..(y (iL + (j + 1 : ℕ))), φ x‖ ≤
          (6 * (M : ℝ) * max C 0) / |k| := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ j ∈ Finset.range M, ‖∫ x in (y (iL + j))..(y (iL + (j + 1 : ℕ))), φ x‖
          ≤ ∑ _j ∈ Finset.range M, (6 / |k|) * max C 0 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hsucc : iL + ((j + 1 : ℕ) : ℤ) = (iL + j) + 1 := by omega
            rw [hsucc, hpiece_eq]
            have hpm := isPiecewiseMonotoneOn_Icc_of_Ioo_osc hg_cont (hosc (iL + j))
            exact (norm_integral_piece_osc_bound hk (hy_strict.monotone (by omega)) hg_cont hpm
              hC0 hD0).1
        _ = (6 * (M : ℝ) * max C 0) / |k| := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    have hright_bd :
        ‖∑ n ∈ Finset.range N, ∫ x in (y (iR + n))..(y (iR + (n + 1 : ℕ))), φ x‖ ≤
          (6 * max D 0 * (1 + 2 / δ ^ 2)) / |k| := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ n ∈ Finset.range N, ‖∫ x in (y (iR + n))..(y (iR + (n + 1 : ℕ))), φ x‖
          ≤ ∑ n ∈ Finset.range N, (6 * max D 0 / |k|) * ((1 : ℝ) / (1 + (n : ℝ) * δ) ^ 2) := by
            refine Finset.sum_le_sum fun n _ ↦ ?_
            have hsucc : iR + ((n + 1 : ℕ) : ℤ) = (iR + n) + 1 := by omega
            rw [hsucc, hpiece_eq]
            have hpm := isPiecewiseMonotoneOn_Icc_of_Ioo_osc hg_cont (hosc (iR + n))
            have hyn_ge : 1 + (n : ℝ) * δ ≤ y (iR + n) := by
              linarith [add_nat_mul_le_of_step_pos_z hstep iR n, hiR]
            have hyn_gt : 1 < y (iR + n) := by
              linarith [add_nat_mul_le_of_step_pos_z hstep iR n, hiR,
                mul_nonneg (Nat.cast_nonneg n) hδ_pos.le]
            have hpiece := (norm_integral_piece_osc_bound hk (hy_strict.monotone (by omega))
              hg_cont hpm hC0 hD0).2.1 hyn_gt
            have hinv_le : (1 : ℝ) / y (iR + n) ^ 2 ≤ 1 / (1 + (n : ℝ) * δ) ^ 2 :=
              div_le_div_of_nonneg_left zero_le_one (by positivity)
                (pow_le_pow_left₀ (by positivity) hyn_ge 2)
            exact hpiece.trans (mul_le_mul_of_nonneg_left hinv_le (by positivity))
        _ = (6 * max D 0 / |k|) * ∑ n ∈ Finset.range N, (1 : ℝ) / (1 + (n : ℝ) * δ) ^ 2 := by
            rw [← Finset.mul_sum]
        _ ≤ (6 * max D 0 / |k|) * (1 + 2 / δ ^ 2) :=
            mul_le_mul_of_nonneg_left (sum_inv_linear_sq_le hδ_pos N) (by positivity)
        _ = (6 * max D 0 * (1 + 2 / δ ^ 2)) / |k| := by ring
    have hleft_bd :
        ‖∑ n ∈ Finset.range N, ∫ x in (y (iL - (n + 1 : ℕ)))..(y (iL - n)), φ x‖ ≤
          (6 * max D 0 * (1 + 2 / δ ^ 2)) / |k| := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ n ∈ Finset.range N, ‖∫ x in (y (iL - (n + 1 : ℕ)))..(y (iL - n)), φ x‖
          ≤ ∑ n ∈ Finset.range N, (6 * max D 0 / |k|) * ((1 : ℝ) / (1 + (n : ℝ) * δ) ^ 2) := by
            refine Finset.sum_le_sum fun n _ ↦ ?_
            rw [hpiece_eq]
            have hprev : iL - n = (iL - (n + 1 : ℕ)) + 1 := by omega
            have hpm := isPiecewiseMonotoneOn_Icc_of_Ioo_osc hg_cont (hosc (iL - (n + 1 : ℕ)))
            have hpm' : IsPiecewiseMonotoneOn g (Set.Icc (y (iL - (n + 1 : ℕ))) (y (iL - n))) := by
              rwa [hprev]
            have hyn_le : y (iL - n) ≤ -(1 + (n : ℝ) * δ) := by
              linarith [sub_nat_mul_le_of_step_pos_z hstep iL n, hiL]
            have hyn_lt : y (iL - n) < -1 := by
              linarith [sub_nat_mul_le_of_step_pos_z hstep iL n, hiL,
                mul_nonneg (Nat.cast_nonneg n) hδ_pos.le]
            have hpiece := (norm_integral_piece_osc_bound hk (hy_strict.monotone (by omega))
              hg_cont hpm' hC0 hD0).2.2 hyn_lt
            have hsq_le : (1 + (n : ℝ) * δ) ^ 2 ≤ (y (iL - n)) ^ 2 := by
              have h0 : 0 < 1 + (n : ℝ) * δ := by positivity
              nlinarith
            have hinv_le : (1 : ℝ) / (y (iL - n)) ^ 2 ≤ 1 / (1 + (n : ℝ) * δ) ^ 2 :=
              div_le_div_of_nonneg_left zero_le_one (by positivity) hsq_le
            exact hpiece.trans (mul_le_mul_of_nonneg_left hinv_le (by positivity))
        _ = (6 * max D 0 / |k|) * ∑ n ∈ Finset.range N, (1 : ℝ) / (1 + (n : ℝ) * δ) ^ 2 := by
            rw [← Finset.mul_sum]
        _ ≤ (6 * max D 0 / |k|) * (1 + 2 / δ ^ 2) :=
            mul_le_mul_of_nonneg_left (sum_inv_linear_sq_le hδ_pos N) (by positivity)
        _ = (6 * max D 0 * (1 + 2 / δ ^ 2)) / |k| := by ring
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) hright_bd).trans ?_)
    calc (‖∑ n ∈ Finset.range N, ∫ x in (y (iL - (n + 1 : ℕ)))..(y (iL - n)), φ x‖ +
            ‖∑ j ∈ Finset.range M, ∫ x in (y (iL + j))..(y (iL + (j + 1 : ℕ))), φ x‖) +
          (6 * max D 0 * (1 + 2 / δ ^ 2)) / |k|
        ≤ ((6 * max D 0 * (1 + 2 / δ ^ 2)) / |k| + (6 * (M : ℝ) * max C 0) / |k|) +
            (6 * max D 0 * (1 + 2 / δ ^ 2)) / |k| := by gcongr
      _ = (6 * (M : ℝ) * max C 0 + 2 * (6 * max D 0 * (1 + 2 / δ ^ 2))) / |k| := by ring
  have htop_N : Tendsto (fun N : ℕ ↦ y (iR + N)) atTop atTop :=
    hy_top.comp (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop)
  have hbot_N : Tendsto (fun N : ℕ ↦ y (iL - N)) atTop atBot := by
    refine tendsto_atTop_atBot.mpr fun B ↦ ?_
    obtain ⟨K, hK⟩ := tendsto_atBot_atBot.mp hy_bot B
    refine ⟨(iL - K).toNat, fun N hN ↦ ?_⟩
    exact hK (iL - (N : ℤ)) (by omega)
  have htend_int : Tendsto (fun N : ℕ ↦ ∫ x in (y (iL - N))..(y (iR + N)), φ x)
      atTop (𝓝 (∫ x : ℝ, φ x)) :=
    intervalIntegral_tendsto_integral hφ_int hbot_N htop_N
  have hnorm_full : ‖∫ x : ℝ, φ x‖ ≤
      (6 * (M : ℝ) * max C 0 + 2 * (6 * max D 0 * (1 + 2 / δ ^ 2))) / |k| :=
    le_of_tendsto htend_int.norm (Eventually.of_forall hnorm_sum_tail)
  rw [hboch_eq, norm_smul, Real.norm_of_nonneg hc₀_pos.le]
  calc c₀ * ‖∫ x : ℝ, φ x‖
      ≤ c₀ * ((6 * (M : ℝ) * max C 0 + 2 * (6 * max D 0 * (1 + 2 / δ ^ 2))) / |k|) :=
        mul_le_mul_of_nonneg_left hnorm_full hc₀_pos.le
    _ ≤ R / |k| := by
        rw [← mul_div_assoc]
        refine div_le_div_of_nonneg_right ?_ hk_pos.le
        dsimp [R]; linarith

/-- **Lemma `riemannlebesgue5new`, Part 2 (repaired)** (`main.tex`,
`\label{riemannlebesgue5new}` lines 877--882):
if `f ∈ C¹(ℝ)` is of very moderate decrease with `deriv f` of moderate decrease and oscillatory,
then `improperFourier f k` exists for every `k ≠ 0`, satisfies
`‖improperFourier f k‖ ≤ G / |k|²` for all `k ≠ 0`, and `improperFourier f ∈ L¹(ℝ; ℂ)`.
(Strengthening decay of `deriv f` from very moderate decrease to `IsModerateDecrease` repairs
the statement against `erratum_riemannlebesgue5new_part2_counterexample`.) -/
theorem riemannlebesgue5new_part2 {f : ℝ → ℝ} (hf_cd : ContDiff ℝ 1 f)
    (hf : IsVeryModerateDecrease f)
    (hf'_mod : IsModerateDecrease (deriv f)) (hf'_osc : IsOscillatory (deriv f)) :
    (∀ k : ℝ, k ≠ 0 →
      HasImproperFourierAt (fun y : ℝ ↦ (f y : ℂ)) k (improperFourier (fun y : ℝ ↦ (f y : ℂ)) k)) ∧
    (∃ G > 0, ∀ k : ℝ, k ≠ 0 → ‖improperFourier (fun y : ℝ ↦ (f y : ℂ)) k‖ ≤ G / |k| ^ 2) ∧
    Integrable (fun k : ℝ ↦ improperFourier (fun y : ℝ ↦ (f y : ℂ)) k) := by
  have hf_diff : Differentiable ℝ f := hf_cd.differentiable one_ne_zero
  have hf'_int : Integrable (deriv f) := hf'_mod.integrable
  have hf_imp_eq : ∀ k : ℝ, k ≠ 0 →
      HasImproperFourierAt (fun y : ℝ ↦ (f y : ℂ)) k
        ((((k : ℂ) * Complex.I)⁻¹) *
          MeasureTheory.bochnerFourier (fun y : ℝ ↦ ((deriv f y : ℝ) : ℂ)) k) ∧
      improperFourier (fun y : ℝ ↦ (f y : ℂ)) k =
        (((k : ℂ) * Complex.I)⁻¹) *
          MeasureTheory.bochnerFourier (fun y : ℝ ↦ ((deriv f y : ℝ) : ℂ)) k := fun k hk ↦
    bochnerFourier_deriv_eq_improperFourier (fun x ↦ (hf_diff x).hasDerivAt) hf
      hf'_mod.continuous hf'_int hk
  have hf_imp : ∀ k : ℝ, k ≠ 0 →
      HasImproperFourierAt (fun y : ℝ ↦ (f y : ℂ)) k
        (improperFourier (fun y : ℝ ↦ (f y : ℂ)) k) := fun k hk ↦ by
    obtain ⟨h1, h2⟩ := hf_imp_eq k hk
    rwa [← h2] at h1
  obtain ⟨G, hG, hosc_bd⟩ := norm_bochnerFourier_osc_moderate_le hf'_mod hf'_osc
  have hdecay : ∀ k : ℝ, k ≠ 0 →
      ‖improperFourier (fun y : ℝ ↦ (f y : ℂ)) k‖ ≤ G / |k| ^ 2 := fun k hk ↦ by
    rw [(hf_imp_eq k hk).2, norm_mul, norm_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_I, mul_one]
    calc |k|⁻¹ * ‖MeasureTheory.bochnerFourier (fun y : ℝ ↦ ((deriv f y : ℝ) : ℂ)) k‖
        ≤ |k|⁻¹ * (G / |k|) := by gcongr; exact hosc_bd k hk
      _ = G / |k| ^ 2 := by ring
  have hae := improperFourier_eq_l2Fourier_ae_of_tendsto hf hf_imp
  have hm := improperFourier_meas_of_ae_eq hf hae
  have hint := integrable_of_ae_memLp_two_of_decay (Lp.memLp (l2Fourier f hf)) hae hm
    (R := 1) (G := G) le_rfl hG.le fun k hk ↦ hdecay k (abs_pos.mp (zero_lt_one.trans hk))
  exact ⟨hf_imp, ⟨G, hG, hdecay⟩, hint⟩

end Papers.arxiv_2301_07106
