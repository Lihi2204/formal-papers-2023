module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Natali, Gabriel E. Bittencourt
   Moraes, "Transverse instability of periodic standing waves for the generalized nonlinear
   Schrodinger equation", arXiv:2310.03467, https://arxiv.org/abs/2310.03467. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_03467.Defs
public import Papers.arxiv_2310_03467.Existence
public import Papers.arxiv_2310_03467.Regularity
public import Papers.arxiv_2310_03467.SobolevEmbedding
public import Papers.arxiv_2310_03467.WaveODE

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bifurcation Threshold for Non-Constant Even Minimizers (arXiv:2310.03467)

This module proves that above the critical threshold $\omega > 4\pi^2 / (\alpha L^2)$, every
variational minimizer on `evenConstraintSet L α τ` is spatially non-constant, by testing the
energy functional against $1 + \varepsilon \cos(2\pi x / L)$ and expanding to order $\varepsilon^2$.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology UnitAddTorus
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2310_03467

private theorem trig_integrals_on_period {L : ℝ} (hL : 0 < L) :
    (∫ x in (0 : ℝ)..L, Real.cos (2 * Real.pi * x / L) = 0) ∧
    (∫ x in (0 : ℝ)..L, Real.cos (2 * Real.pi * x / L) ^ 2 = L / 2) ∧
    (∫ x in (0 : ℝ)..L, Real.sin (2 * Real.pi * x / L) ^ 2 = L / 2) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hcos_cont : Continuous fun x : ℝ ↦ Real.cos (2 * Real.pi * x / L) :=
    Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const L)
  have h1 : ∫ x in (0 : ℝ)..L, Real.cos (2 * Real.pi * x / L) = 0 := by
    let F : ℝ → ℝ := fun x ↦ (L / (2 * Real.pi)) * Real.sin (2 * Real.pi * x / L)
    have hF : ∀ x ∈ Set.uIcc (0 : ℝ) L, HasDerivAt F (Real.cos (2 * Real.pi * x / L)) x := by
      intro x _
      have harg : HasDerivAt (fun t ↦ 2 * Real.pi * t / L) (2 * Real.pi / L) x := by
        simpa [mul_div_assoc] using ((hasDerivAt_id x).const_mul (2 * Real.pi)).div_const L
      refine (((Real.hasDerivAt_sin _).comp x harg).const_mul (L / (2 * Real.pi))).congr_deriv ?_
      field_simp [hL.ne', hpi]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcos_cont.intervalIntegrable 0 L)]
    dsimp [F]
    rw [mul_zero, zero_div, Real.sin_zero, mul_zero, sub_zero,
      mul_div_cancel_right₀ _ hL.ne', Real.sin_two_pi, mul_zero]
  have h2 : ∫ x in (0 : ℝ)..L, Real.cos (2 * Real.pi * x / L) ^ 2 = L / 2 := by
    let F : ℝ → ℝ := fun x ↦ x / 2 + (L / (8 * Real.pi)) * Real.sin (4 * Real.pi * x / L)
    have hF : ∀ x ∈ Set.uIcc (0 : ℝ) L,
        HasDerivAt F (Real.cos (2 * Real.pi * x / L) ^ 2) x := by
      intro x _
      have harg : HasDerivAt (fun t ↦ 4 * Real.pi * t / L) (4 * Real.pi / L) x := by
        simpa [mul_div_assoc] using ((hasDerivAt_id x).const_mul (4 * Real.pi)).div_const L
      have hs := ((Real.hasDerivAt_sin _).comp x harg).const_mul (L / (8 * Real.pi))
      refine (((hasDerivAt_id x).div_const 2).add hs).congr_deriv ?_
      have hcos2 : Real.cos (4 * Real.pi * x / L) = 2 * Real.cos (2 * Real.pi * x / L) ^ 2 - 1 := by
        rw [show 4 * Real.pi * x / L = 2 * (2 * Real.pi * x / L) by ring, Real.cos_two_mul]
      rw [hcos2]; field_simp [hL.ne', hpi]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((hcos_cont.pow 2).intervalIntegrable 0 L)]
    dsimp [F]
    rw [mul_zero, zero_div, zero_div, Real.sin_zero, mul_zero, add_zero, sub_zero,
      mul_div_cancel_right₀ _ hL.ne',
      show 4 * Real.pi = 2 * (2 * Real.pi) by ring, Real.sin_two_mul, Real.sin_two_pi]
    ring
  have h3 : ∫ x in (0 : ℝ)..L, Real.sin (2 * Real.pi * x / L) ^ 2 = L / 2 := by
    have hsin_cont : Continuous fun x : ℝ ↦ Real.sin (2 * Real.pi * x / L) :=
      Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const L)
    have hsum : ∫ x in (0 : ℝ)..L,
        (Real.sin (2 * Real.pi * x / L) ^ 2 + Real.cos (2 * Real.pi * x / L) ^ 2) = L := by
      simp [Real.sin_sq_add_cos_sq]
    have hadd := intervalIntegral.integral_add (μ := volume)
      ((hsin_cont.pow 2).intervalIntegrable 0 L)
      ((hcos_cont.pow 2).intervalIntegrable 0 L)
    change ∫ x in (0 : ℝ)..L,
        (Real.sin (2 * Real.pi * x / L) ^ 2 + Real.cos (2 * Real.pi * x / L) ^ 2) =
      (∫ x in (0 : ℝ)..L, Real.sin (2 * Real.pi * x / L) ^ 2) +
        ∫ x in (0 : ℝ)..L, Real.cos (2 * Real.pi * x / L) ^ 2 at hadd
    linarith
  exact ⟨h1, h2, h3⟩

private theorem rpow_cubic_lower_bound {p : ℝ} :
    ∃ M ≥ 0, ∀ s ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
      1 + p * s + (p * (p - 1) / 2) * s ^ 2 - M * |s| ^ 3 ≤ (1 + s) ^ p := by
  let g : ℝ → ℝ := fun s ↦ (1 + s) ^ p - (1 + p * s + (p * (p - 1) / 2) * s ^ 2)
  let g1 : ℝ → ℝ := fun s ↦ p * (1 + s) ^ (p - 1) - (p + p * (p - 1) * s)
  let g2 : ℝ → ℝ := fun s ↦ p * (p - 1) * (1 + s) ^ (p - 2) - p * (p - 1)
  let g3 : ℝ → ℝ := fun s ↦ p * (p - 1) * (p - 2) * (1 + s) ^ (p - 3)
  have hpos (s : ℝ) (hs : s ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) : 0 < 1 + s := by linarith [hs.1]
  have hd1 (s : ℝ) (hs : s ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) : HasDerivAt g (g1 s) s := by
    have h1 := ((hasDerivAt_id s).const_add 1).rpow_const (p := p) (Or.inl (hpos s hs).ne')
    have h2 : HasDerivAt (fun t ↦ 1 + p * t + (p * (p - 1) / 2) * t ^ 2)
        (p + p * (p - 1) * s) s := by
      have ha := ((hasDerivAt_id s).const_mul p).const_add 1
      have hb := ((hasDerivAt_id s).pow 2).const_mul (p * (p - 1) / 2)
      refine (ha.add hb).congr_deriv ?_; dsimp only [id]; ring
    refine (h1.sub h2).congr_deriv ?_; dsimp [g1, id]; ring
  have hd2 (s : ℝ) (hs : s ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) : HasDerivAt g1 (g2 s) s := by
    have h1 := (((hasDerivAt_id s).const_add 1).rpow_const (p := p - 1)
      (Or.inl (hpos s hs).ne')).const_mul p
    have h2 : HasDerivAt (fun t ↦ p + p * (p - 1) * t) (p * (p - 1)) s := by
      simpa using ((hasDerivAt_id s).const_mul (p * (p - 1))).const_add p
    refine (h1.sub h2).congr_deriv ?_; dsimp [g2, id]; ring_nf
  have hd3 (s : ℝ) (hs : s ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) : HasDerivAt g2 (g3 s) s := by
    have h1 := (((hasDerivAt_id s).const_add 1).rpow_const (p := p - 2)
      (Or.inl (hpos s hs).ne')).const_mul (p * (p - 1))
    refine (h1.sub_const (p * (p - 1))).congr_deriv ?_; dsimp [g3, id]; ring_nf
  have hg3_cont : ContinuousOn g3 (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) :=
    continuousOn_const.mul ((continuousOn_const.add continuousOn_id).rpow_const
      fun s hs ↦ Or.inl (hpos s hs).ne')
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hg3_cont
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  refine ⟨M, hM_nn, fun s hs ↦ ?_⟩
  have hseg (t : ℝ) (ht : t ∈ Set.Icc (min 0 s) (max 0 s)) :
      t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ∧ |t| ≤ |s| := by
    refine ⟨⟨(le_min (by norm_num) hs.1).trans ht.1, ht.2.trans (max_le (by norm_num) hs.2)⟩,
      abs_le.2 ⟨?_, ?_⟩⟩
    · rcases le_total 0 s with h | h
      · rw [min_eq_left h] at ht; linarith [ht.1, abs_nonneg s]
      · rw [min_eq_right h] at ht; linarith [ht.1, neg_abs_le s]
    · rcases le_total 0 s with h | h
      · rw [max_eq_right h] at ht; linarith [ht.2, le_abs_self s]
      · rw [max_eq_left h] at ht; linarith [ht.2, abs_nonneg s]
  have hg2_bd : ∀ t ∈ Set.Icc (min 0 s) (max 0 s), |g2 t| ≤ M * |s| := fun t ht ↦ by
    have ht_sub : Set.Icc (min 0 t) (max 0 t) ⊆ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) :=
      fun u hu ↦ ⟨(le_min (by norm_num) (hseg t ht).1.1).trans hu.1,
        hu.2.trans (max_le (by norm_num) (hseg t ht).1.2)⟩
    have h2 : |g2 t - g2 0| ≤ M * |t - 0| := mvt_abs_sub_le (f := g2) (f' := g3)
      (fun u hu ↦ hd3 u (ht_sub hu))
      (fun u hu ↦ (hM₀ u (ht_sub hu)).trans (le_max_left M₀ 0))
    rw [show g2 0 = 0 by simp [g2], sub_zero, sub_zero] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left (hseg t ht).2 hM_nn)
  have hg1_bd : ∀ t ∈ Set.Icc (min 0 s) (max 0 s), |g1 t| ≤ M * |s| ^ 2 := fun t ht ↦ by
    have ht_sub : Set.Icc (min 0 t) (max 0 t) ⊆ Set.Icc (min 0 s) (max 0 s) :=
      fun u hu ↦ ⟨(le_min (min_le_left _ _) ht.1).trans hu.1,
        hu.2.trans (max_le (le_max_left _ _) ht.2)⟩
    have h1 := mvt_abs_sub_le (f := g1) (f' := g2)
      (fun u hu ↦ hd2 u (hseg u (ht_sub hu)).1) (fun u hu ↦ hg2_bd u (ht_sub hu))
    rw [show g1 0 = 0 by simp [g1], sub_zero, sub_zero] at h1
    calc |g1 t| ≤ M * |s| * |t| := h1
      _ ≤ M * |s| * |s| := mul_le_mul_of_nonneg_left (hseg t ht).2 (mul_nonneg hM_nn (abs_nonneg s))
      _ = M * |s| ^ 2 := by ring
  have hg_bd : |g s| ≤ M * |s| ^ 3 := by
    have h0 := mvt_abs_sub_le (f := g) (f' := g1)
      (fun u hu ↦ hd1 u (hseg u hu).1) hg1_bd
    rw [show g 0 = 0 by simp [g], sub_zero, sub_zero] at h0
    calc |g s| ≤ M * |s| ^ 2 * |s| := h0
      _ = M * |s| ^ 3 := by ring
  have hlow := (abs_le.1 hg_bd).1
  dsimp [g] at hlow; linarith

private theorem rpow_quad_upper_bound {q : ℝ} (_hq : 1 < q) :
    ∃ M ≥ 0, ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 + t) ^ q ≤ 1 + q * t + M * t ^ 2 := by
  let h : ℝ → ℝ := fun t ↦ (1 + t) ^ q - (1 + q * t)
  let h1 : ℝ → ℝ := fun t ↦ q * (1 + t) ^ (q - 1) - q
  let h2 : ℝ → ℝ := fun t ↦ q * (q - 1) * (1 + t) ^ (q - 2)
  have hpos (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 < 1 + t := by linarith [ht.1]
  have hd1 (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt h (h1 t) t := by
    have ha := ((hasDerivAt_id t).const_add 1).rpow_const (p := q) (Or.inl (hpos t ht).ne')
    have hb : HasDerivAt (fun s ↦ 1 + q * s) q t := by
      simpa using ((hasDerivAt_id t).const_mul q).const_add 1
    refine (ha.sub hb).congr_deriv ?_; dsimp [h1, id]; ring
  have hd2 (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt h1 (h2 t) t := by
    have ha := (((hasDerivAt_id t).const_add 1).rpow_const (p := q - 1)
      (Or.inl (hpos t ht).ne')).const_mul q
    refine (ha.sub_const q).congr_deriv ?_; dsimp [h2, id]; ring_nf
  have hh2_cont : ContinuousOn h2 (Set.Icc (0 : ℝ) 1) :=
    continuousOn_const.mul ((continuousOn_const.add continuousOn_id).rpow_const
      fun t ht ↦ Or.inl (hpos t ht).ne')
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hh2_cont
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  refine ⟨M, hM_nn, fun t ht ↦ ?_⟩
  have hh1_bd : ∀ s ∈ Set.Icc (0 : ℝ) t, |h1 s| ≤ M * t := fun s hs ↦ by
    have hb : |h1 s - h1 0| ≤ M * |s - 0| := mvt_abs_sub_le (f := h1) (f' := h2)
      (fun u hu ↦ hd2 u ⟨(le_min (le_refl (0 : ℝ)) hs.1).trans hu.1,
        hu.2.trans (max_le zero_le_one (hs.2.trans ht.2))⟩)
      (fun u hu ↦ (hM₀ u ⟨(le_min (le_refl (0 : ℝ)) hs.1).trans hu.1,
        hu.2.trans (max_le zero_le_one (hs.2.trans ht.2))⟩).trans (le_max_left M₀ 0))
    rw [show h1 0 = 0 by simp [h1], sub_zero, sub_zero, abs_of_nonneg hs.1] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left hs.2 hM_nn)
  have hh_bd : |h t| ≤ M * t ^ 2 := by
    have hb : |h t - h 0| ≤ (M * t) * |t - 0| := mvt_abs_sub_le (f := h) (f' := h1)
      (fun u hu ↦ hd1 u ⟨(le_min (le_refl (0 : ℝ)) ht.1).trans hu.1,
        hu.2.trans (max_le zero_le_one ht.2)⟩)
      (fun u hu ↦ hh1_bd u ⟨(le_min (le_refl (0 : ℝ)) ht.1).trans hu.1,
        hu.2.trans (max_le ht.1 le_rfl)⟩)
    rw [show h 0 = 0 by simp [h], sub_zero, sub_zero, abs_of_nonneg ht.1] at hb
    linarith [show M * t * t = M * t ^ 2 by ring]
  have hup := (abs_le.1 hh_bd).2
  dsimp [h] at hup; linarith

private theorem poly_threshold_strict_ineq {α κ δ M₁ M₂ ε : ℝ}
    (hM₂_nn : 0 ≤ M₂) (hε_pos : 0 < ε) (hε_le1 : ε ≤ 1)
    (hcoeff : (α + 2) * (α + 1) / 4 - (α + 2) / 2 * κ = δ)
    (hε_δ : (M₁ + M₂ * κ ^ 2 + 1) * ε < δ)
    {lhs rhs : ℝ}
    (hup : lhs ≤ 1 + (α + 2) / 2 * (κ * ε ^ 2) + M₂ * (κ * ε ^ 2) ^ 2)
    (hlo : 1 + (α + 2) * (α + 1) / 4 * ε ^ 2 - M₁ * ε ^ 3 ≤ rhs) :
    lhs < rhs := by
  have hε4 : ε ^ 4 ≤ ε ^ 3 := by
    calc ε ^ 4 = ε ^ 3 * ε := by ring
      _ ≤ ε ^ 3 * 1 := mul_le_mul_of_nonneg_left hε_le1 (pow_nonneg hε_pos.le 3)
      _ = ε ^ 3 := mul_one _
  have h1 : M₁ * ε ^ 3 + M₂ * (κ * ε ^ 2) ^ 2 ≤ (M₁ + M₂ * κ ^ 2 + 1) * ε ^ 3 := by
    have h2 : M₂ * (κ * ε ^ 2) ^ 2 = (M₂ * κ ^ 2) * ε ^ 4 := by ring
    rw [h2]
    have h3 : (M₂ * κ ^ 2) * ε ^ 4 ≤ (M₂ * κ ^ 2) * ε ^ 3 :=
      mul_le_mul_of_nonneg_left hε4 (mul_nonneg hM₂_nn (sq_nonneg κ))
    have h4 : 0 ≤ ε ^ 3 := pow_nonneg hε_pos.le 3
    nlinarith
  have h2 : (M₁ + M₂ * κ ^ 2 + 1) * ε ^ 3 < δ * ε ^ 2 := by
    rw [show ε ^ 3 = ε * ε ^ 2 by ring, ← mul_assoc]
    exact mul_lt_mul_of_pos_right hε_δ (sq_pos_of_pos hε_pos)
  nlinarith [show (α + 2) * (α + 1) / 4 * ε ^ 2 - (α + 2) / 2 * (κ * ε ^ 2) = δ * ε ^ 2 by
    rw [← hcoeff]; ring]

/-- Above the bifurcation threshold $\omega > 4\pi^2 / (\alpha L^2)$, every minimizer on the even
constraint manifold `evenConstraintSet L α τ` is non-constant. -/
theorem even_minimizer_nonconstant_of_large_omega {L α ω τ : ℝ} [hL : Fact (0 < L)]
    (hα : 0 < α) (hω : 0 < ω) (hτ : 0 < τ)
    (hcrit : 4 * Real.pi ^ 2 / (α * L ^ 2) < ω) {Φ : ProdH1Per L}
    (hmem : Φ ∈ evenConstraintSet L α τ)
    (hmin : energyB L ω Φ = infEvenEnergy L α ω τ) :
    ∃ x y, evalC Φ x ≠ evalC Φ y := by
  by_contra hconst; push Not at hconst
  have hc1 (x : ℝ) : eval1D Φ.ofLp.1 x = eval1D Φ.ofLp.1 0 := by
    have h := congrArg Complex.re (hconst x 0); simpa [evalC_def] using h
  have hc2 (x : ℝ) : eval1D Φ.ofLp.2 x = eval1D Φ.ofLp.2 0 := by
    have h := congrArg Complex.im (hconst x 0); simpa [evalC_def] using h
  let r2 : ℝ := eval1D Φ.ofLp.1 0 ^ 2 + eval1D Φ.ofLp.2 0 ^ 2
  have hr2_nn : 0 ≤ r2 := by positivity
  have htau_const : τ = L * r2 ^ ((α + 2) / 2) := by
    have hm := ((mem_evenConstraintSet_iff L α τ Φ).1 hmem).2.2
    rw [← hm, lpPowerIntegral_def]
    have hcongr : (∫ x in (0 : ℝ)..L,
        ((eval1D Φ.ofLp.1 x) ^ 2 + (eval1D Φ.ofLp.2 x) ^ 2) ^ ((α + 2) / 2)) =
        ∫ _ in (0 : ℝ)..L, r2 ^ ((α + 2) / 2) :=
      intervalIntegral.integral_congr fun x _ ↦ by rw [hc1 x, hc2 x]
    rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hr2_eq : r2 = (τ / L) ^ (2 / (α + 2)) := by
    have hdiv : r2 ^ ((α + 2) / 2) = τ / L := by
      rw [htau_const, mul_div_cancel_left₀ _ hL.out.ne']
    rw [← hdiv, ← Real.rpow_mul hr2_nn]
    have hexp : (α + 2) / 2 * (2 / (α + 2)) = 1 := by field_simp [show α + 2 ≠ 0 by linarith]
    rw [hexp, Real.rpow_one]
  have hE_const : (1 / 2 : ℝ) * ω * L * (τ / L) ^ (2 / (α + 2)) ≤ energyB L ω Φ := by
    rw [energyB_def]
    have h1 : ‖Φ.ofLp.1.val‖ ^ 2 = L * eval1D Φ.ofLp.1 0 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← PeriodicSobolev.toL2_apply,
        inner_toL2_eq_intervalIntegral]
      have hc : (∫ x in (0 : ℝ)..L, eval1D Φ.ofLp.1 x * eval1D Φ.ofLp.1 x) =
          ∫ _ in (0 : ℝ)..L, eval1D Φ.ofLp.1 0 ^ 2 :=
        intervalIntegral.integral_congr fun x _ ↦ by rw [hc1 x, sq]
      rw [hc, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have h2 : ‖Φ.ofLp.2.val‖ ^ 2 = L * eval1D Φ.ofLp.2 0 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← PeriodicSobolev.toL2_apply,
        inner_toL2_eq_intervalIntegral]
      have hc : (∫ x in (0 : ℝ)..L, eval1D Φ.ofLp.2 x * eval1D Φ.ofLp.2 x) =
          ∫ _ in (0 : ℝ)..L, eval1D Φ.ofLp.2 0 ^ 2 :=
        intervalIntegral.integral_congr fun x _ ↦ by rw [hc2 x, sq]
      rw [hc, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [h1, h2, ← mul_add, show eval1D Φ.ofLp.1 0 ^ 2 + eval1D Φ.ofLp.2 0 ^ 2 = r2 by rfl, hr2_eq]
    have hg1 := periodicGradEnergy_nonneg Φ.ofLp.1
    have hg2 := periodicGradEnergy_nonneg Φ.ofLp.2
    linarith
  obtain ⟨M₁, hM₁_nn, hM₁⟩ := rpow_cubic_lower_bound (p := α + 2)
  obtain ⟨M₂, hM₂_nn, hM₂⟩ := rpow_quad_upper_bound (q := (α + 2) / 2) (by linarith)
  let κ : ℝ := 2 * Real.pi ^ 2 / (ω * L ^ 2) + 1 / 2
  have hκ_pos : 0 < κ := by positivity
  have hαL_pos : 0 < α * L ^ 2 := mul_pos hα (sq_pos_of_pos hL.out)
  have hωL_pos : 0 < ω * L ^ 2 := mul_pos hω (sq_pos_of_pos hL.out)
  have hα_gt : 4 * Real.pi ^ 2 / (ω * L ^ 2) < α := by
    have h1 : 4 * Real.pi ^ 2 < ω * (α * L ^ 2) := (div_lt_iff₀ hαL_pos).1 hcrit
    rw [div_lt_iff₀ hωL_pos]; linarith
  let δ : ℝ := ((α + 2) / 4) * (α - 4 * Real.pi ^ 2 / (ω * L ^ 2))
  have hδ_pos : 0 < δ := mul_pos (by linarith) (sub_pos.2 hα_gt)
  let B : ℝ := M₁ + M₂ * κ ^ 2 + 1
  have hB_pos : 0 < B := by positivity
  let ε : ℝ := min (min (1 / 2) (1 / Real.sqrt κ)) (δ / (2 * B))
  have hε_pos : 0 < ε := lt_min (lt_min (by norm_num) (by positivity)) (by positivity)
  have hε_half : ε ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hε_κ : κ * ε ^ 2 ≤ 1 := by
    have hle : ε ≤ 1 / Real.sqrt κ := (min_le_left _ _).trans (min_le_right _ _)
    have hsq : ε ^ 2 ≤ 1 / κ := by
      have h1 : ε ^ 2 ≤ (1 / Real.sqrt κ) ^ 2 := sq_le_sq' (by linarith) hle
      rwa [one_div, inv_pow, Real.sq_sqrt hκ_pos.le, ← one_div] at h1
    calc κ * ε ^ 2 ≤ κ * (1 / κ) := mul_le_mul_of_nonneg_left hsq hκ_pos.le
      _ = 1 := by field_simp [hκ_pos.ne']
  have hε_δ : B * ε < δ := by
    have hle : ε ≤ δ / (2 * B) := min_le_right _ _
    have hmul : B * ε ≤ δ / 2 := by
      calc B * ε ≤ B * (δ / (2 * B)) := mul_le_mul_of_nonneg_left hle hB_pos.le
        _ = δ / 2 := by field_simp [hB_pos.ne']
    linarith
  let f : ℝ → ℝ := fun x ↦ 1 + ε * Real.cos (2 * Real.pi * x / L)
  have hf_c1 : ContDiff ℝ 1 f := contDiff_const.add (contDiff_const.mul
    (Real.contDiff_cos.comp ((contDiff_const.mul contDiff_id).div_const L)))
  have hf_per : Function.Periodic f L := fun x ↦ by
    dsimp [f]
    rw [show 2 * Real.pi * (x + L) / L = 2 * Real.pi * x / L + 2 * Real.pi by
        field_simp [hL.out.ne'], Real.cos_add_two_pi]
  have hf_even : ∀ x, f (-x) = f x := fun x ↦ by
    dsimp [f]
    rw [show 2 * Real.pi * (-x) / L = -(2 * Real.pi * x / L) by ring, Real.cos_neg]
  have hf_pos (x : ℝ) : 0 < f x := by
    dsimp [f]; nlinarith [Real.neg_one_le_cos (2 * Real.pi * x / L)]
  have hf_deriv : deriv f = fun x ↦ -(2 * Real.pi * ε / L) * Real.sin (2 * Real.pi * x / L) :=
    funext fun x ↦ by
      have harg : HasDerivAt (fun t ↦ 2 * Real.pi * t / L) (2 * Real.pi / L) x := by
        simpa [mul_div_assoc] using ((hasDerivAt_id x).const_mul (2 * Real.pi)).div_const L
      have hd := (((Real.hasDerivAt_cos _).comp x harg).const_mul ε).const_add 1
      refine hd.deriv.trans ?_; ring
  obtain ⟨hIcos, hIcos2, hIsin2⟩ := trig_integrals_on_period hL.out
  let u : H1Per L := ofContDiffPeriodicH1 f hf_c1 hf_per
  let w : ProdH1Per L := WithLp.toLp 2 (u, (0 : H1Per L))
  have hgrad_w : ∫ x in (0 : ℝ)..L, (deriv f x) ^ 2 = (2 * Real.pi ^ 2 / L) * ε ^ 2 := by
    rw [hf_deriv]
    have hpull : ∫ x in (0 : ℝ)..L, (-(2 * Real.pi * ε / L) * Real.sin (2 * Real.pi * x / L)) ^ 2 =
        (-(2 * Real.pi * ε / L)) ^ 2 * ∫ x in (0 : ℝ)..L, Real.sin (2 * Real.pi * x / L) ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ ↦ mul_pow _ _ 2
    rw [hpull, hIsin2]; field_simp [hL.out.ne']
  have hL2_w : ∫ x in (0 : ℝ)..L, (f x) ^ 2 = L * (1 + ε ^ 2 / 2) := by
    have hexp : (fun x ↦ (f x) ^ 2) = fun x ↦
        1 + (2 * ε) * Real.cos (2 * Real.pi * x / L) +
          ε ^ 2 * Real.cos (2 * Real.pi * x / L) ^ 2 := funext fun x ↦ by dsimp [f]; ring
    have hcos_c : Continuous fun x : ℝ ↦ Real.cos (2 * Real.pi * x / L) :=
      Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const L)
    have hci1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 L :=
      continuous_const.intervalIntegrable 0 L
    have hci2 : IntervalIntegrable (fun x ↦ (2 * ε) * Real.cos (2 * Real.pi * x / L)) volume 0 L :=
      (continuous_const.mul hcos_c).intervalIntegrable 0 L
    have hci3 : IntervalIntegrable (fun x ↦ ε ^ 2 * Real.cos (2 * Real.pi * x / L) ^ 2)
        volume 0 L :=
      (continuous_const.mul (hcos_c.pow 2)).intervalIntegrable 0 L
    rw [hexp, intervalIntegral.integral_add (hci1.add hci2) hci3,
      intervalIntegral.integral_add hci1 hci2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hIcos, hIcos2]
    simp; ring
  have hEw : energyB L ω w = (1 / 2 : ℝ) * ω * L * (1 + κ * ε ^ 2) := by
    have hu_c1 : ContDiff ℝ 1 (eval1D u) := by rw [eval1D_ofContDiffPeriodicH1]; exact hf_c1
    rw [energyB_real_eq_integral hu_c1, eval1D_ofContDiffPeriodicH1, hgrad_w, hL2_w]
    dsimp [κ]; field_simp [hL.out.ne', hω.ne']; ring
  have hIw_ge : L * (1 + ((α + 2) * (α + 1) / 4) * ε ^ 2 - M₁ * ε ^ 3) ≤
      lpPowerIntegral L α w := by
    rw [lpPowerIntegral_real_eq_integral, eval1D_ofContDiffPeriodicH1]
    let q : ℝ → ℝ := fun x ↦ 1 + (α + 2) * (ε * Real.cos (2 * Real.pi * x / L)) +
      ((α + 2) * (α + 1) / 2) * (ε * Real.cos (2 * Real.pi * x / L)) ^ 2 - M₁ * ε ^ 3
    have hq_le : ∀ x ∈ Set.Icc (0 : ℝ) L, q x ≤ |f x| ^ (α + 2) := fun x _ ↦ by
      rw [abs_of_pos (hf_pos x)]
      let s := ε * Real.cos (2 * Real.pi * x / L)
      have hs_abs : |s| ≤ ε := by
        dsimp [s]; rw [abs_mul, abs_of_pos hε_pos]
        exact mul_le_of_le_one_right hε_pos.le (Real.abs_cos_le_one _)
      have h1 := hM₁ s (abs_le.1 (hs_abs.trans hε_half))
      have h3 : |s| ^ 3 ≤ ε ^ 3 := pow_le_pow_left₀ (abs_nonneg s) hs_abs 3
      rw [show α + 2 - 1 = α + 1 by ring] at h1
      dsimp [q, f]; nlinarith [mul_le_mul_of_nonneg_left h3 hM₁_nn]
    have hcos_c : Continuous fun x : ℝ ↦ Real.cos (2 * Real.pi * x / L) :=
      Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const L)
    have hq_cont : Continuous q :=
      ((continuous_const.add (continuous_const.mul (continuous_const.mul hcos_c))).add
        (continuous_const.mul ((continuous_const.mul hcos_c).pow 2))).sub continuous_const
    have hf_pow_cont : Continuous fun x ↦ |f x| ^ (α + 2) :=
      hf_c1.continuous.abs.rpow_const fun _ ↦ Or.inr (by linarith)
    have hint_le := intervalIntegral.integral_mono_on (μ := volume) hL.out.le
      (hq_cont.intervalIntegrable 0 L) (hf_pow_cont.intervalIntegrable 0 L) hq_le
    have hq_int : ∫ x in (0 : ℝ)..L, q x =
        L * (1 + ((α + 2) * (α + 1) / 4) * ε ^ 2 - M₁ * ε ^ 3) := by
      have hq_eq : q = fun x ↦
          (1 - M₁ * ε ^ 3) + ((α + 2) * ε) * Real.cos (2 * Real.pi * x / L) +
            (((α + 2) * (α + 1) / 2) * ε ^ 2) * Real.cos (2 * Real.pi * x / L) ^ 2 :=
        funext fun x ↦ by dsimp [q]; ring
      have hci1 : IntervalIntegrable (fun _ : ℝ ↦ 1 - M₁ * ε ^ 3) volume 0 L :=
        continuous_const.intervalIntegrable 0 L
      have hci2 : IntervalIntegrable (fun x ↦ ((α + 2) * ε) * Real.cos (2 * Real.pi * x / L))
          volume 0 L := (continuous_const.mul hcos_c).intervalIntegrable 0 L
      have hci3 : IntervalIntegrable
          (fun x ↦ (((α + 2) * (α + 1) / 2) * ε ^ 2) * Real.cos (2 * Real.pi * x / L) ^ 2)
          volume 0 L := (continuous_const.mul (hcos_c.pow 2)).intervalIntegrable 0 L
      rw [hq_eq, intervalIntegral.integral_add (hci1.add hci2) hci3,
        intervalIntegral.integral_add hci1 hci2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, hIcos, hIcos2]
      simp; ring
    linarith
  have hIw_pos : 0 < lpPowerIntegral L α w := by
    rw [lpPowerIntegral_real_eq_integral, eval1D_ofContDiffPeriodicH1]
    exact intervalIntegral.integral_pos hL.out
      (hf_c1.continuous.abs.rpow_const fun _ ↦ Or.inr (by linarith)).continuousOn
      (fun x _ ↦ Real.rpow_nonneg (abs_nonneg _) _) ⟨0, ⟨le_rfl, hL.out.le⟩,
        Real.rpow_pos_of_pos (abs_pos.2 (hf_pos 0).ne') _⟩
  have hstrict : (1 + κ * ε ^ 2) ^ ((α + 2) / 2) < lpPowerIntegral L α w / L :=
    poly_threshold_strict_ineq hM₂_nn hε_pos (hε_half.trans (by norm_num))
      (by dsimp [κ, δ]; ring) hε_δ (hM₂ (κ * ε ^ 2) ⟨by positivity, hε_κ⟩)
      ((le_div_iff₀ hL.out).2 (by linarith))
  let c : ℝ := (τ / lpPowerIntegral L α w) ^ (1 / (α + 2))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (div_pos hτ hIw_pos) _
  let v : ProdH1Per L := c • w
  have hv_mem : v ∈ evenConstraintSet L α τ := by
    refine (mem_evenConstraintSet_iff L α τ v).2 ⟨?_, ?_, ?_⟩
    · change IsEvenL2 (c • u).val
      rw [PeriodicSobolev.val_smul]
      exact (mem_evenL2Submodule_iff _).1 ((evenL2Submodule L).smul_mem c
        ((mem_evenL2Submodule_iff _).2 (isEvenL2_of_even_contDiff hf_c1 hf_per hf_even)))
    · change IsEvenL2 (c • (0 : H1Per L)).val
      rw [smul_zero, PeriodicSobolev.val_zero]
      exact (mem_evenL2Submodule_iff _).1 (evenL2Submodule L).zero_mem
    · dsimp [v]; rw [lpPowerIntegral_smul hc_pos.le]
      dsimp [c]
      rw [← Real.rpow_mul (div_pos hτ hIw_pos).le, one_div_mul_cancel (by linarith : α + 2 ≠ 0),
        Real.rpow_one, div_mul_cancel₀ τ hIw_pos.ne']
  have hv_lt : energyB L ω v < (1 / 2 : ℝ) * ω * L * (τ / L) ^ (2 / (α + 2)) := by
    dsimp [v]; rw [energyB_smul, hEw]
    have h1 : 1 + κ * ε ^ 2 < (lpPowerIntegral L α w / L) ^ (2 / (α + 2)) := by
      have hp := Real.rpow_lt_rpow (by positivity) hstrict (by positivity : (0 : ℝ) < 2 / (α + 2))
      rwa [← Real.rpow_mul (by positivity),
        show (α + 2) / 2 * (2 / (α + 2)) = 1 by field_simp [show α + 2 ≠ 0 by linarith],
        Real.rpow_one] at hp
    have hcsq : c ^ 2 = (τ / lpPowerIntegral L α w) ^ (2 / (α + 2)) := by
      dsimp [c]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (div_pos hτ hIw_pos).le]
      congr 1; ring
    rw [hcsq]
    have hmul_rpow : (τ / lpPowerIntegral L α w) ^ (2 / (α + 2)) *
        (lpPowerIntegral L α w / L) ^ (2 / (α + 2)) = (τ / L) ^ (2 / (α + 2)) := by
      rw [← Real.mul_rpow (div_pos hτ hIw_pos).le (div_pos hIw_pos hL.out).le]
      congr 1; field_simp [hIw_pos.ne', hL.out.ne']
    have hlt2 : (τ / lpPowerIntegral L α w) ^ (2 / (α + 2)) * (1 + κ * ε ^ 2) <
        (τ / L) ^ (2 / (α + 2)) := by
      rw [← hmul_rpow]
      exact mul_lt_mul_of_pos_left h1 (Real.rpow_pos_of_pos (div_pos hτ hIw_pos) _)
    have hfac : 0 < (1 / 2 : ℝ) * ω * L := mul_pos (mul_pos (by norm_num) hω) hL.out
    calc (τ / lpPowerIntegral L α w) ^ (2 / (α + 2)) * ((1 / 2 : ℝ) * ω * L * (1 + κ * ε ^ 2))
        = ((1 / 2 : ℝ) * ω * L) * ((τ / lpPowerIntegral L α w) ^ (2 / (α + 2)) *
            (1 + κ * ε ^ 2)) := by ring
      _ < ((1 / 2 : ℝ) * ω * L) * (τ / L) ^ (2 / (α + 2)) :=
          mul_lt_mul_of_pos_left hlt2 hfac
  have hle_min : energyB L ω Φ ≤ energyB L ω v := by
    rw [hmin, infEvenEnergy_def]
    exact csInf_le ⟨0, fun _ ⟨z, _, hz⟩ ↦ hz ▸ energyB_nonneg hω.le z⟩ ⟨v, hv_mem, rfl⟩
  linarith

/-- Corollary for real even minimizers: above $\omega > 4\pi^2 / (\alpha L^2)$, `eval1D u` is
non-constant. -/
theorem real_even_minimizer_nonconstant_of_large_omega {L α ω τ : ℝ} [hL : Fact (0 < L)]
    (hα : 0 < α) (hω : 0 < ω) (hτ : 0 < τ)
    (hcrit : 4 * Real.pi ^ 2 / (α * L ^ 2) < ω) {u : H1Per L}
    (hmem : WithLp.toLp 2 (u, (0 : H1Per L)) ∈ evenConstraintSet L α τ)
    (hmin : energyB L ω (WithLp.toLp 2 (u, (0 : H1Per L))) = infEvenEnergy L α ω τ) :
    ∃ x y, eval1D u x ≠ eval1D u y := by
  obtain ⟨x, y, hxy⟩ := even_minimizer_nonconstant_of_large_omega hα hω hτ hcrit hmem hmin
  refine ⟨x, y, fun heq ↦ hxy ?_⟩
  simp [evalC_def, eval1D_zero, heq]

end Papers.arxiv_2310_03467
