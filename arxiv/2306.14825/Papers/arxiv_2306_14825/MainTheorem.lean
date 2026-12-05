module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. M. Schütz, "Mesoscale mode coupling
   theory for the weakly asymmetric simple exclusion process", arXiv:2306.14825 (v1),
   https://arxiv.org/abs/2306.14825v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14825.SupercriticalMCT

/-!
# Theorem 1 Forward Direction and Refutation of Literal Global Uniqueness

This module formalizes the forward direction of Theorem 1 in Section 4.2 of Schütz
(`arXiv:2306.14825v1`) and refutes the literal global `if and only if` uniqueness claim
under standard Lean axioms:

- Forward implication of Theorem 1 (`theo_1_forward`, `theo_1_forward_rescaled`, and
  `sDiamondLap_theo_1` for `\label{DSFtheo}` and `\label{u1u2theo1}`).
- Refutations of the literal global `if and only if` in `\label{Theo:1}`:
  - `not_theo_1_only_if_of_sol` (parameterized by any solution of `\label{MCTint}`), and
  - `not_theo_1_only_if_ew_mctew` (unconditional zero-hypothesis refutation for `ewGaussianDSF`
    solving `\label{MCTintEW}` in the EW regime $\kappa > 1/2$).

## Main declarations

- `Papers.arxiv_2306_14825.sDiamondTheo1RHS`,
  `Papers.arxiv_2306_14825.sDiamondTheo1RHS_def`
- `Papers.arxiv_2306_14825.theo_1_forward`,
  `Papers.arxiv_2306_14825.theo_1_forward_rescaled`,
  `Papers.arxiv_2306_14825.sDiamondLap_theo_1`
- `Papers.arxiv_2306_14825.not_theo_1_only_if_of_sol`,
  `Papers.arxiv_2306_14825.not_theo_1_only_if_ew_mctew`

## Source correspondence

Corresponds to `PSPDEX_Schuetz_arxiv.tex` (`arXiv:2306.14825v1`):
- `\label{Theo:1}`, `\label{dMCTLFT4b}`:
  `theo_1_forward`, `theo_1_forward_rescaled`, `sDiamondLap_theo_1`, `not_theo_1_only_if_*`

## Formalization Notes

- The literal global `if and only if` in `\label{Theo:1}` fails because $(z_2, l_2, \chi_2)$ are
  undetermined for $0 \le \kappa < 1/2$, $(z_1, l_1, \chi_1)$ are undetermined for $\kappa > 1/2$,
  and all six scaling parameters are undetermined for $\chi < \mathring{\chi}$
  (`not_theo_1_only_if_of_sol`, `not_theo_1_only_if_ew_mctew`). Sharp regime-by-regime uniqueness
  repairs appear in `Papers.arxiv_2306_14825.Theorem1Repairs`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_14825

open MeasureTheory Real Filter
open scoped Topology

/-! ### Forward implication of Theorem 1 -/

section TheoremOneForward

private lemma mTildeDiamond_nonneg_of_nonneg {χ χ₁ χ₂ z₁ z₂ : ℝ} {s : ℝ → ℝ → ℝ}
    (hs_nn : ∀ u v, 0 ≤ s u v) (x y : ℝ) :
    0 ≤ mTildeDiamond χ χ₁ χ₂ z₁ z₂ s x y := by
  have h0 : ∀ a b, 0 ≤ mTildeZero z₁ z₂ s a b := fun a b ↦ by
    rw [mTildeZero_def]
    exact mul_nonneg (by positivity)
      (MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun _ _ ↦
        mul_nonneg (Real.exp_pos _).le
          (MeasureTheory.integral_nonneg fun _ ↦ mul_nonneg (hs_nn _ _) (hs_nn _ _)))
  have hs : ∀ a b, 0 ≤ mTildeStar z₁ z₂ s a b := fun a b ↦ by
    rw [mTildeStar_def]
    exact mul_nonneg (by positivity)
      (MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun _ _ ↦
        mul_nonneg (Real.exp_pos _).le
          (MeasureTheory.integral_nonneg fun _ ↦ mul_nonneg (hs_nn _ _) (hs_nn _ _)))
  have hc : ∀ a b, 0 ≤ mCheckStar z₁ z₂ s a b := fun a b ↦ by
    rw [mCheckStar_def]
    exact mul_nonneg (by positivity)
      (MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun _ _ ↦
        MeasureTheory.integral_nonneg fun _ ↦ mul_nonneg (hs_nn _ _) (hs_nn _ _))
  rw [mTildeDiamond_def]
  split_ifs <;> first | exact h0 _ _ | exact hs _ _ | exact hc _ _

private lemma tendsto_rpow_nhdsWithin_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ε : ℝ ↦ ε ^ c) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).rpow_const_nhds_zero hc

private lemma scalVarTildeU_kpz_sq {g p ω : ℝ} :
    (scalVarTildeU (Real.sqrt 2 * |g|) (3 / 2) p ω) ^ 2 =
      2 * g ^ 2 * (|p| ^ (3 : ℕ) / ω ^ 2) := by
  rw [scalVarTildeU_def, div_pow, mul_pow, mul_pow,
    Real.sq_sqrt two_pos.le, sq_abs,
    ← Real.rpow_natCast (|p| ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul (abs_nonneg p)]
  norm_num
  ring

private lemma scalVarTildeU_ew_eq {D p ω : ℝ} :
    scalVarTildeU D 2 p ω = (|p| ^ 2 / ω) * D := by
  rw [scalVarTildeU_def, Real.rpow_two]
  ring

private lemma theo_1_bracket_tendsto {D g κ χ p ω M : ℝ} {s : ℝ → ℝ → ℝ}
    {b₁ b₂ : ℝ → ℝ}
    (hD : 0 < D) (hg : g ≠ 0) (hp : p ≠ 0) (hω : 0 < ω)
    (hs_init : s 0 0 = 1) (hs_nn : ∀ u v, 0 ≤ s u v)
    (hs_cont : Continuous (Function.uncurry s))
    (hmct : SatisfiesMCTInt (3 / 2) 2 s)
    (hM : ∀ u v, |s u v| ≤ M)
    (hb₁_bound : ∀ u v, |s u v| ≤ b₁ |u|) (hb₂_bound : ∀ u v, |s u v| ≤ b₂ |v|)
    (hb₁_int : IntegrableOn b₁ (Set.Ioi 0))
    (hb₁_anti : AntitoneOn b₁ (Set.Ici 0))
    (hb₁_s_tau_int : ∀ x > 0, IntegrableOn (fun τ ↦ b₁ ((x * τ) ^ (1 / (3 / 2 : ℝ)))) (Set.Ioi 0))
    (hb₂_s_tau_int : ∀ y > 0, IntegrableOn (fun τ ↦ b₂ ((y * τ) ^ (1 / (2 : ℝ)))) (Set.Ioi 0))
    (hb₁_m_tau_int : ∀ x > 0,
      IntegrableOn (fun τ ↦ b₁ ((x * τ) ^ (1 / (3 / 2 : ℝ)) / 2) / (x * τ) ^ (1 / (3 / 2 : ℝ)))
        (Set.Ioi 0)) :
    let χ₁ := 3 / 2 + κ
    let χ₂ := (2 : ℝ)
    let l₁ := Real.sqrt 2 * |g|
    let l₂ := D
    let u₁ := scalVarTildeU l₁ (3 / 2) p ω
    let u₂ := scalVarTildeU l₂ 2 p ω
    let rhs := sTildeDiamond χ χ₁ χ₂ (3 / 2) 2 s u₁ u₂
    0 < rhs ∧
      Tendsto (dMCTLFT4BracketRescaled D g κ χ χ₁ χ₂ (3 / 2) 2 l₁ l₂ s p ω)
        (𝓝[>] (0 : ℝ)) (𝓝 rhs⁻¹) ∧
      Tendsto (dMCTLFT4Bracket D g κ χ χ₁ χ₂ (3 / 2) 2 l₁ l₂ s p ω)
        (𝓝[>] (0 : ℝ)) (𝓝 rhs⁻¹) := by
  dsimp only
  set χ₁ := 3 / 2 + κ
  set χ₂ := (2 : ℝ)
  set z₁ := (3 / 2 : ℝ)
  set z₂ := (2 : ℝ)
  set l₁ := Real.sqrt 2 * |g|
  set l₂ := D
  set θ := thetaRing χ χ₁ χ₂
  set φ := phiRing χ χ₁ χ₂ z₁ z₂
  set u₁ := scalVarTildeU l₁ z₁ p ω
  set u₂ := scalVarTildeU l₂ z₂ p ω
  set mD := mTildeDiamond χ χ₁ χ₂ z₁ z₂ s u₁ u₂
  set sD := sTildeDiamond χ χ₁ χ₂ z₁ z₂ s u₁ u₂
  have hz₁ : (1 : ℝ) < z₁ := by dsimp [z₁]; norm_num
  have hz₁_pos : 0 < z₁ := zero_lt_one.trans hz₁
  have hz₂_pos : 0 < z₂ := by dsimp [z₂]; norm_num
  have hl₁_pos : 0 < l₁ := by dsimp [l₁]; positivity
  have hpabs : 0 < |p| := abs_pos.mpr hp
  have hu₁_pos : 0 < u₁ := by dsimp [u₁]; rw [scalVarTildeU_def]; positivity
  have hu₂_pos : 0 < u₂ := by dsimp [u₂]; rw [scalVarTildeU_def]; positivity
  have he : Tendsto (fun ε : ℝ ↦ lapEigenval (ε * |p|) / (ε ^ 2 * |p| ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 1) :=
    tendsto_lapEigenval_div_sq hp
  have hcheck : SatisfiesCheckMCTInt z₁ z₂ s :=
    satisfiesCheckMCTInt_of_satisfiesMCTInt hz₁_pos hz₂_pos hs_init hs_nn hs_cont hmct
      hb₁_bound hb₂_bound hb₁_int hb₁_anti hb₁_s_tau_int hb₂_s_tau_int hb₁_m_tau_int
  have hcore : ∀ L : ℝ,
      Tendsto (dMCTLFT4BracketRescaled D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ s p ω)
        (𝓝[>] (0 : ℝ)) (𝓝 L) →
      L = sD⁻¹ → 0 < sD →
      0 < sD ∧
        Tendsto (dMCTLFT4BracketRescaled D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ s p ω)
          (𝓝[>] (0 : ℝ)) (𝓝 sD⁻¹) ∧
        Tendsto (dMCTLFT4Bracket D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ s p ω)
          (𝓝[>] (0 : ℝ)) (𝓝 sD⁻¹) := by
    intro L hL hEq hspos
    rw [hEq] at hL
    rcases le_or_gt (chiRing χ₁ χ₂) χ with hge | hlt
    · have hbr : dMCTLFT4Bracket D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ s p ω =
          dMCTLFT4BracketRescaled D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ s p ω := by
        ext ε
        exact dMCTLFT4Bracket_eq_rescaled_of_ge hz₁_pos hz₂_pos hge
      exact ⟨hspos, hL, hbr ▸ hL⟩
    · have hθ_eq : thetaRing χ χ₁ χ₂ = χ := by
        rw [thetaRing_def]
        exact min_eq_left (by simpa [chiRing_def] using hlt.le)
      have hsub_pos : 0 < 3 + 2 * κ - 2 * thetaRing χ χ₁ χ₂ := by
        have h1 : χ < 3 / 2 + κ :=
          lt_of_lt_of_le hlt (by rw [chiRing_def]; exact min_le_left _ _)
        rw [hθ_eq]
        linarith
      have h2χ_pos : 0 < 2 - thetaRing χ χ₁ χ₂ := by
        have h2 : χ < 2 := lt_of_lt_of_le hlt (by rw [chiRing_def]; exact min_le_right _ _)
        rw [hθ_eq]
        linarith
      have hdiff_res :
          Tendsto (dMCTLFT4Bracket D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ s p ω) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        have hbr : ∀ ε : ℝ, dMCTLFT4Bracket D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ s p ω ε =
            1 + (lapEigenval (ε * |p|) / (ε ^ 2 * |p| ^ 2)) *
              (ε ^ (2 - thetaRing χ χ₁ χ₂) * (|p| ^ 2 / ω) * D +
                2 * g ^ 2 * ε ^ (3 + 2 * κ - 2 * thetaRing χ χ₁ χ₂) *
                  (|p| ^ 3 / ω ^ 2) * mD) := fun ε ↦ by
          rw [dMCTLFT4Bracket_def, hθ_eq, sub_self, Real.rpow_zero]
        have hlim : Tendsto (fun ε ↦ 1 + (lapEigenval (ε * |p|) / (ε ^ 2 * |p| ^ 2)) *
              (ε ^ (2 - thetaRing χ χ₁ χ₂) * (|p| ^ 2 / ω) * D +
                2 * g ^ 2 * ε ^ (3 + 2 * κ - 2 * thetaRing χ χ₁ χ₂) *
                  (|p| ^ 3 / ω ^ 2) * mD))
            (𝓝[>] (0 : ℝ)) (𝓝 (1 + 1 * (0 * (|p| ^ 2 / ω) * D +
              2 * g ^ 2 * 0 * (|p| ^ 3 / ω ^ 2) * mD))) :=
          tendsto_const_nhds.add (he.mul (((tendsto_rpow_nhdsWithin_zero h2χ_pos).mul_const _
            |>.mul_const _).add (((tendsto_const_nhds.mul
              (tendsto_rpow_nhdsWithin_zero hsub_pos)).mul_const _).mul_const _)))
        simp only [zero_mul, add_zero, mul_zero] at hlim
        exact hlim.congr (fun ε ↦ (hbr ε).symm)
      have hs_one : sD = 1 := sTildeDiamond_lt hlt
      rw [hs_one, inv_one]
      rw [hs_one, inv_one] at hL
      exact ⟨zero_lt_one, hL, hdiff_res⟩
  rcases lt_trichotomy χ (chiRing χ₁ χ₂) with hlt | heq | hgt
  · have hθ_eq : thetaRing χ χ₁ χ₂ = χ := by
      rw [thetaRing_def]
      exact min_eq_left (by simpa [chiRing_def] using hlt.le)
    have h2_pos : 0 < 2 - thetaRing χ χ₁ χ₂ := by
      have h2 : χ < 2 := lt_of_lt_of_le hlt (by rw [chiRing_def]; exact min_le_right _ _)
      rw [hθ_eq]
      linarith
    have h3_pos : 0 < 3 + 2 * κ - 2 * thetaRing χ χ₁ χ₂ - phiRing χ χ₁ χ₂ z₁ z₂ :=
      three_add_two_mul_kappa_sub_two_theta_sub_phi_pos hlt
    have hbr : Tendsto (dMCTLFT4BracketRescaled D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ s p ω)
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hfun : ∀ ε : ℝ, dMCTLFT4BracketRescaled D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ s p ω ε =
          1 + (lapEigenval (ε * |p|) / (ε ^ 2 * |p| ^ 2)) *
            (ε ^ (2 - thetaRing χ χ₁ χ₂) * (|p| ^ 2 / ω) * D +
              2 * g ^ 2 * ε ^ (3 + 2 * κ - 2 * thetaRing χ χ₁ χ₂ - phiRing χ χ₁ χ₂ z₁ z₂) *
                (|p| ^ 3 / ω ^ 2) * mD) := fun ε ↦ by
        rw [dMCTLFT4BracketRescaled_def, hθ_eq, sub_self, Real.rpow_zero]
      have hlim : Tendsto (fun ε ↦ 1 + (lapEigenval (ε * |p|) / (ε ^ 2 * |p| ^ 2)) *
            (ε ^ (2 - thetaRing χ χ₁ χ₂) * (|p| ^ 2 / ω) * D +
              2 * g ^ 2 * ε ^ (3 + 2 * κ - 2 * thetaRing χ χ₁ χ₂ - phiRing χ χ₁ χ₂ z₁ z₂) *
                (|p| ^ 3 / ω ^ 2) * mD))
          (𝓝[>] (0 : ℝ)) (𝓝 (1 + 1 * (0 * (|p| ^ 2 / ω) * D +
            2 * g ^ 2 * 0 * (|p| ^ 3 / ω ^ 2) * mD))) :=
        tendsto_const_nhds.add (he.mul (((tendsto_rpow_nhdsWithin_zero h2_pos).mul_const _
          |>.mul_const _).add (((tendsto_const_nhds.mul
            (tendsto_rpow_nhdsWithin_zero h3_pos)).mul_const _).mul_const _)))
      simp only [zero_mul, add_zero, mul_zero] at hlim
      exact hlim.congr (fun ε ↦ (hfun ε).symm)
    have hs1 : sD = 1 := sTildeDiamond_lt hlt
    exact hcore 1 hbr (by rw [hs1, inv_one]) (by rw [hs1]; exact zero_lt_one)
  · have hφ : phiRing χ χ₁ χ₂ z₁ z₂ = 0 := phiRing_eq_zero_of_ge hz₁_pos hz₂_pos heq.symm.le
    have hθ_eq : thetaRing χ χ₁ χ₂ = χ := by
      rw [thetaRing_def]
      exact min_eq_left (by simpa [chiRing_def] using heq.le)
    have hχθ : χ - thetaRing χ χ₁ χ₂ = 0 := sub_eq_zero.mpr hθ_eq.symm
    rcases lt_trichotomy κ (1 / 2) with hκ_lt | hκ_eq | hκ_gt
    · have h12 : χ₁ < χ₂ := by dsimp [χ₁, χ₂]; linarith
      have hθ1 : thetaRing χ χ₁ χ₂ = χ₁ := by
        rw [hθ_eq, heq, chiRing_def, min_eq_left h12.le]
      have h2_pos : 0 < 2 - thetaRing χ χ₁ χ₂ := by rw [hθ1]; dsimp [χ₁]; linarith
      have h3_eq : 3 + 2 * κ - 2 * thetaRing χ χ₁ χ₂ - phiRing χ χ₁ χ₂ z₁ z₂ = 0 := by
        rw [hθ1, hφ]; dsimp [χ₁]; linarith
      have hs_eq : sD = sTildeStar z₁ z₂ s u₁ 0 := sTildeDiamond_eq_lt heq h12
      have hbr : Tendsto (dMCTLFT4BracketRescaled D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ s p ω)
          (𝓝[>] (0 : ℝ)) (𝓝 (1 + u₁ ^ 2 * mTildeStar z₁ z₂ s u₁ 0)) := by
        have hfun : ∀ ε : ℝ, dMCTLFT4BracketRescaled D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ s p ω ε =
            1 + (lapEigenval (ε * |p|) / (ε ^ 2 * |p| ^ 2)) *
              (ε ^ (2 - thetaRing χ χ₁ χ₂) * (|p| ^ 2 / ω) * D +
                u₁ ^ 2 * mTildeStar z₁ z₂ s u₁ 0) := fun ε ↦ by
          rw [dMCTLFT4BracketRescaled_def, hχθ, h3_eq, Real.rpow_zero, mul_one,
            mTildeDiamond_eq_lt heq h12]
          have hsq : u₁ ^ 2 = 2 * g ^ 2 * (|p| ^ 3 / ω ^ 2) := by
            simpa [u₁, l₁, z₁] using scalVarTildeU_kpz_sq (g := g) (p := p) (ω := ω)
          rw [← hsq]
        have hlim : Tendsto (fun ε ↦ 1 + (lapEigenval (ε * |p|) / (ε ^ 2 * |p| ^ 2)) *
              (ε ^ (2 - thetaRing χ χ₁ χ₂) * (|p| ^ 2 / ω) * D +
                u₁ ^ 2 * mTildeStar z₁ z₂ s u₁ 0))
            (𝓝[>] (0 : ℝ)) (𝓝 (1 + 1 * (0 * (|p| ^ 2 / ω) * D +
              u₁ ^ 2 * mTildeStar z₁ z₂ s u₁ 0))) :=
          tendsto_const_nhds.add (he.mul (((tendsto_rpow_nhdsWithin_zero h2_pos).mul_const _
            |>.mul_const _).add tendsto_const_nhds))
        simp only [zero_mul, zero_add, one_mul] at hlim
        exact hlim.congr (fun ε ↦ (hfun ε).symm)
      have hs_pos : 0 < sD := by
        rw [hs_eq]
        exact sTildeStar_pos_of_nonneg hz₁_pos hz₂_pos hu₁_pos.le le_rfl hs_init hs_nn hs_cont hM
      have hs_inv : 1 + u₁ ^ 2 * mTildeStar z₁ z₂ s u₁ 0 = sD⁻¹ := by
        rw [hs_eq]
        rw [satisfiesMCTInt_def] at hmct
        have hm := (hmct u₁ hu₁_pos.le 0 le_rfl).2
        rw [add_zero] at hm
        rw [hm, inv_inv]
      exact hcore _ hbr hs_inv hs_pos
    · have h12 : χ₁ = χ₂ := by dsimp [χ₁, χ₂]; linarith
      have hθ2 : thetaRing χ χ₁ χ₂ = 2 := by
        rw [hθ_eq, heq, chiRing_def, h12, min_self]
      have h2_eq : 2 - thetaRing χ χ₁ χ₂ = 0 := by rw [hθ2]; ring
      have h3_eq : 3 + 2 * κ - 2 * thetaRing χ χ₁ χ₂ - phiRing χ χ₁ χ₂ z₁ z₂ = 0 := by
        rw [hθ2, hφ]; linarith
      have hs_eq : sD = sTildeStar z₁ z₂ s u₁ u₂ := sTildeDiamond_eq_eq heq h12
      have hbr : Tendsto (dMCTLFT4BracketRescaled D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ s p ω)
          (𝓝[>] (0 : ℝ)) (𝓝 (1 + u₂ + u₁ ^ 2 * mTildeStar z₁ z₂ s u₁ u₂)) := by
        have hfun : ∀ ε : ℝ, dMCTLFT4BracketRescaled D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ s p ω ε =
            1 + (lapEigenval (ε * |p|) / (ε ^ 2 * |p| ^ 2)) *
              (u₂ + u₁ ^ 2 * mTildeStar z₁ z₂ s u₁ u₂) := fun ε ↦ by
          rw [dMCTLFT4BracketRescaled_def, hχθ, h2_eq, h3_eq, Real.rpow_zero, one_mul, mul_one,
            mTildeDiamond_eq_eq heq h12]
          have hsq : u₁ ^ 2 = 2 * g ^ 2 * (|p| ^ 3 / ω ^ 2) := by
            simpa [u₁, l₁, z₁] using scalVarTildeU_kpz_sq (g := g) (p := p) (ω := ω)
          have hew : u₂ = (|p| ^ 2 / ω) * D := by
            simpa [u₂, l₂, z₂] using scalVarTildeU_ew_eq (D := D) (p := p) (ω := ω)
          rw [← hsq, ← hew]
        have hlim : Tendsto (fun ε ↦ 1 + (lapEigenval (ε * |p|) / (ε ^ 2 * |p| ^ 2)) *
              (u₂ + u₁ ^ 2 * mTildeStar z₁ z₂ s u₁ u₂))
            (𝓝[>] (0 : ℝ)) (𝓝 (1 + 1 * (u₂ + u₁ ^ 2 * mTildeStar z₁ z₂ s u₁ u₂))) :=
          tendsto_const_nhds.add (he.mul tendsto_const_nhds)
        rw [one_mul, ← add_assoc] at hlim
        exact hlim.congr (fun ε ↦ (hfun ε).symm)
      have hs_pos : 0 < sD := by
        rw [hs_eq]
        exact sTildeStar_pos_of_nonneg hz₁_pos hz₂_pos hu₁_pos.le hu₂_pos.le hs_init hs_nn
          hs_cont hM
      have hs_inv : 1 + u₂ + u₁ ^ 2 * mTildeStar z₁ z₂ s u₁ u₂ = sD⁻¹ := by
        rw [hs_eq]
        rw [satisfiesMCTInt_def] at hmct
        have hm := (hmct u₁ hu₁_pos.le u₂ hu₂_pos.le).2
        rw [hm, inv_inv]
      exact hcore _ hbr hs_inv hs_pos
    · have h12 : χ₂ < χ₁ := by dsimp [χ₁, χ₂]; linarith
      have hθ2 : thetaRing χ χ₁ χ₂ = 2 := by
        rw [hθ_eq, heq, chiRing_def, min_eq_right h12.le]
      have h2_eq : 2 - thetaRing χ χ₁ χ₂ = 0 := by rw [hθ2]; ring
      have h3_pos : 0 < 3 + 2 * κ - 2 * thetaRing χ χ₁ χ₂ - phiRing χ χ₁ χ₂ z₁ z₂ := by
        rw [hθ2, hφ]; linarith
      have hs_eq : sD = sTildeStar z₁ z₂ s 0 u₂ := sTildeDiamond_eq_gt heq h12
      have hbr : Tendsto (dMCTLFT4BracketRescaled D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ s p ω)
          (𝓝[>] (0 : ℝ)) (𝓝 (1 + u₂)) := by
        have hfun : ∀ ε : ℝ, dMCTLFT4BracketRescaled D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ s p ω ε =
            1 + (lapEigenval (ε * |p|) / (ε ^ 2 * |p| ^ 2)) *
              (u₂ + 2 * g ^ 2 *
                ε ^ (3 + 2 * κ - 2 * thetaRing χ χ₁ χ₂ - phiRing χ χ₁ χ₂ z₁ z₂) *
                (|p| ^ 3 / ω ^ 2) * mD) := fun ε ↦ by
          rw [dMCTLFT4BracketRescaled_def, hχθ, h2_eq, Real.rpow_zero, one_mul]
          have hew : u₂ = (|p| ^ 2 / ω) * D := by
            simpa [u₂, l₂, z₂] using scalVarTildeU_ew_eq (D := D) (p := p) (ω := ω)
          rw [← hew]
        have hlim : Tendsto (fun ε ↦ 1 + (lapEigenval (ε * |p|) / (ε ^ 2 * |p| ^ 2)) *
              (u₂ + 2 * g ^ 2 *
                ε ^ (3 + 2 * κ - 2 * thetaRing χ χ₁ χ₂ - phiRing χ χ₁ χ₂ z₁ z₂) *
                (|p| ^ 3 / ω ^ 2) * mD))
            (𝓝[>] (0 : ℝ)) (𝓝 (1 + 1 * (u₂ + 2 * g ^ 2 * 0 * (|p| ^ 3 / ω ^ 2) * mD))) :=
          tendsto_const_nhds.add (he.mul (tendsto_const_nhds.add
            (((tendsto_const_nhds.mul (tendsto_rpow_nhdsWithin_zero h3_pos)).mul_const _)
              |>.mul_const _)))
        simp only [mul_zero, zero_mul, add_zero, one_mul] at hlim
        exact hlim.congr (fun ε ↦ (hfun ε).symm)
      have hs_pos : 0 < sD := by
        rw [hs_eq]
        exact sTildeStar_pos_of_nonneg hz₁_pos hz₂_pos le_rfl hu₂_pos.le hs_init hs_nn hs_cont hM
      have hs_inv : 1 + u₂ = sD⁻¹ := by
        rw [hs_eq]
        have hew := satisfiesMCTIntEW_of_satisfiesMCTInt hmct
        rw [satisfiesMCTIntEW_def] at hew
        rw [hew u₂ hu₂_pos.le, inv_inv]
      exact hcore _ hbr hs_inv hs_pos
  · have hφ : phiRing χ χ₁ χ₂ z₁ z₂ = 0 := phiRing_eq_zero_of_ge hz₁_pos hz₂_pos hgt.le
    have hθ_eq : thetaRing χ χ₁ χ₂ = chiRing χ₁ χ₂ := by
      have hmin : min χ₁ χ₂ ≤ χ := by rw [← chiRing_def]; exact hgt.le
      rw [thetaRing_def, chiRing_def]
      exact min_eq_right hmin
    have hχθ_pos : 0 < χ - thetaRing χ χ₁ χ₂ := sub_pos.mpr (hθ_eq ▸ hgt)
    rcases lt_trichotomy κ (1 / 2) with hκ_lt | hκ_eq | hκ_gt
    · have h12 : χ₁ < χ₂ := by dsimp [χ₁, χ₂]; linarith
      have hθ1 : thetaRing χ χ₁ χ₂ = χ₁ := by
        rw [hθ_eq, chiRing_def, min_eq_left h12.le]
      have h2_pos : 0 < 2 - thetaRing χ χ₁ χ₂ := by rw [hθ1]; dsimp [χ₁]; linarith
      have h3_eq : 3 + 2 * κ - 2 * thetaRing χ χ₁ χ₂ - phiRing χ χ₁ χ₂ z₁ z₂ = 0 := by
        rw [hθ1, hφ]; dsimp [χ₁]; linarith
      have hs_eq : sD = sCheckStar z₁ z₂ s u₁ 0 := sTildeDiamond_gt_lt hgt h12
      have hbr : Tendsto (dMCTLFT4BracketRescaled D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ s p ω)
          (𝓝[>] (0 : ℝ)) (𝓝 (u₁ ^ 2 * mCheckStar z₁ z₂ s u₁ 0)) := by
        have hfun : ∀ ε : ℝ, dMCTLFT4BracketRescaled D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ s p ω ε =
            ε ^ (χ - thetaRing χ χ₁ χ₂) + (lapEigenval (ε * |p|) / (ε ^ 2 * |p| ^ 2)) *
              (ε ^ (2 - thetaRing χ χ₁ χ₂) * (|p| ^ 2 / ω) * D +
                u₁ ^ 2 * mCheckStar z₁ z₂ s u₁ 0) := fun ε ↦ by
          rw [dMCTLFT4BracketRescaled_def, h3_eq, Real.rpow_zero, mul_one,
            mTildeDiamond_gt_lt hgt h12]
          have hsq : u₁ ^ 2 = 2 * g ^ 2 * (|p| ^ 3 / ω ^ 2) := by
            simpa [u₁, l₁, z₁] using scalVarTildeU_kpz_sq (g := g) (p := p) (ω := ω)
          rw [← hsq]
        have hlim : Tendsto (fun ε ↦ ε ^ (χ - thetaRing χ χ₁ χ₂) +
              (lapEigenval (ε * |p|) / (ε ^ 2 * |p| ^ 2)) *
                (ε ^ (2 - thetaRing χ χ₁ χ₂) * (|p| ^ 2 / ω) * D +
                  u₁ ^ 2 * mCheckStar z₁ z₂ s u₁ 0))
            (𝓝[>] (0 : ℝ)) (𝓝 (0 + 1 * (0 * (|p| ^ 2 / ω) * D +
              u₁ ^ 2 * mCheckStar z₁ z₂ s u₁ 0))) :=
          (tendsto_rpow_nhdsWithin_zero hχθ_pos).add (he.mul (((tendsto_rpow_nhdsWithin_zero h2_pos)
            |>.mul_const _ |>.mul_const _).add tendsto_const_nhds))
        simp only [zero_mul, zero_add, one_mul] at hlim
        exact hlim.congr (fun ε ↦ (hfun ε).symm)
      rw [satisfiesCheckMCTInt_def] at hcheck
      rcases hcheck u₁ hu₁_pos.le 0 le_rfl (Or.inl hu₁_pos.ne') with ⟨hden, hsc⟩
      rw [zero_add] at hden hsc
      have hs_pos : 0 < sD := by
        rw [hs_eq, hsc]
        have hm_pos : 0 < mCheckStar z₁ z₂ s u₁ 0 :=
          mCheckStar_pos_of_pos hz₁_pos hz₂_pos hu₁_pos le_rfl hs_init hs_nn hs_cont hb₁_bound
            hb₁_int hb₁_anti (hb₁_m_tau_int u₁ hu₁_pos)
        positivity
      exact hcore _ hbr (by rw [hs_eq, hsc, inv_inv]) hs_pos
    · have h12 : χ₁ = χ₂ := by dsimp [χ₁, χ₂]; linarith
      have hθ2 : thetaRing χ χ₁ χ₂ = 2 := by
        rw [hθ_eq, chiRing_def, h12, min_self]
      have h2_eq : 2 - thetaRing χ χ₁ χ₂ = 0 := by rw [hθ2]; ring
      have h3_eq : 3 + 2 * κ - 2 * thetaRing χ χ₁ χ₂ - phiRing χ χ₁ χ₂ z₁ z₂ = 0 := by
        rw [hθ2, hφ]; linarith
      have hs_eq : sD = sCheckStar z₁ z₂ s u₁ u₂ := sTildeDiamond_gt_eq hgt h12
      have hbr : Tendsto (dMCTLFT4BracketRescaled D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ s p ω)
          (𝓝[>] (0 : ℝ)) (𝓝 (u₂ + u₁ ^ 2 * mCheckStar z₁ z₂ s u₁ u₂)) := by
        have hfun : ∀ ε : ℝ, dMCTLFT4BracketRescaled D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ s p ω ε =
            ε ^ (χ - thetaRing χ χ₁ χ₂) + (lapEigenval (ε * |p|) / (ε ^ 2 * |p| ^ 2)) *
              (u₂ + u₁ ^ 2 * mCheckStar z₁ z₂ s u₁ u₂) := fun ε ↦ by
          rw [dMCTLFT4BracketRescaled_def, h2_eq, h3_eq, Real.rpow_zero, one_mul, mul_one,
            mTildeDiamond_gt_eq hgt h12]
          have hsq : u₁ ^ 2 = 2 * g ^ 2 * (|p| ^ 3 / ω ^ 2) := by
            simpa [u₁, l₁, z₁] using scalVarTildeU_kpz_sq (g := g) (p := p) (ω := ω)
          have hew : u₂ = (|p| ^ 2 / ω) * D := by
            simpa [u₂, l₂, z₂] using scalVarTildeU_ew_eq (D := D) (p := p) (ω := ω)
          rw [← hsq, ← hew]
        have hlim : Tendsto (fun ε ↦ ε ^ (χ - thetaRing χ χ₁ χ₂) +
              (lapEigenval (ε * |p|) / (ε ^ 2 * |p| ^ 2)) *
                (u₂ + u₁ ^ 2 * mCheckStar z₁ z₂ s u₁ u₂))
            (𝓝[>] (0 : ℝ)) (𝓝 (0 + 1 * (u₂ + u₁ ^ 2 * mCheckStar z₁ z₂ s u₁ u₂))) :=
          (tendsto_rpow_nhdsWithin_zero hχθ_pos).add (he.mul tendsto_const_nhds)
        rw [zero_add, one_mul] at hlim
        exact hlim.congr (fun ε ↦ (hfun ε).symm)
      rw [satisfiesCheckMCTInt_def] at hcheck
      rcases hcheck u₁ hu₁_pos.le u₂ hu₂_pos.le (Or.inl hu₁_pos.ne') with ⟨hden, hsc⟩
      have hs_pos : 0 < sD := by
        rw [hs_eq, hsc]
        have hm_pos : 0 < mCheckStar z₁ z₂ s u₁ u₂ :=
          mCheckStar_pos_of_pos hz₁_pos hz₂_pos hu₁_pos hu₂_pos.le hs_init hs_nn hs_cont
            hb₁_bound hb₁_int hb₁_anti (hb₁_m_tau_int u₁ hu₁_pos)
        positivity
      exact hcore _ hbr (by rw [hs_eq, hsc, inv_inv]) hs_pos
    · have h12 : χ₂ < χ₁ := by dsimp [χ₁, χ₂]; linarith
      have hθ2 : thetaRing χ χ₁ χ₂ = 2 := by
        rw [hθ_eq, chiRing_def, min_eq_right h12.le]
      have h2_eq : 2 - thetaRing χ χ₁ χ₂ = 0 := by rw [hθ2]; ring
      have h3_pos : 0 < 3 + 2 * κ - 2 * thetaRing χ χ₁ χ₂ - phiRing χ χ₁ χ₂ z₁ z₂ := by
        rw [hθ2, hφ]; linarith
      have hs_eq : sD = sCheckStar z₁ z₂ s 0 u₂ := sTildeDiamond_gt_gt hgt h12
      have hbr : Tendsto (dMCTLFT4BracketRescaled D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ s p ω)
          (𝓝[>] (0 : ℝ)) (𝓝 u₂) := by
        have hfun : ∀ ε : ℝ, dMCTLFT4BracketRescaled D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ s p ω ε =
            ε ^ (χ - thetaRing χ χ₁ χ₂) + (lapEigenval (ε * |p|) / (ε ^ 2 * |p| ^ 2)) *
              (u₂ + 2 * g ^ 2 *
                ε ^ (3 + 2 * κ - 2 * thetaRing χ χ₁ χ₂ - phiRing χ χ₁ χ₂ z₁ z₂) *
                (|p| ^ 3 / ω ^ 2) * mD) := fun ε ↦ by
          rw [dMCTLFT4BracketRescaled_def, h2_eq, Real.rpow_zero, one_mul]
          have hew : u₂ = (|p| ^ 2 / ω) * D := by
            simpa [u₂, l₂, z₂] using scalVarTildeU_ew_eq (D := D) (p := p) (ω := ω)
          rw [← hew]
        have hlim : Tendsto (fun ε ↦ ε ^ (χ - thetaRing χ χ₁ χ₂) +
              (lapEigenval (ε * |p|) / (ε ^ 2 * |p| ^ 2)) *
                (u₂ + 2 * g ^ 2 *
                  ε ^ (3 + 2 * κ - 2 * thetaRing χ χ₁ χ₂ - phiRing χ χ₁ χ₂ z₁ z₂) *
                  (|p| ^ 3 / ω ^ 2) * mD))
            (𝓝[>] (0 : ℝ)) (𝓝 (0 + 1 * (u₂ + 2 * g ^ 2 * 0 * (|p| ^ 3 / ω ^ 2) * mD))) :=
          (tendsto_rpow_nhdsWithin_zero hχθ_pos).add (he.mul (tendsto_const_nhds.add
            (((tendsto_const_nhds.mul (tendsto_rpow_nhdsWithin_zero h3_pos)).mul_const _)
              |>.mul_const _)))
        simp only [mul_zero, zero_mul, add_zero, zero_add, one_mul] at hlim
        exact hlim.congr (fun ε ↦ (hfun ε).symm)
      rw [satisfiesCheckMCTInt_def] at hcheck
      rcases hcheck 0 le_rfl u₂ hu₂_pos.le (Or.inr hu₂_pos.ne') with ⟨hden, hsc⟩
      simp only [zero_pow (by norm_num : 2 ≠ 0), zero_mul, add_zero] at hsc
      have hs_pos : 0 < sD := by rw [hs_eq, hsc]; positivity
      exact hcore _ hbr (by rw [hs_eq, hsc, inv_inv]) hs_pos

/-- **Theorem 1** (`\label{Theo:1}`, forward `if` direction for `IsGenMesosolFLT`):
if $s$ satisfies `\label{MCTint}` (`SatisfiesMCTInt (3/2) 2 s`) alongside the regularity and
integrability assumptions of Propositions 1 and 2, then $(z_1, z_2, l_1, l_2, \chi_1, \chi_2) =
(3/2, 2, \sqrt{2}|g|, D, 3/2+\kappa, 2)$ yields a generalized mesoscopic solution according to
Definition 4.2. -/
theorem theo_1_forward {D g κ χ p ω M : ℝ} {s : ℝ → ℝ → ℝ} {b₁ b₂ : ℝ → ℝ}
    (hD : 0 < D) (hg : g ≠ 0) (hp : p ≠ 0) (hω : 0 < ω)
    (hs_init : s 0 0 = 1) (hs_nn : ∀ u v, 0 ≤ s u v)
    (hs_cont : Continuous (Function.uncurry s))
    (hmct : SatisfiesMCTInt (3 / 2) 2 s)
    (hM : ∀ u v, |s u v| ≤ M)
    (hb₁_bound : ∀ u v, |s u v| ≤ b₁ |u|) (hb₂_bound : ∀ u v, |s u v| ≤ b₂ |v|)
    (hb₁_int : IntegrableOn b₁ (Set.Ioi 0))
    (hb₁_anti : AntitoneOn b₁ (Set.Ici 0))
    (hb₁_s_tau_int : ∀ x > 0, IntegrableOn (fun τ ↦ b₁ ((x * τ) ^ (1 / (3 / 2 : ℝ)))) (Set.Ioi 0))
    (hb₂_s_tau_int : ∀ y > 0, IntegrableOn (fun τ ↦ b₂ ((y * τ) ^ (1 / (2 : ℝ)))) (Set.Ioi 0))
    (hb₁_m_tau_int : ∀ x > 0,
      IntegrableOn (fun τ ↦ b₁ ((x * τ) ^ (1 / (3 / 2 : ℝ)) / 2) / (x * τ) ^ (1 / (3 / 2 : ℝ)))
        (Set.Ioi 0)) :
    IsGenMesosolFLT D g κ χ (3 / 2 + κ) 2 (3 / 2) 2 (Real.sqrt 2 * |g|) D s p ω := by
  rw [isGenMesosolFLT_def]
  rcases theo_1_bracket_tendsto hD hg hp hω hs_init hs_nn hs_cont hmct hM
      hb₁_bound hb₂_bound hb₁_int hb₁_anti hb₁_s_tau_int hb₂_s_tau_int hb₁_m_tau_int
    with ⟨hs_pos, _, hbr⟩
  have hinv_ne : (sTildeDiamond χ (3 / 2 + κ) 2 (3 / 2) 2 s
      (scalVarTildeU (Real.sqrt 2 * |g|) (3 / 2) p ω) (scalVarTildeU D 2 p ω))⁻¹ ≠ 0 :=
    inv_ne_zero hs_pos.ne'
  refine ⟨hbr.eventually_ne hinv_ne, ?_⟩
  have hinv := hbr.inv₀ hinv_ne
  rwa [inv_inv] at hinv

/-- Rescaled variant of `theo_1_forward` for `IsGenMesosolFLTRescaled` (retaining
$-\mathring{\varphi}$ from `\label{dMCTLFT3}`). -/
theorem theo_1_forward_rescaled {D g κ χ p ω M : ℝ} {s : ℝ → ℝ → ℝ} {b₁ b₂ : ℝ → ℝ}
    (hD : 0 < D) (hg : g ≠ 0) (hp : p ≠ 0) (hω : 0 < ω)
    (hs_init : s 0 0 = 1) (hs_nn : ∀ u v, 0 ≤ s u v)
    (hs_cont : Continuous (Function.uncurry s))
    (hmct : SatisfiesMCTInt (3 / 2) 2 s)
    (hM : ∀ u v, |s u v| ≤ M)
    (hb₁_bound : ∀ u v, |s u v| ≤ b₁ |u|) (hb₂_bound : ∀ u v, |s u v| ≤ b₂ |v|)
    (hb₁_int : IntegrableOn b₁ (Set.Ioi 0))
    (hb₁_anti : AntitoneOn b₁ (Set.Ici 0))
    (hb₁_s_tau_int : ∀ x > 0, IntegrableOn (fun τ ↦ b₁ ((x * τ) ^ (1 / (3 / 2 : ℝ)))) (Set.Ioi 0))
    (hb₂_s_tau_int : ∀ y > 0, IntegrableOn (fun τ ↦ b₂ ((y * τ) ^ (1 / (2 : ℝ)))) (Set.Ioi 0))
    (hb₁_m_tau_int : ∀ x > 0,
      IntegrableOn (fun τ ↦ b₁ ((x * τ) ^ (1 / (3 / 2 : ℝ)) / 2) / (x * τ) ^ (1 / (3 / 2 : ℝ)))
        (Set.Ioi 0)) :
    IsGenMesosolFLTRescaled D g κ χ (3 / 2 + κ) 2 (3 / 2) 2 (Real.sqrt 2 * |g|) D s p ω := by
  rw [isGenMesosolFLTRescaled_def]
  rcases theo_1_bracket_tendsto hD hg hp hω hs_init hs_nn hs_cont hmct hM
      hb₁_bound hb₂_bound hb₁_int hb₁_anti hb₁_s_tau_int hb₂_s_tau_int hb₁_m_tau_int
    with ⟨hs_pos, hbr, _⟩
  have hinv_ne : (sTildeDiamond χ (3 / 2 + κ) 2 (3 / 2) 2 s
      (scalVarTildeU (Real.sqrt 2 * |g|) (3 / 2) p ω) (scalVarTildeU D 2 p ω))⁻¹ ≠ 0 :=
    inv_ne_zero hs_pos.ne'
  refine ⟨hbr.eventually_ne hinv_ne, ?_⟩
  have hinv := hbr.inv₀ hinv_ne
  rwa [inv_inv] at hinv

/-- Explicit 3-regime, 9-branch right-hand side of `\label{DSFtheo}` in Theorem 1. -/
def sDiamondTheo1RHS (K g D κ χ : ℝ) (s : ℝ → ℝ → ℝ) (p ω : ℝ) : ℝ :=
  let u₁ := scalVarTildeU (Real.sqrt 2 * |g|) (3 / 2) p ω
  let u₂ := scalVarTildeU D 2 p ω
  (K / Real.sqrt (2 * Real.pi)) / ω *
    if χ < chiRing (3 / 2 + κ) 2 then 1
    else if χ = chiRing (3 / 2 + κ) 2 then
      if 3 / 2 + κ < 2 then sTildeStar (3 / 2) 2 s u₁ 0
      else if 3 / 2 + κ = 2 then sTildeStar (3 / 2) 2 s u₁ u₂
      else sTildeStar (3 / 2) 2 s 0 u₂
    else
      if 3 / 2 + κ < 2 then sCheckStar (3 / 2) 2 s u₁ 0
      else if 3 / 2 + κ = 2 then sCheckStar (3 / 2) 2 s u₁ u₂
      else sCheckStar (3 / 2) 2 s 0 u₂

/-- Definitional expansion of `sDiamondTheo1RHS`. -/
theorem sDiamondTheo1RHS_def (K g D κ χ : ℝ) (s : ℝ → ℝ → ℝ) (p ω : ℝ) :
    sDiamondTheo1RHS K g D κ χ s p ω =
      (K / Real.sqrt (2 * Real.pi)) / ω *
        sTildeDiamond χ (3 / 2 + κ) 2 (3 / 2) 2 s
          (scalVarTildeU (Real.sqrt 2 * |g|) (3 / 2) p ω) (scalVarTildeU D 2 p ω) := by
  rw [sDiamondTheo1RHS, sTildeDiamond_def]

/-- Generalized mesoscopic limit `\label{DSFtheo}` of Theorem 1 for a family $S_\varepsilon$
satisfying the scaling form `\label{DSFepspt}` and Proposition 1 hypotheses. -/
theorem sDiamondLap_theo_1 {K D g κ χ p ω M : ℝ} {s : ℝ → ℝ → ℝ}
    {S sε : ℝ → ℝ → ℝ → ℝ} {b₁ b₂ : ℝ → ℝ}
    (hD : 0 < D) (hg : g ≠ 0) (hp : p ≠ 0) (hω : 0 < ω)
    (hs_init : s 0 0 = 1)
    (hsε_cont : ∀ ε > 0, Continuous (Function.uncurry (sε ε)))
    (hs_lim : ∀ u v, Tendsto (fun q : ℝ × ℝ × ℝ ↦ sε q.1 q.2.1 q.2.2)
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝 (u, v)) (𝓝 (s u v)))
    (hM : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u v, |sε ε u v| ≤ M)
    (hb₁_bound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u v, |sε ε u v| ≤ b₁ |u|)
    (hb₂_bound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u v, |sε ε u v| ≤ b₂ |v|)
    (hb₁_int : chiRing (3 / 2 + κ) 2 < χ → 3 / 2 + κ ≤ 2 →
      IntegrableOn (fun τ ↦ b₁ ((scalVarTildeU (Real.sqrt 2 * |g|) (3 / 2) p ω * τ) ^
        (1 / (3 / 2 : ℝ)))) (Set.Ioi 0))
    (hb₂_int : chiRing (3 / 2 + κ) 2 < χ → 2 ≤ 3 / 2 + κ →
      IntegrableOn (fun τ ↦ b₂ ((scalVarTildeU D 2 p ω * τ) ^ (1 / (2 : ℝ)))) (Set.Ioi 0))
    (hscale : ∀ ε > 0, ∀ t > 0, S ε (ε * p) t =
      (K / Real.sqrt (2 * Real.pi)) *
        sε ε (ε ^ ((3 / 2 + κ - χ) / (3 / 2)) *
            scalVarU (Real.sqrt 2 * |g|) (3 / 2) p (ε ^ χ * t))
          (ε ^ ((2 - χ) / 2) * scalVarU D 2 p (ε ^ χ * t))) :
    Tendsto (fun ε ↦ ε ^ thetaRing χ (3 / 2 + κ) 2 *
        LaplaceTransform.realLaplaceTransform (S ε (ε * p)) (ε ^ χ * ω))
      (𝓝[>] (0 : ℝ)) (𝓝 (sDiamondTheo1RHS K g D κ χ s p ω)) ∧
      mesoscopicSDiamondLap χ (3 / 2 + κ) 2 S p ω = sDiamondTheo1RHS K g D κ χ s p ω := by
  set χ₁ := 3 / 2 + κ
  set χ₂ := (2 : ℝ)
  set l₁ := Real.sqrt 2 * |g|
  set l₂ := D
  set u₁ := scalVarTildeU l₁ (3 / 2) p ω
  set u₂ := scalVarTildeU l₂ 2 p ω
  have hl₁_nn : 0 ≤ l₁ := by dsimp [l₁]; positivity
  have hpabs : 0 < |p| := abs_pos.mpr hp
  have hu₁_nn : 0 ≤ u₁ := by dsimp [u₁]; rw [scalVarTildeU_def]; positivity
  have hu₂_nn : 0 ≤ u₂ := by dsimp [u₂]; rw [scalVarTildeU_def]; positivity
  have hprop1 :
      Tendsto (fun ε ↦ ε ^ (thetaRing χ χ₁ χ₂ - χ) *
          sTildeEps ε χ χ₁ χ₂ (3 / 2) 2 sε u₁ u₂)
        (𝓝[>] (0 : ℝ)) (𝓝 (sTildeDiamond χ χ₁ χ₂ (3 / 2) 2 s u₁ u₂)) :=
    prop_1 (by norm_num) (by norm_num) hu₁_nn hu₂_nn hs_init hsε_cont hs_lim hM hb₁_bound
      hb₂_bound hb₁_int hb₂_int
  have heq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ε ^ thetaRing χ χ₁ χ₂ *
          LaplaceTransform.realLaplaceTransform (S ε (ε * p)) (ε ^ χ * ω) =
        ((K / Real.sqrt (2 * Real.pi)) / ω) *
          (ε ^ (thetaRing χ χ₁ χ₂ - χ) * sTildeEps ε χ χ₁ χ₂ (3 / 2) 2 sε u₁ u₂) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hL := laplace_DSF_eq_sTildeEps (χ := χ) (χ₁ := χ₁) (χ₂ := χ₂) (z₁ := 3 / 2) (z₂ := 2)
      (l₁ := l₁) (l₂ := l₂) hε hω hl₁_nn hD.le (hscale ε hε)
    rw [hL]
    have hpow : ε ^ thetaRing χ χ₁ χ₂ * ε ^ (-χ) = ε ^ (thetaRing χ χ₁ χ₂ - χ) := by
      rw [← Real.rpow_add hε, ← sub_eq_add_neg]
    calc ε ^ thetaRing χ χ₁ χ₂ *
          ((K / Real.sqrt (2 * Real.pi)) * ε ^ (-χ) * (1 / ω) *
            sTildeEps ε χ χ₁ χ₂ (3 / 2) 2 sε u₁ u₂)
        = ((K / Real.sqrt (2 * Real.pi)) / ω) *
            ((ε ^ thetaRing χ χ₁ χ₂ * ε ^ (-χ)) *
              sTildeEps ε χ χ₁ χ₂ (3 / 2) 2 sε u₁ u₂) := by ring
      _ = ((K / Real.sqrt (2 * Real.pi)) / ω) *
            (ε ^ (thetaRing χ χ₁ χ₂ - χ) * sTildeEps ε χ χ₁ χ₂ (3 / 2) 2 sε u₁ u₂) := by
          rw [hpow]
  have htend : Tendsto (fun ε ↦ ε ^ thetaRing χ χ₁ χ₂ *
        LaplaceTransform.realLaplaceTransform (S ε (ε * p)) (ε ^ χ * ω))
      (𝓝[>] (0 : ℝ)) (𝓝 (sDiamondTheo1RHS K g D κ χ s p ω)) := by
    have ht := (tendsto_const_nhds.mul hprop1).congr' (heq.mono fun _ h ↦ h.symm)
    simpa only [sDiamondTheo1RHS_def] using ht
  exact ⟨htend, by rw [mesoscopicSDiamondLap_def]; exact htend.limUnder_eq⟩

end TheoremOneForward

/-! ### Refutations of the literal `only if` in Theorem 1 -/

section TheoremOneRefutation

/-- **Refutation of the literal global `only if` in Theorem 1**: given any
continuous, bounded, nonnegative normalized solution $s$ of `\label{MCTint}` (`SatisfiesMCTInt
(3/2) 2 s`) satisfying Proposition 1's regularity bounds, the condition `IsGenMesosolFLT` fails to
uniquely determine $(z_1, z_2, l_1, l_2, \chi_1, \chi_2)$ in all three ways already noted in the
paper's proof: (1) for $0 \le \kappa < 1/2$ at $\chi = 3/2 + \kappa$, $(z_2, l_2, \chi_2)$ are
undetermined; (2) for $\kappa > 1/2$ at $\chi = 2$, $(z_1, l_1, \chi_1)$ are undetermined; and
(3) for $\chi < \mathring{\chi}$, all six parameters are undetermined. -/
theorem not_theo_1_only_if_of_sol {D g M : ℝ} {s : ℝ → ℝ → ℝ} {b₁ b₂ : ℝ → ℝ}
    (hD : 0 < D) (hg : g ≠ 0)
    (hs_init : s 0 0 = 1) (hs_nn : ∀ u v, 0 ≤ s u v)
    (hs_cont : Continuous (Function.uncurry s))
    (hmct : SatisfiesMCTInt (3 / 2) 2 s)
    (hM : ∀ u v, |s u v| ≤ M)
    (hb₁_bound : ∀ u v, |s u v| ≤ b₁ |u|) (hb₂_bound : ∀ u v, |s u v| ≤ b₂ |v|)
    (hb₁_int : IntegrableOn b₁ (Set.Ioi 0))
    (hb₁_anti : AntitoneOn b₁ (Set.Ici 0))
    (hb₁_s_tau_int : ∀ x > 0, IntegrableOn (fun τ ↦ b₁ ((x * τ) ^ (1 / (3 / 2 : ℝ)))) (Set.Ioi 0))
    (hb₂_s_tau_int : ∀ y > 0, IntegrableOn (fun τ ↦ b₂ ((y * τ) ^ (1 / (2 : ℝ)))) (Set.Ioi 0))
    (hb₁_m_tau_int : ∀ x > 0,
      IntegrableOn (fun τ ↦ b₁ ((x * τ) ^ (1 / (3 / 2 : ℝ)) / 2) / (x * τ) ^ (1 / (3 / 2 : ℝ)))
        (Set.Ioi 0)) :
    ¬ ∀ {κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ : ℝ},
        0 ≤ κ → 0 < χ → 1 < z₁ → z₁ < z₂ → 0 < l₁ → 0 < l₂ →
        (∀ p > (0 : ℝ), ∀ ω > (0 : ℝ),
          IsGenMesosolFLT D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ s p ω) →
        χ₁ = 3 / 2 + κ ∧ χ₂ = 2 ∧ z₁ = 3 / 2 ∧ z₂ = 2 ∧
          l₁ = Real.sqrt 2 * |g| ∧ l₂ = D := by
  intro h
  have hbad : ∀ p > (0 : ℝ), ∀ ω > (0 : ℝ),
      IsGenMesosolFLT D g 1 2 99 2 (5 / 4) 2 7 D s p ω := by
    intro p hp ω hω
    have hgood := theo_1_forward (κ := 1) (χ := 2) (p := p) (ω := ω)
      hD hg hp.ne' hω hs_init hs_nn hs_cont hmct hM hb₁_bound hb₂_bound
      hb₁_int hb₁_anti hb₁_s_tau_int hb₂_s_tau_int hb₁_m_tau_int
    rw [isGenMesosolFLT_def] at hgood ⊢
    have heq_br : ∀ ε : ℝ, dMCTLFT4Bracket D g 1 2 99 2 (5 / 4) 2 7 D s p ω ε =
        dMCTLFT4Bracket D g 1 2 (3 / 2 + 1) 2 (3 / 2) 2 (Real.sqrt 2 * |g|) D s p ω ε := by
      intro ε
      rw [dMCTLFT4Bracket_def, dMCTLFT4Bracket_def]
      have hth1 : thetaRing 2 99 2 = 2 := by rw [thetaRing_def]; norm_num
      have hth2 : thetaRing 2 (3 / 2 + 1) 2 = 2 := by rw [thetaRing_def]; norm_num
      have hchi1 : chiRing 99 2 = 2 := by rw [chiRing_def]; norm_num
      have hchi2 : chiRing (3 / 2 + 1) 2 = 2 := by rw [chiRing_def]; norm_num
      have hm1 : mTildeDiamond 2 99 2 (5 / 4) 2 s
            (scalVarTildeU 7 (5 / 4) p ω) (scalVarTildeU D 2 p ω) =
          mTildeStar (5 / 4) 2 s 0 (scalVarTildeU D 2 p ω) :=
        mTildeDiamond_eq_gt hchi1.symm (by norm_num)
      have hm2 : mTildeDiamond 2 (3 / 2 + 1) 2 (3 / 2) 2 s
            (scalVarTildeU (Real.sqrt 2 * |g|) (3 / 2) p ω) (scalVarTildeU D 2 p ω) =
          mTildeStar (3 / 2) 2 s 0 (scalVarTildeU D 2 p ω) :=
        mTildeDiamond_eq_gt hchi2.symm (by norm_num)
      have hm_eq : mTildeStar (5 / 4) 2 s 0 (scalVarTildeU D 2 p ω) =
          mTildeStar (3 / 2) 2 s 0 (scalVarTildeU D 2 p ω) := by
        simp only [mTildeStar_def, zero_mul, Real.zero_rpow (by norm_num : (1 / (5 / 4 : ℝ)) ≠ 0),
          Real.zero_rpow (by norm_num : (1 / (3 / 2 : ℝ)) ≠ 0)]
      rw [hth1, hth2, hm1, hm2, hm_eq]
    have hs_eq : sTildeDiamond 2 99 2 (5 / 4) 2 s
          (scalVarTildeU 7 (5 / 4) p ω) (scalVarTildeU D 2 p ω) =
        sTildeDiamond 2 (3 / 2 + 1) 2 (3 / 2) 2 s
          (scalVarTildeU (Real.sqrt 2 * |g|) (3 / 2) p ω) (scalVarTildeU D 2 p ω) := by
      have hchi1 : chiRing 99 2 = 2 := by rw [chiRing_def]; norm_num
      have hchi2 : chiRing (3 / 2 + 1) 2 = 2 := by rw [chiRing_def]; norm_num
      rw [sTildeDiamond_eq_gt hchi1.symm (by norm_num),
        sTildeDiamond_eq_gt hchi2.symm (by norm_num)]
      simp only [sTildeStar_def, zero_mul, Real.zero_rpow (by norm_num : (1 / (5 / 4 : ℝ)) ≠ 0),
        Real.zero_rpow (by norm_num : (1 / (3 / 2 : ℝ)) ≠ 0)]
    simpa only [heq_br, hs_eq] using hgood
  have hconcl := h (κ := 1) (χ := 2) (χ₁ := 99) (χ₂ := 2) (z₁ := 5 / 4) (z₂ := 2)
    (l₁ := 7) (l₂ := D) zero_le_one two_pos (by norm_num) (by norm_num) (by norm_num) hD hbad
  norm_num at hconcl

/-- Zero-hypothesis refutation of the literal `only if` in `\label{Theo:1}` on the
Edwards-Wilkinson regime ($\kappa > 1/2$): concrete witness
`ewGaussianDSF` solves `SatisfiesMCTIntEW z₁ 2 ewGaussianDSF` and gives `IsGenMesosolFLT` for all
$p, \omega > 0$ at
$(D, g, \kappa, \chi, \chi_1, \chi_2, z_1, z_2, l_1, l_2) = (1, 1, 1, 2, 99, 2, 5/4, 2, 7, 1)$
with $(z_1, l_1, \chi_1) = (5/4, 7, 99) \neq (3/2, \sqrt{2}, 5/2)$. -/
theorem not_theo_1_only_if_ew_mctew :
    ¬ ∀ {D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ : ℝ} {s : ℝ → ℝ → ℝ},
        0 < D → g ≠ 0 → 0 ≤ κ → 0 < χ → 1 < z₁ → z₁ < z₂ → 0 < l₁ → 0 < l₂ →
        s 0 0 = 1 → (∀ u v, 0 ≤ s u v) → Continuous (Function.uncurry s) →
        SatisfiesMCTIntEW z₁ z₂ s →
        (∀ p > (0 : ℝ), ∀ ω > (0 : ℝ),
          IsGenMesosolFLT D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ s p ω) →
        χ₁ = 3 / 2 + κ ∧ χ₂ = 2 ∧ z₁ = 3 / 2 ∧ z₂ = 2 ∧
          l₁ = Real.sqrt 2 * |g| ∧ l₂ = D := by
  intro h
  have hsol : ∀ p > (0 : ℝ), ∀ ω > (0 : ℝ),
      IsGenMesosolFLT 1 1 1 2 99 2 (5 / 4) 2 7 1 ewGaussianDSF p ω := by
    intro p hp ω hω
    rw [isGenMesosolFLT_def]
    have he := tendsto_lapEigenval_div_sq hp.ne'
    have hθ : thetaRing 2 99 2 = 2 := by rw [thetaRing_def]; norm_num
    have hchi : chiRing 99 2 = 2 := by rw [chiRing_def]; norm_num
    set u₂ := scalVarTildeU 1 2 p ω
    have hu₂_nn : 0 ≤ u₂ := by dsimp [u₂]; rw [scalVarTildeU_def]; positivity
    have hu₂_eq : (|p| ^ 2 / ω) * 1 = u₂ := by
      dsimp [u₂]; rw [scalVarTildeU_def, Real.rpow_two]; ring
    set mD := mTildeDiamond 2 99 2 (5 / 4) 2 ewGaussianDSF (scalVarTildeU 7 (5 / 4) p ω) u₂
    have hbr : Tendsto (dMCTLFT4Bracket 1 1 1 2 99 2 (5 / 4) 2 7 1 ewGaussianDSF p ω)
        (𝓝[>] (0 : ℝ)) (𝓝 (1 + u₂)) := by
      have hfun : ∀ ε : ℝ, dMCTLFT4Bracket 1 1 1 2 99 2 (5 / 4) 2 7 1 ewGaussianDSF p ω ε =
          1 + (lapEigenval (ε * |p|) / (ε ^ 2 * |p| ^ 2)) *
            (u₂ + 2 * 1 ^ 2 * ε * (|p| ^ 3 / ω ^ 2) * mD) := fun ε ↦ by
        rw [dMCTLFT4Bracket_def, hθ, sub_self, Real.rpow_zero, one_mul, hu₂_eq]
        norm_num [mD, u₂]
      have hlim : Tendsto (fun ε : ℝ ↦
            1 + (lapEigenval (ε * |p|) / (ε ^ 2 * |p| ^ 2)) *
              (u₂ + 2 * 1 ^ 2 * ε * (|p| ^ 3 / ω ^ 2) * mD))
          (𝓝[>] (0 : ℝ))
          (𝓝 (1 + 1 * (u₂ + 2 * 1 ^ 2 * 0 * (|p| ^ 3 / ω ^ 2) * mD))) :=
        tendsto_const_nhds.add (he.mul (tendsto_const_nhds.add
          (((tendsto_const_nhds.mul (tendsto_id.mono_left
            (nhdsWithin_le_nhds (s := Set.Ioi 0)))).mul_const _)
              |>.mul_const _)))
      have hlim2 : Tendsto (fun ε : ℝ ↦
            1 + (lapEigenval (ε * |p|) / (ε ^ 2 * |p| ^ 2)) *
              (u₂ + 2 * 1 ^ 2 * ε * (|p| ^ 3 / ω ^ 2) * mD))
          (𝓝[>] (0 : ℝ)) (𝓝 (1 + u₂)) := by
        have hsum : (1 + 1 * (u₂ + 2 * 1 ^ 2 * 0 * (|p| ^ 3 / ω ^ 2) * mD) : ℝ) = 1 + u₂ := by
          ring
        rwa [hsum] at hlim
      exact hlim2.congr (fun ε ↦ (hfun ε).symm)
    have hs_val : sTildeDiamond 2 99 2 (5 / 4) 2 ewGaussianDSF
        (scalVarTildeU 7 (5 / 4) p ω) u₂ = (1 + u₂)⁻¹ := by
      rw [sTildeDiamond_eq_gt hchi.symm (by norm_num), sTildeStar_ewGaussian_zero_left hu₂_nn]
    rw [hs_val]
    have h1u_ne : (1 + u₂ : ℝ) ≠ 0 := by linarith
    exact ⟨hbr.eventually_ne h1u_ne, hbr.inv₀ h1u_ne⟩
  have hmctew : SatisfiesMCTIntEW (5 / 4) 2 ewGaussianDSF := by
    rw [satisfiesMCTIntEW_def]
    intro y hy
    exact sTildeStar_ewGaussian_zero_left hy
  have hconcl := h (D := 1) (g := 1) (κ := 1) (χ := 2) (χ₁ := 99) (χ₂ := 2)
    (z₁ := 5 / 4) (z₂ := 2) (l₁ := 7) (l₂ := 1) (s := ewGaussianDSF)
    one_pos one_ne_zero zero_le_one two_pos (by norm_num) (by norm_num) (by norm_num)
    one_pos ewGaussianDSF_zero_zero ewGaussianDSF_nonneg continuous_ewGaussianDSF
    hmctew hsol
  norm_num at hconcl

end TheoremOneRefutation

end Papers.arxiv_2306_14825

end

end
