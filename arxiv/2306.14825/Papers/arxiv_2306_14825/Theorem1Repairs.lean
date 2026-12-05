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

public import Papers.arxiv_2306_14825.Theorem1RepairsKPZ

/-!
# Sharp Theorem 1 Uniqueness Repairs in the EW and SBE Regimes

This module completes the sharp regime-by-regime uniqueness repairs for Theorem 1
in Section 4.2 of Schütz (`arXiv:2306.14825v1`) under standard Lean axioms, building on
`Papers.arxiv_2306_14825.Theorem1RepairsKPZ`:

- `theo_1_sharp_unique_ew` ($\kappa > 1/2$, $\chi = 2$): determines $(\chi_2, z_2, l_2) = (2, 2, D)$
  and $\chi_2 < \chi_1$ while leaving $(z_1, l_1, \chi_1)$ undetermined.
- `theo_1_sharp_unique_sbe` ($\kappa = 1/2$, $\chi = 2$): determines all six parameters
  $(\chi_1, \chi_2, z_1, z_2, l_1, l_2) = (2, 2, 3/2, 2, \sqrt{2}|g|, D)$.

## Main declarations

- `Papers.arxiv_2306_14825.theo_1_sharp_unique_ew`
- `Papers.arxiv_2306_14825.theo_1_sharp_unique_sbe`

## Source correspondence

Corresponds to `PSPDEX_Schuetz_arxiv.tex` (`arXiv:2306.14825v1`):
- Proof of `\label{Theo:1}` Cases `(Ab)` (`κ > 1/2`) and `(Ac)` (`κ = 1/2`, lines 1592–1703).
-/

public section

noncomputable section

namespace Papers.arxiv_2306_14825

open MeasureTheory Real Filter
open scoped Topology

/-! ### Private analytic helpers for EW and SBE uniqueness -/

section RepairHelpers

private lemma tendsto_rpow_nhdsWithin_zero_rep {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ε : ℝ ↦ ε ^ c) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).rpow_const_nhds_zero hc

private lemma bracket_tendsto_zero_impossible_rep {f : ℝ → ℝ} {L : ℝ}
    (hf : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), f ε ≠ 0)
    (hinv : Tendsto (fun ε ↦ (f ε)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 L)) : False := by
  have hprod : Tendsto (fun ε ↦ f ε * (f ε)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 (0 * L)) := hf.mul hinv
  rw [zero_mul] at hprod
  have h1 : Tendsto (fun ε ↦ f ε * (f ε)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 1) :=
    tendsto_const_nhds.congr' (hne.mono fun _ h ↦ (mul_inv_cancel₀ h).symm)
  exact zero_ne_one (tendsto_nhds_unique hprod h1)

private lemma bracket_tendsto_eq_inv_rep {f : ℝ → ℝ} {L S : ℝ}
    (hf : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 L))
    (hne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), f ε ≠ 0)
    (hinv : Tendsto (fun ε ↦ (f ε)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 S)) :
    L ≠ 0 ∧ S = L⁻¹ := by
  have hprod : Tendsto (fun ε ↦ f ε * (f ε)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 (L * S)) := hf.mul hinv
  have h1 : Tendsto (fun ε ↦ f ε * (f ε)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 1) :=
    tendsto_const_nhds.congr' (hne.mono fun _ h ↦ (mul_inv_cancel₀ h).symm)
  have hLS : L * S = 1 := tendsto_nhds_unique hprod h1
  exact ⟨left_ne_zero_of_mul_eq_one hLS, eq_inv_of_mul_eq_one_right hLS⟩

private lemma genMesosol_bracket_eq_inv_rep {D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ p ω L : ℝ}
    {s : ℝ → ℝ → ℝ}
    (hsol : IsGenMesosolFLT D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ s p ω)
    (hbr : Tendsto (dMCTLFT4Bracket D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ s p ω) (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    L ≠ 0 ∧
      sTildeDiamond χ χ₁ χ₂ z₁ z₂ s (scalVarTildeU l₁ z₁ p ω) (scalVarTildeU l₂ z₂ p ω) =
        L⁻¹ := by
  rw [isGenMesosolFLT_def] at hsol
  exact bracket_tendsto_eq_inv_rep hbr hsol.1 hsol.2

private lemma genMesosol_bracket_ne_zero_rep {D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ p ω : ℝ}
    {s : ℝ → ℝ → ℝ}
    (hsol : IsGenMesosolFLT D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ s p ω)
    (hbr : Tendsto (dMCTLFT4Bracket D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ s p ω) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    False := by
  rw [isGenMesosolFLT_def] at hsol
  exact bracket_tendsto_zero_impossible_rep hbr hsol.1 hsol.2

private lemma eq_params_of_rpow_eq_rep {a b z₁ z₂ : ℝ} (ha : 0 < a)
    (heq : ∀ p > (0 : ℝ), a * p ^ z₁ = b * p ^ z₂) :
    a = b ∧ z₁ = z₂ := by
  have h1 := heq 1 one_pos
  simp only [Real.one_rpow, mul_one] at h1
  have h2 := heq 2 two_pos
  rw [← h1] at h2
  have hp : (2 : ℝ) ^ z₁ = (2 : ℝ) ^ z₂ := mul_left_cancel₀ ha.ne' h2
  exact ⟨h1, (Real.rpow_right_inj two_pos one_lt_two.ne').mp hp⟩

private lemma absurd_rpow_sum_eq_const {a b c z : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hz : 1 < z)
    (heq : ∀ p > (0 : ℝ), a * p ^ (2 - z) + b * p ^ (3 - 2 * z) = c) : False := by
  rcases lt_or_ge z (3 / 2) with hlt | hge
  · have hα : 0 < 2 - z := by linarith
    have hβ : 0 < 3 - 2 * z := by linarith
    have hlim : Tendsto (fun p : ℝ ↦ a * p ^ (2 - z) + b * p ^ (3 - 2 * z))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h1 := tendsto_const_nhds (x := a) |>.mul (tendsto_rpow_nhdsWithin_zero_rep hα)
      have h2 := tendsto_const_nhds (x := b) |>.mul (tendsto_rpow_nhdsWithin_zero_rep hβ)
      simpa only [mul_zero, add_zero] using h1.add h2
    have hc_lim : Tendsto (fun p : ℝ ↦ a * p ^ (2 - z) + b * p ^ (3 - 2 * z))
        (𝓝[>] (0 : ℝ)) (𝓝 c) :=
      tendsto_const_nhds.congr'
        (eventually_mem_of_tendsto_nhdsWithin tendsto_id |>.mono fun p hp ↦ (heq p hp).symm)
    exact hc.ne' (tendsto_nhds_unique hc_lim hlim)
  · rcases eq_or_lt_of_le hge with rfl | hgt
    · set p : ℝ := ((c + 1) / a) ^ (2 : ℝ)
      have hp : 0 < p := Real.rpow_pos_of_pos (by positivity) _
      have hval := heq p hp
      have hp12 : p ^ (2 - (3 / 2 : ℝ)) = (c + 1) / a := by
        dsimp [p]
        rw [show (2 - (3 / 2 : ℝ)) = 1 / 2 by norm_num, ← Real.rpow_mul (by positivity)]
        norm_num
      rw [hp12, show (3 - 2 * (3 / 2 : ℝ)) = 0 by norm_num, Real.rpow_zero, mul_one] at hval
      have ha_eq : a * ((c + 1) / a) = c + 1 := by field_simp [ha.ne']
      linarith
    · set p : ℝ := (b / (c + 1)) ^ (1 / (2 * z - 3))
      have hp : 0 < p := Real.rpow_pos_of_pos (by positivity) _
      have hval := heq p hp
      have hp_neg : p ^ (3 - 2 * z) = (c + 1) / b := by
        dsimp [p]
        rw [← Real.rpow_mul (by positivity),
          show 1 / (2 * z - 3) * (3 - 2 * z) = -1 by
            field_simp [show 2 * z - 3 ≠ 0 by linarith]; ring,
          Real.rpow_neg_one, inv_div]
      rw [hp_neg] at hval
      have hb_eq : b * ((c + 1) / b) = c + 1 := by field_simp [hb.ne']
      have ha_nn : 0 ≤ a * p ^ (2 - z) := mul_nonneg ha.le (Real.rpow_nonneg hp.le _)
      linarith

private lemma mTildeDiamond_nonneg_rep {χ χ₁ χ₂ z₁ z₂ : ℝ} {s : ℝ → ℝ → ℝ}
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

private lemma tendsto_u2_zero_right {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    Tendsto (fun p : ℝ ↦ c * p ^ d) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · simpa only [mul_zero] using
      (tendsto_const_nhds (x := c)).mul (tendsto_rpow_nhdsWithin_zero_rep hd)
  · filter_upwards [self_mem_nhdsWithin] with p hp
    exact mul_pos hc (Real.rpow_pos_of_pos (Set.mem_Ioi.mp hp) d)

end RepairHelpers

/-! ### Sharp uniqueness in the EW regime ($\kappa > 1/2$, $\chi = 2$) -/

section SharpRepairEW

/-- **Sharp Theorem 1 uniqueness in the Edwards-Wilkinson regime ($\kappa > 1/2$, $\chi = 2$)**:
assuming the standing regularity and $b_1$-integrability hypotheses together with
`SatisfiesMCTInt z₁ z₂ s`, the generalized mesoscopic solution condition
uniquely forces $\chi_2 = 2 < \chi_1$, $z_2 = 2$, and $l_2 = D$ while leaving $(z_1, l_1, \chi_1)$
undetermined. -/
theorem theo_1_sharp_unique_ew {D g κ χ₁ χ₂ z₁ z₂ l₁ l₂ M : ℝ}
    {s : ℝ → ℝ → ℝ} {b₁ : ℝ → ℝ}
    (hD : 0 < D) (hκ : 1 / 2 < κ)
    (hz₁ : 1 < z₁) (hz12 : z₁ < z₂) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂)
    (hs_init : s 0 0 = 1) (hs_nn : ∀ u v, 0 ≤ s u v)
    (hs_cont : Continuous (Function.uncurry s))
    (hmct : SatisfiesMCTInt z₁ z₂ s)
    (hM : ∀ u v, |s u v| ≤ M)
    (hb₁_bound : ∀ u v, |s u v| ≤ b₁ |u|)
    (hb₁_int : IntegrableOn b₁ (Set.Ioi 0))
    (hsol : ∀ p > (0 : ℝ), ∀ ω > (0 : ℝ),
      IsGenMesosolFLT D g κ 2 χ₁ χ₂ z₁ z₂ l₁ l₂ s p ω) :
    χ₂ = 2 ∧ χ₂ < χ₁ ∧ z₂ = 2 ∧ l₂ = D := by
  have hz₁_pos : 0 < z₁ := zero_lt_one.trans hz₁
  have hz₂ : 1 < z₂ := hz₁.trans hz12
  have hz₂_pos : 0 < z₂ := zero_lt_one.trans hz₂
  have hχ_eq : (2 : ℝ) = chiRing χ₁ χ₂ := by
    rcases lt_trichotomy (2 : ℝ) (chiRing χ₁ χ₂) with hlt | heq | hgt
    · exfalso
      have hθ : thetaRing 2 χ₁ χ₂ = 2 := by
        rw [thetaRing_def]
        exact min_eq_left (by simpa [chiRing_def] using hlt.le)
      have h3_pos : 0 < 3 + 2 * κ - 2 * thetaRing 2 χ₁ χ₂ := by rw [hθ]; linarith
      set mD := mTildeDiamond 2 χ₁ χ₂ z₁ z₂ s (scalVarTildeU l₁ z₁ 1 1) (scalVarTildeU l₂ z₂ 1 1)
      have hbr : Tendsto (dMCTLFT4Bracket D g κ 2 χ₁ χ₂ z₁ z₂ l₁ l₂ s 1 1) (𝓝[>] (0 : ℝ))
          (𝓝 (1 + D)) := by
        have hfun : ∀ ε : ℝ, dMCTLFT4Bracket D g κ 2 χ₁ χ₂ z₁ z₂ l₁ l₂ s 1 1 ε =
            1 + (lapEigenval (ε * |(1 : ℝ)|) / (ε ^ 2 * |(1 : ℝ)| ^ 2)) *
              ((|(1 : ℝ)| ^ 2 / 1) * D +
                2 * g ^ 2 * ε ^ (3 + 2 * κ - 2 * thetaRing 2 χ₁ χ₂) *
                  (|(1 : ℝ)| ^ 3 / 1 ^ 2) * mD) := fun ε ↦ by
          rw [dMCTLFT4Bracket_def, hθ, sub_self, Real.rpow_zero, one_mul]
        have hlim : Tendsto (fun ε : ℝ ↦
              1 + (lapEigenval (ε * |(1 : ℝ)|) / (ε ^ 2 * |(1 : ℝ)| ^ 2)) *
                ((|(1 : ℝ)| ^ 2 / 1) * D +
                  2 * g ^ 2 * ε ^ (3 + 2 * κ - 2 * thetaRing 2 χ₁ χ₂) *
                    (|(1 : ℝ)| ^ 3 / 1 ^ 2) * mD))
            (𝓝[>] (0 : ℝ))
            (𝓝 (1 + 1 * ((|(1 : ℝ)| ^ 2 / 1) * D +
              2 * g ^ 2 * 0 * (|(1 : ℝ)| ^ 3 / 1 ^ 2) * mD))) :=
          tendsto_const_nhds.add ((tendsto_lapEigenval_div_sq one_ne_zero).mul
            (tendsto_const_nhds.add (((tendsto_const_nhds.mul
              (tendsto_rpow_nhdsWithin_zero_rep h3_pos)).mul_const _).mul_const _)))
        have hlim_eq : 1 + 1 * ((|(1 : ℝ)| ^ 2 / 1) * D +
            2 * g ^ 2 * 0 * (|(1 : ℝ)| ^ 3 / 1 ^ 2) * mD) = 1 + D := by simp
        rw [hlim_eq] at hlim
        exact hlim.congr (fun ε ↦ (hfun ε).symm)
      have ⟨_, hs⟩ := genMesosol_bracket_eq_inv_rep (hsol 1 one_pos 1 one_pos) hbr
      rw [sTildeDiamond_lt hlt] at hs
      have hden : 1 + D = 1 := inv_injective (hs.symm.trans inv_one.symm)
      linarith
    · exact heq
    · exfalso
      have hmin : min χ₁ χ₂ ≤ 2 := by rw [← chiRing_def]; exact hgt.le
      have hθ : thetaRing 2 χ₁ χ₂ = chiRing χ₁ χ₂ := by
        rw [thetaRing_def, chiRing_def]
        exact min_eq_right hmin
      have h2θ : 0 < 2 - thetaRing 2 χ₁ χ₂ := by rw [hθ]; exact sub_pos.mpr hgt
      have h3θ : 0 < 3 + 2 * κ - 2 * thetaRing 2 χ₁ χ₂ := by rw [hθ]; linarith
      set mD := mTildeDiamond 2 χ₁ χ₂ z₁ z₂ s (scalVarTildeU l₁ z₁ 1 1) (scalVarTildeU l₂ z₂ 1 1)
      have hbr : Tendsto (dMCTLFT4Bracket D g κ 2 χ₁ χ₂ z₁ z₂ l₁ l₂ s 1 1) (𝓝[>] (0 : ℝ))
          (𝓝 0) := by
        have hlim : Tendsto (fun ε : ℝ ↦
              ε ^ (2 - thetaRing 2 χ₁ χ₂) +
                (lapEigenval (ε * |(1 : ℝ)|) / (ε ^ 2 * |(1 : ℝ)| ^ 2)) *
                  (ε ^ (2 - thetaRing 2 χ₁ χ₂) * (|(1 : ℝ)| ^ 2 / 1) * D +
                    2 * g ^ 2 * ε ^ (3 + 2 * κ - 2 * thetaRing 2 χ₁ χ₂) *
                      (|(1 : ℝ)| ^ 3 / 1 ^ 2) * mD))
            (𝓝[>] (0 : ℝ))
            (𝓝 (0 + 1 * (0 * (|(1 : ℝ)| ^ 2 / 1) * D +
              2 * g ^ 2 * 0 * (|(1 : ℝ)| ^ 3 / 1 ^ 2) * mD))) :=
          (tendsto_rpow_nhdsWithin_zero_rep h2θ).add ((tendsto_lapEigenval_div_sq one_ne_zero).mul
            (((tendsto_rpow_nhdsWithin_zero_rep h2θ).mul_const _ |>.mul_const _).add
              (((tendsto_const_nhds.mul (tendsto_rpow_nhdsWithin_zero_rep h3θ)).mul_const _)
                |>.mul_const _)))
        simp only [zero_mul, mul_zero, add_zero] at hlim
        exact hlim.congr (fun ε ↦ (dMCTLFT4Bracket_def D g κ 2 χ₁ χ₂ z₁ z₂ l₁ l₂ s 1 1 ε).symm)
      exact genMesosol_bracket_ne_zero_rep (hsol 1 one_pos 1 one_pos) hbr
  have hθ : thetaRing 2 χ₁ χ₂ = 2 := by
    rw [thetaRing_def]
    exact min_eq_left (by simpa [chiRing_def] using hχ_eq.le)
  have h3θ : 0 < 3 + 2 * κ - 2 * thetaRing 2 χ₁ χ₂ := by rw [hθ]; linarith
  have hbr_gen : ∀ {p ω mD : ℝ}, 0 < p → 0 < ω →
      mD = mTildeDiamond 2 χ₁ χ₂ z₁ z₂ s (scalVarTildeU l₁ z₁ p ω) (scalVarTildeU l₂ z₂ p ω) →
      Tendsto (dMCTLFT4Bracket D g κ 2 χ₁ χ₂ z₁ z₂ l₁ l₂ s p ω) (𝓝[>] (0 : ℝ))
        (𝓝 (1 + (|p| ^ 2 / ω) * D)) := by
    intro p ω mD hp _ hmD
    have hfun : ∀ ε : ℝ, dMCTLFT4Bracket D g κ 2 χ₁ χ₂ z₁ z₂ l₁ l₂ s p ω ε =
        1 + (lapEigenval (ε * |p|) / (ε ^ 2 * |p| ^ 2)) *
          ((|p| ^ 2 / ω) * D +
            2 * g ^ 2 * ε ^ (3 + 2 * κ - 2 * thetaRing 2 χ₁ χ₂) * (|p| ^ 3 / ω ^ 2) * mD) := by
      intro ε
      rw [dMCTLFT4Bracket_def, hθ, sub_self, Real.rpow_zero, one_mul, ← hmD]
    have hlim : Tendsto (fun ε : ℝ ↦
          1 + (lapEigenval (ε * |p|) / (ε ^ 2 * |p| ^ 2)) *
            ((|p| ^ 2 / ω) * D +
              2 * g ^ 2 * ε ^ (3 + 2 * κ - 2 * thetaRing 2 χ₁ χ₂) * (|p| ^ 3 / ω ^ 2) * mD))
        (𝓝[>] (0 : ℝ))
        (𝓝 (1 + 1 * ((|p| ^ 2 / ω) * D + 2 * g ^ 2 * 0 * (|p| ^ 3 / ω ^ 2) * mD))) :=
      tendsto_const_nhds.add ((tendsto_lapEigenval_div_sq hp.ne').mul
        (tendsto_const_nhds.add (((tendsto_const_nhds.mul
          (tendsto_rpow_nhdsWithin_zero_rep h3θ)).mul_const _).mul_const _)))
    simp only [mul_zero, zero_mul, add_zero, one_mul] at hlim
    exact hlim.congr (fun ε ↦ (hfun ε).symm)
  have h21 : χ₂ < χ₁ := by
    rcases lt_trichotomy χ₁ χ₂ with hlt | heq | hgt
    · exfalso
      have hx_eq : ∀ x > (0 : ℝ), D / l₁ = x * mTildeStar z₁ z₂ s x 0 := by
        intro x hx
        set ω := l₁ / x
        have hω : 0 < ω := by positivity
        have hu₁ : scalVarTildeU l₁ z₁ 1 ω = x := by
          rw [scalVarTildeU_def, abs_one, Real.one_rpow, mul_one]; dsimp [ω]; field_simp [hx.ne']
        have ⟨_, hs⟩ := genMesosol_bracket_eq_inv_rep (hsol 1 one_pos ω hω)
          (hbr_gen one_pos hω rfl)
        rw [sTildeDiamond_eq_lt hχ_eq hlt, hu₁] at hs
        rw [satisfiesMCTInt_def] at hmct
        have hm := (hmct x hx.le 0 le_rfl).2
        rw [add_zero] at hm
        rw [hm] at hs
        have hden := inv_injective hs
        have h1 : (|(1 : ℝ)| ^ 2 / ω) * D = x ^ 2 * mTildeStar z₁ z₂ s x 0 := by linarith
        simp only [abs_one, one_pow, one_div] at h1
        have hinv : ω⁻¹ = x / l₁ := by dsimp [ω]; field_simp [hl₁.ne', hx.ne']
        rw [hinv] at h1
        have hmul : x * (D / l₁) = x * (x * mTildeStar z₁ z₂ s x 0) := by
          rw [show x * (D / l₁) = x / l₁ * D by ring, h1]
          ring
        exact mul_left_cancel₀ hx.ne' hmul
      set Iτ : ℝ := ∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ) / τ ^ (1 / z₁)
      have hbd : ∀ᶠ x in 𝓝[>] (0 : ℝ),
          ‖x * mTildeStar z₁ z₂ s x 0‖ ≤
            ((M * (∫ w in Set.Ioi (0 : ℝ), b₁ w) / Real.pi) * Iτ) * x ^ (1 - 1 / z₁) := by
        filter_upwards [eventually_mem_of_tendsto_nhdsWithin tendsto_id] with x hx
        have hxpos : 0 < x := Set.mem_Ioi.mp hx
        have hm := abs_mTildeStar_le_left (z₂ := z₂) (y := 0) hz₁ hxpos hM hb₁_bound hb₁_int
        have hrew : (∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ) / (x * τ) ^ (1 / z₁)) =
            x ^ (-(1 / z₁)) * Iτ := by
          dsimp [Iτ]
          rw [← MeasureTheory.integral_const_mul]
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ ?_
          have hτpos : 0 < τ := Set.mem_Ioi.mp hτ
          rw [Real.mul_rpow hxpos.le hτpos.le, Real.rpow_neg hxpos.le]
          ring
        have hpow : x * x ^ (-(1 / z₁)) = x ^ (1 - 1 / z₁) := by
          conv_lhs => arg 1; rw [← Real.rpow_one x]
          rw [← Real.rpow_add hxpos, sub_eq_add_neg]
        rw [hrew] at hm
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hxpos]
        calc x * |mTildeStar z₁ z₂ s x 0|
            ≤ x * ((M * (∫ w in Set.Ioi (0 : ℝ), b₁ w) / Real.pi) *
                (x ^ (-(1 / z₁)) * Iτ)) := mul_le_mul_of_nonneg_left hm hxpos.le
          _ = ((M * (∫ w in Set.Ioi (0 : ℝ), b₁ w) / Real.pi) * Iτ) *
                (x * x ^ (-(1 / z₁))) := by ring
          _ = ((M * (∫ w in Set.Ioi (0 : ℝ), b₁ w) / Real.pi) * Iτ) * x ^ (1 - 1 / z₁) := by
              rw [hpow]
      have hexp : 0 < 1 - 1 / z₁ := sub_pos.mpr ((div_lt_one hz₁_pos).mpr hz₁)
      have hzero : Tendsto (fun x : ℝ ↦ x * mTildeStar z₁ z₂ s x 0) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hupper : Tendsto (fun x : ℝ ↦
              ((M * (∫ w in Set.Ioi (0 : ℝ), b₁ w) / Real.pi) * Iτ) * x ^ (1 - 1 / z₁))
            (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_rpow_nhdsWithin_zero_rep hexp)
        exact tendsto_zero_iff_norm_tendsto_zero.mpr
          (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
            (Eventually.of_forall fun _ ↦ norm_nonneg _) hbd)
      have hconst : Tendsto (fun x : ℝ ↦ x * mTildeStar z₁ z₂ s x 0)
          (𝓝[>] (0 : ℝ)) (𝓝 (D / l₁)) :=
        tendsto_const_nhds.congr' (eventually_mem_of_tendsto_nhdsWithin tendsto_id |>.mono
          fun x hx ↦ hx_eq x hx)
      have hpos : 0 < D / l₁ := by positivity
      exact hpos.ne' (tendsto_nhds_unique hconst hzero)
    · exfalso
      have heq_p : ∀ p > (0 : ℝ),
          (D / l₁) * p ^ (2 - z₁) =
            (l₂ / l₁) * p ^ (z₂ - z₁) +
              mTildeStar z₁ z₂ s 1 ((l₂ / l₁) * p ^ (z₂ - z₁)) := by
        intro p hp
        set ω := l₁ * p ^ z₁
        have hω : 0 < ω := by positivity
        have hu₁ : scalVarTildeU l₁ z₁ p ω = 1 := by
          rw [scalVarTildeU_def, abs_of_pos hp]; dsimp [ω]; field_simp [hl₁.ne', hω.ne']
        have hu₂ : scalVarTildeU l₂ z₂ p ω = (l₂ / l₁) * p ^ (z₂ - z₁) := by
          rw [scalVarTildeU_def, abs_of_pos hp]
          dsimp [ω]
          rw [show z₂ - z₁ = z₂ + -z₁ by ring, Real.rpow_add hp, Real.rpow_neg hp.le]
          field_simp [hl₁.ne']
        have ⟨_, hs⟩ := genMesosol_bracket_eq_inv_rep (hsol p hp ω hω) (hbr_gen hp hω rfl)
        rw [sTildeDiamond_eq_eq hχ_eq heq, hu₁, hu₂] at hs
        rw [satisfiesMCTInt_def] at hmct
        have hm := (hmct 1 zero_le_one ((l₂ / l₁) * p ^ (z₂ - z₁)) (by positivity)).2
        rw [one_pow, one_mul] at hm
        rw [hm] at hs
        have hden := inv_injective hs
        have hlhs : (|p| ^ 2 / ω) * D = (D / l₁) * p ^ (2 - z₁) := by
          rw [abs_of_pos hp]; dsimp [ω]
          rw [show (2 : ℝ) - z₁ = (2 : ℕ) + -z₁ by ring, Real.rpow_add hp, Real.rpow_natCast,
            Real.rpow_neg hp.le]
          field_simp [hl₁.ne']
        linarith
      have hm10_pos : 0 < mTildeStar z₁ z₂ s 1 0 :=
        mTildeStar_pos_of_pos hz₁ hz₂_pos one_pos le_rfl hs_init hs_nn hs_cont hM hb₁_bound hb₁_int
      have hm_lim : Tendsto (fun p : ℝ ↦ mTildeStar z₁ z₂ s 1 ((l₂ / l₁) * p ^ (z₂ - z₁)))
          (𝓝[>] (0 : ℝ)) (𝓝 (mTildeStar z₁ z₂ s 1 0)) :=
        (tendsto_mTildeStar_zero_right hz₁ hz₂_pos one_pos hs_cont hM hb₁_bound hb₁_int).comp
          (tendsto_u2_zero_right (by positivity) (sub_pos.mpr hz12))
      have hrhs_lim : Tendsto (fun p : ℝ ↦
            (l₂ / l₁) * p ^ (z₂ - z₁) +
              mTildeStar z₁ z₂ s 1 ((l₂ / l₁) * p ^ (z₂ - z₁)))
          (𝓝[>] (0 : ℝ)) (𝓝 (mTildeStar z₁ z₂ s 1 0)) := by
        simpa only [mul_zero, zero_add] using
          ((tendsto_const_nhds (x := l₂ / l₁)).mul
            (tendsto_rpow_nhdsWithin_zero_rep (sub_pos.mpr hz12))).add hm_lim
      rcases lt_trichotomy z₁ 2 with hzlt | hzeq | hzgt
      · have hlhs_lim : Tendsto (fun p : ℝ ↦ (D / l₁) * p ^ (2 - z₁)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          simpa only [mul_zero] using
            (tendsto_const_nhds (x := D / l₁)).mul
              (tendsto_rpow_nhdsWithin_zero_rep (sub_pos.mpr hzlt))
        have hcongr : Tendsto (fun p : ℝ ↦ (D / l₁) * p ^ (2 - z₁))
            (𝓝[>] (0 : ℝ)) (𝓝 (mTildeStar z₁ z₂ s 1 0)) :=
          hrhs_lim.congr' (eventually_mem_of_tendsto_nhdsWithin tendsto_id |>.mono
            fun p hp ↦ (heq_p p hp).symm)
        exact hm10_pos.ne' (tendsto_nhds_unique hcongr hlhs_lim)
      · set p : ℝ := ((D / l₁ + 1) * (l₁ / l₂)) ^ (1 / (z₂ - 2))
        have hp : 0 < p := Real.rpow_pos_of_pos (by positivity) _
        have hval := heq_p p hp
        have hu2_val : (l₂ / l₁) * p ^ (z₂ - 2) = D / l₁ + 1 := by
          dsimp [p]
          rw [← Real.rpow_mul (by positivity),
            show 1 / (z₂ - 2) * (z₂ - 2) = 1 by field_simp [show z₂ - 2 ≠ 0 by linarith],
            Real.rpow_one]
          field_simp [hl₁.ne', hl₂.ne']
        have hm_nn : 0 ≤ mTildeStar 2 z₂ s 1 ((l₂ / l₁) * p ^ (z₂ - 2)) := by
          rw [mTildeStar_def]
          exact mul_nonneg (by positivity)
            (MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun _ _ ↦
              mul_nonneg (Real.exp_pos _).le
                (MeasureTheory.integral_nonneg fun _ ↦ mul_nonneg (hs_nn _ _) (hs_nn _ _)))
        rw [hu2_val] at hm_nn
        rw [hzeq, sub_self, Real.rpow_zero, mul_one, hu2_val] at hval
        linarith
      · have heq_mul : ∀ p > (0 : ℝ),
            (D / l₁) = p ^ (z₁ - 2) * ((l₂ / l₁) * p ^ (z₂ - z₁) +
              mTildeStar z₁ z₂ s 1 ((l₂ / l₁) * p ^ (z₂ - z₁))) := by
          intro p hp
          have h := heq_p p hp
          have hmul : p ^ (z₁ - 2) * ((D / l₁) * p ^ (2 - z₁)) = D / l₁ := by
            rw [mul_left_comm, ← Real.rpow_add hp, show z₁ - 2 + (2 - z₁) = 0 by ring,
              Real.rpow_zero, mul_one]
          rw [← hmul, h]
        have hrhs0 : Tendsto (fun p : ℝ ↦ p ^ (z₁ - 2) * ((l₂ / l₁) * p ^ (z₂ - z₁) +
              mTildeStar z₁ z₂ s 1 ((l₂ / l₁) * p ^ (z₂ - z₁)))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          simpa only [zero_mul] using
            (tendsto_rpow_nhdsWithin_zero_rep (sub_pos.mpr hzgt)).mul hrhs_lim
        have hconst : Tendsto (fun p : ℝ ↦ p ^ (z₁ - 2) * ((l₂ / l₁) * p ^ (z₂ - z₁) +
              mTildeStar z₁ z₂ s 1 ((l₂ / l₁) * p ^ (z₂ - z₁))))
            (𝓝[>] (0 : ℝ)) (𝓝 (D / l₁)) :=
          tendsto_const_nhds.congr' (eventually_mem_of_tendsto_nhdsWithin tendsto_id |>.mono
            fun p hp ↦ heq_mul p hp)
        have hpos : 0 < D / l₁ := by positivity
        exact hpos.ne' (tendsto_nhds_unique hconst hrhs0)
    · exact hgt
  have hχ₂_eq : χ₂ = 2 := by
    have hmin : χ₂ = chiRing χ₁ χ₂ := by rw [chiRing_def]; exact (min_eq_right h21.le).symm
    exact hmin.trans hχ_eq.symm
  have hp_pow : ∀ p > (0 : ℝ), D * p ^ (2 : ℝ) = l₂ * p ^ z₂ := by
    intro p hp
    have ⟨_, hs⟩ := genMesosol_bracket_eq_inv_rep (hsol p hp 1 one_pos) (hbr_gen hp one_pos rfl)
    rw [sTildeDiamond_eq_gt hχ_eq h21] at hs
    rw [satisfiesMCTInt_def] at hmct
    have hm := (hmct 0 le_rfl (scalVarTildeU l₂ z₂ p 1) (by rw [scalVarTildeU_def]; positivity)).2
    simp only [zero_pow (by norm_num : 2 ≠ 0), zero_mul, add_zero] at hm
    rw [hm] at hs
    have hden := inv_injective hs
    have hu₂_eq : (|p| ^ 2 / 1) * D = scalVarTildeU l₂ z₂ p 1 := by linarith
    rw [scalVarTildeU_def, abs_of_pos hp, div_one, div_one] at hu₂_eq
    rw [Real.rpow_two, mul_comm D]
    exact hu₂_eq
  obtain ⟨hl₂_eq, hz₂_eq⟩ := eq_params_of_rpow_eq_rep hD hp_pow
  exact ⟨hχ₂_eq, h21, hz₂_eq.symm, hl₂_eq.symm⟩

end SharpRepairEW

/-! ### Sharp uniqueness in the SBE crossover regime ($\kappa = 1/2$, $\chi = 2$) -/

section SharpRepairSBE

/-- **Sharp Theorem 1 uniqueness at the SBE crossover ($\kappa = 1/2$, $\chi = 2$)**:
assuming the standing regularity and $b_1, b_2$-integrability hypotheses together with
`SatisfiesMCTInt z₁ z₂ s`, the generalized mesoscopic solution condition
uniquely determines all six scaling parameters:
$(\chi_1, \chi_2, z_1, z_2, l_1, l_2) = (2, 2, 3/2, 2, \sqrt{2}|g|, D)$. -/
theorem theo_1_sharp_unique_sbe {D g χ₁ χ₂ z₁ z₂ l₁ l₂ M : ℝ}
    {s : ℝ → ℝ → ℝ} {b₁ b₂ : ℝ → ℝ}
    (hD : 0 < D) (hg : g ≠ 0)
    (hz₁ : 1 < z₁) (hz12 : z₁ < z₂) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂)
    (hs_init : s 0 0 = 1) (hs_nn : ∀ u v, 0 ≤ s u v)
    (hs_cont : Continuous (Function.uncurry s))
    (hmct : SatisfiesMCTInt z₁ z₂ s)
    (hM : ∀ u v, |s u v| ≤ M)
    (hb₁_bound : ∀ u v, |s u v| ≤ b₁ |u|) (hb₂_bound : ∀ u v, |s u v| ≤ b₂ |v|)
    (hb₁_int : IntegrableOn b₁ (Set.Ioi 0)) (hb₂_int : IntegrableOn b₂ (Set.Ioi 0))
    (hsol : ∀ p > (0 : ℝ), ∀ ω > (0 : ℝ),
      IsGenMesosolFLT D g (1 / 2) 2 χ₁ χ₂ z₁ z₂ l₁ l₂ s p ω) :
    χ₁ = 2 ∧ χ₂ = 2 ∧ z₁ = 3 / 2 ∧ z₂ = 2 ∧ l₁ = Real.sqrt 2 * |g| ∧ l₂ = D := by
  have hz₁_pos : 0 < z₁ := zero_lt_one.trans hz₁
  have hz₂ : 1 < z₂ := hz₁.trans hz12
  have hz₂_pos : 0 < z₂ := zero_lt_one.trans hz₂
  have hχ_eq : (2 : ℝ) = chiRing χ₁ χ₂ := by
    rcases lt_trichotomy (2 : ℝ) (chiRing χ₁ χ₂) with hlt | heq | hgt
    · exfalso
      have hθ : thetaRing 2 χ₁ χ₂ = 2 := by
        rw [thetaRing_def]
        exact min_eq_left (by simpa [chiRing_def] using hlt.le)
      set mD := mTildeDiamond 2 χ₁ χ₂ z₁ z₂ s (scalVarTildeU l₁ z₁ 1 1) (scalVarTildeU l₂ z₂ 1 1)
      have hm_nn : 0 ≤ mD := mTildeDiamond_nonneg_rep hs_nn _ _
      have hbr : Tendsto (dMCTLFT4Bracket D g (1 / 2) 2 χ₁ χ₂ z₁ z₂ l₁ l₂ s 1 1) (𝓝[>] (0 : ℝ))
          (𝓝 (1 + D + 2 * g ^ 2 * mD)) := by
        have hfun : ∀ ε : ℝ, dMCTLFT4Bracket D g (1 / 2) 2 χ₁ χ₂ z₁ z₂ l₁ l₂ s 1 1 ε =
            1 + (lapEigenval (ε * |(1 : ℝ)|) / (ε ^ 2 * |(1 : ℝ)| ^ 2)) *
              ((|(1 : ℝ)| ^ 2 / 1) * D +
                2 * g ^ 2 * (|(1 : ℝ)| ^ 3 / 1 ^ 2) * mD) := fun ε ↦ by
          rw [dMCTLFT4Bracket_def, hθ, sub_self,
            show (3 + 2 * (1 / 2 : ℝ) - 2 * 2) = 0 by norm_num, Real.rpow_zero, one_mul, mul_one]
        have hlim : Tendsto (fun ε : ℝ ↦
              1 + (lapEigenval (ε * |(1 : ℝ)|) / (ε ^ 2 * |(1 : ℝ)| ^ 2)) *
                ((|(1 : ℝ)| ^ 2 / 1) * D +
                  2 * g ^ 2 * (|(1 : ℝ)| ^ 3 / 1 ^ 2) * mD))
            (𝓝[>] (0 : ℝ))
            (𝓝 (1 + 1 * ((|(1 : ℝ)| ^ 2 / 1) * D +
              2 * g ^ 2 * (|(1 : ℝ)| ^ 3 / 1 ^ 2) * mD))) :=
          tendsto_const_nhds.add ((tendsto_lapEigenval_div_sq one_ne_zero).mul tendsto_const_nhds)
        have hlim_eq : 1 + 1 * ((|(1 : ℝ)| ^ 2 / 1) * D +
            2 * g ^ 2 * (|(1 : ℝ)| ^ 3 / 1 ^ 2) * mD) = 1 + D + 2 * g ^ 2 * mD := by
          simp [add_assoc]
        rw [hlim_eq] at hlim
        exact hlim.congr (fun ε ↦ (hfun ε).symm)
      have ⟨_, hs⟩ := genMesosol_bracket_eq_inv_rep (hsol 1 one_pos 1 one_pos) hbr
      rw [sTildeDiamond_lt hlt] at hs
      have hden : 1 + D + 2 * g ^ 2 * mD = 1 := inv_injective (hs.symm.trans inv_one.symm)
      have hgm_nn : 0 ≤ 2 * g ^ 2 * mD := by positivity
      linarith
    · exact heq
    · exfalso
      have hmin : min χ₁ χ₂ ≤ 2 := by rw [← chiRing_def]; exact hgt.le
      have hθ : thetaRing 2 χ₁ χ₂ = chiRing χ₁ χ₂ := by
        rw [thetaRing_def, chiRing_def]
        exact min_eq_right hmin
      have h2θ : 0 < 2 - thetaRing 2 χ₁ χ₂ := by rw [hθ]; exact sub_pos.mpr hgt
      have h3θ : 0 < 3 + 2 * (1 / 2 : ℝ) - 2 * thetaRing 2 χ₁ χ₂ := by rw [hθ]; linarith
      set mD := mTildeDiamond 2 χ₁ χ₂ z₁ z₂ s (scalVarTildeU l₁ z₁ 1 1) (scalVarTildeU l₂ z₂ 1 1)
      have hbr : Tendsto (dMCTLFT4Bracket D g (1 / 2) 2 χ₁ χ₂ z₁ z₂ l₁ l₂ s 1 1)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hlim : Tendsto (fun ε : ℝ ↦
              ε ^ (2 - thetaRing 2 χ₁ χ₂) +
                (lapEigenval (ε * |(1 : ℝ)|) / (ε ^ 2 * |(1 : ℝ)| ^ 2)) *
                  (ε ^ (2 - thetaRing 2 χ₁ χ₂) * (|(1 : ℝ)| ^ 2 / 1) * D +
                    2 * g ^ 2 * ε ^ (3 + 2 * (1 / 2 : ℝ) - 2 * thetaRing 2 χ₁ χ₂) *
                      (|(1 : ℝ)| ^ 3 / 1 ^ 2) * mD))
            (𝓝[>] (0 : ℝ))
            (𝓝 (0 + 1 * (0 * (|(1 : ℝ)| ^ 2 / 1) * D +
              2 * g ^ 2 * 0 * (|(1 : ℝ)| ^ 3 / 1 ^ 2) * mD))) :=
          (tendsto_rpow_nhdsWithin_zero_rep h2θ).add ((tendsto_lapEigenval_div_sq one_ne_zero).mul
            (((tendsto_rpow_nhdsWithin_zero_rep h2θ).mul_const _ |>.mul_const _).add
              (((tendsto_const_nhds.mul (tendsto_rpow_nhdsWithin_zero_rep h3θ)).mul_const _)
                |>.mul_const _)))
        simp only [zero_mul, mul_zero, add_zero] at hlim
        exact hlim.congr (fun ε ↦
          (dMCTLFT4Bracket_def D g (1 / 2) 2 χ₁ χ₂ z₁ z₂ l₁ l₂ s 1 1 ε).symm)
      exact genMesosol_bracket_ne_zero_rep (hsol 1 one_pos 1 one_pos) hbr
  have hθ : thetaRing 2 χ₁ χ₂ = 2 := by
    rw [thetaRing_def]
    exact min_eq_left (by simpa [chiRing_def] using hχ_eq.le)
  have hbr_gen : ∀ {p ω mD : ℝ}, 0 < p → 0 < ω →
      mD = mTildeDiamond 2 χ₁ χ₂ z₁ z₂ s (scalVarTildeU l₁ z₁ p ω) (scalVarTildeU l₂ z₂ p ω) →
      Tendsto (dMCTLFT4Bracket D g (1 / 2) 2 χ₁ χ₂ z₁ z₂ l₁ l₂ s p ω) (𝓝[>] (0 : ℝ))
        (𝓝 (1 + (|p| ^ 2 / ω) * D + 2 * g ^ 2 * (|p| ^ 3 / ω ^ 2) * mD)) := by
    intro p ω mD hp _ hmD
    have hfun : ∀ ε : ℝ, dMCTLFT4Bracket D g (1 / 2) 2 χ₁ χ₂ z₁ z₂ l₁ l₂ s p ω ε =
        1 + (lapEigenval (ε * |p|) / (ε ^ 2 * |p| ^ 2)) *
          ((|p| ^ 2 / ω) * D + 2 * g ^ 2 * (|p| ^ 3 / ω ^ 2) * mD) := fun ε ↦ by
      rw [dMCTLFT4Bracket_def, hθ, sub_self, show (3 + 2 * (1 / 2 : ℝ) - 2 * 2) = 0 by norm_num,
        Real.rpow_zero, one_mul, mul_one, ← hmD]
    have hlim : Tendsto (fun ε : ℝ ↦
          1 + (lapEigenval (ε * |p|) / (ε ^ 2 * |p| ^ 2)) *
            ((|p| ^ 2 / ω) * D + 2 * g ^ 2 * (|p| ^ 3 / ω ^ 2) * mD))
        (𝓝[>] (0 : ℝ)) (𝓝 (1 + 1 * ((|p| ^ 2 / ω) * D + 2 * g ^ 2 * (|p| ^ 3 / ω ^ 2) * mD))) :=
      tendsto_const_nhds.add ((tendsto_lapEigenval_div_sq hp.ne').mul tendsto_const_nhds)
    rw [one_mul, ← add_assoc] at hlim
    exact hlim.congr (fun ε ↦ (hfun ε).symm)
  have h12_eq : χ₁ = χ₂ := by
    rcases lt_trichotomy χ₁ χ₂ with hlt | heq | hgt
    · exfalso
      have hm10_pos : 0 < mTildeStar z₁ z₂ s 1 0 :=
        mTildeStar_pos_of_pos hz₁ hz₂_pos one_pos le_rfl hs_init hs_nn hs_cont hM hb₁_bound hb₁_int
      have heq_p : ∀ p > (0 : ℝ),
          (D / l₁) * p ^ (2 - z₁) +
            (2 * g ^ 2 * mTildeStar z₁ z₂ s 1 0 / l₁ ^ 2) * p ^ (3 - 2 * z₁) =
            mTildeStar z₁ z₂ s 1 0 := by
        intro p hp
        set ω := l₁ * p ^ z₁
        have hω : 0 < ω := by positivity
        have hu₁ : scalVarTildeU l₁ z₁ p ω = 1 := by
          rw [scalVarTildeU_def, abs_of_pos hp]; dsimp [ω]; field_simp [hl₁.ne', hω.ne']
        have hmD : mTildeStar z₁ z₂ s 1 0 = mTildeDiamond 2 χ₁ χ₂ z₁ z₂ s
            (scalVarTildeU l₁ z₁ p ω) (scalVarTildeU l₂ z₂ p ω) := by
          rw [mTildeDiamond_eq_lt hχ_eq hlt, hu₁]
        have ⟨_, hs⟩ := genMesosol_bracket_eq_inv_rep (hsol p hp ω hω) (hbr_gen hp hω hmD)
        rw [sTildeDiamond_eq_lt hχ_eq hlt, hu₁] at hs
        rw [satisfiesMCTInt_def] at hmct
        have hm := (hmct 1 zero_le_one 0 le_rfl).2
        rw [one_pow, one_mul, add_zero] at hm
        rw [hm] at hs
        have hden := inv_injective hs
        have hlhs1 : (|p| ^ 2 / ω) * D = (D / l₁) * p ^ (2 - z₁) := by
          rw [abs_of_pos hp]; dsimp [ω]
          rw [show (2 : ℝ) - z₁ = (2 : ℕ) + -z₁ by ring, Real.rpow_add hp, Real.rpow_natCast,
            Real.rpow_neg hp.le]
          field_simp [hl₁.ne']
        have hlhs2 : 2 * g ^ 2 * (|p| ^ 3 / ω ^ 2) * mTildeStar z₁ z₂ s 1 0 =
            (2 * g ^ 2 * mTildeStar z₁ z₂ s 1 0 / l₁ ^ 2) * p ^ (3 - 2 * z₁) := by
          rw [abs_of_pos hp]; dsimp [ω]
          rw [mul_pow, ← Real.rpow_natCast (p ^ z₁) 2, ← Real.rpow_mul hp.le, Nat.cast_ofNat,
            mul_comm z₁ 2, show (3 : ℝ) - 2 * z₁ = (3 : ℕ) + -(2 * z₁) by ring, Real.rpow_add hp,
            Real.rpow_natCast, Real.rpow_neg hp.le]
          field_simp [hl₁.ne']
        linarith
      exact absurd_rpow_sum_eq_const (by positivity) (by positivity) hm10_pos hz₁ heq_p
    · exact heq
    · exfalso
      have hm01_pos : 0 < mTildeStar z₁ z₂ s 0 1 :=
        mTildeStar_pos_of_pos_right hz₁_pos hz₂ one_pos hs_init hs_nn hs_cont hM
          hb₂_bound hb₂_int
      have heq_p : ∀ p > (0 : ℝ),
          (D / l₂) * p ^ (2 - z₂) +
            (2 * g ^ 2 * mTildeStar z₁ z₂ s 0 1 / l₂ ^ 2) * p ^ (3 - 2 * z₂) = 1 := by
        intro p hp
        set ω := l₂ * p ^ z₂
        have hω : 0 < ω := by positivity
        have hu₂ : scalVarTildeU l₂ z₂ p ω = 1 := by
          rw [scalVarTildeU_def, abs_of_pos hp]; dsimp [ω]; field_simp [hl₂.ne', hω.ne']
        have hmD : mTildeStar z₁ z₂ s 0 1 = mTildeDiamond 2 χ₁ χ₂ z₁ z₂ s
            (scalVarTildeU l₁ z₁ p ω) (scalVarTildeU l₂ z₂ p ω) := by
          rw [mTildeDiamond_eq_gt hχ_eq hgt, hu₂]
        have ⟨_, hs⟩ := genMesosol_bracket_eq_inv_rep (hsol p hp ω hω) (hbr_gen hp hω hmD)
        rw [sTildeDiamond_eq_gt hχ_eq hgt, hu₂] at hs
        rw [satisfiesMCTInt_def] at hmct
        have hm := (hmct 0 le_rfl 1 zero_le_one).2
        simp only [zero_pow (by norm_num : 2 ≠ 0), zero_mul, add_zero] at hm
        rw [hm] at hs
        have hden := inv_injective hs
        have hlhs1 : (|p| ^ 2 / ω) * D = (D / l₂) * p ^ (2 - z₂) := by
          rw [abs_of_pos hp]; dsimp [ω]
          rw [show (2 : ℝ) - z₂ = (2 : ℕ) + -z₂ by ring, Real.rpow_add hp, Real.rpow_natCast,
            Real.rpow_neg hp.le]
          field_simp [hl₂.ne']
        have hlhs2 : 2 * g ^ 2 * (|p| ^ 3 / ω ^ 2) * mTildeStar z₁ z₂ s 0 1 =
            (2 * g ^ 2 * mTildeStar z₁ z₂ s 0 1 / l₂ ^ 2) * p ^ (3 - 2 * z₂) := by
          rw [abs_of_pos hp]; dsimp [ω]
          rw [mul_pow, ← Real.rpow_natCast (p ^ z₂) 2, ← Real.rpow_mul hp.le, Nat.cast_ofNat,
            mul_comm z₂ 2, show (3 : ℝ) - 2 * z₂ = (3 : ℕ) + -(2 * z₂) by ring, Real.rpow_add hp,
            Real.rpow_natCast, Real.rpow_neg hp.le]
          field_simp [hl₂.ne']
        linarith
      exact absurd_rpow_sum_eq_const (by positivity) (by positivity) one_pos hz₂ heq_p
  have hχ₁_eq : χ₁ = 2 := by
    have hmin : χ₁ = chiRing χ₁ χ₂ := by rw [chiRing_def, h12_eq, min_self]
    exact hmin.trans hχ_eq.symm
  have hχ₂_eq : χ₂ = 2 := h12_eq.symm.trans hχ₁_eq
  have h_all : ∀ p > (0 : ℝ), ∀ ω > (0 : ℝ),
      (|p| ^ 2 / ω) * D +
        2 * g ^ 2 * (|p| ^ 3 / ω ^ 2) *
          mTildeStar z₁ z₂ s (scalVarTildeU l₁ z₁ p ω) (scalVarTildeU l₂ z₂ p ω) =
        scalVarTildeU l₂ z₂ p ω +
          (scalVarTildeU l₁ z₁ p ω) ^ 2 *
            mTildeStar z₁ z₂ s (scalVarTildeU l₁ z₁ p ω) (scalVarTildeU l₂ z₂ p ω) := by
    intro p hp ω hω
    have ⟨_, hs⟩ := genMesosol_bracket_eq_inv_rep (hsol p hp ω hω)
      (hbr_gen hp hω (mTildeDiamond_eq_eq hχ_eq h12_eq).symm)
    rw [sTildeDiamond_eq_eq hχ_eq h12_eq] at hs
    rw [satisfiesMCTInt_def] at hmct
    have hm := (hmct (scalVarTildeU l₁ z₁ p ω) (by rw [scalVarTildeU_def]; positivity)
      (scalVarTildeU l₂ z₂ p ω) (by rw [scalVarTildeU_def]; positivity)).2
    rw [hm] at hs
    linarith [inv_injective hs]
  have heq_p : ∀ p > (0 : ℝ),
      (D / l₁) * p ^ (2 - z₁) +
        (2 * g ^ 2 / l₁ ^ 2) * p ^ (3 - 2 * z₁) *
          mTildeStar z₁ z₂ s 1 ((l₂ / l₁) * p ^ (z₂ - z₁)) =
        (l₂ / l₁) * p ^ (z₂ - z₁) +
          mTildeStar z₁ z₂ s 1 ((l₂ / l₁) * p ^ (z₂ - z₁)) := by
    intro p hp
    set ω := l₁ * p ^ z₁
    have hω : 0 < ω := by positivity
    have hu₁ : scalVarTildeU l₁ z₁ p ω = 1 := by
      rw [scalVarTildeU_def, abs_of_pos hp]; dsimp [ω]; field_simp [hl₁.ne', hω.ne']
    have hu₂ : scalVarTildeU l₂ z₂ p ω = (l₂ / l₁) * p ^ (z₂ - z₁) := by
      rw [scalVarTildeU_def, abs_of_pos hp]
      dsimp [ω]
      rw [show z₂ - z₁ = z₂ + -z₁ by ring, Real.rpow_add hp, Real.rpow_neg hp.le]
      field_simp [hl₁.ne']
    have h := h_all p hp ω hω
    rw [hu₁, hu₂, one_pow, one_mul] at h
    have hlhs1 : (|p| ^ 2 / ω) * D = (D / l₁) * p ^ (2 - z₁) := by
      rw [abs_of_pos hp]; dsimp [ω]
      rw [show (2 : ℝ) - z₁ = (2 : ℕ) + -z₁ by ring, Real.rpow_add hp, Real.rpow_natCast,
        Real.rpow_neg hp.le]
      field_simp [hl₁.ne']
    have hlhs2 : 2 * g ^ 2 * (|p| ^ 3 / ω ^ 2) = (2 * g ^ 2 / l₁ ^ 2) * p ^ (3 - 2 * z₁) := by
      rw [abs_of_pos hp]; dsimp [ω]
      rw [mul_pow, ← Real.rpow_natCast (p ^ z₁) 2, ← Real.rpow_mul hp.le, Nat.cast_ofNat,
        mul_comm z₁ 2, show (3 : ℝ) - 2 * z₁ = (3 : ℕ) + -(2 * z₁) by ring, Real.rpow_add hp,
        Real.rpow_natCast, Real.rpow_neg hp.le]
      field_simp [hl₁.ne']
    rw [hlhs1, hlhs2] at h
    exact h
  have hm10_pos : 0 < mTildeStar z₁ z₂ s 1 0 :=
    mTildeStar_pos_of_pos hz₁ hz₂_pos one_pos le_rfl hs_init hs_nn hs_cont hM hb₁_bound hb₁_int
  have hm_lim : Tendsto (fun p : ℝ ↦ mTildeStar z₁ z₂ s 1 ((l₂ / l₁) * p ^ (z₂ - z₁)))
      (𝓝[>] (0 : ℝ)) (𝓝 (mTildeStar z₁ z₂ s 1 0)) :=
    (tendsto_mTildeStar_zero_right hz₁ hz₂_pos one_pos hs_cont hM hb₁_bound hb₁_int).comp
      (tendsto_u2_zero_right (by positivity) (sub_pos.mpr hz12))
  have hrhs_lim : Tendsto (fun p : ℝ ↦
        (l₂ / l₁) * p ^ (z₂ - z₁) + mTildeStar z₁ z₂ s 1 ((l₂ / l₁) * p ^ (z₂ - z₁)))
      (𝓝[>] (0 : ℝ)) (𝓝 (mTildeStar z₁ z₂ s 1 0)) := by
    simpa only [mul_zero, zero_add] using
      ((tendsto_const_nhds (x := l₂ / l₁)).mul
        (tendsto_rpow_nhdsWithin_zero_rep (sub_pos.mpr hz12))).add hm_lim
  have hz₁_val : z₁ = 3 / 2 := by
    rcases lt_trichotomy z₁ (3 / 2) with hlt | heq | hgt
    · have hlhs_lim : Tendsto (fun p : ℝ ↦
            (D / l₁) * p ^ (2 - z₁) +
              (2 * g ^ 2 / l₁ ^ 2) * p ^ (3 - 2 * z₁) *
                mTildeStar z₁ z₂ s 1 ((l₂ / l₁) * p ^ (z₂ - z₁)))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h1 : Tendsto (fun p : ℝ ↦ (D / l₁) * p ^ (2 - z₁)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          simpa only [mul_zero] using
            (tendsto_const_nhds (x := D / l₁)).mul (tendsto_rpow_nhdsWithin_zero_rep (by linarith))
        have h2 : Tendsto (fun p : ℝ ↦
              (2 * g ^ 2 / l₁ ^ 2) * p ^ (3 - 2 * z₁) *
                mTildeStar z₁ z₂ s 1 ((l₂ / l₁) * p ^ (z₂ - z₁)))
            (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          simpa only [mul_zero, zero_mul] using
            ((tendsto_const_nhds (x := 2 * g ^ 2 / l₁ ^ 2)).mul
              (tendsto_rpow_nhdsWithin_zero_rep (by linarith))).mul hm_lim
        simpa only [add_zero] using h1.add h2
      have hcongr : Tendsto (fun p : ℝ ↦
            (D / l₁) * p ^ (2 - z₁) +
              (2 * g ^ 2 / l₁ ^ 2) * p ^ (3 - 2 * z₁) *
                mTildeStar z₁ z₂ s 1 ((l₂ / l₁) * p ^ (z₂ - z₁)))
          (𝓝[>] (0 : ℝ)) (𝓝 (mTildeStar z₁ z₂ s 1 0)) :=
        hrhs_lim.congr' (eventually_mem_of_tendsto_nhdsWithin tendsto_id |>.mono
          fun p hp ↦ (heq_p p hp).symm)
      exact False.elim (hm10_pos.ne' (tendsto_nhds_unique hcongr hlhs_lim))
    · exact heq
    · have heq_mul : ∀ p > (0 : ℝ),
          (D / l₁) * p ^ (z₁ - 1) +
            (2 * g ^ 2 / l₁ ^ 2) * mTildeStar z₁ z₂ s 1 ((l₂ / l₁) * p ^ (z₂ - z₁)) =
            p ^ (2 * z₁ - 3) *
              ((l₂ / l₁) * p ^ (z₂ - z₁) + mTildeStar z₁ z₂ s 1 ((l₂ / l₁) * p ^ (z₂ - z₁))) := by
        intro p hp
        have h := congrArg (p ^ (2 * z₁ - 3) * ·) (heq_p p hp)
        have h1 : p ^ (2 * z₁ - 3) * ((D / l₁) * p ^ (2 - z₁)) = (D / l₁) * p ^ (z₁ - 1) := by
          rw [mul_left_comm, ← Real.rpow_add hp, show 2 * z₁ - 3 + (2 - z₁) = z₁ - 1 by ring]
        have h2 : p ^ (2 * z₁ - 3) * ((2 * g ^ 2 / l₁ ^ 2) * p ^ (3 - 2 * z₁) *
              mTildeStar z₁ z₂ s 1 ((l₂ / l₁) * p ^ (z₂ - z₁))) =
            (2 * g ^ 2 / l₁ ^ 2) * mTildeStar z₁ z₂ s 1 ((l₂ / l₁) * p ^ (z₂ - z₁)) := by
          have hp0 : p ^ (2 * z₁ - 3) * p ^ (3 - 2 * z₁) = 1 := by
            rw [← Real.rpow_add hp, show 2 * z₁ - 3 + (3 - 2 * z₁) = 0 by ring, Real.rpow_zero]
          calc p ^ (2 * z₁ - 3) * ((2 * g ^ 2 / l₁ ^ 2) * p ^ (3 - 2 * z₁) *
                mTildeStar z₁ z₂ s 1 ((l₂ / l₁) * p ^ (z₂ - z₁)))
              = (2 * g ^ 2 / l₁ ^ 2) * (p ^ (2 * z₁ - 3) * p ^ (3 - 2 * z₁)) *
                  mTildeStar z₁ z₂ s 1 ((l₂ / l₁) * p ^ (z₂ - z₁)) := by ring
            _ = (2 * g ^ 2 / l₁ ^ 2) * mTildeStar z₁ z₂ s 1 ((l₂ / l₁) * p ^ (z₂ - z₁)) := by
                rw [hp0, mul_one]
        rw [mul_add, h1, h2] at h
        exact h
      have hlhs_lim : Tendsto (fun p : ℝ ↦
            (D / l₁) * p ^ (z₁ - 1) +
              (2 * g ^ 2 / l₁ ^ 2) * mTildeStar z₁ z₂ s 1 ((l₂ / l₁) * p ^ (z₂ - z₁)))
          (𝓝[>] (0 : ℝ)) (𝓝 ((2 * g ^ 2 / l₁ ^ 2) * mTildeStar z₁ z₂ s 1 0)) := by
        simpa only [mul_zero, zero_add] using
          ((tendsto_const_nhds (x := D / l₁)).mul
            (tendsto_rpow_nhdsWithin_zero_rep (sub_pos.mpr hz₁))).add
              ((tendsto_const_nhds (x := 2 * g ^ 2 / l₁ ^ 2)).mul hm_lim)
      have hrhs0 : Tendsto (fun p : ℝ ↦ p ^ (2 * z₁ - 3) *
            ((l₂ / l₁) * p ^ (z₂ - z₁) + mTildeStar z₁ z₂ s 1 ((l₂ / l₁) * p ^ (z₂ - z₁))))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa only [zero_mul] using
          (tendsto_rpow_nhdsWithin_zero_rep (by linarith)).mul hrhs_lim
      have hcongr : Tendsto (fun p : ℝ ↦
            (D / l₁) * p ^ (z₁ - 1) +
              (2 * g ^ 2 / l₁ ^ 2) * mTildeStar z₁ z₂ s 1 ((l₂ / l₁) * p ^ (z₂ - z₁)))
          (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        hrhs0.congr' (eventually_mem_of_tendsto_nhdsWithin tendsto_id |>.mono
          fun p hp ↦ (heq_mul p hp).symm)
      have hpos : 0 < (2 * g ^ 2 / l₁ ^ 2) * mTildeStar z₁ z₂ s 1 0 := by positivity
      exact False.elim (hpos.ne' (tendsto_nhds_unique hlhs_lim hcongr))
  have hl₁_val : l₁ = Real.sqrt 2 * |g| := by
    have hlhs_lim : Tendsto (fun p : ℝ ↦
          (D / l₁) * p ^ (2 - z₁) +
            (2 * g ^ 2 / l₁ ^ 2) * p ^ (3 - 2 * z₁) *
              mTildeStar z₁ z₂ s 1 ((l₂ / l₁) * p ^ (z₂ - z₁)))
        (𝓝[>] (0 : ℝ)) (𝓝 ((2 * g ^ 2 / l₁ ^ 2) * mTildeStar z₁ z₂ s 1 0)) := by
      have hfun : ∀ p : ℝ,
          (D / l₁) * p ^ (2 - z₁) +
            (2 * g ^ 2 / l₁ ^ 2) * p ^ (3 - 2 * z₁) *
              mTildeStar z₁ z₂ s 1 ((l₂ / l₁) * p ^ (z₂ - z₁)) =
            (D / l₁) * p ^ (1 / 2 : ℝ) +
              (2 * g ^ 2 / l₁ ^ 2) * mTildeStar z₁ z₂ s 1 ((l₂ / l₁) * p ^ (z₂ - z₁)) := by
        intro p
        rw [hz₁_val, show (2 - (3 / 2 : ℝ)) = 1 / 2 by norm_num,
          show (3 - 2 * (3 / 2 : ℝ)) = 0 by norm_num, Real.rpow_zero, mul_one]
      have ht : Tendsto (fun p : ℝ ↦
            (D / l₁) * p ^ (1 / 2 : ℝ) +
              (2 * g ^ 2 / l₁ ^ 2) * mTildeStar z₁ z₂ s 1 ((l₂ / l₁) * p ^ (z₂ - z₁)))
          (𝓝[>] (0 : ℝ)) (𝓝 ((2 * g ^ 2 / l₁ ^ 2) * mTildeStar z₁ z₂ s 1 0)) := by
        simpa only [mul_zero, zero_add] using
          ((tendsto_const_nhds (x := D / l₁)).mul
            (tendsto_rpow_nhdsWithin_zero_rep (by norm_num))).add
              ((tendsto_const_nhds (x := 2 * g ^ 2 / l₁ ^ 2)).mul hm_lim)
      exact ht.congr (fun p ↦ (hfun p).symm)
    have hcongr : Tendsto (fun p : ℝ ↦
          (D / l₁) * p ^ (2 - z₁) +
            (2 * g ^ 2 / l₁ ^ 2) * p ^ (3 - 2 * z₁) *
              mTildeStar z₁ z₂ s 1 ((l₂ / l₁) * p ^ (z₂ - z₁)))
        (𝓝[>] (0 : ℝ)) (𝓝 (mTildeStar z₁ z₂ s 1 0)) :=
      hrhs_lim.congr' (eventually_mem_of_tendsto_nhdsWithin tendsto_id |>.mono
        fun p hp ↦ (heq_p p hp).symm)
    have hm_eq := tendsto_nhds_unique hlhs_lim hcongr
    have hfrac : 2 * g ^ 2 / l₁ ^ 2 = 1 := by
      have hm1 : (2 * g ^ 2 / l₁ ^ 2) * mTildeStar z₁ z₂ s 1 0 = 1 * mTildeStar z₁ z₂ s 1 0 := by
        simpa only [one_mul] using hm_eq
      exact mul_right_cancel₀ hm10_pos.ne' hm1
    have hsq : l₁ ^ 2 = (Real.sqrt 2 * |g|) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt two_pos.le, sq_abs]
      field_simp [hl₁.ne'] at hfrac
      linarith
    exact (sq_eq_sq₀ hl₁.le (by positivity)).mp hsq
  have hp_pow : ∀ p > (0 : ℝ), D * p ^ (2 : ℝ) = l₂ * p ^ z₂ := by
    intro p hp
    have h := h_all p hp 1 one_pos
    have hu1_sq : (scalVarTildeU l₁ z₁ p 1) ^ 2 = 2 * g ^ 2 * |p| ^ 3 := by
      rw [scalVarTildeU_def, hz₁_val, hl₁_val, div_one, abs_of_pos hp, mul_pow, mul_pow,
        Real.sq_sqrt two_pos.le, sq_abs, ← Real.rpow_natCast (p ^ (3 / 2 : ℝ)) 2,
        ← Real.rpow_mul hp.le]
      norm_num
    rw [hu1_sq, one_pow, div_one] at h
    have hu₂_eq : |p| ^ 2 * D = scalVarTildeU l₂ z₂ p 1 := by linarith
    rw [scalVarTildeU_def, div_one, abs_of_pos hp] at hu₂_eq
    rw [Real.rpow_two, mul_comm D]
    exact hu₂_eq
  obtain ⟨hl₂_eq, hz₂_eq⟩ := eq_params_of_rpow_eq_rep hD hp_pow
  exact ⟨hχ₁_eq, hχ₂_eq, hz₁_val, hz₂_eq.symm, hl₁_val, hl₂_eq.symm⟩

end SharpRepairSBE

end Papers.arxiv_2306_14825

end

end
