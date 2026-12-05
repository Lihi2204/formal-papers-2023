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

public import Papers.arxiv_2306_14825.Theorem1Remarks

/-!
# Sharp Theorem 1 Uniqueness in the KPZ Regime

This module formalizes the sharp uniqueness repair for Theorem 1 in the
moderately asymmetric KPZ regime $\kappa < 1/2$, $\chi = 3/2 + \kappa$ of Schütz
(`arXiv:2306.14825v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2306_14825.theo_1_sharp_unique_kpz`

## Source correspondence

Corresponds to `PSPDEX_Schuetz_arxiv.tex` (`arXiv:2306.14825v1`):
- Proof of `\label{Theo:1}` Case `(Aa)` (lines 1592–1633, `0 ≤ κ < 1/2`).
-/

public section

noncomputable section

namespace Papers.arxiv_2306_14825

open MeasureTheory Real Filter
open scoped Topology

/-! ### Sharp uniqueness in the KPZ regime ($\kappa < 1/2$, $\chi = 3/2 + \kappa$) -/

section SharpRepairKPZ

private lemma tendsto_rpow_nhdsWithin_zero_kpz {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ε : ℝ ↦ ε ^ c) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).rpow_const_nhds_zero hc

private lemma bracket_tendsto_zero_impossible_kpz {f : ℝ → ℝ} {L : ℝ}
    (hf : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), f ε ≠ 0)
    (hinv : Tendsto (fun ε ↦ (f ε)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 L)) : False := by
  have hprod : Tendsto (fun ε ↦ f ε * (f ε)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 (0 * L)) := hf.mul hinv
  rw [zero_mul] at hprod
  have h1 : Tendsto (fun ε ↦ f ε * (f ε)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 1) :=
    tendsto_const_nhds.congr' (hne.mono fun _ h ↦ (mul_inv_cancel₀ h).symm)
  exact zero_ne_one (tendsto_nhds_unique hprod h1)

private lemma bracket_tendsto_eq_inv_kpz {f : ℝ → ℝ} {L S : ℝ}
    (hf : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 L))
    (hne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), f ε ≠ 0)
    (hinv : Tendsto (fun ε ↦ (f ε)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 S)) :
    L ≠ 0 ∧ S = L⁻¹ := by
  have hprod : Tendsto (fun ε ↦ f ε * (f ε)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 (L * S)) := hf.mul hinv
  have h1 : Tendsto (fun ε ↦ f ε * (f ε)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 1) :=
    tendsto_const_nhds.congr' (hne.mono fun _ h ↦ (mul_inv_cancel₀ h).symm)
  have hLS : L * S = 1 := tendsto_nhds_unique hprod h1
  exact ⟨left_ne_zero_of_mul_eq_one hLS, eq_inv_of_mul_eq_one_right hLS⟩

private lemma genMesosol_bracket_eq_inv_kpz {D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ p ω L : ℝ}
    {s : ℝ → ℝ → ℝ}
    (hsol : IsGenMesosolFLT D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ s p ω)
    (hbr : Tendsto (dMCTLFT4Bracket D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ s p ω) (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    L ≠ 0 ∧
      sTildeDiamond χ χ₁ χ₂ z₁ z₂ s (scalVarTildeU l₁ z₁ p ω) (scalVarTildeU l₂ z₂ p ω) =
        L⁻¹ := by
  rw [isGenMesosolFLT_def] at hsol
  exact bracket_tendsto_eq_inv_kpz hbr hsol.1 hsol.2

private lemma genMesosol_bracket_ne_zero_kpz {D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ p ω : ℝ}
    {s : ℝ → ℝ → ℝ}
    (hsol : IsGenMesosolFLT D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ s p ω)
    (hbr : Tendsto (dMCTLFT4Bracket D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ s p ω) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    False := by
  rw [isGenMesosolFLT_def] at hsol
  exact bracket_tendsto_zero_impossible_kpz hbr hsol.1 hsol.2

private lemma eq_params_of_rpow_eq_kpz {a b z₁ z₂ : ℝ} (ha : 0 < a)
    (heq : ∀ p > (0 : ℝ), a * p ^ z₁ = b * p ^ z₂) :
    a = b ∧ z₁ = z₂ := by
  have h1 := heq 1 one_pos
  simp only [Real.one_rpow, mul_one] at h1
  have h2 := heq 2 two_pos
  rw [← h1] at h2
  have hp : (2 : ℝ) ^ z₁ = (2 : ℝ) ^ z₂ := mul_left_cancel₀ ha.ne' h2
  exact ⟨h1, (Real.rpow_right_inj two_pos one_lt_two.ne').mp hp⟩

/-- **Sharp Theorem 1 uniqueness in the KPZ regime ($\kappa < 1/2$, $\chi = 3/2 + \kappa$)**:
assuming the standing regularity and $b_1, b_2$-integrability hypotheses of Propositions 1–2 and
`SatisfiesMCTInt z₁ z₂ s`, the generalized mesoscopic solution condition
uniquely forces $\chi_1 = 3/2 + \kappa < \chi_2$, $z_1 = 3/2$, and $l_1 = \sqrt{2}|g|$ while
leaving $(z_2, l_2, \chi_2)$ undetermined. -/
theorem theo_1_sharp_unique_kpz {D g κ χ₁ χ₂ z₁ z₂ l₁ l₂ M : ℝ}
    {s : ℝ → ℝ → ℝ} {b₁ b₂ : ℝ → ℝ}
    (hg : g ≠ 0) (hκ₁ : κ < 1 / 2)
    (hz₁ : 1 < z₁) (hz12 : z₁ < z₂) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂)
    (hs_init : s 0 0 = 1) (hs_nn : ∀ u v, 0 ≤ s u v)
    (hs_cont : Continuous (Function.uncurry s))
    (hmct : SatisfiesMCTInt z₁ z₂ s)
    (hM : ∀ u v, |s u v| ≤ M)
    (hb₁_bound : ∀ u v, |s u v| ≤ b₁ |u|) (hb₂_bound : ∀ u v, |s u v| ≤ b₂ |v|)
    (hb₁_int : IntegrableOn b₁ (Set.Ioi 0)) (hb₂_int : IntegrableOn b₂ (Set.Ioi 0))
    (hsol : ∀ p > (0 : ℝ), ∀ ω > (0 : ℝ),
      IsGenMesosolFLT D g κ (3 / 2 + κ) χ₁ χ₂ z₁ z₂ l₁ l₂ s p ω) :
    χ₁ = 3 / 2 + κ ∧ χ₁ < χ₂ ∧ z₁ = 3 / 2 ∧ l₁ = Real.sqrt 2 * |g| := by
  set χ := 3 / 2 + κ
  have hz₁_pos : 0 < z₁ := zero_lt_one.trans hz₁
  have hz₂ : 1 < z₂ := hz₁.trans hz12
  have hz₂_pos : 0 < z₂ := zero_lt_one.trans hz₂
  have hχ_eq : χ = chiRing χ₁ χ₂ := by
    rcases lt_trichotomy χ (chiRing χ₁ χ₂) with hlt | heq | hgt
    · exfalso
      have hθ : thetaRing χ χ₁ χ₂ = χ := by
        rw [thetaRing_def]
        exact min_eq_left (by simpa [chiRing_def] using hlt.le)
      have h2_pos : 0 < 2 - thetaRing χ χ₁ χ₂ := by rw [hθ]; dsimp [χ]; linarith
      have h3_eq : 3 + 2 * κ - 2 * thetaRing χ χ₁ χ₂ = 0 := by rw [hθ]; dsimp [χ]; ring
      set u₁ := scalVarTildeU l₁ z₁ 1 1
      set u₂ := scalVarTildeU l₂ z₂ 1 1
      have hu₁ : 0 < u₁ := by dsimp [u₁]; rw [scalVarTildeU_def]; positivity
      have hu₂ : 0 < u₂ := by dsimp [u₂]; rw [scalVarTildeU_def]; positivity
      set mD := mTildeDiamond χ χ₁ χ₂ z₁ z₂ s u₁ u₂
      have hm_pos : 0 < mD := by
        dsimp [mD]
        rw [mTildeDiamond_def, ite_eq_left hlt]
        split_ifs
        · exact mTildeZero_pos_of_pos hz₁ hz₂_pos hu₁ le_rfl hs_init hs_nn hs_cont hM
            hb₁_bound hb₁_int
        · exact mTildeZero_pos_of_pos hz₁ hz₂_pos hu₁ hu₂.le hs_init hs_nn hs_cont hM
            hb₁_bound hb₁_int
        · exact mTildeZero_pos_of_pos_right hz₁_pos hz₂ hu₂ hs_init hs_nn hs_cont hM
            hb₂_bound hb₂_int
      have hbr : Tendsto (dMCTLFT4Bracket D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ s 1 1) (𝓝[>] (0 : ℝ))
          (𝓝 (1 + 2 * g ^ 2 * mD)) := by
        have hfun : ∀ ε : ℝ, dMCTLFT4Bracket D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ s 1 1 ε =
            1 + (lapEigenval (ε * |(1 : ℝ)|) / (ε ^ 2 * |(1 : ℝ)| ^ 2)) *
              (ε ^ (2 - thetaRing χ χ₁ χ₂) * (|(1 : ℝ)| ^ 2 / 1) * D +
                2 * g ^ 2 * mD) := fun ε ↦ by
          rw [dMCTLFT4Bracket_def, h3_eq, hθ, sub_self, Real.rpow_zero, mul_one]
          norm_num [mD, u₁, u₂]
        have hlim : Tendsto (fun ε : ℝ ↦
              1 + (lapEigenval (ε * |(1 : ℝ)|) / (ε ^ 2 * |(1 : ℝ)| ^ 2)) *
                (ε ^ (2 - thetaRing χ χ₁ χ₂) * (|(1 : ℝ)| ^ 2 / 1) * D + 2 * g ^ 2 * mD))
            (𝓝[>] (0 : ℝ)) (𝓝 (1 + 1 * (0 * (|(1 : ℝ)| ^ 2 / 1) * D + 2 * g ^ 2 * mD))) :=
          tendsto_const_nhds.add ((tendsto_lapEigenval_div_sq one_ne_zero).mul
            (((tendsto_rpow_nhdsWithin_zero_kpz h2_pos).mul_const _ |>.mul_const _).add
              tendsto_const_nhds))
        simp only [zero_mul, zero_add, one_mul] at hlim
        exact hlim.congr (fun ε ↦ (hfun ε).symm)
      have ⟨_, hs⟩ := genMesosol_bracket_eq_inv_kpz (hsol 1 one_pos 1 one_pos) hbr
      rw [sTildeDiamond_lt hlt] at hs
      have hden : 1 + 2 * g ^ 2 * mD = 1 :=
        inv_injective ((hs.symm.trans inv_one.symm))
      have hpos_g : 0 < 2 * g ^ 2 * mD := by positivity
      linarith
    · exact heq
    · exfalso
      have hmin : min χ₁ χ₂ ≤ χ := by rw [← chiRing_def]; exact hgt.le
      have hθ : thetaRing χ χ₁ χ₂ = chiRing χ₁ χ₂ := by
        rw [thetaRing_def, chiRing_def]
        exact min_eq_right hmin
      have hχθ : 0 < χ - thetaRing χ χ₁ χ₂ := sub_pos.mpr (hθ ▸ hgt)
      have h2θ : 0 < 2 - thetaRing χ χ₁ χ₂ := by
        rw [hθ]
        have : chiRing χ₁ χ₂ < 2 := by dsimp [χ] at hgt; linarith
        exact sub_pos.mpr this
      have h3θ : 0 < 3 + 2 * κ - 2 * thetaRing χ χ₁ χ₂ := by
        rw [hθ]; dsimp [χ] at hgt; linarith
      set u₁ := scalVarTildeU l₁ z₁ 1 1
      set u₂ := scalVarTildeU l₂ z₂ 1 1
      set mD := mTildeDiamond χ χ₁ χ₂ z₁ z₂ s u₁ u₂
      have hbr : Tendsto (dMCTLFT4Bracket D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ s 1 1) (𝓝[>] (0 : ℝ))
          (𝓝 0) := by
        have hlim : Tendsto (fun ε : ℝ ↦
              ε ^ (χ - thetaRing χ χ₁ χ₂) +
                (lapEigenval (ε * |(1 : ℝ)|) / (ε ^ 2 * |(1 : ℝ)| ^ 2)) *
                  (ε ^ (2 - thetaRing χ χ₁ χ₂) * (|(1 : ℝ)| ^ 2 / 1) * D +
                    2 * g ^ 2 * ε ^ (3 + 2 * κ - 2 * thetaRing χ χ₁ χ₂) *
                      (|(1 : ℝ)| ^ 3 / 1 ^ 2) * mD))
            (𝓝[>] (0 : ℝ))
            (𝓝 (0 + 1 * (0 * (|(1 : ℝ)| ^ 2 / 1) * D +
              2 * g ^ 2 * 0 * (|(1 : ℝ)| ^ 3 / 1 ^ 2) * mD))) :=
          (tendsto_rpow_nhdsWithin_zero_kpz hχθ).add ((tendsto_lapEigenval_div_sq one_ne_zero).mul
            (((tendsto_rpow_nhdsWithin_zero_kpz h2θ).mul_const _ |>.mul_const _).add
              (((tendsto_const_nhds.mul (tendsto_rpow_nhdsWithin_zero_kpz h3θ)).mul_const _)
                |>.mul_const _)))
        simp only [zero_mul, mul_zero, add_zero] at hlim
        exact hlim.congr (fun ε ↦ (dMCTLFT4Bracket_def D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ s 1 1 ε).symm)
      exact genMesosol_bracket_ne_zero_kpz (hsol 1 one_pos 1 one_pos) hbr
  have hθ : thetaRing χ χ₁ χ₂ = χ := by
    rw [thetaRing_def]
    exact min_eq_left (by simpa [chiRing_def] using hχ_eq.le)
  have h2θ : 0 < 2 - thetaRing χ χ₁ χ₂ := by rw [hθ]; dsimp [χ]; linarith
  have h3θ : 3 + 2 * κ - 2 * thetaRing χ χ₁ χ₂ = 0 := by rw [hθ]; dsimp [χ]; ring
  have hχθ : χ - thetaRing χ χ₁ χ₂ = 0 := by rw [hθ, sub_self]
  have h12 : χ₁ < χ₂ := by
    rcases lt_trichotomy χ₁ χ₂ with hlt | heq | hgt
    · exact hlt
    · exfalso
      have hz12_ne : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr hz12.ne'
      have hmem_eq : ∀ u₂ > (0 : ℝ),
          u₂ + mTildeStar z₁ z₂ s 1 u₂ =
            2 * g ^ 2 * (1 / l₁) ^ (2 * (z₂ - 3 / 2) / (z₂ - z₁)) *
              (u₂ / l₂) ^ (2 * (3 / 2 - z₁) / (z₂ - z₁)) * mTildeStar z₁ z₂ s 1 u₂ := by
        intro u₂ hu₂
        set p := invFLTP z₁ z₂ l₁ l₂ 1 u₂
        set ω := invFLTOmega z₁ z₂ l₁ l₂ 1 u₂
        have hp : 0 < p := by dsimp [p]; rw [invFLTP_def]; positivity
        have hω : 0 < ω := by dsimp [ω]; rw [invFLTOmega_def]; positivity
        obtain ⟨hu₁, hu₂_eq⟩ := scalVarTildeU_invFLT hl₁ hl₂ one_pos hu₂ hz12_ne
        change scalVarTildeU l₁ z₁ p ω = 1 at hu₁
        change scalVarTildeU l₂ z₂ p ω = u₂ at hu₂_eq
        have hm_eq :=
          mTildeDiamond_eq_eq hχ_eq heq (z₁ := z₁) (z₂ := z₂) (s := s) (x := 1) (y := u₂)
        have hbr : Tendsto (dMCTLFT4Bracket D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ s p ω) (𝓝[>] (0 : ℝ))
            (𝓝 (1 + 2 * g ^ 2 * (|p| ^ 3 / ω ^ 2) * mTildeStar z₁ z₂ s 1 u₂)) := by
          have hfun : ∀ ε : ℝ, dMCTLFT4Bracket D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ s p ω ε =
              1 + (lapEigenval (ε * |p|) / (ε ^ 2 * |p| ^ 2)) *
                (ε ^ (2 - thetaRing χ χ₁ χ₂) * (|p| ^ 2 / ω) * D +
                  2 * g ^ 2 * (|p| ^ 3 / ω ^ 2) * mTildeStar z₁ z₂ s 1 u₂) := fun ε ↦ by
            rw [dMCTLFT4Bracket_def, hχθ, h3θ, Real.rpow_zero, mul_one, hu₁, hu₂_eq, hm_eq]
          have hlim : Tendsto (fun ε : ℝ ↦
                1 + (lapEigenval (ε * |p|) / (ε ^ 2 * |p| ^ 2)) *
                  (ε ^ (2 - thetaRing χ χ₁ χ₂) * (|p| ^ 2 / ω) * D +
                    2 * g ^ 2 * (|p| ^ 3 / ω ^ 2) * mTildeStar z₁ z₂ s 1 u₂))
              (𝓝[>] (0 : ℝ))
              (𝓝 (1 + 1 * (0 * (|p| ^ 2 / ω) * D +
                2 * g ^ 2 * (|p| ^ 3 / ω ^ 2) * mTildeStar z₁ z₂ s 1 u₂))) :=
            tendsto_const_nhds.add ((tendsto_lapEigenval_div_sq hp.ne').mul
              (((tendsto_rpow_nhdsWithin_zero_kpz h2θ).mul_const _ |>.mul_const _).add
                tendsto_const_nhds))
          simp only [zero_mul, zero_add, one_mul] at hlim
          exact hlim.congr (fun ε ↦ (hfun ε).symm)
        have ⟨_, hs⟩ := genMesosol_bracket_eq_inv_kpz (hsol p hp ω hω) hbr
        rw [sTildeDiamond_eq_eq hχ_eq heq, hu₁, hu₂_eq] at hs
        rw [satisfiesMCTInt_def] at hmct
        have hm := (hmct 1 zero_le_one u₂ hu₂.le).2
        rw [one_pow, one_mul] at hm
        rw [hm] at hs
        have hden_eq := inv_injective hs
        have hp32 := abs_p_three_halves_div_omega hl₁ hl₂ hp.ne' hω hz12_ne
        rw [hu₁, hu₂_eq] at hp32
        have hp3_sq : |p| ^ (3 : ℕ) / ω ^ 2 = (|p| ^ (3 / 2 : ℝ) / ω) ^ 2 := by
          rw [← Real.rpow_natCast |p| 3]
          exact (sq_abs_p_three_halves_div_omega p ω).symm
        rw [hp3_sq, hp32, mul_pow,
          ← Real.rpow_natCast ((1 / l₁) ^ ((z₂ - 3 / 2) / (z₂ - z₁))) 2,
          ← Real.rpow_natCast ((u₂ / l₂) ^ ((3 / 2 - z₁) / (z₂ - z₁))) 2,
          ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)] at hden_eq
        have he1 : (z₂ - 3 / 2) / (z₂ - z₁) * (2 : ℕ) = 2 * (z₂ - 3 / 2) / (z₂ - z₁) := by ring
        have he2 : (3 / 2 - z₁) / (z₂ - z₁) * (2 : ℕ) = 2 * (3 / 2 - z₁) / (z₂ - z₁) := by ring
        rw [he1, he2] at hden_eq
        linarith
      set C : ℝ := 2 * g ^ 2 * (1 / l₁) ^ (2 * (z₂ - 3 / 2) / (z₂ - z₁)) *
        (1 / l₂) ^ (2 * (3 / 2 - z₁) / (z₂ - z₁))
      have hC_pos : 0 < C := by dsimp [C]; positivity
      have hm_rew : ∀ u₂ > (0 : ℝ), u₂ + mTildeStar z₁ z₂ s 1 u₂ =
          C * u₂ ^ (2 * (3 / 2 - z₁) / (z₂ - z₁)) * mTildeStar z₁ z₂ s 1 u₂ := by
        intro u₂ hu₂
        have hu2_fac : (u₂ / l₂) ^ (2 * (3 / 2 - z₁) / (z₂ - z₁)) =
            u₂ ^ (2 * (3 / 2 - z₁) / (z₂ - z₁)) *
              (1 / l₂) ^ (2 * (3 / 2 - z₁) / (z₂ - z₁)) := by
          rw [div_eq_mul_one_div, Real.mul_rpow hu₂.le (by positivity)]
        have hme := hmem_eq u₂ hu₂
        rw [hu2_fac] at hme
        calc u₂ + mTildeStar z₁ z₂ s 1 u₂
            = 2 * g ^ 2 * (1 / l₁) ^ (2 * (z₂ - 3 / 2) / (z₂ - z₁)) *
                (u₂ ^ (2 * (3 / 2 - z₁) / (z₂ - z₁)) *
                  (1 / l₂) ^ (2 * (3 / 2 - z₁) / (z₂ - z₁))) *
                mTildeStar z₁ z₂ s 1 u₂ := hme
          _ = C * u₂ ^ (2 * (3 / 2 - z₁) / (z₂ - z₁)) * mTildeStar z₁ z₂ s 1 u₂ := by
              dsimp [C]; ring
      have hm_lim0 := tendsto_mTildeStar_zero_right hz₁ hz₂_pos one_pos hs_cont hM hb₁_bound hb₁_int
      have hm10_pos : 0 < mTildeStar z₁ z₂ s 1 0 :=
        mTildeStar_pos_of_pos hz₁ hz₂_pos one_pos le_rfl hs_init hs_nn hs_cont hM hb₁_bound hb₁_int
      have hlhs_lim : Tendsto (fun u₂ : ℝ ↦ u₂ + mTildeStar z₁ z₂ s 1 u₂)
          (𝓝[>] (0 : ℝ)) (𝓝 (mTildeStar z₁ z₂ s 1 0)) := by
        simpa only [id_eq, zero_add] using
          (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).add hm_lim0
      rcases lt_trichotomy z₁ (3 / 2) with hzlt | hzeq | hzgt
      · have hexp : 0 < 2 * (3 / 2 - z₁) / (z₂ - z₁) := div_pos (by linarith) (by linarith)
        have hrhs_lim : Tendsto (fun u₂ : ℝ ↦
              C * u₂ ^ (2 * (3 / 2 - z₁) / (z₂ - z₁)) * mTildeStar z₁ z₂ s 1 u₂)
            (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          simpa only [mul_zero, zero_mul] using
            (tendsto_const_nhds.mul (tendsto_rpow_nhdsWithin_zero_kpz hexp)).mul hm_lim0
        have hrhs_eq : Tendsto (fun u₂ : ℝ ↦ u₂ + mTildeStar z₁ z₂ s 1 u₂) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
          hrhs_lim.congr' (eventually_mem_of_tendsto_nhdsWithin tendsto_id |>.mono
            fun u₂ hu₂ ↦ (hm_rew u₂ hu₂).symm)
        exact hm10_pos.ne' (tendsto_nhds_unique hlhs_lim hrhs_eq)
      · have hexp : 2 * (3 / 2 - z₁) / (z₂ - z₁) = 0 := by rw [hzeq]; norm_num
        have hleft_bd : ∀ u₂ > (0 : ℝ), u₂ ≤ |C - 1| *
            ((M * (∫ w in Set.Ioi (0 : ℝ), b₁ w) / Real.pi) *
              (∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ) / (1 * τ) ^ (1 / z₁))) := by
          intro u₂ hu₂
          have h1 := hm_rew u₂ hu₂
          rw [hexp, Real.rpow_zero, mul_one] at h1
          have hu2_eq : u₂ = (C - 1) * mTildeStar z₁ z₂ s 1 u₂ := by linarith
          have hbd := abs_mTildeStar_le_left (z₂ := z₂) (y := u₂) hz₁ one_pos hM hb₁_bound hb₁_int
          calc u₂ = |u₂| := (abs_of_pos hu₂).symm
            _ = |(C - 1) * mTildeStar z₁ z₂ s 1 u₂| := congrArg abs hu2_eq
            _ = |C - 1| * |mTildeStar z₁ z₂ s 1 u₂| := abs_mul _ _
            _ ≤ |C - 1| * ((M * (∫ w in Set.Ioi (0 : ℝ), b₁ w) / Real.pi) *
                (∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ) / (1 * τ) ^ (1 / z₁))) :=
                mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
        set B : ℝ := |C - 1| *
          ((M * (∫ w in Set.Ioi (0 : ℝ), b₁ w) / Real.pi) *
            (∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ) / (1 * τ) ^ (1 / z₁)))
        linarith [hleft_bd (|B| + 1) (by positivity), le_abs_self B]
      · have hexp_pos : 0 < 2 * (z₁ - 3 / 2) / (z₂ - z₁) := div_pos (by linarith) (by linarith)
        have hquot : Tendsto (fun u₂ : ℝ ↦
              (u₂ + mTildeStar z₁ z₂ s 1 u₂) / (C * mTildeStar z₁ z₂ s 1 u₂))
            (𝓝[>] (0 : ℝ)) (𝓝 (mTildeStar z₁ z₂ s 1 0 / (C * mTildeStar z₁ z₂ s 1 0))) :=
          hlhs_lim.div (tendsto_const_nhds.mul hm_lim0) (by positivity)
        have hrhs_zero : Tendsto (fun u₂ : ℝ ↦ u₂ ^ (2 * (z₁ - 3 / 2) / (z₂ - z₁)))
            (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_rpow_nhdsWithin_zero_kpz hexp_pos
        have hcongr_inv : Tendsto (fun u₂ : ℝ ↦ u₂ ^ (2 * (z₁ - 3 / 2) / (z₂ - z₁)))
            (𝓝[>] (0 : ℝ))
            (𝓝 ((mTildeStar z₁ z₂ s 1 0 / (C * mTildeStar z₁ z₂ s 1 0))⁻¹)) := by
          have hpos_q : mTildeStar z₁ z₂ s 1 0 / (C * mTildeStar z₁ z₂ s 1 0) ≠ 0 := by positivity
          refine (hquot.inv₀ hpos_q).congr' (eventually_mem_of_tendsto_nhdsWithin tendsto_id |>.mono
            fun u₂ hu₂ ↦ ?_)
          have hu₂pos : 0 < u₂ := Set.mem_Ioi.mp hu₂
          have hm_pos : 0 < mTildeStar z₁ z₂ s 1 u₂ :=
            mTildeStar_pos_of_pos hz₁ hz₂_pos one_pos hu₂pos.le hs_init hs_nn hs_cont hM
              hb₁_bound hb₁_int
          have h1 := hm_rew u₂ hu₂pos
          rw [show 2 * (3 / 2 - z₁) / (z₂ - z₁) = -(2 * (z₁ - 3 / 2) / (z₂ - z₁)) by ring,
            Real.rpow_neg hu₂pos.le] at h1
          have hpow_ne : (u₂ ^ (2 * (z₁ - 3 / 2) / (z₂ - z₁)))⁻¹ ≠ 0 := by positivity
          field_simp [hm_pos.ne', hC_pos.ne', hpow_ne] at h1 ⊢
          linarith
        have h0 := tendsto_nhds_unique hrhs_zero hcongr_inv
        have hpos_inv : 0 < (mTildeStar z₁ z₂ s 1 0 / (C * mTildeStar z₁ z₂ s 1 0))⁻¹ := by
          positivity
        exact hpos_inv.ne' h0.symm
    · exfalso
      have h_eq : ∀ p > (0 : ℝ),
          2 * g ^ 2 * (p ^ 3 / (l₂ * p ^ z₂) ^ 2) * mTildeStar z₁ z₂ s 0 1 = 1 := by
        intro p hp
        set ω := l₂ * p ^ z₂
        have hω : 0 < ω := by positivity
        have hu₂ : scalVarTildeU l₂ z₂ p ω = 1 := by
          rw [scalVarTildeU_def, abs_of_pos hp]; dsimp [ω]; field_simp [hl₂.ne', hω.ne']
        have hm_eq := mTildeDiamond_eq_gt hχ_eq hgt (z₁ := z₁) (z₂ := z₂) (s := s)
          (x := scalVarTildeU l₁ z₁ p ω) (y := 1)
        have hbr : Tendsto (dMCTLFT4Bracket D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ s p ω) (𝓝[>] (0 : ℝ))
            (𝓝 (1 + 2 * g ^ 2 * (|p| ^ 3 / ω ^ 2) * mTildeStar z₁ z₂ s 0 1)) := by
          have hfun : ∀ ε : ℝ, dMCTLFT4Bracket D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ s p ω ε =
              1 + (lapEigenval (ε * |p|) / (ε ^ 2 * |p| ^ 2)) *
                (ε ^ (2 - thetaRing χ χ₁ χ₂) * (|p| ^ 2 / ω) * D +
                  2 * g ^ 2 * (|p| ^ 3 / ω ^ 2) * mTildeStar z₁ z₂ s 0 1) := fun ε ↦ by
            rw [dMCTLFT4Bracket_def, hχθ, h3θ, Real.rpow_zero, mul_one, hu₂, hm_eq]
          have hlim : Tendsto (fun ε : ℝ ↦
                1 + (lapEigenval (ε * |p|) / (ε ^ 2 * |p| ^ 2)) *
                  (ε ^ (2 - thetaRing χ χ₁ χ₂) * (|p| ^ 2 / ω) * D +
                    2 * g ^ 2 * (|p| ^ 3 / ω ^ 2) * mTildeStar z₁ z₂ s 0 1))
              (𝓝[>] (0 : ℝ))
              (𝓝 (1 + 1 * (0 * (|p| ^ 2 / ω) * D +
                2 * g ^ 2 * (|p| ^ 3 / ω ^ 2) * mTildeStar z₁ z₂ s 0 1))) :=
            tendsto_const_nhds.add ((tendsto_lapEigenval_div_sq hp.ne').mul
              (((tendsto_rpow_nhdsWithin_zero_kpz h2θ).mul_const _ |>.mul_const _).add
                tendsto_const_nhds))
          simp only [zero_mul, zero_add, one_mul] at hlim
          exact hlim.congr (fun ε ↦ (hfun ε).symm)
        have ⟨_, hs⟩ := genMesosol_bracket_eq_inv_kpz (hsol p hp ω hω) hbr
        rw [sTildeDiamond_eq_gt hχ_eq hgt, hu₂] at hs
        rw [satisfiesMCTInt_def] at hmct
        have hm := (hmct 0 le_rfl 1 zero_le_one).2
        simp only [zero_pow (by norm_num : 2 ≠ 0), zero_mul, add_zero] at hm
        rw [hm] at hs
        have hden := inv_injective hs
        rw [abs_of_pos hp] at hden
        linarith
      have hm01 : 0 < mTildeStar z₁ z₂ s 0 1 :=
        mTildeStar_pos_of_pos_right hz₁_pos hz₂ one_pos hs_init hs_nn hs_cont hM
          hb₂_bound hb₂_int
      have hp_pow : ∀ p > (0 : ℝ),
          (2 * g ^ 2 * mTildeStar z₁ z₂ s 0 1 / l₂ ^ 2) * p ^ (3 : ℝ) = 1 * p ^ (2 * z₂) := by
        intro p hp
        have h := h_eq p hp
        rw [mul_pow, ← Real.rpow_natCast p 3, ← Real.rpow_natCast (p ^ z₂) 2,
          ← Real.rpow_mul hp.le, Nat.cast_ofNat, Nat.cast_ofNat, mul_comm z₂ 2] at h
        have hne : l₂ ^ 2 * p ^ (2 * z₂) ≠ 0 := by positivity
        field_simp [hne] at h ⊢
        linarith
      have ⟨_, hz2_eq⟩ := eq_params_of_rpow_eq_kpz (by positivity) hp_pow
      have hz2_val : z₂ = 3 / 2 := by linarith
      set Iτ : ℝ := ∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ) / τ ^ (1 / (3 / 2 : ℝ))
      have hu_eq : ∀ u₂ > (0 : ℝ), u₂ * mTildeStar z₁ (3 / 2) s 0 u₂ = l₂ ^ 2 / (2 * g ^ 2) := by
        intro u₂ hu₂
        set ω := l₂ / u₂
        have hω : 0 < ω := by positivity
        have hu₂_val : scalVarTildeU l₂ z₂ 1 ω = u₂ := by
          rw [scalVarTildeU_def, abs_one, Real.one_rpow, mul_one]; dsimp [ω]; field_simp [hu₂.ne']
        have hm_eq := mTildeDiamond_eq_gt hχ_eq hgt (z₁ := z₁) (z₂ := z₂) (s := s)
          (x := scalVarTildeU l₁ z₁ 1 ω) (y := u₂)
        have hbr : Tendsto (dMCTLFT4Bracket D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ s 1 ω) (𝓝[>] (0 : ℝ))
            (𝓝 (1 + 2 * g ^ 2 * (1 / ω ^ 2) * mTildeStar z₁ z₂ s 0 u₂)) := by
          have hfun : ∀ ε : ℝ, dMCTLFT4Bracket D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ s 1 ω ε =
              1 + (lapEigenval (ε * |(1 : ℝ)|) / (ε ^ 2 * |(1 : ℝ)| ^ 2)) *
                (ε ^ (2 - thetaRing χ χ₁ χ₂) * (|(1 : ℝ)| ^ 2 / ω) * D +
                  2 * g ^ 2 * (1 / ω ^ 2) * mTildeStar z₁ z₂ s 0 u₂) := fun ε ↦ by
            rw [dMCTLFT4Bracket_def, hχθ, h3θ, Real.rpow_zero, mul_one, hu₂_val, hm_eq]
            norm_num
          have hlim : Tendsto (fun ε : ℝ ↦
                1 + (lapEigenval (ε * |(1 : ℝ)|) / (ε ^ 2 * |(1 : ℝ)| ^ 2)) *
                  (ε ^ (2 - thetaRing χ χ₁ χ₂) * (|(1 : ℝ)| ^ 2 / ω) * D +
                    2 * g ^ 2 * (1 / ω ^ 2) * mTildeStar z₁ z₂ s 0 u₂))
              (𝓝[>] (0 : ℝ))
              (𝓝 (1 + 1 * (0 * (|(1 : ℝ)| ^ 2 / ω) * D +
                2 * g ^ 2 * (1 / ω ^ 2) * mTildeStar z₁ z₂ s 0 u₂))) :=
            tendsto_const_nhds.add ((tendsto_lapEigenval_div_sq one_ne_zero).mul
              (((tendsto_rpow_nhdsWithin_zero_kpz h2θ).mul_const _ |>.mul_const _).add
                tendsto_const_nhds))
          simp only [zero_mul, zero_add, one_mul] at hlim
          exact hlim.congr (fun ε ↦ (hfun ε).symm)
        have ⟨_, hs⟩ := genMesosol_bracket_eq_inv_kpz (hsol 1 one_pos ω hω) hbr
        rw [sTildeDiamond_eq_gt hχ_eq hgt, hu₂_val] at hs
        rw [satisfiesMCTInt_def] at hmct
        have hm := (hmct 0 le_rfl u₂ hu₂.le).2
        simp only [zero_pow (by norm_num : 2 ≠ 0), zero_mul, add_zero] at hm
        rw [hm] at hs
        have hden := inv_injective hs
        have h1 : (1 / ω ^ 2) = u₂ ^ 2 / l₂ ^ 2 := by
          dsimp [ω]; field_simp [hl₂.ne', hu₂.ne']
        rw [h1] at hden
        have h_eq' : 2 * g ^ 2 * (u₂ ^ 2 / l₂ ^ 2) * mTildeStar z₁ z₂ s 0 u₂ = u₂ := by linarith
        rw [hz2_val] at h_eq'
        field_simp [hg, hl₂.ne', hu₂.ne'] at h_eq' ⊢
        linarith
      have hbd_lim : Tendsto (fun u₂ : ℝ ↦ u₂ * mTildeStar z₁ (3 / 2) s 0 u₂)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hbd : ∀ᶠ u₂ in 𝓝[>] (0 : ℝ),
            ‖u₂ * mTildeStar z₁ (3 / 2) s 0 u₂‖ ≤
              ((M * (∫ w in Set.Ioi (0 : ℝ), b₂ w) / Real.pi) * Iτ) * u₂ ^ (1 / 3 : ℝ) := by
          filter_upwards [eventually_mem_of_tendsto_nhdsWithin tendsto_id] with u₂ hu₂
          have hu₂pos : 0 < u₂ := Set.mem_Ioi.mp hu₂
          have hm := abs_mTildeStar_le_right (z₁ := z₁) (x := 0) (by norm_num : (1 : ℝ) < 3 / 2)
            hu₂pos hM hb₂_bound hb₂_int
          have hrew : (∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ) / (u₂ * τ) ^ (1 / (3 / 2 : ℝ))) =
              u₂ ^ (-(2 / 3 : ℝ)) * Iτ := by
            dsimp [Iτ]
            rw [← MeasureTheory.integral_const_mul]
            refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ ?_
            have hτpos : 0 < τ := Set.mem_Ioi.mp hτ
            rw [Real.mul_rpow hu₂pos.le hτpos.le,
              show (1 / (3 / 2 : ℝ)) = 2 / 3 by norm_num, Real.rpow_neg hu₂pos.le]
            ring
          have hpow13 : u₂ * u₂ ^ (-(2 / 3 : ℝ)) = u₂ ^ (1 / 3 : ℝ) := by
            calc u₂ * u₂ ^ (-(2 / 3 : ℝ))
                = u₂ ^ (1 : ℝ) * u₂ ^ (-(2 / 3 : ℝ)) := by rw [Real.rpow_one]
              _ = u₂ ^ (1 / 3 : ℝ) := by rw [← Real.rpow_add hu₂pos]; norm_num
          rw [hrew] at hm
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos hu₂pos]
          calc u₂ * |mTildeStar z₁ (3 / 2) s 0 u₂|
              ≤ u₂ * ((M * (∫ w in Set.Ioi (0 : ℝ), b₂ w) / Real.pi) *
                  (u₂ ^ (-(2 / 3 : ℝ)) * Iτ)) := mul_le_mul_of_nonneg_left hm hu₂pos.le
            _ = ((M * (∫ w in Set.Ioi (0 : ℝ), b₂ w) / Real.pi) * Iτ) *
                  (u₂ * u₂ ^ (-(2 / 3 : ℝ))) := by ring
            _ = ((M * (∫ w in Set.Ioi (0 : ℝ), b₂ w) / Real.pi) * Iτ) * u₂ ^ (1 / 3 : ℝ) := by
                rw [hpow13]
        have hupper : Tendsto (fun u₂ : ℝ ↦
              ((M * (∫ w in Set.Ioi (0 : ℝ), b₂ w) / Real.pi) * Iτ) * u₂ ^ (1 / 3 : ℝ))
            (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          simpa only [mul_zero] using
            tendsto_const_nhds.mul (tendsto_rpow_nhdsWithin_zero_kpz (by norm_num))
        exact tendsto_zero_iff_norm_tendsto_zero.mpr
          (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
            (Eventually.of_forall fun _ ↦ norm_nonneg _) hbd)
      have hconst_lim : Tendsto (fun u₂ : ℝ ↦ u₂ * mTildeStar z₁ (3 / 2) s 0 u₂)
          (𝓝[>] (0 : ℝ)) (𝓝 (l₂ ^ 2 / (2 * g ^ 2))) :=
        tendsto_const_nhds.congr' (eventually_mem_of_tendsto_nhdsWithin tendsto_id |>.mono
          fun u₂ hu₂ ↦ (hu_eq u₂ hu₂).symm)
      have hpos_rhs : 0 < l₂ ^ 2 / (2 * g ^ 2) := by positivity
      exact hpos_rhs.ne' (tendsto_nhds_unique hconst_lim hbd_lim)
  have hχ₁_eq : χ₁ = χ := by
    have hmin : chiRing χ₁ χ₂ = χ₁ := by rw [chiRing_def]; exact min_eq_left h12.le
    exact hmin.symm.trans hχ_eq.symm
  have hsq_eq : ∀ p > (0 : ℝ), l₁ ^ 2 * p ^ (2 * z₁) = (2 * g ^ 2) * p ^ (3 : ℝ) := by
    intro p hp
    set u₁ := scalVarTildeU l₁ z₁ p 1
    have hu₁_pos : 0 < u₁ := by dsimp [u₁]; rw [scalVarTildeU_def]; positivity
    have hm_pos : 0 < mTildeStar z₁ z₂ s u₁ 0 :=
      mTildeStar_pos_of_pos hz₁ hz₂_pos hu₁_pos le_rfl hs_init hs_nn hs_cont hM hb₁_bound hb₁_int
    have hm_eq := mTildeDiamond_eq_lt hχ_eq h12 (z₁ := z₁) (z₂ := z₂) (s := s)
      (x := u₁) (y := scalVarTildeU l₂ z₂ p 1)
    have hbr : Tendsto (dMCTLFT4Bracket D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ s p 1) (𝓝[>] (0 : ℝ))
        (𝓝 (1 + 2 * g ^ 2 * |p| ^ 3 * mTildeStar z₁ z₂ s u₁ 0)) := by
      have hfun : ∀ ε : ℝ, dMCTLFT4Bracket D g κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ s p 1 ε =
          1 + (lapEigenval (ε * |p|) / (ε ^ 2 * |p| ^ 2)) *
            (ε ^ (2 - thetaRing χ χ₁ χ₂) * |p| ^ 2 * D +
              2 * g ^ 2 * |p| ^ 3 * mTildeStar z₁ z₂ s u₁ 0) := fun ε ↦ by
        rw [dMCTLFT4Bracket_def, hχθ, h3θ, Real.rpow_zero, mul_one, hm_eq, one_pow, div_one,
          div_one]
      have hlim : Tendsto (fun ε : ℝ ↦
            1 + (lapEigenval (ε * |p|) / (ε ^ 2 * |p| ^ 2)) *
              (ε ^ (2 - thetaRing χ χ₁ χ₂) * |p| ^ 2 * D +
                2 * g ^ 2 * |p| ^ 3 * mTildeStar z₁ z₂ s u₁ 0))
          (𝓝[>] (0 : ℝ))
          (𝓝 (1 + 1 * (0 * |p| ^ 2 * D +
            2 * g ^ 2 * |p| ^ 3 * mTildeStar z₁ z₂ s u₁ 0))) :=
        tendsto_const_nhds.add ((tendsto_lapEigenval_div_sq hp.ne').mul
          (((tendsto_rpow_nhdsWithin_zero_kpz h2θ).mul_const _ |>.mul_const _).add
            tendsto_const_nhds))
      simp only [zero_mul, zero_add, one_mul] at hlim
      exact hlim.congr (fun ε ↦ (hfun ε).symm)
    have ⟨_, hs⟩ := genMesosol_bracket_eq_inv_kpz (hsol p hp 1 one_pos) hbr
    rw [sTildeDiamond_eq_lt hχ_eq h12] at hs
    rw [satisfiesMCTInt_def] at hmct
    have hm := (hmct u₁ hu₁_pos.le 0 le_rfl).2
    rw [add_zero] at hm
    rw [hm] at hs
    have hden := inv_injective hs
    have hu₁_sq : u₁ ^ 2 = 2 * g ^ 2 * |p| ^ 3 := by
      have hsub : u₁ ^ 2 * mTildeStar z₁ z₂ s u₁ 0 =
          2 * g ^ 2 * |p| ^ 3 * mTildeStar z₁ z₂ s u₁ 0 := by linarith
      exact mul_right_cancel₀ hm_pos.ne' hsub
    dsimp [u₁] at hu₁_sq
    rw [scalVarTildeU_def, div_one, abs_of_pos hp, mul_pow,
      ← Real.rpow_natCast (p ^ z₁) 2, ← Real.rpow_mul hp.le, Nat.cast_ofNat, mul_comm z₁ 2,
      ← Real.rpow_natCast p 3, Nat.cast_ofNat] at hu₁_sq
    simpa only [mul_assoc] using hu₁_sq
  have ⟨hl1_sq, hz1_2⟩ := eq_params_of_rpow_eq_kpz (by positivity) hsq_eq
  have hz1_val : z₁ = 3 / 2 := by linarith
  have hl1_val : l₁ = Real.sqrt 2 * |g| := by
    have hsq : l₁ ^ 2 = (Real.sqrt 2 * |g|) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt two_pos.le, sq_abs]
      exact hl1_sq
    exact (sq_eq_sq₀ hl₁.le (by positivity)).mp hsq
  exact ⟨hχ₁_eq, h12, hz1_val, hl1_val⟩

end SharpRepairKPZ

end Papers.arxiv_2306_14825

end

end
