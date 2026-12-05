module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dirk Hennig, Nikos I. Karachalios, Jesús
   Cuevas-Maraver, "Dissipative localised structures for the complex Discrete Ginzburg-Landau
   equation", arXiv:2303.02383 (v1), https://arxiv.org/abs/2303.02383v1, DOI:
   https://doi.org/10.1007/s00332-023-09904-2. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_02383.Closeness

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Counterexamples to Focusing and Defocusing AL Bounds (`Proposition thlocDNLSAL`)

Compiling counterexamples for the focusing (`\eqref{ALbound2}`) and defocusing
(`\eqref{ged}`, `\eqref{ALbound3}`) Ablowitz–Ladik `ℓ²(ℤ, ℂ)` bounds in `arXiv:2303.02383v1`
(`Proposition \ref{thlocDNLSAL}`):

1. `errata_ALbound2_disproof`: for every focusing parameter `κ < 0` and every `C > 0`, a rescaled
   3-site cubic-AL blow-up profile yields a global AL solution satisfying `C * ‖ψ₀‖^2 < ‖ψ t‖^2`.
2. `errata_ged_positivity_disproof`: for `0 < κ < 1`, literal `‖ψ₀‖_∞ < 1/κ` permits negative
   modified-power arguments `1 - κ * ‖ψ₀ n‖^2 < 0`.
3. `errata_ALbound3_disproof`: for every defocusing parameter `κ > 0` and every `C > 0`, even
   under strict positivity `∀ n, 0 < 1 - κ * ‖ψ₀ n‖^2` (and `‖ψ₀‖^2 < 1/κ`), a single-site
   near-critical initial state produces a global AL solution satisfying `C * ‖ψ₀‖^2 < ‖ψ t‖^2`.
-/

noncomputable section

open Complex Filter Metric Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace lp NNReal

namespace Papers.arxiv_2303_02383

public section

/-! ## 1. Focusing AL Bound `\eqref{ALbound2}` (L175–178) -/

private def alUnitBasis (n : ℤ) : ℓ²(ℤ, ℂ) := lp.single 2 n (1 : ℂ)

private lemma alUnitBasis_apply (n m : ℤ) :
    alUnitBasis n m = if m = n then 1 else 0 := by
  rw [alUnitBasis, lp.single_apply, Pi.single_apply]

private def alBlowupC0 (σ τ : ℝ) : ℂ := ((σ : ℂ) * I) * ((((1 - τ) ^ 2)⁻¹ : ℝ) : ℂ)

private def alBlowupC1 (τ : ℝ) : ℂ := ((1 - τ : ℝ) : ℂ)

private def alBlowupProfile (σ τ : ℝ) : ℓ²(ℤ, ℂ) :=
  alBlowupC0 σ τ • alUnitBasis 0 + alBlowupC1 τ • alUnitBasis 1 +
    alBlowupC1 τ • alUnitBasis (-1)

private lemma alBlowupProfile_apply (σ τ : ℝ) (n : ℤ) :
    alBlowupProfile σ τ n =
      if n = 0 then alBlowupC0 σ τ
      else if n = 1 then alBlowupC1 τ
      else if n = -1 then alBlowupC1 τ
      else 0 := by
  simp only [alBlowupProfile, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, alUnitBasis_apply]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rcases eq_or_ne n 1 with rfl | hn1
    · simp
    · rcases eq_or_ne n (-1) with rfl | hn_1
      · simp
      · simp [hn0, hn1, hn_1]

private lemma norm_sq_alBlowupC0 {σ τ : ℝ} (hσ2 : σ ^ 2 = 1) :
    ‖alBlowupC0 σ τ‖ ^ 2 = ((1 - τ) ^ 2)⁻¹ ^ 2 := by
  dsimp only [alBlowupC0]
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I, mul_one,
    Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), mul_pow, sq_abs, hσ2, one_mul]

private lemma norm_sq_alBlowupC1 {τ : ℝ} (hτ : τ < 1) :
    ‖alBlowupC1 τ‖ ^ 2 = (1 - τ) ^ 2 := by
  dsimp only [alBlowupC1]
  rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]

private lemma norm_sq_alBlowupProfile {σ τ : ℝ} (hσ2 : σ ^ 2 = 1) (hτ : τ < 1) :
    ‖alBlowupProfile σ τ‖ ^ 2 = ((1 - τ) ^ 2)⁻¹ ^ 2 + 2 * (1 - τ) ^ 2 := by
  have h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have h := lp.norm_rpow_eq_tsum h2 (alBlowupProfile σ τ)
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat] at h
  rw [h]
  have hsupp : ∀ n : ℤ, n ∉ ({-1, 0, 1} : Finset ℤ) → ‖alBlowupProfile σ τ n‖ ^ 2 = 0 := by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp [alBlowupProfile_apply, hn.1, hn.2.1, hn.2.2]
  rw [tsum_eq_sum hsupp, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp [alBlowupProfile_apply, norm_sq_alBlowupC0 hσ2, norm_sq_alBlowupC1 hτ]
  ring

private lemma norm_alBlowupProfile_le {σ τ τs : ℝ} (hσ2 : σ ^ 2 = 1) (hτ0 : 0 ≤ τ)
    (hτs : τ ≤ τs) (hτs_lt : τs < 1) :
    ‖alBlowupProfile σ τ‖ ≤ ((1 - τs) ^ 2)⁻¹ + 2 := by
  have h1 : 0 < 1 - τs := sub_pos.mpr hτs_lt
  have h2 : 1 - τs ≤ 1 - τ := by linarith
  have hinv : ((1 - τ) ^ 2)⁻¹ ≤ ((1 - τs) ^ 2)⁻¹ :=
    inv_anti₀ (sq_pos_of_pos h1) (pow_le_pow_left₀ h1.le h2 2)
  have hsq : ‖alBlowupProfile σ τ‖ ^ 2 ≤ (((1 - τs) ^ 2)⁻¹ + 2) ^ 2 := by
    rw [norm_sq_alBlowupProfile hσ2 (hτs.trans_lt hτs_lt)]
    have h4 : (1 - τ) ^ 2 ≤ 1 := by nlinarith
    have h5 : ((1 - τ) ^ 2)⁻¹ ^ 2 ≤ ((1 - τs) ^ 2)⁻¹ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hinv 2
    nlinarith [show (0 : ℝ) ≤ ((1 - τs) ^ 2)⁻¹ by positivity]
  exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (by positivity))

private lemma alBlowupProfile_hasDerivAt {σ τ : ℝ} (hσ2 : σ ^ 2 = 1) (hτ : τ < 1) :
    HasDerivAt (alBlowupProfile σ) ((σ : ℂ) • (I • alNonlin (alBlowupProfile σ τ))) τ := by
  have h1m : 1 - τ ≠ 0 := sub_ne_zero.mpr hτ.ne'
  have hd_sub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1 : ℝ) τ := by
    simpa using (hasDerivAt_const τ (1 : ℝ)).fun_sub (hasDerivAt_id' τ)
  have hd_inv : HasDerivAt (fun t : ℝ ↦ ((1 - t) ^ 2)⁻¹)
      (-(2 * (1 - τ) ^ 1 * (-1)) / ((1 - τ) ^ 2) ^ 2) τ :=
    (hd_sub.pow 2).inv (pow_ne_zero 2 h1m)
  have hd_c0 : HasDerivAt (alBlowupC0 σ)
      (((σ : ℂ) * I) * ((-(2 * (1 - τ) ^ 1 * (-1)) / ((1 - τ) ^ 2) ^ 2 : ℝ) : ℂ)) τ :=
    hd_inv.ofReal_comp.const_mul ((σ : ℂ) * I)
  have hd_c1 : HasDerivAt alBlowupC1 ((-1 : ℝ) : ℂ) τ := hd_sub.ofReal_comp
  refine (((hd_c0.smul_const (alUnitBasis 0)).fun_add
    (hd_c1.smul_const (alUnitBasis 1))).fun_add
      (hd_c1.smul_const (alUnitBasis (-1)))).congr_deriv ?_
  ext n
  simp only [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    alNonlin_apply, alUnitBasis_apply, alBlowupProfile_apply]
  have hσc : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ2
  have h1mc : (1 - (τ : ℂ)) ≠ 0 := by exact_mod_cast h1m
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [norm_sq_alBlowupC0 hσ2, alBlowupC1]; field_simp [h1m]; ring
  · rcases (show n = 1 ∨ n = -1 ∨ (n ≠ 1 ∧ n ≠ -1) by omega) with rfl | rfl | ⟨hn1, hn_1⟩
    · simp only [show (1 : ℤ) ≠ 0 by decide, ↓reduceIte, mul_zero, mul_one, zero_add,
        show (1 : ℤ) + 1 = 2 by rfl, show (1 : ℤ) - 1 = 0 by rfl,
        show (2 : ℤ) ≠ 0 by decide, show (2 : ℤ) ≠ 1 by decide, show (2 : ℤ) ≠ -1 by decide,
        norm_sq_alBlowupC1 hτ, alBlowupC0]
      push_cast; field_simp [h1mc]; ring_nf; rw [Complex.I_sq, hσc]; ring
    · simp only [show (-1 : ℤ) ≠ 0 by decide, show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte,
        mul_zero, mul_one, zero_add, show (-1 : ℤ) + 1 = 0 by rfl,
        show (-1 : ℤ) - 1 = -2 by rfl, show (-2 : ℤ) ≠ 0 by decide,
        show (-2 : ℤ) ≠ 1 by decide, show (-2 : ℤ) ≠ -1 by decide,
        norm_sq_alBlowupC1 hτ, alBlowupC0]
      push_cast; field_simp [h1mc]; ring_nf; rw [Complex.I_sq, hσc]; ring
    · simp [hn0, hn1, hn_1]

private lemma alField_smul_real (κ : ℝ) {B : ℝ} (hB : 0 ≤ B) (u : ℓ²(ℤ, ℂ)) :
    alField κ (B • u) =
      B • (I • discreteLaplacian u) - (B ^ 3 : ℝ) • ((I * (κ : ℂ)) • alNonlin u) := by
  ext n
  simp only [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, alField_apply,
    discreteLaplacian_apply, alNonlin_apply, Complex.real_smul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hB]
  push_cast; ring

private lemma al_rescaled_diff_cont_and_zero {κ σ B τs T_u : ℝ} (hσ2 : σ ^ 2 = 1)
    (hκ_ne : κ ≠ 0) (hB : 0 < B) (hτs_lt : τs < 1) (hTu_le : T_u ≤ τs)
    {ψ : ℝ → ℓ²(ℤ, ℂ)}
    (hψ : ODE.IsLocalForwardODESol (alField κ) Set.univ
      (B • alBlowupProfile σ 0) (T_u / (|κ| * B ^ 2)) ψ) :
    let lam := |κ| * B ^ 2
    let Δ := fun τ ↦ B⁻¹ • ψ (τ / lam) - alBlowupProfile σ τ
    ContinuousOn Δ (Icc 0 T_u) ∧ Δ 0 = 0 := by
  intro lam Δ
  have hlam : 0 < lam := mul_pos (abs_pos.mpr hκ_ne) (sq_pos_of_pos hB)
  refine ⟨?_, ?_⟩
  · have hmaps : MapsTo (fun τ : ℝ ↦ τ / lam) (Icc 0 T_u) (Icc 0 (T_u / lam)) :=
      fun τ hτ ↦ ⟨div_nonneg hτ.1 hlam.le, div_le_div_of_nonneg_right hτ.2 hlam.le⟩
    have hu := (hψ.continuousOn.comp (continuous_id.div_const lam).continuousOn hmaps).const_smul
      B⁻¹
    have hU : ContinuousOn (alBlowupProfile σ) (Icc 0 T_u) := fun τ hτ ↦
      (alBlowupProfile_hasDerivAt hσ2
        ((hτ.2.trans hTu_le).trans_lt hτs_lt)).continuousAt.continuousWithinAt
    exact hu.sub hU
  · dsimp only [Δ]
    rw [zero_div, hψ.apply_zero, smul_smul, inv_mul_cancel₀ hB.ne', one_smul, sub_self]

private lemma al_rescaled_diff_bound {κ σ B τs T_u : ℝ} (hσ2 : σ ^ 2 = 1)
    (hκ_eq : κ = -(σ * |κ|)) (hκ_ne : κ ≠ 0) (hB : 0 < B) (hτs_lt : τs < 1)
    (hTu0 : 0 ≤ T_u) (hTu_le : T_u ≤ τs)
    {ψ : ℝ → ℓ²(ℤ, ℂ)}
    (hψ : ODE.IsLocalForwardODESol (alField κ) Set.univ
      (B • alBlowupProfile σ 0) (T_u / (|κ| * B ^ 2)) ψ)
    (hboot : ∀ τ ∈ Icc 0 T_u, ‖B⁻¹ • ψ (τ / (|κ| * B ^ 2)) - alBlowupProfile σ τ‖ ≤ 1) :
    let lam := |κ| * B ^ 2
    let R_buf := ((1 - τs) ^ 2)⁻¹ + 3
    ∀ τ ∈ Icc 0 T_u,
      ‖B⁻¹ • ψ (τ / lam) - alBlowupProfile σ τ‖ ≤
        (4 * R_buf * τs * Real.exp (6 * R_buf ^ 2 * τs)) / lam := by
  intro lam R_buf
  have hlam : 0 < lam := mul_pos (abs_pos.mpr hκ_ne) (sq_pos_of_pos hB)
  let u : ℝ → ℓ²(ℤ, ℂ) := fun τ ↦ B⁻¹ • ψ (τ / lam)
  let Δ : ℝ → ℓ²(ℤ, ℂ) := fun τ ↦ u τ - alBlowupProfile σ τ
  let Δ' : ℝ → ℓ²(ℤ, ℂ) := fun τ ↦
    lam⁻¹ • (I • discreteLaplacian (u τ)) +
      (σ : ℂ) • (I • (alNonlin (u τ) - alNonlin (alBlowupProfile σ τ)))
  obtain ⟨hΔ_cont, hΔ0⟩ := al_rescaled_diff_cont_and_zero hσ2 hκ_ne hB hτs_lt hTu_le hψ
  change ContinuousOn Δ (Icc 0 T_u) at hΔ_cont; change Δ 0 = 0 at hΔ0
  have hΔ_deriv : ∀ τ ∈ Ico 0 T_u, HasDerivWithinAt Δ (Δ' τ) (Ici τ) τ := fun τ hτ ↦ by
    have ht_mem : τ / lam ∈ Ico 0 (T_u / lam) :=
      ⟨div_nonneg hτ.1 hlam.le, div_lt_div_of_pos_right hτ.2 hlam⟩
    have hdiv : HasDerivWithinAt (fun s : ℝ ↦ s / lam) lam⁻¹ (Ici τ) τ := by
      simpa only [div_eq_mul_inv, one_mul] using
        ((hasDerivAt_id' τ).div_const lam).hasDerivWithinAt
    have hmaps : MapsTo (fun s : ℝ ↦ s / lam) (Ici τ) (Ici (τ / lam)) :=
      fun s hs ↦ div_le_div_of_nonneg_right hs hlam.le
    have hdu : HasDerivWithinAt u (lam⁻¹ • (B⁻¹ • alField κ (ψ (τ / lam)))) (Ici τ) τ := by
      refine (((hψ.hasDerivWithinAt_Ici ht_mem).scomp τ hdiv hmaps).const_smul B⁻¹).congr_deriv ?_
      change B⁻¹ • (lam⁻¹ • alField κ (ψ (τ / lam))) = lam⁻¹ • (B⁻¹ • alField κ (ψ (τ / lam)))
      rw [smul_comm]
    have hBu : ψ (τ / lam) = B • u τ := by
      dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hB.ne', one_smul]
    have hdu_eq : lam⁻¹ • (B⁻¹ • alField κ (ψ (τ / lam))) =
        lam⁻¹ • (I • discreteLaplacian (u τ)) + (σ : ℂ) • (I • alNonlin (u τ)) := by
      rw [hBu, alField_smul_real κ hB.le, smul_sub, smul_sub, smul_smul, smul_smul,
        smul_smul, smul_smul]
      have hcoef1 : lam⁻¹ * B⁻¹ * B = lam⁻¹ := by field_simp [hB.ne']
      have hcoef2_real : -(lam⁻¹ * B⁻¹ * B ^ 3) * κ = σ := by
        have hκ_abs : |κ| ≠ 0 := (abs_pos.mpr hκ_ne).ne'
        dsimp only [lam]; nth_rw 2 [hκ_eq]; field_simp [hB.ne', hκ_abs]
      rw [hcoef1, sub_eq_add_neg, ← neg_smul]; congr 1; ext n
      simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
      calc ((-(lam⁻¹ * B⁻¹ * B ^ 3) : ℝ) : ℂ) * ((I * (κ : ℂ)) * alNonlin (u τ) n)
        _ = ((-(lam⁻¹ * B⁻¹ * B ^ 3) * κ : ℝ) : ℂ) * (I * alNonlin (u τ) n) := by
            push_cast; ring
        _ = (σ : ℂ) * (I * alNonlin (u τ) n) := by rw [hcoef2_real]
    rw [hdu_eq] at hdu
    have hdU := (alBlowupProfile_hasDerivAt hσ2
      ((hτ.2.le.trans hTu_le).trans_lt hτs_lt)).hasDerivWithinAt (s := Ici τ)
    refine (hdu.fun_sub hdU).congr_deriv ?_
    dsimp only [Δ']; rw [add_sub_assoc, ← smul_sub, ← smul_sub]
  have hinner : ∀ τ ∈ Ico 0 T_u,
      (⟪Δ τ, Δ' τ⟫_ℂ).re ≤ (4 * R_buf / lam) * ‖Δ τ‖ + (6 * R_buf ^ 2) * ‖Δ τ‖ ^ 2 := by
    intro τ hτ
    have hU_le : ‖alBlowupProfile σ τ‖ ≤ R_buf :=
      (norm_alBlowupProfile_le hσ2 hτ.1 (hτ.2.le.trans hTu_le) hτs_lt).trans
        (by dsimp only [R_buf]; linarith)
    have hu_le : ‖u τ‖ ≤ R_buf := by
      have htri := norm_le_norm_sub_add (u τ) (alBlowupProfile σ τ)
      have h1 := hboot τ (Ico_subset_Icc_self hτ)
      have h2 := norm_alBlowupProfile_le hσ2 hτ.1 (hτ.2.le.trans hTu_le) hτs_lt
      dsimp only [R_buf]; linarith
    have hd'_le : ‖Δ' τ‖ ≤ 4 * R_buf / lam + 6 * R_buf ^ 2 * ‖Δ τ‖ := by
      dsimp only [Δ']; refine (norm_add_le _ _).trans ?_
      have hterm1 : ‖lam⁻¹ • (I • discreteLaplacian (u τ))‖ ≤ 4 * R_buf / lam := by
        rw [norm_smul, norm_smul, Complex.norm_I, one_mul,
          Real.norm_of_nonneg (inv_nonneg.mpr hlam.le), inv_mul_eq_div]
        exact div_le_div_of_nonneg_right ((norm_discreteLaplacian_le _).trans (by gcongr)) hlam.le
      have hterm2 :
          ‖(σ : ℂ) • (I • (alNonlin (u τ) - alNonlin (alBlowupProfile σ τ)))‖ ≤
            6 * R_buf ^ 2 * ‖Δ τ‖ := by
        rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_I, one_mul, Real.norm_eq_abs]
        have habs : |σ| = 1 := by
          have : |σ| ^ 2 = 1 ^ 2 := by rw [sq_abs, hσ2, one_pow]
          nlinarith [abs_nonneg σ]
        rw [habs, one_mul]
        refine (norm_alNonlin_sub_le (u τ) (alBlowupProfile σ τ)).trans ?_
        have hpoly : 2 * (‖u τ‖ ^ 2 + ‖u τ‖ * ‖alBlowupProfile σ τ‖ +
            ‖alBlowupProfile σ τ‖ ^ 2) ≤ 6 * R_buf ^ 2 := by
          have : ‖u τ‖ ^ 2 + ‖u τ‖ * ‖alBlowupProfile σ τ‖ + ‖alBlowupProfile σ τ‖ ^ 2 ≤
              R_buf ^ 2 + R_buf * R_buf + R_buf ^ 2 := by gcongr
          linarith
        exact mul_le_mul_of_nonneg_right hpoly (norm_nonneg _)
      linarith
    calc (⟪Δ τ, Δ' τ⟫_ℂ).re
      _ ≤ ‖⟪Δ τ, Δ' τ⟫_ℂ‖ := (Complex.abs_re_le_norm _).trans' (le_abs_self _)
      _ ≤ ‖Δ τ‖ * ‖Δ' τ‖ := norm_inner_le_norm _ _
      _ ≤ ‖Δ τ‖ * (4 * R_buf / lam + 6 * R_buf ^ 2 * ‖Δ τ‖) :=
          mul_le_mul_of_nonneg_left hd'_le (norm_nonneg _)
      _ = (4 * R_buf / lam) * ‖Δ τ‖ + (6 * R_buf ^ 2) * ‖Δ τ‖ ^ 2 := by ring
  have hR0 : 0 ≤ R_buf := by have : 0 < 1 - τs := sub_pos.mpr hτs_lt; dsimp only [R_buf]; positivity
  have hgron := norm_le_gronwallBound_of_inner_deriv_le hTu0
    (by positivity) (by positivity) hΔ_cont hΔ_deriv hinner
  intro τ hτ
  have hτs0 : 0 ≤ τs := hτ.1.trans (hτ.2.trans hTu_le)
  calc ‖B⁻¹ • ψ (τ / lam) - alBlowupProfile σ τ‖
    _ ≤ gronwallBound ‖Δ 0‖ (6 * R_buf ^ 2) (4 * R_buf / lam) τ := hgron τ hτ
    _ ≤ (‖Δ 0‖ + (4 * R_buf / lam) * τ) * Real.exp (6 * R_buf ^ 2 * τ) :=
        gronwallBound_le_add_mul_exp (by positivity) (by positivity)
    _ ≤ (0 + (4 * R_buf / lam) * τs) * Real.exp (6 * R_buf ^ 2 * τs) := by
        rw [hΔ0, norm_zero]; gcongr <;> exact hτ.2.trans hTu_le
    _ = (4 * R_buf * τs * Real.exp (6 * R_buf ^ 2 * τs)) / lam := by ring

private lemma al_rescaled_bootstrap {κ σ B τs T_u : ℝ} (hσ2 : σ ^ 2 = 1)
    (hκ_eq : κ = -(σ * |κ|)) (hκ_ne : κ ≠ 0) (hB : 0 < B) (hτs_lt : τs < 1)
    (hTu_le : T_u ≤ τs)
    (hlam_big : (4 * (((1 - τs) ^ 2)⁻¹ + 3) * τs *
      Real.exp (6 * (((1 - τs) ^ 2)⁻¹ + 3) ^ 2 * τs)) / (|κ| * B ^ 2) < 1 / 2)
    {ψ : ℝ → ℓ²(ℤ, ℂ)}
    (hψ : ODE.IsLocalForwardODESol (alField κ) Set.univ
      (B • alBlowupProfile σ 0) (T_u / (|κ| * B ^ 2)) ψ) :
    ∀ τ ∈ Icc 0 T_u, ‖B⁻¹ • ψ (τ / (|κ| * B ^ 2)) - alBlowupProfile σ τ‖ ≤ 1 := by
  let lam : ℝ := |κ| * B ^ 2
  have hlam : 0 < lam := mul_pos (abs_pos.mpr hκ_ne) (sq_pos_of_pos hB)
  let Δ : ℝ → ℓ²(ℤ, ℂ) := fun τ ↦ B⁻¹ • ψ (τ / lam) - alBlowupProfile σ τ
  obtain ⟨hΔ_cont, hΔ0⟩ := al_rescaled_diff_cont_and_zero hσ2 hκ_ne hB hτs_lt hTu_le hψ
  change ContinuousOn Δ (Icc 0 T_u) at hΔ_cont; change Δ 0 = 0 at hΔ0
  by_contra hnot
  push Not at hnot
  let S : Set ℝ := {τ ∈ Icc 0 T_u | 1 < ‖Δ τ‖}
  have hS_ne : S.Nonempty := hnot
  have hS_bdd : BddBelow S := ⟨0, fun _ h ↦ h.1.1⟩
  let tstar : ℝ := sInf S
  have htstar0 : 0 ≤ tstar := le_csInf hS_ne fun _ h ↦ h.1.1
  have htstarT : tstar ≤ T_u := by
    obtain ⟨t₁, ht₁⟩ := hS_ne; exact (csInf_le hS_bdd ht₁).trans ht₁.1.2
  have hle_Ico : ∀ s ∈ Ico 0 tstar, ‖Δ s‖ ≤ 1 := fun s hs ↦ by
    by_contra hgt
    exact (not_le_of_gt hs.2)
      (csInf_le hS_bdd ⟨⟨hs.1, hs.2.le.trans htstarT⟩, not_le.mp hgt⟩)
  have hle_Icc : ∀ s ∈ Icc 0 tstar, ‖Δ s‖ ≤ 1 := fun s hs ↦ by
    rcases hs.2.eq_or_lt with rfl | hlt
    · rcases htstar0.eq_or_lt with h0 | hpos
      · rw [← h0, hΔ0, norm_zero]; norm_num
      · have hlim : Tendsto (fun τ ↦ ‖Δ τ‖) (𝓝[Ioo 0 tstar] tstar) (𝓝 ‖Δ tstar‖) :=
          (hΔ_cont.norm tstar ⟨htstar0, htstarT⟩).tendsto.mono_left
            (nhdsWithin_mono tstar fun τ hτ ↦ ⟨hτ.1.le, hτ.2.le.trans htstarT⟩)
        have : (𝓝[Ioo (0 : ℝ) tstar] tstar).NeBot := by
          rw [nhdsWithin_Ioo_eq_nhdsLT hpos]; infer_instance
        refine le_of_tendsto hlim ?_
        rw [eventually_nhdsWithin_iff]
        exact Filter.Eventually.of_forall fun τ hτ ↦ hle_Ico τ ⟨hτ.1.le, hτ.2⟩
    · exact hle_Ico s ⟨hs.1, hlt⟩
  have hge_star : 1 ≤ ‖Δ tstar‖ := by
    by_contra hlt
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp
      (hΔ_cont.norm tstar ⟨htstar0, htstarT⟩) ((1 - ‖Δ tstar‖) / 2) (by linarith)
    have hno_near : ∀ s ∈ S, tstar + δ ≤ s := fun s hs ↦ by
      have hts : tstar ≤ s := csInf_le hS_bdd hs
      by_contra hnear
      have hdist : dist s tstar < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hts)]; linarith
      have hdiff := hδ hs.1 hdist
      rw [Real.dist_eq, abs_lt] at hdiff; linarith [hs.2]
    linarith [le_csInf hS_ne hno_near]
  have hψ_sub : ODE.IsLocalForwardODESol (alField κ) Set.univ
      (B • alBlowupProfile σ 0) (tstar / lam) ψ :=
    hψ.restrict_Icc (div_nonneg htstar0 hlam.le) (div_le_div_of_nonneg_right htstarT hlam.le)
  have hbound := al_rescaled_diff_bound hσ2 hκ_eq hκ_ne hB hτs_lt htstar0
    (htstarT.trans hTu_le) hψ_sub hle_Icc tstar ⟨htstar0, le_rfl⟩
  linarith

private lemma al_blowup_exists_A (C : ℝ) (hC : 0 < C) :
    ∃ K τs A : ℝ,
      2 ≤ K ∧ 12 * C + 12 < K ^ 4 ∧ 0 < τs ∧ τs < 1 ∧ 1 - τs = 1 / K ∧ 1 ≤ A ∧
      (4 * (((1 - τs) ^ 2)⁻¹ + 3) * τs *
        Real.exp (6 * (((1 - τs) ^ 2)⁻¹ + 3) ^ 2 * τs)) / A ^ 2 <
        min (1 / 2) (Real.sqrt 3 / 2) := by
  let K : ℝ := 12 * C + 12
  have hK2 : 2 ≤ K := by dsimp only [K]; linarith
  have hK4 : 12 * C + 12 < K ^ 4 := by
    have hKgt1 : 1 < K := by linarith
    have hK3 : 1 < K ^ 3 := one_lt_pow₀ hKgt1 (by norm_num)
    nlinarith [show (0 : ℝ) < K by linarith]
  let τs : ℝ := 1 - 1 / K
  have hτs_pos : 0 < τs := by
    have : 1 / K ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hK2
    dsimp only [τs]; linarith
  have hτs_lt : τs < 1 := by
    have : 0 < 1 / K := by positivity
    dsimp only [τs]; linarith
  let R_buf : ℝ := ((1 - τs) ^ 2)⁻¹ + 3
  let E_err : ℝ := 4 * R_buf * τs * Real.exp (6 * R_buf ^ 2 * τs)
  have hE_nn : 0 ≤ E_err := by
    have : 0 < 1 - τs := sub_pos.mpr hτs_lt
    dsimp only [E_err, R_buf]; positivity
  let thresh : ℝ := min (1 / 2) (Real.sqrt 3 / 2)
  have hthresh : 0 < thresh := lt_min (by norm_num) (by positivity)
  let A : ℝ := max 1 (Real.sqrt (E_err / thresh) + 1)
  have hA1 : 1 ≤ A := le_max_left _ _
  have hA_pos : 0 < A := by linarith
  have herr : E_err / A ^ 2 < thresh := by
    rw [div_lt_iff₀ (sq_pos_of_pos hA_pos)]
    have hA_gt : Real.sqrt (E_err / thresh) < A := by
      have : Real.sqrt (E_err / thresh) + 1 ≤ A := le_max_right _ _
      linarith
    have hsq : E_err / thresh < A ^ 2 := by
      calc E_err / thresh
        _ = (Real.sqrt (E_err / thresh)) ^ 2 := (Real.sq_sqrt (div_nonneg hE_nn hthresh.le)).symm
        _ < A ^ 2 := pow_lt_pow_left₀ hA_gt (Real.sqrt_nonneg _) (by norm_num)
    exact ((div_lt_iff₀ hthresh).mp hsq).trans_eq (mul_comm _ _)
  exact ⟨K, τs, A, hK2, hK4, hτs_pos, hτs_lt, by dsimp only [τs]; ring, hA1, herr⟩

private lemma al_amplification_from_bound {κ σ B τs K C : ℝ}
    (hC : 0 < C) (hK4 : 12 * C + 12 < K ^ 4) (hτs_pos : 0 < τs) (hτs_lt : τs < 1)
    (h1m : 1 - τs = 1 / K) (hσ2 : σ ^ 2 = 1) (hκ_eq : κ = -(σ * |κ|)) (hκ_ne : κ ≠ 0)
    (hB : 0 < B)
    (herr : (4 * (((1 - τs) ^ 2)⁻¹ + 3) * τs *
      Real.exp (6 * (((1 - τs) ^ 2)⁻¹ + 3) ^ 2 * τs)) / (|κ| * B ^ 2) <
      min (1 / 2) (Real.sqrt 3 / 2))
    {ψ : ℝ → ℓ²(ℤ, ℂ)}
    (hψ : ODE.IsLocalForwardODESol (alField κ) Set.univ
      (B • alBlowupProfile σ 0) (τs / (|κ| * B ^ 2)) ψ) :
    C * ‖B • alBlowupProfile σ 0‖ ^ 2 < ‖ψ (τs / (|κ| * B ^ 2))‖ ^ 2 := by
  let T : ℝ := τs / (|κ| * B ^ 2)
  have hboot := al_rescaled_bootstrap hσ2 hκ_eq hκ_ne hB hτs_lt le_rfl
    (herr.trans_le (min_le_left _ _)) hψ
  have hdiff := al_rescaled_diff_bound hσ2 hκ_eq hκ_ne hB hτs_lt hτs_pos.le le_rfl
    hψ hboot τs ⟨hτs_pos.le, le_rfl⟩
  have hdiff_lt : ‖B⁻¹ • ψ T - alBlowupProfile σ τs‖ < Real.sqrt 3 / 2 :=
    hdiff.trans_lt (herr.trans_le (min_le_right _ _))
  have hK_pos : 0 < K := by
    have : 0 < 1 - τs := sub_pos.mpr hτs_lt
    rw [h1m] at this; exact one_div_pos.mp this
  have hUτs_sq : K ^ 4 < ‖alBlowupProfile σ τs‖ ^ 2 := by
    rw [norm_sq_alBlowupProfile hσ2 hτs_lt, h1m]
    have hKinv : ((1 / K) ^ 2)⁻¹ ^ 2 = K ^ 4 := by field_simp [hK_pos.ne']
    rw [hKinv]
    linarith [show (0 : ℝ) < 2 * (1 / K) ^ 2 by positivity]
  have hUτs_gt : (Real.sqrt C + 1 / 2) * Real.sqrt 3 < ‖alBlowupProfile σ τs‖ := by
    have hsc : Real.sqrt C < Real.sqrt (C + 1) := Real.sqrt_lt_sqrt (by positivity) (by linarith)
    have hs1 : (1 : ℝ) / 2 < Real.sqrt (C + 1) := by
      have h1lt : (1 : ℝ) < Real.sqrt (C + 1) := by
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ < Real.sqrt (C + 1) := Real.sqrt_lt_sqrt zero_le_one (by linarith)
      linarith
    have h1 : (Real.sqrt C + 1 / 2) * Real.sqrt 3 < 2 * Real.sqrt (C + 1) * Real.sqrt 3 := by
      nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
    have h2 : (2 * Real.sqrt (C + 1) * Real.sqrt 3) ^ 2 = 12 * C + 12 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
    have h3 : 2 * Real.sqrt (C + 1) * Real.sqrt 3 < ‖alBlowupProfile σ τs‖ := by
      have hsq_eq : 2 * Real.sqrt (C + 1) * Real.sqrt 3 = Real.sqrt (12 * C + 12) := by
        rw [← h2, Real.sqrt_sq (by positivity)]
      rw [hsq_eq, ← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_lt_sqrt (by positivity) (hK4.trans hUτs_sq)
    exact h1.trans h3
  have hu_gt : Real.sqrt C * Real.sqrt 3 < ‖B⁻¹ • ψ T‖ := by
    have htri : ‖alBlowupProfile σ τs‖ ≤ ‖B⁻¹ • ψ T‖ + ‖B⁻¹ • ψ T - alBlowupProfile σ τs‖ := by
      calc ‖alBlowupProfile σ τs‖
        _ = ‖B⁻¹ • ψ T - (B⁻¹ • ψ T - alBlowupProfile σ τs)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖B⁻¹ • ψ T‖ + ‖B⁻¹ • ψ T - alBlowupProfile σ τs‖ := norm_sub_le _ _
    linarith
  have hu_sq : C * 3 < ‖B⁻¹ • ψ T‖ ^ 2 := by
    have hsq := pow_lt_pow_left₀ hu_gt (by positivity) (by norm_num : 2 ≠ 0)
    rw [mul_pow, Real.sq_sqrt hC.le, Real.sq_sqrt (by positivity)] at hsq
    exact hsq
  have hU0_sq : ‖alBlowupProfile σ 0‖ ^ 2 = 3 := by
    rw [norm_sq_alBlowupProfile hσ2 zero_lt_one]; norm_num
  have hψ₀_sq : ‖B • alBlowupProfile σ 0‖ ^ 2 = B ^ 2 * 3 := by
    rw [norm_smul, Real.norm_of_nonneg hB.le, mul_pow, hU0_sq]
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hB.le), mul_pow, inv_pow] at hu_sq
  calc C * ‖B • alBlowupProfile σ 0‖ ^ 2
    _ = B ^ 2 * (C * 3) := by rw [hψ₀_sq]; ring
    _ < B ^ 2 * ((B ^ 2)⁻¹ * ‖ψ T‖ ^ 2) := mul_lt_mul_of_pos_left hu_sq (sq_pos_of_pos hB)
    _ = ‖ψ T‖ ^ 2 := by field_simp [hB.ne']

private lemma smul_alBlowupProfile_zero_ne_zero {σ B : ℝ} (hσ2 : σ ^ 2 = 1) (hB : 0 < B) :
    B • alBlowupProfile σ 0 ≠ 0 := by
  intro h0
  have hU0 : ‖alBlowupProfile σ 0‖ ^ 2 = 3 := by
    rw [norm_sq_alBlowupProfile hσ2 zero_lt_one]; norm_num
  have hsq : ‖B • alBlowupProfile σ 0‖ ^ 2 = B ^ 2 * 3 := by
    rw [norm_smul, Real.norm_of_nonneg hB.le, mul_pow, hU0]
  rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
  nlinarith [sq_pos_of_pos hB]

/-- Disproof of `\eqref{ALbound2}` (L175–178): for any focusing parameter `κ < 0` and any
proposed uniform bound `C > 0`, there exists nonzero initial data `ψ₀ ∈ ℓ²(ℤ, ℂ)` whose global
AL evolution strictly exceeds `C * ‖ψ₀‖ ^ 2` at some time `t ≥ 0`. -/
theorem errata_ALbound2_disproof {κ : ℝ} (hκ : κ < 0) (C : ℝ) (hC : 0 < C) :
    ∃ (ψ₀ : ℓ²(ℤ, ℂ)) (ψ : ℝ → ℓ²(ℤ, ℂ)) (t : ℝ),
      ψ₀ ≠ 0 ∧ IsGlobalALSol κ ψ₀ ψ ∧ 0 ≤ t ∧ C * ‖ψ₀‖ ^ 2 < ‖ψ t‖ ^ 2 := by
  obtain ⟨K, τs, A, _, hK4, hτs_pos, hτs_lt, h1m, hA1, herr_A⟩ := al_blowup_exists_A C hC
  let s : ℝ := -κ
  have hs : 0 < s := neg_pos.mpr hκ
  let B : ℝ := A / Real.sqrt s
  have hB : 0 < B := div_pos (by linarith) (Real.sqrt_pos.mpr hs)
  have hlam_eq : |κ| * B ^ 2 = A ^ 2 := by
    have hsk : -κ = s := rfl
    rw [abs_of_neg hκ, hsk]; dsimp only [B]; rw [div_pow, Real.sq_sqrt hs.le]; field_simp [hs.ne']
  have herr : (4 * (((1 - τs) ^ 2)⁻¹ + 3) * τs *
      Real.exp (6 * (((1 - τs) ^ 2)⁻¹ + 3) ^ 2 * τs)) / (|κ| * B ^ 2) <
      min (1 / 2) (Real.sqrt 3 / 2) := by rwa [hlam_eq]
  let ψ₀ : ℓ²(ℤ, ℂ) := B • alBlowupProfile 1 0
  obtain ⟨ψ, hψ_glob, _⟩ := al_global_wellPosedness_nonpos hκ.le ψ₀
  let T : ℝ := τs / (|κ| * B ^ 2)
  have hT_pos : 0 < T := div_pos hτs_pos (mul_pos (abs_pos.mpr hκ.ne) (sq_pos_of_pos hB))
  have hκ_eq : κ = -(1 * |κ|) := by rw [one_mul, abs_of_neg hκ, neg_neg]
  exact ⟨ψ₀, ψ, T, smul_alBlowupProfile_zero_ne_zero (one_pow 2) hB, hψ_glob, hT_pos.le,
    al_amplification_from_bound hC hK4 hτs_pos hτs_lt h1m (one_pow 2) hκ_eq hκ.ne hB herr
      ((isGlobalALSol_iff.mp hψ_glob).restrict_Icc hT_pos.le)⟩

/-! ## 2. Defocusing AL Positivity `\eqref{ged}` and Bound `\eqref{ALbound3}` (L179–190) -/

/-- Disproof of literal `\eqref{ged}` (L180–183): for `0 < κ < 1`, the sup-norm bound
`‖ψ₀‖_∞ < 1/κ` does not ensure `1 - κ |ψ₀ n|^2 ≥ 0` at all sites. -/
theorem errata_ged_positivity_disproof {κ : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ < 1) :
    ∃ ψ₀ : ℓ²(ℤ, ℂ), (∀ n : ℤ, ‖ψ₀ n‖ < 1 / κ) ∧ ∃ n : ℤ, 1 - κ * ‖ψ₀ n‖ ^ 2 < 0 := by
  have hsqrt_lt : Real.sqrt κ < 1 :=
    (Real.sqrt_lt_sqrt hκ₀.le hκ₁).trans_eq Real.sqrt_one
  have hlt_inv : 1 / Real.sqrt κ < 1 / κ := by
    rw [one_div, one_div, inv_lt_inv₀ (Real.sqrt_pos.mpr hκ₀) hκ₀]
    calc κ = Real.sqrt κ * Real.sqrt κ := (Real.mul_self_sqrt hκ₀.le).symm
      _ < 1 * Real.sqrt κ := mul_lt_mul_of_pos_right hsqrt_lt (Real.sqrt_pos.mpr hκ₀)
      _ = Real.sqrt κ := one_mul _
  let a : ℝ := (1 / Real.sqrt κ + 1 / κ) / 2
  have ha_gt : 1 / Real.sqrt κ < a := by dsimp only [a]; linarith
  have ha_lt : a < 1 / κ := by dsimp only [a]; linarith
  have ha_pos : 0 < a := lt_trans (by positivity) ha_gt
  let ψ₀ : ℓ²(ℤ, ℂ) := a • lp.single 2 (0 : ℤ) (1 : ℂ)
  refine ⟨ψ₀, fun n ↦ ?_, 0, ?_⟩
  · dsimp only [ψ₀]; rw [lp.coeFn_smul, Pi.smul_apply, lp.single_apply, Pi.single_apply]
    rcases eq_or_ne n 0 with rfl | hn
    · simpa [norm_smul, Real.norm_of_nonneg ha_pos.le] using ha_lt
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn), smul_zero, norm_zero]; positivity
  · dsimp only [ψ₀]; rw [lp.coeFn_smul, Pi.smul_apply, lp.single_apply, Pi.single_apply]
    simp only [↓reduceIte, norm_smul, Real.norm_of_nonneg ha_pos.le, norm_one, mul_one]
    have hsq : 1 / κ < a ^ 2 := by
      rw [← (by rw [div_pow, one_pow, Real.sq_sqrt hκ₀.le] : (1 / Real.sqrt κ) ^ 2 = 1 / κ)]
      exact pow_lt_pow_left₀ ha_gt (by positivity) (by norm_num)
    have hmul := mul_lt_mul_of_pos_left hsq hκ₀
    rw [mul_one_div_cancel hκ₀.ne'] at hmul; linarith

private def alCoordCLM (n : ℤ) : ℓ²(ℤ, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ u n
      map_add' := fun u v ↦ by rw [lp.coeFn_add, Pi.add_apply]
      map_smul' := fun c u ↦ by rw [lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply] }
    1 (fun u ↦ by rw [one_mul]; exact norm_apply_le_l2 u n)

private lemma alMemℓp_conjFlip (u : ℓ²(ℤ, ℂ)) :
    Memℓp (fun n : ℤ ↦ (-1 : ℂ) ^ n * conj (u n)) 2 := by
  refine memℓp_gen ?_
  have h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hs : Summable (fun n : ℤ ↦ ‖u n‖ ^ (2 : ℝ≥0∞).toReal) := (lp.memℓp u).summable h2
  refine hs.congr fun n ↦ ?_
  rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, Complex.norm_conj]

private def alConjFlipRaw (u : ℓ²(ℤ, ℂ)) : ℓ²(ℤ, ℂ) :=
  ⟨fun n : ℤ ↦ (-1 : ℂ) ^ n * conj (u n), alMemℓp_conjFlip u⟩

private lemma alConjFlipRaw_apply (u : ℓ²(ℤ, ℂ)) (n : ℤ) :
    alConjFlipRaw u n = (-1 : ℂ) ^ n * conj (u n) := rfl

private lemma alNorm_conjFlip (u : ℓ²(ℤ, ℂ)) :
    ‖alConjFlipRaw u‖ = ‖u‖ := by
  have h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hsq : ‖alConjFlipRaw u‖ ^ (2 : ℝ≥0∞).toReal = ‖u‖ ^ (2 : ℝ≥0∞).toReal := by
    rw [lp.norm_rpow_eq_tsum h2, lp.norm_rpow_eq_tsum h2]
    refine tsum_congr fun n ↦ ?_
    rw [alConjFlipRaw_apply, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
      Complex.norm_conj]
  exact Real.rpow_left_injOn h2.ne' (norm_nonneg _) (norm_nonneg _) hsq

private def alConjFlipCLM : ℓ²(ℤ, ℂ) →L[ℝ] ℓ²(ℤ, ℂ) :=
  LinearMap.mkContinuous
    { toFun := alConjFlipRaw
      map_add' := fun u v ↦ by
        ext n
        rw [lp.coeFn_add, Pi.add_apply, alConjFlipRaw_apply, alConjFlipRaw_apply,
          alConjFlipRaw_apply, lp.coeFn_add, Pi.add_apply, map_add, mul_add]
      map_smul' := fun r u ↦ by
        ext n
        rw [alConjFlipRaw_apply, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_smul, Pi.smul_apply,
          Complex.real_smul, Complex.real_smul, alConjFlipRaw_apply, map_mul, Complex.conj_ofReal,
          RingHom.id_apply]
        ring }
    1 (fun u ↦ by rw [one_mul]; exact (alNorm_conjFlip u).le)

private lemma alConjFlipCLM_apply (u : ℓ²(ℤ, ℂ)) (n : ℤ) :
    alConjFlipCLM u n = (-1 : ℂ) ^ n * conj (u n) := rfl

private lemma al_real_gauge_im_eq_zero (κ a : ℝ) {ψ : ℝ → ℓ²(ℤ, ℂ)}
    (hψ : IsGlobalALSol κ ((a : ℂ) • lp.single 2 (0 : ℤ) (1 : ℂ)) ψ)
    (huniq : ∀ w : ℝ → ℓ²(ℤ, ℂ),
      IsGlobalALSol κ ((a : ℂ) • lp.single 2 (0 : ℤ) (1 : ℂ)) w → EqOn w ψ (Ici 0)) :
    ∀ {t : ℝ}, 0 ≤ t → ∀ n : ℤ,
      ((-I : ℂ) ^ n * Complex.exp (2 * I * (t : ℂ)) * ψ t n).im = 0 := by
  let ψ₀ : ℓ²(ℤ, ℂ) := (a : ℂ) • lp.single 2 (0 : ℤ) (1 : ℂ)
  let χ : ℝ → ℓ²(ℤ, ℂ) := fun t ↦ Complex.exp (-4 * I * (t : ℂ)) • alConjFlipCLM (ψ t)
  have hχ0 : χ 0 = ψ₀ := by
    ext n
    simp only [χ, ψ₀, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, one_mul, alConjFlipCLM_apply, isGlobalALSol_iff.mp hψ |>.apply_zero,
      lp.single_apply, Pi.single_apply]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [hn]
  have hψ' := isGlobalALSol_iff.mp hψ
  have hχ_sol : IsGlobalALSol κ ψ₀ χ := by
    refine isGlobalALSol_iff.mpr ⟨hχ0, fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
    have hexp_arg : HasDerivAt (fun τ : ℝ ↦ -4 * I * (τ : ℂ)) (-4 * I) t := by
      simpa only [id_eq, Complex.ofReal_one, mul_one] using
        (hasDerivAt_id' t).ofReal_comp.const_mul (-4 * I)
    have hexp : HasDerivWithinAt (fun τ : ℝ ↦ Complex.exp (-4 * I * (τ : ℂ)))
        (-4 * I * Complex.exp (-4 * I * (t : ℂ))) (Ici 0) t := by
      simpa only [mul_comm] using hexp_arg.cexp.hasDerivWithinAt
    have hflip : HasDerivWithinAt (fun τ ↦ alConjFlipCLM (ψ τ))
        (alConjFlipCLM (alField κ (ψ t))) (Ici 0) t :=
      alConjFlipCLM.hasFDerivAt.comp_hasDerivWithinAt t (hψ'.hasDerivWithinAt ht)
    refine (hexp.smul hflip).congr_deriv ?_
    ext n
    simp only [χ, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      alField_apply, alConjFlipCLM_apply]
    have hm1_p : (-1 : ℂ) ^ (n + 1) = -((-1 : ℂ) ^ n) := by
      rw [zpow_add₀ (by norm_num), zpow_one]; ring
    have hm1_m : (-1 : ℂ) ^ (n - 1) = -((-1 : ℂ) ^ n) := by
      rw [zpow_sub₀ (by norm_num), zpow_one, div_neg, div_one]
    have hnorm_chi :
        ‖Complex.exp (-4 * I * (t : ℂ)) * ((-1 : ℂ) ^ n * conj (ψ t n))‖ = ‖ψ t n‖ := by
      rw [norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, Complex.norm_conj,
        show -4 * I * (t : ℂ) = ((-4 * t : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [hm1_p, hm1_m, hnorm_chi]
    simp only [map_sub, map_mul, map_add, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofNat]
    ring
  intro t ht n
  have heq := congrArg (fun u : ℓ²(ℤ, ℂ) ↦ u n) (huniq χ hχ_sol ht)
  change Complex.exp (-4 * I * (t : ℂ)) * ((-1 : ℂ) ^ n * conj (ψ t n)) = ψ t n at heq
  have hconj_ψ : conj (ψ t n) = (-1 : ℂ) ^ n * Complex.exp (4 * I * (t : ℂ)) * ψ t n := by
    have h1 := congrArg (fun z : ℂ ↦ (-1 : ℂ) ^ n * Complex.exp (4 * I * (t : ℂ)) * z) heq
    have hm1_sq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
      rw [← mul_zpow]; norm_num
    have hexp_mul : Complex.exp (4 * I * (t : ℂ)) * Complex.exp (-4 * I * (t : ℂ)) = 1 := by
      rw [← Complex.exp_add, show 4 * I * (t : ℂ) + -4 * I * (t : ℂ) = 0 by ring,
        Complex.exp_zero]
    calc conj (ψ t n)
      _ = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) *
            (Complex.exp (4 * I * (t : ℂ)) * Complex.exp (-4 * I * (t : ℂ))) * conj (ψ t n) := by
          rw [hm1_sq, hexp_mul, one_mul, one_mul]
      _ = (-1 : ℂ) ^ n * Complex.exp (4 * I * (t : ℂ)) *
            (Complex.exp (-4 * I * (t : ℂ)) * ((-1 : ℂ) ^ n * conj (ψ t n))) := by ring
      _ = (-1 : ℂ) ^ n * Complex.exp (4 * I * (t : ℂ)) * ψ t n := h1
  apply Complex.conj_eq_iff_im.mp
  have hconj_pow : conj ((-I : ℂ) ^ n) = (-1 : ℂ) ^ n * (-I : ℂ) ^ n := by
    rw [map_zpow₀, map_neg, Complex.conj_I, neg_neg, ← mul_zpow]
    congr 1; ring
  have hconj_exp : conj (Complex.exp (2 * I * (t : ℂ))) = Complex.exp (-2 * I * (t : ℂ)) := by
    rw [← Complex.exp_conj, map_mul, map_mul, Complex.conj_ofNat, Complex.conj_I,
      Complex.conj_ofReal]
    congr 1; ring
  have hm1_sq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by rw [← mul_zpow]; norm_num
  have hexp_id : Complex.exp (-2 * I * (t : ℂ)) * Complex.exp (4 * I * (t : ℂ)) =
      Complex.exp (2 * I * (t : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  calc conj ((-I : ℂ) ^ n * Complex.exp (2 * I * (t : ℂ)) * ψ t n)
    _ = conj ((-I : ℂ) ^ n) * conj (Complex.exp (2 * I * (t : ℂ))) * conj (ψ t n) := by
        rw [map_mul, map_mul]
    _ = ((-1 : ℂ) ^ n * (-I : ℂ) ^ n) * Complex.exp (-2 * I * (t : ℂ)) *
          ((-1 : ℂ) ^ n * Complex.exp (4 * I * (t : ℂ)) * ψ t n) := by
        rw [hconj_pow, hconj_exp, hconj_ψ]
    _ = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * (-I : ℂ) ^ n *
          (Complex.exp (-2 * I * (t : ℂ)) * Complex.exp (4 * I * (t : ℂ))) * ψ t n := by ring
    _ = (-I : ℂ) ^ n * Complex.exp (2 * I * (t : ℂ)) * ψ t n := by
        rw [hm1_sq, one_mul, hexp_id]

private lemma alMemℓp_reflect (u : ℓ²(ℤ, ℂ)) :
    Memℓp (fun n : ℤ ↦ u (-n)) 2 := by
  refine memℓp_gen ?_
  have h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  exact (Equiv.neg ℤ).summable_iff.mpr ((lp.memℓp u).summable h2)

private def alReflectRaw (u : ℓ²(ℤ, ℂ)) : ℓ²(ℤ, ℂ) :=
  ⟨fun n : ℤ ↦ u (-n), alMemℓp_reflect u⟩

private lemma alReflectRaw_apply (u : ℓ²(ℤ, ℂ)) (n : ℤ) :
    alReflectRaw u n = u (-n) := rfl

private lemma alNorm_reflect (u : ℓ²(ℤ, ℂ)) :
    ‖alReflectRaw u‖ = ‖u‖ := by
  have h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hsq : ‖alReflectRaw u‖ ^ (2 : ℝ≥0∞).toReal = ‖u‖ ^ (2 : ℝ≥0∞).toReal := by
    rw [lp.norm_rpow_eq_tsum h2, lp.norm_rpow_eq_tsum h2]
    exact (Equiv.neg ℤ).tsum_eq (fun m ↦ ‖u m‖ ^ (2 : ℝ≥0∞).toReal)
  exact Real.rpow_left_injOn h2.ne' (norm_nonneg _) (norm_nonneg _) hsq

private def alReflectCLM : ℓ²(ℤ, ℂ) →L[ℝ] ℓ²(ℤ, ℂ) :=
  LinearMap.mkContinuous
    { toFun := alReflectRaw
      map_add' := fun u v ↦ by
        ext n
        rw [lp.coeFn_add, Pi.add_apply, alReflectRaw_apply, alReflectRaw_apply,
          alReflectRaw_apply, lp.coeFn_add, Pi.add_apply]
      map_smul' := fun r u ↦ by
        ext n
        rw [alReflectRaw_apply, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_smul, Pi.smul_apply,
          alReflectRaw_apply, RingHom.id_apply] }
    1 (fun u ↦ by rw [one_mul]; exact (alNorm_reflect u).le)

private lemma alReflectCLM_apply (u : ℓ²(ℤ, ℂ)) (n : ℤ) :
    alReflectCLM u n = u (-n) := rfl

private lemma al_reflect_eq (κ a : ℝ) {ψ : ℝ → ℓ²(ℤ, ℂ)}
    (hψ : IsGlobalALSol κ ((a : ℂ) • lp.single 2 (0 : ℤ) (1 : ℂ)) ψ)
    (huniq : ∀ w : ℝ → ℓ²(ℤ, ℂ),
      IsGlobalALSol κ ((a : ℂ) • lp.single 2 (0 : ℤ) (1 : ℂ)) w → EqOn w ψ (Ici 0)) :
    ∀ {t : ℝ}, 0 ≤ t → ∀ n : ℤ, ψ t (-n) = ψ t n := by
  let ψ₀ : ℓ²(ℤ, ℂ) := (a : ℂ) • lp.single 2 (0 : ℤ) (1 : ℂ)
  let ρ : ℝ → ℓ²(ℤ, ℂ) := fun t ↦ alReflectCLM (ψ t)
  have hψ' := isGlobalALSol_iff.mp hψ
  have hρ0 : ρ 0 = ψ₀ := by
    ext n
    simp only [ρ, ψ₀, alReflectCLM_apply, hψ'.apply_zero, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, lp.single_apply, Pi.single_apply]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [hn]
  have hρ_sol : IsGlobalALSol κ ψ₀ ρ := by
    refine isGlobalALSol_iff.mpr ⟨hρ0, fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
    have hderiv := alReflectCLM.hasFDerivAt.comp_hasDerivWithinAt t (hψ'.hasDerivWithinAt ht)
    refine hderiv.congr_deriv ?_
    ext n
    simp only [ρ, alReflectCLM_apply, alField_apply]
    rw [show -n + 1 = -(n - 1) by ring, show -n - 1 = -(n + 1) by ring]
    ring
  intro t ht n
  exact congrArg (fun u : ℓ²(ℤ, ℂ) ↦ u n) (huniq ρ hρ_sol ht)

private lemma al_sq_sum_abs_le_sqrt_mul {S : Finset ℤ} (w : ℤ → ℝ) {C : ℝ}
    (hsum : ∑ n ∈ S, w n ^ 2 ≤ C) :
    ∑ n ∈ S, |w n| ≤ Real.sqrt ((S.card : ℝ) * C) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) (fun n ↦ |w n|)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at hcs
  exact Real.le_sqrt_of_sq_le (hcs.trans (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)))

private lemma al_theta_telescoping (f : ℤ → ℝ) {M : ℕ} (hM : 1 ≤ M) :
    ∑ k ∈ Finset.range M, (f (k : ℤ) - f ((k + 2 : ℕ) : ℤ)) =
      f 0 + f 1 - f (M : ℤ) - f ((M + 1 : ℕ) : ℤ) := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ M _ ih =>
    rw [Finset.sum_range_succ, ih]
    rw [show ((M + 2 : ℕ) : ℤ) = (M : ℤ) + 2 by omega]
    ring

private lemma al_Icc_symm_sum (f : ℤ → ℝ) (hf : ∀ k : ℤ, f (-k) = f k) (M : ℕ) :
    ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), f n =
      f 0 + 2 * ∑ k ∈ Finset.range M, f ((k + 1 : ℕ) : ℤ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hsplit : Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ) =
        insert ((M + 1 : ℕ) : ℤ)
          (insert (-((M + 1 : ℕ) : ℤ)) (Finset.Icc (-(M : ℤ)) (M : ℤ))) := by
      ext n; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have h1 : ((M + 1 : ℕ) : ℤ) ∉
        insert (-((M + 1 : ℕ) : ℤ)) (Finset.Icc (-(M : ℤ)) (M : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have h2 : (-((M + 1 : ℕ) : ℤ)) ∉ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert h1, Finset.sum_insert h2, ih, Finset.sum_range_succ,
      hf ((M + 1 : ℕ) : ℤ)]
    ring

private lemma continuousOn_sum_finset {ι : Type*} (S : Finset ι) {f : ι → ℝ → ℝ} {s : Set ℝ}
    (hf : ∀ i ∈ S, ContinuousOn (f i) s) :
    ContinuousOn (fun t ↦ ∑ i ∈ S, f i t) s := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert k S hk ih =>
    have hfn : (fun t ↦ ∑ i ∈ insert k S, f i t) = fun t ↦ f k t + ∑ i ∈ S, f i t := by
      ext t; exact Finset.sum_insert hk
    rw [hfn]
    exact (hf k (Finset.mem_insert_self k S)).add
      (ih fun m hm ↦ hf m (Finset.mem_insert_of_mem hm))

private lemma al_bound3_contradiction_of_real_system {C T δ : ℝ} {L : ℕ}
    (hC : 0 < C) (hL_pos : 0 < L) (hL_ge : 144 * C ≤ (L : ℝ))
    (hT_eq : T = 2 * Real.sqrt ((L : ℝ) * C) + 2)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 16 * Real.exp (-4 * T))
    (w : ℤ → ℝ → ℝ)
    (hw_lt1 : ∀ {t : ℝ}, 0 ≤ t → ∀ n : ℤ, |w n t| < 1)
    (hw_deriv : ∀ {t : ℝ}, 0 ≤ t → ∀ n : ℤ,
      HasDerivWithinAt (w n) ((1 - w n t ^ 2) * (w (n - 1) t - w (n + 1) t)) (Ici 0) t)
    (hw0_zero : w 0 0 = Real.sqrt (1 - δ))
    (hwn_zero : ∀ n : ℤ, n ≠ 0 → w n 0 = 0)
    (hw_neg : ∀ {t : ℝ}, 0 ≤ t → ∀ k : ℤ, w (-k) t = (-1 : ℝ) ^ k * w k t)
    (hw_l2_le : ∀ {t : ℝ}, 0 ≤ t → ∀ S : Finset ℤ, ∑ n ∈ S, w n t ^ 2 ≤ C)
    (hmod_T : ∑' n : ℤ, Real.log (1 - w n T ^ 2) = Real.log δ) :
    False := by
  have hL_cast : (0 : ℝ) < L := Nat.cast_pos.mpr hL_pos
  have hT_pos : 0 < T := by rw [hT_eq]; positivity
  have hδ_lt_16 : δ ≤ 1 / 16 := by
    have hexp : Real.exp (-4 * T) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith
  have hδ_lt1 : δ < 1 := hδ_lt_16.trans_lt (by norm_num)
  have hw_cont : ∀ n : ℤ, ContinuousOn (w n) (Icc 0 T) := fun n s hs ↦
    (hw_deriv hs.1 n).continuousWithinAt.mono Icc_subset_Ici_self
  have hw0_sq_bound : ∀ {t : ℝ}, 0 ≤ t → t ≤ T → 1 - w 0 t ^ 2 ≤ δ * Real.exp (4 * t) := by
    intro t ht htT
    let g : ℝ → ℝ := fun τ ↦ (1 - w 0 τ ^ 2) * Real.exp (-4 * τ)
    let g' : ℝ → ℝ := fun s ↦
      (1 - w 0 s ^ 2) * (-2 * w 0 s * (w (-1) s - w 1 s) - 4) * Real.exp (-4 * s)
    have hg0 : g 0 = δ := by
      dsimp only [g]
      rw [hw0_zero, Real.sq_sqrt (sub_pos.mpr hδ_lt1).le, mul_zero, Real.exp_zero, mul_one]; ring
    have hg_cont : ContinuousOn g (Icc 0 t) :=
      (continuousOn_const.sub ((hw_cont 0).mono (Icc_subset_Icc_right htT) |>.pow 2)).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    have hg_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt g (g' s) s := fun s hs ↦ by
      have hws : HasDerivAt (w 0) ((1 - w 0 s ^ 2) * (w (-1) s - w 1 s)) s :=
        (hw_deriv hs.1.le 0).hasDerivAt (Ici_mem_nhds hs.1)
      have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (-4 * τ)) (-4 * Real.exp (-4 * s)) s := by
        simpa using (HasDerivAt.exp ((hasDerivAt_id' s).const_mul (-4 : ℝ))).congr_deriv (by ring)
      have h1m : HasDerivAt (fun τ ↦ 1 - w 0 τ ^ 2)
          (-(2 * w 0 s * ((1 - w 0 s ^ 2) * (w (-1) s - w 1 s)))) s := by
        refine ((hasDerivAt_const s (1 : ℝ)).fun_sub (hws.fun_pow 2)).congr_deriv ?_
        simp
      exact (h1m.mul hexp).congr_deriv (by dsimp only [g']; ring)
    have hg'_le : ∀ s ∈ Ioo 0 t, g' s ≤ 0 := fun s hs ↦ by
      have hpos_p : 0 < 1 - w 0 s ^ 2 := by
        have := abs_lt.mp (hw_lt1 hs.1.le 0)
        nlinarith
      have hw0_abs : |w 0 s| ≤ 1 := (hw_lt1 hs.1.le 0).le
      have hwm1_abs : |w (-1) s| ≤ 1 := (hw_lt1 hs.1.le (-1)).le
      have hw1_abs : |w 1 s| ≤ 1 := (hw_lt1 hs.1.le 1).le
      have hprod : -2 * w 0 s * (w (-1) s - w 1 s) ≤ 4 := by
        have h1 : |-2 * w 0 s * (w (-1) s - w 1 s)| ≤ 2 * |w 0 s| * (|w (-1) s| + |w 1 s|) := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num)]
          exact mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)
        have h2 : 2 * |w 0 s| * (|w (-1) s| + |w 1 s|) ≤ 2 * 1 * (1 + 1) := by gcongr
        linarith [le_abs_self (-2 * w 0 s * (w (-1) s - w 1 s))]
      dsimp only [g']
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hpos_p.le (by linarith)) (Real.exp_pos _).le
    have hg_le : g t ≤ δ := by
      rcases ht.eq_or_lt with rfl | ht_pos
      · exact hg0.le
      · obtain ⟨c, hc, hc_slope⟩ := exists_hasDerivAt_eq_slope g g' ht_pos hg_cont hg_deriv
        have hle0 : (g t - g 0) / (t - 0) ≤ 0 := hc_slope ▸ hg'_le c hc
        rw [sub_zero, div_le_iff₀ ht_pos, zero_mul] at hle0
        linarith
    have hmul := mul_le_mul_of_nonneg_right hg_le (Real.exp_pos (4 * t)).le
    calc 1 - w 0 t ^ 2
      _ = g t * Real.exp (4 * t) := by
          dsimp only [g]
          rw [mul_assoc, ← Real.exp_add, show -4 * t + 4 * t = 0 by ring,
            Real.exp_zero, mul_one]
      _ ≤ δ * Real.exp (4 * t) := hmul
  have hw0_sq_ge : ∀ {t : ℝ}, 0 ≤ t → t ≤ T → (15 / 16 : ℝ) ≤ w 0 t ^ 2 := fun {t} ht htT ↦ by
    have h1 : 1 - w 0 t ^ 2 ≤ 1 / 16 := by
      calc 1 - w 0 t ^ 2
        _ ≤ δ * Real.exp (4 * t) := hw0_sq_bound ht htT
        _ ≤ ((1 / 16 : ℝ) * Real.exp (-4 * T)) * Real.exp (4 * T) := by gcongr
        _ = (1 / 16 : ℝ) * (Real.exp (-4 * T) * Real.exp (4 * T)) := by ring
        _ = 1 / 16 := by
            rw [← Real.exp_add, show -4 * T + 4 * T = 0 by ring, Real.exp_zero, mul_one]
    linarith
  have hw0_pos : ∀ {t : ℝ}, 0 ≤ t → t ≤ T → 0 < w 0 t := fun {t} ht htT ↦ by
    by_contra hle
    have hle' : w 0 t ≤ 0 := not_lt.mp hle
    have hw00 : 0 < w 0 0 := hw0_zero ▸ Real.sqrt_pos.mpr (sub_pos.mpr hδ_lt1)
    have hmem : (0 : ℝ) ∈ (w 0) '' Icc 0 t :=
      intermediate_value_Icc' ht ((hw_cont 0).mono (Icc_subset_Icc_right htT)) ⟨hle', hw00.le⟩
    obtain ⟨s, hs, hs0⟩ := hmem
    have hge := hw0_sq_ge hs.1 (hs.2.trans htT)
    rw [hs0] at hge
    norm_num at hge
  have hw01_prod_le : ∀ {t : ℝ}, 0 ≤ t → t ≤ T → (1 - w 0 t) * (1 - w 1 t) ≤ 1 / 8 :=
    fun {t} ht htT ↦ by
      have h0_pos : 0 < w 0 t := hw0_pos ht htT
      have h0_lt1 : w 0 t < 1 := (abs_lt.mp (hw_lt1 ht 0)).2
      have h1_abs := abs_lt.mp (hw_lt1 ht 1)
      have hsq_le : w 0 t ^ 2 ≤ w 0 t := by nlinarith
      have hge0 : (15 / 16 : ℝ) ≤ w 0 t ^ 2 := hw0_sq_ge ht htT
      have h1m0 : 1 - w 0 t ≤ 1 / 16 := by linarith
      have h1m0_nn : 0 ≤ 1 - w 0 t := by linarith
      have h1m1_nn : 0 ≤ 1 - w 1 t := by linarith
      have h1m1_le : 1 - w 1 t ≤ 2 := by linarith
      nlinarith
  let θ : ℤ → ℝ → ℝ := fun k t ↦ (1 / 2 : ℝ) * (Real.log (1 + w k t) - Real.log (1 - w k t))
  let Φ : ℕ → ℝ → ℝ := fun M t ↦
    ∑ k ∈ Finset.range M, θ ((k + 1 : ℕ) : ℤ) t -
      (1 / 4 : ℝ) * Real.log (1 - w 0 t ^ 2) + (1 / 4 : ℝ) * Real.log δ
  let Ψ : ℝ → ℝ := fun t ↦ (1 / (L : ℝ)) * ∑ M ∈ Finset.Icc 1 L, Φ M t
  let Ψ' : ℝ → ℝ := fun t ↦
    1 - (1 - w 0 t) * (1 - w 1 t) -
      (1 / (L : ℝ)) * ((∑ M ∈ Finset.Icc 1 L, w (M : ℤ) t) +
        ∑ M ∈ Finset.Icc 1 L, w ((M + 1 : ℕ) : ℤ) t)
  have hΨ_zero : Ψ 0 = 0 := by
    have hΦ0 : ∀ M : ℕ, Φ M 0 = 0 := fun M ↦ by
      have hsum0 : ∑ k ∈ Finset.range M, θ ((k + 1 : ℕ) : ℤ) 0 = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hkne : ((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
        dsimp only [θ]
        rw [hwn_zero _ hkne, add_zero, sub_zero, Real.log_one, sub_self, mul_zero]
      dsimp only [Φ]
      rw [hsum0, hw0_zero, Real.sq_sqrt (sub_pos.mpr hδ_lt1).le]
      ring
    dsimp only [Ψ]
    rw [Finset.sum_eq_zero (fun M _ ↦ hΦ0 M), mul_zero]
  have hΨ_cont : ContinuousOn Ψ (Icc 0 T) := by
    have hθ_cont : ∀ k : ℤ, ContinuousOn (θ k) (Icc 0 T) := fun k ↦
      continuousOn_const.mul
        ((ContinuousOn.log (continuousOn_const.add (hw_cont k)) fun s hs ↦ by
          change 1 + w k s ≠ 0
          have := abs_lt.mp (hw_lt1 hs.1 k); linarith).sub
          (ContinuousOn.log (continuousOn_const.sub (hw_cont k)) fun s hs ↦ by
            have := abs_lt.mp (hw_lt1 hs.1 k); linarith))
    have hlog0_cont : ContinuousOn (fun τ ↦ Real.log (1 - w 0 τ ^ 2)) (Icc 0 T) :=
      ContinuousOn.log (continuousOn_const.sub ((hw_cont 0).pow 2)) fun s hs ↦ by
        have := abs_lt.mp (hw_lt1 hs.1 0); nlinarith
    have hΦ_cont : ∀ M : ℕ, ContinuousOn (Φ M) (Icc 0 T) := fun M ↦
      ((continuousOn_sum_finset (Finset.range M) fun k _ ↦ hθ_cont _).sub
        (continuousOn_const.mul hlog0_cont)).add continuousOn_const
    exact continuousOn_const.mul (continuousOn_sum_finset (Finset.Icc 1 L) fun M _ ↦ hΦ_cont M)
  have hΨ_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt Ψ (Ψ' t) t := fun t ht ↦ by
    have hθ_deriv : ∀ k : ℤ, HasDerivAt (θ k) (w (k - 1) t - w (k + 1) t) t := fun k ↦ by
      have hwk : HasDerivAt (w k) ((1 - w k t ^ 2) * (w (k - 1) t - w (k + 1) t)) t :=
        (hw_deriv ht.1.le k).hasDerivAt (Ici_mem_nhds ht.1)
      have hlt1 := abs_lt.mp (hw_lt1 ht.1.le k)
      have h1p_ne : 1 + w k t ≠ 0 := by linarith
      have h1m_ne : 1 - w k t ≠ 0 := by linarith
      have hd_p := ((hasDerivAt_const t (1 : ℝ)).add hwk).log h1p_ne
      have hd_m := ((hasDerivAt_const t (1 : ℝ)).sub hwk).log h1m_ne
      refine ((hd_p.sub hd_m).const_mul (1 / 2 : ℝ)).congr_deriv ?_
      change (1 / 2 : ℝ) * (((0 + (1 - w k t ^ 2) * (w (k - 1) t - w (k + 1) t)) /
          (1 + w k t)) -
        ((0 - (1 - w k t ^ 2) * (w (k - 1) t - w (k + 1) t)) / (1 - w k t))) =
        w (k - 1) t - w (k + 1) t
      field_simp [h1p_ne, h1m_ne]
      ring
    have hlog0_deriv :
        HasDerivAt (fun τ ↦ -(1 / 4 : ℝ) * Real.log (1 - w 0 τ ^ 2)) (-w 0 t * w 1 t) t := by
      have hw0 : HasDerivAt (w 0) ((1 - w 0 t ^ 2) * (w (-1) t - w 1 t)) t :=
        (hw_deriv ht.1.le 0).hasDerivAt (Ici_mem_nhds ht.1)
      have hlt0 := abs_lt.mp (hw_lt1 ht.1.le 0)
      have h1m0_ne : 1 - w 0 t ^ 2 ≠ 0 := by nlinarith
      have hd_sq : HasDerivAt (fun τ ↦ 1 - w 0 τ ^ 2)
          (-(2 * w 0 t * ((1 - w 0 t ^ 2) * (w (-1) t - w 1 t)))) t := by
        refine ((hasDerivAt_const t (1 : ℝ)).fun_sub (hw0.fun_pow 2)).congr_deriv ?_
        simp
      refine ((hd_sq.log h1m0_ne).const_mul (-(1 / 4 : ℝ))).congr_deriv ?_
      have hwm1 : w (-1) t = -w 1 t := by
        simpa using hw_neg ht.1.le (1 : ℤ)
      rw [hwm1]
      field_simp [h1m0_ne]
      ring
    have hΦ_deriv : ∀ M ∈ Finset.Icc 1 L,
        HasDerivAt (Φ M)
          (1 - (1 - w 0 t) * (1 - w 1 t) - w (M : ℤ) t - w ((M + 1 : ℕ) : ℤ) t) t := by
      intro M hM
      have hsum : HasDerivAt (fun τ ↦ ∑ k ∈ Finset.range M, θ ((k + 1 : ℕ) : ℤ) τ)
          (∑ k ∈ Finset.range M,
            (w (((k + 1 : ℕ) : ℤ) - 1) t - w (((k + 1 : ℕ) : ℤ) + 1) t)) t :=
        HasDerivAt.fun_sum fun k _ ↦ hθ_deriv _
      have htele : ∑ k ∈ Finset.range M,
          (w (((k + 1 : ℕ) : ℤ) - 1) t - w (((k + 1 : ℕ) : ℤ) + 1) t) =
          w 0 t + w 1 t - w (M : ℤ) t - w ((M + 1 : ℕ) : ℤ) t := by
        have hcongr : ∑ k ∈ Finset.range M,
            (w (((k + 1 : ℕ) : ℤ) - 1) t - w (((k + 1 : ℕ) : ℤ) + 1) t) =
            ∑ k ∈ Finset.range M, (w (k : ℤ) t - w ((k + 2 : ℕ) : ℤ) t) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega,
            show ((k + 1 : ℕ) : ℤ) + 1 = ((k + 2 : ℕ) : ℤ) by omega]
        rw [hcongr]
        exact al_theta_telescoping (fun n ↦ w n t) (Finset.mem_Icc.mp hM).1
      have hΦ_fn : Φ M = fun τ ↦
          (∑ k ∈ Finset.range M, θ ((k + 1 : ℕ) : ℤ) τ) +
            (-(1 / 4 : ℝ) * Real.log (1 - w 0 τ ^ 2)) + (1 / 4 : ℝ) * Real.log δ := by
        ext τ; dsimp only [Φ]; ring
      rw [hΦ_fn]
      refine ((hsum.add hlog0_deriv).add (hasDerivAt_const t _)).congr_deriv ?_
      rw [htele]; ring
    have hsum_Φ : HasDerivAt (fun τ ↦ ∑ M ∈ Finset.Icc 1 L, Φ M τ)
        (∑ M ∈ Finset.Icc 1 L,
          (1 - (1 - w 0 t) * (1 - w 1 t) - w (M : ℤ) t - w ((M + 1 : ℕ) : ℤ) t)) t :=
      HasDerivAt.fun_sum hΦ_deriv
    refine (hsum_Φ.const_mul (1 / (L : ℝ))).congr_deriv ?_
    have hcard : ((Finset.Icc 1 L).card : ℝ) = (L : ℝ) := by
      rw [Nat.card_Icc]; congr 1
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
    dsimp only [Ψ']
    field_simp [hL_cast.ne']
    ring
  have hΨ'_ge : ∀ t ∈ Ioo 0 T, (1 / 2 : ℝ) ≤ Ψ' t := fun t ht ↦ by
    have hS1 : ∑ M ∈ Finset.Icc 1 L, w (M : ℤ) t ≤ Real.sqrt ((L : ℝ) * C) := by
      let S₁ : Finset ℤ := (Finset.Icc 1 L).image (fun M : ℕ ↦ (M : ℤ))
      have hinj1 : Set.InjOn (fun M : ℕ ↦ (M : ℤ)) (Finset.Icc 1 L : Set ℕ) :=
        fun _ _ _ _ h ↦ Nat.cast_injective h
      have hcard1 : S₁.card = L := by
        rw [Finset.card_image_of_injOn hinj1, Nat.card_Icc]; omega
      calc ∑ M ∈ Finset.Icc 1 L, w (M : ℤ) t
        _ ≤ ∑ M ∈ Finset.Icc 1 L, |w (M : ℤ) t| := Finset.sum_le_sum fun _ _ ↦ le_abs_self _
        _ = ∑ n ∈ S₁, |w n t| := (Finset.sum_image (f := fun n ↦ |w n t|) hinj1).symm
        _ ≤ Real.sqrt ((S₁.card : ℝ) * C) :=
            al_sq_sum_abs_le_sqrt_mul (fun n ↦ w n t) (hw_l2_le ht.1.le S₁)
        _ = Real.sqrt ((L : ℝ) * C) := by rw [hcard1]
    have hS2 : ∑ M ∈ Finset.Icc 1 L, w ((M + 1 : ℕ) : ℤ) t ≤ Real.sqrt ((L : ℝ) * C) := by
      let S₂ : Finset ℤ := (Finset.Icc 1 L).image (fun M : ℕ ↦ ((M + 1 : ℕ) : ℤ))
      have hinj2 : Set.InjOn (fun M : ℕ ↦ ((M + 1 : ℕ) : ℤ)) (Finset.Icc 1 L : Set ℕ) :=
        fun _ _ _ _ h ↦ Nat.succ_injective (Nat.cast_injective h)
      have hcard2 : S₂.card = L := by
        rw [Finset.card_image_of_injOn hinj2, Nat.card_Icc]; omega
      calc ∑ M ∈ Finset.Icc 1 L, w ((M + 1 : ℕ) : ℤ) t
        _ ≤ ∑ M ∈ Finset.Icc 1 L, |w ((M + 1 : ℕ) : ℤ) t| :=
            Finset.sum_le_sum fun _ _ ↦ le_abs_self _
        _ = ∑ n ∈ S₂, |w n t| := (Finset.sum_image (f := fun n ↦ |w n t|) hinj2).symm
        _ ≤ Real.sqrt ((S₂.card : ℝ) * C) :=
            al_sq_sum_abs_le_sqrt_mul (fun n ↦ w n t) (hw_l2_le ht.1.le S₂)
        _ = Real.sqrt ((L : ℝ) * C) := by rw [hcard2]
    have hsqrt_le : 2 * Real.sqrt ((L : ℝ) * C) ≤ (L : ℝ) / 6 := by
      have hsq : (2 * Real.sqrt ((L : ℝ) * C)) ^ 2 ≤ ((L : ℝ) / 6) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        nlinarith
      nlinarith [sq_nonneg (2 * Real.sqrt ((L : ℝ) * C) - (L : ℝ) / 6), hL_cast]
    have havg_le : (1 / (L : ℝ)) * ((∑ M ∈ Finset.Icc 1 L, w (M : ℤ) t) +
        ∑ M ∈ Finset.Icc 1 L, w ((M + 1 : ℕ) : ℤ) t) ≤ 1 / 6 := by
      calc (1 / (L : ℝ)) * ((∑ M ∈ Finset.Icc 1 L, w (M : ℤ) t) +
            ∑ M ∈ Finset.Icc 1 L, w ((M + 1 : ℕ) : ℤ) t)
        _ ≤ (1 / (L : ℝ)) * (2 * Real.sqrt ((L : ℝ) * C)) := by
            gcongr; linarith
        _ ≤ (1 / (L : ℝ)) * ((L : ℝ) / 6) := by gcongr
        _ = 1 / 6 := by field_simp [hL_cast.ne']
    have hprod_le := hw01_prod_le ht.1.le ht.2.le
    dsimp only [Ψ']
    linarith
  have hΨ_lower : Real.sqrt ((L : ℝ) * C) + 1 ≤ Ψ T := by
    obtain ⟨c, hc, hc_slope⟩ := exists_hasDerivAt_eq_slope Ψ Ψ' hT_pos hΨ_cont hΨ_deriv
    have hge := hΨ'_ge c hc
    rw [hc_slope, hΨ_zero, sub_zero, sub_zero, le_div_iff₀ hT_pos] at hge
    linarith [hT_eq]
  have hlogδ_neg : Real.log δ < 0 := Real.log_neg hδ_pos hδ_lt1
  have hsum_log : Summable (fun n : ℤ ↦ Real.log (1 - w n T ^ 2)) := by
    by_contra hns
    rw [tsum_eq_zero_of_not_summable hns] at hmod_T
    linarith
  have hlog_nonpos : ∀ n : ℤ, Real.log (1 - w n T ^ 2) ≤ 0 := fun n ↦ by
    have hlt := abs_lt.mp (hw_lt1 hT_pos.le n)
    exact Real.log_nonpos (by nlinarith) (by nlinarith)
  have hΦ_upper : ∀ M ∈ Finset.Icc 1 L, Φ M T ≤ Real.sqrt ((L : ℝ) * C) := fun M hM ↦ by
    have hsymm : ∀ k : ℤ, Real.log (1 - w (-k) T ^ 2) = Real.log (1 - w k T ^ 2) := fun k ↦ by
      have hm1_sq : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, neg_one_sq, one_zpow]
      rw [hw_neg hT_pos.le k, mul_pow, hm1_sq, one_mul]
    have hfin_log :
        Real.log δ ≤ Real.log (1 - w 0 T ^ 2) +
          2 * ∑ k ∈ Finset.range M, Real.log (1 - w ((k + 1 : ℕ) : ℤ) T ^ 2) := by
      rw [← hmod_T, ← al_Icc_symm_sum (fun n ↦ Real.log (1 - w n T ^ 2)) hsymm M]
      have hneg_sum := hsum_log.neg.sum_le_tsum (Finset.Icc (-(M : ℤ)) (M : ℤ))
        (fun n _ ↦ neg_nonneg.mpr (hlog_nonpos n))
      rw [tsum_neg, Finset.sum_neg_distrib] at hneg_sum
      linarith
    have hterm_le : ∀ k : ℕ,
        θ ((k + 1 : ℕ) : ℤ) T + (1 / 2 : ℝ) * Real.log (1 - w ((k + 1 : ℕ) : ℤ) T ^ 2) ≤
          |w ((k + 1 : ℕ) : ℤ) T| := fun k ↦ by
      let x : ℝ := w ((k + 1 : ℕ) : ℤ) T
      have hlt := abs_lt.mp (hw_lt1 hT_pos.le ((k + 1 : ℕ) : ℤ))
      have h1p : 0 < 1 + x := by linarith
      have h1m : 0 < 1 - x := by linarith
      have hmul_log : Real.log (1 - x ^ 2) = Real.log (1 + x) + Real.log (1 - x) := by
        rw [show 1 - x ^ 2 = (1 + x) * (1 - x) by ring, Real.log_mul h1p.ne' h1m.ne']
      have hcalc : θ ((k + 1 : ℕ) : ℤ) T + (1 / 2 : ℝ) * Real.log (1 - x ^ 2) =
          Real.log (1 + x) := by
        dsimp only [θ]; change (1 / 2 : ℝ) * (Real.log (1 + x) - Real.log (1 - x)) +
          (1 / 2 : ℝ) * Real.log (1 - x ^ 2) = _
        rw [hmul_log]; ring
      rw [hcalc]
      exact (Real.log_le_sub_one_of_pos h1p).trans (by linarith [le_abs_self x])
    have hsum_le_L : ∑ k ∈ Finset.range M, |w ((k + 1 : ℕ) : ℤ) T| ≤
        ∑ k ∈ Finset.range L, |w ((k + 1 : ℕ) : ℤ) T| :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Finset.mem_Icc.mp hM).2)
        (fun _ _ _ ↦ abs_nonneg _)
    let S₃ : Finset ℤ := (Finset.range L).image (fun k : ℕ ↦ ((k + 1 : ℕ) : ℤ))
    have hinj3 : Set.InjOn (fun k : ℕ ↦ ((k + 1 : ℕ) : ℤ)) (Finset.range L : Set ℕ) :=
      fun _ _ _ _ h ↦ Nat.succ_injective (Nat.cast_injective h)
    have hcard3 : S₃.card = L := by rw [Finset.card_image_of_injOn hinj3, Finset.card_range]
    have hS3 : ∑ k ∈ Finset.range L, |w ((k + 1 : ℕ) : ℤ) T| ≤ Real.sqrt ((L : ℝ) * C) := by
      rw [← Finset.sum_image (f := fun n ↦ |w n T|) hinj3]
      exact (al_sq_sum_abs_le_sqrt_mul (fun n ↦ w n T) (hw_l2_le hT_pos.le S₃)).trans_eq
        (by rw [hcard3])
    calc Φ M T
      _ ≤ ∑ k ∈ Finset.range M, θ ((k + 1 : ℕ) : ℤ) T +
            (1 / 2 : ℝ) * ∑ k ∈ Finset.range M, Real.log (1 - w ((k + 1 : ℕ) : ℤ) T ^ 2) := by
          dsimp only [Φ]; linarith
      _ = ∑ k ∈ Finset.range M,
            (θ ((k + 1 : ℕ) : ℤ) T + (1 / 2 : ℝ) * Real.log (1 - w ((k + 1 : ℕ) : ℤ) T ^ 2)) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      _ ≤ ∑ k ∈ Finset.range M, |w ((k + 1 : ℕ) : ℤ) T| :=
          Finset.sum_le_sum fun k _ ↦ hterm_le k
      _ ≤ ∑ k ∈ Finset.range L, |w ((k + 1 : ℕ) : ℤ) T| := hsum_le_L
      _ ≤ Real.sqrt ((L : ℝ) * C) := hS3
  have hΨ_upper : Ψ T ≤ Real.sqrt ((L : ℝ) * C) := by
    dsimp only [Ψ]
    have hcard : ((Finset.Icc 1 L).card : ℝ) = (L : ℝ) := by
      rw [Nat.card_Icc]; congr 1
    calc (1 / (L : ℝ)) * ∑ M ∈ Finset.Icc 1 L, Φ M T
      _ ≤ (1 / (L : ℝ)) * ∑ _M ∈ Finset.Icc 1 L, Real.sqrt ((L : ℝ) * C) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hΦ_upper) (by positivity)
      _ = (1 / (L : ℝ)) * ((L : ℝ) * Real.sqrt ((L : ℝ) * C)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
      _ = Real.sqrt ((L : ℝ) * C) := by field_simp [hL_cast.ne']
  linarith

/-- Disproof of `\eqref{ALbound3}` (L186–189): for every defocusing parameter `κ > 0` and every
proposed `κ`-dependent constant `C > 0`, there exist nonzero initial data `ψ₀ ∈ ℓ²(ℤ, ℂ)`
satisfying `∀ n : ℤ, 0 < 1 - κ * ‖ψ₀ n‖ ^ 2` (hence `‖ψ₀‖ ^ 2 < 1 / κ` and `alModPower κ ψ₀`
finite), a global AL solution `ψ`, and a time `t ≥ 0` such that `C * ‖ψ₀‖ ^ 2 < ‖ψ t‖ ^ 2`. -/
theorem errata_ALbound3_disproof {κ : ℝ} (hκ : 0 < κ) (C : ℝ) (hC : 0 < C) :
    ∃ (ψ₀ : ℓ²(ℤ, ℂ)) (ψ : ℝ → ℓ²(ℤ, ℂ)) (t : ℝ),
      ψ₀ ≠ 0 ∧ (∀ n : ℤ, 0 < 1 - κ * ‖ψ₀ n‖ ^ 2) ∧
      IsGlobalALSol κ ψ₀ ψ ∧ 0 ≤ t ∧ C * ‖ψ₀‖ ^ 2 < ‖ψ t‖ ^ 2 := by
  by_contra hnot
  have hbound_all : ∀ (ψ₀ : ℓ²(ℤ, ℂ)) (ψ : ℝ → ℓ²(ℤ, ℂ)),
      ψ₀ ≠ 0 → (∀ n : ℤ, 0 < 1 - κ * ‖ψ₀ n‖ ^ 2) → IsGlobalALSol κ ψ₀ ψ →
      ∀ t ≥ (0 : ℝ), ‖ψ t‖ ^ 2 ≤ C * ‖ψ₀‖ ^ 2 := by
    intro ψ₀ ψ hne hpos hsol t ht
    by_contra hlt
    exact hnot ⟨ψ₀, ψ, t, hne, hpos, hsol, ht, not_le.mp hlt⟩
  let L : ℕ := Nat.ceil (144 * C) + 1
  have hL_pos : 0 < L := Nat.succ_pos _
  have hL_ge : 144 * C ≤ (L : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  let T : ℝ := 2 * Real.sqrt ((L : ℝ) * C) + 2
  have hT_pos : 0 < T := by positivity
  let δ : ℝ := (1 / 16 : ℝ) * Real.exp (-4 * T)
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt_16 : δ ≤ 1 / 16 := by
    have hexp : Real.exp (-4 * T) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    dsimp only [δ]; nlinarith
  have hδ_lt1 : δ < 1 := hδ_lt_16.trans_lt (by norm_num)
  let a : ℝ := Real.sqrt ((1 - δ) / κ)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hδ_lt1) hκ)
  have ha_sq : a ^ 2 = (1 - δ) / κ := Real.sq_sqrt (div_nonneg (sub_pos.mpr hδ_lt1).le hκ.le)
  let ψ₀ : ℓ²(ℤ, ℂ) := (a : ℂ) • lp.single 2 (0 : ℤ) (1 : ℂ)
  have hψ₀_apply : ∀ n : ℤ, ψ₀ n = if n = 0 then (a : ℂ) else 0 := fun n ↦ by
    simp only [ψ₀, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply, Pi.single_apply]
    split_ifs <;> simp
  have hψ₀_ne : ψ₀ ≠ 0 := by
    intro h0
    have h := congrArg (fun u : ℓ²(ℤ, ℂ) ↦ u 0) h0
    simp only [hψ₀_apply 0, ↓reduceIte, lp.coeFn_zero, Pi.zero_apply] at h
    exact ha_pos.ne' (Complex.ofReal_injective h)
  have hψ₀_norm_sq : ‖ψ₀‖ ^ 2 = (1 - δ) / κ := by
    have h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    have h := lp.norm_rpow_eq_tsum h2 ψ₀
    simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat] at h
    rw [h]
    have hsupp : ∀ n : ℤ, n ≠ 0 → ‖ψ₀ n‖ ^ 2 = 0 := fun n hn ↦ by
      rw [hψ₀_apply n, ite_eq_right_iff.mpr (fun h ↦ absurd h hn), norm_zero, zero_pow two_ne_zero]
    rw [tsum_eq_single (0 : ℤ) (fun n hn ↦ hsupp n hn), hψ₀_apply 0]
    simp only [↓reduceIte, Complex.norm_real, Real.norm_of_nonneg ha_pos.le, ha_sq]
  have hψ₀_pt : ∀ n : ℤ, 0 < 1 - κ * ‖ψ₀ n‖ ^ 2 := fun n ↦ by
    rw [hψ₀_apply n]
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [↓reduceIte, Complex.norm_real, Real.norm_of_nonneg ha_pos.le, ha_sq]
      rw [mul_div_cancel₀ _ hκ.ne']; linarith
    · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hn), norm_zero, zero_pow two_ne_zero,
        mul_zero, sub_zero, zero_lt_one]
  have hpt_lt : ∀ n : ℤ, ‖ψ₀ n‖ ^ 2 < 1 / κ := fun n ↦
    (lt_div_iff₀' hκ).mpr (by linarith [hψ₀_pt n])
  obtain ⟨ψ, hψ_glob, huniq, hmod, _, hψ_pos_exp, _, _⟩ :=
    al_global_wellPosedness_pos_of_pointwise hκ hpt_lt
  have hψ_pt_pos : ∀ {t : ℝ}, 0 ≤ t → ∀ n : ℤ, 0 < 1 - κ * ‖ψ t n‖ ^ 2 := fun {_} ht n ↦
    (Real.exp_pos _).trans_le (hψ_pos_exp _ ht n)
  have hψ_bound : ∀ {t : ℝ}, 0 ≤ t → ‖ψ t‖ ^ 2 ≤ C / κ := fun {t} ht ↦ by
    calc ‖ψ t‖ ^ 2 ≤ C * ‖ψ₀‖ ^ 2 := hbound_all ψ₀ ψ hψ₀_ne hψ₀_pt hψ_glob _ ht
      _ = C * ((1 - δ) / κ) := by rw [hψ₀_norm_sq]
      _ ≤ C * (1 / κ) := by gcongr; linarith
      _ = C / κ := by ring
  have h_im0 : ∀ {t : ℝ}, 0 ≤ t → ∀ n : ℤ,
      ((-I : ℂ) ^ n * Complex.exp (2 * I * (t : ℂ)) * ψ t n).im = 0 :=
    fun {t} ht n ↦ al_real_gauge_im_eq_zero κ a hψ_glob huniq ht n
  have h_refl : ∀ {t : ℝ}, 0 ≤ t → ∀ n : ℤ, ψ t (-n) = ψ t n :=
    fun {t} ht n ↦ al_reflect_eq κ a hψ_glob huniq ht n
  let z : ℤ → ℝ → ℂ := fun n t ↦ (-I : ℂ) ^ n * Complex.exp (2 * I * (t : ℂ)) * ψ t n
  let w : ℤ → ℝ → ℝ := fun n t ↦ Real.sqrt κ * (z n t).re
  have hw_eq : ∀ {t : ℝ}, 0 ≤ t → ∀ n : ℤ,
      ((w n t : ℝ) : ℂ) = (Real.sqrt κ : ℂ) * z n t := fun {t} ht n ↦ by
    dsimp only [w]
    have him : (z n t).im = 0 := h_im0 ht n
    apply Complex.ext <;> simp [him]
  have hz_norm : ∀ (n : ℤ) (t : ℝ), ‖z n t‖ = ‖ψ t n‖ := fun n t ↦ by
    dsimp only [z]
    rw [norm_mul, norm_mul, norm_zpow, norm_neg, Complex.norm_I, one_zpow, one_mul,
      show 2 * I * (t : ℂ) = ((2 * t : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  have hw_sq_eq : ∀ {t : ℝ}, 0 ≤ t → ∀ n : ℤ, w n t ^ 2 = κ * ‖ψ t n‖ ^ 2 := fun {t} ht n ↦ by
    have him : (z n t).im = 0 := h_im0 ht n
    have hz_abs : |(z n t).re| = ‖z n t‖ := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real,
        show ((z n t).re : ℂ) = z n t from Complex.ext rfl him.symm]
    calc w n t ^ 2 = (Real.sqrt κ) ^ 2 * ((z n t).re) ^ 2 := by dsimp only [w]; ring
      _ = κ * |(z n t).re| ^ 2 := by rw [Real.sq_sqrt hκ.le, sq_abs]
      _ = κ * ‖ψ t n‖ ^ 2 := by rw [hz_abs, hz_norm]
  have hw_lt1 : ∀ {t : ℝ}, 0 ≤ t → ∀ n : ℤ, |w n t| < 1 := fun {t} ht n ↦ by
    have hsq : w n t ^ 2 < 1 := by linarith [hw_sq_eq ht n, hψ_pt_pos ht n]
    exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
  have hw_deriv : ∀ {t : ℝ}, 0 ≤ t → ∀ n : ℤ,
      HasDerivWithinAt (w n) ((1 - w n t ^ 2) * (w (n - 1) t - w (n + 1) t)) (Ici 0) t := by
    intro t ht n
    have hψ' := isGlobalALSol_iff.mp hψ_glob
    have hd_coord : HasDerivWithinAt (fun τ ↦ ψ τ n) (alField κ (ψ t) n) (Ici 0) t :=
      ((alCoordCLM n).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t
        (hψ'.hasDerivWithinAt ht)
    have hexp_arg : HasDerivAt (fun τ : ℝ ↦ 2 * I * (τ : ℂ)) (2 * I) t := by
      simpa only [id_eq, Complex.ofReal_one, mul_one] using
        (hasDerivAt_id' t).ofReal_comp.const_mul (2 * I)
    have hexp : HasDerivWithinAt (fun τ : ℝ ↦ Complex.exp (2 * I * (τ : ℂ)))
        (2 * I * Complex.exp (2 * I * (t : ℂ))) (Ici 0) t := by
      simpa only [mul_comm] using hexp_arg.cexp.hasDerivWithinAt
    have hd_z : HasDerivWithinAt (z n)
        ((-I : ℂ) ^ n * (2 * I * Complex.exp (2 * I * (t : ℂ)) * ψ t n +
          Complex.exp (2 * I * (t : ℂ)) * alField κ (ψ t) n)) (Ici 0) t := by
      simpa only [z, mul_assoc] using (hexp.fun_mul hd_coord).const_mul ((-I : ℂ) ^ n)
    have hd_w : HasDerivWithinAt (w n)
        (Real.sqrt κ * ((-I : ℂ) ^ n * (2 * I * Complex.exp (2 * I * (t : ℂ)) * ψ t n +
          Complex.exp (2 * I * (t : ℂ)) * alField κ (ψ t) n)).re) (Ici 0) t :=
      (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t hd_z).const_mul (Real.sqrt κ)
    refine hd_w.congr_deriv ?_
    apply Complex.ofReal_injective
    have hpow_p : (-I : ℂ) ^ (n + 1) = (-I : ℂ) ^ n * (-I : ℂ) := by
      rw [zpow_add₀ (by simp), zpow_one]
    have hpow_m : (-I : ℂ) ^ (n - 1) = (-I : ℂ) ^ n * I := by
      rw [sub_eq_add_neg, zpow_add₀ (by simp), zpow_neg_one]
      congr 1; apply inv_eq_of_mul_eq_one_right; simp
    have hI2 : I ^ 2 = (-1 : ℂ) := Complex.I_sq
    have hsub1 : (-I : ℂ) ^ n * Complex.exp (2 * I * (t : ℂ)) * ψ t (n + 1) =
        I * z (n + 1) t := by
      dsimp only [z]; rw [hpow_p]
      calc (-I : ℂ) ^ n * Complex.exp (2 * I * (t : ℂ)) * ψ t (n + 1)
        _ = -(I ^ 2) * ((-I : ℂ) ^ n * Complex.exp (2 * I * (t : ℂ)) * ψ t (n + 1)) := by
            rw [hI2]; ring
        _ = I * ((-I : ℂ) ^ n * (-I : ℂ) * Complex.exp (2 * I * (t : ℂ)) * ψ t (n + 1)) := by
            ring
    have hsub2 : (-I : ℂ) ^ n * Complex.exp (2 * I * (t : ℂ)) * ψ t (n - 1) =
        -I * z (n - 1) t := by
      dsimp only [z]; rw [hpow_m]
      calc (-I : ℂ) ^ n * Complex.exp (2 * I * (t : ℂ)) * ψ t (n - 1)
        _ = -(I ^ 2) * ((-I : ℂ) ^ n * Complex.exp (2 * I * (t : ℂ)) * ψ t (n - 1)) := by
            rw [hI2]; ring
        _ = -I * ((-I : ℂ) ^ n * I * Complex.exp (2 * I * (t : ℂ)) * ψ t (n - 1)) := by ring
    have hre_eq :
        ((((-I : ℂ) ^ n * (2 * I * Complex.exp (2 * I * (t : ℂ)) * ψ t n +
          Complex.exp (2 * I * (t : ℂ)) * alField κ (ψ t) n)).re : ℝ) : ℂ) =
        (-I : ℂ) ^ n * (2 * I * Complex.exp (2 * I * (t : ℂ)) * ψ t n +
          Complex.exp (2 * I * (t : ℂ)) * alField κ (ψ t) n) := by
      rw [alField_apply]
      have hrhs_c : (-I : ℂ) ^ n * (2 * I * Complex.exp (2 * I * (t : ℂ)) * ψ t n +
            Complex.exp (2 * I * (t : ℂ)) *
              (I * (ψ t (n + 1) - 2 * ψ t n + ψ t (n - 1)) -
                I * (κ : ℂ) * ((ψ t (n + 1) + ψ t (n - 1)) * ((‖ψ t n‖ ^ 2 : ℝ) : ℂ)))) =
          ((1 - (κ * ‖ψ t n‖ ^ 2 : ℝ) : ℝ) : ℂ) * (z (n - 1) t - z (n + 1) t) := by
        calc (-I : ℂ) ^ n * (2 * I * Complex.exp (2 * I * (t : ℂ)) * ψ t n +
              Complex.exp (2 * I * (t : ℂ)) *
                (I * (ψ t (n + 1) - 2 * ψ t n + ψ t (n - 1)) -
                  I * (κ : ℂ) * ((ψ t (n + 1) + ψ t (n - 1)) * ((‖ψ t n‖ ^ 2 : ℝ) : ℂ))))
          _ = (1 - ((κ : ℂ) * ((‖ψ t n‖ ^ 2 : ℝ) : ℂ))) *
                (I * ((-I : ℂ) ^ n * Complex.exp (2 * I * (t : ℂ)) * ψ t (n + 1)) +
                 I * ((-I : ℂ) ^ n * Complex.exp (2 * I * (t : ℂ)) * ψ t (n - 1))) := by ring
          _ = ((1 - (κ * ‖ψ t n‖ ^ 2 : ℝ) : ℝ) : ℂ) *
                (I * (I * z (n + 1) t) + I * (-I * z (n - 1) t)) := by
              rw [hsub1, hsub2]; push_cast; ring
          _ = ((1 - (κ * ‖ψ t n‖ ^ 2 : ℝ) : ℝ) : ℂ) * (z (n - 1) t - z (n + 1) t) := by
              have h1 : I * (I * z (n + 1) t) = -z (n + 1) t := by
                rw [← mul_assoc, ← sq, hI2]; ring
              have h2 : I * (-I * z (n - 1) t) = z (n - 1) t := by
                calc I * (-I * z (n - 1) t) = -(I ^ 2) * z (n - 1) t := by ring
                  _ = z (n - 1) t := by rw [hI2]; ring
              rw [h1, h2]; ring
      have hz_real : ∀ m : ℤ, ((z m t).re : ℂ) = z m t :=
        fun m ↦ Complex.ext rfl (h_im0 ht m).symm
      have him_zero :
          (((1 - (κ * ‖ψ t n‖ ^ 2 : ℝ) : ℝ) : ℂ) * (z (n - 1) t - z (n + 1) t)).im = 0 := by
        rw [← hz_real (n - 1), ← hz_real (n + 1)]
        norm_cast
      rw [hrhs_c]
      exact Complex.ext rfl him_zero.symm
    push_cast
    rw [hre_eq]
    have h1 : (Real.sqrt κ : ℂ) *
        ((-I : ℂ) ^ n * (2 * I * Complex.exp (2 * I * (t : ℂ)) * ψ t n +
          Complex.exp (2 * I * (t : ℂ)) * alField κ (ψ t) n)) =
        (1 - (κ : ℂ) * ((‖ψ t n‖ ^ 2 : ℝ) : ℂ)) *
          ((Real.sqrt κ : ℂ) * z (n - 1) t - (Real.sqrt κ : ℂ) * z (n + 1) t) := by
      rw [alField_apply]
      calc (Real.sqrt κ : ℂ) *
            ((-I : ℂ) ^ n * (2 * I * Complex.exp (2 * I * (t : ℂ)) * ψ t n +
              Complex.exp (2 * I * (t : ℂ)) *
                (I * (ψ t (n + 1) - 2 * ψ t n + ψ t (n - 1)) -
                  I * (κ : ℂ) * ((ψ t (n + 1) + ψ t (n - 1)) * ((‖ψ t n‖ ^ 2 : ℝ) : ℂ)))))
        _ = (1 - (κ : ℂ) * ((‖ψ t n‖ ^ 2 : ℝ) : ℂ)) * (Real.sqrt κ : ℂ) *
              (I * (I * z (n + 1) t) + I * (-I * z (n - 1) t)) := by
            rw [← hsub1, ← hsub2]; ring
        _ = (1 - (κ : ℂ) * ((‖ψ t n‖ ^ 2 : ℝ) : ℂ)) *
              ((Real.sqrt κ : ℂ) * z (n - 1) t - (Real.sqrt κ : ℂ) * z (n + 1) t) := by
            have ha1 : I * (I * z (n + 1) t) = -z (n + 1) t := by
              rw [← mul_assoc, ← sq, hI2]; ring
            have ha2 : I * (-I * z (n - 1) t) = z (n - 1) t := by
              calc I * (-I * z (n - 1) t) = -(I ^ 2) * z (n - 1) t := by ring
                _ = z (n - 1) t := by rw [hI2]; ring
            rw [ha1, ha2]; ring
    rw [h1, ← hw_eq ht (n - 1), ← hw_eq ht (n + 1), ← Complex.ofReal_mul, ← hw_sq_eq ht n]
    push_cast; ring
  have hw0_zero : w 0 0 = Real.sqrt (1 - δ) := by
    dsimp only [w, z]
    rw [(isGlobalALSol_iff.mp hψ_glob).apply_zero, hψ₀_apply 0]
    simp only [↓reduceIte, zpow_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
      Complex.ofReal_re]
    rw [← Real.sqrt_mul hκ.le, mul_div_cancel₀ _ hκ.ne']
  have hwn_zero : ∀ n : ℤ, n ≠ 0 → w n 0 = 0 := fun n hn ↦ by
    dsimp only [w, z]
    rw [(isGlobalALSol_iff.mp hψ_glob).apply_zero, hψ₀_apply n,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hn), mul_zero, Complex.zero_re, mul_zero]
  have hw_neg : ∀ {t : ℝ}, 0 ≤ t → ∀ k : ℤ, w (-k) t = (-1 : ℝ) ^ k * w k t :=
    fun {t} ht k ↦ by
      have hpow_neg : (-I : ℂ) ^ (-k) = (-1 : ℂ) ^ k * (-I : ℂ) ^ k := by
        have hinv : (-I : ℂ)⁻¹ = (-1 : ℂ) * (-I : ℂ) := by
          apply inv_eq_of_mul_eq_one_right
          calc (-I : ℂ) * ((-1 : ℂ) * (-I : ℂ)) = -(I ^ 2) := by ring
            _ = 1 := by rw [Complex.I_sq]; ring
        rw [zpow_neg, ← inv_zpow, hinv, mul_zpow]
      have hz_neg : z (-k) t = (((-1 : ℝ) ^ k : ℝ) : ℂ) * z k t := by
        dsimp only [z]
        rw [hpow_neg, h_refl ht k]
        push_cast; ring
      dsimp only [w]
      rw [hz_neg, Complex.re_ofReal_mul]
      ring
  have hw_l2_le : ∀ {t : ℝ}, 0 ≤ t → ∀ S : Finset ℤ, ∑ n ∈ S, w n t ^ 2 ≤ C :=
    fun {t} ht S ↦ by
      have h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
      have hsum_sq : Summable (fun n : ℤ ↦ ‖ψ t n‖ ^ 2) := by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using (lp.memℓp (ψ t)).summable h2
      have hfin_le : ∑ n ∈ S, ‖ψ t n‖ ^ 2 ≤ ‖ψ t‖ ^ 2 := by
        rw [← dnlsPower_eq_norm_sq, dnlsPower_def]
        exact hsum_sq.sum_le_tsum S (fun _ _ ↦ sq_nonneg _)
      calc ∑ n ∈ S, w n t ^ 2
        _ = ∑ n ∈ S, κ * ‖ψ t n‖ ^ 2 := Finset.sum_congr rfl fun n _ ↦ hw_sq_eq ht n
        _ = κ * ∑ n ∈ S, ‖ψ t n‖ ^ 2 := (Finset.mul_sum _ _ _).symm
        _ ≤ κ * ‖ψ t‖ ^ 2 := mul_le_mul_of_nonneg_left hfin_le hκ.le
        _ ≤ κ * (C / κ) := mul_le_mul_of_nonneg_left (hψ_bound ht) hκ.le
        _ = C := mul_div_cancel₀ C hκ.ne'
  have hmod_zero : alModPower κ ψ₀ = Real.log δ := by
    rw [alModPower_def]
    have hsingle : ∀ n : ℤ, n ≠ 0 → Real.log (1 - κ * ‖ψ₀ n‖ ^ 2) = 0 := fun n hn ↦ by
      rw [hψ₀_apply n, ite_eq_right_iff.mpr (fun h ↦ absurd h hn), norm_zero,
        zero_pow two_ne_zero, mul_zero, sub_zero, Real.log_one]
    rw [tsum_eq_single (0 : ℤ) hsingle]
    simp only [hψ₀_apply 0, ↓reduceIte, Complex.norm_real, Real.norm_of_nonneg ha_pos.le, ha_sq]
    rw [mul_div_cancel₀ _ hκ.ne']
    ring_nf
  have hmod_T : ∑' n : ℤ, Real.log (1 - w n T ^ 2) = Real.log δ := by
    have hc := hmod T hT_pos.le
    rw [hmod_zero, alModPower_def] at hc
    calc ∑' n : ℤ, Real.log (1 - w n T ^ 2)
      _ = ∑' n : ℤ, Real.log (1 - κ * ‖ψ T n‖ ^ 2) :=
          tsum_congr fun n ↦ by rw [hw_sq_eq hT_pos.le n]
      _ = Real.log δ := hc
  exact al_bound3_contradiction_of_real_system hC hL_pos hL_ge rfl hδ_pos le_rfl
    w hw_lt1 hw_deriv hw0_zero hwn_zero hw_neg hw_l2_le hmod_T

end

end Papers.arxiv_2303_02383
