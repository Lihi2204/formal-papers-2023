module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Jinbing Chen and Dmitry E. Pelinovsky, "Rogue waves arising on the standing periodic waves in
   the Ablowitz-Ladik equation", arXiv:2303.17052 (v1), https://arxiv.org/abs/2303.17052v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_2303_17052.BandSpectra
public import Papers.arxiv_2303_17052.DispersionAndRoots
public import Papers.arxiv_2303_17052.LaxPair
public import Papers.arxiv_2303_17052.SpectralStability
public import Papers.arxiv_2303_17052.StandingWaves
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Complex.Sqrt

/-!
# Band-Endpoint Spectrum Membership and Root Branch Data

Formalizes band-endpoint membership in the $\ell^\infty(\mathbb{Z})$ Lax spectrum and
zero-eigenvalue spectral stability spectrum for the dnoidal and cnoidal standing periodic waves
(`ALwaves.tex` Sections 4.2--4.3):

* `mem_laxSpectrum_of_bounded_static`: any nonzero $\lambda$ admitting a bounded nontrivial static
  separated Lax solution lies in `laxSpectrum U`.
* `dnoidalEndpoints_mem_laxSpectrum`: all eight band-endpoint roots
  $\{\pm \lambda_1, \pm \lambda_1^{-1}, \pm \lambda_2, \pm \lambda_2^{-1}\}$ belong to the Lax
  spectrum of the dnoidal standing wave.
* `cnoidalEndpoints_mem_laxSpectrum`: all eight band-endpoint roots
  $\{\pm \lambda_1, \pm \lambda_1^{-1}, \pm \bar{\lambda}_1, \pm \bar{\lambda}_1^{-1}\}$ belong
  to the Lax spectrum of the cnoidal standing wave.
* `zero_mem_stabilitySpectrum_dnoidal` and `zero_mem_stabilitySpectrum_cnoidal`: zero spectral
  stability eigenvalues ($\Lambda = 0$) generated via Corollary `\ref{cor-squared-eigenfunction}`.
* `dnoidalEndpoints_branch_data` and `cnoidalEndpoints_branch_data`: unified branch-sign,
  root-frequency, and non-degeneracy data across all eight roots of $P(\lambda)$.

## Main declarations

* `Papers.arxiv_2303_17052.mem_laxSpectrum_of_bounded_static`
* `Papers.arxiv_2303_17052.dnoidalEndpoints_mem_laxSpectrum`
* `Papers.arxiv_2303_17052.cnoidalEndpoints_mem_laxSpectrum`
* `Papers.arxiv_2303_17052.zero_mem_stabilitySpectrum_dnoidal`
* `Papers.arxiv_2303_17052.zero_mem_stabilitySpectrum_cnoidal`
* `Papers.arxiv_2303_17052.dnoidalEndpoints_branch_data`
* `Papers.arxiv_2303_17052.cnoidalEndpoints_branch_data`

## Source correspondence

* `ALwaves.tex` Sections 4.2--4.3 (`\eqref{3-1-0}`--`\eqref{3-1-2}`, `\eqref{3-2-2-0}`,
  `\eqref{3-2-2}`, Figures `\ref{fig-1}` and `\ref{fig-2}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_17052

open Complex Real TauCeti.Real
open scoped ENNReal

private theorem memℓp_top_of_bound {f : ℤ → ℂ} {C : ℝ} (hC : ∀ n : ℤ, ‖f n‖ ≤ C) :
    Memℓp f ⊤ :=
  memℓp_infty ⟨C, by rintro _ ⟨n, rfl⟩; exact hC n⟩

/-- Any nonzero $\lambda$ admitting a bounded nontrivial static separated Lax solution belongs to
the $\ell^\infty(\mathbb{Z})$ Lax spectrum `laxSpectrum U`. -/
theorem mem_laxSpectrum_of_bounded_static {U : ℤ → ℂ} {ω : ℝ} {lam : ℂ} (hlam : lam ≠ 0)
    {P Q : ℤ → ℂ} (hstat : IsStaticSeparatedLaxSolution U ω lam P Q)
    (hnt : ∃ n₀ : ℤ, P n₀ ≠ 0 ∨ Q n₀ ≠ 0)
    {C : ℝ} (hbdP : ∀ n : ℤ, ‖P n‖ ≤ C) (hbdQ : ∀ n : ℤ, ‖Q n‖ ≤ C) :
    lam ∈ laxSpectrum U := by
  rw [mem_laxSpectrum_iff]
  exact ⟨hlam, P, Q, hnt, memℓp_top_of_bound hbdP, memℓp_top_of_bound hbdQ,
    ((isStaticSeparatedLaxSolution_iff U ω lam P Q).1 hstat).1⟩

private theorem bounded_canonicalStaticEigen_of_bounded_profile {U : ℤ → ℂ} {ω : ℝ} {lam : ℂ}
    {σ1 : ℤ} (hU : IsStandingWaveProfile U ω) (hF0 : conservedF0 U 0 = 0) (hlam : lam ≠ 0)
    (hσ : σ1 = 1 ∨ σ1 = -1)
    (hω : (ω : ℂ) = 1 / 2 * (lam ^ 2 + lam⁻¹ ^ 2) +
      (σ1 : ℂ) * ((conservedF1 U ω 0 : ℂ)).sqrt)
    {A : ℝ} (hA : ∀ n : ℤ, ‖U n‖ ≤ A) :
    ∃ C : ℝ,
      (∀ n : ℤ, ‖canonicalStaticEigenP U ω lam σ1 n‖ ≤ C) ∧
      (∀ n : ℤ, ‖canonicalStaticEigenQ U ω lam σ1 n‖ ≤ C) := by
  have hspec := (canonicalStaticEigen_spec hU hF0 hlam hσ hω).2
  set C : ℝ := 1 + (‖lam‖ + ‖lam⁻¹‖) * A
  have hAnn : 0 ≤ A := (norm_nonneg (U 0)).trans (hA 0)
  have hC_ge : 0 ≤ (‖lam‖ + ‖lam⁻¹‖) * A :=
    mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) hAnn
  have hC1 : 1 ≤ C := by dsimp only [C]; linarith
  refine ⟨C, fun n ↦ ?_, fun n ↦ ?_⟩
  · have hP2 : canonicalStaticEigenP U ω lam σ1 n ^ 2 = lam * U n - lam⁻¹ * U (n - 1) :=
      (hspec n).1
    have hnorm_sq : ‖canonicalStaticEigenP U ω lam σ1 n‖ ^ 2 ≤ C := by
      rw [← norm_pow, hP2]
      calc ‖lam * U n - lam⁻¹ * U (n - 1)‖
          ≤ ‖lam * U n‖ + ‖lam⁻¹ * U (n - 1)‖ := norm_sub_le _ _
        _ = ‖lam‖ * ‖U n‖ + ‖lam⁻¹‖ * ‖U (n - 1)‖ := by rw [norm_mul, norm_mul]
        _ ≤ ‖lam‖ * A + ‖lam⁻¹‖ * A := by
            gcongr
            · exact hA n
            · exact hA (n - 1)
        _ ≤ C := by dsimp only [C]; linarith
    nlinarith [norm_nonneg (canonicalStaticEigenP U ω lam σ1 n)]
  · have hQ2 : canonicalStaticEigenQ U ω lam σ1 n ^ 2 =
        lam * starRingEnd ℂ (U (n - 1)) - lam⁻¹ * starRingEnd ℂ (U n) := (hspec n).2.1
    have hnorm_sq : ‖canonicalStaticEigenQ U ω lam σ1 n‖ ^ 2 ≤ C := by
      rw [← norm_pow, hQ2]
      calc ‖lam * starRingEnd ℂ (U (n - 1)) - lam⁻¹ * starRingEnd ℂ (U n)‖
          ≤ ‖lam * starRingEnd ℂ (U (n - 1))‖ + ‖lam⁻¹ * starRingEnd ℂ (U n)‖ := norm_sub_le _ _
        _ = ‖lam‖ * ‖U (n - 1)‖ + ‖lam⁻¹‖ * ‖U n‖ := by
            rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
        _ ≤ ‖lam‖ * A + ‖lam⁻¹‖ * A := by
            gcongr
            · exact hA (n - 1)
            · exact hA n
        _ ≤ C := by dsimp only [C]; linarith
    nlinarith [norm_nonneg (canonicalStaticEigenQ U ω lam σ1 n)]

private theorem norm_dnoidalProfile_le {α k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (hα0 : 0 < α) (hαK : α < legendreK k) (n : ℤ) :
    ‖(dnoidalProfile α k n : ℂ)‖ ≤ jacobiSn k α / jacobiCn k α := by
  obtain ⟨hsn0, _, hcn0, _, _, _⟩ := jacobiElliptic_bounds_Ioo_legendreK hk0 hk1 hα0 hαK
  have hk2 : k ^ 2 < 1 := by nlinarith
  have hdn_le : jacobiDn k (α * n) ≤ 1 := by
    have hsq : jacobiDn k (α * n) ^ 2 ≤ 1 := by
      rw [jacobiDn_sq hk2.le (α * n)]
      nlinarith [sq_nonneg (k * jacobiSn k (α * n))]
    nlinarith [jacobiDn_pos hk2 (α * n)]
  rw [Complex.norm_real, Real.norm_of_nonneg (dnoidalProfile_pos hk0 hk1 hα0 hαK n).le,
    dnoidalProfile_def]
  exact mul_le_of_le_one_right (div_nonneg hsn0.le hcn0.le) hdn_le

private theorem norm_cnoidalProfile_le {α k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (hα0 : 0 < α) (hα2K : α < 2 * legendreK k) (n : ℤ) :
    ‖(cnoidalProfile α k n : ℂ)‖ ≤ k * jacobiSn k α / jacobiDn k α := by
  obtain ⟨hsn0, hdn0⟩ := jacobiElliptic_pos_Ioo_two_mul_legendreK hk1 hk0.le hα0 hα2K
  have hcn_abs : |jacobiCn k (α * n)| ≤ 1 := by
    rw [jacobiCn_def]
    exact Real.abs_cos_le_one _
  rw [Complex.norm_real, Real.norm_eq_abs, cnoidalProfile_def, abs_mul,
    abs_of_nonneg (div_nonneg (mul_nonneg hk0.le hsn0.le) hdn0.le)]
  exact mul_le_of_le_one_right (div_nonneg (mul_nonneg hk0.le hsn0.le) hdn0.le) hcn_abs

private theorem canonicalStaticEigen_ne_zero_at_zero {U : ℤ → ℂ} {ω : ℝ} {lam : ℂ} {σ1 : ℤ}
    (hU : IsStandingWaveProfile U ω) (hF0 : conservedF0 U 0 = 0) (hlam : lam ≠ 0)
    (hσ : σ1 = 1 ∨ σ1 = -1)
    (hω : (ω : ℂ) = 1 / 2 * (lam ^ 2 + lam⁻¹ ^ 2) +
      (σ1 : ℂ) * ((conservedF1 U ω 0 : ℂ)).sqrt)
    (hnondeg : lam * U 0 - lam⁻¹ * U (-1) ≠ 0 ∨
      lam * starRingEnd ℂ (U (-1)) - lam⁻¹ * starRingEnd ℂ (U 0) ≠ 0) :
    canonicalStaticEigenP U ω lam σ1 0 ≠ 0 ∨ canonicalStaticEigenQ U ω lam σ1 0 ≠ 0 := by
  have hpos := canonicalStaticEigen_normSq_add_pos hU hF0 hlam hσ hω hnondeg 0
  by_contra hboth
  push Not at hboth
  simp only [hboth.1, hboth.2, map_zero, add_zero, lt_self_iff_false] at hpos

/-- Unified branch, root-frequency, and non-degeneracy data for all eight dnoidal
band-endpoint roots $\{\pm \lambda_1, \pm \lambda_1^{-1}, \pm \lambda_2, \pm \lambda_2^{-1}\}$. -/
theorem dnoidalEndpoints_branch_data {α k r : ℝ} {σ1 : ℤ}
    (hk0 : 0 < k) (hk1 : k < 1) (hα0 : 0 < α) (hαK : α < legendreK k)
    (hr_mem : r ∈ ([dnoidalRoot1 α k, -dnoidalRoot1 α k, (dnoidalRoot1 α k)⁻¹,
        -(dnoidalRoot1 α k)⁻¹,
      dnoidalRoot2 α k, -dnoidalRoot2 α k, (dnoidalRoot2 α k)⁻¹,
        -(dnoidalRoot2 α k)⁻¹] : List ℝ))
    (hσ : (r = dnoidalRoot1 α k ∨ r = -dnoidalRoot1 α k ∨ r = (dnoidalRoot1 α k)⁻¹ ∨
        r = -(dnoidalRoot1 α k)⁻¹ → σ1 = -1) ∧
      (r = dnoidalRoot2 α k ∨ r = -dnoidalRoot2 α k ∨ r = (dnoidalRoot2 α k)⁻¹ ∨
        r = -(dnoidalRoot2 α k)⁻¹ → σ1 = 1)) :
    let U : ℤ → ℂ := fun m ↦ (dnoidalProfile α k m : ℂ)
    let ω : ℝ := dnoidalFreq α k
    r ≠ 0 ∧ r ^ 2 ≠ 1 ∧ (σ1 = 1 ∨ σ1 = -1) ∧
      ((ω : ℂ) = 1 / 2 * ((r : ℂ) ^ 2 + (r : ℂ)⁻¹ ^ 2) +
        (σ1 : ℂ) * ((conservedF1 U ω 0 : ℂ)).sqrt) ∧
      ((r : ℂ) * U 0 - (r : ℂ)⁻¹ * U (-1) ≠ 0 ∨
        (r : ℂ) * starRingEnd ℂ (U (-1)) - (r : ℂ)⁻¹ * starRingEnd ℂ (U 0) ≠ 0) := by
  dsimp only
  set U : ℤ → ℂ := fun m ↦ (dnoidalProfile α k m : ℂ)
  obtain ⟨hr1_pos, hr1_lt_r2, hr2_lt_1, _, _⟩ := dnoidalRoots_strict_order hk0 hk1 hα0 hαK
  have hr2_pos : 0 < dnoidalRoot2 α k := hr1_pos.trans hr1_lt_r2
  have hω1 := dnoidalRoot1_omega_relation hk0 hk1 hα0 hαK
  have hω2 := dnoidalRoot2_omega_relation hk0 hk1 hα0 hαK
  have hnondeg_all : ∀ {x : ℝ}, x ≠ 0 → x ^ 2 ≠ 1 →
      (x : ℂ) * U 0 - (x : ℂ)⁻¹ * U (-1) ≠ 0 ∨
      (x : ℂ) * starRingEnd ℂ (U (-1)) - (x : ℂ)⁻¹ * starRingEnd ℂ (U 0) ≠ 0 := by
    intro x hx _
    have hA_ne_or_B_ne :
        x * dnoidalProfile α k 0 - x⁻¹ * dnoidalProfile α k (-1) ≠ 0 ∨
        x * dnoidalProfile α k (-1) - x⁻¹ * dnoidalProfile α k 0 ≠ 0 := by
      by_contra hboth
      push Not at hboth
      have h1 : x ^ 2 * dnoidalProfile α k 0 = dnoidalProfile α k (-1) := by
        have := congrArg (x * ·) hboth.1; field_simp [hx] at this; linarith
      have h2 : x ^ 2 * dnoidalProfile α k (-1) = dnoidalProfile α k 0 := by
        have := congrArg (x * ·) hboth.2; field_simp [hx] at this; linarith
      have hUm1_lt : dnoidalProfile α k (-1) < dnoidalProfile α k 0 := by
        simp only [dnoidalProfile_def, Int.cast_neg, Int.cast_one, mul_neg, mul_one, jacobiDn_neg,
          Int.cast_zero, mul_zero, jacobiDn_zero]
        obtain ⟨hsn0, _, hcn0, _, _, _⟩ := jacobiElliptic_bounds_Ioo_legendreK hk0 hk1 hα0 hαK
        nlinarith [div_pos hsn0 hcn0]
      have hU0_pos : 0 < dnoidalProfile α k 0 := dnoidalProfile_pos hk0 hk1 hα0 hαK 0
      nlinarith [sq_nonneg x]
    rcases hA_ne_or_B_ne with hA | hB
    · exact Or.inl (by simpa only [U, ← ofReal_inv, ← ofReal_mul, ← ofReal_sub]
        using ofReal_ne_zero.2 hA)
    · exact Or.inr (by simpa only [U, conj_ofReal, ← ofReal_inv, ← ofReal_mul, ← ofReal_sub]
        using ofReal_ne_zero.2 hB)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr_mem
  rcases hr_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hσ.1 (Or.inl rfl)]
    exact ⟨hr1_pos.ne', by nlinarith, Or.inr rfl, hω1, dnoidalRoot1_nondeg hk0 hk1 hα0 hαK⟩
  · rw [hσ.1 (Or.inr (Or.inl rfl))]
    exact ⟨neg_ne_zero.2 hr1_pos.ne', by nlinarith, Or.inr rfl,
      by simpa only [ofReal_neg, neg_sq, inv_neg] using hω1,
      hnondeg_all (neg_ne_zero.2 hr1_pos.ne') (by nlinarith)⟩
  · rw [hσ.1 (Or.inr (Or.inr (Or.inl rfl)))]
    have hne := inv_ne_zero hr1_pos.ne'
    have hne1 : ((dnoidalRoot1 α k)⁻¹) ^ 2 ≠ 1 := fun h ↦ by
      rw [inv_pow, inv_eq_one] at h; nlinarith
    exact ⟨hne, hne1, Or.inr rfl, by simpa only [ofReal_inv, inv_inv, add_comm] using hω1,
      hnondeg_all hne hne1⟩
  · rw [hσ.1 (Or.inr (Or.inr (Or.inr rfl)))]
    have hne := neg_ne_zero.2 (inv_ne_zero hr1_pos.ne')
    have hne1 : (-(dnoidalRoot1 α k)⁻¹) ^ 2 ≠ 1 := fun h ↦ by
      rw [neg_sq, inv_pow, inv_eq_one] at h; nlinarith
    exact ⟨hne, hne1, Or.inr rfl,
      by simpa only [ofReal_neg, ofReal_inv, neg_sq, inv_neg, inv_inv, add_comm] using hω1,
      hnondeg_all hne hne1⟩
  · rw [hσ.2 (Or.inl rfl)]
    exact ⟨hr2_pos.ne', by nlinarith, Or.inl rfl, hω2, dnoidalRoot2_nondeg hk0 hk1 hα0 hαK⟩
  · rw [hσ.2 (Or.inr (Or.inl rfl))]
    exact ⟨neg_ne_zero.2 hr2_pos.ne', by nlinarith, Or.inl rfl,
      by simpa only [ofReal_neg, neg_sq, inv_neg] using hω2,
      hnondeg_all (neg_ne_zero.2 hr2_pos.ne') (by nlinarith)⟩
  · rw [hσ.2 (Or.inr (Or.inr (Or.inl rfl)))]
    have hne := inv_ne_zero hr2_pos.ne'
    have hne1 : ((dnoidalRoot2 α k)⁻¹) ^ 2 ≠ 1 := fun h ↦ by
      rw [inv_pow, inv_eq_one] at h; nlinarith
    exact ⟨hne, hne1, Or.inl rfl, by simpa only [ofReal_inv, inv_inv, add_comm] using hω2,
      hnondeg_all hne hne1⟩
  · rw [hσ.2 (Or.inr (Or.inr (Or.inr rfl)))]
    have hne := neg_ne_zero.2 (inv_ne_zero hr2_pos.ne')
    have hne1 : (-(dnoidalRoot2 α k)⁻¹) ^ 2 ≠ 1 := fun h ↦ by
      rw [neg_sq, inv_pow, inv_eq_one] at h; nlinarith
    exact ⟨hne, hne1, Or.inl rfl,
      by simpa only [ofReal_neg, ofReal_inv, neg_sq, inv_neg, inv_inv, add_comm] using hω2,
      hnondeg_all hne hne1⟩

/-- Unified branch, root-frequency, and non-degeneracy data for all eight cnoidal
band-endpoint roots $\{\pm \lambda_1, \pm \lambda_1^{-1}, \pm \bar{\lambda}_1,
\pm \bar{\lambda}_1^{-1}\}$. -/
theorem cnoidalEndpoints_branch_data {α k : ℝ} {lam : ℂ} {σ1 : ℤ}
    (hk0 : 0 < k) (hk1 : k < 1) (hα0 : 0 < α) (hα2K : α < 2 * legendreK k)
    (hlam_mem : lam ∈ ([cnoidalRoot α k, -cnoidalRoot α k, (cnoidalRoot α k)⁻¹,
        -(cnoidalRoot α k)⁻¹,
      starRingEnd ℂ (cnoidalRoot α k), -starRingEnd ℂ (cnoidalRoot α k),
      (starRingEnd ℂ (cnoidalRoot α k))⁻¹, -(starRingEnd ℂ (cnoidalRoot α k))⁻¹] : List ℂ))
    (hσ : (lam = cnoidalRoot α k ∨ lam = -cnoidalRoot α k ∨ lam = (cnoidalRoot α k)⁻¹ ∨
        lam = -(cnoidalRoot α k)⁻¹ → σ1 = 1) ∧
      (lam = starRingEnd ℂ (cnoidalRoot α k) ∨ lam = -starRingEnd ℂ (cnoidalRoot α k) ∨
        lam = (starRingEnd ℂ (cnoidalRoot α k))⁻¹ ∨
        lam = -(starRingEnd ℂ (cnoidalRoot α k))⁻¹ → σ1 = -1)) :
    let U : ℤ → ℂ := fun m ↦ (cnoidalProfile α k m : ℂ)
    let ω : ℝ := cnoidalFreq α k
    lam ≠ 0 ∧ normSq lam ≠ 1 ∧ (σ1 = 1 ∨ σ1 = -1) ∧
      ((ω : ℂ) = 1 / 2 * (lam ^ 2 + lam⁻¹ ^ 2) +
        (σ1 : ℂ) * ((conservedF1 U ω 0 : ℂ)).sqrt) ∧
      (lam * U 0 - lam⁻¹ * U (-1) ≠ 0 ∨
        lam * starRingEnd ℂ (U (-1)) - lam⁻¹ * starRingEnd ℂ (U 0) ≠ 0) := by
  dsimp only
  set U : ℤ → ℂ := fun m ↦ (cnoidalProfile α k m : ℂ)
  obtain ⟨hpos, hlt1⟩ := cnoidalRoot_norm_bounds hk0 hk1 hα0 hα2K
  have hlam1_ne : cnoidalRoot α k ≠ 0 := cnoidalRoot_ne_zero hk0 hk1 hα0 hα2K
  have hlam1b_ne : starRingEnd ℂ (cnoidalRoot α k) ≠ 0 :=
    (map_ne_zero (starRingEnd ℂ)).2 hlam1_ne
  have hnl1_lt : normSq (cnoidalRoot α k) < 1 := by rw [normSq_eq_norm_sq]; nlinarith
  have him_sq : 0 < (cnoidalRoot α k ^ 2).im := cnoidalRoot_sq_im_pos hk0 hk1 hα0 hα2K
  have hnondeg_of_im : ∀ {z : ℂ}, z ≠ 0 → (z ^ 2).im ≠ 0 →
      z * U 0 - z⁻¹ * U (-1) ≠ 0 ∨
      z * starRingEnd ℂ (U (-1)) - z⁻¹ * starRingEnd ℂ (U 0) ≠ 0 := by
    intro z hz him
    by_contra hz0
    push Not at hz0
    have hU0_pos : 0 < cnoidalProfile α k 0 := by
      obtain ⟨hsn0, hdn0⟩ := jacobiElliptic_pos_Ioo_two_mul_legendreK hk1 hk0.le hα0 hα2K
      rw [cnoidalProfile_def, Int.cast_zero, mul_zero, jacobiCn_zero, mul_one]; positivity
    have hmul := congrArg (z * ·) hz0.1
    rw [mul_zero] at hmul
    have hsq : z ^ 2 * (cnoidalProfile α k 0 : ℂ) = (cnoidalProfile α k (-1) : ℂ) := by
      field_simp [hz] at hmul; linear_combination hmul
    have him2 := congrArg Complex.im hsq
    simp only [mul_im, ofReal_re, ofReal_im, mul_zero] at him2
    exact (mul_ne_zero him hU0_pos.ne') (by linarith)
  have hω1 := cnoidalRoot_omega_relation hk0 hk1 hα0 hα2K
  have hω2 := conj_cnoidalRoot_omega_relation hk0 hk1 hα0 hα2K
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlam_mem
  rcases hlam_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hσ.1 (Or.inl rfl)]
    exact ⟨hlam1_ne, hnl1_lt.ne, Or.inl rfl, hω1, cnoidalRoot_nondeg hk0 hk1 hα0 hα2K⟩
  · rw [hσ.1 (Or.inr (Or.inl rfl))]
    exact ⟨neg_ne_zero.2 hlam1_ne, by simpa only [normSq_neg] using hnl1_lt.ne, Or.inl rfl,
      by simpa only [neg_sq, inv_neg] using hω1,
      hnondeg_of_im (neg_ne_zero.2 hlam1_ne) (by simpa only [neg_sq] using him_sq.ne')⟩
  · rw [hσ.1 (Or.inr (Or.inr (Or.inl rfl)))]
    have hne : (cnoidalRoot α k)⁻¹ ≠ 0 := inv_ne_zero hlam1_ne
    have hnl : normSq (cnoidalRoot α k)⁻¹ ≠ 1 := by
      rw [map_inv₀]; intro h; rw [inv_eq_one] at h; linarith
    have him : ((cnoidalRoot α k)⁻¹ ^ 2).im ≠ 0 := by
      rw [inv_pow, inv_im, neg_div]
      exact neg_ne_zero.2 (div_ne_zero him_sq.ne' (normSq_pos.2 (pow_ne_zero 2 hlam1_ne)).ne')
    exact ⟨hne, hnl, Or.inl rfl, by simpa only [inv_inv, add_comm] using hω1,
      hnondeg_of_im hne him⟩
  · rw [hσ.1 (Or.inr (Or.inr (Or.inr rfl)))]
    have hne : -(cnoidalRoot α k)⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero hlam1_ne)
    have hnl : normSq (-(cnoidalRoot α k)⁻¹) ≠ 1 := by
      rw [normSq_neg, map_inv₀]; intro h; rw [inv_eq_one] at h; linarith
    have him : ((-(cnoidalRoot α k)⁻¹) ^ 2).im ≠ 0 := by
      rw [neg_sq, inv_pow, inv_im, neg_div]
      exact neg_ne_zero.2 (div_ne_zero him_sq.ne' (normSq_pos.2 (pow_ne_zero 2 hlam1_ne)).ne')
    exact ⟨hne, hnl, Or.inl rfl, by simpa only [neg_sq, inv_neg, inv_inv, add_comm] using hω1,
      hnondeg_of_im hne him⟩
  · rw [hσ.2 (Or.inl rfl)]
    have hnl : normSq (starRingEnd ℂ (cnoidalRoot α k)) ≠ 1 := by
      simpa only [normSq_conj] using hnl1_lt.ne
    have him : (starRingEnd ℂ (cnoidalRoot α k) ^ 2).im ≠ 0 := by
      rw [← map_pow, conj_im]; linarith
    exact ⟨hlam1b_ne, hnl, Or.inr rfl, hω2, hnondeg_of_im hlam1b_ne him⟩
  · rw [hσ.2 (Or.inr (Or.inl rfl))]
    have hne := neg_ne_zero.2 hlam1b_ne
    have hnl : normSq (-starRingEnd ℂ (cnoidalRoot α k)) ≠ 1 := by
      simpa only [normSq_neg, normSq_conj] using hnl1_lt.ne
    have him : ((-starRingEnd ℂ (cnoidalRoot α k)) ^ 2).im ≠ 0 := by
      rw [neg_sq, ← map_pow, conj_im]; linarith
    exact ⟨hne, hnl, Or.inr rfl, by simpa only [neg_sq, inv_neg] using hω2,
      hnondeg_of_im hne him⟩
  · rw [hσ.2 (Or.inr (Or.inr (Or.inl rfl)))]
    have hne := inv_ne_zero hlam1b_ne
    have hnl : normSq (starRingEnd ℂ (cnoidalRoot α k))⁻¹ ≠ 1 := by
      rw [map_inv₀, normSq_conj]; intro h; rw [inv_eq_one] at h; linarith
    have him : ((starRingEnd ℂ (cnoidalRoot α k))⁻¹ ^ 2).im ≠ 0 := by
      rw [inv_pow, inv_im, ← map_pow, conj_im, neg_neg, normSq_conj]
      exact div_ne_zero him_sq.ne' (normSq_pos.2 (pow_ne_zero 2 hlam1_ne)).ne'
    exact ⟨hne, hnl, Or.inr rfl, by simpa only [inv_inv, add_comm] using hω2,
      hnondeg_of_im hne him⟩
  · rw [hσ.2 (Or.inr (Or.inr (Or.inr rfl)))]
    have hne := neg_ne_zero.2 (inv_ne_zero hlam1b_ne)
    have hnl : normSq (-(starRingEnd ℂ (cnoidalRoot α k))⁻¹) ≠ 1 := by
      rw [normSq_neg, map_inv₀, normSq_conj]; intro h; rw [inv_eq_one] at h; linarith
    have him : ((-(starRingEnd ℂ (cnoidalRoot α k))⁻¹) ^ 2).im ≠ 0 := by
      rw [neg_sq, inv_pow, inv_im, ← map_pow, conj_im, neg_neg, normSq_conj]
      exact div_ne_zero him_sq.ne' (normSq_pos.2 (pow_ne_zero 2 hlam1_ne)).ne'
    exact ⟨hne, hnl, Or.inr rfl, by simpa only [neg_sq, inv_neg, inv_inv, add_comm] using hω2,
      hnondeg_of_im hne him⟩

/-- All eight band-endpoint roots
$\{\pm \lambda_1, \pm \lambda_1^{-1}, \pm \lambda_2, \pm \lambda_2^{-1}\}$ of $P(\lambda)$
belong to the $\ell^\infty(\mathbb{Z})$ Lax spectrum of the dnoidal standing wave. -/
theorem dnoidalEndpoints_mem_laxSpectrum {α k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (hα0 : 0 < α) (hαK : α < legendreK k) :
    let U : ℤ → ℂ := fun m ↦ (dnoidalProfile α k m : ℂ)
    let r₁ : ℂ := (dnoidalRoot1 α k : ℂ)
    let r₂ : ℂ := (dnoidalRoot2 α k : ℂ)
    ∀ lam ∈ ([r₁, -r₁, r₁⁻¹, -r₁⁻¹, r₂, -r₂, r₂⁻¹, -r₂⁻¹] : List ℂ), lam ∈ laxSpectrum U := by
  dsimp only
  set U : ℤ → ℂ := fun m ↦ (dnoidalProfile α k m : ℂ)
  set ω : ℝ := dnoidalFreq α k
  have hprof := isStandingWaveProfile_dnoidal hk0 hk1 hα0 hαK
  have hF0 := conservedF0_dnoidal α k 0
  have hUreal : ∀ n : ℤ, starRingEnd ℂ (U n) = U n := fun n ↦ conj_ofReal _
  obtain ⟨hr1_pos, hr1_lt_r2, _, _, _⟩ := dnoidalRoots_strict_order hk0 hk1 hα0 hαK
  have hr1_ne : (dnoidalRoot1 α k : ℂ) ≠ 0 := ofReal_ne_zero.2 hr1_pos.ne'
  have hr2_ne : (dnoidalRoot2 α k : ℂ) ≠ 0 := ofReal_ne_zero.2 (hr1_pos.trans hr1_lt_r2).ne'
  have hr1_mem : (dnoidalRoot1 α k : ℂ) ∈ laxSpectrum U := by
    obtain ⟨C, hbdP, hbdQ⟩ := bounded_canonicalStaticEigen_of_bounded_profile
      hprof hF0 hr1_ne (Or.inr rfl) (dnoidalRoot1_omega_relation hk0 hk1 hα0 hαK)
      (norm_dnoidalProfile_le hk0 hk1 hα0 hαK)
    exact mem_laxSpectrum_of_bounded_static hr1_ne
      (canonicalStaticEigen_spec hprof hF0 hr1_ne (Or.inr rfl)
        (dnoidalRoot1_omega_relation hk0 hk1 hα0 hαK)).1
      ⟨0, canonicalStaticEigen_ne_zero_at_zero hprof hF0 hr1_ne (Or.inr rfl)
        (dnoidalRoot1_omega_relation hk0 hk1 hα0 hαK) (dnoidalRoot1_nondeg hk0 hk1 hα0 hαK)⟩
      hbdP hbdQ
  have hr2_mem : (dnoidalRoot2 α k : ℂ) ∈ laxSpectrum U := by
    obtain ⟨C, hbdP, hbdQ⟩ := bounded_canonicalStaticEigen_of_bounded_profile
      hprof hF0 hr2_ne (Or.inl rfl) (dnoidalRoot2_omega_relation hk0 hk1 hα0 hαK)
      (norm_dnoidalProfile_le hk0 hk1 hα0 hαK)
    exact mem_laxSpectrum_of_bounded_static hr2_ne
      (canonicalStaticEigen_spec hprof hF0 hr2_ne (Or.inl rfl)
        (dnoidalRoot2_omega_relation hk0 hk1 hα0 hαK)).1
      ⟨0, canonicalStaticEigen_ne_zero_at_zero hprof hF0 hr2_ne (Or.inl rfl)
        (dnoidalRoot2_omega_relation hk0 hk1 hα0 hαK) (dnoidalRoot2_nondeg hk0 hk1 hα0 hαK)⟩
      hbdP hbdQ
  intro lam hlam
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlam
  rcases hlam with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hr1_mem
  · exact (neg_mem_laxSpectrum_iff U _).2 hr1_mem
  · exact (inv_mem_laxSpectrum_iff hUreal _).2 hr1_mem
  · exact (neg_mem_laxSpectrum_iff U _).2 ((inv_mem_laxSpectrum_iff hUreal _).2 hr1_mem)
  · exact hr2_mem
  · exact (neg_mem_laxSpectrum_iff U _).2 hr2_mem
  · exact (inv_mem_laxSpectrum_iff hUreal _).2 hr2_mem
  · exact (neg_mem_laxSpectrum_iff U _).2 ((inv_mem_laxSpectrum_iff hUreal _).2 hr2_mem)

/-- All eight band-endpoint roots
$\{\pm \lambda_1, \pm \lambda_1^{-1}, \pm \bar{\lambda}_1, \pm \bar{\lambda}_1^{-1}\}$ of
$P(\lambda)$ belong to the $\ell^\infty(\mathbb{Z})$ Lax spectrum of the cnoidal standing wave. -/
theorem cnoidalEndpoints_mem_laxSpectrum {α k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (hα0 : 0 < α) (hα2K : α < 2 * legendreK k) :
    let U : ℤ → ℂ := fun m ↦ (cnoidalProfile α k m : ℂ)
    let lam1 : ℂ := cnoidalRoot α k
    let lam1b : ℂ := starRingEnd ℂ lam1
    ∀ lam ∈ ([lam1, -lam1, lam1⁻¹, -lam1⁻¹, lam1b, -lam1b, lam1b⁻¹, -lam1b⁻¹] : List ℂ),
      lam ∈ laxSpectrum U := by
  dsimp only
  set U : ℤ → ℂ := fun m ↦ (cnoidalProfile α k m : ℂ)
  set ω : ℝ := cnoidalFreq α k
  have hprof := isStandingWaveProfile_cnoidal hk1 hk0.le hα0 hα2K
  have hF0 := conservedF0_cnoidal α k 0
  have hUreal : ∀ n : ℤ, starRingEnd ℂ (U n) = U n := fun n ↦ conj_ofReal _
  have hlam1_ne : cnoidalRoot α k ≠ 0 := cnoidalRoot_ne_zero hk0 hk1 hα0 hα2K
  have hlam1_mem : cnoidalRoot α k ∈ laxSpectrum U := by
    obtain ⟨C, hbdP, hbdQ⟩ := bounded_canonicalStaticEigen_of_bounded_profile
      hprof hF0 hlam1_ne (Or.inl rfl) (cnoidalRoot_omega_relation hk0 hk1 hα0 hα2K)
      (norm_cnoidalProfile_le hk0 hk1 hα0 hα2K)
    exact mem_laxSpectrum_of_bounded_static hlam1_ne
      (canonicalStaticEigen_spec hprof hF0 hlam1_ne (Or.inl rfl)
        (cnoidalRoot_omega_relation hk0 hk1 hα0 hα2K)).1
      ⟨0, canonicalStaticEigen_ne_zero_at_zero hprof hF0 hlam1_ne (Or.inl rfl)
        (cnoidalRoot_omega_relation hk0 hk1 hα0 hα2K) (cnoidalRoot_nondeg hk0 hk1 hα0 hα2K)⟩
      hbdP hbdQ
  intro lam hlam
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlam
  rcases hlam with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hlam1_mem
  · exact (neg_mem_laxSpectrum_iff U _).2 hlam1_mem
  · exact (inv_mem_laxSpectrum_iff hUreal _).2 hlam1_mem
  · exact (neg_mem_laxSpectrum_iff U _).2 ((inv_mem_laxSpectrum_iff hUreal _).2 hlam1_mem)
  · exact (conj_mem_laxSpectrum_iff hUreal _).2 hlam1_mem
  · exact (neg_mem_laxSpectrum_iff U _).2 ((conj_mem_laxSpectrum_iff hUreal _).2 hlam1_mem)
  · exact (inv_mem_laxSpectrum_iff hUreal _).2 ((conj_mem_laxSpectrum_iff hUreal _).2 hlam1_mem)
  · exact (neg_mem_laxSpectrum_iff U _).2
      ((inv_mem_laxSpectrum_iff hUreal _).2 ((conj_mem_laxSpectrum_iff hUreal _).2 hlam1_mem))

private theorem zero_mem_stabilitySpectrum_of_static_root {U : ℤ → ℂ} {ω : ℝ} {lam : ℂ}
    {σ1 : ℤ} (hU : IsStandingWaveProfile U ω) (hF0 : conservedF0 U 0 = 0) (hlam : lam ≠ 0)
    (hσ : σ1 = 1 ∨ σ1 = -1)
    (hω : (ω : ℂ) = 1 / 2 * (lam ^ 2 + lam⁻¹ ^ 2) +
      (σ1 : ℂ) * ((conservedF1 U ω 0 : ℂ)).sqrt)
    {A : ℝ} (hA : ∀ n : ℤ, ‖U n‖ ≤ A)
    (hnt_V : ∃ n₀ : ℤ,
      lam * canonicalStaticEigenP U ω lam σ1 n₀ ^ 2 +
        U n₀ * canonicalStaticEigenP U ω lam σ1 n₀ *
          canonicalStaticEigenQ U ω lam σ1 n₀ ≠ 0 ∨
      -lam⁻¹ * canonicalStaticEigenQ U ω lam σ1 n₀ ^ 2 +
        starRingEnd ℂ (U n₀) * canonicalStaticEigenP U ω lam σ1 n₀ *
          canonicalStaticEigenQ U ω lam σ1 n₀ ≠ 0) :
    (0 : ℂ) ∈ stabilitySpectrum U ω := by
  obtain ⟨C, hbdP, hbdQ⟩ :=
    bounded_canonicalStaticEigen_of_bounded_profile hU hF0 hlam hσ hω hA
  have hstat := (canonicalStaticEigen_spec hU hF0 hlam hσ hω).1
  have hstab := isSpectralStabilityEigenfunction_zero_of_static hU hlam hstat
  have hCnn : 0 ≤ C := (norm_nonneg _).trans (hbdP 0)
  have hAnn : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hbdV : ∀ n : ℤ,
      ‖lam * canonicalStaticEigenP U ω lam σ1 n ^ 2 +
        U n * canonicalStaticEigenP U ω lam σ1 n * canonicalStaticEigenQ U ω lam σ1 n‖ ≤
        ‖lam‖ * C ^ 2 + A * C * C := fun n ↦ by
    calc ‖lam * canonicalStaticEigenP U ω lam σ1 n ^ 2 +
            U n * canonicalStaticEigenP U ω lam σ1 n * canonicalStaticEigenQ U ω lam σ1 n‖
        ≤ ‖lam * canonicalStaticEigenP U ω lam σ1 n ^ 2‖ +
          ‖U n * canonicalStaticEigenP U ω lam σ1 n * canonicalStaticEigenQ U ω lam σ1 n‖ :=
            norm_add_le _ _
      _ = ‖lam‖ * ‖canonicalStaticEigenP U ω lam σ1 n‖ ^ 2 +
          ‖U n‖ * ‖canonicalStaticEigenP U ω lam σ1 n‖ *
            ‖canonicalStaticEigenQ U ω lam σ1 n‖ := by simp only [norm_mul, norm_pow]
      _ ≤ ‖lam‖ * C ^ 2 + A * C * C := by
          gcongr <;> [exact hbdP n; exact hA n; exact hbdP n; exact hbdQ n]
  have hbdVt : ∀ n : ℤ,
      ‖-lam⁻¹ * canonicalStaticEigenQ U ω lam σ1 n ^ 2 +
        starRingEnd ℂ (U n) * canonicalStaticEigenP U ω lam σ1 n *
          canonicalStaticEigenQ U ω lam σ1 n‖ ≤
        ‖lam⁻¹‖ * C ^ 2 + A * C * C := fun n ↦ by
    calc ‖-lam⁻¹ * canonicalStaticEigenQ U ω lam σ1 n ^ 2 +
            starRingEnd ℂ (U n) * canonicalStaticEigenP U ω lam σ1 n *
              canonicalStaticEigenQ U ω lam σ1 n‖
        ≤ ‖-lam⁻¹ * canonicalStaticEigenQ U ω lam σ1 n ^ 2‖ +
          ‖starRingEnd ℂ (U n) * canonicalStaticEigenP U ω lam σ1 n *
            canonicalStaticEigenQ U ω lam σ1 n‖ := norm_add_le _ _
      _ = ‖lam⁻¹‖ * ‖canonicalStaticEigenQ U ω lam σ1 n‖ ^ 2 +
          ‖U n‖ * ‖canonicalStaticEigenP U ω lam σ1 n‖ *
            ‖canonicalStaticEigenQ U ω lam σ1 n‖ := by
          simp only [norm_mul, norm_neg, norm_pow, Complex.norm_conj]
      _ ≤ ‖lam⁻¹‖ * C ^ 2 + A * C * C := by
          gcongr <;> [exact hbdQ n; exact hA n; exact hbdP n; exact hbdQ n]
  rw [mem_stabilitySpectrum_iff]
  exact ⟨_, _, hnt_V, memℓp_top_of_bound hbdV, memℓp_top_of_bound hbdVt, hstab⟩

/-- Zero belongs to the $\ell^\infty(\mathbb{Z})$ stability spectrum of the dnoidal wave. -/
theorem zero_mem_stabilitySpectrum_dnoidal {α k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (hα0 : 0 < α) (hαK : α < legendreK k) :
    (0 : ℂ) ∈ stabilitySpectrum
      (fun m ↦ (dnoidalProfile α k m : ℂ)) (dnoidalFreq α k) := by
  set U : ℤ → ℂ := fun m ↦ (dnoidalProfile α k m : ℂ)
  set ω : ℝ := dnoidalFreq α k
  set r₁ : ℂ := (dnoidalRoot1 α k : ℂ)
  obtain ⟨hr1_pos, _, _, _, _⟩ := dnoidalRoots_strict_order hk0 hk1 hα0 hαK
  have hr1_ne : r₁ ≠ 0 := ofReal_ne_zero.2 hr1_pos.ne'
  have hprof := isStandingWaveProfile_dnoidal hk0 hk1 hα0 hαK
  have hF0 := conservedF0_dnoidal α k 0
  have hω := dnoidalRoot1_omega_relation hk0 hk1 hα0 hαK
  have hspec := (canonicalStaticEigen_spec hprof hF0 hr1_ne (Or.inr rfl) hω).2 0
  have hsF1 := sqrt_conservedF1_dnoidal hk0 hk1 hα0 hαK
  obtain ⟨hsn0, _, hcn0, _, hdn_low, _⟩ := jacobiElliptic_bounds_Ioo_legendreK hk0 hk1 hα0 hαK
  have hnt :
      r₁ * canonicalStaticEigenP U ω r₁ (-1) 0 ^ 2 +
        U 0 * canonicalStaticEigenP U ω r₁ (-1) 0 *
          canonicalStaticEigenQ U ω r₁ (-1) 0 ≠ 0 ∨
      -r₁⁻¹ * canonicalStaticEigenQ U ω r₁ (-1) 0 ^ 2 +
        starRingEnd ℂ (U 0) * canonicalStaticEigenP U ω r₁ (-1) 0 *
          canonicalStaticEigenQ U ω r₁ (-1) 0 ≠ 0 := by
    left
    have hP0 := hspec.1
    have hPQ0 := hspec.2.2
    simp only [zero_sub] at hP0 hPQ0
    have hU0_r : dnoidalProfile α k 0 = jacobiSn k α / jacobiCn k α := by
      simp [dnoidalProfile_def, jacobiDn_zero]
    have hUm1_r : dnoidalProfile α k (-1) = jacobiSn k α / jacobiCn k α * jacobiDn k α := by
      simp [dnoidalProfile_def, jacobiDn_neg]
    have hr1_sq := dnoidalRoot1_sq hk0 hk1 hα0 hαK
    have hreal_val :
        dnoidalRoot1 α k ^ 2 * (jacobiSn k α / jacobiCn k α) -
          (jacobiSn k α / jacobiCn k α * jacobiDn k α) -
          Real.sqrt (1 - k ^ 2) * (jacobiSn k α / jacobiCn k α) ^ 2 *
            (jacobiSn k α / jacobiCn k α) -
          (jacobiSn k α / jacobiCn k α) ^ 2 *
            (jacobiSn k α / jacobiCn k α * jacobiDn k α) < 0 := by
      have hsub :
          dnoidalRoot1 α k ^ 2 * (jacobiSn k α / jacobiCn k α) -
            (jacobiSn k α / jacobiCn k α * jacobiDn k α) -
            Real.sqrt (1 - k ^ 2) * (jacobiSn k α / jacobiCn k α) ^ 2 *
              (jacobiSn k α / jacobiCn k α) -
            (jacobiSn k α / jacobiCn k α) ^ 2 *
              (jacobiSn k α / jacobiCn k α * jacobiDn k α) =
          -(jacobiSn k α ^ 2 / jacobiCn k α ^ 3) *
            (Real.sqrt (1 - k ^ 2) + jacobiDn k α) := by
        rw [hr1_sq]
        have hsc : jacobiCn k α ^ 2 = 1 - jacobiSn k α ^ 2 := by
          linarith [jacobiSn_sq_add_jacobiCn_sq k α]
        have hcn_ne : jacobiCn k α ≠ 0 := hcn0.ne'
        field_simp [hcn_ne]; rw [hsc]; ring
      rw [hsub]
      have hk_comp_pos : 0 < Real.sqrt (1 - k ^ 2) := Real.sqrt_pos.2 (by nlinarith)
      have hdn_pos : 0 < jacobiDn k α := hk_comp_pos.trans hdn_low
      have hfac : 0 < Real.sqrt (1 - k ^ 2) + jacobiDn k α := by positivity
      have hamp : 0 < jacobiSn k α ^ 2 / jacobiCn k α ^ 3 :=
        div_pos (sq_pos_of_pos hsn0) (pow_pos hcn0 3)
      nlinarith
    have hV0_eq :
        r₁ * canonicalStaticEigenP U ω r₁ (-1) 0 ^ 2 +
          U 0 * canonicalStaticEigenP U ω r₁ (-1) 0 *
            canonicalStaticEigenQ U ω r₁ (-1) 0 =
        ((dnoidalRoot1 α k ^ 2 * (jacobiSn k α / jacobiCn k α) -
            (jacobiSn k α / jacobiCn k α * jacobiDn k α) -
            Real.sqrt (1 - k ^ 2) * (jacobiSn k α / jacobiCn k α) ^ 2 *
              (jacobiSn k α / jacobiCn k α) -
            (jacobiSn k α / jacobiCn k α) ^ 2 *
              (jacobiSn k α / jacobiCn k α * jacobiDn k α) : ℝ) : ℂ) := by
      rw [mul_assoc (U 0), hP0, hPQ0, hsF1]
      dsimp only [U]
      rw [hU0_r, hUm1_r]
      have hri : r₁ * r₁⁻¹ = 1 := mul_inv_cancel₀ hr1_ne
      simp only [conj_ofReal]
      dsimp only [r₁]
      push_cast
      linear_combination -(jacobiSn k α / jacobiCn k α * jacobiDn k α : ℂ) * hri
    rw [hV0_eq]
    exact ofReal_ne_zero.2 hreal_val.ne
  exact zero_mem_stabilitySpectrum_of_static_root hprof hF0 hr1_ne (Or.inr rfl) hω
    (norm_dnoidalProfile_le hk0 hk1 hα0 hαK) ⟨0, hnt⟩

/-- Zero belongs to the $\ell^\infty(\mathbb{Z})$ stability spectrum of the cnoidal wave. -/
theorem zero_mem_stabilitySpectrum_cnoidal {α k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (hα0 : 0 < α) (hα2K : α < 2 * legendreK k) :
    (0 : ℂ) ∈ stabilitySpectrum
      (fun m ↦ (cnoidalProfile α k m : ℂ)) (cnoidalFreq α k) := by
  set U : ℤ → ℂ := fun m ↦ (cnoidalProfile α k m : ℂ)
  set ω : ℝ := cnoidalFreq α k
  set lam1 : ℂ := cnoidalRoot α k
  have hlam1_ne : lam1 ≠ 0 := cnoidalRoot_ne_zero hk0 hk1 hα0 hα2K
  have hprof := isStandingWaveProfile_cnoidal hk1 hk0.le hα0 hα2K
  have hF0 := conservedF0_cnoidal α k 0
  have hω := cnoidalRoot_omega_relation hk0 hk1 hα0 hα2K
  have hspec := (canonicalStaticEigen_spec hprof hF0 hlam1_ne (Or.inl rfl) hω).2 0
  have hsF1 := sqrt_conservedF1_cnoidal hk0 hk1 hα0 hα2K
  obtain ⟨hsn0, hdn0⟩ := jacobiElliptic_pos_Ioo_two_mul_legendreK hk1 hk0.le hα0 hα2K
  have hnt :
      lam1 * canonicalStaticEigenP U ω lam1 1 0 ^ 2 +
        U 0 * canonicalStaticEigenP U ω lam1 1 0 *
          canonicalStaticEigenQ U ω lam1 1 0 ≠ 0 ∨
      -lam1⁻¹ * canonicalStaticEigenQ U ω lam1 1 0 ^ 2 +
        starRingEnd ℂ (U 0) * canonicalStaticEigenP U ω lam1 1 0 *
          canonicalStaticEigenQ U ω lam1 1 0 ≠ 0 := by
    left
    have hP0 := hspec.1
    have hPQ0 := hspec.2.2
    simp only [zero_sub] at hP0 hPQ0
    have hU0_pos : 0 < cnoidalProfile α k 0 := by
      rw [cnoidalProfile_def, Int.cast_zero, mul_zero, jacobiCn_zero, mul_one]; positivity
    have him_sq : 0 < (lam1 ^ 2).im := cnoidalRoot_sq_im_pos hk0 hk1 hα0 hα2K
    have hk_comp : 0 < Real.sqrt (1 - k ^ 2) := Real.sqrt_pos.2 (by nlinarith)
    have hsF1_im_pos : 0 < (((conservedF1 U ω 0 : ℂ)).sqrt).im := by
      rw [hsF1]
      simp only [mul_im, I_re, ofReal_re, zero_mul, I_im, ofReal_im, one_mul, zero_add]
      positivity
    have hV0_im :
        (lam1 * canonicalStaticEigenP U ω lam1 1 0 ^ 2 +
          U 0 * canonicalStaticEigenP U ω lam1 1 0 *
            canonicalStaticEigenQ U ω lam1 1 0).im =
        (lam1 ^ 2).im * cnoidalProfile α k 0 +
          cnoidalProfile α k 0 * (((conservedF1 U ω 0 : ℂ)).sqrt).im := by
      rw [mul_assoc (U 0), hP0, hPQ0]
      have hli : lam1 * lam1⁻¹ = 1 := mul_inv_cancel₀ hlam1_ne
      have hlhs :
          lam1 * (lam1 * U 0 - lam1⁻¹ * U (-1)) +
            U 0 * (((1 : ℤ) : ℂ) * ((conservedF1 U ω 0 : ℂ)).sqrt -
              1 / 2 * (U 0 * starRingEnd ℂ (U (-1)) + starRingEnd ℂ (U 0) * U (-1))) =
          lam1 ^ 2 * U 0 + U 0 * ((conservedF1 U ω 0 : ℂ)).sqrt - U (-1) - U 0 ^ 2 * U (-1) := by
        simp only [U, conj_ofReal, Int.cast_one, one_mul]
        calc lam1 * (lam1 * (cnoidalProfile α k 0 : ℂ) -
                lam1⁻¹ * (cnoidalProfile α k (-1) : ℂ)) +
              (cnoidalProfile α k 0 : ℂ) * (((conservedF1 U ω 0 : ℂ)).sqrt -
                1 / 2 * ((cnoidalProfile α k 0 : ℂ) * (cnoidalProfile α k (-1) : ℂ) +
                  (cnoidalProfile α k 0 : ℂ) * (cnoidalProfile α k (-1) : ℂ)))
            = lam1 ^ 2 * (cnoidalProfile α k 0 : ℂ) +
                (cnoidalProfile α k 0 : ℂ) * ((conservedF1 U ω 0 : ℂ)).sqrt -
                (cnoidalProfile α k (-1) : ℂ) -
                (cnoidalProfile α k 0 : ℂ) ^ 2 * (cnoidalProfile α k (-1) : ℂ) +
                (cnoidalProfile α k (-1) : ℂ) * (1 - lam1 * lam1⁻¹) := by ring
          _ = _ := by rw [hli, sub_self, mul_zero, add_zero]
      rw [hlhs]
      simp only [U, ← ofReal_pow, ← ofReal_mul, sub_im, add_im, mul_im, ofReal_re, ofReal_im,
        mul_zero, add_zero, zero_add, zero_mul, sub_zero]
    intro hz
    have him := congrArg Complex.im hz
    rw [hV0_im, zero_im] at him
    have hpos : 0 < (lam1 ^ 2).im * cnoidalProfile α k 0 +
        cnoidalProfile α k 0 * (((conservedF1 U ω 0 : ℂ)).sqrt).im := by positivity
    linarith
  exact zero_mem_stabilitySpectrum_of_static_root hprof hF0 hlam1_ne (Or.inl rfl) hω
    (norm_cnoidalProfile_le hk0 hk1 hα0 hα2K) ⟨0, hnt⟩

end Papers.arxiv_2303_17052

end
