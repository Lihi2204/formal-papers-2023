module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Jinbing Chen and Dmitry E. Pelinovsky, "Rogue waves arising on the standing periodic waves in the
   Ablowitz-Ladik equation", arXiv:2303.17052 (v1), https://arxiv.org/abs/2303.17052v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2303_17052.LaxPair
public import Papers.arxiv_2303_17052.SpectralStability
public import Papers.arxiv_2303_17052.StandingWaves
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.Sqrt

/-!
# Lax Spectra, Stability Spectra, and Floquet Reductions for Standing Periodic Waves

Formalizes Section 4 of Jinbing Chen and Dmitry E. Pelinovsky,
*"Rogue waves arising on the standing periodic waves in the Ablowitz-Ladik equation"*
(`arXiv:2303.17052v1`, `ALwaves.tex`):

* Canonical $\ell^\infty(\mathbb{Z})$ Lax spectrum (`laxSpectrum`) and spectral stability spectrum
  (`stabilitySpectrum`) on `Memℓp · ⊤`, together with Lax spectrum sign, unit-circle inversion,
  and complex conjugation symmetries (`neg_mem_laxSpectrum_iff`, `inv_mem_laxSpectrum_iff`,
  `conj_mem_laxSpectrum_iff`).
* Symmetric Floquet spectral problem (`IsSymmetricFloquetSolution`, `\eqref{Floquet-spectrum}`)
  and its derivation from the spatial Lax system (`isSymmetricFloquetSolution_of_spatialLax`).
* Exact analytical characterization of the Lax spectrum and stability spectrum for the
  constant-amplitude standing wave (`laxSpectrum_constant`, `stabilitySpectrum_constant`, Lemma
  `\ref{lem-constant-wave}`), band-limited Fourier synthesis (`bandLimitedFourier`,
  `bandLimitedFourier_spatialLax_constant`), characteristic determinants
  (`det_constantLaxCharMatrix`, `det_constantStabCharMatrix`), the dispersion consistency
  identities and maximal growth-rate point (`constant_growthRate_sq_identities`,
  `constant_growthRate_max_point`, Remark `\ref{remark-mod-stab}`), and modulational instability
  with maximal growth rate $\Lambda_0 = 2(\omega - 1) = 2\tan^2 \alpha$
  (`constant_modulationally_unstable`, `sSup_re_stabilitySpectrum_constant`, Remark
  `\ref{remark-Omega-0}`).
* Commensurate lattice periodicity of the dnoidal and cnoidal standing waves
  (`dnoidalProfile_add_two_mul`, `cnoidalProfile_add_two_mul`, `cnoidalProfile_add_four_mul`),
  the Bloch-Floquet ansatz (`floquetBlochMode`, `\eqref{eigenmode}`, `memℓp_floquetBlochMode`,
  `isSymmetricFloquetSolution_floquetBlochMode_iff_fin`), and the spectral coordinate inversions
  `\eqref{square-roots}` and `\eqref{square-roots-Omega}` (`add_inv_eq_iff_quadratic`,
  `add_inv_root_solves`, `floquetDispersion_quartic_eq`).

## Main declarations

* `Papers.arxiv_2303_17052.laxSpectrum`, `Papers.arxiv_2303_17052.stabilitySpectrum`:
  $\ell^\infty(\mathbb{Z})$ Lax and stability spectra.
* `Papers.arxiv_2303_17052.neg_mem_laxSpectrum_iff`,
  `Papers.arxiv_2303_17052.inv_mem_laxSpectrum_iff`,
  `Papers.arxiv_2303_17052.conj_mem_laxSpectrum_iff`: Lax spectrum symmetries.
* `Papers.arxiv_2303_17052.IsSymmetricFloquetSolution`,
  `Papers.arxiv_2303_17052.isSymmetricFloquetSolution_of_spatialLax`: symmetric Floquet system.
* `Papers.arxiv_2303_17052.bandLimitedFourier`,
  `Papers.arxiv_2303_17052.bandLimitedFourier_spatialLax_constant`,
  `Papers.arxiv_2303_17052.det_constantLaxCharMatrix`,
  `Papers.arxiv_2303_17052.det_constantStabCharMatrix`: band-limited Fourier synthesis and
  characteristic determinants.
* `Papers.arxiv_2303_17052.laxSpectrum_constant`,
  `Papers.arxiv_2303_17052.stabilitySpectrum_constant`: exact spectra for constant-amplitude
  waves (Lemma `\ref{lem-constant-wave}`).
* `Papers.arxiv_2303_17052.constant_growthRate_sq_identities`,
  `Papers.arxiv_2303_17052.constant_growthRate_max_point`,
  `Papers.arxiv_2303_17052.constant_modulationally_unstable`,
  `Papers.arxiv_2303_17052.sSup_re_stabilitySpectrum_constant`: modulational instability and
  maximal growth rate.
* `Papers.arxiv_2303_17052.dnoidalProfile_add_two_mul`,
  `Papers.arxiv_2303_17052.cnoidalProfile_add_two_mul`,
  `Papers.arxiv_2303_17052.cnoidalProfile_add_four_mul`,
  `Papers.arxiv_2303_17052.floquetBlochMode`,
  `Papers.arxiv_2303_17052.memℓp_floquetBlochMode`,
  `Papers.arxiv_2303_17052.isSymmetricFloquetSolution_floquetBlochMode_iff_fin`,
  `Papers.arxiv_2303_17052.add_inv_eq_iff_quadratic`,
  `Papers.arxiv_2303_17052.add_inv_root_solves`,
  `Papers.arxiv_2303_17052.floquetDispersion_quartic_eq`: commensurate periodicity, Bloch
  reduction, and spectral coordinate relations.

## Source correspondence

* `ALwaves.tex` Section 4 (`\label{sec:4}`, Lemma `\ref{lem-constant-wave}`,
  `\eqref{Omega-explicit}`, Remark `\ref{remark-mod-stab}`, Remark `\ref{remark-Omega-0}`,
  `\eqref{Floquet-spectrum}`, `\eqref{eigenmode}`, `\eqref{square-roots}`,
  `\eqref{square-roots-Omega}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_17052

open Complex Real Filter Topology MeasureTheory TauCeti.Real
open scoped ENNReal

/-! ### Bounded-sequence Lax spectrum and spectral stability spectrum -/

/-- Bounded-sequence ($\ell^\infty(\mathbb{Z})$) Lax spectrum of the spatial separated Lax
spectral problem for a standing-wave potential $U : \mathbb{Z} \to \mathbb{C}$. -/
noncomputable def laxSpectrum (U : ℤ → ℂ) : Set ℂ :=
  {lam : ℂ | lam ≠ 0 ∧ ∃ P Q : ℤ → ℂ, (∃ n, P n ≠ 0 ∨ Q n ≠ 0) ∧
    Memℓp P ⊤ ∧ Memℓp Q ⊤ ∧
    ∀ n : ℤ,
      let s : ℂ := ((Real.sqrt (1 + normSq (U n)) : ℝ) : ℂ)⁻¹
      P (n + 1) = s * (lam * P n + U n * Q n) ∧
      Q (n + 1) = s * (-starRingEnd ℂ (U n) * P n + lam⁻¹ * Q n)}

theorem laxSpectrum_def (U : ℤ → ℂ) :
    laxSpectrum U =
      {lam : ℂ | lam ≠ 0 ∧ ∃ P Q : ℤ → ℂ, (∃ n, P n ≠ 0 ∨ Q n ≠ 0) ∧
        Memℓp P ⊤ ∧ Memℓp Q ⊤ ∧
        ∀ n : ℤ,
          let s : ℂ := ((Real.sqrt (1 + normSq (U n)) : ℝ) : ℂ)⁻¹
          P (n + 1) = s * (lam * P n + U n * Q n) ∧
          Q (n + 1) = s * (-starRingEnd ℂ (U n) * P n + lam⁻¹ * Q n)} := by
  rfl

@[simp]
theorem mem_laxSpectrum_iff (U : ℤ → ℂ) (lam : ℂ) :
    lam ∈ laxSpectrum U ↔
      lam ≠ 0 ∧ ∃ P Q : ℤ → ℂ, (∃ n, P n ≠ 0 ∨ Q n ≠ 0) ∧
        Memℓp P ⊤ ∧ Memℓp Q ⊤ ∧
        ∀ n : ℤ,
          let s : ℂ := ((Real.sqrt (1 + normSq (U n)) : ℝ) : ℂ)⁻¹
          P (n + 1) = s * (lam * P n + U n * Q n) ∧
          Q (n + 1) = s * (-starRingEnd ℂ (U n) * P n + lam⁻¹ * Q n) := by
  rfl

/-- Bounded-sequence ($\ell^\infty(\mathbb{Z})$) stability spectrum of the linearized
spectral stability problem for a standing wave $(U, \omega)$. -/
def stabilitySpectrum (U : ℤ → ℂ) (ω : ℝ) : Set ℂ :=
  {Lam : ℂ | ∃ V Vtilde : ℤ → ℂ, (∃ n, V n ≠ 0 ∨ Vtilde n ≠ 0) ∧
    Memℓp V ⊤ ∧ Memℓp Vtilde ⊤ ∧ IsSpectralStabilityEigenfunction U ω Lam V Vtilde}

theorem stabilitySpectrum_def (U : ℤ → ℂ) (ω : ℝ) :
    stabilitySpectrum U ω =
      {Lam : ℂ | ∃ V Vtilde : ℤ → ℂ, (∃ n, V n ≠ 0 ∨ Vtilde n ≠ 0) ∧
        Memℓp V ⊤ ∧ Memℓp Vtilde ⊤ ∧ IsSpectralStabilityEigenfunction U ω Lam V Vtilde} := by
  rfl

@[simp]
theorem mem_stabilitySpectrum_iff (U : ℤ → ℂ) (ω : ℝ) (Lam : ℂ) :
    Lam ∈ stabilitySpectrum U ω ↔
      ∃ V Vtilde : ℤ → ℂ, (∃ n, V n ≠ 0 ∨ Vtilde n ≠ 0) ∧
        Memℓp V ⊤ ∧ Memℓp Vtilde ⊤ ∧ IsSpectralStabilityEigenfunction U ω Lam V Vtilde := by
  rfl

private theorem neg_mem_laxSpectrum_of_mem {U : ℤ → ℂ} {lam : ℂ} (h : lam ∈ laxSpectrum U) :
    -lam ∈ laxSpectrum U := by
  rw [mem_laxSpectrum_iff] at h ⊢
  obtain ⟨hlam, P, Q, ⟨n₀, hn₀⟩, hP, hQ, hrec⟩ := h
  refine ⟨neg_ne_zero.2 hlam, fun n ↦ (-1 : ℂ) ^ n * P n, fun n ↦ (-1 : ℂ) ^ (n + 1) * Q n,
    ⟨n₀, ?_⟩, ?_, ?_, fun n ↦ ?_⟩
  · rcases hn₀ with hP0 | hQ0
    · exact Or.inl (mul_ne_zero (zpow_ne_zero n₀ (by norm_num)) hP0)
    · exact Or.inr (mul_ne_zero (zpow_ne_zero (n₀ + 1) (by norm_num)) hQ0)
  · exact hP.mono' fun n ↦ by rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
  · exact hQ.mono' fun n ↦ by rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
  · obtain ⟨hP1, hQ1⟩ := hrec n
    have hz1 : (-1 : ℂ) ^ (n + 1) = -((-1 : ℂ) ^ n) := by
      rw [zpow_add₀ (by norm_num), zpow_one]; ring
    have hz2 : (-1 : ℂ) ^ (n + 1 + 1) = (-1 : ℂ) ^ n := by
      rw [zpow_add₀ (by norm_num), zpow_one, hz1]; ring
    dsimp only
    rw [hP1, hQ1, hz2, hz1, inv_neg]
    constructor <;> ring

/-- Sign symmetry of the Lax spectrum: $-\lambda \in \sigma_{\mathrm{Lax}}(U) \iff
\lambda \in \sigma_{\mathrm{Lax}}(U)$. -/
theorem neg_mem_laxSpectrum_iff (U : ℤ → ℂ) (lam : ℂ) :
    -lam ∈ laxSpectrum U ↔ lam ∈ laxSpectrum U :=
  ⟨fun h ↦ by simpa only [neg_neg] using neg_mem_laxSpectrum_of_mem h, neg_mem_laxSpectrum_of_mem⟩

private theorem inv_mem_laxSpectrum_of_mem {U : ℤ → ℂ} (hU : ∀ n, starRingEnd ℂ (U n) = U n)
    {lam : ℂ} (h : lam ∈ laxSpectrum U) : lam⁻¹ ∈ laxSpectrum U := by
  rw [mem_laxSpectrum_iff] at h ⊢
  obtain ⟨hlam, P, Q, ⟨n₀, hn₀⟩, hP, hQ, hrec⟩ := h
  refine ⟨inv_ne_zero hlam, Q, fun n ↦ -P n, ⟨n₀, ?_⟩, hQ, hP.neg, fun n ↦ ?_⟩
  · exact hn₀.elim (fun h0 ↦ Or.inr (neg_ne_zero.2 h0)) Or.inl
  · obtain ⟨hP1, hQ1⟩ := hrec n
    dsimp only
    rw [hP1, hQ1, hU n, inv_inv]
    constructor <;> ring

/-- Unit-circle inversion symmetry of the Lax spectrum for real-valued potentials:
$\lambda^{-1} \in \sigma_{\mathrm{Lax}}(U) \iff \lambda \in \sigma_{\mathrm{Lax}}(U)$. -/
theorem inv_mem_laxSpectrum_iff {U : ℤ → ℂ} (hU : ∀ n, starRingEnd ℂ (U n) = U n) (lam : ℂ) :
    lam⁻¹ ∈ laxSpectrum U ↔ lam ∈ laxSpectrum U :=
  ⟨fun h ↦ by simpa only [inv_inv] using inv_mem_laxSpectrum_of_mem hU h,
    inv_mem_laxSpectrum_of_mem hU⟩

private theorem conj_mem_laxSpectrum_of_mem {U : ℤ → ℂ} (hU : ∀ n, starRingEnd ℂ (U n) = U n)
    {lam : ℂ} (h : lam ∈ laxSpectrum U) : starRingEnd ℂ lam ∈ laxSpectrum U := by
  rw [mem_laxSpectrum_iff] at h ⊢
  obtain ⟨hlam, P, Q, ⟨n₀, hn₀⟩, hP, hQ, hrec⟩ := h
  refine ⟨(map_ne_zero (starRingEnd ℂ)).2 hlam, fun n ↦ starRingEnd ℂ (P n),
    fun n ↦ starRingEnd ℂ (Q n), ⟨n₀, ?_⟩, ?_, ?_, fun n ↦ ?_⟩
  · exact hn₀.elim (fun h0 ↦ Or.inl ((map_ne_zero _).2 h0))
      (fun h0 ↦ Or.inr ((map_ne_zero _).2 h0))
  · exact hP.mono' fun n ↦ by rw [Complex.norm_conj]
  · exact hQ.mono' fun n ↦ by rw [Complex.norm_conj]
  · obtain ⟨hP1, hQ1⟩ := hrec n
    have hP1' := congrArg (starRingEnd ℂ) hP1
    have hQ1' := congrArg (starRingEnd ℂ) hQ1
    simp only [map_mul, map_add, map_neg, map_inv₀, conj_ofReal, hU n] at hP1' hQ1' ⊢
    exact ⟨hP1', hQ1'⟩

/-- Complex conjugation symmetry of the Lax spectrum for real-valued potentials:
$\bar{\lambda} \in \sigma_{\mathrm{Lax}}(U) \iff \lambda \in \sigma_{\mathrm{Lax}}(U)$. -/
theorem conj_mem_laxSpectrum_iff {U : ℤ → ℂ} (hU : ∀ n, starRingEnd ℂ (U n) = U n) (lam : ℂ) :
    starRingEnd ℂ lam ∈ laxSpectrum U ↔ lam ∈ laxSpectrum U :=
  ⟨fun h ↦ by simpa only [conj_conj] using conj_mem_laxSpectrum_of_mem hU h,
    conj_mem_laxSpectrum_of_mem hU⟩

/-! ### Symmetric Floquet spectral problem -/

/-- Symmetric second-order Floquet spectral problem for a real-valued standing-wave profile
$U : \mathbb{Z} \to \mathbb{R}$ and spectral coordinate $z = \lambda + \lambda^{-1}$. -/
noncomputable def IsSymmetricFloquetSolution (U : ℤ → ℝ) (z : ℂ) (P Q : ℤ → ℂ) : Prop :=
  ∀ n : ℤ,
    ((Real.sqrt (1 + U n ^ 2) : ℝ) : ℂ) * P (n + 1) +
      ((Real.sqrt (1 + U (n - 1) ^ 2) : ℝ) : ℂ) * P (n - 1) -
      ((U n - U (n - 1) : ℝ) : ℂ) * Q n = z * P n ∧
    ((Real.sqrt (1 + U n ^ 2) : ℝ) : ℂ) * Q (n + 1) +
      ((Real.sqrt (1 + U (n - 1) ^ 2) : ℝ) : ℂ) * Q (n - 1) +
      ((U n - U (n - 1) : ℝ) : ℂ) * P n = z * Q n

theorem isSymmetricFloquetSolution_iff (U : ℤ → ℝ) (z : ℂ) (P Q : ℤ → ℂ) :
    IsSymmetricFloquetSolution U z P Q ↔
      ∀ n : ℤ,
        ((Real.sqrt (1 + U n ^ 2) : ℝ) : ℂ) * P (n + 1) +
          ((Real.sqrt (1 + U (n - 1) ^ 2) : ℝ) : ℂ) * P (n - 1) -
          ((U n - U (n - 1) : ℝ) : ℂ) * Q n = z * P n ∧
        ((Real.sqrt (1 + U n ^ 2) : ℝ) : ℂ) * Q (n + 1) +
          ((Real.sqrt (1 + U (n - 1) ^ 2) : ℝ) : ℂ) * Q (n - 1) +
          ((U n - U (n - 1) : ℝ) : ℂ) * P n = z * Q n := by
  rfl

/-- Equivalence step from the first-order spatial Lax system on a real potential $U$ to the
symmetric second-order Floquet problem with $z = \lambda + \lambda^{-1}$. -/
theorem isSymmetricFloquetSolution_of_spatialLax {U : ℤ → ℝ} {lam : ℂ} (hlam : lam ≠ 0)
    {P Q : ℤ → ℂ}
    (hrec : ∀ n : ℤ,
      let s : ℂ := ((Real.sqrt (1 + normSq (U n : ℂ)) : ℝ) : ℂ)⁻¹
      P (n + 1) = s * (lam * P n + (U n : ℂ) * Q n) ∧
      Q (n + 1) = s * (-starRingEnd ℂ (U n : ℂ) * P n + lam⁻¹ * Q n)) :
    IsSymmetricFloquetSolution U (lam + lam⁻¹) P Q := by
  rw [isSymmetricFloquetSolution_iff]
  intro n
  have hpos_n : 0 < 1 + U n ^ 2 := by positivity
  have hpos_nm1 : 0 < 1 + U (n - 1) ^ 2 := by positivity
  have hs_n_ne : ((Real.sqrt (1 + U n ^ 2) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 hpos_n)
  have hs_nm1_ne : ((Real.sqrt (1 + U (n - 1) ^ 2) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 hpos_nm1)
  have hsq_nm1 : ((Real.sqrt (1 + U (n - 1) ^ 2) : ℝ) : ℂ) ^ 2 = 1 + (U (n - 1) : ℂ) ^ 2 := by
    rw [← ofReal_pow, Real.sq_sqrt hpos_nm1.le]; push_cast; rfl
  obtain ⟨hPf, hQf⟩ := hrec n
  obtain ⟨hPb, hQb⟩ := hrec (n - 1)
  simp only [normSq_ofReal, ← sq, conj_ofReal, sub_add_cancel] at hPf hQf hPb hQb
  have hPf' : ((Real.sqrt (1 + U n ^ 2) : ℝ) : ℂ) * P (n + 1) =
      lam * P n + (U n : ℂ) * Q n := by rw [hPf]; field_simp [hs_n_ne]
  have hQf' : ((Real.sqrt (1 + U n ^ 2) : ℝ) : ℂ) * Q (n + 1) =
      -(U n : ℂ) * P n + lam⁻¹ * Q n := by rw [hQf]; field_simp [hs_n_ne]
  have hP0 : ((Real.sqrt (1 + U (n - 1) ^ 2) : ℝ) : ℂ) * P n =
      lam * P (n - 1) + (U (n - 1) : ℂ) * Q (n - 1) := by rw [hPb]; field_simp [hs_nm1_ne]
  have hQ0 : ((Real.sqrt (1 + U (n - 1) ^ 2) : ℝ) : ℂ) * Q n =
      -(U (n - 1) : ℂ) * P (n - 1) + lam⁻¹ * Q (n - 1) := by rw [hQb]; field_simp [hs_nm1_ne]
  have hlam_inv : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hlam
  have hPb_back : ((Real.sqrt (1 + U (n - 1) ^ 2) : ℝ) : ℂ) * P (n - 1) =
      lam⁻¹ * P n - (U (n - 1) : ℂ) * Q n := by
    apply mul_left_cancel₀ hs_nm1_ne
    linear_combination -lam⁻¹ * hP0 + (U (n - 1) : ℂ) * hQ0 + P (n - 1) * hsq_nm1 -
      P (n - 1) * hlam_inv
  have hQb_back : ((Real.sqrt (1 + U (n - 1) ^ 2) : ℝ) : ℂ) * Q (n - 1) =
      (U (n - 1) : ℂ) * P n + lam * Q n := by
    apply mul_left_cancel₀ hs_nm1_ne
    linear_combination -(U (n - 1) : ℂ) * hP0 - lam * hQ0 + Q (n - 1) * hsq_nm1 -
      Q (n - 1) * hlam_inv
  rw [hPf', hQf', hPb_back, hQb_back]
  push_cast
  constructor <;> ring

/-! ### Private $\ell^\infty(\mathbb{Z})$ and second-order recurrence helpers -/

private theorem memℓp_const_mul_exp (c : ℂ) (φ : ℝ) :
    Memℓp (fun n : ℤ ↦ c * exp (I * (φ : ℂ) * (n : ℂ))) ⊤ := by
  refine memℓp_infty ⟨‖c‖, ?_⟩
  rintro _ ⟨n, rfl⟩
  dsimp only
  have harg : I * (φ : ℂ) * (n : ℂ) = ((φ * n : ℝ) : ℂ) * I := by push_cast; ring
  rw [norm_mul, harg, norm_exp_ofReal_mul_I, mul_one]

private theorem memℓp_linear_comb {f g : ℤ → ℂ} (hf : Memℓp f ⊤) (hg : Memℓp g ⊤) (a b : ℂ) :
    Memℓp (fun n ↦ a * f n + b * g n) ⊤ := by
  obtain ⟨Mf, hMf⟩ := hf.bddAbove
  obtain ⟨Mg, hMg⟩ := hg.bddAbove
  refine memℓp_infty ⟨‖a‖ * Mf + ‖b‖ * Mg, ?_⟩
  rintro _ ⟨n, rfl⟩
  dsimp only
  calc ‖a * f n + b * g n‖
      ≤ ‖a * f n‖ + ‖b * g n‖ := norm_add_le _ _
    _ = ‖a‖ * ‖f n‖ + ‖b‖ * ‖g n‖ := by rw [norm_mul, norm_mul]
    _ ≤ ‖a‖ * Mf + ‖b‖ * Mg := by
        gcongr
        · exact hMf ⟨n, rfl⟩
        · exact hMg ⟨n, rfl⟩

private theorem two_mul_cos_eq_exp_add (θ : ℝ) :
    2 * (Real.cos θ : ℂ) = exp (I * (θ : ℂ)) + exp (-(I * (θ : ℂ))) := by
  have h1 : (θ : ℂ) * I = I * (θ : ℂ) := mul_comm _ _
  have h2 : -(θ : ℂ) * I = -(I * (θ : ℂ)) := by ring
  rw [Complex.ofReal_cos, Complex.cos, h1, h2]
  ring

private theorem second_order_rec_eq_combo {z : ℤ → ℂ} {β μ : ℂ}
    (hrec : ∀ n : ℤ, z (n + 1) + z (n - 1) = β * z n)
    (hμ0 : μ ≠ 0) (hβ : μ + μ⁻¹ = β) (hμ_ne : μ ≠ μ⁻¹) :
    ∃ c₁ c₂ : ℂ, ∀ n : ℤ, z n = c₁ * μ ^ n + c₂ * μ⁻¹ ^ n := by
  have hden : μ - μ⁻¹ ≠ 0 := sub_ne_zero.2 hμ_ne
  set c₁ : ℂ := (z 1 - μ⁻¹ * z 0) / (μ - μ⁻¹)
  set c₂ : ℂ := (μ * z 0 - z 1) / (μ - μ⁻¹)
  refine ⟨c₁, c₂, ?_⟩
  have h0 : z 0 = c₁ * μ ^ (0 : ℤ) + c₂ * μ⁻¹ ^ (0 : ℤ) := by
    simp only [zpow_zero, mul_one, c₁, c₂]
    rw [← add_div, eq_div_iff hden]
    ring
  have h1 : z 1 = c₁ * μ ^ (1 : ℤ) + c₂ * μ⁻¹ ^ (1 : ℤ) := by
    simp only [zpow_one, c₁, c₂]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hden]
    ring
  have hstep_fwd : ∀ m : ℤ,
      z m = c₁ * μ ^ m + c₂ * μ⁻¹ ^ m →
      z (m + 1) = c₁ * μ ^ (m + 1) + c₂ * μ⁻¹ ^ (m + 1) →
      z (m + 2) = c₁ * μ ^ (m + 2) + c₂ * μ⁻¹ ^ (m + 2) := by
    intro m hm hm1
    have hrm := hrec (m + 1)
    rw [show m + 1 + 1 = m + 2 by omega, add_sub_cancel_right] at hrm
    rw [eq_sub_of_add_eq hrm, hm1, hm, ← hβ, show m + 2 = m + 1 + 1 by omega,
      zpow_add₀ hμ0 (m + 1) 1, zpow_add₀ (inv_ne_zero hμ0) (m + 1) 1,
      zpow_add₀ hμ0 m 1, zpow_add₀ (inv_ne_zero hμ0) m 1, zpow_one, zpow_one]
    field_simp [hμ0]
    ring
  have hstep_bwd : ∀ m : ℤ,
      z (m + 1) = c₁ * μ ^ (m + 1) + c₂ * μ⁻¹ ^ (m + 1) →
      z m = c₁ * μ ^ m + c₂ * μ⁻¹ ^ m →
      z (m - 1) = c₁ * μ ^ (m - 1) + c₂ * μ⁻¹ ^ (m - 1) := by
    intro m hm1 hm
    rw [eq_sub_of_add_eq' (hrec m), hm1, hm, ← hβ,
      zpow_add₀ hμ0 m 1, zpow_add₀ (inv_ne_zero hμ0) m 1,
      zpow_sub₀ hμ0 m 1, zpow_sub₀ (inv_ne_zero hμ0) m 1, zpow_one, zpow_one]
    field_simp [hμ0]
    ring
  have hnat : ∀ k : ℕ,
      z (k : ℤ) = c₁ * μ ^ (k : ℤ) + c₂ * μ⁻¹ ^ (k : ℤ) ∧
      z ((k : ℤ) + 1) = c₁ * μ ^ ((k : ℤ) + 1) + c₂ * μ⁻¹ ^ ((k : ℤ) + 1) := by
    intro k
    induction k with
    | zero => simpa using And.intro h0 h1
    | succ k ih =>
      refine ⟨by simpa [Nat.cast_succ] using ih.2, ?_⟩
      simpa [Nat.cast_succ, add_assoc] using hstep_fwd (k : ℤ) ih.1 ih.2
  have hneg : ∀ k : ℕ,
      z (-(k : ℤ)) = c₁ * μ ^ (-(k : ℤ)) + c₂ * μ⁻¹ ^ (-(k : ℤ)) ∧
      z (-(k : ℤ) + 1) = c₁ * μ ^ (-(k : ℤ) + 1) + c₂ * μ⁻¹ ^ (-(k : ℤ) + 1) := by
    intro k
    induction k with
    | zero => simpa using And.intro h0 h1
    | succ k ih =>
      have hsub : -((k + 1 : ℕ) : ℤ) = -(k : ℤ) - 1 := by push_cast; ring
      have hadd : -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) := by push_cast; ring
      exact ⟨by rw [hsub]; exact hstep_bwd (-(k : ℤ)) ih.2 ih.1, by rw [hadd]; exact ih.1⟩
  intro n
  cases n with
  | ofNat k => exact (hnat k).1
  | negSucc k => simpa [Int.negSucc_eq] using (hneg (k + 1)).1

private theorem memℓp_infty_second_order_eq_zero {z : ℤ → ℂ} {β : ℂ}
    (hz : Memℓp z ⊤)
    (hrec : ∀ n : ℤ, z (n + 1) + z (n - 1) = β * z n)
    (hβ : β ∉ (fun x : ℝ ↦ (x : ℂ)) '' Set.Icc (-2 : ℝ) 2) :
    ∀ n : ℤ, z n = 0 := by
  set d : ℂ := Complex.sqrt (β ^ 2 - 4)
  have hd : d ^ 2 = β ^ 2 - 4 := Complex.sq_sqrt (β ^ 2 - 4)
  set μ₀ : ℂ := (β + d) / 2
  have hμ₀_quad : μ₀ ^ 2 - β * μ₀ + 1 = 0 := by dsimp only [μ₀]; linear_combination hd / 4
  have hμ₀_ne0 : μ₀ ≠ 0 := fun h0 ↦ by rw [h0] at hμ₀_quad; norm_num at hμ₀_quad
  have hμ₀_sum : μ₀ + μ₀⁻¹ = β := by field_simp [hμ₀_ne0]; linear_combination hμ₀_quad
  have hnorm_ne1 : ‖μ₀‖ ≠ 1 := by
    intro h1
    have hconj : μ₀⁻¹ = starRingEnd ℂ μ₀ :=
      inv_eq_of_mul_eq_one_right (by rw [mul_conj, normSq_eq_norm_sq, h1, one_pow, ofReal_one])
    have hβ_eq : β = ((2 * μ₀.re : ℝ) : ℂ) := by
      rw [← hμ₀_sum, hconj, add_conj]
    have hre_le : |μ₀.re| ≤ 1 := (abs_re_le_norm μ₀).trans_eq h1
    rw [abs_le] at hre_le
    exact hβ ⟨2 * μ₀.re, ⟨by linarith, by linarith⟩, hβ_eq.symm⟩
  have hchoose : ∃ μ : ℂ, 1 < ‖μ‖ ∧ μ + μ⁻¹ = β := by
    rcases lt_or_gt_of_ne hnorm_ne1 with hlt | hgt
    · exact ⟨μ₀⁻¹, by rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.2 hμ₀_ne0)).2 hlt,
        by rw [inv_inv, add_comm, hμ₀_sum]⟩
    · exact ⟨μ₀, hgt, hμ₀_sum⟩
  obtain ⟨μ, hμ_gt, hμ_sum⟩ := hchoose
  have hμ0 : μ ≠ 0 := norm_pos_iff.1 (lt_trans zero_lt_one hμ_gt)
  have hμ_inv_lt : ‖μ⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hμ_gt
  have hμ_ne : μ ≠ μ⁻¹ := fun heq ↦ by have := congrArg norm heq; linarith
  obtain ⟨c₁, c₂, hcombo⟩ := second_order_rec_eq_combo hrec hμ0 hμ_sum hμ_ne
  obtain ⟨M, hM⟩ := hz.bddAbove
  have hbound : ∀ n : ℤ, ‖z n‖ ≤ M := fun n ↦ hM ⟨n, rfl⟩
  have hc₁ : c₁ = 0 := by
    by_contra hne
    have hpos : 0 < ‖c₁‖ := norm_pos_iff.2 hne
    obtain ⟨k, hk⟩ := (tendsto_atTop.1 (tendsto_pow_atTop_atTop_of_one_lt hμ_gt)
      ((M + ‖c₂‖ + 1) / ‖c₁‖)).exists
    have hzk := hbound (k : ℤ)
    rw [hcombo (k : ℤ), zpow_natCast, zpow_natCast] at hzk
    have hinv_le : ‖c₂ * μ⁻¹ ^ k‖ ≤ ‖c₂‖ := by
      rw [norm_mul, norm_pow]
      nlinarith [norm_nonneg c₂, pow_le_one₀ (norm_nonneg (μ⁻¹)) hμ_inv_lt.le (n := k)]
    have htri : ‖c₁‖ * ‖μ‖ ^ k ≤ ‖c₁ * μ ^ k + c₂ * μ⁻¹ ^ k‖ + ‖c₂ * μ⁻¹ ^ k‖ := by
      have h1 := norm_add_le (c₁ * μ ^ k + c₂ * μ⁻¹ ^ k) (-(c₂ * μ⁻¹ ^ k))
      rw [add_neg_cancel_right, norm_neg, norm_mul, norm_pow] at h1
      exact h1
    have hbig : M + ‖c₂‖ + 1 ≤ ‖c₁‖ * ‖μ‖ ^ k := by
      have := (div_le_iff₀ hpos).1 hk; linarith
    linarith
  have hc₂ : c₂ = 0 := by
    by_contra hne
    have hpos : 0 < ‖c₂‖ := norm_pos_iff.2 hne
    obtain ⟨k, hk⟩ := (tendsto_atTop.1 (tendsto_pow_atTop_atTop_of_one_lt hμ_gt)
      ((M + 1) / ‖c₂‖)).exists
    have hzk := hbound (-(k : ℤ))
    rw [hcombo (-(k : ℤ)), hc₁, zero_mul, zero_add, zpow_neg, inv_zpow, inv_inv,
      zpow_natCast, norm_mul, norm_pow] at hzk
    have hbig : M + 1 ≤ ‖c₂‖ * ‖μ‖ ^ k := by
      have := (div_le_iff₀ hpos).1 hk; linarith
    linarith
  intro n
  rw [hcombo n, hc₁, hc₂]
  ring

/-! ### Band-limited Fourier synthesis and characteristic determinants -/

/-- Band-limited Fourier synthesis on $[0, 2\pi]$:
$F_n = \frac{1}{2\pi} \int_0^{2\pi} \hat{F}(\theta) e^{i \theta n}\,d\theta$. -/
noncomputable def bandLimitedFourier (fhat : ℝ → ℂ) (n : ℤ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), fhat θ * exp (I * θ * n)

theorem bandLimitedFourier_def (fhat : ℝ → ℂ) (n : ℤ) :
    bandLimitedFourier fhat n =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), fhat θ * exp (I * θ * n) := by
  rfl

/-- Boundedness in $\ell^\infty(\mathbb{Z})$ of the band-limited Fourier transform of any
continuous function on $[0, 2\pi]$. -/
theorem memℓp_bandLimitedFourier {fhat : ℝ → ℂ} (hf : Continuous fhat) :
    Memℓp (bandLimitedFourier fhat) ⊤ := by
  have hne : (Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty := ⟨0, le_rfl, by positivity [Real.pi_pos]⟩
  obtain ⟨θ₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hf.norm.continuousOn
  refine memℓp_infty ⟨‖fhat θ₀‖, ?_⟩
  rintro _ ⟨n, rfl⟩
  dsimp only
  rw [bandLimitedFourier_def, norm_mul, norm_inv,
    Complex.norm_of_nonneg (by positivity [Real.pi_pos])]
  have hle : ‖∫ θ in (0 : ℝ)..(2 * Real.pi), fhat θ * exp (I * θ * n)‖ ≤
      ‖fhat θ₀‖ * |2 * Real.pi - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ ↦ ?_
    rw [Set.uIoc_of_le (by positivity [Real.pi_pos])] at hθ
    have harg : I * (θ : ℂ) * (n : ℂ) = ((θ * n : ℝ) : ℂ) * I := by push_cast; ring
    rw [norm_mul, harg, norm_exp_ofReal_mul_I, mul_one]
    exact hmax ⟨hθ.1.le, hθ.2⟩
  rw [sub_zero, abs_of_pos (by positivity [Real.pi_pos])] at hle
  calc (2 * Real.pi)⁻¹ * ‖∫ θ in (0 : ℝ)..(2 * Real.pi), fhat θ * exp (I * θ * n)‖
      ≤ (2 * Real.pi)⁻¹ * (‖fhat θ₀‖ * (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_left hle (by positivity [Real.pi_pos])
    _ = ‖fhat θ₀‖ := by field_simp [Real.pi_pos.ne']

private theorem bandLimitedFourier_shift_eq {r a b : ℂ} (hr : r ≠ 0)
    {Fhat Ghat Hhat : ℝ → ℂ} (hF : Continuous Fhat) (hG : Continuous Ghat)
    (heq : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      r * exp (I * θ) * Hhat θ = a * Fhat θ + b * Ghat θ) (n : ℤ) :
    bandLimitedFourier Hhat (n + 1) =
      r⁻¹ * (a * bandLimitedFourier Fhat n + b * bandLimitedFourier Ghat n) := by
  have hexp_cont : Continuous (fun θ : ℝ ↦ exp (I * (θ : ℂ) * (n : ℂ))) :=
    Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
  have hFi : IntervalIntegrable (fun θ : ℝ ↦ Fhat θ * exp (I * (θ : ℂ) * (n : ℂ)))
      volume 0 (2 * Real.pi) := (hF.mul hexp_cont).intervalIntegrable 0 (2 * Real.pi)
  have hGi : IntervalIntegrable (fun θ : ℝ ↦ Ghat θ * exp (I * (θ : ℂ) * (n : ℂ)))
      volume 0 (2 * Real.pi) := (hG.mul hexp_cont).intervalIntegrable 0 (2 * Real.pi)
  set I₁ : ℂ := ∫ θ in (0 : ℝ)..(2 * Real.pi), Hhat θ * exp (I * θ * ((n + 1 : ℤ) : ℂ))
  set I₂ : ℂ := ∫ θ in (0 : ℝ)..(2 * Real.pi), Fhat θ * exp (I * θ * (n : ℂ))
  set I₃ : ℂ := ∫ θ in (0 : ℝ)..(2 * Real.pi), Ghat θ * exp (I * θ * (n : ℂ))
  have hint : r * I₁ = a * I₂ + b * I₃ := by
    dsimp only [I₁, I₂, I₃]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hFi.const_mul a) (hGi.const_mul b)]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [Set.uIcc_of_le (by positivity [Real.pi_pos])] at hθ
    have hshift : exp (I * (θ : ℂ) * ((n + 1 : ℤ) : ℂ)) =
        exp (I * (θ : ℂ)) * exp (I * (θ : ℂ) * (n : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hshift]
    linear_combination exp (I * (θ : ℂ) * (n : ℂ)) * heq θ hθ
  rw [bandLimitedFourier_def, bandLimitedFourier_def, bandLimitedFourier_def]
  change ((2 * Real.pi : ℝ) : ℂ)⁻¹ * I₁ =
    r⁻¹ * (a * (((2 * Real.pi : ℝ) : ℂ)⁻¹ * I₂) + b * (((2 * Real.pi : ℝ) : ℂ)⁻¹ * I₃))
  have hI₁ : I₁ = r⁻¹ * (a * I₂ + b * I₃) := by
    rw [← hint, ← mul_assoc, inv_mul_cancel₀ hr, one_mul]
  rw [hI₁]
  ring

/-- Band-limited Fourier synthesis solves the constant-amplitude spatial Lax equation whenever
the Fourier symbols satisfy the $2 \times 2$ algebraic system for all $\theta \in [0, 2\pi]$. -/
theorem bandLimitedFourier_spatialLax_constant (A : ℝ) (lam : ℂ) {Phat Qhat : ℝ → ℂ}
    (hPhat : Continuous Phat) (hQhat : Continuous Qhat)
    (h1 : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ((Real.sqrt (1 + A ^ 2) : ℝ) : ℂ) * exp (I * θ) * Phat θ =
        lam * Phat θ + (A : ℂ) * Qhat θ)
    (h2 : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ((Real.sqrt (1 + A ^ 2) : ℝ) : ℂ) * exp (I * θ) * Qhat θ =
        -(A : ℂ) * Phat θ + lam⁻¹ * Qhat θ) :
    ∀ n : ℤ,
      let s : ℂ := ((Real.sqrt (1 + normSq (A : ℂ)) : ℝ) : ℂ)⁻¹
      bandLimitedFourier Phat (n + 1) =
        s * (lam * bandLimitedFourier Phat n + (A : ℂ) * bandLimitedFourier Qhat n) ∧
      bandLimitedFourier Qhat (n + 1) =
        s * (-starRingEnd ℂ (A : ℂ) * bandLimitedFourier Phat n +
          lam⁻¹ * bandLimitedFourier Qhat n) := by
  intro n
  have hsr_ne : ((Real.sqrt (1 + A ^ 2) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by positivity))
  dsimp only
  rw [normSq_ofReal, ← sq, conj_ofReal]
  exact ⟨bandLimitedFourier_shift_eq hsr_ne hPhat hQhat h1 n,
    bandLimitedFourier_shift_eq hsr_ne hPhat hQhat h2 n⟩

/-- Characteristic determinant of the constant-amplitude spatial Lax Fourier symbol. -/
theorem det_constantLaxCharMatrix (A θ : ℝ) {lam : ℂ} (hlam : lam ≠ 0) :
    Matrix.det
      (mat2 (((Real.sqrt (1 + A ^ 2) : ℝ) : ℂ) * exp (I * θ) - lam) (-(A : ℂ))
        (A : ℂ) (((Real.sqrt (1 + A ^ 2) : ℝ) : ℂ) * exp (I * θ) - lam⁻¹)) =
      ((Real.sqrt (1 + A ^ 2) : ℝ) : ℂ) * exp (I * θ) *
        (2 * ((Real.sqrt (1 + A ^ 2) : ℝ) : ℂ) * (Real.cos θ : ℂ) - lam - lam⁻¹) := by
  rw [Matrix.det_fin_two]
  simp only [mat2_apply_zero_zero, mat2_apply_zero_one, mat2_apply_one_zero, mat2_apply_one_one]
  have hsq : ((Real.sqrt (1 + A ^ 2) : ℝ) : ℂ) ^ 2 = 1 + (A : ℂ) ^ 2 := by
    rw [← ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; rfl
  have hexp_inv : exp (I * θ) * exp (-(I * θ)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hlam_mul : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hlam
  rw [show 2 * ((Real.sqrt (1 + A ^ 2) : ℝ) : ℂ) * (Real.cos θ : ℂ) =
      ((Real.sqrt (1 + A ^ 2) : ℝ) : ℂ) * (2 * (Real.cos θ : ℂ)) by ring,
    two_mul_cos_eq_exp_add θ]
  have h1 : ((Real.sqrt (1 + A ^ 2) : ℝ) : ℂ) * exp (I * θ) *
      (((Real.sqrt (1 + A ^ 2) : ℝ) : ℂ) * (exp (I * θ) + exp (-(I * θ))) - lam - lam⁻¹) =
      ((Real.sqrt (1 + A ^ 2) : ℝ) : ℂ) ^ 2 * exp (I * θ) ^ 2 +
      ((Real.sqrt (1 + A ^ 2) : ℝ) : ℂ) ^ 2 * (exp (I * θ) * exp (-(I * θ))) -
      ((Real.sqrt (1 + A ^ 2) : ℝ) : ℂ) * exp (I * θ) * (lam + lam⁻¹) := by ring
  rw [h1, hexp_inv, mul_one]
  linear_combination hlam_mul - hsq

/-- Characteristic determinant of the constant-amplitude spectral stability Fourier symbol. -/
theorem det_constantStabCharMatrix (A ω θ : ℝ) (Lam : ℂ) :
    Matrix.det
      (mat2
        (2 * ((1 + A ^ 2 : ℝ) : ℂ) * (Real.cos (2 * θ) : ℂ) - 2 * (ω : ℂ) +
          2 * (A : ℂ) ^ 2 + I * Lam)
        (2 * (A : ℂ) ^ 2)
        (2 * (A : ℂ) ^ 2)
        (2 * ((1 + A ^ 2 : ℝ) : ℂ) * (Real.cos (2 * θ) : ℂ) - 2 * (ω : ℂ) +
          2 * (A : ℂ) ^ 2 - I * Lam)) =
      4 * (((((1 + A ^ 2) * Real.cos (2 * θ) + A ^ 2 - ω : ℝ) : ℂ) ^ 2 - (A : ℂ) ^ 4)) +
        Lam ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [mat2_apply_zero_zero, mat2_apply_zero_one, mat2_apply_one_zero, mat2_apply_one_one]
  push_cast
  linear_combination -Lam ^ 2 * I_sq

/-! ### Exact Lax and stability spectra for constant-amplitude waves -/

private theorem constant_omega_identities {α : ℝ} (hα0 : 0 < α) (hαpi : α < Real.pi / 2) :
    1 < constantFreq α ∧
    constantFreq α = 1 + Real.tan α ^ 2 ∧
    Real.sqrt (constantFreq α) = (Real.cos α)⁻¹ ∧
    Real.sqrt (constantFreq α - 1) = Real.tan α ∧
    Real.sqrt (1 + Real.tan α ^ 2) = Real.sqrt (constantFreq α) := by
  have hcos_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, hαpi⟩
  have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.pi_pos])
  have htan_pos : 0 < Real.tan α := by rw [Real.tan_eq_sin_div_cos]; exact div_pos hsin_pos hcos_pos
  have hω_eq : constantFreq α = 1 + Real.tan α ^ 2 := by
    rw [constantFreq_def, Real.tan_eq_sin_div_cos]
    have hsc := Real.sin_sq_add_cos_sq α
    field_simp [hcos_pos.ne']
    linarith
  have hω_gt : 1 < constantFreq α := by rw [hω_eq]; nlinarith [sq_pos_of_pos htan_pos]
  exact ⟨hω_gt, hω_eq, by rw [constantFreq_def, Real.sqrt_sq (inv_nonneg.2 hcos_pos.le)],
    by rw [hω_eq, add_sub_cancel_left, Real.sqrt_sq htan_pos.le], by rw [← hω_eq]⟩

private theorem add_inv_mem_Icc_iff {ω : ℝ} (hω : 1 ≤ ω) {lam : ℂ} (hlam : lam ≠ 0) :
    lam + lam⁻¹ ∈ (fun x : ℝ ↦ (x : ℂ)) '' Set.Icc (-2 * Real.sqrt ω) (2 * Real.sqrt ω) ↔
      ‖lam‖ = 1 ∨
      (lam.im = 0 ∧
        ((-Real.sqrt ω - Real.sqrt (ω - 1) ≤ lam.re ∧
          lam.re ≤ -Real.sqrt ω + Real.sqrt (ω - 1)) ∨
        (Real.sqrt ω - Real.sqrt (ω - 1) ≤ lam.re ∧
          lam.re ≤ Real.sqrt ω + Real.sqrt (ω - 1)))) := by
  have hsω : 1 ≤ Real.sqrt ω := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hω
  have hsω_sq : Real.sqrt ω ^ 2 = ω := Real.sq_sqrt (by linarith)
  have hsub_sq : Real.sqrt (ω - 1) ^ 2 = ω - 1 := Real.sq_sqrt (by linarith)
  have hs_nonneg : 0 ≤ Real.sqrt (ω - 1) := Real.sqrt_nonneg _
  have him_formula : (lam + lam⁻¹).im = lam.im * (1 - (normSq lam)⁻¹) := by
    rw [add_im, inv_im]; ring
  constructor
  · rintro ⟨x, ⟨hx_lo, hx_hi⟩, hxeq⟩
    have him0 : (lam + lam⁻¹).im = 0 := by rw [← hxeq, ofReal_im]
    rw [him_formula, mul_eq_zero] at him0
    rcases him0 with him | hns1
    · right
      refine ⟨him, ?_⟩
      have hlam_eq : lam = (lam.re : ℂ) := Complex.ext rfl (by simp [him])
      have hx_re : lam.re + lam.re⁻¹ = x := by
        have hre := congrArg Complex.re hxeq
        rw [hlam_eq] at hre
        simpa [ofReal_re] using hre.symm
      have hre_ne : lam.re ≠ 0 := fun hr ↦ hlam (by rw [hlam_eq, hr, ofReal_zero])
      rcases lt_or_gt_of_ne hre_ne with hneg | hpos
      · left
        have hmul : lam.re * (lam.re + lam.re⁻¹) ≤ lam.re * (-2 * Real.sqrt ω) :=
          mul_le_mul_of_nonpos_left (by linarith) hneg.le
        rw [mul_add, mul_inv_cancel₀ hre_ne] at hmul
        have hsq : (lam.re + Real.sqrt ω) ^ 2 ≤ Real.sqrt (ω - 1) ^ 2 := by
          rw [hsub_sq]; nlinarith [hsω_sq]
        exact ⟨by nlinarith, by nlinarith⟩
      · right
        have hmul : lam.re * (lam.re + lam.re⁻¹) ≤ lam.re * (2 * Real.sqrt ω) :=
          mul_le_mul_of_nonneg_left (by linarith) hpos.le
        rw [mul_add, mul_inv_cancel₀ hre_ne] at hmul
        have hsq : (lam.re - Real.sqrt ω) ^ 2 ≤ Real.sqrt (ω - 1) ^ 2 := by
          rw [hsub_sq]; nlinarith [hsω_sq]
        exact ⟨by nlinarith, by nlinarith⟩
    · left
      have hns : normSq lam = 1 := by
        have h1 : (normSq lam)⁻¹ = 1 := by linarith
        simpa using congrArg Inv.inv h1
      rw [normSq_eq_norm_sq] at hns
      nlinarith [norm_nonneg lam]
  · intro h
    rcases h with hnorm | ⟨him, hseg⟩
    · have hconj : lam⁻¹ = starRingEnd ℂ lam :=
        inv_eq_of_mul_eq_one_right (by rw [mul_conj, normSq_eq_norm_sq, hnorm, one_pow, ofReal_one])
      have habs : |lam.re| ≤ 1 := (abs_re_le_norm lam).trans_eq hnorm
      rw [abs_le] at habs
      refine ⟨2 * lam.re, ⟨by linarith, by linarith⟩, ?_⟩
      rw [hconj, add_conj]
    · have hlam_eq : lam = (lam.re : ℂ) := Complex.ext rfl (by simp [him])
      have hre_ne : lam.re ≠ 0 := fun hr ↦ hlam (by rw [hlam_eq, hr, ofReal_zero])
      have hdiff : Real.sqrt (ω - 1) < Real.sqrt ω := Real.sqrt_lt_sqrt (by linarith) (by linarith)
      refine ⟨lam.re + lam.re⁻¹, ?_, by rw [hlam_eq]; push_cast; rfl⟩
      rcases hseg with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
      · have hneg : lam.re < 0 := by linarith
        have hquad : lam.re ^ 2 + 2 * Real.sqrt ω * lam.re + 1 ≤ 0 := by
          have : (lam.re + Real.sqrt ω) ^ 2 ≤ Real.sqrt (ω - 1) ^ 2 := by nlinarith
          rw [hsub_sq] at this; nlinarith [hsω_sq]
        have h1 : -2 * Real.sqrt ω ≤ lam.re + lam.re⁻¹ := by
          have hmul : (-lam.re) * (-2 * Real.sqrt ω) ≤ (-lam.re) * (lam.re + lam.re⁻¹) := by
            have : (-lam.re) * (lam.re + lam.re⁻¹) = -(lam.re ^ 2 + 1) := by
              field_simp [hre_ne]
            rw [this]; nlinarith
          exact le_of_mul_le_mul_left hmul (neg_pos.2 hneg)
        exact ⟨h1, by linarith [inv_lt_zero.2 hneg]⟩
      · have hpos : 0 < lam.re := by linarith
        have hquad : lam.re ^ 2 - 2 * Real.sqrt ω * lam.re + 1 ≤ 0 := by
          have : (lam.re - Real.sqrt ω) ^ 2 ≤ Real.sqrt (ω - 1) ^ 2 := by nlinarith
          rw [hsub_sq] at this; nlinarith [hsω_sq]
        have h2 : lam.re + lam.re⁻¹ ≤ 2 * Real.sqrt ω := by
          have hmul : lam.re * (lam.re + lam.re⁻¹) ≤ lam.re * (2 * Real.sqrt ω) := by
            rw [mul_add, mul_inv_cancel₀ hre_ne]; nlinarith
          exact le_of_mul_le_mul_left hmul hpos
        exact ⟨by linarith [inv_pos.2 hpos], h2⟩

/-- First part of Lemma `\ref{lem-constant-wave}`: the bounded-sequence Lax spectrum of the
constant-amplitude standing wave $U_n = \tan \alpha$ ($\alpha \in (0, \pi/2)$) consists of the
unit circle in $\mathbb{C}$ together with the two real intervals
$[-\sqrt{\omega} - \sqrt{\omega - 1}, -\sqrt{\omega} + \sqrt{\omega - 1}]$ and
$[\sqrt{\omega} - \sqrt{\omega - 1}, \sqrt{\omega} + \sqrt{\omega - 1}]$, where
$\omega = \sec^2 \alpha$. -/
theorem laxSpectrum_constant {α : ℝ} (hα0 : 0 < α) (hαpi : α < Real.pi / 2) :
    laxSpectrum (fun n ↦ (constantProfile α n : ℂ)) =
      {lam : ℂ | ‖lam‖ = 1} ∪
      {lam : ℂ | lam.im = 0 ∧
        ((-Real.sqrt (constantFreq α) - Real.sqrt (constantFreq α - 1) ≤ lam.re ∧
          lam.re ≤ -Real.sqrt (constantFreq α) + Real.sqrt (constantFreq α - 1)) ∨
        (Real.sqrt (constantFreq α) - Real.sqrt (constantFreq α - 1) ≤ lam.re ∧
          lam.re ≤ Real.sqrt (constantFreq α) + Real.sqrt (constantFreq α - 1)))} := by
  obtain ⟨hω_gt, hω_eq, _, _, hsqrt_tan⟩ := constant_omega_identities hα0 hαpi
  set ω : ℝ := constantFreq α
  have hω_pos : 0 < ω := lt_trans zero_lt_one hω_gt
  have hsω_pos : 0 < Real.sqrt ω := Real.sqrt_pos.2 hω_pos
  have hsω_ne : ((Real.sqrt ω : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hsω_pos.ne'
  have htan_sq : 1 + normSq (Real.tan α : ℂ) = ω := by rw [normSq_ofReal, ← sq, hω_eq]
  ext lam
  simp only [Set.mem_union, Set.mem_ofPred_eq, mem_laxSpectrum_iff]
  constructor
  · rintro ⟨hlam, P, Q, ⟨n₀, hn₀⟩, hP, hQ, hrec⟩
    have hfl := (isSymmetricFloquetSolution_iff _ _ _ _).1
      (isSymmetricFloquetSolution_of_spatialLax (U := constantProfile α) hlam hrec)
    have hPQ_rec :
        (∀ n : ℤ, P (n + 1) + P (n - 1) = (((Real.sqrt ω : ℝ) : ℂ)⁻¹ * (lam + lam⁻¹)) * P n) ∧
        (∀ n : ℤ, Q (n + 1) + Q (n - 1) = (((Real.sqrt ω : ℝ) : ℂ)⁻¹ * (lam + lam⁻¹)) * Q n) := by
      constructor <;> intro n <;>
      · obtain ⟨h1, h2⟩ := hfl n
        simp only [constantProfile_def, sub_self, ofReal_zero, zero_mul, sub_zero, add_zero,
          hsqrt_tan] at h1 h2
        apply mul_left_cancel₀ hsω_ne
        first
          | (rw [mul_add, h1]; field_simp [hsω_ne])
          | (rw [mul_add, h2]; field_simp [hsω_ne])
    have hβ_mem : ((Real.sqrt ω : ℝ) : ℂ)⁻¹ * (lam + lam⁻¹) ∈
        (fun x : ℝ ↦ (x : ℂ)) '' Set.Icc (-2 : ℝ) 2 := by
      by_contra hnot
      exact hn₀.elim (fun h1 ↦ h1 (memℓp_infty_second_order_eq_zero hP hPQ_rec.1 hnot n₀))
        (fun h2 ↦ h2 (memℓp_infty_second_order_eq_zero hQ hPQ_rec.2 hnot n₀))
    obtain ⟨β, ⟨hβ_lo, hβ_hi⟩, hβ_eq⟩ := hβ_mem
    have hsum_mem : lam + lam⁻¹ ∈
        (fun x : ℝ ↦ (x : ℂ)) '' Set.Icc (-2 * Real.sqrt ω) (2 * Real.sqrt ω) := by
      refine ⟨Real.sqrt ω * β, ⟨by nlinarith, by nlinarith⟩, ?_⟩
      push_cast
      have hmul := congrArg (fun z : ℂ ↦ ((Real.sqrt ω : ℝ) : ℂ) * z) hβ_eq
      rw [← mul_assoc, mul_inv_cancel₀ hsω_ne, one_mul] at hmul
      exact hmul
    exact (add_inv_mem_Icc_iff hω_gt.le hlam).1 hsum_mem
  · intro hmem
    have hlam : lam ≠ 0 := by
      intro h0
      rw [h0] at hmem
      rcases hmem with h1 | ⟨_, hseg⟩
      · simp at h1
      · have hdiff : Real.sqrt (ω - 1) < Real.sqrt ω :=
          Real.sqrt_lt_sqrt (by linarith) (by linarith)
        simp only [zero_re] at hseg
        rcases hseg with ⟨_, hhi⟩ | ⟨hlo, _⟩ <;> linarith
    obtain ⟨x, ⟨hx_lo, hx_hi⟩, hxeq⟩ := (add_inv_mem_Icc_iff hω_gt.le hlam).2 hmem
    set c : ℝ := x / (2 * Real.sqrt ω)
    set θ : ℝ := Real.arccos c
    have hcos_θ : Real.cos θ = c := Real.cos_arccos
      ((le_div_iff₀ (by positivity)).2 (by linarith))
      ((div_le_iff₀ (by positivity)).2 (by linarith))
    have hsum_cos : lam + lam⁻¹ = 2 * ((Real.sqrt ω : ℝ) : ℂ) * (Real.cos θ : ℂ) := by
      rw [← hxeq, hcos_θ]; dsimp only [c]; push_cast; field_simp [hsω_ne]
    have hdet0 :
        (((Real.sqrt ω : ℝ) : ℂ) * exp (I * θ) - lam) *
          (((Real.sqrt ω : ℝ) : ℂ) * exp (I * θ) - lam⁻¹) + (Real.tan α : ℂ) ^ 2 = 0 := by
      have hdet := det_constantLaxCharMatrix (Real.tan α) θ hlam
      rw [Matrix.det_fin_two] at hdet
      simp only [mat2_apply_zero_zero, mat2_apply_zero_one, mat2_apply_one_zero,
        mat2_apply_one_one, hsqrt_tan] at hdet
      have hzero : 2 * ((Real.sqrt ω : ℝ) : ℂ) * (Real.cos θ : ℂ) - lam - lam⁻¹ = 0 := by
        linear_combination -hsum_cos
      rw [hzero, mul_zero] at hdet
      linear_combination hdet
    set P₀ : ℂ := (Real.tan α : ℂ)
    set Q₀ : ℂ := ((Real.sqrt ω : ℝ) : ℂ) * exp (I * θ) - lam
    have htan_ne : (Real.tan α : ℂ) ≠ 0 := by
      have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.pi_pos])
      have hcos_pos := Real.cos_pos_of_mem_Ioo ⟨by linarith, hαpi⟩
      exact ofReal_ne_zero.2
        (by rw [Real.tan_eq_sin_div_cos]; exact (div_pos hsin_pos hcos_pos).ne')
    refine ⟨hlam, fun n ↦ P₀ * exp (I * θ * n), fun n ↦ Q₀ * exp (I * θ * n),
      ⟨0, Or.inl (by
        dsimp only [P₀]
        rw [Int.cast_zero, mul_zero, Complex.exp_zero, mul_one]
        exact htan_ne)⟩,
      memℓp_const_mul_exp P₀ θ, memℓp_const_mul_exp Q₀ θ, fun n ↦ ?_⟩
    dsimp only
    simp only [constantProfile_def, conj_ofReal]
    rw [htan_sq]
    have hshift : exp (I * (θ : ℂ) * ((n + 1 : ℤ) : ℂ)) =
        exp (I * (θ : ℂ)) * exp (I * (θ : ℂ) * (n : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hshift]
    have hsr_inv : ((Real.sqrt ω : ℝ) : ℂ)⁻¹ * ((Real.sqrt ω : ℝ) : ℂ) = 1 :=
      inv_mul_cancel₀ hsω_ne
    constructor
    · dsimp only [P₀, Q₀]
      linear_combination -(Real.tan α : ℂ) * exp (I * (θ : ℂ)) *
        exp (I * (θ : ℂ) * (n : ℂ)) * hsr_inv
    · dsimp only [P₀] at hdet0 ⊢
      linear_combination ((Real.sqrt ω : ℝ) : ℂ)⁻¹ * exp (I * (θ : ℂ) * (n : ℂ)) * hdet0 -
        Q₀ * exp (I * (θ : ℂ)) * exp (I * (θ : ℂ) * (n : ℂ)) * hsr_inv

/-- Second part of Lemma `\ref{lem-constant-wave}`: the bounded-sequence stability spectrum of the
constant-amplitude standing wave $U_n = \tan \alpha$, $\omega = \sec^2 \alpha$
($\alpha \in (0, \pi/2)$) consists of the real segment $[-2(\omega - 1), 2(\omega - 1)]$ and the
purely imaginary segment $[-4i\sqrt{\omega}, 4i\sqrt{\omega}]$. -/
theorem stabilitySpectrum_constant {α : ℝ} (hα0 : 0 < α) (hαpi : α < Real.pi / 2) :
    stabilitySpectrum (fun n ↦ (constantProfile α n : ℂ)) (constantFreq α) =
      {Lam : ℂ | Lam.im = 0 ∧ -2 * (constantFreq α - 1) ≤ Lam.re ∧
        Lam.re ≤ 2 * (constantFreq α - 1)} ∪
      {Lam : ℂ | Lam.re = 0 ∧ -4 * Real.sqrt (constantFreq α) ≤ Lam.im ∧
        Lam.im ≤ 4 * Real.sqrt (constantFreq α)} := by
  obtain ⟨hω_gt, hω_eq, _, _, _⟩ := constant_omega_identities hα0 hαpi
  set ω : ℝ := constantFreq α
  have hω_pos : 0 < ω := lt_trans zero_lt_one hω_gt
  have hωc_ne : (ω : ℂ) ≠ 0 := ofReal_ne_zero.2 hω_pos.ne'
  have hA_sq_real : Real.tan α ^ 2 = ω - 1 := by linarith
  have htan_sq : 1 + normSq (Real.tan α : ℂ) = ω := by rw [normSq_ofReal, ← sq, hω_eq]
  have htan_sq_c : (1 : ℂ) + (normSq (Real.tan α : ℂ) : ℂ) = (ω : ℂ) := by
    norm_cast
  have hA2_ne : (Real.tan α : ℂ) ^ 2 ≠ 0 := by
    rw [← ofReal_pow]; exact ofReal_ne_zero.2 (by linarith)
  have hchar_iff : ∀ Lam : ℂ,
      (∃ β ∈ Set.Icc (-2 : ℝ) 2,
        ((2 - ω * β : ℝ) : ℂ) ^ 2 + Lam ^ 2 - 4 * (Real.tan α : ℂ) ^ 4 = 0) ↔
      (Lam.im = 0 ∧ -2 * (ω - 1) ≤ Lam.re ∧ Lam.re ≤ 2 * (ω - 1)) ∨
      (Lam.re = 0 ∧ -4 * Real.sqrt ω ≤ Lam.im ∧ Lam.im ≤ 4 * Real.sqrt ω) := by
    intro Lam
    constructor
    · rintro ⟨β, ⟨hβ_lo, hβ_hi⟩, hq⟩
      have hLam_sq : Lam ^ 2 = ((4 * Real.tan α ^ 4 - (2 - ω * β) ^ 2 : ℝ) : ℂ) := by
        rw [ofReal_sub, ofReal_mul, ofReal_ofNat, ofReal_pow, ofReal_pow]
        linear_combination hq
      have him2 : Lam.re = 0 ∨ Lam.im = 0 := by
        have h0 : (Lam ^ 2).im = 0 := by rw [hLam_sq, ofReal_im]
        have h2 : 2 * Lam.re * Lam.im = 0 := by
          rw [sq, mul_im] at h0; linarith
        rcases mul_eq_zero.1 h2 with h2re | him
        · exact Or.inl ((mul_eq_zero.1 h2re).resolve_left two_ne_zero)
        · exact Or.inr him
      have hre2 : Lam.re ^ 2 - Lam.im ^ 2 = 4 * Real.tan α ^ 4 - (2 - ω * β) ^ 2 := by
        have h0 : (Lam ^ 2).re = 4 * Real.tan α ^ 4 - (2 - ω * β) ^ 2 := by
          rw [hLam_sq, ofReal_re]
        simpa [sq, mul_re] using h0
      have hlo_2 : -(2 * ω + 2) ≤ 2 - ω * β := by nlinarith
      have hhi_2 : 2 - ω * β ≤ 2 * ω + 2 := by nlinarith
      have hsq_le : (2 - ω * β) ^ 2 ≤ (2 * ω + 2) ^ 2 := by nlinarith
      rcases him2 with hre | him
      · right
        refine ⟨hre, ?_⟩
        rw [hre, zero_pow two_ne_zero, zero_sub] at hre2
        have him_le : Lam.im ^ 2 ≤ (4 * Real.sqrt ω) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hω_pos.le]; nlinarith [hA_sq_real]
        exact ⟨by nlinarith [Real.sqrt_nonneg ω], by nlinarith [Real.sqrt_nonneg ω]⟩
      · left
        refine ⟨him, ?_⟩
        rw [him, zero_pow two_ne_zero, sub_zero] at hre2
        have hre_le : Lam.re ^ 2 ≤ (2 * (ω - 1)) ^ 2 := by
          nlinarith [hA_sq_real, sq_nonneg (2 - ω * β)]
        exact ⟨by nlinarith, by nlinarith⟩
    · intro h
      rcases h with ⟨him, hlo, hhi⟩ | ⟨hre, hlo, hhi⟩
      · have hLam_eq : Lam = (Lam.re : ℂ) := Complex.ext rfl (by simp [him])
        have hsq_nn : 0 ≤ 4 * Real.tan α ^ 4 - Lam.re ^ 2 := by nlinarith [hA_sq_real]
        set t : ℝ := Real.sqrt (4 * Real.tan α ^ 4 - Lam.re ^ 2)
        have ht_sq : t ^ 2 = 4 * Real.tan α ^ 4 - Lam.re ^ 2 := Real.sq_sqrt hsq_nn
        have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
        have ht_le : t ≤ 2 * Real.tan α ^ 2 := by nlinarith [sq_nonneg Lam.re]
        refine ⟨(2 - t) / ω,
          ⟨(le_div_iff₀ hω_pos).2 (by nlinarith [hA_sq_real]),
           (div_le_iff₀ hω_pos).2 (by nlinarith [hA_sq_real])⟩, ?_⟩
        have h2m : 2 - ω * ((2 - t) / ω) = t := by field_simp [hω_pos.ne']; ring
        rw [h2m, hLam_eq]; norm_cast; linarith
      · have hLam_eq : Lam = (Lam.im : ℂ) * I := Complex.ext (by simp [hre]) (by simp)
        set t : ℝ := Real.sqrt (4 * Real.tan α ^ 4 + Lam.im ^ 2)
        have ht_sq : t ^ 2 = 4 * Real.tan α ^ 4 + Lam.im ^ 2 := Real.sq_sqrt (by positivity)
        have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
        have him_sq : Lam.im ^ 2 ≤ 16 * ω := by
          have h1 : Lam.im ^ 2 ≤ (4 * Real.sqrt ω) ^ 2 := by nlinarith [Real.sqrt_nonneg ω]
          rw [mul_pow, Real.sq_sqrt hω_pos.le] at h1; linarith
        have ht_le : t ≤ 2 * ω + 2 := by nlinarith [hA_sq_real]
        have ht_ge : 2 * Real.tan α ^ 2 ≤ t := by nlinarith [sq_nonneg Lam.im]
        refine ⟨(2 - t) / ω,
          ⟨(le_div_iff₀ hω_pos).2 (by linarith),
           (div_le_iff₀ hω_pos).2 (by nlinarith [hA_sq_real])⟩, ?_⟩
        have h2m : 2 - ω * ((2 - t) / ω) = t := by field_simp [hω_pos.ne']; ring
        rw [h2m, hLam_eq, mul_pow, I_sq, mul_neg_one]
        have ht_c : (t : ℂ) ^ 2 = 4 * (Real.tan α : ℂ) ^ 4 + (Lam.im : ℂ) ^ 2 := by norm_cast
        linear_combination ht_c
  ext Lam
  simp only [Set.mem_union, Set.mem_ofPred_eq, mem_stabilitySpectrum_iff]
  rw [← hchar_iff Lam]
  constructor
  · rintro ⟨V, Vtilde, ⟨n₀, hn₀⟩, hV, hVt, hstab⟩
    have hV_sys : ∀ n : ℤ,
        V (n + 1) + V (n - 1) =
          (ω : ℂ)⁻¹ * ((2 - I * Lam) * V n - 2 * (Real.tan α : ℂ) ^ 2 * Vtilde n) ∧
        Vtilde (n + 1) + Vtilde (n - 1) =
          (ω : ℂ)⁻¹ * (-2 * (Real.tan α : ℂ) ^ 2 * V n + (2 + I * Lam) * Vtilde n) := by
      intro n
      obtain ⟨he1, he2⟩ := (isSpectralStabilityEigenfunction_iff _ _ _ _ _).1 hstab n
      simp only [constantProfile_def, conj_ofReal] at he1 he2
      rw [htan_sq_c] at he1 he2
      have hω_cast : (ω : ℂ) = 1 + (Real.tan α : ℂ) ^ 2 := by
        rw [hω_eq, ofReal_add, ofReal_one, ofReal_pow]
      constructor
      · apply mul_left_cancel₀ hωc_ne
        rw [← mul_assoc, mul_inv_cancel₀ hωc_ne, one_mul]
        linear_combination he1 + 2 * V n * hω_cast
      · apply mul_left_cancel₀ hωc_ne
        rw [← mul_assoc, mul_inv_cancel₀ hωc_ne, one_mul]
        linear_combination he2 + 2 * Vtilde n * hω_cast
    set s : ℂ := Complex.sqrt (4 * (Real.tan α : ℂ) ^ 4 - Lam ^ 2)
    have hs : s ^ 2 = 4 * (Real.tan α : ℂ) ^ 4 - Lam ^ 2 := Complex.sq_sqrt _
    set β₁ : ℂ := (2 + s) * (ω : ℂ)⁻¹
    set β₂ : ℂ := (2 - s) * (ω : ℂ)⁻¹
    have hsum_β : β₁ + β₂ = 4 * (ω : ℂ)⁻¹ := by dsimp only [β₁, β₂]; ring
    have hprod_β : β₁ * β₂ = (4 + Lam ^ 2 - 4 * (Real.tan α : ℂ) ^ 4) * (ω : ℂ)⁻¹ ^ 2 := by
      dsimp only [β₁, β₂]; linear_combination -(ω : ℂ)⁻¹ ^ 2 * hs
    have hroot_mem : ∀ β : ℂ, β ∈ ({β₁, β₂} : Set ℂ) →
        β ∈ (fun x : ℝ ↦ (x : ℂ)) '' Set.Icc (-2 : ℝ) 2 →
        ∃ r ∈ Set.Icc (-2 : ℝ) 2,
          ((2 - ω * r : ℝ) : ℂ) ^ 2 + Lam ^ 2 - 4 * (Real.tan α : ℂ) ^ 4 = 0 := by
      rintro β hβ ⟨r, hr, hreq⟩
      refine ⟨r, hr, ?_⟩
      have hr_sq : (2 - (ω : ℂ) * (r : ℂ)) ^ 2 = s ^ 2 := by
        change (r : ℂ) = β at hreq
        rw [hreq]
        rcases hβ with rfl | rfl
        · rw [show (ω : ℂ) * ((2 + s) * (ω : ℂ)⁻¹) = 2 + s by field_simp [hωc_ne]]; ring
        · rw [show (ω : ℂ) * ((2 - s) * (ω : ℂ)⁻¹) = 2 - s by field_simp [hωc_ne]]; ring
      rw [ofReal_sub, ofReal_ofNat, ofReal_mul]
      linear_combination hr_sq + hs
    by_cases h1 : β₁ ∈ (fun x : ℝ ↦ (x : ℂ)) '' Set.Icc (-2 : ℝ) 2
    · exact hroot_mem β₁ (Or.inl rfl) h1
    · by_cases h2 : β₂ ∈ (fun x : ℝ ↦ (x : ℂ)) '' Set.Icc (-2 : ℝ) 2
      · exact hroot_mem β₂ (Or.inr rfl) h2
      · exfalso
        set a₁₁ : ℂ := (ω : ℂ)⁻¹ * (2 - I * Lam) - β₂
        set a₂₂ : ℂ := (ω : ℂ)⁻¹ * (2 + I * Lam) - β₂
        set a₁₂ : ℂ := -(ω : ℂ)⁻¹ * (2 * (Real.tan α : ℂ) ^ 2)
        set Y : ℤ → ℂ := fun n ↦ a₁₁ * V n + a₁₂ * Vtilde n
        set Yt : ℤ → ℂ := fun n ↦ a₁₂ * V n + a₂₂ * Vtilde n
        have hY_rec : ∀ n : ℤ, Y (n + 1) + Y (n - 1) = β₁ * Y n := by
          intro n
          have hVn := (hV_sys n).1
          have hVtn := (hV_sys n).2
          dsimp only [Y]
          calc a₁₁ * V (n + 1) + a₁₂ * Vtilde (n + 1) + (a₁₁ * V (n - 1) + a₁₂ * Vtilde (n - 1))
              = a₁₁ * (V (n + 1) + V (n - 1)) + a₁₂ * (Vtilde (n + 1) + Vtilde (n - 1)) := by ring
            _ = a₁₁ * ((ω : ℂ)⁻¹ * ((2 - I * Lam) * V n - 2 * (Real.tan α : ℂ) ^ 2 * Vtilde n)) +
                a₁₂ * ((ω : ℂ)⁻¹ *
                  (-2 * (Real.tan α : ℂ) ^ 2 * V n + (2 + I * Lam) * Vtilde n)) := by
                rw [hVn, hVtn]
            _ = β₁ * (a₁₁ * V n + a₁₂ * Vtilde n) := by
                dsimp only [a₁₁, a₁₂]
                linear_combination V n * hprod_β -
                  (ω : ℂ)⁻¹ * ((2 - I * Lam) * V n - 2 * (Real.tan α : ℂ) ^ 2 * Vtilde n) *
                    hsum_β +
                  (ω : ℂ)⁻¹ ^ 2 * Lam ^ 2 * V n * I_sq
        have hYt_rec : ∀ n : ℤ, Yt (n + 1) + Yt (n - 1) = β₁ * Yt n := by
          intro n
          have hVn := (hV_sys n).1
          have hVtn := (hV_sys n).2
          dsimp only [Yt]
          calc a₁₂ * V (n + 1) + a₂₂ * Vtilde (n + 1) + (a₁₂ * V (n - 1) + a₂₂ * Vtilde (n - 1))
              = a₁₂ * (V (n + 1) + V (n - 1)) + a₂₂ * (Vtilde (n + 1) + Vtilde (n - 1)) := by ring
            _ = a₁₂ * ((ω : ℂ)⁻¹ * ((2 - I * Lam) * V n - 2 * (Real.tan α : ℂ) ^ 2 * Vtilde n)) +
                a₂₂ * ((ω : ℂ)⁻¹ *
                  (-2 * (Real.tan α : ℂ) ^ 2 * V n + (2 + I * Lam) * Vtilde n)) := by
                rw [hVn, hVtn]
            _ = β₁ * (a₁₂ * V n + a₂₂ * Vtilde n) := by
                dsimp only [a₁₂, a₂₂]
                linear_combination Vtilde n * hprod_β -
                  (ω : ℂ)⁻¹ * (-2 * (Real.tan α : ℂ) ^ 2 * V n + (2 + I * Lam) * Vtilde n) *
                    hsum_β +
                  (ω : ℂ)⁻¹ ^ 2 * Lam ^ 2 * Vtilde n * I_sq
        have hY0 := memℓp_infty_second_order_eq_zero (memℓp_linear_comb hV hVt a₁₁ a₁₂) hY_rec h1
        have hYt0 := memℓp_infty_second_order_eq_zero (memℓp_linear_comb hV hVt a₁₂ a₂₂) hYt_rec h1
        have hV_rec2 : ∀ n : ℤ, V (n + 1) + V (n - 1) = β₂ * V n := fun n ↦ by
          rw [(hV_sys n).1]; linear_combination hY0 n
        have hVt_rec2 : ∀ n : ℤ, Vtilde (n + 1) + Vtilde (n - 1) = β₂ * Vtilde n := fun n ↦ by
          rw [(hV_sys n).2]; linear_combination hYt0 n
        exact hn₀.elim (fun hv ↦ hv (memℓp_infty_second_order_eq_zero hV hV_rec2 h2 n₀))
          (fun hvt ↦ hvt (memℓp_infty_second_order_eq_zero hVt hVt_rec2 h2 n₀))
  · rintro ⟨β, ⟨hβ_lo, hβ_hi⟩, hq⟩
    set φ : ℝ := Real.arccos (β / 2)
    have h2cos : 2 * (Real.cos φ : ℂ) = (β : ℂ) := by
      rw [Real.cos_arccos (by linarith) (by linarith)]; push_cast; ring
    set V₀ : ℂ := 2 * (Real.tan α : ℂ) ^ 2
    set Vt₀ : ℂ := -(((ω * β - 2 : ℝ) : ℂ) + I * Lam)
    refine ⟨fun n ↦ V₀ * exp (I * φ * n), fun n ↦ Vt₀ * exp (I * φ * n),
      ⟨0, Or.inl (by
        dsimp only [V₀]; rw [Int.cast_zero, mul_zero, Complex.exp_zero, mul_one]
        exact mul_ne_zero two_ne_zero hA2_ne)⟩,
      memℓp_const_mul_exp V₀ φ, memℓp_const_mul_exp Vt₀ φ, ?_⟩
    rw [isSpectralStabilityEigenfunction_iff]
    intro n
    simp only [constantProfile_def, conj_ofReal]
    rw [htan_sq_c]
    have hsum_exp :
        exp (I * (φ : ℂ) * ((n + 1 : ℤ) : ℂ)) + exp (I * (φ : ℂ) * ((n - 1 : ℤ) : ℂ)) =
          (β : ℂ) * exp (I * (φ : ℂ) * (n : ℂ)) := by
      have h1 : exp (I * (φ : ℂ) * ((n + 1 : ℤ) : ℂ)) =
          exp (I * (φ : ℂ)) * exp (I * (φ : ℂ) * (n : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have h2 : exp (I * (φ : ℂ) * ((n - 1 : ℤ) : ℂ)) =
          exp (-(I * (φ : ℂ))) * exp (I * (φ : ℂ) * (n : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [h1, h2, ← add_mul, ← two_mul_cos_eq_exp_add φ, h2cos]
    have hω_cast : (ω : ℂ) = 1 + (Real.tan α : ℂ) ^ 2 := by
      rw [hω_eq, ofReal_add, ofReal_one, ofReal_pow]
    rw [← mul_add V₀, ← mul_add Vt₀, hsum_exp]
    dsimp only [V₀, Vt₀]
    rw [ofReal_sub, ofReal_ofNat, ofReal_mul] at hq
    rw [ofReal_sub, ofReal_mul, ofReal_ofNat]
    constructor
    · linear_combination -4 * (Real.tan α : ℂ) ^ 2 * exp (I * (φ : ℂ) * (n : ℂ)) * hω_cast
    · linear_combination -exp (I * (φ : ℂ) * (n : ℂ)) * hq -
        2 * (-((ω : ℂ) * (β : ℂ) - 2 + I * Lam)) * exp (I * (φ : ℂ) * (n : ℂ)) * hω_cast +
        Lam ^ 2 * exp (I * (φ : ℂ) * (n : ℂ)) * I_sq

/-! ### Growth-rate identities and modulational instability (Remarks 4.1 and 4.2) -/

/-- Algebraic dispersion consistency identities for the constant-amplitude wave
(`ALwaves.tex` Remark `\ref{remark-mod-stab}`): with $\omega = 1 + A^2$, $F_1 = (1 - \omega)^2$,
and $z = 2\sqrt{\omega} \cos \theta$, all three radicands for $-\Omega^2$ coincide. -/
theorem constant_growthRate_sq_identities {A ω θ : ℝ} (hω : ω = 1 + A ^ 2) :
    let F1 : ℝ := (1 - ω) ^ 2
    let z : ℝ := 2 * Real.sqrt ω * Real.cos θ
    ((1 + A ^ 2) * Real.cos (2 * θ) + A ^ 2 - ω) ^ 2 - A ^ 4 =
      4 * ω * Real.sin θ ^ 2 * (1 - ω * Real.cos θ ^ 2) ∧
    4 * ω * Real.sin θ ^ 2 * (1 - ω * Real.cos θ ^ 2) =
      (1 / 4 : ℝ) * (z ^ 4 - 4 * (1 + ω) * z ^ 2 + 4 * (1 + 2 * ω + ω ^ 2 - F1)) := by
  have hsω_sq : Real.sqrt ω ^ 2 = ω := Real.sq_sqrt (by rw [hω]; positivity)
  have hcos2 : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
  have hsin2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  dsimp only
  constructor
  · rw [hω, hcos2, hsin2]; ring
  · have hz2 : (2 * Real.sqrt ω * Real.cos θ) ^ 2 = 4 * ω * Real.cos θ ^ 2 := by
      linear_combination 4 * Real.cos θ ^ 2 * hsω_sq
    have hz4 : (2 * Real.sqrt ω * Real.cos θ) ^ 4 = 16 * ω ^ 2 * Real.cos θ ^ 4 := by
      calc (2 * Real.sqrt ω * Real.cos θ) ^ 4
          = ((2 * Real.sqrt ω * Real.cos θ) ^ 2) ^ 2 := by ring
        _ = (4 * ω * Real.cos θ ^ 2) ^ 2 := by rw [hz2]
        _ = 16 * ω ^ 2 * Real.cos θ ^ 4 := by ring
    rw [hz4, hz2, hsin2]; ring

/-- Extremal wavenumber $\theta_0 = \frac{1}{2} \arccos(\omega^{-1})$ for the constant-amplitude
modulational instability band (`ALwaves.tex` Section 4.1):
$\sin \theta_0 = \frac{\sqrt{\omega - 1}}{\sqrt{2\omega}}$,
$\cos \theta_0 = \frac{\sqrt{\omega + 1}}{\sqrt{2\omega}}$, and the growth rate attains its
maximum $\Omega_0 = \omega - 1$. -/
theorem constant_growthRate_max_point {ω : ℝ} (hω : 1 < ω) :
    let θ₀ : ℝ := (1 / 2 : ℝ) * Real.arccos ω⁻¹
    Real.sin θ₀ = Real.sqrt (ω - 1) / Real.sqrt (2 * ω) ∧
    Real.cos θ₀ = Real.sqrt (ω + 1) / Real.sqrt (2 * ω) ∧
    2 * Real.sqrt ω * Real.sin θ₀ * Real.sqrt (ω * Real.cos θ₀ ^ 2 - 1) = ω - 1 := by
  have hω_pos : 0 < ω := lt_trans zero_lt_one hω
  set θ₀ : ℝ := (1 / 2 : ℝ) * Real.arccos ω⁻¹
  have hθ₀_nn : 0 ≤ θ₀ := by dsimp only [θ₀]; linarith [Real.arccos_nonneg ω⁻¹]
  have hθ₀_le : θ₀ ≤ Real.pi / 2 := by dsimp only [θ₀]; linarith [Real.arccos_le_pi ω⁻¹]
  have hcos_2θ₀ : Real.cos (2 * θ₀) = ω⁻¹ := by
    rw [show 2 * θ₀ = Real.arccos ω⁻¹ by dsimp only [θ₀]; ring]
    exact Real.cos_arccos (by linarith [inv_pos.2 hω_pos]) (inv_le_one_of_one_le₀ hω.le)
  have hsin_sq : Real.sin θ₀ ^ 2 = (ω - 1) / (2 * ω) := by
    have h1 : Real.cos (2 * θ₀) = 1 - 2 * Real.sin θ₀ ^ 2 := by
      linarith [Real.cos_two_mul' θ₀, Real.sin_sq_add_cos_sq θ₀]
    rw [hcos_2θ₀] at h1
    field_simp [hω_pos.ne'] at h1 ⊢; linarith
  have hcos_sq : Real.cos θ₀ ^ 2 = (ω + 1) / (2 * ω) := by
    have h1 := Real.cos_two_mul θ₀
    rw [hcos_2θ₀] at h1
    field_simp [hω_pos.ne'] at h1 ⊢; linarith
  have hsin_eq : Real.sin θ₀ = Real.sqrt (ω - 1) / Real.sqrt (2 * ω) := by
    rw [← Real.sqrt_div (by linarith), ← hsin_sq,
      Real.sqrt_sq (Real.sin_nonneg_of_nonneg_of_le_pi hθ₀_nn (by linarith [Real.pi_pos]))]
  have hcos_eq : Real.cos θ₀ = Real.sqrt (ω + 1) / Real.sqrt (2 * ω) := by
    rw [← Real.sqrt_div (by linarith), ← hcos_sq,
      Real.sqrt_sq (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ₀_le⟩)]
  refine ⟨hsin_eq, hcos_eq, ?_⟩
  have hsub : ω * Real.cos θ₀ ^ 2 - 1 = (ω - 1) / 2 := by
    rw [hcos_sq]; field_simp [hω_pos.ne']; ring
  rw [hsin_eq, hsub, Real.sqrt_div (by linarith), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) ω]
  have hsqω : Real.sqrt ω ≠ 0 := Real.sqrt_ne_zero'.2 hω_pos
  calc 2 * Real.sqrt ω * (Real.sqrt (ω - 1) / (Real.sqrt 2 * Real.sqrt ω)) *
        (Real.sqrt (ω - 1) / Real.sqrt 2)
      = (2 / Real.sqrt 2 ^ 2) * (Real.sqrt ω / Real.sqrt ω) * Real.sqrt (ω - 1) ^ 2 := by ring
    _ = (2 / 2) * 1 * (ω - 1) := by
        rw [Real.sq_sqrt (by norm_num), div_self hsqω, Real.sq_sqrt (by linarith)]
    _ = ω - 1 := by ring

/-- Modulational instability of the constant-amplitude standing wave
(`ALwaves.tex` Remark `\ref{remark-Omega-0}`): the stability spectrum contains points with
strictly positive real part. -/
theorem constant_modulationally_unstable {α : ℝ} (hα0 : 0 < α) (hαpi : α < Real.pi / 2) :
    ∃ Lam ∈ stabilitySpectrum (fun n ↦ (constantProfile α n : ℂ)) (constantFreq α),
      0 < Lam.re := by
  obtain ⟨hω_gt, _, _, _, _⟩ := constant_omega_identities hα0 hαpi
  refine ⟨((2 * (constantFreq α - 1) : ℝ) : ℂ), ?_, by simp; linarith⟩
  rw [stabilitySpectrum_constant hα0 hαpi]
  left
  exact ⟨ofReal_im _, by simp; linarith, by simp⟩

/-- Maximal growth rate of the constant-amplitude standing wave
(`ALwaves.tex` Remark `\ref{remark-Omega-0}`):
$\sup \{\mathrm{Re}\,\Lambda : \Lambda \in \sigma_{\mathrm{stab}}(U, \omega)\} =
2(\omega - 1) = 2 \tan^2 \alpha > 0$. -/
theorem sSup_re_stabilitySpectrum_constant {α : ℝ} (hα0 : 0 < α) (hαpi : α < Real.pi / 2) :
    sSup (Complex.re '' stabilitySpectrum (fun n ↦ (constantProfile α n : ℂ)) (constantFreq α)) =
      2 * (constantFreq α - 1) ∧
    2 * (constantFreq α - 1) = 2 * Real.tan α ^ 2 ∧
    0 < 2 * (constantFreq α - 1) := by
  obtain ⟨hω_gt, hω_eq, _, _, _⟩ := constant_omega_identities hα0 hαpi
  have hmax : IsGreatest
      (Complex.re '' stabilitySpectrum (fun n ↦ (constantProfile α n : ℂ)) (constantFreq α))
      (2 * (constantFreq α - 1)) := by
    refine ⟨⟨((2 * (constantFreq α - 1) : ℝ) : ℂ), ?_, ofReal_re _⟩, ?_⟩
    · rw [stabilitySpectrum_constant hα0 hαpi]
      left
      exact ⟨ofReal_im _, by simp; linarith, by simp⟩
    · rintro x ⟨Lam, hLam, rfl⟩
      rw [stabilitySpectrum_constant hα0 hαpi] at hLam
      rcases hLam with ⟨_, _, hhi⟩ | ⟨hre, _, _⟩
      · exact hhi
      · rw [hre]; linarith
  exact ⟨hmax.csSup_eq, by linarith, by linarith⟩

/-! ### Commensurate periodicity and Bloch-Floquet reduction (Sections 4.2--4.3) -/

/-- Commensurate periodicity of the dnoidal profile: for $\alpha = K(k) / M$ ($M \in \mathbb{N}^+$),
$U_{n + 2M} = U_n$. -/
theorem dnoidalProfile_add_two_mul {k : ℝ} (hk : k ^ 2 < 1) {M : ℕ} (hM : M ≠ 0) (n : ℤ) :
    dnoidalProfile (legendreK k / M) k (n + 2 * (M : ℤ)) =
      dnoidalProfile (legendreK k / M) k n := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
  rw [dnoidalProfile_def, dnoidalProfile_def]
  congr 1
  set u : ℝ := legendreK k / (M : ℝ) * (n : ℝ)
  have harg : legendreK k / (M : ℝ) * ((n + 2 * (M : ℤ) : ℤ) : ℝ) =
      (u + legendreK k) + legendreK k := by
    dsimp only [u]; push_cast; field_simp [hM_ne]; ring
  rw [harg, jacobiDn_add_legendreK hk, jacobiDn_add_legendreK hk]
  have hsr : Real.sqrt (1 - k ^ 2) ≠ 0 := Real.sqrt_ne_zero'.2 (by linarith)
  field_simp [hsr]

/-- Commensurate half-period antiperiodicity of the cnoidal profile: for $\alpha = K(k) / M$
($M \in \mathbb{N}^+$), $U_{n + 2M} = -U_n$. -/
theorem cnoidalProfile_add_two_mul {k : ℝ} (hk : k ^ 2 < 1) {M : ℕ} (hM : M ≠ 0) (n : ℤ) :
    cnoidalProfile (legendreK k / M) k (n + 2 * (M : ℤ)) =
      -cnoidalProfile (legendreK k / M) k n := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
  rw [cnoidalProfile_def, cnoidalProfile_def, ← mul_neg]
  congr 1
  set u : ℝ := legendreK k / (M : ℝ) * (n : ℝ)
  have harg : legendreK k / (M : ℝ) * ((n + 2 * (M : ℤ) : ℤ) : ℝ) =
      (u + legendreK k) + legendreK k := by
    dsimp only [u]; push_cast; field_simp [hM_ne]; ring
  rw [harg, jacobiCn_add_legendreK hk, jacobiSn_add_legendreK hk, jacobiDn_add_legendreK hk]
  have hsr : Real.sqrt (1 - k ^ 2) ≠ 0 := Real.sqrt_ne_zero'.2 (by linarith)
  have hdn : jacobiDn k u ≠ 0 := (jacobiDn_pos hk u).ne'
  field_simp [hsr, hdn]

/-- Commensurate full periodicity of the cnoidal profile: for $\alpha = K(k) / M$
($M \in \mathbb{N}^+$), $U_{n + 4M} = U_n$. -/
theorem cnoidalProfile_add_four_mul {k : ℝ} (hk : k ^ 2 < 1) {M : ℕ} (hM : M ≠ 0) (n : ℤ) :
    cnoidalProfile (legendreK k / M) k (n + 4 * (M : ℤ)) =
      cnoidalProfile (legendreK k / M) k n := by
  rw [show n + 4 * (M : ℤ) = (n + 2 * (M : ℤ)) + 2 * (M : ℤ) by ring,
    cnoidalProfile_add_two_mul hk hM, cnoidalProfile_add_two_mul hk hM, neg_neg]

/-- Bloch-Floquet eigenmode ansatz `\eqref{eigenmode}`:
$P_n = \hat{P}_n e^{i \theta n}$. -/
noncomputable def floquetBlochMode (Phat : ℤ → ℂ) (θ : ℝ) (n : ℤ) : ℂ :=
  Phat n * exp (I * (θ : ℂ) * (n : ℂ))

theorem floquetBlochMode_def (Phat : ℤ → ℂ) (θ : ℝ) (n : ℤ) :
    floquetBlochMode Phat θ n = Phat n * exp (I * (θ : ℂ) * (n : ℂ)) := by
  rfl

private theorem periodic_eq_emod {α : Type*} {f : ℤ → α} {N : ℕ}
    (hf : ∀ n : ℤ, f (n + (N : ℤ)) = f n) (n : ℤ) :
    f n = f (n % (N : ℤ)) := by
  have hshift : ∀ q r : ℤ, f (r + (N : ℤ) * q) = f r := by
    intro q
    induction q using Int.induction_on with
    | zero => intro r; simp
    | succ k ih =>
      intro r
      rw [show r + (N : ℤ) * ((k : ℤ) + 1) = (r + (N : ℤ) * (k : ℤ)) + (N : ℤ) by ring, hf, ih]
    | pred k ih =>
      intro r
      rw [← hf (r + (N : ℤ) * (-(k : ℤ) - 1)),
        show r + (N : ℤ) * (-(k : ℤ) - 1) + (N : ℤ) = r + (N : ℤ) * (-(k : ℤ)) by ring, ih]
  conv_lhs => rw [show n = n % (N : ℤ) + (N : ℤ) * (n / (N : ℤ)) by
    linarith [Int.emod_add_mul_ediv n (N : ℤ)]]
  exact hshift (n / (N : ℤ)) (n % (N : ℤ))

/-- Any $N$-periodic Bloch-Floquet mode `\eqref{eigenmode}` ($N > 0$) belongs to
$\ell^\infty(\mathbb{Z})$. -/
theorem memℓp_floquetBlochMode {Phat : ℤ → ℂ} {N : ℕ} (hN : 0 < N)
    (hper : ∀ n : ℤ, Phat (n + (N : ℤ)) = Phat n) (θ : ℝ) :
    Memℓp (floquetBlochMode Phat θ) ⊤ := by
  obtain ⟨M, hM⟩ := (Set.finite_range fun j : Fin N ↦ ‖Phat (j : ℤ)‖).bddAbove
  refine memℓp_infty ⟨M, ?_⟩
  rintro _ ⟨n, rfl⟩
  dsimp only
  have harg : I * (θ : ℂ) * (n : ℂ) = ((θ * n : ℝ) : ℂ) * I := by push_cast; ring
  rw [floquetBlochMode_def, norm_mul, harg, norm_exp_ofReal_mul_I, mul_one,
    periodic_eq_emod hper n]
  have hmod_nn : 0 ≤ n % (N : ℤ) := Int.emod_nonneg n (Int.natCast_ne_zero.2 hN.ne')
  have hmod_lt : n % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos n (Int.natCast_pos.2 hN)
  set j : Fin N := ⟨(n % (N : ℤ)).toNat, by omega⟩
  have hj : (j : ℤ) = n % (N : ℤ) := Int.toNat_of_nonneg hmod_nn
  rw [← hj]
  exact hM ⟨j, rfl⟩

/-- Finite-dimensional Bloch reduction of the symmetric Floquet problem `\eqref{Floquet-spectrum}`:
for $(2M)$-periodic $U$, $\hat{P}$, and $\hat{Q}$ ($M \ge 1$), the infinite-lattice system on
$\mathbb{Z}$ for the Bloch modes `\eqref{eigenmode}` is equivalent to the finite system on
`Fin (2 * M)`. -/
theorem isSymmetricFloquetSolution_floquetBlochMode_iff_fin {U : ℤ → ℝ} {Phat Qhat : ℤ → ℂ}
    {M : ℕ} (hM : 0 < M)
    (hU : ∀ n : ℤ, U (n + 2 * (M : ℤ)) = U n)
    (hP : ∀ n : ℤ, Phat (n + 2 * (M : ℤ)) = Phat n)
    (hQ : ∀ n : ℤ, Qhat (n + 2 * (M : ℤ)) = Qhat n)
    (z : ℂ) (θ : ℝ) :
    IsSymmetricFloquetSolution U z (floquetBlochMode Phat θ) (floquetBlochMode Qhat θ) ↔
      ∀ j : Fin (2 * M),
        ((Real.sqrt (1 + U (j : ℤ) ^ 2) : ℝ) : ℂ) * Phat ((j : ℤ) + 1) * exp (I * (θ : ℂ)) +
          ((Real.sqrt (1 + U ((j : ℤ) - 1) ^ 2) : ℝ) : ℂ) * Phat ((j : ℤ) - 1) *
            exp (-(I * (θ : ℂ))) -
          ((U (j : ℤ) - U ((j : ℤ) - 1) : ℝ) : ℂ) * Qhat (j : ℤ) = z * Phat (j : ℤ) ∧
        ((Real.sqrt (1 + U (j : ℤ) ^ 2) : ℝ) : ℂ) * Qhat ((j : ℤ) + 1) * exp (I * (θ : ℂ)) +
          ((Real.sqrt (1 + U ((j : ℤ) - 1) ^ 2) : ℝ) : ℂ) * Qhat ((j : ℤ) - 1) *
            exp (-(I * (θ : ℂ))) +
          ((U (j : ℤ) - U ((j : ℤ) - 1) : ℝ) : ℂ) * Phat (j : ℤ) = z * Qhat (j : ℤ) := by
  have h2M : 0 < 2 * M := by omega
  have hcast : ((2 * M : ℕ) : ℤ) = 2 * (M : ℤ) := by push_cast; rfl
  have hU' : ∀ n : ℤ, U (n + ((2 * M : ℕ) : ℤ)) = U n := fun n ↦ by rw [hcast]; exact hU n
  have hP' : ∀ n : ℤ, Phat (n + ((2 * M : ℕ) : ℤ)) = Phat n := fun n ↦ by rw [hcast]; exact hP n
  have hQ' : ∀ n : ℤ, Qhat (n + ((2 * M : ℕ) : ℤ)) = Qhat n := fun n ↦ by rw [hcast]; exact hQ n
  have hstep_eq : ∀ n : ℤ,
      (((Real.sqrt (1 + U n ^ 2) : ℝ) : ℂ) * floquetBlochMode Phat θ (n + 1) +
        ((Real.sqrt (1 + U (n - 1) ^ 2) : ℝ) : ℂ) * floquetBlochMode Phat θ (n - 1) -
        ((U n - U (n - 1) : ℝ) : ℂ) * floquetBlochMode Qhat θ n =
          z * floquetBlochMode Phat θ n ∧
       ((Real.sqrt (1 + U n ^ 2) : ℝ) : ℂ) * floquetBlochMode Qhat θ (n + 1) +
        ((Real.sqrt (1 + U (n - 1) ^ 2) : ℝ) : ℂ) * floquetBlochMode Qhat θ (n - 1) +
        ((U n - U (n - 1) : ℝ) : ℂ) * floquetBlochMode Phat θ n =
          z * floquetBlochMode Qhat θ n) ↔
      (((Real.sqrt (1 + U n ^ 2) : ℝ) : ℂ) * Phat (n + 1) * exp (I * (θ : ℂ)) +
        ((Real.sqrt (1 + U (n - 1) ^ 2) : ℝ) : ℂ) * Phat (n - 1) * exp (-(I * (θ : ℂ))) -
        ((U n - U (n - 1) : ℝ) : ℂ) * Qhat n = z * Phat n ∧
       ((Real.sqrt (1 + U n ^ 2) : ℝ) : ℂ) * Qhat (n + 1) * exp (I * (θ : ℂ)) +
        ((Real.sqrt (1 + U (n - 1) ^ 2) : ℝ) : ℂ) * Qhat (n - 1) * exp (-(I * (θ : ℂ))) +
        ((U n - U (n - 1) : ℝ) : ℂ) * Phat n = z * Qhat n) := by
    intro n
    have hne : exp (I * (θ : ℂ) * (n : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    have hp1 : exp (I * (θ : ℂ) * ((n + 1 : ℤ) : ℂ)) =
        exp (I * (θ : ℂ)) * exp (I * (θ : ℂ) * (n : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hm1 : exp (I * (θ : ℂ) * ((n - 1 : ℤ) : ℂ)) =
        exp (-(I * (θ : ℂ))) * exp (I * (θ : ℂ) * (n : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    simp only [floquetBlochMode_def, hp1, hm1]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨mul_right_cancel₀ hne (by linear_combination h1),
        mul_right_cancel₀ hne (by linear_combination h2)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by linear_combination exp (I * (θ : ℂ) * (n : ℂ)) * h1,
        by linear_combination exp (I * (θ : ℂ) * (n : ℂ)) * h2⟩
  rw [isSymmetricFloquetSolution_iff]
  constructor
  · intro h j; exact (hstep_eq (j : ℤ)).1 (h (j : ℤ))
  · intro h n
    rw [hstep_eq n]
    have hmod_nn : 0 ≤ n % ((2 * M : ℕ) : ℤ) :=
      Int.emod_nonneg n (Int.natCast_ne_zero.2 h2M.ne')
    have hmod_lt : n % ((2 * M : ℕ) : ℤ) < ((2 * M : ℕ) : ℤ) :=
      Int.emod_lt_of_pos n (Int.natCast_pos.2 h2M)
    set j : Fin (2 * M) := ⟨(n % ((2 * M : ℕ) : ℤ)).toNat, by omega⟩
    have hj : (j : ℤ) = n % ((2 * M : ℕ) : ℤ) := Int.toNat_of_nonneg hmod_nn
    have hshift : ∀ {β : Type} (f : ℤ → β),
        (∀ m : ℤ, f (m + ((2 * M : ℕ) : ℤ)) = f m) →
        ∀ k : ℤ, f (n + k) = f ((j : ℤ) + k) := by
      intro β f hf k
      rw [periodic_eq_emod hf (n + k), periodic_eq_emod hf ((j : ℤ) + k), hj]
      congr 1
      simp only [Int.add_emod, Int.emod_emod]
    have hUn : U n = U (j : ℤ) := by simpa using hshift U hU' 0
    have hUm : U (n - 1) = U ((j : ℤ) - 1) := by simpa [sub_eq_add_neg] using hshift U hU' (-1)
    have hPn : Phat n = Phat (j : ℤ) := by simpa using hshift Phat hP' 0
    have hPp : Phat (n + 1) = Phat ((j : ℤ) + 1) := hshift Phat hP' 1
    have hPm : Phat (n - 1) = Phat ((j : ℤ) - 1) := by
      simpa [sub_eq_add_neg] using hshift Phat hP' (-1)
    have hQn : Qhat n = Qhat (j : ℤ) := by simpa using hshift Qhat hQ' 0
    have hQp : Qhat (n + 1) = Qhat ((j : ℤ) + 1) := hshift Qhat hQ' 1
    have hQm : Qhat (n - 1) = Qhat ((j : ℤ) - 1) := by
      simpa [sub_eq_add_neg] using hshift Qhat hQ' (-1)
    rw [hUn, hUm, hPn, hPp, hPm, hQn, hQp, hQm]
    exact h j

/-! ### Spectral coordinate inversions (`\eqref{square-roots}`, `\eqref{square-roots-Omega}`) -/

/-- Equivalence of $z = \lambda + \lambda^{-1}$ and the quadratic $\lambda^2 - z\lambda + 1 = 0$
for $\lambda \neq 0$ (`\eqref{square-roots}`). -/
theorem add_inv_eq_iff_quadratic {lam : ℂ} (hlam : lam ≠ 0) (z : ℂ) :
    lam + lam⁻¹ = z ↔ lam ^ 2 - z * lam + 1 = 0 := by
  constructor
  · intro h
    have hmul := congrArg (fun w : ℂ ↦ lam * w) h
    rw [mul_add, mul_inv_cancel₀ hlam] at hmul
    linear_combination hmul
  · intro h
    field_simp [hlam]
    linear_combination h

/-- Both branches $\lambda_\pm = \frac{z \pm \sqrt{z^2 - 4}}{2}$ of `\eqref{square-roots}` are
nonzero and satisfy $\lambda_\pm + \lambda_\pm^{-1} = z$. -/
theorem add_inv_root_solves (z : ℂ) (σ : Bool) :
    let lam : ℂ := (z + (if σ then 1 else -1) * Complex.sqrt (z ^ 2 - 4)) / 2
    lam ≠ 0 ∧ lam + lam⁻¹ = z := by
  set s : ℂ := if σ then 1 else -1
  have hs2 : s ^ 2 = 1 := by cases σ <;> norm_num [s]
  set lam : ℂ := (z + s * Complex.sqrt (z ^ 2 - 4)) / 2
  have hquad : lam ^ 2 - z * lam + 1 = 0 := by
    have hsq : Complex.sqrt (z ^ 2 - 4) ^ 2 = z ^ 2 - 4 := Complex.sq_sqrt (z ^ 2 - 4)
    dsimp only [lam]
    calc ((z + s * Complex.sqrt (z ^ 2 - 4)) / 2) ^ 2 -
          z * ((z + s * Complex.sqrt (z ^ 2 - 4)) / 2) + 1
        = (s ^ 2 * Complex.sqrt (z ^ 2 - 4) ^ 2 - (z ^ 2 - 4)) / 4 := by ring
      _ = (1 * (z ^ 2 - 4) - (z ^ 2 - 4)) / 4 := by rw [hs2, hsq]
      _ = 0 := by ring
  have hlam : lam ≠ 0 := fun h0 ↦ by rw [h0] at hquad; norm_num at hquad
  exact ⟨hlam, (add_inv_eq_iff_quadratic hlam z).2 hquad⟩

/-- Quartic dispersion identity `\eqref{square-roots-Omega}` relating the
$z = \lambda + \lambda^{-1}$ polynomial to the Laurent polynomial in $\lambda$:
$z^4 - 4(1 + \omega)z^2 + 4(1 + 2\omega + \omega^2 - F_1) =
\lambda^4 - 4\omega\lambda^2 + 2(1 + 2\omega^2 - 2F_1) - 4\omega\lambda^{-2} + \lambda^{-4}$. -/
theorem floquetDispersion_quartic_eq {lam : ℂ} (hlam : lam ≠ 0) (ω F1 : ℂ) :
    let z : ℂ := lam + lam⁻¹
    z ^ 4 - 4 * (1 + ω) * z ^ 2 + 4 * (1 + 2 * ω + ω ^ 2 - F1) =
      lam ^ 4 - 4 * ω * lam ^ 2 + 2 * (1 + 2 * ω ^ 2 - 2 * F1) -
        4 * ω * lam⁻¹ ^ 2 + lam⁻¹ ^ 4 := by
  dsimp only
  field_simp [hlam]
  ring

end Papers.arxiv_2303_17052

end
