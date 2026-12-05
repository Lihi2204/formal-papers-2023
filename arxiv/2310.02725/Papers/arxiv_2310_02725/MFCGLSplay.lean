module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachel Nicks, Robert Allen, Stephen
   Coombes, "Insights into oscillator network dynamics using a phase-isostable framework",
   arXiv:2310.02725v1, https://arxiv.org/abs/2310.02725. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02725.MFCGLResponse
public import Papers.arxiv_2310_02725.SplayThermodynamic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# MF-CGLE Phase-Isostable Splay States, Quintic Hopf Boundary, and Tangency

Phase-isostable splay equilibria, $N = 2$ antisynchrony, finite-$N$ and large-$N$ splay Fourier
modes, the quintic Hopf boundary, conjugate-mode counterexamples, and critical tangency at
$c_2 = \sqrt{3}$ for the MF-CGLE in Nicks, Allen, and Coombes (`arXiv:2310.02725v1`).

## Main declarations

- `Papers.«arxiv-2310.02725».MFCGL.mfcglSplayPsi`, `mfcglSplayOmega`,
  `mfcglIsoRadius_mfcglSplayPsi`, `splayPsi_mfcgl`, `splayOmega_mfcgl`,
  `isPhaseLockedState_mfcgl_splay`, `largeNSplayPsi_mfcgl`, `largeNSplayOmega_mfcgl`,
  `mfcglPIAntisyncMatrix`, `mfcglPIAntisyncMatrix_eq_splayModeMatrix`, `mfcglPIAntisyncPoly`,
  `mfcglPIAntisyncMatrix_boundaries`.
- `Papers.«arxiv-2310.02725».MFCGL.phaseFourierCoeff_mfcglH1` .. `phaseFourierCoeff_mfcglH6`,
  `mfcglLambda1` .. `mfcglLambda4`, `mfcglPISplayMatrix`, `mfcglPISplayMatrixFinite`,
  `mfcglPISplayMatrixFinite_eq_splayModeMatrix`, `mfcglPISplayMatrixFinite_classification`,
  `mfcglPISplaySigma`, `mfcglPISplayQuintic`, `mfcglPISplayMatrix_one_hopf_iff`,
  `mfcglPISplayMatrix_neg_one_hopf_iff`, `counterexample_mfcglLambda1_neg_one_ne_zero`,
  `mfcglPISplayMatrix_one_not_both_purely_imaginary`,
  `counterexample_mfcglPISplayMatrix_one_hopf_locus`,
  `mfcglEpsSyncSlope_eq_fullSplaySlope_iff`, `mfcglEpsSyncSlope_eq_piSplaySlope_iff`.

## Source correspondence

Corresponds to `PINetworks.tex` (`arXiv:2310.02725v1`):
`\label{sec:MFCGL}` (lines 607–619, 700–719), `\label{eq:antiPI}`, `\label{eq:splaystabboundary}`,
`\label{sec:AppendixD}` (lines 1070–1083, `\label{eq:lambda1MFCGL}`–`\label{eq:lambda4MFCGL}`).

## Formalization notes

In `PINetworks.tex` (`arXiv:2310.02725v1`), Appendix D
(`\label{sec:AppendixD}`, lines 1070–1083): (1) `\label{eq:lambda1MFCGL}`–
`\label{eq:lambda4MFCGL}` list only $q = 1$ and assign $0$ ($p = 1, 2, 3$) or $2(\varepsilon - 1)$
($p = 4$) to $q \ne 1$, omitting $q = -1$ ($q = N - 1$ for finite $N \ge 3$) where
$\Lambda_{-1} = \overline{\Lambda_1}$ (`mfcglPISplayMatrix_neg_one_eq_conj`,
`counterexample_mfcglLambda1_neg_one_ne_zero`); and (2) line 1079 states $\Lambda_1$ carries both
$\mu = \pm i\sigma$, whereas $\mathrm{Re}(\mathrm{tr}\,\Lambda_1) = 3\varepsilon - 2 \ne 0$
precludes both $\pm i\sigma$ in $\mathrm{spec}(\Lambda_1)$
(`mfcglPISplayMatrix_one_not_both_purely_imaginary`,
`counterexample_mfcglPISplayMatrix_one_hopf_locus`, $+i\sigma \in \mathrm{spec}(\Lambda_1)$,
$-i\sigma \in \mathrm{spec}(\Lambda_{-1})$).
-/

@[expose] public section

namespace Papers.arxiv_2310_02725.MFCGL

open Dynamics MeasureTheory
open scoped BigOperators Matrix

private lemma ofReal_cos_eq_exp (θ : ℝ) : ((Real.cos θ : ℝ) : ℂ) =
    (Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-Complex.I * (θ : ℂ))) / 2 := by
  rw [Complex.ofReal_cos, Complex.cos, mul_comm (θ : ℂ) Complex.I,
    show -(θ : ℂ) * Complex.I = -Complex.I * (θ : ℂ) by ring]
private lemma ofReal_sin_eq_exp (θ : ℝ) : ((Real.sin θ : ℝ) : ℂ) =
    (Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (-Complex.I * (θ : ℂ))) /
      (2 * Complex.I) := by
  rw [Complex.ofReal_sin, Complex.sin, mul_comm (θ : ℂ) Complex.I,
    show -(θ : ℂ) * Complex.I = -Complex.I * (θ : ℂ) by ring]
  have hI := Complex.I_ne_zero; field_simp [hI]; ring_nf; simp [Complex.I_sq]
private lemma sum_trig_splayPhase {N : ℕ} (hN : 2 ≤ N) (a b c : ℝ) :
    (∑ j : Fin N, (a + b * Real.cos (splayPhase N j) + c * Real.sin (splayPhase N j))) =
      (N : ℝ) * a := by
  have hc : (∑ j : Fin N, Real.cos (splayPhase N j)) = 0 := by
    simpa only [zero_add] using sum_cos_add_splayPhase hN 0
  have hs : (∑ j : Fin N, Real.sin (splayPhase N j)) = 0 := by
    simpa only [zero_add] using sum_sin_add_splayPhase hN 0
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum, hc, hs]; ring

/-! ### Phase-isostable splay equilibrium and bridges to `SplayFinite` and `SplayThermodynamic` -/

/-- Collective splay isostable coordinate $\Psi = \varepsilon / (2 A (\varepsilon - 1))$. -/
noncomputable def mfcglSplayPsi (c₂ ε : ℝ) : ℝ := ε / (2 * mfcglA c₂ * (ε - 1))
/-- Collective splay frequency $\Omega = c_2 - \varepsilon (c_2 - c_1)$. -/
def mfcglSplayOmega (c₁ c₂ ε : ℝ) : ℝ := c₂ - ε * (c₂ - c₁)
theorem mfcglSplayPsi_def (c₂ ε : ℝ) : mfcglSplayPsi c₂ ε = ε / (2 * mfcglA c₂ * (ε - 1)) := rfl
theorem mfcglSplayOmega_def (c₁ c₂ ε : ℝ) : mfcglSplayOmega c₁ c₂ ε = c₂ - ε * (c₂ - c₁) := rfl
/-- For $\varepsilon < 1$, `mfcglIsoRadius c₂ (mfcglSplayPsi c₂ ε) = √(1 - ε)`. -/
theorem mfcglIsoRadius_mfcglSplayPsi (c₂ : ℝ) {ε : ℝ} (hε : ε < 1) :
    mfcglIsoRadius c₂ (mfcglSplayPsi c₂ ε) = Real.sqrt (1 - ε) := by
  rw [mfcglIsoRadius_def, mfcglSplayPsi_def]; congr 1
  field_simp [mfcglA_ne_zero c₂, sub_ne_zero.mpr hε.ne]; ring

private lemma splayBeta_mfcglH {N : ℕ} (hN : 2 ≤ N) (c₁ c₂ : ℝ) :
    splayBeta N (mfcglH1 c₁ c₂) = (N : ℝ) * (c₁ - c₂) ∧
      splayBeta N (mfcglH2 c₁ c₂) + splayBeta N (mfcglH3 c₁ c₂) = 0 ∧
      splayBeta N (mfcglH4 c₁ c₂) = -(N : ℝ) * (mfcglA c₂)⁻¹ ∧
      splayBeta N (mfcglH5 c₁ c₂) = (N : ℝ) * 2 ∧ splayBeta N (mfcglH6 c₁ c₂) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [splayBeta_def]; convert sum_trig_splayPhase hN (c₁ - c₂) (c₂ - c₁) (1 + c₁ * c₂) using 1
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [mfcglH1_def]; ring
  · rw [splayBeta_def, splayBeta_def, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun _ _ ↦ by simp [mfcglH2_def, mfcglH3_def]
  · rw [splayBeta_def]
    convert sum_trig_splayPhase hN (-(mfcglA c₂)⁻¹) (mfcglA c₂)⁻¹ ((mfcglA c₂)⁻¹ * c₁) using 1
    exacts [Finset.sum_congr rfl fun _ _ ↦ by simp [mfcglH4_def]; ring, by ring]
  · rw [splayBeta_def]; convert sum_trig_splayPhase hN 2 (c₁ * c₂ - 3) (-(3 * c₁ + c₂)) using 1
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [mfcglH5_def]; ring
  · rw [splayBeta_def]; convert sum_trig_splayPhase hN 0 (1 - c₁ * c₂) (c₁ + c₂) using 1
    exacts [Finset.sum_congr rfl fun _ _ ↦ by simp [mfcglH6_def]; ring, by ring]

/-- Bridge identifying `SplayFinite.splayPsi` on `mfcglH4`–`mfcglH6` with `mfcglSplayPsi`. -/
theorem splayPsi_mfcgl {N : ℕ} (hN : 2 ≤ N) (c₁ c₂ ε : ℝ) :
    splayPsi N (-2) ε (mfcglH4 c₁ c₂) (mfcglH5 c₁ c₂) (mfcglH6 c₁ c₂) = mfcglSplayPsi c₂ ε := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨_, _, hb4, hb5, hb6⟩ := splayBeta_mfcglH hN c₁ c₂
  rw [splayPsi_def, mfcglSplayPsi_def, hb4, hb5, hb6,
    show (N : ℝ) * (-2) + ε * ((N : ℝ) * 2 + 0) = 2 * (N : ℝ) * (ε - 1) by ring]
  by_cases hε1 : ε = 1
  · subst hε1; simp
  · field_simp [hN0, mfcglA_ne_zero c₂, sub_ne_zero.mpr hε1]
/-- Bridge identifying `SplayFinite.splayOmega` on `mfcglH1`–`mfcglH6` with `mfcglSplayOmega`. -/
theorem splayOmega_mfcgl {N : ℕ} (hN : 2 ≤ N) (c₁ c₂ ε : ℝ) :
    splayOmega N c₂ (-2) ε (mfcglH1 c₁ c₂) (mfcglH2 c₁ c₂) (mfcglH3 c₁ c₂)
      (mfcglH4 c₁ c₂) (mfcglH5 c₁ c₂) (mfcglH6 c₁ c₂) = mfcglSplayOmega c₁ c₂ ε := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨hb1, hb23, _, _, _⟩ := splayBeta_mfcglH hN c₁ c₂
  rw [splayOmega_def, hb1, hb23, mul_zero, add_zero, mfcglSplayOmega_def]; field_simp [hN0]; ring
/-- For $N \ge 2$ and $\varepsilon \ne 1$, `(splayPhase N, fun _ ↦ mfcglSplayPsi c₂ ε,
mfcglSplayOmega c₁ c₂ ε)` satisfies `IsPhaseLockedState` on the MF-CGLE network. -/
theorem isPhaseLockedState_mfcgl_splay {N : ℕ} (hN : 2 ≤ N) (c₁ c₂ : ℝ) {ε : ℝ} (hε1 : ε ≠ 1) :
    IsPhaseLockedState c₂ (-2) ε (globalCoupling N)
      (mfcglH1 c₁ c₂) (mfcglH2 c₁ c₂) (mfcglH3 c₁ c₂) (mfcglH4 c₁ c₂) (mfcglH5 c₁ c₂)
      (mfcglH6 c₁ c₂) (splayPhase N) (fun _ ↦ mfcglSplayPsi c₂ ε) (mfcglSplayOmega c₁ c₂ ε) := by
  obtain ⟨hp1, hp2, hp3, hp4, hp5, hp6⟩ := periodic_mfcglH c₁ c₂
  obtain ⟨_, _, _, hb5, hb6⟩ := splayBeta_mfcglH hN c₁ c₂
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden : (N : ℝ) * (-2) +
      ε * (splayBeta N (mfcglH5 c₁ c₂) + splayBeta N (mfcglH6 c₁ c₂)) ≠ 0 := by
    rw [hb5, hb6, show (N : ℝ) * (-2) + ε * ((N : ℝ) * 2 + 0) = 2 * (N : ℝ) * (ε - 1) by ring]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hN0) (sub_ne_zero.mpr hε1)
  rw [← splayPsi_mfcgl hN c₁ c₂ ε, ← splayOmega_mfcgl hN c₁ c₂ ε]
  exact isPhaseLockedState_splay (by omega) c₂ (-2) ε _ _ _ _ _ _ hp1 hp2 hp3 hp4 hp5 hp6 hden

/-! ### Antisynchronous ($N = 2$) mode matrix and quadratic boundary -/

/-- Real $2 \times 2$ antisynchrony mode matrix $\Lambda_1$ for $N = 2$ at phase lags $0, \pi$. -/
noncomputable def mfcglPIAntisyncMatrix (c₁ c₂ ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let Ψ := mfcglSplayPsi c₂ ε
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -ε * (mfcglH1Deriv c₁ c₂ Real.pi +
        Ψ * (mfcglH2Deriv c₁ c₂ Real.pi + mfcglH3Deriv c₁ c₂ Real.pi))
    | 0, 1 => (ε / 2) * ((mfcglH3 c₁ c₂ 0 + mfcglH2 c₁ c₂ 0) +
        (-mfcglH3 c₁ c₂ Real.pi + mfcglH2 c₁ c₂ Real.pi))
    | 1, 0 => -ε * (mfcglH4Deriv c₁ c₂ Real.pi +
        Ψ * (mfcglH5Deriv c₁ c₂ Real.pi + mfcglH6Deriv c₁ c₂ Real.pi))
    | 1, 1 => (ε / 2) * ((mfcglH6 c₁ c₂ 0 + mfcglH5 c₁ c₂ 0) +
        (-mfcglH6 c₁ c₂ Real.pi + mfcglH5 c₁ c₂ Real.pi)) - 2
/-- Bridge identifying `mfcglPIAntisyncMatrix` with `splayModeMatrix` ($N = 2, q = 1$). -/
theorem mfcglPIAntisyncMatrix_eq_splayModeMatrix (c₁ c₂ ε : ℝ) :
    (mfcglPIAntisyncMatrix c₁ c₂ ε).map Complex.ofReal =
      splayModeMatrix 2 (-2) ε (mfcglH1 c₁ c₂) (mfcglH2 c₁ c₂) (mfcglH3 c₁ c₂)
        (mfcglH4 c₁ c₂) (mfcglH5 c₁ c₂) (mfcglH6 c₁ c₂) (mfcglSplayPsi c₂ ε) 1 := by
  have hs0 : splayPhase 2 0 = 0 := by simp [splayPhase_apply]
  have hs1 : splayPhase 2 1 = Real.pi := by simp [splayPhase_apply]
  have hexp0 : Complex.exp
      (2 * (Real.pi : ℂ) * Complex.I * ((0 : Fin 2) : ℕ) * (1 : ℕ) / (2 : ℕ)) = 1 := by simp
  have hexp1 : Complex.exp
      (2 * (Real.pi : ℂ) * Complex.I * ((1 : Fin 2) : ℕ) * (1 : ℕ) / (2 : ℕ)) = -1 := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((1 : Fin 2) : ℕ) * (1 : ℕ) / (2 : ℕ) =
        (Real.pi : ℂ) * Complex.I by norm_num; ring]; exact Complex.exp_pi_mul_I
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [mfcglPIAntisyncMatrix, splayModeMatrix_apply, splayLambda1_def, splayLambda2_def,
      splayLambda3_def, splayLambda4_def, Matrix.map_apply, Matrix.of_apply, Fin.sum_univ_two,
      hexp0, hexp1, hs0, hs1, deriv_mfcglH1, deriv_mfcglH2, deriv_mfcglH3, deriv_mfcglH4,
      deriv_mfcglH5, deriv_mfcglH6] <;> (push_cast; ring)
/-- Quadratic marginal stability polynomial for $N = 2$ phase-isostable antisynchrony. -/
def mfcglPIAntisyncPoly (c₁ c₂ ε : ℝ) : ℝ :=
  (c₁ ^ 2 * c₂ ^ 2 - 2 * c₁ * c₂ - 3) * ε ^ 2 +
    (4 * c₁ * c₂ + c₁ ^ 2 + 5) * ε - 2 * (c₁ * c₂ + 1)
/-- The trace of `mfcglPIAntisyncMatrix c₁ c₂ ε` equals $2(2\varepsilon - 1)$. -/
theorem mfcglPIAntisyncMatrix_trace (c₁ c₂ ε : ℝ) :
    (mfcglPIAntisyncMatrix c₁ c₂ ε).trace = 2 * (2 * ε - 1) := by
  simp [Matrix.trace_fin_two, mfcglPIAntisyncMatrix, mfcglH1Deriv_def, mfcglH2Deriv_def,
    mfcglH3Deriv_def, mfcglH5_def, mfcglH6_def]; ring

/-- For $\varepsilon \ne 1$, the determinant of `mfcglPIAntisyncMatrix c₁ c₂ ε` equals
$-(\varepsilon / (\varepsilon - 1))\,\mathrm{mfcglPIAntisyncPoly}(c_1, c_2, \varepsilon)$. -/
theorem mfcglPIAntisyncMatrix_det (c₁ c₂ : ℝ) {ε : ℝ} (hε1 : ε ≠ 1) :
    (mfcglPIAntisyncMatrix c₁ c₂ ε).det = -(ε / (ε - 1)) * mfcglPIAntisyncPoly c₁ c₂ ε := by
  simp only [Matrix.det_fin_two, mfcglPIAntisyncMatrix, Matrix.of_apply, mfcglSplayPsi,
    mfcglH1Deriv_def, mfcglH2Deriv_def, mfcglH3Deriv_def, mfcglH2_def, mfcglH3_def,
    mfcglH4Deriv_def, mfcglH5Deriv_def, mfcglH6Deriv_def, mfcglH5_def, mfcglH6_def,
    mfcglPIAntisyncPoly, Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi]
  field_simp [mfcglA_ne_zero c₂, sub_ne_zero.mpr hε1]; ring
/-- Trace and determinant vanishing conditions for `mfcglPIAntisyncMatrix` ($\varepsilon \ne 1$).
-/
theorem mfcglPIAntisyncMatrix_boundaries (c₁ c₂ : ℝ) {ε : ℝ} (hε1 : ε ≠ 1) :
    ((mfcglPIAntisyncMatrix c₁ c₂ ε).trace = 0 ↔ ε = 1 / 2) ∧
      ((mfcglPIAntisyncMatrix c₁ c₂ ε).det = 0 ↔ ε = 0 ∨ mfcglPIAntisyncPoly c₁ c₂ ε = 0) := by
  refine ⟨by rw [mfcglPIAntisyncMatrix_trace]; constructor <;> intro h <;> linarith, ?_⟩
  rw [mfcglPIAntisyncMatrix_det c₁ c₂ hε1, mul_eq_zero, neg_eq_zero, div_eq_zero_iff]
  simp [sub_ne_zero.mpr hε1]

/-! ### Canonical Fourier coefficients and splay mode matrices for $N \ge 3$ and $N \to \infty$ -/

private lemma integral_exp_I_int_mul (k : ℤ) :
    (∫ t in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))) =
      if k = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  split_ifs with hk
  · subst hk; simp
  · have hc : Complex.I * (k : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    let F : ℝ → ℂ := fun t ↦ (Complex.I * (k : ℂ))⁻¹ * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))
    have hF (t : ℝ) (_ : t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi)) :
        HasDerivAt F (Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * (k : ℂ) * (s : ℂ))
          (Complex.I * (k : ℂ)) t :=
        (((hasDerivAt_id t).ofReal_comp).const_mul (Complex.I * (k : ℂ))).congr_deriv (by simp)
      exact (hlin.cexp.const_mul (Complex.I * (k : ℂ))⁻¹).congr_deriv (by field_simp [hc])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))]
    have h2pi : Complex.exp (Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [show Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
          (k : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    dsimp only [F]; rw [h2pi, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self]
private lemma phaseFourierCoeff_trig_combo (a b c : ℝ) (n : ℤ) :
    phaseFourierCoeff (fun t ↦ a + b * Real.cos t + c * Real.sin t) n =
      (if n = 0 then (a : ℂ) else 0) +
        (if n = 1 then ((b : ℂ) - Complex.I * (c : ℂ)) / 2 else 0) +
        (if n = -1 then ((b : ℂ) + Complex.I * (c : ℂ)) / 2 else 0) := by
  have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne'
  have hrewrite (t : ℝ) : (((a + b * Real.cos t + c * Real.sin t : ℝ) : ℂ) *
      Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ))) =
      (a : ℂ) * Complex.exp (Complex.I * ((0 - n : ℤ) : ℂ) * (t : ℂ)) +
        (((b : ℂ) - Complex.I * (c : ℂ)) / 2) *
          Complex.exp (Complex.I * ((1 - n : ℤ) : ℂ) * (t : ℂ)) +
        (((b : ℂ) + Complex.I * (c : ℂ)) / 2) *
          Complex.exp (Complex.I * ((-1 - n : ℤ) : ℂ) * (t : ℂ)) := by
    have hexp (k : ℤ) : Complex.exp (Complex.I * ((k - n : ℤ) : ℂ) * (t : ℂ)) =
        Complex.exp ((k : ℂ) * Complex.I * (t : ℂ)) *
          Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp 0, hexp 1, hexp (-1), Int.cast_zero, zero_mul, zero_mul, Complex.exp_zero, one_mul,
      Int.cast_one, one_mul, Int.cast_neg, Int.cast_one, neg_one_mul, Complex.ofReal_add,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul, ofReal_cos_eq_exp,
      ofReal_sin_eq_exp]
    have hI := Complex.I_ne_zero; field_simp [hI]; ring_nf; simp [Complex.I_sq]; ring
  rw [phaseFourierCoeff_eq_integral]; simp only [hrewrite]
  have hint (c₀ : ℂ) (k : ℤ) : IntervalIntegrable
      (fun t : ℝ ↦ c₀ * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))) volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
  have hcancel (c₀ : ℂ) (P : Prop) [Decidable P] :
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (c₀ * if P then ((2 * Real.pi : ℝ) : ℂ) else 0) =
        if P then c₀ else 0 := by
    split_ifs <;> [(rw [← mul_assoc, mul_comm _ c₀, mul_assoc, inv_mul_cancel₀ h2pi, mul_one]);
      simp]
  rw [intervalIntegral.integral_add ((hint _ _).add (hint _ _)) (hint _ _),
    intervalIntegral.integral_add (hint _ _) (hint _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_exp_I_int_mul (0 - n), integral_exp_I_int_mul (1 - n),
    integral_exp_I_int_mul (-1 - n),
    show (2 * (Real.pi : ℂ))⁻¹ = ((2 * Real.pi : ℝ) : ℂ)⁻¹ by push_cast; rfl,
    mul_add, mul_add, hcancel, hcancel, hcancel]
  simp only [zero_sub, neg_eq_zero, show (1 - n = 0) ↔ (n = 1) by omega,
    show (-1 - n = 0) ↔ (n = -1) by omega]

/-- Exact complex Fourier coefficients of `mfcglH1 c₁ c₂` via `Defs.phaseFourierCoeff`. -/
theorem phaseFourierCoeff_mfcglH1 (c₁ c₂ : ℝ) (n : ℤ) :
    phaseFourierCoeff (mfcglH1 c₁ c₂) n = (if n = 0 then ((c₁ - c₂ : ℝ) : ℂ) else 0) +
      (if n = 1 then (((c₂ - c₁ : ℝ) : ℂ) - Complex.I * ((1 + c₁ * c₂ : ℝ) : ℂ)) / 2 else 0) +
      (if n = -1 then
        (((c₂ - c₁ : ℝ) : ℂ) + Complex.I * ((1 + c₁ * c₂ : ℝ) : ℂ)) / 2 else 0) := by
  rw [show mfcglH1 c₁ c₂ = fun t ↦ (c₁ - c₂) + (c₂ - c₁) * Real.cos t + (1 + c₁ * c₂) * Real.sin t
    by ext t; simp [mfcglH1_def]; ring, phaseFourierCoeff_trig_combo]
/-- Exact complex Fourier coefficients of `mfcglH2 c₁ c₂` via `Defs.phaseFourierCoeff`. -/
theorem phaseFourierCoeff_mfcglH2 (c₁ c₂ : ℝ) (n : ℤ) :
    phaseFourierCoeff (mfcglH2 c₁ c₂) n =
      (if n = 1 then ((mfcglA c₂ * (1 + c₂ ^ 2) : ℝ) : ℂ) * ((c₁ : ℂ) + Complex.I) / 2 else 0) +
        (if n = -1 then
          ((mfcglA c₂ * (1 + c₂ ^ 2) : ℝ) : ℂ) * ((c₁ : ℂ) - Complex.I) / 2 else 0) := by
  rw [show mfcglH2 c₁ c₂ = fun t ↦ 0 + (mfcglA c₂ * (1 + c₂ ^ 2) * c₁) * Real.cos t +
    (-(mfcglA c₂ * (1 + c₂ ^ 2))) * Real.sin t by ext t; simp [mfcglH2_def]; ring,
    phaseFourierCoeff_trig_combo]; split_ifs <;> push_cast <;> ring
/-- Exact complex Fourier coefficients of `mfcglH3 c₁ c₂` via `Defs.phaseFourierCoeff`. -/
theorem phaseFourierCoeff_mfcglH3 (c₁ c₂ : ℝ) (n : ℤ) :
    phaseFourierCoeff (mfcglH3 c₁ c₂) n = -phaseFourierCoeff (mfcglH2 c₁ c₂) n := by
  simp only [phaseFourierCoeff_eq_integral, mfcglH3_def, mfcglH2_def, Complex.ofReal_neg, neg_mul,
    intervalIntegral.integral_neg, mul_neg]
/-- Exact complex Fourier coefficients of `mfcglH4 c₁ c₂` via `Defs.phaseFourierCoeff`. -/
theorem phaseFourierCoeff_mfcglH4 (c₁ c₂ : ℝ) (n : ℤ) :
    phaseFourierCoeff (mfcglH4 c₁ c₂) n = (if n = 0 then ((-(mfcglA c₂)⁻¹ : ℝ) : ℂ) else 0) +
      (if n = 1 then (((mfcglA c₂)⁻¹ : ℝ) : ℂ) * (1 - Complex.I * (c₁ : ℂ)) / 2 else 0) +
      (if n = -1 then (((mfcglA c₂)⁻¹ : ℝ) : ℂ) * (1 + Complex.I * (c₁ : ℂ)) / 2 else 0) := by
  rw [show mfcglH4 c₁ c₂ = fun t ↦ -(mfcglA c₂)⁻¹ + (mfcglA c₂)⁻¹ * Real.cos t +
    ((mfcglA c₂)⁻¹ * c₁) * Real.sin t by ext t; simp [mfcglH4_def]; ring,
    phaseFourierCoeff_trig_combo]; split_ifs <;> push_cast <;> ring
/-- Exact complex Fourier coefficients of `mfcglH5 c₁ c₂` via `Defs.phaseFourierCoeff`. -/
theorem phaseFourierCoeff_mfcglH5 (c₁ c₂ : ℝ) (n : ℤ) :
    phaseFourierCoeff (mfcglH5 c₁ c₂) n = (if n = 0 then (2 : ℂ) else 0) +
      (if n = 1 then (((c₁ * c₂ - 3 : ℝ) : ℂ) + Complex.I * ((3 * c₁ + c₂ : ℝ) : ℂ)) / 2 else 0) +
      (if n = -1 then
        (((c₁ * c₂ - 3 : ℝ) : ℂ) - Complex.I * ((3 * c₁ + c₂ : ℝ) : ℂ)) / 2 else 0) := by
  rw [show mfcglH5 c₁ c₂ = fun t ↦ 2 + (c₁ * c₂ - 3) * Real.cos t + (-(3 * c₁ + c₂)) * Real.sin t
    by ext t; simp [mfcglH5_def]; ring, phaseFourierCoeff_trig_combo]
  split_ifs <;> push_cast <;> ring
/-- Exact complex Fourier coefficients of `mfcglH6 c₁ c₂` via `Defs.phaseFourierCoeff`. -/
theorem phaseFourierCoeff_mfcglH6 (c₁ c₂ : ℝ) (n : ℤ) :
    phaseFourierCoeff (mfcglH6 c₁ c₂) n =
      (if n = 1 then (((1 - c₁ * c₂ : ℝ) : ℂ) - Complex.I * ((c₁ + c₂ : ℝ) : ℂ)) / 2 else 0) +
        (if n = -1 then
          (((1 - c₁ * c₂ : ℝ) : ℂ) + Complex.I * ((c₁ + c₂ : ℝ) : ℂ)) / 2 else 0) := by
  rw [show mfcglH6 c₁ c₂ = fun t ↦ 0 + (1 - c₁ * c₂) * Real.cos t + (c₁ + c₂) * Real.sin t
    by ext t; simp [mfcglH6_def]; ring, phaseFourierCoeff_trig_combo]
  split_ifs <;> push_cast <;> ring
private lemma avg_eq_of_phaseFourierCoeff_zero {f : ℝ → ℝ} {v : ℝ}
    (h : phaseFourierCoeff f 0 = (v : ℂ)) :
    (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), f t = v :=
  Complex.ofReal_injective ((phaseFourierCoeff_zero f).symm.trans h)
/-- Exact bridge identifying `SplayThermodynamic.largeNSplayPsi` with `mfcglSplayPsi`. -/
theorem largeNSplayPsi_mfcgl (c₁ c₂ ε : ℝ) :
    largeNSplayPsi (-2) ε (mfcglH4 c₁ c₂) (mfcglH5 c₁ c₂) (mfcglH6 c₁ c₂) =
      mfcglSplayPsi c₂ ε := by
  rw [largeNSplayPsi_def,
    avg_eq_of_phaseFourierCoeff_zero (v := -(mfcglA c₂)⁻¹) (by simp [phaseFourierCoeff_mfcglH4]),
    avg_eq_of_phaseFourierCoeff_zero (v := 2) (by simp [phaseFourierCoeff_mfcglH5]),
    avg_eq_of_phaseFourierCoeff_zero (v := 0) (by simp [phaseFourierCoeff_mfcglH6]),
    mfcglSplayPsi_def, show (-2 : ℝ) + ε * (2 + 0) = 2 * (ε - 1) by ring]
  rcases eq_or_ne ε 1 with rfl | h1 <;> [simp; field_simp [mfcglA_ne_zero c₂, sub_ne_zero.mpr h1]]
/-- Exact bridge identifying `SplayThermodynamic.largeNSplayOmega` with `mfcglSplayOmega`. -/
theorem largeNSplayOmega_mfcgl (c₁ c₂ ε : ℝ) :
    largeNSplayOmega c₂ (-2) ε (mfcglH1 c₁ c₂) (mfcglH2 c₁ c₂) (mfcglH3 c₁ c₂)
      (mfcglH4 c₁ c₂) (mfcglH5 c₁ c₂) (mfcglH6 c₁ c₂) = mfcglSplayOmega c₁ c₂ ε := by
  rw [largeNSplayOmega_def,
    avg_eq_of_phaseFourierCoeff_zero (v := c₁ - c₂) (by simp [phaseFourierCoeff_mfcglH1]),
    avg_eq_of_phaseFourierCoeff_zero (v := 0) (by simp [phaseFourierCoeff_mfcglH2]),
    avg_eq_of_phaseFourierCoeff_zero (v := 0)
      (by simp [phaseFourierCoeff_mfcglH3, phaseFourierCoeff_mfcglH2]),
    mfcglSplayOmega_def]; ring
/-- Large-$N$ splay eigenvalue entry $\lambda_q^{(1)}$ defined on `Defs.phaseFourierCoeff`. -/
noncomputable def mfcglLambda1 (c₁ c₂ ε : ℝ) (q : ℤ) : ℂ :=
  -(ε : ℂ) * Complex.I * (q : ℂ) * (phaseFourierCoeff (mfcglH1 c₁ c₂) (-q) +
    ((mfcglSplayPsi c₂ ε : ℝ) : ℂ) *
      (phaseFourierCoeff (mfcglH2 c₁ c₂) (-q) + phaseFourierCoeff (mfcglH3 c₁ c₂) (-q)))
/-- Large-$N$ splay eigenvalue entry $\lambda_q^{(2)}$ defined on `Defs.phaseFourierCoeff`. -/
noncomputable def mfcglLambda2 (c₁ c₂ ε : ℝ) (q : ℤ) : ℂ :=
  (ε : ℂ) * (phaseFourierCoeff (mfcglH3 c₁ c₂) (-q) + phaseFourierCoeff (mfcglH2 c₁ c₂) 0)
/-- Large-$N$ splay eigenvalue entry $\lambda_q^{(3)}$ defined on `Defs.phaseFourierCoeff`. -/
noncomputable def mfcglLambda3 (c₁ c₂ ε : ℝ) (q : ℤ) : ℂ :=
  -(ε : ℂ) * Complex.I * (q : ℂ) * (phaseFourierCoeff (mfcglH4 c₁ c₂) (-q) +
    ((mfcglSplayPsi c₂ ε : ℝ) : ℂ) *
      (phaseFourierCoeff (mfcglH5 c₁ c₂) (-q) + phaseFourierCoeff (mfcglH6 c₁ c₂) (-q)))
/-- Large-$N$ splay eigenvalue entry $\lambda_q^{(4)}$ ($\kappa = -2$). -/
noncomputable def mfcglLambda4 (c₁ c₂ ε : ℝ) (q : ℤ) : ℂ :=
  (-2 : ℂ) + (ε : ℂ) *
    (phaseFourierCoeff (mfcglH6 c₁ c₂) (-q) + phaseFourierCoeff (mfcglH5 c₁ c₂) 0)
/-- Complex $2 \times 2$ mode stability matrix $\Lambda_q$ of the large-$N$ splay state. -/
noncomputable def mfcglPISplayMatrix (c₁ c₂ ε : ℝ) (q : ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => mfcglLambda1 c₁ c₂ ε q | 0, 1 => mfcglLambda2 c₁ c₂ ε q
    | 1, 0 => mfcglLambda3 c₁ c₂ ε q | 1, 1 => mfcglLambda4 c₁ c₂ ε q
/-- Bridge identifying `mfcglLambda1`..`mfcglLambda4` with `largeNSplayLambda1`..`4`. -/
theorem mfcglLambda_eq_largeNSplayLambda (c₁ c₂ ε : ℝ) (q : ℕ) :
    mfcglLambda1 c₁ c₂ ε q = largeNSplayLambda1 ε (mfcglH1 c₁ c₂) (mfcglH2 c₁ c₂) (mfcglH3 c₁ c₂)
        (mfcglSplayPsi c₂ ε) q ∧
      mfcglLambda2 c₁ c₂ ε q = largeNSplayLambda2 ε (mfcglH2 c₁ c₂) (mfcglH3 c₁ c₂) q ∧
      mfcglLambda3 c₁ c₂ ε q = largeNSplayLambda3 ε (mfcglH4 c₁ c₂) (mfcglH5 c₁ c₂)
        (mfcglH6 c₁ c₂) (mfcglSplayPsi c₂ ε) q ∧
      mfcglLambda4 c₁ c₂ ε q = largeNSplayLambda4 (-2) ε (mfcglH5 c₁ c₂) (mfcglH6 c₁ c₂) q :=
  ⟨by simp [mfcglLambda1, largeNSplayLambda1_def], by simp [mfcglLambda2, largeNSplayLambda2_def],
   by simp [mfcglLambda3, largeNSplayLambda3_def], by simp [mfcglLambda4, largeNSplayLambda4_def]⟩
/-- Closed-form expression for $\lambda_1^{(1)}$. -/
theorem mfcglLambda1_one (c₁ c₂ ε : ℝ) : mfcglLambda1 c₁ c₂ ε 1 =
    -(ε : ℂ) * Complex.I * (Complex.I * ((1 + c₁ * c₂ : ℝ) : ℂ) + ((c₂ - c₁ : ℝ) : ℂ)) / 2 := by
  simp only [mfcglLambda1, phaseFourierCoeff_mfcglH1, phaseFourierCoeff_mfcglH3, add_neg_cancel,
    mul_zero, add_zero]; norm_num; ring
/-- Closed-form expression for $\lambda_1^{(2)}$. -/
theorem mfcglLambda2_one (c₁ c₂ ε : ℝ) : mfcglLambda2 c₁ c₂ ε 1 =
    ((mfcglA c₂ : ℝ) : ℂ) * (Complex.I - (c₁ : ℂ)) * ((1 + c₂ ^ 2 : ℝ) : ℂ) * (ε : ℂ) / 2 := by
  simp only [mfcglLambda2, phaseFourierCoeff_mfcglH3, phaseFourierCoeff_mfcglH2]; norm_num; ring
/-- Closed-form expression for $\lambda_1^{(3)}$ when $\varepsilon \ne 1$. -/
theorem mfcglLambda3_one (c₁ c₂ : ℝ) {ε : ℝ} (hε1 : ε ≠ 1) : mfcglLambda3 c₁ c₂ ε 1 =
    (ε : ℂ) * Complex.I * (Complex.I * (c₁ : ℂ) + 1) /
      (2 * ((mfcglA c₂ : ℝ) : ℂ) * ((ε - 1 : ℝ) : ℂ)) := by
  have hA : ((mfcglA c₂ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mfcglA_ne_zero c₂)
  have hε1c' : (ε : ℂ) - 1 ≠ 0 := by exact_mod_cast (sub_ne_zero.mpr hε1)
  simp only [mfcglLambda3, phaseFourierCoeff_mfcglH4, phaseFourierCoeff_mfcglH5,
    phaseFourierCoeff_mfcglH6, mfcglSplayPsi]; norm_num; field_simp [hA, hε1c']; ring
/-- Closed-form expression for $\lambda_1^{(4)}$. -/
theorem mfcglLambda4_one (c₁ c₂ ε : ℝ) : mfcglLambda4 c₁ c₂ ε 1 =
    (-2 : ℂ) + (ε : ℂ) * ((Complex.I - (c₁ : ℂ)) * (c₂ : ℂ) + Complex.I * (c₁ : ℂ) + 5) / 2 := by
  simp only [mfcglLambda4, phaseFourierCoeff_mfcglH6, phaseFourierCoeff_mfcglH5]; norm_num; ring
/-- The $q = -1$ mode matrix $\Lambda_{-1}$ is the entrywise complex conjugate of $\Lambda_1$. -/
theorem mfcglPISplayMatrix_neg_one_eq_conj (c₁ c₂ ε : ℝ) :
    mfcglPISplayMatrix c₁ c₂ ε (-1) = (mfcglPISplayMatrix c₁ c₂ ε 1).map (starRingEnd ℂ) := by
  have hm10 : ((-1 : ℤ) = 0) ↔ False := by decide
  have hm11 : ((-1 : ℤ) = 1) ↔ False := by decide
  have h1m1 : ((1 : ℤ) = -1) ↔ False := by decide
  have h0m1 : ((0 : ℤ) = -1) ↔ False := by decide
  have h2 : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat (starRingEnd ℂ) 2
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [mfcglPISplayMatrix, Matrix.map_apply, Matrix.of_apply, mfcglLambda1, mfcglLambda2,
      mfcglLambda3, mfcglLambda4, phaseFourierCoeff_mfcglH1, phaseFourierCoeff_mfcglH2,
      phaseFourierCoeff_mfcglH3, phaseFourierCoeff_mfcglH4, phaseFourierCoeff_mfcglH5,
      phaseFourierCoeff_mfcglH6, hm10, hm11, h1m1, h0m1, Int.reduceNeg, neg_neg, zero_ne_one,
      one_ne_zero, ↓reduceIte, Int.cast_one, Int.cast_neg, add_zero, zero_add, add_neg_cancel,
      mul_zero, map_add, map_sub, map_mul, map_neg, map_div₀, map_one, Complex.conj_ofReal,
      Complex.conj_I, h2] <;> ring
/-- For $q = 0$ and $|q| \ge 2$, $\Lambda_q = \mathrm{diag}(0, 2(\varepsilon - 1))$. -/
theorem mfcglPISplayMatrix_trivial_mode (c₁ c₂ ε : ℝ) {q : ℤ} (hq1 : q ≠ 1) (hqm1 : q ≠ -1) :
    mfcglPISplayMatrix c₁ c₂ ε q = Matrix.of fun i j ↦
      match i, j with | 0, 0 => 0 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => ((2 * (ε - 1) : ℝ) : ℂ) := by
  have hnq1 : -q ≠ 1 := by omega
  have hnqm1 : -q ≠ -1 := by omega
  ext i j; fin_cases i <;> fin_cases j
  · simp only [mfcglPISplayMatrix, Matrix.of_apply, mfcglLambda1, phaseFourierCoeff_mfcglH1,
      phaseFourierCoeff_mfcglH3, add_neg_cancel, mul_zero, add_zero, hnq1, hnqm1, ↓reduceIte]
    by_cases hq0 : q = 0 <;> [subst hq0; skip] <;> simp [neg_ne_zero.mpr, *]
  · simp [mfcglPISplayMatrix, mfcglLambda2, phaseFourierCoeff_mfcglH3, phaseFourierCoeff_mfcglH2,
      hnq1, hnqm1]
  · simp only [mfcglPISplayMatrix, Matrix.of_apply, mfcglLambda3, phaseFourierCoeff_mfcglH4,
      phaseFourierCoeff_mfcglH5, phaseFourierCoeff_mfcglH6, hnq1, hnqm1, ↓reduceIte]
    by_cases hq0 : q = 0 <;> [subst hq0; skip] <;> simp [neg_ne_zero.mpr, *]
  · simp only [mfcglPISplayMatrix, Matrix.of_apply, mfcglLambda4, phaseFourierCoeff_mfcglH6,
      phaseFourierCoeff_mfcglH5, hnq1, hnqm1, ↓reduceIte]; norm_num; ring

/-- Finite-$N$ splay mode matrix $\Lambda_q$ constructed from discrete circulant sums. -/
noncomputable def mfcglPISplayMatrixFinite (N : ℕ) (c₁ c₂ ε : ℝ) (q : ℕ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  let Ψ := mfcglSplayPsi c₂ ε
  let ζ : Fin N → ℂ := fun m ↦
    Complex.exp (Complex.I * ((2 * Real.pi * (m : ℕ) * (q : ℝ) / (N : ℝ) : ℝ) : ℂ))
  let φ : Fin N → ℝ := splayPhase N
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => ((ε / (N : ℝ) : ℝ) : ℂ) * ∑ m : Fin N,
        (((mfcglH1Deriv c₁ c₂ (φ m) +
          Ψ * (mfcglH2Deriv c₁ c₂ (φ m) + mfcglH3Deriv c₁ c₂ (φ m))) : ℝ) : ℂ) * (ζ m - 1)
    | 0, 1 => ((ε / (N : ℝ) : ℝ) : ℂ) * ∑ m : Fin N,
        (((mfcglH3 c₁ c₂ (φ m) : ℝ) : ℂ) * ζ m + ((mfcglH2 c₁ c₂ (φ m) : ℝ) : ℂ))
    | 1, 0 => ((ε / (N : ℝ) : ℝ) : ℂ) * ∑ m : Fin N,
        (((mfcglH4Deriv c₁ c₂ (φ m) +
          Ψ * (mfcglH5Deriv c₁ c₂ (φ m) + mfcglH6Deriv c₁ c₂ (φ m))) : ℝ) : ℂ) * (ζ m - 1)
    | 1, 1 => ((ε / (N : ℝ) : ℝ) : ℂ) * ∑ m : Fin N,
        (((mfcglH6 c₁ c₂ (φ m) : ℝ) : ℂ) * ζ m + ((mfcglH5 c₁ c₂ (φ m) : ℝ) : ℂ)) - 2
/-- Exact bridge identifying `mfcglPISplayMatrixFinite` with `SplayFinite.splayModeMatrix`. -/
theorem mfcglPISplayMatrixFinite_eq_splayModeMatrix (N : ℕ) (c₁ c₂ ε : ℝ) (q : ℕ) :
    mfcglPISplayMatrixFinite N c₁ c₂ ε q =
      splayModeMatrix N (-2) ε (mfcglH1 c₁ c₂) (mfcglH2 c₁ c₂) (mfcglH3 c₁ c₂)
        (mfcglH4 c₁ c₂) (mfcglH5 c₁ c₂) (mfcglH6 c₁ c₂) (mfcglSplayPsi c₂ ε) q := by
  have hexp (m : Fin N) :
      Complex.exp (Complex.I * ((2 * Real.pi * (m : ℕ) * (q : ℝ) / (N : ℝ) : ℝ) : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * (m : ℕ) * q / N) := by congr 1; push_cast; ring
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [mfcglPISplayMatrixFinite, splayModeMatrix_apply, splayLambda1_def,
      splayLambda2_def, splayLambda3_def, splayLambda4_def, Matrix.of_apply, hexp,
      deriv_mfcglH1, deriv_mfcglH2, deriv_mfcglH3, deriv_mfcglH4, deriv_mfcglH5, deriv_mfcglH6]
  push_cast; ring

private lemma discrete_first_harmonic_sum {N : ℕ} (hN : 3 ≤ N) (ε b c : ℝ) {q : ℕ} {q' : ℤ}
    (hd1 : ((N : ℤ) ∣ ((q : ℤ) + 1)) ↔ q' = -1) (hdm1 : ((N : ℤ) ∣ ((q : ℤ) - 1)) ↔ q' = 1) :
    ((ε / (N : ℝ) : ℝ) : ℂ) * (∑ m : Fin N,
      (((b * Real.cos (splayPhase N m) + c * Real.sin (splayPhase N m) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((2 * Real.pi * (m : ℕ) * (q : ℝ) / (N : ℝ) : ℝ) : ℂ)))) =
      (ε : ℂ) * ((if q' = -1 then ((b : ℂ) - Complex.I * (c : ℂ)) / 2 else 0) +
        (if q' = 1 then ((b : ℂ) + Complex.I * (c : ℂ)) / 2 else 0)) := by
  have h1 : 1 ≤ N := by omega
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hshift (m : Fin N) (s : ℤ) : Complex.exp (Complex.I *
      ((2 * Real.pi * (m : ℕ) * (((q : ℤ) + s : ℤ) : ℝ) / (N : ℝ) : ℝ) : ℂ)) =
      Complex.exp ((s : ℂ) * Complex.I * (splayPhase N m : ℂ)) * Complex.exp
        (Complex.I * ((2 * Real.pi * (m : ℕ) * (q : ℝ) / (N : ℝ) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, splayPhase_apply]; congr 1; push_cast; ring
  have hrew (m : Fin N) :
      (((b * Real.cos (splayPhase N m) + c * Real.sin (splayPhase N m) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((2 * Real.pi * (m : ℕ) * (q : ℝ) / (N : ℝ) : ℝ) : ℂ))) =
      (((b : ℂ) - Complex.I * (c : ℂ)) / 2) * Complex.exp (Complex.I *
        ((2 * Real.pi * (m : ℕ) * (((q : ℤ) + 1 : ℤ) : ℝ) / (N : ℝ) : ℝ) : ℂ)) +
      (((b : ℂ) + Complex.I * (c : ℂ)) / 2) * Complex.exp (Complex.I *
        ((2 * Real.pi * (m : ℕ) * (((q : ℤ) + (-1 : ℤ) : ℤ) : ℝ) / (N : ℝ) : ℝ) : ℂ)) := by
    rw [hshift m 1, hshift m (-1), Int.cast_one, one_mul, Int.cast_neg, Int.cast_one, neg_one_mul,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul, ofReal_cos_eq_exp,
      ofReal_sin_eq_exp]
    have hI := Complex.I_ne_zero; field_simp [hI]; ring_nf; simp [Complex.I_sq]; ring
  simp_rw [hrew, show (q : ℤ) + (-1 : ℤ) = (q : ℤ) - 1 by ring]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_exp_splay_harmonic h1 ((q : ℤ) + 1), sum_exp_splay_harmonic h1 ((q : ℤ) - 1)]
  simp only [hd1, hdm1, Complex.ofReal_div, Complex.ofReal_natCast]
  split_ifs <;> field_simp [hN0] <;> ring
private lemma mfcglPISplayMatrixFinite_eq_mode {N : ℕ} (hN : 3 ≤ N) (c₁ c₂ ε : ℝ)
    {q : ℕ} {q' : ℤ} (hq' : q' = 1 ∨ q' = -1 ∨ q' = 0)
    (hd1 : ((N : ℤ) ∣ ((q : ℤ) + 1)) ↔ q' = -1) (hdm1 : ((N : ℤ) ∣ ((q : ℤ) - 1)) ↔ q' = 1) :
    mfcglPISplayMatrixFinite N c₁ c₂ ε q = mfcglPISplayMatrix c₁ c₂ ε q' := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN2 : 2 ≤ N := by omega
  have h0_sum (b c : ℝ) : (∑ m : Fin N,
      (((b * Real.cos (splayPhase N m) + c * Real.sin (splayPhase N m) : ℝ) : ℂ))) = 0 := by
    have h0r := sum_trig_splayPhase hN2 0 b c; simp only [zero_add, mul_zero] at h0r
    rw [← Complex.ofReal_sum, h0r, Complex.ofReal_zero]
  ext i j; fin_cases i <;> fin_cases j
  · simp only [mfcglPISplayMatrixFinite, mfcglPISplayMatrix, mfcglLambda1, Matrix.of_apply,
      phaseFourierCoeff_mfcglH1, phaseFourierCoeff_mfcglH3, add_neg_cancel, mul_zero, add_zero]
    have hsimp (m : Fin N) : mfcglH1Deriv c₁ c₂ (splayPhase N m) + mfcglSplayPsi c₂ ε *
        (mfcglH2Deriv c₁ c₂ (splayPhase N m) + mfcglH3Deriv c₁ c₂ (splayPhase N m)) =
        (1 + c₁ * c₂) * Real.cos (splayPhase N m) + (-(c₂ - c₁)) * Real.sin (splayPhase N m) := by
      simp [mfcglH1Deriv_def, mfcglH2Deriv_def, mfcglH3Deriv_def]; ring
    simp_rw [hsimp, mul_sub, mul_one, Finset.sum_sub_distrib, h0_sum, sub_zero,
      discrete_first_harmonic_sum hN ε _ _ hd1 hdm1]
    rcases hq' with rfl | rfl | rfl <;> [(norm_num; ring_nf; simp [Complex.I_sq]; ring);
      (norm_num; ring_nf; simp [Complex.I_sq]; ring); simp]
  · simp only [mfcglPISplayMatrixFinite, mfcglPISplayMatrix, mfcglLambda2, Matrix.of_apply,
      phaseFourierCoeff_mfcglH3, phaseFourierCoeff_mfcglH2]
    rw [Finset.sum_add_distrib, mul_add]
    have h3rw (m : Fin N) : mfcglH3 c₁ c₂ (splayPhase N m) =
        (-(mfcglA c₂ * (1 + c₂ ^ 2) * c₁)) * Real.cos (splayPhase N m) +
          (mfcglA c₂ * (1 + c₂ ^ 2)) * Real.sin (splayPhase N m) := by simp [mfcglH3_def]; ring
    have h2rw (m : Fin N) : mfcglH2 c₁ c₂ (splayPhase N m) =
        (mfcglA c₂ * (1 + c₂ ^ 2) * c₁) * Real.cos (splayPhase N m) +
          (-(mfcglA c₂ * (1 + c₂ ^ 2))) * Real.sin (splayPhase N m) := by simp [mfcglH2_def]; ring
    simp_rw [h3rw, h2rw]; rw [discrete_first_harmonic_sum hN ε _ _ hd1 hdm1, h0_sum, mul_zero,
      add_zero]; rcases hq' with rfl | rfl | rfl <;> [(norm_num; ring); (norm_num; ring); simp]
  · simp only [mfcglPISplayMatrixFinite, mfcglPISplayMatrix, mfcglLambda3, Matrix.of_apply,
      phaseFourierCoeff_mfcglH4, phaseFourierCoeff_mfcglH5, phaseFourierCoeff_mfcglH6]
    set Ψ := mfcglSplayPsi c₂ ε
    have hcoeff (m : Fin N) : mfcglH4Deriv c₁ c₂ (splayPhase N m) +
        Ψ * (mfcglH5Deriv c₁ c₂ (splayPhase N m) + mfcglH6Deriv c₁ c₂ (splayPhase N m)) =
        (((mfcglA c₂)⁻¹ - 2 * Ψ) * c₁) * Real.cos (splayPhase N m) +
          (-((mfcglA c₂)⁻¹ - 2 * Ψ)) * Real.sin (splayPhase N m) := by
      simp [mfcglH4Deriv_def, mfcglH5Deriv_def, mfcglH6Deriv_def]; ring
    simp_rw [hcoeff, mul_sub, mul_one, Finset.sum_sub_distrib, h0_sum, sub_zero,
      discrete_first_harmonic_sum hN ε _ _ hd1 hdm1]
    rcases hq' with rfl | rfl | rfl <;> [(norm_num; ring_nf; simp [Complex.I_sq]; ring);
      (norm_num; ring_nf; simp [Complex.I_sq]; ring); simp]
  · simp only [mfcglPISplayMatrixFinite, mfcglPISplayMatrix, mfcglLambda4, Matrix.of_apply,
      phaseFourierCoeff_mfcglH6, phaseFourierCoeff_mfcglH5]
    rw [Finset.sum_add_distrib, mul_add]
    have h6rw (m : Fin N) : mfcglH6 c₁ c₂ (splayPhase N m) =
        (1 - c₁ * c₂) * Real.cos (splayPhase N m) +
          (c₁ + c₂) * Real.sin (splayPhase N m) := by simp [mfcglH6_def]; ring
    have h5sum : (∑ m : Fin N, ((mfcglH5 c₁ c₂ (splayPhase N m) : ℝ) : ℂ)) = (N : ℂ) * 2 := by
      rw [← Complex.ofReal_sum, ← splayBeta_def, (splayBeta_mfcglH hN2 c₁ c₂).2.2.2.1]
      push_cast; ring
    simp_rw [h6rw]; rw [discrete_first_harmonic_sum hN ε _ _ hd1 hdm1, h5sum,
      Complex.ofReal_div, Complex.ofReal_natCast]
    rcases hq' with rfl | rfl | rfl <;> (norm_num; field_simp [hN0]; ring)
/-- For finite $N \ge 3$, mode $q = 1$ matches $\Lambda_1$, $q = N - 1$ matches $\Lambda_{-1}$,
and every other mode matches $\Lambda_0$. -/
theorem mfcglPISplayMatrixFinite_classification {N : ℕ} (hN : 3 ≤ N) (c₁ c₂ ε : ℝ) :
    mfcglPISplayMatrixFinite N c₁ c₂ ε 1 = mfcglPISplayMatrix c₁ c₂ ε 1 ∧
      mfcglPISplayMatrixFinite N c₁ c₂ ε (N - 1) = mfcglPISplayMatrix c₁ c₂ ε (-1) ∧
      (∀ q : ℕ, (q = 0 ∨ (2 ≤ q ∧ q ≤ N - 2)) →
        mfcglPISplayMatrixFinite N c₁ c₂ ε q = mfcglPISplayMatrix c₁ c₂ ε 0) := by
  refine ⟨mfcglPISplayMatrixFinite_eq_mode hN c₁ c₂ ε (Or.inl rfl) ?_ (by simp),
    mfcglPISplayMatrixFinite_eq_mode hN c₁ c₂ ε (Or.inr (Or.inl rfl)) ?_ ?_, fun q hq ↦
    mfcglPISplayMatrixFinite_eq_mode hN c₁ c₂ ε (Or.inr (Or.inr rfl)) ?_ ?_⟩
  · norm_num; intro h; have := Int.le_of_dvd (by norm_num) h; omega
  · simp only [iff_true]; exact ⟨1, by omega⟩
  · simp only [show ((-1 : ℤ) = 1) ↔ False by decide, iff_false]
    intro h; have := Int.le_of_dvd (by omega) h; omega
  · rcases hq with rfl | ⟨_, _⟩ <;>
      simp only [Nat.cast_zero, zero_add, show ((0 : ℤ) = -1) ↔ False by decide, iff_false] <;>
      (intro h; have := Int.le_of_dvd (by omega) h; omega)
  · rcases hq with rfl | ⟨_, _⟩
    · simp only [Nat.cast_zero, zero_sub, show ((0 : ℤ) = 1) ↔ False by decide, iff_false]
      intro h; have := Int.le_of_dvd (by norm_num) (dvd_neg.mp h); omega
    · simp only [show ((0 : ℤ) = 1) ↔ False by decide, iff_false]
      intro h; have := Int.le_of_dvd (by omega) h; omega

/-! ### Quintic Hopf boundary and conjugate-mode counterexamples -/

/-- Hopf frequency $\sigma$ along the phase-isostable splay stability boundary. -/
noncomputable def mfcglPISplaySigma (c₁ c₂ ε : ℝ) : ℝ :=
  ε * ((c₂ ^ 2 * c₁ - 2 * c₂ + 3 * c₁) * ε ^ 2 + 2 * (c₂ - c₁) * (2 * ε - 1)) /
    (2 * (ε - 1) * (3 * ε - 2))
/-- Quintic marginal stability polynomial for the $N \ge 3$ and large-$N$ splay state. -/
def mfcglPISplayQuintic (c₁ c₂ ε : ℝ) : ℝ :=
  ε ^ 5 * ((c₂ ^ 2 + 9) * (1 + c₁ * c₂) * (c₁ * c₂ - 5)) +
    ε ^ 4 * (8 * c₂ ^ 3 * c₁ + (5 - 19 * c₁ ^ 2) * c₂ ^ 2 + 152 * c₁ * c₂ + 9 * c₁ ^ 2 + 177) +
    ε ^ 3 * (-4 * c₂ ^ 3 * c₁ + 8 * (2 * c₁ ^ 2 + 1) * c₂ ^ 2 - 260 * c₁ * c₂ -
      20 * c₁ ^ 2 - 284) +
    ε ^ 2 * (-4 * (3 + c₁ ^ 2) * c₂ ^ 2 + 224 * c₁ * c₂ + 16 * c₁ ^ 2 + 232) +
    ε * (4 * (c₂ ^ 2 - c₁ ^ 2) - 96 * (1 + c₁ * c₂)) + 16 * (1 + c₁ * c₂)
/-- The trace of $\Lambda_1$ equals $(3\varepsilon - 2) + i\varepsilon c_1$. -/
theorem mfcglPISplayMatrix_one_trace (c₁ c₂ ε : ℝ) : (mfcglPISplayMatrix c₁ c₂ ε 1).trace =
    ((3 * ε - 2 : ℝ) : ℂ) + Complex.I * ((ε * c₁ : ℝ) : ℂ) := by
  simp only [Matrix.trace_fin_two, mfcglPISplayMatrix, Matrix.of_apply, mfcglLambda1_one,
    mfcglLambda4_one]; apply Complex.ext <;> simp <;> ring
/-- Explicit real and imaginary parts of $\det(\Lambda_1)$ for $\varepsilon \ne 1$. -/
theorem mfcglPISplayMatrix_one_det_re_im (c₁ c₂ : ℝ) {ε : ℝ} (hε1 : ε ≠ 1) :
    (mfcglPISplayMatrix c₁ c₂ ε 1).det.re =
      (ε * ((ε - 1) * (-4 * (1 + c₁ * c₂) + ε * ((1 + c₁ * c₂) * (5 - c₁ * c₂) -
        (c₁ ^ 2 - c₂ ^ 2))) - ε * (1 + c₂ ^ 2) * (c₁ ^ 2 - 1))) / (4 * (ε - 1)) ∧
    (mfcglPISplayMatrix c₁ c₂ ε 1).det.im =
      ε * ((c₂ ^ 2 * c₁ - 2 * c₂ + 3 * c₁) * ε ^ 2 + 2 * (c₂ - c₁) * (2 * ε - 1)) /
        (2 * (ε - 1)) := by
  have hAc : ((mfcglA c₂ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mfcglA_ne_zero c₂)
  have hε1c' : (ε : ℂ) - 1 ≠ 0 := by exact_mod_cast (sub_ne_zero.mpr hε1)
  set reVal : ℝ := (ε * ((ε - 1) * (-4 * (1 + c₁ * c₂) + ε * ((1 + c₁ * c₂) * (5 - c₁ * c₂) -
    (c₁ ^ 2 - c₂ ^ 2))) - ε * (1 + c₂ ^ 2) * (c₁ ^ 2 - 1))) / (4 * (ε - 1))
  set imVal : ℝ :=
    ε * ((c₂ ^ 2 * c₁ - 2 * c₂ + 3 * c₁) * ε ^ 2 + 2 * (c₂ - c₁) * (2 * ε - 1)) / (2 * (ε - 1))
  have hdet : (mfcglPISplayMatrix c₁ c₂ ε 1).det = (reVal : ℂ) + Complex.I * (imVal : ℂ) := by
    simp only [Matrix.det_fin_two, mfcglPISplayMatrix, Matrix.of_apply,
      mfcglLambda1_one, mfcglLambda2_one, mfcglLambda3_one c₁ c₂ hε1, mfcglLambda4_one,
      reVal, imVal]
    push_cast; field_simp [hAc, hε1c']; ring_nf; simp [Complex.I_sq]; ring
  rw [hdet]; exact ⟨by simp, by simp⟩
/-- Quintic Hopf boundary theorem for $\Lambda_1$ ($\varepsilon \ne 1$, $3\varepsilon - 2 \ne 0$,
$\varepsilon \ne 0$). -/
theorem mfcglPISplayMatrix_one_hopf_iff (c₁ c₂ : ℝ) {ε : ℝ}
    (hε1 : ε ≠ 1) (h3 : 3 * ε - 2 ≠ 0) (h0 : ε ≠ 0) :
    (((Complex.I * (mfcglPISplaySigma c₁ c₂ ε : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        mfcglPISplayMatrix c₁ c₂ ε 1).det = 0 ↔ mfcglPISplayQuintic c₁ c₂ ε = 0) ∧
    ((∃ σ : ℝ, ((Complex.I * (σ : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        mfcglPISplayMatrix c₁ c₂ ε 1).det = 0) ↔ mfcglPISplayQuintic c₁ c₂ ε = 0) := by
  have htr_re : (mfcglPISplayMatrix c₁ c₂ ε 1).trace.re = 3 * ε - 2 := by
    rw [mfcglPISplayMatrix_one_trace]; simp
  have htr_im : (mfcglPISplayMatrix c₁ c₂ ε 1).trace.im = ε * c₁ := by
    rw [mfcglPISplayMatrix_one_trace]; simp
  obtain ⟨hdet_re, hdet_im⟩ := mfcglPISplayMatrix_one_det_re_im c₁ c₂ hε1
  have hε1' : ε - 1 ≠ 0 := sub_ne_zero.mpr hε1
  have h2ε1 : 2 * (ε - 1) ≠ 0 := mul_ne_zero two_ne_zero hε1'
  have h23 : 2 * (ε - 1) * (3 * ε - 2) ≠ 0 := mul_ne_zero h2ε1 h3
  have hdenom : 4 * (ε - 1) ^ 2 * (3 * ε - 2) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hε1')) (pow_ne_zero 2 h3)
  set P : ℝ := ε * ((c₂ ^ 2 * c₁ - 2 * c₂ + 3 * c₁) * ε ^ 2 + 2 * (c₂ - c₁) * (2 * ε - 1))
  set Q : ℝ := ε * ((ε - 1) * (-4 * (1 + c₁ * c₂) + ε * ((1 + c₁ * c₂) * (5 - c₁ * c₂) -
      (c₁ ^ 2 - c₂ ^ 2))) - ε * (1 + c₂ ^ 2) * (c₁ ^ 2 - 1))
  have hsig_eq : mfcglPISplaySigma c₁ c₂ ε = P / (2 * (ε - 1) * (3 * ε - 2)) := rfl
  have hident : 4 * (ε - 1) ^ 2 * (3 * ε - 2) ^ 2 *
      (-(mfcglPISplaySigma c₁ c₂ ε) ^ 2 + mfcglPISplaySigma c₁ c₂ ε * (ε * c₁) +
        Q / (4 * (ε - 1))) = -ε * mfcglPISplayQuintic c₁ c₂ ε := by
    have h4 : 4 * (ε - 1) ≠ 0 := mul_ne_zero (by norm_num) hε1'
    have hpoly : -P ^ 2 + 2 * (ε - 1) * (3 * ε - 2) * P * (ε * c₁) +
        (ε - 1) * (3 * ε - 2) ^ 2 * Q = -ε * mfcglPISplayQuintic c₁ c₂ ε := by
      dsimp only [P, Q, mfcglPISplayQuintic]; ring
    rw [hsig_eq, div_pow, show (2 * (ε - 1) * (3 * ε - 2)) ^ 2 =
        4 * (ε - 1) ^ 2 * (3 * ε - 2) ^ 2 by ring]
    linear_combination -mul_div_cancel₀ (P ^ 2) hdenom +
      2 * (ε - 1) * (3 * ε - 2) * (ε * c₁) * mul_div_cancel₀ P h23 +
      (ε - 1) * (3 * ε - 2) ^ 2 * mul_div_cancel₀ Q h4 + hpoly
  have hpart1 : (((Complex.I * (mfcglPISplaySigma c₁ c₂ ε : ℂ)) •
      (1 : Matrix (Fin 2) (Fin 2) ℂ) - mfcglPISplayMatrix c₁ c₂ ε 1).det = 0) ↔
      mfcglPISplayQuintic c₁ c₂ ε = 0 := by
    rw [det_sub_I_smul_fin_two_eq_zero_iff, htr_re, htr_im, hdet_re, hdet_im]
    have him_eq : -mfcglPISplaySigma c₁ c₂ ε * (3 * ε - 2) + P / (2 * (ε - 1)) = 0 := by
      rw [hsig_eq, neg_mul, div_mul_eq_div_div, div_mul_cancel₀ _ h3]; ring
    simp only [him_eq, and_true]
    exact ⟨fun hre ↦ by
      rw [hre, mul_zero] at hident; have hq := hident.symm
      rw [mul_eq_zero, neg_eq_zero] at hq; exact hq.resolve_left h0,
      fun hq ↦ by rw [hq, mul_zero] at hident; exact (mul_eq_zero.mp hident).resolve_left hdenom⟩
  refine ⟨hpart1, ?_, fun hq ↦ ⟨mfcglPISplaySigma c₁ c₂ ε, hpart1.mpr hq⟩⟩
  rintro ⟨σ, hσ⟩
  rw [det_sub_I_smul_fin_two_eq_zero_iff, htr_re, htr_im, hdet_re, hdet_im] at hσ
  have hσ_eq : σ = mfcglPISplaySigma c₁ c₂ ε := by
    rw [hsig_eq, eq_div_iff h23]
    have h2 := congrArg (· * (2 * (ε - 1)))
      (show σ * (3 * ε - 2) = P / (2 * (ε - 1)) by linarith [hσ.2])
    rw [div_mul_cancel₀ _ h2ε1] at h2; linarith
  rw [← hpart1, ← hσ_eq, det_sub_I_smul_fin_two_eq_zero_iff, htr_re, htr_im, hdet_re, hdet_im]
  exact hσ
/-- Conjugate Hopf boundary theorem for $\Lambda_{-1} = \overline{\Lambda_1}$. -/
theorem mfcglPISplayMatrix_neg_one_hopf_iff (c₁ c₂ : ℝ) {ε : ℝ}
    (hε1 : ε ≠ 1) (h3 : 3 * ε - 2 ≠ 0) (h0 : ε ≠ 0) :
    ((-(Complex.I * (mfcglPISplaySigma c₁ c₂ ε : ℂ))) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        mfcglPISplayMatrix c₁ c₂ ε (-1)).det = 0 ↔ mfcglPISplayQuintic c₁ c₂ ε = 0 := by
  have hconj : (-(Complex.I * (mfcglPISplaySigma c₁ c₂ ε : ℂ))) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      mfcglPISplayMatrix c₁ c₂ ε (-1) =
      ((Complex.I * (mfcglPISplaySigma c₁ c₂ ε : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        mfcglPISplayMatrix c₁ c₂ ε 1).map (starRingEnd ℂ) := by
    rw [mfcglPISplayMatrix_neg_one_eq_conj]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.conj_ofReal, Complex.conj_I]
  have hdet_conj (M : Matrix (Fin 2) (Fin 2) ℂ) :
      (M.map (starRingEnd ℂ)).det = (starRingEnd ℂ) M.det := by simp [Matrix.det_fin_two]
  rw [hconj, hdet_conj, map_eq_zero]; exact (mfcglPISplayMatrix_one_hopf_iff c₁ c₂ hε1 h3 h0).1
/-- At $(c_1, c_2, \varepsilon) = (0, 1, 1/2)$ ($\omega = 1 > 0$, $\kappa = -2 < 0$,
$\sqrt{1 - \varepsilon} > 0$), $\lambda_{-1}^{(1)} = 1/4 + i/4 \ne 0$. -/
theorem counterexample_mfcglLambda1_neg_one_ne_zero :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ 0 < Real.sqrt (1 - (1 / 2 : ℝ)) ∧
      mfcglLambda1 0 1 (1 / 2) (-1) = (1 / 4 : ℂ) + Complex.I / 4 ∧
      mfcglLambda1 0 1 (1 / 2) (-1) ≠ 0 := by
  have hval : mfcglLambda1 0 1 (1 / 2) (-1) = (1 / 4 : ℂ) + Complex.I / 4 := by
    have hconj := congrFun (congrFun (mfcglPISplayMatrix_neg_one_eq_conj 0 1 (1 / 2)) 0) 0
    simp only [mfcglPISplayMatrix, Matrix.map_apply, Matrix.of_apply, mfcglLambda1_one] at hconj
    rw [hconj]; apply Complex.ext <;> simp [map_ofNat] <;> norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, Real.sqrt_pos.mpr (by norm_num),
    hval, fun h0 ↦ ?_⟩
  have hre := congrArg Complex.re (hval.symm.trans h0); norm_num at hre
/-- Whenever $3\varepsilon - 2 \ne 0$, $\Lambda_1$ cannot admit both $+i\sigma$ and $-i\sigma$
($\sigma \ne 0$) as eigenvalues since $\mathrm{Re}(\mathrm{tr}(\Lambda_1)) \ne 0$. -/
theorem mfcglPISplayMatrix_one_not_both_purely_imaginary (c₁ c₂ : ℝ) {ε : ℝ}
    (h3 : 3 * ε - 2 ≠ 0) :
    (mfcglPISplayMatrix c₁ c₂ ε 1).trace.re ≠ 0 ∧
      ∀ {σ : ℝ}, σ ≠ 0 →
        ¬((((Complex.I * (σ : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
            mfcglPISplayMatrix c₁ c₂ ε 1).det = 0) ∧
          (((-(Complex.I * (σ : ℂ))) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
            mfcglPISplayMatrix c₁ c₂ ε 1).det = 0)) := by
  have htr_re : (mfcglPISplayMatrix c₁ c₂ ε 1).trace.re = 3 * ε - 2 := by
    rw [mfcglPISplayMatrix_one_trace]; simp
  refine ⟨by rw [htr_re]; exact h3, fun {σ} hσ ⟨hp, hm⟩ ↦ ?_⟩
  have hm' : (((Complex.I * ((-σ : ℝ) : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      mfcglPISplayMatrix c₁ c₂ ε 1).det = 0) := by simpa [mul_neg] using hm
  rw [det_sub_I_smul_fin_two_eq_zero_iff] at hp hm'
  have hsum : 2 * σ * (mfcglPISplayMatrix c₁ c₂ ε 1).trace.re = 0 := by linarith [hp.2, hm'.2]
  rw [htr_re] at hsum
  exact h3 ((mul_eq_zero.mp hsum).resolve_left (mul_ne_zero two_ne_zero hσ))
/-- Concrete Hopf-locus point $(c_1, c_2, \varepsilon) = (2 + \sqrt{74}/2, 3, 1/3)$ with
$c_2 > 0$, $0 < \varepsilon < 1$, $3\varepsilon - 2 \ne 0$, $+i\sigma \in
\mathrm{spec}(\Lambda_1)$, $-i\sigma \in \mathrm{spec}(\Lambda_{-1})$, and
$-i\sigma \notin \mathrm{spec}(\Lambda_1)$. -/
theorem counterexample_mfcglPISplayMatrix_one_hopf_locus :
    ∃ c₁ c₂ ε σ : ℝ, 0 < c₂ ∧ 0 < ε ∧ ε < 1 ∧ 3 * ε - 2 ≠ 0 ∧ 0 < σ ∧
      σ = mfcglPISplaySigma c₁ c₂ ε ∧ mfcglPISplayQuintic c₁ c₂ ε = 0 ∧
      ((Complex.I * (σ : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        mfcglPISplayMatrix c₁ c₂ ε 1).det = 0 ∧
      ((-(Complex.I * (σ : ℂ))) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        mfcglPISplayMatrix c₁ c₂ ε (-1)).det = 0 ∧
      ((-(Complex.I * (σ : ℂ))) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        mfcglPISplayMatrix c₁ c₂ ε 1).det ≠ 0 := by
  set c₁ : ℝ := 2 + Real.sqrt 74 / 2
  set σ : ℝ := mfcglPISplaySigma c₁ 3 (1 / 3)
  have hsq : Real.sqrt 74 ^ 2 = 74 := Real.sq_sqrt (by norm_num)
  have hq : mfcglPISplayQuintic c₁ 3 (1 / 3) = 0 := by
    dsimp only [mfcglPISplayQuintic, c₁]; linear_combination (-2 / 27 : ℝ) * hsq
  have hσ_pos : 0 < σ := by
    rw [show σ = 1 / 3 + Real.sqrt 74 / 4 by dsimp only [σ, mfcglPISplaySigma, c₁]; ring]
    positivity
  have hε1 : (1 / 3 : ℝ) ≠ 1 := by norm_num
  have h3 : 3 * (1 / 3 : ℝ) - 2 ≠ 0 := by norm_num
  have h0 : (1 / 3 : ℝ) ≠ 0 := by norm_num
  have hp := (mfcglPISplayMatrix_one_hopf_iff c₁ 3 hε1 h3 h0).1.mpr hq
  have hm := (mfcglPISplayMatrix_neg_one_hopf_iff c₁ 3 hε1 h3 h0).mpr hq
  exact ⟨c₁, 3, 1 / 3, σ, by norm_num, by norm_num, by norm_num, h3, hσ_pos, rfl, hq, hp, hm,
    fun h ↦ (mfcglPISplayMatrix_one_not_both_purely_imaginary c₁ 3 h3).2 hσ_pos.ne' ⟨hp, h⟩⟩

/-! ### Critical tangency of synchrony and splay boundaries at $c_2 = \sqrt{3}$ -/

/-- Derivative $\left.\frac{d\varepsilon_s}{dc_1}\right|_{c_1 = -1/c_2}$ at $(-1/c_2, 0)$. -/
noncomputable def mfcglEpsSyncSlope (c₂ : ℝ) : ℝ := -2 * c₂ ^ 3 / (1 + c₂ ^ 2)
/-- Implicit slope of the full-system splay boundary at $(-1/c_2, 0)$. -/
noncomputable def mfcglFullSplaySlope (c₂ : ℝ) : ℝ := -4 * c₂ ^ 3 / (c₂ ^ 4 - 1)
/-- Implicit slope of the phase-isostable splay quintic at $(-1/c_2, 0)$. -/
noncomputable def mfcglPISplaySlope (c₂ : ℝ) : ℝ := -(16 * c₂) / (4 * (c₂ ^ 2 - c₂⁻¹ ^ 2))
/-- For $c_2 \ne 0$, `mfcglEpsSync` vanishes at $(-1/c_2, 0)$ with slope `mfcglEpsSyncSlope`. -/
theorem hasDerivAt_mfcglEpsSync_at_neg_inv {c₂ : ℝ} (hc₂ : c₂ ≠ 0) :
    mfcglEpsSync (-c₂⁻¹) c₂ = 0 ∧
      HasDerivAt (fun c₁ ↦ mfcglEpsSync c₁ c₂) (mfcglEpsSyncSlope c₂) (-c₂⁻¹) := by
  have hden : 1 + (-c₂⁻¹) ^ 2 ≠ 0 := by positivity
  have hden2 : 1 + c₂ ^ 2 ≠ 0 := by positivity
  refine ⟨by rw [mfcglEpsSync_def, show 1 + -c₂⁻¹ * c₂ = 0 by field_simp [hc₂]; ring]; simp, ?_⟩
  have hnum_d : HasDerivAt (fun c₁ ↦ -2 * (1 + c₁ * c₂)) (-2 * c₂) (-c₂⁻¹) :=
    (((hasDerivAt_const (-c₂⁻¹) (1 : ℝ)).add ((hasDerivAt_id (-c₂⁻¹)).mul_const c₂)).const_mul
      (-2 : ℝ)).congr_deriv (by ring)
  have hden_d : HasDerivAt (fun c₁ ↦ 1 + c₁ ^ 2) (2 * (-c₂⁻¹)) (-c₂⁻¹) :=
    ((hasDerivAt_const (-c₂⁻¹) (1 : ℝ)).add ((hasDerivAt_id (-c₂⁻¹)).pow 2)).congr_deriv
      (by simp [pow_one])
  refine (hnum_d.div hden_d hden).congr_deriv ?_
  dsimp only [mfcglEpsSyncSlope]; field_simp [hc₂, hden, hden2]; ring
private lemma hasDerivAt_quintic_zero (a₅ a₄ a₃ a₂ a₁ a₀ : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ ε ^ 5 * a₅ + ε ^ 4 * a₄ + ε ^ 3 * a₃ + ε ^ 2 * a₂ + ε * a₁ + a₀)
      a₁ 0 :=
  ((((((((hasDerivAt_id (0 : ℝ)).pow 5).mul_const a₅).add
    (((hasDerivAt_id (0 : ℝ)).pow 4).mul_const a₄)).add
    (((hasDerivAt_id (0 : ℝ)).pow 3).mul_const a₃)).add
    (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const a₂)).add
    ((hasDerivAt_id (0 : ℝ)).mul_const a₁)).add_const a₀).congr_deriv (by simp)
/-- Partial derivatives of `mfcglFullSplayBoundaryPoly` at $(-1/c_2, 0)$ for $c_2 \ne 0$. -/
theorem mfcglFullSplayBoundaryPoly_partial_derivs {c₂ : ℝ} (hc₂ : c₂ ≠ 0) :
    mfcglFullSplayBoundaryPoly (-c₂⁻¹) c₂ 0 = 0 ∧
      HasDerivAt (fun c₁ ↦ mfcglFullSplayBoundaryPoly c₁ c₂ 0) (4 * c₂) (-c₂⁻¹) ∧
      HasDerivAt (fun ε ↦ mfcglFullSplayBoundaryPoly (-c₂⁻¹) c₂ ε) (c₂ ^ 2 - c₂⁻¹ ^ 2) 0 := by
  refine ⟨by rw [mfcglFullSplayBoundaryPoly_def]; field_simp [hc₂]; ring, ?_, ?_⟩
  · rw [show (fun c₁ ↦ mfcglFullSplayBoundaryPoly c₁ c₂ 0) = fun c₁ ↦ 4 * c₂ * c₁ + 4 by
      ext c₁; rw [mfcglFullSplayBoundaryPoly_def]; ring]
    exact (((hasDerivAt_id (-c₂⁻¹)).const_mul (4 * c₂)).add_const (4 : ℝ)).congr_deriv (by ring)
  · have hc : (-c₂⁻¹) * c₂ = -1 := by field_simp [hc₂]
    rw [show (fun ε ↦ mfcglFullSplayBoundaryPoly (-c₂⁻¹) c₂ ε) = fun ε ↦
        ε ^ 5 * 0 + ε ^ 4 * 0 + ε ^ 3 * 0 + ε ^ 2 * (2 * (-c₂⁻¹) ^ 2 - 8 - c₂ ^ 2 + 9) +
          ε * (c₂ ^ 2 - c₂⁻¹ ^ 2) + 0 by
      ext ε; rw [mfcglFullSplayBoundaryPoly_def]
      linear_combination 4 * (ε - 1) * (2 * ε - 1) * hc]
    exact hasDerivAt_quintic_zero _ _ _ _ _ _
/-- Partial derivatives of `mfcglPISplayQuintic` at $(-1/c_2, 0)$ for $c_2 \ne 0$. -/
theorem mfcglPISplayQuintic_partial_derivs {c₂ : ℝ} (hc₂ : c₂ ≠ 0) :
    mfcglPISplayQuintic (-c₂⁻¹) c₂ 0 = 0 ∧
      HasDerivAt (fun c₁ ↦ mfcglPISplayQuintic c₁ c₂ 0) (16 * c₂) (-c₂⁻¹) ∧
      HasDerivAt (fun ε ↦ mfcglPISplayQuintic (-c₂⁻¹) c₂ ε) (4 * (c₂ ^ 2 - c₂⁻¹ ^ 2)) 0 := by
  refine ⟨by dsimp only [mfcglPISplayQuintic]; field_simp [hc₂]; ring, ?_, ?_⟩
  · rw [show (fun c₁ ↦ mfcglPISplayQuintic c₁ c₂ 0) = fun c₁ ↦ 16 * c₂ * c₁ + 16 by
      ext c₁; dsimp only [mfcglPISplayQuintic]; ring]
    exact (((hasDerivAt_id (-c₂⁻¹)).const_mul (16 * c₂)).add_const (16 : ℝ)).congr_deriv (by ring)
  · have hc : 1 + -c₂⁻¹ * c₂ = 0 := by field_simp [hc₂]; ring
    exact (hasDerivAt_quintic_zero _ _ _ _ _ _).congr_deriv (by rw [hc]; ring)
/-- Exact equality of phase-isostable and full-system splay slopes at $(-1/c_2, 0)$. -/
theorem mfcglPISplaySlope_eq_fullSplaySlope {c₂ : ℝ} (hc₂ : c₂ ≠ 0) (hc₂1 : c₂ ^ 2 ≠ 1) :
    mfcglPISplaySlope c₂ = mfcglFullSplaySlope c₂ := by
  have h4 : c₂ ^ 4 - 1 ≠ 0 := by
    rw [show c₂ ^ 4 - 1 = (c₂ ^ 2 - 1) * (c₂ ^ 2 + 1) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr hc₂1) (by positivity)
  have hdiff : c₂ ^ 2 - c₂⁻¹ ^ 2 ≠ 0 := by
    rw [show c₂ ^ 2 - c₂⁻¹ ^ 2 = (c₂ ^ 4 - 1) / c₂ ^ 2 by field_simp [hc₂]]
    exact div_ne_zero h4 (pow_ne_zero 2 hc₂)
  dsimp only [mfcglPISplaySlope, mfcglFullSplaySlope]; field_simp [hc₂, h4, hdiff]; ring
private lemma sq_ne_one_of_pos {c₂ : ℝ} (hc₂ : 0 < c₂) (hc₂1 : c₂ ≠ 1) : c₂ ^ 2 ≠ 1 := fun h ↦ by
  rcases mul_eq_zero.mp (show (c₂ - 1) * (c₂ + 1) = 0 by linarith) with h' | h'
  · exact hc₂1 (sub_eq_zero.mp h')
  · linarith
/-- Tangency theorem: for $c_2 > 0$ and $c_2 \ne 1$, $\varepsilon_s(c_1)$ and $\varepsilon_0(c_1)$
are tangent at $(-1/c_2, 0)$ if and only if $c_2 = \sqrt{3}$. -/
theorem mfcglEpsSyncSlope_eq_fullSplaySlope_iff {c₂ : ℝ} (hc₂ : 0 < c₂) (hc₂1 : c₂ ≠ 1) :
    mfcglEpsSyncSlope c₂ = mfcglFullSplaySlope c₂ ↔ c₂ = Real.sqrt 3 := by
  have h1 : 1 + c₂ ^ 2 ≠ 0 := by positivity
  have h4 : c₂ ^ 4 - 1 ≠ 0 := by
    rw [show c₂ ^ 4 - 1 = (c₂ ^ 2 - 1) * (c₂ ^ 2 + 1) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr (sq_ne_one_of_pos hc₂ hc₂1)) (by positivity)
  dsimp only [mfcglEpsSyncSlope, mfcglFullSplaySlope]; rw [div_eq_div_iff h1 h4]
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have hfac : 2 * c₂ ^ 3 * (c₂ ^ 2 - 3) * (c₂ ^ 2 + 1) = 0 := by linarith
    have h0 : c₂ ^ 2 - 3 = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right (by positivity))).resolve_left
        (by positivity)
    rw [← Real.sqrt_sq hc₂.le, show c₂ ^ 2 = 3 by linarith]
  · rintro rfl
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hpow4 : Real.sqrt 3 ^ 4 = 9 := by
      rw [show Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 by ring, hsq3]; norm_num
    rw [hsq3, hpow4]; ring
/-- Tangency theorem for the phase-isostable reduction: for $c_2 > 0$ and $c_2 \ne 1$,
$\varepsilon_s(c_1)$ and $\varepsilon_{0,PI}(c_1)$ are tangent at $(-1/c_2, 0)$ iff
$c_2 = \sqrt{3}$. -/
theorem mfcglEpsSyncSlope_eq_piSplaySlope_iff {c₂ : ℝ} (hc₂ : 0 < c₂) (hc₂1 : c₂ ≠ 1) :
    mfcglEpsSyncSlope c₂ = mfcglPISplaySlope c₂ ↔ c₂ = Real.sqrt 3 := by
  rw [mfcglPISplaySlope_eq_fullSplaySlope hc₂.ne' (sq_ne_one_of_pos hc₂ hc₂1)]
  exact mfcglEpsSyncSlope_eq_fullSplaySlope_iff hc₂ hc₂1

end Papers.arxiv_2310_02725.MFCGL
