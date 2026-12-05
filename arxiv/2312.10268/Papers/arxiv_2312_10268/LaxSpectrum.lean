/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinbing Chen, Dmitry E. Pelinovsky, "Bright
   and dark breathers of the Benjamin-Ono equation on the traveling periodic background",
   arXiv:2312.10268 (v1), https://arxiv.org/abs/2312.10268v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_10268.PeriodicAndSolitary

/-!
# Lax Spectrum, Compatibility, and Zero-Minus Eigenfunctions of the Periodic Wave

This module formalizes the Lax pair, Lax compatibility theorem recovering the Benjamin–Ono PDE,
traveling-wave Lax ODE system, real-line and periodic Hardy Lax operators, band-gap Lax spectrum,
breather speed spectral-gap equivalence, explicit zero-minus Lax eigenfunctions, and wavenumber
statement discrepancies and counterexamples for the 1-gap periodic traveling wave of the
Benjamin–Ono equation from Jinbing Chen and Dmitry E. Pelinovsky, *Bright and dark breathers of
the Benjamin–Ono equation on the traveling periodic background* (`arXiv:2312.10268v1`), proved
under standard Lean axioms.

## Mathematical notes on background wavenumber and speed normalizations

1. **Wavenumber scaling**: In Section 3 (`BObreathersRev.tex`, lines 344 and 369–370), the
   authors write $\lambda_n = n - 1$ (line 344) and $\lambda_n = n$, $\mu_n = n + 1$
   (lines 369–370) using the $k = 1$ ($L = 2\pi$) normalization of Gérard–Kappeler, whereas for
   general spatial period $L = 2\pi / k$ ($k > 0$) periodicity $e^{i \lambda L} = 1$ and the
   1-gap spacing $\lambda_{n+1} = \lambda_n + k$ (line 343) give $\lambda_n = (n - 1) k$ and
   $\mu_n = n k$ for all $n \ge 1$ (with $\lambda_1 = 0$, $\mu_1 = k$). We formalize the exact
   $k$-scaled sequences `laxEigenvalueSeq` and `laxGapRightSeq` valid for all $k > 0$.
2. **Background wave speed**: In Section 3 (`BObreathersRev.tex`, lines 381 and 406–428), $c$
   denotes the periodic background speed $c_0 = k \coth \phi$ (`c0 k φ`), distinct from the
   solitary breather speed $c$ in Eqs. (4)–(7), (9).

## Main declarations

- `Papers.arxiv_2312_10268.IsLaxPairSolution`,
  `Papers.arxiv_2312_10268.isBOSolution_of_laxPairSolution_zero_minus`,
  `Papers.arxiv_2312_10268.IsLaxTravelingODE`,
  `Papers.arxiv_2312_10268.isLaxPairSolution_of_travelingODE`: Benjamin–Ono Lax pair (Eq. (16)),
  Lax compatibility theorem recovering `IsBOSolution` (with non-vacuity check on `periodicWave`),
  and traveling-wave ODE reduction (Eq. (19)).
- `Papers.arxiv_2312_10268.laxOp`, `Papers.arxiv_2312_10268.IsLaxEigenfunction`,
  `Papers.arxiv_2312_10268.projPlusPeriodic`, `Papers.arxiv_2312_10268.laxOpPeriodic`,
  `Papers.arxiv_2312_10268.IsPeriodicLaxEigenfunction`: real-line and $L$-periodic Hardy Lax
  operators (Eq. (17)).
- `Papers.arxiv_2312_10268.laxBandZeroEnd`, `Papers.arxiv_2312_10268.laxBandZeroRightEnd`,
  `Papers.arxiv_2312_10268.laxEigenvalueSeq`, `Papers.arxiv_2312_10268.laxGapRightSeq`,
  `Papers.arxiv_2312_10268.periodicWaveLaxSpectrum`,
  `Papers.arxiv_2312_10268.breather_spectral_gap_iff`: Lax spectral bands and bright/dark
  breather gap equivalence (Eqs. (8)–(9)).
- `Papers.arxiv_2312_10268.laxZeroMinusWavePlus`,
  `Papers.arxiv_2312_10268.laxZeroMinusWavePlusC`,
  `Papers.arxiv_2312_10268.laxZeroMinus_isLaxPairSolution`: explicit zero-minus Lax solutions
  (Eq. (18)) and periodicity/zero-mean characterizations (P1)–(P2) for $n \ge 1$.
- `Papers.arxiv_2312_10268.laxZeroMinusWavePlus_not_periodic_unscaled_wavenumber`,
  `Papers.arxiv_2312_10268.laxZeroMinusWavePlus_zero_periodic_and_one_zero_mean_at_k_one`:
  counterexamples for the unscaled and index-shifted eigenvalue formulas in Section 3.

## Source correspondence

- `BObreathersRev.tex`, lines 205–218 (Eqs. (8)–(9)) and
  lines 322–371 (Section 3, Eqs. (16)–(18), properties (P1)–(P2) for $n \ge 1$).
-/

public section

namespace Papers.arxiv_2312_10268

open Filter Set Topology MeasureTheory Complex Real
open scoped ComplexConjugate

/-! ### Lax Pair, Traveling-Wave ODE, and Lax Operators -/

/-- The Benjamin–Ono Lax pair system for a real potential `u : ℝ → ℝ → ℝ` at spectral parameter
`lam : ℝ` with complex wavefunctions `phiPlus, phiMinus : ℝ → ℝ → ℂ`:
`i φ⁺_x + λ (φ⁺ - φ⁻) + u φ⁺ = 0` and
`i φ^±_t - 2 i λ φ^±_x + φ^±_{xx} - [± i u_x + H(u_x)] φ^± = 0`, where `H(u_x)` converges in
the symmetric Cauchy principal-value sense at every `(x, t) ∈ ℝ × ℝ`. -/
def IsLaxPairSolution (u : ℝ → ℝ → ℝ) (lam : ℝ) (phiPlus phiMinus : ℝ → ℝ → ℂ) : Prop :=
  (∀ x t : ℝ, DifferentiableAt ℝ (fun y ↦ u y t) x) ∧
  (∀ x t : ℝ, DifferentiableAt ℝ (fun τ ↦ phiPlus x τ) t) ∧
  (∀ x t : ℝ, DifferentiableAt ℝ (fun τ ↦ phiMinus x τ) t) ∧
  (∀ x t : ℝ, DifferentiableAt ℝ (fun y ↦ phiPlus y t) x) ∧
  (∀ x t : ℝ, DifferentiableAt ℝ (fun y ↦ phiMinus y t) x) ∧
  (∀ x t : ℝ, DifferentiableAt ℝ (deriv (fun y ↦ phiPlus y t)) x) ∧
  (∀ x t : ℝ, DifferentiableAt ℝ (deriv (fun y ↦ phiMinus y t)) x) ∧
  ∃ Hux : ℝ → ℝ → ℝ,
    (∀ t : ℝ, HasHilbertPV (fun y ↦ deriv (fun z ↦ u z t) y) (Hux t)) ∧
    (∀ x t : ℝ,
      I * deriv (fun y ↦ phiPlus y t) x + (lam : ℂ) * (phiPlus x t - phiMinus x t) +
        (u x t : ℂ) * phiPlus x t = 0) ∧
    (∀ x t : ℝ,
      I * deriv (fun τ ↦ phiPlus x τ) t -
        2 * I * (lam : ℂ) * deriv (fun y ↦ phiPlus y t) x +
        deriv (deriv (fun y ↦ phiPlus y t)) x -
        (I * Complex.ofReal (deriv (fun y ↦ u y t) x) + (Hux t x : ℂ)) * phiPlus x t = 0) ∧
    (∀ x t : ℝ,
      I * deriv (fun τ ↦ phiMinus x τ) t -
        2 * I * (lam : ℂ) * deriv (fun y ↦ phiMinus y t) x +
        deriv (deriv (fun y ↦ phiMinus y t)) x -
        (-I * Complex.ofReal (deriv (fun y ↦ u y t) x) + (Hux t x : ℂ)) * phiMinus x t = 0)

theorem isLaxPairSolution_def (u : ℝ → ℝ → ℝ) (lam : ℝ) (phiPlus phiMinus : ℝ → ℝ → ℂ) :
    IsLaxPairSolution u lam phiPlus phiMinus ↔
      (∀ x t : ℝ, DifferentiableAt ℝ (fun y ↦ u y t) x) ∧
      (∀ x t : ℝ, DifferentiableAt ℝ (fun τ ↦ phiPlus x τ) t) ∧
      (∀ x t : ℝ, DifferentiableAt ℝ (fun τ ↦ phiMinus x τ) t) ∧
      (∀ x t : ℝ, DifferentiableAt ℝ (fun y ↦ phiPlus y t) x) ∧
      (∀ x t : ℝ, DifferentiableAt ℝ (fun y ↦ phiMinus y t) x) ∧
      (∀ x t : ℝ, DifferentiableAt ℝ (deriv (fun y ↦ phiPlus y t)) x) ∧
      (∀ x t : ℝ, DifferentiableAt ℝ (deriv (fun y ↦ phiMinus y t)) x) ∧
      ∃ Hux : ℝ → ℝ → ℝ,
        (∀ t : ℝ, HasHilbertPV (fun y ↦ deriv (fun z ↦ u z t) y) (Hux t)) ∧
        (∀ x t : ℝ,
          I * deriv (fun y ↦ phiPlus y t) x + (lam : ℂ) * (phiPlus x t - phiMinus x t) +
            (u x t : ℂ) * phiPlus x t = 0) ∧
        (∀ x t : ℝ,
          I * deriv (fun τ ↦ phiPlus x τ) t - 2 * I * (lam : ℂ) * deriv (fun y ↦ phiPlus y t) x +
            deriv (deriv (fun y ↦ phiPlus y t)) x -
            (I * Complex.ofReal (deriv (fun y ↦ u y t) x) + (Hux t x : ℂ)) * phiPlus x t = 0) ∧
        (∀ x t : ℝ,
          I * deriv (fun τ ↦ phiMinus x τ) t -
            2 * I * (lam : ℂ) * deriv (fun y ↦ phiMinus y t) x +
            deriv (deriv (fun y ↦ phiMinus y t)) x -
            (-I * Complex.ofReal (deriv (fun y ↦ u y t) x) + (Hux t x : ℂ)) *
              phiMinus x t = 0) := Iff.rfl

/-- **Lax Pair Compatibility Theorem**:
If `(phiPlus, 0)` solves `IsLaxPairSolution u lam phiPlus (fun _ _ ↦ 0)` with `phiPlus x t ≠ 0`
everywhere on `ℝ × ℝ`, `u` is differentiable in `t` and twice differentiable in `x`, the mixed
partials of `phiPlus` commute, and `(H(u_x))_x = H(u_{xx})`, then `u` is a classical solution of
the Benjamin–Ono equation (`IsBOSolution u`). -/
theorem isBOSolution_of_laxPairSolution_zero_minus {u : ℝ → ℝ → ℝ} {lam : ℝ}
    {phiPlus : ℝ → ℝ → ℂ}
    (hLax : IsLaxPairSolution u lam phiPlus (fun _ _ ↦ 0))
    (hphi_ne : ∀ x t : ℝ, phiPlus x t ≠ 0)
    (hu_dt : ∀ x t : ℝ, DifferentiableAt ℝ (fun τ ↦ u x τ) t)
    (hu_dxx : ∀ x t : ℝ, DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x)
    (hphi_xt : ∀ x t : ℝ, DifferentiableAt ℝ (fun τ ↦ deriv (fun y ↦ phiPlus y τ) x) t)
    (hphi_tx : ∀ x t : ℝ, DifferentiableAt ℝ (fun y ↦ deriv (fun τ ↦ phiPlus y τ) t) x)
    (hcomm : ∀ x t : ℝ,
      deriv (fun y ↦ deriv (fun τ ↦ phiPlus y τ) t) x =
        deriv (fun τ ↦ deriv (fun y ↦ phiPlus y τ) x) t)
    (hHux_dx : ∀ x t : ℝ, DifferentiableAt ℝ (hilbertPV (fun y ↦ deriv (fun z ↦ u z t) y)) x)
    (hHuxx : ∀ t : ℝ, HasHilbertPV (fun y ↦ deriv (deriv (fun z ↦ u z t)) y)
      (deriv (hilbertPV (fun y ↦ deriv (fun z ↦ u z t) y)))) :
    IsBOSolution u := by
  rcases hLax with ⟨hu_dx, hphi_dt, _, hphi_dx, _, hphi_dxx, _, Hux, hPV_ux, hEq1, hEq2, _⟩
  have hHux_eq : ∀ t x : ℝ, Hux t x = hilbertPV (fun y ↦ deriv (fun z ↦ u z t) y) x :=
    fun t x ↦ ((hPV_ux t).hilbertPV_eq x).symm
  have hI : I * I = (-1 : ℂ) := I_mul_I
  have hI2 : (I : ℂ) ^ 2 = -1 := I_sq
  have hlog_x : ∀ x t : ℝ, deriv (fun y ↦ phiPlus y t) x / phiPlus x t =
      I * ((lam : ℂ) + (u x t : ℂ)) := fun x t ↦ by
    have h1 := hEq1 x t; simp only [sub_zero] at h1
    apply mul_right_cancel₀ (hphi_ne x t); rw [div_mul_cancel₀ _ (hphi_ne x t)]
    linear_combination -I * h1 + deriv (fun y ↦ phiPlus y t) x * hI
  have hlog_xx : ∀ x t : ℝ,
      deriv (deriv (fun y ↦ phiPlus y t)) x / phiPlus x t =
        I * Complex.ofReal (deriv (fun y ↦ u y t) x) - ((lam : ℂ) + (u x t : ℂ)) ^ 2 := fun x t ↦ by
    have hq1 : HasDerivAt (fun y ↦ deriv (fun z ↦ phiPlus z t) y / phiPlus y t)
        ((deriv (deriv (fun y ↦ phiPlus y t)) x * phiPlus x t -
          deriv (fun y ↦ phiPlus y t) x * deriv (fun y ↦ phiPlus y t) x) / (phiPlus x t) ^ 2) x :=
      (hphi_dxx x t).hasDerivAt.div (hphi_dx x t).hasDerivAt (hphi_ne x t)
    have hq2 : HasDerivAt (fun y ↦ I * ((lam : ℂ) + (u y t : ℂ)))
        (I * Complex.ofReal (deriv (fun y ↦ u y t) x)) x := by
      simpa using ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
        (hu_dx x t).hasDerivAt).const_add (lam : ℂ)).const_mul I
    have heq : (deriv (deriv (fun y ↦ phiPlus y t)) x * phiPlus x t -
          deriv (fun y ↦ phiPlus y t) x * deriv (fun y ↦ phiPlus y t) x) / (phiPlus x t) ^ 2 =
        I * Complex.ofReal (deriv (fun y ↦ u y t) x) := by
      rw [← hq1.deriv, funext fun y ↦ hlog_x y t, hq2.deriv]
    have hsplit : (deriv (deriv (fun y ↦ phiPlus y t)) x * phiPlus x t -
          deriv (fun y ↦ phiPlus y t) x * deriv (fun y ↦ phiPlus y t) x) / (phiPlus x t) ^ 2 =
        deriv (deriv (fun y ↦ phiPlus y t)) x / phiPlus x t -
          (deriv (fun y ↦ phiPlus y t) x / phiPlus x t) ^ 2 := by field_simp [hphi_ne x t]
    rw [hsplit, hlog_x x t] at heq
    linear_combination heq + ((lam : ℂ) + (u x t : ℂ)) ^ 2 * hI2
  have hlog_t : ∀ x t : ℝ,
      I * (deriv (fun τ ↦ phiPlus x τ) t / phiPlus x t) =
        (u x t : ℂ) ^ 2 - (lam : ℂ) ^ 2 +
          Complex.ofReal (hilbertPV (fun y ↦ deriv (fun z ↦ u z t) y) x) := fun x t ↦ by
    have h2 := congrArg (· / phiPlus x t) (hEq2 x t); simp only [zero_div] at h2
    have hdiv : (I * deriv (fun τ ↦ phiPlus x τ) t -
          2 * I * (lam : ℂ) * deriv (fun y ↦ phiPlus y t) x +
          deriv (deriv (fun y ↦ phiPlus y t)) x -
          (I * Complex.ofReal (deriv (fun y ↦ u y t) x) + (Hux t x : ℂ)) * phiPlus x t) /
          phiPlus x t =
        I * (deriv (fun τ ↦ phiPlus x τ) t / phiPlus x t) -
          2 * I * (lam : ℂ) * (deriv (fun y ↦ phiPlus y t) x / phiPlus x t) +
          deriv (deriv (fun y ↦ phiPlus y t)) x / phiPlus x t -
          (I * Complex.ofReal (deriv (fun y ↦ u y t) x) + (Hux t x : ℂ)) := by
      field_simp [hphi_ne x t]
    rw [hdiv, hlog_x x t, hlog_xx x t, hHux_eq t x] at h2
    linear_combination h2 + 2 * (lam : ℂ) * ((lam : ℂ) + (u x t : ℂ)) * hI
  have hlog_tx_eq : ∀ x t : ℝ,
      deriv (fun y ↦ deriv (fun τ ↦ phiPlus y τ) t / phiPlus y t) x =
        I * Complex.ofReal (deriv (fun τ ↦ u x τ) t) := fun x t ↦ by
    have hd_tx : HasDerivAt (fun y ↦ deriv (fun τ ↦ phiPlus y τ) t / phiPlus y t)
        ((deriv (fun y ↦ deriv (fun τ ↦ phiPlus y τ) t) x * phiPlus x t -
          deriv (fun τ ↦ phiPlus x τ) t * deriv (fun y ↦ phiPlus y t) x) / (phiPlus x t) ^ 2) x :=
      (hphi_tx x t).hasDerivAt.div (hphi_dx x t).hasDerivAt (hphi_ne x t)
    have hd_xt : HasDerivAt (fun τ ↦ deriv (fun y ↦ phiPlus y τ) x / phiPlus x τ)
        ((deriv (fun τ ↦ deriv (fun y ↦ phiPlus y τ) x) t * phiPlus x t -
          deriv (fun y ↦ phiPlus y t) x * deriv (fun τ ↦ phiPlus x τ) t) / (phiPlus x t) ^ 2) t :=
      (hphi_xt x t).hasDerivAt.div (hphi_dt x t).hasDerivAt (hphi_ne x t)
    have hd_ut : HasDerivAt (fun τ ↦ I * ((lam : ℂ) + (u x τ : ℂ)))
        (I * Complex.ofReal (deriv (fun τ ↦ u x τ) t)) t := by
      simpa using ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
        (hu_dt x t).hasDerivAt).const_add (lam : ℂ)).const_mul I
    rw [hd_tx.deriv, hcomm x t]
    have hmul' : (deriv (fun τ ↦ deriv (fun y ↦ phiPlus y τ) x) t * phiPlus x t -
          deriv (fun τ ↦ phiPlus x τ) t * deriv (fun y ↦ phiPlus y t) x) / (phiPlus x t) ^ 2 =
        (deriv (fun τ ↦ deriv (fun y ↦ phiPlus y τ) x) t * phiPlus x t -
          deriv (fun y ↦ phiPlus y t) x * deriv (fun τ ↦ phiPlus x τ) t) / (phiPlus x t) ^ 2 := by
      ring
    rw [hmul', ← hd_xt.deriv, funext fun τ ↦ hlog_x x τ, hd_ut.deriv]
  rw [isBOSolution_def]
  refine ⟨hu_dt, hu_dx, hu_dxx,
    fun t x ↦ deriv (hilbertPV (fun y ↦ deriv (fun z ↦ u z t) y)) x, hHuxx, fun x t ↦ ?_⟩
  have hLHS : HasDerivAt (fun y ↦ I * (deriv (fun τ ↦ phiPlus y τ) t / phiPlus y t))
      (I * (I * Complex.ofReal (deriv (fun τ ↦ u x τ) t))) x := by
    have h1 : DifferentiableAt ℝ (fun y ↦ deriv (fun τ ↦ phiPlus y τ) t / phiPlus y t) x :=
      (hphi_tx x t).div (hphi_dx x t) (hphi_ne x t)
    simpa [hlog_tx_eq x t] using h1.hasDerivAt.const_mul I
  have hRHS : HasDerivAt
      (fun y ↦ (u y t : ℂ) ^ 2 - (lam : ℂ) ^ 2 +
        Complex.ofReal (hilbertPV (fun z ↦ deriv (fun w ↦ u w t) z) y))
      (2 * (u x t : ℂ) * Complex.ofReal (deriv (fun y ↦ u y t) x) +
        Complex.ofReal (deriv (hilbertPV (fun z ↦ deriv (fun w ↦ u w t) z)) x)) x := by
    have huC : HasDerivAt (fun y ↦ (u y t : ℂ)) (Complex.ofReal (deriv (fun y ↦ u y t) x)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hu_dx x t).hasDerivAt
    have hHC : HasDerivAt
        (fun y ↦ Complex.ofReal (hilbertPV (fun z ↦ deriv (fun w ↦ u w t) z) y))
        (Complex.ofReal (deriv (hilbertPV (fun z ↦ deriv (fun w ↦ u w t) z)) x)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hHux_dx x t).hasDerivAt
    exact (((huC.pow 2).sub_const ((lam : ℂ) ^ 2)).add hHC).congr_deriv
      (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one])
  have heq : I * (I * Complex.ofReal (deriv (fun τ ↦ u x τ) t)) =
      2 * (u x t : ℂ) * Complex.ofReal (deriv (fun y ↦ u y t) x) +
        Complex.ofReal (deriv (hilbertPV (fun z ↦ deriv (fun w ↦ u w t) z)) x) := by
    rw [← hLHS.deriv, funext fun y ↦ hlog_t y t, hRHS.deriv]
  exact ofReal_eq_zero.mp (by
    push_cast; linear_combination -heq + Complex.ofReal (deriv (fun τ ↦ u x τ) t) * hI)

/-- Traveling-wave ordinary differential system obtained from the Benjamin–Ono Lax pair under
separation of variables `φ^±(x, t) = m^±(ξ) exp(-i Ω t)` along `ξ = x - c₀ t - ξ₀`:
`i (m⁺)' + λ (m⁺ - m⁻) + U m⁺ = 0` and
`-(m^±)'' + i (c₀ + 2 λ) (m^±)' + [± i U' + H(U')] m^± = Ω m^±`. -/
def IsLaxTravelingODE (U : ℝ → ℝ) (c₀ lam Omega : ℝ) (mPlus mMinus : ℝ → ℂ) : Prop :=
  Differentiable ℝ U ∧ Differentiable ℝ mPlus ∧ Differentiable ℝ mMinus ∧
  Differentiable ℝ (deriv mPlus) ∧ Differentiable ℝ (deriv mMinus) ∧
  ∃ Hu' : ℝ → ℝ, HasHilbertPV (deriv U) Hu' ∧
    (∀ ξ : ℝ, I * deriv mPlus ξ + (lam : ℂ) * (mPlus ξ - mMinus ξ) + (U ξ : ℂ) * mPlus ξ = 0) ∧
    (∀ ξ : ℝ, -deriv (deriv mPlus) ξ + I * ((c₀ + 2 * lam : ℝ) : ℂ) * deriv mPlus ξ +
        (I * Complex.ofReal (deriv U ξ) + (Hu' ξ : ℂ)) * mPlus ξ = (Omega : ℂ) * mPlus ξ) ∧
    (∀ ξ : ℝ, -deriv (deriv mMinus) ξ + I * ((c₀ + 2 * lam : ℝ) : ℂ) * deriv mMinus ξ +
        (-I * Complex.ofReal (deriv U ξ) + (Hu' ξ : ℂ)) * mMinus ξ = (Omega : ℂ) * mMinus ξ)

theorem isLaxTravelingODE_def (U : ℝ → ℝ) (c₀ lam Omega : ℝ) (mPlus mMinus : ℝ → ℂ) :
    IsLaxTravelingODE U c₀ lam Omega mPlus mMinus ↔
      Differentiable ℝ U ∧ Differentiable ℝ mPlus ∧ Differentiable ℝ mMinus ∧
      Differentiable ℝ (deriv mPlus) ∧ Differentiable ℝ (deriv mMinus) ∧
      ∃ Hu' : ℝ → ℝ, HasHilbertPV (deriv U) Hu' ∧
        (∀ ξ : ℝ,
          I * deriv mPlus ξ + (lam : ℂ) * (mPlus ξ - mMinus ξ) + (U ξ : ℂ) * mPlus ξ = 0) ∧
        (∀ ξ : ℝ, -deriv (deriv mPlus) ξ + I * ((c₀ + 2 * lam : ℝ) : ℂ) * deriv mPlus ξ +
            (I * Complex.ofReal (deriv U ξ) + (Hu' ξ : ℂ)) * mPlus ξ = (Omega : ℂ) * mPlus ξ) ∧
        (∀ ξ : ℝ, -deriv (deriv mMinus) ξ + I * ((c₀ + 2 * lam : ℝ) : ℂ) * deriv mMinus ξ +
            (-I * Complex.ofReal (deriv U ξ) + (Hu' ξ : ℂ)) * mMinus ξ =
              (Omega : ℂ) * mMinus ξ) := Iff.rfl

private theorem hasDerivAt_twCoord_x (c₀ ξ₀ x t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ twCoord c₀ ξ₀ y t) 1 x := by
  rw [funext fun y ↦ twCoord_def c₀ ξ₀ y t]
  exact ((hasDerivAt_id x).sub_const (c₀ * t)).sub_const ξ₀

private theorem hasDerivAt_twCoord_t (c₀ ξ₀ x t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ twCoord c₀ ξ₀ x τ) (-c₀) t := by
  rw [funext fun τ ↦ twCoord_def c₀ ξ₀ x τ]
  simpa using (((hasDerivAt_id t).const_mul c₀).const_sub x).sub_const ξ₀

/-- Separation of variables from the traveling-wave Lax ODE to the full spacetime Lax pair:
if `u(x, t) = U(x - c₀ t - ξ₀)` and `(mPlus, mMinus)` solves `IsLaxTravelingODE U c₀ lam Omega`,
then `φ^±(x, t) = m^±(x - c₀ t - ξ₀) exp(-i Ω t)` solves `IsLaxPairSolution u lam`. -/
theorem isLaxPairSolution_of_travelingODE {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    {c₀ ξ₀ lam Omega : ℝ} {mPlus mMinus : ℝ → ℂ}
    (hu : ∀ x t : ℝ, u x t = U (twCoord c₀ ξ₀ x t))
    (hODE : IsLaxTravelingODE U c₀ lam Omega mPlus mMinus) :
    IsLaxPairSolution u lam
      (fun x t ↦ mPlus (twCoord c₀ ξ₀ x t) * Complex.exp (-I * (Omega : ℂ) * (t : ℂ)))
      (fun x t ↦ mMinus (twCoord c₀ ξ₀ x t) * Complex.exp (-I * (Omega : ℂ) * (t : ℂ))) := by
  rcases hODE with ⟨hU, hmP, hmM, hdmP, hdmM, Hu', hPV, hEq1, hEqP, hEqM⟩
  let E : ℝ → ℂ := fun t ↦ Complex.exp (-I * (Omega : ℂ) * (t : ℂ))
  have hE_deriv : ∀ t : ℝ, HasDerivAt E (-I * (Omega : ℂ) * E t) t := fun t ↦ by
    have h1 : HasDerivAt (fun τ : ℝ ↦ -I * (Omega : ℂ) * (τ : ℂ)) (-I * (Omega : ℂ)) t := by
      simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_id t)).const_mul (-I * (Omega : ℂ))
    simpa [E, mul_comm, mul_left_comm, mul_assoc] using h1.cexp
  have hux : ∀ x t : ℝ, HasDerivAt (fun y ↦ u y t) (deriv U (twCoord c₀ ξ₀ x t)) x := fun x t ↦ by
    rw [funext fun y ↦ hu y t]
    simpa only [Function.comp_def, one_smul] using
      (hU (twCoord c₀ ξ₀ x t)).hasDerivAt.scomp x (hasDerivAt_twCoord_x c₀ ξ₀ x t)
  have hm_dx : ∀ (m : ℝ → ℂ), Differentiable ℝ m → ∀ x t : ℝ,
      HasDerivAt (fun y ↦ m (twCoord c₀ ξ₀ y t) * E t)
        (deriv m (twCoord c₀ ξ₀ x t) * E t) x := fun m hm x t ↦ by
    simpa only [Function.comp_def, one_smul] using
      ((hm (twCoord c₀ ξ₀ x t)).hasDerivAt.scomp x (hasDerivAt_twCoord_x c₀ ξ₀ x t)).mul_const (E t)
  have hm_dxx : ∀ (m : ℝ → ℂ), Differentiable ℝ m → Differentiable ℝ (deriv m) → ∀ x t : ℝ,
      HasDerivAt (deriv (fun y ↦ m (twCoord c₀ ξ₀ y t) * E t))
        (deriv (deriv m) (twCoord c₀ ξ₀ x t) * E t) x := fun m hm hdm x t ↦ by
    rw [funext fun y ↦ (hm_dx m hm y t).deriv]
    simpa only [Function.comp_def, one_smul] using ((hdm (twCoord c₀ ξ₀ x t)).hasDerivAt.scomp x
      (hasDerivAt_twCoord_x c₀ ξ₀ x t)).mul_const (E t)
  have hm_dt : ∀ (m : ℝ → ℂ), Differentiable ℝ m → ∀ x t : ℝ,
      HasDerivAt (fun τ ↦ m (twCoord c₀ ξ₀ x τ) * E τ)
        ((-(c₀ : ℂ) * deriv m (twCoord c₀ ξ₀ x t) -
          I * (Omega : ℂ) * m (twCoord c₀ ξ₀ x t)) * E t) t := fun m hm x t ↦
    (((hm (twCoord c₀ ξ₀ x t)).hasDerivAt.scomp t
      (hasDerivAt_twCoord_t c₀ ξ₀ x t)).mul (hE_deriv t)).congr_deriv (by
        simp only [Function.comp_def, Complex.real_smul, Complex.ofReal_neg]
        ring)
  rw [isLaxPairSolution_def]
  refine ⟨fun x t ↦ (hux x t).differentiableAt,
    fun x t ↦ (hm_dt mPlus hmP x t).differentiableAt,
    fun x t ↦ (hm_dt mMinus hmM x t).differentiableAt,
    fun x t ↦ (hm_dx mPlus hmP x t).differentiableAt,
    fun x t ↦ (hm_dx mMinus hmM x t).differentiableAt,
    fun x t ↦ (hm_dxx mPlus hmP hdmP x t).differentiableAt,
    fun x t ↦ (hm_dxx mMinus hmM hdmM x t).differentiableAt,
    fun t x ↦ Hu' (twCoord c₀ ξ₀ x t), ?_, ?_, ?_, ?_⟩
  · intro t; dsimp only
    have hfun : (fun y ↦ deriv (fun z ↦ u z t) y) = fun y ↦ deriv U (y - (c₀ * t + ξ₀)) := by
      ext y; rw [(hux y t).deriv, twCoord_def]; ring_nf
    have hfun2 : (fun x ↦ Hu' (twCoord c₀ ξ₀ x t)) = fun x ↦ Hu' (x - (c₀ * t + ξ₀)) := by
      ext x; rw [twCoord_def]; ring_nf
    rw [hfun, hfun2]; exact hPV.shift (c₀ * t + ξ₀)
  · intro x t; let ξ := twCoord c₀ ξ₀ x t
    rw [(hm_dx mPlus hmP x t).deriv, hu x t]
    have h1 := congrArg (· * E t) (hEq1 ξ); simp only [zero_mul] at h1
    dsimp only [E, ξ] at h1 ⊢; linear_combination h1
  · intro x t; let ξ := twCoord c₀ ξ₀ x t
    rw [(hm_dt mPlus hmP x t).deriv, (hm_dx mPlus hmP x t).deriv,
      (hm_dxx mPlus hmP hdmP x t).deriv, (hux x t).deriv]
    have h2 := hEqP ξ; have hI : I * I = (-1 : ℂ) := I_mul_I
    dsimp only [E, ξ] at h2 ⊢; push_cast at h2
    linear_combination -E t * h2 - (Omega : ℂ) * mPlus ξ * E t * hI
  · intro x t; let ξ := twCoord c₀ ξ₀ x t
    rw [(hm_dt mMinus hmM x t).deriv, (hm_dx mMinus hmM x t).deriv,
      (hm_dxx mMinus hmM hdmM x t).deriv, (hux x t).deriv]
    have h2 := hEqM ξ; have hI : I * I = (-1 : ℂ) := I_mul_I
    dsimp only [E, ξ] at h2 ⊢; push_cast at h2
    linear_combination -E t * h2 - (Omega : ℂ) * mMinus ξ * E t * hI

/-- The Benjamin–Ono Lax operator `L_u f = -i f' - P^+(u f)` defined using the real-line
principal-value operator `P^+ = (1/2)(1 - i H)`. -/
@[expose] noncomputable def laxOp (u : ℝ → ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  -I * deriv f x - projPlus (fun y ↦ (u y : ℂ) * f y) x

theorem laxOp_def (u : ℝ → ℝ) (f : ℝ → ℂ) (x : ℝ) :
    laxOp u f x = -I * deriv f x - projPlus (fun y ↦ (u y : ℂ) * f y) x := rfl

/-- `f` is a nonzero differentiable eigenfunction of `laxOp u` extending holomorphically and
boundedly to `{z : ℂ | 0 ≤ z.im}`, with real eigenvalue `lam` and convergent principal-value
Hilbert transform `H(u f)`. -/
def IsLaxEigenfunction (u : ℝ → ℝ) (lam : ℝ) (f : ℝ → ℂ) : Prop :=
  f ≠ 0 ∧ Differentiable ℝ f ∧
    (∃ F : ℂ → ℂ, (∀ x : ℝ, F (x : ℂ) = f x) ∧
      (∀ z : ℂ, 0 ≤ z.im → DifferentiableAt ℂ F z) ∧
      ∃ M : ℝ, ∀ z : ℂ, 0 ≤ z.im → ‖F z‖ ≤ M) ∧
    (∃ Huf : ℝ → ℂ, HasHilbertPV (fun y : ℝ ↦ (u y : ℂ) * f y) Huf) ∧
    ∀ x : ℝ, laxOp u f x = (lam : ℂ) * f x

theorem isLaxEigenfunction_def (u : ℝ → ℝ) (lam : ℝ) (f : ℝ → ℂ) :
    IsLaxEigenfunction u lam f ↔
      f ≠ 0 ∧ Differentiable ℝ f ∧
        (∃ F : ℂ → ℂ, (∀ x : ℝ, F (x : ℂ) = f x) ∧
          (∀ z : ℂ, 0 ≤ z.im → DifferentiableAt ℂ F z) ∧
          ∃ M : ℝ, ∀ z : ℂ, 0 ≤ z.im → ‖F z‖ ≤ M) ∧
        (∃ Huf : ℝ → ℂ, HasHilbertPV (fun y : ℝ ↦ (u y : ℂ) * f y) Huf) ∧
        ∀ x : ℝ, laxOp u f x = (lam : ℂ) * f x := Iff.rfl

example : ¬ IsLaxEigenfunction (fun _ ↦ 0) 0 0 :=
  fun h ↦ ((isLaxEigenfunction_def _ _ _).mp h).1 rfl

/-- The periodic Szegő Hardy projection `P^+_L f(x) = (1/2)(1 - i H) f(x) + (1/(2 L)) ∫_0^L f`
onto `L`-periodic functions extending boundedly and holomorphically to `ℂ⁺`. On functions of zero
mean over `[0, L]` it coincides identically with `projPlus`, while restoring `P^+_L(c) = c` on
constants (since the symmetric principal-value Hilbert transform satisfies `H(c) = 0`). -/
@[expose] noncomputable def projPlusPeriodic (L : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  projPlus f x + (2 * (L : ℂ))⁻¹ * ∫ y in (0 : ℝ)..L, f y

theorem projPlusPeriodic_def (L : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    projPlusPeriodic L f x = projPlus f x + (2 * (L : ℂ))⁻¹ * ∫ y in (0 : ℝ)..L, f y := rfl

theorem projPlusPeriodic_eq_projPlus_of_integral_eq_zero {L : ℝ} {f : ℝ → ℂ}
    (h0 : ∫ y in (0 : ℝ)..L, f y = 0) (x : ℝ) :
    projPlusPeriodic L f x = projPlus f x := by
  rw [projPlusPeriodic_def, h0, mul_zero, add_zero]

theorem projPlusPeriodic_const {L : ℝ} (hL : L ≠ 0) (c : ℂ) (x : ℝ) :
    projPlusPeriodic L (fun _ ↦ c) x = c := by
  rw [projPlusPeriodic_def, (hasHilbertPV_const c).projPlus_eq x,
    intervalIntegral.integral_const, Complex.real_smul, sub_zero]
  field_simp [ofReal_ne_zero.mpr hL]; ring

/-- The periodic Benjamin–Ono Lax operator `L_{u, L} f = -i f' - P^+_L(u f)` on `L`-periodic
Hardy functions. -/
@[expose] noncomputable def laxOpPeriodic (L : ℝ) (u : ℝ → ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  -I * deriv f x - projPlusPeriodic L (fun y ↦ (u y : ℂ) * f y) x

theorem laxOpPeriodic_def (L : ℝ) (u : ℝ → ℝ) (f : ℝ → ℂ) (x : ℝ) :
    laxOpPeriodic L u f x = -I * deriv f x - projPlusPeriodic L (fun y ↦ (u y : ℂ) * f y) x := rfl

/-- `f` is a nonzero differentiable `L`-periodic (`0 < L`) Hardy eigenfunction of
`laxOpPeriodic L u` (`P^+_L f = f`) with real eigenvalue `lam`, interval-integrable product
`u * f` on `[0, L]`, and convergent principal-value Hilbert transforms `H(f)` and `H(u f)`. -/
def IsPeriodicLaxEigenfunction (L : ℝ) (u : ℝ → ℝ) (lam : ℝ) (f : ℝ → ℂ) : Prop :=
  0 < L ∧ f ≠ 0 ∧ Differentiable ℝ f ∧ (∀ x : ℝ, f (x + L) = f x) ∧
    (∃ Hf : ℝ → ℂ, HasHilbertPV f Hf) ∧
    (∀ x : ℝ, projPlusPeriodic L f x = f x) ∧
    IntervalIntegrable (fun y : ℝ ↦ (u y : ℂ) * f y) volume 0 L ∧
    (∃ Huf : ℝ → ℂ, HasHilbertPV (fun y : ℝ ↦ (u y : ℂ) * f y) Huf) ∧
    ∀ x : ℝ, laxOpPeriodic L u f x = (lam : ℂ) * f x

theorem isPeriodicLaxEigenfunction_def (L : ℝ) (u : ℝ → ℝ) (lam : ℝ) (f : ℝ → ℂ) :
    IsPeriodicLaxEigenfunction L u lam f ↔
      0 < L ∧ f ≠ 0 ∧ Differentiable ℝ f ∧ (∀ x : ℝ, f (x + L) = f x) ∧
        (∃ Hf : ℝ → ℂ, HasHilbertPV f Hf) ∧
        (∀ x : ℝ, projPlusPeriodic L f x = f x) ∧
        IntervalIntegrable (fun y : ℝ ↦ (u y : ℂ) * f y) volume 0 L ∧
        (∃ Huf : ℝ → ℂ, HasHilbertPV (fun y : ℝ ↦ (u y : ℂ) * f y) Huf) ∧
        ∀ x : ℝ, laxOpPeriodic L u f x = (lam : ℂ) * f x := Iff.rfl

example : ¬ IsPeriodicLaxEigenfunction 0 (fun _ ↦ 0) 0 (fun _ ↦ 1) :=
  fun h ↦ lt_irrefl 0 ((isPeriodicLaxEigenfunction_def _ _ _ _).mp h).1

example : ¬ IsPeriodicLaxEigenfunction 1 (fun _ ↦ 0) 0 0 :=
  fun h ↦ ((isPeriodicLaxEigenfunction_def _ _ _ _).mp h).2.1 rfl

example : ¬ IsPeriodicLaxEigenfunction (2 * Real.pi) (fun _ ↦ 0) (-1)
    (fun x : ℝ ↦ Complex.exp (-I * (x : ℂ))) := by
  intro h
  have hproj := ((isPeriodicLaxEigenfunction_def _ _ _ _).mp h).2.2.2.2.2.1 0
  have hPV : HasHilbertPV (fun x : ℝ ↦ Complex.exp (-I * (x : ℂ)))
      (fun x : ℝ ↦ -I * Complex.exp (-I * (x : ℂ))) := by
    have h0 := hasHilbertPV_exp_I_mul_neg (ω := -1) (by norm_num)
    have hEq : (fun x : ℝ ↦ Complex.exp (I * ((-1 : ℝ) : ℂ) * (x : ℂ))) =
        fun x : ℝ ↦ Complex.exp (-I * (x : ℂ)) := by
      ext x; congr 1; push_cast; ring
    have hEq2 : (fun x : ℝ ↦ -I * Complex.exp (I * ((-1 : ℝ) : ℂ) * (x : ℂ))) =
        fun x : ℝ ↦ -I * Complex.exp (-I * (x : ℂ)) := by
      ext x; congr 2; push_cast; ring
    rwa [hEq, hEq2] at h0
  have hint : ∫ y in (0 : ℝ)..(2 * Real.pi), Complex.exp (-I * (y : ℂ)) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ ↦ I * Complex.exp (-I * (y : ℂ)))
      (fun y _ ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ -I * (t : ℂ)) (-I) y := by
          simpa using
            (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_id y)).const_mul (-I)
        convert h1.cexp.const_mul I using 1
        ring_nf; rw [I_sq]; ring)
      (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))]
    rw [show -I * ((2 * Real.pi : ℝ) : ℂ) = ((-1 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * I) by
        push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I, ofReal_zero, mul_zero, Complex.exp_zero, sub_self]
  have hproj_R : projPlus (fun x : ℝ ↦ Complex.exp (-I * (x : ℂ))) 0 = 0 := by
    rw [hPV.projPlus_eq 0, ofReal_zero, mul_zero, Complex.exp_zero]
    ring_nf; rw [I_sq]; ring
  rw [projPlusPeriodic_eq_projPlus_of_integral_eq_zero hint 0, hproj_R, ofReal_zero, mul_zero,
    Complex.exp_zero] at hproj
  exact zero_ne_one hproj

/-! ### Spectral Bands and Breather Spectral Gap Equivalence -/

/-- Left endpoint `λ₀ = -(c₀ + k) / 2` of the isolated lowest spectral band of `L_u` for the
traveling periodic wave `periodicWave k φ ξ₀`. -/
@[expose] noncomputable def laxBandZeroEnd (k φ : ℝ) : ℝ := -(c0 k φ + k) / 2

theorem laxBandZeroEnd_def (k φ : ℝ) : laxBandZeroEnd k φ = -(c0 k φ + k) / 2 := rfl

/-- Right endpoint `μ₀ = -(c₀ - k) / 2` of the isolated lowest spectral band of `L_u` for the
traveling periodic wave `periodicWave k φ ξ₀`. -/
@[expose] noncomputable def laxBandZeroRightEnd (k φ : ℝ) : ℝ := -(c0 k φ - k) / 2

theorem laxBandZeroRightEnd_def (k φ : ℝ) : laxBandZeroRightEnd k φ = -(c0 k φ - k) / 2 := rfl

theorem laxBandZeroRightEnd_eq_add_k (k φ : ℝ) :
    laxBandZeroRightEnd k φ = laxBandZeroEnd k φ + k := by
  rw [laxBandZeroRightEnd_def, laxBandZeroEnd_def]; ring

/-- Periodic Lax eigenvalue sequence `{λ_n}_{n ≥ 0}` of the 1-gap periodic wave with wavenumber
`k`: `λ₀ = -(c₀ + k) / 2` and `λ_n = (n - 1) k` for `n ≥ 1`. -/
@[expose] noncomputable def laxEigenvalueSeq (k φ : ℝ) : ℕ → ℝ
  | 0 => laxBandZeroEnd k φ
  | n + 1 => (n : ℝ) * k

@[simp] theorem laxEigenvalueSeq_zero (k φ : ℝ) :
    laxEigenvalueSeq k φ 0 = laxBandZeroEnd k φ := rfl

@[simp] theorem laxEigenvalueSeq_succ (k φ : ℝ) (n : ℕ) :
    laxEigenvalueSeq k φ (n + 1) = (n : ℝ) * k := rfl

theorem laxEigenvalueSeq_of_one_le {k φ : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    laxEigenvalueSeq k φ n = ((n : ℝ) - 1) * k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; simp

/-- Gap-right / zero-mean-`φ⁺` sequence `{μ_n}_{n ≥ 0}` with `μ_n = λ_n + k`:
`μ₀ = -(c₀ - k) / 2` and `μ_n = n k` for `n ≥ 1`. -/
@[expose] noncomputable def laxGapRightSeq (k φ : ℝ) : ℕ → ℝ
  | 0 => laxBandZeroRightEnd k φ
  | n + 1 => ((n + 1 : ℕ) : ℝ) * k

@[simp] theorem laxGapRightSeq_zero (k φ : ℝ) :
    laxGapRightSeq k φ 0 = laxBandZeroRightEnd k φ := rfl

@[simp] theorem laxGapRightSeq_succ (k φ : ℝ) (n : ℕ) :
    laxGapRightSeq k φ (n + 1) = ((n + 1 : ℕ) : ℝ) * k := rfl

theorem laxGapRightSeq_of_one_le {k φ : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    laxGapRightSeq k φ n = (n : ℝ) * k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; simp

theorem laxGapRightSeq_eq_add_k (k φ : ℝ) (n : ℕ) :
    laxGapRightSeq k φ n = laxEigenvalueSeq k φ n + k := by
  rcases n with _ | m
  · exact laxBandZeroRightEnd_eq_add_k k φ
  · simp only [laxGapRightSeq_succ, laxEigenvalueSeq_succ, Nat.cast_add, Nat.cast_one]; ring

/-- The Lax spectrum `[λ₀, μ₀] ∪ [0, ∞)` of the traveling periodic wave on `ℝ`. -/
@[expose] noncomputable def periodicWaveLaxSpectrum (k φ : ℝ) : Set ℝ :=
  Set.Icc (laxBandZeroEnd k φ) (laxBandZeroRightEnd k φ) ∪ Set.Ici 0

theorem periodicWaveLaxSpectrum_def (k φ : ℝ) :
    periodicWaveLaxSpectrum k φ =
      Set.Icc (laxBandZeroEnd k φ) (laxBandZeroRightEnd k φ) ∪ Set.Ici 0 := rfl

/-- Strict ordering `λ₀ < μ₀ < 0` of the lowest band endpoints for `k, φ > 0`. -/
theorem laxBandZeroEnd_lt_laxBandZeroRightEnd {k φ : ℝ} (hk : 0 < k) (hφ : 0 < φ) :
    laxBandZeroEnd k φ < laxBandZeroRightEnd k φ ∧ laxBandZeroRightEnd k φ < 0 := by
  rw [laxBandZeroEnd_def, laxBandZeroRightEnd_def]
  have hc₀ : k < c0 k φ := c0_gt hk hφ
  constructor <;> linarith

/-- One-gap band-coalescence property: `λ_n + k ≤ λ_{n + 1}` for all `n ≥ 0`, with strict gap at
`n = 0` (`λ₀ + k = μ₀ < 0 = λ_1`) and equality `λ_{n + 1} = λ_n + k` for all `n ≥ 1`, so the
union of spectral bands `⋃ n, [λ_n, λ_n + k]` equals `[λ₀, μ₀] ∪ [0, ∞)`. -/
theorem iUnion_laxSpectralBands_eq_periodicWaveLaxSpectrum {k φ : ℝ} (hk : 0 < k) :
    (⋃ n : ℕ, Set.Icc (laxEigenvalueSeq k φ n) (laxEigenvalueSeq k φ n + k)) =
      periodicWaveLaxSpectrum k φ := by
  rw [periodicWaveLaxSpectrum_def]; ext x
  simp only [mem_iUnion, mem_union, mem_Icc, mem_Ici]
  constructor
  · rintro ⟨n, h1, h2⟩
    rcases n with _ | m
    · left; rw [laxEigenvalueSeq_zero] at h1 h2; rw [← laxBandZeroRightEnd_eq_add_k] at h2
      exact ⟨h1, h2⟩
    · right; rw [laxEigenvalueSeq_succ] at h1; exact le_trans (by positivity) h1
  · rintro (⟨h1, h2⟩ | hx0)
    · refine ⟨0, ?_⟩; rw [laxEigenvalueSeq_zero, ← laxBandZeroRightEnd_eq_add_k]; exact ⟨h1, h2⟩
    · let m : ℕ := ⌊x / k⌋₊
      refine ⟨m + 1, ?_⟩; rw [laxEigenvalueSeq_succ]
      have hm1 : (m : ℝ) ≤ x / k := Nat.floor_le (div_nonneg hx0 hk.le)
      have hm2 : x / k < (m : ℝ) + 1 := Nat.lt_floor_add_one (x / k)
      rw [le_div_iff₀ hk] at hm1; rw [div_lt_iff₀ hk] at hm2; exact ⟨hm1, by linarith⟩

/-- **Breather Spectral Gap Equivalence**:
For breather speed `c > 0`, the Lax spectral parameter `λ = -c / 2` lies in:
1. the semi-infinite gap `(-∞, λ₀)` iff `c > c₀ + k` (bright breathers),
2. the finite spectral gap `(μ₀, 0)` iff `0 < c ∧ c < c₀ - k` (dark breathers),
3. the resolvent set `ℝ \ periodicWaveLaxSpectrum k φ` iff `|c - c₀| > k`. -/
theorem breather_spectral_gap_iff {k φ c : ℝ} (hc : 0 < c) :
    (-c / 2 ∈ Set.Iio (laxBandZeroEnd k φ) ↔ c > c0 k φ + k) ∧
    (-c / 2 ∈ Set.Ioo (laxBandZeroRightEnd k φ) 0 ↔ 0 < c ∧ c < c0 k φ - k) ∧
    (-c / 2 ∉ periodicWaveLaxSpectrum k φ ↔ |c - c0 k φ| > k) := by
  have h1 : -c / 2 ∈ Set.Iio (laxBandZeroEnd k φ) ↔ c > c0 k φ + k := by
    rw [mem_Iio, laxBandZeroEnd_def]; constructor <;> intro h <;> linarith
  have h2 : -c / 2 ∈ Set.Ioo (laxBandZeroRightEnd k φ) 0 ↔ 0 < c ∧ c < c0 k φ - k := by
    rw [mem_Ioo, laxBandZeroRightEnd_def]
    exact ⟨fun ⟨_, _⟩ ↦ ⟨hc, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩
  refine ⟨h1, h2, ?_⟩
  rw [periodicWaveLaxSpectrum_def, mem_union, mem_Icc, mem_Ici,
    laxBandZeroEnd_def, laxBandZeroRightEnd_def]
  constructor
  · intro hnot; push Not at hnot
    by_cases hlt : -(c0 k φ + k) / 2 ≤ -c / 2
    · have := hnot.1 hlt; rw [gt_iff_lt, lt_abs]; exact Or.inr (by linarith)
    · rw [gt_iff_lt, lt_abs]; exact Or.inl (by linarith)
  · intro habs; rw [gt_iff_lt, lt_abs] at habs; push Not
    refine ⟨fun _ ↦ ?_, by linarith⟩
    rcases habs with hgt | hlt <;> linarith

/-- For every `k, φ > 0`, both the bright-breather speed region `(c₀ + k, ∞)` and the
dark-breather speed region `(0, c₀ - k)` are nonempty (`c₀ - k > 0`). -/
theorem darkBreather_speed_region_nonempty {k φ : ℝ} (hk : 0 < k) (hφ : 0 < φ) :
    (Set.Ioi (c0 k φ + k)).Nonempty ∧ (Set.Ioo 0 (c0 k φ - k)).Nonempty := by
  have hc₀ : k < c0 k φ := c0_gt hk hφ
  exact ⟨⟨c0 k φ + k + 1, by simp⟩, ⟨(c0 k φ - k) / 2, by constructor <;> linarith⟩⟩

/-! ### Shared Half-Plane Exponential, Derivative, and Mean-Value Lemmas -/

/-- Upper-half-plane decaying complex exponential `exp(i k z - φ)`. -/
@[expose] noncomputable def wPlusC (k φ : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (I * (k : ℂ) * z - (φ : ℂ))

theorem wPlusC_def (k φ : ℝ) (z : ℂ) :
    wPlusC k φ z = Complex.exp (I * (k : ℂ) * z - (φ : ℂ)) := rfl

/-- Lower-half-plane growing/inverse-decaying complex exponential `exp(i k z + φ)`. -/
@[expose] noncomputable def wMinusC (k φ : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (I * (k : ℂ) * z + (φ : ℂ))

theorem wMinusC_def (k φ : ℝ) (z : ℂ) :
    wMinusC k φ z = Complex.exp (I * (k : ℂ) * z + (φ : ℂ)) := rfl

/-- Multiplicative shift `wMinusC k φ z = exp(2 φ) * wPlusC k φ z`. -/
theorem wMinusC_eq_exp_mul (k φ : ℝ) (z : ℂ) :
    wMinusC k φ z = Complex.exp (2 * (φ : ℂ)) * wPlusC k φ z := by
  dsimp only [wMinusC, wPlusC]; rw [← Complex.exp_add]; congr 1; ring

/-- Exact modulus `‖wPlusC k φ z‖ = exp(-(φ + k Im z))`. -/
theorem norm_wPlusC (k φ : ℝ) (z : ℂ) :
    ‖wPlusC k φ z‖ = Real.exp (-(φ + k * z.im)) := by
  dsimp only [wPlusC]; rw [Complex.norm_exp]; congr 1; simp [mul_re, sub_re]; ring

/-- Exact modulus `‖wMinusC k φ z‖ = exp(φ - k Im z)`. -/
theorem norm_wMinusC (k φ : ℝ) (z : ℂ) :
    ‖wMinusC k φ z‖ = Real.exp (φ - k * z.im) := by
  dsimp only [wMinusC]; rw [Complex.norm_exp]; congr 1; simp [mul_re]; ring

/-- Lower bound `1 - exp(-φ) ≤ ‖1 + wPlusC k φ z‖` on the closed upper half-plane. -/
theorem one_sub_exp_neg_le_norm_one_add_wPlusC {k : ℝ} (hk : 0 < k) (φ : ℝ)
    {z : ℂ} (hz : 0 ≤ z.im) : 1 - Real.exp (-φ) ≤ ‖1 + wPlusC k φ z‖ := by
  have hle : ‖wPlusC k φ z‖ ≤ Real.exp (-φ) := by rw [norm_wPlusC, Real.exp_le_exp]; nlinarith
  have htri := norm_sub_norm_le (1 : ℂ) (-wPlusC k φ z)
  rw [norm_one, norm_neg, sub_neg_eq_add] at htri; linarith

/-- Nonvanishing of `1 + wPlusC k φ z` on `{z : ℂ | 0 ≤ z.im}` for `k, φ > 0`. -/
theorem one_add_wPlusC_ne_zero {k φ : ℝ} (hk : 0 < k) (hφ : 0 < φ)
    {z : ℂ} (hz : 0 ≤ z.im) : 1 + wPlusC k φ z ≠ 0 := by
  intro h0; have h1 := one_sub_exp_neg_le_norm_one_add_wPlusC hk φ hz; rw [h0, norm_zero] at h1
  linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hφ)]

/-- Nonvanishing of `1 + wMinusC k φ z` on `{z : ℂ | z.im ≤ 0}` for `k, φ > 0`. -/
theorem one_add_wMinusC_ne_zero {k φ : ℝ} (hk : 0 < k) (hφ : 0 < φ)
    {z : ℂ} (hz : z.im ≤ 0) : 1 + wMinusC k φ z ≠ 0 := by
  simpa only [periodicFC_def, twCoordC_def, ofReal_zero, mul_zero, sub_zero, wMinusC] using
    periodicFC_ne_zero_of_im_le (k := k) (φ := φ) (ξ₀ := 0) hk hφ hz 0

/-- Complex derivative of `wPlusC k φ`. -/
theorem hasDerivAt_wPlusC_z (k φ : ℝ) (z : ℂ) :
    HasDerivAt (wPlusC k φ) (I * (k : ℂ) * wPlusC k φ z) z := by
  have h1 : HasDerivAt (fun w : ℂ ↦ I * (k : ℂ) * w - (φ : ℂ)) (I * (k : ℂ)) z := by
    simpa using ((hasDerivAt_id z).const_mul (I * (k : ℂ))).sub_const (φ : ℂ)
  exact h1.cexp.congr_deriv (by dsimp only [wPlusC]; ring)

/-- Complex derivative of `wMinusC k φ`. -/
theorem hasDerivAt_wMinusC_z (k φ : ℝ) (z : ℂ) :
    HasDerivAt (wMinusC k φ) (I * (k : ℂ) * wMinusC k φ z) z := by
  have h1 : HasDerivAt (fun w : ℂ ↦ I * (k : ℂ) * w + (φ : ℂ)) (I * (k : ℂ)) z := by
    simpa using ((hasDerivAt_id z).const_mul (I * (k : ℂ))).add_const (φ : ℂ)
  exact h1.cexp.congr_deriv (by dsimp only [wMinusC]; ring)

/-- First derivative of a Möbius-exponential rational expression `c + d * w / (1 + w)`. -/
theorem hasDerivAt_mobius_exp1 {w : ℂ → ℂ} {k : ℝ} {c d z : ℂ}
    (hw : HasDerivAt w (I * (k : ℂ) * w z) z) (hne : 1 + w z ≠ 0) :
    HasDerivAt (fun ζ ↦ c + d * w ζ / (1 + w ζ))
      (I * (k : ℂ) * d * w z / (1 + w z) ^ 2) z := by
  convert ((hw.const_mul d).div (hw.const_add 1) hne).const_add c using 1
  field_simp [hne]; ring

/-- Second derivative of a Möbius-exponential rational expression `c + d * w / (1 + w)`. -/
theorem hasDerivAt_mobius_exp2 {w : ℂ → ℂ} {k : ℝ} {d z : ℂ}
    (hw : HasDerivAt w (I * (k : ℂ) * w z) z) (hne : 1 + w z ≠ 0) :
    HasDerivAt (fun ζ ↦ I * (k : ℂ) * d * w ζ / (1 + w ζ) ^ 2)
      (-((k : ℂ) ^ 2) * d * w z * (1 - w z) / (1 + w z) ^ 3) z := by
  convert (hw.const_mul (I * (k : ℂ) * d)).div ((hw.const_add 1).pow 2) (pow_ne_zero 2 hne)
    using 1
  dsimp only [Pi.pow_apply]; field_simp [hne]; ring_nf; rw [I_sq]; ring

/-- Algebraic identities relating `c₀ ± k` and `exp(2 φ) - 1` for `c₀ = k coth φ`. -/
theorem c0_exp_two_phi_identities {k φ : ℝ} (hφ : 0 < φ) :
    ((c0 k φ - k : ℝ) : ℂ) * (Complex.exp (2 * (φ : ℂ)) - 1) = 2 * (k : ℂ) ∧
    ((c0 k φ + k : ℝ) : ℂ) * (Complex.exp (2 * (φ : ℂ)) - 1) =
      2 * (k : ℂ) * Complex.exp (2 * (φ : ℂ)) := by
  have hc₀ : (c0 k φ : ℂ) * (Real.sinh φ : ℂ) = (k : ℂ) * (Real.cosh φ : ℂ) := by
    exact_mod_cast c0_mul_sinh (k := k) hφ
  have h2 : Complex.exp (φ : ℂ) * Complex.exp (φ : ℂ) = Complex.exp (2 * (φ : ℂ)) := by
    rw [← Complex.exp_add]; ring_nf
  have h0 : Complex.exp (φ : ℂ) * Complex.exp (-(φ : ℂ)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hsh : 2 * Complex.exp (φ : ℂ) * (Real.sinh φ : ℂ) = Complex.exp (2 * (φ : ℂ)) - 1 := by
    rw [Complex.ofReal_sinh, Complex.sinh]; linear_combination h2 - h0
  have hch : 2 * Complex.exp (φ : ℂ) * (Real.cosh φ : ℂ) = Complex.exp (2 * (φ : ℂ)) + 1 := by
    rw [Complex.ofReal_cosh, Complex.cosh]; linear_combination h2 + h0
  have hc0_id : (c0 k φ : ℂ) * (Complex.exp (2 * (φ : ℂ)) - 1) =
      (k : ℂ) * (Complex.exp (2 * (φ : ℂ)) + 1) := by
    linear_combination -(c0 k φ : ℂ) * hsh + 2 * Complex.exp (φ : ℂ) * hc₀ + (k : ℂ) * hch
  push_cast; exact ⟨by linear_combination hc0_id, by linear_combination hc0_id⟩

/-- Partial-fraction expansion of the periodic traveling-wave profile in terms of `wMinusC` and
`wPlusC`. -/
theorem periodicProfile_complex_eq {k φ : ℝ} (hk : 0 < k) (hφ : 0 < φ) (ξ : ℝ) :
    (periodicWave k φ 0 ξ 0 : ℂ) =
      (k : ℂ) * (wMinusC k φ ξ / (1 + wMinusC k φ ξ) - wPlusC k φ ξ / (1 + wPlusC k φ ξ)) := by
  rw [← periodicWave_eq_hirotaWave hk hφ ξ 0, hirotaWaveC_def,
    (hasDerivAt_periodicF'_x ξ 0).deriv, (hasDerivAt_periodicF_x ξ 0).deriv]
  simp only [periodicF_def, periodicF'_def, periodicFC_def, periodicF'C_def,
    twCoordC_ofReal, twCoord_def, mul_zero, sub_zero, wPlusC, wMinusC]
  ring_nf; rw [I_sq]; ring

private theorem wMinus_sq_quot_eq_conj_wPlus (k φ ξ : ℝ) :
    wMinusC k φ ξ / (1 + wMinusC k φ ξ) ^ 2 =
      conj (wPlusC k φ ξ / (1 + wPlusC k φ ξ) ^ 2) := by
  dsimp only [wMinusC, wPlusC]
  have hconj : conj (Complex.exp (I * (k : ℂ) * (ξ : ℂ) - (φ : ℂ))) =
      (Complex.exp (I * (k : ℂ) * (ξ : ℂ) + (φ : ℂ)))⁻¹ := by
    rw [← Complex.exp_conj, ← Complex.exp_neg]
    congr 1; simp [map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
  rw [map_div₀, map_pow, map_add, map_one, hconj]
  field_simp [Complex.exp_ne_zero (I * (k : ℂ) * (ξ : ℂ) + (φ : ℂ))]; ring

/-- Principal-value Hilbert transform `H(U')` of the stationary periodic wave derivative profile
`U(ξ) = periodicWave k φ 0 ξ 0`. -/
noncomputable def periodicProfileHu' (k φ ξ : ℝ) : ℝ :=
  ((k : ℂ) ^ 2 *
    (wMinusC k φ ξ / (1 + wMinusC k φ ξ) ^ 2 + wPlusC k φ ξ / (1 + wPlusC k φ ξ) ^ 2)).re

/-- Differentiability, principal-value Hilbert transform `H(U')`, and Hardy combinations
`±i U' + H(U')` for the periodic wave profile `U(ξ) = periodicWave k φ 0 ξ 0`. -/
theorem periodicProfile_deriv_and_hilbert {k φ : ℝ} (hk : 0 < k) (hφ : 0 < φ) :
    Differentiable ℝ (fun ξ ↦ periodicWave k φ 0 ξ 0) ∧
    HasHilbertPV (deriv (fun ξ ↦ periodicWave k φ 0 ξ 0)) (periodicProfileHu' k φ) ∧
    (∀ ξ : ℝ,
      I * Complex.ofReal (deriv (fun y ↦ periodicWave k φ 0 y 0) ξ) +
        (periodicProfileHu' k φ ξ : ℂ) =
        2 * (k : ℂ) ^ 2 * wPlusC k φ ξ / (1 + wPlusC k φ ξ) ^ 2) ∧
    (∀ ξ : ℝ,
      -I * Complex.ofReal (deriv (fun y ↦ periodicWave k φ 0 y 0) ξ) +
        (periodicProfileHu' k φ ξ : ℂ) =
        2 * (k : ℂ) ^ 2 * wMinusC k φ ξ / (1 + wMinusC k φ ξ) ^ 2) := by
  let qPlus : ℂ → ℂ := fun z ↦ wPlusC k φ z / (1 + wPlusC k φ z) ^ 2
  let qMinus : ℂ → ℂ := fun z ↦ wMinusC k φ z / (1 + wMinusC k φ z) ^ 2
  have hqPlus_holo : ∀ z : ℂ, 0 ≤ z.im → DifferentiableAt ℂ qPlus z := fun z hz ↦
    (hasDerivAt_wPlusC_z k φ z).differentiableAt.div
      (((hasDerivAt_wPlusC_z k φ z).differentiableAt.const_add 1).pow 2)
      (pow_ne_zero 2 (one_add_wPlusC_ne_zero hk hφ hz))
  have hqMinus_holo : ∀ z : ℂ, z.im ≤ 0 → DifferentiableAt ℂ qMinus z := fun z hz ↦
    (hasDerivAt_wMinusC_z k φ z).differentiableAt.div
      (((hasDerivAt_wMinusC_z k φ z).differentiableAt.const_add 1).pow 2)
      (pow_ne_zero 2 (one_add_wMinusC_ne_zero hk hφ hz))
  have hU_cderiv : ∀ ξ : ℝ, HasDerivAt (fun y : ℝ ↦ (periodicWave k φ 0 y 0 : ℂ))
      (I * (k : ℂ) ^ 2 * (qMinus ξ - qPlus ξ)) ξ := fun ξ ↦ by
    rw [funext fun y ↦ periodicProfile_complex_eq hk hφ y]
    have hdP := hasDerivAt_mobius_exp1 (c := 0) (d := 1) (hasDerivAt_wPlusC_z k φ ξ)
      (one_add_wPlusC_ne_zero hk hφ (by simp))
    have hdM := hasDerivAt_mobius_exp1 (c := 0) (d := 1) (hasDerivAt_wMinusC_z k φ ξ)
      (one_add_wMinusC_ne_zero hk hφ (by simp))
    simp only [zero_add, one_mul, mul_one] at hdP hdM
    convert ((hdM.comp_ofReal).sub (hdP.comp_ofReal)).const_mul (k : ℂ) using 1
    dsimp only [qMinus, qPlus]; ring
  have hU_rderiv : ∀ ξ : ℝ, HasDerivAt (fun y : ℝ ↦ periodicWave k φ 0 y 0)
      (I * (k : ℂ) ^ 2 * (qMinus ξ - qPlus ξ)).re ξ := fun ξ ↦ by
    simpa only [Function.comp_def, Complex.reCLM_apply, ofReal_re] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt ξ (hU_cderiv ξ)
  have hU'_coe : ∀ ξ : ℝ, Complex.ofReal (deriv (fun y : ℝ ↦ periodicWave k φ 0 y 0) ξ) =
      I * (k : ℂ) ^ 2 * (qMinus ξ - qPlus ξ) := fun ξ ↦ by
    rw [(hU_rderiv ξ).deriv]; refine Complex.ext rfl (Eq.symm ?_)
    dsimp only [qMinus, qPlus]; rw [wMinus_sq_quot_eq_conj_wPlus]
    let z := wPlusC k φ ξ / (1 + wPlusC k φ ξ) ^ 2
    change (I * (k : ℂ) ^ 2 * (conj z - z)).im = 0; simp [mul_im, mul_re, sq]
  have hHu'_coe : ∀ ξ : ℝ, (periodicProfileHu' k φ ξ : ℂ) =
      (k : ℂ) ^ 2 * (qMinus ξ + qPlus ξ) := fun ξ ↦ by
    dsimp only [periodicProfileHu', qMinus, qPlus]; refine Complex.ext rfl (Eq.symm ?_)
    rw [wMinus_sq_quot_eq_conj_wPlus]
    let z := wPlusC k φ ξ / (1 + wPlusC k φ ξ) ^ 2
    change ((k : ℂ) ^ 2 * (conj z + z)).im = 0; simp [mul_im, mul_re, sq]
  let C : ℝ := Real.exp (-φ) / (1 - Real.exp (-φ)) ^ 2
  have h1sub_pos : 0 < 1 - Real.exp (-φ) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hφ))
  have hC_nonneg : 0 ≤ C := by positivity
  have hPV_plus : HasHilbertPV (fun ξ : ℝ ↦ qPlus ξ) (fun ξ : ℝ ↦ I * qPlus ξ) := by
    simpa only [sub_zero] using hasHilbertPV_of_upperHalfPlane_exp_decay
      (G := qPlus) (c_inf := 0) (C := C) (k := k) hqPlus_holo hC_nonneg hk fun u y hy ↦ by
        let z : ℂ := (u : ℂ) + (y : ℂ) * I
        rw [sub_zero]; dsimp only [qPlus, C]
        rw [norm_div, norm_pow, norm_wPlusC, show z.im = y by simp [z]]
        have hden := pow_le_pow_left₀ h1sub_pos.le
          (one_sub_exp_neg_le_norm_one_add_wPlusC hk φ (z := z) (by simp [z, hy])) 2
        rw [show Real.exp (-(φ + k * y)) = Real.exp (-φ) * Real.exp (-k * y) by
          rw [← Real.exp_add]; ring_nf]
        exact (div_le_div₀ (by positivity) le_rfl (pow_pos h1sub_pos 2) hden).trans_eq (by ring)
  have hPV_minus : HasHilbertPV (fun ξ : ℝ ↦ qMinus ξ) (fun ξ : ℝ ↦ -I * qMinus ξ) := by
    simpa only [sub_zero] using hasHilbertPV_of_lowerHalfPlane_exp_decay
      (G := qMinus) (c_minf := 0) (C := C) (k := k) hqMinus_holo hC_nonneg hk fun u y hy ↦ by
        let z : ℂ := (u : ℂ) - (y : ℂ) * I
        rw [sub_zero]; dsimp only [qMinus, C]
        have hrew : wMinusC k φ z / (1 + wMinusC k φ z) ^ 2 =
            (wMinusC k φ z)⁻¹ / ((wMinusC k φ z)⁻¹ + 1) ^ 2 := by
          have hw_ne : wMinusC k φ z ≠ 0 := Complex.exp_ne_zero _
          rw [show (wMinusC k φ z)⁻¹ + 1 = (1 + wMinusC k φ z) / wMinusC k φ z by
            field_simp [hw_ne], div_pow, div_div_eq_mul_div, inv_eq_one_div]
          have hz_im : z.im ≤ 0 := by simp [z]; linarith
          field_simp [hw_ne, one_add_wMinusC_ne_zero hk hφ hz_im]
        rw [hrew, norm_div, norm_pow, norm_inv, norm_wMinusC, show z.im = -y by simp [z]]
        have hexp_inv : (Real.exp (φ - k * -y))⁻¹ = Real.exp (-φ) * Real.exp (-k * y) := by
          rw [← Real.exp_neg, ← Real.exp_add]; ring_nf
        rw [hexp_inv]
        have hinv_le : ‖(wMinusC k φ z)⁻¹‖ ≤ Real.exp (-φ) := by
          rw [norm_inv, norm_wMinusC, show z.im = -y by simp [z], hexp_inv]
          nlinarith [Real.exp_pos (-φ), Real.exp_le_one_iff.mpr (show -k * y ≤ 0 by nlinarith)]
        have h1sub : 1 - Real.exp (-φ) ≤ ‖(wMinusC k φ z)⁻¹ + 1‖ := by
          have htri := norm_sub_norm_le (1 : ℂ) (-(wMinusC k φ z)⁻¹)
          rw [norm_one, norm_neg, show (1 : ℂ) - -(wMinusC k φ z)⁻¹ = (wMinusC k φ z)⁻¹ + 1 by
            ring] at htri; linarith
        exact (div_le_div₀ (by positivity) le_rfl (pow_pos h1sub_pos 2)
          (pow_le_pow_left₀ h1sub_pos.le h1sub 2)).trans_eq (by ring)
  have hPV_C : HasHilbertPV (fun ξ : ℝ ↦ Complex.ofReal (deriv (fun y ↦ periodicWave k φ 0 y 0) ξ))
      (fun ξ : ℝ ↦ (periodicProfileHu' k φ ξ : ℂ)) := by
    have hqP_diff : Differentiable ℝ (fun ξ : ℝ ↦ qPlus ξ) := fun ξ ↦
      (hqPlus_holo ξ (by simp)).hasDerivAt.comp_ofReal.differentiableAt
    have hqM_diff : Differentiable ℝ (fun ξ : ℝ ↦ qMinus ξ) := fun ξ ↦
      (hqMinus_holo ξ (by simp)).hasDerivAt.comp_ofReal.differentiableAt
    convert (hPV_minus.sub hqM_diff.continuous hqM_diff
      hqP_diff.continuous hqP_diff hPV_plus).const_mul (I * (k : ℂ) ^ 2) using 1
    · ext ξ; exact hU'_coe ξ
    · ext ξ; rw [hHu'_coe ξ]; ring_nf; rw [I_sq]; ring
  refine ⟨fun ξ ↦ (hU_rderiv ξ).differentiableAt,
    by simpa only [ofReal_re] using hPV_C.re_of_im_eq_zero (fun _ ↦ ofReal_im _),
    fun ξ ↦ ?_, fun ξ ↦ ?_⟩
  · rw [hU'_coe ξ, hHu'_coe ξ]; dsimp only [qPlus]; ring_nf; rw [I_sq]; ring
  · rw [hU'_coe ξ, hHu'_coe ξ]; dsimp only [qMinus]; ring_nf; rw [I_sq]; ring

/-- Periodicity identity `exp(i m k (2 π / k)) = 1` for `k > 0` and `m : ℤ`. -/
theorem exp_I_mul_period_eq_one {k : ℝ} (hk : 0 < k) (m : ℤ) :
    Complex.exp (I * (m : ℂ) * (k : ℂ) * ((2 * Real.pi / k : ℝ) : ℂ)) = 1 := by
  have hkC : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk.ne'
  rw [show I * (m : ℂ) * (k : ℂ) * ((2 * Real.pi / k : ℝ) : ℂ) = (m : ℂ) * (2 * (Real.pi : ℂ) * I)
    by push_cast; field_simp [hkC], Complex.exp_int_mul_two_pi_mul_I]

private theorem integral_exp_I_mul_int_ne_zero {k : ℝ} (hk : 0 < k) {m : ℤ} (hm : m ≠ 0)
    (c : ℂ) :
    ∫ x in (0 : ℝ)..(2 * Real.pi / k),
      Complex.exp (I * (m : ℂ) * (k : ℂ) * (x : ℂ) + c) = 0 := by
  let ω : ℂ := I * (m : ℂ) * (k : ℂ)
  have hω : ω ≠ 0 :=
    mul_ne_zero (mul_ne_zero I_ne_zero (Int.cast_ne_zero.mpr hm)) (ofReal_ne_zero.mpr hk.ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ ↦ Complex.exp (ω * (x : ℂ) + c) / ω)
    (fun x _ ↦ by
      have h1 : HasDerivAt (fun y : ℝ ↦ ω * (y : ℂ) + c) ω x := by
        simpa using ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
          (hasDerivAt_id x)).const_mul ω).add_const c
      convert h1.cexp.div_const ω using 1; field_simp [hω]; dsimp only [ω]; ring_nf)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    show Complex.exp (ω * ((2 * Real.pi / k : ℝ) : ℂ) + c) =
      Complex.exp (ω * ((0 : ℝ) : ℂ) + c) by
    dsimp only [ω]
    rw [Complex.exp_add, exp_I_mul_period_eq_one hk m, one_mul, ofReal_zero, mul_zero, zero_add],
    sub_self]

/-- Zero-mean identity over `[0, 2 π / k]` for
`exp(s i k (x - α) - φ) / (1 + exp(s i k (x - α) - φ))` with `k, φ > 0` and `s ∈ {1, -1}`. -/
theorem integral_exp_div_one_add_exp {k φ : ℝ} (hk : 0 < k) (hφ : 0 < φ)
    {s : ℝ} (hs : s = 1 ∨ s = -1) (α : ℝ) :
    ∫ x in (0 : ℝ)..(2 * Real.pi / k),
      Complex.exp ((s : ℂ) * I * (k : ℂ) * ((x - α : ℝ) : ℂ) - (φ : ℂ)) /
        (1 + Complex.exp ((s : ℂ) * I * (k : ℂ) * ((x - α : ℝ) : ℂ) - (φ : ℂ))) = 0 := by
  let ω : ℂ := (s : ℂ) * I * (k : ℂ)
  have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hω : ω ≠ 0 :=
    mul_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr hs_ne) I_ne_zero) (ofReal_ne_zero.mpr hk.ne')
  let w : ℝ → ℂ := fun x ↦ Complex.exp (ω * ((x - α : ℝ) : ℂ) - (φ : ℂ))
  have hw_slit : ∀ x : ℝ, 1 + w x ∈ Complex.slitPlane := fun x ↦ by
    rw [Complex.mem_slitPlane_iff]; left
    have hnorm : ‖w x‖ = Real.exp (-φ) := by
      dsimp only [w, ω]; rw [Complex.norm_exp]; congr 1; simp [mul_re, sub_re]
    have hre := neg_le_of_abs_le (Complex.abs_re_le_norm (w x)); rw [hnorm] at hre
    simp only [add_re, one_re]; linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hφ)]
  have hw_ne : ∀ x : ℝ, 1 + w x ≠ 0 := fun x ↦ Complex.slitPlane_ne_zero (hw_slit x)
  have hw_deriv : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ 1 + w y) (ω * w x) x := fun x ↦ by
    have h2 : HasDerivAt (fun y : ℝ ↦ ((y - α : ℝ) : ℂ)) 1 x := by
      rw [show (fun y : ℝ ↦ ((y - α : ℝ) : ℂ)) = fun y : ℝ ↦ (y : ℂ) - (α : ℂ) by ext y; simp]
      simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
        (hasDerivAt_id x)).sub_const (α : ℂ)
    exact (((h2.const_mul ω).sub_const (φ : ℂ)).cexp.const_add 1).congr_deriv
      (by dsimp only [w]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ ↦ Complex.log (1 + w x) / ω)
    (fun x _ ↦ by
      convert ((hw_deriv x).clog_real (hw_slit x)).div_const ω using 1
      change w x / (1 + w x) = _; field_simp [hω, hw_ne x])
    (ContinuousOn.intervalIntegrable fun x _ ↦ ContinuousAt.continuousWithinAt <| by
      have hc : Continuous w := by dsimp only [w]; fun_prop
      exact hc.continuousAt.div (continuousAt_const.add hc.continuousAt) (hw_ne x))]
  have hw_per : w (2 * Real.pi / k) = w 0 := by
    dsimp only [w, ω]
    rw [show (s : ℂ) * I * (k : ℂ) * ((2 * Real.pi / k - α : ℝ) : ℂ) - (φ : ℂ) =
        ((s : ℂ) * I * (k : ℂ) * ((0 - α : ℝ) : ℂ) - (φ : ℂ)) +
          ((s : ℂ) * I * (k : ℂ) * ((2 * Real.pi / k : ℝ) : ℂ)) by push_cast; ring,
      Complex.exp_add]
    rcases hs with rfl | rfl
    · have h1 := exp_I_mul_period_eq_one hk 1
      simp only [Int.cast_one, ofReal_one, one_mul, mul_one] at h1 ⊢; rw [h1, mul_one]
    · have h1 := exp_I_mul_period_eq_one hk (-1)
      simp only [Int.cast_neg, Int.cast_one, ofReal_neg, ofReal_one, mul_neg, one_mul,
        mul_one, neg_mul] at h1 ⊢; rw [h1, mul_one]
  rw [hw_per, sub_self]

/-- Zero-mean identity over `[0, 2 π / k]` for `wPlusC k φ (x - α) ^ (n + 1) / (1 + wPlusC ...)`. -/
theorem integral_pow_succ_wPlus_div {k φ : ℝ} (hk : 0 < k) (hφ : 0 < φ) (α : ℝ) :
    ∀ n : ℕ, ∫ x in (0 : ℝ)..(2 * Real.pi / k),
      wPlusC k φ ((x - α : ℝ) : ℂ) ^ (n + 1) / (1 + wPlusC k φ ((x - α : ℝ) : ℂ)) = 0
  | 0 => by
      simp only [zero_add, pow_one, wPlusC]
      simpa only [ofReal_one, one_mul] using integral_exp_div_one_add_exp hk hφ (Or.inl rfl) α
  | n + 1 => by
      let w : ℝ → ℂ := fun x ↦ wPlusC k φ ((x - α : ℝ) : ℂ)
      have hw_ne : ∀ x : ℝ, 1 + w x ≠ 0 := fun x ↦ one_add_wPlusC_ne_zero hk hφ (by simp)
      have hc : Continuous w := by dsimp only [w, wPlusC]; fun_prop
      have hsplit : (fun x : ℝ ↦ w x ^ (n + 2) / (1 + w x)) =
          fun x : ℝ ↦ w x ^ (n + 1) - w x ^ (n + 1) / (1 + w x) := by
        ext x; have hne := hw_ne x; field_simp [hne]; ring
      have hint2 : IntervalIntegrable (fun x : ℝ ↦ w x ^ (n + 1) / (1 + w x))
          volume 0 (2 * Real.pi / k) :=
        ContinuousOn.intervalIntegrable fun x _ ↦ ContinuousAt.continuousWithinAt
          ((hc.continuousAt.pow (n + 1)).div (continuousAt_const.add hc.continuousAt) (hw_ne x))
      change ∫ x in (0 : ℝ)..(2 * Real.pi / k), w x ^ (n + 2) / (1 + w x) = 0
      rw [hsplit, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        hint2]
      have hpow_zero : ∫ x in (0 : ℝ)..(2 * Real.pi / k), w x ^ (n + 1) = 0 := by
        rw [show (fun x : ℝ ↦ w x ^ (n + 1)) = fun x : ℝ ↦
            Complex.exp (I * (((n + 1 : ℕ) : ℤ) : ℂ) * (k : ℂ) * (x : ℂ) +
              (-((n + 1 : ℕ) : ℂ) * (I * (k : ℂ) * (α : ℂ) + (φ : ℂ)))) by
          ext x; dsimp only [w, wPlusC]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring]
        exact integral_exp_I_mul_int_ne_zero hk (by omega) _
      rw [hpow_zero, integral_pow_succ_wPlus_div hk hφ α n, sub_self]

/-! ### Explicit Zero-Minus Lax Eigenfunction and Properties (P1)–(P2) for `n ≥ 1` -/

/-- Explicit `φ⁻ ≡ 0` solution `φ⁺(x, t) = exp(i λ x + i λ² t) (1 + exp(i k ξ + φ)) /
(1 + exp(i k ξ - φ))` of the Benjamin–Ono Lax pair on the periodic wave background. -/
@[expose] noncomputable def laxZeroMinusWavePlus (k φ ξ₀ lam x t : ℝ) : ℂ :=
  Complex.exp (I * (lam : ℂ) * (x : ℂ) + I * (lam : ℂ) ^ 2 * (t : ℂ)) *
    ((1 + Complex.exp (I * (k : ℂ) * (twCoord (c0 k φ) ξ₀ x t : ℂ) + (φ : ℂ))) /
      (1 + Complex.exp (I * (k : ℂ) * (twCoord (c0 k φ) ξ₀ x t : ℂ) - (φ : ℂ))))

theorem laxZeroMinusWavePlus_def (k φ ξ₀ lam x t : ℝ) :
    laxZeroMinusWavePlus k φ ξ₀ lam x t =
      Complex.exp (I * (lam : ℂ) * (x : ℂ) + I * (lam : ℂ) ^ 2 * (t : ℂ)) *
        ((1 + Complex.exp (I * (k : ℂ) * (twCoord (c0 k φ) ξ₀ x t : ℂ) + (φ : ℂ))) /
          (1 + Complex.exp (I * (k : ℂ) * (twCoord (c0 k φ) ξ₀ x t : ℂ) - (φ : ℂ)))) := rfl

/-- Complexified spatial extension `φ⁺(z, t)` of `laxZeroMinusWavePlus` to `z ∈ ℂ`. -/
@[expose] noncomputable def laxZeroMinusWavePlusC (k φ ξ₀ lam : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (I * (lam : ℂ) * z + I * (lam : ℂ) ^ 2 * (t : ℂ)) *
    ((1 + Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t + (φ : ℂ))) /
      (1 + Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t - (φ : ℂ))))

theorem laxZeroMinusWavePlusC_def (k φ ξ₀ lam : ℝ) (z : ℂ) (t : ℝ) :
    laxZeroMinusWavePlusC k φ ξ₀ lam z t =
      Complex.exp (I * (lam : ℂ) * z + I * (lam : ℂ) ^ 2 * (t : ℂ)) *
        ((1 + Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t + (φ : ℂ))) /
          (1 + Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t - (φ : ℂ)))) := rfl

@[simp] theorem laxZeroMinusWavePlusC_ofReal (k φ ξ₀ lam x t : ℝ) :
    laxZeroMinusWavePlusC k φ ξ₀ lam (x : ℂ) t = laxZeroMinusWavePlus k φ ξ₀ lam x t := by
  simp [laxZeroMinusWavePlusC_def, laxZeroMinusWavePlus_def]

/-- For every `k, φ > 0` and `ξ₀, lam ∈ ℝ`, `(laxZeroMinusWavePlus k φ ξ₀ lam, 0)` solves the
Benjamin–Ono Lax pair `IsLaxPairSolution (periodicWave k φ ξ₀) lam`. -/
theorem laxZeroMinus_isLaxPairSolution {k φ : ℝ} (hk : 0 < k) (hφ : 0 < φ) (ξ₀ lam : ℝ) :
    IsLaxPairSolution (periodicWave k φ ξ₀) lam
      (laxZeroMinusWavePlus k φ ξ₀ lam) (fun _ _ ↦ 0) := by
  let U : ℝ → ℝ := fun ξ ↦ periodicWave k φ 0 ξ 0
  let Ω : ℝ := -(lam * c0 k φ + lam ^ 2)
  let γ : ℂ := Complex.exp (2 * (φ : ℂ))
  let rC : ℂ → ℂ := fun z ↦ 1 + (γ - 1) * wPlusC k φ z / (1 + wPlusC k φ z)
  let r1C : ℂ → ℂ := fun z ↦ I * (k : ℂ) * (γ - 1) * wPlusC k φ z / (1 + wPlusC k φ z) ^ 2
  let r2C : ℂ → ℂ := fun z ↦
    -((k : ℂ) ^ 2) * (γ - 1) * wPlusC k φ z * (1 - wPlusC k φ z) / (1 + wPlusC k φ z) ^ 3
  have hr_eq : ∀ z : ℂ, 0 ≤ z.im → rC z = (1 + wMinusC k φ z) / (1 + wPlusC k φ z) := fun z hz ↦ by
    dsimp only [rC, γ]; rw [wMinusC_eq_exp_mul]
    field_simp [one_add_wPlusC_ne_zero hk hφ hz]; ring
  have hr_deriv : ∀ z : ℂ, 0 ≤ z.im → HasDerivAt rC (r1C z) z := fun z hz ↦
    hasDerivAt_mobius_exp1 (hasDerivAt_wPlusC_z k φ z) (one_add_wPlusC_ne_zero hk hφ hz)
  have hr1_deriv : ∀ z : ℂ, 0 ≤ z.im → HasDerivAt r1C (r2C z) z := fun z hz ↦
    hasDerivAt_mobius_exp2 (hasDerivAt_wPlusC_z k φ z) (one_add_wPlusC_ne_zero hk hφ hz)
  let E_ξ : ℂ → ℂ := fun z ↦ Complex.exp (I * (lam : ℂ) * (z + (ξ₀ : ℂ)))
  let mP : ℝ → ℂ := fun ξ ↦ E_ξ ξ * rC ξ
  have hE_deriv : ∀ z : ℂ, HasDerivAt E_ξ (I * (lam : ℂ) * E_ξ z) z := fun z ↦ by
    have h1 : HasDerivAt (fun w : ℂ ↦ I * (lam : ℂ) * (w + (ξ₀ : ℂ))) (I * (lam : ℂ)) z := by
      simpa using ((hasDerivAt_id z).add_const (ξ₀ : ℂ)).const_mul (I * (lam : ℂ))
    simpa [E_ξ, mul_comm, mul_left_comm, mul_assoc] using h1.cexp
  have hmP_d1 : ∀ ξ : ℝ, HasDerivAt mP (E_ξ ξ * (I * (lam : ℂ) * rC ξ + r1C ξ)) ξ := fun ξ ↦ by
    convert ((hE_deriv ξ).mul (hr_deriv ξ (by simp))).comp_ofReal using 1; ring
  have hmP_d2 : ∀ ξ : ℝ, HasDerivAt (deriv mP)
      (E_ξ ξ * (-((lam : ℂ) ^ 2) * rC ξ + 2 * I * (lam : ℂ) * r1C ξ + r2C ξ)) ξ := fun ξ ↦ by
    rw [funext fun y ↦ (hmP_d1 y).deriv]
    have h_in := ((hr_deriv ξ (by simp)).const_mul (I * (lam : ℂ))).add (hr1_deriv ξ (by simp))
    convert ((hE_deriv ξ).mul h_in).comp_ofReal using 1
    dsimp only [Pi.add_apply]; ring_nf; rw [I_sq]; ring
  obtain ⟨hU_diff, hU_PV, hU_plus, _⟩ := periodicProfile_deriv_and_hilbert hk hφ
  obtain ⟨_, hc0_plus⟩ := c0_exp_two_phi_identities (k := k) hφ
  have hODE : IsLaxTravelingODE U (c0 k φ) lam Ω mP (fun _ ↦ 0) := by
    rw [isLaxTravelingODE_def]
    refine ⟨hU_diff, fun ξ ↦ (hmP_d1 ξ).differentiableAt, differentiable_const 0,
      fun ξ ↦ (hmP_d2 ξ).differentiableAt, by rw [deriv_const']; exact differentiable_const 0,
      periodicProfileHu' k φ, hU_PV, fun ξ ↦ ?_, fun ξ ↦ ?_, fun _ ↦ by simp [deriv_const']⟩
    · rw [(hmP_d1 ξ).deriv]; dsimp only [U, mP, r1C]
      rw [hr_eq ξ (by simp), periodicProfile_complex_eq hk hφ ξ, wMinusC_eq_exp_mul]
      dsimp only [γ]
      have hne1 := one_add_wPlusC_ne_zero (k := k) hk hφ (z := (ξ : ℂ)) (by simp)
      have hne2 : 1 + Complex.exp (2 * (φ : ℂ)) * wPlusC k φ ξ ≠ 0 := by
        rw [← wMinusC_eq_exp_mul]
        exact one_add_wMinusC_ne_zero (k := k) hk hφ (z := (ξ : ℂ)) (by simp)
      field_simp [hne1, hne2]; ring_nf; rw [I_sq]; ring
    · rw [(hmP_d2 ξ).deriv, (hmP_d1 ξ).deriv, hU_plus ξ]
      let e0 := E_ξ ξ; let w0 := wPlusC k φ ξ
      have hr_γ : rC ξ = (1 + γ * w0) / (1 + w0) := by
        rw [hr_eq ξ (by simp), wMinusC_eq_exp_mul]
      have hc0_id : (c0 k φ : ℂ) * (γ - 1) = (k : ℂ) * (γ + 1) := by
        dsimp only [γ]; push_cast at hc0_plus; linear_combination hc0_plus
      have hne : 1 + w0 ≠ 0 := one_add_wPlusC_ne_zero (k := k) hk hφ (z := (ξ : ℂ)) (by simp)
      change -(e0 * (-((lam : ℂ) ^ 2) * rC ξ + 2 * I * (lam : ℂ) * r1C ξ + r2C ξ)) +
          I * ((c0 k φ + 2 * lam : ℝ) : ℂ) * (e0 * (I * (lam : ℂ) * rC ξ + r1C ξ)) +
          (2 * (k : ℂ) ^ 2 * w0 / (1 + w0) ^ 2) * (e0 * rC ξ) =
        (Ω : ℂ) * (e0 * rC ξ)
      rw [hr_γ]; dsimp only [r1C, r2C, Ω]; push_cast
      change -(e0 * (-((lam : ℂ) ^ 2) * ((1 + γ * w0) / (1 + w0)) +
            2 * I * (lam : ℂ) * (I * (k : ℂ) * (γ - 1) * w0 / (1 + w0) ^ 2) +
            (-((k : ℂ) ^ 2) * (γ - 1) * w0 * (1 - w0) / (1 + w0) ^ 3))) +
          I * ((c0 k φ : ℂ) + 2 * (lam : ℂ)) *
            (e0 * (I * (lam : ℂ) * ((1 + γ * w0) / (1 + w0)) +
              I * (k : ℂ) * (γ - 1) * w0 / (1 + w0) ^ 2)) +
          (2 * (k : ℂ) ^ 2 * w0 / (1 + w0) ^ 2) * (e0 * ((1 + γ * w0) / (1 + w0))) =
        -((lam : ℂ) * (c0 k φ : ℂ) + (lam : ℂ) ^ 2) * (e0 * ((1 + γ * w0) / (1 + w0)))
      field_simp [hne]; ring_nf; rw [I_sq]
      linear_combination -e0 * w0 * (1 + w0) * (k : ℂ) * hc0_id
  have hu_eq : ∀ x t : ℝ, periodicWave k φ ξ₀ x t = U (twCoord (c0 k φ) ξ₀ x t) := fun x t ↦ by
    dsimp only [U]; rw [periodicWave_def, periodicWave_def, twCoord_def (c0 k φ) 0 _ 0]; simp
  convert isLaxPairSolution_of_travelingODE hu_eq hODE using 1
  · ext x t; rw [laxZeroMinusWavePlus_def]; dsimp only [mP]; rw [hr_eq _ (by simp)]
    dsimp only [E_ξ, Ω, wMinusC, wPlusC]
    have hexp : Complex.exp (I * (lam : ℂ) * ((twCoord (c0 k φ) ξ₀ x t : ℂ) + (ξ₀ : ℂ))) *
        Complex.exp (-I * ((-(lam * c0 k φ + lam ^ 2) : ℝ) : ℂ) * (t : ℂ)) =
        Complex.exp (I * (lam : ℂ) * (x : ℂ) + I * (lam : ℂ) ^ 2 * (t : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; rw [twCoord_def]; push_cast; ring
    linear_combination
      ((1 + cexp (I * ↑k * ↑(twCoord (c0 k φ) ξ₀ x t) + ↑φ)) /
        (1 + cexp (I * ↑k * ↑(twCoord (c0 k φ) ξ₀ x t) - ↑φ))) * hexp.symm
  · ext x t; simp

/-- Upper-half-plane complex differentiability of `laxZeroMinusWavePlusC` for every `z ∈ ℂ`
with `0 ≤ z.im` (`ℂ⁺`-analyticity). -/
theorem differentiableAt_laxZeroMinusWavePlusC {k φ : ℝ} (hk : 0 < k) (hφ : 0 < φ)
    (ξ₀ lam : ℝ) {z : ℂ} (hz : 0 ≤ z.im) (t : ℝ) :
    DifferentiableAt ℂ (fun w ↦ laxZeroMinusWavePlusC k φ ξ₀ lam w t) z := by
  rw [show (fun w ↦ laxZeroMinusWavePlusC k φ ξ₀ lam w t) =
      fun w ↦ Complex.exp (I * (lam : ℂ) * w + I * (lam : ℂ) ^ 2 * (t : ℂ)) *
        ((1 + Complex.exp (I * (k : ℂ) * (w - (c0 k φ : ℂ) * (t : ℂ) - (ξ₀ : ℂ)) + (φ : ℂ))) /
          (1 + Complex.exp (I * (k : ℂ) * (w - (c0 k φ : ℂ) * (t : ℂ) - (ξ₀ : ℂ)) - (φ : ℂ))))
    from funext fun w ↦ by rw [laxZeroMinusWavePlusC_def, twCoordC_def]]
  have hne : 1 + Complex.exp (I * (k : ℂ) * (z - (c0 k φ : ℂ) * (t : ℂ) - (ξ₀ : ℂ)) - (φ : ℂ)) ≠
      0 := by
    simpa only [periodicF'C_def, twCoordC_def] using
      periodicF'C_ne_zero_of_im_ge (ξ₀ := ξ₀) hk hφ hz t
  exact (by fun_prop : DifferentiableAt ℂ _ z).mul
    ((by fun_prop : DifferentiableAt ℂ _ z).div (by fun_prop) hne)

/-- `laxZeroMinusWavePlusC k φ ξ₀ lam · t` is uniformly bounded on the closed upper half-plane
`{z ∈ ℂ | 0 ≤ z.im}` if and only if `0 ≤ lam`. -/
theorem laxZeroMinusWavePlusC_bddAbove_upperHalfPlane_iff {k φ : ℝ} (hk : 0 < k) (hφ : 0 < φ)
    (ξ₀ lam t : ℝ) :
    (∃ M : ℝ, ∀ z : ℂ, 0 ≤ z.im → ‖laxZeroMinusWavePlusC k φ ξ₀ lam z t‖ ≤ M) ↔ 0 ≤ lam := by
  have hexp_lt : Real.exp (-φ) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hφ)
  have h1sub_pos : 0 < 1 - Real.exp (-φ) := sub_pos.mpr hexp_lt
  constructor
  · rintro ⟨M, hM⟩; by_contra hlt; push Not at hlt
    let y : ℝ := max (max 0 ((φ + Real.log 2) / k)) ((Real.log (max 1 (4 * M + 1))) / (-lam))
    have hy0 : 0 ≤ y := le_trans (le_max_left _ _) (le_max_left _ _)
    let z : ℂ := (y : ℂ) * I
    have hbound := hM z (by simp [z, hy0])
    rw [laxZeroMinusWavePlusC_def, norm_mul, norm_div] at hbound
    have h_lam_eq : ‖Complex.exp (I * (lam : ℂ) * z + I * (lam : ℂ) ^ 2 * (t : ℂ))‖ =
        Real.exp (-lam * y) := by rw [Complex.norm_exp]; congr 1; simp [z, mul_re, sq]
    have h_wm : ‖Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t + (φ : ℂ))‖ ≤ 1 / 2 := by
      rw [Complex.norm_exp, show (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t + (φ : ℂ)).re = φ - k * y
        by simp [z, twCoordC_def, mul_re, sub_re]; ring]
      have hky : φ + Real.log 2 ≤ k * y := by
        have h1 : (φ + Real.log 2) / k ≤ y := le_trans (le_max_right _ _) (le_max_left _ _)
        rwa [div_le_iff₀ hk, mul_comm] at h1
      calc Real.exp (φ - k * y) ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by linarith)
        _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    have hnum_ge : 1 / 2 ≤
        ‖1 + Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t + (φ : ℂ))‖ := by
      have htri := norm_sub_norm_le (1 : ℂ)
        (-Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t + (φ : ℂ)))
      rw [norm_one, norm_neg, sub_neg_eq_add] at htri; linarith
    have hden_le :
        ‖1 + Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t - (φ : ℂ))‖ ≤ 2 := by
      calc ‖1 + Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t - (φ : ℂ))‖
          ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t - (φ : ℂ))‖ :=
            norm_add_le _ _
        _ = 1 + Real.exp (-(φ + k * y)) := by
            rw [norm_one, Complex.norm_exp]; congr 2; simp [z, twCoordC_def, mul_re, sub_re]; ring
        _ ≤ 2 := by linarith [Real.exp_le_one_iff.mpr (show -(φ + k * y) ≤ 0 by nlinarith)]
    have hden_pos : 0 <
        ‖1 + Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t - (φ : ℂ))‖ :=
      norm_pos_iff.mpr (by
        simpa only [periodicF'C_def] using
          periodicF'C_ne_zero_of_im_ge (ξ₀ := ξ₀) hk hφ (z := z) (by simp [z, hy0]) t)
    have hquot_ge : 1 / 4 ≤
        ‖1 + Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t + (φ : ℂ))‖ /
          ‖1 + Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t - (φ : ℂ))‖ :=
      (by norm_num : (1 / 4 : ℝ) = (1 / 2) / 2).trans_le
        (div_le_div₀ (by positivity) hnum_ge hden_pos hden_le)
    have hexp_ge : 4 * M + 1 ≤ Real.exp (-lam * y) := by
      have h1 : Real.log (max 1 (4 * M + 1)) / (-lam) ≤ y := le_max_right _ _
      rw [div_le_iff₀ (neg_pos.mpr hlt)] at h1
      refine le_trans (le_max_right 1 (4 * M + 1)) ?_
      rw [← Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
      exact Real.exp_le_exp.mpr (by linarith)
    rw [h_lam_eq] at hbound
    linarith [mul_le_mul hexp_ge hquot_ge (by positivity) (Real.exp_pos _).le]
  · intro hlam; refine ⟨(1 + Real.exp φ) / (1 - Real.exp (-φ)), fun z hz ↦ ?_⟩
    rw [laxZeroMinusWavePlusC_def, norm_mul, norm_div]
    have hexp_le : ‖Complex.exp (I * (lam : ℂ) * z + I * (lam : ℂ) ^ 2 * (t : ℂ))‖ ≤ 1 := by
      rw [Complex.norm_exp, Real.exp_le_one_iff,
        show (I * (lam : ℂ) * z + I * (lam : ℂ) ^ 2 * (t : ℂ)).re = -lam * z.im by
          simp [mul_re, sq]]; nlinarith
    have hnum_le :
        ‖1 + Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t + (φ : ℂ))‖ ≤
          1 + Real.exp φ := by
      calc ‖1 + Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t + (φ : ℂ))‖
          ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t + (φ : ℂ))‖ :=
            norm_add_le _ _
        _ = 1 + Real.exp (φ - k * z.im) := by
            rw [norm_one, Complex.norm_exp]; congr 2; simp [twCoordC_def, mul_re, sub_re]; ring
        _ ≤ 1 + Real.exp φ := by gcongr; nlinarith
    have hden_ge : 1 - Real.exp (-φ) ≤
        ‖1 + Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t - (φ : ℂ))‖ := by
      simpa only [wPlusC] using one_sub_exp_neg_le_norm_one_add_wPlusC hk φ
        (show 0 ≤ (twCoordC (c0 k φ) ξ₀ z t).im by simp [hz])
    simpa only [one_mul] using mul_le_mul hexp_le
      (div_le_div₀ (by positivity) hnum_le h1sub_pos hden_ge) (by positivity) zero_le_one

private theorem laxZeroMinusWavePlus_shift_period {k φ : ℝ} (hk : 0 < k)
    (ξ₀ lam x t : ℝ) :
    laxZeroMinusWavePlus k φ ξ₀ lam (x + 2 * Real.pi / k) t =
      Complex.exp (I * (lam : ℂ) * ((2 * Real.pi / k : ℝ) : ℂ)) *
        laxZeroMinusWavePlus k φ ξ₀ lam x t := by
  have hexp_per : ∀ (s : ℂ),
      Complex.exp (I * (k : ℂ) * (twCoord (c0 k φ) ξ₀ (x + 2 * Real.pi / k) t : ℂ) + s) =
        Complex.exp (I * (k : ℂ) * (twCoord (c0 k φ) ξ₀ x t : ℂ) + s) := fun s ↦ by
    rw [show I * (k : ℂ) * (twCoord (c0 k φ) ξ₀ (x + 2 * Real.pi / k) t : ℂ) + s =
        (I * (k : ℂ) * (twCoord (c0 k φ) ξ₀ x t : ℂ) + s) +
          I * (1 : ℤ) * (k : ℂ) * ((2 * Real.pi / k : ℝ) : ℂ) by
      rw [twCoord_def, twCoord_def]; push_cast; ring,
      Complex.exp_add, exp_I_mul_period_eq_one hk 1, mul_one]
  rw [laxZeroMinusWavePlus_def, hexp_per (φ : ℂ), sub_eq_add_neg, hexp_per (-(φ : ℂ)),
    ← sub_eq_add_neg, laxZeroMinusWavePlus_def,
    show Complex.exp (I * (lam : ℂ) * ((x + 2 * Real.pi / k : ℝ) : ℂ) +
        I * (lam : ℂ) ^ 2 * (t : ℂ)) =
      Complex.exp (I * (lam : ℂ) * ((2 * Real.pi / k : ℝ) : ℂ)) *
        Complex.exp (I * (lam : ℂ) * (x : ℂ) + I * (lam : ℂ) ^ 2 * (t : ℂ)) by
    rw [← Complex.exp_add]; congr 1; push_cast; ring, mul_assoc]

private theorem laxZeroMinusWavePlus_ne_zero {k φ : ℝ} (hk : 0 < k) (hφ : 0 < φ)
    (ξ₀ lam x t : ℝ) :
    laxZeroMinusWavePlus k φ ξ₀ lam x t ≠ 0 := by
  rw [laxZeroMinusWavePlus_def]
  refine mul_ne_zero (Complex.exp_ne_zero _) (div_ne_zero ?_ ?_)
  · simpa only [periodicF_def, periodicFC_def, twCoordC_ofReal] using
      periodicF_ne_zero (ξ₀ := ξ₀) hk hφ x t
  · simpa only [periodicF'_def, periodicF'C_def, twCoordC_ofReal] using
      periodicF'_ne_zero (ξ₀ := ξ₀) hk hφ x t

/-- **Property (P1) for `n ≥ 1`**:
For `k, φ > 0` and `lam ≥ 0` (the upper-half-plane boundedness range), `laxZeroMinusWavePlus`
is spatially `(2 π / k)`-periodic (with `φ⁻ ≡ 0` automatically having zero mean) if and only if
`∃ m : ℕ, lam = m * k` (equivalently `∃ n ≥ 1, lam = laxEigenvalueSeq k φ n`). -/
theorem laxZeroMinusWavePlus_periodic_iff {k φ : ℝ} (hk : 0 < k) (hφ : 0 < φ)
    {lam : ℝ} (hlam : 0 ≤ lam) (ξ₀ t : ℝ) :
    (∀ x : ℝ, laxZeroMinusWavePlus k φ ξ₀ lam (x + 2 * Real.pi / k) t =
      laxZeroMinusWavePlus k φ ξ₀ lam x t) ↔
      ∃ m : ℕ, lam = (m : ℝ) * k := by
  constructor
  · intro hper
    have h0 := hper 0; rw [laxZeroMinusWavePlus_shift_period hk] at h0
    have hexp1 : Complex.exp (I * (lam : ℂ) * ((2 * Real.pi / k : ℝ) : ℂ)) = 1 :=
      mul_right_cancel₀ (laxZeroMinusWavePlus_ne_zero hk hφ ξ₀ lam 0 t)
        (h0.trans (one_mul _).symm)
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp1
    have hlamC : (lam : ℂ) = (m : ℂ) * (k : ℂ) := by
      have h2piI : (2 * (Real.pi : ℂ) * I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
      have hkC : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk.ne'
      apply mul_right_cancel₀ h2piI
      calc (lam : ℂ) * (2 * (Real.pi : ℂ) * I)
          = (k : ℂ) * (I * (lam : ℂ) * ((2 * Real.pi / k : ℝ) : ℂ)) := by
              push_cast; field_simp [hkC]
        _ = (m : ℂ) * (k : ℂ) * (2 * (Real.pi : ℂ) * I) := by rw [hm]; ring
    have hlam_eq : lam = (m : ℝ) * k := by exact_mod_cast hlamC
    have hm_nonneg : 0 ≤ m := by exact_mod_cast (show 0 ≤ (m : ℝ) by nlinarith [hlam, hlam_eq])
    refine ⟨m.toNat, ?_⟩
    rw [hlam_eq, show ((m.toNat : ℕ) : ℝ) = (m : ℝ) by exact_mod_cast Int.toNat_of_nonneg hm_nonneg]
  · rintro ⟨m, rfl⟩ x
    rw [laxZeroMinusWavePlus_shift_period hk,
      show I * (((m : ℝ) * k : ℝ) : ℂ) * ((2 * Real.pi / k : ℝ) : ℂ) =
        I * ((m : ℤ) : ℂ) * (k : ℂ) * ((2 * Real.pi / k : ℝ) : ℂ) by push_cast; ring,
      exp_I_mul_period_eq_one hk (m : ℤ), one_mul]

/-- **Property (P2) for `n ≥ 1`**:
For `k, φ > 0` and `lam ≥ 0`, `laxZeroMinusWavePlus` is spatially `(2 π / k)`-periodic AND has
zero mean over `[0, 2 π / k]` if and only if `∃ m : ℕ, 1 ≤ m ∧ lam = m * k` (equivalently
`∃ n ≥ 1, lam = laxGapRightSeq k φ n`). -/
theorem laxZeroMinusWavePlus_periodic_integral_eq_zero_iff {k φ : ℝ} (hk : 0 < k) (hφ : 0 < φ)
    {lam : ℝ} (hlam : 0 ≤ lam) (ξ₀ t : ℝ) :
    ((∀ x : ℝ, laxZeroMinusWavePlus k φ ξ₀ lam (x + 2 * Real.pi / k) t =
        laxZeroMinusWavePlus k φ ξ₀ lam x t) ∧
      ∫ x in (0 : ℝ)..(2 * Real.pi / k), laxZeroMinusWavePlus k φ ξ₀ lam x t = 0) ↔
      ∃ m : ℕ, 1 ≤ m ∧ lam = (m : ℝ) * k := by
  let α : ℝ := c0 k φ * t + ξ₀
  have hc : Continuous (fun y : ℝ ↦ wPlusC k φ ((y - α : ℝ) : ℂ)) := by
    dsimp only [wPlusC]; fun_prop
  have hint_n : ∀ m : ℕ, IntervalIntegrable (fun x : ℝ ↦
      wPlusC k φ ((x - α : ℝ) : ℂ) ^ m / (1 + wPlusC k φ ((x - α : ℝ) : ℂ))) volume 0
      (2 * Real.pi / k) := fun m ↦
    ContinuousOn.intervalIntegrable fun x _ ↦ ContinuousAt.continuousWithinAt
      ((hc.continuousAt.pow m).div (continuousAt_const.add hc.continuousAt)
        (one_add_wPlusC_ne_zero hk hφ (by simp)))
  have hint_zero : ∫ x in (0 : ℝ)..(2 * Real.pi / k), laxZeroMinusWavePlus k φ ξ₀ 0 x t =
      ((2 * Real.pi / k : ℝ) : ℂ) := by
    have hrew : (fun x : ℝ ↦ laxZeroMinusWavePlus k φ ξ₀ 0 x t) =
        fun x : ℝ ↦ 1 + (Complex.exp (2 * (φ : ℂ)) - 1) *
          (wPlusC k φ ((x - α : ℝ) : ℂ) ^ 1 / (1 + wPlusC k φ ((x - α : ℝ) : ℂ))) := by
      ext x; rw [laxZeroMinusWavePlus_def]
      simp only [ofReal_zero, mul_zero, zero_mul, zero_pow two_ne_zero, add_zero,
        Complex.exp_zero, one_mul, pow_one,
        show (twCoord (c0 k φ) ξ₀ x t : ℂ) = ((x - α : ℝ) : ℂ) by
          dsimp only [α]; rw [twCoord_def]; push_cast; ring]
      change (1 + wMinusC k φ ((x - α : ℝ) : ℂ)) / (1 + wPlusC k φ ((x - α : ℝ) : ℂ)) = _
      have hne := one_add_wPlusC_ne_zero (k := k) hk hφ (z := ((x - α : ℝ) : ℂ)) (by simp)
      rw [wMinusC_eq_exp_mul]; field_simp [hne]; ring
    rw [hrew, intervalIntegral.integral_add intervalIntegrable_const ((hint_n 1).const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
    have h0 := integral_pow_succ_wPlus_div hk hφ α 0; simp only [zero_add] at h0
    rw [h0, mul_zero, add_zero, sub_zero, Complex.real_smul, mul_one]
  have hint_succ : ∀ n : ℕ,
      ∫ x in (0 : ℝ)..(2 * Real.pi / k),
        laxZeroMinusWavePlus k φ ξ₀ (((n + 1 : ℕ) : ℝ) * k) x t = 0 := fun n ↦ by
    let C₀ : ℂ := Complex.exp (I * ((((n + 1 : ℕ) : ℝ) * k : ℝ) : ℂ) ^ 2 * (t : ℂ) +
      ((n + 1 : ℕ) : ℂ) * (I * (k : ℂ) * (α : ℂ) + (φ : ℂ)))
    have hrew : (fun x : ℝ ↦ laxZeroMinusWavePlus k φ ξ₀ (((n + 1 : ℕ) : ℝ) * k) x t) =
        fun x : ℝ ↦ C₀ *
          (wPlusC k φ ((x - α : ℝ) : ℂ) ^ (n + 1) / (1 + wPlusC k φ ((x - α : ℝ) : ℂ)) +
            Complex.exp (2 * (φ : ℂ)) *
              (wPlusC k φ ((x - α : ℝ) : ℂ) ^ (n + 2) / (1 + wPlusC k φ ((x - α : ℝ) : ℂ)))) := by
      ext x; rw [laxZeroMinusWavePlus_def,
        show (twCoord (c0 k φ) ξ₀ x t : ℂ) = ((x - α : ℝ) : ℂ) by
          dsimp only [α]; rw [twCoord_def]; push_cast; ring]
      change Complex.exp _ *
          ((1 + wMinusC k φ ((x - α : ℝ) : ℂ)) / (1 + wPlusC k φ ((x - α : ℝ) : ℂ))) = _
      rw [wMinusC_eq_exp_mul,
        show Complex.exp (I * ((((n + 1 : ℕ) : ℝ) * k : ℝ) : ℂ) * (x : ℂ) +
            I * ((((n + 1 : ℕ) : ℝ) * k : ℝ) : ℂ) ^ 2 * (t : ℂ)) =
          C₀ * wPlusC k φ ((x - α : ℝ) : ℂ) ^ (n + 1) by
          dsimp only [C₀, wPlusC]; rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1
          push_cast; ring]
      ring
    rw [hrew, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hint_n (n + 1)) ((hint_n (n + 2)).const_mul _),
      intervalIntegral.integral_const_mul, integral_pow_succ_wPlus_div hk hφ α n,
      integral_pow_succ_wPlus_div hk hφ α (n + 1)]; simp
  constructor
  · rintro ⟨hper, hint⟩
    obtain ⟨m, rfl⟩ := (laxZeroMinusWavePlus_periodic_iff hk hφ hlam ξ₀ t).mp hper
    rcases m with _ | n
    · simp only [Nat.cast_zero, zero_mul] at hint; rw [hint_zero] at hint
      exact absurd (ofReal_eq_zero.mp hint) (div_pos (by positivity) hk).ne'
    · exact ⟨n + 1, Nat.succ_le_succ (Nat.zero_le n), rfl⟩
  · rintro ⟨m, hm, rfl⟩; obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
    exact ⟨(laxZeroMinusWavePlus_periodic_iff hk hφ hlam ξ₀ t).mpr ⟨n + 1, rfl⟩, hint_succ n⟩

/-! ### Non-Vacuity of Lax Compatibility and Wavenumber Statement-Discrepancy Counterexamples -/

/-- Joint non-vacuity check for `isBOSolution_of_laxPairSolution_zero_minus`:
for every `k, φ > 0` and `ξ₀ ∈ ℝ`, the traveling periodic wave `periodicWave k φ ξ₀` and its
zero-minus Lax wavefunction `laxZeroMinusWavePlus k φ ξ₀ 0` jointly satisfy all hypotheses of
`isBOSolution_of_laxPairSolution_zero_minus`, recovering `IsBOSolution (periodicWave k φ ξ₀)`. -/
theorem periodicWave_isBOSolution_via_laxCompatibility {k φ ξ₀ : ℝ} (hk : 0 < k) (hφ : 0 < φ) :
    IsBOSolution (periodicWave k φ ξ₀) := by
  let U : ℝ → ℝ := fun ξ ↦ periodicWave k φ 0 ξ 0
  let γ : ℂ := Complex.exp (2 * (φ : ℂ))
  let rC : ℂ → ℂ := fun z ↦ 1 + (γ - 1) * wPlusC k φ z / (1 + wPlusC k φ z)
  let r1C : ℂ → ℂ := fun z ↦ I * (k : ℂ) * (γ - 1) * wPlusC k φ z / (1 + wPlusC k φ z) ^ 2
  let r2C : ℂ → ℂ := fun z ↦
    -((k : ℂ) ^ 2) * (γ - 1) * wPlusC k φ z * (1 - wPlusC k φ z) / (1 + wPlusC k φ z) ^ 3
  have hr_eq : ∀ x t : ℝ, laxZeroMinusWavePlus k φ ξ₀ 0 x t =
      rC (twCoord (c0 k φ) ξ₀ x t) := fun x t ↦ by
    rw [laxZeroMinusWavePlus_def]
    simp only [ofReal_zero, mul_zero, zero_mul, zero_pow two_ne_zero, add_zero,
      Complex.exp_zero, one_mul]
    dsimp only [rC, γ]; change (1 + wMinusC k φ _) / (1 + wPlusC k φ _) = _
    rw [wMinusC_eq_exp_mul]
    field_simp [one_add_wPlusC_ne_zero hk hφ (z := (twCoord (c0 k φ) ξ₀ x t : ℂ)) (by simp)]; ring
  have hr_d1 : ∀ ξ : ℝ, HasDerivAt (fun y : ℝ ↦ rC y) (r1C ξ) ξ := fun ξ ↦
    (hasDerivAt_mobius_exp1 (c := 1) (d := γ - 1) (hasDerivAt_wPlusC_z k φ ξ)
      (one_add_wPlusC_ne_zero hk hφ (by simp))).comp_ofReal
  have hr1_d : ∀ ξ : ℝ, HasDerivAt (fun y : ℝ ↦ r1C y) (r2C ξ) ξ := fun ξ ↦
    (hasDerivAt_mobius_exp2 (d := γ - 1) (hasDerivAt_wPlusC_z k φ ξ)
      (one_add_wPlusC_ne_zero hk hφ (by simp))).comp_ofReal
  have hr_dx : ∀ x t : ℝ, HasDerivAt (fun y ↦ laxZeroMinusWavePlus k φ ξ₀ 0 y t)
      (r1C (twCoord (c0 k φ) ξ₀ x t)) x := fun x t ↦ by
    rw [funext fun y ↦ hr_eq y t]
    simpa only [Function.comp_def, one_smul] using
      (hr_d1 _).scomp x (hasDerivAt_twCoord_x (c0 k φ) ξ₀ x t)
  have hr_dt : ∀ x t : ℝ, HasDerivAt (fun τ ↦ laxZeroMinusWavePlus k φ ξ₀ 0 x τ)
      (-(c0 k φ : ℂ) * r1C (twCoord (c0 k φ) ξ₀ x t)) t := fun x t ↦ by
    rw [funext fun τ ↦ hr_eq x τ]
    exact ((hr_d1 _).scomp t (hasDerivAt_twCoord_t (c0 k φ) ξ₀ x t)).congr_deriv
      (by rw [Complex.real_smul, Complex.ofReal_neg, neg_mul])
  have hr_xt : ∀ x t : ℝ, HasDerivAt (fun τ ↦ deriv (fun y ↦ laxZeroMinusWavePlus k φ ξ₀ 0 y τ) x)
      (-(c0 k φ : ℂ) * r2C (twCoord (c0 k φ) ξ₀ x t)) t := fun x t ↦ by
    rw [funext fun τ ↦ (hr_dx x τ).deriv]
    exact ((hr1_d _).scomp t (hasDerivAt_twCoord_t (c0 k φ) ξ₀ x t)).congr_deriv
      (by rw [Complex.real_smul, Complex.ofReal_neg, neg_mul])
  have hr_tx : ∀ x t : ℝ, HasDerivAt (fun y ↦ deriv (fun τ ↦ laxZeroMinusWavePlus k φ ξ₀ 0 y τ) t)
      (-(c0 k φ : ℂ) * r2C (twCoord (c0 k φ) ξ₀ x t)) x := fun x t ↦ by
    rw [funext fun y ↦ (hr_dt y t).deriv]
    simpa only [Function.comp_def, one_smul] using
      ((hr1_d _).scomp x (hasDerivAt_twCoord_x (c0 k φ) ξ₀ x t)).const_mul (-(c0 k φ : ℂ))
  obtain ⟨hu_dt, hu_dx, hu_dxx, Huxx, hPV_uxx, hPDE⟩ :=
    (isBOSolution_def _).mp (periodicWave_isBOSolution (ξ₀ := ξ₀) hk hφ)
  obtain ⟨hU_diff, hPV_U', _, _⟩ := periodicProfile_deriv_and_hilbert hk hφ
  have hu_eq : ∀ x t : ℝ, periodicWave k φ ξ₀ x t = U (twCoord (c0 k φ) ξ₀ x t) := fun x t ↦ by
    dsimp only [U]; rw [periodicWave_def, periodicWave_def, twCoord_def (c0 k φ) 0 _ 0]; simp
  have hux_eq : ∀ t : ℝ, (fun y ↦ deriv (fun z ↦ periodicWave k φ ξ₀ z t) y) =
      fun y ↦ deriv U (y - (c0 k φ * t + ξ₀)) := fun t ↦ funext fun y ↦ by
    have hd : HasDerivAt (fun z ↦ periodicWave k φ ξ₀ z t)
        (deriv U (twCoord (c0 k φ) ξ₀ y t)) y := by
      rw [funext fun z ↦ hu_eq z t]
      simpa only [Function.comp_def, one_smul] using
        (hU_diff _).hasDerivAt.scomp y (hasDerivAt_twCoord_x (c0 k φ) ξ₀ y t)
    rw [hd.deriv, twCoord_def]; ring_nf
  have hhilb_eq : ∀ t : ℝ, hilbertPV (fun y ↦ deriv (fun z ↦ periodicWave k φ ξ₀ z t) y) =
      fun x ↦ periodicProfileHu' k φ (twCoord (c0 k φ) ξ₀ x t) := fun t ↦ by
    rw [hux_eq t, (hPV_U'.shift (c0 k φ * t + ξ₀)).hilbertPV_eq_fun]
    ext x; rw [twCoord_def]; ring_nf
  have hHu'_deriv : ∀ ξ : ℝ, HasDerivAt (periodicProfileHu' k φ)
      ((c0 k φ - 2 * U ξ) * deriv U ξ) ξ := fun ξ ↦ by
    have hP := ((hasDerivAt_mobius_exp2 (d := 1) (hasDerivAt_wPlusC_z k φ ξ)
      (one_add_wPlusC_ne_zero hk hφ (by simp))).comp_ofReal).const_mul (-I)
    have hM := ((hasDerivAt_mobius_exp2 (d := 1) (hasDerivAt_wMinusC_z k φ ξ)
      (one_add_wMinusC_ne_zero hk hφ (by simp))).comp_ofReal).const_mul (-I)
    have hHuC : HasDerivAt (fun y : ℝ ↦ (k : ℂ) ^ 2 *
          (wMinusC k φ y / (1 + wMinusC k φ y) ^ 2 + wPlusC k φ y / (1 + wPlusC k φ y) ^ 2))
        (I * (k : ℂ) ^ 3 * (wMinusC k φ ξ * (1 - wMinusC k φ ξ) / (1 + wMinusC k φ ξ) ^ 3 +
          wPlusC k φ ξ * (1 - wPlusC k φ ξ) / (1 + wPlusC k φ ξ) ^ 3)) ξ := by
      rw [show (fun y : ℝ ↦ (k : ℂ) ^ 2 *
            (wMinusC k φ y / (1 + wMinusC k φ y) ^ 2 + wPlusC k φ y / (1 + wPlusC k φ y) ^ 2)) =
          fun y : ℝ ↦ (k : ℂ) *
            (-I * (I * (k : ℂ) * 1 * wMinusC k φ y / (1 + wMinusC k φ y) ^ 2) +
              -I * (I * (k : ℂ) * 1 * wPlusC k φ y / (1 + wPlusC k φ y) ^ 2)) by
        ext y; ring_nf; rw [I_sq]; ring]
      exact ((hM.add hP).const_mul (k : ℂ)).congr_deriv (by ring)
    have hU_cderiv : HasDerivAt (fun y : ℝ ↦ (U y : ℂ))
        (I * (k : ℂ) ^ 2 * (wMinusC k φ ξ / (1 + wMinusC k φ ξ) ^ 2 -
          wPlusC k φ ξ / (1 + wPlusC k φ ξ) ^ 2)) ξ := by
      dsimp only [U]; rw [funext fun y ↦ periodicProfile_complex_eq hk hφ y]
      have hdP := (hasDerivAt_mobius_exp1 (c := 0) (d := 1) (hasDerivAt_wPlusC_z k φ ξ)
        (one_add_wPlusC_ne_zero hk hφ (by simp))).comp_ofReal
      have hdM := (hasDerivAt_mobius_exp1 (c := 0) (d := 1) (hasDerivAt_wMinusC_z k φ ξ)
        (one_add_wMinusC_ne_zero hk hφ (by simp))).comp_ofReal
      simp only [zero_add, one_mul, mul_one] at hdP hdM
      exact ((hdM.sub hdP).const_mul (k : ℂ)).congr_deriv (by ring)
    have hU'_eq : Complex.ofReal (deriv U ξ) =
        I * (k : ℂ) ^ 2 * (wMinusC k φ ξ / (1 + wMinusC k φ ξ) ^ 2 -
          wPlusC k φ ξ / (1 + wPlusC k φ ξ) ^ 2) :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt ξ (hU_diff ξ).hasDerivAt).unique hU_cderiv
    obtain ⟨_, hc0_plus⟩ := c0_exp_two_phi_identities (k := k) hφ
    have hc0_id : (c0 k φ : ℂ) * (Complex.exp (2 * (φ : ℂ)) - 1) =
        (k : ℂ) * (Complex.exp (2 * (φ : ℂ)) + 1) := by
      push_cast at hc0_plus; linear_combination hc0_plus
    have halg : I * (k : ℂ) ^ 3 *
          (wMinusC k φ ξ * (1 - wMinusC k φ ξ) / (1 + wMinusC k φ ξ) ^ 3 +
            wPlusC k φ ξ * (1 - wPlusC k φ ξ) / (1 + wPlusC k φ ξ) ^ 3) =
        Complex.ofReal ((c0 k φ - 2 * U ξ) * deriv U ξ) := by
      push_cast; rw [hU'_eq]; dsimp only [U]
      rw [periodicProfile_complex_eq hk hφ ξ, wMinusC_eq_exp_mul]
      let γ := Complex.exp (2 * (φ : ℂ)); let w0 := wPlusC k φ ξ
      have hne1 : 1 + w0 ≠ 0 := one_add_wPlusC_ne_zero hk hφ (by simp)
      have hne2 : 1 + γ * w0 ≠ 0 := by
        rw [← wMinusC_eq_exp_mul]; exact one_add_wMinusC_ne_zero hk hφ (by simp)
      change (c0 k φ : ℂ) * (γ - 1) = (k : ℂ) * (γ + 1) at hc0_id
      change I * (k : ℂ) ^ 3 *
          (γ * w0 * (1 - γ * w0) / (1 + γ * w0) ^ 3 + w0 * (1 - w0) / (1 + w0) ^ 3) =
        ((c0 k φ : ℂ) - 2 * ((k : ℂ) * (γ * w0 / (1 + γ * w0) - w0 / (1 + w0)))) *
          (I * (k : ℂ) ^ 2 * (γ * w0 / (1 + γ * w0) ^ 2 - w0 / (1 + w0) ^ 2))
      field_simp [hne1, hne2]
      linear_combination -(k : ℂ) ^ 2 * w0 * (1 + w0) * (1 + γ * w0) * (1 - γ * w0 ^ 2) * hc0_id
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt ξ hHuC
    rw [halg, Complex.reCLM_apply, ofReal_re] at hre; exact hre
  have hHux_hasDeriv : ∀ x t : ℝ,
      HasDerivAt (hilbertPV (fun y ↦ deriv (fun z ↦ periodicWave k φ ξ₀ z t) y))
        (Huxx t x) x := fun x t ↦ by
    have hpde := hPDE x t
    have hdt : deriv (fun τ ↦ periodicWave k φ ξ₀ x τ) t =
        -c0 k φ * deriv (fun y ↦ periodicWave k φ ξ₀ y t) x := by
      have hd1 : HasDerivAt (fun τ ↦ periodicWave k φ ξ₀ x τ)
          ((-c0 k φ) • deriv U (twCoord (c0 k φ) ξ₀ x t)) t := by
        rw [funext fun τ ↦ hu_eq x τ]
        exact (hU_diff _).hasDerivAt.scomp t (hasDerivAt_twCoord_t (c0 k φ) ξ₀ x t)
      rw [hd1.deriv, congrFun (hux_eq t) x, smul_eq_mul, twCoord_def]; ring_nf
    have hux_val : deriv (fun y ↦ periodicWave k φ ξ₀ y t) x =
        deriv U (twCoord (c0 k φ) ξ₀ x t) := by
      rw [congrFun (hux_eq t) x, twCoord_def]; ring_nf
    rw [hhilb_eq t]
    have hd : HasDerivAt (fun y ↦ periodicProfileHu' k φ (twCoord (c0 k φ) ξ₀ y t))
        ((c0 k φ - 2 * U (twCoord (c0 k φ) ξ₀ x t)) * deriv U (twCoord (c0 k φ) ξ₀ x t)) x := by
      simpa only [Function.comp_def, one_smul] using
        (hHu'_deriv (twCoord (c0 k φ) ξ₀ x t)).scomp x (hasDerivAt_twCoord_x (c0 k φ) ξ₀ x t)
    refine hd.congr_deriv ?_; rw [← hu_eq x t, ← hux_val]; linarith
  exact isBOSolution_of_laxPairSolution_zero_minus
    (laxZeroMinus_isLaxPairSolution hk hφ ξ₀ 0) (laxZeroMinusWavePlus_ne_zero hk hφ ξ₀ 0)
    hu_dt hu_dxx (fun x t ↦ (hr_xt x t).differentiableAt) (fun x t ↦ (hr_tx x t).differentiableAt)
    (fun x t ↦ by rw [(hr_tx x t).deriv, (hr_xt x t).deriv])
    (fun x t ↦ (hHux_hasDeriv x t).differentiableAt)
    (fun t ↦ by
      rw [show deriv (hilbertPV (fun y ↦ deriv (fun z ↦ periodicWave k φ ξ₀ z t) y)) = Huxx t from
        funext fun x ↦ (hHux_hasDeriv x t).deriv]
      exact hPV_uxx t)

/-- Counterexample demonstrating that the unscaled formula `λ_n = n` (without wavenumber `k`)
fails spatial `(2 π / k)`-periodicity when `k = 2, φ = 1, ξ₀ = 0, λ = 1, t = 0`. -/
theorem laxZeroMinusWavePlus_not_periodic_unscaled_wavenumber :
    laxZeroMinusWavePlus 2 1 0 1 (0 + 2 * Real.pi / 2) 0 ≠
      laxZeroMinusWavePlus 2 1 0 1 0 0 := by
  intro hEq
  have hshift0 := laxZeroMinusWavePlus_shift_period (k := 2) (φ := 1) (by norm_num) 0 1 0 0
  have hexp_pi : Complex.exp (I * ((1 : ℝ) : ℂ) * ((2 * Real.pi / 2 : ℝ) : ℂ)) = 1 :=
    mul_right_cancel₀ (laxZeroMinusWavePlus_ne_zero (by norm_num) (by norm_num) 0 1 0 0)
      (hshift0.symm.trans (hEq.trans (one_mul _).symm))
  have hper : ∀ x : ℝ, laxZeroMinusWavePlus 2 1 0 1 (x + 2 * Real.pi / 2) 0 =
      laxZeroMinusWavePlus 2 1 0 1 x 0 := fun x ↦ by
    rw [laxZeroMinusWavePlus_shift_period (by norm_num), hexp_pi, one_mul]
  obtain ⟨m, hm⟩ := (laxZeroMinusWavePlus_periodic_iff
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) ≤ 1) 0 0).mp hper
  rcases m with _ | m
  · norm_num at hm
  · have : (2 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * 2 := by push_cast; linarith
    linarith

/-- Counterexample at `k = 1, φ = 1, ξ₀ = 0, t = 0` showing that `λ = 0` is `2 π`-periodic yet
omitted from `{n : ℕ | 1 ≤ n}`, and `λ = 1` is `2 π`-periodic with zero mean yet omitted from
`{n + 1 | n : ℕ, 1 ≤ n}`. -/
theorem laxZeroMinusWavePlus_zero_periodic_and_one_zero_mean_at_k_one :
    ((∀ x : ℝ, laxZeroMinusWavePlus 1 1 0 0 (x + 2 * Real.pi / 1) 0 =
        laxZeroMinusWavePlus 1 1 0 0 x 0) ∧
      ¬∃ n : ℕ, 1 ≤ n ∧ (0 : ℝ) = (n : ℝ)) ∧
    (((∀ x : ℝ, laxZeroMinusWavePlus 1 1 0 1 (x + 2 * Real.pi / 1) 0 =
          laxZeroMinusWavePlus 1 1 0 1 x 0) ∧
        ∫ x in (0 : ℝ)..(2 * Real.pi / 1), laxZeroMinusWavePlus 1 1 0 1 x 0 = 0) ∧
      ¬∃ n : ℕ, 1 ≤ n ∧ (1 : ℝ) = (n : ℝ) + 1) := by
  refine ⟨⟨(laxZeroMinusWavePlus_periodic_iff zero_lt_one zero_lt_one le_rfl 0 0).mpr
      ⟨0, by simp⟩, ?_⟩,
    ⟨(laxZeroMinusWavePlus_periodic_integral_eq_zero_iff zero_lt_one zero_lt_one zero_le_one 0
      0).mpr ⟨1, le_rfl, by simp⟩, ?_⟩⟩
  · rintro ⟨n, hn, h0⟩; have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn; linarith
  · rintro ⟨n, hn, h1⟩; have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn; linarith

end Papers.arxiv_2312_10268

end
