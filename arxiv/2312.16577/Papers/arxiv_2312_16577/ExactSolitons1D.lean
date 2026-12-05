module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. N. Koutsokostas, S. Sypsas, O. Evnin, T.
   P. Horikis, D. J. Frantzeskakis, "Nonlinear instability and solitons in a self-gravitating
   fluid", arXiv:2312.16577 (v1), https://arxiv.org/abs/2312.16577v1, DOI:
   https://doi.org/10.1002/mma.9912. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.Order.Field
public import Papers.arxiv_2312_16577.ModulationalGrowth

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Algebra.GroupWithZero
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Exact 1D Bright Solitons and Peregrine Rogue Waves

Formalization of the 1D focusing NLS exact solutions from Section 5 of G. N. Koutsokostas, S.
Sypsas, O. Evnin, T. P. Horikis, and D. J. Frantzeskakis, *Nonlinear instability and solitons in
a self-gravitating fluid*, `arXiv:2312.16577v1` (compiled source `fluid14.tex`, Section 5, lines
1105–1222), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_16577.nls1DOp`: 1D nonlinear Schrödinger differential operator.
- `Papers.arxiv_2312_16577.dispersionNonlinearityRatio`,
  `Papers.arxiv_2312_16577.dispersionNonlinearityRatio_pos_on_band`,
  `Papers.arxiv_2312_16577.dispersionNonlinearityRatio_middle_band`: focusing regime
  $1 < |k| < \alpha$ and $O(1)$ balance $|\omega''(k)/\gamma(k)|$ in the middle of the
  nonlinear instability band (`Fig. omgam`, lines 1115–1131).
- `Papers.arxiv_2312_16577.brightSoliton1D`,
  `Papers.arxiv_2312_16577.brightSoliton1D_solves_nls1D`,
  `Papers.arxiv_2312_16577.brightSoliton1D_solves_paperNLS1D`,
  `Papers.arxiv_2312_16577.brightSoliton1D_spatial_decay`,
  `Papers.arxiv_2312_16577.brightSoliton1D_tendsto_zero`: exact 1D bright $\mathrm{sech}$
  soliton (`sol1d`, line 1182) and its exponential spatial decay to zero.
- `Papers.arxiv_2312_16577.peregrineSoliton1D`,
  `Papers.arxiv_2312_16577.peregrineSoliton1D_solves_nls1D`,
  `Papers.arxiv_2312_16577.peregrineSoliton1D_solves_paperNLS1D`,
  `Papers.arxiv_2312_16577.peregrineSoliton1D_peak_norm`,
  `Papers.arxiv_2312_16577.peregrineSoliton1D_algebraic_decay`,
  `Papers.arxiv_2312_16577.peregrineSoliton1D_tendsto_space`,
  `Papers.arxiv_2312_16577.peregrineSoliton1D_tendsto_time`: exact 1D Peregrine rational rogue
  wave (`RW`, lines 1199–1201), $3\times$ peak amplification, and algebraic localization.

## Source correspondence

- Dispersion/nonlinearity ratio on $k_J < k < \alpha k_J$ (lines 1115–1131, `Fig. omgam`):
  `dispersionNonlinearityRatio`, `dispersionNonlinearityRatio_eq`,
  `dispersionNonlinearityRatio_pos_on_band`, `dispersionNonlinearityRatio_middle_band`,
  `tendsto_dispersionNonlinearityRatio_at_jeans`, `tendsto_dispersionNonlinearityRatio_at_miAlpha`.
- Equation `sol1d` (line 1182): `brightSoliton1D`, `brightSoliton1D_norm`,
  `brightSoliton1D_solves_nls1D`, `brightSoliton1D_solves_paperNLS1D`,
  `brightSoliton1D_spatial_decay`, `brightSoliton1D_tendsto_zero`.
- Equation `RW` (lines 1199–1201): `peregrineSoliton1D`, `peregrineSoliton1D_solves_nls1D`,
  `peregrineSoliton1D_solves_paperNLS1D`, `peregrineSoliton1D_peak_norm`,
  `peregrineSoliton1D_algebraic_decay`, `peregrineSoliton1D_tendsto_space`,
  `peregrineSoliton1D_tendsto_time`.

## Formalization Notes

1. In Equation `sol1d` (`fluid14.tex`, line 1182), the temporal phase factor is printed as
   $\exp(i\eta^2|\omega''|T_2)$ instead of $\exp(-\frac{i}{2}\eta^2|\omega''|T_2)$, yielding
   nonzero residual $-\frac{3}{2}\eta^2|\omega''|A_{\mathrm{sol}}^{\mathrm{paper}}$
   (`erratum_eq_sol1d_phase_residual`).
2. In Equation `RW` (`fluid14.tex`, lines 1199–1201), the signs in $4(1 + 2i\eta^2|\omega''|T_2)$
   and $\exp(i\eta^2|\omega''|T_2)$ are inverted relative to $4(1 - 2i\eta^2|\omega''|T_2)$ and
   $\exp(-i\eta^2|\omega''|T_2)$, leaving residual $22\eta^3|\omega''|\sqrt{|\omega''|/|\gamma|}$
   at $(R_0, 0)$ (`erratum_eq_rw_signs_residual`).
-/

public section

namespace Papers.arxiv_2312_16577

open Filter Topology

private lemma hasDerivAt_ofReal_mul_const {f : ℝ → ℝ} {f' : ℝ} {x : ℝ}
    (hf : HasDerivAt f f' x) (z : ℂ) :
    HasDerivAt (fun t ↦ ((f t : ℝ) : ℂ) * z) ((f' : ℂ) * z) x := by
  simpa using hf.ofReal_comp.mul_const z

private lemma hasDerivAt_const_mul_ofReal {f : ℝ → ℝ} {f' : ℝ} {x : ℝ}
    (hf : HasDerivAt f f' x) (z : ℂ) :
    HasDerivAt (fun t ↦ z * ((f t : ℝ) : ℂ)) (z * (f' : ℂ)) x := by
  simpa using hf.ofReal_comp.const_mul z

private lemma hasDerivAt_affine (η R0 r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ η * (x - R0)) η r := by
  simpa using ((hasDerivAt_id r).sub_const R0).const_mul η

private lemma norm_exp_I_mul_ofReal (x : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma norm_exp_neg_I_mul_ofReal (x : ℝ) :
    ‖Complex.exp (-Complex.I * (x : ℂ))‖ = 1 := by
  have h : -Complex.I * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma gamma_mul_sqrt_ratio_sq {ω'' γ : ℝ} (hω : ω'' < 0) (hγ : γ < 0) :
    γ * Real.sqrt (|ω''| / |γ|) ^ 2 = ω'' := by
  rw [Real.sq_sqrt (div_nonneg (abs_nonneg _) (abs_nonneg _)), abs_of_neg hω, abs_of_neg hγ]
  have hγ_ne : γ ≠ 0 := hγ.ne
  field_simp

private lemma hasDerivAt_exp_phase (α T2 : ℝ) :
    HasDerivAt (fun t ↦ Complex.exp (Complex.I * ((α * t : ℝ) : ℂ)))
      (Complex.I * (α : ℂ) * Complex.exp (Complex.I * ((α * T2 : ℝ) : ℂ))) T2 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ α * t) α T2 := by simpa using (hasDerivAt_id T2).const_mul α
  have h_exp := (Complex.hasDerivAt_exp _).comp T2 (hasDerivAt_const_mul_ofReal h1 Complex.I)
  exact h_exp.congr_deriv (by ring)

private lemma inv_cosh_le_two_exp {η u : ℝ} (hη : 0 ≤ η) :
    (Real.cosh (η * u))⁻¹ ≤ 2 * Real.exp (-(η * |u|)) := by
  have h_cosh : Real.exp (η * |u|) ≤ 2 * Real.cosh (η * u) := by
    rw [show η * |u| = |η * u| by rw [abs_mul, abs_of_nonneg hη], Real.cosh_eq]
    cases le_total 0 (η * u) with
    | inl h => rw [abs_of_nonneg h]; linarith [Real.exp_pos (-(η * u))]
    | inr h => rw [abs_of_nonpos h]; linarith [Real.exp_pos (η * u)]
  rw [inv_le_comm₀ (Real.cosh_pos _) (by positivity)]
  have h_exp : (2 * Real.exp (-(η * |u|)))⁻¹ = (1 / 2 : ℝ) * Real.exp (η * |u|) := by
    rw [mul_inv, Real.exp_neg, inv_inv]; ring
  rw [h_exp]
  linarith

/-! ### 1D NLS differential operator and dispersion/nonlinearity balance -/

/-- The 1D nonlinear Schrödinger (NLS) differential operator
$i \partial_{T_2} A + \frac{1}{2} \omega'' \partial_R^2 A + \gamma |A|^2 A$. -/
@[expose] noncomputable def nls1DOp (ω'' γ : ℝ) (A : ℝ → ℝ → ℂ) (R T2 : ℝ) : ℂ :=
  Complex.I * deriv (fun t ↦ A R t) T2 +
    ((ω'' / 2 : ℝ) : ℂ) * deriv (fun r ↦ deriv (fun r' ↦ A r' T2) r) R +
    (γ : ℂ) * ((‖A R T2‖ ^ 2 : ℝ) : ℂ) * A R T2

/-- Unfolding lemma for `nls1DOp`. -/
theorem nls1DOp_def :
    nls1DOp = fun (ω'' γ : ℝ) (A : ℝ → ℝ → ℂ) (R T2 : ℝ) ↦
      Complex.I * deriv (fun t ↦ A R t) T2 +
        ((ω'' / 2 : ℝ) : ℂ) * deriv (fun r ↦ deriv (fun r' ↦ A r' T2) r) R +
        (γ : ℂ) * ((‖A R T2‖ ^ 2 : ℝ) : ℂ) * A R T2 :=
  rfl

/-- Evaluation lemma for `nls1DOp`. -/
@[simp]
theorem nls1DOp_apply (ω'' γ : ℝ) (A : ℝ → ℝ → ℂ) (R T2 : ℝ) :
    nls1DOp ω'' γ A R T2 =
      Complex.I * deriv (fun t ↦ A R t) T2 +
        ((ω'' / 2 : ℝ) : ℂ) * deriv (fun r ↦ deriv (fun r' ↦ A r' T2) r) R +
        (γ : ℂ) * ((‖A R T2‖ ^ 2 : ℝ) : ℂ) * A R T2 :=
  rfl

/-- Ratio $|\omega''(k)/\gamma(k)|$ governing the dispersion/nonlinearity balance
(`Fig. omgam`, lines 1115–1131). -/
@[expose] noncomputable def dispersionNonlinearityRatio (k : ℝ) : ℝ :=
  |omegaSecondDeriv k / gammaCoeff k|

/-- Unfolding lemma for `dispersionNonlinearityRatio`. -/
theorem dispersionNonlinearityRatio_def :
    dispersionNonlinearityRatio = fun k ↦ |omegaSecondDeriv k / gammaCoeff k| :=
  rfl

/-- Evaluation lemma for `dispersionNonlinearityRatio`. -/
@[simp]
theorem dispersionNonlinearityRatio_apply (k : ℝ) :
    dispersionNonlinearityRatio k = |omegaSecondDeriv k / gammaCoeff k| :=
  rfl

/-- Exact rational expression for $|\omega''(k)/\gamma(k)|$ when $|k| > 1$ and
$|k| \ne \alpha$ (`Fig. omgam`, lines 1115–1118). -/
theorem dispersionNonlinearityRatio_eq {k : ℝ} (hk : 1 < |k|) (hα : |k| ≠ miAlpha) :
    dispersionNonlinearityRatio k =
      6 / (k ^ 4 * (k ^ 2 - 1) * |8 * k ^ 4 - 21 * k ^ 2 + 12|) := by
  have hk2_gt1 : 1 < k ^ 2 := by rw [← sq_abs]; nlinarith
  have hω_pos : 0 < jeansFreq k := by
    rw [jeansFreq_apply]; exact Real.sqrt_pos.mpr (sub_pos.mpr hk2_gt1)
  have hω_sq : jeansFreq k ^ 2 = k ^ 2 - 1 := jeansFreq_sq hk.le
  have hk_ne : k ≠ 0 := fun h ↦ by simp [h] at hk; linarith
  have hpoly_ne : 8 * k ^ 4 - 21 * k ^ 2 + 12 ≠ 0 := by
    intro h0
    have hγ0 : gammaCoeff k = 0 := by simp [gammaCoeff_apply, h0]
    rcases lt_trichotomy |k| miAlpha with hlt | heq | hgt
    · exact (gammaCoeff_neg_iff_of_one_lt_abs hk).mpr hlt |>.ne hγ0
    · exact hα heq
    · have hγpos : 0 < gammaCoeff k := by
        have heq_abs : gammaCoeff k = gammaCoeff |k| := by
          have h4 : |k| ^ 4 = k ^ 4 := by
            calc
              |k| ^ 4 = (|k| ^ 2) ^ 2 := by ring
              _ = (k ^ 2) ^ 2 := by rw [sq_abs]
              _ = k ^ 4 := by ring
          simp [gammaCoeff_apply, jeansFreq_apply, h4]
        rw [heq_abs]
        exact (gammaCoeff_pos_iff hk).mpr hgt
      exact hγpos.ne' hγ0
  rw [dispersionNonlinearityRatio_apply, omegaSecondDeriv_apply, gammaCoeff_apply]
  have hdiv :
      (-(1 / jeansFreq k ^ 3)) / (k ^ 4 * (8 * k ^ 4 - 21 * k ^ 2 + 12) / (6 * jeansFreq k)) =
        -(6 / (k ^ 4 * (k ^ 2 - 1) * (8 * k ^ 4 - 21 * k ^ 2 + 12))) := by
    have hω_ne : jeansFreq k ≠ 0 := hω_pos.ne'
    have hk2_ne : k ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hk2_gt1.ne'
    have hpow3 : jeansFreq k ^ 3 = jeansFreq k * (k ^ 2 - 1) := by
      calc
        jeansFreq k ^ 3 = jeansFreq k * jeansFreq k ^ 2 := by ring
        _ = jeansFreq k * (k ^ 2 - 1) := by rw [hω_sq]
    rw [hpow3]
    field_simp [hω_ne, hk_ne, hk2_ne, hpoly_ne]
  rw [hdiv, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_mul, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ k ^ 4), abs_of_pos (sub_pos.mpr hk2_gt1)]

/-- Inside the nonlinear instability band $1 < |k| < \alpha$, the NLS is focusing
($\omega''(k) < 0$, $\gamma(k) < 0$) with strictly positive ratio $|\omega''(k)/\gamma(k)|$
(lines 1117–1118). -/
theorem dispersionNonlinearityRatio_pos_on_band {k : ℝ} (hk1 : 1 < |k|) (hk2 : |k| < miAlpha) :
    omegaSecondDeriv k < 0 ∧ gammaCoeff k < 0 ∧ 0 < dispersionNonlinearityRatio k := by
  have hω := omegaSecondDeriv_neg_of_one_lt_abs hk1
  have hγ := (gammaCoeff_neg_iff_of_one_lt_abs hk1).mpr hk2
  have hr : 0 < dispersionNonlinearityRatio k := by
    rw [dispersionNonlinearityRatio_apply, abs_pos]
    exact div_ne_zero hω.ne hγ.ne
  exact ⟨hω, hγ, hr⟩

/-- Quantitative $O(1)$ dispersion/nonlinearity balance in the middle of the nonlinear instability
band (`Fig. omgam`, line 1116): at $k = 6/5$, $|\omega''/\gamma| = 9765625 / 2452032 \in (3, 4)$,
and on $[1.15, 1.25] \subset (1, \alpha)$, $2 < |\omega''(k)/\gamma(k)| < 6$. -/
theorem dispersionNonlinearityRatio_middle_band :
    dispersionNonlinearityRatio (6 / 5) = 9765625 / 2452032 ∧
      (3 : ℝ) < dispersionNonlinearityRatio (6 / 5) ∧
      dispersionNonlinearityRatio (6 / 5) < 4 ∧
      ∀ k : ℝ, (115 / 100 : ℝ) ≤ |k| → |k| ≤ (125 / 100 : ℝ) →
        (2 : ℝ) < dispersionNonlinearityRatio k ∧ dispersionNonlinearityRatio k < 6 := by
  obtain ⟨_, _, hα_lo, _⟩ := miAlpha_bounds
  have h_mid : dispersionNonlinearityRatio (6 / 5) = 9765625 / 2452032 := by
    have hk1 : (1 : ℝ) < |((6 / 5 : ℝ))| := by norm_num
    have hα : |((6 / 5 : ℝ))| ≠ miAlpha := by
      rw [abs_of_pos (by norm_num)]
      linarith
    rw [dispersionNonlinearityRatio_eq hk1 hα]
    norm_num
  refine ⟨h_mid, by rw [h_mid]; norm_num, by rw [h_mid]; norm_num, ?_⟩
  intro k hk_lo hk_hi
  have hk1 : 1 < |k| := by linarith
  have hk_lt_α : |k| < miAlpha := by linarith
  have hk_sq_lo : (13225 / 10000 : ℝ) ≤ k ^ 2 := by
    have : k ^ 2 = |k| ^ 2 := (sq_abs k).symm
    nlinarith
  have hk_sq_hi : k ^ 2 ≤ (15625 / 10000 : ℝ) := by
    have : k ^ 2 = |k| ^ 2 := (sq_abs k).symm
    nlinarith
  have hk4_lo : (1749 / 1000 : ℝ) ≤ k ^ 4 := by nlinarith
  have hk4_hi : k ^ 4 ≤ (24415 / 10000 : ℝ) := by nlinarith
  have hpoly_neg : 8 * k ^ 4 - 21 * k ^ 2 + 12 < 0 := by
    have hγ := (gammaCoeff_neg_iff_of_one_lt_abs hk1).mpr hk_lt_α
    have hω_pos : 0 < jeansFreq k := by
      rw [jeansFreq_apply]; exact Real.sqrt_pos.mpr (by linarith)
    have hk4_pos : 0 < k ^ 4 := by positivity
    rw [gammaCoeff_apply, div_neg_iff] at hγ
    rcases hγ with ⟨hnum, hden⟩ | ⟨hnum, hden⟩
    · exact absurd hden (not_lt.mpr (by positivity))
    · exact neg_of_mul_neg_right hnum hk4_pos.le
  have habs_poly : |8 * k ^ 4 - 21 * k ^ 2 + 12| = 21 * k ^ 2 - 8 * k ^ 4 - 12 := by
    rw [abs_of_neg hpoly_neg]; ring
  have hpoly_lo : (128 / 100 : ℝ) < 21 * k ^ 2 - 8 * k ^ 4 - 12 := by
    have hsq : 8 * k ^ 4 - 21 * k ^ 2 + 12 = 8 * (k ^ 2 - 21 / 16) ^ 2 - 57 / 32 := by ring
    have h1 : (k ^ 2 - 21 / 16) ^ 2 ≤ (15625 / 10000 - 21 / 16) ^ 2 := by
      nlinarith
    linarith
  have hpoly_hi : 21 * k ^ 2 - 8 * k ^ 4 - 12 < (179 / 100 : ℝ) := by
    have hsq : 8 * k ^ 4 - 21 * k ^ 2 + 12 = 8 * (k ^ 2 - 21 / 16) ^ 2 - 57 / 32 := by ring
    have h1 : (13225 / 10000 - 21 / 16) ^ 2 ≤ (k ^ 2 - 21 / 16) ^ 2 := by nlinarith
    linarith
  have hden_lo : (10001 / 10000 : ℝ) < k ^ 4 * (k ^ 2 - 1) * |8 * k ^ 4 - 21 * k ^ 2 + 12| := by
    rw [habs_poly]
    have hA : (564 / 1000 : ℝ) ≤ k ^ 4 * (k ^ 2 - 1) := by nlinarith
    nlinarith
  have hden_hi : k ^ 4 * (k ^ 2 - 1) * |8 * k ^ 4 - 21 * k ^ 2 + 12| < (299 / 100 : ℝ) := by
    rw [habs_poly]
    have hA : k ^ 4 * (k ^ 2 - 1) ≤ (1374 / 1000 : ℝ) := by nlinarith
    nlinarith
  have hden_pos : 0 < k ^ 4 * (k ^ 2 - 1) * |8 * k ^ 4 - 21 * k ^ 2 + 12| := by linarith
  rw [dispersionNonlinearityRatio_eq hk1 hk_lt_α.ne]
  constructor
  · rw [lt_div_iff₀ hden_pos]; linarith
  · rw [div_lt_iff₀ hden_pos]; linarith

/-- Boundary divergence of $|\omega''(k)/\gamma(k)|$ at the Jeans threshold $k \to 1^+$
(`Fig. omgam`). -/
theorem tendsto_dispersionNonlinearityRatio_at_jeans :
    Tendsto dispersionNonlinearityRatio (nhdsWithin 1 (Set.Ioi 1)) atTop := by
  have h_poly_one : |8 * (1 : ℝ) ^ 4 - 21 * 1 ^ 2 + 12| = 1 := by norm_num
  have h_den : Tendsto
      (fun k : ℝ ↦ k ^ 4 * (k ^ 2 - 1) * |8 * k ^ 4 - 21 * k ^ 2 + 12|)
      (nhdsWithin 1 (Set.Ioi 1)) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous
          (fun k : ℝ ↦ k ^ 4 * (k ^ 2 - 1) * |8 * k ^ 4 - 21 * k ^ 2 + 12|) :=
        (((continuous_pow 4).mul ((continuous_pow 2).sub continuous_const)).mul
          (((((continuous_pow 4).const_mul 8).sub
            ((continuous_pow 2).const_mul 21)).add continuous_const).abs))
      have h0 : (1 : ℝ) ^ 4 * (1 ^ 2 - 1) * |8 * (1 : ℝ) ^ 4 - 21 * 1 ^ 2 + 12| = 0 := by norm_num
      simpa [h0] using (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
    · obtain ⟨hα1, _, _, _⟩ := miAlpha_bounds
      have h_mem : Set.Ioo (1 : ℝ) miAlpha ∈ nhdsWithin (1 : ℝ) (Set.Ioi 1) :=
        Ioo_mem_nhdsGT hα1
      filter_upwards [h_mem] with k hk
      have hγ_ne : 8 * k ^ 4 - 21 * k ^ 2 + 12 ≠ 0 := by
        intro h0
        have hγ0 : gammaCoeff k = 0 := by simp [gammaCoeff_apply, h0]
        exact ((gammaCoeff_neg_iff hk.1).mpr hk.2).ne hγ0
      have hk_pos : 0 < k := by linarith [hk.1]
      exact mul_pos (mul_pos (pow_pos hk_pos 4) (by nlinarith [hk.1])) (abs_pos.mpr hγ_ne)
  have h_inv : Tendsto
      (fun k : ℝ ↦ 6 / (k ^ 4 * (k ^ 2 - 1) * |8 * k ^ 4 - 21 * k ^ 2 + 12|))
      (nhdsWithin 1 (Set.Ioi 1)) atTop := by
    simp_rw [div_eq_mul_inv]
    exact (tendsto_inv_nhdsGT_zero.comp h_den).const_mul_atTop (by norm_num)
  refine h_inv.congr' ?_
  obtain ⟨hα1, _, _, _⟩ := miAlpha_bounds
  filter_upwards [Ioo_mem_nhdsGT hα1] with k hk
  have hk1 : 1 < |k| := by rw [abs_of_pos (by linarith [hk.1])]; exact hk.1
  have hα : |k| ≠ miAlpha := by rw [abs_of_pos (by linarith [hk.1])]; exact hk.2.ne
  exact (dispersionNonlinearityRatio_eq hk1 hα).symm

/-- Boundary divergence of $|\omega''(k)/\gamma(k)|$ at the upper MI threshold $k \to \alpha^-$
(`Fig. omgam`). -/
theorem tendsto_dispersionNonlinearityRatio_at_miAlpha :
    Tendsto dispersionNonlinearityRatio (nhdsWithin miAlpha (Set.Iio miAlpha)) atTop := by
  obtain ⟨hα1, _, _, _⟩ := miAlpha_bounds
  have h_poly_eq0 : 8 * miAlpha ^ 4 - 21 * miAlpha ^ 2 + 12 = 0 := by
    have hγ0 := gammaCoeff_eq_zero_at_miAlpha
    rw [gammaCoeff_apply] at hγ0
    have hden_pos : 0 < 6 * jeansFreq miAlpha := mul_pos (by norm_num) (jeansFreq_pos hα1)
    have hα4_pos : 0 < miAlpha ^ 4 := pow_pos (by linarith) 4
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp hγ0).resolve_right hden_pos.ne')).resolve_left
      hα4_pos.ne'
  have h_den : Tendsto
      (fun k : ℝ ↦ k ^ 4 * (k ^ 2 - 1) * |8 * k ^ 4 - 21 * k ^ 2 + 12|)
      (nhdsWithin miAlpha (Set.Iio miAlpha)) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous
          (fun k : ℝ ↦ k ^ 4 * (k ^ 2 - 1) * |8 * k ^ 4 - 21 * k ^ 2 + 12|) :=
        (((continuous_pow 4).mul ((continuous_pow 2).sub continuous_const)).mul
          (((((continuous_pow 4).const_mul 8).sub
            ((continuous_pow 2).const_mul 21)).add continuous_const).abs))
      have h0 :
          miAlpha ^ 4 * (miAlpha ^ 2 - 1) * |8 * miAlpha ^ 4 - 21 * miAlpha ^ 2 + 12| = 0 := by
        rw [h_poly_eq0, abs_zero, mul_zero]
      rw [← h0]
      exact (hc.tendsto miAlpha).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT hα1] with k hk
      have hγ_ne : 8 * k ^ 4 - 21 * k ^ 2 + 12 ≠ 0 := by
        intro h0
        have hγ0 : gammaCoeff k = 0 := by simp [gammaCoeff_apply, h0]
        exact ((gammaCoeff_neg_iff hk.1).mpr hk.2).ne hγ0
      have hk_pos : 0 < k := by linarith [hk.1]
      exact mul_pos (mul_pos (pow_pos hk_pos 4) (by nlinarith [hk.1])) (abs_pos.mpr hγ_ne)
  have h_inv : Tendsto
      (fun k : ℝ ↦ 6 / (k ^ 4 * (k ^ 2 - 1) * |8 * k ^ 4 - 21 * k ^ 2 + 12|))
      (nhdsWithin miAlpha (Set.Iio miAlpha)) atTop := by
    simp_rw [div_eq_mul_inv]
    exact (tendsto_inv_nhdsGT_zero.comp h_den).const_mul_atTop (by norm_num)
  refine h_inv.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hα1] with k hk
  have hk1 : 1 < |k| := by rw [abs_of_pos (by linarith [hk.1])]; exact hk.1
  have hα : |k| ≠ miAlpha := by rw [abs_of_pos (by linarith [hk.1])]; exact hk.2.ne
  exact (dispersionNonlinearityRatio_eq hk1 hα).symm

/-! ### Exact 1D bright sech soliton -/

private lemma hasDerivAt_inv_cosh_shifted (η R0 R : ℝ) :
    HasDerivAt (fun r ↦ (Real.cosh (η * (r - R0)))⁻¹)
      (-η * Real.tanh (η * (R - R0)) * (Real.cosh (η * (R - R0)))⁻¹) R := by
  have h := (Real.hasDerivAt_inv_cosh (η * (R - R0))).comp R (hasDerivAt_affine η R0 R)
  exact h.congr_deriv (by ring)

private lemma hasDerivAt_second_inv_cosh_shifted (η R0 R : ℝ) :
    HasDerivAt (fun r ↦ deriv (fun r' ↦ (Real.cosh (η * (r' - R0)))⁻¹) r)
      (η ^ 2 * ((Real.cosh (η * (R - R0)))⁻¹ - 2 * (Real.cosh (η * (R - R0)))⁻¹ ^ 3)) R := by
  have h_eq : (fun r ↦ deriv (fun r' ↦ (Real.cosh (η * (r' - R0)))⁻¹) r) =
      fun r ↦ -η * Real.tanh (η * (r - R0)) * (Real.cosh (η * (r - R0)))⁻¹ := by
    ext r; exact (hasDerivAt_inv_cosh_shifted η R0 r).deriv
  rw [h_eq]
  have h_tanh : HasDerivAt (fun r ↦ -η * Real.tanh (η * (r - R0)))
      (-η * (1 / Real.cosh (η * (R - R0)) ^ 2 * η)) R :=
    ((Real.hasDerivAt_tanh (η * (R - R0))).comp R (hasDerivAt_affine η R0 R)).const_mul (-η)
  refine (h_tanh.mul (hasDerivAt_inv_cosh_shifted η R0 R)).congr_deriv ?_
  have h_cosh_ne : Real.cosh (η * (R - R0)) ≠ 0 := (Real.cosh_pos _).ne'
  have h_tanh_sq : Real.tanh (η * (R - R0)) ^ 2 = 1 - (Real.cosh (η * (R - R0)))⁻¹ ^ 2 := by
    linarith [Real.one_sub_tanh_sq (η * (R - R0)),
      show 1 / Real.cosh (η * (R - R0)) ^ 2 = (Real.cosh (η * (R - R0)))⁻¹ ^ 2 by field_simp]
  have h2 : (1 / Real.cosh (η * (R - R0)) ^ 2) = (Real.cosh (η * (R - R0)))⁻¹ ^ 2 := by
    field_simp
  calc
    -η * (1 / Real.cosh (η * (R - R0)) ^ 2 * η) * (Real.cosh (η * (R - R0)))⁻¹ +
        -η * Real.tanh (η * (R - R0)) *
          (-η * Real.tanh (η * (R - R0)) * (Real.cosh (η * (R - R0)))⁻¹)
      = η ^ 2 * (Real.cosh (η * (R - R0)))⁻¹ *
          (Real.tanh (η * (R - R0)) ^ 2 - 1 / Real.cosh (η * (R - R0)) ^ 2) := by ring
    _ = η ^ 2 * ((Real.cosh (η * (R - R0)))⁻¹ - 2 * (Real.cosh (η * (R - R0)))⁻¹ ^ 3) := by
          rw [h_tanh_sq, h2]; ring

private lemma sech_deriv_and_second_deriv (c η R0 R : ℝ) (z : ℂ) :
    deriv (fun r ↦ deriv (fun r' ↦
      (((c * η * (Real.cosh (η * (r' - R0)))⁻¹ : ℝ) : ℂ) * z)) r) R =
      (((c * η ^ 3 * ((Real.cosh (η * (R - R0)))⁻¹ -
        2 * (Real.cosh (η * (R - R0)))⁻¹ ^ 3) : ℝ) : ℂ)) * z := by
  have h_eq : (fun r ↦ deriv (fun r' ↦
      (((c * η * (Real.cosh (η * (r' - R0)))⁻¹ : ℝ) : ℂ) * z)) r) =
      fun r ↦ (((c * η : ℝ) : ℂ) * z) *
        ((deriv (fun r' ↦ (Real.cosh (η * (r' - R0)))⁻¹) r : ℝ) : ℂ) := by
    ext r
    have h1 := hasDerivAt_ofReal_mul_const
      ((hasDerivAt_inv_cosh_shifted η R0 r).const_mul (c * η)) z
    rw [h1.deriv, (hasDerivAt_inv_cosh_shifted η R0 r).deriv]
    push_cast; ring
  rw [h_eq, (hasDerivAt_const_mul_ofReal (hasDerivAt_second_inv_cosh_shifted η R0 R) _).deriv]
  push_cast; ring

private lemma sech_phase_nls1D_eval (c α η R0 R T2 ω'' γ : ℝ) :
    nls1DOp ω'' γ
      (fun r t ↦ ((c * η * (Real.cosh (η * (r - R0)))⁻¹ : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((α * t : ℝ) : ℂ))) R T2 =
      ((c * η * (Real.cosh (η * (R - R0)))⁻¹ : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((α * T2 : ℝ) : ℂ)) *
        ((-(α : ℂ) + ((ω'' / 2 : ℝ) : ℂ) * (η : ℂ) ^ 2) +
          ((γ : ℂ) * (c : ℂ) ^ 2 - (ω'' : ℂ)) * (η : ℂ) ^ 2 *
            (((Real.cosh (η * (R - R0)))⁻¹ : ℝ) : ℂ) ^ 2) := by
  set s := (Real.cosh (η * (R - R0)))⁻¹
  set z := Complex.exp (Complex.I * ((α * T2 : ℝ) : ℂ))
  have ht : deriv (fun t ↦ ((c * η * s : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((α * t : ℝ) : ℂ))) T2 =
      ((c * η * s : ℝ) : ℂ) * (Complex.I * (α : ℂ) * z) :=
    ((hasDerivAt_exp_phase α T2).const_mul ((c * η * s : ℝ) : ℂ)).deriv
  have hr2 := sech_deriv_and_second_deriv c η R0 R z
  have hnorm : ‖((c * η * s : ℝ) : ℂ) * z‖ ^ 2 = c ^ 2 * η ^ 2 * s ^ 2 := by
    rw [norm_mul, norm_exp_I_mul_ofReal, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  rw [nls1DOp_apply, ht, hr2, hnorm]
  have hs : (Real.cosh (η * (R - R0)))⁻¹ = s := rfl
  have hz : Complex.exp (Complex.I * ((α * T2 : ℝ) : ℂ)) = z := rfl
  rw [hs, hz]
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div,
    Complex.ofReal_ofNat]
  linear_combination ((c : ℂ) * (η : ℂ) * (s : ℂ) * (α : ℂ) * z) * Complex.I_sq

/-- Exact 1D bright $\mathrm{sech}$ soliton for the focusing NLS ($\omega'' < 0$,
$\gamma < 0$). -/
@[expose] noncomputable def brightSoliton1D (ω'' γ η R0 R T2 : ℝ) : ℂ :=
  ((Real.sqrt (|ω''| / |γ|) * η * (Real.cosh (η * (R - R0)))⁻¹ : ℝ) : ℂ) *
    Complex.exp (-Complex.I * (((1 / 2 : ℝ) * η ^ 2 * |ω''| * T2 : ℝ) : ℂ))

/-- Unfolding lemma for `brightSoliton1D`. -/
theorem brightSoliton1D_def :
    brightSoliton1D = fun ω'' γ η R0 R T2 ↦
      ((Real.sqrt (|ω''| / |γ|) * η * (Real.cosh (η * (R - R0)))⁻¹ : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (((1 / 2 : ℝ) * η ^ 2 * |ω''| * T2 : ℝ) : ℂ)) :=
  rfl

/-- Evaluation lemma for `brightSoliton1D`. -/
@[simp]
theorem brightSoliton1D_apply (ω'' γ η R0 R T2 : ℝ) :
    brightSoliton1D ω'' γ η R0 R T2 =
      ((Real.sqrt (|ω''| / |γ|) * η * (Real.cosh (η * (R - R0)))⁻¹ : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (((1 / 2 : ℝ) * η ^ 2 * |ω''| * T2 : ℝ) : ℂ)) :=
  rfl

/-- Exact pointwise modulus of the 1D bright $\mathrm{sech}$ soliton. -/
theorem brightSoliton1D_norm (ω'' γ η R0 R T2 : ℝ) :
    ‖brightSoliton1D ω'' γ η R0 R T2‖ =
      Real.sqrt (|ω''| / |γ|) * |η| * (Real.cosh (η * (R - R0)))⁻¹ := by
  rw [brightSoliton1D_apply, norm_mul, norm_exp_neg_I_mul_ofReal, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_pos (inv_pos.mpr (Real.cosh_pos _))]

/-- The exact 1D bright $\mathrm{sech}$ soliton solves the 1D NLS equation when
$\omega'' < 0$ and $\gamma < 0$. -/
theorem brightSoliton1D_solves_nls1D {ω'' γ : ℝ} (hω : ω'' < 0) (hγ : γ < 0)
    (η R0 R T2 : ℝ) :
    nls1DOp ω'' γ (brightSoliton1D ω'' γ η R0) R T2 = 0 := by
  have h_eq : brightSoliton1D ω'' γ η R0 =
      fun r t ↦ ((Real.sqrt (|ω''| / |γ|) * η * (Real.cosh (η * (r - R0)))⁻¹ : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((-((1 / 2 : ℝ) * η ^ 2 * |ω''|) * t : ℝ) : ℂ)) := by
    ext r t; simp only [brightSoliton1D_apply]; congr 2; push_cast; ring
  rw [h_eq, sech_phase_nls1D_eval]
  have h_gc : (γ : ℂ) * (Real.sqrt (|ω''| / |γ|) : ℂ) ^ 2 = (ω'' : ℂ) := by
    exact_mod_cast gamma_mul_sqrt_ratio_sq hω hγ
  rw [h_gc, abs_of_neg hω]
  push_cast
  ring

/-- For every carrier wavenumber in the nonlinear instability band $1 < |k| < \alpha$, the exact
1D bright soliton built from `omegaSecondDeriv k` and `gammaCoeff k` solves the 1D NLS equation
(`lines 1117–1118`, `sol1d`). -/
theorem brightSoliton1D_solves_paperNLS1D {k : ℝ} (hk1 : 1 < |k|) (hk2 : |k| < miAlpha)
    (η R0 R T2 : ℝ) :
    nls1DOp (omegaSecondDeriv k) (gammaCoeff k)
      (brightSoliton1D (omegaSecondDeriv k) (gammaCoeff k) η R0) R T2 = 0 := by
  obtain ⟨hω, hγ, _⟩ := dispersionNonlinearityRatio_pos_on_band hk1 hk2
  exact brightSoliton1D_solves_nls1D hω hγ η R0 R T2

/-- Exponential spatial decay of the 1D bright $\mathrm{sech}$ soliton. -/
theorem brightSoliton1D_spatial_decay (ω'' γ η R0 R T2 : ℝ) :
    ‖brightSoliton1D ω'' γ η R0 R T2‖ ≤
      2 * Real.sqrt (|ω''| / |γ|) * |η| * Real.exp (-|η| * |R - R0|) := by
  rw [brightSoliton1D_norm]
  have h_inv : (Real.cosh (η * (R - R0)))⁻¹ ≤ 2 * Real.exp (-|η| * |R - R0|) := by
    have h_abs : |η| * |R - R0| = |η * (R - R0)| := (abs_mul η (R - R0)).symm
    have h_cosh : Real.cosh (η * (R - R0)) = Real.cosh |η * (R - R0)| := (Real.cosh_abs _).symm
    rw [h_cosh, ← h_abs, show -|η| * |R - R0| = -(|η| * |R - R0|) by ring]
    simpa [abs_mul] using inv_cosh_le_two_exp (u := |R - R0|) (abs_nonneg η)
  have h_pref : 0 ≤ Real.sqrt (|ω''| / |γ|) * |η| := by positivity
  calc
    Real.sqrt (|ω''| / |γ|) * |η| * (Real.cosh (η * (R - R0)))⁻¹
      ≤ Real.sqrt (|ω''| / |γ|) * |η| * (2 * Real.exp (-|η| * |R - R0|)) :=
        mul_le_mul_of_nonneg_left h_inv h_pref
    _ = 2 * Real.sqrt (|ω''| / |γ|) * |η| * Real.exp (-|η| * |R - R0|) := by ring

/-- The 1D bright $\mathrm{sech}$ soliton decays to zero as $|R| \to \infty$ (line 1189). -/
theorem brightSoliton1D_tendsto_zero (ω'' γ η R0 T2 : ℝ) :
    Tendsto (fun R ↦ ‖brightSoliton1D ω'' γ η R0 R T2‖) (cocompact ℝ) (nhds 0) := by
  by_cases hη : η = 0
  · subst hη; simp
  have h_abs : Tendsto (fun R : ℝ ↦ |R - R0|) (cocompact ℝ) atTop :=
    tendsto_norm_cocompact_atTop.comp
      (Homeomorph.subRight R0).isClosedEmbedding.tendsto_cocompact
  have h_exp : Tendsto (fun R : ℝ ↦
      2 * Real.sqrt (|ω''| / |γ|) * |η| * Real.exp (-|η| * |R - R0|)) (cocompact ℝ) (nhds 0) := by
    have h1 := (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (h_abs.const_mul_atTop (abs_pos.mpr hη)))).const_mul
      (2 * Real.sqrt (|ω''| / |γ|) * |η|)
    simpa [mul_assoc] using h1
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun R ↦ brightSoliton1D_spatial_decay ω'' γ η R0 R T2) h_exp

/-- Formula printed in Equation (`sol1d`) (`fluid14.tex`, line 1182) with positive phase sign
$\exp(+i\eta^2|\omega''|T_2)$. -/
@[expose] noncomputable def paperBrightSoliton1D (ω'' γ η R0 R T2 : ℝ) : ℂ :=
  ((Real.sqrt (|ω''| / |γ|) * η * (Real.cosh (η * (R - R0)))⁻¹ : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((η ^ 2 * |ω''| * T2 : ℝ) : ℂ))

/-- Unfolding lemma for `paperBrightSoliton1D`. -/
theorem paperBrightSoliton1D_def :
    paperBrightSoliton1D = fun ω'' γ η R0 R T2 ↦
      ((Real.sqrt (|ω''| / |γ|) * η * (Real.cosh (η * (R - R0)))⁻¹ : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((η ^ 2 * |ω''| * T2 : ℝ) : ℂ)) :=
  rfl

/-- Evaluation lemma for `paperBrightSoliton1D`. -/
@[simp]
theorem paperBrightSoliton1D_apply (ω'' γ η R0 R T2 : ℝ) :
    paperBrightSoliton1D ω'' γ η R0 R T2 =
      ((Real.sqrt (|ω''| / |γ|) * η * (Real.cosh (η * (R - R0)))⁻¹ : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((η ^ 2 * |ω''| * T2 : ℝ) : ℂ)) :=
  rfl

/-- Erratum counterexample for Equation (`sol1d`) (`fluid14.tex`, line 1182): with the printed
phase $\exp(+i\eta^2|\omega''|T_2)$, the 1D NLS residual equals
$-\frac{3}{2}\eta^2|\omega''|A_{\mathrm{sol}}^{\mathrm{paper}} \ne 0$. -/
theorem erratum_eq_sol1d_phase_residual {ω'' γ η : ℝ} (hω : ω'' < 0) (hγ : γ < 0)
    (hη : η ≠ 0) (R0 R T2 : ℝ) :
    nls1DOp ω'' γ (paperBrightSoliton1D ω'' γ η R0) R T2 =
      ((-((3 / 2 : ℝ) * η ^ 2 * |ω''|) : ℝ) : ℂ) *
        paperBrightSoliton1D ω'' γ η R0 R T2 ∧
      nls1DOp ω'' γ (paperBrightSoliton1D ω'' γ η R0) R T2 ≠ 0 := by
  have h_eq : paperBrightSoliton1D ω'' γ η R0 =
      fun r t ↦ ((Real.sqrt (|ω''| / |γ|) * η * (Real.cosh (η * (r - R0)))⁻¹ : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((η ^ 2 * |ω''|) * t : ℝ) : ℂ)) := by
    ext r t; simp [paperBrightSoliton1D_apply]
  have h_res : nls1DOp ω'' γ (paperBrightSoliton1D ω'' γ η R0) R T2 =
      ((-((3 / 2 : ℝ) * η ^ 2 * |ω''|) : ℝ) : ℂ) *
        paperBrightSoliton1D ω'' γ η R0 R T2 := by
    rw [h_eq, sech_phase_nls1D_eval]
    have h_gc : (γ : ℂ) * (Real.sqrt (|ω''| / |γ|) : ℂ) ^ 2 = (ω'' : ℂ) := by
      exact_mod_cast gamma_mul_sqrt_ratio_sq hω hγ
    rw [h_gc, abs_of_neg hω]
    push_cast; ring
  refine ⟨h_res, ?_⟩
  rw [h_res, paperBrightSoliton1D_apply]
  have hc_pos : 0 < Real.sqrt (|ω''| / |γ|) :=
    Real.sqrt_pos.mpr (div_pos (abs_pos.mpr hω.ne) (abs_pos.mpr hγ.ne))
  have hs_ne : (Real.cosh (η * (R - R0)))⁻¹ ≠ 0 := inv_ne_zero (Real.cosh_pos _).ne'
  have h_abs_pos : 0 < |ω''| := abs_pos.mpr hω.ne
  refine mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hη)) h_abs_pos.ne')))
    (mul_ne_zero
      (Complex.ofReal_ne_zero.mpr (mul_ne_zero (mul_ne_zero hc_pos.ne' hη) hs_ne))
      (Complex.exp_ne_zero _))

/-! ### Exact 1D Peregrine rational rogue wave -/

private noncomputable def peregrineCore (X T : ℝ) : ℂ :=
  1 - 4 * (1 - 2 * Complex.I * (T : ℂ)) / ((1 + 4 * X ^ 2 + 4 * T ^ 2 : ℝ) : ℂ)

private lemma peregrine_denom_pos (X T : ℝ) : 0 < 1 + 4 * X ^ 2 + 4 * T ^ 2 := by positivity

private lemma peregrine_denom_complex_ne (X T : ℝ) :
    ((1 + 4 * X ^ 2 + 4 * T ^ 2 : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (peregrine_denom_pos X T).ne'

private lemma hasDerivAt_peregrineCore_space (X T : ℝ) :
    HasDerivAt (fun x ↦ peregrineCore x T)
      ((32 * (X : ℂ) * (1 - 2 * Complex.I * (T : ℂ))) /
        ((1 + 4 * X ^ 2 + 4 * T ^ 2 : ℝ) : ℂ) ^ 2) X := by
  let C : ℂ := 4 * (1 - 2 * Complex.I * (T : ℂ))
  have hd : HasDerivAt (fun x : ℝ ↦ ((1 + 4 * x ^ 2 + 4 * T ^ 2 : ℝ) : ℂ))
      ((8 * X : ℝ) : ℂ) X := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + 4 * x ^ 2 + 4 * T ^ 2) (8 * X) X := by
      convert (((hasDerivAt_pow 2 X).const_mul 4).const_add 1).add_const (4 * T ^ 2) using 1
      ring
    exact h1.ofReal_comp
  have h_eq : (fun x ↦ peregrineCore x T) =
      fun x ↦ 1 - C * (((1 + 4 * x ^ 2 + 4 * T ^ 2 : ℝ) : ℂ))⁻¹ := by
    ext x; simp [peregrineCore, C, div_eq_mul_inv]
  rw [h_eq]
  convert ((hd.inv (peregrine_denom_complex_ne X T)).const_mul C).const_sub (1 : ℂ) using 1
  simp only [C]; push_cast; ring

private lemma hasDerivAt_second_peregrineCore_space (X T : ℝ) :
    HasDerivAt (fun x ↦ deriv (fun x' ↦ peregrineCore x' T) x)
      ((32 * (1 - 2 * Complex.I * (T : ℂ)) * ((1 + 4 * X ^ 2 + 4 * T ^ 2 : ℝ) : ℂ) -
        512 * (X : ℂ) ^ 2 * (1 - 2 * Complex.I * (T : ℂ))) /
        ((1 + 4 * X ^ 2 + 4 * T ^ 2 : ℝ) : ℂ) ^ 3) X := by
  have h_eq : (fun x ↦ deriv (fun x' ↦ peregrineCore x' T) x) =
      fun x : ℝ ↦ (32 * (x : ℂ) * (1 - 2 * Complex.I * (T : ℂ))) /
        ((1 + 4 * x ^ 2 + 4 * T ^ 2 : ℝ) : ℂ) ^ 2 := by
    ext x; exact (hasDerivAt_peregrineCore_space x T).deriv
  rw [h_eq]
  have h_num : HasDerivAt (fun x : ℝ ↦ 32 * (x : ℂ) * (1 - 2 * Complex.I * (T : ℂ)))
      (32 * (1 - 2 * Complex.I * (T : ℂ))) X := by
    simpa using ((hasDerivAt_id X).ofReal_comp.const_mul 32).mul_const _
  have hd : HasDerivAt (fun x : ℝ ↦ ((1 + 4 * x ^ 2 + 4 * T ^ 2 : ℝ) : ℂ))
      ((8 * X : ℝ) : ℂ) X := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + 4 * x ^ 2 + 4 * T ^ 2) (8 * X) X := by
      convert (((hasDerivAt_pow 2 X).const_mul 4).const_add 1).add_const (4 * T ^ 2) using 1
      ring
    exact h1.ofReal_comp
  have h_div := h_num.div (hd.pow 2) (pow_ne_zero 2 (peregrine_denom_complex_ne X T))
  have h_fn : (fun x : ℝ ↦ 32 * (x : ℂ) * (1 - 2 * Complex.I * (T : ℂ))) /
      ((fun x : ℝ ↦ ((1 + 4 * x ^ 2 + 4 * T ^ 2 : ℝ) : ℂ)) ^ 2) =
      fun x : ℝ ↦ 32 * (x : ℂ) * (1 - 2 * Complex.I * (T : ℂ)) /
        ((1 + 4 * x ^ 2 + 4 * T ^ 2 : ℝ) : ℂ) ^ 2 := rfl
  rw [h_fn] at h_div
  convert h_div using 1
  set D : ℂ := ((1 + 4 * X ^ 2 + 4 * T ^ 2 : ℝ) : ℂ)
  have hD_ne : D ≠ 0 := peregrine_denom_complex_ne X T
  change _ = (32 * (1 - 2 * Complex.I * (T : ℂ)) * D ^ 2 -
    32 * (X : ℂ) * (1 - 2 * Complex.I * (T : ℂ)) *
      (2 * D ^ (2 - 1) * ((8 * X : ℝ) : ℂ))) / (D ^ 2) ^ 2
  push_cast; field_simp; ring

private lemma hasDerivAt_peregrineCore_time (X T : ℝ) :
    HasDerivAt (fun t ↦ peregrineCore X t)
      (((8 * Complex.I * ((1 + 4 * X ^ 2 + 4 * T ^ 2 : ℝ) : ℂ) +
        32 * (T : ℂ) * (1 - 2 * Complex.I * (T : ℂ))) /
        ((1 + 4 * X ^ 2 + 4 * T ^ 2 : ℝ) : ℂ) ^ 2)) T := by
  have h_num : HasDerivAt (fun t : ℝ ↦ 4 * (1 - 2 * Complex.I * (t : ℂ)))
      (-(8 * Complex.I)) T := by
    have h_of : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 T := by
      simpa using (hasDerivAt_id T).ofReal_comp
    convert ((h_of.const_mul (2 * Complex.I)).const_sub 1).const_mul 4 using 1; ring
  have h_den : HasDerivAt (fun t : ℝ ↦ ((1 + 4 * X ^ 2 + 4 * t ^ 2 : ℝ) : ℂ))
      ((8 * T : ℝ) : ℂ) T := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + 4 * X ^ 2 + 4 * t ^ 2) (8 * T) T := by
      convert ((hasDerivAt_pow 2 T).const_mul 4).const_add (1 + 4 * X ^ 2) using 1
      ring
    exact h1.ofReal_comp
  have h_div := (h_num.div h_den (peregrine_denom_complex_ne X T)).const_sub (1 : ℂ)
  have h_fn : (fun t : ℝ ↦ (1 : ℂ) -
      ((fun s : ℝ ↦ 4 * (1 - 2 * Complex.I * (s : ℂ))) /
        fun s : ℝ ↦ ((1 + 4 * X ^ 2 + 4 * s ^ 2 : ℝ) : ℂ)) t) =
      fun t ↦ peregrineCore X t := rfl
  rw [h_fn] at h_div
  convert h_div using 1
  have hd_ne := peregrine_denom_complex_ne X T
  field_simp; push_cast; ring

private lemma peregrineCore_pde (X T : ℝ) :
    -Complex.I * deriv (fun t ↦ peregrineCore X t) T - peregrineCore X T +
      (1 / 2 : ℂ) * deriv (fun x ↦ deriv (fun x' ↦ peregrineCore x' T) x) X +
      ((‖peregrineCore X T‖ ^ 2 : ℝ) : ℂ) * peregrineCore X T = 0 := by
  rw [(hasDerivAt_peregrineCore_time X T).deriv,
    (hasDerivAt_second_peregrineCore_space X T).deriv]
  set D : ℝ := 1 + 4 * X ^ 2 + 4 * T ^ 2
  have hD_ne : (D : ℂ) ≠ 0 := peregrine_denom_complex_ne X T
  have hD_cast : (D : ℂ) = 1 + 4 * (X : ℂ) ^ 2 + 4 * (T : ℂ) ^ 2 := by
    simp only [D]; push_cast; ring
  have h_core : peregrineCore X T =
      (((4 * X ^ 2 + 4 * T ^ 2 - 3 : ℝ) : ℂ) + 8 * Complex.I * (T : ℂ)) / (D : ℂ) := by
    change 1 - 4 * (1 - 2 * Complex.I * (T : ℂ)) / (D : ℂ) = _
    field_simp; rw [hD_cast]; push_cast; ring
  have h_norm : ((‖peregrineCore X T‖ ^ 2 : ℝ) : ℂ) =
      (((4 * X ^ 2 + 4 * T ^ 2 - 3) ^ 2 + 64 * T ^ 2 : ℝ) : ℂ) / (D : ℂ) ^ 2 := by
    rw [h_core, norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have h_num_sq : ‖((4 * X ^ 2 + 4 * T ^ 2 - 3 : ℝ) : ℂ) + 8 * Complex.I * (T : ℂ)‖ ^ 2 =
        (4 * X ^ 2 + 4 * T ^ 2 - 3) ^ 2 + 64 * T ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq,
        show ((4 * X ^ 2 + 4 * T ^ 2 - 3 : ℝ) : ℂ) + 8 * Complex.I * (T : ℂ) =
          ((4 * X ^ 2 + 4 * T ^ 2 - 3 : ℝ) : ℂ) + ((8 * T : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.normSq_add_mul_I]
      ring
    rw [h_num_sq]; push_cast; rfl
  rw [h_norm, h_core]
  change -Complex.I *
      ((8 * Complex.I * (D : ℂ) + 32 * (T : ℂ) * (1 - 2 * Complex.I * (T : ℂ))) / (D : ℂ) ^ 2) -
      (((4 * X ^ 2 + 4 * T ^ 2 - 3 : ℝ) : ℂ) + 8 * Complex.I * (T : ℂ)) / (D : ℂ) +
      (1 / 2 : ℂ) * ((32 * (1 - 2 * Complex.I * (T : ℂ)) * (D : ℂ) -
        512 * (X : ℂ) ^ 2 * (1 - 2 * Complex.I * (T : ℂ))) / (D : ℂ) ^ 3) +
      (((4 * X ^ 2 + 4 * T ^ 2 - 3) ^ 2 + 64 * T ^ 2 : ℝ) : ℂ) / (D : ℂ) ^ 2 *
        ((((4 * X ^ 2 + 4 * T ^ 2 - 3 : ℝ) : ℂ) + 8 * Complex.I * (T : ℂ)) / (D : ℂ)) = 0
  field_simp
  rw [hD_cast]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Exact 1D Peregrine rational rogue wave for the focusing NLS ($\omega'' < 0, \gamma < 0$). -/
@[expose] noncomputable def peregrineSoliton1D (ω'' γ η R0 R T2 : ℝ) : ℂ :=
  ((Real.sqrt (|ω''| / |γ|) * η : ℝ) : ℂ) *
    (1 - 4 * (1 - 2 * Complex.I * (((η ^ 2 * |ω''| * T2 : ℝ) : ℂ))) /
      ((1 + 4 * (η * (R - R0)) ^ 2 + 4 * (η ^ 2 * |ω''| * T2) ^ 2 : ℝ) : ℂ)) *
    Complex.exp (-Complex.I * (((η ^ 2 * |ω''| * T2 : ℝ) : ℂ)))

/-- Unfolding lemma for `peregrineSoliton1D`. -/
theorem peregrineSoliton1D_def :
    peregrineSoliton1D = fun ω'' γ η R0 R T2 ↦
      ((Real.sqrt (|ω''| / |γ|) * η : ℝ) : ℂ) *
        (1 - 4 * (1 - 2 * Complex.I * (((η ^ 2 * |ω''| * T2 : ℝ) : ℂ))) /
          ((1 + 4 * (η * (R - R0)) ^ 2 + 4 * (η ^ 2 * |ω''| * T2) ^ 2 : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * (((η ^ 2 * |ω''| * T2 : ℝ) : ℂ))) :=
  rfl

/-- Evaluation lemma for `peregrineSoliton1D`. -/
@[simp]
theorem peregrineSoliton1D_apply (ω'' γ η R0 R T2 : ℝ) :
    peregrineSoliton1D ω'' γ η R0 R T2 =
      ((Real.sqrt (|ω''| / |γ|) * η : ℝ) : ℂ) *
        (1 - 4 * (1 - 2 * Complex.I * (((η ^ 2 * |ω''| * T2 : ℝ) : ℂ))) /
          ((1 + 4 * (η * (R - R0)) ^ 2 + 4 * (η ^ 2 * |ω''| * T2) ^ 2 : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * (((η ^ 2 * |ω''| * T2 : ℝ) : ℂ))) :=
  rfl

private lemma peregrineSoliton1D_eq_core (ω'' γ η R0 R T2 : ℝ) :
    peregrineSoliton1D ω'' γ η R0 R T2 =
      ((Real.sqrt (|ω''| / |γ|) * η : ℝ) : ℂ) *
        peregrineCore (η * (R - R0)) (η ^ 2 * |ω''| * T2) *
        Complex.exp (Complex.I * ((-(η ^ 2 * |ω''|) * T2 : ℝ) : ℂ)) := by
  simp only [peregrineSoliton1D_apply, peregrineCore]
  congr 2; push_cast; ring

private lemma hasDerivAt_peregrineSoliton1D_time (ω'' γ η R0 R T2 : ℝ) :
    HasDerivAt (fun t ↦ peregrineSoliton1D ω'' γ η R0 R t)
      (((Real.sqrt (|ω''| / |γ|) * η : ℝ) : ℂ) *
        ((((η ^ 2 * |ω''| : ℝ) : ℂ) *
          deriv (fun s ↦ peregrineCore (η * (R - R0)) s) (η ^ 2 * |ω''| * T2)) *
            Complex.exp (Complex.I * ((-(η ^ 2 * |ω''|) * T2 : ℝ) : ℂ)) +
          peregrineCore (η * (R - R0)) (η ^ 2 * |ω''| * T2) *
            (Complex.I * ((-(η ^ 2 * |ω''|) : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((-(η ^ 2 * |ω''|) * T2 : ℝ) : ℂ))))) T2 := by
  set X := η * (R - R0)
  set T := η ^ 2 * |ω''| * T2
  have h_fn : (fun t ↦ peregrineSoliton1D ω'' γ η R0 R t) =
      fun t ↦ ((Real.sqrt (|ω''| / |γ|) * η : ℝ) : ℂ) *
        (peregrineCore X (η ^ 2 * |ω''| * t) *
          Complex.exp (Complex.I * ((-(η ^ 2 * |ω''|) * t : ℝ) : ℂ))) := by
    ext t; rw [peregrineSoliton1D_eq_core]; ring
  rw [h_fn]
  have h_lin : HasDerivAt (fun t : ℝ ↦ η ^ 2 * |ω''| * t) (η ^ 2 * |ω''|) T2 := by
    simpa using (hasDerivAt_id T2).const_mul (η ^ 2 * |ω''|)
  have h_core_t : HasDerivAt (fun t ↦ peregrineCore X (η ^ 2 * |ω''| * t))
      (((η ^ 2 * |ω''| : ℝ) : ℂ) * deriv (fun s ↦ peregrineCore X s) T) T2 := by
    have hc := (hasDerivAt_peregrineCore_time X T).scomp T2 h_lin
    rw [← (hasDerivAt_peregrineCore_time X T).deriv] at hc
    exact hc.congr_deriv Complex.real_smul
  convert (h_core_t.mul (hasDerivAt_exp_phase (-(η ^ 2 * |ω''|)) T2)).const_mul
    ((Real.sqrt (|ω''| / |γ|) * η : ℝ) : ℂ) using 1

/-- The exact 1D Peregrine rational rogue wave solves the 1D NLS equation when
$\omega'' < 0$ and $\gamma < 0$. -/
theorem peregrineSoliton1D_solves_nls1D {ω'' γ : ℝ} (hω : ω'' < 0) (hγ : γ < 0)
    (η R0 R T2 : ℝ) :
    nls1DOp ω'' γ (peregrineSoliton1D ω'' γ η R0) R T2 = 0 := by
  set c := Real.sqrt (|ω''| / |γ|)
  set X := η * (R - R0)
  set T := η ^ 2 * |ω''| * T2
  set z := Complex.exp (Complex.I * ((-(η ^ 2 * |ω''|) * T2 : ℝ) : ℂ))
  have ht := (hasDerivAt_peregrineSoliton1D_time ω'' γ η R0 R T2).deriv
  have hr2 : deriv (fun r ↦ deriv (fun r' ↦ peregrineSoliton1D ω'' γ η R0 r' T2) r) R =
      ((c * η ^ 3 : ℝ) : ℂ) * deriv (fun x ↦ deriv (fun x' ↦ peregrineCore x' T) x) X * z := by
    have h_d1 : ∀ r : ℝ, HasDerivAt (fun r' ↦ peregrineSoliton1D ω'' γ η R0 r' T2)
        (((c * η ^ 2 : ℝ) : ℂ) * deriv (fun x ↦ peregrineCore x T) (η * (r - R0)) * z) r := by
      intro r
      have h_fn : (fun r' ↦ peregrineSoliton1D ω'' γ η R0 r' T2) =
          fun r' ↦ (((c * η : ℝ) : ℂ) * z) * peregrineCore (η * (r' - R0)) T := by
        ext r'; rw [peregrineSoliton1D_eq_core]; ring
      rw [h_fn]
      have hc := ((hasDerivAt_peregrineCore_space (η * (r - R0)) T).scomp r
        (hasDerivAt_affine η R0 r)).const_mul (((c * η : ℝ) : ℂ) * z)
      rw [← (hasDerivAt_peregrineCore_space (η * (r - R0)) T).deriv] at hc
      refine hc.congr_deriv ?_
      rw [Complex.real_smul]; push_cast; ring
    have h_eq : (fun r ↦ deriv (fun r' ↦ peregrineSoliton1D ω'' γ η R0 r' T2) r) =
        fun r ↦ (((c * η ^ 2 : ℝ) : ℂ) * z) *
          deriv (fun x ↦ peregrineCore x T) (η * (r - R0)) := by
      ext r; rw [(h_d1 r).deriv]; ring
    rw [h_eq]
    have hd2 := ((hasDerivAt_second_peregrineCore_space X T).scomp R
      (hasDerivAt_affine η R0 R)).const_mul (((c * η ^ 2 : ℝ) : ℂ) * z)
    rw [← (hasDerivAt_second_peregrineCore_space X T).deriv] at hd2
    have h_fn2 : (fun y ↦ (((c * η ^ 2 : ℝ) : ℂ) * z) *
        ((fun x ↦ deriv (fun x' ↦ peregrineCore x' T) x) ∘ fun x ↦ η * (x - R0)) y) =
        fun r ↦ (((c * η ^ 2 : ℝ) : ℂ) * z) * deriv (fun x ↦ peregrineCore x T) (η * (r - R0)) :=
      rfl
    rw [← h_fn2, hd2.deriv, Complex.real_smul]
    push_cast; ring
  have hnorm : ‖peregrineSoliton1D ω'' γ η R0 R T2‖ ^ 2 =
      c ^ 2 * η ^ 2 * ‖peregrineCore X T‖ ^ 2 := by
    rw [peregrineSoliton1D_eq_core, norm_mul, norm_mul, norm_exp_I_mul_ofReal, mul_one,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [nls1DOp_apply, ht, hr2, hnorm, peregrineSoliton1D_eq_core]
  have h_gc : (γ : ℂ) * (c : ℂ) ^ 2 = (ω'' : ℂ) := by
    exact_mod_cast gamma_mul_sqrt_ratio_sq hω hγ
  have h_pde := peregrineCore_pde X T
  have h_abs_ω : |ω''| = -ω'' := abs_of_neg hω
  change Complex.I * (((c * η : ℝ) : ℂ) *
        ((((η ^ 2 * |ω''| : ℝ) : ℂ) * deriv (fun s ↦ peregrineCore X s) T) * z +
          peregrineCore X T * (Complex.I * ((-(η ^ 2 * |ω''|) : ℝ) : ℂ) * z))) +
      ((ω'' / 2 : ℝ) : ℂ) *
        (((c * η ^ 3 : ℝ) : ℂ) * deriv (fun x ↦ deriv (fun x' ↦ peregrineCore x' T) x) X * z) +
      (γ : ℂ) * ((c ^ 2 * η ^ 2 * ‖peregrineCore X T‖ ^ 2 : ℝ) : ℂ) *
        (((c * η : ℝ) : ℂ) * peregrineCore X T * z) = 0
  rw [h_abs_ω]
  simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div,
    Complex.ofReal_ofNat]
  have h_norm_sq : ((‖peregrineCore X T‖ ^ 2 : ℝ) : ℂ) = (‖peregrineCore X T‖ : ℂ) ^ 2 :=
    Complex.ofReal_pow _ 2
  rw [h_norm_sq] at h_pde
  linear_combination
    ((c : ℂ) * (η : ℂ) ^ 3 * (ω'' : ℂ) * z) * h_pde +
    ((c : ℂ) * (η : ℂ) ^ 3 * (ω'' : ℂ) * peregrineCore X T * z) * Complex.I_sq +
    ((c : ℂ) * (η : ℂ) ^ 3 * ((‖peregrineCore X T‖ : ℂ) ^ 2) *
      peregrineCore X T * z) * h_gc

/-- For every carrier wavenumber in the nonlinear instability band $1 < |k| < \alpha$, the exact
1D Peregrine rogue wave built from `omegaSecondDeriv k` and `gammaCoeff k` solves the 1D NLS
equation (`lines 1117–1118`, `RW`). -/
theorem peregrineSoliton1D_solves_paperNLS1D {k : ℝ} (hk1 : 1 < |k|) (hk2 : |k| < miAlpha)
    (η R0 R T2 : ℝ) :
    nls1DOp (omegaSecondDeriv k) (gammaCoeff k)
      (peregrineSoliton1D (omegaSecondDeriv k) (gammaCoeff k) η R0) R T2 = 0 := by
  obtain ⟨hω, hγ, _⟩ := dispersionNonlinearityRatio_pos_on_band hk1 hk2
  exact peregrineSoliton1D_solves_nls1D hω hγ η R0 R T2

/-- Peak amplification of the Peregrine rogue wave at $(R_0, 0)$: three times the background
amplitude. -/
theorem peregrineSoliton1D_peak_norm (ω'' γ η R0 : ℝ) :
    ‖peregrineSoliton1D ω'' γ η R0 R0 0‖ = 3 * |η| * Real.sqrt (|ω''| / |γ|) := by
  have h_val : peregrineSoliton1D ω'' γ η R0 R0 0 =
      ((-3 * Real.sqrt (|ω''| / |γ|) * η : ℝ) : ℂ) := by
    simp only [peregrineSoliton1D_apply, sub_self, mul_zero, zero_pow (by norm_num : 2 ≠ 0),
      add_zero, Complex.ofReal_zero, sub_zero, mul_one, Complex.ofReal_one, div_one,
      Complex.exp_zero]
    push_cast; ring
  rw [h_val, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
    abs_of_nonneg (by norm_num), abs_of_nonneg (Real.sqrt_nonneg _)]
  ring

private lemma peregrineCore_norm_sub_one_le (X T : ℝ) :
    ‖peregrineCore X T - 1‖ ≤ 4 / Real.sqrt (1 + 4 * X ^ 2 + 4 * T ^ 2) := by
  have hD_pos : 0 < 1 + 4 * X ^ 2 + 4 * T ^ 2 := peregrine_denom_pos X T
  have h_sub : peregrineCore X T - 1 =
      -(4 * (1 - 2 * Complex.I * (T : ℂ))) / ((1 + 4 * X ^ 2 + 4 * T ^ 2 : ℝ) : ℂ) := by
    simp only [peregrineCore]; ring
  rw [h_sub, norm_div, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hD_pos,
    show ‖(4 : ℂ)‖ = 4 by norm_num]
  have h_num_le : ‖(1 : ℂ) - 2 * Complex.I * (T : ℂ)‖ ≤
      Real.sqrt (1 + 4 * X ^ 2 + 4 * T ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
      show (1 : ℂ) - 2 * Complex.I * (T : ℂ) = (1 : ℝ) + ((-2 * T : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.normSq_add_mul_I]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg X])
  calc
    4 * ‖(1 : ℂ) - 2 * Complex.I * (T : ℂ)‖ / (1 + 4 * X ^ 2 + 4 * T ^ 2)
      ≤ 4 * Real.sqrt (1 + 4 * X ^ 2 + 4 * T ^ 2) / (1 + 4 * X ^ 2 + 4 * T ^ 2) := by gcongr
    _ = 4 / Real.sqrt (1 + 4 * X ^ 2 + 4 * T ^ 2) := by
      have hs_ne : Real.sqrt (1 + 4 * X ^ 2 + 4 * T ^ 2) ≠ 0 :=
        (Real.sqrt_pos.mpr hD_pos).ne'
      conv_lhs => rhs; rw [← Real.sq_sqrt hD_pos.le, sq]
      field_simp

private lemma peregrineSoliton1D_norm_eq_mul_core (ω'' γ η R0 R T2 : ℝ) :
    ‖peregrineSoliton1D ω'' γ η R0 R T2‖ =
      |η| * Real.sqrt (|ω''| / |γ|) *
        ‖peregrineCore (η * (R - R0)) (η ^ 2 * |ω''| * T2)‖ := by
  rw [peregrineSoliton1D_eq_core, norm_mul, norm_mul, norm_exp_I_mul_ofReal, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  ring

/-- Algebraic decay bound for the Peregrine rogue wave amplitude around its constant background
(`line 1220–1221`). -/
theorem peregrineSoliton1D_algebraic_decay (ω'' γ η R0 R T2 : ℝ) :
    |‖peregrineSoliton1D ω'' γ η R0 R T2‖ - |η| * Real.sqrt (|ω''| / |γ|)| ≤
      4 * (|η| * Real.sqrt (|ω''| / |γ|)) /
        Real.sqrt (1 + 4 * (η * (R - R0)) ^ 2 + 4 * (η ^ 2 * |ω''| * T2) ^ 2) := by
  set B := |η| * Real.sqrt (|ω''| / |γ|)
  have hB : 0 ≤ B := by positivity
  rw [peregrineSoliton1D_norm_eq_mul_core, show B * ‖peregrineCore (η * (R - R0))
    (η ^ 2 * |ω''| * T2)‖ - B = B * (‖peregrineCore (η * (R - R0))
    (η ^ 2 * |ω''| * T2)‖ - 1) by ring, abs_mul, abs_of_nonneg hB]
  have h1 := (abs_norm_sub_norm_le (peregrineCore (η * (R - R0)) (η ^ 2 * |ω''| * T2)) 1).trans
    (peregrineCore_norm_sub_one_le (η * (R - R0)) (η ^ 2 * |ω''| * T2))
  rw [norm_one] at h1
  calc
    B * |‖peregrineCore (η * (R - R0)) (η ^ 2 * |ω''| * T2)‖ - 1|
      ≤ B * (4 / Real.sqrt (1 + 4 * (η * (R - R0)) ^ 2 + 4 * (η ^ 2 * |ω''| * T2) ^ 2)) :=
        mul_le_mul_of_nonneg_left h1 hB
    _ = 4 * B / Real.sqrt (1 + 4 * (η * (R - R0)) ^ 2 + 4 * (η ^ 2 * |ω''| * T2) ^ 2) := by
        ring

private lemma tendsto_norm_peregrineCore_of_tendsto_denom {X T : ℝ → ℝ}
    (h_den : Tendsto (fun s ↦ Real.sqrt (1 + 4 * (X s) ^ 2 + 4 * (T s) ^ 2)) (cocompact ℝ) atTop) :
    Tendsto (fun s ↦ ‖peregrineCore (X s) (T s)‖) (cocompact ℝ) (nhds 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (f := fun s ↦ ‖‖peregrineCore (X s) (T s)‖ - 1‖)
    (g := fun s ↦ 4 / Real.sqrt (1 + 4 * (X s) ^ 2 + 4 * (T s) ^ 2))
    (fun _ ↦ norm_nonneg _) (fun s ↦ ?_) (tendsto_const_nhds.div_atTop h_den)
  have h := (abs_norm_sub_norm_le (peregrineCore (X s) (T s)) 1).trans
    (peregrineCore_norm_sub_one_le (X s) (T s))
  rw [Real.norm_eq_abs]
  simpa using h

/-- Spatial algebraic localization of the Peregrine rogue wave: as $|R| \to \infty$ for fixed
$T_2$, $\|A_{\mathrm{RW}}(R, T_2)\| \to |\eta|\sqrt{|\omega''|/|\gamma|}$. -/
theorem peregrineSoliton1D_tendsto_space (ω'' γ η R0 T2 : ℝ) :
    Tendsto (fun R ↦ ‖peregrineSoliton1D ω'' γ η R0 R T2‖)
      (cocompact ℝ) (nhds (|η| * Real.sqrt (|ω''| / |γ|))) := by
  by_cases hη : η = 0
  · subst hη; simp
  simp_rw [peregrineSoliton1D_norm_eq_mul_core]
  suffices h_core : Tendsto
      (fun R ↦ ‖peregrineCore (η * (R - R0)) (η ^ 2 * |ω''| * T2)‖) (cocompact ℝ) (nhds 1) by
    simpa using h_core.const_mul (|η| * Real.sqrt (|ω''| / |γ|))
  refine tendsto_norm_peregrineCore_of_tendsto_denom (Real.tendsto_sqrt_atTop.comp ?_)
  have h_sub_cocomp : Tendsto (fun R : ℝ ↦ R - R0) (cocompact ℝ) (cocompact ℝ) :=
    (Homeomorph.subRight R0).isClosedEmbedding.tendsto_cocompact
  have h_quad : Tendsto (fun R : ℝ ↦ 4 * η ^ 2 * |R - R0| ^ 2) (cocompact ℝ) atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0) |>.comp
      (tendsto_norm_cocompact_atTop.comp h_sub_cocomp)).const_mul_atTop (by positivity)
  convert h_quad.atTop_add (tendsto_const_nhds (x := 1 + 4 * (η ^ 2 * |ω''| * T2) ^ 2)) using 1
  ext R; rw [sq_abs]; ring

/-- Temporal algebraic localization of the Peregrine rogue wave: as $|T_2| \to \infty$ for fixed
$R$ (with $\omega'' < 0$), $\|A_{\mathrm{RW}}(R, T_2)\| \to |\eta|\sqrt{|\omega''|/|\gamma|}$. -/
theorem peregrineSoliton1D_tendsto_time {ω'' : ℝ} (hω : ω'' < 0) (γ η R0 R : ℝ) :
    Tendsto (fun T2 ↦ ‖peregrineSoliton1D ω'' γ η R0 R T2‖)
      (cocompact ℝ) (nhds (|η| * Real.sqrt (|ω''| / |γ|))) := by
  by_cases hη : η = 0
  · subst hη; simp
  simp_rw [peregrineSoliton1D_norm_eq_mul_core]
  suffices h_core : Tendsto
      (fun T2 ↦ ‖peregrineCore (η * (R - R0)) (η ^ 2 * |ω''| * T2)‖) (cocompact ℝ) (nhds 1) by
    simpa using h_core.const_mul (|η| * Real.sqrt (|ω''| / |γ|))
  refine tendsto_norm_peregrineCore_of_tendsto_denom (Real.tendsto_sqrt_atTop.comp ?_)
  have h_abs_ω : 0 < |ω''| := abs_pos.mpr hω.ne
  have h_quad : Tendsto (fun T2 : ℝ ↦ 4 * (η ^ 2 * |ω''|) ^ 2 * |T2| ^ 2) (cocompact ℝ) atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0) |>.comp
      tendsto_norm_cocompact_atTop).const_mul_atTop (by positivity)
  convert h_quad.atTop_add (tendsto_const_nhds (x := 1 + 4 * (η * (R - R0)) ^ 2)) using 1
  ext T2; rw [sq_abs]; ring

/-- Formula printed in Equation (`RW`) (`fluid14.tex`, lines 1199–1201) with positive signs in
$4(1 + 2i\eta^2|\omega''|T_2)$ and $\exp(+i\eta^2|\omega''|T_2)$. -/
@[expose] noncomputable def paperPeregrineSoliton1D (ω'' γ η R0 R T2 : ℝ) : ℂ :=
  ((Real.sqrt (|ω''| / |γ|) * η : ℝ) : ℂ) *
    (1 - 4 * (1 + 2 * Complex.I * (((η ^ 2 * |ω''| * T2 : ℝ) : ℂ))) /
      ((1 + 4 * (η * (R - R0)) ^ 2 + 4 * (η ^ 2 * |ω''| * T2) ^ 2 : ℝ) : ℂ)) *
    Complex.exp (Complex.I * (((η ^ 2 * |ω''| * T2 : ℝ) : ℂ)))

/-- Unfolding lemma for `paperPeregrineSoliton1D`. -/
theorem paperPeregrineSoliton1D_def :
    paperPeregrineSoliton1D = fun ω'' γ η R0 R T2 ↦
      ((Real.sqrt (|ω''| / |γ|) * η : ℝ) : ℂ) *
        (1 - 4 * (1 + 2 * Complex.I * (((η ^ 2 * |ω''| * T2 : ℝ) : ℂ))) /
          ((1 + 4 * (η * (R - R0)) ^ 2 + 4 * (η ^ 2 * |ω''| * T2) ^ 2 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (((η ^ 2 * |ω''| * T2 : ℝ) : ℂ))) :=
  rfl

/-- Evaluation lemma for `paperPeregrineSoliton1D`. -/
@[simp]
theorem paperPeregrineSoliton1D_apply (ω'' γ η R0 R T2 : ℝ) :
    paperPeregrineSoliton1D ω'' γ η R0 R T2 =
      ((Real.sqrt (|ω''| / |γ|) * η : ℝ) : ℂ) *
        (1 - 4 * (1 + 2 * Complex.I * (((η ^ 2 * |ω''| * T2 : ℝ) : ℂ))) /
          ((1 + 4 * (η * (R - R0)) ^ 2 + 4 * (η ^ 2 * |ω''| * T2) ^ 2 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (((η ^ 2 * |ω''| * T2 : ℝ) : ℂ))) :=
  rfl

/-- Erratum counterexample for Equation (`RW`) (`fluid14.tex`, lines 1199–1201): at $(R_0, 0)$, the
printed formula yields a nonzero 1D NLS residual
$22\eta^3|\omega''|\sqrt{|\omega''|/|\gamma|} \ne 0$. -/
theorem erratum_eq_rw_signs_residual {ω'' γ η : ℝ} (hω : ω'' < 0) (hγ : γ < 0)
    (hη : η ≠ 0) (R0 : ℝ) :
    nls1DOp ω'' γ (paperPeregrineSoliton1D ω'' γ η R0) R0 0 =
      ((22 * η ^ 3 * |ω''| * Real.sqrt (|ω''| / |γ|) : ℝ) : ℂ) ∧
      nls1DOp ω'' γ (paperPeregrineSoliton1D ω'' γ η R0) R0 0 ≠ 0 := by
  set c := Real.sqrt (|ω''| / |γ|)
  have h_conj : ∀ r t, paperPeregrineSoliton1D ω'' γ η R0 r t =
      peregrineSoliton1D ω'' γ η R0 r (-t) := by
    intro r t; simp only [paperPeregrineSoliton1D_apply, peregrineSoliton1D_apply]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl ?_) ?_
    · congr 2
      · congr 1; push_cast; ring
      · push_cast; ring
    · congr 1; push_cast; ring
  have hd0 := hasDerivAt_peregrineSoliton1D_time ω'' γ η R0 R0 0
  have ht0 : deriv (fun t ↦ peregrineSoliton1D ω'' γ η R0 R0 t) 0 =
      11 * Complex.I * ((η ^ 3 * |ω''| * c : ℝ) : ℂ) := by
    rw [hd0.deriv]
    have h_dcore : deriv (fun s ↦ peregrineCore 0 s) 0 = 8 * Complex.I := by
      rw [(hasDerivAt_peregrineCore_time 0 0).deriv]; simp
    have h_core0 : peregrineCore 0 0 = -3 := by simp [peregrineCore]; norm_num
    rw [sub_self, mul_zero, mul_zero, h_dcore, h_core0]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    push_cast; ring
  have ht : deriv (fun t ↦ paperPeregrineSoliton1D ω'' γ η R0 R0 t) 0 =
      -deriv (fun t ↦ peregrineSoliton1D ω'' γ η R0 R0 t) 0 := by
    have h_fn : (fun t ↦ paperPeregrineSoliton1D ω'' γ η R0 R0 t) =
        (fun t ↦ peregrineSoliton1D ω'' γ η R0 R0 t) ∘ Neg.neg := funext (h_conj R0)
    rw [h_fn, deriv.scomp (0 : ℝ) (by rw [neg_zero]; exact hd0.differentiableAt)
      (hasDerivAt_neg (0 : ℝ)).differentiableAt]
    simp
  have hr2 : deriv (fun r ↦ deriv (fun r' ↦ paperPeregrineSoliton1D ω'' γ η R0 r' 0) r) R0 =
      deriv (fun r ↦ deriv (fun r' ↦ peregrineSoliton1D ω'' γ η R0 r' 0) r) R0 := by
    have h_fn : (fun r ↦ paperPeregrineSoliton1D ω'' γ η R0 r 0) =
        fun r ↦ peregrineSoliton1D ω'' γ η R0 r 0 := funext fun r ↦ by simp
    rw [h_fn]
  have h_res : nls1DOp ω'' γ (paperPeregrineSoliton1D ω'' γ η R0) R0 0 =
      ((22 * η ^ 3 * |ω''| * Real.sqrt (|ω''| / |γ|) : ℝ) : ℂ) := by
    have h_diff : nls1DOp ω'' γ (paperPeregrineSoliton1D ω'' γ η R0) R0 0 -
        nls1DOp ω'' γ (peregrineSoliton1D ω'' γ η R0) R0 0 =
        Complex.I * (deriv (fun t ↦ paperPeregrineSoliton1D ω'' γ η R0 R0 t) 0 -
          deriv (fun t ↦ peregrineSoliton1D ω'' γ η R0 R0 t) 0) := by
      simp only [nls1DOp_apply, hr2, show paperPeregrineSoliton1D ω'' γ η R0 R0 0 =
        peregrineSoliton1D ω'' γ η R0 R0 0 by simp]
      ring
    rw [peregrineSoliton1D_solves_nls1D hω hγ η R0 R0 0, sub_zero, ht, ht0] at h_diff
    rw [h_diff]
    push_cast
    calc
      Complex.I *
          (-(11 * Complex.I * ((η : ℂ) ^ 3 * ((|ω''| : ℝ) : ℂ) * (c : ℂ))) -
            11 * Complex.I * ((η : ℂ) ^ 3 * ((|ω''| : ℝ) : ℂ) * (c : ℂ)))
        = -22 * (Complex.I * Complex.I) * ((η : ℂ) ^ 3 * ((|ω''| : ℝ) : ℂ) * (c : ℂ)) := by ring
      _ = 22 * (η : ℂ) ^ 3 * ((|ω''| : ℝ) : ℂ) * (c : ℂ) := by rw [Complex.I_mul_I]; ring
  refine ⟨h_res, ?_⟩
  rw [h_res, ne_eq, Complex.ofReal_eq_zero]
  have hc_pos : 0 < Real.sqrt (|ω''| / |γ|) :=
    Real.sqrt_pos.mpr (div_pos (abs_pos.mpr hω.ne) (abs_pos.mpr hγ.ne))
  have h_abs_pos : 0 < |ω''| := abs_pos.mpr hω.ne
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hη)) h_abs_pos.ne')
    hc_pos.ne'

end Papers.arxiv_2312_16577
