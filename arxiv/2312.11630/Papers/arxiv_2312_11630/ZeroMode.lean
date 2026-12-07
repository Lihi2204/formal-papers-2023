module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyriakos Destounis, Valentin Boyanov,
   Rodrigo Panosso Macedo, "Pseudospectrum of de Sitter black holes", arXiv:2312.11630 (v2),
   https://arxiv.org/abs/2312.11630v2, DOI: https://doi.org/10.1103/PhysRevD.109.044023. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_11630.WaveOperator
public import Papers.arxiv_2312_11630.Pseudospectrum
public import Papers.arxiv_2312_11630.KleinGordon
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Order.Filter.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.ParametricFDeriv

/-!
# Scalar `ℓ = 0` Zero Mode, Picone Energy Degeneracy, and Conservative `L₂ = 0` Analysis

Formalizes Sections 3.1.1 and 3.1.2 of Destounis, Boyanov, and Panosso Macedo, "Pseudospectrum
of de Sitter black holes" (`arXiv:2312.11630v2`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `potentialQ_zero_sds_eq`, `potentialQ_zero_sds_neg_at_chiL`, `potentialQ_zero_sds_pos_at_one`,
  `sdsSample_potentialQ_zero_sign_change`, `zeroModePair`,
  `deriv_metricP_deriv_zeroMode_sub_eq_zero`,
  `opL1_zeroMode_eq_zero`, `opL_zeroMode_eq_zero`, `opLZeroL2_zeroMode_eq_zero`,
  `kleinGordonStaticSpher_const_zeroMode`: `ℓ = 0` potential sign change and exact zero mode.
- `hasDerivAt_ellZero_picone`, `energyNormSq_ellZero_eq_weighted_sq`,
  `energyNormSq_nonneg_of_ell_zero`, `energyNormSq_eq_zero_iff_of_ell_zero`,
  `energyNormSq_zeroMode_eq_zero`, `hasDerivAt_zeroMode_primitive`, `zeroMode_eq320_eval_zero`,
  `zeroMode_eq320_deriv_ne`: Picone factorization, `ℓ = 0` kernel, and Eq. (320) primitive.
- `energyDomain`, `energyInner_eq_zero_of_zeroMode`, `energyGramMatrix`,
  `energyGramMatrix_isHermitian`, `energyGramMatrix_posSemidef_of_ell_zero`,
  `energyGramMatrix_singular_of_zeroMode`, `energyGramMatrix_posDef_of_ell_pos`: energy
  regularity submodule, zero-mode radical, singular `ℓ = 0` Gram matrix, and `ℓ ≥ 1` PosDef.
- `deterministicPertQ`, `energyNormSq_perturbation_zeroMode_pos`,
  `no_energyNorm_bound_potentialPertOp_ell_zero`, `discretized_invH_pert_norm_blowup`,
  `tendsto_inv_inducedEnergyNorm_zero`: unboundedness of `δL₁` on the `ℓ = 0` zero mode.
- `energyNormSq_opLZeroL2_deriv_zero`, `opLZeroL2_eigenvalue_real`,
  `energyNormSq_pos_of_eigenmode_ell_zero`, `opLZeroL2_nonzero_eigenmode_real_ell_zero`: energy
  conservation, real spectrum, and energy positivity for `ω ≠ 0` in the `L₂ = 0` truncation.
- `eq277_matrix_evolution_false`, `eq308_zero_mode_eq_false`: source discrepancy counterexamples.

## Source correspondence

Formalizes Sections 3.1.1–3.1.2 (`sec:zero mode`, `zero_mode equation`, `eq:zero mode`,
`eq:deterministic pertubations`, `sec:l0_selfadjoint`) of `arXiv:2312.11630v2`
(`dS_pseudospectrum.tex:275-399`).

## Formalization Notes

- Eq. (277) (`dS_pseudospectrum.tex:277`) writes `|⟨u, v⟩|_E = ⟨u|Ĥ|u⟩` with `u` in both slots;
  disproved by `eq277_matrix_evolution_false`.
- Eq. (308) (`dS_pseudospectrum.tex:308`) writes `(p φ₀')' - q₀ = 0`, omitting `φ₀` multiplying
  `q₀`; disproved on `sdsSample` at `χ = 1/2` by `eq308_zero_mode_eq_false` and corrected in
  `deriv_metricP_deriv_zeroMode_sub_eq_zero`.
- Eq. (320) (`dS_pseudospectrum.tex:320`) omits the `1/2` prefactor from `‖·‖_E^2`, drops the
  additive constant from `p(χ)/χ^3`, and writes reversed limits `|_{χ_h}^{χ_Λ}`; resolved in
  `hasDerivAt_zeroMode_primitive`, `zeroMode_eq320_eval_zero`, and `zeroMode_eq320_deriv_ne`.
-/

public section

noncomputable section

namespace Papers.arxiv_2312_11630

open Filter Matrix
open scoped ComplexOrder Interval Topology

/-! ## Local Regularity Helpers -/

private lemma contDiffAt_deriv_of_ge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {χ : ℝ} {m : ℕ} (hf : ContDiffAt ℝ (m + 1 : ℕ) f χ) :
    ContDiffAt ℝ m (deriv f) χ :=
  ((ContinuousLinearMap.apply ℝ E (1 : ℝ)).contDiff.contDiffAt).comp χ
    (hf.fderiv_right (m := m) (by norm_num))

private lemma continuousOn_of_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {s : Set ℝ} (hf : ∀ χ ∈ s, ContDiffAt ℝ 1 f χ) : ContinuousOn f s :=
  fun χ hχ ↦ (hf χ hχ).continuousAt.continuousWithinAt

private lemma continuousOn_deriv_of_contDiffAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {s : Set ℝ} (hf : ∀ χ ∈ s, ContDiffAt ℝ 1 f χ) :
    ContinuousOn (deriv f) s :=
  fun χ hχ ↦ (contDiffAt_deriv_of_ge (m := 0) (hf χ hχ)).continuousAt.continuousWithinAt

private lemma complex_star_mul_self (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.conj_mul']; norm_cast

private lemma hasDerivAt_norm_sq_complex {g : ℝ → ℂ} {g' : ℂ} {t : ℝ} (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ ‖g s‖ ^ 2) (2 * (star (g t) * g').re) t := by
  have hre : HasDerivAt (fun s ↦ Complex.reCLM (star (g s) * g s))
      (Complex.reCLM (star g' * g t + star (g t) * g')) t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hg.star.mul hg)
  have hfun : (fun s ↦ Complex.reCLM (star (g s) * g s)) = fun s ↦ ‖g s‖ ^ 2 := by
    ext s; rw [Complex.reCLM_apply, complex_star_mul_self, Complex.ofReal_re]
  rw [hfun] at hre
  have hconj : (star g' * g t).re = (star (g t) * g').re := by
    rw [← Complex.conj_re (star g' * g t), ← Complex.star_def, star_mul, star_star, mul_comm]
  refine hre.congr_deriv ?_
  rw [Complex.reCLM_apply, Complex.add_re, hconj, two_mul]

/-! ## 1. `ℓ = 0` Potential and Exact Zero Mode (`sec:zero mode`) -/

/-- Exact SdS formula for the `ℓ = 0` effective potential `q₀(χ)` (`eq:zero mode`). -/
theorem potentialQ_zero_sds_eq (p : SubextremalRNdS) (hrc : p.rc = 0) {χ : ℝ} (hχ : χ ≠ 0) :
    potentialQ p p.rh 0 χ = (p.rh ^ 2 * p.cosmConst / (3 * χ ^ 2)) *
      (-2 + χ ^ 3 * (1 + p.rL / p.rh) * (p.rL / p.rh)) := by
  have hq0 : p.chargeSq = 0 := p.chargeSq_eq_zero_iff.mpr hrc
  rw [potentialQ_apply, p.redshiftDeriv_apply, hq0, p.mass_def, p.cosmConst_def, hrc]
  field_simp [hχ, p.rh_ne_zero, p.denom_ne_zero]
  rw [p.denom_def, hrc]; norm_num; ring

/-- In Schwarzschild-de Sitter (`r_c = 0`), `q₀(χ_Λ) < 0` at the cosmological horizon. -/
theorem potentialQ_zero_sds_neg_at_chiL (p : SubextremalRNdS) (hrc : p.rc = 0) :
    potentialQ p p.rh 0 p.chiL < 0 := by
  rw [potentialQ_zero_sds_eq p hrc p.chiL_ne_zero, p.chiL_def]
  have hfac : 0 < p.rh ^ 2 * p.cosmConst / (3 * (p.rh / p.rL) ^ 2) :=
    div_pos (mul_pos (pow_pos p.rh_pos 2) p.cosmConst_pos)
      (mul_pos (by norm_num) (pow_pos (div_pos p.rh_pos p.rL_pos) 2))
  have hbr : -2 + (p.rh / p.rL) ^ 3 * (1 + p.rL / p.rh) * (p.rL / p.rh) =
      -((2 * p.rL + p.rh) * (p.rL - p.rh)) / p.rL ^ 2 := by
    field_simp [p.rh_ne_zero, p.rL_ne_zero]; ring
  have hnum : 0 < (2 * p.rL + p.rh) * (p.rL - p.rh) :=
    mul_pos (by linarith [p.rh_pos, p.rL_pos]) (sub_pos.mpr p.rh_lt_rL)
  rw [hbr]
  exact mul_neg_of_pos_of_neg hfac
    (div_neg_of_neg_of_pos (neg_neg_of_pos hnum) (pow_pos p.rL_pos 2))

/-- In Schwarzschild-de Sitter (`r_c = 0`), `0 < q₀(1)` at the event horizon. -/
theorem potentialQ_zero_sds_pos_at_one (p : SubextremalRNdS) (hrc : p.rc = 0) :
    0 < potentialQ p p.rh 0 1 := by
  rw [potentialQ_zero_sds_eq p hrc one_ne_zero]
  have hfac : 0 < p.rh ^ 2 * p.cosmConst / (3 * (1 : ℝ) ^ 2) :=
    div_pos (mul_pos (pow_pos p.rh_pos 2) p.cosmConst_pos) (by norm_num)
  have hbr : -2 + (1 : ℝ) ^ 3 * (1 + p.rL / p.rh) * (p.rL / p.rh) =
      (p.rL - p.rh) * (p.rL + 2 * p.rh) / p.rh ^ 2 := by
    field_simp [p.rh_ne_zero]; ring
  have hnum : 0 < (p.rL - p.rh) * (p.rL + 2 * p.rh) :=
    mul_pos (sub_pos.mpr p.rh_lt_rL) (by linarith [p.rh_pos, p.rL_pos])
  rw [hbr]; exact mul_pos hfac (div_pos hnum (pow_pos p.rh_pos 2))

/-- Concrete sign change of `q₀` on `[χ_Λ, 1]` for `sdsSample`. -/
theorem sdsSample_potentialQ_zero_sign_change :
    potentialQ sdsSample sdsSample.rh 0 sdsSample.chiL < 0 ∧
      0 < potentialQ sdsSample sdsSample.rh 0 1 :=
  ⟨potentialQ_zero_sds_neg_at_chiL sdsSample sdsSample_rc,
   potentialQ_zero_sds_pos_at_one sdsSample sdsSample_rc⟩

/-- Exact `ℓ = 0` hyperboloidal zero mode `u₀(χ) = (1/χ, 0)`. -/
def zeroModePair : (ℝ → ℂ) × (ℝ → ℂ) :=
  (fun χ : ℝ ↦ (χ : ℂ)⁻¹, fun _ ↦ 0)

theorem zeroModePair_def : zeroModePair = (fun χ : ℝ ↦ (χ : ℂ)⁻¹, fun _ ↦ 0) := by rfl

@[simp] theorem zeroModePair_fst : zeroModePair.1 = fun χ : ℝ ↦ (χ : ℂ)⁻¹ := by rfl

@[simp] theorem zeroModePair_snd : zeroModePair.2 = fun _ ↦ 0 := by rfl

private lemma hasDerivAt_complex_inv {χ : ℝ} (hχ : χ ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ (x : ℂ)⁻¹) (-((χ : ℂ) ^ 2)⁻¹) χ := by
  simpa [Function.comp_def] using
    (hasDerivAt_inv (Complex.ofReal_ne_zero.mpr hχ)).comp χ Complex.ofRealCLM.hasDerivAt

/-- Exact zero-mode spatial ODE identity `(p φ₀')' - q₀ φ₀ = 0` for all `p : SubextremalRNdS`,
any `lam : ℝ`, and all `χ ≠ 0`. -/
theorem deriv_metricP_deriv_zeroMode_sub_eq_zero (p : SubextremalRNdS) (lam : ℝ) {χ : ℝ}
    (hχ : χ ≠ 0) :
    deriv (fun x ↦ (p.metricP lam x : ℂ) * deriv (fun y : ℝ ↦ (y : ℂ)⁻¹) x) χ -
      (potentialQ p lam 0 χ : ℂ) * (χ : ℂ)⁻¹ = 0 := by
  have hev : (fun x ↦ (p.metricP lam x : ℂ) * deriv (fun y : ℝ ↦ (y : ℂ)⁻¹) x) =ᶠ[𝓝 χ]
      fun x ↦ -((lam / p.rh * p.redshift (p.rh / x) : ℝ) : ℂ) := by
    filter_upwards [eventually_ne_nhds hχ] with x hx
    rw [(hasDerivAt_complex_inv hx).deriv, p.metricP_eq_redshift lam hx]
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hx, p.rh_ne_zero]
  have hr_ne : p.rh / χ ≠ 0 := div_ne_zero p.rh_ne_zero hχ
  have hdiv : HasDerivAt (fun x : ℝ ↦ p.rh / x) (-(p.rh / χ ^ 2)) χ := by
    simpa [div_eq_mul_inv, neg_div] using (hasDerivAt_inv hχ).const_mul p.rh
  have hd : HasDerivAt (fun x ↦ -((lam / p.rh * p.redshift (p.rh / x) : ℝ) : ℂ))
      (-(((lam / p.rh * (p.redshiftDeriv (p.rh / χ) * -(p.rh / χ ^ 2)) : ℝ) : ℂ))) χ :=
    (((p.hasDerivAt_redshift hr_ne).comp χ hdiv).const_mul (lam / p.rh)).ofReal_comp.neg
  rw [hev.deriv_eq, hd.deriv, potentialQ_apply]
  push_cast; field_simp [Complex.ofReal_ne_zero.mpr hχ, p.rh_ne_zero]; ring

/-- `L₁` annihilates `φ₀(χ) = 1/χ` at `ℓ = 0` for all SdS and RNdS black holes. -/
theorem opL1_zeroMode_eq_zero (p : SubextremalRNdS) (lam : ℝ) {χ : ℝ} (hχ : χ ≠ 0) :
    opL1 p lam 0 (fun x : ℝ ↦ (x : ℂ)⁻¹) χ = 0 := by
  rw [opL1_apply, deriv_metricP_deriv_zeroMode_sub_eq_zero p lam hχ, mul_zero]

/-- `zeroModePair` lies in the kernel of `opL` at `ℓ = 0` for all `p : SubextremalRNdS`. -/
theorem opL_zeroMode_eq_zero (p : SubextremalRNdS) (lam : ℝ) {χ : ℝ} (hχ : χ ≠ 0) :
    (opL p lam 0 zeroModePair).1 χ = 0 ∧ (opL p lam 0 zeroModePair).2 χ = 0 := by
  refine ⟨by simp [opL_fst], ?_⟩
  simp [opL_snd, opL2_apply, opL1_zeroMode_eq_zero p lam hχ]

/-- `zeroModePair` lies in the kernel of `opLZeroL2` at `ℓ = 0` for all `p : SubextremalRNdS`. -/
theorem opLZeroL2_zeroMode_eq_zero (p : SubextremalRNdS) (lam : ℝ) {χ : ℝ} (hχ : χ ≠ 0) :
    (opLZeroL2 p lam 0 zeroModePair).1 χ = 0 ∧ (opLZeroL2 p lam 0 zeroModePair).2 χ = 0 := by
  refine ⟨by simp [opLZeroL2_fst], ?_⟩
  simp [opLZeroL2_snd, opL1_zeroMode_eq_zero p lam hχ]

/-- Constant scalar fields `Ψ = c` solve the static Klein–Gordon equation, and on `r ≠ 0` the
compactified zero-mode field `c * (r_h · φ₀(r_h / r) / r)` reduces identically to `c`. -/
theorem kleinGordonStaticSpher_const_zeroMode (p : SubextremalRNdS) (c : ℂ) (t r θ φ : ℝ)
    (hr : r ≠ 0) :
    kleinGordonStaticSpher p.redshift (fun _ _ _ _ ↦ c) t r θ φ = 0 ∧
      c * ((p.rh : ℂ) * zeroModePair.1 (p.rh / r) / (r : ℂ)) = c ∧
      kleinGordonStaticSpher p.redshift
        (fun _ x _ _ ↦ c * ((p.rh : ℂ) * zeroModePair.1 (p.rh / x) / (x : ℂ))) t r θ φ = 0 := by
  have hconst : ∀ f : ℝ → ℝ, kleinGordonStaticSpher f (fun _ _ _ _ ↦ c) t r θ φ = 0 := by
    intro f; simp [kleinGordonStaticSpher_apply]
  have hval : ∀ x : ℝ, x ≠ 0 → c * ((p.rh : ℂ) * zeroModePair.1 (p.rh / x) / (x : ℂ)) = c := by
    intro x hx; simp only [zeroModePair_fst, Complex.ofReal_div]
    field_simp [Complex.ofReal_ne_zero.mpr hx, Complex.ofReal_ne_zero.mpr p.rh_ne_zero]
  refine ⟨hconst p.redshift, hval r hr, ?_⟩
  have hev : (fun x ↦ ((x ^ 2 * Real.sin θ * p.redshift x : ℝ) : ℂ) *
        deriv (fun x' ↦ c * ((p.rh : ℂ) * zeroModePair.1 (p.rh / x') / (x' : ℂ))) x) =ᶠ[𝓝 r]
      fun _ ↦ 0 := by
    filter_upwards [eventually_ne_nhds hr] with x hx
    have hfx : (fun x' ↦ c * ((p.rh : ℂ) * zeroModePair.1 (p.rh / x') / (x' : ℂ))) =ᶠ[𝓝 x]
        fun _ ↦ c := (eventually_ne_nhds hx).mono fun y hy ↦ hval y hy
    rw [hfx.deriv_eq, deriv_const, mul_zero]
  simp only [kleinGordonStaticSpher_apply, deriv_const, mul_zero, neg_zero, hev.deriv_eq,
    add_zero]

/-! ## 2. Picone Identity, `ℓ = 0` Positive-Semidefiniteness, Kernel, and Primitive -/

private lemma hasDerivAt_metricP_div_self (p : SubextremalRNdS) (lam : ℝ) {χ : ℝ} (hχ : χ ≠ 0) :
    HasDerivAt (fun x ↦ p.metricP lam x / x)
      (p.metricP lam χ / χ ^ 2 - potentialQ p lam 0 χ) χ := by
  have hev : (fun x ↦ p.metricP lam x / x) =ᶠ[𝓝 χ]
      fun x ↦ (lam / p.rh) * x * p.redshift (p.rh / x) := by
    filter_upwards [eventually_ne_nhds hχ] with x hx
    rw [p.metricP_eq_redshift lam hx]; field_simp [hx, p.rh_ne_zero]
  have hdiv : HasDerivAt (fun x : ℝ ↦ p.rh / x) (-(p.rh / χ ^ 2)) χ := by
    simpa [div_eq_mul_inv, neg_div] using (hasDerivAt_inv hχ).const_mul p.rh
  have hd := ((hasDerivAt_id χ).const_mul (lam / p.rh)).fun_mul
    ((p.hasDerivAt_redshift (div_ne_zero p.rh_ne_zero hχ)).comp χ hdiv)
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  dsimp; rw [p.metricP_eq_redshift lam hχ, potentialQ_apply]; field_simp [hχ, p.rh_ne_zero]; ring

/-- Picone identity for `ℓ = 0`: differentiating `-(p(x)/x) ‖ψ(x)‖^2` cancels the sign-changing
potential `q₀` against `p(χ) ‖ψ'(χ)‖^2` up to the complete square `(p(χ)/χ^2) ‖ψ + χ ψ'‖^2`. -/
theorem hasDerivAt_ellZero_picone (p : SubextremalRNdS) (lam : ℝ) {ψ : ℝ → ℂ} {χ : ℝ}
    (hχ : χ ≠ 0) (hψ : ContDiffAt ℝ 1 ψ χ) :
    HasDerivAt (fun x ↦ -(p.metricP lam x / x) * ‖ψ x‖ ^ 2)
      (p.metricP lam χ * ‖deriv ψ χ‖ ^ 2 + potentialQ p lam 0 χ * ‖ψ χ‖ ^ 2 -
        (p.metricP lam χ / χ ^ 2) * ‖ψ χ + (χ : ℂ) * deriv ψ χ‖ ^ 2) χ := by
  have hp := (hasDerivAt_metricP_div_self p lam hχ).neg
  have hn := hasDerivAt_norm_sq_complex (hψ.differentiableAt one_ne_zero).hasDerivAt
  refine (hp.fun_mul hn).congr_deriv ?_
  have hsq : ‖ψ χ + (χ : ℂ) * deriv ψ χ‖ ^ 2 =
      ‖ψ χ‖ ^ 2 + 2 * χ * (star (ψ χ) * deriv ψ χ).re + χ ^ 2 * ‖deriv ψ χ‖ ^ 2 := by
    have hre : ‖ψ χ + (χ : ℂ) * deriv ψ χ‖ ^ 2 =
        (star (ψ χ + (χ : ℂ) * deriv ψ χ) * (ψ χ + (χ : ℂ) * deriv ψ χ)).re := by
      rw [complex_star_mul_self, Complex.ofReal_re]
    have hconj : (star (deriv ψ χ) * ψ χ).re = (star (ψ χ) * deriv ψ χ).re := by
      rw [← Complex.conj_re (star (deriv ψ χ) * ψ χ), ← Complex.star_def, star_mul, star_star,
        mul_comm]
    have hprod : star (ψ χ + (χ : ℂ) * deriv ψ χ) * (ψ χ + (χ : ℂ) * deriv ψ χ) =
        ((‖ψ χ‖ ^ 2 : ℝ) : ℂ) + (χ : ℂ) * (star (ψ χ) * deriv ψ χ + star (deriv ψ χ) * ψ χ) +
          ((χ ^ 2 : ℝ) : ℂ) * ((‖deriv ψ χ‖ ^ 2 : ℝ) : ℂ) := by
      rw [star_add, star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
      have h1 : star (ψ χ) * ψ χ = ((‖ψ χ‖ ^ 2 : ℝ) : ℂ) := complex_star_mul_self (ψ χ)
      have h2 : star (deriv ψ χ) * deriv ψ χ = ((‖deriv ψ χ‖ ^ 2 : ℝ) : ℂ) :=
        complex_star_mul_self (deriv ψ χ)
      calc (star (ψ χ) + star (deriv ψ χ) * (χ : ℂ)) * (ψ χ + (χ : ℂ) * deriv ψ χ)
        _ = star (ψ χ) * ψ χ +
              (χ : ℂ) * (star (ψ χ) * deriv ψ χ + star (deriv ψ χ) * ψ χ) +
              (χ : ℂ) ^ 2 * (star (deriv ψ χ) * deriv ψ χ) := by ring
        _ = ((‖ψ χ‖ ^ 2 : ℝ) : ℂ) +
              (χ : ℂ) * (star (ψ χ) * deriv ψ χ + star (deriv ψ χ) * ψ χ) +
              ((χ ^ 2 : ℝ) : ℂ) * ((‖deriv ψ χ‖ ^ 2 : ℝ) : ℂ) := by
            rw [h1, h2, ← Complex.ofReal_pow]
    rw [hre, hprod]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul,
      sub_zero, hconj]
    linarith
  rw [hsq]; generalize (star (ψ χ) * deriv ψ χ).re = r0; dsimp; field_simp [hχ]; ring

private lemma continuousOn_weighted_sq (p : SubextremalRNdS) (lam : ℝ) {u : (ℝ → ℂ) × (ℝ → ℂ)}
    (hu1 : ∀ χ ∈ Set.Icc p.chiL 1, ContDiffAt ℝ 1 u.1 χ)
    (hu2 : ContinuousOn u.2 (Set.Icc p.chiL 1)) :
    ContinuousOn (fun χ : ℝ ↦ p.metricW lam χ * ‖u.2 χ‖ ^ 2 +
      (p.metricP lam χ / χ ^ 2) * ‖deriv (fun x : ℝ ↦ (x : ℂ) * u.1 x) χ‖ ^ 2)
      (Set.Icc p.chiL 1) := by
  have hinv : ContinuousOn (fun χ : ℝ ↦ (χ ^ 2)⁻¹) (Set.Icc p.chiL 1) :=
    continuousOn_id.pow 2 |>.inv₀ fun χ hχ ↦ pow_ne_zero 2 (lt_of_lt_of_le p.chiL_pos hχ.1).ne'
  have hxu : ContinuousOn (fun χ ↦ deriv (fun x : ℝ ↦ (x : ℂ) * u.1 x) χ) (Set.Icc p.chiL 1) :=
    continuousOn_deriv_of_contDiffAt fun χ hχ ↦
      Complex.ofRealCLM.contDiff.contDiffAt.mul (hu1 χ hχ)
  exact ((p.contDiff_metricW lam 0).continuous.continuousOn.mul (hu2.norm.pow 2)).add
    (((p.contDiff_metricP lam 0).continuous.continuousOn.mul hinv).mul (hxu.norm.pow 2))

/-- Picone weighted-square identity for the `ℓ = 0` energy norm on `[χ_Λ, 1]`. -/
theorem energyNormSq_ellZero_eq_weighted_sq (p : SubextremalRNdS) (lam : ℝ)
    {u : (ℝ → ℂ) × (ℝ → ℂ)} (hu1 : ∀ χ ∈ Set.Icc p.chiL 1, ContDiffAt ℝ 1 u.1 χ)
    (hu2 : ContinuousOn u.2 (Set.Icc p.chiL 1)) :
    energyNormSq p lam 0 u = (1 / 2 : ℝ) * ∫ χ in p.chiL..1,
      (p.metricW lam χ * ‖u.2 χ‖ ^ 2 +
        (p.metricP lam χ / χ ^ 2) * ‖deriv (fun x : ℝ ↦ (x : ℂ) * u.1 x) χ‖ ^ 2) := by
  have hint1 : IntervalIntegrable (fun χ ↦ p.metricW lam χ * ‖u.2 χ‖ ^ 2 +
      p.metricP lam χ * ‖deriv u.1 χ‖ ^ 2 + potentialQ p lam 0 χ * ‖u.1 χ‖ ^ 2)
      MeasureTheory.volume p.chiL 1 :=
    ((((p.contDiff_metricW lam 0).continuous.continuousOn.mul (hu2.norm.pow 2)).add
      ((p.contDiff_metricP lam 0).continuous.continuousOn.mul
        ((continuousOn_deriv_of_contDiffAt hu1).norm.pow 2))).add
      ((potentialQ_continuousOn_Icc p lam 0).mul
        ((continuousOn_of_contDiffAt hu1).norm.pow 2))).intervalIntegrable_of_Icc p.chiL_lt_one.le
  have hint2 : IntervalIntegrable (fun χ ↦ p.metricW lam χ * ‖u.2 χ‖ ^ 2 +
      (p.metricP lam χ / χ ^ 2) * ‖deriv (fun x : ℝ ↦ (x : ℂ) * u.1 x) χ‖ ^ 2)
      MeasureTheory.volume p.chiL 1 :=
    (continuousOn_weighted_sq p lam hu1 hu2).intervalIntegrable_of_Icc p.chiL_lt_one.le
  have hdiff : ∫ χ in p.chiL..1,
      ((p.metricW lam χ * ‖u.2 χ‖ ^ 2 + p.metricP lam χ * ‖deriv u.1 χ‖ ^ 2 +
          potentialQ p lam 0 χ * ‖u.1 χ‖ ^ 2) -
        (p.metricW lam χ * ‖u.2 χ‖ ^ 2 +
          (p.metricP lam χ / χ ^ 2) * ‖deriv (fun x : ℝ ↦ (x : ℂ) * u.1 x) χ‖ ^ 2)) = 0 := by
    let F : ℝ → ℝ := fun x ↦ -(p.metricP lam x / x) * ‖u.1 x‖ ^ 2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun χ hχ ↦ ?_) (hint1.sub hint2)]
    · simp [F, p.metricP_one, p.metricP_chiL]
    · rw [Set.uIcc_of_le p.chiL_lt_one.le] at hχ
      have hxd : deriv (fun x : ℝ ↦ (x : ℂ) * u.1 x) χ = u.1 χ + (χ : ℂ) * deriv u.1 χ := by
        simpa using (Complex.ofRealCLM.hasDerivAt.fun_mul
          ((hu1 χ hχ).differentiableAt one_ne_zero).hasDerivAt).deriv
      refine (hasDerivAt_ellZero_picone p lam (lt_of_lt_of_le p.chiL_pos hχ.1).ne'
        (hu1 χ hχ)).congr_deriv ?_
      rw [hxd]; ring
  rw [energyNormSq_def]; congr 1; linarith [intervalIntegral.integral_sub hint1 hint2]

/-- Positive semidefiniteness of `energyNormSq` at `ℓ = 0` for `λ > 0` despite sign-changing
`q₀`. -/
theorem energyNormSq_nonneg_of_ell_zero (p : SubextremalRNdS) {lam : ℝ} (hlam : 0 < lam)
    {u : (ℝ → ℂ) × (ℝ → ℂ)} (hu1 : ∀ χ ∈ Set.Icc p.chiL 1, ContDiffAt ℝ 1 u.1 χ)
    (hu2 : ContinuousOn u.2 (Set.Icc p.chiL 1)) : 0 ≤ energyNormSq p lam 0 u := by
  rw [energyNormSq_ellZero_eq_weighted_sq p lam hu1 hu2]
  refine mul_nonneg (by norm_num)
    (intervalIntegral.integral_nonneg p.chiL_lt_one.le fun χ hχ ↦ ?_)
  have := (p.metricW_pos_on_Icc hlam hχ).le; have := p.metricP_nonneg_on_Icc hlam.le hχ
  positivity

/-- Exact characterization of the zero-energy kernel at `ℓ = 0`: `‖u‖_E^2 = 0` iff `u.2 = 0` and
`u.1(χ) = c / χ` on `[χ_Λ, 1]`. -/
theorem energyNormSq_eq_zero_iff_of_ell_zero (p : SubextremalRNdS) {lam : ℝ} (hlam : 0 < lam)
    {u : (ℝ → ℂ) × (ℝ → ℂ)} (hu1 : ∀ χ ∈ Set.Icc p.chiL 1, ContDiffAt ℝ 1 u.1 χ)
    (hu2 : ContinuousOn u.2 (Set.Icc p.chiL 1)) :
    energyNormSq p lam 0 u = 0 ↔
      (∀ χ ∈ Set.Icc p.chiL 1, u.2 χ = 0) ∧
      (∃ c : ℂ, ∀ χ ∈ Set.Icc p.chiL 1, u.1 χ = c / (χ : ℂ)) := by
  rw [energyNormSq_ellZero_eq_weighted_sq p lam hu1 hu2]
  constructor
  · intro hz
    have hg_cont := continuousOn_weighted_sq p lam hu1 hu2
    have hg_nn : ∀ χ ∈ Set.Ioc p.chiL 1, 0 ≤ p.metricW lam χ * ‖u.2 χ‖ ^ 2 +
        (p.metricP lam χ / χ ^ 2) * ‖deriv (fun x : ℝ ↦ (x : ℂ) * u.1 x) χ‖ ^ 2 := fun χ hχ ↦ by
      have hχ' := Set.Ioc_subset_Icc_self hχ
      have := (p.metricW_pos_on_Icc hlam hχ').le; have := p.metricP_nonneg_on_Icc hlam.le hχ'
      positivity
    have hg_zero : ∀ χ ∈ Set.Icc p.chiL 1, p.metricW lam χ * ‖u.2 χ‖ ^ 2 +
        (p.metricP lam χ / χ ^ 2) * ‖deriv (fun x : ℝ ↦ (x : ℂ) * u.1 x) χ‖ ^ 2 = 0 := by
      intro χ hχ; by_contra hne
      have := (p.metricW_pos_on_Icc hlam hχ).le; have := p.metricP_nonneg_on_Icc hlam.le hχ
      have hint_pos := intervalIntegral.integral_pos p.chiL_lt_one hg_cont hg_nn
        ⟨χ, hχ, lt_of_le_of_ne (by positivity) (Ne.symm hne)⟩
      linarith
    have h2 : ∀ χ ∈ Set.Icc p.chiL 1, u.2 χ = 0 := fun χ hχ ↦ by
      have hp := p.metricP_nonneg_on_Icc hlam.le hχ
      have ht1 : p.metricW lam χ * ‖u.2 χ‖ ^ 2 = 0 := by
        have := hg_zero χ hχ
        have : 0 ≤ (p.metricP lam χ / χ ^ 2) * ‖deriv (fun x : ℝ ↦ (x : ℂ) * u.1 x) χ‖ ^ 2 := by
          positivity
        have : 0 ≤ p.metricW lam χ * ‖u.2 χ‖ ^ 2 := by
          have := (p.metricW_pos_on_Icc hlam hχ).le; positivity
        linarith
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((mul_eq_zero.mp ht1).resolve_left (p.metricW_pos_on_Icc hlam hχ).ne'))
    have hderiv0 : Set.EqOn (deriv fun x : ℝ ↦ (x : ℂ) * u.1 x) 0 (Set.Ioo p.chiL 1) := by
      intro χ hχ
      have hχ' := Set.Ioo_subset_Icc_self hχ
      have hp := div_pos (p.metricP_pos_on_Ioo hlam hχ) (sq_pos_of_pos (lt_trans p.chiL_pos hχ.1))
      have ht2 : (p.metricP lam χ / χ ^ 2) * ‖deriv (fun x : ℝ ↦ (x : ℂ) * u.1 x) χ‖ ^ 2 = 0 := by
        have := hg_zero χ hχ'; have : 0 ≤ p.metricW lam χ * ‖u.2 χ‖ ^ 2 := by
          have := (p.metricW_pos_on_Icc hlam hχ').le; positivity
        have : 0 ≤ (p.metricP lam χ / χ ^ 2) * ‖deriv (fun x : ℝ ↦ (x : ℂ) * u.1 x) χ‖ ^ 2 := by
          positivity
        linarith
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp ht2).resolve_left hp.ne'))
    have hdiff_oo : DifferentiableOn ℝ (fun x : ℝ ↦ (x : ℂ) * u.1 x) (Set.Ioo p.chiL 1) :=
      fun χ hχ ↦ (Complex.ofRealCLM.differentiableAt.mul
        ((hu1 χ (Set.Ioo_subset_Icc_self hχ)).differentiableAt
          one_ne_zero)).differentiableWithinAt
    obtain ⟨c, hc⟩ :=
      isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo hdiff_oo hderiv0
    have hcont_cc : ContinuousOn (fun x : ℝ ↦ (x : ℂ) * u.1 x) (Set.Icc p.chiL 1) :=
      Complex.continuous_ofReal.continuousOn.mul (continuousOn_of_contDiffAt hu1)
    refine ⟨h2, ⟨c, fun χ hχ ↦ ?_⟩⟩
    have : (𝓝[Set.Ioo p.chiL 1] χ).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rwa [closure_Ioo p.chiL_lt_one.ne])
    have ht1 := (hcont_cc χ hχ).tendsto.mono_left (nhdsWithin_mono _ Set.Ioo_subset_Icc_self)
    have ht2 : Tendsto (fun x : ℝ ↦ (x : ℂ) * u.1 x) (𝓝[Set.Ioo p.chiL 1] χ) (𝓝 c) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy ↦ (hc y hy).symm)
    exact eq_div_of_mul_eq (Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le p.chiL_pos hχ.1).ne')
      (by simpa [mul_comm] using tendsto_nhds_unique ht1 ht2)
  · rintro ⟨h2, ⟨c, h1⟩⟩
    have hzero : ∫ χ in p.chiL..1, (p.metricW lam χ * ‖u.2 χ‖ ^ 2 +
        (p.metricP lam χ / χ ^ 2) * ‖deriv (fun x : ℝ ↦ (x : ℂ) * u.1 x) χ‖ ^ 2) = 0 := by
      trans ∫ _ in p.chiL..1, (0 : ℝ)
      · refine intervalIntegral.integral_congr_Ioo_of_le p.chiL_lt_one.le fun χ hχ ↦ ?_
        have hev : (fun x : ℝ ↦ (x : ℂ) * u.1 x) =ᶠ[𝓝 χ] fun _ ↦ c := by
          filter_upwards [Ioo_mem_nhds hχ.1 hχ.2] with y hy
          rw [h1 y (Set.Ioo_subset_Icc_self hy),
            mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (lt_trans p.chiL_pos hy.1).ne')]
        simp [h2 χ (Set.Ioo_subset_Icc_self hχ), hev.deriv_eq]
      · simp
    rw [hzero, mul_zero]

private lemma zeroModePair_contDiffAt (p : SubextremalRNdS) :
    ∀ χ ∈ Set.Icc p.chiL 1, ContDiffAt ℝ 1 zeroModePair.1 χ := fun χ hχ ↦ by
  rw [zeroModePair_fst]
  exact ((contDiffAt_inv (𝕜 := ℂ)
    (Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le p.chiL_pos hχ.1).ne')).restrict_scalars ℝ).comp
    χ Complex.ofRealCLM.contDiff.contDiffAt

/-- The exact zero mode `zeroModePair` has vanishing energy norm for all `p : SubextremalRNdS`
and all `lam : ℝ`. -/
theorem energyNormSq_zeroMode_eq_zero (p : SubextremalRNdS) (lam : ℝ) :
    energyNormSq p lam 0 zeroModePair = 0 := by
  rw [energyNormSq_ellZero_eq_weighted_sq p lam (zeroModePair_contDiffAt p) continuousOn_const]
  have hzero : ∫ χ in p.chiL..1, (p.metricW lam χ * ‖zeroModePair.2 χ‖ ^ 2 +
      (p.metricP lam χ / χ ^ 2) *
        ‖deriv (fun x : ℝ ↦ (x : ℂ) * zeroModePair.1 x) χ‖ ^ 2) = 0 := by
    trans ∫ _ in p.chiL..1, (0 : ℝ)
    · refine intervalIntegral.integral_congr_Ioo_of_le p.chiL_lt_one.le fun χ hχ ↦ ?_
      have hev : (fun x : ℝ ↦ (x : ℂ) * zeroModePair.1 x) =ᶠ[𝓝 χ] fun _ ↦ (1 : ℂ) := by
        filter_upwards [eventually_ne_nhds (lt_trans p.chiL_pos hχ.1).ne'] with y hy
        simp [zeroModePair_fst, Complex.ofReal_ne_zero.mpr hy]
      rw [zeroModePair_snd, hev.deriv_eq]; simp
    · simp
  rw [hzero, mul_zero]

/-- Exact antiderivative `-(1/2) * p(χ) / χ^3` of the `ℓ = 0` zero-mode energy density. -/
theorem hasDerivAt_zeroMode_primitive (p : SubextremalRNdS) (lam : ℝ) {χ : ℝ} (hχ : χ ≠ 0) :
    HasDerivAt (fun x ↦ -(1 / 2 : ℝ) * p.metricP lam x / x ^ 3)
      ((1 / 2 : ℝ) * (p.metricP lam χ * ‖deriv zeroModePair.1 χ‖ ^ 2 +
        potentialQ p lam 0 χ * ‖zeroModePair.1 χ‖ ^ 2)) χ := by
  have hdiv := ((hasDerivAt_metricP_div_self p lam hχ).const_mul (-(1 / 2 : ℝ))).fun_mul
    (hasDerivAt_zpow (-2) χ (Or.inl hχ))
  have heq : (fun x ↦ -(1 / 2 : ℝ) * p.metricP lam x / x ^ 3) =
      fun x ↦ (-(1 / 2 : ℝ) * (p.metricP lam x / x)) * x ^ (-2 : ℤ) := by
    ext x; by_cases hx : x = 0 <;> simp [hx, _root_.zpow_neg]; ring
  rw [heq]
  refine hdiv.congr_deriv ?_
  rw [zeroModePair_fst, (hasDerivAt_complex_inv hχ).deriv]
  simp only [norm_neg, norm_inv, Complex.norm_pow, Complex.norm_real, Real.norm_eq_abs,
    inv_pow, sq_abs]
  have hz2 : χ ^ (-2 : ℤ) = (χ ^ 2)⁻¹ := by rw [_root_.zpow_neg]; norm_cast
  have hz3 : χ ^ (-3 : ℤ) = (χ ^ 3)⁻¹ := by rw [_root_.zpow_neg]; norm_cast
  rw [show (-2 : ℤ) - 1 = -3 by norm_num, hz2, hz3]; field_simp [hχ]; ring

/-- In SdS (`r_c = 0`), the bracket expression printed in Eq. (320) vanishes between `χ_Λ` and `1`
and differs from the exact primitive `-(1/2) p(χ) / χ^3` by a factor of `1/2` and a constant. -/
theorem zeroMode_eq320_eval_zero (p : SubextremalRNdS) (hrc : p.rc = 0) :
    let F320 : ℝ → ℝ := fun χ ↦ (p.rh ^ 2 * p.cosmConst / (3 * χ ^ 3)) *
      (1 - χ ^ 2 * (1 + p.rL / p.rh + (p.rL / p.rh) ^ 2))
    F320 p.chiL - F320 1 = 0 ∧
      ∀ {χ : ℝ}, χ ≠ 0 → -(1 / 2 : ℝ) * p.metricP p.rh χ / χ ^ 3 =
        (1 / 2 : ℝ) * F320 χ +
          (p.rh ^ 2 * p.cosmConst / 6) * (p.rL / p.rh) * (1 + p.rL / p.rh) := by
  intro F320
  refine ⟨by dsimp [F320]; rw [p.chiL_def]; field_simp [p.rh_ne_zero, p.rL_ne_zero]; ring,
    fun {χ} hχ ↦ ?_⟩
  dsimp [F320]; rw [p.metricP_apply, p.chiL_def, p.invChic_def, p.chio_def, p.negRoot_def, hrc]
  have hsum : p.rh + 0 + p.rL ≠ 0 := by linarith [p.rh_pos, p.rL_pos]
  field_simp [hχ, p.rh_ne_zero, p.rL_ne_zero, hsum]
  ring

/-- On `sdsSample` (`λ = r_h = 1`) at `χ = 1/2`, the derivative of the Eq. (320) bracket equals
twice the exact energy integrand, so under reversed evaluation limits `|_{χ_h}^{χ_Λ}` the
effective derivative differs by `-2`. -/
theorem zeroMode_eq320_deriv_ne :
    let p := sdsSample
    let F320 : ℝ → ℝ := fun χ ↦ (p.rh ^ 2 * p.cosmConst / (3 * χ ^ 3)) *
      (1 - χ ^ 2 * (1 + p.rL / p.rh + (p.rL / p.rh) ^ 2))
    let integrand : ℝ → ℝ := fun χ ↦ (1 / 2 : ℝ) *
      (p.metricP 1 χ * ‖deriv zeroModePair.1 χ‖ ^ 2 +
        potentialQ p 1 0 χ * ‖zeroModePair.1 χ‖ ^ 2)
    deriv F320 (1 / 2) ≠ integrand (1 / 2) ∧
      deriv F320 (1 / 2) = 2 * integrand (1 / 2) ∧
      deriv (fun χ ↦ -F320 χ) (1 / 2) = -2 * integrand (1 / 2) := by
  intro p F320 integrand
  let C : ℝ := (p.rh ^ 2 * p.cosmConst / 3) * (p.rL / p.rh) * (1 + p.rL / p.rh)
  have hev : F320 =ᶠ[𝓝 (1 / 2 : ℝ)] fun χ ↦ 2 * (-(1 / 2 : ℝ) * p.metricP 1 χ / χ ^ 3) - C := by
    filter_upwards [eventually_ne_nhds (by norm_num : (1 / 2 : ℝ) ≠ 0)] with χ hχ
    have heq := (zeroMode_eq320_eval_zero p sdsSample_rc).2 hχ
    dsimp only [F320, C] at heq ⊢
    rw [show p.rh = 1 from sdsSample_rh] at heq ⊢
    linarith
  have hd_F : deriv F320 (1 / 2) = 2 * integrand (1 / 2) := by
    rw [hev.deriv_eq]
    exact (((hasDerivAt_zeroMode_primitive p 1 (by norm_num)).const_mul 2).sub_const C).deriv
  have hd_neg : deriv (fun χ ↦ -F320 χ) (1 / 2) = -2 * integrand (1 / 2) := by
    change deriv (-F320) (1 / 2) = _; rw [deriv.neg, hd_F]; ring
  have hint_pos : 0 < integrand (1 / 2) := by
    have hq_val : potentialQ p 1 0 (1 / 2) = 47 / 111 := by
      rw [show (1 : ℝ) = p.rh from sdsSample_rh.symm,
        potentialQ_zero_sds_eq p sdsSample_rc (by norm_num),
        SubextremalRNdS.cosmConst_def, SubextremalRNdS.denom_def]
      simp only [p, sdsSample_rc, sdsSample_rh, sdsSample_rL]; norm_num
    have hp_val : p.metricP 1 (1 / 2) = 13 / 111 := by
      rw [SubextremalRNdS.metricP_apply, SubextremalRNdS.cosmConst_def, SubextremalRNdS.denom_def,
        SubextremalRNdS.chiL_def, SubextremalRNdS.invChic_def, SubextremalRNdS.chio_def,
        SubextremalRNdS.negRoot_def]
      simp only [p, sdsSample_rc, sdsSample_rh, sdsSample_rL]; norm_num
    dsimp [integrand]
    rw [zeroModePair_fst, (hasDerivAt_complex_inv (by norm_num : (1 / 2 : ℝ) ≠ 0)).deriv,
      hp_val, hq_val]
    norm_num
  exact ⟨by linarith, hd_F, hd_neg⟩

/-! ## 3. Energy Submodule, Radical, Gram Matrix Singularity, and Unbounded `δL₁` -/

/-- Energy regularity domain `{(ψ, φ) | ψ ∈ C¹([χ_Λ, 1]), φ ∈ C⁰([χ_Λ, 1])}` as a complex
submodule of `(ℝ → ℂ) × (ℝ → ℂ)`. -/
def energyDomain (p : SubextremalRNdS) : Submodule ℂ ((ℝ → ℂ) × (ℝ → ℂ)) where
  carrier := {u | (∀ χ ∈ Set.Icc p.chiL 1, ContDiffAt ℝ 1 u.1 χ) ∧
    ContinuousOn u.2 (Set.Icc p.chiL 1)}
  zero_mem' := ⟨fun _ _ ↦ contDiffAt_const, continuousOn_const⟩
  add_mem' hu hv := ⟨fun χ hχ ↦ (hu.1 χ hχ).add (hv.1 χ hχ), hu.2.add hv.2⟩
  smul_mem' _ _ hu := ⟨fun χ hχ ↦ contDiffAt_const.mul (hu.1 χ hχ), continuousOn_const.mul hu.2⟩

theorem energyDomain_def (p : SubextremalRNdS) :
    (energyDomain p : Set ((ℝ → ℂ) × (ℝ → ℂ))) =
      {u | (∀ χ ∈ Set.Icc p.chiL 1, ContDiffAt ℝ 1 u.1 χ) ∧
        ContinuousOn u.2 (Set.Icc p.chiL 1)} := by rfl

@[simp] theorem mem_energyDomain_iff (p : SubextremalRNdS) {u : (ℝ → ℂ) × (ℝ → ℂ)} :
    u ∈ energyDomain p ↔
      (∀ χ ∈ Set.Icc p.chiL 1, ContDiffAt ℝ 1 u.1 χ) ∧ ContinuousOn u.2 (Set.Icc p.chiL 1) := by
  rfl

theorem zeroModePair_mem_energyDomain (p : SubextremalRNdS) : zeroModePair ∈ energyDomain p :=
  ⟨zeroModePair_contDiffAt p, continuousOn_const⟩

theorem potentialPertOp_mem_energyDomain (p : SubextremalRNdS) {lam : ℝ} (hlam : 0 < lam)
    {δq : ℝ → ℂ} (hδq : ContinuousOn δq (Set.Icc p.chiL 1)) {u : (ℝ → ℂ) × (ℝ → ℂ)}
    (hu : u ∈ energyDomain p) : potentialPertOp p lam δq u ∈ energyDomain p := by
  refine ⟨fun χ _ ↦ by rw [potentialPertOp_fst]; exact contDiffAt_const, ?_⟩
  rw [potentialPertOp_snd]
  have hw : ContinuousOn (fun χ ↦ (p.metricW lam χ : ℂ)) (Set.Icc p.chiL 1) :=
    Complex.continuous_ofReal.comp_continuousOn (p.contDiff_metricW lam 0).continuous.continuousOn
  have hw0 : ∀ χ ∈ Set.Icc p.chiL 1, (p.metricW lam χ : ℂ) ≠ 0 := fun χ hχ ↦
    Complex.ofReal_ne_zero.mpr (p.metricW_pos_on_Icc hlam hχ).ne'
  exact (hδq.div hw hw0).neg.mul (continuousOn_of_contDiffAt hu.1)

/-- At `ℓ = 0`, any `z ∈ energyDomain p` with `energyNormSq p lam 0 z = 0` is orthogonal to all
of `energyDomain p` in `energyInner p lam 0`. -/
theorem energyInner_eq_zero_of_energyNormSq_eq_zero (p : SubextremalRNdS) {lam : ℝ}
    (hlam : 0 < lam)
    {v z : (ℝ → ℂ) × (ℝ → ℂ)} (hv : v ∈ energyDomain p) (hz : z ∈ energyDomain p)
    (hz0 : energyNormSq p lam 0 z = 0) : energyInner p lam 0 v z = 0 := by
  set α : ℂ := energyInner p lam 0 v z
  have hbound : ∀ r : ℝ, 0 < r → 0 ≤ energyNormSq p lam 0 v - 2 * r * ‖α‖ ^ 2 := by
    intro r _
    set t : ℂ := (-(r : ℂ)) * star α
    have hsz : t • z ∈ energyDomain p := (energyDomain p).smul_mem t hz
    have hmem : v + t • z ∈ energyDomain p := (energyDomain p).add_mem hv hsz
    have hnn := energyNormSq_nonneg_of_ell_zero p hlam hmem.1 hmem.2
    have hid : (energyNormSq p lam 0 (v + t • z) : ℂ) =
        (energyNormSq p lam 0 v : ℂ) + t * α + star t * star α := by
      rw [← energyInner_self_eq_energyNormSq,
        energyInner_add_left p lam 0 hv.1 hv.2 hsz.1 hsz.2 hmem.1 hmem.2,
        energyInner_add_right p lam 0 hv.1 hv.2 hv.1 hv.2 hsz.1 hsz.2,
        energyInner_add_right p lam 0 hsz.1 hsz.2 hv.1 hv.2 hsz.1 hsz.2,
        energyInner_smul_right p lam 0 t hz.1, energyInner_smul_left p lam 0 t hz.1,
        energyInner_smul_left p lam 0 t hz.1, energyInner_smul_right p lam 0 t hz.1,
        energyInner_self_eq_energyNormSq, energyInner_self_eq_energyNormSq, hz0,
        ← energyInner_conj_symm p lam 0 v z]
      simp only [α, Complex.ofReal_zero, mul_zero, add_zero]
    have hre := congrArg Complex.re hid
    have hconj : (star t * star α).re = (t * α).re := by
      rw [← Complex.conj_re (star t * star α), ← Complex.star_def, star_mul, star_star, star_star,
        mul_comm]
    have htα : (t * α).re = -r * ‖α‖ ^ 2 := by
      dsimp [t]; rw [← Complex.star_def, mul_assoc, complex_star_mul_self, neg_mul,
        ← Complex.ofReal_mul, Complex.neg_re, Complex.ofReal_re]; ring
    simp only [Complex.add_re, Complex.ofReal_re] at hre
    rw [hconj, htα] at hre
    linarith
  by_contra hα
  have hα2 : 0 < ‖α‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hα)
  have hv_nn := energyNormSq_nonneg_of_ell_zero p hlam hv.1 hv.2
  have hbad := hbound ((energyNormSq p lam 0 v + 1) / (2 * ‖α‖ ^ 2)) (by positivity)
  have hsimp : 2 * ((energyNormSq p lam 0 v + 1) / (2 * ‖α‖ ^ 2)) * ‖α‖ ^ 2 =
      energyNormSq p lam 0 v + 1 := by field_simp [hα2.ne']
  linarith

/-- For `ℓ = 0`, `zeroModePair` lies in the radical of `energyInner` on `energyDomain p`. -/
theorem energyInner_eq_zero_of_zeroMode (p : SubextremalRNdS) {lam : ℝ} (hlam : 0 < lam)
    {v : (ℝ → ℂ) × (ℝ → ℂ)} (hv : v ∈ energyDomain p) :
    energyInner p lam 0 v zeroModePair = 0 ∧ energyInner p lam 0 zeroModePair v = 0 := by
  have h1 : energyInner p lam 0 v zeroModePair = 0 :=
    energyInner_eq_zero_of_energyNormSq_eq_zero p hlam hv (zeroModePair_mem_energyDomain p)
      (energyNormSq_zeroMode_eq_zero p lam)
  exact ⟨h1, by rw [← energyInner_conj_symm, h1, star_zero]⟩

/-- Energy Gram matrix `G_{ij} = ⟨e_i, e_j⟩_E` associated with a family
`e : n → energyDomain p`. -/
def energyGramMatrix {n : Type*} (p : SubextremalRNdS) (lam : ℝ) (ℓ : ℕ)
    (e : n → energyDomain p) : Matrix n n ℂ :=
  Matrix.of fun i j ↦ energyInner p lam ℓ (e i).1 (e j).1

theorem energyGramMatrix_def {n : Type*} (p : SubextremalRNdS) (lam : ℝ) (ℓ : ℕ)
    (e : n → energyDomain p) :
    energyGramMatrix p lam ℓ e = Matrix.of fun i j ↦ energyInner p lam ℓ (e i).1 (e j).1 := by
  rfl

@[simp] theorem energyGramMatrix_apply {n : Type*} (p : SubextremalRNdS) (lam : ℝ) (ℓ : ℕ)
    (e : n → energyDomain p) (i j : n) :
    energyGramMatrix p lam ℓ e i j = energyInner p lam ℓ (e i).1 (e j).1 := by rfl

/-- `energyGramMatrix` is always Hermitian. -/
theorem energyGramMatrix_isHermitian {n : Type*} (p : SubextremalRNdS) (lam : ℝ) (ℓ : ℕ)
    (e : n → energyDomain p) : (energyGramMatrix p lam ℓ e).IsHermitian := by
  ext i j; simp [energyInner_conj_symm]

private lemma energyInner_sum_left {n : Type*} (p : SubextremalRNdS) (lam : ℝ) (ℓ : ℕ)
    (s : Finset n) (f : n → energyDomain p) (v : energyDomain p) :
    energyInner p lam ℓ (∑ i ∈ s, (f i).1) v.1 = ∑ i ∈ s, energyInner p lam ℓ (f i).1 v.1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using energyInner_smul_left p lam ℓ 0 (0 : energyDomain p).2.1 (v := v.1)
  | insert a s ha ih =>
      have hmem : ∑ i ∈ s, (f i).1 ∈ energyDomain p := by
        rw [← Submodule.coe_sum (energyDomain p) f s]; exact (∑ i ∈ s, f i).2
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        energyInner_add_left p lam ℓ (f a).2.1 (f a).2.2 hmem.1 hmem.2 v.2.1 v.2.2, ih]

private lemma energyInner_sum_right {n : Type*} (p : SubextremalRNdS) (lam : ℝ) (ℓ : ℕ)
    (s : Finset n) (u : energyDomain p) (f : n → energyDomain p) :
    energyInner p lam ℓ u.1 (∑ j ∈ s, (f j).1) = ∑ j ∈ s, energyInner p lam ℓ u.1 (f j).1 := by
  apply star_injective
  rw [energyInner_conj_symm, star_sum, energyInner_sum_left]
  exact Finset.sum_congr rfl fun j _ ↦ (energyInner_conj_symm p lam ℓ u.1 (f j).1).symm

private lemma sum_support_smul_mem_energyDomain {n : Type*} (p : SubextremalRNdS)
    (e : n → energyDomain p) (s : Finset n) (c : n → ℂ) :
    ∑ i ∈ s, c i • (e i).1 ∈ energyDomain p := by
  have hcoe : (∑ i ∈ s, c i • e i : energyDomain p).1 = ∑ i ∈ s, c i • (e i).1 := by
    rw [Submodule.coe_sum]; exact Finset.sum_congr rfl fun i _ ↦ Submodule.coe_smul _ _
  exact hcoe ▸ (∑ i ∈ s, c i • e i).2

private lemma finset_sum_energyGramMatrix {n : Type*} (p : SubextremalRNdS) (lam : ℝ) (ℓ : ℕ)
    (e : n → energyDomain p) (s : Finset n) (c : n → ℂ) :
    ∑ i ∈ s, ∑ j ∈ s, star (c i) * energyGramMatrix p lam ℓ e i j * c j =
      (energyNormSq p lam ℓ (∑ i ∈ s, c i • (e i).1) : ℂ) := by
  let f : n → energyDomain p := fun i ↦ c i • e i
  let u : energyDomain p := ∑ i ∈ s, f i
  have hf : ∀ i, (f i).1 = c i • (e i).1 := fun i ↦ Submodule.coe_smul _ _
  have hu : u.1 = ∑ i ∈ s, (f i).1 := Submodule.coe_sum (energyDomain p) f s
  have hu' : u.1 = ∑ i ∈ s, c i • (e i).1 := hu.trans (Finset.sum_congr rfl fun i _ ↦ hf i)
  rw [← hu', ← energyInner_self_eq_energyNormSq]
  have h1 : energyInner p lam ℓ u.1 u.1 =
      ∑ i ∈ s, star (c i) * energyInner p lam ℓ (e i).1 u.1 := by
    nth_rw 1 [hu]; rw [energyInner_sum_left]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hf, energyInner_smul_left p lam ℓ (c i) (e i).2.1]
  have h2 : ∀ i, energyInner p lam ℓ (e i).1 u.1 =
      ∑ j ∈ s, c j * energyInner p lam ℓ (e i).1 (e j).1 := fun i ↦ by
    rw [hu, energyInner_sum_right]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hf, energyInner_smul_right p lam ℓ (c j) (e j).2.1]
  rw [h1]
  simp only [h2, energyGramMatrix_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- At `ℓ = 0`, `energyGramMatrix` is positive semidefinite for `λ > 0`. -/
theorem energyGramMatrix_posSemidef_of_ell_zero {n : Type*} (p : SubextremalRNdS)
    {lam : ℝ} (hlam : 0 < lam) (e : n → energyDomain p) :
    (energyGramMatrix p lam 0 e).PosSemidef := by
  refine ⟨energyGramMatrix_isHermitian p lam 0 e, fun x ↦ ?_⟩
  simp only [Finsupp.sum]
  rw [finset_sum_energyGramMatrix]
  have hmem := sum_support_smul_mem_energyDomain p e x.support x
  exact Complex.zero_le_real.mpr (energyNormSq_nonneg_of_ell_zero p hlam hmem.1 hmem.2)

/-- Whenever a nonzero linear combination `∑ j, c j • (e j).1` equals `zeroModePair` on
`[χ_Λ, 1]`, `energyGramMatrix` at `ℓ = 0` has `c` in its kernel, is singular (`det = 0`,
`¬ IsUnit`, `0 ∈ σ`), and is not positive definite. -/
theorem energyGramMatrix_singular_of_zeroMode {n : Type*} [Fintype n] [DecidableEq n]
    (p : SubextremalRNdS) {lam : ℝ} (hlam : 0 < lam) (e : n → energyDomain p) {c : n → ℂ}
    (hc : c ≠ 0)
    (hzm : ∀ χ ∈ Set.Icc p.chiL 1,
      (∑ j, c j • (e j).1).1 χ = zeroModePair.1 χ ∧ (∑ j, c j • (e j).1).2 χ = 0) :
    let G := energyGramMatrix p lam 0 e
    G.IsHermitian ∧ G *ᵥ c = 0 ∧ G.det = 0 ∧ ¬ IsUnit G ∧
      (0 : ℂ) ∈ spectrum ℂ G ∧ ¬ G.PosDef := by
  intro G
  have hsum_mem := sum_support_smul_mem_energyDomain p e Finset.univ c
  have hE0 : energyNormSq p lam 0 (∑ j, c j • (e j).1) = 0 := by
    rw [energyNormSq_eq_zero_iff_of_ell_zero p hlam hsum_mem.1 hsum_mem.2]
    exact ⟨fun χ hχ ↦ (hzm χ hχ).2,
      ⟨1, fun χ hχ ↦ by rw [(hzm χ hχ).1, zeroModePair_fst, one_div]⟩⟩
  have hsesq := gramMatrix_of_sesqForm_singular
    (B := fun u v : energyDomain p ↦ energyInner p lam 0 u.1 v.1)
    (fun u v ↦ (energyInner_conj_symm p lam 0 v.1 u.1).symm)
    (fun u v w ↦ energyInner_add_right p lam 0 u.2.1 u.2.2 v.2.1 v.2.2 w.2.1 w.2.2)
    (fun a _ v ↦ energyInner_smul_right p lam 0 a v.2.1)
    e hc fun i ↦ by
      have hcoe : (∑ j, c j • e j : energyDomain p).1 = ∑ j, c j • (e j).1 := by
        rw [Submodule.coe_sum]; exact Finset.sum_congr rfl fun j _ ↦ Submodule.coe_smul _ _
      rw [hcoe]
      exact energyInner_eq_zero_of_energyNormSq_eq_zero p hlam (e i).2 hsum_mem hE0
  have hquad0 : star c ⬝ᵥ (G *ᵥ c) = 0 := by
    have hdp : star c ⬝ᵥ (G *ᵥ c) = ∑ i, ∑ j, star (c i) * G i j * c j := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hdp, finset_sum_energyGramMatrix, hE0, Complex.ofReal_zero]
  have hpsd := posSemidef_singular_of_zero_norm
    (energyGramMatrix_posSemidef_of_ell_zero p hlam e) hc hquad0
  exact ⟨hsesq.1, hpsd.1, hsesq.2.1, hsesq.2.2.1, hsesq.2.2.2, hpsd.2.2.2.2⟩

/-- For `ℓ ≥ 1` and `λ > 0`, `energyGramMatrix` is strictly positive definite for any family `e`
whose restriction to `[χ_Λ, 1]` is linearly independent. -/
theorem energyGramMatrix_posDef_of_ell_pos {n : Type*} (p : SubextremalRNdS)
    {lam : ℝ} (hlam : 0 < lam) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (e : n → energyDomain p)
    (he : LinearIndependent ℂ (fun i : n ↦
      fun χ : Set.Icc p.chiL 1 ↦ ((e i).1.1 χ.1, (e i).1.2 χ.1))) :
    (energyGramMatrix p lam ℓ e).PosDef := by
  refine ⟨energyGramMatrix_isHermitian p lam ℓ e, fun x hx ↦ ?_⟩
  simp only [Finsupp.sum]
  rw [finset_sum_energyGramMatrix]
  have hmem := sum_support_smul_mem_energyDomain p e x.support x
  have hnn := energyNormSq_nonneg_of_ell_pos p hlam hℓ (∑ i ∈ x.support, x i • (e i).1)
  have hnz : energyNormSq p lam ℓ (∑ i ∈ x.support, x i • (e i).1) ≠ 0 := by
    intro hz
    rw [energyNormSq_eq_zero_iff_of_ell_pos p hlam hℓ (continuousOn_of_contDiffAt hmem.1)
      (continuousOn_deriv_of_contDiffAt hmem.1) hmem.2] at hz
    have hsum0 : Finsupp.linearCombination ℂ
        (fun i : n ↦ fun χ : Set.Icc p.chiL 1 ↦ ((e i).1.1 χ.1, (e i).1.2 χ.1)) x = 0 := by
      rw [Finsupp.linearCombination_apply]
      funext χ; ext
      · simpa [Finsupp.sum, Finset.sum_apply, Prod.fst_sum] using (hz χ.1 χ.2).1
      · simpa [Finsupp.sum, Finset.sum_apply, Prod.snd_sum] using (hz χ.1 χ.2).2
    exact hx (linearIndependent_iff.mp he x hsum0)
  exact Complex.zero_lt_real.mpr (lt_of_le_of_ne hnn (Ne.symm hnz))

/-- Deterministic cosine potential perturbation `δq(χ) = cos(2 π k χ)`
(`eq:deterministic pertubations`). -/
def deterministicPertQ (k : ℝ) (χ : ℝ) : ℂ :=
  (Real.cos (2 * Real.pi * k * χ) : ℂ)

theorem deterministicPertQ_def (k : ℝ) :
    deterministicPertQ k = fun χ ↦ (Real.cos (2 * Real.pi * k * χ) : ℂ) := by rfl

theorem deterministicPertQ_apply (k χ : ℝ) :
    deterministicPertQ k χ = (Real.cos (2 * Real.pi * k * χ) : ℂ) := by rfl

theorem deterministicPertQ_continuousOn (p : SubextremalRNdS) (k : ℝ) :
    ContinuousOn (deterministicPertQ k) (Set.Icc p.chiL 1) := by
  rw [deterministicPertQ_def]; fun_prop

theorem exists_deterministicPertQ_ne_zero (p : SubextremalRNdS) (k : ℝ) :
    ∃ χ₀ ∈ Set.Icc p.chiL 1, deterministicPertQ k χ₀ ≠ 0 := by
  by_contra! hall
  simp only [deterministicPertQ_apply, Complex.ofReal_eq_zero] at hall
  have h1 := hall 1 ⟨p.chiL_lt_one.le, le_rfl⟩
  by_cases hk : k = 0
  · simp [hk] at h1
  · obtain ⟨χ, hχ⟩ := exists_between p.chiL_lt_one
    have hd : deriv (fun x : ℝ ↦ Real.cos (2 * Real.pi * k * x)) χ = 0 := by
      have hev : (fun x : ℝ ↦ Real.cos (2 * Real.pi * k * x)) =ᶠ[𝓝 χ] fun _ ↦ 0 :=
        Filter.Eventually.mono (Ioo_mem_nhds hχ.1 hχ.2) fun y hy ↦
          hall y (Set.Ioo_subset_Icc_self hy)
      simp [hev.deriv_eq]
    have hcos_d : HasDerivAt (fun x : ℝ ↦ Real.cos (2 * Real.pi * k * x))
        (-Real.sin (2 * Real.pi * k * χ) * (2 * Real.pi * k)) χ :=
      (Real.hasDerivAt_cos _).comp χ
        (by simpa using (hasDerivAt_id χ).const_mul (2 * Real.pi * k))
    rw [hcos_d.deriv] at hd
    have hsin : Real.sin (2 * Real.pi * k * χ) = 0 :=
      neg_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right
        (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hk))
    have hss := Real.sin_sq_add_cos_sq (2 * Real.pi * k * χ)
    rw [hsin, hall χ (Set.Ioo_subset_Icc_self hχ)] at hss
    norm_num at hss

/-- For any continuous `δq` not identically zero on `[χ_Λ, 1]`, the potential perturbation
`potentialPertOp p lam δq zeroModePair` has strictly positive `ℓ = 0` energy norm. -/
theorem energyNormSq_perturbation_zeroMode_pos (p : SubextremalRNdS) {lam : ℝ} (hlam : 0 < lam)
    {δq : ℝ → ℂ} (hδq : ContinuousOn δq (Set.Icc p.chiL 1))
    (hχ₀ : ∃ χ₀ ∈ Set.Icc p.chiL 1, δq χ₀ ≠ 0) :
    0 < energyNormSq p lam 0 (potentialPertOp p lam δq zeroModePair) := by
  have hu := potentialPertOp_mem_energyDomain p hlam hδq (zeroModePair_mem_energyDomain p)
  refine lt_of_le_of_ne (energyNormSq_nonneg_of_ell_zero p hlam hu.1 hu.2) (Ne.symm fun hz ↦ ?_)
  rw [energyNormSq_eq_zero_iff_of_ell_zero p hlam hu.1 hu.2] at hz
  obtain ⟨χ₀, hχ₀_mem, hδq₀⟩ := hχ₀
  have h0 := hz.1 χ₀ hχ₀_mem
  have hw0 : (p.metricW lam χ₀ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (p.metricW_pos_on_Icc hlam hχ₀_mem).ne'
  have hχ_c : (χ₀ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le p.chiL_pos hχ₀_mem.1).ne'
  simp only [potentialPertOp_snd, zeroModePair_fst, neg_mul, neg_eq_zero, mul_eq_zero,
    div_eq_zero_iff, inv_eq_zero] at h0
  rcases h0 with (h | h) | h <;> contradiction

/-- Specialization of `energyNormSq_perturbation_zeroMode_pos` to `deterministicPertQ k`. -/
theorem energyNormSq_deterministicPertQ_zeroMode_pos (p : SubextremalRNdS) {lam : ℝ}
    (hlam : 0 < lam) (k : ℝ) :
    0 < energyNormSq p lam 0 (potentialPertOp p lam (deterministicPertQ k) zeroModePair) :=
  energyNormSq_perturbation_zeroMode_pos p hlam (deterministicPertQ_continuousOn p k)
    (exists_deterministicPertQ_ne_zero p k)

/-- Unboundedness of `potentialPertOp` on `energyDomain p` at `ℓ = 0`: no constant `C` satisfies
`‖δL₁ u‖_E^2 ≤ C ‖u‖_E^2` for all `u ∈ energyDomain p`. -/
theorem no_energyNorm_bound_potentialPertOp_ell_zero (p : SubextremalRNdS) {lam : ℝ}
    (hlam : 0 < lam) {δq : ℝ → ℂ} (hδq : ContinuousOn δq (Set.Icc p.chiL 1))
    (hχ₀ : ∃ χ₀ ∈ Set.Icc p.chiL 1, δq χ₀ ≠ 0) :
    ¬ ∃ C : ℝ, ∀ u ∈ energyDomain p,
      energyNormSq p lam 0 (potentialPertOp p lam δq u) ≤ C * energyNormSq p lam 0 u := by
  rintro ⟨C, hC⟩
  have hle := hC zeroModePair (zeroModePair_mem_energyDomain p)
  rw [energyNormSq_zeroMode_eq_zero, mul_zero] at hle
  linarith [energyNormSq_perturbation_zeroMode_pos p hlam hδq hχ₀]

/-- Lower bound on `‖E‖_E^2` from a small positive eigenvalue `lam0` of `H` whose eigenvector `v₀`
is mapped by `E` to `z`: `‖z‖_H^2 / (lam0 ‖v₀‖_2^2) ≤ ‖E‖_E^2`. -/
theorem discretized_invH_pert_norm_blowup {n : Type*} [Fintype n]
    {H E : Matrix n n ℂ} (hH : H.PosDef) {lam0 : ℝ} (hlam0 : 0 < lam0) {v₀ : n → ℂ} (hv₀ : v₀ ≠ 0)
    (heig : H *ᵥ v₀ = (lam0 : ℂ) • v₀) {z : n → ℂ} (hEz : E *ᵥ v₀ = z) :
    RCLike.re (star v₀ ⬝ᵥ (H *ᵥ v₀)) = lam0 * ‖WithLp.toLp 2 v₀‖ ^ 2 ∧
      (z ≠ 0 → 0 < energyNorm H z) ∧
      energyNorm H z ^ 2 / (lam0 * ‖WithLp.toLp 2 v₀‖ ^ 2) ≤ inducedEnergyNorm H E ^ 2 := by
  have hl2_sq : RCLike.re (star v₀ ⬝ᵥ v₀) = ‖WithLp.toLp 2 v₀‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Complex.conj_mul', ← Complex.ofReal_pow]
  have hv₀_re : RCLike.re (star v₀ ⬝ᵥ (H *ᵥ v₀)) = lam0 * ‖WithLp.toLp 2 v₀‖ ^ 2 := by
    rw [heig, dotProduct_smul, smul_eq_mul, RCLike.re_eq_complex_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ← RCLike.re_eq_complex_re]
    exact congrArg (lam0 * ·) hl2_sq
  have hv₀_energy : energyNorm H v₀ ^ 2 = lam0 * ‖WithLp.toLp 2 v₀‖ ^ 2 := by
    rw [energyNorm_def, Real.sq_sqrt (by rw [hv₀_re]; positivity), hv₀_re]
  have hz_pos : z ≠ 0 → 0 < energyNorm H z := fun hz ↦ by
    rw [energyNorm_def]
    exact Real.sqrt_pos.mpr (Complex.pos_iff.mp (hH.dotProduct_mulVec_pos hz)).1
  have hmul : energyNorm H z ≤ inducedEnergyNorm H E * energyNorm H v₀ := by
    rw [← hEz]; exact energyNorm_mulVec_le H hH E v₀
  have hneg : -(inducedEnergyNorm H E * energyNorm H v₀) ≤ energyNorm H z := by
    linarith [energyNorm_nonneg H z,
      mul_nonneg (inducedEnergyNorm_nonneg H E) (energyNorm_nonneg H v₀)]
  have hsq :
      energyNorm H z ^ 2 ≤ inducedEnergyNorm H E ^ 2 * (lam0 * ‖WithLp.toLp 2 v₀‖ ^ 2) := by
    calc energyNorm H z ^ 2
      _ ≤ (inducedEnergyNorm H E * energyNorm H v₀) ^ 2 := sq_le_sq' hneg hmul
      _ = inducedEnergyNorm H E ^ 2 * (lam0 * ‖WithLp.toLp 2 v₀‖ ^ 2) := by
          rw [mul_pow, hv₀_energy]
  have hl2_pos : 0 < ‖WithLp.toLp 2 v₀‖ :=
    norm_pos_iff.mpr fun h ↦ hv₀ (by simpa using congrArg WithLp.ofLp h)
  exact ⟨hv₀_re, hz_pos, (div_le_iff₀ (mul_pos hlam0 (sq_pos_of_pos hl2_pos))).mpr hsq⟩

/-- Grid-refinement blowup (`‖δL₁‖_E⁻¹ → 0`) whenever the lowest eigenvalue `lam0 → 0⁺` on a
bounded-norm eigenvector sequence `v₀` with `c ≤ ‖E v₀‖_H`. -/
theorem tendsto_inv_inducedEnergyNorm_zero {α : Type*} {F : Filter α} {n : α → Type*}
    [∀ k, Fintype (n k)] {H E : ∀ k, Matrix (n k) (n k) ℂ}
    {lam0 : α → ℝ} {v₀ : ∀ k, n k → ℂ} {M c : ℝ} (hM : 0 < M) (hc : 0 < c)
    (hH : ∀ᶠ k in F, (H k).PosDef) (hlam0_pos : ∀ᶠ k in F, 0 < lam0 k)
    (hlam0_tend : Tendsto lam0 F (𝓝 0)) (hv₀_ne : ∀ᶠ k in F, v₀ k ≠ 0)
    (hv₀_le : ∀ᶠ k in F, ‖WithLp.toLp 2 (v₀ k)‖ ≤ M)
    (heig : ∀ᶠ k in F, H k *ᵥ v₀ k = (lam0 k : ℂ) • v₀ k)
    (hEnz : ∀ᶠ k in F, c ≤ energyNorm (H k) (E k *ᵥ v₀ k)) :
    Tendsto (fun k ↦ (inducedEnergyNorm (H k) (E k))⁻¹) F (𝓝 0) := by
  have hbound : ∀ᶠ k in F,
      0 ≤ (inducedEnergyNorm (H k) (E k))⁻¹ ∧
        (inducedEnergyNorm (H k) (E k))⁻¹ ≤ Real.sqrt (lam0 k) * M / c := by
    filter_upwards [hH, hlam0_pos, hv₀_ne, hv₀_le, heig, hEnz]
    intro k hkH hk_pos hk_ne hk_le hk_eig hk_E
    have hlow := (discretized_invH_pert_norm_blowup (E := E k) hkH hk_pos hk_ne hk_eig rfl).2.2
    have hnorm_pos : 0 < ‖WithLp.toLp 2 (v₀ k)‖ :=
      norm_pos_iff.mpr fun h ↦ hk_ne (by simpa using congrArg WithLp.ofLp h)
    have hc_le : c ^ 2 / (lam0 k * M ^ 2) ≤ inducedEnergyNorm (H k) (E k) ^ 2 := by
      calc c ^ 2 / (lam0 k * M ^ 2)
        _ ≤ c ^ 2 / (lam0 k * ‖WithLp.toLp 2 (v₀ k)‖ ^ 2) :=
            div_le_div_of_nonneg_left (sq_nonneg c) (mul_pos hk_pos (sq_pos_of_pos hnorm_pos))
              (by gcongr)
        _ ≤ energyNorm (H k) (E k *ᵥ v₀ k) ^ 2 / (lam0 k * ‖WithLp.toLp 2 (v₀ k)‖ ^ 2) := by
            gcongr
        _ ≤ inducedEnergyNorm (H k) (E k) ^ 2 := hlow
    have hsqrt_le : c / (Real.sqrt (lam0 k) * M) ≤ inducedEnergyNorm (H k) (E k) := by
      rw [← Real.sqrt_sq (inducedEnergyNorm_nonneg (H k) (E k)),
        ← Real.sqrt_sq (div_nonneg hc.le (mul_nonneg (Real.sqrt_nonneg _) hM.le)),
        div_pow, mul_pow, Real.sq_sqrt hk_pos.le]
      exact Real.sqrt_le_sqrt hc_le
    refine ⟨inv_nonneg.mpr (inducedEnergyNorm_nonneg (H k) (E k)), ?_⟩
    simpa [inv_div] using
      inv_anti₀ (div_pos hc (mul_pos (Real.sqrt_pos.mpr hk_pos) hM)) hsqrt_le
  have hsqrt_tend : Tendsto (fun k ↦ Real.sqrt (lam0 k) * M / c) F (𝓝 0) := by
    have ht : Tendsto (fun k ↦ Real.sqrt (lam0 k)) F (𝓝 0) := by
      simpa [Function.comp_def] using
        (Real.continuous_sqrt.continuousAt.tendsto.comp hlam0_tend)
    simpa using (ht.mul_const M).div_const c
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt_tend
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

/-! ## 4. Conservative `L₂ = 0` Mode Analysis (`sec:l0_selfadjoint`) -/

private lemma contDiffAt_deriv_snd {U : ℝ × ℝ → ℂ} {τ χ : ℝ} (hU : ContDiffAt ℝ 2 U (τ, χ)) :
    ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦ deriv (fun y ↦ U (q.1, y)) q.2) (τ, χ) := by
  have heq : (fun q : ℝ × ℝ ↦ deriv (fun y ↦ U (q.1, y)) q.2) =ᶠ[𝓝 (τ, χ)]
      fun q ↦ fderiv ℝ U q ((0 : ℝ), (1 : ℝ)) := by
    refine ((hU.eventually (by simp)).mono fun _ h ↦ h.differentiableAt two_ne_zero).mono
      fun q hq ↦ ?_
    have hc := hq.hasFDerivAt.comp q.2
      ((hasFDerivAt_const (𝕜 := ℝ) q.1 q.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) q.2))
    simpa [Function.comp_def] using hc.hasDerivAt.deriv
  exact (((ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), (1 : ℝ))).contDiff.contDiffAt).comp (τ, χ)
    (hU.fderiv_right (m := 1) (by norm_num))).congr_of_eventuallyEq heq

private lemma contDiff_norm_sq_complex : ContDiff ℝ 1 (fun z : ℂ ↦ ‖z‖ ^ 2) := by
  have hfun : (fun z : ℂ ↦ ‖z‖ ^ 2) = fun z ↦ Complex.reCLM z ^ 2 + Complex.imCLM z ^ 2 := by
    ext z; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, pow_two, pow_two]; rfl
  rw [hfun]; fun_prop

private lemma continuousOn_opL1_local (p : SubextremalRNdS) {lam : ℝ} (hlam : 0 < lam) (ℓ : ℕ)
    {ψ : ℝ → ℂ} (hψ : ∀ χ ∈ Set.Icc p.chiL 1, ContDiffAt ℝ 2 ψ χ) :
    ContinuousOn (opL1 p lam ℓ ψ) (Set.Icc p.chiL 1) := by
  rw [opL1_def]
  have hw_inv : ContinuousOn (fun χ ↦ (p.metricW lam χ : ℂ)⁻¹) (Set.Icc p.chiL 1) :=
    (Complex.continuous_ofReal.comp_continuousOn
      (p.contDiff_metricW lam 0).continuous.continuousOn).inv₀ fun χ hχ ↦ by
      simpa using (p.metricW_pos_on_Icc hlam hχ).ne'
  have hdp := continuousOn_deriv_of_contDiffAt fun χ hχ ↦
    ((Complex.ofRealCLM.contDiff.contDiffAt).comp χ (p.contDiff_metricP lam 1).contDiffAt).mul
      (contDiffAt_deriv_of_ge (m := 1) (hψ χ hχ))
  have hq : ContinuousOn (fun χ ↦ (potentialQ p lam ℓ χ : ℂ)) (Set.Icc p.chiL 1) :=
    Complex.continuous_ofReal.comp_continuousOn (potentialQ_continuousOn_Icc p lam ℓ)
  exact hw_inv.mul
    (hdp.sub (hq.mul (continuousOn_of_contDiffAt fun χ hχ ↦ (hψ χ hχ).of_le (by simp))))

private lemma intervalIntegrable_opL_cross_local (p : SubextremalRNdS) (lam : ℝ) (ℓ : ℕ)
    {u v : (ℝ → ℂ) × (ℝ → ℂ)}
    (hu1 : ContinuousOn u.1 (Set.Icc p.chiL 1))
    (hu1' : ContinuousOn (deriv u.1) (Set.Icc p.chiL 1))
    (hu2 : ContinuousOn u.2 (Set.Icc p.chiL 1)) (hv1 : ContinuousOn v.1 (Set.Icc p.chiL 1))
    (hv1' : ContinuousOn (deriv v.1) (Set.Icc p.chiL 1))
    (hv2 : ContinuousOn v.2 (Set.Icc p.chiL 1)) :
    IntervalIntegrable (fun χ ↦
      (p.metricW lam χ : ℂ) * star (u.2 χ) * v.2 χ +
      (p.metricP lam χ : ℂ) * star (deriv u.1 χ) * deriv v.1 χ +
      (potentialQ p lam ℓ χ : ℂ) * star (u.1 χ) * v.1 χ) MeasureTheory.volume p.chiL 1 := by
  have hw : ContinuousOn (fun χ ↦ (p.metricW lam χ : ℂ)) (Set.Icc p.chiL 1) :=
    Complex.continuous_ofReal.comp_continuousOn (p.contDiff_metricW lam 0).continuous.continuousOn
  have hp : ContinuousOn (fun χ ↦ (p.metricP lam χ : ℂ)) (Set.Icc p.chiL 1) :=
    Complex.continuous_ofReal.comp_continuousOn (p.contDiff_metricP lam 0).continuous.continuousOn
  have hq : ContinuousOn (fun χ ↦ (potentialQ p lam ℓ χ : ℂ)) (Set.Icc p.chiL 1) :=
    Complex.continuous_ofReal.comp_continuousOn (potentialQ_continuousOn_Icc p lam ℓ)
  exact (((hw.mul hu2.star).mul hv2).add ((hp.mul hu1'.star).mul hv1') |>.add
    ((hq.mul hu1.star).mul hv1)).intervalIntegrable_of_Icc p.chiL_lt_one.le

/-- Conservation of energy along regular solutions of the `L₂ = 0` conservative evolution
system `u_{,τ} = i L_sa u`. -/
theorem energyNormSq_opLZeroL2_deriv_zero (p : SubextremalRNdS) {lam : ℝ} (hlam : 0 < lam) (ℓ : ℕ)
    {u : ℝ → (ℝ → ℂ) × (ℝ → ℂ)} {τ₀ : ℝ}
    (hu1 : ∀ τ, ∀ χ ∈ Set.Icc p.chiL 1,
      ContDiffAt ℝ 2 (Function.uncurry fun t x ↦ (u t).1 x) (τ, χ))
    (hu2 : ∀ τ, ∀ χ ∈ Set.Icc p.chiL 1,
      ContDiffAt ℝ 1 (Function.uncurry fun t x ↦ (u t).2 x) (τ, χ))
    (hpde1 : ∀ χ ∈ Set.Icc p.chiL 1,
      deriv (fun t ↦ (u t).1 χ) τ₀ = Complex.I * (opLZeroL2 p lam ℓ (u τ₀)).1 χ)
    (hpde2 : ∀ χ ∈ Set.Icc p.chiL 1,
      deriv (fun t ↦ (u t).2 χ) τ₀ = Complex.I * (opLZeroL2 p lam ℓ (u τ₀)).2 χ) :
    deriv (fun τ ↦ energyNormSq p lam ℓ (u τ)) τ₀ = 0 := by
  let U₁ : ℝ × ℝ → ℂ := Function.uncurry fun t x ↦ (u t).1 x
  let f : ℝ → ℝ → ℝ := fun t χ ↦ p.metricW lam χ * ‖(u t).2 χ‖ ^ 2 +
    p.metricP lam χ * ‖deriv (u t).1 χ‖ ^ 2 + potentialQ p lam ℓ χ * ‖(u t).1 χ‖ ^ 2
  have hf_at : ∀ τ, ∀ χ ∈ Set.Icc p.chiL 1, ContDiffAt ℝ 1 f.uncurry (τ, χ) := fun τ χ hχ ↦ by
    have hw := ((p.contDiff_metricW lam 1).contDiffAt (x := χ)).comp (τ, χ) contDiffAt_snd
    have hp := ((p.contDiff_metricP lam 1).contDiffAt (x := χ)).comp (τ, χ) contDiffAt_snd
    have hq := (contDiffAt_potentialQ p lam ℓ 1
      (lt_of_lt_of_le p.chiL_pos hχ.1).ne').comp (τ, χ) contDiffAt_snd
    have h1 := contDiff_norm_sq_complex.contDiffAt.comp (τ, χ) ((hu1 τ χ hχ).of_le (by simp))
    have h2 := contDiff_norm_sq_complex.contDiffAt.comp (τ, χ) (hu2 τ χ hχ)
    have h1' := contDiff_norm_sq_complex.contDiffAt.comp (τ, χ)
      (contDiffAt_deriv_snd (hu1 τ χ hχ))
    exact ((hw.mul h2).add (hp.mul h1')).add (hq.mul h1)
  have hf_cd : ContDiffOn ℝ 1 f.uncurry (Set.univ ×ˢ [[p.chiL, 1]]) := fun ⟨τ, χ⟩ hmem ↦ by
    rw [Set.uIcc_of_le p.chiL_lt_one.le] at hmem; exact (hf_at τ χ hmem.2).contDiffWithinAt
  have hint_fd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn
    (μ := MeasureTheory.volume) (x₀ := τ₀) (a := p.chiL) (b := 1) Filter.univ_mem hf_cd
  have h_cont_fd : ContinuousOn (fun χ ↦ fderiv ℝ (fun t ↦ f t χ) τ₀) (Set.Icc p.chiL 1) := by
    have h_eq : Set.EqOn (fun χ ↦ fderiv ℝ (fun t ↦ f t χ) τ₀)
        (fun χ ↦ (fderiv ℝ f.uncurry (τ₀, χ)).comp ((ContinuousLinearMap.id ℝ ℝ).prod 0))
        (Set.Icc p.chiL 1) := fun χ hχ ↦ by
      have hd : DifferentiableAt ℝ f.uncurry (τ₀, χ) :=
        (hf_at τ₀ χ hχ).differentiableAt one_ne_zero
      exact (hd.hasFDerivAt.comp τ₀ ((hasFDerivAt_id (𝕜 := ℝ) τ₀).prodMk
        (hasFDerivAt_const (𝕜 := ℝ) χ τ₀))).fderiv
    have hc : ContinuousOn (fun χ ↦ fderiv ℝ f.uncurry (τ₀, χ)) (Set.Icc p.chiL 1) := fun χ hχ ↦
      (((hf_at τ₀ χ hχ).fderiv_right (m := 0) (by simp)).continuousAt.comp
        (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
    exact (hc.clm_comp continuousOn_const).congr h_eq
  have h_int_deriv : HasDerivAt (fun t ↦ ∫ χ in p.chiL..1, f t χ)
      (∫ χ in p.chiL..1, deriv (fun t ↦ f t χ) τ₀) τ₀ := by
    have h_app := ContinuousLinearMap.intervalIntegral_apply (μ := MeasureTheory.volume)
      (h_cont_fd.intervalIntegrable_of_Icc p.chiL_lt_one.le) (1 : ℝ)
    simpa [h_app] using hint_fd.hasDerivAt
  have h1₀ : ∀ χ ∈ Set.Icc p.chiL 1, ContDiffAt ℝ 2 (u τ₀).1 χ := fun χ hχ ↦
    (hu1 τ₀ χ hχ).comp χ (contDiffAt_const.prodMk contDiffAt_id)
  have h2₀ : ∀ χ ∈ Set.Icc p.chiL 1, ContDiffAt ℝ 1 (u τ₀).2 χ := fun χ hχ ↦
    (hu2 τ₀ χ hχ).comp χ (contDiffAt_const.prodMk contDiffAt_id)
  let H : ℝ → ℂ := fun χ ↦
    (p.metricW lam χ : ℂ) * star ((u τ₀).2 χ) * (Complex.I * (opLZeroL2 p lam ℓ (u τ₀)).2 χ) +
    (p.metricP lam χ : ℂ) * star (deriv (u τ₀).1 χ) *
      deriv (fun x ↦ Complex.I * (opLZeroL2 p lam ℓ (u τ₀)).1 x) χ +
    (potentialQ p lam ℓ χ : ℂ) * star ((u τ₀).1 χ) * (Complex.I * (opLZeroL2 p lam ℓ (u τ₀)).1 χ)
  let v₀ : (ℝ → ℂ) × (ℝ → ℂ) :=
    (fun χ ↦ Complex.I * (-Complex.I * (u τ₀).2 χ),
     fun χ ↦ Complex.I * (-Complex.I * opL1 p lam ℓ (u τ₀).1 χ))
  have hv₀_eq1 : ∀ χ, Complex.I * (opLZeroL2 p lam ℓ (u τ₀)).1 χ = v₀.1 χ := fun χ ↦ by
    simp [v₀, opLZeroL2_fst]
  have hv₀_eq2 : ∀ χ, Complex.I * (opLZeroL2 p lam ℓ (u τ₀)).2 χ = v₀.2 χ := fun χ ↦ by
    simp [v₀, opLZeroL2_snd]
  have hH_eq : H = fun χ ↦
      (p.metricW lam χ : ℂ) * star ((u τ₀).2 χ) * v₀.2 χ +
      (p.metricP lam χ : ℂ) * star (deriv (u τ₀).1 χ) * deriv v₀.1 χ +
      (potentialQ p lam ℓ χ : ℂ) * star ((u τ₀).1 χ) * v₀.1 χ := by
    ext χ; simp only [H, hv₀_eq1, hv₀_eq2]
  have hH_int : IntervalIntegrable H MeasureTheory.volume p.chiL 1 := by
    rw [hH_eq]
    exact intervalIntegrable_opL_cross_local p lam ℓ (u := u τ₀) (v := v₀)
      (continuousOn_of_contDiffAt fun χ hχ ↦ (h1₀ χ hχ).of_le (by simp))
      (continuousOn_deriv_of_contDiffAt fun χ hχ ↦ (h1₀ χ hχ).of_le (by simp))
      (continuousOn_of_contDiffAt h2₀)
      (continuousOn_const.mul (continuousOn_const.mul (continuousOn_of_contDiffAt h2₀)))
      (continuousOn_deriv_of_contDiffAt fun χ hχ ↦
        contDiffAt_const.mul (contDiffAt_const.mul (h2₀ χ hχ)))
      (continuousOn_const.mul (continuousOn_const.mul (continuousOn_opL1_local p hlam ℓ h1₀)))
  have h_re_int : (1 / 2 : ℝ) * ∫ χ in p.chiL..1, deriv (fun t ↦ f t χ) τ₀ =
      (∫ χ in p.chiL..1, H χ).re := by
    rw [← RCLike.re_eq_complex_re, ← intervalIntegral.intervalIntegral_re hH_int,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_Ioo_of_le p.chiL_lt_one.le fun χ hχ ↦ ?_
    have hχ_icc := Set.Ioo_subset_Icc_self hχ
    have hd1 : HasDerivAt (fun t ↦ (u t).1 χ)
        (Complex.I * (opLZeroL2 p lam ℓ (u τ₀)).1 χ) τ₀ := by
      rw [← hpde1 χ hχ_icc]
      exact ((((hu1 τ₀ χ hχ_icc).differentiableAt two_ne_zero).hasFDerivAt.comp τ₀
        ((hasFDerivAt_id (𝕜 := ℝ) τ₀).prodMk
          (hasFDerivAt_const (𝕜 := ℝ) χ τ₀))).hasDerivAt).differentiableAt.hasDerivAt
    have hd2 : HasDerivAt (fun t ↦ (u t).2 χ)
        (Complex.I * (opLZeroL2 p lam ℓ (u τ₀)).2 χ) τ₀ := by
      rw [← hpde2 χ hχ_icc]
      exact ((((hu2 τ₀ χ hχ_icc).differentiableAt one_ne_zero).hasFDerivAt.comp τ₀
        ((hasFDerivAt_id (𝕜 := ℝ) τ₀).prodMk
          (hasFDerivAt_const (𝕜 := ℝ) χ τ₀))).hasDerivAt).differentiableAt.hasDerivAt
    have hd1' : HasDerivAt (fun t ↦ deriv (u t).1 χ)
        (deriv (fun x ↦ Complex.I * (opLZeroL2 p lam ℓ (u τ₀)).1 x) χ) τ₀ := by
      have hpde_ev : (fun x ↦ deriv (fun t ↦ U₁ (t, x)) τ₀) =ᶠ[𝓝 χ]
          fun x ↦ Complex.I * (opLZeroL2 p lam ℓ (u τ₀)).1 x :=
        Filter.Eventually.mono (Ioo_mem_nhds hχ.1 hχ.2) fun x hx ↦
          hpde1 x (Set.Ioo_subset_Icc_self hx)
      have hcomm : deriv (fun t ↦ deriv (fun y ↦ U₁ (t, y)) χ) τ₀ =
          deriv (fun x ↦ deriv (fun t ↦ U₁ (t, x)) τ₀) χ :=
        _root_.deriv_deriv_comm (g := U₁) (t := τ₀) (x := χ)
          (by rw [minSmoothness_of_isRCLikeNormedField]; exact hu1 τ₀ χ hχ_icc)
      rw [← hpde_ev.deriv_eq, ← hcomm]
      exact ((((contDiffAt_deriv_snd (hu1 τ₀ χ hχ_icc)).differentiableAt
        one_ne_zero).hasFDerivAt.comp τ₀ ((hasFDerivAt_id (𝕜 := ℝ) τ₀).prodMk
          (hasFDerivAt_const (𝕜 := ℝ) χ τ₀))).hasDerivAt).differentiableAt.hasDerivAt
    have hft := (((hasDerivAt_norm_sq_complex hd2).const_mul (p.metricW lam χ)).add
      ((hasDerivAt_norm_sq_complex hd1').const_mul (p.metricP lam χ))).add
      ((hasDerivAt_norm_sq_complex hd1).const_mul (potentialQ p lam ℓ χ))
    rw [show deriv (fun t ↦ f t χ) τ₀ = _ from hft.deriv]
    simp [H, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
  have h_inner_eq : ∫ χ in p.chiL..1, H χ =
      2 * energyInner p lam ℓ (u τ₀) (Complex.I • opLZeroL2 p lam ℓ (u τ₀)) := by
    rw [energyInner_def, ← mul_assoc, show (2 : ℂ) * (1 / 2 : ℂ) = 1 by norm_num, one_mul]
    simp only [H, Prod.smul_fst, Prod.smul_snd, Pi.smul_def, smul_eq_mul]
  have hL_cont : ∀ χ ∈ Set.Icc p.chiL 1, ContDiffAt ℝ 1 (opLZeroL2 p lam ℓ (u τ₀)).1 χ :=
    fun χ hχ ↦ (contDiffAt_const.mul (h2₀ χ hχ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (congr_fun (opLZeroL2_fst p lam ℓ (u τ₀))))
  simp_rw [energyNormSq_def]
  rw [(h_int_deriv.const_mul (1 / 2 : ℝ)).deriv, h_re_int, h_inner_eq,
    energyInner_smul_right p lam ℓ Complex.I hL_cont]
  set z : ℂ := energyInner p lam ℓ (u τ₀) (opLZeroL2 p lam ℓ (u τ₀))
  have hsym : star z = z := by
    rw [show star z = energyInner p lam ℓ (opLZeroL2 p lam ℓ (u τ₀)) (u τ₀) from
      energyInner_conj_symm p lam ℓ (u τ₀) (opLZeroL2 p lam ℓ (u τ₀))]
    exact (energyInner_opLZeroL2_eq p hlam ℓ h1₀ h2₀ h1₀ h2₀).symm
  have him : z.im = 0 := by
    have him' := congrArg Complex.im hsym
    simp only [Complex.star_def, Complex.conj_im] at him'; linarith
  simp [Complex.mul_re, him]

/-- Every eigenmode of `opLZeroL2` with nonzero energy norm has a real eigenvalue `ω.im = 0`. -/
theorem opLZeroL2_eigenvalue_real (p : SubextremalRNdS) {lam : ℝ} (hlam : 0 < lam) (ℓ : ℕ)
    {v : (ℝ → ℂ) × (ℝ → ℂ)} {ω : ℂ}
    (hv1 : ∀ χ ∈ Set.Icc p.chiL 1, ContDiffAt ℝ 2 v.1 χ)
    (hv2 : ∀ χ ∈ Set.Icc p.chiL 1, ContDiffAt ℝ 1 v.2 χ)
    (heig : ∀ χ ∈ Set.Icc p.chiL 1,
      (opLZeroL2 p lam ℓ v).1 χ = ω * v.1 χ ∧ (opLZeroL2 p lam ℓ v).2 χ = ω * v.2 χ)
    (hE : energyNormSq p lam ℓ v ≠ 0) : ω.im = 0 := by
  have hsym := energyInner_opLZeroL2_eq p hlam ℓ hv1 hv2 hv1 hv2
  have hcongr : ∫ χ in p.chiL..1,
      ((p.metricW lam χ : ℂ) * star (v.2 χ) * (opLZeroL2 p lam ℓ v).2 χ +
        (p.metricP lam χ : ℂ) * star (deriv v.1 χ) * deriv (opLZeroL2 p lam ℓ v).1 χ +
        (potentialQ p lam ℓ χ : ℂ) * star (v.1 χ) * (opLZeroL2 p lam ℓ v).1 χ) =
      ∫ χ in p.chiL..1, ω * ((p.metricW lam χ : ℂ) * star (v.2 χ) * v.2 χ +
        (p.metricP lam χ : ℂ) * star (deriv v.1 χ) * deriv v.1 χ +
        (potentialQ p lam ℓ χ : ℂ) * star (v.1 χ) * v.1 χ) := by
    refine intervalIntegral.integral_congr_Ioo_of_le p.chiL_lt_one.le fun χ hχ ↦ ?_
    have hχ' := Set.Ioo_subset_Icc_self hχ
    have hev : (opLZeroL2 p lam ℓ v).1 =ᶠ[𝓝 χ] fun x ↦ ω * v.1 x :=
      Filter.Eventually.mono (Ioo_mem_nhds hχ.1 hχ.2) fun x hx ↦
        (heig x (Set.Ioo_subset_Icc_self hx)).1
    have hd : deriv (opLZeroL2 p lam ℓ v).1 χ = ω * deriv v.1 χ := by
      rw [hev.deriv_eq, deriv_const_mul _ ((hv1 χ hχ').differentiableAt two_ne_zero)]
    rw [(heig χ hχ').1, (heig χ hχ').2, hd]; ring
  have hr : energyInner p lam ℓ v (opLZeroL2 p lam ℓ v) = ω * (energyNormSq p lam ℓ v : ℂ) := by
    rw [← energyInner_self_eq_energyNormSq p lam ℓ v, energyInner_def, energyInner_def,
      hcongr, intervalIntegral.integral_const_mul]; ring
  have hl : energyInner p lam ℓ (opLZeroL2 p lam ℓ v) v =
      star ω * (energyNormSq p lam ℓ v : ℂ) := by
    rw [← energyInner_conj_symm, hr, star_mul, Complex.star_def, Complex.conj_ofReal,
      ← Complex.star_def, mul_comm]
  rw [hr, hl] at hsym
  have him := congrArg Complex.im hsym
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    Complex.star_def, Complex.conj_im] at him
  have hzero : 2 * ω.im * energyNormSq p lam ℓ v = 0 := by linarith
  have := (mul_eq_zero.mp hzero).resolve_right hE
  linarith

/-- Every nontrivial `ℓ = 0` eigenmode at nonzero frequency `ω ≠ 0` has strictly positive energy
norm `0 < energyNormSq p lam 0 v`. -/
theorem energyNormSq_pos_of_eigenmode_ell_zero (p : SubextremalRNdS) {lam : ℝ} (hlam : 0 < lam)
    {v : (ℝ → ℂ) × (ℝ → ℂ)} {ω : ℂ} (hv : v ∈ energyDomain p) (hω : ω ≠ 0)
    (heig1 : ∀ χ ∈ Set.Icc p.chiL 1, (opL p lam 0 v).1 χ = ω * v.1 χ)
    (hne : ∃ χ ∈ Set.Icc p.chiL 1, v.1 χ ≠ 0 ∨ v.2 χ ≠ 0) :
    0 < energyNormSq p lam 0 v := by
  refine lt_of_le_of_ne (energyNormSq_nonneg_of_ell_zero p hlam hv.1 hv.2) (Ne.symm fun hz ↦ ?_)
  rw [energyNormSq_eq_zero_iff_of_ell_zero p hlam hv.1 hv.2] at hz
  obtain ⟨χ, hχ, hneχ⟩ := hne
  have hv2 : v.2 χ = 0 := hz.1 χ hχ
  have heq := heig1 χ hχ
  simp only [opL_fst, hv2, mul_zero] at heq
  exact hneχ.elim (fun h ↦ h ((mul_eq_zero.mp heq.symm).resolve_left hω)) (fun h ↦ h hv2)

/-- Every nontrivial `C^{2,1}` eigenmode of `opLZeroL2` at `ℓ = 0` has a real eigenvalue
`ω.im = 0`. -/
theorem opLZeroL2_nonzero_eigenmode_real_ell_zero (p : SubextremalRNdS) {lam : ℝ} (hlam : 0 < lam)
    {v : (ℝ → ℂ) × (ℝ → ℂ)} {ω : ℂ}
    (hv1 : ∀ χ ∈ Set.Icc p.chiL 1, ContDiffAt ℝ 2 v.1 χ)
    (hv2 : ∀ χ ∈ Set.Icc p.chiL 1, ContDiffAt ℝ 1 v.2 χ)
    (heig : ∀ χ ∈ Set.Icc p.chiL 1,
      (opLZeroL2 p lam 0 v).1 χ = ω * v.1 χ ∧ (opLZeroL2 p lam 0 v).2 χ = ω * v.2 χ)
    (hne : ∃ χ ∈ Set.Icc p.chiL 1, v.1 χ ≠ 0 ∨ v.2 χ ≠ 0) : ω.im = 0 := by
  by_cases hω : ω = 0
  · simp [hω]
  · have hv_dom : v ∈ energyDomain p :=
      ⟨fun χ hχ ↦ (hv1 χ hχ).of_le (by simp), continuousOn_of_contDiffAt hv2⟩
    have heig1 : ∀ χ ∈ Set.Icc p.chiL 1, (opL p lam 0 v).1 χ = ω * v.1 χ := fun χ hχ ↦ by
      simpa [opL_fst, opLZeroL2_fst] using (heig χ hχ).1
    exact opLZeroL2_eigenvalue_real p hlam 0 hv1 hv2 heig
      (energyNormSq_pos_of_eigenmode_ell_zero p hlam hv_dom hω heig1 hne).ne'

/-! ## 5. Source Discrepancy Counterexamples -/

/-- Counterexample for Eq. (277) (`dS_pseudospectrum.tex:277`), which prints
`|⟨u, v⟩|_E = ⟨u|Ĥ|u⟩` with `u` in both slots on the right-hand side instead of
`⟨u, v⟩_E = ⟨u|Ĥ|v⟩`: for `H = 1`, `u = ![1, 0]`, `v = 0`, the left-hand side vanishes while
`⟨u|Ĥ|u⟩ = 1`. -/
theorem eq277_matrix_evolution_false :
    let H : Matrix (Fin 2) (Fin 2) ℂ := 1
    let u : Fin 2 → ℂ := ![1, 0]
    let v : Fin 2 → ℂ := 0
    (‖star u ⬝ᵥ (H *ᵥ v)‖ : ℂ) ≠ star u ⬝ᵥ (H *ᵥ u) ∧
      star u ⬝ᵥ (H *ᵥ v) ≠ star u ⬝ᵥ (H *ᵥ u) := by
  intro H u v
  have h1 : star u ⬝ᵥ (H *ᵥ u) = 1 := by simp [H, u, dotProduct, Fin.sum_univ_two]
  have h0 : star u ⬝ᵥ (H *ᵥ v) = 0 := by simp [H, v]
  rw [h1, h0]; exact ⟨by norm_num, by norm_num⟩

/-- Counterexample on `sdsSample` (`λ = 1`, `χ = 1/2`) for Eq. (308)
(`dS_pseudospectrum.tex:308`), which prints `(p φ₀')' - q₀ = 0` without `φ₀(χ)` multiplying
`q₀(χ)`. -/
theorem eq308_zero_mode_eq_false :
    let p := sdsSample
    deriv (fun x ↦ (p.metricP 1 x : ℂ) * deriv zeroModePair.1 x) (1 / 2) -
        (potentialQ p 1 0 (1 / 2) : ℂ) ≠ 0 ∧
      deriv (fun x ↦ (p.metricP 1 x : ℂ) * deriv zeroModePair.1 x) (1 / 2) -
        (potentialQ p 1 0 (1 / 2) : ℂ) * zeroModePair.1 (1 / 2) = 0 := by
  intro p
  have hexact : deriv (fun x ↦ (p.metricP 1 x : ℂ) * deriv zeroModePair.1 x) (1 / 2) -
      (potentialQ p 1 0 (1 / 2) : ℂ) * zeroModePair.1 (1 / 2) = 0 := by
    rw [zeroModePair_fst]
    exact deriv_metricP_deriv_zeroMode_sub_eq_zero p 1 (by norm_num)
  have hq : potentialQ p 1 0 (1 / 2) = 47 / 111 := by
    rw [show (1 : ℝ) = p.rh from sdsSample_rh.symm,
      potentialQ_zero_sds_eq p sdsSample_rc (by norm_num),
      SubextremalRNdS.cosmConst_def, SubextremalRNdS.denom_def]
    simp only [p, sdsSample_rc, sdsSample_rh, sdsSample_rL]; norm_num
  have hφ : zeroModePair.1 (1 / 2) = 2 := by rw [zeroModePair_fst]; norm_num
  have hdiff : deriv (fun x ↦ (p.metricP 1 x : ℂ) * deriv zeroModePair.1 x) (1 / 2) -
      (potentialQ p 1 0 (1 / 2) : ℂ) = (47 / 111 : ℂ) := by
    rw [sub_eq_zero.mp hexact, hq, hφ]; norm_num
  exact ⟨by rw [hdiff]; norm_num, hexact⟩

end Papers.arxiv_2312_11630
