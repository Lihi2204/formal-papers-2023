module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dang Qua Nguyen, Taejoon Kim, "On the Stability of Approximate Message Passing with Independent
Measurement Ensembles", arXiv:2305.08754 (v4), https://arxiv.org/abs/2305.08754. Original paper
copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2305_08754/README.md. -/

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2305_08754.ControlledFunctions

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Gaussian Integrability and Partial-Expectation Closure for Controlled Functions

This module formalizes $\mathcal{L}^1$, $\mathcal{L}^2$, and $\mathcal{L}^p$ integrability of
controlled functions against univariate, product, multivariate, and joint Gaussian-signal/noise
measures, together with conditional $(2+\kappa)$-moment bounds and partial-expectation closure along
the AMP conditional Gaussian substitution from Section III.A.1, Section III.A.3, Section III.C
(Theorem 1d), Section IV (Steps 1d and 2d), Appendix F (Lemmas 4 and 5), and Appendix H (Steps 3d
and 4d) of Dang Qua Nguyen and Taejoon Kim, *"On the Stability of Approximate Message Passing with
Independent Measurement Ensembles"* (arXiv:2305.08754v4).

## Main declarations

* `integrable_exp_mul_abs_rpow_gaussianReal`, `IsControlledFunction.integrable_pi_gaussianReal`,
  `IsControlledFunction.memLp_one_pi_gaussianReal`,
  `IsControlledFunction.memLp_two_pi_gaussianReal`,
  `IsControlledFunction.integrable_rpow_abs_pi_gaussianReal`: integrability of controlled functions
  against univariate and product Gaussian measures.
* `IsControlledFunction.integrable_multivariateGaussian`,
  `IsControlledFunction.memLp_one_multivariateGaussian`,
  `IsControlledFunction.memLp_two_multivariateGaussian`,
  `IsControlledFunction.integrable_rpow_abs_multivariateGaussian`,
  `IsControlledFunction.integrable_multivariateGaussian_prod`,
  `IsControlledFunction.integrable_rpow_abs_multivariateGaussian_prod`,
  `IsControlledFunction.memLp_two_multivariateGaussian_prod`: integrability on
  `multivariateGaussian μ S` and `(multivariateGaussian μ S).prod ν`.
* `rpow_abs_add_le_mul_add_rpow_abs`, `integral_rpow_abs_sub_le`,
  `rpow_abs_integral_le_integral_rpow_abs`: $r$-th power difference bound and Lyapunov's inequality.
* `tildeVec`, `tildePhi`, `measurable_tildePhi`, `continuous_tildePhi`,
  `IsControlledFunction.tildePhi`, `IsControlledFunction.exists_integral_rpow_abs_tildeVec_le`,
  `IsControlledFunction.exists_integral_rpow_abs_tildeVec_sub_tildePhi_le`,
  `not_forall_integral_rpow_abs_tildeVec_le_mul_beta`: conditional $(2+\kappa)$-moment bounds,
  measurability, continuity, partial-expectation closure, and the $t = 1$ counterexample for
  Appendix H.

## Source correspondence

* Section III.A.1 (`MainResult.tex` lines 35–38), Section III.A.3 (`MainResult.tex` line 62), and
  Section III.C (`MainResult.tex` lines 208–216, eqs. `\label{b:b}`) ↔
  `integrable_exp_mul_abs_rpow_gaussianReal`, `IsControlledFunction.integrable_pi_gaussianReal`,
  `IsControlledFunction.memLp_one_pi_gaussianReal`,
  `IsControlledFunction.memLp_two_pi_gaussianReal`,
  `IsControlledFunction.integrable_rpow_abs_pi_gaussianReal`,
  `IsControlledFunction.integrable_multivariateGaussian`,
  `IsControlledFunction.memLp_one_multivariateGaussian`,
  `IsControlledFunction.memLp_two_multivariateGaussian`,
  `IsControlledFunction.integrable_rpow_abs_multivariateGaussian`,
  `IsControlledFunction.integrable_multivariateGaussian_prod`,
  `IsControlledFunction.integrable_rpow_abs_multivariateGaussian_prod`,
  `IsControlledFunction.memLp_two_multivariateGaussian_prod`.
* Appendix F (`Appendix.tex` lines 53–61) ↔
  `rpow_abs_add_le_mul_add_rpow_abs`, `integral_rpow_abs_sub_le`,
  `rpow_abs_integral_le_integral_rpow_abs`.
* Section IV (`Proof2Steps.tex` lines 49–75, 92–97, 169–191, 206–210, eqs. `\label{eq:1.2}`) and
  Appendix H (`Appendix.tex` lines
  224–300, 416–487, eqs. `\label{eq:3.14a}`) ↔
  `tildeVec`, `tildePhi`, `measurable_tildePhi`, `IsControlledFunction.tildePhi`,
  `IsControlledFunction.exists_integral_rpow_abs_tildeVec_le`,
  `IsControlledFunction.exists_integral_rpow_abs_tildeVec_sub_tildePhi_le`,
  `not_forall_integral_rpow_abs_tildeVec_le_mul_beta`.

## Formalization notes

* In Appendix H, Step 3d (`Appendix.tex` lines 246, 261, 266, eqs. `\label{eq:3.14a}` and
  `\label{eq:3.15e}`) and Step 4d (`Appendix.tex` line 451, eq. `\label{eq:AppB2}`), the displayed
  exponents write $\sum_{j=0}^{t-1} |\beta_j b_i^j|^\lambda + |w_i|^\lambda$ (resp.
  $\sum_{j=0}^{t-1} |\zeta_j h_i^{j+1}|^\lambda + |x_{0i}|^\lambda$), whereas lines 244 and 438
  derive $\sum_{j=0}^{t-1} |b_i^j|^\lambda + |w_i|^\lambda = \|\mathbf{u}_i^{t-1}\|_\lambda^\lambda$
  after absorbing $1 + (t+1)^{\lambda-1} |\beta_j|^\lambda$ into $c_4^t$. At $t = 1$, $\beta_0 = 0$,
  $\gamma_1 = 0$, $\kappa = 1/2$, and $\phi(v_0, v_1, v_2) = \exp(|v_0|)$, evaluating at
  $\mathbf{u} = (B, 0)$ yields $\mathbb{E}_Z[|\phi(\widetilde{\mathbf{u}})|^{5/2}] = \exp((5/2) B)$
  while $c_5 \exp(c_4(|\beta_0 u_0| + |u_1|)) = c_5$
  (`not_forall_integral_rpow_abs_tildeVec_le_mul_beta`). We formalize the bound in terms of
  `vecLpSum lam u` matching lines 244 and 438.
-/

@[expose] public section

namespace Papers.arxiv_2305_08754

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal MatrixOrder

/-! ### Part A: Univariate and Product Gaussian Integrability -/

/-- For any mean `m : ℝ`, variance `v : ℝ≥0`, coefficient `c : ℝ`, and exponent `1 ≤ lam < 2`, the
sub-Gaussian exponential power `z ↦ Real.exp (c * |z| ^ lam)` is integrable with respect to
`gaussianReal m v`. -/
theorem integrable_exp_mul_abs_rpow_gaussianReal (m : ℝ) (v : ℝ≥0) (c : ℝ) {lam : ℝ}
    (hlam1 : 1 ≤ lam) (hlam2 : lam < 2) :
    Integrable (fun z : ℝ ↦ Real.exp (c * |z| ^ lam)) (gaussianReal m v) := by
  by_cases hv : v = 0
  · subst hv
    rw [gaussianReal_zero_var]
    exact integrable_dirac (by simp)
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv]
  have hlam_pos : 0 < lam := by linarith
  let p : ℝ := 2 / lam
  have hp1 : 1 < p := (one_lt_div hlam_pos).mpr hlam2
  let q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp1
  let s : ℝ := (8 * (v : ℝ))⁻¹
  have hs_pos : 0 < s := by positivity
  let y : ℝ := |c| * s ^ (-(lam / 2))
  have hy_nonneg : 0 ≤ y := by positivity
  let C₀ : ℝ := m ^ 2 / (2 * (v : ℝ)) + y ^ q / q
  let K : ℝ := (Real.sqrt (2 * π * (v : ℝ)))⁻¹ * Real.exp C₀
  have hdom : Integrable (fun z : ℝ ↦ K * Real.exp (-s * z ^ 2)) volume :=
    (integrable_exp_neg_mul_sq hs_pos).const_mul K
  refine hdom.mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
  have hnonneg : 0 ≤ gaussianPDFReal m v z • Real.exp (c * |z| ^ lam) :=
    mul_nonneg (gaussianPDFReal_nonneg m v z) (Real.exp_nonneg _)
  rw [Real.norm_of_nonneg hnonneg, smul_eq_mul, gaussianPDFReal_def, mul_assoc, ← Real.exp_add]
  have hyoung : c * |z| ^ lam ≤ s * z ^ 2 + y ^ q / q := by
    let x : ℝ := s ^ (lam / 2) * |z| ^ lam
    have hx_nonneg : 0 ≤ x := by positivity
    have hxy : x * y = |c| * |z| ^ lam := by
      dsimp [x, y]
      have hs1 : s ^ (lam / 2) * s ^ (-(lam / 2)) = 1 := by
        rw [← Real.rpow_add hs_pos, add_neg_cancel, Real.rpow_zero]
      rw [show s ^ (lam / 2) * |z| ^ lam * (|c| * s ^ (-(lam / 2))) =
        |c| * (s ^ (lam / 2) * s ^ (-(lam / 2))) * |z| ^ lam by ring, hs1, mul_one]
    have hxp : x ^ p = s * z ^ 2 := by
      dsimp [x, p]
      have h1 : lam / 2 * (2 / lam) = 1 := by field_simp
      have h2 : lam * (2 / lam) = 2 := by field_simp
      rw [Real.mul_rpow (Real.rpow_nonneg hs_pos.le _) (Real.rpow_nonneg (abs_nonneg z) _),
        ← Real.rpow_mul hs_pos.le, ← Real.rpow_mul (abs_nonneg z),
        h1, h2, Real.rpow_one, Real.rpow_two, sq_abs]
    have hxdiv : x ^ p / p ≤ s * z ^ 2 := by
      rw [hxp]
      exact div_le_self (by positivity) hp1.le
    calc
      c * |z| ^ lam ≤ |c| * |z| ^ lam :=
        mul_le_mul_of_nonneg_right (le_abs_self c) (Real.rpow_nonneg (abs_nonneg z) lam)
      _ = x * y := hxy.symm
      _ ≤ x ^ p / p + y ^ q / q := Real.young_inequality_of_nonneg hx_nonneg hy_nonneg hpq
      _ ≤ s * z ^ 2 + y ^ q / q := by gcongr
  have hquad : -(z - m) ^ 2 / (2 * (v : ℝ)) ≤ -(2 * s) * z ^ 2 + m ^ 2 / (2 * (v : ℝ)) := by
    have hdiv : (-(z - m) ^ 2) / (2 * (v : ℝ)) ≤ (-(z ^ 2 / 2) + m ^ 2) / (2 * (v : ℝ)) := by
      gcongr
      linarith [sq_nonneg (z - 2 * m)]
    exact hdiv.trans (by dsimp [s]; ring_nf; rfl)
  have hexp_le : -(z - m) ^ 2 / (2 * (v : ℝ)) + c * |z| ^ lam ≤ C₀ + -s * z ^ 2 := by
    dsimp [C₀]; linarith
  calc
    (Real.sqrt (2 * π * (v : ℝ)))⁻¹ * Real.exp (-(z - m) ^ 2 / (2 * (v : ℝ)) + c * |z| ^ lam) ≤
        (Real.sqrt (2 * π * (v : ℝ)))⁻¹ * Real.exp (C₀ + -s * z ^ 2) := by gcongr
    _ = K * Real.exp (-s * z ^ 2) := by dsimp [K]; rw [Real.exp_add]; ring

/-- The expectation of `Real.exp (c * |z| ^ lam)` under `gaussianReal m v` is strictly positive. -/
theorem integral_exp_mul_abs_rpow_gaussianReal_pos (m : ℝ) (v : ℝ≥0) (c : ℝ) {lam : ℝ}
    (hlam1 : 1 ≤ lam) (hlam2 : lam < 2) :
    0 < ∫ z : ℝ, Real.exp (c * |z| ^ lam) ∂(gaussianReal m v) := by
  refine lt_of_le_of_ne (integral_nonneg fun z ↦ Real.exp_nonneg _) fun h1 ↦ ?_
  have hae := (integral_eq_zero_iff_of_nonneg (fun z ↦ Real.exp_nonneg _)
    (integrable_exp_mul_abs_rpow_gaussianReal m v c hlam1 hlam2)).mp h1.symm
  rcases hae.exists with ⟨z, hz⟩
  exact (Real.exp_pos (c * |z| ^ lam)).ne' hz

/-- For independent Gaussian coordinates `Measure.pi (fun j : Fin t ↦ gaussianReal (m j) (v j))` and
`1 ≤ lam < 2`, the coordinate-sum exponential `x ↦ Real.exp (c * vecLpSum lam x)` is integrable. -/
theorem integrable_exp_mul_vecLpSum_pi_gaussianReal {t : ℕ} (m : Fin t → ℝ) (v : Fin t → ℝ≥0)
    (c : ℝ) {lam : ℝ} (hlam1 : 1 ≤ lam) (hlam2 : lam < 2) :
    Integrable (fun x : Fin t → ℝ ↦ Real.exp (c * vecLpSum lam x))
      (Measure.pi (fun j : Fin t ↦ gaussianReal (m j) (v j))) := by
  have hprod : (fun x : Fin t → ℝ ↦ Real.exp (c * vecLpSum lam x)) =
      fun x : Fin t → ℝ ↦ ∏ j : Fin t, Real.exp (c * |x j| ^ lam) := by
    ext x; rw [vecLpSum_def, Finset.mul_sum, Real.exp_sum]
  rw [hprod]
  exact Integrable.fintype_prod fun j ↦
    integrable_exp_mul_abs_rpow_gaussianReal (m j) (v j) c hlam1 hlam2

/-- Any a.e. strongly measurable controlled function `φ : (Fin t → ℝ) → ℝ` is integrable against
`Measure.pi (fun j ↦ gaussianReal (m j) (v j))`. -/
theorem IsControlledFunction.integrable_pi_gaussianReal {t : ℕ} {φ : (Fin t → ℝ) → ℝ}
    (hφ : IsControlledFunction φ) (m : Fin t → ℝ) (v : Fin t → ℝ≥0)
    (hmeas : AEStronglyMeasurable φ (Measure.pi (fun j : Fin t ↦ gaussianReal (m j) (v j)))) :
    Integrable φ (Measure.pi (fun j : Fin t ↦ gaussianReal (m j) (v j))) := by
  rcases isControlledFunction_iff_vecLpSum.mp hφ with ⟨c₁, _, c₂, _, lam, hlam1, hlam2, hbound⟩
  refine ((integrable_exp_mul_vecLpSum_pi_gaussianReal m v c₂ hlam1 hlam2).const_mul c₁).mono'
    hmeas (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  exact hbound x

/-- For any a.e. strongly measurable controlled function `φ : (Fin t → ℝ) → ℝ` and `p > 0`,
`x ↦ |φ x| ^ p` is integrable against `Measure.pi (fun j ↦ gaussianReal (m j) (v j))`. -/
theorem IsControlledFunction.integrable_rpow_abs_pi_gaussianReal {t : ℕ} {φ : (Fin t → ℝ) → ℝ}
    (hφ : IsControlledFunction φ) (m : Fin t → ℝ) (v : Fin t → ℝ≥0)
    (hmeas : AEStronglyMeasurable φ (Measure.pi (fun j : Fin t ↦ gaussianReal (m j) (v j))))
    {p : ℝ} (hp : 0 < p) :
    Integrable (fun x ↦ |φ x| ^ p) (Measure.pi (fun j : Fin t ↦ gaussianReal (m j) (v j))) :=
  (hφ.rpow_abs hp).integrable_pi_gaussianReal m v
    (hmeas.norm.aemeasurable.pow_const p).aestronglyMeasurable

/-- Any a.e. strongly measurable controlled function belongs to `MemLp φ 1` under
`Measure.pi (fun j ↦ gaussianReal (m j) (v j))`. -/
theorem IsControlledFunction.memLp_one_pi_gaussianReal {t : ℕ} {φ : (Fin t → ℝ) → ℝ}
    (hφ : IsControlledFunction φ) (m : Fin t → ℝ) (v : Fin t → ℝ≥0)
    (hmeas : AEStronglyMeasurable φ (Measure.pi (fun j : Fin t ↦ gaussianReal (m j) (v j)))) :
    MemLp φ 1 (Measure.pi (fun j : Fin t ↦ gaussianReal (m j) (v j))) :=
  memLp_one_iff_integrable.mpr (hφ.integrable_pi_gaussianReal m v hmeas)

/-- Any a.e. strongly measurable controlled function belongs to `MemLp φ 2` under
`Measure.pi (fun j ↦ gaussianReal (m j) (v j))`. -/
theorem IsControlledFunction.memLp_two_pi_gaussianReal {t : ℕ} {φ : (Fin t → ℝ) → ℝ}
    (hφ : IsControlledFunction φ) (m : Fin t → ℝ) (v : Fin t → ℝ≥0)
    (hmeas : AEStronglyMeasurable φ (Measure.pi (fun j : Fin t ↦ gaussianReal (m j) (v j)))) :
    MemLp φ 2 (Measure.pi (fun j : Fin t ↦ gaussianReal (m j) (v j))) :=
  (memLp_two_iff_integrable_sq hmeas).mpr (hφ.sq.integrable_pi_gaussianReal m v (hmeas.pow 2))

/-! ### Part B: `multivariateGaussian` and Joint Product Integrability -/

/-- Representation of `multivariateGaussian μ S` as the pushforward of the standard product Gaussian
measure on `Fin t → ℝ`. -/
private theorem multivariateGaussian_eq_map_pi {t : ℕ} (μ : EuclideanSpace ℝ (Fin t))
    (S : Matrix (Fin t) (Fin t) ℝ) :
    multivariateGaussian μ S =
      (Measure.pi fun _ : Fin t ↦ gaussianReal 0 1).map
        (fun z : Fin t → ℝ ↦
          μ + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) (WithLp.toLp 2 z)) := by
  rw [multivariateGaussian, ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- Any measurable controlled function `φ : (Fin t → ℝ) → ℝ` is integrable against
`multivariateGaussian μ S` for every mean `μ` and covariance matrix `S`. -/
theorem IsControlledFunction.integrable_multivariateGaussian {t : ℕ} {φ : (Fin t → ℝ) → ℝ}
    (hφ : IsControlledFunction φ) (hmeas : Measurable φ)
    (μ : EuclideanSpace ℝ (Fin t)) (S : Matrix (Fin t) (Fin t) ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin t) ↦ φ (WithLp.ofLp x))
      (multivariateGaussian μ S) := by
  let g : (Fin t → ℝ) → EuclideanSpace ℝ (Fin t) :=
    fun z ↦ μ + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) (WithLp.toLp 2 z)
  have hg : Measurable g := by fun_prop
  have hf : Measurable (fun x : EuclideanSpace ℝ (Fin t) ↦ φ (WithLp.ofLp x)) :=
    hmeas.comp (PiLp.continuous_ofLp 2 _).measurable
  rw [multivariateGaussian_eq_map_pi μ S,
    integrable_map_measure hf.aestronglyMeasurable hg.aemeasurable]
  exact (hφ.comp_euclideanCLM_add
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)) μ).integrable_pi_gaussianReal 0 1
    (hf.comp hg).aestronglyMeasurable

/-- For any measurable controlled function `φ : (Fin t → ℝ) → ℝ` and `p > 0`,
`x ↦ |φ (WithLp.ofLp x)| ^ p` is integrable against `multivariateGaussian μ S`. -/
theorem IsControlledFunction.integrable_rpow_abs_multivariateGaussian {t : ℕ}
    {φ : (Fin t → ℝ) → ℝ} (hφ : IsControlledFunction φ) (hmeas : Measurable φ)
    (μ : EuclideanSpace ℝ (Fin t)) (S : Matrix (Fin t) (Fin t) ℝ) {p : ℝ} (hp : 0 < p) :
    Integrable (fun x : EuclideanSpace ℝ (Fin t) ↦ |φ (WithLp.ofLp x)| ^ p)
      (multivariateGaussian μ S) :=
  (hφ.rpow_abs hp).integrable_multivariateGaussian (hmeas.norm.pow_const p) μ S

/-- Any measurable controlled function `φ : (Fin t → ℝ) → ℝ` belongs to `MemLp · 1` under
`multivariateGaussian μ S`. -/
theorem IsControlledFunction.memLp_one_multivariateGaussian {t : ℕ} {φ : (Fin t → ℝ) → ℝ}
    (hφ : IsControlledFunction φ) (hmeas : Measurable φ)
    (μ : EuclideanSpace ℝ (Fin t)) (S : Matrix (Fin t) (Fin t) ℝ) :
    MemLp (fun x : EuclideanSpace ℝ (Fin t) ↦ φ (WithLp.ofLp x)) 1 (multivariateGaussian μ S) :=
  memLp_one_iff_integrable.mpr (hφ.integrable_multivariateGaussian hmeas μ S)

/-- Any measurable controlled function `φ : (Fin t → ℝ) → ℝ` belongs to `MemLp · 2` under
`multivariateGaussian μ S`. -/
theorem IsControlledFunction.memLp_two_multivariateGaussian {t : ℕ} {φ : (Fin t → ℝ) → ℝ}
    (hφ : IsControlledFunction φ) (hmeas : Measurable φ)
    (μ : EuclideanSpace ℝ (Fin t)) (S : Matrix (Fin t) (Fin t) ℝ) :
    MemLp (fun x : EuclideanSpace ℝ (Fin t) ↦ φ (WithLp.ofLp x)) 2 (multivariateGaussian μ S) := by
  have hf : Measurable (fun x : EuclideanSpace ℝ (Fin t) ↦ φ (WithLp.ofLp x)) :=
    hmeas.comp (PiLp.continuous_ofLp 2 _).measurable
  exact (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
    (hφ.sq.integrable_multivariateGaussian (hmeas.pow_const 2) μ S)

/-- Continuity of appending a scalar coordinate to `WithLp.ofLp q.1`. -/
private theorem continuous_snoc_ofLp {t : ℕ} :
    Continuous (fun q : EuclideanSpace ℝ (Fin t) × ℝ ↦
      (Fin.snoc (WithLp.ofLp q.1) q.2 : Fin (t + 1) → ℝ)) := by
  refine continuous_pi fun i ↦ i.lastCases ?_ fun j ↦ ?_
  · simp only [Fin.snoc_last]; exact continuous_snd
  · simp only [Fin.snoc_castSucc]
    exact (continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp continuous_fst)

/-- Joint product integrability on `(multivariateGaussian μ S).prod ν`: when `ν : Measure ℝ`
integrates every measurable 1D controlled function, any measurable controlled function
`φ : (Fin (t + 1) → ℝ) → ℝ` is integrable on `(multivariateGaussian μ S).prod ν` under
`(x, w) ↦ φ (Fin.snoc (WithLp.ofLp x) w)`. -/
theorem IsControlledFunction.integrable_multivariateGaussian_prod {t : ℕ}
    {φ : (Fin (t + 1) → ℝ) → ℝ} (hφ : IsControlledFunction φ) (hmeas : Measurable φ)
    (μ : EuclideanSpace ℝ (Fin t)) (S : Matrix (Fin t) (Fin t) ℝ) {ν : Measure ℝ}
    (hν : ∀ ψ : (Fin 1 → ℝ) → ℝ, IsControlledFunction ψ → Measurable ψ →
      Integrable (fun w : ℝ ↦ ψ ![w]) ν) :
    Integrable (fun q : EuclideanSpace ℝ (Fin t) × ℝ ↦ φ (Fin.snoc (WithLp.ofLp q.1) q.2))
      ((multivariateGaussian μ S).prod ν) := by
  rcases isControlledFunction_iff_vecLpSum.mp hφ with
    ⟨c₁, hc₁, c₂, hc₂, lam, hlam1, hlam2, hbound⟩
  let f₁ : (Fin t → ℝ) → ℝ := fun x ↦ c₁ * Real.exp (c₂ * vecLpSum lam x)
  have hf₁_meas : Measurable f₁ := by simp only [f₁, vecLpSum_def]; fun_prop
  have hint₁ :=
    (isControlledFunction_exp_vecLpSum hc₁ hc₂ hlam1 hlam2).integrable_multivariateGaussian
      hf₁_meas μ S
  let ψ : (Fin 1 → ℝ) → ℝ := fun y ↦ 1 * Real.exp (c₂ * vecLpSum lam y)
  have hψ_meas : Measurable ψ := by simp only [ψ, vecLpSum_def]; fun_prop
  have hint₂ := hν ψ (isControlledFunction_exp_vecLpSum zero_lt_one hc₂ hlam1 hlam2) hψ_meas
  have hmeas_q :
      Measurable (fun q : EuclideanSpace ℝ (Fin t) × ℝ ↦ φ (Fin.snoc (WithLp.ofLp q.1) q.2)) :=
    hmeas.comp (continuous_snoc_ofLp (t := t)).measurable
  refine (hint₁.mul_prod hint₂).mono' hmeas_q.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
  rw [Real.norm_eq_abs]
  refine (hbound (Fin.snoc (WithLp.ofLp q.1) q.2)).trans (le_of_eq ?_)
  have hsnoc : vecLpSum lam (Fin.snoc (WithLp.ofLp q.1) q.2) =
      vecLpSum lam (WithLp.ofLp q.1) + vecLpSum lam ![q.2] := by
    simp [vecLpSum_def, Fin.sum_univ_castSucc]
  dsimp [f₁, ψ]
  rw [hsnoc, mul_add, Real.exp_add, one_mul, mul_assoc]

/-- Joint $\mathcal{L}^p$ power integrability (`p > 0`) of controlled functions on
`(multivariateGaussian μ S).prod ν` when `ν` integrates every measurable 1D controlled function. -/
theorem IsControlledFunction.integrable_rpow_abs_multivariateGaussian_prod {t : ℕ}
    {φ : (Fin (t + 1) → ℝ) → ℝ} (hφ : IsControlledFunction φ) (hmeas : Measurable φ)
    (μ : EuclideanSpace ℝ (Fin t)) (S : Matrix (Fin t) (Fin t) ℝ) {ν : Measure ℝ}
    (hν : ∀ ψ : (Fin 1 → ℝ) → ℝ, IsControlledFunction ψ → Measurable ψ →
      Integrable (fun w : ℝ ↦ ψ ![w]) ν)
    {p : ℝ} (hp : 0 < p) :
    Integrable
      (fun q : EuclideanSpace ℝ (Fin t) × ℝ ↦ |φ (Fin.snoc (WithLp.ofLp q.1) q.2)| ^ p)
      ((multivariateGaussian μ S).prod ν) :=
  (hφ.rpow_abs hp).integrable_multivariateGaussian_prod (hmeas.norm.pow_const p) μ S hν

/-- Square-integrability (`MemLp · 2`) of controlled functions on
`(multivariateGaussian μ S).prod ν` when `ν` integrates every measurable 1D controlled function. -/
theorem IsControlledFunction.memLp_two_multivariateGaussian_prod {t : ℕ}
    {φ : (Fin (t + 1) → ℝ) → ℝ} (hφ : IsControlledFunction φ) (hmeas : Measurable φ)
    (μ : EuclideanSpace ℝ (Fin t)) (S : Matrix (Fin t) (Fin t) ℝ) {ν : Measure ℝ}
    (hν : ∀ ψ : (Fin 1 → ℝ) → ℝ, IsControlledFunction ψ → Measurable ψ →
      Integrable (fun w : ℝ ↦ ψ ![w]) ν) :
    MemLp (fun q : EuclideanSpace ℝ (Fin t) × ℝ ↦ φ (Fin.snoc (WithLp.ofLp q.1) q.2)) 2
      ((multivariateGaussian μ S).prod ν) := by
  have hmeas_q :
      Measurable (fun q : EuclideanSpace ℝ (Fin t) × ℝ ↦ φ (Fin.snoc (WithLp.ofLp q.1) q.2)) :=
    hmeas.comp (continuous_snoc_ofLp (t := t)).measurable
  exact (memLp_two_iff_integrable_sq hmeas_q.aestronglyMeasurable).mpr
    (hφ.sq.integrable_multivariateGaussian_prod (hmeas.pow_const 2) μ S hν)

/-! ### Part C: Conditional Moment Bounds and Partial-Expectation Closure -/

/-- For `1 ≤ r` and `a, b : ℝ`, $|a + b|^r \le 2^{r - 1} (|a|^r + |b|^r)$. -/
theorem rpow_abs_add_le_mul_add_rpow_abs {r : ℝ} (hr : 1 ≤ r) (a b : ℝ) :
    |a + b| ^ r ≤ (2 : ℝ) ^ (r - 1) * (|a| ^ r + |b| ^ r) := by
  have h1 : |a + b| ^ r ≤ (|a| + |b|) ^ r :=
    Real.rpow_le_rpow (abs_nonneg _) (abs_add_le a b) (by linarith)
  have h2 := NNReal.rpow_add_le_mul_rpow_add_rpow ⟨|a|, abs_nonneg a⟩ ⟨|b|, abs_nonneg b⟩ hr
  exact h1.trans (by exact_mod_cast h2)

/-- For `1 ≤ r` and real functions `X, Y` whose `r`-th absolute powers are integrable,
$\mathbb{E}[|X - Y|^r] \le 2^{r - 1} (\mathbb{E}[|X|^r] + \mathbb{E}[|Y|^r])$. -/
theorem integral_rpow_abs_sub_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {r : ℝ} (hr : 1 ≤ r) {X Y : Ω → ℝ}
    (hXY : Integrable (fun ω ↦ |X ω - Y ω| ^ r) μ)
    (hX : Integrable (fun ω ↦ |X ω| ^ r) μ) (hY : Integrable (fun ω ↦ |Y ω| ^ r) μ) :
    ∫ ω, |X ω - Y ω| ^ r ∂μ ≤
      (2 : ℝ) ^ (r - 1) * ((∫ ω, |X ω| ^ r ∂μ) + ∫ ω, |Y ω| ^ r ∂μ) := by
  rw [← integral_add hX hY, ← integral_const_mul]
  refine integral_mono hXY ((hX.add hY).const_mul _) fun ω ↦ ?_
  simpa only [sub_eq_add_neg, abs_neg] using rpow_abs_add_le_mul_add_rpow_abs hr (X ω) (-Y ω)

/-- Lyapunov's inequality: for a probability measure `μ`, `1 ≤ r`, and `X : Ω → ℝ` such that `X`
and `|X| ^ r` are integrable, $|\mathbb{E}[X]|^r \le \mathbb{E}[|X|^r]$. -/
theorem rpow_abs_integral_le_integral_rpow_abs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {r : ℝ} (hr : 1 ≤ r) {X : Ω → ℝ}
    (hX : Integrable X μ) (hXr : Integrable (fun ω ↦ |X ω| ^ r) μ) :
    |∫ ω, X ω ∂μ| ^ r ≤ ∫ ω, |X ω| ^ r ∂μ := by
  refine (Real.rpow_le_rpow (abs_nonneg _) abs_integral_le_integral_abs (by linarith)).trans ?_
  exact (convexOn_rpow hr).map_integral_le
    (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith))
    isClosed_Ici (ae_of_all _ fun ω ↦ abs_nonneg (X ω)) hX.norm hXr

/-- Conditional Gaussian substitution vector: given coefficients `β : Fin t → ℝ`, scale `γ : ℝ`,
history vector `u : Fin (t + 1) → ℝ`, and Gaussian sample `z : ℝ`,
`tildeVec β γ u z : Fin (t + 2) → ℝ` represents
$(u_0, \dots, u_{t-1}, \sum_{j=0}^{t-1} \beta_j u_j + \gamma z, u_t)$. -/
def tildeVec {t : ℕ} (β : Fin t → ℝ) (γ : ℝ) (u : Fin (t + 1) → ℝ) (z : ℝ) : Fin (t + 2) → ℝ :=
  Fin.snoc
    (Fin.snoc (fun j : Fin t ↦ u j.castSucc) ((∑ j : Fin t, β j * u j.castSucc) + γ * z))
    (u (Fin.last t))

/-- Defining formula for `tildeVec`. -/
theorem tildeVec_def {t : ℕ} (β : Fin t → ℝ) (γ : ℝ) (u : Fin (t + 1) → ℝ) (z : ℝ) :
    tildeVec β γ u z =
      Fin.snoc
        (Fin.snoc (fun j : Fin t ↦ u j.castSucc) ((∑ j : Fin t, β j * u j.castSucc) + γ * z))
        (u (Fin.last t)) := rfl

/-- First `t` coordinates of `tildeVec β γ u z`. -/
@[simp, grind =]
theorem tildeVec_castSucc_castSucc {t : ℕ} (β : Fin t → ℝ) (γ : ℝ) (u : Fin (t + 1) → ℝ)
    (z : ℝ) (j : Fin t) : tildeVec β γ u z j.castSucc.castSucc = u j.castSucc := by simp [tildeVec]

/-- The `t`-th coordinate (index `Fin.castSucc (Fin.last t)`) of `tildeVec β γ u z` is the affine
Gaussian combination `(∑ j : Fin t, β j * u j.castSucc) + γ * z`. -/
@[simp, grind =]
theorem tildeVec_castSucc_last {t : ℕ} (β : Fin t → ℝ) (γ : ℝ) (u : Fin (t + 1) → ℝ) (z : ℝ) :
    tildeVec β γ u z (Fin.castSucc (Fin.last t)) =
      (∑ j : Fin t, β j * u j.castSucc) + γ * z := by simp [tildeVec]

/-- The last coordinate (index `Fin.last (t + 1)`) of `tildeVec β γ u z` is `u (Fin.last t)`. -/
@[simp, grind =]
theorem tildeVec_last {t : ℕ} (β : Fin t → ℝ) (γ : ℝ) (u : Fin (t + 1) → ℝ) (z : ℝ) :
    tildeVec β γ u z (Fin.last (t + 1)) = u (Fin.last t) := by simp [tildeVec]

/-- Joint continuity of `(u, z) ↦ tildeVec β γ u z` on `(Fin (t + 1) → ℝ) × ℝ`. -/
@[fun_prop]
theorem continuous_tildeVec_prod {t : ℕ} (β : Fin t → ℝ) (γ : ℝ) :
    Continuous (fun p : (Fin (t + 1) → ℝ) × ℝ ↦ tildeVec β γ p.1 p.2) := by
  refine continuous_pi fun i ↦ i.lastCases ?_ fun k ↦ k.lastCases ?_ fun j ↦ ?_
  · simp only [tildeVec_last]; exact (continuous_apply (Fin.last t)).comp continuous_fst
  · simp only [tildeVec_castSucc_last]; fun_prop
  · simp only [tildeVec_castSucc_castSucc]; exact (continuous_apply j.castSucc).comp continuous_fst

/-- Continuity of `z ↦ tildeVec β γ u z` for fixed `u`. -/
@[fun_prop]
theorem continuous_tildeVec {t : ℕ} (β : Fin t → ℝ) (γ : ℝ) (u : Fin (t + 1) → ℝ) :
    Continuous (fun z : ℝ ↦ tildeVec β γ u z) :=
  (continuous_tildeVec_prod β γ).comp (continuous_const.prodMk continuous_id)

/-- Exact decomposition of `vecLpSum lam (tildeVec β γ u z)` into `vecLpSum lam u` plus the
$\lambda$-th power of the affine Gaussian coordinate. -/
theorem vecLpSum_tildeVec {t : ℕ} (β : Fin t → ℝ) (γ : ℝ) (lam : ℝ)
    (u : Fin (t + 1) → ℝ) (z : ℝ) :
    vecLpSum lam (tildeVec β γ u z) =
      vecLpSum lam u + |(∑ j : Fin t, β j * u j.castSucc) + γ * z| ^ lam := by
  rw [vecLpSum_def, Fin.sum_univ_castSucc, tildeVec_last, Fin.sum_univ_castSucc,
    tildeVec_castSucc_last]
  simp only [tildeVec_castSucc_castSucc]
  rw [add_right_comm, ← Fin.sum_univ_castSucc (fun k : Fin (t + 1) ↦ |u k| ^ lam), ← vecLpSum_def]

/-- Coordinate-sum upper bound for `tildeVec β γ u z`: for `1 ≤ lam`,
`vecLpSum lam (tildeVec β γ u z)` is bounded by a positive multiple of `vecLpSum lam u + |z| ^ lam`.
-/
theorem vecLpSum_tildeVec_le {t : ℕ} (β : Fin t → ℝ) (γ : ℝ) {lam : ℝ} (hlam1 : 1 ≤ lam)
    (u : Fin (t + 1) → ℝ) (z : ℝ) :
    vecLpSum lam (tildeVec β γ u z) ≤
      (1 + ((t + 1 : ℕ) : ℝ) ^ (lam - 1) * (∑ j : Fin t, |β j| ^ lam + |γ| ^ lam)) *
        (vecLpSum lam u + |z| ^ lam) := by
  let w : Fin (t + 1) → ℝ := Fin.snoc (fun j : Fin t ↦ β j * u j.castSucc) (γ * z)
  have hw_sum : ∑ k : Fin (t + 1), w k = (∑ j : Fin t, β j * u j.castSucc) + γ * z := by
    simp [w, Fin.sum_univ_castSucc]
  have hw_lp : vecLpSum lam w =
      (∑ j : Fin t, |β j| ^ lam * |u j.castSucc| ^ lam) + |γ| ^ lam * |z| ^ lam := by
    rw [vecLpSum_def, Fin.sum_univ_castSucc]
    simp only [w, Fin.snoc_castSucc, Fin.snoc_last, abs_mul,
      Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  have hsum_le : ∑ j : Fin t, |β j| ^ lam * |u j.castSucc| ^ lam ≤
      (∑ j : Fin t, |β j| ^ lam) * vecLpSum lam u := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (rpow_abs_apply_le_vecLpSum lam u j.castSucc)
        (Real.rpow_nonneg (abs_nonneg (β j)) lam)
  have habs_le : |(∑ j : Fin t, β j * u j.castSucc) + γ * z| ^ lam ≤
      ((t + 1 : ℕ) : ℝ) ^ (lam - 1) *
        ((∑ j : Fin t, |β j| ^ lam) * vecLpSum lam u + |γ| ^ lam * |z| ^ lam) := by
    rw [← hw_sum]
    refine (rpow_abs_sum_le_card_rpow_mul_vecLpSum hlam1 w).trans ?_
    rw [hw_lp]; gcongr
  have hpos_t : 0 ≤ ((t + 1 : ℕ) : ℝ) ^ (lam - 1) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hpos_u : 0 ≤ vecLpSum lam u := vecLpSum_nonneg lam u
  have hpos_z : 0 ≤ |z| ^ lam := Real.rpow_nonneg (abs_nonneg z) lam
  have hpos_b : 0 ≤ ∑ j : Fin t, |β j| ^ lam :=
    Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg (β j)) lam
  have hpos_g : 0 ≤ |γ| ^ lam := Real.rpow_nonneg (abs_nonneg γ) lam
  rw [vecLpSum_tildeVec β γ lam u z]
  nlinarith [mul_nonneg hpos_t hpos_b, mul_nonneg hpos_t hpos_g]

/-- Positivity of the coordinate-sum growth multiplier for `tildeVec`. -/
private theorem tildeVec_scale_pos {t : ℕ} (β : Fin t → ℝ) (γ lam : ℝ) :
    0 < 1 + ((t + 1 : ℕ) : ℝ) ^ (lam - 1) * (∑ j : Fin t, |β j| ^ lam + |γ| ^ lam) := by
  have hnonneg :
      0 ≤ ((t + 1 : ℕ) : ℝ) ^ (lam - 1) * (∑ j : Fin t, |β j| ^ lam + |γ| ^ lam) :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (add_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_nonneg (abs_nonneg _) _))
  linarith

/-- Pointwise domination helper for functions composed with `tildeVec β γ u z`. -/
private theorem tildeVec_exp_dom_le {t : ℕ} {g : (Fin (t + 2) → ℝ) → ℝ} {c₁ c₂ lam : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hlam1 : 1 ≤ lam)
    (hbound : ∀ v, |g v| ≤ c₁ * Real.exp (c₂ * vecLpSum lam v))
    (β : Fin t → ℝ) (γ : ℝ) (u : Fin (t + 1) → ℝ) (z : ℝ) :
    |g (tildeVec β γ u z)| ≤
      (c₁ * Real.exp (c₂ *
        (1 + ((t + 1 : ℕ) : ℝ) ^ (lam - 1) * (∑ j : Fin t, |β j| ^ lam + |γ| ^ lam)) *
          vecLpSum lam u)) *
        Real.exp (c₂ *
          (1 + ((t + 1 : ℕ) : ℝ) ^ (lam - 1) * (∑ j : Fin t, |β j| ^ lam + |γ| ^ lam)) *
            |z| ^ lam) := by
  let M : ℝ := 1 + ((t + 1 : ℕ) : ℝ) ^ (lam - 1) * (∑ j : Fin t, |β j| ^ lam + |γ| ^ lam)
  change |g (tildeVec β γ u z)| ≤
    (c₁ * Real.exp (c₂ * M * vecLpSum lam u)) * Real.exp (c₂ * M * |z| ^ lam)
  calc
    |g (tildeVec β γ u z)| ≤ c₁ * Real.exp (c₂ * vecLpSum lam (tildeVec β γ u z)) :=
      hbound (tildeVec β γ u z)
    _ ≤ c₁ * Real.exp (c₂ * (M * (vecLpSum lam u + |z| ^ lam))) := by
      gcongr; exact vecLpSum_tildeVec_le β γ hlam1 u z
    _ = (c₁ * Real.exp (c₂ * M * vecLpSum lam u)) * Real.exp (c₂ * M * |z| ^ lam) := by
      rw [show c₂ * (M * (vecLpSum lam u + |z| ^ lam)) =
        c₂ * M * vecLpSum lam u + c₂ * M * |z| ^ lam by ring, Real.exp_add, ← mul_assoc]

/-- For any measurable controlled function `φ : (Fin (t + 2) → ℝ) → ℝ` and `p > 0`, the slice
`z ↦ |φ (tildeVec β γ u z)| ^ p` is integrable against `gaussianReal 0 1`. -/
theorem IsControlledFunction.integrable_rpow_abs_tildeVec_gaussianReal {t : ℕ}
    {φ : (Fin (t + 2) → ℝ) → ℝ} (hφ : IsControlledFunction φ) (hmeas : Measurable φ)
    (β : Fin t → ℝ) (γ : ℝ) (u : Fin (t + 1) → ℝ) {p : ℝ} (hp : 0 < p) :
    Integrable (fun z : ℝ ↦ |φ (tildeVec β γ u z)| ^ p) (gaussianReal 0 1) := by
  rcases isControlledFunction_iff_vecLpSum.mp (hφ.rpow_abs hp) with
    ⟨c₁, hc₁, c₂, hc₂, lam, hlam1, hlam2, hbound⟩
  let M : ℝ := 1 + ((t + 1 : ℕ) : ℝ) ^ (lam - 1) * (∑ j : Fin t, |β j| ^ lam + |γ| ^ lam)
  have hdom : Integrable
      (fun z : ℝ ↦ (c₁ * Real.exp (c₂ * M * vecLpSum lam u)) * Real.exp (c₂ * M * |z| ^ lam))
      (gaussianReal 0 1) :=
    (integrable_exp_mul_abs_rpow_gaussianReal 0 1 (c₂ * M) hlam1 hlam2).const_mul _
  have hmeas_z : Measurable (fun z : ℝ ↦ |φ (tildeVec β γ u z)| ^ p) :=
    (hmeas.comp (continuous_tildeVec β γ u).measurable).norm.pow_const p
  exact hdom.mono' hmeas_z.aestronglyMeasurable (ae_of_all _ fun z ↦
    tildeVec_exp_dom_le (g := fun v ↦ |φ v| ^ p) hc₁.le hc₂.le hlam1 hbound β γ u z)

/-- For any measurable controlled function `φ : (Fin (t + 2) → ℝ) → ℝ`, the slice
`z ↦ φ (tildeVec β γ u z)` is integrable against `gaussianReal 0 1`. -/
theorem IsControlledFunction.integrable_tildeVec_gaussianReal {t : ℕ}
    {φ : (Fin (t + 2) → ℝ) → ℝ} (hφ : IsControlledFunction φ) (hmeas : Measurable φ)
    (β : Fin t → ℝ) (γ : ℝ) (u : Fin (t + 1) → ℝ) :
    Integrable (fun z : ℝ ↦ φ (tildeVec β γ u z)) (gaussianReal 0 1) := by
  have hint1 := hφ.integrable_rpow_abs_tildeVec_gaussianReal hmeas β γ u zero_lt_one
  simp only [Real.rpow_one] at hint1
  exact hint1.mono' (hmeas.comp (continuous_tildeVec β γ u).measurable).aestronglyMeasurable
    (ae_of_all _ fun _ ↦ le_rfl)

/-- Conditional $(2+\kappa)$-moment bound: for any measurable controlled function
`φ : (Fin (t + 2) → ℝ) → ℝ`, `β : Fin t → ℝ`, `γ : ℝ`, and `0 < κ`, there exist constants `c₄ > 0`,
`c₅ > 0`, and `1 ≤ lam < 2` such that for all `u : Fin (t + 1) → ℝ`,
$\mathbb{E}_Z[|\phi(\widetilde{\mathbf{u}})|^{2+\kappa}] \le
c_5 \exp(c_4 \|\mathbf{u}\|_\lambda^\lambda)$. -/
theorem IsControlledFunction.exists_integral_rpow_abs_tildeVec_le {t : ℕ}
    {φ : (Fin (t + 2) → ℝ) → ℝ} (hφ : IsControlledFunction φ) (hmeas : Measurable φ)
    (β : Fin t → ℝ) (γ : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ c₄ > 0, ∃ c₅ > 0, ∃ lam : ℝ, 1 ≤ lam ∧ lam < 2 ∧
      ∀ u : Fin (t + 1) → ℝ,
        ∫ z : ℝ, |φ (tildeVec β γ u z)| ^ (2 + κ) ∂(gaussianReal 0 1) ≤
          c₅ * Real.exp (c₄ * vecLpSum lam u) := by
  have hp : 0 < 2 + κ := by linarith
  rcases isControlledFunction_iff_vecLpSum.mp (hφ.rpow_abs hp) with
    ⟨c₃, hc₃, c₂', hc₂', lam, hlam1, hlam2, hbound⟩
  let M : ℝ := 1 + ((t + 1 : ℕ) : ℝ) ^ (lam - 1) * (∑ j : Fin t, |β j| ^ lam + |γ| ^ lam)
  let c₄ : ℝ := c₂' * M
  have hc₄ : 0 < c₄ := mul_pos hc₂' (tildeVec_scale_pos β γ lam)
  let EZ : ℝ := ∫ z : ℝ, Real.exp (c₄ * |z| ^ lam) ∂(gaussianReal 0 1)
  have hEZ : 0 < EZ := integral_exp_mul_abs_rpow_gaussianReal_pos 0 1 c₄ hlam1 hlam2
  refine ⟨c₄, hc₄, c₃ * EZ, mul_pos hc₃ hEZ, lam, hlam1, hlam2, fun u ↦ ?_⟩
  have hdom : Integrable
      (fun z : ℝ ↦ (c₃ * Real.exp (c₄ * vecLpSum lam u)) * Real.exp (c₄ * |z| ^ lam))
      (gaussianReal 0 1) :=
    (integrable_exp_mul_abs_rpow_gaussianReal 0 1 c₄ hlam1 hlam2).const_mul _
  calc
    ∫ z : ℝ, |φ (tildeVec β γ u z)| ^ (2 + κ) ∂(gaussianReal 0 1) ≤
        ∫ z : ℝ, (c₃ * Real.exp (c₄ * vecLpSum lam u)) * Real.exp (c₄ * |z| ^ lam)
          ∂(gaussianReal 0 1) :=
      integral_mono (hφ.integrable_rpow_abs_tildeVec_gaussianReal hmeas β γ u hp) hdom fun z ↦ by
        simpa only [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] using
          tildeVec_exp_dom_le (g := fun v ↦ |φ v| ^ (2 + κ)) hc₃.le hc₂'.le hlam1 hbound β γ u z
    _ = c₃ * EZ * Real.exp (c₄ * vecLpSum lam u) := by
      rw [integral_const_mul]; dsimp [EZ]; ring

/-- Concrete counterexample at `t = 1`, `β = ![0]`, `γ = 0`, `κ = 1 / 2`, and
`φ : (Fin 3 → ℝ) → ℝ := fun v ↦ Real.exp |v 0|`: `φ` is a measurable controlled function, yet no
positive constants `(c₄, c₅)` satisfy
$\mathbb{E}_Z[|\phi(\widetilde{\mathbf{u}})|^{2+\kappa}] \le
c_5 \exp(c_4 (|\beta_0 u_0| + |u_1|))$ for all `u : Fin 2 → ℝ`. -/
theorem not_forall_integral_rpow_abs_tildeVec_le_mul_beta :
    let β : Fin 1 → ℝ := ![0]
    let γ : ℝ := 0
    let κ : ℝ := 1 / 2
    let φ : (Fin 3 → ℝ) → ℝ := fun v ↦ Real.exp |v 0|
    IsControlledFunction φ ∧ Measurable φ ∧
      ¬ ∃ c₄ > 0, ∃ c₅ > 0, ∀ u : Fin 2 → ℝ,
        ∫ z : ℝ, |φ (tildeVec β γ u z)| ^ (2 + κ) ∂(gaussianReal 0 1) ≤
          c₅ * Real.exp (c₄ * (|β 0 * u 0| ^ (1 : ℝ) + |u 1| ^ (1 : ℝ))) := by
  dsimp only
  refine ⟨?_, by fun_prop, ?_⟩
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, 1, le_rfl, one_lt_two, fun v ↦ ?_⟩
    rw [abs_of_pos (Real.exp_pos _), one_mul, one_mul, Real.rpow_one]
    exact Real.exp_le_exp.mpr (abs_apply_le_vecL2Norm v 0)
  · rintro ⟨c₄, _, c₅, hc₅, hbound⟩
    let B : ℝ := c₅
    have hB_pos : 0 < B := hc₅
    have hspec := hbound ![B, 0]
    have hv0 : ∀ z : ℝ, tildeVec (![0] : Fin 1 → ℝ) 0 ![B, 0] z 0 = B := fun z ↦ by
      simpa using tildeVec_castSucc_castSucc (![0] : Fin 1 → ℝ) 0 ![B, 0] z 0
    have hlhs :
        ∫ z : ℝ, |(Real.exp |tildeVec (![0] : Fin 1 → ℝ) 0 ![B, 0] z 0|)| ^ (2 + (1 / 2 : ℝ))
          ∂(gaussianReal 0 1) = Real.exp (B * (5 / 2 : ℝ)) := by
      have hfn : (fun z : ℝ ↦
            |(Real.exp |tildeVec (![0] : Fin 1 → ℝ) 0 ![B, 0] z 0|)| ^ (2 + (1 / 2 : ℝ))) =
          fun _ : ℝ ↦ Real.exp (B * (5 / 2 : ℝ)) := by
        ext z
        rw [hv0 z, abs_of_pos hB_pos, abs_of_pos (Real.exp_pos B), ← Real.exp_mul]
        norm_num
      rw [hfn, MeasureTheory.integral_const, smul_eq_mul, probReal_univ, one_mul]
    have hrhs : c₅ * Real.exp
        (c₄ * (|(![0] : Fin 1 → ℝ) 0 * (![B, 0] : Fin 2 → ℝ) 0| ^ (1 : ℝ) +
          |(![B, 0] : Fin 2 → ℝ) 1| ^ (1 : ℝ))) = c₅ := by simp
    rw [hlhs, hrhs] at hspec
    have h1 := Real.add_one_le_exp (B * (5 / 2 : ℝ))
    dsimp [B] at h1 hspec
    linarith

/-- Partial Gaussian expectation $\widetilde{\phi}(\mathbf{u}) =
\mathbb{E}_Z[\phi(\widetilde{\mathbf{u}})]$ for $Z \sim \mathcal{N}(0, 1)$. -/
noncomputable def tildePhi {t : ℕ} (β : Fin t → ℝ) (γ : ℝ) (φ : (Fin (t + 2) → ℝ) → ℝ)
    (u : Fin (t + 1) → ℝ) : ℝ :=
  ∫ z : ℝ, φ (tildeVec β γ u z) ∂(gaussianReal 0 1)

/-- Defining formula for `tildePhi`. -/
theorem tildePhi_def {t : ℕ} (β : Fin t → ℝ) (γ : ℝ) (φ : (Fin (t + 2) → ℝ) → ℝ)
    (u : Fin (t + 1) → ℝ) :
    tildePhi β γ φ u = ∫ z : ℝ, φ (tildeVec β γ u z) ∂(gaussianReal 0 1) := rfl

/-- If `φ : (Fin (t + 2) → ℝ) → ℝ` is measurable, then its partial Gaussian expectation
`tildePhi β γ φ` is measurable. -/
@[fun_prop]
theorem measurable_tildePhi {t : ℕ} (β : Fin t → ℝ) (γ : ℝ) {φ : (Fin (t + 2) → ℝ) → ℝ}
    (hmeas : Measurable φ) : Measurable (tildePhi β γ φ) :=
  ((hmeas.comp (continuous_tildeVec_prod β γ).measurable).stronglyMeasurable.integral_prod_right'
    (ν := gaussianReal 0 1)).measurable

/-- If `φ : (Fin (t + 2) → ℝ) → ℝ` is continuous and controlled, then its partial Gaussian
expectation `tildePhi β γ φ` is continuous. -/
@[fun_prop]
theorem continuous_tildePhi {t : ℕ} (β : Fin t → ℝ) (γ : ℝ) {φ : (Fin (t + 2) → ℝ) → ℝ}
    (hφ : IsControlledFunction φ) (hcont : Continuous φ) :
    Continuous (tildePhi β γ φ) := by
  rw [continuous_iff_continuousAt]
  intro u₀
  rcases isControlledFunction_iff_vecLpSum.mp hφ with
    ⟨c₁, hc₁, c₂, hc₂, lam, hlam1, hlam2, hbound⟩
  let M : ℝ := 1 + ((t + 1 : ℕ) : ℝ) ^ (lam - 1) * (∑ j : Fin t, |β j| ^ lam + |γ| ^ lam)
  let R : ℝ := ∑ j : Fin (t + 1), (|u₀ j| + 1) ^ lam
  have hc₂M : 0 ≤ c₂ * M := mul_nonneg hc₂.le (tildeVec_scale_pos β γ lam).le
  have hbound_ball : ∀ u ∈ Metric.ball u₀ 1, ∀ z : ℝ,
      ‖φ (tildeVec β γ u z)‖ ≤
        (c₁ * Real.exp (c₂ * M * R)) * Real.exp (c₂ * M * |z| ^ lam) := by
    intro u hu z
    have hvec_le : vecLpSum lam u ≤ R := by
      rw [vecLpSum_def]
      refine Finset.sum_le_sum fun j _ ↦ Real.rpow_le_rpow (abs_nonneg _) ?_ (by linarith)
      have hju : |u j - u₀ j| < 1 := by
        have h1 : ‖(u - u₀) j‖ ≤ ‖u - u₀‖ := norm_le_pi_norm (u - u₀) j
        have h2 : ‖u - u₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hu
        simpa [Real.norm_eq_abs] using h1.trans_lt h2
      have hadd := abs_add_le (u₀ j) (u j - u₀ j)
      rw [add_sub_cancel] at hadd
      linarith
    rw [Real.norm_eq_abs]
    refine (tildeVec_exp_dom_le hc₁.le hc₂.le hlam1 hbound β γ u z).trans ?_
    change (c₁ * Real.exp (c₂ * M * vecLpSum lam u)) * Real.exp (c₂ * M * |z| ^ lam) ≤
      (c₁ * Real.exp (c₂ * M * R)) * Real.exp (c₂ * M * |z| ^ lam)
    gcongr
  refine MeasureTheory.continuousAt_of_dominated
    (F := fun u z ↦ φ (tildeVec β γ u z))
    (bound := fun z : ℝ ↦ (c₁ * Real.exp (c₂ * M * R)) * Real.exp (c₂ * M * |z| ^ lam))
    ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun u ↦
      (hcont.comp (continuous_tildeVec β γ u)).measurable.aestronglyMeasurable
  · exact Filter.eventually_of_mem (Metric.ball_mem_nhds u₀ zero_lt_one) fun u hu ↦
      ae_of_all _ (hbound_ball u hu)
  · exact (integrable_exp_mul_abs_rpow_gaussianReal 0 1 (c₂ * M) hlam1 hlam2).const_mul _
  · exact ae_of_all _ fun z ↦
      (hcont.comp ((continuous_tildeVec_prod β γ).comp
        (continuous_id.prodMk continuous_const))).continuousAt

/-- Centered conditional $(2+\kappa)$-moment bound: for any measurable controlled function
`φ : (Fin (t + 2) → ℝ) → ℝ`, `β : Fin t → ℝ`, `γ : ℝ`, and `0 < κ`, there exist constants `c₄ > 0`,
`c₆ > 0`, and `1 ≤ lam < 2` such that
$\psi(\mathbf{u}) = c_6 \exp(c_4 \|\mathbf{u}\|_\lambda^\lambda)$ is a controlled function and
$\mathbb{E}_Z[|\phi(\widetilde{\mathbf{u}}) - \widetilde{\phi}(\mathbf{u})|^{2+\kappa}] \le
\psi(\mathbf{u})$ for all `u : Fin (t + 1) → ℝ`. -/
theorem IsControlledFunction.exists_integral_rpow_abs_tildeVec_sub_tildePhi_le {t : ℕ}
    {φ : (Fin (t + 2) → ℝ) → ℝ} (hφ : IsControlledFunction φ) (hmeas : Measurable φ)
    (β : Fin t → ℝ) (γ : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ c₄ > 0, ∃ c₆ > 0, ∃ lam : ℝ, 1 ≤ lam ∧ lam < 2 ∧
      IsControlledFunction (fun u : Fin (t + 1) → ℝ ↦ c₆ * Real.exp (c₄ * vecLpSum lam u)) ∧
      ∀ u : Fin (t + 1) → ℝ,
        ∫ z : ℝ, |φ (tildeVec β γ u z) - tildePhi β γ φ u| ^ (2 + κ) ∂(gaussianReal 0 1) ≤
          c₆ * Real.exp (c₄ * vecLpSum lam u) := by
  rcases hφ.exists_integral_rpow_abs_tildeVec_le hmeas β γ hκ with
    ⟨c₄, hc₄, c₅, _, lam, hlam1, hlam2, hmom⟩
  let c₆ : ℝ := (2 : ℝ) ^ (2 + κ) * c₅
  have hc₆ : 0 < c₆ := by positivity
  refine ⟨c₄, hc₄, c₆, hc₆, lam, hlam1, hlam2,
    isControlledFunction_exp_vecLpSum hc₆ hc₄ hlam1 hlam2, fun u ↦ ?_⟩
  have hr : 1 ≤ 2 + κ := by linarith
  have hp : 0 < 2 + κ := by linarith
  have hint_φ := hφ.integrable_tildeVec_gaussianReal hmeas β γ u
  have hint_rpow := hφ.integrable_rpow_abs_tildeVec_gaussianReal hmeas β γ u hp
  have hint_const : Integrable (fun _ : ℝ ↦ |tildePhi β γ φ u| ^ (2 + κ)) (gaussianReal 0 1) :=
    integrable_const _
  have hint_sub : Integrable
      (fun z : ℝ ↦ |φ (tildeVec β γ u z) - tildePhi β γ φ u| ^ (2 + κ)) (gaussianReal 0 1) := by
    have hcomp : Measurable
        (fun z : ℝ ↦ |φ (tildeVec β γ u z) - tildePhi β γ φ u| ^ (2 + κ)) :=
      ((hmeas.comp (continuous_tildeVec β γ u).measurable).sub measurable_const).norm.pow_const _
    refine ((hint_rpow.add hint_const).const_mul ((2 : ℝ) ^ (2 + κ - 1))).mono'
      hcomp.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    simpa only [Pi.add_apply, sub_eq_add_neg, abs_neg] using
      rpow_abs_add_le_mul_add_rpow_abs hr (φ (tildeVec β γ u z)) (-tildePhi β γ φ u)
  have hlyap := rpow_abs_integral_le_integral_rpow_abs hr hint_φ hint_rpow
  have hlm4 := integral_rpow_abs_sub_le hr hint_sub hint_rpow hint_const
  simp only [MeasureTheory.integral_const, smul_eq_mul, probReal_univ, one_mul] at hlm4
  have h2pow : (2 : ℝ) ^ (2 + κ - 1) * 2 = (2 : ℝ) ^ (2 + κ) := by
    rw [← Real.rpow_add_one two_pos.ne', sub_add_cancel]
  calc
    ∫ z : ℝ, |φ (tildeVec β γ u z) - tildePhi β γ φ u| ^ (2 + κ) ∂(gaussianReal 0 1) ≤
        (2 : ℝ) ^ (2 + κ - 1) *
          (2 * ∫ z : ℝ, |φ (tildeVec β γ u z)| ^ (2 + κ) ∂(gaussianReal 0 1)) := by
      refine hlm4.trans ?_; gcongr; rw [tildePhi_def]; linarith
    _ = (2 : ℝ) ^ (2 + κ) *
          ∫ z : ℝ, |φ (tildeVec β γ u z)| ^ (2 + κ) ∂(gaussianReal 0 1) := by
      rw [← mul_assoc, h2pow]
    _ ≤ c₆ * Real.exp (c₄ * vecLpSum lam u) := by
      dsimp [c₆]; rw [mul_assoc]; gcongr; exact hmom u

/-- Closure of controlled functions under partial Gaussian expectation: if `φ` is a measurable
controlled function, then `tildePhi β γ φ` is a controlled function. -/
theorem IsControlledFunction.tildePhi {t : ℕ} {φ : (Fin (t + 2) → ℝ) → ℝ}
    (hφ : IsControlledFunction φ) (hmeas : Measurable φ) (β : Fin t → ℝ) (γ : ℝ) :
    IsControlledFunction (Papers.arxiv_2305_08754.tildePhi β γ φ) := by
  rcases isControlledFunction_iff_vecLpSum.mp hφ with
    ⟨c₁, hc₁, c₂, hc₂, lam, hlam1, hlam2, hbound⟩
  let M : ℝ := 1 + ((t + 1 : ℕ) : ℝ) ^ (lam - 1) * (∑ j : Fin t, |β j| ^ lam + |γ| ^ lam)
  let c₄ : ℝ := c₂ * M
  have hc₄ : 0 < c₄ := mul_pos hc₂ (tildeVec_scale_pos β γ lam)
  let EZ : ℝ := ∫ z : ℝ, Real.exp (c₄ * |z| ^ lam) ∂(gaussianReal 0 1)
  have hEZ : 0 < EZ := integral_exp_mul_abs_rpow_gaussianReal_pos 0 1 c₄ hlam1 hlam2
  rw [isControlledFunction_iff_vecLpSum]
  refine ⟨c₁ * EZ, mul_pos hc₁ hEZ, c₄, hc₄, lam, hlam1, hlam2, fun u ↦ ?_⟩
  have hdom : Integrable
      (fun z : ℝ ↦ (c₁ * Real.exp (c₄ * vecLpSum lam u)) * Real.exp (c₄ * |z| ^ lam))
      (gaussianReal 0 1) :=
    (integrable_exp_mul_abs_rpow_gaussianReal 0 1 c₄ hlam1 hlam2).const_mul _
  calc
    |Papers.arxiv_2305_08754.tildePhi β γ φ u| ≤
        ∫ z : ℝ, |φ (tildeVec β γ u z)| ∂(gaussianReal 0 1) := abs_integral_le_integral_abs
    _ ≤ ∫ z : ℝ, (c₁ * Real.exp (c₄ * vecLpSum lam u)) * Real.exp (c₄ * |z| ^ lam)
          ∂(gaussianReal 0 1) :=
      integral_mono (hφ.integrable_tildeVec_gaussianReal hmeas β γ u).norm hdom fun z ↦
        tildeVec_exp_dom_le hc₁.le hc₂.le hlam1 hbound β γ u z
    _ = c₁ * EZ * Real.exp (c₄ * vecLpSum lam u) := by
      rw [integral_const_mul]; dsimp [EZ]; ring

end Papers.arxiv_2305_08754
