module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianni Pagnini and Claudio Runfola,
   "Mellin definition of the fractional Laplacian", arXiv:2305.04251v1 (main.tex, 2023-05-07),
   https://arxiv.org/abs/2305.04251v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or copyright holders is implied.
   See README.md. -/

public import PaperLib.Analysis.PDE.Nonlocal
public import Papers.arxiv_2305_04251.Ormerod
public import TauCeti.Analysis.PDE.HeatKernel.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Fractional Laplacian (`\mathcal{L}_\alpha`), Heat Semigroup, and Riesz Potential

This module defines the fractional Laplacian `\mathcal{L}_\alpha = -(-\Delta)^{\alpha/2}` on
Schwartz functions on `EuclideanSpace ℝ (Fin n)`, the heat-equation propagator `e^{t\Delta} u`
(`\eqref{eq:heat}`), and the Riesz potential (`\eqref{RieszI}`), and proves the equivalence between
the Fourier multiplier definition and Bochner's heat-semigroup representation
for `0 < α < 2`, from Gianni Pagnini and Claudio Runfola, *Mellin definition of the fractional
Laplacian* (`arXiv:2305.04251`, `main.tex`, Sections 1 and 3.1).

## Main declarations

- `Papers.«arxiv-2305.04251».fractionalLaplacian` and
  `Papers.«arxiv-2305.04251».fractionalLaplacian_def`: fractional Laplacian
  `\mathcal{L}_\alpha = -(-\Delta)^{\alpha/2}` on `𝓢(EuclideanSpace ℝ (Fin n), ℂ)`.
- `Papers.«arxiv-2305.04251».heatPropagator`, `Papers.«arxiv-2305.04251».heatPropagator_zero`,
  and `Papers.«arxiv-2305.04251».heatPropagator_eq_conv`: heat-equation propagator `e^{t\Delta} u`.
- `Papers.«arxiv-2305.04251».integral_exp_neg_sub_one_mul_rpow_Ioi`: Cauchy--Saalschütz Gamma
  integral `\int_0^\infty (e^{-y} - 1) y^{r-1} dy = \Gamma(r)` for `-1 < r < 0`.
- `Papers.«arxiv-2305.04251».fractionalLaplacian_eq_heatSemigroup`: equivalence with Bochner's
  heat-semigroup representation (`\eqref{eq:semigroup}`) for `0 < α < 2`.
- `Papers.«arxiv-2305.04251».rieszPotentialConst` and
  `Papers.«arxiv-2305.04251».rieszPotentialOperator`: Riesz potential (`\eqref{RieszI}`).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff FourierTransform RealInnerProductSpace SchwartzMap

namespace Papers.arxiv_2305_04251

/-! ### Core definitions: fractional Laplacian, heat propagator, and Riesz potential -/

section CoreDefinitions

/-- Fractional Laplacian `\mathcal{L}_\alpha = -(-\Delta)^{\alpha/2}` of order `α` on
`EuclideanSpace ℝ (Fin n)`, defined via the inverse Fourier transform of the Fourier multiplier
`-(2π ‖κ‖)^α` (`TauCeti.PDE.fractionalLaplacianSymbol (α / 2) κ`). -/
noncomputable def fractionalLaplacian {n : ℕ} (α : ℝ)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  𝓕⁻ (fun κ : EuclideanSpace ℝ (Fin n) ↦
    -(TauCeti.PDE.fractionalLaplacianSymbol (α / 2) κ : ℂ) * 𝓕 f κ) x

/-- Definitional unfolding of `fractionalLaplacian`. -/
theorem fractionalLaplacian_def {n : ℕ} (α : ℝ)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (x : EuclideanSpace ℝ (Fin n)) :
    fractionalLaplacian α f x =
      𝓕⁻ (fun κ : EuclideanSpace ℝ (Fin n) ↦
        -(TauCeti.PDE.fractionalLaplacianSymbol (α / 2) κ : ℂ) * 𝓕 f κ) x := by
  rfl

/-- Heat-equation propagator `(e^{t\Delta} f)(x)` solving `\partial_t \rho = \Delta \rho`,
`\rho(x, 0) = f(x)` (`\eqref{eq:heat}`) via the Fourier multiplier `e^{-(2\pi ‖\kappa‖)^2 t}`. -/
noncomputable def heatPropagator {n : ℕ} (t : ℝ)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  𝓕⁻ (fun κ : EuclideanSpace ℝ (Fin n) ↦
    Complex.exp (-(((2 * Real.pi * ‖κ‖) ^ 2 * t : ℝ) : ℂ)) * 𝓕 f κ) x

/-- Definitional unfolding of `heatPropagator`. -/
theorem heatPropagator_def {n : ℕ} (t : ℝ)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (x : EuclideanSpace ℝ (Fin n)) :
    heatPropagator t f x =
      𝓕⁻ (fun κ : EuclideanSpace ℝ (Fin n) ↦
        Complex.exp (-(((2 * Real.pi * ‖κ‖) ^ 2 * t : ℝ) : ℂ)) * 𝓕 f κ) x := by
  rfl

/-- At `t = 0`, the heat propagator recovers the initial datum `f`. -/
@[simp]
theorem heatPropagator_zero {n : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (x : EuclideanSpace ℝ (Fin n)) :
    heatPropagator 0 f x = f x := by
  have hfun : (fun κ : EuclideanSpace ℝ (Fin n) ↦
      Complex.exp (-(((2 * Real.pi * ‖κ‖) ^ 2 * (0 : ℝ) : ℝ) : ℂ)) * 𝓕 f κ) = 𝓕 f := by
    ext κ
    simp
  rw [heatPropagator, hfun, ← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq]

/-- Normalization constant `\gamma_n(\alpha) = \frac{\Gamma((n-\alpha)/2)}{2^\alpha \pi^{n/2}
\Gamma(\alpha/2)}` of the `n`-dimensional Riesz potential (`\eqref{RieszI}`). -/
@[expose]
noncomputable def rieszPotentialConst (n : ℕ) (α : ℝ) : ℝ :=
  Real.Gamma (((n : ℝ) - α) / 2) /
    ((2 : ℝ) ^ α * Real.pi ^ ((n : ℝ) / 2) * Real.Gamma (α / 2))

/-- Definitional unfolding of `rieszPotentialConst`. -/
theorem rieszPotentialConst_def (n : ℕ) (α : ℝ) :
    rieszPotentialConst n α =
      Real.Gamma (((n : ℝ) - α) / 2) /
        ((2 : ℝ) ^ α * Real.pi ^ ((n : ℝ) / 2) * Real.Gamma (α / 2)) := rfl

/-- Riesz potential operator `I^\alpha u(x)` (`\eqref{RieszI}`) on `EuclideanSpace ℝ (Fin n)`. -/
@[expose]
noncomputable def rieszPotentialOperator {n : ℕ} (α : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ((rieszPotentialConst n α : ℝ) : ℂ)⁻¹ *
    ∫ z : EuclideanSpace ℝ (Fin n), u (x + z) * ((‖z‖ ^ (-(n : ℝ) + α) : ℝ) : ℂ)

/-- Definitional unfolding of `rieszPotentialOperator`. -/
theorem rieszPotentialOperator_def {n : ℕ} (α : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    rieszPotentialOperator α u x =
      ((rieszPotentialConst n α : ℝ) : ℂ)⁻¹ *
        ∫ z : EuclideanSpace ℝ (Fin n), u (x + z) * ((‖z‖ ^ (-(n : ℝ) + α) : ℝ) : ℂ) := rfl

end CoreDefinitions

/-! ### Cauchy--Saalschütz Gamma integral and multiplier integrability -/

section CauchySaalschutz

/-- **Cauchy--Saalschütz Gamma representation**: for `-1 < r < 0`,
`\int_0^\infty (e^{-y} - 1) y^{r - 1} dy = \Gamma(r)`. -/
theorem integral_exp_neg_sub_one_mul_rpow_Ioi {r : ℝ} (hr1 : -1 < r) (hr0 : r < 0) :
    ∫ y in Ioi (0 : ℝ), (Real.exp (-y) - 1) * y ^ (r - 1) = Real.Gamma r := by
  let F : ℝ → ℝ := fun y ↦ y ^ r / r * (Real.exp (-y) - 1)
  let F' : ℝ → ℝ := fun y ↦ (Real.exp (-y) - 1) * y ^ (r - 1) - (1 / r) * (y ^ r * Real.exp (-y))
  have hderiv : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt F (F' y) y := by
    intro y (hy : 0 < y)
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ r / r) (y ^ (r - 1)) y := by
      have hp := (Real.hasDerivAt_rpow_const (p := r) (Or.inl hy.ne')).div_const r
      refine hp.congr_deriv ?_
      field_simp [hr0.ne]
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t) - 1) (-Real.exp (-y)) y := by
      simpa using ((Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y)).sub_const 1
    refine (h1.mul h2).congr_deriv ?_
    dsimp only [F']
    ring_nf
  have htendsto_zero : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have hbound : Tendsto (fun y : ℝ ↦ y ^ (r + 1) / |r|) (𝓝[>] 0) (𝓝 0) := by
      have hp : Tendsto (fun y : ℝ ↦ y ^ (r + 1)) (𝓝[>] 0) (𝓝 0) := by
        have hcont := (Real.continuous_rpow_const (by linarith : 0 ≤ r + 1)).tendsto 0
        rw [Real.zero_rpow (by linarith : r + 1 ≠ 0)] at hcont
        exact hcont.mono_left nhdsWithin_le_nhds
      simpa using hp.div_const |r|
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with y hy
    have hy0 : 0 < y := hy.1
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.rpow_pos_of_pos hy0 r),
      abs_of_nonpos (by linarith : r ≤ 0),
      abs_of_nonpos (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy0.le)]), neg_sub]
    have hexp_le : 1 - Real.exp (-y) ≤ y := by linarith [Real.add_one_le_exp (-y)]
    have hpow_eq : y ^ r * y = y ^ (r + 1) := by
      rw [Real.rpow_add hy0, Real.rpow_one]
    have hnonneg : 0 ≤ y ^ r / -r := div_nonneg (Real.rpow_nonneg hy0.le _) (by linarith)
    calc y ^ r / -r * (1 - Real.exp (-y)) ≤ y ^ r / -r * y :=
          mul_le_mul_of_nonneg_left hexp_le hnonneg
      _ = y ^ (r + 1) / -r := by rw [div_mul_eq_mul_div, hpow_eq]
  have htendsto_top : Tendsto F atTop (𝓝 0) := by
    have hbound : Tendsto (fun y : ℝ ↦ y ^ r / |r|) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < -r)).div_const |r|
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.rpow_pos_of_pos hy r),
      abs_of_nonpos (by linarith : r ≤ 0),
      abs_of_nonpos (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy.le)]), neg_sub]
    have hexp_le : 1 - Real.exp (-y) ≤ 1 := by linarith [Real.exp_pos (-y)]
    have hnonneg : 0 ≤ y ^ r / -r := div_nonneg (Real.rpow_nonneg hy.le _) (by linarith)
    calc y ^ r / -r * (1 - Real.exp (-y)) ≤ y ^ r / -r * 1 :=
          mul_le_mul_of_nonneg_left hexp_le hnonneg
      _ = y ^ r / -r := mul_one _
  have hint2 : IntegrableOn (fun y : ℝ ↦ (1 / r) * (y ^ r * Real.exp (-y))) (Ioi 0) := by
    have h : IntegrableOn (fun y : ℝ ↦ (1 / r) * (y ^ (r + 1 - 1) * Real.exp (-(1 * y)))) (Ioi 0) :=
      (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := r + 1)
        (by linarith) zero_lt_one).const_mul (1 / r)
    refine h.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
    simp [add_sub_cancel_right]
  have hint1 : IntegrableOn (fun y : ℝ ↦ (Real.exp (-y) - 1) * y ^ (r - 1)) (Ioi 0) := by
    have hdom_0 : IntegrableOn (fun y : ℝ ↦ y ^ r) (Ioc 0 1) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact intervalIntegral.intervalIntegrable_rpow' hr1
    have hdom_top : IntegrableOn (fun y : ℝ ↦ y ^ (r - 1)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith : r - 1 < -1) zero_lt_one
    have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ (Real.exp (-y) - 1) * y ^ (r - 1))
        (volume.restrict (Ioi 0)) := by
      have hcont : ContinuousOn (fun y : ℝ ↦ (Real.exp (-y) - 1) * y ^ (r - 1)) (Ioi 0) :=
        ((Real.continuous_exp.comp continuous_neg).sub continuous_const).continuousOn.mul
          (continuousOn_id.rpow_const fun _ (hy : 0 < _) ↦ Or.inl hy.ne')
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    have hunion : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    have hint_0 : IntegrableOn (fun y : ℝ ↦ (Real.exp (-y) - 1) * y ^ (r - 1)) (Ioc 0 1) := by
      refine hdom_0.mono' (hmeas.mono_set Ioc_subset_Ioi_self) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hy.1 _),
        abs_of_nonpos (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy.1.le)]), neg_sub]
      have hexp_le : 1 - Real.exp (-y) ≤ y := by linarith [Real.add_one_le_exp (-y)]
      calc (1 - Real.exp (-y)) * y ^ (r - 1)
          ≤ y * y ^ (r - 1) := mul_le_mul_of_nonneg_right hexp_le (Real.rpow_nonneg hy.1.le _)
        _ = y ^ (1 : ℝ) * y ^ (r - 1) := by rw [Real.rpow_one]
        _ = y ^ r := by rw [← Real.rpow_add hy.1]; congr 1; ring
    have hint_top : IntegrableOn (fun y : ℝ ↦ (Real.exp (-y) - 1) * y ^ (r - 1)) (Ioi 1) := by
      refine hdom_top.mono' (hmeas.mono_set (Ioi_subset_Ioi zero_le_one)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 1 < y)
      have hy0 : 0 < y := zero_lt_one.trans hy
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hy0 _),
        abs_of_nonpos (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy0.le)]), neg_sub]
      have hexp_le : 1 - Real.exp (-y) ≤ 1 := by linarith [Real.exp_pos (-y)]
      calc (1 - Real.exp (-y)) * y ^ (r - 1) ≤ 1 * y ^ (r - 1) := by gcongr
        _ = y ^ (r - 1) := one_mul _
    rw [hunion]
    exact hint_0.union hint_top
  have hcont0 : ContinuousWithinAt F (Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt]
    simpa [F] using htendsto_zero
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont0 hderiv (hint1.sub hint2) htendsto_top
  simp only [F, Real.zero_rpow hr0.ne, zero_div, zero_mul, sub_zero] at hftc
  rw [integral_sub hint1 hint2] at hftc
  have hgamma : (∫ y in Ioi (0 : ℝ), (1 / r) * (y ^ r * Real.exp (-y))) =
      Real.Gamma (r + 1) / r := by
    rw [integral_const_mul, Real.Gamma_eq_integral (by linarith : 0 < r + 1)]
    have heq : (∫ y in Ioi (0 : ℝ), y ^ r * Real.exp (-y)) =
        ∫ y in Ioi (0 : ℝ), Real.exp (-y) * y ^ (r + 1 - 1) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      simp [add_sub_cancel_right, mul_comm]
    rw [heq, one_div_mul_eq_div]
  rw [hgamma, Real.Gamma_add_one (s := r) hr0.ne, mul_div_cancel_left₀ _ hr0.ne] at hftc
  linarith

private lemma integral_exp_neg_mul_sub_one_mul_rpow_Ioi {r lam : ℝ}
    (hr1 : -1 < r) (hr0 : r < 0) (hlam : 0 < lam) :
    ∫ t in Ioi (0 : ℝ), (Real.exp (-(lam * t)) - 1) * t ^ (r - 1) =
      lam ^ (-r) * Real.Gamma r := by
  have hcs := integral_exp_neg_sub_one_mul_rpow_Ioi hr1 hr0
  have hcomp := integral_comp_mul_left_Ioi' (fun y : ℝ ↦ (Real.exp (-y) - 1) * y ^ (r - 1)) 0 hlam
  rw [mul_zero, smul_eq_mul] at hcomp
  rw [← hcomp] at hcs
  have hmul : lam * (∫ t in Ioi (0 : ℝ), (Real.exp (-(lam * t)) - 1) * (lam * t) ^ (r - 1)) =
      lam ^ r * ∫ t in Ioi (0 : ℝ), (Real.exp (-(lam * t)) - 1) * t ^ (r - 1) := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [Real.mul_rpow hlam.le ht.le]
    have hlam_comb : lam * lam ^ (r - 1) = lam ^ r := by
      calc lam * lam ^ (r - 1) = lam ^ (1 : ℝ) * lam ^ (r - 1) := by rw [Real.rpow_one]
        _ = lam ^ r := by rw [← Real.rpow_add hlam]; congr 1; ring
    calc lam * ((Real.exp (-(lam * t)) - 1) * (lam ^ (r - 1) * t ^ (r - 1)))
        = (lam * lam ^ (r - 1)) * ((Real.exp (-(lam * t)) - 1) * t ^ (r - 1)) := by ring
      _ = lam ^ r * ((Real.exp (-(lam * t)) - 1) * t ^ (r - 1)) := by rw [hlam_comb]
  rw [hmul] at hcs
  have hpos : 0 < lam ^ r := Real.rpow_pos_of_pos hlam r
  rw [Real.rpow_neg hlam.le, inv_mul_eq_div, eq_div_iff hpos.ne']
  linarith

private lemma integrableOn_one_sub_exp_neg_mul_rpow_Ioi {r lam : ℝ}
    (hr1 : -1 < r) (hr0 : r < 0) (hlam : 0 < lam) :
    IntegrableOn (fun t : ℝ ↦ (1 - Real.exp (-(lam * t))) * t ^ (r - 1)) (Ioi 0) := by
  have hint_y : IntegrableOn (fun y : ℝ ↦ (1 - Real.exp (-y)) * y ^ (r - 1)) (Ioi 0) := by
    have hdom_0 : IntegrableOn (fun y : ℝ ↦ y ^ r) (Ioc 0 1) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact intervalIntegral.intervalIntegrable_rpow' hr1
    have hdom_top : IntegrableOn (fun y : ℝ ↦ y ^ (r - 1)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    have hint_0 : IntegrableOn (fun y : ℝ ↦ (1 - Real.exp (-y)) * y ^ (r - 1)) (Ioc 0 1) := by
      refine hdom_0.mono' (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc) ?_
      · exact (continuousOn_const.sub (Real.continuous_exp.comp continuous_neg).continuousOn).mul
          (continuousOn_id.rpow_const fun _ h ↦ Or.inl h.1.ne')
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy.1.le)]),
          abs_of_pos (Real.rpow_pos_of_pos hy.1 _)]
        have hexp_le : 1 - Real.exp (-y) ≤ y := by linarith [Real.add_one_le_exp (-y)]
        calc (1 - Real.exp (-y)) * y ^ (r - 1)
            ≤ y * y ^ (r - 1) := mul_le_mul_of_nonneg_right hexp_le (Real.rpow_nonneg hy.1.le _)
          _ = y ^ (1 : ℝ) * y ^ (r - 1) := by rw [Real.rpow_one]
          _ = y ^ r := by rw [← Real.rpow_add hy.1]; congr 1; ring
    have hint_top : IntegrableOn (fun y : ℝ ↦ (1 - Real.exp (-y)) * y ^ (r - 1)) (Ioi 1) := by
      refine hdom_top.mono' (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi) ?_
      · exact (continuousOn_const.sub (Real.continuous_exp.comp continuous_neg).continuousOn).mul
          (continuousOn_id.rpow_const fun _ (h : 1 < _) ↦ Or.inl (zero_lt_one.trans h).ne')
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 1 < y)
        have hy0 : 0 < y := zero_lt_one.trans hy
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy0.le)]),
          abs_of_pos (Real.rpow_pos_of_pos hy0 _)]
        calc (1 - Real.exp (-y)) * y ^ (r - 1) ≤ 1 * y ^ (r - 1) := by
              gcongr; linarith [Real.exp_pos (-y)]
          _ = y ^ (r - 1) := one_mul _
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact hint_0.union hint_top
  have hscaled : IntegrableOn
      (fun t : ℝ ↦ (1 - Real.exp (-(lam * t))) * (lam * t) ^ (r - 1)) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff
      (fun y : ℝ ↦ (1 - Real.exp (-y)) * y ^ (r - 1)) 0 hlam).mpr (by simpa [mul_zero] using hint_y)
  have hconst_mul : IntegrableOn
      (fun t : ℝ ↦ lam ^ (1 - r) * ((1 - Real.exp (-(lam * t))) * (lam * t) ^ (r - 1))) (Ioi 0) :=
    hscaled.const_mul (lam ^ (1 - r))
  refine hconst_mul.congr_fun (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [Real.mul_rpow hlam.le ht.le]
  calc lam ^ (1 - r) * ((1 - Real.exp (-(lam * t))) * (lam ^ (r - 1) * t ^ (r - 1)))
      = (lam ^ (1 - r) * lam ^ (r - 1)) * ((1 - Real.exp (-(lam * t))) * t ^ (r - 1)) := by ring
    _ = (1 - Real.exp (-(lam * t))) * t ^ (r - 1) := by
        rw [← Real.rpow_add hlam, show 1 - r + (r - 1) = 0 by ring, Real.rpow_zero, one_mul]

end CauchySaalschutz

/-! ### Heat-kernel convolution and Bochner semigroup representation (`\eqref{eq:semigroup}`) -/

section HeatSemigroup

private lemma fourierChar_smul_eq (t : ℝ) (z : ℂ) :
    𝐞 t • z = Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) * z := by
  rw [Circle.smul_def, Real.fourierChar_apply, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  ring_nf

/-- Spatial convolution representation `(e^{t\Delta} f)(x) = \int K_t(y) f(x - y) dy`
for `t > 0`, using the canonical Euclidean heat kernel `TauCeti.heatKernel`. -/
theorem heatPropagator_eq_conv {n : ℕ} {t : ℝ} (ht : 0 < t)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (x : EuclideanSpace ℝ (Fin n)) :
    heatPropagator t f x =
      ∫ y : EuclideanSpace ℝ (Fin n), (TauCeti.heatKernel t y : ℂ) * f (x - y) := by
  have hFf_int : Integrable (𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ)) :=
    (SchwartzMap.fourier_coe (f := f)) ▸ (𝓕 f).integrable
  have hfinv : ∀ y : EuclideanSpace ℝ (Fin n),
      f (x - y) = ∫ κ : EuclideanSpace ℝ (Fin n),
        𝐞 (⟪κ, x - y⟫) • 𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) κ := by
    intro y
    have h1 : (𝓕⁻ (𝓕 f)) (x - y) = f (x - y) :=
      DFunLike.congr_fun (FourierTransform.fourierInv_fourier_eq f) (x - y)
    rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe] at h1
    rw [← h1, Real.fourierInv_eq]
  have hmeas : AEStronglyMeasurable
      (Function.uncurry fun (y κ : EuclideanSpace ℝ (Fin n)) ↦
        (TauCeti.heatKernel t y : ℂ) *
          (𝐞 (⟪κ, x - y⟫) • 𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) κ))
      (volume.prod volume) := by
    have hcont : Continuous fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        (TauCeti.heatKernel t p.1 : ℂ) *
          (Complex.exp (2 * Real.pi * Complex.I * (⟪p.2, x - p.1⟫ : ℂ)) *
            𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) p.2) := by
      have hc1 : Continuous fun y : EuclideanSpace ℝ (Fin n) ↦
          (TauCeti.heatKernel t y : ℂ) :=
        Complex.continuous_ofReal.comp (TauCeti.contDiff_heatKernel (k := 0) t).continuous
      have hc2 : Continuous fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          Complex.exp (2 * Real.pi * Complex.I * (⟪p.2, x - p.1⟫ : ℂ)) := by
        fun_prop
      have hc3 : Continuous (𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ)) :=
        (SchwartzMap.fourier_coe (f := f)) ▸ (𝓕 f).continuous
      exact (hc1.comp continuous_fst).mul (hc2.mul (hc3.comp continuous_snd))
    refine hcont.aestronglyMeasurable.congr (Eventually.of_forall fun p ↦ ?_)
    simp [Function.uncurry, fourierChar_smul_eq]
  have hprod_int : Integrable
      (Function.uncurry fun (y κ : EuclideanSpace ℝ (Fin n)) ↦
        (TauCeti.heatKernel t y : ℂ) *
          (𝐞 (⟪κ, x - y⟫) • 𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) κ))
      (volume.prod volume) := by
    rw [integrable_prod_iff hmeas]
    refine ⟨Eventually.of_forall fun y ↦ ?_, ?_⟩
    · have hmeas_y : AEStronglyMeasurable (fun κ : EuclideanSpace ℝ (Fin n) ↦
          (TauCeti.heatKernel t y : ℂ) *
            (𝐞 (⟪κ, x - y⟫) • 𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) κ))
          volume := by
        have hc3 : Continuous (𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ)) :=
          (SchwartzMap.fourier_coe (f := f)) ▸ (𝓕 f).continuous
        have hcont : Continuous fun κ : EuclideanSpace ℝ (Fin n) ↦
            (TauCeti.heatKernel t y : ℂ) *
              (Complex.exp (2 * Real.pi * Complex.I * (⟪κ, x - y⟫ : ℂ)) *
                𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) κ) := by
          fun_prop
        refine hcont.aestronglyMeasurable.congr (Eventually.of_forall fun κ ↦ ?_)
        simp [fourierChar_smul_eq]
      refine (hFf_int.norm.const_mul (TauCeti.heatKernel t y)).mono' hmeas_y
        (Eventually.of_forall fun κ ↦ ?_)
      simp only [Function.uncurry_apply_pair, norm_mul, Circle.norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (TauCeti.heatKernel_pos ht y).le, le_rfl]
    · have hconst : (fun y : EuclideanSpace ℝ (Fin n) ↦
          ∫ κ : EuclideanSpace ℝ (Fin n),
            ‖Function.uncurry (fun (y' κ' : EuclideanSpace ℝ (Fin n)) ↦
              (TauCeti.heatKernel t y' : ℂ) *
                (𝐞 (⟪κ', x - y'⟫) • 𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) κ'))
              (y, κ)‖) =
          fun y ↦ TauCeti.heatKernel t y *
            ∫ κ : EuclideanSpace ℝ (Fin n), ‖𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) κ‖ := by
        ext y
        rw [← integral_const_mul]
        congr 1 with κ
        simp only [Function.uncurry_apply_pair, norm_mul, Circle.norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (TauCeti.heatKernel_pos ht y).le]
      rw [hconst]
      exact (TauCeti.integrable_heatKernel ht).mul_const _
  calc heatPropagator t f x
      = ∫ κ : EuclideanSpace ℝ (Fin n),
          𝐞 (⟪κ, x⟫) • (𝓕 (fun y : EuclideanSpace ℝ (Fin n) ↦
            (TauCeti.heatKernel t y : ℂ)) κ * 𝓕 f κ) := by
        rw [heatPropagator, Real.fourierInv_eq]
        congr 1 with κ
        rw [TauCeti.fourier_heatKernel ht κ]
        congr 2
        push_cast
        ring
    _ = ∫ κ : EuclideanSpace ℝ (Fin n),
          ∫ y : EuclideanSpace ℝ (Fin n),
            (TauCeti.heatKernel t y : ℂ) *
              (𝐞 (⟪κ, x - y⟫) • 𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) κ) := by
        congr 1 with κ
        rw [Real.fourier_eq, fourierChar_smul_eq, ← integral_mul_const, ← integral_const_mul]
        congr 1 with y
        rw [fourierChar_smul_eq, fourierChar_smul_eq, inner_sub_right, real_inner_comm κ y,
          SchwartzMap.fourier_coe]
        have hexp : Complex.exp (2 * Real.pi * Complex.I * (⟪κ, x⟫ : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * ((-⟪κ, y⟫ : ℝ) : ℂ)) =
            Complex.exp (2 * Real.pi * Complex.I * ((⟪κ, x⟫ - ⟪κ, y⟫ : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring
        calc Complex.exp (2 * Real.pi * Complex.I * (⟪κ, x⟫ : ℂ)) *
              (Complex.exp (2 * Real.pi * Complex.I * ((-⟪κ, y⟫ : ℝ) : ℂ)) *
                (TauCeti.heatKernel t y : ℂ) * (𝓕 f) κ)
            = (TauCeti.heatKernel t y : ℂ) *
                ((Complex.exp (2 * Real.pi * Complex.I * (⟪κ, x⟫ : ℂ)) *
                  Complex.exp (2 * Real.pi * Complex.I * ((-⟪κ, y⟫ : ℝ) : ℂ))) * (𝓕 f) κ) := by ring
          _ = (TauCeti.heatKernel t y : ℂ) *
                (Complex.exp (2 * Real.pi * Complex.I * ((⟪κ, x⟫ - ⟪κ, y⟫ : ℝ) : ℂ)) *
                  (𝓕 f) κ) := by rw [hexp]
    _ = ∫ y : EuclideanSpace ℝ (Fin n),
          ∫ κ : EuclideanSpace ℝ (Fin n),
            (TauCeti.heatKernel t y : ℂ) *
              (𝐞 (⟪κ, x - y⟫) • 𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) κ) :=
        (integral_integral_swap hprod_int).symm
    _ = ∫ y : EuclideanSpace ℝ (Fin n), (TauCeti.heatKernel t y : ℂ) * f (x - y) := by
        congr 1 with y
        rw [integral_const_mul, ← hfinv y]

private lemma integrable_symbol_mul_fourier {n : ℕ} {α : ℝ} (hα : 0 < α)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    Integrable (fun κ : EuclideanSpace ℝ (Fin n) ↦
      -(TauCeti.PDE.fractionalLaplacianSymbol (α / 2) κ : ℂ) * 𝓕 f κ) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (α + (n : ℝ))
  obtain ⟨C₀, _, hC₀⟩ := (𝓕 f).decay 0 0
  obtain ⟨Cₖ, _, hCₖ⟩ := (𝓕 f).decay k 0
  let C : ℝ := (2 : ℝ) ^ k * (C₀ + Cₖ)
  have hdom : Integrable (fun κ : EuclideanSpace ℝ (Fin n) ↦
      (2 * Real.pi) ^ α * C * (1 + ‖κ‖) ^ (-((k : ℝ) - α))) := by
    have hint : Integrable (fun κ : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖κ‖) ^ (-((k : ℝ) - α))) :=
      integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; linarith)
    exact hint.const_mul ((2 * Real.pi) ^ α * C)
  have hmeas : AEStronglyMeasurable (fun κ : EuclideanSpace ℝ (Fin n) ↦
      -(TauCeti.PDE.fractionalLaplacianSymbol (α / 2) κ : ℂ) * 𝓕 f κ) volume := by
    have hcont : Continuous fun κ : EuclideanSpace ℝ (Fin n) ↦
        -(TauCeti.PDE.fractionalLaplacianSymbol (α / 2) κ : ℂ) * 𝓕 f κ :=
      (Complex.continuous_ofReal.comp
        (TauCeti.PDE.continuous_fractionalLaplacianSymbol (by positivity))).neg.mul (𝓕 f).continuous
    exact hcont.aestronglyMeasurable
  refine hdom.mono' hmeas (Eventually.of_forall fun κ ↦ ?_)
  have h2pi_nn : 0 ≤ 2 * Real.pi := by positivity
  have hsym_eq : TauCeti.PDE.fractionalLaplacianSymbol (α / 2) κ = (2 * Real.pi * ‖κ‖) ^ α := by
    rw [TauCeti.PDE.fractionalLaplacianSymbol_apply]
    congr 1
    ring
  have hdec0 := hC₀ κ
  have hdeck := hCₖ κ
  simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hdec0 hdeck
  have h1pow_le : (1 + ‖κ‖) ^ k ≤ (2 : ℝ) ^ k * (1 + ‖κ‖ ^ k) := by
    have hle : 1 + ‖κ‖ ≤ 2 * max 1 ‖κ‖ := by
      have := le_max_left (1 : ℝ) ‖κ‖
      have := le_max_right (1 : ℝ) ‖κ‖
      linarith
    calc (1 + ‖κ‖) ^ k ≤ (2 * max 1 ‖κ‖) ^ k := pow_le_pow_left₀ (by positivity) hle k
      _ = (2 : ℝ) ^ k * (max 1 ‖κ‖) ^ k := mul_pow _ _ _
      _ ≤ (2 : ℝ) ^ k * (1 + ‖κ‖ ^ k) := by
          gcongr
          rcases le_total (1 : ℝ) ‖κ‖ with h1 | h1
          · rw [max_eq_right h1]; linarith
          · rw [max_eq_left h1, one_pow]; linarith [pow_nonneg (norm_nonneg κ) k]
  have hpoly_bound : (1 + ‖κ‖) ^ k * ‖(𝓕 f) κ‖ ≤ C := by
    dsimp only [C]
    calc (1 + ‖κ‖) ^ k * ‖(𝓕 f) κ‖
        ≤ ((2 : ℝ) ^ k * (1 + ‖κ‖ ^ k)) * ‖(𝓕 f) κ‖ :=
          mul_le_mul_of_nonneg_right h1pow_le (norm_nonneg _)
      _ = (2 : ℝ) ^ k * (‖(𝓕 f) κ‖ + ‖κ‖ ^ k * ‖(𝓕 f) κ‖) := by ring
      _ ≤ (2 : ℝ) ^ k * (C₀ + Cₖ) := by gcongr
  rw [norm_mul, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg (TauCeti.PDE.fractionalLaplacianSymbol_nonneg _ _), hsym_eq,
    Real.mul_rpow h2pi_nn (norm_nonneg κ)]
  have hnorm_le : ‖κ‖ ^ α ≤ (1 + ‖κ‖) ^ α :=
    Real.rpow_le_rpow (norm_nonneg κ) (le_add_of_nonneg_left zero_le_one) hα.le
  have h1pos : 0 < 1 + ‖κ‖ := by positivity
  have hF_le : ‖𝓕 f κ‖ ≤ C * (1 + ‖κ‖) ^ (-(k : ℝ)) := by
    have hpos : 0 < (1 + ‖κ‖) ^ k := pow_pos h1pos k
    rw [Real.rpow_neg h1pos.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
    exact hpoly_bound
  calc (2 * Real.pi) ^ α * ‖κ‖ ^ α * ‖𝓕 f κ‖
      ≤ (2 * Real.pi) ^ α * (1 + ‖κ‖) ^ α * (C * (1 + ‖κ‖) ^ (-(k : ℝ))) := by gcongr
    _ = (2 * Real.pi) ^ α * C * ((1 + ‖κ‖) ^ α * (1 + ‖κ‖) ^ (-(k : ℝ))) := by ring
    _ = (2 * Real.pi) ^ α * C * (1 + ‖κ‖) ^ (-((k : ℝ) - α)) := by
        rw [← Real.rpow_add h1pos]
        congr 2
        ring

/-- **Bochner heat-semigroup representation (`\eqref{eq:semigroup}`)**: for `0 < α < 2` and any
Schwartz function `f` on `EuclideanSpace ℝ (Fin n)`,
`\mathcal{L}_\alpha f(x) = \frac{-1}{\Gamma(-\alpha/2)} \int_0^\infty (e^{t\Delta} f(x) - f(x))
t^{-1 - \alpha/2} dt`. -/
theorem fractionalLaplacian_eq_heatSemigroup {n : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (x : EuclideanSpace ℝ (Fin n)) :
    fractionalLaplacian α f x =
      (((-1 : ℝ) / Real.Gamma (-α / 2) : ℝ) : ℂ) *
        ∫ t in Ioi (0 : ℝ),
          (heatPropagator t f x - f x) * ((t ^ (-α / 2 - 1) : ℝ) : ℂ) := by
  have hr1 : -1 < -α / 2 := by linarith
  have hr0 : -α / 2 < 0 := by linarith
  have hG_ne : Real.Gamma (-α / 2) ≠ 0 := by
    have hrec := Real.Gamma_add_one (s := -α / 2) hr0.ne
    have hpos : 0 < Real.Gamma (-α / 2 + 1) := Real.Gamma_pos_of_pos (by linarith)
    intro h0
    rw [h0, mul_zero] at hrec
    linarith
  have hFf_int : Integrable (𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ)) :=
    (SchwartzMap.fourier_coe (f := f)) ▸ (𝓕 f).integrable
  have hFf_cont : Continuous (𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ)) :=
    (SchwartzMap.fourier_coe (f := f)) ▸ (𝓕 f).continuous
  have hdiff_eq : ∀ t : ℝ, 0 < t →
      heatPropagator t f x - f x =
        ∫ κ : EuclideanSpace ℝ (Fin n),
          𝐞 (⟪κ, x⟫) •
            ((Complex.exp (-(((2 * Real.pi * ‖κ‖) ^ 2 * t : ℝ) : ℂ)) - 1) *
              𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) κ) := by
    intro t _
    have h1 : heatPropagator t f x =
        ∫ κ : EuclideanSpace ℝ (Fin n),
          𝐞 (⟪κ, x⟫) •
            (Complex.exp (-(((2 * Real.pi * ‖κ‖) ^ 2 * t : ℝ) : ℂ)) *
              𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) κ) := by
      rw [heatPropagator, Real.fourierInv_eq, SchwartzMap.fourier_coe]
    have h2 : f x =
        ∫ κ : EuclideanSpace ℝ (Fin n),
          𝐞 (⟪κ, x⟫) • 𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) κ := by
      have hfinv : (𝓕⁻ (𝓕 f)) x = f x :=
        DFunLike.congr_fun (FourierTransform.fourierInv_fourier_eq f) x
      rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe] at hfinv
      rw [← hfinv, Real.fourierInv_eq]
    have hint1 : Integrable (fun κ : EuclideanSpace ℝ (Fin n) ↦
        𝐞 (⟪κ, x⟫) •
          (Complex.exp (-(((2 * Real.pi * ‖κ‖) ^ 2 * t : ℝ) : ℂ)) *
            𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) κ)) := by
      have hmeas1 : AEStronglyMeasurable (fun κ : EuclideanSpace ℝ (Fin n) ↦
          𝐞 (⟪κ, x⟫) •
            (Complex.exp (-(((2 * Real.pi * ‖κ‖) ^ 2 * t : ℝ) : ℂ)) *
              𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) κ)) volume := by
        have hcont : Continuous fun κ : EuclideanSpace ℝ (Fin n) ↦
            Complex.exp (2 * Real.pi * Complex.I * (⟪κ, x⟫ : ℂ)) *
              (Complex.exp (-(((2 * Real.pi * ‖κ‖) ^ 2 * t : ℝ) : ℂ)) *
                𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) κ) := by
          fun_prop
        refine hcont.aestronglyMeasurable.congr (Eventually.of_forall fun κ ↦ ?_)
        simp [fourierChar_smul_eq]
      refine hFf_int.norm.mono' hmeas1 (Eventually.of_forall fun κ ↦ ?_)
      rw [Circle.norm_smul, norm_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      have hle : Real.exp (-((2 * Real.pi * ‖κ‖) ^ 2 * t)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      calc Real.exp (-((2 * Real.pi * ‖κ‖) ^ 2 * t)) * ‖𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) κ‖
          ≤ 1 * ‖𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) κ‖ :=
            mul_le_mul_of_nonneg_right hle (norm_nonneg _)
        _ = ‖𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) κ‖ := one_mul _
    have hint2 : Integrable (fun κ : EuclideanSpace ℝ (Fin n) ↦
        𝐞 (⟪κ, x⟫) • 𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) κ) := by
      have hmeas2 : AEStronglyMeasurable (fun κ : EuclideanSpace ℝ (Fin n) ↦
          𝐞 (⟪κ, x⟫) • 𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) κ) volume := by
        have hcont : Continuous fun κ : EuclideanSpace ℝ (Fin n) ↦
            Complex.exp (2 * Real.pi * Complex.I * (⟪κ, x⟫ : ℂ)) *
              𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) κ := by
          fun_prop
        refine hcont.aestronglyMeasurable.congr (Eventually.of_forall fun κ ↦ ?_)
        simp [fourierChar_smul_eq]
      refine hFf_int.norm.mono' hmeas2 (Eventually.of_forall fun κ ↦ ?_)
      simp [Circle.norm_smul]
    rw [h1, h2, ← integral_sub hint1 hint2]
    congr 1 with κ
    simp only [fourierChar_smul_eq]
    ring
  have hmeas : AEStronglyMeasurable
      (Function.uncurry fun (t : ℝ) (κ : EuclideanSpace ℝ (Fin n)) ↦
        (𝐞 (⟪κ, x⟫) •
          ((Complex.exp (-(((2 * Real.pi * ‖κ‖) ^ 2 * t : ℝ) : ℂ)) - 1) *
            𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) κ)) *
          ((t ^ (-α / 2 - 1) : ℝ) : ℂ))
      ((volume.restrict (Ioi 0)).prod volume) := by
    have hm1 : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        Complex.exp (2 * Real.pi * Complex.I * (⟪p.2, x⟫ : ℂ)) := by fun_prop
    have hm2 : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        Complex.exp (-(((2 * Real.pi * ‖p.2‖) ^ 2 * p.1 : ℝ) : ℂ)) - 1 := by fun_prop
    have hm3 : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) p.2 := hFf_cont.measurable.comp measurable_snd
    have hm4 : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        ((p.1 ^ (-α / 2 - 1) : ℝ) : ℂ) := by fun_prop
    refine ((hm1.mul (hm2.mul hm3)).mul hm4).aestronglyMeasurable.congr
      (Eventually.of_forall fun p ↦ ?_)
    simp [Function.uncurry, fourierChar_smul_eq]
  have hprod : Integrable
      (Function.uncurry fun (t : ℝ) (κ : EuclideanSpace ℝ (Fin n)) ↦
        (𝐞 (⟪κ, x⟫) •
          ((Complex.exp (-(((2 * Real.pi * ‖κ‖) ^ 2 * t : ℝ) : ℂ)) - 1) *
            𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) κ)) *
          ((t ^ (-α / 2 - 1) : ℝ) : ℂ))
      ((volume.restrict (Ioi 0)).prod volume) := by
    rw [integrable_prod_iff' hmeas]
    refine ⟨Eventually.of_forall fun κ ↦ ?_, ?_⟩
    · by_cases hκ : κ = 0
      · subst hκ
        refine (integrable_zero _ _ _).congr (Eventually.of_forall fun t ↦ ?_)
        simp
      · have hlam : 0 < (2 * Real.pi * ‖κ‖) ^ 2 :=
          sq_pos_of_pos (mul_pos (by positivity) (norm_pos_iff.mpr hκ))
        have hdom_t := (integrableOn_one_sub_exp_neg_mul_rpow_Ioi hr1 hr0 hlam).const_mul
          ‖𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) κ‖
        have hmeas_κ : AEStronglyMeasurable (fun t : ℝ ↦
            (𝐞 (⟪κ, x⟫) •
              ((Complex.exp (-(((2 * Real.pi * ‖κ‖) ^ 2 * t : ℝ) : ℂ)) - 1) *
                𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) κ)) *
              ((t ^ (-α / 2 - 1) : ℝ) : ℂ)) (volume.restrict (Ioi 0)) := by
          have hm : Measurable fun t : ℝ ↦
              (Complex.exp (2 * Real.pi * Complex.I * (⟪κ, x⟫ : ℂ)) *
                ((Complex.exp (-(((2 * Real.pi * ‖κ‖) ^ 2 * t : ℝ) : ℂ)) - 1) *
                  𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) κ)) *
                ((t ^ (-α / 2 - 1) : ℝ) : ℂ) := by
            fun_prop
          refine hm.aestronglyMeasurable.congr (Eventually.of_forall fun t ↦ ?_)
          simp [fourierChar_smul_eq]
        refine hdom_t.mono' hmeas_κ ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        have hexp_le : Real.exp (-((2 * Real.pi * ‖κ‖) ^ 2 * t)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
        simp only [Function.uncurry_apply_pair, norm_mul, Circle.norm_smul,
          ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _),
          abs_of_nonpos (sub_nonpos.mpr hexp_le)]
        ring_nf
        exact le_rfl
    · have hint_sym := integrable_symbol_mul_fourier hα0 f
      have hmeas_outer : AEStronglyMeasurable (fun κ : EuclideanSpace ℝ (Fin n) ↦
          ∫ t in Ioi (0 : ℝ),
            ‖Function.uncurry (fun (t : ℝ) (κ : EuclideanSpace ℝ (Fin n)) ↦
              (𝐞 (⟪κ, x⟫) •
                ((Complex.exp (-(((2 * Real.pi * ‖κ‖) ^ 2 * t : ℝ) : ℂ)) - 1) *
                  𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) κ)) *
                ((t ^ (-α / 2 - 1) : ℝ) : ℂ)) (t, κ)‖) volume := by
        simpa [Function.uncurry, Function.swap] using
          (AEStronglyMeasurable.prod_swap hmeas.norm).integral_prod_right'
      refine (hint_sym.norm.const_mul (-Real.Gamma (-α / 2))).mono' hmeas_outer
        (Eventually.of_forall fun κ ↦ ?_)
      by_cases hκ : κ = 0
      · subst hκ
        simp [integral_zero, Real.zero_rpow (by positivity : (2 * (α / 2)) ≠ 0)]
      · have hlam : 0 < (2 * Real.pi * ‖κ‖) ^ 2 :=
          sq_pos_of_pos (mul_pos (by positivity) (norm_pos_iff.mpr hκ))
        have hcs := integral_exp_neg_mul_sub_one_mul_rpow_Ioi hr1 hr0 hlam
        have hrew_int : (∫ t in Ioi (0 : ℝ),
              ‖Function.uncurry (fun (t : ℝ) (κ : EuclideanSpace ℝ (Fin n)) ↦
                (𝐞 (⟪κ, x⟫) •
                  ((Complex.exp (-(((2 * Real.pi * ‖κ‖) ^ 2 * t : ℝ) : ℂ)) - 1) *
                    𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) κ)) *
                  ((t ^ (-α / 2 - 1) : ℝ) : ℂ)) (t, κ)‖) =
            ‖𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) κ‖ *
              (-(∫ t in Ioi (0 : ℝ),
                (Real.exp (-((2 * Real.pi * ‖κ‖) ^ 2 * t)) - 1) * t ^ (-α / 2 - 1))) := by
          rw [← integral_neg, ← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
          have hexp_le : Real.exp (-((2 * Real.pi * ‖κ‖) ^ 2 * t)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
          simp only [Function.uncurry_apply_pair, norm_mul, Circle.norm_smul,
            ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub,
            Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _),
            abs_of_nonpos (sub_nonpos.mpr hexp_le)]
          ring
        rw [hrew_int, hcs]
        have hsym_eq : TauCeti.PDE.fractionalLaplacianSymbol (α / 2) κ =
            ((2 * Real.pi * ‖κ‖) ^ 2) ^ (α / 2) := by
          rw [TauCeti.PDE.fractionalLaplacianSymbol_apply,
            ← Real.rpow_natCast (2 * Real.pi * ‖κ‖) 2, ← Real.rpow_mul (by positivity)]
          congr 1
        have hexp_eq : -(-α / 2) = α / 2 := by ring
        have hG_neg : Real.Gamma (-α / 2) < 0 := by
          have h1 : 0 < Real.Gamma (-α / 2 + 1) := Real.Gamma_pos_of_pos (by linarith)
          rw [Real.Gamma_add_one hr0.ne] at h1
          nlinarith
        rw [hexp_eq, hsym_eq]
        simp only [norm_mul, norm_neg, Complex.norm_real, abs_norm, Real.norm_eq_abs,
          SchwartzMap.fourier_coe]
        rw [abs_of_neg hG_neg]
        exact le_of_eq (by ring)
  have houter : (∫ t in Ioi (0 : ℝ),
        (heatPropagator t f x - f x) * ((t ^ (-α / 2 - 1) : ℝ) : ℂ)) =
      ∫ t in Ioi (0 : ℝ), ∫ κ : EuclideanSpace ℝ (Fin n),
        (𝐞 (⟪κ, x⟫) •
          ((Complex.exp (-(((2 * Real.pi * ‖κ‖) ^ 2 * t : ℝ) : ℂ)) - 1) *
            𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) κ)) *
          ((t ^ (-α / 2 - 1) : ℝ) : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [hdiff_eq t ht, ← integral_mul_const]
  rw [houter, integral_integral_swap hprod, fractionalLaplacian_def, Real.fourierInv_eq,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun κ ↦ ?_)
  dsimp only
  by_cases hκ : κ = 0
  · subst hκ
    have hzero : (∫ t in Ioi (0 : ℝ),
        (𝐞 (⟪(0 : EuclideanSpace ℝ (Fin n)), x⟫) •
          ((Complex.exp (-(((2 * Real.pi * ‖(0 : EuclideanSpace ℝ (Fin n))‖) ^ 2 *
            t : ℝ) : ℂ)) - 1) *
            𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) 0)) *
          ((t ^ (-α / 2 - 1) : ℝ) : ℂ)) = 0 := by
      simp [integral_zero]
    rw [hzero, mul_zero, TauCeti.PDE.fractionalLaplacianSymbol_zero (by positivity)]
    simp
  · have hlam : 0 < (2 * Real.pi * ‖κ‖) ^ 2 :=
      sq_pos_of_pos (mul_pos (by positivity) (norm_pos_iff.mpr hκ))
    have hcs := integral_exp_neg_mul_sub_one_mul_rpow_Ioi hr1 hr0 hlam
    have hint_real : IntegrableOn
        (fun t : ℝ ↦ (Real.exp (-((2 * Real.pi * ‖κ‖) ^ 2 * t)) - 1) * t ^ (-α / 2 - 1))
        (Ioi 0) := by
      refine (integrableOn_one_sub_exp_neg_mul_rpow_Ioi hr1 hr0 hlam).neg.congr_fun
        (fun t _ ↦ ?_) measurableSet_Ioi
      simp only [Pi.neg_apply]
      ring
    have hinner : (∫ t in Ioi (0 : ℝ),
          (𝐞 (⟪κ, x⟫) •
            ((Complex.exp (-(((2 * Real.pi * ‖κ‖) ^ 2 * t : ℝ) : ℂ)) - 1) *
              𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) κ)) *
            ((t ^ (-α / 2 - 1) : ℝ) : ℂ)) =
        (𝐞 (⟪κ, x⟫) • 𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) κ) *
          ((∫ t in Ioi (0 : ℝ),
            (Real.exp (-((2 * Real.pi * ‖κ‖) ^ 2 * t)) - 1) * t ^ (-α / 2 - 1) : ℝ) : ℂ) := by
      have hfactor : (fun t : ℝ ↦
            (𝐞 (⟪κ, x⟫) •
              ((Complex.exp (-(((2 * Real.pi * ‖κ‖) ^ 2 * t : ℝ) : ℂ)) - 1) *
                𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) κ)) *
              ((t ^ (-α / 2 - 1) : ℝ) : ℂ)) =
          fun t : ℝ ↦
            (𝐞 (⟪κ, x⟫) • 𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) κ) *
              (((Real.exp (-((2 * Real.pi * ‖κ‖) ^ 2 * t)) - 1) * t ^ (-α / 2 - 1) : ℝ) : ℂ) := by
        ext t
        simp only [fourierChar_smul_eq, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_exp,
          Complex.ofReal_neg, Complex.ofReal_one]
        ring
      have hcast_int : (∫ t in Ioi (0 : ℝ),
            (((Real.exp (-((2 * Real.pi * ‖κ‖) ^ 2 * t)) - 1) * t ^ (-α / 2 - 1) : ℝ) : ℂ)) =
          ((∫ t in Ioi (0 : ℝ),
            (Real.exp (-((2 * Real.pi * ‖κ‖) ^ 2 * t)) - 1) * t ^ (-α / 2 - 1) : ℝ) : ℂ) :=
        Complex.ofRealCLM.integral_comp_comm hint_real
      rw [hfactor, integral_const_mul, hcast_int]
    rw [hinner, hcs]
    have hsym_eq : TauCeti.PDE.fractionalLaplacianSymbol (α / 2) κ =
        ((2 * Real.pi * ‖κ‖) ^ 2) ^ (α / 2) := by
      rw [TauCeti.PDE.fractionalLaplacianSymbol_apply,
        ← Real.rpow_natCast (2 * Real.pi * ‖κ‖) 2, ← Real.rpow_mul (by positivity)]
      congr 1
    have hexp_eq : -(-α / 2) = α / 2 := by ring
    rw [hexp_eq, hsym_eq, ← SchwartzMap.fourier_coe]
    simp only [fourierChar_smul_eq, Complex.ofReal_mul]
    have hcancel : (((-1 : ℝ) / Real.Gamma (-α / 2) : ℝ) : ℂ) *
        ((((2 * Real.pi * ‖κ‖) ^ 2) ^ (α / 2) : ℝ) : ℂ) * (Real.Gamma (-α / 2) : ℂ) =
        -((((2 * Real.pi * ‖κ‖) ^ 2) ^ (α / 2) : ℝ) : ℂ) := by
      have hGc : (Real.Gamma (-α / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hG_ne
      have hGc2 : (Real.Gamma (-(α / 2)) : ℂ) ≠ 0 := by convert hGc using 2; ring_nf
      rw [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one]
      field_simp [hGc, hGc2, hG_ne]
    symm
    rw [SchwartzMap.fourier_coe]
    calc (((-1 : ℝ) / Real.Gamma (-α / 2) : ℝ) : ℂ) *
          (Complex.exp (2 * Real.pi * Complex.I * (⟪κ, x⟫ : ℂ)) *
              𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) κ *
            (((((2 * Real.pi * ‖κ‖) ^ 2) ^ (α / 2) : ℝ) : ℂ) * (Real.Gamma (-α / 2) : ℂ)))
        = (((-1 : ℝ) / Real.Gamma (-α / 2) : ℝ) : ℂ) *
            ((((2 * Real.pi * ‖κ‖) ^ 2) ^ (α / 2) : ℝ) : ℂ) * (Real.Gamma (-α / 2) : ℂ) *
            (Complex.exp (2 * Real.pi * Complex.I * (⟪κ, x⟫ : ℂ)) *
              𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) κ) := by ring
      _ = Complex.exp (2 * Real.pi * Complex.I * (⟪κ, x⟫ : ℂ)) *
            (-((((2 * Real.pi * ‖κ‖) ^ 2) ^ (α / 2) : ℝ) : ℂ) *
              𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) κ) := by rw [hcancel]; ring

end HeatSemigroup

end Papers.arxiv_2305_04251
