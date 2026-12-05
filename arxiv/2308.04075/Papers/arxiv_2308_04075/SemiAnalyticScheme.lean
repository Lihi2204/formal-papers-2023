module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Johan Ulander, "Boundary-preserving Lamperti-splitting schemes for some stochastic differential
equations", arXiv:2308.04075 (v2), https://arxiv.org/abs/2308.04075. Original paper copyright
(c) 2023 Johan Ulander, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2308_04075.ExactSolution
public import Papers.arxiv_2308_04075.ODEIntegrators
public import Papers.arxiv_2308_04075.StochasticBounds

/-!
# Semi-Analytic Boundary-Preserving Lamperti-Splitting Integrator

This module covers the semi-analytic integrator and Appendix A of Johan Ulander,
*Boundary-preserving Lamperti-splitting schemes for some
stochastic differential equations* (`arXiv:2308.04075v2`): the semi-analytic Lie–Trotter
Lamperti-splitting scheme, boundary preservation in $(l, r)$, the $L^p(\Omega)$ double stochastic
integral bound for $H'(\Phi(X))$, order-$1$ strong $L^p(\Omega)$ convergence, and
order-$(1-\varepsilon)$ almost-sure convergence.

## Main declarations

* `Papers.arxiv_2308_04075.lampertiODEFlow`, `semiAnalyticY`, `semiAnalyticLocalODE`,
  `semiAnalyticX`, `semiAnalyticY_zero`, `semiAnalyticY_succ`,
  `semiAnalyticY_step_intervalIntegral`, `semiAnalyticY_step_integral`,
  `semiAnalyticY_sum_integral`, `semiAnalyticY_sum_integral_ae`,
  `aemeasurable_semiAnalyticY`, `aemeasurable_semiAnalyticX`.
* `Papers.arxiv_2308_04075.semiAnalyticX_mem_Ioo`, `ae_semiAnalyticX_mem_Ioo`.
* `Papers.arxiv_2308_04075.integrable_abs_doubleInt_deriv_lampertiH`,
  `integral_abs_doubleInt_deriv_lampertiH_le`.
* `Papers.arxiv_2308_04075.semiAnalyticErrorConst`,
  `integrable_semiAnalyticScheme_error_rpow`, `semiAnalyticScheme_lp_error_le`,
  `semiAnalyticScheme_lp_error_exactSolution_le`, `semiAnalyticScheme_ae_conv`,
  `semiAnalyticScheme_ae_conv_exactSolution`.

## Source correspondence

* `\label{eq:ODE-LampMain}`, `\label{eq:LampSplitDisc}`: `lampertiODEFlow`,
  `semiAnalyticY`, `semiAnalyticLocalODE`, `semiAnalyticX`, `hasDerivAt_semiAnalyticLocalODE`,
  `semiAnalyticY_succ`.
* `\label{eq:LampSplitInt}`, `\label{eq:expressYLS}`: `semiAnalyticY_step_intervalIntegral`,
  `semiAnalyticY_step_integral`, `semiAnalyticY_sum_integral`, `semiAnalyticY_sum_integral_ae`.
* `\label{propo:BP-scheme}`: `semiAnalyticX_mem_Ioo`, `ae_semiAnalyticX_mem_Ioo`.
* `\label{theo:main_v2}`: `semiAnalyticErrorConst`, `integrable_semiAnalyticScheme_error_rpow`,
  `semiAnalyticScheme_lp_error_le`, `semiAnalyticScheme_lp_error_exactSolution_le`.
* `\label{cor:as_conv}`: `semiAnalyticScheme_ae_conv`, `semiAnalyticScheme_ae_conv_exactSolution`.
* `\label{lem:aux}`: `integrable_abs_doubleInt_deriv_lampertiH`,
  `integral_abs_doubleInt_deriv_lampertiH_le`.

## Formalization Notes

In Appendix A and Section 3.2 (line 414), $L_H$ is printed to the
first power rather than $L_H^p$; here `integral_abs_doubleInt_deriv_lampertiH_le` and
`semiAnalyticErrorConst` use $L_H^p$. In `\label{eq:Hito1}`, the drift integrand is written as
$H(Y_r) H'(Y_r)$ rather than $(H(Y_r) + \mu) H'(Y_r) = \tilde{H}(Y_r) H'(Y_r)$; since
$|\tilde{H}| \le L_H \le L_H + |\mu|$, the upper bound in the proof holds unchanged.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2308_04075

section PrivateHelpers

private lemma integrableOn_Ioc_of_continuous {u v : ℝ≥0} {φ : ℝ≥0 → ℝ} (hφ : Continuous φ) :
    IntegrableOn φ (Ioc u v) nnvolume :=
  (hφ.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

private lemma map_coe_nnvolume_restrict_Ioc_local (u v : ℝ≥0) :
    (nnvolume.restrict (Ioc u v)).map ((↑) : ℝ≥0 → ℝ) = volume.restrict (Ioc (u : ℝ) (v : ℝ)) := by
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (u : ℝ) (v : ℝ) = Ioc u v := by ext s; simp
  rw [← hpre, ← Measure.restrict_map NNReal.continuous_coe.measurable measurableSet_Ioc,
    map_coe_nnvolume, Measure.restrict_restrict_of_subset]
  exact fun _ hx ↦ u.coe_nonneg.trans hx.1.le

private lemma integral_Ioc_nnvolume_sub_eq_intervalIntegral {u v : ℝ≥0} (huv : u ≤ v) (φ : ℝ → ℝ) :
    ∫ s in Ioc u v, φ ((s : ℝ) - (u : ℝ)) ∂nnvolume = ∫ τ in (0 : ℝ)..((v : ℝ) - (u : ℝ)), φ τ := by
  have hmap := NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map
    (μ := nnvolume.restrict (Ioc u v)) (g := fun x : ℝ ↦ φ (x - (u : ℝ)))
  rw [map_coe_nnvolume_restrict_Ioc_local] at hmap
  rw [← hmap, ← intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr huv),
    intervalIntegral.integral_comp_sub_right φ (u : ℝ), sub_self]

private lemma integral_Ioc_nnvolume_const {u v : ℝ≥0} (huv : u ≤ v) (c : ℝ) :
    ∫ _ in Ioc u v, c ∂nnvolume = ((v : ℝ) - (u : ℝ)) * c := by
  simpa [intervalIntegral.integral_const, smul_eq_mul] using
    integral_Ioc_nnvolume_sub_eq_intervalIntegral huv (fun _ ↦ c)

private lemma rpow_add_le_two_rpow_mul {u v p : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hp : 0 ≤ p) :
    (u + v) ^ p ≤ (2 : ℝ) ^ p * (u ^ p + v ^ p) := by
  have hmax_nn : 0 ≤ max u v := hu.trans (le_max_left u v)
  have hsum : u + v ≤ 2 * max u v := by linarith [le_max_left u v, le_max_right u v]
  have hmax_rpow : (max u v) ^ p ≤ u ^ p + v ^ p := by
    rcases le_total u v with h | h
    · rw [max_eq_right h]; exact le_add_of_nonneg_left (Real.rpow_nonneg hu p)
    · rw [max_eq_left h]; exact le_add_of_nonneg_right (Real.rpow_nonneg hv p)
  exact (Real.rpow_le_rpow (add_nonneg hu hv) hsum hp).trans
    ((Real.mul_rpow zero_le_two hmax_nn).trans_le
      (mul_le_mul_of_nonneg_left hmax_rpow (Real.rpow_nonneg zero_le_two p)))

private lemma sup'_range_abs_nonneg (M : ℕ) (g : ℕ → ℝ) :
    0 ≤ (Finset.range (M + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩ (fun j ↦ |g j|) :=
  (abs_nonneg (g 0)).trans (Finset.le_sup' (fun j ↦ |g j|) (Finset.mem_range.mpr (Nat.succ_pos M)))

private lemma mul_gridStep_eq_T {T : ℝ≥0} {M : ℕ} (hM : 0 < M) :
    (M : ℝ) * (gridStep T M : ℝ) = (T : ℝ) := by
  simpa [gridTime_def] using congrArg ((↑) : ℝ≥0 → ℝ) (gridTime_eq_T (T := T) hM)

private lemma natCast_mul_gridStep_le_T {T : ℝ≥0} {M m : ℕ} (hm : m ≤ M) :
    (m : ℝ) * (gridStep T M : ℝ) ≤ (T : ℝ) := by
  simpa [gridTime_def] using NNReal.coe_le_coe.mpr (gridTime_le_T (T := T) hm)

private lemma integral_Ioc_four_split {u v : ℝ≥0} {g fA fB fC fD : ℝ≥0 → ℝ}
    (hiA : IntegrableOn fA (Ioc u v) nnvolume) (hiB : IntegrableOn fB (Ioc u v) nnvolume)
    (hiC : IntegrableOn fC (Ioc u v) nnvolume) (hiD : IntegrableOn fD (Ioc u v) nnvolume)
    (h : ∀ s ∈ Ioc u v, g s = ((fA s + fB s) - fC s) - fD s) :
    ∫ s in Ioc u v, g s ∂nnvolume =
      (∫ s in Ioc u v, fA s ∂nnvolume) + (∫ s in Ioc u v, fB s ∂nnvolume) -
        (∫ s in Ioc u v, fC s ∂nnvolume) - (∫ s in Ioc u v, fD s ∂nnvolume) := by
  have hiAB : IntegrableOn (fun s ↦ fA s + fB s) (Ioc u v) nnvolume := hiA.add hiB
  have hiABC : IntegrableOn (fun s ↦ (fA s + fB s) - fC s) (Ioc u v) nnvolume := hiAB.sub hiC
  rw [setIntegral_congr_fun measurableSet_Ioc h, integral_sub hiABC hiD, integral_sub hiAB hiC,
    integral_add hiA hiB]

private lemma double_integral_Ioc_bdd_of_continuous {D : ℝ≥0 → ℝ} (hD_cont : Continuous D)
    {C : ℝ} (hD_bdd : ∀ τ, |D τ| ≤ C) :
    ∃ primD : ℝ≥0 → ℝ, Continuous primD ∧
      (∀ u s : ℝ≥0, u ≤ s → ∫ τ in Ioc u s, D τ ∂nnvolume = primD s - primD u) ∧
      ∀ {u v : ℝ≥0}, u ≤ v →
        |∫ s in Ioc u v, (primD s - primD u) ∂nnvolume| ≤ C * ((v : ℝ) - (u : ℝ)) ^ 2 := by
  have hC_nn : 0 ≤ C := (abs_nonneg (D 0)).trans (hD_bdd 0)
  let primD : ℝ≥0 → ℝ := fun s ↦ ∫ x in (0 : ℝ)..(s : ℝ), D x.toNNReal
  have hc_primD : Continuous primD :=
    (intervalIntegral.continuous_primitive
      (fun a b ↦ (hD_cont.comp continuous_real_toNNReal).intervalIntegrable a b) 0).comp
      NNReal.continuous_coe
  have hzero : ∀ t : ℝ≥0, ∫ τ in Ioc 0 t, D τ ∂nnvolume = primD t := fun t ↦ by
    simpa only [NNReal.coe_zero, sub_zero, Real.toNNReal_coe] using
      integral_Ioc_nnvolume_sub_eq_intervalIntegral (zero_le : 0 ≤ t) (fun x ↦ D x.toNNReal)
  have hsub_eq : ∀ u s : ℝ≥0, u ≤ s → ∫ τ in Ioc u s, D τ ∂nnvolume = primD s - primD u := by
    intro u s hus
    have hunion : ∫ τ in Ioc 0 s, D τ ∂nnvolume =
        (∫ τ in Ioc 0 u, D τ ∂nnvolume) + ∫ τ in Ioc u s, D τ ∂nnvolume := by
      rw [← Ioc_union_Ioc_eq_Ioc zero_le hus]
      exact setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (integrableOn_Ioc_of_continuous hD_cont) (integrableOn_Ioc_of_continuous hD_cont)
    rw [hzero s, hzero u] at hunion; linarith
  refine ⟨primD, hc_primD, hsub_eq, fun {u v} huv ↦ ?_⟩
  let dt : ℝ := (v : ℝ) - (u : ℝ)
  have hpt : ∀ s ∈ Ioc u v, |primD s - primD u| ≤ C * dt := fun s hs ↦ by
    rw [← hsub_eq u s hs.1.le]
    have hs_sub : (s : ℝ) - (u : ℝ) ≤ dt := sub_le_sub_right (NNReal.coe_le_coe.mpr hs.2) _
    have h1 : |∫ τ in Ioc u s, D τ ∂nnvolume| ≤ ∫ τ in Ioc u s, |D τ| ∂nnvolume := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm D
    have h2 := (setIntegral_mono_on (integrableOn_Ioc_of_continuous hD_cont.abs)
      (integrableOn_Ioc_of_continuous continuous_const) measurableSet_Ioc
      fun τ _ ↦ hD_bdd τ).trans_eq (integral_Ioc_nnvolume_const hs.1.le C)
    nlinarith
  have hnorm : |∫ s in Ioc u v, (primD s - primD u) ∂nnvolume| ≤
      ∫ s in Ioc u v, |primD s - primD u| ∂nnvolume := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm fun s ↦ primD s - primD u
  exact hnorm.trans ((setIntegral_mono_on
    (integrableOn_Ioc_of_continuous (hc_primD.sub continuous_const).abs)
    (integrableOn_Ioc_of_continuous continuous_const) measurableSet_Ioc hpt).trans_eq
    (by rw [integral_Ioc_nnvolume_const huv]; ring))

end PrivateHelpers

/-! ### 1. Semi-Analytic Lamperti-Splitting Scheme and Boundary Preservation -/

section SchemeFlow

/-- Total autonomous ODE flow map $t \mapsto y(t)$ for $\mathrm{d}y/\mathrm{d}t = H(y)$,
$y(0) = y_0$, coinciding with `ODE.globalSolution` whenever
$H = \mathrm{lampertiH}\;l\;r\;f\;g\;w_0\;\mu$ is globally Lipschitz. -/
def lampertiODEFlow (l r : ℝ) (f g : ℝ → ℝ) (w₀ μ y₀ t : ℝ) : ℝ :=
  @dite ℝ (∃ L : ℝ≥0, LipschitzWith L (lampertiH l r f g w₀ μ)) (Classical.propDecidable _)
    (fun h ↦ ODE.globalSolution (lampertiH l r f g w₀ μ) h.choose_spec y₀ t) (fun _ ↦ y₀)

@[simp]
theorem lampertiODEFlow_zero (l r : ℝ) (f g : ℝ → ℝ) (w₀ μ y₀ : ℝ) :
    lampertiODEFlow l r f g w₀ μ y₀ 0 = y₀ := by
  classical dsimp only [lampertiODEFlow]; split_ifs with h; · exact ODE.globalSolution_zero _ _ y₀
  · rfl

/-- Under `IsLampertiCoeffs l r f g` and $w_0 \in (l, r)$, `lampertiODEFlow` equals
`ODE.globalSolution` for `lampertiH l r f g w₀ μ`. -/
theorem lampertiODEFlow_eq_globalSolution {l r : ℝ} {f g : ℝ → ℝ} (hfg : IsLampertiCoeffs l r f g)
    {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) (μ y₀ t : ℝ) :
    lampertiODEFlow l r f g w₀ μ y₀ t =
      ODE.globalSolution (lampertiH l r f g w₀ μ) (lipschitzWith_lampertiH hfg hw₀ μ) y₀ t := by
  have hex : ∃ L : ℝ≥0, LipschitzWith L (lampertiH l r f g w₀ μ) :=
    ⟨_, lipschitzWith_lampertiH hfg hw₀ μ⟩
  dsimp only [lampertiODEFlow]; rw [dite_eq_left hex]
  exact congrFun (ODE.globalSolution_congr _ hex.choose_spec _ y₀) t

end SchemeFlow

section SchemeAndBoundary

variable {Ω : Type*}

/-- Transformed-space approximation $Y_m^{\mathrm{LS}}(\omega)$ of the semi-analytic
Lamperti-splitting scheme on the uniform grid $t_m = m \Delta t$. -/
def semiAnalyticY (l r : ℝ) (f g : ℝ → ℝ) (w₀ μ x₀ : ℝ)
    (T : ℝ≥0) (M : ℕ) (B : ℝ≥0 → Ω → ℝ) : ℕ → Ω → ℝ
  | 0, _ => lampertiTransform g w₀ x₀
  | m + 1, ω =>
      lampertiODEFlow l r f g w₀ μ (semiAnalyticY l r f g w₀ μ x₀ T M B m ω) (gridStep T M : ℝ) +
        μ * (gridStep T M : ℝ) + (B (gridTime T M (m + 1)) ω - B (gridTime T M m) ω)

@[simp]
theorem semiAnalyticY_zero (l r : ℝ) (f g : ℝ → ℝ) (w₀ μ x₀ : ℝ) (T : ℝ≥0) (M : ℕ)
    (B : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    semiAnalyticY l r f g w₀ μ x₀ T M B 0 ω = lampertiTransform g w₀ x₀ := rfl

/-- One-step recursion of `semiAnalyticY` via `ODE.globalSolution`. -/
theorem semiAnalyticY_succ {l r : ℝ} {f g : ℝ → ℝ} (hfg : IsLampertiCoeffs l r f g)
    {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) (μ x₀ : ℝ) (T : ℝ≥0) (M : ℕ) (B : ℝ≥0 → Ω → ℝ) (m : ℕ) (ω : Ω) :
    semiAnalyticY l r f g w₀ μ x₀ T M B (m + 1) ω =
      ODE.globalSolution (lampertiH l r f g w₀ μ) (lipschitzWith_lampertiH hfg hw₀ μ)
        (semiAnalyticY l r f g w₀ μ x₀ T M B m ω) (gridStep T M : ℝ) +
      μ * (gridStep T M : ℝ) + (B (gridTime T M (m + 1)) ω - B (gridTime T M m) ω) := by
  change lampertiODEFlow l r f g w₀ μ _ _ + _ + _ = _
  rw [lampertiODEFlow_eq_globalSolution hfg hw₀]

/-- Local nonlinear ODE trajectory $y_m(t)$ solving $\mathrm{d}y_m/\mathrm{d}t = H(y_m)$,
$y_m(t_m) = Y_m^{\mathrm{LS}}$. -/
def semiAnalyticLocalODE (l r : ℝ) (f g : ℝ → ℝ) (w₀ μ x₀ : ℝ) (T : ℝ≥0) (M : ℕ)
    (B : ℝ≥0 → Ω → ℝ) (m : ℕ) (ω : Ω) (t : ℝ) : ℝ :=
  lampertiODEFlow l r f g w₀ μ (semiAnalyticY l r f g w₀ μ x₀ T M B m ω) (t - (gridTime T M m : ℝ))

@[simp]
theorem semiAnalyticLocalODE_gridTime (l r : ℝ) (f g : ℝ → ℝ) (w₀ μ x₀ : ℝ) (T : ℝ≥0) (M : ℕ)
    (B : ℝ≥0 → Ω → ℝ) (m : ℕ) (ω : Ω) :
    semiAnalyticLocalODE l r f g w₀ μ x₀ T M B m ω (gridTime T M m) =
      semiAnalyticY l r f g w₀ μ x₀ T M B m ω := by
  dsimp only [semiAnalyticLocalODE]; rw [sub_self, lampertiODEFlow_zero]

/-- Expression of `semiAnalyticLocalODE` via `ODE.globalSolution` under `IsLampertiCoeffs`. -/
theorem semiAnalyticLocalODE_eq_globalSolution {l r : ℝ} {f g : ℝ → ℝ}
    (hfg : IsLampertiCoeffs l r f g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) (μ x₀ : ℝ) (T : ℝ≥0) (M : ℕ)
    (B : ℝ≥0 → Ω → ℝ) (m : ℕ) (ω : Ω) (t : ℝ) :
    semiAnalyticLocalODE l r f g w₀ μ x₀ T M B m ω t =
      ODE.globalSolution (lampertiH l r f g w₀ μ) (lipschitzWith_lampertiH hfg hw₀ μ)
        (semiAnalyticY l r f g w₀ μ x₀ T M B m ω) (t - (gridTime T M m : ℝ)) :=
  lampertiODEFlow_eq_globalSolution hfg hw₀ μ _ _

/-- Differential equation $\mathrm{d}y_m(t)/\mathrm{d}t = H(y_m(t))$. -/
theorem hasDerivAt_semiAnalyticLocalODE {l r : ℝ} {f g : ℝ → ℝ} (hfg : IsLampertiCoeffs l r f g)
    {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) (μ x₀ : ℝ) (T : ℝ≥0) (M : ℕ) (B : ℝ≥0 → Ω → ℝ) (m : ℕ)
    (ω : Ω) (t : ℝ) :
    HasDerivAt (semiAnalyticLocalODE l r f g w₀ μ x₀ T M B m ω)
      (lampertiH l r f g w₀ μ (semiAnalyticLocalODE l r f g w₀ μ x₀ T M B m ω t)) t := by
  have heq := funext (semiAnalyticLocalODE_eq_globalSolution hfg hw₀ μ x₀ T M B m ω)
  have hd := (ODE.hasDerivAt_globalSolution (lampertiH l r f g w₀ μ)
    (lipschitzWith_lampertiH hfg hw₀ μ) (semiAnalyticY l r f g w₀ μ x₀ T M B m ω)
    (t - (gridTime T M m : ℝ))).comp t ((hasDerivAt_id t).sub_const (gridTime T M m : ℝ))
  rw [semiAnalyticLocalODE_eq_globalSolution hfg hw₀, heq]; exact hd.congr_deriv (mul_one _)

/-- Original-space approximation $X_m^{\mathrm{LS}}(\omega) =
\Phi^{-1}(Y_m^{\mathrm{LS}}(\omega))$. -/
def semiAnalyticX (l r : ℝ) (f g : ℝ → ℝ) (w₀ μ x₀ : ℝ) (T : ℝ≥0) (M : ℕ)
    (B : ℝ≥0 → Ω → ℝ) (m : ℕ) (ω : Ω) : ℝ :=
  lampertiInvOn l r g w₀ (semiAnalyticY l r f g w₀ μ x₀ T M B m ω)

lemma semiAnalyticX_def (l r : ℝ) (f g : ℝ → ℝ) (w₀ μ x₀ : ℝ) (T : ℝ≥0) (M : ℕ) (B : ℝ≥0 → Ω → ℝ) :
    semiAnalyticX l r f g w₀ μ x₀ T M B = fun m ω ↦
      lampertiInvOn l r g w₀ (semiAnalyticY l r f g w₀ μ x₀ T M B m ω) := rfl

@[simp, grind =]
lemma semiAnalyticX_apply (l r : ℝ) (f g : ℝ → ℝ) (w₀ μ x₀ : ℝ) (T : ℝ≥0) (M : ℕ)
    (B : ℝ≥0 → Ω → ℝ) (m : ℕ) (ω : Ω) :
    semiAnalyticX l r f g w₀ μ x₀ T M B m ω =
      lampertiInvOn l r g w₀ (semiAnalyticY l r f g w₀ μ x₀ T M B m ω) := rfl

/-- Exact initial value $X_0^{\mathrm{LS}}(\omega) = x_0$ when $x_0 \in (l, r)$. -/
theorem semiAnalyticX_zero {l r : ℝ} (f : ℝ → ℝ) {g : ℝ → ℝ} (hg : IsLampertiDiffusion l r g)
    {w₀ x₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) (hx₀ : x₀ ∈ Ioo l r) (μ : ℝ) (T : ℝ≥0) (M : ℕ)
    (B : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    semiAnalyticX l r f g w₀ μ x₀ T M B 0 ω = x₀ := by
  rw [semiAnalyticX_apply, semiAnalyticY_zero, lampertiInvOn_lampertiTransform hg hw₀ hx₀]

/-- Applying `lampertiTransform` to `semiAnalyticX` recovers `semiAnalyticY`. -/
theorem lampertiTransform_semiAnalyticX {l r : ℝ} (f : ℝ → ℝ) {g : ℝ → ℝ}
    (hg : IsLampertiDiffusion l r g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) (μ x₀ : ℝ) (T : ℝ≥0) (M : ℕ)
    (B : ℝ≥0 → Ω → ℝ) (m : ℕ) (ω : Ω) :
    lampertiTransform g w₀ (semiAnalyticX l r f g w₀ μ x₀ T M B m ω) =
      semiAnalyticY l r f g w₀ μ x₀ T M B m ω := by
  rw [semiAnalyticX_apply, lampertiTransform_lampertiInvOn hg hw₀]

/-- One-step interval-integral representation of `semiAnalyticY`. -/
theorem semiAnalyticY_step_intervalIntegral {l r : ℝ} {f g : ℝ → ℝ}
    (hfg : IsLampertiCoeffs l r f g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) (μ x₀ : ℝ) (T : ℝ≥0) (M : ℕ)
    (B : ℝ≥0 → Ω → ℝ) (m : ℕ) (ω : Ω) :
    semiAnalyticY l r f g w₀ μ x₀ T M B (m + 1) ω =
      semiAnalyticY l r f g w₀ μ x₀ T M B m ω +
        (∫ s in (0 : ℝ)..(gridStep T M : ℝ),
          lampertiH l r f g w₀ μ
            (ODE.globalSolution (lampertiH l r f g w₀ μ) (lipschitzWith_lampertiH hfg hw₀ μ)
              (semiAnalyticY l r f g w₀ μ x₀ T M B m ω) s)) +
        μ * (gridStep T M : ℝ) + (B (gridTime T M (m + 1)) ω - B (gridTime T M m) ω) := by
  rw [semiAnalyticY_succ hfg hw₀, ODE.globalSolution_eq_integral]

/-- One-step integral representation over `(t_m, t_{m+1}]`. -/
theorem semiAnalyticY_step_integral {l r : ℝ} {f g : ℝ → ℝ} (hfg : IsLampertiCoeffs l r f g)
    {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) (μ x₀ : ℝ) (T : ℝ≥0) (M : ℕ) (B : ℝ≥0 → Ω → ℝ) (m : ℕ) (ω : Ω) :
    semiAnalyticY l r f g w₀ μ x₀ T M B (m + 1) ω =
      semiAnalyticY l r f g w₀ μ x₀ T M B m ω +
        (∫ s in Ioc (gridTime T M m) (gridTime T M (m + 1)),
          lampertiH l r f g w₀ μ (semiAnalyticLocalODE l r f g w₀ μ x₀ T M B m ω s) ∂nnvolume) +
        μ * (gridStep T M : ℝ) + (B (gridTime T M (m + 1)) ω - B (gridTime T M m) ω) := by
  have hshift := integral_Ioc_nnvolume_sub_eq_intervalIntegral
    (gridTime_mono T M (Nat.le_add_right m 1))
    (fun τ ↦ lampertiH l r f g w₀ μ (ODE.globalSolution (lampertiH l r f g w₀ μ)
      (lipschitzWith_lampertiH hfg hw₀ μ) (semiAnalyticY l r f g w₀ μ x₀ T M B m ω) τ))
  rw [gridTime_succ_sub_coe] at hshift; simp_rw [semiAnalyticLocalODE_eq_globalSolution hfg hw₀]
  rw [hshift, semiAnalyticY_step_intervalIntegral hfg hw₀]

/-- Cumulative pathwise integral representation of `semiAnalyticY`. -/
theorem semiAnalyticY_sum_integral {l r : ℝ} {f g : ℝ → ℝ}
    (hfg : IsLampertiCoeffs l r f g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r)
    (μ x₀ : ℝ) (T : ℝ≥0) (M : ℕ) (B : ℝ≥0 → Ω → ℝ) (m : ℕ) (ω : Ω) :
    semiAnalyticY l r f g w₀ μ x₀ T M B m ω =
      lampertiTransform g w₀ x₀ +
        (∑ k ∈ Finset.range m,
          ∫ s in Ioc (gridTime T M k) (gridTime T M (k + 1)),
            (lampertiH l r f g w₀ μ
              (semiAnalyticLocalODE l r f g w₀ μ x₀ T M B k ω s) + μ) ∂nnvolume) +
        (B (gridTime T M m) ω - B 0 ω) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hH_cont : Continuous fun s : ℝ≥0 ↦
        lampertiH l r f g w₀ μ (semiAnalyticLocalODE l r f g w₀ μ x₀ T M B m ω s) := by
      simp_rw [semiAnalyticLocalODE_eq_globalSolution hfg hw₀]
      exact (lipschitzWith_lampertiH hfg hw₀ μ).continuous.comp
        ((ODE.continuous_globalSolution_apply _ _ _).comp
          (NNReal.continuous_coe.sub continuous_const))
    have hμ_val : ∫ _ in Ioc (gridTime T M m) (gridTime T M (m + 1)), μ ∂nnvolume =
        μ * (gridStep T M : ℝ) := by
      rw [integral_Ioc_nnvolume_const (gridTime_mono T M (Nat.le_add_right m 1)),
        gridTime_succ_sub_coe, mul_comm]
    rw [Finset.sum_range_succ, integral_add (integrableOn_Ioc_of_continuous hH_cont)
      (integrableOn_Ioc_of_continuous continuous_const), hμ_val,
      semiAnalyticY_step_integral hfg hw₀, ih]; ring

/-- Simultaneous almost-sure cumulative integral representation when
$B_0 = 0$ almost surely. -/
theorem semiAnalyticY_sum_integral_ae {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {l r : ℝ} {f g : ℝ → ℝ} (hfg : IsLampertiCoeffs l r f g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r)
    (μ x₀ : ℝ) (T : ℝ≥0) (M : ℕ) {B : ℝ≥0 → Ω → ℝ} (hB₀ : B 0 =ᵐ[P] 0) :
    ∀ᵐ ω ∂P, ∀ m : ℕ, semiAnalyticY l r f g w₀ μ x₀ T M B m ω = lampertiTransform g w₀ x₀ +
      (∑ k ∈ Finset.range m, ∫ s in Ioc (gridTime T M k) (gridTime T M (k + 1)),
        (lampertiH l r f g w₀ μ (semiAnalyticLocalODE l r f g w₀ μ x₀ T M B k ω s) + μ)
          ∂nnvolume) + B (gridTime T M m) ω :=
  hB₀.mono fun ω h0 m ↦ by
    have h := semiAnalyticY_sum_integral hfg hw₀ μ x₀ T M B m ω
    change B 0 ω = 0 at h0; rwa [h0, sub_zero] at h

/-- `P`-a.e. measurability of `semiAnalyticY ... m` when every `B t` is `P`-a.e. measurable. -/
theorem aemeasurable_semiAnalyticY {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {l r : ℝ} {f g : ℝ → ℝ} (hfg : IsLampertiCoeffs l r f g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r)
    (μ x₀ : ℝ) (T : ℝ≥0) (M : ℕ) {B : ℝ≥0 → Ω → ℝ} (hB : ∀ t, AEMeasurable (B t) P) (m : ℕ) :
    AEMeasurable (semiAnalyticY l r f g w₀ μ x₀ T M B m) P := by
  induction m with
  | zero => exact aemeasurable_const
  | succ m ih =>
    rw [funext (semiAnalyticY_succ hfg hw₀ μ x₀ T M B m)]
    exact (((continuous_globalSolution_init _ _ _).measurable.comp_aemeasurable ih).add
      aemeasurable_const).add ((hB (gridTime T M (m + 1))).sub (hB (gridTime T M m)))

/-- `P`-a.e. measurability of `semiAnalyticX ... m` when every `B t` is `P`-a.e. measurable. -/
theorem aemeasurable_semiAnalyticX {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {l r : ℝ} {f g : ℝ → ℝ} (hfg : IsLampertiCoeffs l r f g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r)
    (μ x₀ : ℝ) (T : ℝ≥0) (M : ℕ) {B : ℝ≥0 → Ω → ℝ} (hB : ∀ t, AEMeasurable (B t) P) (m : ℕ) :
    AEMeasurable (semiAnalyticX l r f g w₀ μ x₀ T M B m) P :=
  (continuous_lampertiInvOn hfg.diffusion hw₀).measurable.comp_aemeasurable
    (aemeasurable_semiAnalyticY hfg hw₀ μ x₀ T M hB m)

/-- **Deterministic boundary preservation**:
$X_m^{\mathrm{LS}}(\omega) \in (l, r)$ for all $m$ and $\omega$. -/
theorem semiAnalyticX_mem_Ioo {l r : ℝ} (f : ℝ → ℝ) {g : ℝ → ℝ}
    (hg : IsLampertiDiffusion l r g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) (μ x₀ : ℝ) (T : ℝ≥0) (M : ℕ)
    (B : ℝ≥0 → Ω → ℝ) (m : ℕ) (ω : Ω) :
    semiAnalyticX l r f g w₀ μ x₀ T M B m ω ∈ Ioo l r := lampertiInvOn_mem_Ioo hg hw₀ _

/-- **Almost-sure boundary preservation**: almost surely,
$X_m^{\mathrm{LS}} \in (l, r)$ for all $m \le M$. -/
theorem ae_semiAnalyticX_mem_Ioo {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    {l r : ℝ} {f g : ℝ → ℝ} (hfg : IsLampertiCoeffs l r f g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r)
    (μ x₀ : ℝ) (T : ℝ≥0) (M : ℕ) (B : ℝ≥0 → Ω → ℝ) :
    ∀ᵐ ω ∂P, ∀ m ≤ M, semiAnalyticX l r f g w₀ μ x₀ T M B m ω ∈ Ioo l r :=
  .of_forall fun ω m _ ↦ semiAnalyticX_mem_Ioo f hfg.diffusion hw₀ μ x₀ T M B m ω

end SchemeAndBoundary

/-! ### 2. Error Constant, Auxiliary Double Stochastic Bound, and Convergence -/

section ErrorConst

/-- Explicit $M$-independent strong $L^p(\Omega)$ error constant $C(p, \Phi^{-1}, H, T, \mu)$ for
the semi-analytic Lamperti-splitting scheme. -/
def semiAnalyticErrorConst (p : ℝ) (l r : ℝ) (f g : ℝ → ℝ) (w₀ : ℝ) (T : ℝ≥0) (μ : ℝ) : ℝ :=
  2 * (lampertiInvLipConst l r g : ℝ) * Real.exp (lampertiHConst l r f g w₀ * (T : ℝ)) *
    ((((2 * (lampertiHConst l r f g w₀ + |μ|) + 1 / 2) *
          lampertiHConst l r f g w₀ * (T : ℝ)) ^ p +
        bdgConst p * (lampertiHConst l r f g w₀) ^ p * (T : ℝ) ^ (p / 2)) ^ (1 / p))

lemma semiAnalyticErrorConst_def (p : ℝ) (l r : ℝ) (f g : ℝ → ℝ) (w₀ : ℝ) (T : ℝ≥0) (μ : ℝ) :
    semiAnalyticErrorConst p l r f g w₀ T μ =
      2 * (lampertiInvLipConst l r g : ℝ) * Real.exp (lampertiHConst l r f g w₀ * (T : ℝ)) *
        ((((2 * (lampertiHConst l r f g w₀ + |μ|) + 1 / 2) *
              lampertiHConst l r f g w₀ * (T : ℝ)) ^ p +
            bdgConst p * (lampertiHConst l r f g w₀) ^ p * (T : ℝ) ^ (p / 2)) ^ (1 / p)) := rfl

/-- Nonnegativity of `semiAnalyticErrorConst` for all parameters. -/
theorem semiAnalyticErrorConst_nonneg (p : ℝ) (l r : ℝ) (f g : ℝ → ℝ) (w₀ : ℝ) (T : ℝ≥0)
    (μ : ℝ) :
    0 ≤ semiAnalyticErrorConst p l r f g w₀ T μ := by
  rw [semiAnalyticErrorConst_def]
  have hLH := lampertiHConst_nonneg l r f g w₀; have hbdg := bdgConst_nonneg p; positivity

end ErrorConst

section PathwiseErrorHelpers

variable {Ω : Type*}

private abbrev maxGridError (l r : ℝ) (f g : ℝ → ℝ) (w₀ μ x₀ : ℝ)
    (T : ℝ≥0) (M : ℕ) (B X : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ :=
  (Finset.range (M + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩
    (fun m ↦ |semiAnalyticX l r f g w₀ μ x₀ T M B m ω - X (gridTime T M m) ω|)

private lemma maxGridError_nonneg (l r : ℝ) (f g : ℝ → ℝ) (w₀ μ x₀ : ℝ)
    (T : ℝ≥0) (M : ℕ) (B X : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    0 ≤ maxGridError l r f g w₀ μ x₀ T M B X ω :=
  sup'_range_abs_nonneg M fun m ↦ semiAnalyticX l r f g w₀ μ x₀ T M B m ω - X (gridTime T M m) ω

private abbrev stochDoubleIntMax (T : ℝ≥0) (M : ℕ) (iStoch : ℝ≥0 → ℝ) : ℝ :=
  (Finset.range (M + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩
    (fun j ↦ |∑ k ∈ Finset.range j,
      ∫ s in Ioc (gridTime T M k) (gridTime T M (k + 1)),
        (iStoch s - iStoch (gridTime T M k)) ∂nnvolume|)

private lemma cell_term12_bounds (T : ℝ≥0) (M k : ℕ)
    {l r : ℝ} {f g : ℝ → ℝ} (hfg : IsLampertiCoeffs l r f g)
    {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) (μ x₀ : ℝ) (B : ℝ≥0 → Ω → ℝ) (ω : Ω) (y_k : ℝ) :
    |∫ s in Ioc (gridTime T M k) (gridTime T M (k + 1)),
        (lampertiH l r f g w₀ μ (semiAnalyticLocalODE l r f g w₀ μ x₀ T M B k ω s) -
          lampertiH l r f g w₀ μ (semiAnalyticY l r f g w₀ μ x₀ T M B k ω)) ∂nnvolume| ≤
      lampertiHConst l r f g w₀ * (lampertiHConst l r f g w₀ + |μ|) * (gridStep T M : ℝ) ^ 2 ∧
    |∫ _ in Ioc (gridTime T M k) (gridTime T M (k + 1)),
        (lampertiH l r f g w₀ μ (semiAnalyticY l r f g w₀ μ x₀ T M B k ω) -
          lampertiH l r f g w₀ μ y_k) ∂nnvolume| ≤
      lampertiHConst l r f g w₀ * (gridStep T M : ℝ) *
        |semiAnalyticY l r f g w₀ μ x₀ T M B k ω - y_k| := by
  let H := lampertiH l r f g w₀ μ; let L_H := lampertiHConst l r f g w₀
  let hLipH := lipschitzWith_lampertiH hfg hw₀ μ
  have hLH_nn : 0 ≤ L_H := lampertiHConst_nonneg l r f g w₀
  have hdt_nn : 0 ≤ (gridStep T M : ℝ) := (gridStep T M).coe_nonneg
  refine ⟨?_, ?_⟩
  · have hshift := integral_Ioc_nnvolume_sub_eq_intervalIntegral
      (gridTime_mono T M (Nat.le_add_right k 1))
      (fun τ ↦ H (ODE.globalSolution H hLipH (semiAnalyticY l r f g w₀ μ x₀ T M B k ω) τ) -
        H (semiAnalyticY l r f g w₀ μ x₀ T M B k ω))
    rw [gridTime_succ_sub_coe] at hshift; simp_rw [semiAnalyticLocalODE_eq_globalSolution hfg hw₀]
    rw [hshift]
    have hbd := abs_integral_comp_globalSolution_sub_le hLipH (abs_lampertiH_le hfg hw₀ μ)
      (semiAnalyticY l r f g w₀ μ x₀ T M B k ω) hdt_nn
    rwa [Real.coe_toNNReal _ hLH_nn] at hbd
  · rw [integral_Ioc_nnvolume_const (gridTime_mono T M (Nat.le_add_right k 1)),
      gridTime_succ_sub_coe, abs_mul, abs_of_nonneg hdt_nn]
    have hlip := hLipH.dist_le_mul (semiAnalyticY l r f g w₀ μ x₀ T M B k ω) y_k
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hLH_nn] at hlip
    exact (mul_le_mul_of_nonneg_left hlip hdt_nn).trans_eq (by ring)

private lemma pathwise_semiAnalyticY_gronwall_le {M : ℕ} (hM : 0 < M) (T : ℝ≥0)
    {l r : ℝ} {f g : ℝ → ℝ} (hfg : IsLampertiCoeffs l r f g)
    {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) (μ x₀ : ℝ) (B : ℝ≥0 → Ω → ℝ) (ω : Ω)
    {yExact iStoch : ℝ≥0 → ℝ} (hyExact_cont : Continuous yExact) (hiStoch_cont : Continuous iStoch)
    (hYLS_sum : ∀ m : ℕ, semiAnalyticY l r f g w₀ μ x₀ T M B m ω =
      lampertiTransform g w₀ x₀ +
        (∑ k ∈ Finset.range m, ∫ s in Ioc (gridTime T M k) (gridTime T M (k + 1)),
          (lampertiH l r f g w₀ μ (semiAnalyticLocalODE l r f g w₀ μ x₀ T M B k ω s) + μ)
            ∂nnvolume) + B (gridTime T M m) ω)
    (hyExact_int : ∀ t : ℝ≥0, yExact t = lampertiTransform g w₀ x₀ +
      (∫ s in Ioc 0 t, (lampertiH l r f g w₀ μ (yExact s) + μ) ∂nnvolume) + B t ω)
    (hito : ∀ u s : ℝ≥0, u ≤ s →
      lampertiH l r f g w₀ μ (yExact s) - lampertiH l r f g w₀ μ (yExact u) =
        (∫ τ in Ioc u s,
          (deriv (lampertiH l r f g w₀ μ) (yExact τ) * lampertiTildeH l r f g w₀ (yExact τ) +
            (1 / 2) * deriv (deriv (lampertiH l r f g w₀ μ)) (yExact τ)) ∂nnvolume) +
        (iStoch s - iStoch u)) :
    ∀ m ≤ M, |semiAnalyticY l r f g w₀ μ x₀ T M B m ω - yExact (gridTime T M m)| ≤
      (((2 * (lampertiHConst l r f g w₀ + |μ|) + 1 / 2) * lampertiHConst l r f g w₀ * (T : ℝ)) *
          (gridStep T M : ℝ) + stochDoubleIntMax T M iStoch) *
        Real.exp (lampertiHConst l r f g w₀ * (T : ℝ)) := by
  let H := lampertiH l r f g w₀ μ; let L_H := lampertiHConst l r f g w₀
  let dt : ℝ := (gridStep T M : ℝ)
  have hLH_nn : 0 ≤ L_H := lampertiHConst_nonneg l r f g w₀
  have hdt_nn : 0 ≤ dt := (gridStep T M).coe_nonneg
  have hH_cont : Continuous H := (lipschitzWith_lampertiH hfg hw₀ μ).continuous
  have hHt_cont : Continuous (lampertiTildeH l r f g w₀) := by
    rw [show lampertiTildeH l r f g w₀ = lampertiH l r f g w₀ 0 by ext y; simp]
    exact (lipschitzWith_lampertiH hfg hw₀ 0).continuous
  let D : ℝ≥0 → ℝ := fun τ ↦
    deriv H (yExact τ) * lampertiTildeH l r f g w₀ (yExact τ) + (1 / 2) * deriv (deriv H) (yExact τ)
  have hD_cont : Continuous D :=
    (((lipschitzWith_deriv_lampertiH hfg hw₀ μ).continuous.comp hyExact_cont).mul
      (hHt_cont.comp hyExact_cont)).add
      (continuous_const.mul (((contDiff_lampertiH hfg hw₀ μ).deriv' (n := 1)).continuous_deriv_one
        |>.comp hyExact_cont))
  let C_D : ℝ := ((L_H + |μ|) + 1 / 2) * L_H
  have hD_bdd : ∀ τ, |D τ| ≤ C_D := fun τ ↦ by
    have hp1 : |deriv H (yExact τ) * lampertiTildeH l r f g w₀ (yExact τ)| ≤ L_H * (L_H + |μ|) := by
      rw [abs_mul]; exact mul_le_mul (abs_deriv_lampertiH_le hfg hw₀ μ _)
        ((abs_lampertiTildeH_le_lampertiHConst hfg hw₀ _).trans
          (le_add_of_nonneg_right (abs_nonneg μ))) (abs_nonneg _) hLH_nn
    have hp2 : |(1 / 2 : ℝ) * deriv (deriv H) (yExact τ)| ≤ (1 / 2) * L_H := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact mul_le_mul_of_nonneg_left (abs_deriv_deriv_lampertiH_le hfg hw₀ μ _) (by norm_num)
    exact (abs_add_le _ _).trans ((add_le_add hp1 hp2).trans_eq (by dsimp only [C_D]; ring))
  obtain ⟨primD, hc_primD, hprimD_sub, hprimD_int_le⟩ :=
    double_integral_Ioc_bdd_of_continuous hD_cont hD_bdd
  let C_det : ℝ := (2 * (L_H + |μ|) + 1 / 2) * L_H * (T : ℝ)
  have hrec : ∀ m ≤ M, |semiAnalyticY l r f g w₀ μ x₀ T M B m ω - yExact (gridTime T M m)| ≤
      (C_det * dt + stochDoubleIntMax T M iStoch) + (L_H * dt) * ∑ k ∈ Finset.range m,
        |semiAnalyticY l r f g w₀ μ x₀ T M B k ω - yExact (gridTime T M k)| := by
    intro m hm
    let yLoc (k : ℕ) (s : ℝ≥0) : ℝ := semiAnalyticLocalODE l r f g w₀ μ x₀ T M B k ω s
    have hyLoc_cont (k : ℕ) : Continuous (fun s : ℝ≥0 ↦ H (yLoc k s)) := by
      dsimp only [yLoc]; simp_rw [semiAnalyticLocalODE_eq_globalSolution hfg hw₀]
      exact hH_cont.comp ((ODE.continuous_globalSolution_apply _ _ _).comp
        (NNReal.continuous_coe.sub continuous_const))
    have hy_part : ∫ s in Ioc 0 (gridTime T M m), (H (yExact s) + μ) ∂nnvolume =
        ∑ k ∈ Finset.range m, ∫ s in Ioc (gridTime T M k) (gridTime T M (k + 1)),
          (H (yExact s) + μ) ∂nnvolume := by
      rw [← biUnion_Ioc_gridTime T M m]
      exact integral_biUnion_finset (Finset.range m) (fun _ _ ↦ measurableSet_Ioc)
        (fun _ _ _ _ hij ↦ disjoint_Ioc_gridTime hij) fun k _ ↦
          integrableOn_Ioc_of_continuous
            (φ := fun s ↦ H (yExact s) + μ) ((hH_cont.comp hyExact_cont).add continuous_const)
    have hdiff : semiAnalyticY l r f g w₀ μ x₀ T M B m ω - yExact (gridTime T M m) =
        ∑ k ∈ Finset.range m, ∫ s in Ioc (gridTime T M k) (gridTime T M (k + 1)),
          (H (yLoc k s) - H (yExact s)) ∂nnvolume := by
      rw [hYLS_sum m, hyExact_int (gridTime T M m), hy_part]
      have hsub : (∑ k ∈ Finset.range m, ∫ s in Ioc (gridTime T M k) (gridTime T M (k + 1)),
            (H (yLoc k s) + μ) ∂nnvolume) -
          (∑ k ∈ Finset.range m, ∫ s in Ioc (gridTime T M k) (gridTime T M (k + 1)),
            (H (yExact s) + μ) ∂nnvolume) =
          ∑ k ∈ Finset.range m, ∫ s in Ioc (gridTime T M k) (gridTime T M (k + 1)),
            (H (yLoc k s) - H (yExact s)) ∂nnvolume := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hi1 : IntegrableOn (fun s ↦ H (yLoc k s) + μ)
            (Ioc (gridTime T M k) (gridTime T M (k + 1))) nnvolume :=
          integrableOn_Ioc_of_continuous ((hyLoc_cont k).add continuous_const)
        have hi2 : IntegrableOn (fun s ↦ H (yExact s) + μ)
            (Ioc (gridTime T M k) (gridTime T M (k + 1))) nnvolume :=
          integrableOn_Ioc_of_continuous ((hH_cont.comp hyExact_cont).add continuous_const)
        exact (integral_sub hi1 hi2).symm.trans
          (setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring)
      dsimp only [yLoc, H] at hsub ⊢; linarith
    have hsplit (k : ℕ) := integral_Ioc_four_split
      (u := gridTime T M k) (v := gridTime T M (k + 1)) (g := fun s ↦ H (yLoc k s) - H (yExact s))
      (fA := fun s ↦ H (yLoc k s) - H (semiAnalyticY l r f g w₀ μ x₀ T M B k ω))
      (fB := fun _ ↦ H (semiAnalyticY l r f g w₀ μ x₀ T M B k ω) - H (yExact (gridTime T M k)))
      (fC := fun s ↦ primD s - primD (gridTime T M k))
      (fD := fun s ↦ iStoch s - iStoch (gridTime T M k))
      (integrableOn_Ioc_of_continuous ((hyLoc_cont k).sub continuous_const))
      (integrableOn_Ioc_of_continuous continuous_const)
      (integrableOn_Ioc_of_continuous (hc_primD.sub continuous_const))
      (integrableOn_Ioc_of_continuous (hiStoch_cont.sub continuous_const))
      (fun s hs ↦ by
        have h1 := hito (gridTime T M k) s hs.1.le; have h2 := hprimD_sub (gridTime T M k) s hs.1.le
        dsimp only [H, D] at h1 h2 ⊢; linarith)
    rw [hdiff]; simp_rw [hsplit]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    let S1 := ∑ k ∈ Finset.range m, ∫ s in Ioc (gridTime T M k) (gridTime T M (k + 1)),
      (H (yLoc k s) - H (semiAnalyticY l r f g w₀ μ x₀ T M B k ω)) ∂nnvolume
    let S2 := ∑ k ∈ Finset.range m, ∫ _ in Ioc (gridTime T M k) (gridTime T M (k + 1)),
      (H (semiAnalyticY l r f g w₀ μ x₀ T M B k ω) - H (yExact (gridTime T M k))) ∂nnvolume
    let S3 := ∑ k ∈ Finset.range m, ∫ s in Ioc (gridTime T M k) (gridTime T M (k + 1)),
      (primD s - primD (gridTime T M k)) ∂nnvolume
    let S4 := ∑ k ∈ Finset.range m, ∫ s in Ioc (gridTime T M k) (gridTime T M (k + 1)),
      (iStoch s - iStoch (gridTime T M k)) ∂nnvolume
    have hS1 : |S1| ≤ (m : ℝ) * (L_H * (L_H + |μ|) * dt ^ 2) :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ ↦
        (cell_term12_bounds T M k hfg hw₀ μ x₀ B ω (yExact (gridTime T M k))).1).trans_eq
          (by simp [L_H, dt]))
    have hS2 : |S2| ≤ (L_H * dt) * ∑ k ∈ Finset.range m,
        |semiAnalyticY l r f g w₀ μ x₀ T M B k ω - yExact (gridTime T M k)| :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ ↦
        (cell_term12_bounds T M k hfg hw₀ μ x₀ B ω (yExact (gridTime T M k))).2).trans_eq
          (Finset.mul_sum _ _ _).symm)
    have hS3 : |S3| ≤ (m : ℝ) * (C_D * dt ^ 2) :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ ↦ by
        simpa [gridTime_succ_sub_coe, dt] using
          hprimD_int_le (gridTime_mono T M (Nat.le_add_right k 1))).trans_eq (by simp [C_D, dt]))
    have hS4 : |S4| ≤ stochDoubleIntMax T M iStoch := Finset.le_sup' (fun j ↦ |∑ k ∈ Finset.range j,
        ∫ s in Ioc (gridTime T M k) (gridTime T M (k + 1)),
          (iStoch s - iStoch (gridTime T M k)) ∂nnvolume|)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
    have hdet : (m : ℝ) * (L_H * (L_H + |μ|) * dt ^ 2) + (m : ℝ) * (C_D * dt ^ 2) ≤ C_det * dt := by
      calc (m : ℝ) * (L_H * (L_H + |μ|) * dt ^ 2) + (m : ℝ) * (C_D * dt ^ 2)
          = ((2 * (L_H + |μ|) + 1 / 2) * L_H) * ((m : ℝ) * dt) * dt := by dsimp only [C_D]; ring
        _ ≤ ((2 * (L_H + |μ|) + 1 / 2) * L_H) * (T : ℝ) * dt :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (natCast_mul_gridStep_le_T (T := T) hm) (by positivity)) hdt_nn
        _ = C_det * dt := rfl
    change |S1 + S2 - S3 - S4| ≤ _
    linarith [abs_sub (S1 + S2 - S3) S4, abs_sub (S1 + S2) S3, abs_add_le S1 S2]
  have hgron := le_mul_exp_max_of_le_add_sum
    (add_nonneg (mul_nonneg (by dsimp only [C_det]; positivity) hdt_nn) (sup'_range_abs_nonneg M _))
    (mul_nonneg hLH_nn hdt_nn) hrec
  have hexp_eq : (L_H * dt) * (M : ℝ) = L_H * (T : ℝ) := by
    rw [mul_assoc, mul_comm dt, mul_gridStep_eq_T hM]
  intro m hm; simpa only [hexp_eq] using hgron m hm

end PathwiseErrorHelpers

section StochasticConvergence

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {l r : ℝ} {f g : ℝ → ℝ}

/-- $L^1(P)$ integrability of $\bigl|\int_{(0, T]} \int_{\ell(s)}^s H'(\Phi(X_\tau))\,
\mathrm{d}B_\tau\,\mathrm{d}s\bigr|^p$ for all $p \ge 1$ and $M > 0$. -/
theorem integrable_abs_doubleInt_deriv_lampertiH (T : ℝ≥0) {M : ℕ} (hM : 0 < M)
    (hfg : IsLampertiCoeffs l r f g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r)
    (μ : ℝ) {x₀ : ℝ} {X : ℝ≥0 → Ω → ℝ} (hX : IsStrongSDESolution ℱ B P l r f g x₀ X)
    {p : ℝ} (hp : 1 ≤ p) :
    Integrable (fun ω ↦ |∫ s in Ioc 0 T,
      (hX.isItoProcess.isFilteredPreBrownian.itoIntegral
          (fun τ ω' ↦ deriv (lampertiH l r f g w₀ μ) (lampertiTransform g w₀ (X τ ω'))) s ω -
        hX.isItoProcess.isFilteredPreBrownian.itoIntegral
          (fun τ ω' ↦ deriv (lampertiH l r f g w₀ μ) (lampertiTransform g w₀ (X τ ω')))
          (gridFloor T M s) ω) ∂nnvolume| ^ p) P :=
  integrable_abs_doubleInt_gridFloor_rpow hX.isItoProcess.isFilteredPreBrownian
    hX.isItoProcess.ae_continuous_W (hX.brownianIntegrable_deriv_lampertiH hfg hw₀ μ)
    (lampertiHConst_nonneg l r f g w₀)
    (fun t ω ↦ abs_deriv_lampertiH_le hfg hw₀ μ (lampertiTransform g w₀ (X t ω))) T hM hp

/-- **Double stochastic integral $L^p(\Omega)$ bound for $H'(\Phi(X))$**: for any strong solution
$X$, $M > 0$, and $p \ge 1$,
$\mathbb{E}[|\int_{(0, T]} \int_{\ell(s)}^s H'(\Phi(X_\tau))\,\mathrm{d}B_\tau\,\mathrm{d}s|^p]
\le C_{\mathrm{BDG}}(p)\,L_H^p\,T^{p/2}\,\Delta t^p$. -/
theorem integral_abs_doubleInt_deriv_lampertiH_le (T : ℝ≥0) {M : ℕ} (hM : 0 < M)
    (hfg : IsLampertiCoeffs l r f g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r)
    (μ : ℝ) {x₀ : ℝ} {X : ℝ≥0 → Ω → ℝ} (hX : IsStrongSDESolution ℱ B P l r f g x₀ X)
    {p : ℝ} (hp : 1 ≤ p) :
    ∫ ω, |∫ s in Ioc 0 T,
      (hX.isItoProcess.isFilteredPreBrownian.itoIntegral
          (fun τ ω' ↦ deriv (lampertiH l r f g w₀ μ) (lampertiTransform g w₀ (X τ ω'))) s ω -
        hX.isItoProcess.isFilteredPreBrownian.itoIntegral
          (fun τ ω' ↦ deriv (lampertiH l r f g w₀ μ) (lampertiTransform g w₀ (X τ ω')))
          (gridFloor T M s) ω) ∂nnvolume| ^ p ∂P ≤
      bdgConst p * (lampertiHConst l r f g w₀) ^ p * (T : ℝ) ^ (p / 2) *
        (gridStep T M : ℝ) ^ p :=
  integral_abs_doubleInt_gridFloor_rpow_le hX.isItoProcess.isFilteredPreBrownian
    hX.isItoProcess.ae_continuous_W (hX.brownianIntegrable_deriv_lampertiH hfg hw₀ μ)
    (lampertiHConst_nonneg l r f g w₀)
    (fun t ω ↦ abs_deriv_lampertiH_le hfg hw₀ μ (lampertiTransform g w₀ (X t ω))) T hM hp

private lemma aemeasurable_maxGridError (hfg : IsLampertiCoeffs l r f g)
    {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) (μ : ℝ) (T : ℝ≥0) (M : ℕ)
    {x₀ : ℝ} {X : ℝ≥0 → Ω → ℝ} (hX : IsStrongSDESolution ℱ B P l r f g x₀ X) :
    AEMeasurable (maxGridError l r f g w₀ μ x₀ T M B X) P := by
  have hB_m : ∀ t, AEMeasurable (B t) P := fun t ↦
    ((hX.isItoProcess.isFilteredPreBrownian.adapted.stronglyAdapted t).mono
      (ℱ.le t)).measurable.aemeasurable
  have hX_m : ∀ t, AEMeasurable (X t) P := fun t ↦
    ((hX.isItoProcess.isStronglyPredictable_X.stronglyAdapted t).mono
      (ℱ.le t)).measurable.aemeasurable
  have hterm (m : ℕ) : AEMeasurable (fun ω ↦
      |semiAnalyticX l r f g w₀ μ x₀ T M B m ω - X (gridTime T M m) ω|) P :=
    continuous_abs.measurable.comp_aemeasurable
      ((aemeasurable_semiAnalyticX hfg hw₀ μ x₀ T M hB_m m).sub (hX_m (gridTime T M m)))
  have hfin (s : Finset ℕ) (hs : s.Nonempty) :
      AEMeasurable (fun ω ↦ s.sup' hs
        (fun m ↦ |semiAnalyticX l r f g w₀ μ x₀ T M B m ω - X (gridTime T M m) ω|)) P := by
    induction s using Finset.induction_on with
    | empty => exact absurd hs Finset.not_nonempty_empty
    | insert a s _ ih =>
      rcases s.eq_empty_or_nonempty with rfl | hne
      · simpa using hterm a
      · rw [show (fun ω ↦ (insert a s).sup' hs _) = fun ω ↦ max _ (s.sup' hne _) from
          funext fun _ ↦ Finset.sup'_insert hne _]
        exact (hterm a).max (ih hne)
  exact hfin (Finset.range (M + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩

private lemma integrable_and_integral_maxGridError_rpow_le {M : ℕ} (hM : 0 < M) (T : ℝ≥0)
    (hfg : IsLampertiCoeffs l r f g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r)
    (μ : ℝ) {x₀ : ℝ} {X : ℝ≥0 → Ω → ℝ} (hX : IsStrongSDESolution ℱ B P l r f g x₀ X)
    {p : ℝ} (hp : 1 ≤ p) :
    Integrable (fun ω ↦ (maxGridError l r f g w₀ μ x₀ T M B X ω) ^ p) P ∧
      ∫ ω, (maxGridError l r f g w₀ μ x₀ T M B X ω) ^ p ∂P ≤
        (semiAnalyticErrorConst p l r f g w₀ T μ * (gridStep T M : ℝ)) ^ p := by
  have hB := hX.isItoProcess.isFilteredPreBrownian; have hcB := hX.isItoProcess.ae_continuous_W
  have := (hB.hasLaw_eval 0).isProbabilityMeasure; have hp_pos : 0 < p := zero_lt_one.trans_le hp
  let L_H := lampertiHConst l r f g w₀; have hLH_nn : 0 ≤ L_H := lampertiHConst_nonneg l r f g w₀
  let C_det := (2 * (L_H + |μ|) + 1 / 2) * L_H * (T : ℝ)
  have hC_det_nn : 0 ≤ C_det := by dsimp only [C_det]; positivity
  let K_scale := (lampertiInvLipConst l r g : ℝ) * Real.exp (L_H * (T : ℝ))
  have hK_nn : 0 ≤ K_scale := by dsimp only [K_scale]; positivity
  let dt : ℝ := (gridStep T M : ℝ); have hdt_nn : 0 ≤ dt := (gridStep T M).coe_nonneg
  let H'Y : ℝ≥0 → Ω → ℝ :=
    fun τ ω' ↦ deriv (lampertiH l r f g w₀ μ) (lampertiTransform g w₀ (X τ ω'))
  let SupS (ω : Ω) : ℝ := stochDoubleIntMax T M (fun s ↦ hB.itoIntegral H'Y s ω)
  have hbi := hX.brownianIntegrable_deriv_lampertiH hfg hw₀ μ
  have hSup_int := integrable_finset_sup_sum_stochDoubleInt_rpow hB hcB hbi hLH_nn
    (fun t ω ↦ abs_deriv_lampertiH_le hfg hw₀ μ _) T M hp
  have hSup_bd := integral_finset_sup_sum_stochDoubleInt_rpow_le hB hcB hbi hLH_nn
    (fun t ω ↦ abs_deriv_lampertiH_le hfg hw₀ μ _) T M hp
  let c₁ : ℝ := (2 * K_scale) ^ p * (C_det * dt) ^ p; let c₂ : ℝ := (2 * K_scale) ^ p
  have hae_le : (fun ω ↦ (maxGridError l r f g w₀ μ x₀ T M B X ω) ^ p) ≤ᵐ[P]
      fun ω ↦ c₁ + c₂ * (SupS ω) ^ p := by
    filter_upwards [hX.ae_mem_Ioo,
      semiAnalyticY_sum_integral_ae hfg hw₀ μ x₀ T M hB.eval_zero_ae_eq_zero,
      hX.lampertiTransform_indist_transformedProcess hfg hw₀,
      transformedProcess_integral_Ioc_brownian_ae hfg hw₀ x₀ hB hcB,
      ae_continuous_transformedProcess hfg hw₀ x₀ hcB,
      hX.ito_lampertiH_sub_ae hfg hw₀ μ, hB.ae_continuous_itoIntegral hcB hbi]
      with ω hmem hYLS_sum hY'_eq hTP_int hcTP hito hcIH
    let yEx : ℝ≥0 → ℝ := fun t ↦ lampertiTransform g w₀ (X t ω)
    have hcY' : Continuous yEx := hcTP.congr fun s ↦ (hY'_eq s).symm
    have hY'_int : ∀ t : ℝ≥0, yEx t = lampertiTransform g w₀ x₀ +
        (∫ s in Ioc 0 t, (lampertiH l r f g w₀ μ (yEx s) + μ) ∂nnvolume) + B t ω := fun t ↦ by
      have ht := hTP_int t; rw [← hY'_eq t] at ht
      have hcongr : ∫ s in Ioc 0 t, lampertiTildeH l r f g w₀
            (transformedProcess l r f g w₀ x₀ B s ω) ∂nnvolume =
          ∫ s in Ioc 0 t, (lampertiH l r f g w₀ μ (yEx s) + μ) ∂nnvolume :=
        setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by
          dsimp only [yEx]; rw [← hY'_eq s, lampertiH_apply, sub_add_cancel]
      rwa [hcongr] at ht
    have hgron := pathwise_semiAnalyticY_gronwall_le hM T hfg hw₀ μ x₀ B ω hcY' hcIH hYLS_sum
      hY'_int hito
    have hE_le : maxGridError l r f g w₀ μ x₀ T M B X ω ≤ K_scale * (C_det * dt + SupS ω) := by
      refine Finset.sup'_le _ _ fun m hm ↦ ?_
      have hm_le : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hXm : X (gridTime T M m) ω = lampertiInvOn l r g w₀ (yEx (gridTime T M m)) :=
        (lampertiInvOn_lampertiTransform hfg.diffusion hw₀ (hmem (gridTime T M m))).symm
      have hlip := (lipschitzWith_lampertiInvOn hfg.diffusion hw₀).dist_le_mul
        (semiAnalyticY l r f g w₀ μ x₀ T M B m ω) (yEx (gridTime T M m))
      rw [Real.dist_eq, Real.dist_eq, ← semiAnalyticX_apply, ← hXm] at hlip
      exact (hlip.trans (mul_le_mul_of_nonneg_left (hgron m hm_le)
        (lampertiInvLipConst l r g).coe_nonneg)).trans_eq (by dsimp only [K_scale]; ring)
    have hS_nn : 0 ≤ SupS ω := sup'_range_abs_nonneg M _
    have hp1 := Real.rpow_le_rpow (maxGridError_nonneg l r f g w₀ μ x₀ T M B X ω) hE_le hp_pos.le
    rw [Real.mul_rpow hK_nn (add_nonneg (mul_nonneg hC_det_nn hdt_nn) hS_nn)] at hp1
    exact hp1.trans ((mul_le_mul_of_nonneg_left
      (rpow_add_le_two_rpow_mul (mul_nonneg hC_det_nn hdt_nn) hS_nn hp_pos.le)
      (Real.rpow_nonneg hK_nn p)).trans_eq
      (by dsimp only [c₁, c₂]; rw [Real.mul_rpow zero_le_two hK_nn]; ring))
  have hdom : Integrable (fun ω ↦ c₁ + c₂ * (SupS ω) ^ p) P :=
    (integrable_const c₁).add (hSup_int.const_mul c₂)
  have hint_E : Integrable (fun ω ↦ (maxGridError l r f g w₀ μ x₀ T M B X ω) ^ p) P :=
    hdom.mono' (((measurable_id.pow_const p).comp_aemeasurable
      (aemeasurable_maxGridError hfg hw₀ μ T M hX)).aestronglyMeasurable)
      (hae_le.mono fun ω hω ↦ by
        rwa [Real.norm_of_nonneg
          (Real.rpow_nonneg (maxGridError_nonneg l r f g w₀ μ x₀ T M B X ω) p)])
  refine ⟨hint_E, ?_⟩
  have hmono := integral_mono_ae hint_E hdom hae_le
  have hdom_eq : ∫ ω, (c₁ + c₂ * (SupS ω) ^ p) ∂P = c₁ + c₂ * ∫ ω, (SupS ω) ^ p ∂P := by
    rw [integral_add (integrable_const c₁) (hSup_int.const_mul c₂), integral_const, probReal_univ,
      one_smul, integral_const_mul]
  rw [hdom_eq] at hmono
  have hsum_nn : 0 ≤ C_det ^ p + bdgConst p * L_H ^ p * (T : ℝ) ^ (p / 2) := by
    have hbdg := bdgConst_nonneg p; positivity
  have hconst_pow : (semiAnalyticErrorConst p l r f g w₀ T μ * dt) ^ p =
      c₂ * (C_det ^ p + bdgConst p * L_H ^ p * (T : ℝ) ^ (p / 2)) * dt ^ p := by
    rw [Real.mul_rpow (semiAnalyticErrorConst_nonneg p l r f g w₀ T μ) hdt_nn,
      semiAnalyticErrorConst_def]
    change (2 * (lampertiInvLipConst l r g : ℝ) * Real.exp (L_H * (T : ℝ)) *
        ((C_det ^ p + bdgConst p * L_H ^ p * (T : ℝ) ^ (p / 2)) ^ (1 / p))) ^ p * dt ^ p = _
    rw [show 2 * (lampertiInvLipConst l r g : ℝ) * Real.exp (L_H * (T : ℝ)) = 2 * K_scale by
        dsimp only [K_scale]; ring,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hsum_nn (1 / p)),
      ← Real.rpow_mul hsum_nn, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  exact hmono.trans ((add_le_add_right (mul_le_mul_of_nonneg_left hSup_bd
    (Real.rpow_nonneg (by positivity) p)) _).trans_eq
    ((by dsimp only [c₁, c₂]; rw [Real.mul_rpow hC_det_nn hdt_nn]; ring :
      c₁ + c₂ * (bdgConst p * L_H ^ p * (T : ℝ) ^ (p / 2) * dt ^ p) =
        c₂ * (C_det ^ p + bdgConst p * L_H ^ p * (T : ℝ) ^ (p / 2)) * dt ^ p).trans
      hconst_pow.symm))

/-- $L^1(P)$ integrability of $\sup_{m \le M} |X_m^{\mathrm{LS}} - X(t_m)|^p$ for all $p \ge 1$ and
$M > 0$. -/
theorem integrable_semiAnalyticScheme_error_rpow {M : ℕ} (hM : 0 < M) (T : ℝ≥0)
    (hfg : IsLampertiCoeffs l r f g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r)
    (μ : ℝ) {x₀ : ℝ} {X : ℝ≥0 → Ω → ℝ} (hX : IsStrongSDESolution ℱ B P l r f g x₀ X)
    {p : ℝ} (hp : 1 ≤ p) :
    Integrable (fun ω ↦
      ((Finset.range (M + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩
        (fun m ↦ |semiAnalyticX l r f g w₀ μ x₀ T M B m ω - X (gridTime T M m) ω|)) ^ p) P :=
  (integrable_and_integral_maxGridError_rpow_le hM T hfg hw₀ μ hX hp).1

/-- **Order-1 strong $L^p(\Omega)$ convergence of the semi-analytic Lamperti-splitting scheme**:
for any strong solution $X$, $M > 0$, and $p \ge 1$,
$(\mathbb{E}[\sup_{m \le M} |X_m^{\mathrm{LS}} - X(t_m)|^p])^{1/p} \le
C(p, \Phi^{-1}, H, T, \mu)\,\Delta t$. -/
theorem semiAnalyticScheme_lp_error_le {M : ℕ} (hM : 0 < M) (T : ℝ≥0)
    (hfg : IsLampertiCoeffs l r f g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r)
    (μ : ℝ) {x₀ : ℝ} {X : ℝ≥0 → Ω → ℝ} (hX : IsStrongSDESolution ℱ B P l r f g x₀ X)
    {p : ℝ} (hp : 1 ≤ p) :
    (∫ ω, ((Finset.range (M + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩
      (fun m ↦ |semiAnalyticX l r f g w₀ μ x₀ T M B m ω - X (gridTime T M m) ω|)) ^ p ∂P) ^
        (1 / p) ≤
      semiAnalyticErrorConst p l r f g w₀ T μ * (gridStep T M : ℝ) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hint_nn : 0 ≤ ∫ ω, (maxGridError l r f g w₀ μ x₀ T M B X ω) ^ p ∂P :=
    integral_nonneg fun ω ↦ Real.rpow_nonneg (maxGridError_nonneg l r f g w₀ μ x₀ T M B X ω) p
  have hRHS_nn : 0 ≤ semiAnalyticErrorConst p l r f g w₀ T μ * (gridStep T M : ℝ) :=
    mul_nonneg (semiAnalyticErrorConst_nonneg p l r f g w₀ T μ) (gridStep T M).coe_nonneg
  have hmom := (integrable_and_integral_maxGridError_rpow_le hM T hfg hw₀ μ hX hp).2
  have hrpow := Real.rpow_le_rpow hint_nn hmom (one_div_pos.mpr hp_pos).le
  rwa [← Real.rpow_mul hRHS_nn, mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hrpow

/-- Specialization of `semiAnalyticScheme_lp_error_le` to `exactSolution` driven by an
everywhere-continuous filtered Brownian motion. -/
theorem semiAnalyticScheme_lp_error_exactSolution_le {M : ℕ} (hM : 0 < M) (T : ℝ≥0)
    (hfg : IsLampertiCoeffs l r f g) {w₀ x₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) (hx₀ : x₀ ∈ Ioo l r)
    (μ : ℝ) (hB : IsFilteredPreBrownianReal ℱ B P) (hBc : ∀ ω, Continuous (fun t ↦ B t ω))
    {p : ℝ} (hp : 1 ≤ p) :
    (∫ ω, ((Finset.range (M + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩
      (fun m ↦ |semiAnalyticX l r f g w₀ μ x₀ T M B m ω -
        exactSolution l r f g w₀ x₀ B (gridTime T M m) ω|)) ^ p ∂P) ^ (1 / p) ≤
      semiAnalyticErrorConst p l r f g w₀ T μ * (gridStep T M : ℝ) :=
  semiAnalyticScheme_lp_error_le hM T hfg hw₀ μ
    (isStrongSDESolution_exactSolution hfg hw₀ hx₀ hB hBc) hp

/-- **Almost-sure pathwise convergence of order $1 - \varepsilon$**: for any strong solution $X$,
$T > 0$, and $\varepsilon > 0$, there exists $\zeta_\varepsilon \ge 0$ with
$\mathbb{E}[|\zeta_\varepsilon|^p] < \infty$ for all $p \ge 1$ such that, almost surely for all
$M \ge 1$,
$\sup_{m \le M} |X_m^{\mathrm{LS}} - X(t_m)| \le \zeta_\varepsilon\,\Delta t^{1-\varepsilon}$. -/
theorem semiAnalyticScheme_ae_conv {T : ℝ≥0} (hT : 0 < T)
    (hfg : IsLampertiCoeffs l r f g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r)
    (μ : ℝ) {x₀ : ℝ} {X : ℝ≥0 → Ω → ℝ} (hX : IsStrongSDESolution ℱ B P l r f g x₀ X)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ζ : Ω → ℝ, (∀ ω, 0 ≤ ζ ω) ∧
      (∀ p : ℝ, 1 ≤ p → Integrable (fun ω ↦ |ζ ω| ^ p) P) ∧
      ∀ᵐ ω ∂P, ∀ M : ℕ, 0 < M →
        (Finset.range (M + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩
          (fun m ↦ |semiAnalyticX l r f g w₀ μ x₀ T M B m ω - X (gridTime T M m) ω|) ≤
          ζ ω * (gridStep T M : ℝ) ^ (1 - ε) := by
  have := (hX.isItoProcess.isFilteredPreBrownian.hasLaw_eval 0).isProbabilityMeasure
  let E (M : ℕ) (ω : Ω) : ℝ := maxGridError l r f g w₀ μ x₀ T M B X ω
  have hE_rate : ∀ p : ℝ, 1 ≤ p → ∃ C ≥ 0, ∀ M ≥ 1,
      (∫ ω, (E M ω) ^ p ∂P) ^ (1 / p) ≤ C * ((T : ℝ) / (M : ℝ)) ^ (1 : ℝ) ∧
        Integrable (fun ω ↦ (E M ω) ^ p) P := fun p hp ↦
    ⟨semiAnalyticErrorConst p l r f g w₀ T μ,
      semiAnalyticErrorConst_nonneg p l r f g w₀ T μ, fun M hM ↦ by
        have hM_pos : 0 < M := Nat.succ_le_iff.mp hM
        rw [Real.rpow_one, show (T : ℝ) / (M : ℝ) = (gridStep T M : ℝ) by
          rw [gridStep_def, NNReal.coe_div, NNReal.coe_natCast]]
        exact ⟨semiAnalyticScheme_lp_error_le hM_pos T hfg hw₀ μ hX hp,
          integrable_semiAnalyticScheme_error_rpow hM_pos T hfg hw₀ μ hX hp⟩⟩
  obtain ⟨ζ, hζ_nn, hζ_int, hζ_ae⟩ := exists_ae_bound_of_lp_rate (NNReal.coe_pos.mpr hT)
    zero_lt_one le_rfl (fun M _ ω ↦ maxGridError_nonneg l r f g w₀ μ x₀ T M B X ω)
    (fun M _ ↦ aemeasurable_maxGridError hfg hw₀ μ T M hX) hE_rate hε
  refine ⟨ζ, hζ_nn, hζ_int, hζ_ae.mono fun ω hω M hM ↦ ?_⟩
  rw [gridStep_def, NNReal.coe_div, NNReal.coe_natCast]; exact hω M (Nat.succ_le_of_lt hM)

/-- Specialization of `semiAnalyticScheme_ae_conv` to `exactSolution` driven by an
everywhere-continuous filtered Brownian motion. -/
theorem semiAnalyticScheme_ae_conv_exactSolution {T : ℝ≥0} (hT : 0 < T)
    (hfg : IsLampertiCoeffs l r f g) {w₀ x₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) (hx₀ : x₀ ∈ Ioo l r)
    (μ : ℝ) (hB : IsFilteredPreBrownianReal ℱ B P) (hBc : ∀ ω, Continuous (fun t ↦ B t ω))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ζ : Ω → ℝ, (∀ ω, 0 ≤ ζ ω) ∧
      (∀ p : ℝ, 1 ≤ p → Integrable (fun ω ↦ |ζ ω| ^ p) P) ∧
      ∀ᵐ ω ∂P, ∀ M : ℕ, 0 < M →
        (Finset.range (M + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩
          (fun m ↦ |semiAnalyticX l r f g w₀ μ x₀ T M B m ω -
            exactSolution l r f g w₀ x₀ B (gridTime T M m) ω|) ≤
          ζ ω * (gridStep T M : ℝ) ^ (1 - ε) :=
  semiAnalyticScheme_ae_conv hT hfg hw₀ μ
    (isStrongSDESolution_exactSolution hfg hw₀ hx₀ hB hBc) hε

end StochasticConvergence

end Papers.arxiv_2308_04075

end
end
