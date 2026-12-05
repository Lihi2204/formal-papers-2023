module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dingcheng Luo, Thomas O'Leary-Roseberry,
   Peng Chen, Omar Ghattas, "Efficient PDE-Constrained optimization under high-dimensional
   uncertainty using derivative-informed neural operators", arXiv:2305.20053 (v1),
   https://arxiv.org/abs/2305.20053. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.BoxProjection.MaxSmoothing
public import PaperLib.Probability.Decision.RiskMeasure
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv

/-!
# PDE-Constrained Optimization Under Uncertainty Background

Section 2 (`\label{section:ouu}`, `sections/ouu_background.tex`) of Dingcheng Luo,
Thomas O'Leary-Roseberry, Peng Chen, and Omar Ghattas, `arXiv:2305.20053v1`, formalized under
standard Lean axioms.

## Main declarations & source correspondence

* `\label{eq:pde}`, `\label{eq:ouu}`: `IsWellPosedPDE`, `ouuCost`.
* `\label{eq:VaR}`, `\label{eq:CVaR}`, `\label{eq:CVaR_ouu}`: `meanRisk`, `varRisk`, `cvarRisk`,
  `cvarTailIndicator`, `cvarRockafellarCost`, `cvarRisk_zero_eq_meanRisk`,
  `tendsto_cvarRisk_essSup`, `isLeast_cvarRockafellarCost`,
  `isMinOn_cvarCost_iff_isMinOn_cvarRockafellarCost`, `cvarTailIndicator_eq_cvarRisk`,
  `cvarTailIndicator_ne_cvarRisk_gaussian_zero_control`,
  `isMinOn_cvarTailIndicator_gaussian_zero_control`, `smoothedPosPart`,
  `contDiff_two_smoothedPosPart`, `isMaxZeroSmoothingWith_smoothedPosPart`, `smoothedCvarCost`,
  `cvarRisk_sub_smoothedCvarCost_varRisk_mem_Icc`.
* `\label{eq:saa}`, `\label{eq:ouu_saa}`, `\label{eq:CVaR_saa_ouu}`: `saaMeanRisk`, `saaMeanCost`,
  `saaSmoothedCvarCost`, `integral_saaMeanRisk_eq_meanRisk`, `saaMeanRisk_eq_meanRisk_empirical`,
  `saaSmoothedCvarCost_eq_smoothedCvarCost_empirical`.
* `\label{eq:ouu_risk_gradient}`, `\label{eq:ouu_qoi_gradient}`: `expectationShapedRisk`,
  `hasFDerivAt_expectationShapedRisk`, `saaShapedRisk`, `hasFDerivAt_saaShapedRisk`,
  `fderiv_pde_solution_eq`, `exists_hasStrictFDerivAt_implicit_pde_solution`,
  `IsWellPosedPDE.hasStrictFDerivAt_solution`, `adjointState`, `existsUnique_adjointState`,
  `adjointState_eq_neg_adjoint_symm`, `adjoint_qoi_gradient_apply`, `fderiv_qoi_eq_adjoint_apply`,
  `IsWellPosedPDE.fderiv_qoi_eq_adjoint_apply`.

## Formalization Notes

In `arXiv:2305.20053v1` (`\label{eq:CVaR}` vs. `\label{eq:CVaR_ouu}`), `cvarTailIndicator` equals
`cvarRisk` when $\nu_m(Q(u(\cdot, z)) \le \mathrm{VaR}_\beta[Q](z)) = \beta$
(`cvarTailIndicator_eq_cvarRisk`), whereas at $z = 0$ under a Gaussian field
(`cvarTailIndicator_ne_cvarRisk_gaussian_zero_control`,
`isMinOn_cvarTailIndicator_gaussian_zero_control`) `cvarTailIndicator` attains minimum $0$ at
$z = 0$ while `cvarRisk` and the Rockafellar–Uryasev minimum equal $1$.
-/

public section
namespace Papers.arxiv_2305_20053
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology InnerProductSpace

/-! ### Abstract PDE Well-Posedness and OUU Cost -/

section PDEAndCost
variable {U M Z : Type*}
section WellPosed
variable [TopologicalSpace U] [AddCommMonoid U] [Module ℝ U]
/-- Well-posedness of $R(v, m, z) = 0$ with unique solution map $u : M \to Z \to U$. -/
def IsWellPosedPDE (R : U × M × Z → StrongDual ℝ U) (u : M → Z → U) : Prop :=
  ∀ m z v, R (v, m, z) = 0 ↔ v = u m z
/-- Equivalence characterization of `IsWellPosedPDE`. -/
@[simp, grind =] theorem isWellPosedPDE_iff {R : U × M × Z → StrongDual ℝ U} {u : M → Z → U} :
    IsWellPosedPDE R u ↔ ∀ m z v, R (v, m, z) = 0 ↔ v = u m z := by rfl
/-- The solution map $u(m, z)$ satisfies $R(u(m, z), m, z) = 0$. -/
theorem IsWellPosedPDE.residual_eq_zero {R : U × M × Z → StrongDual ℝ U} {u : M → Z → U}
    (h : IsWellPosedPDE R u) (m : M) (z : Z) : R (u m z, m, z) = 0 := (h m z (u m z)).mpr rfl
/-- Any state $v$ solving $R(v, m, z) = 0$ coincides with $u(m, z)$. -/
theorem IsWellPosedPDE.eq_of_residual_eq_zero {R : U × M × Z → StrongDual ℝ U} {u : M → Z → U}
    (h : IsWellPosedPDE R u) {m : M} {z : Z} {v : U} (hv : R (v, m, z) = 0) : v = u m z :=
  (h m z v).mp hv
end WellPosed
variable (ρ : (M → ℝ) → ℝ) (Q : U → ℝ) (u : M → Z → U) (P : Z → ℝ) (z : Z)
/-- Risk-regularized OUU objective $\mathcal{J}(z) = \rho(Q(u(\cdot, z))) + \mathcal{P}(z)$. -/
def ouuCost : ℝ := ρ (fun m ↦ Q (u m z)) + P z
/-- Definitional unfolding of `ouuCost`. -/
theorem ouuCost_def : ouuCost ρ Q u P = fun z ↦ ρ (fun m ↦ Q (u m z)) + P z := by rfl
/-- Pointwise evaluation of `ouuCost`. -/
@[simp, grind =] theorem ouuCost_apply : ouuCost ρ Q u P z = ρ (fun m ↦ Q (u m z)) + P z := by rfl
end PDEAndCost

/-! ### Mean, Quantile, and Superquantile Risk Measures -/

section RiskMeasures
variable {M Z U : Type*} [MeasurableSpace M]
section RiskDefs
variable (ν_m : Measure M) (β : ℝ) (Q : U → ℝ) (u : M → Z → U) (P : Z → ℝ) (z : Z) (t : ℝ)
/-- Risk-neutral mean performance $\rho_{\mathrm{Mean}}(Q)(z) = \int Q(u(m, z))\,d\nu_m$. -/
noncomputable def meanRisk : ℝ := ∫ m, Q (u m z) ∂ν_m
/-- Pointwise evaluation of `meanRisk`. -/
@[simp, grind =] theorem meanRisk_apply : meanRisk ν_m Q u z = ∫ m, Q (u m z) ∂ν_m := by rfl
/-- Value-at-Risk $\mathrm{VaR}_\beta[Q](z)$ of $m \mapsto Q(u(m, z))$ under $\nu_m$. -/
noncomputable def varRisk : ℝ := rvValueAtRisk ν_m β (fun m ↦ Q (u m z))
/-- Pointwise evaluation of `varRisk`. -/
@[simp, grind =] theorem varRisk_apply :
    varRisk ν_m β Q u z = rvValueAtRisk ν_m β (fun m ↦ Q (u m z)) := by rfl
/-- Conditional Value-at-Risk (superquantile) $\mathrm{CVaR}_\beta[Q](z)$ under $\nu_m$. -/
noncomputable def cvarRisk : ℝ := rvExpectedShortfall ν_m β (fun m ↦ Q (u m z))
/-- Pointwise evaluation of `cvarRisk`. -/
@[simp, grind =] theorem cvarRisk_apply :
    cvarRisk ν_m β Q u z = rvExpectedShortfall ν_m β (fun m ↦ Q (u m z)) := by rfl
/-- Strict-tail indicator integral $(1 - \beta)^{-1}\int_{Q > \mathrm{VaR}_\beta} Q\,d\nu_m$. -/
noncomputable def cvarTailIndicator : ℝ :=
  (1 - β)⁻¹ * ∫ m in {m | varRisk ν_m β Q u z < Q (u m z)}, Q (u m z) ∂ν_m
/-- Pointwise evaluation of `cvarTailIndicator`. -/
@[simp, grind =] theorem cvarTailIndicator_apply : cvarTailIndicator ν_m β Q u z =
    (1 - β)⁻¹ * ∫ m in {m | varRisk ν_m β Q u z < Q (u m z)}, Q (u m z) ∂ν_m := by rfl
/-- Rockafellar–Uryasev auxiliary CVaR OUU cost functional. -/
noncomputable def cvarRockafellarCost : ℝ :=
  t + (1 - β)⁻¹ * ∫ m, max (Q (u m z) - t) 0 ∂ν_m + P z
/-- Pointwise evaluation of `cvarRockafellarCost`. -/
@[simp, grind =] theorem cvarRockafellarCost_apply : cvarRockafellarCost ν_m β Q u P z t =
    t + (1 - β)⁻¹ * ∫ m, max (Q (u m z) - t) 0 ∂ν_m + P z := by rfl
end RiskDefs
private lemma integrable_id_map_qoi {ν_m : Measure M} {g : M → ℝ} (hint : Integrable g ν_m) :
    Integrable id (ν_m.map g) :=
  (integrable_map_measure aestronglyMeasurable_id hint.aemeasurable).mpr hint
private lemma cvarRockafellarCost_eq_obj {ν_m : Measure M} {Q : U → ℝ} {u : M → Z → U} {z : Z}
    (hint : Integrable (fun m ↦ Q (u m z)) ν_m) (β : ℝ) (P : Z → ℝ) (t : ℝ) :
    cvarRockafellarCost ν_m β Q u P z t =
      rockafellarUryasevObj (ν_m.map (fun m ↦ Q (u m z))) β t + P z := by
  rw [cvarRockafellarCost_apply, rockafellarUryasevObj_apply,
    integral_map hint.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
section ProbRiskProps
variable {ν_m : Measure M} [IsProbabilityMeasure ν_m] {Q : U → ℝ} {u : M → Z → U}
private lemma isProb_map_qoi {g : M → ℝ} (hg : AEMeasurable g ν_m) :
    IsProbabilityMeasure (ν_m.map g) := (Measure.isProbabilityMeasure_map_iff hg).mpr ‹_›
private lemma cvarRockafellarCost_varRisk {β : ℝ} (hβ : β ∈ Ioo 0 1) (P : Z → ℝ) {z : Z}
    (hint : Integrable (fun m ↦ Q (u m z)) ν_m) :
    cvarRockafellarCost ν_m β Q u P z (varRisk ν_m β Q u z) =
      ouuCost (rvExpectedShortfall ν_m β) Q u P z := by
  let _ := isProb_map_qoi hint.aemeasurable
  rw [cvarRockafellarCost_eq_obj hint, varRisk_apply, rvValueAtRisk_apply,
    rockafellarUryasevObj_valueAtRisk (integrable_id_map_qoi hint) hβ, ouuCost_apply,
    rvExpectedShortfall_apply]
private lemma ouuCost_le_cvarRockafellarCost {β : ℝ} (hβ : β ∈ Ioo 0 1) (P : Z → ℝ) {z : Z}
    (hint : Integrable (fun m ↦ Q (u m z)) ν_m) (t : ℝ) :
    ouuCost (rvExpectedShortfall ν_m β) Q u P z ≤ cvarRockafellarCost ν_m β Q u P z t := by
  let _ := isProb_map_qoi hint.aemeasurable
  rw [cvarRockafellarCost_eq_obj hint, ouuCost_apply, rvExpectedShortfall_apply]
  exact add_le_add_left (expectedShortfall_le_rockafellarUryasevObj (integrable_id_map_qoi hint)
    hβ t) (P z)
/-- At $\beta = 0$, the superquantile `cvarRisk` coincides with `meanRisk`. -/
theorem cvarRisk_zero_eq_meanRisk {z : Z} (hint : Integrable (fun m ↦ Q (u m z)) ν_m) :
    cvarRisk ν_m 0 Q u z = meanRisk ν_m Q u z := by
  let _ := isProb_map_qoi hint.aemeasurable
  rw [cvarRisk_apply, rvExpectedShortfall_apply, expectedShortfall_zero,
    integral_map hint.aemeasurable (f := fun x : ℝ ↦ x) aestronglyMeasurable_id, meanRisk_apply]
/-- As a function of $\beta$, `cvarRisk` is nondecreasing on $[0, 1)$. -/
theorem monotoneOn_cvarRisk {z : Z} (hint : Integrable (fun m ↦ Q (u m z)) ν_m) :
    MonotoneOn (fun β ↦ cvarRisk ν_m β Q u z) (Ico 0 1) := by
  let _ := isProb_map_qoi hint.aemeasurable
  simp only [cvarRisk_apply, rvExpectedShortfall_apply]
  exact monotoneOn_expectedShortfall (integrable_id_map_qoi hint)
/-- For $\beta \in [0, 1)$, `cvarRisk` is at least the risk-neutral expectation `meanRisk`. -/
theorem meanRisk_le_cvarRisk {β : ℝ} (hβ : β ∈ Ico 0 1) {z : Z}
    (hint : Integrable (fun m ↦ Q (u m z)) ν_m) : meanRisk ν_m Q u z ≤ cvarRisk ν_m β Q u z :=
  cvarRisk_zero_eq_meanRisk hint ▸ monotoneOn_cvarRisk hint ⟨le_rfl, zero_lt_one⟩ hβ hβ.1
/-- For $\beta \in (0, 1)$, Value-at-Risk `varRisk` never exceeds `cvarRisk`. -/
theorem varRisk_le_cvarRisk {β : ℝ} (hβ : β ∈ Ioo 0 1) {z : Z}
    (hint : Integrable (fun m ↦ Q (u m z)) ν_m) : varRisk ν_m β Q u z ≤ cvarRisk ν_m β Q u z := by
  let _ := isProb_map_qoi hint.aemeasurable
  rw [varRisk_apply, cvarRisk_apply, rvValueAtRisk_apply, rvExpectedShortfall_apply]
  exact valueAtRisk_le_expectedShortfall (integrable_id_map_qoi hint) hβ
/-- Convergence of `cvarRisk` to $\mathrm{ess\,sup}_{\nu_m} Q(u(\cdot, z))$ as $\beta \to 1^-$. -/
theorem tendsto_cvarRisk_essSup {z : Z} (hmeas : Measurable (fun m ↦ Q (u m z)))
    (hbdd : ∃ B : ℝ, ∀ᵐ m ∂ν_m, |Q (u m z)| ≤ B) :
    Tendsto (fun β ↦ cvarRisk ν_m β Q u z) (𝓝[<] 1) (𝓝 (essSup (fun m ↦ Q (u m z)) ν_m)) := by
  rcases hbdd with ⟨B, hB⟩; set X : M → ℝ := fun m ↦ Q (u m z); set S : ℝ := essSup X ν_m
  have hint : Integrable X ν_m := Integrable.of_bound hmeas.aestronglyMeasurable B hB
  have hae_le : X ≤ᵐ[ν_m] fun _ ↦ S := ae_le_essSup ⟨B, hB.mono fun _ hm ↦ (abs_le.mp hm).2⟩
  have hb_low : BddBelow {c : ℝ | ν_m {m | c < X m} = 0} := ⟨-B, fun c hc ↦ by
    have hc0 : ν_m {m | ¬X m ≤ c} = 0 := by simpa only [Set.mem_ofPred_eq, not_le] using hc
    rcases (hB.and (ae_iff.mpr hc0)).exists with ⟨_, hm1, hm2⟩; exact (abs_le.mp hm1).1.trans hm2⟩
  let _ : IsProbabilityMeasure (ν_m.map X) := isProb_map_qoi hmeas.aemeasurable
  rw [tendsto_order]; refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have hpos : ν_m {m | a < X m} ≠ 0 := fun h0 ↦
      ha.not_ge ((essSup_eq_sInf ν_m X).trans_le (csInf_le hb_low h0))
    have hreal_pos : 0 < (ν_m.map X).real (Ioi a) := ENNReal.toReal_pos
      (by rwa [Measure.map_apply hmeas measurableSet_Ioi]) (measure_ne_top _ _)
    have hcdf_lt : cdf (ν_m.map X) a < 1 := by
      linarith [Measure.measureReal_Ioi_eq_one_sub_cdf (ν_m.map X) a]
    filter_upwards [Ioo_mem_nhdsLT (max_lt zero_lt_one hcdf_lt)] with β hβ
    have hβ01 : β ∈ Ioo 0 1 := ⟨lt_of_le_of_lt (le_max_left _ _) hβ.1, hβ.2⟩
    refine (?_ : a < varRisk ν_m β Q u z).trans_le (varRisk_le_cvarRisk hβ01 hint)
    rw [varRisk_apply, rvValueAtRisk_apply, valueAtRisk_apply,
      Measure.lt_quantile_iff _ hβ01.1 hβ01.2]
    exact lt_of_le_of_lt (le_max_right _ _) hβ.1
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with β hβ
    rw [cvarRisk_apply]
    exact ((rvExpectedShortfall_mono_ae hβ hint (integrable_const S) hae_le).trans_eq
      (rvExpectedShortfall_const hβ S)).trans_lt hb
/-- Pointwise Rockafellar–Uryasev variational characterization of the CVaR OUU cost. -/
theorem isLeast_cvarRockafellarCost {β : ℝ} (hβ : β ∈ Ioo 0 1) (P : Z → ℝ) {z : Z}
    (hint : Integrable (fun m ↦ Q (u m z)) ν_m) :
    IsLeast (range (cvarRockafellarCost ν_m β Q u P z))
      (ouuCost (rvExpectedShortfall ν_m β) Q u P z) :=
  ⟨⟨varRisk ν_m β Q u z, cvarRockafellarCost_varRisk hβ P hint⟩, by
    rintro _ ⟨t, rfl⟩; exact ouuCost_le_cvarRockafellarCost hβ P hint t⟩
/-- Joint minimizers of `cvarRockafellarCost` on $Z_{\mathrm{ad}} \times \mathbb{R}$ project to
minimizers of the CVaR OUU cost on $Z_{\mathrm{ad}}$ with equal optimal value. -/
theorem isMinOn_cvarCost_of_isMinOn_cvarRockafellarCost {β : ℝ} (hβ : β ∈ Ioo 0 1) {P : Z → ℝ}
    {Z_ad : Set Z} (hint : ∀ z ∈ Z_ad, Integrable (fun m ↦ Q (u m z)) ν_m) {z₀ : Z}
    (hz₀ : z₀ ∈ Z_ad) {t₀ : ℝ} (hmin : IsMinOn (Function.uncurry (cvarRockafellarCost ν_m β Q u P))
      (Z_ad ×ˢ univ) (z₀, t₀)) :
    IsMinOn (ouuCost (rvExpectedShortfall ν_m β) Q u P) Z_ad z₀ ∧
      cvarRockafellarCost ν_m β Q u P z₀ t₀ = ouuCost (rvExpectedShortfall ν_m β) Q u P z₀ := by
  have hlo := ouuCost_le_cvarRockafellarCost hβ P (hint z₀ hz₀) t₀
  have hup : ∀ z ∈ Z_ad, cvarRockafellarCost ν_m β Q u P z₀ t₀ ≤
      ouuCost (rvExpectedShortfall ν_m β) Q u P z := fun z hz ↦
    (hmin (mk_mem_prod hz (mem_univ (varRisk ν_m β Q u z))) : cvarRockafellarCost ν_m β Q u P z₀ t₀
      ≤ cvarRockafellarCost ν_m β Q u P z (varRisk ν_m β Q u z)).trans_eq
      (cvarRockafellarCost_varRisk hβ P (hint z hz))
  exact ⟨fun z hz ↦ hlo.trans (hup z hz), le_antisymm (hup z₀ hz₀) hlo⟩
/-- Equivalence between minimizing the CVaR OUU cost on $Z_{\mathrm{ad}}$ and jointly minimizing
`cvarRockafellarCost` on $Z_{\mathrm{ad}} \times \mathbb{R}$. -/
theorem isMinOn_cvarCost_iff_isMinOn_cvarRockafellarCost {β : ℝ} (hβ : β ∈ Ioo 0 1) {P : Z → ℝ}
    {Z_ad : Set Z} (hint : ∀ z ∈ Z_ad, Integrable (fun m ↦ Q (u m z)) ν_m) {z₀ : Z}
    (hz₀ : z₀ ∈ Z_ad) :
    IsMinOn (ouuCost (rvExpectedShortfall ν_m β) Q u P) Z_ad z₀ ↔
      IsMinOn (Function.uncurry (cvarRockafellarCost ν_m β Q u P)) (Z_ad ×ˢ univ)
        (z₀, varRisk ν_m β Q u z₀) :=
  ⟨fun hmin ⟨z, t⟩ ⟨hz, _⟩ ↦ (cvarRockafellarCost_varRisk hβ P (hint z₀ hz₀)).trans_le
    ((hmin hz).trans (ouuCost_le_cvarRockafellarCost hβ P (hint z hz) t)),
    fun hmin ↦ (isMinOn_cvarCost_of_isMinOn_cvarRockafellarCost hβ hint hz₀ hmin).1⟩
/-- `cvarTailIndicator` equals `cvarRisk` when $\nu_m(Q \le \mathrm{VaR}_\beta) = \beta$. -/
theorem cvarTailIndicator_eq_cvarRisk {β : ℝ} (hβ : β ∈ Ioo 0 1) {z : Z}
    (hint : Integrable (fun m ↦ Q (u m z)) ν_m)
    (hcdf : ν_m.real {m | Q (u m z) ≤ varRisk ν_m β Q u z} = β) :
    cvarTailIndicator ν_m β Q u z = cvarRisk ν_m β Q u z := by
  set X : M → ℝ := fun m ↦ Q (u m z); set q : ℝ := varRisk ν_m β Q u z; set S := {m | q < X m}
  have hS_null : NullMeasurableSet S ν_m := hint.aemeasurable.nullMeasurable measurableSet_Ioi
  have hS_real : ν_m.real S = 1 - β := by
    have h := measureReal_add_measureReal_compl₀ (μ := ν_m) hS_null
    have hu : ν_m.real univ = 1 := by simp [Measure.real]
    rw [show Sᶜ = {m | X m ≤ q} by ext; simp [S], hcdf, hu] at h; linarith
  have hind : (fun m ↦ max (X m - q) 0) = S.indicator (fun m ↦ X m - q) := by
    ext m; by_cases hm : q < X m
    · rw [indicator_of_mem hm, max_eq_left (sub_nonneg.mpr hm.le)]
    · rw [indicator_of_notMem hm, max_eq_right (sub_nonpos.mpr (not_lt.mp hm))]
  have hrock := cvarRockafellarCost_varRisk hβ (fun _ ↦ 0) hint
  simp only [cvarRockafellarCost_apply, ouuCost_apply, add_zero, ← cvarRisk_apply] at hrock
  rw [cvarTailIndicator_apply, ← hrock, hind, integral_indicator₀ hS_null,
    integral_sub hint.integrableOn (integrableOn_const (measure_ne_top _ _)), setIntegral_const,
    smul_eq_mul, hS_real, mul_sub, inv_mul_cancel_left₀ (sub_pos.mpr hβ.2).ne', add_sub_cancel]
end ProbRiskProps
end RiskMeasures
/-- Gaussian PDE OUU counterexample at $z = 0$ separating `cvarTailIndicator` from `cvarRisk`. -/
theorem cvarTailIndicator_ne_cvarRisk_gaussian_zero_control :
    let ν_m := gaussianReal 0 1
    let R : ℝ × ℝ × ℝ → StrongDual ℝ ℝ :=
      fun p ↦ (Real.exp p.2.1 * p.1 - p.2.2) • ContinuousLinearMap.id ℝ ℝ
    let u : ℝ → ℝ → ℝ := fun m z ↦ Real.exp (-m) * z; let Q : ℝ → ℝ := fun v ↦ (v - 1) ^ 2
    (0 : ℝ) ∈ Icc (-4 : ℝ) 4 ∧ IsWellPosedPDE R u ∧ cvarTailIndicator ν_m (1 / 2) Q u 0 = 0 ∧
      cvarRisk ν_m (1 / 2) Q u 0 = 1 ∧
      IsLeast (range (cvarRockafellarCost ν_m (1 / 2) Q u 0 0)) 1 := by
  intro ν_m R u Q; have hQoI_pt : ∀ m, Q (u m 0) = 1 := fun m ↦ by simp [Q, u]
  have hQoI : (fun m ↦ Q (u m 0)) = fun _ : ℝ ↦ (1 : ℝ) := funext hQoI_pt
  have hβ : (1 / 2 : ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
  have hWP : IsWellPosedPDE R u := isWellPosedPDE_iff.mpr fun m z v ↦ ⟨fun h0 ↦ by
    have hv : Real.exp m * v - z = 0 := by simpa [R] using DFunLike.congr_fun h0 1
    simpa [u, ← mul_assoc, ← Real.exp_add] using congrArg (Real.exp (-m) * ·) (sub_eq_zero.mp hv),
    by rintro rfl; simp [R, u, ← mul_assoc, ← Real.exp_add]⟩
  have hvar : varRisk ν_m (1 / 2) Q u 0 = 1 := by
    rw [varRisk_apply, hQoI, rvValueAtRisk_apply, valueAtRisk_apply, Measure.map_const ν_m (1 : ℝ),
      measure_univ, one_smul]
    exact mem_singleton_iff.mp (ordConnected_singleton.quantile_mem (by simp) hβ.1 hβ.2)
  have hcvar : cvarRisk ν_m (1 / 2) Q u 0 = 1 := by
    rw [cvarRisk_apply, hQoI, rvExpectedShortfall_const hβ 1]
  have hl := isLeast_cvarRockafellarCost (ν_m := ν_m) hβ (0 : ℝ → ℝ) (z := 0)
    (by rw [hQoI]; exact integrable_const 1)
  rw [ouuCost_apply, ← cvarRisk_apply, hcvar, Pi.zero_apply, add_zero] at hl
  exact ⟨by norm_num, hWP, by rw [cvarTailIndicator_apply, hvar]; simp [hQoI_pt], hcvar, hl⟩
/-- On the Gaussian PDE counterexample, $z = 0$ minimizes the strict-tail indicator OUU cost on
$[-4, 4]$ with optimal value $0$. -/
theorem isMinOn_cvarTailIndicator_gaussian_zero_control :
    let ν_m := gaussianReal 0 1
    let u : ℝ → ℝ → ℝ := fun m z ↦ Real.exp (-m) * z; let Q : ℝ → ℝ := fun v ↦ (v - 1) ^ 2
    IsMinOn (ouuCost (fun g ↦ cvarTailIndicator ν_m (1 / 2) id (fun m (_ : Unit) ↦ g m) ())
      Q u 0) (Icc (-4 : ℝ) 4) 0 := by
  intro ν_m u Q z _
  change cvarTailIndicator ν_m (1 / 2) Q u 0 + (0 : ℝ → ℝ) 0 ≤
    cvarTailIndicator ν_m (1 / 2) Q u z + (0 : ℝ → ℝ) z
  rw [cvarTailIndicator_ne_cvarRisk_gaussian_zero_control.2.2.1, Pi.zero_apply, add_zero,
    cvarTailIndicator_apply, Pi.zero_apply, add_zero]
  exact mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _)

/-! ### Kouri–Surowiec $C^2$ Quartic Positive-Part Smoothing -/

section SmoothedPosPart
/-- Kouri–Surowiec piecewise quartic $C^2$ smoothing $(x)_\varepsilon^+$ of $\max(x, 0)$. -/
noncomputable def smoothedPosPart (ε x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else if x < ε then x ^ 3 / ε ^ 2 - x ^ 4 / (2 * ε ^ 3) else x - ε / 2
/-- Pointwise evaluation of `smoothedPosPart`. -/
@[simp, grind =] theorem smoothedPosPart_apply (ε x : ℝ) : smoothedPosPart ε x =
    if x ≤ 0 then 0 else if x < ε then x ^ 3 / ε ^ 2 - x ^ 4 / (2 * ε ^ 3) else x - ε / 2 := by
  rfl
private noncomputable def smoothedPosPartDeriv (ε x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else if x < ε then 3 * x ^ 2 / ε ^ 2 - 2 * x ^ 3 / ε ^ 3 else 1
private noncomputable def smoothedPosPartSecondDeriv (ε x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else if x < ε then 6 * x / ε ^ 2 - 6 * x ^ 2 / ε ^ 3 else 0
private lemma hasDerivAt_if_le {f g f' g' : ℝ → ℝ} {a : ℝ} (hfg : f a = g a) (hd : f' a = g' a)
    (hf : ∀ x ≤ a, HasDerivAt f (f' x) x) (hg : ∀ x, a ≤ x → HasDerivAt g (g' x) x) (t : ℝ) :
    HasDerivAt (fun x ↦ if x ≤ a then f x else g x) (if t ≤ a then f' t else g' t) t := by
  rcases lt_trichotomy t a with hlt | rfl | hgt
  · rw [ite_eq_left hlt.le]; exact (hf t hlt.le).congr_of_eventuallyEq
      (by filter_upwards [Iio_mem_nhds hlt] with r hr; exact ite_eq_left hr.le)
  · rw [ite_eq_left le_rfl, hasDerivAt_iff_tendsto_slope_left_right]
    refine ⟨((hasDerivAt_iff_tendsto_slope_left_right.mp (hf t le_rfl)).1).congr'
        (by filter_upwards [self_mem_nhdsWithin (s := Iio t)] with r hr
            simp [slope, ite_eq_left hr.le]),
      ((hasDerivAt_iff_tendsto_slope_left_right.mp ((hg t le_rfl).congr_deriv hd.symm)).2).congr'
        (by filter_upwards [self_mem_nhdsWithin (s := Ioi t)] with r hr
            simp [slope, ite_eq_right (not_le.mpr hr), hfg])⟩
  · rw [ite_eq_right (not_le.mpr hgt)]; exact (hg t hgt.le).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hgt] with r hr; exact ite_eq_right (not_le.mpr hr))
private lemma if_lt_eq_if_le (ε : ℝ) (f g : ℝ → ℝ) (hfg : f ε = g ε) (x : ℝ) :
    (if x < ε then f x else g x) = if x ≤ ε then f x else g x := by
  rcases lt_trichotomy x ε with h | rfl | h
  · rw [ite_eq_left h, ite_eq_left h.le]
  · rw [ite_eq_right (lt_irrefl _), ite_eq_left le_rfl, hfg]
  · rw [ite_eq_right (not_lt_of_gt h), ite_eq_right (not_le_of_gt h)]
private lemma hasDerivAt_three_piece {ε : ℝ} (hε : 0 < ε) (f g f' g' : ℝ → ℝ)
    (hf0 : f 0 = 0) (hf'0 : f' 0 = 0) (hfε : f ε = g ε) (hf'ε : f' ε = g' ε)
    (hf : ∀ r, HasDerivAt f (f' r) r) (hg : ∀ r, HasDerivAt g (g' r) r) (x : ℝ) :
    HasDerivAt (fun r ↦ if r ≤ 0 then 0 else if r < ε then f r else g r)
      (if x ≤ 0 then 0 else if x < ε then f' x else g' x) x := by
  simp only [if_lt_eq_if_le ε f g hfε, if_lt_eq_if_le ε f' g' hf'ε]
  have hr := hasDerivAt_if_le (a := ε) hfε hf'ε (fun r _ ↦ hf r) (fun r _ ↦ hg r)
  exact hasDerivAt_if_le (a := 0) (by rw [ite_eq_left hε.le, hf0])
    (by rw [ite_eq_left hε.le, hf'0]) (fun r _ ↦ hasDerivAt_const r 0) (fun r _ ↦ hr r) x
private lemma hasDerivAt_smoothedPosPart_aux {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (smoothedPosPart ε) (smoothedPosPartDeriv ε x) x := by
  rw [funext (smoothedPosPart_apply ε), smoothedPosPartDeriv]
  refine hasDerivAt_three_piece hε (fun t ↦ t ^ 3 / ε ^ 2 - t ^ 4 / (2 * ε ^ 3))
    (fun t ↦ t - ε / 2) (fun t ↦ 3 * t ^ 2 / ε ^ 2 - 2 * t ^ 3 / ε ^ 3) (fun _ ↦ 1)
    (by ring) (by ring) (by field_simp [hε.ne']) (by field_simp [hε.ne']; norm_num)
    (fun r ↦ ?_) (fun r ↦ (hasDerivAt_id' r).sub_const (ε / 2)) x
  have h := ((hasDerivAt_pow 3 r).div_const (ε ^ 2)).sub
    ((hasDerivAt_pow 4 r).div_const (2 * ε ^ 3))
  change HasDerivAt (fun t : ℝ ↦ t ^ 3 / ε ^ 2 - t ^ 4 / (2 * ε ^ 3)) _ r at h
  exact h.congr_deriv (by field_simp [hε.ne']; ring)
private lemma hasDerivAt_smoothedPosPartDeriv_aux {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (smoothedPosPartDeriv ε) (smoothedPosPartSecondDeriv ε x) x := by
  unfold smoothedPosPartDeriv smoothedPosPartSecondDeriv
  refine hasDerivAt_three_piece hε (fun t ↦ 3 * t ^ 2 / ε ^ 2 - 2 * t ^ 3 / ε ^ 3) (fun _ ↦ 1)
    (fun t ↦ 6 * t / ε ^ 2 - 6 * t ^ 2 / ε ^ 3) (fun _ ↦ 0) (by ring) (by ring)
    (by field_simp [hε.ne']; norm_num) (by field_simp [hε.ne']; ring)
    (fun r ↦ ?_) (fun r ↦ hasDerivAt_const r 1) x
  have h := (((hasDerivAt_pow 2 r).const_mul 3).div_const (ε ^ 2)).sub
    (((hasDerivAt_pow 3 r).const_mul 2).div_const (ε ^ 3))
  change HasDerivAt (fun t : ℝ ↦ 3 * t ^ 2 / ε ^ 2 - 2 * t ^ 3 / ε ^ 3) _ r at h
  exact h.congr_deriv (by field_simp [hε.ne']; ring)
/-- Explicit first derivative formula for `smoothedPosPart ε` when $\varepsilon > 0$. -/
theorem deriv_smoothedPosPart {ε : ℝ} (hε : 0 < ε) (x : ℝ) : deriv (smoothedPosPart ε) x =
    if x ≤ 0 then 0 else if x < ε then 3 * x ^ 2 / ε ^ 2 - 2 * x ^ 3 / ε ^ 3 else 1 :=
  (hasDerivAt_smoothedPosPart_aux hε x).deriv
/-- Explicit second derivative formula for `smoothedPosPart ε` when $\varepsilon > 0$. -/
theorem deriv_deriv_smoothedPosPart {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    deriv (deriv (smoothedPosPart ε)) x =
      if x ≤ 0 then 0 else if x < ε then 6 * x / ε ^ 2 - 6 * x ^ 2 / ε ^ 3 else 0 := by
  rw [show deriv (smoothedPosPart ε) = smoothedPosPartDeriv ε from
    funext fun r ↦ (hasDerivAt_smoothedPosPart_aux hε r).deriv]
  exact (hasDerivAt_smoothedPosPartDeriv_aux hε x).deriv
/-- For $\varepsilon > 0$, `smoothedPosPart ε` has continuous second-order derivatives ($C^2$). -/
theorem contDiff_two_smoothedPosPart {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ 2 (smoothedPosPart ε) := by
  have hd : deriv (smoothedPosPart ε) = smoothedPosPartDeriv ε :=
    funext fun r ↦ (hasDerivAt_smoothedPosPart_aux hε r).deriv
  let q₂ : ℝ → ℝ := fun t ↦ 6 * t / ε ^ 2 - 6 * t ^ 2 / ε ^ 3
  have hq₂ : q₂ ε = 0 := by dsimp [q₂]; field_simp [hε.ne']; ring
  have hc2 : Continuous (smoothedPosPartSecondDeriv ε) := by
    rw [show smoothedPosPartSecondDeriv ε = fun r ↦ if r ≤ 0 then 0 else if r ≤ ε then q₂ r else 0
      from funext fun r ↦ by
        unfold smoothedPosPartSecondDeriv; exact congrArg _ (if_lt_eq_if_le ε q₂ (fun _ ↦ 0) hq₂ r)]
    exact Continuous.if_le continuous_const (Continuous.if_le (by fun_prop) continuous_const
      continuous_id continuous_const fun y hy ↦ hy ▸ hq₂) continuous_id continuous_const fun x hx ↦
      by subst hx; rw [ite_eq_left hε.le]; dsimp [q₂]; ring
  rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_smoothedPosPart_aux hε x).differentiableAt, by simp, ?_⟩
  rw [contDiff_one_iff_deriv, hd]
  exact ⟨fun x ↦ (hasDerivAt_smoothedPosPartDeriv_aux hε x).differentiableAt, by
    rwa [show deriv (smoothedPosPartDeriv ε) = smoothedPosPartSecondDeriv ε from
      funext fun r ↦ (hasDerivAt_smoothedPosPartDeriv_aux hε r).deriv]⟩
private lemma deriv_smoothedPosPart_mem_Icc {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    deriv (smoothedPosPart ε) x ∈ Icc 0 1 := by
  rw [deriv_smoothedPosPart hε]; split_ifs with h0 hlt
  · exact ⟨le_rfl, zero_le_one⟩
  · have hx : 0 < x := not_le.mp h0
    refine ⟨(div_nonneg (mul_nonneg (sq_nonneg x) (by linarith)) (by positivity) :
        0 ≤ x ^ 2 * (3 * ε - 2 * x) / ε ^ 3).trans_eq (by field_simp [hε.ne']), ?_⟩
    have hdiff : 0 ≤ (ε - x) ^ 2 * (ε + 2 * x) / ε ^ 3 :=
      div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by positivity)
    linarith [show 1 - (3 * x ^ 2 / ε ^ 2 - 2 * x ^ 3 / ε ^ 3) =
      (ε - x) ^ 2 * (ε + 2 * x) / ε ^ 3 by field_simp [hε.ne']; ring]
  · exact ⟨zero_le_one, le_rfl⟩
/-- Nonnegativity of `deriv (smoothedPosPart ε) x` for $\varepsilon > 0$. -/
theorem deriv_smoothedPosPart_nonneg {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    0 ≤ deriv (smoothedPosPart ε) x := (deriv_smoothedPosPart_mem_Icc hε x).1
/-- Unit upper bound `deriv (smoothedPosPart ε) x ≤ 1` for $\varepsilon > 0$. -/
theorem deriv_smoothedPosPart_le_one {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    deriv (smoothedPosPart ε) x ≤ 1 := (deriv_smoothedPosPart_mem_Icc hε x).2
/-- Nonnegativity of `deriv (deriv (smoothedPosPart ε)) x` for $\varepsilon > 0$. -/
theorem deriv_deriv_smoothedPosPart_nonneg {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    0 ≤ deriv (deriv (smoothedPosPart ε)) x := by
  rw [deriv_deriv_smoothedPosPart hε]; split_ifs with h0 hlt
  · exact le_rfl
  · have hx : 0 < x := not_le.mp h0
    exact (div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity) :
      0 ≤ 6 * x * (ε - x) / ε ^ 3).trans_eq (by field_simp [hε.ne'])
  · exact le_rfl
/-- Monotonicity of `smoothedPosPart ε` on $\mathbb{R}$ for $\varepsilon > 0$. -/
theorem monotone_smoothedPosPart {ε : ℝ} (hε : 0 < ε) : Monotone (smoothedPosPart ε) :=
  monotone_of_deriv_nonneg (fun x ↦ (hasDerivAt_smoothedPosPart_aux hε x).differentiableAt)
    (deriv_smoothedPosPart_nonneg hε)
/-- Global convexity of `smoothedPosPart ε` on $\mathbb{R}$ for $\varepsilon > 0$. -/
theorem convexOn_smoothedPosPart {ε : ℝ} (hε : 0 < ε) : ConvexOn ℝ univ (smoothedPosPart ε) := by
  have hd : deriv (smoothedPosPart ε) = smoothedPosPartDeriv ε :=
    funext fun r ↦ (hasDerivAt_smoothedPosPart_aux hε r).deriv
  refine convexOn_of_deriv2_nonneg' convex_univ
    (fun x _ ↦ (hasDerivAt_smoothedPosPart_aux hε x).differentiableAt.differentiableWithinAt)
    (fun x _ ↦ hd ▸ (hasDerivAt_smoothedPosPartDeriv_aux hε x).differentiableAt
      |>.differentiableWithinAt) fun x _ ↦ ?_
  simpa [Function.iterate_succ_apply'] using deriv_deriv_smoothedPosPart_nonneg hε x
private lemma max_sub_smoothedPosPart_mem_Icc {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    max x 0 - smoothedPosPart ε x ∈ Icc 0 (ε / 2) := by
  rw [smoothedPosPart_apply]; split_ifs with h0 hlt
  · rw [max_eq_right h0, sub_self]; exact ⟨le_rfl, by positivity⟩
  · have hx : 0 < x := not_le.mp h0
    rw [max_eq_left hx.le]
    have h1 : x ^ 3 / ε ^ 2 ≤ x := (div_le_iff₀ (by positivity)).mpr
      (by simpa [pow_succ'] using mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hlt.le) hx.le)
    have h2 : 0 ≤ x ^ 4 / (2 * ε ^ 3) := by positivity
    have h3 : 0 ≤ (ε - x) ^ 3 * (ε + x) / (2 * ε ^ 3) :=
      div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
    exact ⟨by linarith, by linarith [show ε / 2 - (x - (x ^ 3 / ε ^ 2 - x ^ 4 / (2 * ε ^ 3))) =
      (ε - x) ^ 3 * (ε + x) / (2 * ε ^ 3) by field_simp [hε.ne']; ring]⟩
  · rw [max_eq_left (not_le.mp h0).le]; exact ⟨by linarith, by linarith⟩
/-- For $\varepsilon > 0$, `smoothedPosPart ε x` never exceeds $\max(x, 0)$. -/
theorem smoothedPosPart_le_max_zero {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    smoothedPosPart ε x ≤ max x 0 := sub_nonneg.mp (max_sub_smoothedPosPart_mem_Icc hε x).1
/-- Uniform $\varepsilon / 2$ bound on $\max(x, 0) - \mathrm{smoothedPosPart}(\varepsilon, x)$. -/
theorem max_zero_sub_smoothedPosPart_le {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    max x 0 - smoothedPosPart ε x ≤ ε / 2 := (max_sub_smoothedPosPart_mem_Icc hε x).2
/-- `smoothedPosPart` satisfies `BoxProjection.IsMaxZeroSmoothingWith` with constant $1 / 2$. -/
theorem isMaxZeroSmoothingWith_smoothedPosPart :
    BoxProjection.IsMaxZeroSmoothingWith (fun x ε ↦ smoothedPosPart ε x) (1 / 2) := by
  refine ⟨by norm_num, fun μ hμ ↦ (contDiff_two_smoothedPosPart hμ).of_le one_le_two,
    fun t μ hμ ↦ ?_, fun t s μ hs hp hl g hg ↦ ?_⟩
  · rw [abs_sub_comm, abs_of_nonneg (max_sub_smoothedPosPart_mem_Icc hμ t).1]
    linarith [max_zero_sub_smoothedPosPart_le hμ t]
  · have hcl : ∀ {u : ℕ → ℝ} {a b : ℝ}, Tendsto u atTop (𝓝 a) → MapClusterPt b atTop u → b = a :=
      fun ht hc ↦ eq_of_forall_dist_le fun r hr ↦ Metric.isClosed_closedBall.mem_of_mapClusterPt hc
        (ht.eventually (Metric.closedBall_mem_nhds _ hr))
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · rw [BoxProjection.clarkeSubdiff_max_zero_of_neg ht]
      simpa using hcl (tendsto_const_nhds.congr' (by
        filter_upwards [hs.eventually (Iio_mem_nhds ht)] with k hsk
        rw [deriv_smoothedPosPart (hp k), ite_eq_left hsk.le])) hg
    · rw [BoxProjection.clarkeSubdiff_max_zero_zero]
      simpa using isClosed_Icc.mem_of_mapClusterPt hg (Filter.Eventually.of_forall fun k ↦
        deriv_smoothedPosPart_mem_Icc (hp k) (s k))
    · rw [BoxProjection.clarkeSubdiff_max_zero_of_pos ht]
      simpa using hcl (tendsto_const_nhds.congr' (by
        filter_upwards [hs.eventually (Ioi_mem_nhds (half_lt_self ht)),
          hl.eventually (Iio_mem_nhds (half_pos ht))] with k hsk hμk
        rw [deriv_smoothedPosPart (hp k), ite_eq_right (not_le.mpr ((half_pos ht).trans hsk)),
          ite_eq_right (not_lt.mpr (hμk.trans hsk).le)])) hg
variable {M Z U : Type*} [MeasurableSpace M]
section SmoothedDefs
variable (ν_m : Measure M) (β ε : ℝ) (Q : U → ℝ) (u : M → Z → U) (P : Z → ℝ) (z : Z) (t : ℝ)
/-- Smoothed Rockafellar–Uryasev CVaR OUU cost replacing $(x)^+$ by `smoothedPosPart ε`. -/
noncomputable def smoothedCvarCost : ℝ :=
  t + (1 - β)⁻¹ * ∫ m, smoothedPosPart ε (Q (u m z) - t) ∂ν_m + P z
/-- Pointwise evaluation of `smoothedCvarCost`. -/
@[simp, grind =] theorem smoothedCvarCost_apply : smoothedCvarCost ν_m β ε Q u P z t =
    t + (1 - β)⁻¹ * ∫ m, smoothedPosPart ε (Q (u m z) - t) ∂ν_m + P z := by rfl
end SmoothedDefs
section SmoothedBounds
variable {ν_m : Measure M} [IsProbabilityMeasure ν_m] {β ε : ℝ} {Q : U → ℝ} {u : M → Z → U}
private lemma sub_smoothedCvarCost_mem_Icc (hβ : β ∈ Ico 0 1) (hε : 0 < ε) (P : Z → ℝ) {z : Z}
    (hint : Integrable (fun m ↦ Q (u m z)) ν_m) (t : ℝ) :
    cvarRockafellarCost ν_m β Q u P z t - smoothedCvarCost ν_m β ε Q u P z t ∈
      Icc 0 (ε / (2 * (1 - β))) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ.2
  have hmax : Integrable (fun m ↦ max (Q (u m z) - t) 0) ν_m :=
    (hint.sub (integrable_const t)).pos_part
  have hsm : Integrable (fun m ↦ smoothedPosPart ε (Q (u m z) - t)) ν_m := by
    refine hmax.mono' ((contDiff_two_smoothedPosPart hε).continuous.comp_aestronglyMeasurable
      (hint.sub (integrable_const t)).aestronglyMeasurable) (Filter.Eventually.of_forall fun m ↦ ?_)
    have hnn : 0 ≤ smoothedPosPart ε (Q (u m z) - t) := by
      rcases le_or_gt (Q (u m z) - t) 0 with h | h
      · rw [smoothedPosPart_apply, ite_eq_left h]
      · simpa [smoothedPosPart_apply] using monotone_smoothedPosPart hε h.le
    rw [Real.norm_of_nonneg hnn]; exact smoothedPosPart_le_max_zero hε _
  have heq : cvarRockafellarCost ν_m β Q u P z t - smoothedCvarCost ν_m β ε Q u P z t =
      (1 - β)⁻¹ * ∫ m, (max (Q (u m z) - t) 0 - smoothedPosPart ε (Q (u m z) - t)) ∂ν_m := by
    rw [cvarRockafellarCost_apply, smoothedCvarCost_apply, integral_sub hmax hsm]; ring
  rw [heq]; refine ⟨mul_nonneg (inv_nonneg.mpr h1β.le)
    (integral_nonneg fun _ ↦ (max_sub_smoothedPosPart_mem_Icc hε _).1), ?_⟩
  have hint_le : (∫ m, (max (Q (u m z) - t) 0 - smoothedPosPart ε (Q (u m z) - t)) ∂ν_m) ≤
      ε / 2 := (integral_mono (hmax.sub hsm) (integrable_const (ε / 2)) fun _ ↦
    max_zero_sub_smoothedPosPart_le hε _).trans_eq (by simp)
  exact (mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr h1β.le)).trans_eq
    (by field_simp [h1β.ne'])
/-- `smoothedCvarCost` never exceeds `cvarRockafellarCost`. -/
theorem smoothedCvarCost_sub_nonneg (hβ : β ∈ Ico 0 1) (hε : 0 < ε) (P : Z → ℝ) {z : Z}
    (hint : Integrable (fun m ↦ Q (u m z)) ν_m) (t : ℝ) :
    0 ≤ cvarRockafellarCost ν_m β Q u P z t - smoothedCvarCost ν_m β ε Q u P z t :=
  (sub_smoothedCvarCost_mem_Icc hβ hε P hint t).1
/-- Uniform $\varepsilon / (2(1 - \beta))$ bound on `cvarRockafellarCost - smoothedCvarCost`. -/
theorem cvarRockafellarCost_sub_smoothedCvarCost_le (hβ : β ∈ Ico 0 1) (hε : 0 < ε) (P : Z → ℝ)
    {z : Z} (hint : Integrable (fun m ↦ Q (u m z)) ν_m) (t : ℝ) :
    cvarRockafellarCost ν_m β Q u P z t - smoothedCvarCost ν_m β ε Q u P z t ≤
      ε / (2 * (1 - β)) := (sub_smoothedCvarCost_mem_Icc hβ hε P hint t).2
/-- Uniform $\varepsilon / (2(1 - \beta))$ error of `smoothedCvarCost` at `t = varRisk`. -/
theorem cvarRisk_sub_smoothedCvarCost_varRisk_mem_Icc (hβ : β ∈ Ioo 0 1) (hε : 0 < ε) (P : Z → ℝ)
    {z : Z} (hint : Integrable (fun m ↦ Q (u m z)) ν_m) :
    ouuCost (rvExpectedShortfall ν_m β) Q u P z -
        smoothedCvarCost ν_m β ε Q u P z (varRisk ν_m β Q u z) ∈ Icc 0 (ε / (2 * (1 - β))) :=
  cvarRockafellarCost_varRisk hβ P hint ▸
    sub_smoothedCvarCost_mem_Icc ⟨hβ.1.le, hβ.2⟩ hε P hint (varRisk ν_m β Q u z)
end SmoothedBounds
end SmoothedPosPart

/-! ### Sample Average Approximation (SAA) -/

section SampleAverageApproximation
open TauCeti.Probability
variable {N : ℕ} {M Z U : Type*}
section SAADefs
variable (samples : Fin N → M) (β ε : ℝ) (Q : U → ℝ) (u : M → Z → U) (P : Z → ℝ) (z : Z) (t : ℝ)
/-- Sample average estimator $\widehat{\rho}_{\mathrm{Mean}}(z) = N^{-1} \sum_i Q(u(m_i, z))$. -/
noncomputable def saaMeanRisk : ℝ := (N : ℝ)⁻¹ * ∑ i, Q (u (samples i) z)
/-- Pointwise evaluation of `saaMeanRisk`. -/
@[simp, grind =] theorem saaMeanRisk_apply :
    saaMeanRisk samples Q u z = (N : ℝ)⁻¹ * ∑ i, Q (u (samples i) z) := by rfl
/-- Sample average OUU objective $\widehat{\rho}_{\mathrm{Mean}}(z) + \mathcal{P}(z)$. -/
noncomputable def saaMeanCost : ℝ := saaMeanRisk samples Q u z + P z
/-- Pointwise evaluation of `saaMeanCost`. -/
@[simp, grind =] theorem saaMeanCost_apply :
    saaMeanCost samples Q u P z = saaMeanRisk samples Q u z + P z := by rfl
/-- Sample average smoothed CVaR OUU cost functional. -/
noncomputable def saaSmoothedCvarCost : ℝ :=
  t + (N : ℝ)⁻¹ * ∑ i, (1 - β)⁻¹ * smoothedPosPart ε (Q (u (samples i) z) - t) + P z
/-- Pointwise evaluation of `saaSmoothedCvarCost`. -/
@[simp, grind =] theorem saaSmoothedCvarCost_apply : saaSmoothedCvarCost samples β ε Q u P z t =
    t + (N : ℝ)⁻¹ * ∑ i, (1 - β)⁻¹ * smoothedPosPart ε (Q (u (samples i) z) - t) + P z := by rfl
end SAADefs
/-- Unbiasedness of `saaMeanRisk` for $N > 0$ and identically distributed draws $m_i \sim \nu_m$. -/
theorem integral_saaMeanRisk_eq_meanRisk {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
    {P_ω : Measure Ω} {ν_m : Measure M} (hN : 0 < N) {samples : Fin N → Ω → M}
    (hmeas : ∀ i, AEMeasurable (samples i) P_ω)
    (hsamples : ∀ i, Measure.map (samples i) P_ω = ν_m) {Q : U → ℝ} {u : M → Z → U} {z : Z}
    (hint : Integrable (fun m ↦ Q (u m z)) ν_m) :
    (∫ ω, saaMeanRisk (fun i ↦ samples i ω) Q u z ∂P_ω) = meanRisk ν_m Q u z := by
  have hint_i : ∀ i : Fin N, Integrable (fun ω ↦ Q (u (samples i ω) z)) P_ω := fun i ↦ by
    change Integrable ((fun m ↦ Q (u m z)) ∘ samples i) P_ω
    exact (integrable_map_measure (hsamples i ▸ hint.aestronglyMeasurable) (hmeas i)).mp
      (hsamples i ▸ hint)
  have heq_i : ∀ i : Fin N, (∫ ω, Q (u (samples i ω) z) ∂P_ω) = meanRisk ν_m Q u z := fun i ↦ by
    rw [meanRisk_apply, ← hsamples i,
      integral_map (hmeas i) (hsamples i ▸ hint.aestronglyMeasurable)]
  simp only [saaMeanRisk_apply]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
  simp only [heq_i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hN.ne') _
section EmpiricalSAA
variable [MeasurableSpace M] [MeasurableSingletonClass M]
private lemma integral_empiricalMeasure_eq [Nonempty (Fin N)] (samples : Fin N → M) (g : M → ℝ) :
    (∫ m, g m ∂(empiricalMeasureOfFintype samples : Measure M)) =
      (N : ℝ)⁻¹ * ∑ i, g (samples i) := by
  rw [← ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    toFiniteMeasure_empiricalMeasureOfFintype,
    integral_empiricalFiniteMeasure_of_measurableSingletonClass, Fintype.card_fin, smul_eq_mul]
/-- For $N > 0$, `saaMeanRisk` equals `meanRisk` under the empirical measure of `samples`. -/
theorem saaMeanRisk_eq_meanRisk_empirical (hN : 0 < N) (samples : Fin N → M) (Q : U → ℝ)
    (u : M → Z → U) (z : Z) :
    let _ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
    saaMeanRisk samples Q u z = meanRisk (empiricalMeasureOfFintype samples : Measure M) Q u z := by
  let _ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  dsimp only; rw [meanRisk_apply, integral_empiricalMeasure_eq, saaMeanRisk_apply]
/-- For $N > 0$, `saaSmoothedCvarCost` equals `smoothedCvarCost` under the empirical measure. -/
theorem saaSmoothedCvarCost_eq_smoothedCvarCost_empirical (hN : 0 < N) (samples : Fin N → M)
    (β ε : ℝ) (Q : U → ℝ) (u : M → Z → U) (P : Z → ℝ) (z : Z) (t : ℝ) :
    let _ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
    saaSmoothedCvarCost samples β ε Q u P z t =
      smoothedCvarCost (empiricalMeasureOfFintype samples : Measure M) β ε Q u P z t := by
  let _ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  dsimp only; rw [smoothedCvarCost_apply, integral_empiricalMeasure_eq, saaSmoothedCvarCost_apply,
    ← Finset.mul_sum, mul_left_comm]
end EmpiricalSAA
end SampleAverageApproximation

/-! ### Gradient-Based OUU and Adjoint PDE Sensitivity -/

section AdjointSensitivity
/-- Expectation-shaped risk measure $\rho(Q)(z) = \mathbb{E}_{\nu_m}[f(Q(u(\cdot, z)))]$. -/
noncomputable def expectationShapedRisk {M Z U : Type*} [MeasurableSpace M] (ν_m : Measure M)
    (f : ℝ → ℝ) (Q : U → ℝ) (u : M → Z → U) (z : Z) : ℝ := ∫ m, f (Q (u m z)) ∂ν_m
/-- Pointwise evaluation of `expectationShapedRisk`. -/
@[simp, grind =] theorem expectationShapedRisk_apply {M Z U : Type*} [MeasurableSpace M]
    (ν_m : Measure M) (f : ℝ → ℝ) (Q : U → ℝ) (u : M → Z → U) (z : Z) :
    expectationShapedRisk ν_m f Q u z = ∫ m, f (Q (u m z)) ∂ν_m := by rfl
/-- Sample average estimator $\widehat{\rho}(Q)(z) = N^{-1}\sum_i f(Q(u(m_i, z)))$. -/
noncomputable def saaShapedRisk {N : ℕ} {M Z U : Type*} (samples : Fin N → M) (f : ℝ → ℝ)
    (Q : U → ℝ) (u : M → Z → U) (z : Z) : ℝ := (N : ℝ)⁻¹ * ∑ i, f (Q (u (samples i) z))
/-- Pointwise evaluation of `saaShapedRisk`. -/
@[simp, grind =] theorem saaShapedRisk_apply {N : ℕ} {M Z U : Type*} (samples : Fin N → M)
    (f : ℝ → ℝ) (Q : U → ℝ) (u : M → Z → U) (z : Z) :
    saaShapedRisk samples f Q u z = (N : ℝ)⁻¹ * ∑ i, f (Q (u (samples i) z)) := by rfl
section NormedChainRule
variable {M Z U : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup U]
  [NormedSpace ℝ U]
/-- Dominated Fréchet chain rule for expectation-shaped risk measures. -/
theorem hasFDerivAt_expectationShapedRisk [MeasurableSpace M] {ν_m : Measure M} {f : ℝ → ℝ}
    {Q : U → ℝ} {u : M → Z → U} {z₀ : Z} {s : Set Z} {bound : M → ℝ} (hs : s ∈ 𝓝 z₀)
    (hmeas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (fun m ↦ f (Q (u m z))) ν_m)
    (hint : Integrable (fun m ↦ f (Q (u m z₀))) ν_m)
    (hd_meas : AEStronglyMeasurable
      (fun m ↦ deriv f (Q (u m z₀)) • ((fderiv ℝ Q (u m z₀)).comp (fderiv ℝ (u m) z₀))) ν_m)
    (hf : ∀ᵐ m ∂ν_m, ∀ z ∈ s, DifferentiableAt ℝ f (Q (u m z)))
    (hQ : ∀ᵐ m ∂ν_m, ∀ z ∈ s, DifferentiableAt ℝ Q (u m z))
    (hu : ∀ᵐ m ∂ν_m, ∀ z ∈ s, DifferentiableAt ℝ (u m) z)
    (hbound : ∀ᵐ m ∂ν_m, ∀ z ∈ s,
      ‖deriv f (Q (u m z)) • ((fderiv ℝ Q (u m z)).comp (fderiv ℝ (u m) z))‖ ≤ bound m)
    (hbound_int : Integrable bound ν_m) :
    HasFDerivAt (expectationShapedRisk ν_m f Q u)
      (∫ m, deriv f (Q (u m z₀)) • ((fderiv ℝ Q (u m z₀)).comp (fderiv ℝ (u m) z₀)) ∂ν_m) z₀ := by
  rw [funext (expectationShapedRisk_apply ν_m f Q u)]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le hs hmeas hint hd_meas hbound hbound_int ?_
  filter_upwards [hf, hQ, hu] with m hfm hQm hum z hz
  exact (hfm z hz).hasDerivAt.comp_hasFDerivAt z
    ((hQm z hz).hasFDerivAt.comp z (hum z hz).hasFDerivAt)
/-- Finite-sample Fréchet chain rule for `saaShapedRisk`. -/
theorem hasFDerivAt_saaShapedRisk {N : ℕ} {samples : Fin N → M} {f : ℝ → ℝ} {Q : U → ℝ}
    {u : M → Z → U} {z₀ : Z} {f' : Fin N → ℝ} {Q' : Fin N → StrongDual ℝ U}
    {u' : Fin N → Z →L[ℝ] U} (hf : ∀ i, HasDerivAt f (f' i) (Q (u (samples i) z₀)))
    (hQ : ∀ i, HasFDerivAt Q (Q' i) (u (samples i) z₀))
    (hu : ∀ i, HasFDerivAt (u (samples i)) (u' i) z₀) :
    HasFDerivAt (saaShapedRisk samples f Q u)
      ((N : ℝ)⁻¹ • ∑ i, f' i • (Q' i).comp (u' i)) z₀ := by
  have hsum : HasFDerivAt (fun z ↦ ∑ i, f (Q (u (samples i) z)))
      (∑ i, f' i • (Q' i).comp (u' i)) z₀ :=
    (HasFDerivAt.sum fun i _ ↦ (hf i).comp_hasFDerivAt z₀ ((hQ i).comp z₀ (hu i)))
      |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by simp)
  rw [funext (saaShapedRisk_apply samples f Q u)]; exact hsum.const_mul (N : ℝ)⁻¹
/-- Implicit PDE sensitivity formula $\partial_z u = -L_u^{-1} \circ \partial_z R$. -/
theorem fderiv_pde_solution_eq {R : U × M × Z → StrongDual ℝ U} {u : M → Z → U} {m : M} {z : Z}
    {R' : U × Z →L[ℝ] StrongDual ℝ U} {u'_z : Z →L[ℝ] U} {L_u : U ≃L[ℝ] StrongDual ℝ U}
    (hres : ∀ z', R (u m z', m, z') = 0)
    (hR : HasFDerivAt (fun p : U × Z ↦ R (p.1, m, p.2)) R' (u m z, z))
    (hu : HasFDerivAt (u m) u'_z z) (hL_u : L_u.toContinuousLinearMap = R'.comp (.inl ℝ U Z)) :
    u'_z = -L_u.symm.toContinuousLinearMap.comp (R'.comp (.inr ℝ U Z)) := by
  have hcomp : HasFDerivAt (fun z' ↦ R (u m z', m, z')) (R'.comp (u'_z.prod (.id ℝ Z))) z :=
    HasFDerivAt.comp (𝕜 := ℝ) (f := fun z' ↦ (u m z', z'))
      (g := fun p : U × Z ↦ R (p.1, m, p.2)) z hR (hu.prodMk (hasFDerivAt_id z))
  have hzero : HasFDerivAt (𝕜 := ℝ) (fun z' ↦ R (u m z', m, z')) 0 z := by
    simpa only [funext hres] using hasFDerivAt_const (𝕜 := ℝ) (0 : StrongDual ℝ U) z
  ext δz
  have happ : R' (u'_z δz, δz) = 0 := by
    simpa [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun (hcomp.unique hzero) δz
  rw [show (u'_z δz, δz) = ContinuousLinearMap.inl ℝ U Z (u'_z δz) +
      ContinuousLinearMap.inr ℝ U Z δz by ext <;> simp,
    map_add, ← ContinuousLinearMap.comp_apply, ← hL_u, ContinuousLinearEquiv.coe_coe] at happ
  simpa using congrArg L_u.symm (eq_neg_of_add_eq_zero_left happ)
end NormedChainRule
section BanachIFT
variable {U M Z : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
/-- Banach-space Implicit Function Theorem for $R(v, m, z) = 0$ yielding a strictly Fréchet
differentiable local solution branch $u_{\mathrm{loc}}$. -/
theorem exists_hasStrictFDerivAt_implicit_pde_solution {R : U × M × Z → StrongDual ℝ U} {m : M}
    {u₀ : U} {z₀ : Z} {R' : U × Z →L[ℝ] StrongDual ℝ U} (L_u : U ≃L[ℝ] StrongDual ℝ U)
    (hR0 : R (u₀, m, z₀) = 0)
    (hR : HasStrictFDerivAt (fun p : U × Z ↦ R (p.1, m, p.2)) R' (u₀, z₀))
    (hL_u : L_u.toContinuousLinearMap = R'.comp (.inl ℝ U Z)) :
    ∃ u_loc : Z → U, u_loc z₀ = u₀ ∧ (∀ᶠ z' in 𝓝 z₀, R (u_loc z', m, z') = 0) ∧
      HasStrictFDerivAt u_loc (-L_u.symm.toContinuousLinearMap.comp (R'.comp (.inr ℝ U Z))) z₀ := by
  have hinl : ∀ v : U, R' (v, 0) = L_u v := fun v ↦ by
    simpa [ContinuousLinearMap.comp_apply] using (DFunLike.congr_fun hL_u v).symm
  let u'_z := -L_u.symm.toContinuousLinearMap.comp (R'.comp (.inr ℝ U Z))
  let B := (L_u.symm.toContinuousLinearMap.coprod u'_z).prod (.snd ℝ (StrongDual ℝ U) Z)
  let e : (U × Z) ≃L[ℝ] StrongDual ℝ U × Z := ContinuousLinearEquiv.equivOfInverse
    (R'.prod (.snd ℝ U Z)) B
    (fun ⟨v, w⟩ ↦ Prod.ext (by
      change L_u.symm (R' (v, w)) + u'_z w = v
      rw [show (v, w) = (v, 0) + (0, w) by ext <;> simp, R'.map_add, hinl]; simp [u'_z]) rfl)
    (fun ⟨y, w⟩ ↦ Prod.ext (by
      change R' (L_u.symm y + u'_z w, w) = y
      rw [show (L_u.symm y + u'_z w, w) = (L_u.symm y + u'_z w, 0) + (0, w) by ext <;> simp,
        R'.map_add, hinl]; simp [u'_z]) rfl)
  have hF : HasStrictFDerivAt (fun p : U × Z ↦ (R (p.1, m, p.2), p.2)) (e : _ →L[ℝ] _) (u₀, z₀) :=
    hR.prodMk hasStrictFDerivAt_snd
  refine ⟨fun z' ↦ (hF.localInverse _ _ _ (0, z')).1,
    by simpa [hR0] using congrArg Prod.fst hF.localInverse_apply_image, ?_, ?_⟩
  · have hcont : Tendsto (fun z' : Z ↦ ((0 : StrongDual ℝ U), z')) (𝓝 z₀)
        (𝓝 (R (u₀, m, z₀), z₀)) := by
      simpa [hR0] using (tendsto_const_nhds (x := (0 : StrongDual ℝ U))).prodMk_nhds tendsto_id
    filter_upwards [hcont.eventually hF.eventually_right_inverse] with z' hz'
    have h1 := congrArg Prod.fst hz'; have h2 := congrArg Prod.snd hz'
    dsimp only at h1 h2; rwa [h2] at h1
  · have hinv : HasStrictFDerivAt (hF.localInverse _ _ _) (e.symm : _ →L[ℝ] _) (0, z₀) := by
      simpa [hR0] using hF.to_localInverse
    exact ((ContinuousLinearMap.fst ℝ U Z).hasStrictFDerivAt.comp z₀ (hinv.comp z₀
      ((hasStrictFDerivAt_const (0 : StrongDual ℝ U) z₀).prodMk
        (hasStrictFDerivAt_id z₀)))).congr_fderiv (by ext δz; simp [e, B, u'_z])
/-- Strict Fréchet differentiability of $u(m, \cdot)$ at $z$ under `IsWellPosedPDE R u`. -/
theorem IsWellPosedPDE.hasStrictFDerivAt_solution {R : U × M × Z → StrongDual ℝ U}
    {u : M → Z → U} (hWP : IsWellPosedPDE R u) {m : M} {z : Z}
    {R' : U × Z →L[ℝ] StrongDual ℝ U} (L_u : U ≃L[ℝ] StrongDual ℝ U)
    (hR : HasStrictFDerivAt (fun p : U × Z ↦ R (p.1, m, p.2)) R' (u m z, z))
    (hL_u : L_u.toContinuousLinearMap = R'.comp (.inl ℝ U Z)) :
    HasStrictFDerivAt (u m) (-L_u.symm.toContinuousLinearMap.comp (R'.comp (.inr ℝ U Z))) z := by
  rcases exists_hasStrictFDerivAt_implicit_pde_solution L_u (hWP.residual_eq_zero m z) hR hL_u with
    ⟨u_loc, _, hres_loc, hstrict⟩
  exact hstrict.congr_of_eventuallyEq (hres_loc.mono fun _ hz' ↦ hWP.eq_of_residual_eq_zero hz')
end BanachIFT
section HilbertAdjoint
variable {U M Z : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
/-- Riesz-represented adjoint state $p \in U$ solving the linearized adjoint PDE. -/
noncomputable def adjointState (L_u : U ≃L[ℝ] StrongDual ℝ U) (g_u : StrongDual ℝ U) : U :=
  (InnerProductSpace.toDual ℝ U).symm (-g_u.comp (L_u.symm.toContinuousLinearMap.comp
    (InnerProductSpace.toDual ℝ U).toLinearIsometry.toContinuousLinearMap))
/-- Variational adjoint equation satisfied by `adjointState L_u g_u`. -/
@[simp] theorem adjointState_apply (L_u : U ≃L[ℝ] StrongDual ℝ U) (g_u : StrongDual ℝ U) (δu : U) :
    (L_u δu) (adjointState L_u g_u) = -g_u δu := by
  let J := InnerProductSpace.toDual ℝ U
  have hJi : ∀ y : U, J.toLinearIsometry.toContinuousLinearMap y = J y := fun _ ↦ rfl
  rw [← J.apply_symm_apply (L_u δu), InnerProductSpace.toDual_apply_apply, real_inner_comm,
    adjointState, InnerProductSpace.toDual_symm_apply, neg_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, hJi, J.apply_symm_apply, ContinuousLinearEquiv.coe_coe,
    L_u.symm_apply_apply]
/-- Unique solvability of $(L_u\,\delta u)(p) = -g_u(\delta u)$ for all $\delta u \in U$. -/
theorem existsUnique_adjointState (L_u : U ≃L[ℝ] StrongDual ℝ U) (g_u : StrongDual ℝ U) :
    ∃! p : U, ∀ δu : U, (L_u δu) p = -g_u δu := by
  refine ⟨adjointState L_u g_u, adjointState_apply L_u g_u, fun p hp ↦ ext_inner_left ℝ fun x ↦ ?_⟩
  let J := InnerProductSpace.toDual ℝ U
  rw [← InnerProductSpace.toDual_apply_apply, ← InnerProductSpace.toDual_apply_apply,
    ← L_u.apply_symm_apply (J x), hp, adjointState_apply]
/-- Hilbert-space operator form $A_u^\dagger p = -J^{-1} g_u$ of the adjoint PDE system. -/
theorem adjointState_eq_neg_adjoint_symm (L_u : U ≃L[ℝ] StrongDual ℝ U) (g_u : StrongDual ℝ U) :
    let J := InnerProductSpace.toDual ℝ U
    let A_u : U →L[ℝ] U :=
      J.symm.toLinearIsometry.toContinuousLinearMap.comp L_u.toContinuousLinearMap
    (ContinuousLinearMap.adjoint A_u) (adjointState L_u g_u) = -(J.symm g_u) := by
  intro J A_u; refine ext_inner_left ℝ fun δu ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, inner_neg_right]
  change ⟪J.symm (L_u δu), adjointState L_u g_u⟫_ℝ = -⟪δu, J.symm g_u⟫_ℝ
  rw [← InnerProductSpace.toDual_apply_apply, J.apply_symm_apply, adjointState_apply,
    real_inner_comm, ← InnerProductSpace.toDual_apply_apply, J.apply_symm_apply]
/-- Full PDE-constrained adjoint sensitivity formula at `p = adjointState L_u g_u`. -/
theorem adjoint_qoi_gradient_apply [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {R : U × M × Z → StrongDual ℝ U} {u : M → Z → U} {m : M} {z : Z}
    {R' : U × Z →L[ℝ] StrongDual ℝ U} {u'_z : Z →L[ℝ] U} (L_u : U ≃L[ℝ] StrongDual ℝ U)
    (g_u : StrongDual ℝ U) (hres : ∀ z', R (u m z', m, z') = 0)
    (hR : HasFDerivAt (fun p : U × Z ↦ R (p.1, m, p.2)) R' (u m z, z))
    (hu : HasFDerivAt (u m) u'_z z) (hL_u : L_u.toContinuousLinearMap = R'.comp (.inl ℝ U Z))
    (δz : Z) : (g_u.comp u'_z) δz = ((R'.comp (.inr ℝ U Z)) δz) (adjointState L_u g_u) := by
  rw [fderiv_pde_solution_eq hres hR hu hL_u, ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, map_neg,
    ← adjointState_apply L_u g_u (L_u.symm ((R'.comp (.inr ℝ U Z)) δz)), L_u.apply_symm_apply]
/-- Adjoint representation of the total Fréchet derivative $\partial_z (Q \circ u(m, \cdot))$. -/
theorem fderiv_qoi_eq_adjoint_apply [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {R : U × M × Z → StrongDual ℝ U} {u : M → Z → U} {Q : U → ℝ} {m : M} {z : Z}
    {R' : U × Z →L[ℝ] StrongDual ℝ U} (L_u : U ≃L[ℝ] StrongDual ℝ U)
    (hres : ∀ z', R (u m z', m, z') = 0)
    (hR : HasFDerivAt (fun p : U × Z ↦ R (p.1, m, p.2)) R' (u m z, z))
    (hQ : DifferentiableAt ℝ Q (u m z)) (hu : DifferentiableAt ℝ (u m) z)
    (hL_u : L_u.toContinuousLinearMap = R'.comp (.inl ℝ U Z)) (δz : Z) :
    fderiv ℝ (fun z' ↦ Q (u m z')) z δz =
      ((R'.comp (.inr ℝ U Z)) δz) (adjointState L_u (fderiv ℝ Q (u m z))) :=
  (DFunLike.congr_fun (hQ.hasFDerivAt.comp z hu.hasFDerivAt).fderiv δz).trans
    (adjoint_qoi_gradient_apply L_u (fderiv ℝ Q (u m z)) hres hR hu.hasFDerivAt hL_u δz)
/-- Adjoint QoI gradient formula via the Banach Implicit Function Theorem for well-posed PDEs. -/
theorem IsWellPosedPDE.fderiv_qoi_eq_adjoint_apply [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] {R : U × M × Z → StrongDual ℝ U} {u : M → Z → U} (hWP : IsWellPosedPDE R u)
    {Q : U → ℝ} {m : M} {z : Z} {R' : U × Z →L[ℝ] StrongDual ℝ U} (L_u : U ≃L[ℝ] StrongDual ℝ U)
    (hR : HasStrictFDerivAt (fun p : U × Z ↦ R (p.1, m, p.2)) R' (u m z, z))
    (hQ : DifferentiableAt ℝ Q (u m z))
    (hL_u : L_u.toContinuousLinearMap = R'.comp (.inl ℝ U Z)) (δz : Z) :
    fderiv ℝ (fun z' ↦ Q (u m z')) z δz =
      ((R'.comp (.inr ℝ U Z)) δz) (adjointState L_u (fderiv ℝ Q (u m z))) :=
  Papers.arxiv_2305_20053.fderiv_qoi_eq_adjoint_apply L_u (fun z' ↦ hWP.residual_eq_zero m z')
    hR.hasFDerivAt hQ (hWP.hasStrictFDerivAt_solution L_u hR hL_u).hasFDerivAt.differentiableAt
    hL_u δz
end HilbertAdjoint
end AdjointSensitivity
end Papers.arxiv_2305_20053
