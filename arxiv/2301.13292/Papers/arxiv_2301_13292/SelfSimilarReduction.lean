module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Yu. Panov, "On the structure of
   entropy solutions to the Riemann problem for a degenerate nonlinear parabolic equation",
   arXiv:2301.13292, https://arxiv.org/abs/2301.13292, DOI:
   https://doi.org/10.1007/s10884-024-10361-y. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_13292.EntropySolution
public import Papers.arxiv_2301_13292.RiemannAnsatz

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Papers.arxiv_2301_13292.PiecewiseGaussian

/-!
# Self-Similar Reduction and Piecewise Integration by Parts for the Riemann Problem

Formalizes the self-similar Riemann problem setup, the 2D-to-1D reduction of the entropy integral,
and the piecewise integration-by-parts boundary flux estimates for E. Yu. Panov, *On the structure
of entropy solutions to the Riemann problem for a degenerate nonlinear parabolic equation*
(arXiv:2301.13292), under standard Lean axioms.

## Main declarations

- `riemannInit`, `riemannSelfSimilarSol`: canonical piecewise-constant Riemann datum and
  self-similar ansatz `u(t, x) = w(x / t)` on `Π = {t > 0}`, together with `L^∞(Π)`,
  `A(u) ∈ L^2_{loc}(Π)`, and `L^1_{loc}` initial-trace lemmas.
- `exists_box_subset_upperHalfPlanePi`, `selfSimProfile`,
  `integral_selfSimilar_entropy_eq_oneDim`: compact box containment for `C_0^2(Π)` test
  functions, the 1D self-similar test profile `Ψ(y) = ∫ t in T₁..T₂, f(t, t * y)`, and the
  exact 2D-to-1D reduction of the Carrillo/Panov entropy integral.
- `bdryFluxTerm`, `cluster_boundary_sum_nonneg`, `piecewise_ibp_Ioo`: piecewise integration by
  parts on ansatz continuity intervals and nonnegativity of the cluster boundary flux sum.

## Source correspondence

`NonltDiff.tex`:
- Section 1–2: `riemannInit`, `riemannSelfSimilarSol`,
  `memLp_top_riemannSelfSimilarSol`, `locallyIntegrableOn_diffusion_sq_riemannSelfSimilarSol`,
  `trace_riemannSelfSimilarSol`.
- Section 4 (`\label{eni}`–`\label{th1}`): `selfSimProfile`,
  `integral_selfSimilar_entropy_eq_oneDim`, `bdryFluxTerm`, `cluster_boundary_sum_nonneg`,
  `piecewise_ibp_Ioo`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_13292

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

/-! ### 1. Canonical self-similar Riemann problem setup -/

section RiemannSetup

/-- Initial Riemann datum `u₀(x) = u₀` for `x < 0` and `uₙ` for `x ≥ 0`. -/
def riemannInit {n : ℕ} (uNode : Fin (n + 1) → ℝ) (x : ℝ) : ℝ :=
  if x < 0 then uNode 0 else uNode (Fin.last n)

/-- Unapplied defining formula for `riemannInit`. -/
theorem riemannInit_def {n : ℕ} (uNode : Fin (n + 1) → ℝ) :
    riemannInit uNode = fun x ↦ if x < 0 then uNode 0 else uNode (Fin.last n) := by
  ext x; rw [riemannInit]

/-- Pointwise evaluation formula for `riemannInit`. -/
@[simp]
theorem riemannInit_apply {n : ℕ} (uNode : Fin (n + 1) → ℝ) (x : ℝ) :
    riemannInit uNode x = if x < 0 then uNode 0 else uNode (Fin.last n) := by
  rw [riemannInit]

/-- Self-similar Riemann ansatz `u(t, x) = riemannAnsatz ... (x / t)` on `ℝ × ℝ`. -/
def riemannSelfSimilarSol {n : ℕ} (hn : 0 < n) (uNode : Fin (n + 1) → ℝ)
    (vVal aVal : Fin n → ℝ) (ξ : Fin (riemannDim hn aVal) → ℝ) (p : ℝ × ℝ) : ℝ :=
  riemannAnsatz hn uNode vVal aVal ξ (p.2 / p.1)

/-- Unapplied defining formula for `riemannSelfSimilarSol`. -/
theorem riemannSelfSimilarSol_def {n : ℕ} (hn : 0 < n) (uNode : Fin (n + 1) → ℝ)
    (vVal aVal : Fin n → ℝ) (ξ : Fin (riemannDim hn aVal) → ℝ) :
    riemannSelfSimilarSol hn uNode vVal aVal ξ =
      fun p ↦ riemannAnsatz hn uNode vVal aVal ξ (p.2 / p.1) := by
  ext p; rw [riemannSelfSimilarSol]

/-- Pointwise evaluation formula for `riemannSelfSimilarSol`. -/
@[simp]
theorem riemannSelfSimilarSol_apply {n : ℕ} (hn : 0 < n) (uNode : Fin (n + 1) → ℝ)
    (vVal aVal : Fin n → ℝ) (ξ : Fin (riemannDim hn aVal) → ℝ) (p : ℝ × ℝ) :
    riemannSelfSimilarSol hn uNode vVal aVal ξ p =
      riemannAnsatz hn uNode vVal aVal ξ (p.2 / p.1) := by
  rw [riemannSelfSimilarSol]

/-- `L^∞(Π)` membership of `riemannSelfSimilarSol`. -/
theorem memLp_top_riemannSelfSimilarSol {n : ℕ} {hn : 0 < n} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (vVal aVal : Fin n → ℝ)
    (ξ : Fin (riemannDim hn aVal) → ℝ) :
    MemLp (riemannSelfSimilarSol hn uNode vVal aVal ξ) ⊤
      (volume.restrict upperHalfPlanePi) := by
  refine memLp_top_of_bound
    ((measurable_riemannAnsatz hu_mono vVal ξ).comp
      (measurable_snd.div measurable_fst)).aestronglyMeasurable
    (max |uNode 0| |uNode (Fin.last n)|) (ae_of_all _ fun p ↦ ?_)
  have hp := riemannAnsatz_mem_Icc hu_mono vVal ξ (p.2 / p.1)
  rw [riemannSelfSimilarSol_apply, Real.norm_eq_abs]
  exact abs_le_max_abs_abs hp.1 hp.2

/-- Local `L^2_{loc}(Π)` integrability of `A(u)` for `riemannSelfSimilarSol`. -/
theorem locallyIntegrableOn_diffusion_sq_riemannSelfSimilarSol {n : ℕ} {hn : 0 < n}
    {uNode : Fin (n + 1) → ℝ} (hu_mono : StrictMono uNode) (vVal aVal : Fin n → ℝ)
    (ξ : Fin (riemannDim hn aVal) → ℝ) :
    LocallyIntegrableOn
      (fun p ↦ diffusionPotential (pwConstA uNode aVal)
        (riemannSelfSimilarSol hn uNode vVal aVal ξ p) ^ 2)
      upperHalfPlanePi volume :=
  IsParabolicEntropySolution.locallyIntegrableOn_diffusion_sq_of_memLp_top
    (memLp_top_riemannSelfSimilarSol hu_mono vVal aVal ξ) (memLp_top_pwConstA uNode aVal)

/-- Initial trace `ess lim_{t → 0^+} u(t, ·) = riemannInit uNode` in `L^1_{loc}(ℝ)`. -/
theorem trace_riemannSelfSimilarSol {n : ℕ} {hn : 0 < n} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ) {aVal : Fin n → ℝ}
    {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : Monotone ξ) (c₁ c₂ : ℝ) :
    Tendsto
      (fun t ↦ ∫ x in Set.Icc c₁ c₂,
        |riemannSelfSimilarSol hn uNode vVal aVal ξ (t, x) - riemannInit uNode x|)
      (𝓝[>] 0 ⊓ ae volume) (𝓝 0) := by
  simpa [riemannSelfSimilarSol_apply, riemannInit_apply] using
    (tendsto_integral_abs_riemannAnsatz_sub_initial hu_mono vVal hξ c₁ c₂).mono_left inf_le_left

end RiemannSetup

/-! ### 2. Self-similar 2D-to-1D reduction of the entropy integral -/

section SelfSimilarReduction

/-- Any `C_0^2(Π)` test function has compact support inside an open rectangle
`(T₁, T₂) × (-R, R)` with `0 < T₁ < T₂` and `0 < R`. -/
lemma exists_box_subset_upperHalfPlanePi (f : TestFunction upperHalfPlanePi ℝ 2) :
    ∃ T₁ T₂ R : ℝ, 0 < T₁ ∧ T₁ < T₂ ∧ 0 < R ∧
      tsupport (f : ℝ × ℝ → ℝ) ⊆ Set.Ioo T₁ T₂ ×ˢ Set.Ioo (-R) R := by
  let K : Set (ℝ × ℝ) := tsupport (f : ℝ × ℝ → ℝ)
  by_cases hne : K.Nonempty
  · have hK : IsCompact K := f.hasCompactSupport.isCompact
    obtain ⟨t₁, ht₁_mem, ht₁_min⟩ := (hK.image continuous_fst).exists_isLeast (hne.image _)
    obtain ⟨t₂, ht₂_mem, ht₂_max⟩ := (hK.image continuous_fst).exists_isGreatest (hne.image _)
    obtain ⟨p₁, hp₁, rfl⟩ := ht₁_mem
    have hp₁_pos : 0 < p₁.1 := (mem_coe_upperHalfPlanePi p₁).mp (f.tsupport_subset hp₁)
    obtain ⟨R₀, hR₀⟩ := (hK.image continuous_snd).isBounded.subset_closedBall (0 : ℝ)
    refine ⟨p₁.1 / 2, t₂ + 1, max R₀ 0 + 1, by positivity, ?_, by positivity, fun p hp ↦ ?_⟩
    · have hp₁_le : p₁.1 ≤ t₂ := ht₂_max ⟨p₁, hp₁, rfl⟩
      linarith
    · have hpt₁ : p₁.1 ≤ p.1 := ht₁_min ⟨p, hp, rfl⟩
      have hpt₂ : p.1 ≤ t₂ := ht₂_max ⟨p, hp, rfl⟩
      have hpR : |p.2| ≤ R₀ := by
        simpa [Metric.mem_closedBall, Real.dist_eq] using hR₀ ⟨p, hp, rfl⟩
      have hp2 : |p.2| < max R₀ 0 + 1 :=
        hpR.trans_lt (lt_of_le_of_lt (le_max_left R₀ 0) (lt_add_one _))
      exact ⟨⟨by linarith, by linarith⟩, abs_lt.mp hp2⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, 2, 1, zero_lt_one, one_lt_two, zero_lt_one, ?_⟩
    rw [show tsupport (f : ℝ × ℝ → ℝ) = ∅ from hne]
    exact Set.empty_subset _

/-- 1D self-similar test profile `Ψ(y) = ∫ t in T₁..T₂, f(t, t * y)`. -/
noncomputable def selfSimProfile (f : TestFunction upperHalfPlanePi ℝ 2)
    (T₁ T₂ y : ℝ) : ℝ :=
  ∫ t in T₁..T₂, f (t, t * y)

/-- Unapplied defining formula for `selfSimProfile`. -/
theorem selfSimProfile_def (f : TestFunction upperHalfPlanePi ℝ 2) (T₁ T₂ : ℝ) :
    selfSimProfile f T₁ T₂ = fun y ↦ ∫ t in T₁..T₂, f (t, t * y) := by
  ext y; rw [selfSimProfile]

/-- Pointwise evaluation formula for `selfSimProfile`. -/
@[simp]
theorem selfSimProfile_apply (f : TestFunction upperHalfPlanePi ℝ 2) (T₁ T₂ y : ℝ) :
    selfSimProfile f T₁ T₂ y = ∫ t in T₁..T₂, f (t, t * y) := by
  rw [selfSimProfile]

/-- Nonnegativity of `selfSimProfile` for nonnegative test functions when `T₁ ≤ T₂`. -/
lemma selfSimProfile_nonneg {f : TestFunction upperHalfPlanePi ℝ 2}
    (hf : ∀ p, 0 ≤ f p) {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) (y : ℝ) :
    0 ≤ selfSimProfile f T₁ T₂ y :=
  intervalIntegral.integral_nonneg hT fun t _ ↦ hf (t, t * y)

/-- `C^2` regularity of the self-similar test profile `selfSimProfile f T₁ T₂`. -/
lemma contDiff_selfSimProfile (f : TestFunction upperHalfPlanePi ℝ 2) (T₁ T₂ : ℝ) :
    ContDiff ℝ 2 (selfSimProfile f T₁ T₂) := by
  have hcd : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ f (q.2, q.2 * q.1)) :=
    f.contDiff.comp (contDiff_snd.prodMk (contDiff_snd.mul contDiff_fst))
  exact hcd.parametric_intervalIntegral

private lemma notMem_tsupport_of_box {f : TestFunction upperHalfPlanePi ℝ 2}
    {T₁ T₂ R : ℝ} (hT₁ : 0 < T₁) (hR : 0 ≤ R)
    (hbox : tsupport (f : ℝ × ℝ → ℝ) ⊆ Set.Ioo T₁ T₂ ×ˢ Set.Ioo (-R) R)
    {t y : ℝ} (ht : t ∈ Set.Icc T₁ T₂) (hy : R / T₁ ≤ |y|) :
    (t, t * y) ∉ tsupport (f : ℝ × ℝ → ℝ) := fun hm ↦ by
  have hy_abs : R ≤ |t * y| := by
    rw [abs_mul, abs_of_pos (hT₁.trans_le ht.1)]
    calc R = T₁ * (R / T₁) := by field_simp [hT₁.ne']
      _ ≤ t * |y| := mul_le_mul ht.1 hy (div_nonneg hR hT₁.le) (hT₁.trans_le ht.1).le
  exact hy_abs.not_gt (abs_lt.mpr (hbox hm).2)

/-- Vanishing of `selfSimProfile f T₁ T₂ y` for `R / T₁ ≤ |y|` when
`tsupport f ⊆ (T₁, T₂) × (-R, R)`. -/
lemma selfSimProfile_eq_zero_of_abs_ge {f : TestFunction upperHalfPlanePi ℝ 2}
    {T₁ T₂ R : ℝ} (hT₁ : 0 < T₁) (hT : T₁ ≤ T₂) (hR : 0 ≤ R)
    (hbox : tsupport (f : ℝ × ℝ → ℝ) ⊆ Set.Ioo T₁ T₂ ×ˢ Set.Ioo (-R) R)
    {y : ℝ} (hy : R / T₁ ≤ |y|) : selfSimProfile f T₁ T₂ y = 0 := by
  rw [selfSimProfile, intervalIntegral.integral_of_le hT]
  refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
  exact image_eq_zero_of_notMem_tsupport
    (notMem_tsupport_of_box hT₁ hR hbox (Set.Ioc_subset_Icc_self ht) hy)

private lemma hasDerivAt_selfSimProfile (f : TestFunction upperHalfPlanePi ℝ 2) (T₁ T₂ y : ℝ) :
    HasDerivAt (selfSimProfile f T₁ T₂) (∫ t in T₁..T₂, t * dx f (t, t * y)) y := by
  let F : ℝ → ℝ → ℝ := fun z t ↦ f (t, t * z)
  have hF : ContDiff ℝ 1 F.uncurry :=
    (f.contDiff.of_le (by norm_num)).comp (contDiff_snd.prodMk (contDiff_snd.mul contDiff_fst))
  have hfd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    Filter.univ_mem hF.contDiffOn (a := T₁) (b := T₂) (x₀ := y)
  have hfd_eq : (fun t : ℝ ↦ fderiv ℝ (fun z ↦ F z t) y) =
      fun t ↦ (t * dx f (t, t * y)) • ContinuousLinearMap.id ℝ ℝ := by
    ext t
    have hline : HasDerivAt (fun z : ℝ ↦ (t, t * z)) (0, t) y :=
      ((hasDerivAt_const y t).prodMk ((hasDerivAt_id y).const_mul t)).congr_deriv
        (by simp)
    have hcomp := (f.contDiff.differentiable (by norm_num) (t, t * y)).hasFDerivAt.comp_hasDerivAt
      y hline
    have hsm : (0, t) = t • ((0, 1) : ℝ × ℝ) := Prod.ext (by simp) (by simp)
    have hcomp' : HasDerivAt (fun z ↦ F z t) (t * dx f (t, t * y)) y := by
      refine hcomp.congr_deriv ?_
      rw [hsm, map_smul, smul_eq_mul, dx_eq_fderiv]
    rw [hcomp'.hasFDerivAt.fderiv]
    simp [smul_eq_mul, mul_comm]
  have hint_eq : (∫ t in T₁..T₂, fderiv ℝ (fun z ↦ F z t) y) =
      (∫ t in T₁..T₂, t * dx f (t, t * y)) • ContinuousLinearMap.id ℝ ℝ := by
    rw [hfd_eq, intervalIntegral.integral_smul_const]
  have hd := (hfd.congr_fderiv hint_eq).hasDerivAt
  rw [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one] at hd
  exact hd

private lemma deriv_selfSimProfile (f : TestFunction upperHalfPlanePi ℝ 2) (T₁ T₂ y : ℝ) :
    deriv (selfSimProfile f T₁ T₂) y = ∫ t in T₁..T₂, t * dx f (t, t * y) :=
  (hasDerivAt_selfSimProfile f T₁ T₂ y).deriv

/-- Derivative formula for `deriv (selfSimProfile f T₁ T₂)` obtained by differentiating under
the integral sign. -/
lemma hasDerivAt_deriv_selfSimProfile (f : TestFunction upperHalfPlanePi ℝ 2)
    (T₁ T₂ y : ℝ) :
    HasDerivAt (deriv (selfSimProfile f T₁ T₂))
      (∫ t in T₁..T₂, t ^ 2 * dxx f (t, t * y)) y := by
  rw [show deriv (selfSimProfile f T₁ T₂) = fun z ↦ ∫ t in T₁..T₂, t * dx f (t, t * z) from
    funext (deriv_selfSimProfile f T₁ T₂)]
  let G : ℝ → ℝ → ℝ := fun z t ↦ t * dx f (t, t * z)
  have hG : ContDiff ℝ 1 G.uncurry :=
    contDiff_snd.mul ((contDiff_dx f).comp (contDiff_snd.prodMk (contDiff_snd.mul contDiff_fst)))
  have hfd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    Filter.univ_mem hG.contDiffOn (a := T₁) (b := T₂) (x₀ := y)
  have hfd_eq : (fun t : ℝ ↦ fderiv ℝ (fun z ↦ G z t) y) =
      fun t ↦ (t ^ 2 * dxx f (t, t * y)) • ContinuousLinearMap.id ℝ ℝ := by
    ext t
    have hline : HasDerivAt (fun z : ℝ ↦ (t, t * z)) (0, t) y :=
      ((hasDerivAt_const y t).prodMk ((hasDerivAt_id y).const_mul t)).congr_deriv
        (by simp)
    have hcomp := (((contDiff_dx f).differentiable one_ne_zero (t, t * y)).hasFDerivAt
      |>.comp_hasDerivAt y hline).const_mul t
    have hsm : (0, t) = t • ((0, 1) : ℝ × ℝ) := Prod.ext (by simp) (by simp)
    have hcomp' : HasDerivAt (fun z ↦ G z t) (t ^ 2 * dxx f (t, t * y)) y := by
      refine hcomp.congr_deriv ?_
      rw [hsm, map_smul, smul_eq_mul, dxx_eq_fderiv_dx]; ring
    rw [hcomp'.hasFDerivAt.fderiv]
    simp [smul_eq_mul, mul_comm]
  have hint_eq : (∫ t in T₁..T₂, fderiv ℝ (fun z ↦ G z t) y) =
      (∫ t in T₁..T₂, t ^ 2 * dxx f (t, t * y)) • ContinuousLinearMap.id ℝ ℝ := by
    rw [hfd_eq, intervalIntegral.integral_smul_const]
  have hd := (hfd.congr_fderiv hint_eq).hasDerivAt
  rw [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one] at hd
  exact hd

/-- Vanishing of the first two derivatives of `selfSimProfile f T₁ T₂` for `R / T₁ ≤ |y|`. -/
lemma deriv_selfSimProfile_eq_zero_of_abs_ge {f : TestFunction upperHalfPlanePi ℝ 2}
    {T₁ T₂ R : ℝ} (hT₁ : 0 < T₁) (hT : T₁ ≤ T₂) (hR : 0 ≤ R)
    (hbox : tsupport (f : ℝ × ℝ → ℝ) ⊆ Set.Ioo T₁ T₂ ×ˢ Set.Ioo (-R) R)
    {y : ℝ} (hy : R / T₁ ≤ |y|) :
    deriv (selfSimProfile f T₁ T₂) y = 0 ∧
      deriv (deriv (selfSimProfile f T₁ T₂)) y = 0 := by
  rw [deriv_selfSimProfile, (hasDerivAt_deriv_selfSimProfile f T₁ T₂ y).deriv,
    intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
  refine ⟨setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_,
    setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_⟩
  · rw [dx_eq_zero_of_notMem_tsupport f
      (notMem_tsupport_of_box hT₁ hR hbox (Set.Ioc_subset_Icc_self ht) hy), mul_zero]
  · rw [dxx_eq_zero_of_notMem_tsupport f
      (notMem_tsupport_of_box hT₁ hR hbox (Set.Ioc_subset_Icc_self ht) hy), mul_zero]

private lemma intervalIntegral_mul_dt_eq (f : TestFunction upperHalfPlanePi ℝ 2)
    {T₁ T₂ R : ℝ} (hbox : tsupport (f : ℝ × ℝ → ℝ) ⊆ Set.Ioo T₁ T₂ ×ˢ Set.Ioo (-R) R) (y : ℝ) :
    (∫ t in T₁..T₂, t * dt f (t, t * y)) =
      -deriv (fun z ↦ z * selfSimProfile f T₁ T₂ z) y := by
  have hd_fun : ∀ t ∈ Set.uIcc T₁ T₂,
      HasDerivAt (fun s : ℝ ↦ s * f (s, s * y))
        (f (t, t * y) + t * (dt f (t, t * y) + y * dx f (t, t * y))) t := fun t _ ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ (s, s * y)) (1, y) t :=
      ((hasDerivAt_id t).prodMk ((hasDerivAt_id t).mul_const y)).congr_deriv (by simp)
    have hcomp := (f.contDiff.differentiable (by norm_num) (t, t * y)).hasFDerivAt.comp_hasDerivAt
      t hline
    have hdir : (1, y) = ((1, 0) : ℝ × ℝ) + y • ((0, 1) : ℝ × ℝ) := Prod.ext (by simp) (by simp)
    have hderiv_val : fderiv ℝ (f : ℝ × ℝ → ℝ) (t, t * y) (1, y) =
        dt f (t, t * y) + y * dx f (t, t * y) := by
      rw [hdir, map_add, map_smul, smul_eq_mul, dt_eq_fderiv, dx_eq_fderiv]
    exact ((hasDerivAt_id t).fun_mul hcomp).congr_deriv (by dsimp; rw [hderiv_val, one_mul])
  have hint_ftc : IntervalIntegrable
      (fun t ↦ f (t, t * y) + t * (dt f (t, t * y) + y * dx f (t, t * y))) volume T₁ T₂ :=
    ((f.continuous.comp (continuous_id.prodMk (continuous_id.mul continuous_const))).add
      (continuous_id.mul (((continuous_dt f).comp
        (continuous_id.prodMk (continuous_id.mul continuous_const))).add
        (continuous_const.mul ((continuous_dx f).comp
          (continuous_id.prodMk (continuous_id.mul continuous_const))))))).intervalIntegrable
      T₁ T₂
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_fun hint_ftc
  have hT₁_z : f (T₁, T₁ * y) = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
    (hbox hm).1.1.ne' rfl
  have hT₂_z : f (T₂, T₂ * y) = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
    (hbox hm).1.2.ne rfl
  rw [hT₁_z, hT₂_z, mul_zero, mul_zero, sub_self] at hftc
  have hi1 : IntervalIntegrable (fun t ↦ f (t, t * y)) volume T₁ T₂ :=
    (f.continuous.comp
      (continuous_id.prodMk (continuous_id.mul continuous_const))).intervalIntegrable T₁ T₂
  have hi2 : IntervalIntegrable (fun t ↦ t * dt f (t, t * y)) volume T₁ T₂ :=
    (continuous_id.mul ((continuous_dt f).comp
      (continuous_id.prodMk (continuous_id.mul continuous_const)))).intervalIntegrable T₁ T₂
  have hi3 : IntervalIntegrable (fun t ↦ y * (t * dx f (t, t * y))) volume T₁ T₂ :=
    (continuous_const.mul (continuous_id.mul ((continuous_dx f).comp
      (continuous_id.prodMk (continuous_id.mul continuous_const))))).intervalIntegrable T₁ T₂
  have hsplit : (∫ t in T₁..T₂, f (t, t * y) + t * (dt f (t, t * y) + y * dx f (t, t * y))) =
      selfSimProfile f T₁ T₂ y + (∫ t in T₁..T₂, t * dt f (t, t * y)) +
        y * deriv (selfSimProfile f T₁ T₂) y := by
    rw [show (fun t ↦ f (t, t * y) + t * (dt f (t, t * y) + y * dx f (t, t * y))) =
        fun t ↦ (f (t, t * y) + t * dt f (t, t * y)) + y * (t * dx f (t, t * y)) from
      funext fun t ↦ by ring,
      intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, ← deriv_selfSimProfile, selfSimProfile]
  have hd_mul : HasDerivAt (fun z ↦ z * selfSimProfile f T₁ T₂ z)
      (selfSimProfile f T₁ T₂ y + y * deriv (selfSimProfile f T₁ T₂) y) y := by
    rw [deriv_selfSimProfile]
    exact ((hasDerivAt_id y).fun_mul (hasDerivAt_selfSimProfile f T₁ T₂ y)).congr_deriv
      (by simp [one_mul])
  rw [hd_mul.deriv]
  linarith

/-- Measurability of `Real.sign` on `ℝ`. -/
lemma measurable_real_sign : Measurable Real.sign := by
  have heq : Real.sign = fun r : ℝ ↦ if r < 0 then (-1 : ℝ) else if 0 < r then 1 else 0 := by
    ext r; rcases lt_trichotomy r 0 with hr | rfl | hr
    · simp [hr, Real.sign_of_neg]
    · simp [Real.sign_zero]
    · simp [hr, hr.not_gt, Real.sign_of_pos]
  rw [heq]
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

/-- Pointwise bound `|Real.sign r| ≤ 1` for all `r : ℝ`. -/
lemma abs_real_sign_le_one (r : ℝ) : |Real.sign r| ≤ 1 := by
  rcases Real.sign_apply_eq r with h | h | h <;> rw [h] <;> norm_num

/-- Continuity of the advective flux `advectiveFlux (pwConstV uNode vVal)`. -/
lemma continuous_pwConstV_advectiveFlux {n : ℕ} (uNode : Fin (n + 1) → ℝ)
    (vVal : Fin n → ℝ) : Continuous (advectiveFlux (pwConstV uNode vVal)) := by
  rw [advectiveFlux_def]; exact continuous_intervalIntegral_pwConstV uNode vVal

/-- Continuity of the diffusion potential `diffusionPotential (pwConstA uNode aVal)`. -/
lemma continuous_pwConstA_diffusionPotential {n : ℕ} (uNode : Fin (n + 1) → ℝ)
    (aVal : Fin n → ℝ) : Continuous (diffusionPotential (pwConstA uNode aVal)) := by
  rw [diffusionPotential_def]; exact continuous_intervalIntegral_pwConstA_sq uNode aVal

/-- Exact 2D-to-1D reduction of the entropy integral for
`riemannSelfSimilarSol` and any nonnegative test function `f ∈ C_0^2(Π)`. -/
theorem integral_selfSimilar_entropy_eq_oneDim {n : ℕ} {hn : 0 < n}
    {uNode : Fin (n + 1) → ℝ} (hu_mono : StrictMono uNode) (vVal aVal : Fin n → ℝ)
    (ξ : Fin (riemannDim hn aVal) → ℝ) (k : ℝ)
    {f : TestFunction upperHalfPlanePi ℝ 2}
    {T₁ T₂ R : ℝ} (hT₁ : 0 < T₁) (hT : T₁ < T₂) (hR : 0 < R)
    (hbox : tsupport (f : ℝ × ℝ → ℝ) ⊆ Set.Ioo T₁ T₂ ×ˢ Set.Ioo (-R) R) :
    (∫ p in (upperHalfPlanePi : Set (ℝ × ℝ)),
      (|riemannAnsatz hn uNode vVal aVal ξ (p.2 / p.1) - k| * dt f p +
        Real.sign (riemannAnsatz hn uNode vVal aVal ξ (p.2 / p.1) - k) *
          ((advectiveFlux (pwConstV uNode vVal) (riemannAnsatz hn uNode vVal aVal ξ (p.2 / p.1)) -
              advectiveFlux (pwConstV uNode vVal) k) * dx f p +
            p.1 * (diffusionPotential (pwConstA uNode aVal)
                (riemannAnsatz hn uNode vVal aVal ξ (p.2 / p.1)) -
              diffusionPotential (pwConstA uNode aVal) k) * dxx f p))) =
      ∫ y : ℝ,
        (-|riemannAnsatz hn uNode vVal aVal ξ y - k| *
            deriv (fun z ↦ z * selfSimProfile f T₁ T₂ z) y +
          Real.sign (riemannAnsatz hn uNode vVal aVal ξ y - k) *
            ((advectiveFlux (pwConstV uNode vVal) (riemannAnsatz hn uNode vVal aVal ξ y) -
                advectiveFlux (pwConstV uNode vVal) k) *
              deriv (selfSimProfile f T₁ T₂) y +
              (diffusionPotential (pwConstA uNode aVal) (riemannAnsatz hn uNode vVal aVal ξ y) -
                diffusionPotential (pwConstA uNode aVal) k) *
                deriv (deriv (selfSimProfile f T₁ T₂)) y)) := by
  let w := riemannAnsatz hn uNode vVal aVal ξ
  let φ := advectiveFlux (pwConstV uNode vVal)
  let A := diffusionPotential (pwConstA uNode aVal)
  let G : ℝ × ℝ → ℝ := fun p ↦
    |w (p.2 / p.1) - k| * dt f p +
      Real.sign (w (p.2 / p.1) - k) *
        ((φ (w (p.2 / p.1)) - φ k) * dx f p + p.1 * (A (w (p.2 / p.1)) - A k) * dxx f p)
  have hw_meas : Measurable w := measurable_riemannAnsatz hu_mono vVal ξ
  have hφ_cont : Continuous φ := continuous_pwConstV_advectiveFlux uNode vVal
  have hA_cont : Continuous A := continuous_pwConstA_diffusionPotential uNode aVal
  have hIcc_cpct : IsCompact (Set.Icc (uNode 0) (uNode (Fin.last n))) := isCompact_Icc
  obtain ⟨M₁, hM₁⟩ := hIcc_cpct.exists_bound_of_continuousOn
    ((continuous_id.sub continuous_const).abs.continuousOn :
      ContinuousOn (fun u : ℝ ↦ |u - k|) _)
  obtain ⟨M₂, hM₂⟩ := hIcc_cpct.exists_bound_of_continuousOn
    ((hφ_cont.sub continuous_const).continuousOn : ContinuousOn (fun u : ℝ ↦ φ u - φ k) _)
  obtain ⟨M₃, hM₃⟩ := hIcc_cpct.exists_bound_of_continuousOn
    ((hA_cont.sub continuous_const).continuousOn : ContinuousOn (fun u : ℝ ↦ A u - A k) _)
  have hG_meas : Measurable G := by
    have hq : Measurable fun p : ℝ × ℝ ↦ w (p.2 / p.1) :=
      hw_meas.comp (measurable_snd.div measurable_fst)
    exact ((continuous_abs.measurable.comp (hq.sub measurable_const)).mul
      (continuous_dt f).measurable).add
      ((measurable_real_sign.comp (hq.sub measurable_const)).mul
        ((((hφ_cont.measurable.comp hq).sub measurable_const).mul
          (continuous_dx f).measurable).add
          ((measurable_fst.mul ((hA_cont.measurable.comp hq).sub measurable_const)).mul
            (continuous_dxx f).measurable)))
  have hG_bound : ∀ p : ℝ × ℝ,
      ‖G p‖ ≤ |M₁| * ‖dt f p‖ + |M₂| * ‖dx f p‖ + |M₃| * ‖p.1 * dxx f p‖ := fun p ↦ by
    have hw_mem := riemannAnsatz_mem_Icc hu_mono vVal ξ (p.2 / p.1)
    have hb₁ : |w (p.2 / p.1) - k| ≤ |M₁| := by
      have hm := hM₁ (w (p.2 / p.1)) hw_mem
      rw [Real.norm_eq_abs, abs_abs] at hm
      exact hm.trans (le_abs_self M₁)
    have hb₂ : |φ (w (p.2 / p.1)) - φ k| ≤ |M₂| := by
      have hm := hM₂ (w (p.2 / p.1)) hw_mem
      rw [Real.norm_eq_abs] at hm
      exact hm.trans (le_abs_self M₂)
    have hb₃ : |A (w (p.2 / p.1)) - A k| ≤ |M₃| := by
      have hm := hM₃ (w (p.2 / p.1)) hw_mem
      rw [Real.norm_eq_abs] at hm
      exact hm.trans (le_abs_self M₃)
    have hs := abs_real_sign_le_one (w (p.2 / p.1) - k)
    rw [Real.norm_eq_abs]
    calc |G p|
        ≤ |w (p.2 / p.1) - k| * |dt f p| +
            |Real.sign (w (p.2 / p.1) - k)| *
              (|φ (w (p.2 / p.1)) - φ k| * |dx f p| +
                |A (w (p.2 / p.1)) - A k| * |p.1 * dxx f p|) := by
          dsimp only [G]
          refine (abs_add_le _ _).trans (add_le_add (by rw [abs_mul, abs_abs]) ?_)
          rw [abs_mul]; gcongr
          refine (abs_add_le _ _).trans (add_le_add (by rw [abs_mul]) ?_)
          rw [show p.1 * (A (w (p.2 / p.1)) - A k) * dxx f p =
            (A (w (p.2 / p.1)) - A k) * (p.1 * dxx f p) by ring, abs_mul]
      _ ≤ |M₁| * |dt f p| + 1 * (|M₂| * |dx f p| + |M₃| * |p.1 * dxx f p|) := by gcongr
      _ = |M₁| * ‖dt f p‖ + |M₂| * ‖dx f p‖ + |M₃| * ‖p.1 * dxx f p‖ := by
          simp only [Real.norm_eq_abs]; ring
  have hG_int : Integrable G volume :=
    (((integrable_dt f).norm.const_mul |M₁|).add ((integrable_dx f).norm.const_mul |M₂|)).add
      ((integrable_fst_mul_dxx f).norm.const_mul |M₃|) |>.mono'
        hG_meas.aestronglyMeasurable (ae_of_all _ hG_bound)
  have hG_zero_compl : ∀ p ∉ (upperHalfPlanePi : Set (ℝ × ℝ)), G p = 0 := fun p hp ↦ by
    have hnt : p ∉ tsupport (f : ℝ × ℝ → ℝ) := fun hm ↦ hp (f.tsupport_subset hm)
    dsimp only [G]
    rw [dt_eq_zero_of_notMem_tsupport f hnt, dx_eq_zero_of_notMem_tsupport f hnt,
      dxx_eq_zero_of_notMem_tsupport f hnt]
    ring
  have hG_zero_box : ∀ p : ℝ × ℝ, p.1 ∉ Set.Ioc T₁ T₂ → G p = 0 := fun p hp ↦ by
    have hnt : p ∉ tsupport (f : ℝ × ℝ → ℝ) := fun hm ↦ hp (Set.Ioo_subset_Ioc_self (hbox hm).1)
    dsimp only [G]
    rw [dt_eq_zero_of_notMem_tsupport f hnt, dx_eq_zero_of_notMem_tsupport f hnt,
      dxx_eq_zero_of_notMem_tsupport f hnt]
    ring
  let H : ℝ × ℝ → ℝ := fun q ↦ if q.1 ∈ Set.Ioc T₁ T₂ then q.1 * G (q.1, q.1 * q.2) else 0
  have hH_meas : Measurable H := by
    refine Measurable.ite (measurableSet_Ioc.preimage measurable_fst) ?_ measurable_const
    exact measurable_fst.mul
      (hG_meas.comp (measurable_fst.prodMk (measurable_fst.mul measurable_snd)))
  obtain ⟨N₁, hN₁⟩ := f.hasCompactSupport.isCompact.exists_bound_of_continuousOn
    (continuous_dt f).continuousOn
  obtain ⟨N₂, hN₂⟩ := f.hasCompactSupport.isCompact.exists_bound_of_continuousOn
    (continuous_dx f).continuousOn
  obtain ⟨N₃, hN₃⟩ := f.hasCompactSupport.isCompact.exists_bound_of_continuousOn
    (continuous_dxx f).continuousOn
  have hbd_dt : ∀ p : ℝ × ℝ, |dt f p| ≤ max N₁ 0 := fun p ↦ by
    by_cases hp : p ∈ tsupport (f : ℝ × ℝ → ℝ)
    · have h := hN₁ p hp; rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ _)
    · rw [dt_eq_zero_of_notMem_tsupport f hp, abs_zero]; exact le_max_right _ _
  have hbd_dx : ∀ p : ℝ × ℝ, |dx f p| ≤ max N₂ 0 := fun p ↦ by
    by_cases hp : p ∈ tsupport (f : ℝ × ℝ → ℝ)
    · have h := hN₂ p hp; rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ _)
    · rw [dx_eq_zero_of_notMem_tsupport f hp, abs_zero]; exact le_max_right _ _
  have hbd_dxx : ∀ p : ℝ × ℝ, |dxx f p| ≤ max N₃ 0 := fun p ↦ by
    by_cases hp : p ∈ tsupport (f : ℝ × ℝ → ℝ)
    · have h := hN₃ p hp; rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ _)
    · rw [dxx_eq_zero_of_notMem_tsupport f hp, abs_zero]; exact le_max_right _ _
  let Kbox : Set (ℝ × ℝ) := Set.Icc T₁ T₂ ×ˢ Set.Icc (-R / T₁) (R / T₁)
  have hKbox_fin : volume Kbox ≠ ⊤ := (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  have hT₂_pos : 0 < T₂ := hT₁.trans hT
  let CH : ℝ := T₂ * (|M₁| * max N₁ 0 + |M₂| * max N₂ 0 + |M₃| * (T₂ * max N₃ 0))
  have hH_supp : ∀ q ∉ Kbox, H q = 0 := fun q hq ↦ by
    dsimp only [H]
    split_ifs with hqt
    · have hq_nmem : (q.1, q.1 * q.2) ∉ tsupport (f : ℝ × ℝ → ℝ) := fun hm ↦ by
        have hboxm := hbox hm
        have hqt' : q.1 ∈ Set.Icc T₁ T₂ := Set.Ioc_subset_Icc_self hqt
        have hq2 : q.2 ∈ Set.Icc (-R / T₁) (R / T₁) := by
          by_contra hnot
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
          have hq1_pos : 0 < q.1 := hT₁.trans hqt.1
          rcases hnot with hl | hr
          · have hlt : q.1 * q.2 < -R := by
              have h1 : q.1 * q.2 < q.1 * (-R / T₁) := mul_lt_mul_of_pos_left hl hq1_pos
              have h2 : q.1 * (-R / T₁) ≤ T₁ * (-R / T₁) := by
                rw [neg_div, mul_neg, mul_neg, neg_le_neg_iff]
                exact mul_le_mul_of_nonneg_right hqt.1.le (div_nonneg hR.le hT₁.le)
              have h3 : T₁ * (-R / T₁) = -R := by field_simp [hT₁.ne']
              linarith
            exact absurd hlt hboxm.2.1.not_gt
          · have hgt : R < q.1 * q.2 := by
              have h1 : q.1 * (R / T₁) < q.1 * q.2 := mul_lt_mul_of_pos_left hr hq1_pos
              have h2 : T₁ * (R / T₁) ≤ q.1 * (R / T₁) :=
                mul_le_mul_of_nonneg_right hqt.1.le (div_nonneg hR.le hT₁.le)
              have h3 : T₁ * (R / T₁) = R := by field_simp [hT₁.ne']
              linarith
            exact absurd hgt hboxm.2.2.not_gt
        exact hq ⟨hqt', hq2⟩
      dsimp only [G]
      rw [dt_eq_zero_of_notMem_tsupport f hq_nmem, dx_eq_zero_of_notMem_tsupport f hq_nmem,
        dxx_eq_zero_of_notMem_tsupport f hq_nmem]
      ring
    · rfl
  have hH_int : Integrable H volume := by
    have h_on : IntegrableOn H Kbox volume :=
      (integrableOn_const (hs := hKbox_fin) (C := CH)).mono'
        hH_meas.aestronglyMeasurable.restrict <| by
          filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with q hq
          dsimp only [H]
          split_ifs with hqt
          · have hq1_pos : 0 < q.1 := hT₁.trans hqt.1
            have hq1_le : q.1 ≤ T₂ := hqt.2
            have hbd := hG_bound (q.1, q.1 * q.2)
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos hq1_pos]
            refine mul_le_mul hq1_le (hbd.trans ?_) (abs_nonneg _) hT₂_pos.le
            rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hq1_pos]
            have hd1 := hbd_dt (q.1, q.1 * q.2)
            have hd2 := hbd_dx (q.1, q.1 * q.2)
            have hd3 := hbd_dxx (q.1, q.1 * q.2)
            gcongr
          · simp only [norm_zero]
            positivity
    exact (integrableOn_iff_integrable_of_support_subset fun q hq ↦
      by_contra fun hnk ↦ hq (hH_supp q hnk)).mp h_on
  have h2D : (∫ p in (upperHalfPlanePi : Set (ℝ × ℝ)), G p) = ∫ q : ℝ × ℝ, H q := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hG_zero_compl, Measure.volume_eq_prod,
      integral_prod _ (by rw [← Measure.volume_eq_prod]; exact hG_int),
      integral_prod _ (by rw [← Measure.volume_eq_prod]; exact hH_int)]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    by_cases ht : t ∈ Set.Ioc T₁ T₂
    · have ht_pos : 0 < t := hT₁.trans ht.1
      have hcomp := Measure.integral_comp_mul_left (fun x ↦ G (t, x)) t
      have hH_t : (fun y ↦ H (t, y)) = fun y ↦ t * G (t, t * y) := funext fun y ↦ by
        dsimp only [H]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]
      change (∫ x : ℝ, G (t, x)) = ∫ y : ℝ, H (t, y)
      rw [hH_t, integral_const_mul, hcomp, smul_eq_mul, abs_of_pos (inv_pos.mpr ht_pos),
        mul_inv_cancel_left₀ ht_pos.ne']
    · have hG_t : ∀ x, G (t, x) = 0 := fun x ↦ hG_zero_box (t, x) ht
      have hH_t : ∀ y, H (t, y) = 0 := fun y ↦ by
        dsimp only [H]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht]
      change (∫ x : ℝ, G (t, x)) = ∫ y : ℝ, H (t, y)
      simp [hG_t, hH_t]
  rw [h2D, Measure.volume_eq_prod,
    integral_prod_symm _ (by rw [← Measure.volume_eq_prod]; exact hH_int)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  have hHy : (fun t : ℝ ↦ H (t, y)) = (Set.Ioc T₁ T₂).indicator (fun t ↦ t * G (t, t * y)) :=
    funext fun t ↦ by
      by_cases ht : t ∈ Set.Ioc T₁ T₂
      · dsimp only [H]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd ht h), Set.indicator_of_mem ht]
      · dsimp only [H]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ht), Set.indicator_of_notMem ht]
  dsimp only
  rw [hHy, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hT.le]
  have hsimp : ∀ t ∈ Set.Icc T₁ T₂,
      t * G (t, t * y) =
        |w y - k| * (t * dt f (t, t * y)) +
          Real.sign (w y - k) *
            ((φ (w y) - φ k) * (t * dx f (t, t * y)) +
              (A (w y) - A k) * (t ^ 2 * dxx f (t, t * y))) := fun t ht ↦ by
    have ht_ne : t ≠ 0 := (hT₁.trans_le ht.1).ne'
    dsimp only [G]
    rw [mul_div_cancel_left₀ y ht_ne]
    ring
  rw [intervalIntegral.integral_congr (fun t ht ↦ hsimp t (Set.uIcc_of_le hT.le ▸ ht))]
  have hi_dt : IntervalIntegrable (fun t ↦ t * dt f (t, t * y)) volume T₁ T₂ :=
    (continuous_id.mul ((continuous_dt f).comp
      (continuous_id.prodMk (continuous_id.mul continuous_const)))).intervalIntegrable T₁ T₂
  have hi_dx : IntervalIntegrable (fun t ↦ t * dx f (t, t * y)) volume T₁ T₂ :=
    (continuous_id.mul ((continuous_dx f).comp
      (continuous_id.prodMk (continuous_id.mul continuous_const)))).intervalIntegrable T₁ T₂
  have hi_dxx : IntervalIntegrable (fun t ↦ t ^ 2 * dxx f (t, t * y)) volume T₁ T₂ :=
    ((continuous_id.pow 2).mul ((continuous_dxx f).comp
      (continuous_id.prodMk (continuous_id.mul continuous_const)))).intervalIntegrable T₁ T₂
  have h_lin1 : (∫ t in T₁..T₂,
      |w y - k| * (t * dt f (t, t * y)) +
        Real.sign (w y - k) *
          ((φ (w y) - φ k) * (t * dx f (t, t * y)) +
            (A (w y) - A k) * (t ^ 2 * dxx f (t, t * y)))) =
      |w y - k| * (∫ t in T₁..T₂, t * dt f (t, t * y)) +
        Real.sign (w y - k) *
          ((φ (w y) - φ k) * (∫ t in T₁..T₂, t * dx f (t, t * y)) +
            (A (w y) - A k) * (∫ t in T₁..T₂, t ^ 2 * dxx f (t, t * y))) := by
    rw [intervalIntegral.integral_add (hi_dt.const_mul _)
        (((hi_dx.const_mul _).add (hi_dxx.const_mul _)).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hi_dx.const_mul _) (hi_dxx.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [h_lin1, intervalIntegral_mul_dt_eq f hbox y, ← deriv_selfSimProfile,
    ← (hasDerivAt_deriv_selfSimProfile f T₁ T₂ y).deriv]
  dsimp only [w, φ, A]
  ring

end SelfSimilarReduction

/-! ### 3. Piecewise integration by parts and cluster boundary flux estimates -/

section PiecewiseIBP

/-- Monotonicity of the diffusion potential `diffusionPotential (pwConstA uNode aVal)`. -/
lemma monotone_diffusionPotential_pwConstA {n : ℕ} (uNode : Fin (n + 1) → ℝ)
    (aVal : Fin n → ℝ) : Monotone (diffusionPotential (pwConstA uNode aVal)) := by
  intro u₁ u₂ hle
  rw [diffusionPotential_apply, diffusionPotential_apply]
  have h1 := intervalIntegrable_pwConstA_sq uNode aVal 0 u₁
  have h2 := intervalIntegrable_pwConstA_sq uNode aVal u₁ u₂
  have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
  have hnn : 0 ≤ ∫ s in u₁..u₂, pwConstA uNode aVal s ^ 2 :=
    intervalIntegral.integral_nonneg hle fun s _ ↦ sq_nonneg _
  linarith

/-- Boundary flux term produced by piecewise integration by parts of the 1D entropy integral. -/
noncomputable def bdryFluxTerm (φ A : ℝ → ℝ) (k c Ψc Ψ'c s u D' : ℝ) : ℝ :=
  s * (((φ u - φ k) - c * (u - k) - D') * Ψc + (A u - A k) * Ψ'c)

/-- Unapplied defining formula for `bdryFluxTerm`. -/
theorem bdryFluxTerm_def :
    bdryFluxTerm = fun (φ A : ℝ → ℝ) (k c Ψc Ψ'c s u D' : ℝ) ↦
      s * (((φ u - φ k) - c * (u - k) - D') * Ψc + (A u - A k) * Ψ'c) := by
  ext φ A k c Ψc Ψ'c s u D'; rw [bdryFluxTerm]

/-- Pointwise evaluation formula for `bdryFluxTerm`. -/
@[simp]
theorem bdryFluxTerm_apply (φ A : ℝ → ℝ) (k c Ψc Ψ'c s u D' : ℝ) :
    bdryFluxTerm φ A k c Ψc Ψ'c s u D' =
      s * (((φ u - φ k) - c * (u - k) - D') * Ψc + (A u - A k) * Ψ'c) := by
  rw [bdryFluxTerm]

/-- Nonnegativity of the jump in `bdryFluxTerm` across a breakpoint cluster satisfying diffusion
continuity, the Rankine–Hugoniot balance, and the Oleinik condition. -/
lemma cluster_boundary_sum_nonneg {φ A : ℝ → ℝ} (hA_mono : Monotone A)
    {k c uL AL' uR AR' Ψc Ψ'c sL sR : ℝ} (huLR : uL ≤ uR) (hA_eq : A uR - A uL = 0)
    (hRH : -c * (uR - uL) + (φ uR - φ uL) - (AR' - AL') = 0)
    (hOl : ∀ w ∈ Set.Icc uL uR, -c * (uR - w) + (φ uR - φ w) - AR' ≤ 0)
    (hAL' : 0 ≤ AL') (hAR' : 0 ≤ AR') (hΨc : 0 ≤ Ψc)
    (hsL : (k < uL → sL = 1) ∧ (uL < k → sL = -1) ∧ (uL = k → sL * (-AL') = AL'))
    (hsR : (k < uR → sR = 1) ∧ (uR < k → sR = -1) ∧ (uR = k → -sR * (-AR') = AR')) :
    0 ≤ bdryFluxTerm φ A k c Ψc Ψ'c sL uL AL' - bdryFluxTerm φ A k c Ψc Ψ'c sR uR AR' := by
  have hAu : A uR = A uL := sub_eq_zero.mp hA_eq
  rcases lt_or_ge k uL with hkL | hLk
  · rw [bdryFluxTerm, bdryFluxTerm, hsL.1 hkL, hsR.1 (hkL.trans_le huLR), hAu]
    have h0 : -((φ uR - φ uL) - c * (uR - uL) - (AR' - AL')) = 0 := by linarith
    have heq : 1 * (((φ uL - φ k) - c * (uL - k) - AL') * Ψc + (A uL - A k) * Ψ'c) -
        1 * (((φ uR - φ k) - c * (uR - k) - AR') * Ψc + (A uL - A k) * Ψ'c) =
        (-((φ uR - φ uL) - c * (uR - uL) - (AR' - AL'))) * Ψc := by ring
    rw [heq, h0, zero_mul]
  · rcases lt_or_ge uR k with huRk | hkR
    · rw [bdryFluxTerm, bdryFluxTerm, hsL.2.1 (huLR.trans_lt huRk), hsR.2.1 huRk, hAu]
      have h0 : (φ uR - φ uL) - c * (uR - uL) - (AR' - AL') = 0 := by linarith
      have heq : (-1) * (((φ uL - φ k) - c * (uL - k) - AL') * Ψc + (A uL - A k) * Ψ'c) -
          (-1) * (((φ uR - φ k) - c * (uR - k) - AR') * Ψc + (A uL - A k) * Ψ'c) =
          ((φ uR - φ uL) - c * (uR - uL) - (AR' - AL')) * Ψc := by ring
      rw [heq, h0, zero_mul]
    · have hAkL : A k = A uL := le_antisymm ((hA_mono hkR).trans_eq hAu) (hA_mono hLk)
      have hAkR : A k = A uR := hAkL.trans hAu.symm
      rcases eq_or_lt_of_le hLk with rfl | hLlt <;> rcases eq_or_lt_of_le hkR with hkeq | hklt
      · subst hkeq
        rw [bdryFluxTerm, bdryFluxTerm]
        simp only [sub_self, mul_zero, zero_mul, add_zero, zero_sub]
        have heq : sL * (-AL' * Ψc) - sR * (-AR' * Ψc) =
            (sL * (-AL') + -sR * (-AR')) * Ψc := by ring
        rw [heq, hsL.2.2 rfl, hsR.2.2 rfl]
        exact mul_nonneg (add_nonneg hAL' hAR') hΨc
      · rw [bdryFluxTerm, bdryFluxTerm, hsR.1 hklt, hAu]
        simp only [sub_self, mul_zero, zero_mul, add_zero, zero_sub]
        have heq : sL * (-AL' * Ψc) - 1 * (((φ uR - φ uL) - c * (uR - uL) - AR') * Ψc) =
            (sL * (-AL') - ((φ uR - φ uL) - c * (uR - uL) - AR')) * Ψc := by ring
        have hrem : -((φ uR - φ uL) - c * (uR - uL) - AR') = AL' := by linarith
        rw [heq, hsL.2.2 rfl, sub_eq_add_neg, hrem]
        exact mul_nonneg (by linarith) hΨc
      · subst hkeq
        rw [bdryFluxTerm, bdryFluxTerm, hsL.2.1 hLlt, hAu]
        simp only [sub_self, mul_zero, zero_mul, add_zero, zero_sub]
        have heq : (-1) * (((φ uL - φ k) - c * (uL - k) - AL') * Ψc) - sR * (-AR' * Ψc) =
            (-((φ uL - φ k) - c * (uL - k) - AL') + -sR * (-AR')) * Ψc := by ring
        have hrem : -((φ uL - φ k) - c * (uL - k) - AL') = AR' := by linarith
        rw [heq, hsR.2.2 rfl, hrem]
        exact mul_nonneg (by linarith) hΨc
      · rw [bdryFluxTerm, bdryFluxTerm, hsL.2.1 hLlt, hsR.1 hklt, hAu, hAkL]
        simp only [sub_self, zero_mul, add_zero]
        have heq : (-1) * (((φ uL - φ k) - c * (uL - k) - AL') * Ψc) -
            1 * (((φ uR - φ k) - c * (uR - k) - AR') * Ψc) =
            (-((φ uL - φ k) - c * (uL - k) - AL') -
              ((φ uR - φ k) - c * (uR - k) - AR')) * Ψc := by ring
        have hOlk := hOl k ⟨hLlt.le, hklt.le⟩
        have hcoef : 0 ≤ -((φ uL - φ k) - c * (uL - k) - AL') -
            ((φ uR - φ k) - c * (uR - k) - AR') := by linarith
        rw [heq]
        exact mul_nonneg hcoef hΨc

private lemma hasDerivAt_selfSimAntideriv_Ioo {n : ℕ} {hn : 0 < n} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (vVal aVal : Fin n → ℝ)
    {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : Monotone ξ)
    (k : ℝ) (f : TestFunction upperHalfPlanePi ℝ 2) (T₁ T₂ s : ℝ) {i : ℕ}
    (hi : i ≤ riemannDim hn aVal) {y : ℝ}
    (hy1 : riemannBreak hn aVal ξ i < (y : EReal))
    (hy2 : (y : EReal) < riemannBreak hn aVal ξ (i + 1))
    (hs1 : Real.sign (riemannAnsatz hn uNode vVal aVal ξ y - k) = s)
    (hs2 : |riemannAnsatz hn uNode vVal aVal ξ y - k| =
      s * (riemannAnsatz hn uNode vVal aVal ξ y - k)) :
    let w := riemannAnsatz hn uNode vVal aVal ξ
    let φ := advectiveFlux (pwConstV uNode vVal)
    let A := diffusionPotential (pwConstA uNode aVal)
    let Ψ := selfSimProfile f T₁ T₂
    HasDerivAt
      (fun z ↦ s * (((φ (w z) - φ k) - z * (w z - k) - deriv (A ∘ w) z) * Ψ z +
        (A (w z) - A k) * deriv Ψ z))
      (-|w y - k| * deriv (fun z ↦ z * Ψ z) y +
        Real.sign (w y - k) * ((φ (w y) - φ k) * deriv Ψ y +
          (A (w y) - A k) * deriv (deriv Ψ) y)) y := by
  intro w φ A Ψ
  have hmem : ∀ᶠ z : ℝ in 𝓝 y, riemannBreak hn aVal ξ i < (z : EReal) ∧
      (z : EReal) < riemannBreak hn aVal ξ (i + 1) :=
    (isOpen_Ioo.preimage continuous_coe_real_ereal).mem_nhds ⟨hy1, hy2⟩
  have hφ_eq : φ ∘ w = fun z ↦ ∫ t in (0 : ℝ)..w z, pwConstV uNode vVal t := by
    ext z; exact advectiveFlux_apply _ _
  have hA_eq : A ∘ w = fun z ↦ ∫ t in (0 : ℝ)..w z, pwConstA uNode aVal t ^ 2 := by
    ext z; exact diffusionPotential_apply _ _
  have hbundle : HasDerivAt w (deriv w y) y ∧ HasDerivAt (φ ∘ w) (deriv (φ ∘ w) y) y ∧
      HasDerivAt (A ∘ w) (deriv (A ∘ w) y) y ∧
      HasDerivAt (deriv (A ∘ w)) (deriv^[2] (A ∘ w) y) y := by
    by_cases hpos : ∃ hin : i < n, 0 < aVal ⟨i, hin⟩
    · obtain ⟨hin, ha⟩ := hpos
      have hw := hasDerivAt_riemannAnsatz_Ioo_pos uNode vVal hξ hi hin ha hy1 hy2
      have hφ := hasDerivAt_flux_riemannAnsatz_Ioo_pos hu_mono vVal hξ hi hin ha hy1 hy2
      have hA := hasDerivAt_diffFlux_riemannAnsatz_Ioo_pos hu_mono vVal hξ hi hin ha hy1 hy2
      rw [← hφ_eq] at hφ
      rw [← hA_eq] at hA
      let C := aVal ⟨i, hin⟩ *
        (uNode ⟨i + 1, Nat.succ_lt_succ hin⟩ - uNode ⟨i, Nat.lt_succ_of_lt hin⟩) /
        (extGaussCDF ((riemannBreak hn aVal ξ (i + 1) - vVal ⟨i, hin⟩) / aVal ⟨i, hin⟩) -
          extGaussCDF ((riemannBreak hn aVal ξ i - vVal ⟨i, hin⟩) / aVal ⟨i, hin⟩))
      have hdA_ev : deriv (A ∘ w) =ᶠ[𝓝 y]
          fun z ↦ C * gaussianPDFReal 0 1 ((z - vVal ⟨i, hin⟩) / aVal ⟨i, hin⟩) :=
        hmem.mono fun z hz ↦ by
          rw [hA_eq]
          exact deriv_diffFlux_riemannAnsatz_Ioo_pos hu_mono vVal hξ hi hin ha hz.1 hz.2
      have hdA0 :=
        (hasDerivAt_deriv_pieceGauss C (vVal ⟨i, hin⟩) (aVal ⟨i, hin⟩) y).congr_of_eventuallyEq
          hdA_ev
      have hdA : HasDerivAt (deriv (A ∘ w)) (deriv^[2] (A ∘ w) y) y := by
        change HasDerivAt (deriv (A ∘ w)) (deriv (deriv (A ∘ w)) y) y
        rw [hdA0.deriv]; exact hdA0
      exact ⟨hw.deriv ▸ hw, hφ.deriv ▸ hφ, hA.deriv ▸ hA, hdA⟩
    · have ha0 : ∀ hin : i < n, aVal ⟨i, hin⟩ ≤ 0 := fun hin ↦ not_lt.mp fun h ↦ hpos ⟨hin, h⟩
      have hw0 := hasDerivAt_riemannAnsatz_Ioo_zero uNode vVal hξ hi ha0 hy1 hy2
      let hc_val := uNode ⟨i, Nat.lt_succ_of_le (hi.trans (riemannDim_le hn aVal))⟩
      have hev_w : w =ᶠ[𝓝 y] fun _ ↦ hc_val :=
        hmem.mono fun z hz ↦ riemannAnsatz_eq_of_mem_Ioo_zero uNode vVal hξ hi ha0 hz.1 hz.2
      have hφ0 : HasDerivAt (φ ∘ w) 0 y :=
        (hasDerivAt_const y (φ hc_val)).congr_of_eventuallyEq (hev_w.mono fun z hz ↦ by
          dsimp only [Function.comp_apply]; rw [hz])
      have hA0 : HasDerivAt (A ∘ w) 0 y :=
        (hasDerivAt_const y (A hc_val)).congr_of_eventuallyEq (hev_w.mono fun z hz ↦ by
          dsimp only [Function.comp_apply]; rw [hz])
      have hdA_ev : deriv (A ∘ w) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
        hmem.mono fun z hz ↦ by
          rw [hA_eq]
          exact (hasDerivAt_diffFlux_riemannAnsatz_Ioo_zero uNode vVal hξ hi ha0 hz.1 hz.2).deriv
      have hdA0 : HasDerivAt (deriv (A ∘ w)) 0 y :=
        (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq hdA_ev
      have hdA : HasDerivAt (deriv (A ∘ w)) (deriv^[2] (A ∘ w) y) y := by
        change HasDerivAt (deriv (A ∘ w)) (deriv (deriv (A ∘ w)) y) y
        rw [hdA0.deriv]; exact hdA0
      exact ⟨hw0.deriv ▸ hw0, hφ0.deriv ▸ hφ0, hA0.deriv ▸ hA0, hdA⟩
  rcases hbundle with ⟨hw, hφ, hA, hdA⟩
  have hΨ : HasDerivAt Ψ (deriv Ψ y) y :=
    ((contDiff_selfSimProfile f T₁ T₂).differentiable (by norm_num) y).hasDerivAt
  have hdΨ : HasDerivAt (deriv Ψ) (deriv (deriv Ψ) y) y :=
    (hasDerivAt_deriv_selfSimProfile f T₁ T₂ y).differentiableAt.hasDerivAt
  have hΨ_mul : deriv (fun z ↦ z * Ψ z) y = Ψ y + y * deriv Ψ y := by
    have h := (hasDerivAt_id y).fun_mul hΨ
    simpa [one_mul] using h.deriv
  have hcoef : HasDerivAt (fun z ↦ (φ (w z) - φ k) - z * (w z - k) - deriv (A ∘ w) z)
      (deriv (φ ∘ w) y - ((w y - k) + y * deriv w y) - deriv^[2] (A ∘ w) y) y := by
    have h1 : HasDerivAt (fun z ↦ φ (w z) - φ k) (deriv (φ ∘ w) y) y := hφ.sub_const _
    have h2 : HasDerivAt (fun z ↦ z * (w z - k)) ((w y - k) + y * deriv w y) y := by
      simpa [one_mul] using (hasDerivAt_id y).fun_mul (hw.sub_const k)
    exact (h1.sub h2).sub hdA
  have hmain := (((hcoef.fun_mul hΨ).add ((hA.sub_const (A k)).fun_mul hdΨ)).const_mul s)
  have hode := riemannAnsatz_conservative_ode_of_mem_Ioo hu_mono vVal hξ hi hy1 hy2
  rw [← hφ_eq, ← hA_eq] at hode
  refine hmain.congr_deriv ?_
  rw [hs1, hs2, hΨ_mul]
  have hid : (deriv (φ ∘ w) y - ((w y - k) + y * deriv w y) - deriv^[2] (A ∘ w) y) * Ψ y +
      ((φ (w y) - φ k) - y * (w y - k) - deriv (A ∘ w) y) * deriv Ψ y +
      (deriv (A ∘ w) y * deriv Ψ y + (A (w y) - A k) * deriv (deriv Ψ) y) =
      (deriv (φ ∘ w) y - y * deriv w y - deriv^[2] (A ∘ w) y) * Ψ y -
        (w y - k) * (Ψ y + y * deriv Ψ y) +
        ((φ (w y) - φ k) * deriv Ψ y + (A (w y) - A k) * deriv (deriv Ψ) y) := by ring
  dsimp only [Function.comp_apply]
  rw [hid, hode]
  ring

/-- Piecewise integration by parts of the 1D self-similar entropy integral on an ansatz
continuity subinterval `(α, β) ⊆ (ξ_i, ξ_{i+1})` where `sign(w - k)` is constant. -/
lemma piecewise_ibp_Ioo {n : ℕ} {hn : 0 < n} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (vVal aVal : Fin n → ℝ)
    {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : Monotone ξ)
    (k : ℝ) (f : TestFunction upperHalfPlanePi ℝ 2) (T₁ T₂ s : ℝ) {i : ℕ}
    (hi : i ≤ riemannDim hn aVal) {α β : ℝ} (hαβ : α < β)
    (hα_le : riemannBreak hn aVal ξ i ≤ (α : EReal))
    (hβ_le : (β : EReal) ≤ riemannBreak hn aVal ξ (i + 1))
    (hs : ∀ y ∈ Set.Ioo α β, Real.sign (riemannAnsatz hn uNode vVal aVal ξ y - k) = s ∧
      |riemannAnsatz hn uNode vVal aVal ξ y - k| =
        s * (riemannAnsatz hn uNode vVal aVal ξ y - k))
    {wα wβ AL'α AR'β : ℝ}
    (hwα : Tendsto (riemannAnsatz hn uNode vVal aVal ξ) (𝓝[>] α) (𝓝 wα))
    (hwβ : Tendsto (riemannAnsatz hn uNode vVal aVal ξ) (𝓝[<] β) (𝓝 wβ))
    (hdAα : Tendsto (deriv (diffusionPotential (pwConstA uNode aVal) ∘
      riemannAnsatz hn uNode vVal aVal ξ)) (𝓝[>] α) (𝓝 AL'α))
    (hdAβ : Tendsto (deriv (diffusionPotential (pwConstA uNode aVal) ∘
      riemannAnsatz hn uNode vVal aVal ξ)) (𝓝[<] β) (𝓝 AR'β))
    (hJ_int : IntervalIntegrable (fun y ↦
      -|riemannAnsatz hn uNode vVal aVal ξ y - k| *
          deriv (fun z ↦ z * selfSimProfile f T₁ T₂ z) y +
        Real.sign (riemannAnsatz hn uNode vVal aVal ξ y - k) *
          ((advectiveFlux (pwConstV uNode vVal) (riemannAnsatz hn uNode vVal aVal ξ y) -
              advectiveFlux (pwConstV uNode vVal) k) *
            deriv (selfSimProfile f T₁ T₂) y +
            (diffusionPotential (pwConstA uNode aVal) (riemannAnsatz hn uNode vVal aVal ξ y) -
              diffusionPotential (pwConstA uNode aVal) k) *
              deriv (deriv (selfSimProfile f T₁ T₂)) y)) volume α β) :
    (∫ y in α..β,
      -|riemannAnsatz hn uNode vVal aVal ξ y - k| *
          deriv (fun z ↦ z * selfSimProfile f T₁ T₂ z) y +
        Real.sign (riemannAnsatz hn uNode vVal aVal ξ y - k) *
          ((advectiveFlux (pwConstV uNode vVal) (riemannAnsatz hn uNode vVal aVal ξ y) -
              advectiveFlux (pwConstV uNode vVal) k) *
            deriv (selfSimProfile f T₁ T₂) y +
            (diffusionPotential (pwConstA uNode aVal) (riemannAnsatz hn uNode vVal aVal ξ y) -
              diffusionPotential (pwConstA uNode aVal) k) *
              deriv (deriv (selfSimProfile f T₁ T₂)) y)) =
      bdryFluxTerm (advectiveFlux (pwConstV uNode vVal)) (diffusionPotential (pwConstA uNode aVal))
        k β (selfSimProfile f T₁ T₂ β) (deriv (selfSimProfile f T₁ T₂) β) s wβ AR'β -
      bdryFluxTerm (advectiveFlux (pwConstV uNode vVal)) (diffusionPotential (pwConstA uNode aVal))
        k α (selfSimProfile f T₁ T₂ α) (deriv (selfSimProfile f T₁ T₂) α) s wα AL'α := by
  let w := riemannAnsatz hn uNode vVal aVal ξ
  let φ := advectiveFlux (pwConstV uNode vVal)
  let A := diffusionPotential (pwConstA uNode aVal)
  let Ψ := selfSimProfile f T₁ T₂
  let Q : ℝ → ℝ := fun z ↦ s * (((φ (w z) - φ k) - z * (w z - k) - deriv (A ∘ w) z) * Ψ z +
    (A (w z) - A k) * deriv Ψ z)
  have hcd_Ψ : ContDiff ℝ 2 Ψ := contDiff_selfSimProfile f T₁ T₂
  have hΨ_cont : Continuous Ψ := hcd_Ψ.continuous
  have hdΨ_cont : Continuous (deriv Ψ) := hcd_Ψ.continuous_deriv (by norm_num)
  have hφ_cont : Continuous φ := continuous_pwConstV_advectiveFlux uNode vVal
  have hA_cont : Continuous A := continuous_pwConstA_diffusionPotential uNode aVal
  have h_tendsto : ∀ {c wc Dc : ℝ} {F : Filter ℝ} (hc : Tendsto id F (𝓝 c))
      (hwc : Tendsto w F (𝓝 wc)) (hDc : Tendsto (deriv (A ∘ w)) F (𝓝 Dc)),
      Tendsto Q F (𝓝 (bdryFluxTerm φ A k c (Ψ c) (deriv Ψ c) s wc Dc)) := by
    intro c wc Dc F hc hwc hDc
    have h1 := ((hφ_cont.continuousAt.tendsto.comp hwc).sub_const (φ k)).sub
      (hc.mul (hwc.sub_const k)) |>.sub hDc
    have h2 := hΨ_cont.continuousAt.tendsto.comp hc
    have h3 := (hA_cont.continuousAt.tendsto.comp hwc).sub_const (A k)
    have h4 := hdΨ_cont.continuousAt.tendsto.comp hc
    exact (((h1.mul h2).add (h3.mul h4)).const_mul s)
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hαβ (fun y hy ↦ ?_) hJ_int
    (h_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds) hwα hdAα)
    (h_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds) hwβ hdAβ)
  have hy1 : riemannBreak hn aVal ξ i < (y : EReal) :=
    hα_le.trans_lt (EReal.coe_lt_coe_iff.mpr hy.1)
  have hy2 : (y : EReal) < riemannBreak hn aVal ξ (i + 1) :=
    (EReal.coe_lt_coe_iff.mpr hy.2).trans_le hβ_le
  exact hasDerivAt_selfSimAntideriv_Ioo hu_mono vVal aVal hξ k f T₁ T₂ s hi hy1 hy2
    (hs y hy).1 (hs y hy).2

end PiecewiseIBP

end Papers.arxiv_2301_13292
