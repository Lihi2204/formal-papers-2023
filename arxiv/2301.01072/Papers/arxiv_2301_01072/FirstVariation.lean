module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bildhauer, Martin Fuchs,
   "Splitting-type variational problems with asymmetrical growth conditions", arXiv:2301.01072,
   https://arxiv.org/abs/2301.01072. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.TestFunction
public import Papers.arxiv_2301_01072.Assumptions
public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.Separation.Regular
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# First-Order Euler–Lagrange Equation and Smooth Integration by Parts

Regular Sobolev classes
$L^\infty(D) \cap W^{1,\infty}_{\mathrm{loc}}(D) \cap W^{2,2}_{\mathrm{loc}}(D)$,
local minimizers of general variational functionals $I[w] = \int_D g(\nabla w)\,dx$, the
first-order Euler–Lagrange equation against smooth test functions, and smooth second-variation
integration by parts.

## Main declarations

* `Papers.arxiv_2301_01072.IsRegularSobolevFun`: membership in
  $L^\infty(D) \cap W^{1,\infty}_{\mathrm{loc}}(D) \cap W^{2,2}_{\mathrm{loc}}(D)$.
* `Papers.arxiv_2301_01072.IsGeneralLocalMinimizer`: local minimality of $u \in W^{1,1}(D)$
  against compactly supported perturbations for a general integrand
  $g : \mathbb{R}^n \to \mathbb{R}$.
* `Papers.arxiv_2301_01072.eulerLagrange_testFunction`: first-order Euler–Lagrange equation
  $\int_D \langle \nabla g(\nabla u), \nabla \varphi \rangle\,dx = 0$ for
  $\varphi \in C_c^\infty(D)$.
* `Papers.arxiv_2301_01072.smooth_second_variation_ibp`: smooth integration by parts for
  the differentiated Euler–Lagrange equation.

## Source correspondence

* `asymmetrical_splitting.tex` (`arXiv:2301.01072v1`):
  - Section 4 (`\label{proof}`, Lemma `\label{proof lem 1}` setup):
    `IsRegularSobolevFun`, `IsGeneralLocalMinimizer`, `eulerLagrange_testFunction`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2301_01072

/-! ### Regular Sobolev classes and first-order Euler–Lagrange equation -/

section FirstVariation

/-- Membership of $u \in W^{1,1}(D)$ in
$L^\infty(D) \cap W^{1,\infty}_{\mathrm{loc}}(D) \cap W^{2,2}_{\mathrm{loc}}(D)$. -/
def IsRegularSobolevFun {n : ℕ} (D : Opens (EuclideanSpace ℝ (Fin n)))
    (u : W1p volume D 1) : Prop :=
  MemLp (W1p.value u) ⊤ (volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))) ∧
    ∀ V : Opens (EuclideanSpace ℝ (Fin n)), closure (V : Set (EuclideanSpace ℝ (Fin n))) ⊆ D →
      (∃ uInf : W1p volume V ∞,
        W1p.value uInf =ᵐ[volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))] W1p.value u) ∧
      (∃ u22 : Wkp volume V 2 2,
        Wkp.value 2 u22 =ᵐ[volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))] W1p.value u)

/-- Definitional formula for `IsRegularSobolevFun`. -/
theorem isRegularSobolevFun_def {n : ℕ} (D : Opens (EuclideanSpace ℝ (Fin n)))
    (u : W1p volume D 1) :
    IsRegularSobolevFun D u ↔
      MemLp (W1p.value u) ⊤ (volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))) ∧
        ∀ V : Opens (EuclideanSpace ℝ (Fin n)),
          closure (V : Set (EuclideanSpace ℝ (Fin n))) ⊆ D →
          (∃ uInf : W1p volume V ∞,
            W1p.value uInf =ᵐ[volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))]
              W1p.value u) ∧
          (∃ u22 : Wkp volume V 2 2,
            Wkp.value 2 u22 =ᵐ[volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))]
              W1p.value u) := by
  rfl

/-- Almost-everywhere $L^\infty$ gradient bound on any open subset $V$ with
$\overline{V} \subseteq D$. -/
theorem IsRegularSobolevFun.exists_grad_bound_of_closure_subset {n : ℕ}
    {D : Opens (EuclideanSpace ℝ (Fin n))} {u : W1p volume D 1}
    (hu : IsRegularSobolevFun D u) {V : Opens (EuclideanSpace ℝ (Fin n))}
    (hVD : closure (V : Set (EuclideanSpace ℝ (Fin n))) ⊆ D) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x ∂volume.restrict (V : Set (EuclideanSpace ℝ (Fin n))),
      ‖W1p.gradient u x‖ ≤ M := by
  let E := EuclideanSpace ℝ (Fin n)
  let Vs : Set E := V
  have hV_sub_D : V ≤ D := subset_closure.trans hVD
  obtain ⟨⟨uInf, huInf⟩, _⟩ := hu.2 V hVD
  have hgrad_eq : W1p.gradient uInf =ᵐ[volume.restrict Vs] W1p.gradient u := by
    have hres := W1p.gradient_restrictL_ae (mu := volume) (p := 1) hV_sub_D u
    have hweak : HasWeakFDerivOn volume V (W1p.value uInf)
        (fun x ↦ innerSL ℝ (W1p.gradient u x)) :=
      ((W1p.hasWeakFDerivOn (W1p.restrictL hV_sub_D u)).congr_ae
        ((W1p.value_restrictL_ae hV_sub_D u).trans huInf.symm)).congr_ae_deriv (by
          filter_upwards [hres] with y hy
          rw [hy])
    have hae := (W1p.hasWeakFDerivOn uInf).ae_eq hweak
    filter_upwards [hae] with x hx
    exact (InnerProductSpace.toDual ℝ E).injective (by
      ext y
      simpa [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply] using
        congrArg (fun l : E →L[ℝ] ℝ ↦ l y) hx)
  refine ⟨‖W1p.gradient uInf‖, norm_nonneg _, ?_⟩
  have hae_top : ∀ᵐ x ∂volume.restrict Vs, ‖W1p.gradient uInf x‖ ≤ ‖W1p.gradient uInf‖ := by
    simpa [Lp.norm_def, toReal_eLpNorm] using
      ae_le_lpNorm_exponent_top (Lp.memLp (W1p.gradient uInf))
  filter_upwards [hae_top, hgrad_eq] with x hx1 hx2
  rwa [← hx2]

/-- Local minimality of $u \in W^{1,1}(D)$ for a general variational integral
$I[w] = \int_D g(\nabla w)\,dx$ against compactly supported perturbations in $D$. -/
def IsGeneralLocalMinimizer {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (D : Opens (EuclideanSpace ℝ (Fin n))) (u : W1p volume D 1) : Prop :=
  IntegrableOn (fun x ↦ g (W1p.gradient u x)) (D : Set (EuclideanSpace ℝ (Fin n))) volume ∧
    ∀ w : W1p volume D 1,
      IntegrableOn (fun x ↦ g (W1p.gradient w x)) (D : Set (EuclideanSpace ℝ (Fin n))) volume →
      (∃ K ⊆ (D : Set (EuclideanSpace ℝ (Fin n))), IsCompact K ∧
        ∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin n))),
          x ∉ K → W1p.value u x = W1p.value w x) →
      (∫ x in (D : Set (EuclideanSpace ℝ (Fin n))), g (W1p.gradient u x)) ≤
        ∫ x in (D : Set (EuclideanSpace ℝ (Fin n))), g (W1p.gradient w x)

/-- Definitional formula for `IsGeneralLocalMinimizer`. -/
theorem isGeneralLocalMinimizer_def {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (D : Opens (EuclideanSpace ℝ (Fin n))) (u : W1p volume D 1) :
    IsGeneralLocalMinimizer g D u ↔
      IntegrableOn (fun x ↦ g (W1p.gradient u x)) (D : Set (EuclideanSpace ℝ (Fin n))) volume ∧
        ∀ w : W1p volume D 1,
          IntegrableOn (fun x ↦ g (W1p.gradient w x))
            (D : Set (EuclideanSpace ℝ (Fin n))) volume →
          (∃ K ⊆ (D : Set (EuclideanSpace ℝ (Fin n))), IsCompact K ∧
            ∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin n))),
              x ∉ K → W1p.value u x = W1p.value w x) →
          (∫ x in (D : Set (EuclideanSpace ℝ (Fin n))), g (W1p.gradient u x)) ≤
            ∫ x in (D : Set (EuclideanSpace ℝ (Fin n))), g (W1p.gradient w x) := by
  rfl

/-- A local minimizer of `splittingEnergy f D` is a `IsGeneralLocalMinimizer` for
`splittingIntegrand f`. -/
theorem IsLocalMinimizer.toIsGeneralLocalMinimizer {n : ℕ} {f : Fin n → ℝ → ℝ}
    {D : Opens (EuclideanSpace ℝ (Fin n))} {u : W1p volume D 1}
    (hu : IsLocalMinimizer f D u) :
    IsGeneralLocalMinimizer (splittingIntegrand f) D u := by
  obtain ⟨hu1, hu2⟩ := (isLocalMinimizer_def f D u).mp hu
  rw [isGeneralLocalMinimizer_def]
  simp_rw [splittingEnergy_def] at hu2
  exact ⟨(isInEnergyClass_def f D u).mp hu1, fun w hw hsupp ↦
    hu2 w ((isInEnergyClass_def f D w).mpr hw) hsupp⟩

private lemma exists_grad_bound_on_compact {n : ℕ}
    {D : Opens (EuclideanSpace ℝ (Fin n))} {u : W1p volume D 1}
    (hu : IsRegularSobolevFun D u) {K : Set (EuclideanSpace ℝ (Fin n))}
    (hKc : IsCompact K) (hKD : K ⊆ D) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin n))),
      x ∈ K → ‖W1p.gradient u x‖ ≤ M := by
  obtain ⟨V, hVo, hKV, hVD, _⟩ :=
    exists_open_between_and_isCompact_closure hKc D.isOpen hKD
  let Vo : Opens (EuclideanSpace ℝ (Fin n)) := ⟨V, hVo⟩
  obtain ⟨M, hM0, hM⟩ := hu.exists_grad_bound_of_closure_subset (V := Vo) hVD
  refine ⟨M, hM0, ?_⟩
  rw [ae_restrict_iff' D.isOpen.measurableSet]
  have hV_ae : ∀ᵐ x ∂volume, x ∈ (Vo : Set (EuclideanSpace ℝ (Fin n))) →
      ‖W1p.gradient u x‖ ≤ M := by
    rwa [← ae_restrict_iff' Vo.isOpen.measurableSet]
  filter_upwards [hV_ae] with x hx _ hxK
  exact hx (hKV hxK)

private lemma aesm_g_add_smul {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ 2 g)
    {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {u v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ) (t : ℝ) :
    AEStronglyMeasurable (fun x ↦ g (u x + t • v x)) μ :=
  hg.continuous.comp_aestronglyMeasurable (hu.add (hv.const_smul t))

/-- **First-order Euler–Lagrange equation.** For a `C²` integrand $g : \mathbb{R}^n \to \mathbb{R}$
and a local minimizer $u \in W^{1,\infty}_{\mathrm{loc}}(D)$ of $I[w] = \int_D g(\nabla w)\,dx$,
$\int_D \langle \nabla g(\nabla u(x)), \nabla \varphi(x) \rangle\,dx = 0$ for every test function
$\varphi \in C_c^\infty(D)$. -/
theorem eulerLagrange_testFunction {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ 2 g)
    {D : Opens (EuclideanSpace ℝ (Fin n))} {u : W1p volume D 1}
    (hreg : IsRegularSobolevFun D u) (hmin : IsGeneralLocalMinimizer g D u)
    (φ : 𝓓(D, ℝ)) :
    ∫ x in (D : Set (EuclideanSpace ℝ (Fin n))),
      ⟪gradient g (W1p.gradient u x),
        gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ = 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  let Ds : Set E := D
  let K : Set E := tsupport (φ : E → ℝ)
  have hKc : IsCompact K := φ.hasCompactSupport
  have hKD : K ⊆ Ds := φ.tsupport_subset
  obtain ⟨Mu, _, hMu⟩ := exists_grad_bound_on_compact hreg hKc hKD
  obtain ⟨Mφ, _, _, hgradφ⟩ :=
    (φ.contDiff.of_le (by simp)).exists_abs_le_and_norm_gradient_le φ.hasCompactSupport
  let R : ℝ := Mu + Mφ + 1
  have hDg_cont : Continuous (fun Z : E ↦ fderiv ℝ g Z) :=
    hg.continuous_fderiv (by norm_num)
  obtain ⟨Lg, hLg⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn
    hDg_cont.continuousOn
  let L : ℝ := max Lg 1
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let Φ : W1p volume D 1 := W1p.ofTestFunctionₗ volume D 1 φ
  let F : ℝ → ℝ := fun t ↦ ∫ x in Ds, g (W1p.gradient u x + t • gradient (φ : E → ℝ) x)
  have hgrad_pert : ∀ t : ℝ, W1p.gradient (u + t • Φ) =ᵐ[volume.restrict Ds]
      fun x ↦ W1p.gradient u x + t • gradient (φ : E → ℝ) x := fun t ↦ by
    have hlin : W1p.gradient (u + t • Φ) = W1p.gradient u + t • W1p.gradient Φ := by
      simp only [← W1p.gradientL_apply, map_add, map_smul]
    rw [hlin]
    filter_upwards [Lp.coeFn_add (W1p.gradient u) (t • W1p.gradient Φ),
      Lp.coeFn_smul t (W1p.gradient Φ), gradientTestFunctionLp_apply_ae (mu := volume) 1 φ]
      with x h1 h2 h3
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, W1p.gradient_ofTestFunctionₗ, h3]
  have hval_pert : ∀ t : ℝ, ∀ᵐ x ∂volume.restrict Ds,
      x ∉ K → W1p.value u x = W1p.value (u + t • Φ) x := fun t ↦ by
    have hlin : W1p.value (u + t • Φ) = W1p.value u + t • W1p.value Φ := by
      simp only [← W1p.valueL_apply, map_add, map_smul]
    rw [hlin]
    filter_upwards [Lp.coeFn_add (W1p.value u) (t • W1p.value Φ),
      Lp.coeFn_smul t (W1p.value Φ), testFunctionLp_apply_ae (mu := volume) 1 φ]
      with x h1 h2 h3 hxK
    have hφ0 : (φ : E → ℝ) x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hxK).self_of_nhds
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, W1p.value_ofTestFunctionₗ, h3, hφ0,
      smul_zero, add_zero]
  have hbound_diff : ∀ t ∈ Metric.ball (0 : ℝ) 1, ∀ᵐ x ∂volume.restrict Ds,
      ‖g (W1p.gradient u x + t • gradient (φ : E → ℝ) x) - g (W1p.gradient u x)‖ ≤
        K.indicator (fun _ : E ↦ L * Mφ) x := fun t ht ↦ by
    have ht1 : |t| < 1 := by simpa [Real.dist_eq] using ht
    filter_upwards [hMu] with x hMux
    by_cases hxK : x ∈ K
    · rw [indicator_of_mem hxK]
      have hseg : ∀ s ∈ segment ℝ (W1p.gradient u x)
          (W1p.gradient u x + t • gradient (φ : E → ℝ) x), ‖fderiv ℝ g s‖ ≤ L := by
        rintro _ ⟨a, b, ha, hb, hab, rfl⟩
        have hnorm_s :
            ‖a • W1p.gradient u x + b • (W1p.gradient u x + t • gradient (φ : E → ℝ) x)‖ ≤ R := by
          have h1 : a • W1p.gradient u x + b • (W1p.gradient u x + t • gradient (φ : E → ℝ) x) =
              W1p.gradient u x + (b * t) • gradient (φ : E → ℝ) x := by
            calc
              a • W1p.gradient u x + b • (W1p.gradient u x + t • gradient (φ : E → ℝ) x)
                = (a + b) • W1p.gradient u x + (b * t) • gradient (φ : E → ℝ) x := by
                    rw [smul_add, add_smul, mul_smul]; abel
              _ = W1p.gradient u x + (b * t) • gradient (φ : E → ℝ) x := by rw [hab, one_smul]
          rw [h1]
          calc
            ‖W1p.gradient u x + (b * t) • gradient (φ : E → ℝ) x‖
              ≤ ‖W1p.gradient u x‖ + ‖(b * t) • gradient (φ : E → ℝ) x‖ := norm_add_le _ _
            _ = ‖W1p.gradient u x‖ + |b * t| * ‖gradient (φ : E → ℝ) x‖ := by
                  rw [norm_smul, Real.norm_eq_abs]
            _ ≤ Mu + 1 * Mφ := by
                  have hbt : |b * t| ≤ 1 := by
                    rw [abs_mul, abs_of_nonneg hb]
                    nlinarith [abs_nonneg t]
                  exact add_le_add (hMux hxK)
                    (mul_le_mul hbt (hgradφ x) (norm_nonneg _) zero_le_one)
            _ ≤ R := by dsimp [R]; linarith
        exact (hLg _ (by simpa [Metric.mem_closedBall, dist_zero_right] using hnorm_s)).trans
          (le_max_left _ _)
      have hmv := (convex_segment _ _).norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ (hg.differentiable (by simp)).differentiableAt) hseg
        (right_mem_segment ℝ _ _) (left_mem_segment ℝ _ _)
      rw [norm_sub_rev, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs] at hmv
      calc
        ‖g (W1p.gradient u x + t • gradient (φ : E → ℝ) x) - g (W1p.gradient u x)‖
          ≤ L * (|t| * ‖gradient (φ : E → ℝ) x‖) := hmv
        _ ≤ L * (1 * Mφ) := mul_le_mul_of_nonneg_left
              (mul_le_mul ht1.le (hgradφ x) (norm_nonneg _) zero_le_one) hL.le
        _ = L * Mφ := by ring
    · rw [indicator_of_notMem hxK]
      have hgrad0 : gradient (φ : E → ℝ) x = 0 :=
        (notMem_tsupport_iff_eventuallyEq.mp hxK).gradient_eq.trans
          (gradient_fun_const x (0 : ℝ))
      simp [hgrad0]
  have hint_bound : IntegrableOn (K.indicator fun _ : E ↦ L * Mφ) Ds volume :=
    (integrableOn_indicator_iff hKc.measurableSet.nullMeasurableSet).2
      ((integrableOn_const (C := L * Mφ) (hs := hKc.measure_lt_top.ne)
        (hC := eNorm_ne_top)).mono_set inter_subset_left)
  have hgu_meas : AEStronglyMeasurable (W1p.gradient u : E → E) (volume.restrict Ds) :=
    Lp.aestronglyMeasurable (W1p.gradient u)
  have hgφ_meas : AEStronglyMeasurable (gradient (φ : E → ℝ)) (volume.restrict Ds) :=
    ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
      (φ.contDiff.fderiv_right (m := 1) (by simp)).continuous).aestronglyMeasurable
  have hint_pert : ∀ t ∈ Metric.ball (0 : ℝ) 1,
      IntegrableOn (fun x ↦ g (W1p.gradient u x + t • gradient (φ : E → ℝ) x))
        Ds volume := fun t ht ↦ by
    have hsub : IntegrableOn
        (fun x ↦ g (W1p.gradient u x + t • gradient (φ : E → ℝ) x) - g (W1p.gradient u x))
        Ds volume :=
      hint_bound.mono'
        ((aesm_g_add_smul hg hgu_meas hgφ_meas t).sub
          (hg.continuous.comp_aestronglyMeasurable hgu_meas))
        (hbound_diff t ht)
    exact (hsub.add hmin.1).congr (Eventually.of_forall fun x ↦ sub_add_cancel _ _)
  have hderiv : HasDerivAt F
      (∫ x in Ds, ⟪gradient g (W1p.gradient u x), gradient (φ : E → ℝ) x⟫_ℝ) 0 := by
    have hmin_Ds : Integrable (fun x ↦ g (W1p.gradient u x + (0 : ℝ) • gradient (φ : E → ℝ) x))
        (volume.restrict Ds) := by
      simp only [zero_smul, add_zero]
      exact hmin.1
    have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict Ds)
      (F := fun t x ↦ g (W1p.gradient u x + t • gradient (φ : E → ℝ) x))
      (F' := fun t x ↦
        ⟪gradient g (W1p.gradient u x + t • gradient (φ : E → ℝ) x), gradient (φ : E → ℝ) x⟫_ℝ)
      (bound := K.indicator fun _ : E ↦ L * Mφ)
      (Metric.ball_mem_nhds 0 zero_lt_one)
      (Eventually.of_forall fun t ↦ aesm_g_add_smul hg hgu_meas hgφ_meas t)
      hmin_Ds
      (((InnerProductSpace.toDual ℝ E).symm.continuous.comp
        hDg_cont).comp_aestronglyMeasurable (by simpa using hgu_meas) |>.inner hgφ_meas)
      (?_) hint_bound ?_
    · simpa using hdiff.2
    · filter_upwards [hMu] with x hMux t ht
      have ht1 : |t| < 1 := by simpa [Real.dist_eq] using ht
      by_cases hxK : x ∈ K
      · rw [indicator_of_mem hxK]
        have hnorm_pt : ‖W1p.gradient u x + t • gradient (φ : E → ℝ) x‖ ≤ R := by
          calc
            ‖W1p.gradient u x + t • gradient (φ : E → ℝ) x‖
              ≤ ‖W1p.gradient u x‖ + |t| * ‖gradient (φ : E → ℝ) x‖ := by
                  simpa [norm_smul, Real.norm_eq_abs] using
                    norm_add_le (W1p.gradient u x) (t • gradient (φ : E → ℝ) x)
            _ ≤ Mu + 1 * Mφ :=
                  add_le_add (hMux hxK) (mul_le_mul ht1.le (hgradφ x) (norm_nonneg _) zero_le_one)
            _ ≤ R := by dsimp [R]; linarith
        have h1 : ‖fderiv ℝ g (W1p.gradient u x + t • gradient (φ : E → ℝ) x)‖ ≤ L :=
          (hLg _ (by simpa [Metric.mem_closedBall, dist_zero_right] using hnorm_pt)).trans
            (le_max_left Lg 1)
        calc
          ‖⟪gradient g (W1p.gradient u x + t • gradient (φ : E → ℝ) x),
              gradient (φ : E → ℝ) x⟫_ℝ‖
            ≤ ‖gradient g (W1p.gradient u x + t • gradient (φ : E → ℝ) x)‖ *
                ‖gradient (φ : E → ℝ) x‖ := abs_real_inner_le_norm _ _
          _ = ‖fderiv ℝ g (W1p.gradient u x + t • gradient (φ : E → ℝ) x)‖ *
                ‖gradient (φ : E → ℝ) x‖ := by
              rw [← (InnerProductSpace.toDual ℝ E).norm_map, toDual_gradient]
          _ ≤ L * Mφ := mul_le_mul h1 (hgradφ x) (norm_nonneg _) hL.le
      · rw [indicator_of_notMem hxK]
        have hgrad0 : gradient (φ : E → ℝ) x = 0 :=
          (notMem_tsupport_iff_eventuallyEq.mp hxK).gradient_eq.trans
            (gradient_fun_const x (0 : ℝ))
        simp [hgrad0]
    · filter_upwards with x t _
      have hd1 : HasDerivAt (fun s : ℝ ↦ W1p.gradient u x + s • gradient (φ : E → ℝ) x)
          (gradient (φ : E → ℝ) x) t := by
        simpa using ((hasDerivAt_id t).smul_const (gradient (φ : E → ℝ) x)).const_add
          (W1p.gradient u x)
      have hd2 := ((hg.differentiable (by simp)).differentiableAt (x :=
        W1p.gradient u x + t • gradient (φ : E → ℝ) x)).hasFDerivAt.comp_hasDerivAt t hd1
      convert hd2 using 1
      · rfl
      · rw [inner_gradient_left]
  have hisMin : IsLocalMin F 0 := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 zero_lt_one) fun t ht ↦ ?_
    have h0 : F 0 = ∫ x in Ds, g (W1p.gradient u x) := by simp [F]
    have ht_eq : (∫ x in Ds, g (W1p.gradient (u + t • Φ) x)) = F t :=
      integral_congr_ae ((hgrad_pert t).mono fun x hx ↦ congrArg g hx)
    have ht_int : IntegrableOn (fun x ↦ g (W1p.gradient (u + t • Φ) x)) Ds volume :=
      (hint_pert t ht).congr ((hgrad_pert t).symm.mono fun x hx ↦ congrArg g hx)
    rw [h0, ← ht_eq]
    exact hmin.2 (u + t • Φ) ht_int ⟨K, hKD, hKc, hval_pert t⟩
  exact hisMin.hasDerivAt_eq_zero hderiv

private lemma setIntegral_finset_sum_helper {E ι : Type*} [MeasurableSpace E] {μ : Measure E}
    {s : Set E} (u : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ u, IntegrableOn (f i) s μ) :
    IntegrableOn (fun x ↦ ∑ i ∈ u, f i x) s μ ∧
      (∫ x in s, ∑ i ∈ u, f i x ∂μ) = ∑ i ∈ u, ∫ x in s, f i x ∂μ := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    refine ⟨?_, by simp⟩
    simp
  | @insert a s' ha ih =>
    obtain ⟨hint_s', hsum_s'⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha_int := hf a (Finset.mem_insert_self a s')
    refine ⟨?_, ?_⟩
    · have hadd : (fun x ↦ ∑ i ∈ insert a s', f i x) = f a + fun x ↦ ∑ i ∈ s', f i x := by
        ext x; simp [Finset.sum_insert ha]
      rw [hadd]
      exact ha_int.add hint_s'
    · simp only [Finset.sum_insert ha]
      rw [integral_add ha_int hint_s', hsum_s']

private lemma smooth_second_variation_ibp_coord {n : ℕ}
    {V : Opens (EuclideanSpace ℝ (Fin n))}
    {g_cut : EuclideanSpace ℝ (Fin n) → ℝ} (hg_cut : ContDiff ℝ 2 g_cut)
    (i j : Fin n) (φ ψm : 𝓓(V, ℝ)) :
    (∫ x in (V : Set (EuclideanSpace ℝ (Fin n))),
      lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single j 1) *
        fderiv ℝ (fderiv ℝ g_cut) (gradient (ψm : EuclideanSpace ℝ (Fin n) → ℝ) x)
          (fderiv ℝ (gradient (ψm : EuclideanSpace ℝ (Fin n) → ℝ)) x (EuclideanSpace.single i 1))
          (EuclideanSpace.single j 1)) =
    -(∫ x in (V : Set (EuclideanSpace ℝ (Fin n))),
      lineDeriv ℝ ((TestFunction.lineDerivCLM (k := ⊤) ℝ (EuclideanSpace.single i 1) φ :
        𝓓(V, ℝ)) : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single j 1) *
        fderiv ℝ g_cut (gradient (ψm : EuclideanSpace ℝ (Fin n) → ℝ) x)
          (EuclideanSpace.single j 1)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let Vs : Set E := V
  let ei : E := EuclideanSpace.single i 1
  let ej : E := EuclideanSpace.single j 1
  let dφi : 𝓓(V, ℝ) := TestFunction.lineDerivCLM ℝ ei φ
  let φj : 𝓓(V, ℝ) := TestFunction.lineDerivCLM ℝ ej φ
  have hgrad_m : ContDiff ℝ 1 (gradient (ψm : E → ℝ)) :=
    ((InnerProductSpace.toDual ℝ E).symm.contDiff.comp
      ((contDiff_succ_iff_fderiv (n := (1 : WithTop ℕ∞))).mp (ψm.contDiff.of_le (by simp))).2.2)
  let Fj : E → ℝ := fun y ↦ fderiv ℝ g_cut (gradient (ψm : E → ℝ) y) ej
  have hFj_c1 : ContDiff ℝ 1 Fj :=
    (((contDiff_succ_iff_fderiv (n := (1 : WithTop ℕ∞))).mp hg_cut).2.2.clm_apply
      contDiff_const).comp hgrad_m
  have hld_Fj : ∀ x, lineDeriv ℝ Fj x ei =
      fderiv ℝ (fderiv ℝ g_cut) (gradient (ψm : E → ℝ) x)
        (fderiv ℝ (gradient (ψm : E → ℝ)) x ei) ej :=
    fun x ↦ by
      rw [(hFj_c1.differentiable one_ne_zero x).lineDeriv_eq_fderiv]
      have hd : HasFDerivAt Fj
          (((fderiv ℝ g_cut (gradient (ψm : E → ℝ) x)).comp (0 : E →L[ℝ] E) +
            (fderiv ℝ (fderiv ℝ g_cut) (gradient (ψm : E → ℝ) x)).flip ej).comp
            (fderiv ℝ (gradient (ψm : E → ℝ)) x)) x :=
        (((((contDiff_succ_iff_fderiv (n := (1 : WithTop ℕ∞))).mp hg_cut).2.2.differentiable
          one_ne_zero (gradient (ψm : E → ℝ) x)).hasFDerivAt.clm_apply
          (hasFDerivAt_const ej _)).comp x
          (hgrad_m.differentiable one_ne_zero x).hasFDerivAt)
      rw [hd.fderiv, ContinuousLinearMap.comp_apply, add_apply,
        ContinuousLinearMap.comp_apply, zero_apply, map_zero, zero_add,
        ContinuousLinearMap.flip_apply]
  have hc1_φj : ContDiff ℝ (1 : WithTop ℕ∞) (φj : E → ℝ) := φj.contDiff.of_le (by simp)
  obtain ⟨Lφj, hLφj⟩ :=
    hc1_φj.lipschitzWith_of_hasCompactSupport φj.hasCompactSupport one_ne_zero
  have hibp0 := TauCeti.integral_lineDeriv_mul_eq_neg_of_contDiffOn (μ := volume) V.isOpen
    hFj_c1.contDiffOn hLφj φj.hasCompactSupport φj.tsupport_subset ei
  have hcomm : ∀ x, lineDeriv ℝ (φj : E → ℝ) x ei =
      lineDeriv ℝ (dφi : E → ℝ) x ej := fun x ↦ by
    simp only [φj, dφi, TestFunction.coe_lineDerivCLM]
    have hd2 : ContDiff ℝ (2 : WithTop ℕ∞) (φ : E → ℝ) := φ.contDiff.of_le (by simp)
    have hD1 : ContDiff ℝ (1 : WithTop ℕ∞) (fderiv ℝ (φ : E → ℝ)) :=
      hd2.fderiv_right (by rfl : (1 : WithTop ℕ∞) + 1 ≤ 2)
    have h1 : lineDeriv ℝ (fun y ↦ lineDeriv ℝ (φ : E → ℝ) y ej) x ei =
        fderiv ℝ (fderiv ℝ (φ : E → ℝ)) x ei ej := by
      have heq : (fun y ↦ lineDeriv ℝ (φ : E → ℝ) y ej) =
          fun y ↦ fderiv ℝ (φ : E → ℝ) y ej :=
        funext fun y ↦ (φ.contDiff.differentiable (by simp) y).lineDeriv_eq_fderiv
      rw [heq]
      have hc1 : ContDiff ℝ (1 : WithTop ℕ∞) (fun y ↦ fderiv ℝ (φ : E → ℝ) y ej) :=
        hD1.clm_apply contDiff_const
      rw [(hc1.differentiable one_ne_zero x).lineDeriv_eq_fderiv]
      have hdf := (hD1.differentiable one_ne_zero x).hasFDerivAt.clm_apply
        (hasFDerivAt_const ej x)
      rw [hdf.fderiv, add_apply, ContinuousLinearMap.comp_apply, zero_apply, map_zero,
        zero_add, ContinuousLinearMap.flip_apply]
    have h2 : lineDeriv ℝ (fun y ↦ lineDeriv ℝ (φ : E → ℝ) y ei) x ej =
        fderiv ℝ (fderiv ℝ (φ : E → ℝ)) x ej ei := by
      have heq : (fun y ↦ lineDeriv ℝ (φ : E → ℝ) y ei) =
          fun y ↦ fderiv ℝ (φ : E → ℝ) y ei :=
        funext fun y ↦ (φ.contDiff.differentiable (by simp) y).lineDeriv_eq_fderiv
      rw [heq]
      have hc1 : ContDiff ℝ (1 : WithTop ℕ∞) (fun y ↦ fderiv ℝ (φ : E → ℝ) y ei) :=
        hD1.clm_apply contDiff_const
      rw [(hc1.differentiable one_ne_zero x).lineDeriv_eq_fderiv]
      have hdf := (hD1.differentiable one_ne_zero x).hasFDerivAt.clm_apply
        (hasFDerivAt_const ei x)
      rw [hdf.fderiv, add_apply, ContinuousLinearMap.comp_apply, zero_apply, map_zero,
        zero_add, ContinuousLinearMap.flip_apply]
    rw [h1, h2]
    exact (hd2.contDiffAt (x := x)).isSymmSndFDerivAt (by simp) ei ej
  have hl1 : (∫ x in Vs, lineDeriv ℝ (φ : E → ℝ) x ej *
        fderiv ℝ (fderiv ℝ g_cut) (gradient (ψm : E → ℝ) x)
          (fderiv ℝ (gradient (ψm : E → ℝ)) x ei) ej) =
      ∫ x in Vs, lineDeriv ℝ Fj x ei * (φj : E → ℝ) x := by
    refine setIntegral_congr_fun V.isOpen.measurableSet fun x _ ↦ ?_
    simp only [φj, TestFunction.coe_lineDerivCLM, hld_Fj x, mul_comm]
  have hl2 : (∫ x in Vs, lineDeriv ℝ (dφi : E → ℝ) x ej *
        fderiv ℝ g_cut (gradient (ψm : E → ℝ) x) ej) =
      ∫ x in Vs, lineDeriv ℝ (φj : E → ℝ) x ei * Fj x := by
    refine setIntegral_congr_fun V.isOpen.measurableSet fun x _ ↦ ?_
    rw [hcomm x]
  have hint_eq1 : (∫ x in Vs, lineDeriv ℝ (φj : E → ℝ) x ei * Fj x) =
      ∫ x, lineDeriv ℝ (φj : E → ℝ) x ei * Fj x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      have hev : (φj : E → ℝ) =ᶠ[𝓝 x] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp fun hxm ↦ hx (φj.tsupport_subset hxm)
      rw [(φj.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]
      simp [hev.fderiv_eq]
  have hint_eq2' : (∫ x in Vs, lineDeriv ℝ Fj x ei * (φj : E → ℝ) x) =
      ∫ x in Vs, (φj : E → ℝ) x * fderiv ℝ Fj x ei := by
    refine setIntegral_congr_fun V.isOpen.measurableSet fun x _ ↦ ?_
    rw [(hFj_c1.differentiable one_ne_zero x).lineDeriv_eq_fderiv, mul_comm]
  have hint_eq2 : (∫ x in Vs, (φj : E → ℝ) x * fderiv ℝ Fj x ei) =
      ∫ x, (φj : E → ℝ) x * fderiv ℝ Fj x ei :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      have hev : (φj : E → ℝ) =ᶠ[𝓝 x] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp fun hxm ↦ hx (φj.tsupport_subset hxm)
      simp [hev.self_of_nhds]
  rw [hl1, hl2, hint_eq1, hint_eq2', hint_eq2, hibp0, neg_neg]

private lemma clm_apply_gradient_expand {n : ℕ}
    {V : Opens (EuclideanSpace ℝ (Fin n))} (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (φ : 𝓓(V, ℝ)) (x : EuclideanSpace ℝ (Fin n)) :
    L (gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x) =
      ∑ j : Fin n, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single j 1) *
        L (EuclideanSpace.single j 1) := by
  have hvec : gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x =
      ∑ j : Fin n, (gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x j) •
        EuclideanSpace.single j 1 := by
    ext k
    simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply, smul_eq_mul]
  conv_lhs => rw [hvec, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul]
  congr 1
  rw [(φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv, ← inner_gradient_left,
    EuclideanSpace.inner_single_right]
  simp

private lemma inner_gradient_expand {n : ℕ}
    {V : Opens (EuclideanSpace ℝ (Fin n))} {g_cut : EuclideanSpace ℝ (Fin n) → ℝ}
    (Z : EuclideanSpace ℝ (Fin n)) (φ : 𝓓(V, ℝ)) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪gradient g_cut Z, gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ =
      ∑ j : Fin n, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single j 1) *
        fderiv ℝ g_cut Z (EuclideanSpace.single j 1) := by
  have hvec : gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x =
      ∑ j : Fin n, (gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x j) •
        EuclideanSpace.single j 1 := by
    ext k
    simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply, smul_eq_mul]
  rw [hvec, inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_smul_right,
    (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv,
    inner_gradient_left]
  congr 1
  have hcoord : (gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x) j =
      ⟪gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x, EuclideanSpace.single j 1⟫_ℝ := by
    rw [EuclideanSpace.inner_single_right]; simp
  rw [hcoord, inner_gradient_left]

private lemma continuous_lineDeriv_testFun {n : ℕ} {V : Opens (EuclideanSpace ℝ (Fin n))}
    (φ : 𝓓(V, ℝ)) (v : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x v) := by
  have heq : (fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x v) =
      fun x ↦ fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x v :=
    funext fun x ↦ (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv
  rw [heq]
  have hc1 : ContDiff ℝ (1 : WithTop ℕ∞) (φ : EuclideanSpace ℝ (Fin n) → ℝ) :=
    φ.contDiff.of_le (by simp)
  exact (hc1.fderiv_right (by rfl : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous.clm_apply
    continuous_const

private lemma hasCompactSupport_lineDeriv_testFun {n : ℕ} {V : Opens (EuclideanSpace ℝ (Fin n))}
    (φ : 𝓓(V, ℝ)) (v : EuclideanSpace ℝ (Fin n)) :
    HasCompactSupport (fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x v) := by
  have heq : (fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x v) =
      fun x ↦ fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x v :=
    funext fun x ↦ (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv
  rw [heq]
  exact (φ.hasCompactSupport.fderiv (𝕜 := ℝ)).comp_left
    (map_zero (ContinuousLinearMap.apply ℝ ℝ v))

/-- Smooth integration by parts identity for the differentiated Euler–Lagrange equation. -/
theorem smooth_second_variation_ibp {n : ℕ}
    {V : Opens (EuclideanSpace ℝ (Fin n))}
    {g_cut : EuclideanSpace ℝ (Fin n) → ℝ} (hg_cut : ContDiff ℝ 2 g_cut)
    (i : Fin n) (φ ψm : 𝓓(V, ℝ)) :
    (∫ x in (V : Set (EuclideanSpace ℝ (Fin n))),
      fderiv ℝ (fderiv ℝ g_cut) (gradient (ψm : EuclideanSpace ℝ (Fin n) → ℝ) x)
        (fderiv ℝ (gradient (ψm : EuclideanSpace ℝ (Fin n) → ℝ)) x (EuclideanSpace.single i 1))
        (gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x)) =
    -(∫ x in (V : Set (EuclideanSpace ℝ (Fin n))),
      ⟪gradient g_cut (gradient (ψm : EuclideanSpace ℝ (Fin n) → ℝ) x),
        gradient ((TestFunction.lineDerivCLM (k := ⊤) ℝ (EuclideanSpace.single i 1) φ :
          𝓓(V, ℝ)) : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ) := by
  let E := EuclideanSpace ℝ (Fin n)
  let ei : E := EuclideanSpace.single i 1
  let dφi : 𝓓(V, ℝ) := TestFunction.lineDerivCLM ℝ ei φ
  have hD2_cut_cont : Continuous (fun Z : E ↦ fderiv ℝ (fderiv ℝ g_cut) Z) :=
    ((contDiff_succ_iff_fderiv (n := (1 : WithTop ℕ∞))).mp hg_cut).2.2.continuous_fderiv
      one_ne_zero
  have hgrad_m : ContDiff ℝ 1 (gradient (ψm : E → ℝ)) :=
    ((InnerProductSpace.toDual ℝ E).symm.contDiff.comp
      ((contDiff_succ_iff_fderiv (n := (1 : WithTop ℕ∞))).mp (ψm.contDiff.of_le (by simp))).2.2)
  have hint_lhs_sum :
      (∫ x in (V : Set E), ∑ j : Fin n, lineDeriv ℝ (φ : E → ℝ) x (EuclideanSpace.single j 1) *
        fderiv ℝ (fderiv ℝ g_cut) (gradient (ψm : E → ℝ) x)
          (fderiv ℝ (gradient (ψm : E → ℝ)) x ei) (EuclideanSpace.single j 1)) =
      ∑ j : Fin n, ∫ x in (V : Set E), lineDeriv ℝ (φ : E → ℝ) x (EuclideanSpace.single j 1) *
        fderiv ℝ (fderiv ℝ g_cut) (gradient (ψm : E → ℝ) x)
          (fderiv ℝ (gradient (ψm : E → ℝ)) x ei) (EuclideanSpace.single j 1) := by
    refine (setIntegral_finset_sum_helper Finset.univ
      (fun j (x : E) ↦ lineDeriv ℝ (φ : E → ℝ) x (EuclideanSpace.single j 1) *
        fderiv ℝ (fderiv ℝ g_cut) (gradient (ψm : E → ℝ) x)
          (fderiv ℝ (gradient (ψm : E → ℝ)) x ei) (EuclideanSpace.single j 1))
      fun j _ ↦ ?_).2
    have hcont : Continuous (fun x : E ↦ lineDeriv ℝ (φ : E → ℝ) x (EuclideanSpace.single j 1) *
        fderiv ℝ (fderiv ℝ g_cut) (gradient (ψm : E → ℝ) x)
          (fderiv ℝ (gradient (ψm : E → ℝ)) x ei) (EuclideanSpace.single j 1)) :=
      (continuous_lineDeriv_testFun φ _).mul
        (((hD2_cut_cont.comp hgrad_m.continuous).clm_apply
          ((hgrad_m.fderiv_right (by rfl : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous.clm_apply
            continuous_const)).clm_apply
          continuous_const)
    exact (hcont.integrable_of_hasCompactSupport
      (hasCompactSupport_lineDeriv_testFun φ _).mul_right).integrableOn
  have hint_rhs_sum :
      (∫ x in (V : Set E), ∑ j : Fin n, lineDeriv ℝ (dφi : E → ℝ) x (EuclideanSpace.single j 1) *
        fderiv ℝ g_cut (gradient (ψm : E → ℝ) x) (EuclideanSpace.single j 1)) =
      ∑ j : Fin n, ∫ x in (V : Set E), lineDeriv ℝ (dφi : E → ℝ) x (EuclideanSpace.single j 1) *
        fderiv ℝ g_cut (gradient (ψm : E → ℝ) x) (EuclideanSpace.single j 1) := by
    refine (setIntegral_finset_sum_helper Finset.univ
      (fun j (x : E) ↦ lineDeriv ℝ (dφi : E → ℝ) x (EuclideanSpace.single j 1) *
        fderiv ℝ g_cut (gradient (ψm : E → ℝ) x) (EuclideanSpace.single j 1))
      fun j _ ↦ ?_).2
    have hcont : Continuous (fun x : E ↦ lineDeriv ℝ (dφi : E → ℝ) x (EuclideanSpace.single j 1) *
        fderiv ℝ g_cut (gradient (ψm : E → ℝ) x) (EuclideanSpace.single j 1)) :=
      (continuous_lineDeriv_testFun dφi _).mul
        (((hg_cut.continuous_fderiv (by norm_num)).comp hgrad_m.continuous).clm_apply
          continuous_const)
    exact (hcont.integrable_of_hasCompactSupport
      (hasCompactSupport_lineDeriv_testFun dφi _).mul_right).integrableOn
  simp_rw [clm_apply_gradient_expand, inner_gradient_expand]
  rw [hint_lhs_sum, hint_rhs_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact smooth_second_variation_ibp_coord hg_cut i j φ ψm

end FirstVariation

end Papers.arxiv_2301_01072
