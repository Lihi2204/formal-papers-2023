module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luciano Vinas, Arash A. Amini, "Step and
   Smooth Decompositions as Topological Clustering", arXiv:2311.05756,
   https://arxiv.org/abs/2311.05756. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.Aronszajn
public import PaperLib.NumberTheory.Discrepancy.FourierRKHS
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2311_05756.Defs
public import Papers.arxiv_2311_05756.Identifiability
public import Papers.arxiv_2311_05756.KernelAltMin
public import Papers.arxiv_2311_05756.OneStepAnalysis

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Left-Anchored $\mathbb{H}^1[0, 1]$ RKHS, Equispaced Sinusoidal Recovery, and Sobolev Kernel Rates

Formalizes the concrete reproducing-kernel Hilbert space constructions, simulation recovery
guarantees, and Sobolev kernel ridge regression decay rates from *Step and Smooth Decompositions as
Topological Clustering* (`arXiv:2311.05756`).

## Main declarations

* `h1ReflectMap`, `H1ZeroSpace`, `kernel_H1ZeroSpace`, `H1ZeroSpace_apply_zero`,
  `pullbackKer_H1ZeroSpace_eq_bot`, `norm_mk_H1ZeroSpace`, `inner_mk_H1ZeroSpace`,
  `dist_H1ZeroSpace`, `injective_kerFun_H1ZeroSpace`, `dist_kernelMetric_H1ZeroSpace`:
  the left-anchored Sobolev RKHS $\mathbb{H}^1[0, 1]$ with reproducing kernel
  $\mathcal{K}(x, x') = \min(x, x')$, isometric quotient projection from
  `NumberTheory.Discrepancy.AnchoredSobolevSpace 1`, and induced kernel metric
  $d_{\mathcal{K}}(x, x') = \sqrt{|x - x'|}$.
* `ofContDeriv`, `ofContDeriv_apply`, `inner_ofContDeriv`, `norm_sq_ofContDeriv`,
  `norm_ofContDeriv`: integral representation $f(x) = \int_0^x g(s)\,ds$ and Hilbert inner product
  $\langle f_1, f_2\rangle_{\mathbb{H}^1} = \int_0^1 g_1(s) g_2(s)\,ds$ for continuous derivatives.
* `equispacedGrid`, `pointCloudConnectivity_equispacedGrid`, `sinSignal`, `sinSignal_apply`,
  `norm_sinSignal`, `sinSignal_omega_bound`, `centeredClassLevels`,
  `minLevelGap_centeredClassLevels`, `sinSignal_clusterRecovery`:
  equispaced design $x_i = i / n$ with $\rho_{\min}(X^{(n)}) = n^{-1/2}$, sinusoidal smooth
  component $f_\beta^*(x) = \frac{3}{4}\sin(2\pi\beta x)$ with
  $\|f_\beta^*\|_{\mathbb{H}^1} = \frac{3\sqrt{2}}{4}\pi\beta$, modulus bound, and exact cluster
  recovery up to label permutation.
* `sobolevRegParam`, `sobolev_xi_rate`, `sobolev_xi_tendsto_zero`, `sobolev_bias_rate`,
  `sobolev_bias_tendsto_zero`, `sum_spectralFilter_sobolev_le`, `sobolev_variance_rate`,
  `sobolev_variance_tendsto_zero`, `sobolev_oneStep_mse_tendsto_zero`:
  minimax regularization $\tau_n \asymp n^{-2\alpha/(2\alpha+1)}$, eigenvalue-to-regularization
  ratio $\xi_n = O(n^{-4\alpha^2/(2\alpha+1)})$, bias and variance rate bounds
  $O(n^{-2\alpha/(2\alpha+1)})$, and one-step expected MSE consistency on Sobolev kernels.
* `exists_sinSignal_clusterRecovery_witness`, `exists_sobolev_oneStep_mse_witness`:
  concrete non-vacuity witnesses on intended-domain objects.

## Source correspondence

* `arxiv.tex`:
  - `\label{ex:1}`, `\label{eq:H1}` (`arxiv.tex:672-684`): `H1ZeroSpace`, `kernel_H1ZeroSpace`,
    `H1ZeroSpace_apply_zero`, `pullbackKer_H1ZeroSpace_eq_bot`, `norm_mk_H1ZeroSpace`,
    `dist_H1ZeroSpace`, `injective_kerFun_H1ZeroSpace`.
  - `\label{eq:noiseless_rand}`, `\label{eq:RKHS_omega}` (`arxiv.tex:726-740`):
    `equispacedGrid`, `pointCloudConnectivity_equispacedGrid`, `sinSignal`, `sinSignal_apply`,
    `norm_sinSignal`, `sinSignal_omega_bound`, `centeredClassLevels`,
    `minLevelGap_centeredClassLevels`, `sinSignal_clusterRecovery`.
* `supp2.tex`:
  - Appendix B.2 (`supp2.tex:203-243`): `sobolevRegParam`, `sobolev_xi_rate`,
    `sobolev_bias_rate`, `sobolev_variance_rate`, `sobolev_oneStep_mse_tendsto_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_05756

open Filter MeasureTheory NumberTheory.Discrepancy PaperLib.MeasureTheory
open scoped BigOperators InnerProductSpace Matrix Topology

section H1ZeroSpace

/-- Coordinate reflection $x \mapsto (1 - x)$ mapping $[0, 1]$ into $\mathbb{R}^1$, identifying
the left-anchored Sobolev space $\mathbb{H}^1[0, 1]$ (`f(0) = 0`) with the pullback of
`AnchoredSobolevSpace 1` (`g(1) = 0`). -/
@[expose]
def h1ReflectMap (x : Set.Icc (0 : ℝ) 1) : Fin 1 → ℝ :=
  fun _ ↦ 1 - x.1

/-- Definitional unfolding of `h1ReflectMap`. -/
theorem h1ReflectMap_def (x : Set.Icc (0 : ℝ) 1) :
    h1ReflectMap x = fun _ ↦ 1 - x.1 := rfl

@[simp, grind =]
theorem h1ReflectMap_apply (x : Set.Icc (0 : ℝ) 1) (i : Fin 1) :
    h1ReflectMap x i = 1 - x.1 := rfl

/-- `h1ReflectMap` maps `[0, 1]` into the unit interval `[0, 1]^1`. -/
theorem h1ReflectMap_mem_Icc (x : Set.Icc (0 : ℝ) 1) :
    h1ReflectMap x ∈ Set.Icc (0 : Fin 1 → ℝ) 1 :=
  ⟨fun _ ↦ sub_nonneg.mpr x.2.2, fun _ ↦ sub_le_self 1 x.2.1⟩

/-- The left-anchored Sobolev reproducing kernel Hilbert space $\mathbb{H}^1[0, 1]$, realized as
the pullback RKHS of `AnchoredSobolevSpace 1` along `h1ReflectMap`. -/
abbrev H1ZeroSpace : Type :=
  RKHS.PullbackSpace (AnchoredSobolevSpace 1) h1ReflectMap

/-- Reproducing kernel identity $\mathcal{K}(x, y) = \min(x, y)$ on $\mathbb{H}^1[0, 1]$. -/
theorem kernel_H1ZeroSpace (x y : Set.Icc (0 : ℝ) 1) :
    RKHS.kernel H1ZeroSpace x y 1 = min x.1 y.1 := by
  rw [RKHS.kernel_pullbackSpace,
    kernel_anchoredSobolevSpace (h1ReflectMap_mem_Icc x) (h1ReflectMap_mem_Icc y)]
  simp

/-- Every function $f \in \mathbb{H}^1[0, 1]$ vanishes at the left endpoint $0$.
-/
@[simp]
theorem H1ZeroSpace_apply_zero (f : H1ZeroSpace) :
    f ⟨0, le_rfl, zero_le_one⟩ = 0 := by
  let x₀ : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  have hker_sq : ⟪RKHS.kerFun H1ZeroSpace x₀ 1, RKHS.kerFun H1ZeroSpace x₀ 1⟫_ℝ = 0 := by
    have hk := RKHS.kernel_inner H1ZeroSpace x₀ x₀ 1 1
    rw [RCLike.inner_apply, conj_trivial, one_mul, kernel_H1ZeroSpace] at hk
    simpa [x₀] using hk.symm
  have hker_zero : RKHS.kerFun H1ZeroSpace x₀ 1 = 0 := inner_self_eq_zero.mp hker_sq
  have heval : f x₀ = ⟪f, RKHS.kerFun H1ZeroSpace x₀ 1⟫_ℝ := by
    rw [RKHS.inner_kerFun, RCLike.inner_apply, conj_trivial, one_mul]
  rw [heval, hker_zero, inner_zero_right]

/-- The pullback nullspace of `h1ReflectMap` on `AnchoredSobolevSpace 1` is trivial (`⊥`). -/
theorem pullbackKer_H1ZeroSpace_eq_bot :
    RKHS.pullbackKer (AnchoredSobolevSpace 1) h1ReflectMap = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  rw [Submodule.mem_bot]
  have hf_zero : ∀ x : Set.Icc (0 : ℝ) 1, f (h1ReflectMap x) = 0 :=
    RKHS.mem_pullbackKer_iff.mp hf
  refine RKHS.ext fun z ↦ ?_
  rw [RKHS.coe_zero, Pi.zero_apply]
  let c : ℝ := max 0 (min 1 (z 0))
  have hc0 : 0 ≤ c := le_max_left 0 _
  have hc1 : c ≤ 1 := max_le zero_le_one (min_le_left 1 _)
  let x : Set.Icc (0 : ℝ) 1 := ⟨1 - c, sub_nonneg.mpr hc1, sub_le_self 1 hc0⟩
  have hinter : axisBox z 1 ∩ unitCube 1 = axisBox (h1ReflectMap x) 1 ∩ unitCube 1 := by
    ext t
    simp only [Set.mem_inter_iff, mem_axisBox, Set.mem_Ico, Pi.one_apply, mem_unitCube,
      Fin.forall_fin_one, h1ReflectMap_apply, x, sub_sub_cancel]
    refine ⟨fun ⟨hz, ht⟩ ↦ ⟨⟨?_, hz.2⟩, ht⟩, fun ⟨hc, ht⟩ ↦ ⟨⟨?_, hc.2⟩, ht⟩⟩
    · exact max_le ht.1 ((min_le_right 1 (z 0)).trans hz.1)
    · have hmin_lt : min 1 (z 0) < 1 := ((le_max_right 0 _).trans hc.1).trans_lt ht.2
      have hmin_eq : min 1 (z 0) = z 0 := min_eq_right_of_lt (by
        by_contra hge
        push Not at hge
        exact hmin_lt.not_ge (le_min le_rfl hge))
      have hzc : z 0 ≤ c := by
        dsimp only [c]
        rw [hmin_eq]
        exact le_max_right 0 (z 0)
      exact hzc.trans hc.1
  rw [anchoredSobolev_apply_eq_setIntegral, Measure.restrict_restrict (measurableSet_axisBox z 1),
    hinter, ← Measure.restrict_restrict (measurableSet_axisBox (h1ReflectMap x) 1),
    ← anchoredSobolev_apply_eq_setIntegral]
  exact hf_zero x

/-- Quotient projection from `AnchoredSobolevSpace 1` onto `H1ZeroSpace` is norm-preserving. -/
@[simp]
theorem norm_mk_H1ZeroSpace (g : AnchoredSobolevSpace 1) :
    ‖(Submodule.Quotient.mk g : H1ZeroSpace)‖ = ‖g‖ := by
  have horth : (RKHS.pullbackKer (AnchoredSobolevSpace 1) h1ReflectMap)ᗮ = ⊤ := by
    rw [pullbackKer_H1ZeroSpace_eq_bot, Submodule.bot_orthogonal_eq_top]
  rw [RKHS.norm_mk_pullbackSpace_eq_norm_starProjection]
  simp only [horth]
  exact congrArg norm
    ((⊤ : Submodule ℝ (AnchoredSobolevSpace 1)).starProjection_eq_self_iff.mpr Submodule.mem_top)

/-- Quotient projection from `AnchoredSobolevSpace 1` onto `H1ZeroSpace` preserves inner
products. -/
theorem inner_mk_H1ZeroSpace (g₁ g₂ : AnchoredSobolevSpace 1) :
    ⟪(Submodule.Quotient.mk g₁ : H1ZeroSpace), Submodule.Quotient.mk g₂⟫_ℝ = ⟪g₁, g₂⟫_ℝ := by
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    ← Submodule.Quotient.mk_add, norm_mk_H1ZeroSpace, norm_mk_H1ZeroSpace, norm_mk_H1ZeroSpace]

/-- Kernel distance formula $d_{\mathcal{K}}(x, y) = \sqrt{|x - y|}$ on $[0, 1]$ under
`kernelPseudoMetric H1ZeroSpace`. -/
theorem dist_H1ZeroSpace (x y : Set.Icc (0 : ℝ) 1) :
    @dist (Set.Icc (0 : ℝ) 1) (kernelPseudoMetric H1ZeroSpace).toDist x y =
      Real.sqrt |x.1 - y.1| := by
  rw [kernelPseudoMetric_dist_eq, kernel_H1ZeroSpace, kernel_H1ZeroSpace, kernel_H1ZeroSpace,
    min_self, min_self]
  congr 1
  rcases le_total x.1 y.1 with hxy | hxy
  · rw [min_eq_left hxy, abs_of_nonpos (sub_nonpos.mpr hxy)]; ring
  · rw [min_eq_right hxy, abs_of_nonneg (sub_nonneg.mpr hxy)]; ring

/-- Feature-map injectivity of `x ↦ RKHS.kerFun H1ZeroSpace x 1` on `[0, 1]`. -/
theorem injective_kerFun_H1ZeroSpace :
    Function.Injective (fun x : Set.Icc (0 : ℝ) 1 ↦ RKHS.kerFun H1ZeroSpace x 1) := by
  intro x y hxy
  dsimp only at hxy
  have hdist : @dist (Set.Icc (0 : ℝ) 1) (kernelPseudoMetric H1ZeroSpace).toDist x y = 0 := by
    rw [kernelPseudoMetric_dist_eq_norm, hxy, sub_self, norm_zero]
  rw [dist_H1ZeroSpace, Real.sqrt_eq_zero (abs_nonneg _), abs_eq_zero, sub_eq_zero] at hdist
  exact Subtype.ext hdist

/-- Closed-form kernel distance under the genuine `MetricSpace` instance
`kernelMetric H1ZeroSpace injective_kerFun_H1ZeroSpace`. -/
theorem dist_kernelMetric_H1ZeroSpace (x y : Set.Icc (0 : ℝ) 1) :
    @dist (Set.Icc (0 : ℝ) 1)
        (kernelMetric H1ZeroSpace injective_kerFun_H1ZeroSpace).toDist x y =
      Real.sqrt |x.1 - y.1| := by
  rw [kernelMetric_toPseudoMetricSpace]
  exact dist_H1ZeroSpace x y

private lemma isFiniteMeasure_unitCube_one :
    IsFiniteMeasure (volume.restrict (unitCube 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, volume_unitCube]; simp⟩

private lemma memLp_comp_reflect_of_continuous {g : ℝ → ℝ} (hg : Continuous g) :
    MemLp (fun t : Fin 1 → ℝ ↦ g (1 - t 0)) 2 (volume.restrict (unitCube 1)) := by
  have := isFiniteMeasure_unitCube_one
  let F : (Fin 1 → ℝ) → ℝ := fun t ↦ g (1 - t 0)
  have hF_cont : Continuous F := hg.comp (continuous_const.sub (continuous_apply 0))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : Fin 1 → ℝ) 1) hF_cont.continuousOn
  refine MemLp.of_bound hF_cont.measurable.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem (measurableSet_unitCube 1)] with t ht
  exact hC t ⟨fun i ↦ (mem_unitCube.mp ht i).1, fun i ↦ (mem_unitCube.mp ht i).2.le⟩

/-- Element of `H1ZeroSpace` with continuous weak derivative $g : \mathbb{R} \to \mathbb{R}$,
representing $x \mapsto \int_0^x g(s)\,ds$. -/
noncomputable def ofContDeriv (g : ℝ → ℝ) (hg : Continuous g) : H1ZeroSpace :=
  Submodule.Quotient.mk ⟨(memLp_comp_reflect_of_continuous hg).toLp (fun t ↦ g (1 - t 0))⟩

/-- Evaluation of `ofContDeriv g hg` at $x \in [0, 1]$ equals $\int_0^x g(s)\,ds$. -/
@[simp]
theorem ofContDeriv_apply {g : ℝ → ℝ} (hg : Continuous g) (x : Set.Icc (0 : ℝ) 1) :
    ofContDeriv g hg x = ∫ s in (0 : ℝ)..x.1, g s := by
  rw [ofContDeriv, RKHS.pullbackSpace_mk_apply, anchoredSobolev_apply_eq_setIntegral]
  have hsub : axisBox (h1ReflectMap x) 1 ⊆ unitCube 1 := fun t ht ↦
    mem_unitCube.mpr fun i ↦
      ⟨(h1ReflectMap_mem_Icc x).1 i |>.trans (mem_axisBox.mp ht i).1, (mem_axisBox.mp ht i).2⟩
  have hae := (memLp_comp_reflect_of_continuous hg).coeFn_toLp
  rw [setIntegral_congr_ae (measurableSet_axisBox (h1ReflectMap x) 1)
      (hae.mono fun _ ht _ ↦ ht),
    Measure.restrict_restrict (measurableSet_axisBox (h1ReflectMap x) 1),
    Set.inter_eq_left.mpr hsub, axisBox_def, volume_pi, Measure.restrict_pi_pi]
  simp only [Pi.one_apply, h1ReflectMap_apply]
  have hprod := integral_fintype_prod_eq_prod
    (μ := fun _ : Fin 1 ↦ volume.restrict (Set.Ico (1 - x.1) 1))
    (f := fun _ u ↦ g (1 - u))
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton] at hprod
  rw [hprod, setIntegral_congr_set Ico_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (sub_le_self 1 x.2.1),
    intervalIntegral.integral_comp_sub_left g 1, sub_self, sub_sub_cancel]

/-- Inner product identity $\langle f_1, f_2\rangle_{\mathbb{H}^1} = \int_0^1 g_1(s) g_2(s)\,ds$
for `ofContDeriv` (`arxiv.tex:736`). -/
theorem inner_ofContDeriv {g₁ g₂ : ℝ → ℝ} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) :
    ⟪ofContDeriv g₁ hg₁, ofContDeriv g₂ hg₂⟫_ℝ = ∫ s in (0 : ℝ)..1, g₁ s * g₂ s := by
  rw [ofContDeriv, ofContDeriv, inner_mk_H1ZeroSpace,
    AnchoredSobolevSpace.inner_eq_inner_toLp, L2.inner_def]
  have hae₁ := (memLp_comp_reflect_of_continuous hg₁).coeFn_toLp
  have hae₂ := (memLp_comp_reflect_of_continuous hg₂).coeFn_toLp
  have hae : (fun t : Fin 1 → ℝ ↦
      ⟪(((memLp_comp_reflect_of_continuous hg₁).toLp _) : (Fin 1 → ℝ) → ℝ) t,
        (((memLp_comp_reflect_of_continuous hg₂).toLp _) : (Fin 1 → ℝ) → ℝ) t⟫_ℝ)
      =ᵐ[volume.restrict (unitCube 1)] fun t ↦ g₁ (1 - t 0) * g₂ (1 - t 0) := by
    filter_upwards [hae₁, hae₂] with t h₁ h₂
    rw [h₁, h₂, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [integral_congr_ae hae, unitCube_def, volume_pi, Measure.restrict_pi_pi]
  have hprod := integral_fintype_prod_eq_prod
    (μ := fun _ : Fin 1 ↦ volume.restrict (Set.Ico (0 : ℝ) 1))
    (f := fun _ u ↦ g₁ (1 - u) * g₂ (1 - u))
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton] at hprod
  rw [hprod, setIntegral_congr_set Ico_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  simpa [sub_self, sub_zero] using
    intervalIntegral.integral_comp_sub_left (fun s ↦ g₁ s * g₂ s) (1 : ℝ) (a := 0) (b := 1)

/-- Squared Hilbert norm $\|f\|_{\mathbb{H}^1}^2 = \int_0^1 g(s)^2\,ds$ for `ofContDeriv`
(`arxiv.tex:680`). -/
theorem norm_sq_ofContDeriv {g : ℝ → ℝ} (hg : Continuous g) :
    ‖ofContDeriv g hg‖ ^ 2 = ∫ s in (0 : ℝ)..1, g s ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_ofContDeriv]
  simp_rw [sq]

/-- Hilbert norm $\|f\|_{\mathbb{H}^1} = \sqrt{\int_0^1 g(s)^2\,ds}$ for `ofContDeriv`. -/
theorem norm_ofContDeriv {g : ℝ → ℝ} (hg : Continuous g) :
    ‖ofContDeriv g hg‖ = Real.sqrt (∫ s in (0 : ℝ)..1, g s ^ 2) := by
  rw [← norm_sq_ofContDeriv hg, Real.sqrt_sq (norm_nonneg _)]

end H1ZeroSpace

section EquispacedSinusoidRecovery

/-- Equispaced sample grid $x_i = (i + 1) / n \in [0, 1]$ for $i \in \mathrm{Fin}\, n$
(`arxiv.tex:678, 728`). -/
@[expose]
noncomputable def equispacedGrid (n : ℕ) (i : Fin n) : Set.Icc (0 : ℝ) 1 :=
  ⟨((i : ℕ) + 1 : ℝ) / (n : ℝ), by positivity, by
    have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.2)
    exact (div_le_one hn).mpr (by exact_mod_cast Nat.succ_le_of_lt i.2)⟩

/-- Definitional unfolding of `equispacedGrid`. -/
theorem equispacedGrid_def (n : ℕ) (i : Fin n) :
    (equispacedGrid n i).1 = ((i : ℕ) + 1 : ℝ) / (n : ℝ) := rfl

@[simp, grind =]
theorem equispacedGrid_coe (n : ℕ) (i : Fin n) :
    (equispacedGrid n i : ℝ) = ((i : ℕ) + 1 : ℝ) / (n : ℝ) := rfl

private lemma dist_equispacedGrid_ge {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    1 / Real.sqrt (n : ℝ) ≤
      @dist (Set.Icc (0 : ℝ) 1) (kernelPseudoMetric H1ZeroSpace).toDist
        (equispacedGrid n i) (equispacedGrid n j) := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.2)
  have hij_nat : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
  have hdiff : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by
    rcases lt_or_gt_of_ne hij_nat with hlt | hgt
    · have hle : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      rw [abs_of_nonpos (by linarith)]; linarith
    · have hle : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      rw [abs_of_nonneg (by linarith)]; linarith
  rw [dist_H1ZeroSpace, equispacedGrid_coe, equispacedGrid_coe,
    show (((i : ℕ) + 1 : ℝ) / (n : ℝ) - ((j : ℕ) + 1 : ℝ) / (n : ℝ)) =
      ((i : ℝ) - (j : ℝ)) / (n : ℝ) by ring,
    abs_div, abs_of_pos hn]
  calc 1 / Real.sqrt (n : ℝ) = Real.sqrt (1 / (n : ℝ)) := by rw [Real.sqrt_div zero_le_one,
        Real.sqrt_one]
    _ ≤ Real.sqrt (|(i : ℝ) - (j : ℝ)| / (n : ℝ)) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hdiff hn.le)

/-- Point-cloud connectivity $\rho_{\min}(X^{(n)}) = n^{-1/2} = 1 / \sqrt{n}$ of the equispaced
grid under the min-kernel metric (`arxiv.tex:733-735`). -/
theorem pointCloudConnectivity_equispacedGrid {n : ℕ} (hn : 2 ≤ n) :
    @pointCloudConnectivity (Set.Icc (0 : ℝ) 1) (kernelPseudoMetric H1ZeroSpace) n
        (equispacedGrid n) = (n : ℝ) ^ (-(1 / 2 : ℝ)) ∧
      @pointCloudConnectivity (Set.Icc (0 : ℝ) 1) (kernelPseudoMetric H1ZeroSpace) n
        (equispacedGrid n) = 1 / Real.sqrt (n : ℝ) := by
  let _ : PseudoMetricSpace (Set.Icc (0 : ℝ) 1) := kernelPseudoMetric H1ZeroSpace
  have : NeZero n := ⟨by omega⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let ρ₀ : ℝ := 1 / Real.sqrt (n : ℝ)
  have hupper : pointCloudConnectivity (equispacedGrid n) ≤ ρ₀ := by
    refine pointCloudConnectivity_le_of_connected (by positivity)
      { preconnected := fun i j ↦ ?_, nonempty := ⟨0⟩ }
    have hstep : ∀ k : ℕ, (hk : k + 1 < n) →
        dist (equispacedGrid n ⟨k, by omega⟩) (equispacedGrid n ⟨k + 1, hk⟩) ≤ ρ₀ := fun k hk ↦ by
      rw [dist_H1ZeroSpace, equispacedGrid_coe, equispacedGrid_coe]
      have hsub : |(↑k + 1 : ℝ) / ↑n - (↑(k + 1) + 1 : ℝ) / ↑n| = 1 / (n : ℝ) := by
        push_cast
        rw [show (k + 1 : ℝ) / n - (k + 1 + 1) / n = -(1 / (n : ℝ)) by ring, abs_neg,
          abs_of_pos (by positivity)]
      rw [hsub, Real.sqrt_div zero_le_one, Real.sqrt_one]
    have hreach : ∀ k : ℕ, (hk : k < n) →
        (neighborGraph (equispacedGrid n) ρ₀).Reachable 0 ⟨k, hk⟩ := fun k hk ↦ by
      induction k with
      | zero => exact SimpleGraph.Reachable.rfl
      | succ k ih =>
        exact (ih (by omega)).trans (SimpleGraph.Adj.reachable
          (neighborGraph_adj.mpr ⟨by simp [Fin.ext_iff], hstep k hk⟩))
    exact (hreach i.1 i.2).symm.trans (hreach j.1 j.2)
  have hlower : ρ₀ ≤ pointCloudConnectivity (equispacedGrid n) := by
    have hconn := connected_neighborGraph_connectivity (equispacedGrid n)
    obtain ⟨w⟩ := hconn ⟨0, by omega⟩ ⟨1, by omega⟩
    cases w with
    | @cons _ j _ hadj _ =>
      rw [neighborGraph_adj] at hadj
      exact (dist_equispacedGrid_ge hadj.1).trans hadj.2
  have heq : pointCloudConnectivity (equispacedGrid n) = ρ₀ := le_antisymm hupper hlower
  refine ⟨heq.trans ?_, heq⟩
  dsimp only [ρ₀]
  rw [one_div, Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow]

/-- Sinusoidal smooth component $f_\beta^*(x) = \frac{3}{4}\sin(2\pi\beta x)$ in
$\mathbb{H}^1[0, 1]$ (`\label{eq:noiseless_rand}`, `arxiv.tex:730`). -/
@[expose]
noncomputable def sinSignal (β : ℕ) : H1ZeroSpace :=
  ofContDeriv
    (fun s ↦ (3 / 2 : ℝ) * Real.pi * (β : ℝ) * Real.cos (2 * Real.pi * (β : ℝ) * s))
    (by fun_prop)

/-- Definitional unfolding of `sinSignal`. -/
theorem sinSignal_def (β : ℕ) :
    sinSignal β =
      ofContDeriv
        (fun s ↦ (3 / 2 : ℝ) * Real.pi * (β : ℝ) * Real.cos (2 * Real.pi * (β : ℝ) * s))
        (by fun_prop) := rfl

/-- Pointwise evaluation `(sinSignal β) x = (3 / 4) * Real.sin (2 * π * β * x)` on `[0, 1]`. -/
@[simp]
theorem sinSignal_apply (β : ℕ) (x : Set.Icc (0 : ℝ) 1) :
    sinSignal β x = (3 / 4 : ℝ) * Real.sin (2 * Real.pi * (β : ℝ) * x.1) := by
  rw [sinSignal_def, ofContDeriv_apply]
  rcases eq_or_ne β 0 with rfl | hβ
  · simp
  · let ω : ℝ := 2 * Real.pi * (β : ℝ)
    have hω : ω ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
      (Nat.cast_ne_zero.mpr hβ)
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left hω (f := Real.cos), smul_eq_mul, integral_cos,
      mul_zero, Real.sin_zero, sub_zero]
    dsimp only [ω]
    field_simp [Real.pi_ne_zero, Nat.cast_ne_zero.mpr hβ]
    ring

/-- Hilbert norm $\|f_\beta^*\|_{\mathbb{H}^1} = \frac{3\sqrt{2}}{4}\pi\beta$
(`arxiv.tex:736-738`). -/
@[simp]
theorem norm_sinSignal (β : ℕ) :
    ‖sinSignal β‖ = (3 * Real.sqrt 2 / 4) * Real.pi * (β : ℝ) := by
  have hsq : ‖sinSignal β‖ ^ 2 = ((3 * Real.sqrt 2 / 4) * Real.pi * (β : ℝ)) ^ 2 := by
    rw [sinSignal_def, norm_sq_ofContDeriv]
    rcases eq_or_ne β 0 with rfl | hβ
    · simp
    · let ω : ℝ := 2 * Real.pi * (β : ℝ)
      have hω : ω ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
        (Nat.cast_ne_zero.mpr hβ)
      have hsin_ω : Real.sin ω = 0 := by
        dsimp only [ω]
        rw [show 2 * Real.pi * (β : ℝ) = ((2 * β : ℕ) : ℝ) * Real.pi by push_cast; ring]
        exact Real.sin_nat_mul_pi (2 * β)
      simp_rw [mul_pow]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left hω (f := fun u ↦ Real.cos u ^ 2),
        smul_eq_mul, integral_cos_sq, mul_zero, mul_one, hsin_ω, Real.sin_zero,
        mul_zero, mul_zero, sub_zero]
      have hhalf : ω⁻¹ * ((0 - 0 + ω) / 2) = 1 / 2 := by field_simp [hω]; ring
      rw [hhalf]
      calc ((3 / 2 : ℝ) ^ 2 * Real.pi ^ 2 * (β : ℝ) ^ 2) * (1 / 2)
          = (9 / 16 : ℝ) * 2 * Real.pi ^ 2 * (β : ℝ) ^ 2 := by ring
        _ = (9 / 16 : ℝ) * Real.sqrt 2 ^ 2 * Real.pi ^ 2 * (β : ℝ) ^ 2 := by
            rw [Real.sq_sqrt zero_le_two]
        _ = (3 * Real.sqrt 2 / 4) ^ 2 * Real.pi ^ 2 * (β : ℝ) ^ 2 := by ring
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Modulus-of-continuity and connectivity product bound (`\label{eq:RKHS_omega}`,
`arxiv.tex:737-739`): $f_\beta^*$ has linear modulus $\omega(t) = \|f_\beta^*\|_{\mathbb{H}^1} t$
under `kernelPseudoMetric H1ZeroSpace`, and for $n \ge 2$,
$\|f_\beta^*\|_{\mathbb{H}^1} \rho_{\min}(X^{(n)}) = \frac{3\sqrt{2}}{4}\pi\beta n^{-1/2}$. -/
theorem sinSignal_omega_bound {n : ℕ} (hn : 2 ≤ n) (β : ℕ) :
    (sinSignal β : Set.Icc (0 : ℝ) 1 → ℝ) ∈
        @ModulusClass (Set.Icc (0 : ℝ) 1) ℝ (kernelPseudoMetric H1ZeroSpace) _
          (fun t ↦ ((3 * Real.sqrt 2 / 4) * Real.pi * (β : ℝ)) * t) ∧
      ‖sinSignal β‖ *
          @pointCloudConnectivity (Set.Icc (0 : ℝ) 1) (kernelPseudoMetric H1ZeroSpace) n
            (equispacedGrid n) =
        (3 * Real.sqrt 2 / 4) * Real.pi * (β : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  refine ⟨?_, ?_⟩
  · have hmem := rkhs_mem_modulusClass H1ZeroSpace (sinSignal β)
    rwa [norm_sinSignal] at hmem
  · rw [norm_sinSignal, (pointCloudConnectivity_equispacedGrid hn).1]

/-- Centered 1-indexed class levels $\mu_k^* = (k + 1) - (M + 1)/2$ for $k \in \mathrm{Fin}\, M$
(`\label{eq:noiseless_rand}`, `arxiv.tex:730`). -/
@[expose]
noncomputable def centeredClassLevels (M : ℕ) (k : Fin M) : ℝ :=
  ((k : ℕ) + 1 : ℝ) - ((M : ℝ) + 1) / 2

/-- Definitional unfolding of `centeredClassLevels`. -/
theorem centeredClassLevels_def (M : ℕ) (k : Fin M) :
    centeredClassLevels M k = ((k : ℕ) + 1 : ℝ) - ((M : ℝ) + 1) / 2 := rfl

@[simp, grind =]
theorem centeredClassLevels_apply (M : ℕ) (k : Fin M) :
    centeredClassLevels M k = ((k : ℕ) + 1 : ℝ) - ((M : ℝ) + 1) / 2 := rfl

/-- For $M \ge 2$, the minimum pairwise separation among `centeredClassLevels M` equals $1$. -/
@[simp]
theorem minLevelGap_centeredClassLevels {M : ℕ} (hM : 2 ≤ M) :
    minLevelGap (centeredClassLevels M) = 1 := by
  have hupper : minLevelGap (centeredClassLevels M) ≤ 1 := by
    have hle := minLevelGap_le (centeredClassLevels M)
      (k := ⟨0, by omega⟩) (ℓ := ⟨1, by omega⟩) (by simp [Fin.ext_iff])
    refine hle.trans_eq ?_
    simp only [centeredClassLevels_apply, Nat.cast_zero, Nat.cast_one, Real.norm_eq_abs]
    norm_num
  have hlower : 1 ≤ minLevelGap (centeredClassLevels M) := by
    have hne : (Finset.univ.filter (fun p : Fin M × Fin M ↦ p.1 ≠ p.2)).Nonempty :=
      ⟨(⟨0, by omega⟩, ⟨1, by omega⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.ext_iff]⟩⟩
    rw [minLevelGap_def]
    split_ifs
    refine Finset.le_inf' _ _ fun p hp ↦ ?_
    have hp_ne : (p.1 : ℕ) ≠ (p.2 : ℕ) := fun h ↦ (Finset.mem_filter.mp hp).2 (Fin.ext h)
    rw [Real.norm_eq_abs, centeredClassLevels_apply, centeredClassLevels_apply,
      show (((p.1 : ℕ) + 1 : ℝ) - ((M : ℝ) + 1) / 2 -
          (((p.2 : ℕ) + 1 : ℝ) - ((M : ℝ) + 1) / 2)) = (p.1 : ℝ) - (p.2 : ℝ) by ring]
    rcases lt_or_gt_of_ne hp_ne with hlt | hgt
    · have hle : (p.1 : ℝ) + 1 ≤ (p.2 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      rw [abs_of_nonpos (by linarith)]; linarith
    · have hle : (p.2 : ℝ) + 1 ≤ (p.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      rw [abs_of_nonneg (by linarith)]; linarith
  exact le_antisymm hupper hlower

/-- Exact noiseless cluster recovery for the equispaced sinusoidal generative model: whenever
$M \ge 2$, `zstar` is surjective, and $n > \bigl(\frac{3\sqrt{2}}{2}\pi\beta M\bigr)^2$, any
global recovery solution achieves zero misclassification error up to permutation. -/
theorem sinSignal_clusterRecovery {n M : ℕ} (hM : 2 ≤ M) (β : ℕ)
    {zstar : Fin n → Fin M} (hz : Function.Surjective zstar)
    {y : Fin n → ℝ}
    (hmodel : ∀ i : Fin n,
      y i = sinSignal β (equispacedGrid n i) + centeredClassLevels M (zstar i))
    (hn : ((3 * Real.sqrt 2 / 2) * Real.pi * (β : ℝ) * (M : ℝ)) ^ 2 < (n : ℝ))
    {fhat : Set.Icc (0 : ℝ) 1 → ℝ} {μhat : Fin M → ℝ} {zhat : Fin n → Fin M}
    (hsol : @IsRecoverySolution (Set.Icc (0 : ℝ) 1) ℝ (kernelPseudoMetric H1ZeroSpace) _ n M
      (equispacedGrid n) y (fun t ↦ ((3 * Real.sqrt 2 / 4) * Real.pi * (β : ℝ)) * t)
      fhat μhat zhat) :
    ZeroMisclassificationUpToPerm zhat zstar := by
  let _ : PseudoMetricSpace (Set.Icc (0 : ℝ) 1) := kernelPseudoMetric H1ZeroSpace
  have hn2 : 2 ≤ n := by
    obtain ⟨i₀, hi₀⟩ := hz ⟨0, by omega⟩
    obtain ⟨i₁, hi₁⟩ := hz ⟨1, by omega⟩
    have hne : i₀ ≠ i₁ := fun h ↦ by
      have h01 : (⟨0, by omega⟩ : Fin M) = ⟨1, by omega⟩ := hi₀.symm.trans (h ▸ hi₁)
      simp [Fin.ext_iff] at h01
    by_contra hlt
    exact hne (Fin.ext (by omega))
  have : NeZero n := ⟨by omega⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hsqrt_n_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hlt_sqrt : (3 * Real.sqrt 2 / 2) * Real.pi * (β : ℝ) * (M : ℝ) < Real.sqrt (n : ℝ) :=
    Real.lt_sqrt_of_sq_lt hn
  have hconn : ((3 * Real.sqrt 2 / 4) * Real.pi * (β : ℝ)) *
      pointCloudConnectivity (equispacedGrid n) <
      minLevelGap (centeredClassLevels M) / (2 * (M : ℝ)) := by
    rw [(pointCloudConnectivity_equispacedGrid hn2).2, minLevelGap_centeredClassLevels hM]
    rw [show ((3 * Real.sqrt 2 / 4) * Real.pi * (β : ℝ)) * (1 / Real.sqrt (n : ℝ)) =
        ((3 * Real.sqrt 2 / 4) * Real.pi * (β : ℝ)) / Real.sqrt (n : ℝ) by ring,
      div_lt_div_iff₀ hsqrt_n_pos (by positivity)]
    linarith
  exact clusterRecovery_of_isRecoverySolution hM
    (isModulusOfContinuity_mul (by positivity))
    (sinSignal_omega_bound hn2 β).1 hmodel hz hconn hsol

end EquispacedSinusoidRecovery

section SobolevKernelRates

/-- Minimax regularization schedule $\tau_n = c_\tau n^{-2\alpha / (2\alpha + 1)}$ for a
Sobolev-$\alpha$ kernel (`supp2.tex:226-227`). -/
@[expose]
noncomputable def sobolevRegParam (c_τ α : ℝ) (n : ℕ) : ℝ :=
  c_τ * (n : ℝ) ^ (-2 * α / (2 * α + 1))

/-- Definitional unfolding of `sobolevRegParam`. -/
theorem sobolevRegParam_def (c_τ α : ℝ) (n : ℕ) :
    sobolevRegParam c_τ α n = c_τ * (n : ℝ) ^ (-2 * α / (2 * α + 1)) := rfl

@[simp, grind =]
theorem sobolevRegParam_apply (c_τ α : ℝ) (n : ℕ) :
    sobolevRegParam c_τ α n = c_τ * (n : ℝ) ^ (-2 * α / (2 * α + 1)) := rfl

/-- Positivity of `sobolevRegParam c_τ α n` when `0 < c_τ` and `1 ≤ n`. -/
theorem sobolevRegParam_pos {c_τ : ℝ} (hc : 0 < c_τ) (α : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    0 < sobolevRegParam c_τ α n := by
  rw [sobolevRegParam_apply]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  exact mul_pos hc (Real.rpow_pos_of_pos hn_pos _)

/-- Eigenvalue-to-regularization ratio bound (`supp2.tex:234-236`): for $\alpha > 0$, $c_\tau > 0$,
$\tau_n = c_\tau n^{-2\alpha/(2\alpha+1)}$, and $\lambda_{n, i} \le C (i + 1)^{-2\alpha}$, the
terminal ratio satisfies $\lambda_{n, n-1} / \tau_n \le (C / c_\tau) n^{-4\alpha^2 / (2\alpha+1)}$.
-/
theorem sobolev_xi_rate {n : ℕ} (hn : 1 ≤ n) {α C c_τ τ : ℝ} (hα : 0 < α) (hc : 0 < c_τ)
    (hτ : τ = c_τ * (n : ℝ) ^ (-2 * α / (2 * α + 1)))
    {lam : Fin n → ℝ} (hlam : ∀ i : Fin n, lam i ≤ C * ((i : ℕ) + 1 : ℝ) ^ (-2 * α)) :
    lam ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ / τ ≤
      (C / c_τ) * (n : ℝ) ^ (-4 * α ^ 2 / (2 * α + 1)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h2α1 : 2 * α + 1 ≠ 0 := by linarith
  have hτ_pos : 0 < τ := hτ ▸ mul_pos hc (Real.rpow_pos_of_pos hn_pos _)
  have hlast : lam ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ≤ C * (n : ℝ) ^ (-2 * α) := by
    have hcast : (((n - 1 : ℕ) : ℝ) + 1) = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn
    have h1 := hlam ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    rwa [hcast] at h1
  calc lam ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ / τ
      ≤ (C * (n : ℝ) ^ (-2 * α)) / (c_τ * (n : ℝ) ^ (-2 * α / (2 * α + 1))) :=
        hτ ▸ div_le_div_of_nonneg_right hlast hτ_pos.le
    _ = (C / c_τ) * ((n : ℝ) ^ (-2 * α) / (n : ℝ) ^ (-2 * α / (2 * α + 1))) := by ring
    _ = (C / c_τ) * (n : ℝ) ^ (-2 * α - (-2 * α / (2 * α + 1))) := by
        rw [← Real.rpow_sub hn_pos]
    _ = (C / c_τ) * (n : ℝ) ^ (-4 * α ^ 2 / (2 * α + 1)) := by
        congr 2; field_simp [h2α1]; ring

/-- Asymptotic decay $\xi_m = \lambda_{N_m, r_m} / \tau_m \to 0$ (`supp2.tex:236`) along any
sample-size sequence $N_m \to \infty$ whenever $(r_m + 1) \ge c_r N_m$ eventually (`c_r > 0`). -/
theorem sobolev_xi_tendsto_zero {N : ℕ → ℕ} [∀ m, NeZero (N m)] (hN : Tendsto N atTop atTop)
    {α C c_τ : ℝ} (hα : 0 < α) (hC : 0 ≤ C) (hc : 0 < c_τ)
    {τ : ℕ → ℝ} (hτ : ∀ m, τ m = c_τ * (N m : ℝ) ^ (-2 * α / (2 * α + 1)))
    {lam : ∀ m, Fin (N m) → ℝ} (hlam0 : ∀ m i, 0 ≤ lam m i)
    (hlam : ∀ m (i : Fin (N m)), lam m i ≤ C * ((i : ℕ) + 1 : ℝ) ^ (-2 * α))
    (r : ∀ m, Fin (N m)) (hr : ∃ c_r > 0, ∀ᶠ m in atTop, c_r * (N m : ℝ) ≤ ((r m : ℕ) + 1 : ℝ)) :
    Tendsto (fun m ↦ lam m (r m) / τ m) atTop (𝓝 0) := by
  obtain ⟨c_r, hcr_pos, hr_ev⟩ := hr
  have hexp_pos : 0 < 4 * α ^ 2 / (2 * α + 1) := by positivity
  have hpow_lim : Tendsto (fun m ↦ (N m : ℝ) ^ (-4 * α ^ 2 / (2 * α + 1))) atTop (𝓝 0) := by
    rw [show -4 * α ^ 2 / (2 * α + 1) = -(4 * α ^ 2 / (2 * α + 1)) by ring]
    exact (tendsto_rpow_neg_atTop hexp_pos).comp (tendsto_natCast_atTop_atTop.comp hN)
  have hupper_lim : Tendsto
      (fun m ↦ (C * c_r ^ (-2 * α) / c_τ) * (N m : ℝ) ^ (-4 * α ^ 2 / (2 * α + 1)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using hpow_lim.const_mul (C * c_r ^ (-2 * α) / c_τ)
  have hnn : ∀ᶠ m in atTop, 0 ≤ lam m (r m) / τ m := Eventually.of_forall fun m ↦ by
    have hn_pos : (0 : ℝ) < (N m : ℝ) := Nat.cast_pos.mpr (NeZero.pos (N m))
    exact div_nonneg (hlam0 m (r m)) (hτ m ▸ (mul_pos hc (Real.rpow_pos_of_pos hn_pos _)).le)
  have hle : ∀ᶠ m in atTop, lam m (r m) / τ m ≤
      (C * c_r ^ (-2 * α) / c_τ) * (N m : ℝ) ^ (-4 * α ^ 2 / (2 * α + 1)) :=
    hr_ev.mono fun m hrm ↦ by
      have hn_pos : (0 : ℝ) < (N m : ℝ) := Nat.cast_pos.mpr (NeZero.pos (N m))
      have h2α1 : 2 * α + 1 ≠ 0 := by linarith
      have hτ_pos : 0 < τ m := hτ m ▸ mul_pos hc (Real.rpow_pos_of_pos hn_pos _)
      have hr_rpow : (((r m : ℕ) + 1 : ℝ) ^ (-2 * α)) ≤
          c_r ^ (-2 * α) * (N m : ℝ) ^ (-2 * α) := by
        calc (((r m : ℕ) + 1 : ℝ) ^ (-2 * α))
            ≤ (c_r * (N m : ℝ)) ^ (-2 * α) :=
              Real.rpow_le_rpow_of_nonpos (mul_pos hcr_pos hn_pos) hrm (by linarith)
          _ = c_r ^ (-2 * α) * (N m : ℝ) ^ (-2 * α) := Real.mul_rpow hcr_pos.le hn_pos.le
      have hrm_lam : lam m (r m) ≤ (C * c_r ^ (-2 * α)) * (N m : ℝ) ^ (-2 * α) :=
        (hlam m (r m)).trans ((mul_le_mul_of_nonneg_left hr_rpow hC).trans_eq (by ring))
      calc lam m (r m) / τ m
          ≤ ((C * c_r ^ (-2 * α)) * (N m : ℝ) ^ (-2 * α)) /
              (c_τ * (N m : ℝ) ^ (-2 * α / (2 * α + 1))) :=
            hτ m ▸ div_le_div_of_nonneg_right hrm_lam hτ_pos.le
        _ = (C * c_r ^ (-2 * α) / c_τ) *
              ((N m : ℝ) ^ (-2 * α) / (N m : ℝ) ^ (-2 * α / (2 * α + 1))) := by ring
        _ = (C * c_r ^ (-2 * α) / c_τ) * (N m : ℝ) ^ (-2 * α - (-2 * α / (2 * α + 1))) := by
            rw [← Real.rpow_sub hn_pos]
        _ = (C * c_r ^ (-2 * α) / c_τ) * (N m : ℝ) ^ (-4 * α ^ 2 / (2 * α + 1)) := by
            congr 2; field_simp [h2α1]; ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim hnn hle

/-- KRR bias rate bound (`supp2.tex:229-231`): under the discrete RKHS norm bound
$\frac{1}{n}\sum_{i : \lambda_i > 0} \breve{f}_i^2 / \lambda_i \le R^2$ with
$\lambda_i = 0 \Rightarrow \breve{f}_i = 0$, the squared bias term is at most $(R^2 / 4)\tau$. -/
theorem sobolev_bias_rate {n : ℕ} {τ R : ℝ} (hτ : 0 ≤ τ) {lam fbreve : Fin n → ℝ}
    (hlam : ∀ i : Fin n, 0 ≤ lam i) (hzero : ∀ i : Fin n, lam i = 0 → fbreve i = 0)
    (hnorm : (n : ℝ)⁻¹ * ∑ i : Fin n, (if lam i = 0 then 0 else fbreve i ^ 2 / lam i) ≤ R ^ 2) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, τ ^ 2 * fbreve i ^ 2 / (lam i + τ) ^ 2 ≤ (R ^ 2 / 4) * τ := by
  have hterm : ∀ i : Fin n, τ ^ 2 * fbreve i ^ 2 / (lam i + τ) ^ 2 ≤
      (τ / 4) * (if lam i = 0 then 0 else fbreve i ^ 2 / lam i) := fun i ↦ by
    by_cases h0 : lam i = 0
    · simp [h0, hzero i h0]
    · have hlam_pos : 0 < lam i := lt_of_le_of_ne (hlam i) (Ne.symm h0)
      have hden_pos : 0 < (lam i + τ) ^ 2 := sq_pos_of_pos (add_pos_of_pos_of_nonneg hlam_pos hτ)
      rw [ite_eq_right h0]
      have h_amgm : τ ^ 2 * lam i / (lam i + τ) ^ 2 ≤ τ / 4 := by
        rw [div_le_div_iff₀ hden_pos (by norm_num)]
        nlinarith [sq_nonneg (lam i - τ), hτ]
      calc τ ^ 2 * fbreve i ^ 2 / (lam i + τ) ^ 2
          = (fbreve i ^ 2 / lam i) * (τ ^ 2 * lam i / (lam i + τ) ^ 2) := by
            field_simp [h0, hden_pos.ne']
        _ ≤ (fbreve i ^ 2 / lam i) * (τ / 4) :=
            mul_le_mul_of_nonneg_left h_amgm (div_nonneg (sq_nonneg _) hlam_pos.le)
        _ = (τ / 4) * (fbreve i ^ 2 / lam i) := mul_comm _ _
  calc (n : ℝ)⁻¹ * ∑ i : Fin n, τ ^ 2 * fbreve i ^ 2 / (lam i + τ) ^ 2
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (τ / 4) * (if lam i = 0 then 0 else fbreve i ^ 2 / lam i) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i)
          (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ = (τ / 4) * ((n : ℝ)⁻¹ * ∑ i : Fin n, (if lam i = 0 then 0 else fbreve i ^ 2 / lam i)) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ (τ / 4) * R ^ 2 := mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = (R ^ 2 / 4) * τ := by ring

/-- Asymptotic vanishing of the KRR bias term as $\tau_m \to 0$ (`supp2.tex:229-231`). -/
theorem sobolev_bias_tendsto_zero {N : ℕ → ℕ} {τ : ℕ → ℝ} (hτ0 : ∀ m, 0 ≤ τ m)
    (hτ_lim : Tendsto τ atTop (𝓝 0)) {R : ℝ}
    {lam fbreve : ∀ m, Fin (N m) → ℝ} (hlam : ∀ m i, 0 ≤ lam m i)
    (hzero : ∀ m i, lam m i = 0 → fbreve m i = 0)
    (hnorm : ∀ m,
      (N m : ℝ)⁻¹ * ∑ i : Fin (N m), (if lam m i = 0 then 0 else fbreve m i ^ 2 / lam m i) ≤
        R ^ 2) :
    Tendsto (fun m ↦ (N m : ℝ)⁻¹ * ∑ i : Fin (N m), τ m ^ 2 * fbreve m i ^ 2 /
      (lam m i + τ m) ^ 2) atTop (𝓝 0) := by
  have hnn : ∀ᶠ m in atTop,
      0 ≤ (N m : ℝ)⁻¹ * ∑ i : Fin (N m), τ m ^ 2 * fbreve m i ^ 2 / (lam m i + τ m) ^ 2 :=
    Eventually.of_forall fun m ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ div_nonneg (by positivity) (sq_nonneg _))
  have hle : ∀ᶠ m in atTop,
      (N m : ℝ)⁻¹ * ∑ i : Fin (N m), τ m ^ 2 * fbreve m i ^ 2 / (lam m i + τ m) ^ 2 ≤
        (R ^ 2 / 4) * τ m :=
    Eventually.of_forall fun m ↦ sobolev_bias_rate (hτ0 m) (hlam m) (hzero m) (hnorm m)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [mul_zero] using hτ_lim.const_mul (R ^ 2 / 4)) hnn hle

private lemma sum_Ico_rpow_neg_le {M n : ℕ} {p : ℝ} (hp : 1 < p) (hMn : M + 1 < n) :
    ∑ j ∈ Finset.Ico (M + 1) n, ((j : ℝ) + 1) ^ (-p) ≤
      ((M : ℝ) + 1) ^ (1 - p) / (p - 1) := by
  have hstep : ∀ j ∈ Finset.Ico (M + 1) n,
      ((j : ℝ) + 1) ^ (-p) ≤ ∫ x in (j : ℝ)..((j : ℝ) + 1), x ^ (-p) := fun j hj ↦ by
    have hj_ge : 1 ≤ j := (Nat.succ_le_succ (Nat.zero_le M)).trans (Finset.mem_Ico.mp hj).1
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj_ge
    have hint : IntervalIntegrable (fun x : ℝ ↦ x ^ (-p)) volume (j : ℝ) ((j : ℝ) + 1) := by
      refine (ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl ?_).intervalIntegrable
      dsimp only [id]
      rw [Set.uIcc_of_le (by linarith)] at hx
      linarith [hx.1]
    have hmono : ∀ x ∈ Set.Icc (j : ℝ) ((j : ℝ) + 1), ((j : ℝ) + 1) ^ (-p) ≤ x ^ (-p) :=
      fun x hx ↦ Real.rpow_le_rpow_of_nonpos (hj_pos.trans_le hx.1) hx.2 (by linarith)
    calc ((j : ℝ) + 1) ^ (-p)
        = ∫ _ in (j : ℝ)..((j : ℝ) + 1), ((j : ℝ) + 1) ^ (-p) := by simp
      _ ≤ ∫ x in (j : ℝ)..((j : ℝ) + 1), x ^ (-p) :=
          intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hint hmono
  have hadj : ∀ k ∈ Set.Ico (M + 1) n,
      IntervalIntegrable (fun x : ℝ ↦ x ^ (-p)) volume (k : ℝ) (((k + 1 : ℕ) : ℝ)) :=
    fun k hk ↦ by
      have hk_pos : (0 : ℝ) < (k : ℝ) :=
        Nat.cast_pos.mpr ((Nat.succ_le_succ (Nat.zero_le M)).trans hk.1)
      refine (ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl ?_).intervalIntegrable
      dsimp only [id]
      rw [Nat.cast_add, Nat.cast_one, Set.uIcc_of_le (by linarith)] at hx
      linarith [hx.1]
  have hno_zero : (0 : ℝ) ∉ Set.uIcc ((M + 1 : ℕ) : ℝ) (n : ℝ) := by
    rw [Set.uIcc_of_le (by exact_mod_cast hMn.le)]
    intro h0
    have hpos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
    linarith [h0.1]
  calc ∑ j ∈ Finset.Ico (M + 1) n, ((j : ℝ) + 1) ^ (-p)
      ≤ ∑ j ∈ Finset.Ico (M + 1) n, ∫ x in (j : ℝ)..(((j + 1 : ℕ) : ℝ)), x ^ (-p) :=
        Finset.sum_le_sum fun j hj ↦ by simpa only [Nat.cast_add, Nat.cast_one] using hstep j hj
    _ = ∫ x in ((M + 1 : ℕ) : ℝ)..(n : ℝ), x ^ (-p) :=
        intervalIntegral.sum_integral_adjacent_intervals_Ico (a := fun k : ℕ ↦ (k : ℝ)) hMn.le hadj
    _ = ((n : ℝ) ^ (-p + 1) - ((M + 1 : ℕ) : ℝ) ^ (-p + 1)) / (-p + 1) :=
        integral_rpow (Or.inr ⟨by linarith, hno_zero⟩)
    _ = (((M : ℝ) + 1) ^ (1 - p) - (n : ℝ) ^ (1 - p)) / (p - 1) := by
        push_cast
        rw [show -p + 1 = 1 - p by ring]
        have hp1 : p - 1 ≠ 0 := by linarith
        have h1p : 1 - p = -(p - 1) := by ring
        rw [h1p]
        field_simp [hp1]
        ring
    _ ≤ ((M : ℝ) + 1) ^ (1 - p) / (p - 1) := by
        have hnn : 0 ≤ (n : ℝ) ^ (1 - p) := Real.rpow_nonneg (Nat.cast_nonneg n) _
        exact div_le_div_of_nonneg_right (by linarith) (by linarith)

/-- Effective degrees-of-freedom bound for Sobolev eigenvalues (`supp2.tex:229-231`): for
$\alpha > 1/2$, $C > 0$, $\tau > 0$, and $0 \le \lambda_i \le C (i + 1)^{-2\alpha}$,
$\sum_{i=0}^{n-1} h(\lambda_i; \tau) \le 1 + \frac{4\alpha}{4\alpha - 1}(C / \tau)^{1/(2\alpha)}$.
-/
theorem sum_spectralFilter_sobolev_le {n : ℕ} {α C τ : ℝ} (hα : 1 / 2 < α) (hC : 0 < C)
    (hτ : 0 < τ) {lam : Fin n → ℝ} (hlam0 : ∀ i : Fin n, 0 ≤ lam i)
    (hlam : ∀ i : Fin n, lam i ≤ C * ((i : ℕ) + 1 : ℝ) ^ (-2 * α)) :
    ∑ i : Fin n, spectralFilter (lam i) τ ≤
      1 + (4 * α / (4 * α - 1)) * (C / τ) ^ (1 / (2 * α)) := by
  have hp : 1 < 4 * α := by linarith
  have hp0 : 0 < 4 * α - 1 := sub_pos.mpr hp
  have h2α : 2 * α ≠ 0 := by linarith
  let K : ℝ := (C / τ) ^ (1 / (2 * α))
  have hK_pos : 0 < K := Real.rpow_pos_of_pos (div_pos hC hτ) _
  have hK_pow : (C / τ) ^ 2 = K ^ (4 * α) := by
    dsimp only [K]
    rw [← Real.rpow_mul (div_pos hC hτ).le,
      show (1 / (2 * α)) * (4 * α) = (2 : ℝ) by field_simp [h2α]; ring,
      Real.rpow_two]
  obtain ⟨M, _, hK_lt⟩ : ∃ M : ℕ, (M : ℝ) ≤ K ∧ K < (M : ℝ) + 1 :=
    ⟨Nat.floor K, Nat.floor_le hK_pos.le, Nat.lt_floor_add_one K⟩
  obtain ⟨S_head, hS_head⟩ :
      ∃ S : Finset (Fin n), S = Finset.univ.filter fun i : Fin n ↦ (i : ℕ) ≤ M := ⟨_, rfl⟩
  obtain ⟨S_tail, hS_tail⟩ :
      ∃ S : Finset (Fin n), S = Finset.univ.filter fun i : Fin n ↦ ¬ (i : ℕ) ≤ M := ⟨_, rfl⟩
  have hsplit : ∑ i : Fin n, spectralFilter (lam i) τ =
      (∑ i ∈ S_head, spectralFilter (lam i) τ) + ∑ i ∈ S_tail, spectralFilter (lam i) τ := by
    rw [hS_head, hS_tail]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ (i : ℕ) ≤ M) _).symm
  have hhead : ∑ i ∈ S_head, spectralFilter (lam i) τ ≤ K + 1 := by
    have hcard_le : S_head.card ≤ M + 1 := by
      have hsub : S_head.image Fin.val ⊆ Finset.range (M + 1) := by
        intro k hk
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
        rw [hS_head] at hi
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2)
      calc S_head.card = (S_head.image Fin.val).card :=
            (Finset.card_image_of_injective S_head Fin.val_injective).symm
        _ ≤ (Finset.range (M + 1)).card := Finset.card_le_card hsub
        _ = M + 1 := Finset.card_range (M + 1)
    have hcast : (S_head.card : ℝ) ≤ (M : ℝ) + 1 := by exact_mod_cast hcard_le
    calc ∑ i ∈ S_head, spectralFilter (lam i) τ
        ≤ ∑ _ ∈ S_head, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ spectralFilter_le_one (hlam0 i) hτ.le
      _ = (S_head.card : ℝ) := by simp
      _ ≤ (M : ℝ) + 1 := hcast
      _ ≤ K + 1 := by linarith
  have htail_term : ∀ i : Fin n,
      spectralFilter (lam i) τ ≤ (C / τ) ^ 2 * ((i : ℕ) + 1 : ℝ) ^ (-4 * α) := fun i ↦ by
    have hdiv : lam i / τ ≤ (C / τ) * ((i : ℕ) + 1 : ℝ) ^ (-2 * α) :=
      (div_le_div_of_nonneg_right (hlam i) hτ.le).trans_eq (by ring)
    calc spectralFilter (lam i) τ
        ≤ (lam i / τ) ^ 2 := spectralFilter_le_sq_div (hlam0 i) hτ
      _ ≤ ((C / τ) * ((i : ℕ) + 1 : ℝ) ^ (-2 * α)) ^ 2 :=
          pow_le_pow_left₀ (div_nonneg (hlam0 i) hτ.le) hdiv 2
      _ = (C / τ) ^ 2 * (((i : ℕ) + 1 : ℝ) ^ (-2 * α)) ^ 2 := mul_pow _ _ 2
      _ = (C / τ) ^ 2 * ((i : ℕ) + 1 : ℝ) ^ (-4 * α) := by
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          congr 1; push_cast; ring
  have htail_sum : ∑ i ∈ S_tail, ((i : ℕ) + 1 : ℝ) ^ (-4 * α) ≤
      K ^ (1 - 4 * α) / (4 * α - 1) := by
    by_cases hMn : M + 1 < n
    · have himg : S_tail.image Fin.val = Finset.Ico (M + 1) n := by
        ext j
        rw [hS_tail]
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          not_le, Finset.mem_Ico]
        exact ⟨fun ⟨i, hi, hij⟩ ↦ ⟨hij ▸ hi, hij ▸ i.2⟩,
          fun ⟨hj1, hj2⟩ ↦ ⟨⟨j, hj2⟩, hj1, rfl⟩⟩
      have hsum_eq : ∑ i ∈ S_tail, ((i : ℕ) + 1 : ℝ) ^ (-4 * α) =
          ∑ j ∈ Finset.Ico (M + 1) n, ((j : ℝ) + 1) ^ (-4 * α) := by
        rw [← himg]
        exact (Finset.sum_image (f := fun j : ℕ ↦ ((j : ℝ) + 1) ^ (-4 * α))
          fun _ _ _ _ h ↦ Fin.ext h).symm
      have hM_rpow : ((M : ℝ) + 1) ^ (1 - 4 * α) ≤ K ^ (1 - 4 * α) :=
        Real.rpow_le_rpow_of_nonpos hK_pos hK_lt.le (sub_nonpos.mpr hp.le)
      rw [show (-4 : ℝ) * α = -(4 * α) by ring] at hsum_eq ⊢
      calc ∑ i ∈ S_tail, ((i : ℕ) + 1 : ℝ) ^ (-(4 * α))
          = ∑ j ∈ Finset.Ico (M + 1) n, ((j : ℝ) + 1) ^ (-(4 * α)) := hsum_eq
        _ ≤ ((M : ℝ) + 1) ^ (1 - 4 * α) / (4 * α - 1) := sum_Ico_rpow_neg_le hp hMn
        _ ≤ K ^ (1 - 4 * α) / (4 * α - 1) :=
            div_le_div_of_nonneg_right hM_rpow hp0.le
    · have hempty : S_tail = ∅ := by
        rw [hS_tail, Finset.eq_empty_iff_forall_notMem]
        intro i hi
        have hi_gt : M < (i : ℕ) := not_le.mp (Finset.mem_filter.mp hi).2
        have : i.1 < n := i.2
        omega
      rw [hempty, Finset.sum_empty]
      exact div_nonneg (Real.rpow_nonneg hK_pos.le _) hp0.le
  have htail : ∑ i ∈ S_tail, spectralFilter (lam i) τ ≤ K / (4 * α - 1) := by
    calc ∑ i ∈ S_tail, spectralFilter (lam i) τ
        ≤ ∑ i ∈ S_tail, (C / τ) ^ 2 * ((i : ℕ) + 1 : ℝ) ^ (-4 * α) :=
          Finset.sum_le_sum fun i _ ↦ htail_term i
      _ = (C / τ) ^ 2 * ∑ i ∈ S_tail, ((i : ℕ) + 1 : ℝ) ^ (-4 * α) :=
          (Finset.mul_sum ..).symm
      _ ≤ K ^ (4 * α) * (K ^ (1 - 4 * α) / (4 * α - 1)) := by
          rw [hK_pow]
          exact mul_le_mul_of_nonneg_left htail_sum (Real.rpow_nonneg hK_pos.le _)
      _ = (K ^ (4 * α) * K ^ (1 - 4 * α)) / (4 * α - 1) := by ring
      _ = K / (4 * α - 1) := by
          rw [← Real.rpow_add hK_pos, show 4 * α + (1 - 4 * α) = (1 : ℝ) by ring, Real.rpow_one]
  rw [hsplit]
  calc (∑ i ∈ S_head, spectralFilter (lam i) τ) + ∑ i ∈ S_tail, spectralFilter (lam i) τ
      ≤ (K + 1) + K / (4 * α - 1) := add_le_add hhead htail
    _ = 1 + (4 * α / (4 * α - 1)) * K := by
        field_simp [hp0.ne']; ring

/-- Sobolev KRR variance-trace rate (`supp2.tex:229-231`): for $\alpha > 1/2$, $C > 0$,
$c_\tau > 0$, and $\tau_n = c_\tau n^{-2\alpha/(2\alpha+1)}$,
$\frac{1}{n}\sum_{i=0}^{n-1} h(\lambda_i; \tau_n) \le C' n^{-2\alpha/(2\alpha+1)}$ with explicit
constant $C' = 1 + \frac{4\alpha}{4\alpha - 1}(C / c_\tau)^{1/(2\alpha)}$. -/
theorem sobolev_variance_rate {n : ℕ} (hn : 1 ≤ n) {α C c_τ τ : ℝ} (hα : 1 / 2 < α)
    (hC : 0 < C) (hc : 0 < c_τ) (hτ : τ = c_τ * (n : ℝ) ^ (-2 * α / (2 * α + 1)))
    {lam : Fin n → ℝ} (hlam0 : ∀ i : Fin n, 0 ≤ lam i)
    (hlam : ∀ i : Fin n, lam i ≤ C * ((i : ℕ) + 1 : ℝ) ^ (-2 * α)) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, spectralFilter (lam i) τ ≤
      (1 + (4 * α / (4 * α - 1)) * (C / c_τ) ^ (1 / (2 * α))) *
        (n : ℝ) ^ (-2 * α / (2 * α + 1)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2α : 2 * α ≠ 0 := by linarith
  have h2α1 : 2 * α + 1 ≠ 0 := by linarith
  have hτ_pos : 0 < τ := hτ ▸ mul_pos hc (Real.rpow_pos_of_pos hn_pos _)
  have hsum := sum_spectralFilter_sobolev_le hα hC hτ_pos hlam0 hlam
  have hK_eq : (C / τ) ^ (1 / (2 * α)) =
      (C / c_τ) ^ (1 / (2 * α)) * (n : ℝ) ^ (1 / (2 * α + 1)) := by
    have hdiv : C / τ = (C / c_τ) * (n : ℝ) ^ (2 * α / (2 * α + 1)) := by
      rw [hτ, div_mul_eq_div_div, div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]
      congr 2; ring
    rw [hdiv, Real.mul_rpow (div_pos hC hc).le (Real.rpow_nonneg hn_pos.le _),
      ← Real.rpow_mul hn_pos.le]
    congr 2; field_simp [h2α, h2α1]
  have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ (1 / (2 * α + 1)) :=
    Real.one_le_rpow hn_ge1 (by positivity)
  have hbound : ∑ i : Fin n, spectralFilter (lam i) τ ≤
      (1 + (4 * α / (4 * α - 1)) * (C / c_τ) ^ (1 / (2 * α))) *
        (n : ℝ) ^ (1 / (2 * α + 1)) := by
    rw [hK_eq] at hsum
    linarith [hsum, h1_le]
  calc (n : ℝ)⁻¹ * ∑ i : Fin n, spectralFilter (lam i) τ
      ≤ (n : ℝ)⁻¹ * ((1 + (4 * α / (4 * α - 1)) * (C / c_τ) ^ (1 / (2 * α))) *
          (n : ℝ) ^ (1 / (2 * α + 1))) :=
        mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hn_pos.le)
    _ = (1 + (4 * α / (4 * α - 1)) * (C / c_τ) ^ (1 / (2 * α))) *
          ((n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (1 / (2 * α + 1))) := by
        rw [Real.rpow_neg_one]; ring
    _ = (1 + (4 * α / (4 * α - 1)) * (C / c_τ) ^ (1 / (2 * α))) *
          (n : ℝ) ^ (-2 * α / (2 * α + 1)) := by
        rw [← Real.rpow_add hn_pos]
        congr 2; field_simp [h2α1]; ring

/-- Asymptotic vanishing of the Sobolev KRR variance term (`supp2.tex:229-231`). -/
theorem sobolev_variance_tendsto_zero {N : ℕ → ℕ} [∀ m, NeZero (N m)] (hN : Tendsto N atTop atTop)
    {α C c_τ : ℝ} (hα : 1 / 2 < α) (hC : 0 < C) (hc : 0 < c_τ) (σ : ℝ)
    {τ : ℕ → ℝ} (hτ : ∀ m, τ m = c_τ * (N m : ℝ) ^ (-2 * α / (2 * α + 1)))
    {lam : ∀ m, Fin (N m) → ℝ} (hlam0 : ∀ m i, 0 ≤ lam m i)
    (hlam : ∀ m (i : Fin (N m)), lam m i ≤ C * ((i : ℕ) + 1 : ℝ) ^ (-2 * α)) :
    Tendsto (fun m ↦ (σ ^ 2 / (N m : ℝ)) * ∑ i : Fin (N m), spectralFilter (lam m i) (τ m))
      atTop (𝓝 0) := by
  let C' : ℝ := 1 + (4 * α / (4 * α - 1)) * (C / c_τ) ^ (1 / (2 * α))
  have hexp_pos : 0 < 2 * α / (2 * α + 1) := by positivity
  have hpow_lim : Tendsto (fun m ↦ (N m : ℝ) ^ (-2 * α / (2 * α + 1))) atTop (𝓝 0) := by
    rw [show -2 * α / (2 * α + 1) = -(2 * α / (2 * α + 1)) by ring]
    exact (tendsto_rpow_neg_atTop hexp_pos).comp (tendsto_natCast_atTop_atTop.comp hN)
  have hupper_lim : Tendsto
      (fun m ↦ (σ ^ 2 * C') * (N m : ℝ) ^ (-2 * α / (2 * α + 1))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hpow_lim.const_mul (σ ^ 2 * C')
  have hnn : ∀ᶠ m in atTop,
      0 ≤ (σ ^ 2 / (N m : ℝ)) * ∑ i : Fin (N m), spectralFilter (lam m i) (τ m) :=
    Eventually.of_forall fun m ↦ mul_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ spectralFilter_nonneg _ _)
  have hle : ∀ᶠ m in atTop,
      (σ ^ 2 / (N m : ℝ)) * ∑ i : Fin (N m), spectralFilter (lam m i) (τ m) ≤
        (σ ^ 2 * C') * (N m : ℝ) ^ (-2 * α / (2 * α + 1)) :=
    Eventually.of_forall fun m ↦ by
      have hrate := sobolev_variance_rate (NeZero.pos (N m)) hα hC hc (hτ m) (hlam0 m) (hlam m)
      calc (σ ^ 2 / (N m : ℝ)) * ∑ i : Fin (N m), spectralFilter (lam m i) (τ m)
          = σ ^ 2 * ((N m : ℝ)⁻¹ * ∑ i : Fin (N m), spectralFilter (lam m i) (τ m)) := by ring
        _ ≤ σ ^ 2 * (C' * (N m : ℝ) ^ (-2 * α / (2 * α + 1))) :=
            mul_le_mul_of_nonneg_left hrate (sq_nonneg σ)
        _ = (σ ^ 2 * C') * (N m : ℝ) ^ (-2 * α / (2 * α + 1)) := by ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim hnn hle

/-- Asymptotic one-step KRR MSE consistency on Sobolev-$\alpha$ kernels (`supp2.tex:227-237`),
combining `sobolev_xi_tendsto_zero`, `sobolev_bias_tendsto_zero`, `sobolev_variance_tendsto_zero`,
and `asymptotic_oneStep_mse_tendsto_zero`. -/
theorem sobolev_oneStep_mse_tendsto_zero (N : ℕ → ℕ) [∀ m, NeZero (N m)]
    (hN : Tendsto N atTop atTop)
    (K : ∀ m, Matrix (Fin (N m)) (Fin (N m)) ℝ) (hK : ∀ m, (K m).PosSemidef)
    {α C c_τ R B σ : ℝ} (hα : 1 / 2 < α) (hC : 0 < C) (hc : 0 < c_τ)
    (hlam : ∀ m (i : Fin (N m)), sortedEigenvalues (hK m) i ≤ C * ((i : ℕ) + 1 : ℝ) ^ (-2 * α))
    (τ : ℕ → ℝ) (hτ : ∀ m, τ m = c_τ * (N m : ℝ) ^ (-2 * α / (2 * α + 1)))
    (fstar gstar : ∀ m, Fin (N m) → ℝ)
    (hf_zero : ∀ m i, sortedEigenvalues (hK m) i = 0 →
      ((eigenbasisMatrix (hK m))ᵀ *ᵥ fstar m) i = 0)
    (hf_norm : ∀ m, (N m : ℝ)⁻¹ * ∑ i : Fin (N m),
      (if sortedEigenvalues (hK m) i = 0 then 0
        else ((eigenbasisMatrix (hK m))ᵀ *ᵥ fstar m) i ^ 2 / sortedEigenvalues (hK m) i) ≤ R ^ 2)
    (hg : ∀ m i, |gstar m i| ≤ B)
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)] {μ : ∀ m, Measure (Ω m)}
    [∀ m, IsProbabilityMeasure (μ m)] (ε : ∀ m, Ω m → Fin (N m) → ℝ)
    (hmem : ∀ m i, MemLp (fun ω ↦ ε m ω i) 2 (μ m))
    (hmean : ∀ m i, ∫ ω, ε m ω i ∂(μ m) = 0)
    (hcov : ∀ m i j, ∫ ω, ε m ω i * ε m ω j ∂(μ m) = if i = j then σ ^ 2 else 0)
    (r : ∀ m, Fin (N m)) (hr : ∃ c_r > 0, ∀ᶠ m in atTop, c_r * (N m : ℝ) ≤ ((r m : ℕ) + 1 : ℝ))
    (hβ : ∃ β₀ > 0, ∀ᶠ m in atTop, gstar m = 0 ∨
      ∃ β : ℝ, β₀ ≤ β ∧ HasSpectralTailBound (sortedEigenvalues (hK m))
        ((eigenbasisMatrix (hK m))ᵀ *ᵥ gstar m) (r m) B β) :
    Tendsto (fun m ↦ ∫ ω, (N m : ℝ)⁻¹ * ∑ i : Fin (N m),
        (fstar m i - fhatVec (K m) (τ m) (fstar m + gstar m + ε m ω) i) ^ 2 ∂(μ m))
      atTop (𝓝 0) := by
  have hα_pos : 0 < α := by linarith
  have hτ_pos : ∀ m, 0 < τ m := fun m ↦ hτ m ▸ sobolevRegParam_pos hc α (NeZero.pos (N m))
  have hτ_lim : Tendsto τ atTop (𝓝 0) := by
    have hexp_pos : 0 < 2 * α / (2 * α + 1) := by positivity
    have hpow : Tendsto (fun m ↦ (N m : ℝ) ^ (-2 * α / (2 * α + 1))) atTop (𝓝 0) := by
      rw [show -2 * α / (2 * α + 1) = -(2 * α / (2 * α + 1)) by ring]
      exact (tendsto_rpow_neg_atTop hexp_pos).comp (tendsto_natCast_atTop_atTop.comp hN)
    simpa only [funext hτ, mul_zero] using hpow.const_mul c_τ
  refine asymptotic_oneStep_mse_tendsto_zero N K hK τ hτ_pos fstar gstar B hg ε σ
    hmem hmean hcov r ?_ ?_ ?_ hβ
  · exact sobolev_bias_tendsto_zero (fun m ↦ (hτ_pos m).le) hτ_lim
      (fun m ↦ sortedEigenvalues_nonneg (hK m)) hf_zero hf_norm
  · exact sobolev_variance_tendsto_zero hN hα hC hc σ hτ
      (fun m ↦ sortedEigenvalues_nonneg (hK m)) hlam
  · exact sobolev_xi_tendsto_zero hN hα_pos hC.le hc hτ
      (fun m ↦ sortedEigenvalues_nonneg (hK m)) hlam r hr

end SobolevKernelRates

section NonVacuityWitnesses

/-- Concrete intended-domain witness for `sinSignal_clusterRecovery`: on $n = 300$ equispaced
points in $[0, 1]$, $M = 2$ centered classes, and frequency $\beta = 1$ (`sinSignal 1 ≠ 0`),
all hypotheses are jointly satisfied and every global recovery solution recovers `zstar` up to
label permutation. -/
theorem exists_sinSignal_clusterRecovery_witness :
    ∃ (zstar : Fin 300 → Fin 2) (y : Fin 300 → ℝ),
      Function.Surjective zstar ∧
      ‖sinSignal 1‖ > 0 ∧
      ((3 * Real.sqrt 2 / 2) * Real.pi * (1 : ℝ) * (2 : ℝ)) ^ 2 < (300 : ℝ) ∧
      (∃ (fhat : Set.Icc (0 : ℝ) 1 → ℝ) (μhat : Fin 2 → ℝ) (zhat : Fin 300 → Fin 2),
        @IsRecoverySolution (Set.Icc (0 : ℝ) 1) ℝ (kernelPseudoMetric H1ZeroSpace) _ 300 2
          (equispacedGrid 300) y (fun t ↦ ((3 * Real.sqrt 2 / 4) * Real.pi * (1 : ℝ)) * t)
          fhat μhat zhat) ∧
      ∀ (fhat : Set.Icc (0 : ℝ) 1 → ℝ) (μhat : Fin 2 → ℝ) (zhat : Fin 300 → Fin 2),
        @IsRecoverySolution (Set.Icc (0 : ℝ) 1) ℝ (kernelPseudoMetric H1ZeroSpace) _ 300 2
          (equispacedGrid 300) y (fun t ↦ ((3 * Real.sqrt 2 / 4) * Real.pi * (1 : ℝ)) * t)
          fhat μhat zhat →
        ZeroMisclassificationUpToPerm zhat zstar := by
  let zstar : Fin 300 → Fin 2 := fun i ↦ ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩
  let y : Fin 300 → ℝ := fun i ↦
    sinSignal 1 (equispacedGrid 300 i) + centeredClassLevels 2 (zstar i)
  have hz : Function.Surjective zstar := fun k ↦ by
    fin_cases k
    · exact ⟨⟨0, by decide⟩, rfl⟩
    · exact ⟨⟨1, by decide⟩, rfl⟩
  have hnorm_pos : ‖sinSignal 1‖ > 0 := by
    rw [norm_sinSignal]
    have := Real.pi_pos
    positivity
  have hn_bound : ((3 * Real.sqrt 2 / 2) * Real.pi * (1 : ℝ) * (2 : ℝ)) ^ 2 < (300 : ℝ) := by
    have hpi_sq : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
    calc ((3 * Real.sqrt 2 / 2) * Real.pi * (1 : ℝ) * (2 : ℝ)) ^ 2
        = 9 * Real.sqrt 2 ^ 2 * Real.pi ^ 2 := by ring
      _ = 18 * Real.pi ^ 2 := by rw [Real.sq_sqrt zero_le_two]; ring
      _ < 300 := by linarith
  have hmod_mem : (sinSignal 1 : Set.Icc (0 : ℝ) 1 → ℝ) ∈
      @ModulusClass (Set.Icc (0 : ℝ) 1) ℝ (kernelPseudoMetric H1ZeroSpace) _
        (fun t ↦ ((3 * Real.sqrt 2 / 4) * Real.pi * (1 : ℝ)) * t) := by
    simpa only [Nat.cast_one] using (sinSignal_omega_bound (by decide : 2 ≤ 300) 1).1
  have hsol_star : @IsRecoverySolution (Set.Icc (0 : ℝ) 1) ℝ (kernelPseudoMetric H1ZeroSpace) _
      300 2 (equispacedGrid 300) y (fun t ↦ ((3 * Real.sqrt 2 / 4) * Real.pi * (1 : ℝ)) * t)
      (sinSignal 1) (centeredClassLevels 2) zstar := by
    rw [@isRecoverySolution_iff (Set.Icc (0 : ℝ) 1) ℝ (kernelPseudoMetric H1ZeroSpace) _]
    refine ⟨hmod_mem, fun f μ z _ ↦ ?_⟩
    rw [recoveryObj_eq_zero_of_model (equispacedGrid 300) y (sinSignal 1)
      (centeredClassLevels 2) zstar (fun _ ↦ rfl)]
    exact recoveryObj_nonneg _ _ _ _ _
  refine ⟨zstar, y, hz, hnorm_pos, hn_bound, ⟨sinSignal 1, centeredClassLevels 2, zstar, hsol_star⟩,
    fun fhat μhat zhat hsol ↦ ?_⟩
  have hn_cast :
      ((3 * Real.sqrt 2 / 2) * Real.pi * ((1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ)) ^ 2 < ((300 : ℕ) : ℝ) := by
    simpa only [Nat.cast_one, Nat.cast_ofNat] using hn_bound
  have hω_eq : (fun t : ℝ ↦ ((3 * Real.sqrt 2 / 4) * Real.pi * (1 : ℝ)) * t) =
      (fun t : ℝ ↦ ((3 * Real.sqrt 2 / 4) * Real.pi * ((1 : ℕ) : ℝ)) * t) := by
    ext t; simp
  rw [hω_eq] at hsol
  exact sinSignal_clusterRecovery (by decide : 2 ≤ 2) 1 hz (fun _ ↦ rfl) hn_cast hsol

/-- Concrete intended-domain witness for `sobolev_oneStep_mse_tendsto_zero`: on $N_m = m + 1$ with
Sobolev-1 eigenvalues $\lambda_{m, i} = (i + 1)^{-2}$ (`\alpha = 1`), $\tau_m = (m + 1)^{-2/3}$,
$r_m = m$, and nonzero unit-amplitude signals `fstar m ≠ 0`, `gstar m ≠ 0` (`R = 1`, `B = 1`), the
one-step KRR MSE converges to $0$. -/
theorem exists_sobolev_oneStep_mse_witness :
    let N : ℕ → ℕ := fun m ↦ m + 1
    let K : ∀ m, Matrix (Fin (N m)) (Fin (N m)) ℝ := fun m ↦
      Matrix.diagonal fun i : Fin (N m) ↦ ((i : ℕ) + 1 : ℝ) ^ (-2 : ℝ)
    let τ : ℕ → ℝ := fun m ↦ (N m : ℝ) ^ (-2 * (1 : ℝ) / (2 * 1 + 1))
    let e₀ : ∀ m, Fin (N m) → ℝ := fun m i ↦ if i = ⟨0, Nat.succ_pos m⟩ then 1 else 0
    ∃ (hK : ∀ m, (K m).PosSemidef),
      (∀ m, e₀ m ≠ 0) ∧
      (∀ m (i : Fin (N m)), sortedEigenvalues (hK m) i ≤ 1 * ((i : ℕ) + 1 : ℝ) ^ (-2 * (1 : ℝ))) ∧
      Tendsto (fun m ↦ (N m : ℝ)⁻¹ * ∑ i : Fin (N m),
          (e₀ m i - fhatVec (K m) (τ m) (e₀ m + e₀ m) i) ^ 2)
        atTop (𝓝 0) := by
  intro N K τ e₀
  have hK : ∀ m, (K m).PosSemidef := fun m ↦
    Matrix.PosSemidef.diagonal fun i ↦ Real.rpow_nonneg (by positivity) _
  have hd_strict : ∀ m, StrictAnti fun j : Fin (N m) ↦ ((j : ℕ) + 1 : ℝ) ^ (-2 : ℝ) :=
    fun m a b hab ↦ by
      dsimp only
      have hlt : ((a : ℕ) + 1 : ℝ) < ((b : ℕ) + 1 : ℝ) := by exact_mod_cast Nat.succ_lt_succ hab
      have hpos : (0 : ℝ) < (a : ℕ) + 1 := by positivity
      rw [Real.rpow_neg hpos.le, Real.rpow_neg (hpos.trans hlt).le,
        inv_lt_inv₀ (by positivity) (by positivity)]
      exact Real.rpow_lt_rpow hpos.le hlt (by norm_num)
  have hsort : ∀ m, sortedEigenvalues (hK m) =
      fun j : Fin (N m) ↦ ((j : ℕ) + 1 : ℝ) ^ (-2 : ℝ) := fun m ↦ by
    let d : Fin (N m) → ℝ := fun j ↦ ((j : ℕ) + 1 : ℝ) ^ (-2 : ℝ)
    have hs := (hK m).isHermitian.sort_roots_charpoly_eq_eigenvalues₀
    have hroots : (K m).charpoly.roots = Finset.univ.val.map d := by
      dsimp only [K]
      rw [Matrix.charpoly_diagonal, Polynomial.roots_prod]
      · simp [Polynomial.roots_X_sub_C, d]
      · exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ Polynomial.X_sub_C_ne_zero (d j)
    have hmap : (K m).charpoly.roots.map RCLike.re = ↑(List.ofFn d) := by
      rw [hroots, Multiset.map_map, Fin.univ_val_map]; rfl
    rw [hmap, Multiset.coe_sort, List.mergeSort_of_pairwise
      (List.pairwise_ofFn.mpr fun a b hab ↦
        by simpa only [ge_iff_le, decide_eq_true_eq] using (hd_strict m hab).le)] at hs
    ext j
    rw [sortedEigenvalues_apply]
    have hget := congrArg (fun l : List ℝ ↦ l[j.1]?) hs
    rw [List.getElem?_ofFn, List.getElem?_ofFn, dite_eq_left j.2,
      dite_eq_left ((Fintype.card_fin (N m)).symm ▸ j.2 : j.1 < Fintype.card (Fin (N m)))] at hget
    exact (Option.some.inj hget).symm
  have hlam : ∀ m (i : Fin (N m)),
      sortedEigenvalues (hK m) i ≤ 1 * ((i : ℕ) + 1 : ℝ) ^ (-2 * (1 : ℝ)) := fun m i ↦ by
    rw [hsort m]; norm_num
  have heigen_sq : ∀ m (i : Fin (N m)),
      ((eigenbasisMatrix (hK m))ᵀ *ᵥ e₀ m) i ^ 2 = if i = ⟨0, Nat.succ_pos m⟩ then 1 else 0 :=
    fun m i ↦ by
      let d : Fin (N m) → ℝ := fun j ↦ ((j : ℕ) + 1 : ℝ) ^ (-2 : ℝ)
      let V := eigenbasisMatrix (hK m)
      have hVtV : Vᵀ * V = 1 := eigenbasisMatrix_transpose_mul (hK m)
      have hspec : K m = V * Matrix.diagonal d * Vᵀ := by
        have h0 := spectral_decomp_sorted (hK m)
        rw [hsort m] at h0
        exact h0
      have hKV : K m * V = V * Matrix.diagonal d := by
        calc K m * V = V * Matrix.diagonal d * (Vᵀ * V) := by
              rw [hspec]; simp only [Matrix.mul_assoc]
          _ = V * Matrix.diagonal d := by rw [hVtV, Matrix.mul_one]
      have hV_off : ∀ a b : Fin (N m), a ≠ b → V a b = 0 := fun a b hab ↦ by
        have hent := congrFun (congrFun hKV a) b
        simp only [K, Matrix.diagonal_mul, Matrix.mul_diagonal] at hent
        exact (mul_eq_zero.mp (by linarith : (d a - d b) * V a b = 0)).resolve_left
          (sub_ne_zero.mpr ((hd_strict m).injective.ne hab))
      let i₀ : Fin (N m) := ⟨0, Nat.succ_pos m⟩
      have hcoord : (Vᵀ *ᵥ e₀ m) i = V i₀ i := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, e₀, i₀, mul_ite, mul_one,
          mul_zero]
        rw [Finset.sum_ite_eq' Finset.univ i₀ (fun a ↦ V a i), ite_eq_left (Finset.mem_univ i₀)]
      by_cases hi : i = i₀
      · have hjj := congrFun (congrFun hVtV i) i
        rw [Matrix.mul_apply, Matrix.one_apply_eq] at hjj
        have hsum : (∑ a : Fin (N m), Vᵀ i a * V a i) = V i i * V i i := by
          rw [Finset.sum_eq_single i
            (fun a _ hai ↦ by simp [Matrix.transpose_apply, hV_off a i hai]) (by simp)]
          simp [Matrix.transpose_apply]
        rw [ite_eq_left hi, hcoord, ← hi]
        linarith [hjj, hsum, show V i i ^ 2 = V i i * V i i from sq _]
      · rw [ite_eq_right hi, hcoord, hV_off i₀ i (Ne.symm hi), sq, mul_zero]
  have hN : Tendsto N atTop atTop :=
    Filter.tendsto_add_atTop_iff_nat 1 |>.mpr tendsto_id
  let μ_dirac : ∀ _ : ℕ, Measure Unit := fun _ ↦ Measure.dirac ()
  have : ∀ m, IsProbabilityMeasure (μ_dirac m) := fun _ ↦ Measure.dirac.isProbabilityMeasure
  have hmse := sobolev_oneStep_mse_tendsto_zero N hN K hK (α := 1) (C := 1) (c_τ := 1)
    (R := 1) (B := 1) (σ := 0) (by norm_num) zero_lt_one zero_lt_one hlam τ
    (fun m ↦ by simp [τ]) e₀ e₀
    (fun m i h0 ↦ by
      rw [hsort m] at h0
      exact absurd h0 (Real.rpow_pos_of_pos (by positivity) _).ne')
    (fun m ↦ by
      have hn1 : (1 : ℝ) ≤ (N m : ℝ) := by dsimp only [N]; push_cast; linarith
      have hsum : ∑ i : Fin (N m),
          (if sortedEigenvalues (hK m) i = 0 then 0
            else ((eigenbasisMatrix (hK m))ᵀ *ᵥ e₀ m) i ^ 2 / sortedEigenvalues (hK m) i) = 1 := by
        have hterm : ∀ i : Fin (N m),
            (if sortedEigenvalues (hK m) i = 0 then 0
              else ((eigenbasisMatrix (hK m))ᵀ *ᵥ e₀ m) i ^ 2 / sortedEigenvalues (hK m) i) =
            if i = ⟨0, Nat.succ_pos m⟩ then 1 else 0 := fun i ↦ by
          rw [hsort m, ite_eq_right (Real.rpow_pos_of_pos (by positivity) _).ne', heigen_sq m i]
          split_ifs with hi
          · subst hi; simp
          · simp
        simp_rw [hterm, Finset.sum_ite_eq' Finset.univ (⟨0, Nat.succ_pos m⟩ : Fin (N m))
          (fun _ ↦ (1 : ℝ)), ite_eq_left (Finset.mem_univ _)]
      rw [hsum, mul_one, one_pow]
      exact inv_le_one_of_one_le₀ hn1)
    (fun m i ↦ by dsimp only [e₀]; split_ifs <;> norm_num)
    (μ := μ_dirac) (fun _ _ ↦ 0) (fun _ _ ↦ MemLp.zero) (fun _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp) (fun m ↦ ⟨m, Nat.lt_succ_self m⟩)
    ⟨1, zero_lt_one, Eventually.of_forall fun m ↦ by dsimp only [N]; push_cast; linarith⟩
    ⟨1 / 2, by norm_num, Eventually.of_forall fun m ↦ Or.inr ⟨1 / 2, le_rfl,
      (hasSpectralTailBound_iff ..).mpr fun t ht ↦ by
        rw [spectralSurvival_def]
        simp_rw [heigen_sq m, hsort m]
        have hsum_ite : (∑ i : Fin (N m),
            if t < ((i : ℕ) + 1 : ℝ) ^ (-2 : ℝ) then
              (if i = ⟨0, Nat.succ_pos m⟩ then (1 : ℝ) else 0)
            else 0) = if t < 1 then 1 else 0 := by
          have hterm : ∀ i : Fin (N m),
              (if t < ((i : ℕ) + 1 : ℝ) ^ (-2 : ℝ) then
                (if i = ⟨0, Nat.succ_pos m⟩ then (1 : ℝ) else 0)
              else 0) = if i = ⟨0, Nat.succ_pos m⟩ then (if t < 1 then 1 else 0) else 0 :=
            fun i ↦ by
              by_cases hi : i = ⟨0, Nat.succ_pos m⟩
              · rw [ite_eq_left hi, ite_eq_left hi, hi]
                norm_num
              · rw [ite_eq_right hi, ite_eq_right hi, ite_self]
          simp_rw [hterm, Finset.sum_ite_eq' Finset.univ (⟨0, Nat.succ_pos m⟩ : Fin (N m))
            (fun _ ↦ if t < (1 : ℝ) then (1 : ℝ) else 0), ite_eq_left (Finset.mem_univ _)]
        rw [hsum_ite]
        have hn_pos : (0 : ℝ) < (N m : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
        have hr_val : (((⟨m, Nat.lt_succ_self m⟩ : Fin (N m)) : ℕ) + 1 : ℝ) = (N m : ℝ) := by
          dsimp only [N]; push_cast; ring
        rw [hr_val]
        split_ifs with ht1
        · rw [mul_one, one_pow, one_mul,
            Real.div_rpow (Real.rpow_nonneg hn_pos.le _) ht.le,
            ← Real.rpow_mul hn_pos.le,
            show (-2 : ℝ) * (1 / 2 : ℝ) = (-1 : ℝ) by ring, Real.rpow_neg_one,
            le_div_iff₀ (Real.rpow_pos_of_pos ht _)]
          have ht_le1 : t ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one ht.le ht1.le (by norm_num)
          exact mul_le_of_le_one_right (inv_nonneg.mpr hn_pos.le) ht_le1
        · rw [mul_zero]
          positivity⟩⟩
  refine ⟨hK, fun m h0 ↦ by have := congrFun h0 ⟨0, Nat.succ_pos m⟩; simp [e₀] at this, hlam, ?_⟩
  simpa [μ_dirac] using hmse

end NonVacuityWitnesses

end Papers.arxiv_2311_05756

end
