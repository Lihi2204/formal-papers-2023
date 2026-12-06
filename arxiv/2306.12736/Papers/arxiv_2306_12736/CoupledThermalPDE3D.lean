module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandra Bünger, Roland Herzog, Andreas
   Naumann, and Martin Stoll, "Uncertainty Propagation of Initial Conditions in Thermal Models",
   arXiv:2306.12736 (v1), https://arxiv.org/abs/2306.12736. Original paper copyright (c) 2023
   Alexandra Bünger, Roland Herzog, Andreas Naumann, and Martin Stoll, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.LipschitzGaussGreen.Identity
public import Papers.arxiv_2306_12736.CoupledThermalModel

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import PaperLib.Geometry.MeasureTheory.EssentialBoundary

/-!
# Three-Dimensional Coupled Thermal PDEs on Bounded Lipschitz Domains

This module complements `Papers.arxiv_2306_12736.CoupledThermalModel` by formalizing the
general-$d$ and three-dimensional strong-to-weak coupled heat PDE derivation on spatial domains
$\Omega^{(i)} \subset \mathbb{R}^3$, matching `main.tex` (`arXiv:2306.12736v1`, Section 2,
eqs. `(2.1)`–`(2.3)`):

1. On bounded Lipschitz domains $\Omega^{(i)} \subset \mathbb{R}^d$ (`d = 3` in the paper) via
   `MeasureTheory.IsBoundedLipschitzDomain.integral_inner_gradient_add_mul_trace_eq_frontier`,
   Green integration by parts transforms
   $\rho^{(i)} C_p^{(i)} \partial_t T^{(i)} - \mathrm{div}(\lambda^{(i)} \nabla T^{(i)}) = 0$
   with boundary partition $\partial \Omega^{(i)} = \Gamma_{\mathrm{env}}^{(i)} \sqcup
   \Gamma_{\mathrm{src}}^{(i)} \sqcup \bigsqcup_j \Gamma_{\mathrm{c}}^{(i, j)}$, symmetric
   interface heat exchange $q_{\mathrm{c}} = \alpha^{(i, j)}(T^{(j)} - T^{(i)})$, outward
   environmental Robin cooling $n \cdot \lambda^{(i)} \nabla T^{(i)} = -q_{\mathrm{env}} =
   -\alpha_{\mathrm{env}}^{(i)} (T^{(i)} - T_{\mathrm{env}})$, and external heat inflow
   $Q_{\mathrm{src}}(t, y)$ into the 3D coupled variational weak identity.
2. Provides an unconditional 3D non-vacuity witness `witness_coupled_heat_strong_to_weak_3d` on
   disjoint Euclidean balls in $\mathbb{R}^3$, together with a boundary-sign witness
   `unamended_robinEnv_neg_on_const` illustrating that omitting the outward-cooling minus sign in
   `main.tex` eq. `(2.1c)` yields a strictly negative diagonal quadratic value on nonzero constants.

## Main declarations

* `Papers.arxiv_2306_12736.weak_heat_component_lip`,
  `Papers.arxiv_2306_12736.weak_heat_component_3d`: single-component strong-to-weak Green identity
  on bounded Lipschitz domains in $\mathbb{R}^d$ and $\mathbb{R}^3$.
* `Papers.arxiv_2306_12736.coupledHeatBilinear3D`,
  `Papers.arxiv_2306_12736.coupledHeatForcing3D`,
  `Papers.arxiv_2306_12736.nonneg_coupledHeatBilinear3D_self`,
  `Papers.arxiv_2306_12736.coupled_heat_strong_to_weak_3d`: 3D coupled bilinear form, boundary
  forcing functional, nonnegativity, and multi-component strong-to-weak derivation.
* `Papers.arxiv_2306_12736.witness_coupled_heat_strong_to_weak_3d`,
  `Papers.arxiv_2306_12736.unamended_robinEnv_neg_on_const`: 3D non-vacuity witness and
  Section 2 Robin boundary-sign witness.
-/

public section

open Matrix MeasureTheory Filter Topology Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2306_12736

section StrongToWeak3D

private lemma contDiffOn_gradient_of_contDiffOn_two {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiffOn ℝ 2 g U) :
    ContDiffOn ℝ 1 (∇ g) U := by
  have hfd : ContDiffOn ℝ 1 (fderivWithin ℝ g U) U := hg.fderivWithin hU.uniqueDiffOn (by norm_num)
  have hdual : ContDiffOn ℝ 1
      (fun x ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
        (fderivWithin ℝ g U x)) U :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.contDiff.comp_contDiffOn hfd
  refine hdual.congr fun x hx ↦ ?_
  rw [gradient, fderivWithin_of_isOpen hU hx]

private lemma isBoundedLipschitzDomain_isFiniteMeasure_frontier {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω) :
    IsFiniteMeasure
      ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (frontier Ω)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  have hd : 0 < d := hΩ.dim_pos
  obtain ⟨L, hLD, hbdd⟩ :=
    TauCeti.PDE.IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  let e := TauCeti.PDE.euclideanSplitEquiv hd
  have hdim : Module.finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) - 1 = d - 1 := by
    rw [← e.toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
  have himg : frontier (e '' Ω) = e '' frontier Ω := (e.toHomeomorph.image_frontier Ω).symm
  have hlt := hLD.euclideanHausdorffMeasure_frontier_lt_top hbdd
  rw [hdim, himg, e.isometry.euclideanHausdorffMeasure_image (d := d - 1) (s := frontier Ω)] at hlt
  exact hlt

private lemma integrableOn_frontier_of_continuousOn {d : ℕ}
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω)
    (hΩU : closure Ω ⊆ U) {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContinuousOn g U) :
    IntegrableOn g (frontier Ω) μHE[d - 1] := by
  have _ : IsFiniteMeasure
      ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict (frontier Ω)) :=
    isBoundedLipschitzDomain_isFiniteMeasure_frontier hΩ
  have hKc : IsCompact (frontier Ω) :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1.isCompact_closure.of_isClosed_subset
      isClosed_frontier frontier_subset_closure
  have hg_fr : ContinuousOn g (frontier Ω) := hg.mono (frontier_subset_closure.trans hΩU)
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn hg_fr
  refine Integrable.of_bound (hg_fr.aestronglyMeasurable isClosed_frontier.measurableSet) C ?_
  filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
  exact hC x hx

/-- Single-component $d$-dimensional strong-to-weak Green identity on any bounded Lipschitz domain
$\Omega \subset \mathbb{R}^d$: if $T(t, \cdot) \in C^2(U)$ and $\lambda \in C^1(U)$ on an open
neighborhood $U \supseteq \overline{\Omega}$ solve
$\rho C_p \partial_t T(t, x) - \mathrm{div}(\lambda \nabla T(t, \cdot))(x) = 0$ in $\Omega$,
then against every test function $v \in C^1(U)$,
$\int_\Omega \rho C_p \partial_t T(t, x) v(x)\,\mathrm{d}x +
\int_\Omega \lambda(x) \langle \nabla T(t, x), \nabla v(x) \rangle\,\mathrm{d}x =
\int_{\partial\Omega} \lambda(y) \langle \nabla T(t, y), \nu_\Omega(y) \rangle v(y)\,
\mathrm{d}\mu_{HE}^{d-1}(y)$. -/
theorem weak_heat_component_lip {d : ℕ}
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω)
    (hU : IsOpen U) (hΩU : closure Ω ⊆ U)
    {ρ cp t : ℝ} {lam : EuclideanSpace ℝ (Fin d) → ℝ}
    {T : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hlam_reg : ContDiffOn ℝ 1 lam U)
    (hT_reg : ContDiffOn ℝ 2 (T t) U)
    (hv_reg : ContDiffOn ℝ 1 v U)
    (h_pde : ∀ x ∈ Ω,
      ρ * cp * deriv (fun s ↦ T s x) t -
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
          (fderiv ℝ (fun y ↦ lam y • ∇ (T t) y) x :
            EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) = 0) :
    (∫ x in Ω, ρ * cp * deriv (fun s ↦ T s x) t * v x) +
        (∫ x in Ω, lam x * ⟪∇ (T t) x, ∇ v x⟫_ℝ) =
      ∫ y in frontier Ω,
        lam y * ⟪∇ (T t) y,
          TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω y⟫_ℝ * v y
          ∂μHE[d - 1] := by
  let φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ lam x • ∇ (T t) x
  have hgradT : ContDiffOn ℝ 1 (∇ (T t)) U := contDiffOn_gradient_of_contDiffOn_two hU hT_reg
  have hφ : ContDiffOn ℝ 1 φ U := hlam_reg.smul hgradT
  have hgg := hΩ.integral_inner_gradient_add_mul_trace_eq_frontier hU hΩU hv_reg hφ
  have hvol1 :
      (∫ x in Ω, lam x * ⟪∇ (T t) x, ∇ v x⟫_ℝ) = ∫ x in Ω, ⟪∇ v x, φ x⟫_ℝ := by
    refine setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦ ?_
    dsimp only [φ]
    rw [real_inner_smul_right, real_inner_comm]
  have hvol2 :
      (∫ x in Ω, ρ * cp * deriv (fun s ↦ T s x) t * v x) =
        ∫ x in Ω, v x * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
          (fderiv ℝ φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := by
    refine setIntegral_congr_fun hΩ.isOpen.measurableSet fun x hx ↦ ?_
    have hpde := sub_eq_zero.mp (h_pde x hx)
    change ρ * cp * deriv (fun s ↦ T s x) t * v x = _
    rw [hpde, mul_comm]
  have hbd :
      (∫ y in frontier Ω,
        v y * ⟪φ y, TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω y⟫_ℝ
          ∂μHE[d - 1]) =
        ∫ y in frontier Ω,
          lam y * ⟪∇ (T t) y,
            TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω y⟫_ℝ * v y
            ∂μHE[d - 1] := by
    refine setIntegral_congr_fun isClosed_frontier.measurableSet fun y _ ↦ ?_
    dsimp only [φ]
    rw [real_inner_smul_left]
    ring
  rw [hvol1, hvol2, add_comm]
  exact hgg.trans hbd

/-- Three-dimensional specialization (`d = 3`) of `weak_heat_component_lip` on a bounded Lipschitz
domain $\Omega \subset \mathbb{R}^3$. -/
theorem weak_heat_component_3d
    {Ω U : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsBoundedLipschitzDomain Ω)
    (hU : IsOpen U) (hΩU : closure Ω ⊆ U)
    {ρ cp t : ℝ} {lam : EuclideanSpace ℝ (Fin 3) → ℝ}
    {T : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ} {v : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hlam_reg : ContDiffOn ℝ 1 lam U)
    (hT_reg : ContDiffOn ℝ 2 (T t) U)
    (hv_reg : ContDiffOn ℝ 1 v U)
    (h_pde : ∀ x ∈ Ω,
      ρ * cp * deriv (fun s ↦ T s x) t -
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3))
          (fderiv ℝ (fun y ↦ lam y • ∇ (T t) y) x :
            EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = 0) :
    (∫ x in Ω, ρ * cp * deriv (fun s ↦ T s x) t * v x) +
        (∫ x in Ω, lam x * ⟪∇ (T t) x, ∇ v x⟫_ℝ) =
      ∫ y in frontier Ω,
        lam y * ⟪∇ (T t) y,
          TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) Ω y⟫_ℝ * v y
          ∂μHE[2] :=
  weak_heat_component_lip hΩ hU hΩU hlam_reg hT_reg hv_reg h_pde

/-- Three-dimensional coupled spatial variational bilinear form on bounded Lipschitz domains
$\Omega^{(i)} \subset \mathbb{R}^3$, combining interior diffusion
$\int_{\Omega^{(i)}} \lambda^{(i)} \langle \nabla u^{(i)}, \nabla v^{(i)} \rangle\,\mathrm{d}x$,
environmental Robin boundary integrals over $\Gamma_{\mathrm{env}}^{(i)}$, and symmetric interface
jump surface integrals
$\frac{1}{2}\sum_{i,j}\int_{\Gamma_{\mathrm{c}}^{(i,j)}}
\alpha^{(i,j)} (u^{(i)} - u^{(j)})(v^{(i)} - v^{(j)})\,\mathrm{d}\mu_{HE}^2$. -/
noncomputable def coupledHeatBilinear3D {ι : Type*} [Fintype ι]
    (Ω : ι → Set (EuclideanSpace ℝ (Fin 3)))
    (Γenv : ι → Set (EuclideanSpace ℝ (Fin 3)))
    (Γc : ι → ι → Set (EuclideanSpace ℝ (Fin 3)))
    (lam : ι → EuclideanSpace ℝ (Fin 3) → ℝ)
    (αEnv : ι → ℝ) (αc : ι → ι → ℝ)
    (u v : ι → EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  (∑ i : ι,
    ((∫ x in Ω i, lam i x * ⟪∇ (u i) x, ∇ (v i) x⟫_ℝ) +
      ∫ y in Γenv i, αEnv i * u i y * v i y ∂μHE[2])) +
    (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι,
      ∫ y in Γc i j, αc i j * (u i y - u j y) * (v i y - v j y) ∂μHE[2]

/-- Definitional unfolding of `coupledHeatBilinear3D`. -/
theorem coupledHeatBilinear3D_def {ι : Type*} [Fintype ι]
    (Ω : ι → Set (EuclideanSpace ℝ (Fin 3)))
    (Γenv : ι → Set (EuclideanSpace ℝ (Fin 3)))
    (Γc : ι → ι → Set (EuclideanSpace ℝ (Fin 3)))
    (lam : ι → EuclideanSpace ℝ (Fin 3) → ℝ)
    (αEnv : ι → ℝ) (αc : ι → ι → ℝ)
    (u v : ι → EuclideanSpace ℝ (Fin 3) → ℝ) :
    coupledHeatBilinear3D Ω Γenv Γc lam αEnv αc u v =
      (∑ i : ι,
        ((∫ x in Ω i, lam i x * ⟪∇ (u i) x, ∇ (v i) x⟫_ℝ) +
          ∫ y in Γenv i, αEnv i * u i y * v i y ∂μHE[2])) +
        (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι,
          ∫ y in Γc i j, αc i j * (u i y - u j y) * (v i y - v j y) ∂μHE[2] := by rfl

@[simp, grind =]
theorem coupledHeatBilinear3D_zero_right {ι : Type*} [Fintype ι]
    (Ω : ι → Set (EuclideanSpace ℝ (Fin 3)))
    (Γenv : ι → Set (EuclideanSpace ℝ (Fin 3)))
    (Γc : ι → ι → Set (EuclideanSpace ℝ (Fin 3)))
    (lam : ι → EuclideanSpace ℝ (Fin 3) → ℝ)
    (αEnv : ι → ℝ) (αc : ι → ι → ℝ)
    (u : ι → EuclideanSpace ℝ (Fin 3) → ℝ) :
    coupledHeatBilinear3D Ω Γenv Γc lam αEnv αc u 0 = 0 := by
  simp [coupledHeatBilinear3D_def]

/-- Boundary surface forcing linear functional on 3D test tuples `v`, induced by ambient
environmental Robin exchange $\alpha_{\mathrm{env}}^{(i)} T_{\mathrm{env}} v^{(i)}$ on
$\Gamma_{\mathrm{env}}^{(i)}$ and external boundary heat inflow $Q_{\mathrm{src}}^{(i)}(t, y)$ on
$\Gamma_{\mathrm{src}}^{(i)}$. -/
noncomputable def coupledHeatForcing3D {ι : Type*} [Fintype ι]
    (Γenv Γsrc : ι → Set (EuclideanSpace ℝ (Fin 3)))
    (αEnv : ι → ℝ) (Tenv : ℝ)
    (Qsrc : ι → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (t : ℝ) (v : ι → EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  ∑ i : ι,
    ((∫ y in Γenv i, αEnv i * Tenv * v i y ∂μHE[2]) +
      ∫ y in Γsrc i, Qsrc i t y * v i y ∂μHE[2])

/-- Definitional unfolding of `coupledHeatForcing3D`. -/
theorem coupledHeatForcing3D_def {ι : Type*} [Fintype ι]
    (Γenv Γsrc : ι → Set (EuclideanSpace ℝ (Fin 3)))
    (αEnv : ι → ℝ) (Tenv : ℝ)
    (Qsrc : ι → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (t : ℝ) (v : ι → EuclideanSpace ℝ (Fin 3) → ℝ) :
    coupledHeatForcing3D Γenv Γsrc αEnv Tenv Qsrc t v =
      ∑ i : ι,
        ((∫ y in Γenv i, αEnv i * Tenv * v i y ∂μHE[2]) +
          ∫ y in Γsrc i, Qsrc i t y * v i y ∂μHE[2]) := by rfl

@[simp, grind =]
theorem coupledHeatForcing3D_zero {ι : Type*} [Fintype ι]
    (Γenv Γsrc : ι → Set (EuclideanSpace ℝ (Fin 3)))
    (αEnv : ι → ℝ) (Tenv : ℝ)
    (Qsrc : ι → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (t : ℝ) :
    coupledHeatForcing3D Γenv Γsrc αEnv Tenv Qsrc t 0 = 0 := by
  simp [coupledHeatForcing3D_def]

/-- Nonnegativity of `coupledHeatBilinear3D u u` when conductivities and heat-exchange coefficients
are nonnegative. -/
theorem nonneg_coupledHeatBilinear3D_self {ι : Type*} [Fintype ι]
    (Ω : ι → Set (EuclideanSpace ℝ (Fin 3)))
    (Γenv : ι → Set (EuclideanSpace ℝ (Fin 3)))
    (Γc : ι → ι → Set (EuclideanSpace ℝ (Fin 3)))
    {lam : ι → EuclideanSpace ℝ (Fin 3) → ℝ}
    {αEnv : ι → ℝ} {αc : ι → ι → ℝ}
    (hΩ_meas : ∀ i : ι, MeasurableSet (Ω i))
    (hlam : ∀ i : ι, ∀ x ∈ Ω i, 0 ≤ lam i x)
    (hαEnv : ∀ i : ι, 0 ≤ αEnv i) (hαc : ∀ i j : ι, 0 ≤ αc i j)
    (u : ι → EuclideanSpace ℝ (Fin 3) → ℝ) :
    0 ≤ coupledHeatBilinear3D Ω Γenv Γc lam αEnv αc u u := by
  rw [coupledHeatBilinear3D_def]
  refine add_nonneg (Finset.sum_nonneg fun i _ ↦ add_nonneg ?_ ?_) (mul_nonneg (by norm_num) ?_)
  · refine setIntegral_nonneg (hΩ_meas i) fun x hx ↦ ?_
    exact mul_nonneg (hlam i x hx) real_inner_self_nonneg
  · refine setIntegral_nonneg_of_ae (Eventually.of_forall fun y ↦ ?_)
    change 0 ≤ αEnv i * u i y * u i y
    nlinarith [hαEnv i, mul_self_nonneg (u i y)]
  · refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
    refine setIntegral_nonneg_of_ae (Eventually.of_forall fun y ↦ ?_)
    change 0 ≤ αc i j * (u i y - u j y) * (u i y - u j y)
    nlinarith [hαc i j, mul_self_nonneg (u i y - u j y)]

private lemma setIntegral_frontier_split3D {ι : Type*} [Fintype ι]
    {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {Γenv Γsrc : Set (EuclideanSpace ℝ (Fin 3))}
    {Γc : ι → Set (EuclideanSpace ℝ (Fin 3))}
    (h_cov : frontier Ω = Γenv ∪ Γsrc ∪ ⋃ j : ι, Γc j)
    (_hm_env : MeasurableSet Γenv) (hm_src : MeasurableSet Γsrc)
    (hm_c : ∀ j : ι, MeasurableSet (Γc j))
    (h_disj_es : Disjoint Γenv Γsrc)
    (h_disj_ec : ∀ j : ι, Disjoint Γenv (Γc j))
    (h_disj_sc : ∀ j : ι, Disjoint Γsrc (Γc j))
    (h_disj_c : Pairwise (fun j k ↦ Disjoint (Γc j) (Γc k)))
    {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg : IntegrableOn g (frontier Ω) μHE[2]) :
    (∫ y in frontier Ω, g y ∂μHE[2]) =
      (∫ y in Γenv, g y ∂μHE[2]) + (∫ y in Γsrc, g y ∂μHE[2]) +
        ∑ j : ι, ∫ y in Γc j, g y ∂μHE[2] := by
  have hg_env : IntegrableOn g Γenv μHE[2] :=
    hg.mono_set (h_cov ▸ (subset_union_left.trans subset_union_left))
  have hg_src : IntegrableOn g Γsrc μHE[2] :=
    hg.mono_set (h_cov ▸ (subset_union_right.trans subset_union_left))
  have hg_c : ∀ j : ι, IntegrableOn g (Γc j) μHE[2] := fun j ↦
    hg.mono_set (h_cov ▸ ((subset_iUnion Γc j).trans subset_union_right))
  have hm_ic : MeasurableSet (⋃ j : ι, Γc j) := MeasurableSet.iUnion hm_c
  have hg_ic : IntegrableOn g (⋃ j : ι, Γc j) μHE[2] :=
    hg.mono_set (h_cov ▸ subset_union_right)
  have hd_es_ic : Disjoint (Γenv ∪ Γsrc) (⋃ j : ι, Γc j) := by
    rw [disjoint_iUnion_right]
    intro j
    exact Disjoint.union_left (h_disj_ec j) (h_disj_sc j)
  have h1 : (∫ y in frontier Ω, g y ∂μHE[2]) =
      (∫ y in Γenv, g y ∂μHE[2]) + (∫ y in Γsrc, g y ∂μHE[2]) +
        ∫ y in ⋃ j : ι, Γc j, g y ∂μHE[2] := by
    rw [h_cov, setIntegral_union hd_es_ic hm_ic (hg_env.union hg_src) hg_ic,
      setIntegral_union h_disj_es hm_src hg_env hg_src]
  have h2 : (∫ y in ⋃ j : ι, Γc j, g y ∂μHE[2]) = ∑ j : ι, ∫ y in Γc j, g y ∂μHE[2] :=
    integral_iUnion_fintype hm_c h_disj_c hg_c
  rw [h1, h2]

/-- **3D strong-to-weak variational derivation for multi-component coupled thermal PDEs**
(`main.tex`, Section 2, eqs. `(2.1)`–`(2.3)`): on bounded Lipschitz domains
$\Omega^{(i)} \subset \mathbb{R}^3$ with boundary decomposition
$\partial\Omega^{(i)} = \Gamma_{\mathrm{env}}^{(i)} \sqcup \Gamma_{\mathrm{src}}^{(i)} \sqcup
\bigsqcup_j \Gamma_{\mathrm{c}}^{(i, j)}$ (`Γc i j = Γc j i`), if $T^{(i)}(t, \cdot) \in C^2(U_i)$
and $\lambda^{(i)} \in C^1(U_i)$ solve the interior heat equation
$\rho^{(i)} C_p^{(i)} \partial_t T^{(i)} - \mathrm{div}(\lambda^{(i)} \nabla T^{(i)}) = 0$
in $\Omega^{(i)}$ subject to the boundary flux laws on $\Gamma_{\mathrm{c}}^{(i, j)}$,
$\Gamma_{\mathrm{env}}^{(i)}$, and $\Gamma_{\mathrm{src}}^{(i)}$, then $T$ satisfies the 3D
coupled weak formulation against every $C^1$ test tuple `v`. -/
theorem coupled_heat_strong_to_weak_3d {ι : Type*} [Fintype ι]
    {Ω U : ι → Set (EuclideanSpace ℝ (Fin 3))}
    {Γenv Γsrc : ι → Set (EuclideanSpace ℝ (Fin 3))}
    {Γc : ι → ι → Set (EuclideanSpace ℝ (Fin 3))}
    {ρ cp : ι → ℝ} {lam : ι → EuclideanSpace ℝ (Fin 3) → ℝ}
    {αEnv : ι → ℝ} {αc : ι → ι → ℝ} {Tenv : ℝ}
    {Qsrc : ι → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {T : ι → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {v : ι → EuclideanSpace ℝ (Fin 3) → ℝ} {t : ℝ}
    (hΩ : ∀ i : ι, IsBoundedLipschitzDomain (Ω i))
    (hU : ∀ i : ι, IsOpen (U i))
    (hΩU : ∀ i : ι, closure (Ω i) ⊆ U i)
    (hΓ_cov : ∀ i : ι, frontier (Ω i) = Γenv i ∪ Γsrc i ∪ ⋃ j : ι, Γc i j)
    (hΓ_meas : ∀ i : ι,
      MeasurableSet (Γenv i) ∧ MeasurableSet (Γsrc i) ∧ ∀ j : ι, MeasurableSet (Γc i j))
    (hΓ_disj : ∀ i : ι,
      Disjoint (Γenv i) (Γsrc i) ∧
      (∀ j : ι, Disjoint (Γenv i) (Γc i j) ∧ Disjoint (Γsrc i) (Γc i j)) ∧
      Pairwise (fun j k ↦ Disjoint (Γc i j) (Γc i k)))
    (hΓ_symm : ∀ i j : ι, Γc i j = Γc j i)
    (hαc_symm : ∀ i j : ι, αc i j = αc j i)
    (hlam_reg : ∀ i : ι, ContDiffOn ℝ 1 (lam i) (U i))
    (hT_reg : ∀ i : ι, ContDiffOn ℝ 2 (T i t) (U i))
    (hv_reg : ∀ i : ι, ContDiffOn ℝ 1 (v i) (U i))
    (h_pde : ∀ i : ι, ∀ x ∈ Ω i,
      ρ i * cp i * deriv (fun s ↦ T i s x) t -
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3))
          (fderiv ℝ (fun y ↦ lam i y • ∇ (T i t) y) x :
            EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = 0)
    (h_bc_c : ∀ i j : ι, ∀ y ∈ Γc i j,
      lam i y * ⟪∇ (T i t) y,
          TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) (Ω i) y⟫_ℝ =
        interfaceHeatFlux (αc i j) (T i t y) (T j t y))
    (h_bc_env : ∀ i : ι, ∀ y ∈ Γenv i,
      lam i y * ⟪∇ (T i t) y,
          TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) (Ω i) y⟫_ℝ =
        -robinEnvHeatFlux (αEnv i) (T i t y) Tenv)
    (h_bc_src : ∀ i : ι, ∀ y ∈ Γsrc i,
      lam i y * ⟪∇ (T i t) y,
          TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) (Ω i) y⟫_ℝ =
        Qsrc i t y) :
    (∑ i : ι, ∫ x in Ω i, ρ i * cp i * deriv (fun s ↦ T i s x) t * v i x) +
        coupledHeatBilinear3D Ω Γenv Γc lam αEnv αc (fun i ↦ T i t) v =
      coupledHeatForcing3D Γenv Γsrc αEnv Tenv Qsrc t v := by
  let g (i : ι) (y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
    lam i y * ⟪∇ (T i t) y,
      TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) (Ω i) y⟫_ℝ * v i y
  have hg_integrable (i : ι) : IntegrableOn (g i) (frontier (Ω i)) μHE[2] := by
    have hKc : IsCompact (frontier (Ω i)) :=
      (isBoundedLipschitzDomain_iff.mp (hΩ i)).1.isCompact_closure.of_isClosed_subset
        isClosed_frontier frontier_subset_closure
    have hfr_sub_U : frontier (Ω i) ⊆ U i := frontier_subset_closure.trans (hΩU i)
    have hgradT : ContDiffOn ℝ 1 (∇ (T i t)) (U i) :=
      contDiffOn_gradient_of_contDiffOn_two (hU i) (hT_reg i)
    have hφ_cont : ContinuousOn (fun y ↦ lam i y • ∇ (T i t) y) (frontier (Ω i)) :=
      ((hlam_reg i).continuousOn.smul hgradT.continuousOn).mono hfr_sub_U
    have hv_cont : ContinuousOn (v i) (frontier (Ω i)) := (hv_reg i).continuousOn.mono hfr_sub_U
    obtain ⟨Cφ, hCφ⟩ := hKc.exists_bound_of_continuousOn hφ_cont
    obtain ⟨Cv, hCv⟩ := hKc.exists_bound_of_continuousOn hv_cont
    have _ : IsFiniteMeasure
        ((μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))).restrict (frontier (Ω i))) :=
      isBoundedLipschitzDomain_isFiniteMeasure_frontier (hΩ i)
    have hae_rb :
        ∀ᵐ y ∂(μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))).restrict
            (TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) (Ω i)),
          ‖TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) (Ω i) y‖ = 1 :=
      (ae_restrict_mem TauCeti.measurableSet_reducedBoundary).mono fun _ hy ↦
        TauCeti.norm_outerNormal hy
    have hae_norm_nu :
        ∀ᵐ y ∂(μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))).restrict (frontier (Ω i)),
          ‖TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) (Ω i) y‖ = 1 := by
      rwa [Measure.restrict_congr_set (hΩ i).reducedBoundary_ae_eq_frontier] at hae_rb
    have hmeas_g : AEStronglyMeasurable (g i) (μHE[2].restrict (frontier (Ω i))) := by
      have hmeas_nu : Measurable
          (TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) (Ω i)) :=
        TauCeti.measurable_outerNormal
      have hmeas_φ : AEStronglyMeasurable (fun y ↦ lam i y • ∇ (T i t) y)
          (μHE[2].restrict (frontier (Ω i))) :=
        hφ_cont.aestronglyMeasurable isClosed_frontier.measurableSet
      have hmeas_v : AEStronglyMeasurable (v i) (μHE[2].restrict (frontier (Ω i))) :=
        hv_cont.aestronglyMeasurable isClosed_frontier.measurableSet
      have hinner_m : AEStronglyMeasurable (fun y ↦ ⟪lam i y • ∇ (T i t) y,
          TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) (Ω i) y⟫_ℝ)
          (μHE[2].restrict (frontier (Ω i))) :=
        AEStronglyMeasurable.inner hmeas_φ hmeas_nu.aestronglyMeasurable
      have hcongr : (fun y ↦ ⟪lam i y • ∇ (T i t) y,
          TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) (Ω i) y⟫_ℝ * v i y) =
          g i := by
        ext y; dsimp only [g]; rw [real_inner_smul_left]
      exact hcongr ▸ hinner_m.mul hmeas_v
    refine MeasureTheory.Integrable.of_bound hmeas_g (max Cφ 0 * max Cv 0) ?_
    filter_upwards [hae_norm_nu, ae_restrict_mem isClosed_frontier.measurableSet] with y hnorm_nu hy
    have h1 : ‖lam i y * ⟪∇ (T i t) y,
          TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) (Ω i) y⟫_ℝ‖ ≤
        max Cφ 0 := by
      rw [← real_inner_smul_left]
      calc
        ‖⟪lam i y • ∇ (T i t) y,
            TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) (Ω i) y⟫_ℝ‖
          ≤ ‖lam i y • ∇ (T i t) y‖ *
              ‖TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) (Ω i) y‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ Cφ * 1 := by
            rw [hnorm_nu]
            exact mul_le_mul_of_nonneg_right (hCφ y hy) zero_le_one
        _ ≤ max Cφ 0 := by linarith [le_max_left Cφ 0]
    calc
      ‖g i y‖
        = ‖lam i y * ⟪∇ (T i t) y,
              TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) (Ω i) y⟫_ℝ‖ *
            ‖v i y‖ := norm_mul _ _
      _ ≤ max Cφ 0 * max Cv 0 :=
          mul_le_mul h1 ((hCv y hy).trans (le_max_left Cv 0)) (norm_nonneg _) (le_max_right Cφ 0)
  have hsum_green :
      (∑ i : ι, ∫ x in Ω i, ρ i * cp i * deriv (fun s ↦ T i s x) t * v i x) +
          ∑ i : ι, ∫ x in Ω i, lam i x * ⟪∇ (T i t) x, ∇ (v i) x⟫_ℝ =
        ∑ i : ι, ∫ y in frontier (Ω i), g i y ∂μHE[2] := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact weak_heat_component_3d (hΩ i) (hU i) (hΩU i)
      (hlam_reg i) (hT_reg i) (hv_reg i) (h_pde i)
  have h_bd_i (i : ι) :
      (∫ y in frontier (Ω i), g i y ∂μHE[2]) =
        (∫ y in Γenv i, αEnv i * Tenv * v i y ∂μHE[2]) -
          (∫ y in Γenv i, αEnv i * T i t y * v i y ∂μHE[2]) +
          (∫ y in Γsrc i, Qsrc i t y * v i y ∂μHE[2]) +
          ∑ j : ι, ∫ y in Γc i j,
            interfaceHeatFlux (αc i j) (T i t y) (T j t y) * v i y ∂μHE[2] := by
    have hsplit := setIntegral_frontier_split3D (hΓ_cov i) (hΓ_meas i).1 (hΓ_meas i).2.1
      (hΓ_meas i).2.2 (hΓ_disj i).1 (fun j ↦ ((hΓ_disj i).2.1 j).1)
      (fun j ↦ ((hΓ_disj i).2.1 j).2) (hΓ_disj i).2.2 (hg_integrable i)
    have h_env_sub : Γenv i ⊆ frontier (Ω i) :=
      (hΓ_cov i) ▸ (subset_union_left.trans subset_union_left)
    have henv_eq :
        (∫ y in Γenv i, g i y ∂μHE[2]) =
          (∫ y in Γenv i, αEnv i * Tenv * v i y ∂μHE[2]) -
            ∫ y in Γenv i, αEnv i * T i t y * v i y ∂μHE[2] := by
      have hi1 : IntegrableOn (fun y ↦ αEnv i * Tenv * v i y) (Γenv i) μHE[2] :=
        (integrableOn_frontier_of_continuousOn (hΩ i) (hΩU i)
          (continuousOn_const.mul (hv_reg i).continuousOn)).mono_set h_env_sub
      have hi2 : IntegrableOn (fun y ↦ αEnv i * T i t y * v i y) (Γenv i) μHE[2] :=
        (integrableOn_frontier_of_continuousOn (hΩ i) (hΩU i)
          ((continuousOn_const.mul (hT_reg i).continuousOn).mul
            (hv_reg i).continuousOn)).mono_set h_env_sub
      rw [← integral_sub hi1 hi2]
      refine setIntegral_congr_fun (hΓ_meas i).1 fun y hy ↦ ?_
      dsimp only [g]
      rw [h_bc_env i y hy, robinEnvHeatFlux_def]
      ring
    have hsrc_eq :
        (∫ y in Γsrc i, g i y ∂μHE[2]) = ∫ y in Γsrc i, Qsrc i t y * v i y ∂μHE[2] := by
      refine setIntegral_congr_fun (hΓ_meas i).2.1 fun y hy ↦ ?_
      dsimp only [g]
      rw [h_bc_src i y hy]
    have hc_eq (j : ι) :
        (∫ y in Γc i j, g i y ∂μHE[2]) =
          ∫ y in Γc i j, interfaceHeatFlux (αc i j) (T i t y) (T j t y) * v i y ∂μHE[2] := by
      refine setIntegral_congr_fun ((hΓ_meas i).2.2 j) fun y hy ↦ ?_
      dsimp only [g]
      rw [h_bc_c i j y hy]
    rw [hsplit, henv_eq, hsrc_eq]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ hc_eq j
  have h_bd_sum :
      (∑ i : ι, ∫ y in frontier (Ω i), g i y ∂μHE[2]) =
        coupledHeatForcing3D Γenv Γsrc αEnv Tenv Qsrc t v -
          (∑ i : ι, ∫ y in Γenv i, αEnv i * T i t y * v i y ∂μHE[2]) +
          ∑ i : ι, ∑ j : ι, ∫ y in Γc i j,
            interfaceHeatFlux (αc i j) (T i t y) (T j t y) * v i y ∂μHE[2] := by
    rw [coupledHeatForcing3D_def, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [h_bd_i i]
    ring
  have h_int_flux (i j : ι) :
      IntegrableOn (fun y ↦ interfaceHeatFlux (αc i j) (T i t y) (T j t y) * v i y)
        (Γc i j) μHE[2] := by
    have h_c_sub : Γc i j ⊆ frontier (Ω i) :=
      (hΓ_cov i) ▸ ((subset_iUnion (Γc i) j).trans subset_union_right)
    exact ((hg_integrable i).mono_set h_c_sub).congr_fun
      (fun y hy ↦ by dsimp only [g]; rw [h_bc_c i j y hy]) ((hΓ_meas i).2.2 j)
  have h_int_swap (i j : ι) :
      IntegrableOn (fun y ↦ interfaceHeatFlux (αc j i) (T j t y) (T i t y) * v j y)
        (Γc i j) μHE[2] := by
    rw [hΓ_symm i j]
    exact h_int_flux j i
  have h_symm_jump :
      -(∑ i : ι, ∑ j : ι, ∫ y in Γc i j,
          interfaceHeatFlux (αc i j) (T i t y) (T j t y) * v i y ∂μHE[2]) =
        (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι,
          ∫ y in Γc i j, αc i j * (T i t y - T j t y) * (v i y - v j y) ∂μHE[2] := by
    set S := ∑ i : ι, ∑ j : ι, ∫ y in Γc i j,
      interfaceHeatFlux (αc i j) (T i t y) (T j t y) * v i y ∂μHE[2]
    have hS_swap : S = ∑ i : ι, ∑ j : ι, ∫ y in Γc i j,
        interfaceHeatFlux (αc j i) (T j t y) (T i t y) * v j y ∂μHE[2] := by
      dsimp only [S]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hΓ_symm j i]
    have h2S : -(S + S) = ∑ i : ι, ∑ j : ι,
        ∫ y in Γc i j, αc i j * (T i t y - T j t y) * (v i y - v j y) ∂μHE[2] := by
      nth_rw 2 [hS_swap]
      dsimp only [S]
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← integral_add (h_int_flux i j) (h_int_swap i j), ← integral_neg]
      refine setIntegral_congr_fun ((hΓ_meas i).2.2 j) fun y _ ↦ ?_
      exact neg_interfaceHeatFlux_mul_add_swap (hαc_symm i j) (T i t y) (T j t y) (v i y) (v j y)
    linarith
  rw [coupledHeatBilinear3D_def, Finset.sum_add_distrib]
  linarith [hsum_green, h_bd_sum, h_symm_jump]

/-- **3D non-vacuity witness** for `coupled_heat_strong_to_weak_3d`: two disjoint open unit balls
$B(c_i, 1) \subset \mathbb{R}^3$ (`c₀ = 0`, `c₁ = 3 e₀`) with $T^{(i)}(t, x) = \|x - c_i\|^2 + 6 t$,
$\rho = C_p = \lambda = 1$, $\alpha_{\mathrm{env}} = 1$, $T_{\mathrm{env}} = 3$ satisfy every PDE
and boundary-flux hypothesis of `coupled_heat_strong_to_weak_3d` at `t = 0` with strictly positive
volume time-derivative integral. -/
theorem witness_coupled_heat_strong_to_weak_3d :
    let c : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
      ![0, EuclideanSpace.single (0 : Fin 3) 3]
    let Ω : Fin 2 → Set (EuclideanSpace ℝ (Fin 3)) := fun i ↦ Metric.ball (c i) 1
    let T : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun i t x ↦ ‖x - c i‖ ^ 2 + 6 * t
    let v : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ := fun _ _ ↦ 1
    (∀ i : Fin 2, IsBoundedLipschitzDomain (Ω i)) ∧
    Disjoint (Ω 0) (Ω 1) ∧
    (∑ i : Fin 2, ∫ x in Ω i, 1 * 1 * deriv (fun s ↦ T i s x) 0 * v i x) +
        coupledHeatBilinear3D Ω (fun i ↦ frontier (Ω i)) (fun _ _ ↦ ∅)
          (fun _ _ ↦ 1) (fun _ ↦ 1) (fun _ _ ↦ 0) (fun i ↦ T i 0) v =
      coupledHeatForcing3D (fun i ↦ frontier (Ω i)) (fun _ ↦ ∅)
        (fun _ ↦ 1) 3 (fun _ _ _ ↦ 0) 0 v ∧
    0 < ∑ i : Fin 2, ∫ x in Ω i, 1 * 1 * deriv (fun s ↦ T i s x) 0 * v i x := by
  intro c Ω T v
  have hΩ : ∀ i : Fin 2, IsBoundedLipschitzDomain (Ω i) := fun i ↦
    isBoundedLipschitzDomain_ball (by norm_num) (c i) one_pos
  have hdisj_ball : Disjoint (Ω 0) (Ω 1) := by
    rw [Set.disjoint_left]
    intro x hx0 hx1
    have hdist : dist (c 0) (c 1) = 3 := by
      dsimp only [c]
      simp [dist_eq_norm]
    have htri := dist_triangle (c 0) x (c 1)
    rw [dist_comm x (c 1)] at htri
    have h0 : dist (c 0) x < 1 := by simpa [Ω, Metric.mem_ball, dist_comm] using hx0
    have h1 : dist (c 1) x < 1 := by simpa [Ω, Metric.mem_ball, dist_comm] using hx1
    linarith
  have hderiv_t (i : Fin 2) (x : EuclideanSpace ℝ (Fin 3)) :
      deriv (fun s ↦ T i s x) 0 = 6 := by
    have hd : HasDerivAt (fun s : ℝ ↦ ‖x - c i‖ ^ 2 + 6 * s) (0 + 6 * 1) 0 :=
      (hasDerivAt_const 0 _).add ((hasDerivAt_id 0).const_mul 6)
    simp [T, hd.deriv]
  have hgradT (i : Fin 2) (x : EuclideanSpace ℝ (Fin 3)) :
      ∇ (T i 0) x = (2 : ℝ) • (x - c i) := by
    have hfd_sub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y - c i)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) x :=
      (hasFDerivAt_id x).sub_const (c i)
    have hfd_sq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y - c i‖ ^ 2)
        ((2 : ℕ) • (innerSL ℝ (x - c i))) x := hfd_sub.norm_sq
    have hfd : HasFDerivAt (T i 0)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) ((2 : ℝ) • (x - c i))) x := by
      have heq : T i 0 = fun y ↦ ‖y - c i‖ ^ 2 + (6 * 0 : ℝ) := by ext y; simp [T]
      have hdual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) ((2 : ℝ) • (x - c i)) =
          (2 : ℕ) • (innerSL ℝ (x - c i)) := by
        ext w
        simp [InnerProductSpace.toDual_apply_apply]
      rw [hdual, heq]
      exact hfd_sq.add_const (6 * 0 : ℝ)
    simpa using hfd.hasGradientAt.gradient
  have hT_reg (i : Fin 2) : ContDiffOn ℝ 2 (T i 0) univ := by
    have heq : T i 0 = fun y ↦ ‖y - c i‖ ^ 2 + 0 := by ext y; simp [T]
    rw [heq]
    exact (((contDiff_id.sub contDiff_const).norm_sq ℝ).add contDiff_const).contDiffOn
  have hv_reg (i : Fin 2) : ContDiffOn ℝ 1 (v i) univ := contDiff_const.contDiffOn
  have h_pde (i : Fin 2) (x : EuclideanSpace ℝ (Fin 3)) (_ : x ∈ Ω i) :
      1 * 1 * deriv (fun s ↦ T i s x) 0 -
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3))
          (fderiv ℝ (fun y ↦ (1 : ℝ) • ∇ (T i 0) y) x :
            EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = 0 := by
    have hfun : (fun y ↦ (1 : ℝ) • ∇ (T i 0) y) = fun y ↦ (2 : ℝ) • (y - c i) := by
      ext y; rw [one_smul, hgradT i y]
    rw [hfun]
    have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (2 : ℝ) • (y - c i))
        ((2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) x := by
      convert ((hasFDerivAt_id x).sub_const (c i)).const_smul (2 : ℝ)
      rfl
    rw [hfd.fderiv, hderiv_t i x]
    have htr : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3))
        (((2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))) = 6 := by
      simp [LinearMap.trace_id]
      norm_num
    rw [htr]; norm_num
  have h_bc_env (i : Fin 2) (y : EuclideanSpace ℝ (Fin 3)) (hy : y ∈ frontier (Ω i)) :
      (1 : ℝ) * ⟪∇ (T i 0) y,
          TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) (Ω i) y⟫_ℝ =
        -robinEnvHeatFlux 1 (T i 0 y) 3 := by
    have h1 : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
      rw [finrank_euclideanSpace_fin]; norm_num
    have hysph : y ∈ Metric.sphere (c i) 1 := by
      rw [Metric.mem_sphere]
      exact le_antisymm
        (Metric.mem_closedBall.mp (Metric.closure_ball_subset_closedBall hy.1))
        (le_of_not_gt (by simpa [Ω, Metric.isOpen_ball.interior_eq] using hy.2))
    have hnu : TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) (Ω i) y =
        (1 : ℝ)⁻¹ • (y - c i) :=
      TauCeti.outerNormal_ball_eq_of_mem_sphere h1 one_pos hysph
    rw [hgradT i y, hnu, inv_one, one_smul, one_mul, real_inner_smul_left]
    have hnorm1 : ‖y - c i‖ = 1 := by simpa [Metric.mem_sphere, dist_eq_norm] using hysph
    rw [real_inner_self_eq_norm_sq]
    simp only [T, robinEnvHeatFlux_def, hnorm1]
    norm_num
  have hweak := coupled_heat_strong_to_weak_3d (ι := Fin 2)
    (Ω := Ω) (U := fun _ ↦ univ) (Γenv := fun i ↦ frontier (Ω i)) (Γsrc := fun _ ↦ ∅)
    (Γc := fun _ _ ↦ ∅) (ρ := fun _ ↦ 1) (cp := fun _ ↦ 1) (lam := fun _ _ ↦ 1)
    (αEnv := fun _ ↦ 1) (αc := fun _ _ ↦ 0) (Tenv := 3) (Qsrc := fun _ _ _ ↦ 0)
    (T := T) (v := v) (t := 0)
    hΩ (fun _ ↦ isOpen_univ) (fun _ ↦ subset_univ _)
    (fun _ ↦ by simp)
    (fun _ ↦ ⟨isClosed_frontier.measurableSet, MeasurableSet.empty, fun _ ↦ MeasurableSet.empty⟩)
    (fun _ ↦ ⟨disjoint_empty _, fun _ ↦ ⟨disjoint_empty _, disjoint_empty _⟩,
      fun _ _ _ ↦ disjoint_empty _⟩)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ contDiff_const.contDiffOn)
    hT_reg hv_reg h_pde (fun _ _ _ hy ↦ False.elim hy) h_bc_env (fun _ _ hy ↦ False.elim hy)
  refine ⟨hΩ, hdisj_ball, hweak, ?_⟩
  have hpos_term (i : Fin 2) :
      0 < ∫ x in Ω i, 1 * 1 * deriv (fun s ↦ T i s x) 0 * v i x := by
    have hcongr : (∫ x in Ω i, 1 * 1 * deriv (fun s ↦ T i s x) 0 * v i x) =
        ∫ _ in Ω i, (6 : ℝ) := by
      refine setIntegral_congr_fun (hΩ i).isOpen.measurableSet fun x _ ↦ ?_
      rw [hderiv_t i x]; simp [v]
    rw [hcongr, setIntegral_const, smul_eq_mul]
    have hvol : 0 < volume.real (Ω i) := by
      have hne : volume (Ω i) ≠ 0 :=
        ((Metric.isOpen_ball).measure_pos volume (Metric.nonempty_ball.mpr one_pos)).ne'
      have hlt : volume (Ω i) < ⊤ := (isBoundedLipschitzDomain_iff.mp (hΩ i)).1.measure_lt_top
      exact ENNReal.toReal_pos hne hlt.ne
    positivity
  exact Finset.sum_pos (fun i _ ↦ hpos_term i) Finset.univ_nonempty

/-- **Section 2 boundary-sign witness**: in `main.tex` eq. `(2.1c)`, the printed identity
$n \cdot \lambda^{(i)} \nabla T^{(i)} = + q_{\mathrm{env}} = +\alpha_{\mathrm{env}}(T^{(i)} -
T_{\mathrm{env}})$ omits the outward-cooling minus sign; moving $+\int_{\Gamma_{\mathrm{env}}}
q_{\mathrm{env}} v$ to the LHS produces $-\alpha_{\mathrm{env}} \int_{\Gamma_{\mathrm{env}}} u v$,
giving a strictly negative diagonal quadratic value on nonzero constant test functions for
$\alpha_{\mathrm{env}} > 0$. -/
theorem unamended_robinEnv_neg_on_const :
    let Ω : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
    let αEnv : ℝ := 1
    let u : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 1
    (∫ x in Ω, 1 * ⟪∇ u x, ∇ u x⟫_ℝ) -
        ∫ y in frontier Ω, αEnv * u y * u y ∂μHE[2] < 0 := by
  intro Ω αEnv u
  have hdiff0 : (∫ x in Ω, (1 : ℝ) * ⟪∇ u x, ∇ u x⟫_ℝ) = 0 := by
    have hgrad : ∀ x, ∇ u x = 0 := fun x ↦ by
      have hfd : HasFDerivAt u (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) x := hasFDerivAt_const 1 x
      have hga : HasGradientAt u (0 : EuclideanSpace ℝ (Fin 3)) x := by
        simpa [hasGradientAt_iff_hasFDerivAt] using hfd
      exact hga.gradient
    simp [hgrad]
  have hpos_area : 0 < ∫ y in frontier Ω, αEnv * u y * u y ∂μHE[2] := by
    have hΩ : IsBoundedLipschitzDomain Ω := isBoundedLipschitzDomain_ball (by norm_num) 0 one_pos
    have _ : IsFiniteMeasure
        ((μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))).restrict (frontier Ω)) :=
      isBoundedLipschitzDomain_isFiniteMeasure_frontier hΩ
    have hcongr : (∫ y in frontier Ω, αEnv * u y * u y ∂μHE[2]) =
        ∫ _ in frontier Ω, (1 : ℝ) ∂μHE[2] := by
      refine setIntegral_congr_fun isClosed_frontier.measurableSet fun _ _ ↦ by simp [αEnv, u]
    have hgg := hΩ.integral_trace_fderiv_le_frontier contDiff_id
    have hlhs : ∫ x in Ω, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3))
          (fderiv ℝ (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) x :
            EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
        3 * volume.real Ω := by
      have hcongr_l : (∫ x in Ω, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3))
            (fderiv ℝ (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) x :
              EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))) =
          ∫ _ in Ω, (3 : ℝ) := by
        refine setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦ ?_
        change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3))
            (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y) x :
              EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = 3
        rw [fderiv_fun_id]
        simp [LinearMap.trace_id]
      rw [hcongr_l, setIntegral_const, smul_eq_mul, mul_comm]
    have hrhs : (∫ y in frontier Ω, ‖(id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) y‖
          ∂μHE[2]) =
        ∫ _ in frontier Ω, (1 : ℝ) ∂μHE[2] := by
      refine setIntegral_congr_fun isClosed_frontier.measurableSet fun y hy ↦ ?_
      have hysph : y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
        rw [Metric.mem_sphere]
        exact le_antisymm
          (Metric.mem_closedBall.mp (Metric.closure_ball_subset_closedBall hy.1))
          (le_of_not_gt (by simpa [Ω, Metric.isOpen_ball.interior_eq] using hy.2))
      simpa [Metric.mem_sphere, dist_eq_norm] using hysph
    have hvol : 0 < volume.real Ω := by
      have hne : volume Ω ≠ 0 :=
        ((Metric.isOpen_ball).measure_pos volume (Metric.nonempty_ball.mpr one_pos)).ne'
      have hlt : volume Ω < ⊤ := (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top
      exact ENNReal.toReal_pos hne hlt.ne
    rw [hcongr]
    linarith [hlhs, hgg, hrhs]
  linarith

end StrongToWeak3D

end Papers.arxiv_2306_12736
