module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie He, Youde Wang, Guodong Wei, "Gradient
   estimate for solutions of the equation $$\Delta _pv +av^{q}=0$$ on a complete Riemannian
   manifold", arXiv:2304.08238, https://arxiv.org/abs/2304.08238, DOI:
   https://doi.org/10.1007/s00209-024-03446-3. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08238.AlgebraicBounds
public import Papers.arxiv_2304_08238.LogTransform
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace

/-!
# Errata Counterexample, Sharpness Examples, and Euclidean Witnesses

Counterexamples, sharpness witnesses, and explicit geodesic-ball solution witnesses (under standard
Lean axioms) for the Lane–Emden `p`-Laplace equation $\Delta_p v + a v^q = 0$ on flat Riemannian
model spaces ($\mathbb{R}^3$ and $\mathbb{R}$), accompanying He, Wang, and Wei, *Gradient estimate
for solutions of the equation $\Delta_p v + a v^q = 0$ on a complete Riemannian manifold*
(`main.tex`, `arXiv:2304.08238`).

This module establishes:
1. A classical-to-weak semilinear bridge `isLaneEmdenPLaplaceSolOn_two_of_laplaceBeltrami_eq` on
   open subsets of Hausdorff boundaryless $\sigma$-compact smooth Riemannian manifolds, converting
   classical $C^2$ solutions of $\Delta v = -a v^q$ into `IsLaneEmdenPLaplaceSolOn I 2 a q Ω v` via
   smooth cutoff localization of $\nabla v$ and divergence integration by parts;
2. The `a = 0` intended-domain counterexample `erratum_thm2_a_eq_zero` on
   `EuclideanSpace ℝ (Fin 3)` ($n = 3 > 2$) and its explicit negation theorem
   `not_theorem1_3_on_euclidean_r3_without_a_ne_zero`, showing that without `a ≠ 0` a complete
   non-compact 3-manifold of nonnegative Ricci curvature admits the global positive solution
   $v \equiv 1$ while satisfying both `Cond1` and `Cond2`;
3. The 1-dimensional sharpness witness `sharpness_dim_two_guard_cosh` on `ℝ`, showing that in
   dimension $n = 1$ (where the denominators $n - 1$ in `(1.2)`–`(1.3)` degenerate), the equation
   $\Delta_2 v - v = 0$ ($a = -1 \ne 0$, $p = 2$, $q = 1$) admits the global non-constant positive
   solution $v(x) = \cosh x$, illustrating why dimension $n \ge 2$ is essential for elliptic
   Liouville and $\kappa = 0$ Harnack rigidity;
4. The boundary-exponent sharpness witness `sharpness_q_eq_p_sub_one_exp` on
   `EuclideanSpace ℝ (Fin 3)` at $(a, p, q) = (-1, 2, 1)$ ($q = p - 1$), exhibiting the global
   non-constant positive solution $v(x) = e^{x_0}$ just outside `AdmissibleParams` and
   `CorollaryParams`;
5. The concrete non-constant geodesic-ball witness `euclidean_r3_ball_pos_sol_witness` on
   $B(0, 2) \subset \mathbb{R}^3$ at $(a, p, q) = (6, 2, 0)$, showing that $v(x) = 5 - \|x\|^2$ is
   a positive weak solution with strictly positive normalized gradient $\|\nabla v\|^2 / v^2$ on
   the half-ball $B(0, 1)$, paired with the negative non-tautology witness $v \equiv 1$.

## Main declarations

* `Papers.arxiv_2304_08238.isLaneEmdenPLaplaceSolOn_two_of_laplaceBeltrami_eq`: classical $C^2$
  solutions of $\Delta v = -a v^q$ on open subsets are weak solutions for $p = 2$.
* `Papers.arxiv_2304_08238.erratum_thm2_a_eq_zero`: intended-domain counterexample on
  $\mathbb{R}^3$ when $a = 0$.
* `Papers.arxiv_2304_08238.not_theorem1_3_on_euclidean_r3_without_a_ne_zero`: explicit
  negation of the unguarded Theorem 1.3 non-existence claim on $\mathbb{R}^3$ without $a \ne 0$.
* `Papers.arxiv_2304_08238.sharpness_dim_two_guard_cosh`: 1-dimensional non-constant positive
  solution $v(x) = \cosh x$ on $\mathbb{R}$ for $\Delta_2 v - v = 0$.
* `Papers.arxiv_2304_08238.sharpness_q_eq_p_sub_one_exp`: sharpness of $p - 1 < q$ on
  $\mathbb{R}^3$ via $v(x) = e^{x_0}$ at $(a, p, q) = (-1, 2, 1)$.
* `Papers.arxiv_2304_08238.euclidean_r3_ball_pos_sol_witness`: positive non-constant
  geodesic-ball witness $v(x) = 5 - \|x\|^2$ and negative witness $v \equiv 1$ on
  $B(0, 2) \subset \mathbb{R}^3$.

## Source correspondence

* `main.tex` (`arXiv:2304.08238`), Section 1, lines 215–288, and
  Section 2, Definition 2.1 (`\label{def1}`, lines 306–313):
  - Semilinear $p = 2$ classical-to-weak bridge for `\eqref{equ0}`:
    `isLaneEmdenPLaplaceSolOn_two_of_laplaceBeltrami_eq`.
  - Sharpness of $n \ge 2$ and $p - 1 < q$ in Theorem 1.1 (`\label{thm1}`, `\eqref{cond2}`),
    Corollary 1.2, Theorem 1.3, and Theorem 1.4: `sharpness_dim_two_guard_cosh`,
    `sharpness_q_eq_p_sub_one_exp`.
  - Non-vacuity and non-tautology geodesic-ball witnesses for Theorem 1.1 and
    Corollary 1.2: `euclidean_r3_ball_pos_sol_witness`.

## Formalization Notes

* **Omitted $a \ne 0$ hypothesis in Theorem 1.3 (`\label{thm2}`, lines 254–256 and 1089)**:
  Theorem 1.3 states that on a complete non-compact Riemannian manifold with nonnegative Ricci
  curvature, if $(a, p, q)$ satisfies `\eqref{cond1}` or `\eqref{cond2}`, then `\eqref{equ0}`
  admits no positive solutions; line 1089 deduces a contradiction from $\Delta_p v = 0$ and
  $v = \mathrm{const} > 0$, overlooking that $a v^q = 0$ holds when $a = 0$. Because
  `\eqref{cond2}` is independent of $a$ and `\eqref{cond1}` holds identically at $a = 0$ (as noted
  after Theorem 1.1 on line 232), `erratum_thm2_a_eq_zero` exhibits $(M, g) = \mathbb{R}^3$
  ($n = 3 > 2$) and $(a, p, q) = (0, 2, 2)$ satisfying both conditions simultaneously with the
  positive global solution $v \equiv 1$, and
  `Papers.arxiv_2304_08238.not_theorem1_3_on_euclidean_r3_without_a_ne_zero` formalizes the
  corresponding explicit negation on $\mathbb{R}^3$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2304_08238

open Bundle CovariantDerivative Filter MeasureTheory Metric Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian Manifold

/-! ### 1. Classical-to-Weak Bridge for Semilinear `p = 2` Equations -/

section ClassicalToWeak

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- Smooth manifolds are $C^1$ manifolds. -/
local instance instManifoldOneCounterexamples : IsManifold I 1 M :=
  IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)

/-- Smooth manifolds are $C^2$ manifolds. -/
local instance instManifoldTwoCounterexamples : IsManifold I 2 M :=
  IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)

/-- A $C^1$ Riemannian bundle is a continuous Riemannian bundle. -/
local instance instContRiemCounterexamples :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 1)
    (F := E) (V := fun x : M ↦ TangentSpace I x)

/-- On an open subset `Ω` of a Hausdorff boundaryless $\sigma$-compact smooth Riemannian manifold
with a $C^1$ Riemannian metric, any $C^2$ function `v : M → ℝ` satisfying the classical semilinear
equation `laplaceBeltrami I v x = -laneEmdenNonlin a q (v x)` for all `x ∈ Ω` is a weak solution
`IsLaneEmdenPLaplaceSolOn I 2 a q Ω v` of $\Delta_2 v + a v^q = 0$ on `Ω`. -/
theorem isLaneEmdenPLaplaceSolOn_two_of_laplaceBeltrami_eq
    {a q : ℝ} {Ω : Set M} (hΩ : IsOpen Ω) {v : M → ℝ}
    (hv : ContMDiffOn I 𝓘(ℝ) 2 v Ω)
    (hpde : ∀ x ∈ Ω, laplaceBeltrami I v x = -laneEmdenNonlin a q (v x)) :
    IsLaneEmdenPLaplaceSolOn I 2 a q Ω v := by
  let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
  rw [isLaneEmdenPLaplaceSolOn_iff, isWeakPLaplaceSolOn_iff]
  refine ⟨hv.of_le one_le_two, fun φ hφ hφc hφΩ ↦ ?_⟩
  obtain ⟨σ, hσ, hσ1, -, hσΩ, -⟩ :=
    hφc.exists_contMDiff_one_nhds_tsupport_subset I hΩ hφΩ
  have hgradΩ : ContMDiffOn I I.tangent 1 (T% (mgradient I v)) Ω := fun x hx ↦
    (contMDiffAt_mgradient (I := I) (n := 1)
      (by simpa only [one_add_one_eq_two] using
        hv.contMDiffAt (hΩ.mem_nhds hx))).contMDiffWithinAt
  set X : (x : M) → TangentSpace I x := σ • mgradient I v
  have hX : ContMDiff I I.tangent 1 (T% X) :=
    ((hσ.of_le (by simp)).contMDiffOn (s := Ω)).smul_section_of_tsupport hΩ hσΩ hgradΩ
  have hφ_zero : ∀ x ∉ tsupport φ, φ x = 0 := fun x hx ↦ image_eq_zero_of_notMem_tsupport hx
  have hgφ_zero : ∀ x ∉ tsupport φ, mgradient I φ x = 0 := fun x hx ↦
    mgradient_eq_zero_iff.mpr ((notMem_tsupport_iff_eventuallyEq.mp hx).mvfderiv_eq.trans
      mvfderiv_zero)
  have hlhs_pt : ∀ x, φ x * divergence I X x = -(laneEmdenNonlin a q (v x) * φ x) := fun x ↦ by
    by_cases hx : x ∈ tsupport φ
    · have hxΩ : x ∈ Ω := hφΩ hx
      have hσ_nhds : σ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
        Filter.mem_of_superset (mem_nhdsSet_iff_forall.mp hσ1 x hx) fun y hy ↦ hy
      have hX_ev : X =ᶠ[𝓝 x] mgradient I v := by
        filter_upwards [hσ_nhds] with y hy
        change σ y • mgradient I v y = _
        rw [hy, one_smul]
      have hgv_md : MDiffAt (T% (mgradient I v)) x :=
        (hgradΩ.contMDiffAt (hΩ.mem_nhds hxΩ)).mdifferentiableAt one_ne_zero
      have hX_md : MDiffAt (T% X) x := (hX x).mdifferentiableAt one_ne_zero
      have hdiv : divergence I X x = laplaceBeltrami I v x := by
        rw [laplaceBeltrami_def, divergence_def, divergence_def,
          (leviCivitaConnection I M).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
            hX_md hgv_md Filter.univ_mem hX_ev]
      rw [hdiv, hpde x hxΩ]
      ring
    · rw [hφ_zero x hx, zero_mul, mul_zero, neg_zero]
  have hrhs_pt : ∀ x, mvfderiv I φ x (X x) =
      inner ℝ (TauCeti.PDE.pLaplaceVec 2 (mgradient I v x)) (mgradient I φ x) := fun x ↦ by
    rw [TauCeti.PDE.pLaplaceVec_two, ← inner_mgradient_right]
    by_cases hx : x ∈ tsupport φ
    · have hσx : σ x = 1 := mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp hσ1 x hx)
      change inner ℝ (σ x • mgradient I v x) (mgradient I φ x) = _
      rw [hσx, one_smul]
    · rw [hgφ_zero x hx, inner_zero_right, inner_zero_right]
  have hibp := integral_mul_divergence hφ hφc hX
  have hlhs_int : ∫ x, φ x * divergence I X x ∂riemannianVolume I M =
      -∫ x in Ω, laneEmdenNonlin a q (v x) * φ x ∂riemannianVolume I M := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hlhs_pt), integral_neg,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [hφ_zero x fun h ↦ hx (hφΩ h), mul_zero]]
  have hrhs_int : ∫ x, mvfderiv I φ x (X x) ∂riemannianVolume I M =
      ∫ x in Ω, inner ℝ (TauCeti.PDE.pLaplaceVec 2 (mgradient I v x)) (mgradient I φ x)
        ∂riemannianVolume I M := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [hgφ_zero x fun h ↦ hx (hφΩ h), inner_zero_right]]
    exact integral_congr_ae (Filter.Eventually.of_forall hrhs_pt)
  rw [hlhs_int, hrhs_int] at hibp
  linarith

end ClassicalToWeak

/-! ### 2. Errata Counterexamples, Exponent Sharpness, and Geodesic-Ball Witnesses -/

section EuclideanCounterexamples

/-- The standard flat Riemannian metric on a real inner product space is continuous. -/
local instance instContRiemVectorSpaceCounterexamples
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] :
    IsContinuousRiemannianBundle F (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, F)) (n := ω)

private lemma laplaceBeltrami_exp_coord0 (x : EuclideanSpace ℝ (Fin 3)) :
    laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (y 0)) x = Real.exp (x 0) := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := innerSL ℝ e₀
  have hL_apply : ∀ y : EuclideanSpace ℝ (Fin 3), L y = y 0 := fun y ↦ by
    simp [L, e₀, EuclideanSpace.inner_single_left]
  have hL_cd : ContDiff ℝ 2 L := L.contDiff
  have hL_cmd : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ) 2 L :=
    contMDiff_iff_contDiff.mpr hL_cd
  have hL_fderiv : fderiv ℝ L = fun _ ↦ L := funext fun _ ↦ L.fderiv
  have hΔL : laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) L x = 0 := by
    rw [laplaceBeltrami_eq_laplacian hL_cd x, TauCeti.laplacian_eq_traceL, hL_fderiv,
      fderiv_const_apply, map_zero]
  have hgrad_eq : gradient L x = e₀ := by
    apply ext_inner_right ℝ
    intro w
    rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient, L.fderiv]
    rfl
  have hgradL_sq : ‖mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) L x‖ ^ 2 = 1 := by
    rw [norm_mgradient_eq_norm_gradient_of_eq rfl L x, hgrad_eq, ← real_inner_self_eq_norm_sq]
    simp [e₀]
  have hcomp := laplaceBeltrami_comp 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) isOpen_univ
    Real.contDiff_exp.contDiffOn hL_cmd (fun _ ↦ mem_univ _) x
  have hfun : (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (y 0)) = Real.exp ∘ L := by
    ext y
    simp [hL_apply]
  rw [hfun, hcomp, hΔL, hgradL_sq, Real.deriv_exp, Real.deriv_exp, hL_apply]
  ring

/-- Counterexample on `EuclideanSpace ℝ (Fin 3)` (`n = 3 > 2`, complete, non-compact, nonnegative
Ricci curvature) showing that when `a = 0` and `(p, q) = (2, 2)`, both `Cond1 3 0 2 2` and
`Cond2 3 2 2` hold simultaneously, yet the constant function `v ≡ 1` is a global positive weak
solution of $\Delta_2 v + 0 \cdot v^2 = 0$. -/
theorem erratum_thm2_a_eq_zero :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 ∧
    2 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) ∧
    CompleteSpace (EuclideanSpace ℝ (Fin 3)) ∧
    ¬ CompactSpace (EuclideanSpace ℝ (Fin 3)) ∧
    (∀ (x : EuclideanSpace ℝ (Fin 3))
        (V : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x),
      0 ≤ (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3))).ricciTensor x V V) ∧
    (1 : ℝ) < 2 ∧
    Cond1 3 0 2 2 ∧
    Cond2 3 2 2 ∧
    AdmissibleParams 3 0 2 2 ∧
    (∀ x : EuclideanSpace ℝ (Fin 3),
      0 < Function.const (EuclideanSpace ℝ (Fin 3)) (1 : ℝ) x) ∧
    IsLaneEmdenPLaplaceSolOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 0 2 Set.univ
      (Function.const (EuclideanSpace ℝ (Fin 3)) 1) := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  refine ⟨hdim, by omega, inferInstance, not_compactSpace_iff.mpr inferInstance,
    fun x V ↦ by rw [ricciTensor_leviCivitaConnection_model_space x]; simp,
    by norm_num, cond1_zero_a 3 2 2, ?_, admissibleParams_zero_a 3 2 2,
    fun _ ↦ zero_lt_one,
    isLaneEmdenPLaplaceSolOn_const_zero_a 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟩
  rw [cond2_iff]
  norm_num

/-- Explicit negation on `EuclideanSpace ℝ (Fin 3)` of the unguarded non-existence statement in
Theorem 1.3 without the hypothesis `a ≠ 0`, deduced directly from
`erratum_thm2_a_eq_zero`. -/
theorem not_theorem1_3_on_euclidean_r3_without_a_ne_zero :
    ¬ (∀ {p a q : ℝ}, 1 < p →
      AdmissibleParams (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) a p q →
      ¬ ∃ v : EuclideanSpace ℝ (Fin 3) → ℝ,
        (∀ x : EuclideanSpace ℝ (Fin 3), 0 < v x) ∧
        IsLaneEmdenPLaplaceSolOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p a q Set.univ v) := by
  intro h
  obtain ⟨hdim, -, -, -, -, hp, -, -, hadm, hv_pos, hv_sol⟩ := erratum_thm2_a_eq_zero
  exact @h 2 0 2 hp (hdim.symm ▸ hadm) ⟨_, hv_pos, hv_sol⟩

/-- One-dimensional sharpness witness on `ℝ` (`Module.finrank ℝ ℝ = 1`, complete, non-compact, flat
Ricci curvature): at `(a, p, q) = (-1, 2, 1)` with `a ≠ 0`, `Real.cosh` is a global strictly
positive weak solution of $\Delta_2 v - v = 0$ satisfying `Real.cosh 1 ≠ Real.cosh 0` and
`¬ (Real.cosh 1 ≤ Real.cosh 0 * Real.exp 0)`, showing that dimension `2 ≤ n` (where `n - 1 > 0`) is
essential for global non-existence and `κ = 0` Harnack constancy. -/
theorem sharpness_dim_two_guard_cosh :
    Module.finrank ℝ ℝ = 1 ∧
    CompleteSpace ℝ ∧
    ¬ CompactSpace ℝ ∧
    (∀ (x : ℝ) (V : TangentSpace 𝓘(ℝ, ℝ) x),
      0 ≤ (leviCivitaConnection 𝓘(ℝ, ℝ) ℝ).ricciTensor x V V) ∧
    (-1 : ℝ) ≠ 0 ∧
    (1 : ℝ) < 2 ∧
    (∀ x : ℝ, 0 < Real.cosh x) ∧
    IsLaneEmdenPLaplaceSolOn 𝓘(ℝ, ℝ) 2 (-1) 1 Set.univ Real.cosh ∧
    Real.cosh 1 ≠ Real.cosh 0 ∧
    ¬ (Real.cosh 1 ≤ Real.cosh 0 * Real.exp 0) := by
  have hsol : IsLaneEmdenPLaplaceSolOn 𝓘(ℝ, ℝ) 2 (-1) 1 Set.univ Real.cosh := by
    refine isLaneEmdenPLaplaceSolOn_two_of_laplaceBeltrami_eq 𝓘(ℝ, ℝ) isOpen_univ
      (contMDiff_iff_contDiff.mpr Real.contDiff_cosh).contMDiffOn fun x _ ↦ ?_
    rw [laplaceBeltrami_eq_laplacian Real.contDiff_cosh x,
      InnerProductSpace.laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ, iteratedDeriv_one,
      Real.deriv_cosh, Real.deriv_sinh, laneEmdenNonlin_def, Real.rpow_one]
    ring
  have hgt : Real.cosh 0 < Real.cosh 1 := by
    rw [Real.cosh_zero]
    exact Real.one_lt_cosh.mpr one_ne_zero
  refine ⟨Module.finrank_self ℝ, inferInstance, not_compactSpace_iff.mpr inferInstance,
    fun x V ↦ by rw [ricciTensor_leviCivitaConnection_model_space x]; simp,
    by norm_num, by norm_num, Real.cosh_pos, hsol, hgt.ne', ?_⟩
  rw [Real.exp_zero, mul_one]
  exact not_le.mpr hgt

/-- Sharpness of the strict lower bound `p - 1 < q` for `a < 0` on `EuclideanSpace ℝ (Fin 3)`
(`n = 3 > 2`, complete, non-compact, vanishing Ricci curvature): at the boundary parameters
`(a, p, q) = (-1, 2, 1)` (`q = p - 1`), both `AdmissibleParams 3 (-1) 2 1` and
`CorollaryParams 3 (-1) 2 1` fail, and `v(x) = exp(x 0)` is a global non-constant strictly positive
weak solution of $\Delta_2 v - v = 0$. -/
theorem sharpness_q_eq_p_sub_one_exp :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 ∧
    2 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) ∧
    CompleteSpace (EuclideanSpace ℝ (Fin 3)) ∧
    ¬ CompactSpace (EuclideanSpace ℝ (Fin 3)) ∧
    (∀ (x : EuclideanSpace ℝ (Fin 3))
        (V : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x),
      (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3))).ricciTensor x V V = 0) ∧
    (1 : ℝ) < 2 ∧
    (-1 : ℝ) < 0 ∧
    ¬ AdmissibleParams 3 (-1) 2 1 ∧
    ¬ CorollaryParams 3 (-1) 2 1 ∧
    (∀ x : EuclideanSpace ℝ (Fin 3), 0 < Real.exp (x 0)) ∧
    IsLaneEmdenPLaplaceSolOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 (-1) 1 Set.univ
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (x 0)) ∧
    (∃ x y : EuclideanSpace ℝ (Fin 3), Real.exp (x 0) ≠ Real.exp (y 0)) := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hnadm : ¬ AdmissibleParams 3 (-1) 2 1 := by
    rw [admissibleParams_iff, cond1_iff, cond2_iff]
    norm_num
  have hncor : ¬ CorollaryParams 3 (-1) 2 1 := by
    rw [corollaryParams_iff]
    norm_num
  have hcd : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (x 0)) := by
    let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single 0 1)
    have hfun : (fun x : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (x 0)) = Real.exp ∘ L := by
      ext x
      simp [L, EuclideanSpace.inner_single_left]
    rw [hfun]
    exact Real.contDiff_exp.comp L.contDiff
  have hsol : IsLaneEmdenPLaplaceSolOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 (-1) 1 Set.univ
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (x 0)) := by
    refine isLaneEmdenPLaplaceSolOn_two_of_laplaceBeltrami_eq
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) isOpen_univ
      (contMDiff_iff_contDiff.mpr hcd).contMDiffOn fun x _ ↦ ?_
    rw [laplaceBeltrami_exp_coord0 x, laneEmdenNonlin_def, Real.rpow_one]
    ring
  refine ⟨hdim, by omega, inferInstance, not_compactSpace_iff.mpr inferInstance,
    fun x V ↦ by rw [ricciTensor_leviCivitaConnection_model_space x]; simp,
    by norm_num, by norm_num, hnadm, hncor, fun x ↦ Real.exp_pos (x 0), hsol, ?_⟩
  refine ⟨EuclideanSpace.single 0 1, 0, ?_⟩
  simp

/-- Concrete geodesic-ball non-vacuity and non-tautology witness on `EuclideanSpace ℝ (Fin 3)`
(`n = 3 > 2`, complete, vanishing Ricci curvature) at `(a, p, q) = (6, 2, 0)` on `Metric.ball 0 2`:
`Cond1 3 6 2 0`, `AdmissibleParams 3 6 2 0`, and `CorollaryParams 3 6 2 0` hold; the quadratic
profile `v(x) = 5 - ‖x‖ ^ 2` is strictly positive and solves $\Delta_2 v + 6 v^0 = 0$ weakly on
`Metric.ball 0 2` with strictly positive gradient ratio `‖∇v(x)‖ ^ 2 / v(x) ^ 2` inside the
half-ball `Metric.ball 0 1`; and `Function.const _ 1` is not a weak solution on `Metric.ball 0 2`.
-/
theorem euclidean_r3_ball_pos_sol_witness :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 ∧
    2 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) ∧
    CompleteSpace (EuclideanSpace ℝ (Fin 3)) ∧
    (∀ (x : EuclideanSpace ℝ (Fin 3))
        (V : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x),
      (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3))).ricciTensor x V V = 0) ∧
    (1 : ℝ) < 2 ∧
    (0 : ℝ) < 6 ∧
    Cond1 3 6 2 0 ∧
    AdmissibleParams 3 6 2 0 ∧
    CorollaryParams 3 6 2 0 ∧
    (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 2, 0 < 5 - ‖x‖ ^ 2) ∧
    IsLaneEmdenPLaplaceSolOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 6 0
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 2)
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ 5 - ‖x‖ ^ 2) ∧
    (∃ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
      0 < ‖mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
            (fun y : EuclideanSpace ℝ (Fin 3) ↦ 5 - ‖y‖ ^ 2) x‖ ^ 2 /
          (5 - ‖x‖ ^ 2) ^ 2) ∧
    ¬ IsLaneEmdenPLaplaceSolOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 6 0
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 2)
        (Function.const (EuclideanSpace ℝ (Fin 3)) 1) := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hcond1 : Cond1 3 6 2 0 := by
    rw [cond1_iff]
    norm_num
  have hcor : CorollaryParams 3 6 2 0 := by
    rw [corollaryParams_iff]
    norm_num
  set v : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ 5 - ‖x‖ ^ 2
  have hv_pos : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 2, 0 < v x := fun x hx ↦ by
    have hnorm : ‖x‖ < 2 := by simpa only [mem_ball_zero_iff] using hx
    have hnn : 0 ≤ ‖x‖ := norm_nonneg x
    dsimp only [v]
    nlinarith
  have hv_cmd : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ) 2 v :=
    contMDiff_iff_contDiff.mpr (contDiff_const.sub (contDiff_norm_sq ℝ))
  have hsol : IsLaneEmdenPLaplaceSolOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 6 0
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 2) v := by
    refine isLaneEmdenPLaplaceSolOn_two_of_laplaceBeltrami_eq
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) Metric.isOpen_ball hv_cmd.contMDiffOn fun x _ ↦ ?_
    change laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      ((fun _ : EuclideanSpace ℝ (Fin 3) ↦ (5 : ℝ)) - fun y ↦ ‖y‖ ^ 2) x = _
    have hconst_lap : laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (5 : ℝ)) x = 0 := by
      rw [laplaceBeltrami_eq_laplacian contDiff_const x, InnerProductSpace.laplacian_const]
      rfl
    rw [laplaceBeltrami_sub 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) contMDiff_const
      (contMDiff_iff_contDiff.mpr (contDiff_norm_sq ℝ)) x, hconst_lap,
      laplaceBeltrami_norm_sq x, hdim, laneEmdenNonlin_def, Real.rpow_zero]
    norm_num
  have hgrad_pos : ∃ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
      0 < ‖mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) v x‖ ^ 2 / (v x) ^ 2 := by
    let x₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 / 2 : ℝ)
    have hx₀_sq : ‖x₀‖ ^ 2 = 1 / 4 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [x₀, EuclideanSpace.inner_single_left, PiLp.single_apply, ↓reduceIte]
      norm_num
    have hx₀_lt1 : ‖x₀‖ < 1 := by
      nlinarith [norm_nonneg x₀]
    have hx₀_ball1 : x₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      mem_ball_zero_iff.mpr hx₀_lt1
    have hx₀_ball2 : x₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 2 :=
      ball_subset_ball (by norm_num) hx₀_ball1
    have hv_x₀ : 0 < v x₀ := hv_pos x₀ hx₀_ball2
    have hgv_ne : mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) v x₀ ≠ 0 := fun h0 ↦ by
      have hin := inner_mgradient_model_space v x₀ x₀
      rw [h0, inner_zero_left] at hin
      have hfd : fderiv ℝ v x₀ x₀ = -2 * ‖x₀‖ ^ 2 := by
        change fderiv ℝ ((fun _ : EuclideanSpace ℝ (Fin 3) ↦ (5 : ℝ)) -
          fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 2) x₀ x₀ = _
        rw [fderiv_sub (differentiableAt_const (5 : ℝ))
          ((contDiff_norm_sq ℝ (n := 1)).differentiable one_ne_zero x₀),
          sub_apply, fderiv_const_apply, zero_apply,
          fderiv_norm_sq_apply, zero_sub, smul_apply, innerSL_apply_apply,
          real_inner_self_eq_norm_sq, nsmul_eq_mul]
        ring
      linarith [hin, hfd, hx₀_sq]
    have hgn_pos : 0 < ‖mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) v x₀‖ :=
      norm_pos_iff.mpr hgv_ne
    exact ⟨x₀, hx₀_ball1, by positivity⟩
  have hnot_const : ¬ IsLaneEmdenPLaplaceSolOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 6 0
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 2)
      (Function.const (EuclideanSpace ℝ (Fin 3)) 1) := fun hconst ↦ by
    have ha0 := a_eq_zero_of_isLaneEmdenPLaplaceSolOn_const_pos
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) Metric.isOpen_ball
      (Metric.nonempty_ball.mpr (by norm_num)) zero_lt_one hconst
    norm_num at ha0
  exact ⟨hdim, by omega, inferInstance,
    fun x V ↦ by rw [ricciTensor_leviCivitaConnection_model_space x]; simp,
    by norm_num, by norm_num, hcond1, admissibleParams_iff.mpr (Or.inl hcond1),
    hcor, hv_pos, hsol, hgrad_pos, hnot_const⟩

end EuclideanCounterexamples

end Papers.arxiv_2304_08238

end
