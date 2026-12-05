module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florent Barret, Niccolò Torri,
   "Hydrodynamic limit of the Schelling model with spontaneous Glauber and Kawasaki dynamics",
   arXiv:2302.09866v2, https://arxiv.org/abs/2302.09866, DOI: https://doi.org/10.1214/24-ejp1078.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09866.Model
public import Papers.arxiv_2302_09866.Nonlinearities
public import Papers.arxiv_2302_09866.TorusDampedSemigroup

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Gradient Flow Formulations and Mixing-Regime Entropy Dissipation

Formalizes the gradient-form PDE identity and the two gradient-flow formulations of the Schelling
hydrodynamic limit PDE on $\mathbb{T}^d$ in Section 3.2 (lines 461–465 and Remark 3.3, lines
493–531) of `arXiv:2302.09866v2` under standard Lean axioms:

1. **Gradient-form drift identity**: $\gamma'_{\infty, \beta}(p) = -\beta(1 - 2p) - g_\infty(p)$.
2. **Classical $L^2(\mathbb{T}^d)$ free energy $\mathcal{F}(u)$**: periodic gradient, divergence,
   and Laplacian on `UnitAddTorus (Fin d)`, Green's identity, global $u \equiv 1/2$ minimizer
   characterization, first variation $\delta\mathcal{F}(u) = -2\alpha\Delta u +
   \gamma'_{\infty, \beta}(u)$, and dissipation $\frac{\mathrm{d}}{\mathrm{d}t}\mathcal{F}(u(t)) =
   -\int (\partial_t u)^2 \le 0$.
3. **Wasserstein-like entropy $\mathcal{H}(u)$ and mobility $\mathcal{K}(u)$**: variational
   derivative $\delta\mathcal{H}(u) = \log(2u)$, Pinsker lower bound and unique $u \equiv 1/2$
   minimizer, the three-way mixing-regime equivalence, positive-definiteness of $\mathcal{K}(u)$,
   $\mathcal{K}(u)(\delta\mathcal{H}(u)) = -2\alpha\Delta u + \gamma'_{\infty, \beta}(u)$, and
   exponential entropy and $L^2(\mathbb{T}^d)$ relaxation to $1/2$ at rate $c > 0$.

## Main declarations

- **Drift identity & periodic operators**: `schellingGammaInfDeriv_eq_neg_drift`,
  `deriv_schellingGammaInf_eq_neg_drift`, `torusGrad`, `torusDiv`, `torusLaplacian`,
  `torusDiv_torusGrad_eq_torusLaplacian`, `integral_torusDiv_eq_zero`,
  `integral_mul_torusDiv_eq_neg_integral_inner_torusGrad`,
  `integral_mul_torusLaplacian_eq_neg_integral_inner_torusGrad`.
- **Classical $L^2(\mathbb{T}^d)$ gradient flow**: `schellingL2Energy`, `schellingL2FirstVar`,
  `schellingL2Energy_const`, `schellingL2Energy_nonneg_of_lt_mid`,
  `schellingL2Energy_eq_zero_iff_of_lt_mid`, `schellingL2Energy_eq_zero_iff_of_lt_left`,
  `hasDerivAt_schellingL2Energy_add_smul`, `hasDerivAt_schellingL2Energy_along_pde`,
  `antitoneOn_schellingL2Energy_along_pde`.
- **Wasserstein-like entropy gradient flow**: `schellingEntropyDensity`,
  `hasDerivAt_schellingEntropyDensity`, `schellingEntropyDensity_nonneg`,
  `schellingEntropyDensity_eq_zero_iff`, `sub_half_sq_le_two_mul_schellingEntropyDensity`,
  `schellingEntropyFunctional`, `schellingEntropyFunctional_nonneg`,
  `schellingEntropyFunctional_eq_zero_iff`,
  `integral_sub_half_sq_le_two_mul_schellingEntropyFunctional`, `schellingMobilityWeight`,
  `continuousAt_schellingMobilityWeight_half`, `forall_schellingMobilityWeight_pos_iff`,
  `thresholdMin_lt_schellingPhaseLeft_iff`, `not_forall_schellingMobilityWeight_pos_half`,
  `schellingMobilityOp`, `schellingMobilityQuadForm`, `integral_mul_schellingMobilityOp_eq`,
  `schellingMobilityQuadForm_nonneg`, `schellingMobilityQuadForm_eq_zero_iff`,
  `schellingMobilityOp_log_two_mul`, `integral_torusLaplacian_mul_log_two_mul`,
  `schellingMixingRate`, `schellingMixingRate_pos`,
  `schellingMixingRate_mul_schellingEntropyDensity_le`,
  `neg_integral_schellingGammaInfDeriv_mul_log_le`,
  `neg_integral_schellingGammaInfDeriv_mul_log_le_of_continuous`,
  `le_mul_exp_and_tendsto_zero_of_hasDerivAt_le_neg_mul`,
  `hasDerivAt_schellingEntropyFunctional_along_pde`,
  `schellingEntropyFunctional_le_mul_exp_along_pde`.

## Source correspondence

Corresponds to `schelling_fin1_arxiv_fev2023_v2.tex`:
- Section 3.2, lines 461–465 (gradient-form drift identity): `schellingGammaInfDeriv_eq_neg_drift`,
  `deriv_schellingGammaInf_eq_neg_drift`.
- Section 3.2, Remark 3.3(1), lines 496–501 & 512 ($L^2$ free energy $\mathcal{F}(u)$):
  `schellingL2Energy`, `schellingL2FirstVar`, `schellingL2Energy_const`,
  `schellingL2Energy_nonneg_of_lt_mid`, `schellingL2Energy_eq_zero_iff_of_lt_mid`,
  `schellingL2Energy_eq_zero_iff_of_lt_left`, `hasDerivAt_schellingL2Energy_add_smul`,
  `hasDerivAt_schellingL2Energy_along_pde`, `antitoneOn_schellingL2Energy_along_pde`.
- Section 3.2, Remark 3.3(2), lines 502–531 (entropy $\mathcal{H}(u)$, mobility $\mathcal{K}(u)$,
  mixing-regime equivalences lines 515–521, and linear entropy dissipation lines 528–531):
  `schellingEntropyDensity` through `schellingEntropyFunctional_le_mul_exp_along_pde`.

## Formalization notes

None.
-/

public section
noncomputable section

open Filter Function InnerProductSpace Laplacian MeasureTheory Metric Real Set Topology WithLp
open scoped BigOperators ContDiff Gradient RealInnerProductSpace

namespace Papers.arxiv_2302_09866

/-! ### 1. Gradient-Form Drift Identity and Periodic Differential Operators on $\mathbb{T}^d$ -/

/-- Exact algebraic identity $\gamma'_{\infty, \beta}(p) = -\beta(1 - 2p) - g_\infty(p)$ across
$\mathbb{R}$. -/
theorem schellingGammaInfDeriv_eq_neg_drift (T β p : ℝ) :
    schellingGammaInfDeriv T β p = -β * (1 - 2 * p) - schellingGInf T p := by
  have hp0 := thresholdMin_le_half T
  rw [schellingGammaInfDeriv_def, schellingGInf_def]; split_ifs <;> linarith

/-- Away from $\{p_0(T), 1 - p_0(T)\}$, `deriv (schellingGammaInf T β) p` equals
$-\beta(1 - 2p) - g_\infty(p)$. -/
theorem deriv_schellingGammaInf_eq_neg_drift {T β p : ℝ}
    (hne₁ : p ≠ thresholdMin T) (hne₂ : p ≠ 1 - thresholdMin T) :
    deriv (schellingGammaInf T β) p = -β * (1 - 2 * p) - schellingGInf T p := by
  rw [(hasDerivAt_schellingGammaInf hne₁ hne₂).deriv, schellingGammaInfDeriv_eq_neg_drift]

/-- Threshold characterization $p_0(T) < 1/2 \iff T \ne 1/2$. -/
theorem thresholdMin_lt_half_iff {T : ℝ} : thresholdMin T < 1 / 2 ↔ T ≠ 1 / 2 := by
  rw [thresholdMin_def, min_lt_iff]
  refine ⟨fun h heq ↦ by subst heq; rcases h with h | h <;> linarith, fun hne ↦ ?_⟩
  rcases lt_or_gt_of_ne hne with h | h
  · exact Or.inl h
  · exact Or.inr (by linarith)

/-- Spatial gradient $\nabla u(x) \in \mathbb{R}^d$ of $u : \mathbb{T}^d \to \mathbb{R}$. -/
def torusGrad {d : ℕ} (u : UnitAddTorus (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∇ (fun h : EuclideanSpace ℝ (Fin d) ↦ u (torusProj h + x)) 0

theorem torusGrad_def {d : ℕ} (u : UnitAddTorus (Fin d) → ℝ) (x : UnitAddTorus (Fin d)) :
    torusGrad u x = ∇ (fun h : EuclideanSpace ℝ (Fin d) ↦ u (torusProj h + x)) 0 := by rfl

/-- Spatial divergence $\nabla \cdot V(x)$ of $V : \mathbb{T}^d \to \mathbb{R}^d$. -/
def torusDiv {d : ℕ} (V : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : UnitAddTorus (Fin d)) : ℝ :=
  ∑ i : Fin d, fderiv ℝ (fun h : EuclideanSpace ℝ (Fin d) ↦ (V (torusProj h + x)).ofLp i) 0
    (EuclideanSpace.single i 1)

theorem torusDiv_def {d : ℕ} (V : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : UnitAddTorus (Fin d)) :
    torusDiv V x = ∑ i : Fin d,
      fderiv ℝ (fun h : EuclideanSpace ℝ (Fin d) ↦ (V (torusProj h + x)).ofLp i) 0
        (EuclideanSpace.single i 1) := by rfl

/-- Spatial Laplacian $\Delta u(x)$ of $u : \mathbb{T}^d \to \mathbb{R}$. -/
def torusLaplacian {d : ℕ} (u : UnitAddTorus (Fin d) → ℝ) (x : UnitAddTorus (Fin d)) : ℝ :=
  Δ (fun h : EuclideanSpace ℝ (Fin d) ↦ u (torusProj h + x)) 0

theorem torusLaplacian_def {d : ℕ} (u : UnitAddTorus (Fin d) → ℝ) (x : UnitAddTorus (Fin d)) :
    torusLaplacian u x = Δ (fun h : EuclideanSpace ℝ (Fin d) ↦ u (torusProj h + x)) 0 := by rfl

@[simp] theorem torusGrad_torusProj {d : ℕ} (u : UnitAddTorus (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    torusGrad u (torusProj z) = ∇ (fun y : EuclideanSpace ℝ (Fin d) ↦ u (torusProj y)) z := by
  rw [torusGrad_def]; simp only [← torusProj_add, gradient]
  rw [fderiv_comp_add_right (f := fun y ↦ u (torusProj y)) z, zero_add]

theorem norm_torusGrad_torusProj {d : ℕ} (u : UnitAddTorus (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    ‖torusGrad u (torusProj z)‖ =
      ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ u (torusProj y)) z‖ := by
  rw [torusGrad_torusProj, TauCeti.norm_gradient_eq_norm_fderiv]

@[simp] theorem torusGrad_const {d : ℕ} (c : ℝ) (x : UnitAddTorus (Fin d)) :
    torusGrad (fun _ : UnitAddTorus (Fin d) ↦ c) x = 0 := by
  obtain ⟨z, rfl⟩ := surjective_torusProj d x; simp [torusGrad_torusProj, gradient]

@[simp] theorem torusDiv_torusProj {d : ℕ} (V : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) :
    torusDiv V (torusProj z) = ∑ i : Fin d,
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ (V (torusProj y)).ofLp i) z
        (EuclideanSpace.single i 1) := by
  rw [torusDiv_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [← torusProj_add]
  rw [fderiv_comp_add_right (f := fun y ↦ (V (torusProj y)).ofLp i) z, zero_add]

@[simp] theorem torusLaplacian_torusProj {d : ℕ} (u : UnitAddTorus (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    torusLaplacian u (torusProj z) =
      Δ (fun y : EuclideanSpace ℝ (Fin d) ↦ u (torusProj y)) z := by
  rw [torusLaplacian_def]; simp only [← torusProj_add]
  simpa [zero_add] using congr_fun (TauCeti.laplacian_comp_add_right (fun y ↦ u (torusProj y)) z) 0

@[simp] theorem torusLaplacian_const {d : ℕ} (c : ℝ) (x : UnitAddTorus (Fin d)) :
    torusLaplacian (fun _ : UnitAddTorus (Fin d) ↦ c) x = 0 := by
  obtain ⟨z, rfl⟩ := surjective_torusProj d x
  rw [torusLaplacian_torusProj, TauCeti.laplacian_eq_traceL]; simp

private lemma continuous_of_comp_torusProj {d : ℕ} {X : Type*} [TopologicalSpace X]
    {f : UnitAddTorus (Fin d) → X}
    (hf : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦ f (torusProj y)) : Continuous f :=
  (isOpenQuotientMap_torusProj d).isQuotientMap.continuous_iff.2 hf

private lemma integrable_of_continuous_torus {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : UnitAddTorus (Fin d) → E} (hf : Continuous f) : Integrable f :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma continuous_torusGrad {d : ℕ} {u : UnitAddTorus (Fin d) → ℝ}
    (hu : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin d) ↦ u (torusProj y))) :
    Continuous (torusGrad u) := by
  refine continuous_of_comp_torusProj ?_; simp_rw [torusGrad_torusProj]
  exact hu.continuous_gradient one_ne_zero

private lemma contDiff_torusGrad_comp {d : ℕ} {u : UnitAddTorus (Fin d) → ℝ}
    (hu : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ u (torusProj y))) :
    ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin d) ↦ torusGrad u (torusProj y)) := by
  simp_rw [torusGrad_torusProj]; exact hu.gradient_right (by norm_num)

private lemma continuous_sum_finset {ι X Y : Type*} [TopologicalSpace X] [AddCommMonoid Y]
    [TopologicalSpace Y] [ContinuousAdd Y] (s : Finset ι) {f : ι → X → Y}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {ι α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  have hsum_int (t : Finset ι) (ht : ∀ i ∈ t, Integrable (f i) μ) :
      Integrable (fun x ↦ ∑ i ∈ t, f i x) μ := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert b t hb iht =>
      simp_rw [Finset.sum_insert hb]
      exact (ht b (Finset.mem_insert_self b t)).add
        (iht fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (hsum_int s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma contDiff_ofLp_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} {n : WithTop ℕ∞} {W : E → EuclideanSpace ℝ (Fin d)} (hW : ContDiff ℝ n W)
    (i : Fin d) : ContDiff ℝ n (fun y ↦ (W y).ofLp i) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).comp hW

private lemma continuous_torusDiv {d : ℕ} {V : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hV : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin d) ↦ V (torusProj y))) :
    Continuous (torusDiv V) := by
  refine continuous_of_comp_torusProj ?_; simp_rw [torusDiv_torusProj]
  exact continuous_sum_finset Finset.univ fun i _ ↦
    ((contDiff_ofLp_comp hV i).continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma continuous_torusLaplacian {d : ℕ} {u : UnitAddTorus (Fin d) → ℝ}
    (hu : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ u (torusProj y))) :
    Continuous (torusLaplacian u) := by
  refine continuous_of_comp_torusProj ?_; simp_rw [torusLaplacian_torusProj]
  exact hu.continuous_laplacian

private lemma gradient_ofLp_eq_fderiv_single {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (∇ F z).ofLp i = fderiv ℝ F z (EuclideanSpace.single i 1) := by
  have h := inner_gradient_left (f := F) (x := z) (y := EuclideanSpace.single i (1 : ℝ))
  rw [EuclideanSpace.inner_single_right] at h; simpa using h

/-- For $C^2$ periodic $u : \mathbb{T}^d \to \mathbb{R}$, $\nabla \cdot (\nabla u) = \Delta u$. -/
theorem torusDiv_torusGrad_eq_torusLaplacian {d : ℕ} {u : UnitAddTorus (Fin d) → ℝ}
    (hu : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ u (torusProj y)))
    (x : UnitAddTorus (Fin d)) : torusDiv (torusGrad u) x = torusLaplacian u x := by
  obtain ⟨z, rfl⟩ := surjective_torusProj d x
  rw [torusDiv_torusProj, torusLaplacian_torusProj]
  set F : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ u (torusProj y)
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin d) ℝ)
    ((hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦ (torusGrad u (torusProj y)).ofLp i) =
      fun y ↦ fderiv ℝ F y (EuclideanSpace.single i 1) by
    ext y; rw [torusGrad_torusProj, gradient_ofLp_eq_fderiv_single F y i],
    EuclideanSpace.basisFun_apply]

private lemma integral_partial_torus_eq_zero {d : ℕ} {g : UnitAddTorus (Fin d) → ℝ}
    (hg : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin d) ↦ g (torusProj y))) (i : Fin d) :
    ∫ x : UnitAddTorus (Fin d),
      fderiv ℝ (fun h : EuclideanSpace ℝ (Fin d) ↦ g (torusProj h + x)) 0
        (EuclideanSpace.single i 1) = 0 := by
  set e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  set dg : UnitAddTorus (Fin d) → ℝ := fun x ↦
    fderiv ℝ (fun h : EuclideanSpace ℝ (Fin d) ↦ g (torusProj h + x)) 0 e
  have hdg_proj (z : EuclideanSpace ℝ (Fin d)) :
      dg (torusProj z) = fderiv ℝ (fun y ↦ g (torusProj y)) z e := by
    dsimp only [dg]; simp only [← torusProj_add]
    rw [fderiv_comp_add_right (f := fun y ↦ g (torusProj y)) z, zero_add]
  have hdg_cont : Continuous dg := by
    refine continuous_of_comp_torusProj ?_; simp_rw [hdg_proj]
    exact (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hg_cont : Continuous g := continuous_of_comp_torusProj hg.continuous
  let dgB : C(UnitAddTorus (Fin d), ℝ) := ⟨dg, hdg_cont⟩
  have hderiv (s : ℝ) (x : UnitAddTorus (Fin d)) :
      HasDerivAt (fun r : ℝ ↦ g (torusProj (r • e) + x)) (dg (torusProj (s • e) + x)) s := by
    obtain ⟨z, rfl⟩ := surjective_torusProj d x
    have hinner : HasDerivAt (fun r : ℝ ↦ r • e + z) e s := by
      simpa [one_smul] using ((hasDerivAt_id s).smul_const e).add_const z
    have hcomp := HasFDerivAt.comp_hasDerivAt (f := fun r : ℝ ↦ r • e + z) s
      (hg.differentiable one_ne_zero (s • e + z)).hasFDerivAt hinner
    dsimp only [Function.comp_def] at hcomp
    simpa only [torusProj_add, ← hdg_proj (s • e + z)] using hcomp
  have hg_sc (s : ℝ) : Continuous (fun x ↦ g (torusProj (s • e) + x)) := by fun_prop
  have hdg_sc (s : ℝ) : Continuous (fun x ↦ dg (torusProj (s • e) + x)) := by fun_prop
  have hint_deriv : HasDerivAt
      (fun s : ℝ ↦ ∫ x : UnitAddTorus (Fin d), g (torusProj (s • e) + x))
      (∫ x : UnitAddTorus (Fin d), dg x) 0 := by
    simpa [zero_smul, torusProj_zero, zero_add] using
      (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun s x ↦ g (torusProj (s • e) + x))
        (F' := fun s x ↦ dg (torusProj (s • e) + x)) (s := univ) univ_mem
        (Eventually.of_forall fun s ↦ (hg_sc s).aestronglyMeasurable)
        (integrable_of_continuous_torus (hg_sc 0)) (hdg_sc 0).aestronglyMeasurable
        (Eventually.of_forall fun x s _ ↦ dgB.norm_coe_le_norm (torusProj (s • e) + x))
        (integrable_const ‖dgB‖) (Eventually.of_forall fun x s _ ↦ hderiv s x)).2
  have hconst_deriv : HasDerivAt
      (fun s : ℝ ↦ ∫ x : UnitAddTorus (Fin d), g (torusProj (s • e) + x)) 0 0 := by
    rw [show (fun s : ℝ ↦ ∫ x : UnitAddTorus (Fin d), g (torusProj (s • e) + x)) =
      fun _ ↦ ∫ x, g x from funext fun s ↦ integral_add_left_eq_self g (torusProj (s • e))]
    exact hasDerivAt_const 0 _
  exact hint_deriv.unique hconst_deriv

/-- Periodic divergence theorem on `UnitAddTorus (Fin d)`: $\int_{\mathbb{T}^d} \nabla \cdot V = 0$
for every $C^1$ vector field $V$. -/
theorem integral_torusDiv_eq_zero {d : ℕ} {V : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hV : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin d) ↦ V (torusProj y))) :
    ∫ x : UnitAddTorus (Fin d), torusDiv V x = 0 := by
  simp_rw [torusDiv_def]
  rw [integral_sum_finset Finset.univ fun i _ ↦ ?_]
  · exact Finset.sum_eq_zero fun i _ ↦
      integral_partial_torus_eq_zero (g := fun x ↦ (V x).ofLp i) (contDiff_ofLp_comp hV i) i
  · have hi := contDiff_ofLp_comp hV i
    refine integrable_of_continuous_torus (continuous_of_comp_torusProj ?_)
    rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦
        fderiv ℝ (fun h ↦ (V (torusProj h + torusProj y)).ofLp i) 0 (EuclideanSpace.single i 1)) =
        fun y ↦ fderiv ℝ (fun z ↦ (V (torusProj z)).ofLp i) y (EuclideanSpace.single i 1) by
      ext y; simp only [← torusProj_add]
      rw [fderiv_comp_add_right (f := fun z ↦ (V (torusProj z)).ofLp i) y, zero_add]]
    exact (hi.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma torusDiv_smul {d : ℕ} {φ : UnitAddTorus (Fin d) → ℝ}
    {V : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hφ : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin d) ↦ φ (torusProj y)))
    (hV : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin d) ↦ V (torusProj y)))
    (x : UnitAddTorus (Fin d)) :
    torusDiv (fun y ↦ φ y • V y) x = ⟪torusGrad φ x, V x⟫_ℝ + φ x * torusDiv V x := by
  obtain ⟨z, rfl⟩ := surjective_torusProj d x
  rw [torusDiv_torusProj, torusGrad_torusProj, torusDiv_torusProj]
  set Φ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ φ (torusProj y)
  set W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ V (torusProj y)
  have hΦd : DifferentiableAt ℝ Φ z := (hφ.differentiable one_ne_zero) z
  have hsum : ∑ i : Fin d,
        fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ (Φ y • W y).ofLp i) z
          (EuclideanSpace.single i 1) =
      (∑ i : Fin d, fderiv ℝ Φ z (EuclideanSpace.single i 1) * (W z).ofLp i) +
        ∑ i : Fin d, Φ z * fderiv ℝ (fun y ↦ (W y).ofLp i) z (EuclideanSpace.single i 1) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hWi : DifferentiableAt ℝ (fun y ↦ (W y).ofLp i) z :=
      (contDiff_ofLp_comp hV i).differentiable one_ne_zero z
    rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦ (Φ y • W y).ofLp i) = fun y ↦ Φ y * (W y).ofLp i
      by ext y; simp, (hΦd.hasFDerivAt.fun_mul hWi.hasFDerivAt).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]; ring
  rw [hsum, ← Finset.mul_sum]; congr 1; rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [gradient_ofLp_eq_fderiv_single Φ z i, real_inner_comm, RCLike.inner_apply, conj_trivial]

/-- Periodic integration by parts between $\nabla \cdot V$ and $\nabla \varphi$ on
`UnitAddTorus (Fin d)`. -/
theorem integral_mul_torusDiv_eq_neg_integral_inner_torusGrad {d : ℕ}
    {φ : UnitAddTorus (Fin d) → ℝ} {V : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hφ : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin d) ↦ φ (torusProj y)))
    (hV : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin d) ↦ V (torusProj y))) :
    ∫ x : UnitAddTorus (Fin d), φ x * torusDiv V x =
      -∫ x : UnitAddTorus (Fin d), ⟪torusGrad φ x, V x⟫_ℝ := by
  have hφ_c : Continuous φ := continuous_of_comp_torusProj hφ.continuous
  have hV_c : Continuous V := continuous_of_comp_torusProj hV.continuous
  have hgφ_c : Continuous (torusGrad φ) := continuous_torusGrad hφ
  have hdV_c : Continuous (torusDiv V) := continuous_torusDiv hV
  have hzero := integral_torusDiv_eq_zero (V := fun y ↦ φ y • V y) (hφ.smul hV)
  simp_rw [torusDiv_smul hφ hV] at hzero
  rw [integral_add (f := fun x ↦ ⟪torusGrad φ x, V x⟫_ℝ) (g := fun x ↦ φ x * torusDiv V x)
    (integrable_of_continuous_torus (by fun_prop))
    (integrable_of_continuous_torus (by fun_prop))] at hzero
  linarith

/-- Green's first identity $\int_{\mathbb{T}^d} \varphi \Delta u =
-\int_{\mathbb{T}^d} \langle \nabla \varphi, \nabla u \rangle$ on `UnitAddTorus (Fin d)`. -/
theorem integral_mul_torusLaplacian_eq_neg_integral_inner_torusGrad {d : ℕ}
    {φ u : UnitAddTorus (Fin d) → ℝ}
    (hφ : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin d) ↦ φ (torusProj y)))
    (hu : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ u (torusProj y))) :
    ∫ x : UnitAddTorus (Fin d), φ x * torusLaplacian u x =
      -∫ x : UnitAddTorus (Fin d), ⟪torusGrad φ x, torusGrad u x⟫_ℝ := by
  simp_rw [← torusDiv_torusGrad_eq_torusLaplacian hu]
  exact integral_mul_torusDiv_eq_neg_integral_inner_torusGrad hφ (contDiff_torusGrad_comp hu)

/-! ### 2. Classical $L^2(\mathbb{T}^d)$ Free-Energy Functional $\mathcal{F}(u)$ -/

/-- Classical $L^2(\mathbb{T}^d)$ free energy $\mathcal{F}(u) =
\int_{\mathbb{T}^d} (\alpha \|\nabla u(x)\|^2 + \gamma_{\infty, \beta}(u(x)))\,\mathrm{d}x$. -/
def schellingL2Energy {d : ℕ} (T α β : ℝ) (u : UnitAddTorus (Fin d) → ℝ) : ℝ :=
  ∫ x : UnitAddTorus (Fin d), (α * ‖torusGrad u x‖ ^ 2 + schellingGammaInf T β (u x))

theorem schellingL2Energy_def {d : ℕ} (T α β : ℝ) (u : UnitAddTorus (Fin d) → ℝ) :
    schellingL2Energy T α β u =
      ∫ x : UnitAddTorus (Fin d), (α * ‖torusGrad u x‖ ^ 2 + schellingGammaInf T β (u x)) := by rfl

/-- First variation $\delta\mathcal{F}(u)(x) = -2\alpha \Delta u(x) +
\gamma'_{\infty, \beta}(u(x))$. -/
def schellingL2FirstVar {d : ℕ} (T α β : ℝ) (u : UnitAddTorus (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) : ℝ :=
  -2 * α * torusLaplacian u x + schellingGammaInfDeriv T β (u x)

theorem schellingL2FirstVar_def {d : ℕ} (T α β : ℝ) (u : UnitAddTorus (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) : schellingL2FirstVar T α β u x =
      -2 * α * torusLaplacian u x + schellingGammaInfDeriv T β (u x) := by rfl

/-- On constant profiles $u \equiv p$, $\mathcal{F}(p) = \gamma_{\infty, \beta}(p)$. -/
@[simp] theorem schellingL2Energy_const {d : ℕ} (T α β p : ℝ) :
    schellingL2Energy (d := d) T α β (fun _ ↦ p) = schellingGammaInf T β p := by
  simp [schellingL2Energy_def]

private lemma eq_zero_of_integral_nonneg_continuous {d : ℕ} {f : UnitAddTorus (Fin d) → ℝ}
    (hf_cont : Continuous f) (hf_nn : ∀ x, 0 ≤ f x) (hint0 : ∫ x, f x = 0) : ∀ x, f x = 0 := by
  have hae := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hf_nn)
    (integrable_of_continuous_torus hf_cont)).mp hint0
  exact fun x ↦ congr_fun (hf_cont.ae_eq_iff_eq volume continuous_const |>.mp hae) x

/-- Global nonnegativity $\mathcal{F}(u) \ge 0$ for $p_0(T) < p^m(\beta)$, $\alpha \ge 0$,
$\beta > 0$, and $T \in [0, 1]$. -/
theorem schellingL2Energy_nonneg_of_lt_mid {d : ℕ} {T α β : ℝ} (hT : T ∈ Icc 0 1) (hα : 0 ≤ α)
    (hβ : 0 < β) (hpm : thresholdMin T < schellingPhaseMid β) (u : UnitAddTorus (Fin d) → ℝ) :
    0 ≤ schellingL2Energy T α β u :=
  integral_nonneg fun x ↦ add_nonneg (mul_nonneg hα (sq_nonneg _))
    ((schellingGammaInf_eq_zero_iff_of_lt_mid hT hβ hpm).1 (u x))

/-- Global minimizer characterization of $\mathcal{F}(u)$ for $p_0(T) < p^m(\beta)$, $\alpha > 0$,
$\beta > 0$, and $C^1$ profile $u$: $\mathcal{F}(u) = 0 \iff u \equiv 1/2$. -/
theorem schellingL2Energy_eq_zero_iff_of_lt_mid {d : ℕ} {T α β : ℝ} (hT : T ∈ Icc 0 1)
    (hα : 0 < α) (hβ : 0 < β) (hpm : thresholdMin T < schellingPhaseMid β)
    {u : UnitAddTorus (Fin d) → ℝ}
    (hu : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin d) ↦ u (torusProj y))) :
    schellingL2Energy T α β u = 0 ↔ ∀ x, u x = 1 / 2 := by
  obtain ⟨hγ_nn, hγ_zero⟩ := schellingGammaInf_eq_zero_iff_of_lt_mid hT hβ hpm
  refine ⟨fun hz x ↦ ?_, fun hu_half ↦ ?_⟩
  · have hu_cont : Continuous u := continuous_of_comp_torusProj hu.continuous
    have hg_cont : Continuous (torusGrad u) := continuous_torusGrad hu
    have hγc := continuous_schellingGammaInf T β
    have hx := eq_zero_of_integral_nonneg_continuous
      (by fun_prop : Continuous fun y ↦ α * ‖torusGrad u y‖ ^ 2 + schellingGammaInf T β (u y))
      (fun y ↦ add_nonneg (mul_nonneg hα.le (sq_nonneg _)) (hγ_nn (u y))) hz x
    have hγ0 : schellingGammaInf T β (u x) = 0 := by
      linarith [mul_nonneg hα.le (sq_nonneg ‖torusGrad u x‖), hγ_nn (u x)]
    simpa [schellingPhaseCrit_def] using (hγ_zero (u x)).mp hγ0
  · rw [show u = fun _ ↦ (1 / 2 : ℝ) from funext hu_half, schellingL2Energy_const,
      ← schellingPhaseCrit_def, schellingGammaInf_crit]

/-- **Mixing-regime global lower bound and minimizer characterization ($p_0(T) < p^\ell(\beta)$)**:
$\mathcal{F}(u) \ge 0$, with $\mathcal{F}(u) = 0 \iff \forall x,\, u(x) = 1/2$. -/
theorem schellingL2Energy_eq_zero_iff_of_lt_left {d : ℕ} {T α β : ℝ} (hT : T ∈ Icc 0 1)
    (hα : 0 < α) (hβ : 0 < β) (hpl : thresholdMin T < schellingPhaseLeft β)
    {u : UnitAddTorus (Fin d) → ℝ}
    (hu : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin d) ↦ u (torusProj y))) :
    0 ≤ schellingL2Energy T α β u ∧ (schellingL2Energy T α β u = 0 ↔ ∀ x, u x = 1 / 2) := by
  have hpm := hpl.trans (schellingPhase_strict_order hβ).2.1
  exact ⟨schellingL2Energy_nonneg_of_lt_mid hT hα.le hβ hpm u,
    schellingL2Energy_eq_zero_iff_of_lt_mid hT hα hβ hpm hu⟩

private lemma integrable_of_bounded_torus {d : ℕ} {f : UnitAddTorus (Fin d) → ℝ} (M : ℝ)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ M) : Integrable f :=
  (integrable_const M).mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hb x)

private lemma measurable_schellingGammaInfDeriv (T β : ℝ) :
    Measurable (schellingGammaInfDeriv T β) := by
  rw [funext (schellingGammaInfDeriv_def T β)]
  exact Measurable.ite measurableSet_Iic (by fun_prop)
    (Measurable.ite measurableSet_Iic (by fun_prop) (by fun_prop))

private lemma exists_pos_dist_thresholds {d : ℕ} {T : ℝ} {u : UnitAddTorus (Fin d) → ℝ}
    (hu : Continuous u) (hne : ∀ x, u x ≠ thresholdMin T ∧ u x ≠ 1 - thresholdMin T) :
    ∃ η > 0, ∀ x, η ≤ |u x - thresholdMin T| ∧ η ≤ |u x - (1 - thresholdMin T)| := by
  set g : UnitAddTorus (Fin d) → ℝ :=
    fun x ↦ min |u x - thresholdMin T| |u x - (1 - thresholdMin T)|
  obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (by fun_prop : Continuous g).continuousOn
  exact ⟨g x₀, lt_min (abs_pos.mpr (sub_ne_zero.mpr (hne x₀).1))
    (abs_pos.mpr (sub_ne_zero.mpr (hne x₀).2)),
    fun x ↦ ⟨(hx₀ (mem_univ x)).trans (min_le_left _ _),
      (hx₀ (mem_univ x)).trans (min_le_right _ _)⟩⟩

private lemma abs_schellingGammaInfDeriv_le (T β p : ℝ) :
    |schellingGammaInfDeriv T β p| ≤ (2 * |β| + 1) * (|p| + 1) := by
  have hp1 : |p - 1 / 2| ≤ |p| + 1 := (abs_sub _ _).trans (by norm_num)
  have hp2 : |1 - p| ≤ |p| + 1 := (abs_sub _ _).trans (by norm_num; linarith)
  rw [schellingGammaInfDeriv_def]; split_ifs
  · refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul, abs_of_nonneg two_pos.le]
    nlinarith [abs_nonneg β, abs_nonneg p]
  · rw [abs_mul, abs_mul, abs_of_nonneg two_pos.le]; nlinarith [abs_nonneg β, abs_nonneg p]
  · refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_mul, abs_of_nonneg two_pos.le]
    nlinarith [abs_nonneg β, abs_nonneg p]

private lemma integrable_schellingGammaInfDeriv_mul {d : ℕ} (T β : ℝ)
    {u φ : UnitAddTorus (Fin d) → ℝ} (hu : Continuous u) (hφ : Continuous φ) :
    Integrable (fun x ↦ schellingGammaInfDeriv T β (u x) * φ x) := by
  let uB : C(UnitAddTorus (Fin d), ℝ) := ⟨u, hu⟩
  let φB : C(UnitAddTorus (Fin d), ℝ) := ⟨φ, hφ⟩
  refine integrable_of_bounded_torus ((2 * |β| + 1) * (‖uB‖ + 1) * ‖φB‖)
    (((measurable_schellingGammaInfDeriv T β).comp hu.measurable).mul hφ.measurable) fun x ↦ ?_
  have hu_le : |u x| ≤ ‖uB‖ := by simpa [Real.norm_eq_abs, uB] using uB.norm_coe_le_norm x
  have hφ_le : |φ x| ≤ ‖φB‖ := by simpa [Real.norm_eq_abs, φB] using φB.norm_coe_le_norm x
  rw [abs_mul]
  exact mul_le_mul ((abs_schellingGammaInfDeriv_le T β (u x)).trans
    (mul_le_mul_of_nonneg_left (by linarith) (by positivity))) hφ_le (abs_nonneg _) (by positivity)

private lemma hasDerivAt_norm_sq_curve {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {γ : ℝ → E} {v : E} {t : ℝ} (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun s ↦ ‖γ s‖ ^ 2) (2 * ⟪v, γ t⟫_ℝ) t := by
  have hcomp := ((TauCeti.hasGradientAt_norm_sq_sub (0 : E) (γ t)).hasFDerivAt).comp_hasDerivAt t hγ
  dsimp only [Function.comp_def] at hcomp
  exact (by simpa only [sub_zero] using hcomp :
    HasDerivAt (fun s ↦ ‖γ s‖ ^ 2) _ t).congr_deriv (by simp [real_inner_comm])

private lemma exists_nhds_uniform_close_torus {d : ℕ} {v : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hv : Continuous (Function.uncurry v)) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r ∈ Ioc (0 : ℝ) 1, ∀ s ∈ Ioo (t - r) (t + r), ∀ x, |v s x - v t x| < ε := by
  have hK : IsCompact (Icc (t - 1) (t + 1) ×ˢ (univ : Set (UnitAddTorus (Fin d)))) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨δ₀, hδ₀, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hv.continuousOn) ε hε
  refine ⟨min 1 (δ₀ / 2), ⟨lt_min zero_lt_one (half_pos hδ₀), min_le_left _ _⟩, fun s hs x ↦ ?_⟩
  simp only [mem_Ioo] at hs
  have hr_le : min 1 (δ₀ / 2) ≤ 1 := min_le_left _ _
  refine hδ_unif (s, x) ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, mem_univ x⟩
    (t, x) ⟨⟨by linarith, by linarith⟩, mem_univ x⟩ ?_
  rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
  exact (abs_sub_lt_iff.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩).trans_le
    ((min_le_right _ _).trans (by linarith))

private lemma hasDerivAt_integral_torus_of_cont_bound {d : ℕ} {t r : ℝ} (hr_pos : 0 < r)
    (hr_le : r ≤ 1) {F F' : ℝ → UnitAddTorus (Fin d) → ℝ} {b_fn : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hF_cont : ∀ s, Continuous (F s)) (hF't_meas : AEStronglyMeasurable (F' t) volume)
    (hb_cont : Continuous b_fn) (hbound : ∀ x, ∀ s ∈ Ioo (t - r) (t + r), ‖F' s x‖ ≤ b_fn (s, x))
    (hderiv : ∀ x, ∀ s ∈ Ioo (t - r) (t + r), HasDerivAt (fun τ ↦ F τ x) (F' s x) s) :
    HasDerivAt (fun s ↦ ∫ x, F s x) (∫ x, F' t x) t := by
  have hK : IsCompact (Icc (t - 1) (t + 1) ×ˢ (univ : Set (UnitAddTorus (Fin d)))) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hb_cont.continuousOn
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (s := Ioo (t - r) (t + r)) (Ioo_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun s ↦ (hF_cont s).aestronglyMeasurable)
    (integrable_of_continuous_torus (hF_cont t)) hF't_meas
    (Eventually.of_forall fun x s hs ↦ (hbound x s hs).trans ((le_abs_self _).trans
      (by
        simp only [mem_Ioo] at hs
        simpa [Real.norm_eq_abs] using hB (s, x)
          ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, mem_univ x⟩)))
    (integrable_const B) (Eventually.of_forall hderiv)).2

private lemma hasDerivAt_schellingL2Energy_curve {d : ℕ} {T α β t : ℝ}
    {v : ℝ → UnitAddTorus (Fin d) → ℝ} {vt : UnitAddTorus (Fin d) → ℝ}
    (hv_cont : Continuous (Function.uncurry v))
    (hvt2 : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ v t (torusProj y)))
    (hvs1 : ∀ s, ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin d) ↦ v s (torusProj y)))
    (hdt_c1 : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin d) ↦ vt (torusProj y)))
    (hvt_deriv : ∀ s x, HasDerivAt (fun τ ↦ v τ x) (deriv (fun τ ↦ v τ x) s) s)
    (hvt_eq : ∀ x, deriv (fun τ ↦ v τ x) t = vt x)
    (hdt_cont : Continuous (fun p : ℝ × UnitAddTorus (Fin d) ↦ deriv (fun τ ↦ v τ p.2) p.1))
    (hgrad_cont : Continuous (fun p : ℝ × UnitAddTorus (Fin d) ↦ torusGrad (v p.1) p.2))
    (hgrad_dt_cont : Continuous (fun p : ℝ × UnitAddTorus (Fin d) ↦
      torusGrad (fun y ↦ deriv (fun τ ↦ v τ y) p.1) p.2))
    (hgrad_deriv : ∀ s x, HasDerivAt (fun τ ↦ torusGrad (v τ) x)
      (torusGrad (fun y ↦ deriv (fun τ ↦ v τ y) s) x) s)
    (hne : ∀ x, v t x ≠ thresholdMin T ∧ v t x ≠ 1 - thresholdMin T) :
    HasDerivAt (fun s ↦ schellingL2Energy T α β (v s))
      (∫ x : UnitAddTorus (Fin d), schellingL2FirstVar T α β (v t) x * vt x) t := by
  have hvt_cont : Continuous (v t) := by
    change Continuous fun x ↦ Function.uncurry v (t, x); fun_prop
  obtain ⟨η, hη, hdist⟩ := exists_pos_dist_thresholds hvt_cont hne
  obtain ⟨r, ⟨hr_pos, hr_le⟩, hr_close⟩ :=
    exists_nhds_uniform_close_torus hv_cont t (half_pos hη)
  have havoid {s : ℝ} (hs : s ∈ Ioo (t - r) (t + r)) (x : UnitAddTorus (Fin d)) :
      v s x ≠ thresholdMin T ∧ v s x ≠ 1 - thresholdMin T := by
    have hdiff := hr_close s hs x
    obtain ⟨hd1, hd2⟩ := hdist x
    constructor <;> intro heq
    · have : |v t x - thresholdMin T| = |v s x - v t x| := by rw [← heq, abs_sub_comm]
      linarith
    · have : |v t x - (1 - thresholdMin T)| = |v s x - v t x| := by rw [← heq, abs_sub_comm]
      linarith
  set F : ℝ → UnitAddTorus (Fin d) → ℝ := fun s x ↦
    α * ‖torusGrad (v s) x‖ ^ 2 + schellingGammaInf T β (v s x)
  set F' : ℝ → UnitAddTorus (Fin d) → ℝ := fun s x ↦
    α * (2 * ⟪torusGrad (fun y ↦ deriv (fun τ ↦ v τ y) s) x, torusGrad (v s) x⟫_ℝ) +
      schellingGammaInfDeriv T β (v s x) * deriv (fun τ ↦ v τ x) s
  have hvt_c : Continuous vt := continuous_of_comp_torusProj hdt_c1.continuous
  have hgvt : Continuous (torusGrad vt) := continuous_torusGrad hdt_c1
  have hgvt_u : Continuous (torusGrad (v t)) := continuous_torusGrad (hvs1 t)
  have hF't_eq : F' t = fun x ↦ (2 * α) * ⟪torusGrad vt x, torusGrad (v t) x⟫_ℝ +
      schellingGammaInfDeriv T β (v t x) * vt x := by
    ext x; dsimp only [F']; rw [funext hvt_eq, hvt_eq x]; ring
  have hF't_meas : AEStronglyMeasurable (F' t) volume := by
    rw [hF't_eq]
    exact (by fun_prop : Continuous fun x : UnitAddTorus (Fin d) ↦
      (2 * α) * ⟪torusGrad vt x, torusGrad (v t) x⟫_ℝ).aestronglyMeasurable.add
      (((measurable_schellingGammaInfDeriv T β).comp hvt_cont.measurable).mul
        hvt_c.measurable).aestronglyMeasurable
  have hint_deriv := hasDerivAt_integral_torus_of_cont_bound hr_pos hr_le (F := F) (F' := F')
    (b_fn := fun p ↦
      |α| * (2 * ‖torusGrad (fun y ↦ deriv (fun τ ↦ v τ y) p.1) p.2‖ * ‖torusGrad (v p.1) p.2‖) +
        (2 * |β| + 1) * (|Function.uncurry v p| + 1) * |deriv (fun τ ↦ v τ p.2) p.1|)
    (fun s ↦ by
      have hγc := continuous_schellingGammaInf T β
      have hvs : Continuous (v s) := by
        change Continuous fun x ↦ Function.uncurry v (s, x); fun_prop
      have hgs : Continuous (torusGrad (v s)) := continuous_torusGrad (hvs1 s)
      fun_prop)
    hF't_meas (by fun_prop)
    (fun x s _ ↦ by
      rw [Real.norm_eq_abs]; refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, abs_of_nonneg (a := (2 : ℝ)) two_pos.le]
        nlinarith [abs_real_inner_le_norm (torusGrad (fun y ↦ deriv (fun τ ↦ v τ y) s) x)
          (torusGrad (v s) x), abs_nonneg α]
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_schellingGammaInfDeriv_le T β (v s x)) (abs_nonneg _))
    (fun x s hs ↦ by
      have h1 := (hasDerivAt_norm_sq_curve (hgrad_deriv s x)).const_mul α
      obtain ⟨hne1, hne2⟩ := havoid hs x
      have h2 := (hasDerivAt_schellingGammaInf (β := β) hne1 hne2).comp s (hvt_deriv s x)
      dsimp only [Function.comp_def] at h2; simpa [F, F'] using h1.fun_add h2)
  refine hint_deriv.congr_deriv ?_
  have hint_in : Integrable
      (fun x : UnitAddTorus (Fin d) ↦ (2 * α) * ⟪torusGrad vt x, torusGrad (v t) x⟫_ℝ) :=
    integrable_of_continuous_torus (by fun_prop)
  have hgam_int := integrable_schellingGammaInfDeriv_mul T β hvt_cont hvt_c
  have hlap_c : Continuous (torusLaplacian (v t)) := continuous_torusLaplacian hvt2
  have hlap_int :
      Integrable (fun x : UnitAddTorus (Fin d) ↦ (-2 * α) * (vt x * torusLaplacian (v t) x)) :=
    integrable_of_continuous_torus (by fun_prop)
  rw [hF't_eq, integral_add hint_in hgam_int, integral_const_mul,
    show (fun x : UnitAddTorus (Fin d) ↦ schellingL2FirstVar T α β (v t) x * vt x) =
      fun x ↦ (-2 * α) * (vt x * torusLaplacian (v t) x) +
        schellingGammaInfDeriv T β (v t x) * vt x by ext x; rw [schellingL2FirstVar_def]; ring,
    integral_add hlap_int hgam_int, integral_const_mul,
    integral_mul_torusLaplacian_eq_neg_integral_inner_torusGrad hdt_c1 hvt2]
  ring

/-- First-variation identity for $\mathcal{F}$: if $u \in C^2(\mathbb{T}^d)$ avoids
$\{p_0(T), 1 - p_0(T)\}$ and $\varphi \in C^1(\mathbb{T}^d)$, then
$\left.\frac{\mathrm{d}}{\mathrm{d}\varepsilon}\right|_{\varepsilon = 0}
\mathcal{F}(u + \varepsilon \varphi) =
\int_{\mathbb{T}^d} \delta\mathcal{F}(u)(x)\,\varphi(x)\,\mathrm{d}x$. -/
theorem hasDerivAt_schellingL2Energy_add_smul {d : ℕ} (T α β : ℝ)
    {u φ : UnitAddTorus (Fin d) → ℝ}
    (hu : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ u (torusProj y)))
    (hφ : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin d) ↦ φ (torusProj y)))
    (hne : ∀ x, u x ≠ thresholdMin T ∧ u x ≠ 1 - thresholdMin T) :
    HasDerivAt (fun ε : ℝ ↦ schellingL2Energy T α β (fun x ↦ u x + ε * φ x))
      (∫ x : UnitAddTorus (Fin d), schellingL2FirstVar T α β u x * φ x) 0 := by
  have hu_c1 : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin d) ↦ u (torusProj y)) :=
    hu.of_le one_le_two
  have hu_cont : Continuous u := continuous_of_comp_torusProj hu_c1.continuous
  have hφ_cont : Continuous φ := continuous_of_comp_torusProj hφ.continuous
  have hgu_cont : Continuous (torusGrad u) := continuous_torusGrad hu_c1
  have hgφ_cont : Continuous (torusGrad φ) := continuous_torusGrad hφ
  have hgrad_lin (ε : ℝ) (x : UnitAddTorus (Fin d)) :
      torusGrad (fun w ↦ u w + ε * φ w) x = torusGrad u x + ε • torusGrad φ x := by
    obtain ⟨z, rfl⟩ := surjective_torusProj d x
    rw [torusGrad_torusProj, torusGrad_torusProj, torusGrad_torusProj]
    rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦ u (torusProj y) + ε * φ (torusProj y)) =
        (fun y ↦ u (torusProj y)) + ε • fun y ↦ φ (torusProj y) by ext y; simp,
      TauCeti.gradient_add (hu_c1.differentiable one_ne_zero z)
        ((hφ.differentiable one_ne_zero z).const_smul ε),
      TauCeti.gradient_const_smul (f := fun y ↦ φ (torusProj y)) (x := z) ε]
    simp
  have hd_val (s : ℝ) (x : UnitAddTorus (Fin d)) :
      HasDerivAt (fun τ : ℝ ↦ u x + τ * φ x) (φ x) s := by
    simpa [one_mul] using ((hasDerivAt_id s).mul_const (φ x)).const_add (u x)
  have hd_eq (s : ℝ) (x : UnitAddTorus (Fin d)) :
      deriv (fun τ : ℝ ↦ u x + τ * φ x) s = φ x := (hd_val s x).deriv
  have hv0 : (fun x ↦ u x + (0 : ℝ) * φ x) = u := by ext x; simp
  simpa [hv0] using hasDerivAt_schellingL2Energy_curve (T := T) (α := α) (β := β) (t := 0)
    (v := fun ε x ↦ u x + ε * φ x) (vt := φ)
    (by change Continuous fun p : ℝ × UnitAddTorus (Fin d) ↦ u p.2 + p.1 * φ p.2; fun_prop)
    (by simpa [hv0] using hu) (fun s ↦ hu_c1.add (contDiff_const.mul hφ)) hφ
    (fun s x ↦ by rw [hd_eq s x]; exact hd_val s x) (hd_eq 0) (by simp_rw [hd_eq]; fun_prop)
    (by simp_rw [hgrad_lin]; fun_prop)
    (by simp_rw [show ∀ s, (fun y ↦ deriv (fun τ ↦ u y + τ * φ y) s) = φ from
          fun s ↦ funext (hd_eq s)]; fun_prop)
    (fun s x ↦ by
      simp_rw [hgrad_lin, show (fun y ↦ deriv (fun τ ↦ u y + τ * φ y) s) = φ from funext (hd_eq s)]
      simpa [one_smul] using
        ((hasDerivAt_id s).smul_const (torusGrad φ x)).const_add (torusGrad u x))
    (by simpa [hv0] using hne)

private lemma spacetime_slice_regularity {d : ℕ} {u : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hu_reg : ContDiff ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ u p.1 (torusProj p.2))) :
    Continuous (Function.uncurry u) ∧
      (∀ t, ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ u t (torusProj y))) ∧
      (∀ t, ContDiff ℝ 1
        (fun y : EuclideanSpace ℝ (Fin d) ↦ deriv (fun s ↦ u s (torusProj y)) t)) ∧
      (∀ t x, HasDerivAt (fun s ↦ u s x) (deriv (fun s ↦ u s x) t) t) ∧
      Continuous (fun p : ℝ × UnitAddTorus (Fin d) ↦ deriv (fun s ↦ u s p.2) p.1) ∧
      Continuous (fun p : ℝ × UnitAddTorus (Fin d) ↦ torusGrad (u p.1) p.2) ∧
      Continuous (fun p : ℝ × UnitAddTorus (Fin d) ↦
        torusGrad (fun x ↦ deriv (fun s ↦ u s x) p.1) p.2) ∧
      ∀ t x, HasDerivAt (fun s ↦ torusGrad (u s) x)
        (torusGrad (fun y ↦ deriv (fun s ↦ u s y) t) x) t := by
  set G : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦ u p.1 (torusProj p.2)
  have hq : IsQuotientMap (Prod.map (id : ℝ → ℝ) (torusProj (d := d))) :=
    (IsOpenQuotientMap.id.prodMap (isOpenQuotientMap_torusProj d)).isQuotientMap
  have hG1 : ContDiff ℝ 1 G := hu_reg.of_le one_le_two
  have hdt_eq (t : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
      deriv (fun s ↦ G (s, z)) t = fderiv ℝ G (t, z) (1, 0) := by
    simpa only [timeFDeriv_apply] using
      (hasDerivAt_parameterCurve (hG1.differentiable one_ne_zero (t, z))).deriv
  have cont_grad {w : ℝ → UnitAddTorus (Fin d) → ℝ} {H : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
      (hH : ContDiff ℝ 1 H) (hw : ∀ t z, w t (torusProj z) = H (t, z)) :
      Continuous (fun p : ℝ × UnitAddTorus (Fin d) ↦ torusGrad (w p.1) p.2) := by
    refine hq.continuous_iff.2 ?_
    have heq : ((fun p : ℝ × UnitAddTorus (Fin d) ↦ torusGrad (w p.1) p.2) ∘
        Prod.map (id : ℝ → ℝ) (torusProj (d := d))) =
        fun p ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
          ((fderiv ℝ H p).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) := by
      ext ⟨t, z⟩
      simp only [Function.comp_apply, Prod.map_apply, id_eq, torusGrad_torusProj, gradient]
      rw [funext (hw t), fderiv_timeSlice (hH.differentiable one_ne_zero (t, z)), spatialFDeriv_def]
    rw [heq]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (Continuous.clm_comp (hH.continuous_fderiv one_ne_zero) continuous_const)
  refine ⟨hq.continuous_iff.2 hu_reg.continuous,
    fun t ↦ hu_reg.comp (contDiff_const.prodMk contDiff_id),
    fun t ↦ contDiff_iff_contDiffAt.mpr fun y ↦
      TauCeti.contDiffAt_deriv_slice_left (n := 1) (hu_reg.contDiffAt (x := (t, y))),
    fun t x ↦ by
      obtain ⟨z, rfl⟩ := surjective_torusProj d x
      exact (hasDerivAt_parameterCurve (hG1.differentiable one_ne_zero (t, z))).differentiableAt
        |>.hasDerivAt,
    hq.continuous_iff.2 ?_, cont_grad (w := u) hG1 (fun _ _ ↦ rfl),
    cont_grad (w := fun t x ↦ deriv (fun s ↦ u s x) t)
      ((hu_reg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const) hdt_eq,
    fun t x ↦ ?_⟩
  · have hdG : Continuous (fderiv ℝ G) := hG1.continuous_fderiv one_ne_zero
    rw [show ((fun p : ℝ × UnitAddTorus (Fin d) ↦ deriv (fun s ↦ u s p.2) p.1) ∘
        Prod.map (id : ℝ → ℝ) (torusProj (d := d))) = fun p ↦ fderiv ℝ G p (1, 0) from
      funext fun ⟨t, z⟩ ↦ hdt_eq t z]
    fun_prop
  · obtain ⟨z, rfl⟩ := surjective_torusProj d x
    simp_rw [torusGrad_torusProj, gradient]
    have hdf := ContDiffAt.hasDerivAt_fderiv_slice_of_eventually_hasDerivAt (𝕜 := ℝ)
      (G := G) (W := fun y ↦ deriv (fun s ↦ G (s, y)) t)
      (by simpa using hu_reg.contDiffAt (x := (t, z)))
      (Eventually.of_forall fun y ↦ by
        have hd := hasDerivAt_parameterCurve (hG1.differentiable one_ne_zero (t, y))
        simpa [hd.deriv] using hd)
    exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap
      |>.hasFDerivAt).comp_hasDerivAt t hdf

/-- **$L^2$ energy dissipation identity along smooth PDE solutions**: along a $C^2$ spacetime
solution of $\partial_t u = 2\alpha \Delta u - \gamma'_{\infty, \beta}(u)$ avoiding
$\{p_0(T), 1 - p_0(T)\}$ at time $t$,
$\frac{\mathrm{d}}{\mathrm{d}t}\mathcal{F}(u(t)) =
-\int_{\mathbb{T}^d} (\partial_t u(t, x))^2\,\mathrm{d}x \le 0$. -/
theorem hasDerivAt_schellingL2Energy_along_pde {d : ℕ} {T α β t : ℝ}
    {u : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hu_reg : ContDiff ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ u p.1 (torusProj p.2)))
    (hne : ∀ x, u t x ≠ thresholdMin T ∧ u t x ≠ 1 - thresholdMin T)
    (hpde : ∀ x, deriv (fun s ↦ u s x) t =
      2 * α * torusLaplacian (u t) x - schellingGammaInfDeriv T β (u t x)) :
    HasDerivAt (fun s ↦ schellingL2Energy T α β (u s))
      (-∫ x : UnitAddTorus (Fin d), (deriv (fun s ↦ u s x) t) ^ 2) t ∧
      -∫ x : UnitAddTorus (Fin d), (deriv (fun s ↦ u s x) t) ^ 2 ≤ 0 := by
  obtain ⟨hu_cont, hslice2, hslice_dt, hu_deriv, hdt_cont, hgrad_cont, hgrad_dt_cont,
    hgrad_deriv⟩ := spacetime_slice_regularity hu_reg
  refine ⟨?_, neg_nonpos.mpr (integral_nonneg fun x ↦ sq_nonneg _)⟩
  refine (hasDerivAt_schellingL2Energy_curve (T := T) (α := α) (β := β) (t := t)
    (v := u) (vt := fun x ↦ deriv (fun s ↦ u s x) t)
    hu_cont (hslice2 t) (fun s ↦ (hslice2 s).of_le one_le_two) (hslice_dt t)
    hu_deriv (fun _ ↦ rfl) hdt_cont hgrad_cont hgrad_dt_cont hgrad_deriv hne).congr_deriv ?_
  rw [← integral_neg]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    dsimp only; rw [hpde x, schellingL2FirstVar_def]; ring)

/-- **$L^2$ free-energy monotonicity along smooth PDE solutions**: if
$u \in C^2(\mathbb{R} \times \mathbb{T}^d)$ avoids $\{p_0(T), 1 - p_0(T)\}$ and satisfies
$\partial_t u = 2\alpha \Delta u - \gamma'_{\infty, \beta}(u)$ on $[0, \infty)$, then
$t \mapsto \mathcal{F}(u(t))$ is antitone on $[0, \infty)$; in particular
$\mathcal{F}(u(t)) \le \mathcal{F}(u(0))$ for all $t \ge 0$. -/
theorem antitoneOn_schellingL2Energy_along_pde {d : ℕ} {T α β : ℝ}
    {u : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hu_reg : ContDiff ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ u p.1 (torusProj p.2)))
    (hne : ∀ t ≥ 0, ∀ x, u t x ≠ thresholdMin T ∧ u t x ≠ 1 - thresholdMin T)
    (hpde : ∀ t ≥ 0, ∀ x, deriv (fun s ↦ u s x) t =
      2 * α * torusLaplacian (u t) x - schellingGammaInfDeriv T β (u t x)) :
    AntitoneOn (fun t ↦ schellingL2Energy T α β (u t)) (Ici 0) ∧
      ∀ t ≥ 0, schellingL2Energy T α β (u t) ≤ schellingL2Energy T α β (u 0) := by
  have hd (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) :=
    hasDerivAt_schellingL2Energy_along_pde hu_reg (hne t ht) (hpde t ht)
  have hanti : AntitoneOn (fun t ↦ schellingL2Energy T α β (u t)) (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t ht ↦ (hd t ht).1.continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd t (interior_subset ht)).1.differentiableAt.differentiableWithinAt)
      fun t ht ↦ by rw [(hd t (interior_subset ht)).1.deriv]; exact (hd t (interior_subset ht)).2
  exact ⟨hanti, fun t ht ↦ hanti (le_refl (0 : ℝ)) ht ht⟩

/-! ### 3. Wasserstein-Like Entropy Potential $\mathcal{H}(u)$, Mobility $\mathcal{K}(u)$, and
Mixing-Regime Exponential Dissipation -/

/-- Pointwise entropy density $\frac{1}{2}(2p \log(2p) - 2p + 1)$ of $\mathcal{H}(u)$. -/
def schellingEntropyDensity (p : ℝ) : ℝ := (2 * p * Real.log (2 * p) - 2 * p + 1) / 2

theorem schellingEntropyDensity_def (p : ℝ) :
    schellingEntropyDensity p = (2 * p * Real.log (2 * p) - 2 * p + 1) / 2 := by rfl

@[simp] theorem schellingEntropyDensity_zero : schellingEntropyDensity 0 = 1 / 2 := by
  simp [schellingEntropyDensity_def]

theorem schellingEntropyDensity_half : schellingEntropyDensity (1 / 2) = 0 := by
  norm_num [schellingEntropyDensity_def]

/-- Continuity of `schellingEntropyDensity` on $\mathbb{R}$. -/
theorem continuous_schellingEntropyDensity : Continuous schellingEntropyDensity := by
  have hml : Continuous fun p : ℝ ↦ 2 * p * Real.log (2 * p) :=
    Real.continuous_mul_log.comp (continuous_const.mul continuous_id)
  unfold schellingEntropyDensity; fun_prop

/-- Variational derivative $\delta\mathcal{H}(u) = \log(2u)$ for $p > 0$. -/
theorem hasDerivAt_schellingEntropyDensity {p : ℝ} (hp : 0 < p) :
    HasDerivAt schellingEntropyDensity (Real.log (2 * p)) p := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x * Real.log (2 * x)) ((Real.log (2 * p) + 1) * 2) p := by
    simpa [Function.comp_def] using (Real.hasDerivAt_mul_log (x := 2 * p) (by positivity)).comp p
      ((hasDerivAt_id p).const_mul 2)
  have h2 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 p := by simpa using (hasDerivAt_id p).const_mul (2 : ℝ)
  exact (((h1.sub h2).add_const 1).div_const 2).congr_deriv (by ring)

private lemma sub_one_le_mul_log {y : ℝ} (hy : 0 < y) : y - 1 ≤ y * Real.log y := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hy)
  rw [Real.log_inv] at h
  have hm := mul_le_mul_of_nonneg_left h hy.le
  rw [mul_neg, mul_sub, mul_inv_cancel₀ hy.ne', mul_one] at hm; linarith

/-- Pointwise nonnegativity $\frac{1}{2}(2p \log(2p) - 2p + 1) \ge 0$ for all $p \ge 0$. -/
theorem schellingEntropyDensity_nonneg {p : ℝ} (hp : 0 ≤ p) : 0 ≤ schellingEntropyDensity p := by
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · simp
  · have hm := sub_one_le_mul_log (mul_pos two_pos hp_pos)
    rw [schellingEntropyDensity_def]; linarith

/-- Strict minimizer characterization on $[0, \infty)$: `schellingEntropyDensity p = 0` iff
$p = 1/2$. -/
theorem schellingEntropyDensity_eq_zero_iff {p : ℝ} (hp : 0 ≤ p) :
    schellingEntropyDensity p = 0 ↔ p = 1 / 2 := by
  refine ⟨fun hz ↦ ?_, fun h ↦ by rw [h, schellingEntropyDensity_half]⟩
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · simp at hz
  · by_contra hne
    have h2ne : (2 * p)⁻¹ ≠ 1 := inv_ne_one.mpr (by intro h; apply hne; linarith)
    have hlog := Real.log_lt_sub_one_of_pos (inv_pos.mpr (mul_pos two_pos hp_pos)) h2ne
    rw [Real.log_inv] at hlog
    have hm := mul_lt_mul_of_pos_left hlog (mul_pos two_pos hp_pos)
    rw [mul_neg, mul_sub, mul_inv_cancel₀ (by positivity), mul_one] at hm
    rw [schellingEntropyDensity_def] at hz; linarith

/-- Pinsker-type quadratic lower bound $(p - 1/2)^2 \le 2\,\mathrm{schellingEntropyDensity}(p)$ for
all $p \in [0, 1]$. -/
theorem sub_half_sq_le_two_mul_schellingEntropyDensity {p : ℝ} (hp : p ∈ Icc 0 1) :
    (p - 1 / 2) ^ 2 ≤ 2 * schellingEntropyDensity p := by
  set ψ : ℝ → ℝ := fun y ↦ 2 * Real.log y - (y - 1)
  have hψ_d {y : ℝ} (hy : 0 < y) : HasDerivAt ψ (2 * y⁻¹ - 1) y :=
    ((Real.hasDerivAt_log hy.ne').const_mul 2).sub ((hasDerivAt_id y).sub_const 1)
  have hψ_mono : MonotoneOn ψ (Ioc 0 2) :=
    monotoneOn_of_deriv_nonneg (convex_Ioc 0 2)
      (fun y hy ↦ (hψ_d hy.1).continuousAt.continuousWithinAt)
      (fun y hy ↦ (hψ_d (interior_subset hy).1).differentiableAt.differentiableWithinAt)
      fun y hy ↦ by
        have hy' := interior_subset hy
        rw [(hψ_d hy'.1).deriv]
        have h2 : 1 * y ≤ 2 := by linarith [hy'.2]
        linarith [(le_mul_inv_iff₀ hy'.1).mpr h2]
  have hψ1 : ψ 1 = 0 := by simp [ψ]
  set h : ℝ → ℝ := fun x ↦ 2 * schellingEntropyDensity x - (x - 1 / 2) ^ 2
  have hh_cont : Continuous h := by have := continuous_schellingEntropyDensity; fun_prop
  have hh_d {x : ℝ} (hx : 0 < x) : HasDerivAt h (ψ (2 * x)) x := by
    have hd2 : HasDerivAt (fun z : ℝ ↦ (z - 1 / 2) ^ 2) (2 * (x - 1 / 2)) x :=
      (((hasDerivAt_id' x).sub_const (1 / 2)).fun_pow 2).congr_deriv (by ring)
    exact (((hasDerivAt_schellingEntropyDensity hx).const_mul 2).sub hd2).congr_deriv
      (by dsimp only [ψ]; ring)
  have hh_half : h (1 / 2) = 0 := by dsimp only [h]; rw [schellingEntropyDensity_half]; ring
  suffices 0 ≤ h p by dsimp only [h] at this; linarith
  rw [← hh_half]
  rcases le_total p (1 / 2) with hle | hge
  · refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (1 / 2)) hh_cont.continuousOn
      (fun x hx ↦ ?_) (fun x hx ↦ ?_) ⟨hp.1, hle⟩ ⟨by norm_num, le_rfl⟩ hle
    · rw [interior_Icc] at hx; exact (hh_d hx.1).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hx; rw [(hh_d hx.1).deriv, ← hψ1]
      exact hψ_mono ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨zero_lt_one, by norm_num⟩
        (by linarith [hx.2])
  · refine monotoneOn_of_deriv_nonneg (convex_Icc (1 / 2) 1) hh_cont.continuousOn
      (fun x hx ↦ ?_) (fun x hx ↦ ?_) ⟨le_rfl, by norm_num⟩ ⟨hge, hp.2⟩ hge
    · rw [interior_Icc] at hx
      exact (hh_d (by linarith [hx.1])).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hx; rw [(hh_d (by linarith [hx.1])).deriv, ← hψ1]
      exact hψ_mono ⟨zero_lt_one, by norm_num⟩ ⟨by linarith [hx.1], by linarith [hx.2]⟩
        (by linarith [hx.1])

/-- Integral entropy functional $\mathcal{H}(u) = \frac{1}{2}\int_{\mathbb{T}^d}
(2u(x)\log(2u(x)) - 2u(x) + 1)\,\mathrm{d}x$. -/
def schellingEntropyFunctional {d : ℕ} (u : UnitAddTorus (Fin d) → ℝ) : ℝ :=
  ∫ x : UnitAddTorus (Fin d), schellingEntropyDensity (u x)

theorem schellingEntropyFunctional_def {d : ℕ} (u : UnitAddTorus (Fin d) → ℝ) :
    schellingEntropyFunctional u =
      ∫ x : UnitAddTorus (Fin d), schellingEntropyDensity (u x) := by rfl

@[simp] theorem schellingEntropyFunctional_const {d : ℕ} (p : ℝ) :
    schellingEntropyFunctional (d := d) (fun _ ↦ p) = schellingEntropyDensity p := by
  simp [schellingEntropyFunctional_def]

/-- Nonnegativity $\mathcal{H}(u) \ge 0$ for every nonnegative profile $u \ge 0$. -/
theorem schellingEntropyFunctional_nonneg {d : ℕ} {u : UnitAddTorus (Fin d) → ℝ}
    (hu : ∀ x, 0 ≤ u x) : 0 ≤ schellingEntropyFunctional u :=
  integral_nonneg fun x ↦ schellingEntropyDensity_nonneg (hu x)

/-- Unique stationary-point / minimizer characterization of $\mathcal{H}$: for continuous
$u : \mathbb{T}^d \to [0, \infty)$, $\mathcal{H}(u) = 0 \iff u \equiv 1/2$. -/
theorem schellingEntropyFunctional_eq_zero_iff {d : ℕ} {u : UnitAddTorus (Fin d) → ℝ}
    (hu_cont : Continuous u) (hu_nn : ∀ x, 0 ≤ u x) :
    schellingEntropyFunctional u = 0 ↔ ∀ x, u x = 1 / 2 := by
  refine ⟨fun hz ↦ ?_, fun h ↦ ?_⟩
  · have hpt := eq_zero_of_integral_nonneg_continuous
      (continuous_schellingEntropyDensity.comp hu_cont)
      (fun x ↦ schellingEntropyDensity_nonneg (hu_nn x)) hz
    exact fun x ↦ (schellingEntropyDensity_eq_zero_iff (hu_nn x)).mp (hpt x)
  · rw [show u = fun _ ↦ (1 / 2 : ℝ) from funext h, schellingEntropyFunctional_const,
      schellingEntropyDensity_half]

/-- Integral Pinsker-type bound
$\int_{\mathbb{T}^d} (u(x) - 1/2)^2\,\mathrm{d}x \le 2\mathcal{H}(u)$ for measurable
$u : \mathbb{T}^d \to [0, 1]$. -/
theorem integral_sub_half_sq_le_two_mul_schellingEntropyFunctional {d : ℕ}
    {u : UnitAddTorus (Fin d) → ℝ} (hu_meas : Measurable u) (hu_mem : ∀ x, u x ∈ Icc 0 1) :
    ∫ x : UnitAddTorus (Fin d), (u x - 1 / 2) ^ 2 ≤ 2 * schellingEntropyFunctional u := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1) continuous_schellingEntropyDensity.continuousOn
  have hint_H : Integrable (fun x : UnitAddTorus (Fin d) ↦ schellingEntropyDensity (u x)) :=
    integrable_of_bounded_torus M (continuous_schellingEntropyDensity.measurable.comp hu_meas)
      fun x ↦ by simpa [Real.norm_eq_abs] using hM (u x) (hu_mem x)
  have hint_sq : Integrable (fun x : UnitAddTorus (Fin d) ↦ (u x - 1 / 2) ^ 2) :=
    integrable_of_bounded_torus 1 (by fun_prop) fun x ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [(hu_mem x).1, (hu_mem x).2]
  rw [schellingEntropyFunctional_def, ← integral_const_mul]
  exact integral_mono hint_sq (hint_H.const_mul 2) fun x ↦
    sub_half_sq_le_two_mul_schellingEntropyDensity (hu_mem x)

/-- Reaction mobility weight $\frac{\gamma'_{\infty, \beta}(p)}{\log(2p)}$ for $p \ne 1/2$,
continuously extended by $\beta$ at $p = 1/2$. -/
def schellingMobilityWeight (T β p : ℝ) : ℝ :=
  if p = 1 / 2 then β else schellingGammaInfDeriv T β p / Real.log (2 * p)

theorem schellingMobilityWeight_def (T β p : ℝ) :
    schellingMobilityWeight T β p =
      if p = 1 / 2 then β else schellingGammaInfDeriv T β p / Real.log (2 * p) := by rfl

theorem schellingMobilityWeight_half (T β : ℝ) :
    schellingMobilityWeight T β (1 / 2) = β := by simp [schellingMobilityWeight_def]

/-- Continuity of `schellingMobilityWeight T β` at $p = 1/2$ when $p_0(T) < 1/2$. -/
theorem continuousAt_schellingMobilityWeight_half {T β : ℝ} (hhalf : thresholdMin T < 1 / 2) :
    ContinuousAt (schellingMobilityWeight T β) (1 / 2) := by
  rw [← continuousWithinAt_compl_self]
  change Tendsto (schellingMobilityWeight T β)
    (𝓝[≠] (1 / 2)) (𝓝 (schellingMobilityWeight T β (1 / 2)))
  rw [schellingMobilityWeight_half]
  have hd_log : HasDerivAt (fun p : ℝ ↦ Real.log (2 * p)) 2 (1 / 2) :=
    (((hasDerivAt_id (1 / 2 : ℝ)).const_mul 2).log (by norm_num)).congr_deriv (by norm_num)
  have hinv := (hasDerivAt_iff_tendsto_slope.mp hd_log).inv₀ two_ne_zero
  have hmul : Tendsto (fun p : ℝ ↦ (2 * β) * (slope (fun q : ℝ ↦ Real.log (2 * q)) (1 / 2) p)⁻¹)
    (𝓝[≠] (1 / 2)) (𝓝 β) := by
    have h := hinv.const_mul (2 * β)
    rwa [show (2 * β) * (2 : ℝ)⁻¹ = β by ring] at h
  refine hmul.congr' ?_
  have hhi : (1 / 2 : ℝ) < 1 - thresholdMin T := by linarith
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hhalf hhi),
    self_mem_nhdsWithin] with p hp hp_ne
  have hp_ne' : p ≠ 1 / 2 := hp_ne
  have hg : schellingGammaInfDeriv T β p = 2 * β * (p - 1 / 2) := by
    rw [schellingGammaInfDeriv_def]; split_ifs <;> linarith [hp.1, hp.2]
  rw [schellingMobilityWeight_def]
  simp only [hp_ne', ↓reduceIte, hg, slope_def_field]
  rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.log_one, sub_zero, inv_div]; ring

/-- **First mixing-regime equivalence**: for $\beta > 0$,
`schellingMobilityWeight T β u > 0` for all $u \in (0, 1]$ iff $p_0(T) < p^\ell(\beta)$. -/
theorem forall_schellingMobilityWeight_pos_iff {T β : ℝ} (hβ : 0 < β) :
    (∀ u ∈ Ioc (0 : ℝ) 1, 0 < schellingMobilityWeight T β u) ↔
      thresholdMin T < schellingPhaseLeft β := by
  have hord := schellingPhase_strict_order hβ
  have hpl_half : schellingPhaseLeft β < 1 / 2 := hord.2.1.trans hord.2.2.1
  refine ⟨fun hall ↦ ?_, fun hlt u hu ↦ ?_⟩
  · by_contra! hge
    have hpos := hall (schellingPhaseLeft β) ⟨hord.1, by linarith⟩
    have hderiv0 : schellingGammaInfDeriv T β (schellingPhaseLeft β) = 0 := by
      rw [schellingGammaInfDeriv_def]; simp only [hge, ↓reduceIte]; rw [schellingPhaseLeft_def]
      field_simp [show 1 + 2 * β ≠ 0 by linarith]; ring
    rw [schellingMobilityWeight_def] at hpos
    simp only [ne_of_lt hpl_half, ↓reduceIte, hderiv0, zero_div] at hpos
    exact lt_irrefl 0 hpos
  · have hp0_half : thresholdMin T < 1 / 2 := hlt.trans hpl_half
    rcases lt_trichotomy u (1 / 2) with hu_lt | rfl | hu_gt
    · rw [schellingMobilityWeight_def]; simp only [ne_of_lt hu_lt, ↓reduceIte]
      refine div_pos_of_neg_of_neg ?_ (Real.log_neg (by linarith [hu.1]) (by linarith))
      rw [schellingGammaInfDeriv_def]; split_ifs with h1 h2
      · rw [show 2 * β * (u - 1 / 2) + u = (1 + 2 * β) * (u - schellingPhaseLeft β) by
          rw [schellingPhaseLeft_def]; field_simp [show 1 + 2 * β ≠ 0 by linarith]; ring]
        exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
      · exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
      · exfalso; linarith
    · rw [schellingMobilityWeight_half]; exact hβ
    · rw [schellingMobilityWeight_def]; simp only [ne_of_gt hu_gt, ↓reduceIte]
      refine div_pos ?_ (Real.log_pos (by linarith))
      rw [schellingGammaInfDeriv_def]; split_ifs with h1 h2
      · exfalso; linarith
      · exact mul_pos (by linarith) (by linarith)
      · have hpr : schellingPhaseRight β < 1 - thresholdMin T := by
          rw [schellingPhaseRight_def]; linarith
        rw [show 2 * β * (u - 1 / 2) - (1 - u) = (1 + 2 * β) * (u - schellingPhaseRight β) by
          rw [schellingPhaseRight_def, schellingPhaseLeft_def]
          field_simp [show 1 + 2 * β ≠ 0 by linarith]; ring]
        exact mul_pos (by linarith) (by linarith)

/-- **Second mixing-regime equivalence**: for $\beta > 0$ and $p_0(T) < 1/2$,
$p_0(T) < p^\ell(\beta) \iff \frac{p_0(T)}{1 - 2 p_0(T)} < \beta$. -/
theorem thresholdMin_lt_schellingPhaseLeft_iff {T β : ℝ} (hβ : 0 < β)
    (hhalf : thresholdMin T < 1 / 2) :
    thresholdMin T < schellingPhaseLeft β ↔
      thresholdMin T / (1 - 2 * thresholdMin T) < β := by
  rw [schellingPhaseLeft_def, lt_div_iff₀ (by linarith), div_lt_iff₀ (by linarith)]
  constructor <;> intro h <;> nlinarith

/-- Boundary failure at $T = 1/2$: for $\beta > 0$, `schellingMobilityWeight (1 / 2) β` vanishes at
$p^\ell(\beta) \in (0, 1]$ and so is not strictly positive on $(0, 1]$. -/
theorem not_forall_schellingMobilityWeight_pos_half {β : ℝ} (hβ : 0 < β) :
    ¬ ∀ u ∈ Ioc (0 : ℝ) 1, 0 < schellingMobilityWeight (1 / 2) β u := by
  rw [forall_schellingMobilityWeight_pos_iff hβ]
  have hp0 : thresholdMin (1 / 2) = 1 / 2 := by norm_num [thresholdMin_def]
  have hord := schellingPhase_strict_order hβ
  linarith [hord.2.1, hord.2.2.1]

private lemma measurable_schellingMobilityWeight (T β : ℝ) :
    Measurable (schellingMobilityWeight T β) := by
  unfold schellingMobilityWeight
  exact Measurable.ite (measurableSet_singleton _) measurable_const
    ((measurable_schellingGammaInfDeriv T β).div
      (Real.measurable_log.comp (measurable_const.mul measurable_id)))

private lemma abs_schellingMobilityWeight_le_of_lt_half {T β p : ℝ}
    (hhalf : thresholdMin T < 1 / 2) (hp : p ∈ Ioc 0 1) :
    |schellingMobilityWeight T β p| ≤
      2 * |β| + 2 * (2 * |β| + 1) / (1 / 2 - thresholdMin T) := by
  set δ : ℝ := 1 / 2 - thresholdMin T
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hnn : 0 ≤ 2 * (2 * |β| + 1) / δ := by positivity
  by_cases hmid : thresholdMin T < p ∧ p < 1 - thresholdMin T
  · rcases eq_or_ne p (1 / 2) with rfl | hne
    · rw [schellingMobilityWeight_half]; linarith [abs_nonneg β]
    · have hg : schellingGammaInfDeriv T β p = 2 * β * (p - 1 / 2) := by
        rw [schellingGammaInfDeriv_def]; split_ifs <;> linarith [hmid.1, hmid.2]
      rw [schellingMobilityWeight_def]; simp only [hne, ↓reduceIte, hg]
      have hquot : |(2 * p - 1) / Real.log (2 * p)| ≤ 2 := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hlog_le := Real.log_le_sub_one_of_pos (mul_pos two_pos hp.1)
          have hlog_neg : Real.log (2 * p) < 0 := Real.log_neg (by linarith [hp.1]) (by linarith)
          rw [abs_of_pos (div_pos_of_neg_of_neg (by linarith) hlog_neg),
            show (2 * p - 1) / Real.log (2 * p) = (1 - 2 * p) / (-Real.log (2 * p)) by ring,
            div_le_iff₀ (by linarith)]
          linarith
        · have hmul := sub_one_le_mul_log (mul_pos two_pos hp.1)
          have hlog_pos : 0 < Real.log (2 * p) := Real.log_pos (by linarith)
          rw [abs_of_pos (div_pos (by linarith) hlog_pos), div_le_iff₀ hlog_pos]; nlinarith [hp.2]
      rw [show 2 * β * (p - 1 / 2) / Real.log (2 * p) =
        β * ((2 * p - 1) / Real.log (2 * p)) by ring, abs_mul]
      nlinarith [abs_nonneg β]
  · have hne : p ≠ 1 / 2 := by rintro rfl; exact hmid ⟨hhalf, by linarith⟩
    rw [schellingMobilityWeight_def]; simp only [hne, ↓reduceIte, abs_div]
    have hnum : |schellingGammaInfDeriv T β p| ≤ 2 * (2 * |β| + 1) := by
      have hp_abs : |p| ≤ 1 := abs_le.mpr ⟨by linarith [hp.1], hp.2⟩
      exact (abs_schellingGammaInfDeriv_le T β p).trans (by nlinarith [abs_nonneg β])
    have hden : δ ≤ |Real.log (2 * p)| := by
      rcases le_or_gt p (thresholdMin T) with hle | hgt
      · have hlog_le := Real.log_le_sub_one_of_pos (mul_pos two_pos hp.1)
        rw [abs_of_neg (Real.log_neg (by linarith [hp.1]) (by linarith))]; dsimp only [δ]; linarith
      · have hge : 1 - thresholdMin T ≤ p := by by_contra hlt; exact hmid ⟨hgt, not_le.mp hlt⟩
        have hmul := sub_one_le_mul_log (mul_pos two_pos hp.1)
        rw [abs_of_pos (Real.log_pos (by linarith))]; dsimp only [δ]; nlinarith [hp.2]
    linarith [div_le_div₀ (by positivity) hnum hδ hden, abs_nonneg β]

/-- Wasserstein-like mobility operator $\mathcal{K}(u)\xi(x) =
-2\alpha \nabla \cdot (u \nabla \xi)(x) +
\frac{\gamma'_{\infty, \beta}(u(x))}{\log(2u(x))}\xi(x)$. -/
def schellingMobilityOp {d : ℕ} (T α β : ℝ) (u ξ : UnitAddTorus (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) : ℝ :=
  -2 * α * torusDiv (fun y ↦ u y • torusGrad ξ y) x + schellingMobilityWeight T β (u x) * ξ x

theorem schellingMobilityOp_def {d : ℕ} (T α β : ℝ) (u ξ : UnitAddTorus (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) : schellingMobilityOp T α β u ξ x =
      -2 * α * torusDiv (fun y ↦ u y • torusGrad ξ y) x +
        schellingMobilityWeight T β (u x) * ξ x := by rfl

/-- Quadratic form $\int_{\mathbb{T}^d} \left(2\alpha u(x)\|\nabla \xi(x)\|^2 +
\frac{\gamma'_{\infty, \beta}(u(x))}{\log(2u(x))}\xi(x)^2\right)\mathrm{d}x$. -/
def schellingMobilityQuadForm {d : ℕ} (T α β : ℝ) (u ξ : UnitAddTorus (Fin d) → ℝ) : ℝ :=
  ∫ x, (2 * α * u x * ‖torusGrad ξ x‖ ^ 2 + schellingMobilityWeight T β (u x) * ξ x ^ 2)

theorem schellingMobilityQuadForm_def {d : ℕ} (T α β : ℝ) (u ξ : UnitAddTorus (Fin d) → ℝ) :
    schellingMobilityQuadForm T α β u ξ =
      ∫ x, (2 * α * u x * ‖torusGrad ξ x‖ ^ 2 + schellingMobilityWeight T β (u x) * ξ x ^ 2) := by
  rfl

private lemma integrable_schellingMobilityWeight_mul {d : ℕ} {T β : ℝ}
    (hhalf : thresholdMin T < 1 / 2) {u φ : UnitAddTorus (Fin d) → ℝ}
    (hu_meas : Measurable u) (hu_mem : ∀ x, u x ∈ Ioc 0 1) (hφ : Continuous φ) :
    Integrable (fun x ↦ schellingMobilityWeight T β (u x) * φ x) := by
  let φB : C(UnitAddTorus (Fin d), ℝ) := ⟨φ, hφ⟩
  set M : ℝ := 2 * |β| + 2 * (2 * |β| + 1) / (1 / 2 - thresholdMin T)
  have hM_nn : 0 ≤ M := by
    have : 0 < 1 / 2 - thresholdMin T := by linarith
    dsimp only [M]; positivity
  refine integrable_of_bounded_torus (M * ‖φB‖)
    (((measurable_schellingMobilityWeight T β).comp hu_meas).mul hφ.measurable) fun x ↦ ?_
  rw [abs_mul]
  exact mul_le_mul (abs_schellingMobilityWeight_le_of_lt_half hhalf (hu_mem x))
    (by simpa [Real.norm_eq_abs, φB] using φB.norm_coe_le_norm x) (abs_nonneg _) hM_nn

/-- Integration-by-parts identity $\int_{\mathbb{T}^d} \xi \mathcal{K}(u)\xi =
\mathrm{schellingMobilityQuadForm}\ T\ \alpha\ \beta\ u\ \xi$. -/
theorem integral_mul_schellingMobilityOp_eq {d : ℕ} {T α β : ℝ} (hhalf : thresholdMin T < 1 / 2)
    {u ξ : UnitAddTorus (Fin d) → ℝ}
    (hu : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin d) ↦ u (torusProj y)))
    (hu_mem : ∀ x, u x ∈ Ioc 0 1)
    (hξ : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ ξ (torusProj y))) :
    ∫ x, ξ x * schellingMobilityOp T α β u ξ x = schellingMobilityQuadForm T α β u ξ := by
  have hξ1 := hξ.of_le one_le_two
  have hu_cont : Continuous u := continuous_of_comp_torusProj hu.continuous
  have hξ_cont : Continuous ξ := continuous_of_comp_torusProj hξ1.continuous
  have hgξ_cont : Continuous (torusGrad ξ) := continuous_torusGrad hξ1
  set V : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) := fun w ↦ u w • torusGrad ξ w
  have hV : ContDiff ℝ 1 (fun y ↦ V (torusProj y)) := hu.smul (contDiff_torusGrad_comp hξ)
  have hdiv_c : Continuous (torusDiv V) := continuous_torusDiv hV
  have hibp := integral_mul_torusDiv_eq_neg_integral_inner_torusGrad (V := V) hξ1 hV
  have hpt : (fun x ↦ ξ x * schellingMobilityOp T α β u ξ x) =
      fun x ↦ (-2 * α) * (ξ x * torusDiv V x) + schellingMobilityWeight T β (u x) * ξ x ^ 2 := by
    ext x; rw [schellingMobilityOp_def]; dsimp only [V]; ring
  have hint1 : Integrable (fun x ↦ (-2 * α) * (ξ x * torusDiv V x)) :=
    integrable_of_continuous_torus (by fun_prop)
  have hint2 := integrable_schellingMobilityWeight_mul (β := β) hhalf hu_cont.measurable hu_mem
    (by fun_prop : Continuous fun x ↦ ξ x ^ 2)
  have hint_g : Integrable (fun x ↦ 2 * α * u x * ‖torusGrad ξ x‖ ^ 2) :=
    integrable_of_continuous_torus (by fun_prop)
  have hin_eq : (fun x ↦ ⟪torusGrad ξ x, V x⟫_ℝ) = fun x ↦ u x * ‖torusGrad ξ x‖ ^ 2 := by
    ext x; dsimp only [V]; rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
  rw [hpt, integral_add hint1 hint2, integral_const_mul, hibp, hin_eq,
    schellingMobilityQuadForm_def, integral_add hint_g hint2,
    show (fun x ↦ 2 * α * u x * ‖torusGrad ξ x‖ ^ 2) =
      fun x ↦ (2 * α) * (u x * ‖torusGrad ξ x‖ ^ 2) by ext x; ring, integral_const_mul]
  ring

/-- Nonnegativity of `schellingMobilityQuadForm` in the mixing phase ($p_0(T) < p^\ell(\beta)$). -/
theorem schellingMobilityQuadForm_nonneg {d : ℕ} {T α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (hpl : thresholdMin T < schellingPhaseLeft β) {u : UnitAddTorus (Fin d) → ℝ}
    (hu_mem : ∀ x, u x ∈ Ioc 0 1) (ξ : UnitAddTorus (Fin d) → ℝ) :
    0 ≤ schellingMobilityQuadForm T α β u ξ := by
  have hw := (forall_schellingMobilityWeight_pos_iff hβ).mpr hpl
  exact integral_nonneg fun x ↦ add_nonneg
    (mul_nonneg (mul_nonneg (by positivity) (hu_mem x).1.le) (sq_nonneg _))
    (mul_nonneg (hw (u x) (hu_mem x)).le (sq_nonneg _))

/-- Positive-definiteness of $\mathcal{K}(u)$ in the mixing phase ($p_0(T) < p^\ell(\beta)$):
`schellingMobilityQuadForm T α β u ξ = 0` iff $\xi \equiv 0$. -/
theorem schellingMobilityQuadForm_eq_zero_iff {d : ℕ} {T α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (hpl : thresholdMin T < schellingPhaseLeft β) {u ξ : UnitAddTorus (Fin d) → ℝ}
    (hu_meas : Measurable u) (hu_mem : ∀ x, u x ∈ Ioc 0 1)
    (hξ : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin d) ↦ ξ (torusProj y))) :
    schellingMobilityQuadForm T α β u ξ = 0 ↔ ∀ x, ξ x = 0 := by
  have hord := schellingPhase_strict_order hβ
  have hhalf : thresholdMin T < 1 / 2 := hpl.trans (hord.2.1.trans hord.2.2.1)
  have hw := (forall_schellingMobilityWeight_pos_iff hβ).mpr hpl
  refine ⟨fun hz ↦ ?_, fun h0 ↦ ?_⟩
  · have hξ_cont : Continuous ξ := continuous_of_comp_torusProj hξ.continuous
    have hgξ_cont : Continuous (torusGrad ξ) := continuous_torusGrad hξ
    let gξB : C(UnitAddTorus (Fin d), EuclideanSpace ℝ (Fin d)) := ⟨torusGrad ξ, hgξ_cont⟩
    have hint1 : Integrable (fun x ↦ 2 * α * u x * ‖torusGrad ξ x‖ ^ 2) :=
      integrable_of_bounded_torus (2 * α * ‖gξB‖ ^ 2) (by fun_prop) fun x ↦ by
        rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (hu_mem x).1.le) (sq_nonneg _))]
        have hg_le : ‖torusGrad ξ x‖ ^ 2 ≤ ‖gξB‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (by simpa [gξB] using gξB.norm_coe_le_norm x) 2
        simpa only [mul_one] using mul_le_mul
          (mul_le_mul_of_nonneg_left (hu_mem x).2 (by positivity)) hg_le (sq_nonneg _)
          (by positivity)
    have hint2 := integrable_schellingMobilityWeight_mul (β := β) hhalf hu_meas hu_mem
      (by fun_prop : Continuous fun x ↦ ξ x ^ 2)
    have hae := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun x ↦ add_nonneg
        (mul_nonneg (mul_nonneg (by positivity) (hu_mem x).1.le) (sq_nonneg _))
        (mul_nonneg (hw (u x) (hu_mem x)).le (sq_nonneg _))) (hint1.add hint2)).mp hz
    have hξ_ae : ξ =ᵐ[volume] 0 := hae.mono fun x hx ↦ by
      have h1 : 0 ≤ 2 * α * u x * ‖torusGrad ξ x‖ ^ 2 :=
        mul_nonneg (mul_nonneg (by positivity) (hu_mem x).1.le) (sq_nonneg _)
      have h2_pos : 0 < schellingMobilityWeight T β (u x) := hw (u x) (hu_mem x)
      have hsq : schellingMobilityWeight T β (u x) * ξ x ^ 2 = 0 := by
        dsimp only [Pi.zero_apply] at hx; nlinarith [sq_nonneg (ξ x)]
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq).resolve_left h2_pos.ne')
    exact fun x ↦ congr_fun (hξ_cont.ae_eq_iff_eq volume continuous_const |>.mp hξ_ae) x
  · rw [show ξ = fun _ ↦ (0 : ℝ) from funext h0, schellingMobilityQuadForm_def]; simp

private lemma torusGrad_log_two_mul {d : ℕ} {u : UnitAddTorus (Fin d) → ℝ}
    (hu : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin d) ↦ u (torusProj y)))
    (hu_pos : ∀ x, 0 < u x) (x : UnitAddTorus (Fin d)) :
    torusGrad (fun z ↦ Real.log (2 * u z)) x = (u x)⁻¹ • torusGrad u x := by
  obtain ⟨z, rfl⟩ := surjective_torusProj d x
  rw [torusGrad_torusProj, torusGrad_torusProj]
  set U : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ u (torusProj y)
  have hUd : HasFDerivAt U (fderiv ℝ U z) z := (hu.differentiable one_ne_zero z).hasFDerivAt
  have hlog : HasFDerivAt (fun y ↦ Real.log (2 * U y)) ((U z)⁻¹ • fderiv ℝ U z) z := by
    refine ((hUd.const_mul 2).log (by linarith [hu_pos (torusProj z)])).congr_fderiv ?_
    ext v; simp only [smul_apply, smul_eq_mul]
    field_simp [ne_of_gt (hu_pos (torusProj z))]
  dsimp only [U] at hlog
  rw [gradient, gradient, hlog.fderiv, map_smul]

/-- Operator identity $\mathcal{K}(u)(\delta\mathcal{H}(u)) = -2\alpha \Delta u +
\gamma'_{\infty, \beta}(u)$ for $C^2$ positive profiles when $p_0(T) < 1/2$. -/
theorem schellingMobilityOp_log_two_mul {d : ℕ} {T α β : ℝ} (hhalf : thresholdMin T < 1 / 2)
    {u : UnitAddTorus (Fin d) → ℝ}
    (hu : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ u (torusProj y)))
    (hu_pos : ∀ x, 0 < u x) (x : UnitAddTorus (Fin d)) :
    schellingMobilityOp T α β u (fun z ↦ Real.log (2 * u z)) x =
      -2 * α * torusLaplacian u x + schellingGammaInfDeriv T β (u x) := by
  rw [schellingMobilityOp_def]
  have hflux : (fun y : UnitAddTorus (Fin d) ↦ u y • torusGrad (fun z ↦ Real.log (2 * u z)) y) =
      torusGrad u := by
    ext y i
    rw [torusGrad_log_two_mul (hu.of_le one_le_two) hu_pos y, smul_smul,
      mul_inv_cancel₀ (hu_pos y).ne', one_smul]
  rw [hflux, torusDiv_torusGrad_eq_torusLaplacian hu x]
  congr 1
  rcases eq_or_ne (u x) (1 / 2) with h_eq | h_ne
  · rw [h_eq, schellingMobilityWeight_half, show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.log_one,
      mul_zero, schellingGammaInfDeriv_def]
    split_ifs <;> linarith
  · rw [schellingMobilityWeight_def]; simp only [h_ne, ↓reduceIte]
    exact div_mul_cancel₀ _ (Real.log_ne_zero_of_pos_of_ne_one
      (by linarith [hu_pos x]) (by intro h; apply h_ne; linarith))

/-- Fisher-information identity $\int_{\mathbb{T}^d} \Delta u(x)\log(2u(x))\,\mathrm{d}x =
-\int_{\mathbb{T}^d} \frac{\|\nabla u(x)\|^2}{u(x)}\,\mathrm{d}x$ for $C^2$ positive profiles. -/
theorem integral_torusLaplacian_mul_log_two_mul {d : ℕ} {u : UnitAddTorus (Fin d) → ℝ}
    (hu : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ u (torusProj y)))
    (hu_pos : ∀ x, 0 < u x) :
    ∫ x : UnitAddTorus (Fin d), torusLaplacian u x * Real.log (2 * u x) =
      -∫ x : UnitAddTorus (Fin d), ‖torusGrad u x‖ ^ 2 / u x := by
  have hu1 : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin d) ↦ u (torusProj y)) :=
    hu.of_le one_le_two
  have hlog_c1 : ContDiff ℝ 1
      (fun y : EuclideanSpace ℝ (Fin d) ↦ (fun w ↦ Real.log (2 * u w)) (torusProj y)) :=
    (contDiff_const.mul hu1).log fun y ↦ by linarith [hu_pos (torusProj y)]
  have hgreen := integral_mul_torusLaplacian_eq_neg_integral_inner_torusGrad
    (φ := fun w ↦ Real.log (2 * u w)) hlog_c1 hu
  rw [show (fun x : UnitAddTorus (Fin d) ↦ torusLaplacian u x * Real.log (2 * u x)) =
      fun x ↦ Real.log (2 * u x) * torusLaplacian u x by ext x; ring, hgreen]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [torusGrad_log_two_mul hu1 hu_pos x, real_inner_smul_left, real_inner_self_eq_norm_sq,
    div_eq_inv_mul]

/-- Linear entropy-dissipation rate $c = \beta - \frac{p_0(T)}{1 - 2 p_0(T)}$. -/
def schellingMixingRate (T β : ℝ) : ℝ := β - thresholdMin T / (1 - 2 * thresholdMin T)

theorem schellingMixingRate_def (T β : ℝ) :
    schellingMixingRate T β = β - thresholdMin T / (1 - 2 * thresholdMin T) := by rfl

/-- Strict positivity $c > 0$ in the mixing phase ($\beta > 0$ and $p_0(T) < p^\ell(\beta)$). -/
theorem schellingMixingRate_pos {T β : ℝ} (hβ : 0 < β)
    (hpl : thresholdMin T < schellingPhaseLeft β) : 0 < schellingMixingRate T β := by
  have hord := schellingPhase_strict_order hβ
  have hhalf : thresholdMin T < 1 / 2 := hpl.trans (hord.2.1.trans hord.2.2.1)
  have hlt := (thresholdMin_lt_schellingPhaseLeft_iff hβ hhalf).mp hpl
  rw [schellingMixingRate_def]; linarith

/-- **Pointwise mixing-regime linear entropy dissipation inequality**: for
$T \in [0, 1]$, $\beta > 0$, $p_0(T) < p^\ell(\beta)$, and $u \in (0, 1]$,
$2 c\,\mathrm{schellingEntropyDensity}(u) \le \gamma'_{\infty, \beta}(u)\log(2u)$ and
$c\,\mathrm{schellingEntropyDensity}(u) \le \gamma'_{\infty, \beta}(u)\log(2u)$. -/
theorem schellingMixingRate_mul_schellingEntropyDensity_le {T β u : ℝ} (hT : T ∈ Icc 0 1)
    (hβ : 0 < β) (hpl : thresholdMin T < schellingPhaseLeft β) (hu : u ∈ Ioc 0 1) :
    2 * schellingMixingRate T β * schellingEntropyDensity u ≤
        schellingGammaInfDeriv T β u * Real.log (2 * u) ∧
      schellingMixingRate T β * schellingEntropyDensity u ≤
        schellingGammaInfDeriv T β u * Real.log (2 * u) := by
  have hc_pos := schellingMixingRate_pos hβ hpl
  have hord := schellingPhase_strict_order hβ
  have hhalf : thresholdMin T < 1 / 2 := hpl.trans (hord.2.1.trans hord.2.2.1)
  have hp0_nn : 0 ≤ thresholdMin T := (thresholdMin_mem_Icc hT).1
  have hd_pos : 0 < 1 - 2 * thresholdMin T := by linarith
  have hlog_le := Real.log_le_sub_one_of_pos (mul_pos two_pos hu.1)
  have hent_le : schellingEntropyDensity u ≤ (u - 1 / 2) * Real.log (2 * u) := by
    rw [schellingEntropyDensity_def]; linarith
  have h2c : 2 * schellingMixingRate T β * schellingEntropyDensity u ≤
      schellingGammaInfDeriv T β u * Real.log (2 * u) := by
    refine (mul_le_mul_of_nonneg_left hent_le (by positivity)).trans ?_
    rw [← mul_assoc, schellingGammaInfDeriv_def]
    split_ifs with h1 h2
    · have hlog_neg : Real.log (2 * u) < 0 := Real.log_neg (by linarith [hu.1]) (by linarith)
      have hdiv : u ≤ thresholdMin T * (1 - 2 * u) / (1 - 2 * thresholdMin T) :=
        (le_div_iff₀ hd_pos).mpr (by linarith)
      have hcoef : 2 * β * (u - 1 / 2) + u ≤ 2 * schellingMixingRate T β * (u - 1 / 2) := by
        rw [schellingMixingRate_def]
        linarith [show 2 * (β - thresholdMin T / (1 - 2 * thresholdMin T)) * (u - 1 / 2) =
          2 * β * (u - 1 / 2) + thresholdMin T * (1 - 2 * u) / (1 - 2 * thresholdMin T) by ring]
      exact mul_le_mul_of_nonpos_right hcoef hlog_neg.le
    · have hc_le : schellingMixingRate T β ≤ β := by
        rw [schellingMixingRate_def]; linarith [div_nonneg hp0_nn hd_pos.le]
      nlinarith [(schellingEntropyDensity_nonneg hu.1.le).trans hent_le]
    · have hlog_pos : 0 < Real.log (2 * u) := Real.log_pos (by linarith)
      have hdiv : 1 - u ≤ thresholdMin T * (2 * u - 1) / (1 - 2 * thresholdMin T) :=
        (le_div_iff₀ hd_pos).mpr (by linarith)
      have hcoef : 2 * schellingMixingRate T β * (u - 1 / 2) ≤
          2 * β * (u - 1 / 2) - (1 - u) := by
        rw [schellingMixingRate_def]
        linarith [show 2 * (β - thresholdMin T / (1 - 2 * thresholdMin T)) * (u - 1 / 2) =
          2 * β * (u - 1 / 2) - thresholdMin T * (2 * u - 1) / (1 - 2 * thresholdMin T) by ring]
      exact mul_le_mul_of_nonneg_right hcoef hlog_pos.le
  exact ⟨h2c, (by nlinarith [schellingEntropyDensity_nonneg hu.1.le] :
    schellingMixingRate T β * schellingEntropyDensity u ≤
      2 * schellingMixingRate T β * schellingEntropyDensity u).trans h2c⟩

/-- Integral reaction entropy dissipation bound for measurable $u : \mathbb{T}^d \to (0, 1]$ with
integrable dissipation density. -/
theorem neg_integral_schellingGammaInfDeriv_mul_log_le {d : ℕ} {T β : ℝ} (hT : T ∈ Icc 0 1)
    (hβ : 0 < β) (hpl : thresholdMin T < schellingPhaseLeft β) {u : UnitAddTorus (Fin d) → ℝ}
    (hu_meas : Measurable u) (hu_mem : ∀ x, u x ∈ Ioc 0 1)
    (hint : Integrable (fun x ↦ schellingGammaInfDeriv T β (u x) * Real.log (2 * u x))) :
    -∫ x, schellingGammaInfDeriv T β (u x) * Real.log (2 * u x) ≤
      -schellingMixingRate T β * schellingEntropyFunctional u := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1) continuous_schellingEntropyDensity.continuousOn
  have hint_H : Integrable (fun x ↦ schellingEntropyDensity (u x)) :=
    integrable_of_bounded_torus M (continuous_schellingEntropyDensity.measurable.comp hu_meas)
      fun x ↦ by simpa [Real.norm_eq_abs] using hM (u x) ⟨(hu_mem x).1.le, (hu_mem x).2⟩
  have hle := integral_mono (hint_H.const_mul (schellingMixingRate T β)) hint fun x ↦
    (schellingMixingRate_mul_schellingEntropyDensity_le hT hβ hpl (hu_mem x)).2
  rw [integral_const_mul, ← schellingEntropyFunctional_def] at hle; linarith

/-- Integral reaction entropy dissipation bound for continuous profiles
$u : \mathbb{T}^d \to (0, 1]$. -/
theorem neg_integral_schellingGammaInfDeriv_mul_log_le_of_continuous {d : ℕ} {T β : ℝ}
    (hT : T ∈ Icc 0 1) (hβ : 0 < β) (hpl : thresholdMin T < schellingPhaseLeft β)
    {u : UnitAddTorus (Fin d) → ℝ} (hu_cont : Continuous u) (hu_mem : ∀ x, u x ∈ Ioc 0 1) :
    -∫ x, schellingGammaInfDeriv T β (u x) * Real.log (2 * u x) ≤
      -schellingMixingRate T β * schellingEntropyFunctional u :=
  neg_integral_schellingGammaInfDeriv_mul_log_le hT hβ hpl hu_cont.measurable hu_mem
    (integrable_schellingGammaInfDeriv_mul T β hu_cont
      (Continuous.log (by fun_prop) fun x ↦ by linarith [(hu_mem x).1]))

/-- Grönwall exponential decay for any nonnegative differentiable trajectory satisfying
$\mathcal{H}'(t) \le -c\,\mathcal{H}(t)$ on $[0, \infty)$ with $c > 0$. -/
theorem le_mul_exp_and_tendsto_zero_of_hasDerivAt_le_neg_mul {H H' : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hH_nn : ∀ t ≥ 0, 0 ≤ H t) (hH_deriv : ∀ t ≥ 0, HasDerivAt H (H' t) t)
    (hH_le : ∀ t ≥ 0, H' t ≤ -c * H t) :
    (∀ t ≥ 0, H t ≤ H 0 * Real.exp (-c * t)) ∧ Tendsto H atTop (𝓝 0) := by
  have hexp (t : ℝ) (ht : 0 ≤ t) : H t ≤ H 0 * Real.exp (-c * t) := by
    simpa [sub_zero, neg_mul] using
      TauCeti.le_mul_exp_of_hasDerivAt_le_neg_mul (T := 0) (lam := c) hH_deriv hH_le ht
  refine ⟨hexp, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
    (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ hH_nn t ht)
    (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ hexp t ht)⟩
  simpa [mul_zero] using (Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))).const_mul (H 0)

/-- Instantaneous entropy dissipation chain along smooth positive solutions of
$\partial_t u = 2\alpha \Delta u - \gamma'_{\infty, \beta}(u)$ in the mixing phase:
$\frac{\mathrm{d}}{\mathrm{d}t}\mathcal{H}(u(t)) = \int \partial_t u \log(2u) \le
-\int \gamma'_{\infty, \beta}(u)\log(2u) \le -c\mathcal{H}(u(t))$. -/
theorem hasDerivAt_schellingEntropyFunctional_along_pde {d : ℕ} {T α β t : ℝ} (hT : T ∈ Icc 0 1)
    (hα : 0 ≤ α) (hβ : 0 < β) (hpl : thresholdMin T < schellingPhaseLeft β)
    {u : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hu_reg : ContDiff ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ u p.1 (torusProj p.2)))
    (hu_mem : ∀ x, u t x ∈ Ioc 0 1)
    (hpde : ∀ x, deriv (fun s ↦ u s x) t =
      2 * α * torusLaplacian (u t) x - schellingGammaInfDeriv T β (u t x)) :
    HasDerivAt (fun s ↦ schellingEntropyFunctional (u s))
        (∫ x, deriv (fun s ↦ u s x) t * Real.log (2 * u t x)) t ∧
      ∫ x, deriv (fun s ↦ u s x) t * Real.log (2 * u t x) ≤
        -∫ x, schellingGammaInfDeriv T β (u t x) * Real.log (2 * u t x) ∧
      -∫ x, schellingGammaInfDeriv T β (u t x) * Real.log (2 * u t x) ≤
        -schellingMixingRate T β * schellingEntropyFunctional (u t) := by
  obtain ⟨hu_cont, hslice2, hslice_dt, hu_deriv, hdt_cont, _, _, _⟩ :=
    spacetime_slice_regularity hu_reg
  have hut_cont : Continuous (u t) := by change Continuous fun x ↦ uncurry u (t, x); fun_prop
  obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty hut_cont.continuousOn
  set δ : ℝ := u t x₀
  have hδ : 0 < δ := (hu_mem x₀).1
  obtain ⟨r, ⟨hr_pos, hr_le⟩, hr_close⟩ := exists_nhds_uniform_close_torus hu_cont t (half_pos hδ)
  have hpos_loc {s : ℝ} (hs : s ∈ Ioo (t - r) (t + r)) (x : UnitAddTorus (Fin d)) :
      δ / 2 < u s x := by
    have hmin : δ ≤ u t x := hx₀ (mem_univ x)
    linarith [(abs_lt.mp (hr_close s hs x)).1]
  have hb_cont : Continuous (fun p : ℝ × UnitAddTorus (Fin d) ↦
      |deriv (fun τ ↦ u τ p.2) p.1| * |Real.log (2 * max (δ / 2) (uncurry u p))|) := by
    have hlog := Continuous.log (f := fun p : ℝ × UnitAddTorus (Fin d) ↦
      2 * max (δ / 2) (uncurry u p)) (by fun_prop) fun _ ↦ by positivity
    fun_prop
  have hdt_t_c : Continuous (fun x ↦ deriv (fun s ↦ u s x) t) :=
    continuous_of_comp_torusProj (hslice_dt t).continuous
  have hlog_t_c : Continuous (fun x ↦ Real.log (2 * u t x)) :=
    Continuous.log (by fun_prop) fun x ↦ by linarith [(hu_mem x).1]
  have hdH := hasDerivAt_integral_torus_of_cont_bound hr_pos hr_le
    (F := fun s x ↦ schellingEntropyDensity (u s x))
    (F' := fun s x ↦ deriv (fun τ ↦ u τ x) s * Real.log (2 * u s x))
    (fun s ↦ by
      have hc := continuous_schellingEntropyDensity
      have hus : Continuous (u s) := by change Continuous fun x ↦ uncurry u (s, x); fun_prop
      fun_prop)
    (hdt_t_c.mul hlog_t_c).aestronglyMeasurable hb_cont
    (fun x s hs ↦ by
      dsimp only [uncurry]; rw [Real.norm_eq_abs, abs_mul, max_eq_right (hpos_loc hs x).le])
    (fun x s hs ↦ by
      have hc := (hasDerivAt_schellingEntropyDensity
        ((half_pos hδ).trans (hpos_loc hs x))).comp s (hu_deriv s x)
      dsimp only [Function.comp_def] at hc; exact hc.congr_deriv (by ring))
  refine ⟨hdH, ?_, neg_integral_schellingGammaInfDeriv_mul_log_le_of_continuous
    hT hβ hpl hut_cont hu_mem⟩
  have hlap_c : Continuous (torusLaplacian (u t)) := continuous_torusLaplacian (hslice2 t)
  have hint_lap : Integrable (fun x ↦ (2 * α) * (torusLaplacian (u t) x * Real.log (2 * u t x))) :=
    integrable_of_continuous_torus (by fun_prop)
  have hint_gam := integrable_schellingGammaInfDeriv_mul T β hut_cont hlog_t_c
  rw [show (fun x ↦ deriv (fun s ↦ u s x) t * Real.log (2 * u t x)) =
      fun x ↦ (2 * α) * (torusLaplacian (u t) x * Real.log (2 * u t x)) -
        schellingGammaInfDeriv T β (u t x) * Real.log (2 * u t x) by ext x; rw [hpde x]; ring,
    integral_sub hint_lap hint_gam, integral_const_mul,
    integral_torusLaplacian_mul_log_two_mul (hslice2 t) fun x ↦ (hu_mem x).1]
  have hfish_nn : 0 ≤ ∫ x : UnitAddTorus (Fin d), ‖torusGrad (u t) x‖ ^ 2 / u t x :=
    integral_nonneg fun x ↦ div_nonneg (sq_nonneg _) (hu_mem x).1.le
  nlinarith

/-- **Mixing-regime exponential entropy decay and $L^2(\mathbb{T}^d)$ relaxation to $1/2$**: along
any $C^2$ solution with $u(t, x) \in (0, 1]$ for $t \ge 0$ solving
$\partial_t u = 2\alpha \Delta u - \gamma'_{\infty, \beta}(u)$ in the mixing phase
($T \in [0, 1]$, $\alpha \ge 0$, $\beta > 0$, $p_0(T) < p^\ell(\beta)$),
$\mathcal{H}(u(t)) \le \mathcal{H}(u(0)) e^{-c t}$, $\lim_{t \to \infty} \mathcal{H}(u(t)) = 0$,
and $\lim_{t \to \infty} \int_{\mathbb{T}^d} (u(t, x) - 1/2)^2\,\mathrm{d}x = 0$. -/
theorem schellingEntropyFunctional_le_mul_exp_along_pde {d : ℕ} {T α β : ℝ} (hT : T ∈ Icc 0 1)
    (hα : 0 ≤ α) (hβ : 0 < β) (hpl : thresholdMin T < schellingPhaseLeft β)
    {u : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hu_reg : ContDiff ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ u p.1 (torusProj p.2)))
    (hu_mem : ∀ t ≥ 0, ∀ x, u t x ∈ Ioc 0 1)
    (hpde : ∀ t ≥ 0, ∀ x, deriv (fun s ↦ u s x) t =
      2 * α * torusLaplacian (u t) x - schellingGammaInfDeriv T β (u t x)) :
    (∀ t ≥ 0, schellingEntropyFunctional (u t) ≤
        schellingEntropyFunctional (u 0) * Real.exp (-schellingMixingRate T β * t)) ∧
      Tendsto (fun t ↦ schellingEntropyFunctional (u t)) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ ∫ x, (u t x - 1 / 2) ^ 2) atTop (𝓝 0) := by
  have hd (t : ℝ) (ht : 0 ≤ t) := hasDerivAt_schellingEntropyFunctional_along_pde
    hT hα hβ hpl hu_reg (hu_mem t ht) (hpde t ht)
  obtain ⟨hexp, htend⟩ := le_mul_exp_and_tendsto_zero_of_hasDerivAt_le_neg_mul
    (schellingMixingRate_pos hβ hpl)
    (fun t ht ↦ schellingEntropyFunctional_nonneg fun x ↦ (hu_mem t ht x).1.le)
    (fun t ht ↦ (hd t ht).1) (fun t ht ↦ (hd t ht).2.1.trans (hd t ht).2.2)
  obtain ⟨hu_cont, _, _, _, _, _, _, _⟩ := spacetime_slice_regularity hu_reg
  refine ⟨hexp, htend, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa [mul_zero] using htend.const_mul 2)
    (Eventually.of_forall fun t ↦ integral_nonneg fun x ↦ sq_nonneg _)
    (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ ?_)⟩
  have hut_c : Continuous (u t) := by change Continuous fun x ↦ uncurry u (t, x); fun_prop
  exact integral_sub_half_sq_le_two_mul_schellingEntropyFunctional hut_c.measurable
    fun x ↦ ⟨(hu_mem t ht x).1.le, (hu_mem t ht x).2⟩

end Papers.arxiv_2302_09866
