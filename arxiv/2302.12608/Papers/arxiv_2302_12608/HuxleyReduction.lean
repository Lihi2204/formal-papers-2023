module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Cherniha, "Comments on the paper
   \"Solutions of Multitime Reaction-Diffusion PDE\"", arXiv:2302.12608,
   https://arxiv.org/abs/2302.12608v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_12608/README.md.
-/

public import Papers.arxiv_2302_12608.DifferentialConstraints

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2302_12608.TimeReduction

/-!
# Logarithmic, Scaling, and Symmetry Reductions of the Multitime Huxley PDE

This module formalizes the reduction and symmetry framework of Section 2 (`\label{sec-2}`,
`\label{2-1}`–`\label{2-6}`) of `arXiv:2302.12608`:

1. **Logarithmic and scaling reductions (`\label{2-1}`–`\label{2-5}`)**:
   the variable-coefficient multitime cubic-quadratic PDE
   $\sum_{i=1}^m t^i \partial_{t^i} u = \mu \partial_x^2 u - a u^3 + b u^2$ ($\mu > 0$, $a > 0$,
   $b \neq 0$) reduces on the positive orthant $t^i > 0$ via $\tau^i = \ln t^i$ to
   the constant-coefficient PDE, and via the scaling transformation
   $u_* = (a/b) u$, $x_* = (|b|/\sqrt{\mu a}) x$, $\tau_*^i = (b^2/a) \tau^i$ to the normalized
   multitime Huxley equation $\sum_{i=1}^m \partial_{\tau^i} u = \partial_x^2 u - u^3 + u^2$.
2. **FitzHugh–Nagumo specialization**: for $m = 1$, is the
   $\delta = 0$ specialization of the FitzHugh–Nagumo reaction-diffusion equation
   $\partial_\tau u = \partial_x^2 u + u(1 - u)(u - \delta)$.
3. **Discrete and continuous symmetry invariance**: any solution $u(\tau, x)$ of
   generates the family $u(\tau + \tau_0, \varepsilon x + x_0)$ ($\tau_0 \in \mathbb{R}^m$,
   $x_0 \in \mathbb{R}$, $\varepsilon^2 = 1$).

## Main declarations

* `Papers.arxiv_2302_12608.huxleyReaction`, `Papers.arxiv_2302_12608.stdHuxleyReaction`,
  `Papers.arxiv_2302_12608.fitzHughNagumoReaction`,
  `Papers.arxiv_2302_12608.fitzHughNagumoReaction_zero`: cubic-quadratic and FitzHugh–Nagumo
  nonlinearities.
* `Papers.arxiv_2302_12608.logTimeMap`, `Papers.arxiv_2302_12608.expTimeMap`,
  `Papers.arxiv_2302_12608.isMultitimeHuxleySolOn_logTimeMap_iff`: logarithmic coordinate
  reduction (`\label{2-1}` $\leftrightarrow$ `\label{2-2}`).
* `Papers.arxiv_2302_12608.huxleyScaleSol`,
  `Papers.arxiv_2302_12608.isCanonicalRDSolOn_huxleyScaleSol_iff`,
  `Papers.arxiv_2302_12608.isMultitimeHuxleySolOn_reduce_std_iff`: scaling equivalence
  (`\label{2-2}` $\leftrightarrow$ `\label{2-4}` / `\label{2-2*}`) and full
  two-way reduction from to.
* `Papers.arxiv_2302_12608.huxleySymmetryTransform`,
  `Papers.arxiv_2302_12608.IsCanonicalRDSolOn.huxleySymmetry`,
  `Papers.arxiv_2302_12608.isCanonicalRDSolOn_huxleySymmetry_iff`: spacetime translation and
  spatial reflection invariance of.

## Source correspondence

* Source file: `main.tex`
  (`\label{sec-2}`, `\label{2-1}`–`\label{2-6}`).
* `\label{2-1}`: `huxleyReaction`, `isMultitimeHuxleySolOn_logTimeMap_iff`,
  `isMultitimeHuxleySolOn_reduce_std_iff`.
* `\label{2-2}`, `\label{2-3}`: `logTimeMap`, `expTimeMap`,
  `isMultitimeHuxleySolOn_logTimeMap_iff`.
* `\label{2-4}`, `\label{2-2*}`: `stdHuxleyReaction`, `huxleyScaleSol`,
  `isCanonicalRDSolOn_huxleyScaleSol_iff`, `isMultitimeHuxleySolOn_reduce_std_iff`.
* `\label{2-6}`: `fitzHughNagumoReaction`, `fitzHughNagumoReaction_zero`.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_12608

open Set Filter Topology TauCeti

/-! ### Nonlinearities, logarithmic reduction, scaling, and symmetries (`\label{2-1}`–`\label{2-6}`)
-/

section HuxleyReductionAndSymmetry

/-- The cubic-quadratic reaction nonlinearity $-a u^3 + b u^2$ appearing in and. -/
def huxleyReaction (a b : ℝ) (z : CoordinateSpace 2) : ℝ :=
  -a * (z 0) ^ 3 + b * (z 0) ^ 2

theorem huxleyReaction_def (a b : ℝ) (z : CoordinateSpace 2) :
    huxleyReaction a b z = -a * (z 0) ^ 3 + b * (z 0) ^ 2 := (rfl)

@[simp, grind =]
theorem huxleyReaction_apply (a b : ℝ) (z : CoordinateSpace 2) :
    huxleyReaction a b z = -a * (z 0) ^ 3 + b * (z 0) ^ 2 := (rfl)

/-- The normalized Huxley reaction nonlinearity $-u^3 + u^2$ appearing in. -/
def stdHuxleyReaction : CoordinateSpace 2 → ℝ := huxleyReaction 1 1

theorem stdHuxleyReaction_def : stdHuxleyReaction = huxleyReaction 1 1 := (rfl)

@[simp, grind =]
theorem stdHuxleyReaction_apply (z : CoordinateSpace 2) :
    stdHuxleyReaction z = -(z 0) ^ 3 + (z 0) ^ 2 := by
  simp [stdHuxleyReaction_def, huxleyReaction_apply]

/-- The FitzHugh–Nagumo reaction nonlinearity $u(1 - u)(u - \delta)$ appearing in.
-/
def fitzHughNagumoReaction (δ : ℝ) (z : CoordinateSpace 2) : ℝ :=
  z 0 * (1 - z 0) * (z 0 - δ)

theorem fitzHughNagumoReaction_def (δ : ℝ) (z : CoordinateSpace 2) :
    fitzHughNagumoReaction δ z = z 0 * (1 - z 0) * (z 0 - δ) := (rfl)

@[simp, grind =]
theorem fitzHughNagumoReaction_apply (δ : ℝ) (z : CoordinateSpace 2) :
    fitzHughNagumoReaction δ z = z 0 * (1 - z 0) * (z 0 - δ) := (rfl)

/-- For $\delta = 0$, the FitzHugh–Nagumo reaction nonlinearity reduces to the
normalized Huxley reaction $-u^3 + u^2$. -/
@[simp]
theorem fitzHughNagumoReaction_zero : fitzHughNagumoReaction 0 = stdHuxleyReaction := by
  ext z
  simp only [fitzHughNagumoReaction_apply, stdHuxleyReaction_apply]
  ring

/-- Componentwise logarithmic time transformation $\tau^i = \ln t^i$. -/
def logTimeMap (m : ℕ) (t : CoordinateSpace m) : CoordinateSpace m :=
  WithLp.toLp 2 fun i ↦ Real.log (t i)

theorem logTimeMap_def (m : ℕ) (t : CoordinateSpace m) :
    logTimeMap m t = WithLp.toLp 2 fun i ↦ Real.log (t i) := (rfl)

@[simp, grind =]
theorem logTimeMap_apply (m : ℕ) (t : CoordinateSpace m) (i : Fin m) :
    logTimeMap m t i = Real.log (t i) := (rfl)

/-- Componentwise exponential inverse time transformation $t^i = e^{\tau^i}$ of `logTimeMap`. -/
def expTimeMap (m : ℕ) (τ : CoordinateSpace m) : CoordinateSpace m :=
  WithLp.toLp 2 fun i ↦ Real.exp (τ i)

theorem expTimeMap_def (m : ℕ) (τ : CoordinateSpace m) :
    expTimeMap m τ = WithLp.toLp 2 fun i ↦ Real.exp (τ i) := (rfl)

@[simp, grind =]
theorem expTimeMap_apply (m : ℕ) (τ : CoordinateSpace m) (i : Fin m) :
    expTimeMap m τ i = Real.exp (τ i) := (rfl)

@[simp, grind =]
theorem logTimeMap_expTimeMap (m : ℕ) (τ : CoordinateSpace m) :
    logTimeMap m (expTimeMap m τ) = τ := by
  ext i; simp [logTimeMap_apply, expTimeMap_apply, Real.log_exp]

@[simp, grind =]
theorem expTimeMap_logTimeMap {m : ℕ} {t : CoordinateSpace m} (ht : ∀ i : Fin m, 0 < t i) :
    expTimeMap m (logTimeMap m t) = t := by
  ext i; simp [logTimeMap_apply, expTimeMap_apply, Real.exp_log (ht i)]

/-- Global differentiability of `expTimeMap m`. -/
theorem differentiable_expTimeMap (m : ℕ) : Differentiable ℝ (expTimeMap m) := by
  intro τ
  rw [differentiableAt_piLp]
  intro i
  let projL : CoordinateSpace m →L[ℝ] ℝ := EuclideanSpace.proj i
  exact Real.differentiable_exp.differentiableAt.comp τ projL.differentiableAt

/-- Two-way logarithmic reduction (`\label{2-1}` $\leftrightarrow$ `\label{2-2}` via `\label{2-3}`):
on the positive time orthant $t^i > 0$, $u(t, x) = \tilde{u}(\ln t^1, \dots, \ln t^m, x)$ solves
$\sum_{i=1}^m t^i \partial_{t^i} u = \mu \partial_x^2 u - a u^3 + b u^2$ if and only if $\tilde{u}$
solves the constant-coefficient PDE
$\sum_{i=1}^m \partial_{\tau^i} \tilde{u} =
\mu \partial_x^2 \tilde{u} - a \tilde{u}^3 + b \tilde{u}^2$.
-/
theorem isMultitimeHuxleySolOn_logTimeMap_iff {m : ℕ} {μ a b : ℝ}
    {Ω : Set (CoordinateSpace m × ℝ)} {u : CoordinateSpace m → ℝ → ℝ} :
    IsMultitimeRDSolOn 2 (fun i t' ↦ t' i) μ (huxleyReaction a b)
        {p | (∀ i : Fin m, 0 < p.1 i) ∧ (logTimeMap m p.1, p.2) ∈ Ω}
        (fun t x ↦ u (logTimeMap m t) x) ↔
      IsCanonicalRDSolOn 2 μ (huxleyReaction a b) Ω u := by
  have hlog_eq : logTimeMap m = separableTimeMap (fun _ s ↦ Real.log s) := by
    ext t i; simp [logTimeMap_apply, separableTimeMap_apply]
  have hlog_deriv : ∀ t ∈ {t : CoordinateSpace m | ∀ i : Fin m, 0 < t i},
      ∀ i : Fin m, HasDerivAt Real.log (1 / t i) (t i) :=
    fun t ht i ↦ (Real.hasDerivAt_log (ht i).ne').congr_deriv (one_div (t i)).symm
  exact isMultitimeRDSolOn_comp_timeMap_iff
    (U := {t : CoordinateSpace m | ∀ i : Fin m, 0 < t i}) (V := Set.univ) (G := expTimeMap m)
    isOpen_univ
    (fun τ _ i ↦ Real.exp_pos (τ i))
    (fun τ _ ↦ logTimeMap_expTimeMap m τ)
    (fun t ht ↦ by
      rw [hlog_eq]
      exact differentiableAt_separableTimeMap fun i ↦ (hlog_deriv t ht i).differentiableAt)
    (fun τ _ ↦ differentiable_expTimeMap m τ)
    (fun t ht j ↦ by
      rw [hlog_eq]
      exact multitimeTransportOp_separableTimeMap_coord (h := fun _ s ↦ s)
        (Φ := fun _ s ↦ Real.log s) (fun i ↦ (ht i).ne') (hlog_deriv t ht) j)
    (fun _ _ ↦ trivial)

/-- Scaling transformation recovering $u(\tau, x)$ from the normalized solution
$u_*(\tau_*, x_*)$ via $u(\tau, x) = (b/a) u_*((b^2/a)\tau, (|b|/\sqrt{\mu a}) x)$. -/
def huxleyScaleSol {m : ℕ} (μ a b : ℝ) (uStar : CoordinateSpace m → ℝ → ℝ)
    (τ : CoordinateSpace m) (x : ℝ) : ℝ :=
  (b / a) * uStar ((b ^ 2 / a) • τ) ((|b| / Real.sqrt (μ * a)) * x)

theorem huxleyScaleSol_def {m : ℕ} (μ a b : ℝ) (uStar : CoordinateSpace m → ℝ → ℝ)
    (τ : CoordinateSpace m) (x : ℝ) :
    huxleyScaleSol μ a b uStar τ x =
      (b / a) * uStar ((b ^ 2 / a) • τ) ((|b| / Real.sqrt (μ * a)) * x) := (rfl)

private lemma hasDerivAt_const_mul_scale (γ x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ γ * y) γ x := by
  simpa using (hasDerivAt_id x).const_mul γ

private lemma deriv_comp_const_mul {g : ℝ → ℝ} {γ x : ℝ}
    (hg : DifferentiableAt ℝ g (γ * x)) :
    deriv (fun y ↦ g (γ * y)) x = γ * deriv g (γ * x) := by
  have hc : HasDerivAt (fun y ↦ g (γ * y)) (deriv g (γ * x) * γ) x :=
    hg.hasDerivAt.comp x (hasDerivAt_const_mul_scale γ x)
  rw [hc.deriv, mul_comm]

private lemma iteratedDeriv_two_comp_const_mul {g : ℝ → ℝ} {γ x : ℝ}
    (hg : ContDiffAt ℝ 2 g (γ * x)) :
    iteratedDeriv 2 (fun y ↦ g (γ * y)) x = γ ^ 2 * iteratedDeriv 2 g (γ * x) := by
  have h1 : deriv (fun y ↦ g (γ * y)) =ᶠ[𝓝 x] fun y ↦ γ * deriv g (γ * y) := by
    have hcont : ContinuousAt (fun y : ℝ ↦ γ * y) x :=
      (continuous_const.mul continuous_id).continuousAt
    filter_upwards [hcont.eventually (hg.eventually (by decide : (2 : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞)))]
      with y hy
    exact deriv_comp_const_mul (hy.differentiableAt (by decide : (2 : WithTop ℕ∞) ≠ 0))
  have hd_diff : DifferentiableAt ℝ (deriv g) (γ * x) :=
    (hg.derivWithin (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
  have hd_comp : DifferentiableAt ℝ (fun y ↦ deriv g (γ * y)) x :=
    hd_diff.comp x (differentiableAt_id.const_mul γ)
  rw [iteratedDeriv_succ, iteratedDeriv_one, h1.deriv_eq, deriv_const_mul γ hd_comp,
    deriv_comp_const_mul hd_diff, iteratedDeriv_succ, iteratedDeriv_one]
  ring

private lemma isCanonicalRDSolOn_huxleyScaleSol_of {m : ℕ} {μ a b : ℝ}
    (hμ : 0 < μ) (ha : 0 < a) {Ω : Set (CoordinateSpace m × ℝ)}
    {uStar : CoordinateSpace m → ℝ → ℝ}
    (huStar : IsCanonicalRDSolOn 2 1 stdHuxleyReaction Ω uStar) :
    IsCanonicalRDSolOn 2 μ (huxleyReaction a b)
      {p | ((b ^ 2 / a) • p.1, (|b| / Real.sqrt (μ * a)) * p.2) ∈ Ω}
      (huxleyScaleSol μ a b uStar) := by
  refine isCanonicalRDSolOn_iff.mpr fun ⟨τ, x⟩ hmem ↦ ?_
  set α : ℝ := b / a
  set β : ℝ := b ^ 2 / a
  set γ : ℝ := |b| / Real.sqrt (μ * a)
  obtain ⟨hu_diff, hu_cd, hu_pde⟩ := isCanonicalRDSolOn_iff.mp huStar (β • τ, γ * x) hmem
  have hmap : Differentiable ℝ (fun q : CoordinateSpace m × ℝ ↦ (β • q.1, γ * q.2)) :=
    (differentiable_fst.const_smul β).prodMk (differentiable_snd.const_mul γ)
  have hdiff : DifferentiableAt ℝ (Function.uncurry (huxleyScaleSol μ a b uStar)) (τ, x) := by
    change DifferentiableAt ℝ
      (fun q : CoordinateSpace m × ℝ ↦ α * Function.uncurry uStar (β • q.1, γ * q.2)) (τ, x)
    exact (hu_diff.comp (τ, x) (hmap (τ, x))).const_mul α
  have hcd : ContDiffAt ℝ 2 (huxleyScaleSol μ a b uStar τ) x := by
    change ContDiffAt ℝ 2 (fun y ↦ α * uStar (β • τ) (γ * y)) x
    exact contDiffAt_const.mul (hu_cd.comp x (contDiffAt_const.mul contDiffAt_id))
  have htime : canonicalMultitimeOp (fun τ' ↦ huxleyScaleSol μ a b uStar τ' x) τ =
      α * β * canonicalMultitimeOp (fun σ ↦ uStar σ (γ * x)) (β • τ) := by
    have hslice : HasFDerivAt (fun τ' ↦ uStar (β • τ') (γ * x))
        ((fderiv ℝ (fun σ ↦ uStar σ (γ * x)) (β • τ)).comp (β • ContinuousLinearMap.id ℝ _)) τ := by
      change HasFDerivAt ((fun σ ↦ uStar σ (γ * x)) ∘ fun τ' ↦ β • τ') _ τ
      exact (differentiableAt_fst_of_uncurry hu_diff).hasFDerivAt.comp τ
        ((hasFDerivAt_id τ).const_smul β)
    have hmul : (fun τ' ↦ huxleyScaleSol μ a b uStar τ' x) =
        fun τ' ↦ α * uStar (β • τ') (γ * x) := rfl
    rw [hmul, canonicalMultitimeOp_const_mul,
      canonicalMultitimeOp_eq_fderiv hslice.differentiableAt, hslice.fderiv,
      ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_eq_mul,
      canonicalMultitimeOp_eq_fderiv (differentiableAt_fst_of_uncurry hu_diff)]
    ring
  have hx2 : iteratedDeriv 2 (huxleyScaleSol μ a b uStar τ) x =
      α * γ ^ 2 * iteratedDeriv 2 (uStar (β • τ)) (γ * x) := by
    have hfn : (huxleyScaleSol μ a b uStar τ) = fun y ↦ α * uStar (β • τ) (γ * y) := rfl
    rw [hfn, iteratedDeriv_const_mul_field α (fun y ↦ uStar (β • τ) (γ * y)),
      iteratedDeriv_two_comp_const_mul hu_cd]
    ring
  have hγ2 : γ ^ 2 = b ^ 2 / (μ * a) := by
    dsimp only [γ]
    rw [div_pow, sq_abs, Real.sq_sqrt (mul_pos hμ ha).le]
  have hcoeff1 : μ * (α * γ ^ 2) = b ^ 3 / a ^ 2 := by
    rw [hγ2]; dsimp only [α]
    field_simp [hμ.ne', ha.ne']
  have hcoeff2 : -a * α ^ 3 = -(b ^ 3 / a ^ 2) := by
    dsimp only [α]; field_simp [ha.ne']
  have hcoeff3 : b * α ^ 2 = b ^ 3 / a ^ 2 := by
    dsimp only [α]; field_simp [ha.ne']
  have hαβ : α * β = b ^ 3 / a ^ 2 := by
    dsimp only [α, β]; ring
  refine ⟨hdiff, hcd, ?_⟩
  simp only [stdHuxleyReaction_apply, spatialJet_two_zero] at hu_pde
  rw [huxleyReaction_apply, spatialJet_two_zero, htime, hx2, hu_pde, hαβ]
  have hval : huxleyScaleSol μ a b uStar τ x = α * uStar (β • τ) (γ * x) := rfl
  rw [hval]
  calc
    b ^ 3 / a ^ 2 * (1 * iteratedDeriv 2 (uStar (β • τ)) (γ * x) +
        (-(uStar (β • τ) (γ * x)) ^ 3 + (uStar (β • τ) (γ * x)) ^ 2))
      = (b ^ 3 / a ^ 2) * iteratedDeriv 2 (uStar (β • τ)) (γ * x) +
          (-(b ^ 3 / a ^ 2)) * (uStar (β • τ) (γ * x)) ^ 3 +
          (b ^ 3 / a ^ 2) * (uStar (β • τ) (γ * x)) ^ 2 := by ring
    _ = (μ * (α * γ ^ 2)) * iteratedDeriv 2 (uStar (β • τ)) (γ * x) +
          (-a * α ^ 3) * (uStar (β • τ) (γ * x)) ^ 3 +
          (b * α ^ 2) * (uStar (β • τ) (γ * x)) ^ 2 := by
        rw [hcoeff1, hcoeff2, hcoeff3]
    _ = μ * (α * γ ^ 2 * iteratedDeriv 2 (uStar (β • τ)) (γ * x)) +
          (-a * (α * uStar (β • τ) (γ * x)) ^ 3 + b * (α * uStar (β • τ) (γ * x)) ^ 2) := by
        ring

/-- Two-way scaling equivalence (`\label{2-2}` $\leftrightarrow$ `\label{2-4}` / `\label{2-2*}`
via `\label{2-5}`): for $\mu > 0$, $a > 0$, and $b \neq 0$, `huxleyScaleSol μ a b uStar` solves
$\sum_{i=1}^m \partial_{\tau^i} u = \mu \partial_x^2 u - a u^3 + b u^2$ if and only if $u_*$ solves
the normalized multitime Huxley PDE
$\sum_{i=1}^m \partial_{\tau_*^i} u_* = \partial_{x_*}^2 u_* - u_*^3 + u_*^2$. -/
theorem isCanonicalRDSolOn_huxleyScaleSol_iff {m : ℕ} {μ a b : ℝ}
    (hμ : 0 < μ) (ha : 0 < a) (hb : b ≠ 0)
    {Ω : Set (CoordinateSpace m × ℝ)} {uStar : CoordinateSpace m → ℝ → ℝ} :
    IsCanonicalRDSolOn 2 μ (huxleyReaction a b)
        {p | ((b ^ 2 / a) • p.1, (|b| / Real.sqrt (μ * a)) * p.2) ∈ Ω}
        (huxleyScaleSol μ a b uStar) ↔
      IsCanonicalRDSolOn 2 1 stdHuxleyReaction Ω uStar := by
  refine ⟨fun hu ↦ isCanonicalRDSolOn_iff.mpr fun ⟨σ, y⟩ hmem ↦ ?_,
    isCanonicalRDSolOn_huxleyScaleSol_of hμ ha⟩
  set β : ℝ := b ^ 2 / a
  set γ : ℝ := |b| / Real.sqrt (μ * a)
  have hβ : β ≠ 0 := div_ne_zero (pow_ne_zero 2 hb) ha.ne'
  have hγ : γ ≠ 0 := div_ne_zero (abs_ne_zero.mpr hb) (Real.sqrt_ne_zero'.mpr (mul_pos hμ ha))
  set τ : CoordinateSpace m := β⁻¹ • σ
  set x : ℝ := γ⁻¹ * y
  have hβτ : β • τ = σ := smul_inv_smul₀ hβ σ
  have hγx : γ * x = y := mul_inv_cancel_left₀ hγ y
  obtain ⟨hu_diff, hu_cd, hu_pde⟩ :=
    isCanonicalRDSolOn_iff.mp hu (τ, x) (by simpa [β, γ, hβτ, hγx] using hmem)
  have hback : Differentiable ℝ (fun q : CoordinateSpace m × ℝ ↦ (β⁻¹ • q.1, γ⁻¹ * q.2)) :=
    (differentiable_fst.const_smul β⁻¹).prodMk (differentiable_snd.const_mul γ⁻¹)
  have huStar_eq : Function.uncurry uStar =
      fun q : CoordinateSpace m × ℝ ↦
        (a / b) * Function.uncurry (huxleyScaleSol μ a b uStar) (β⁻¹ • q.1, γ⁻¹ * q.2) := by
    ext ⟨σ', y'⟩
    simp only [Function.uncurry, huxleyScaleSol_def, β, γ, smul_inv_smul₀ hβ,
      mul_inv_cancel_left₀ hγ]
    field_simp [ha.ne', hb]
  have hdiff : DifferentiableAt ℝ (Function.uncurry uStar) (σ, y) := by
    rw [huStar_eq]
    exact (hu_diff.comp (σ, y) (hback (σ, y))).const_mul (a / b)
  have hcd : ContDiffAt ℝ 2 (uStar σ) y := by
    have hslice : uStar σ = fun y' ↦ (a / b) * huxleyScaleSol μ a b uStar τ (γ⁻¹ * y') := by
      ext y'; exact congrFun huStar_eq (σ, y')
    rw [hslice]
    exact contDiffAt_const.mul (hu_cd.comp y (contDiffAt_const.mul contDiffAt_id))
  have htime : canonicalMultitimeOp (fun τ' ↦ huxleyScaleSol μ a b uStar τ' x) τ =
      (b / a) * β * canonicalMultitimeOp (fun σ' ↦ uStar σ' y) σ := by
    have hslice : HasFDerivAt (fun τ' ↦ uStar (β • τ') y)
        ((fderiv ℝ (fun σ' ↦ uStar σ' y) σ).comp (β • ContinuousLinearMap.id ℝ _)) τ := by
      have heq : (fun τ' ↦ uStar (β • τ') y) = (fun σ' ↦ uStar σ' y) ∘ fun τ' ↦ β • τ' := rfl
      rw [heq, ← hβτ]
      exact (differentiableAt_fst_of_uncurry (by rwa [hβτ] :
        DifferentiableAt ℝ (Function.uncurry uStar) (β • τ, y))).hasFDerivAt.comp τ
        ((hasFDerivAt_id τ).const_smul β)
    have hfn : (fun τ' ↦ huxleyScaleSol μ a b uStar τ' x) =
        fun τ' ↦ (b / a) * uStar (β • τ') y := by
      ext τ'; simp [huxleyScaleSol_def, β, γ, hγx]
    rw [hfn, canonicalMultitimeOp_const_mul, canonicalMultitimeOp_eq_fderiv hslice.differentiableAt,
      hslice.fderiv, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_eq_mul,
      canonicalMultitimeOp_eq_fderiv (differentiableAt_fst_of_uncurry hdiff)]
    ring
  have hx2 : iteratedDeriv 2 (huxleyScaleSol μ a b uStar τ) x =
      (b / a) * γ ^ 2 * iteratedDeriv 2 (uStar σ) y := by
    have hfn : huxleyScaleSol μ a b uStar τ = fun x' ↦ (b / a) * uStar σ (γ * x') := by
      ext x'; simp [huxleyScaleSol_def, β, γ, hβτ]
    rw [hfn, iteratedDeriv_const_mul_field (b / a) (fun x' ↦ uStar σ (γ * x')),
      iteratedDeriv_two_comp_const_mul (by rwa [hγx]), hγx]
    ring
  have hγ2 : γ ^ 2 = b ^ 2 / (μ * a) := by
    dsimp only [γ]; rw [div_pow, sq_abs, Real.sq_sqrt (mul_pos hμ ha).le]
  have hval : huxleyScaleSol μ a b uStar τ x = (b / a) * uStar σ y := by
    simp [huxleyScaleSol_def, β, γ, hβτ, hγx]
  refine ⟨hdiff, hcd, ?_⟩
  simp only [stdHuxleyReaction_apply, spatialJet_two_zero]
  rw [huxleyReaction_apply, spatialJet_two_zero, htime, hx2, hval] at hu_pde
  have hnonzero : b ^ 3 / a ^ 2 ≠ 0 := div_ne_zero (pow_ne_zero 3 hb) (pow_ne_zero 2 ha.ne')
  apply mul_left_cancel₀ hnonzero
  have h1 : b ^ 3 / a ^ 2 * canonicalMultitimeOp (fun σ' ↦ uStar σ' y) σ =
      b / a * β * canonicalMultitimeOp (fun σ' ↦ uStar σ' y) σ := by dsimp only [β]; ring
  have h2 : b ^ 3 / a ^ 2 *
      (1 * iteratedDeriv 2 (uStar σ) y + (-(uStar σ y) ^ 3 + (uStar σ y) ^ 2)) =
      μ * (b / a * γ ^ 2 * iteratedDeriv 2 (uStar σ) y) +
        (-a * (b / a * uStar σ y) ^ 3 + b * (b / a * uStar σ y) ^ 2) := by
    rw [hγ2]; field_simp [hμ.ne', ha.ne']
  rw [h1, hu_pde, h2]

/-- Full two-way reduction (`\label{2-1}` $\leftrightarrow$ `\label{2-2*}` via `\label{2-3}`
and `\label{2-5}`): for $\mu > 0$, $a > 0$, and $b \neq 0$, the variable-coefficient multitime
cubic-quadratic PDE on the positive orthant $t^i > 0$ reduces without loss of
generality to the normalized multitime Huxley PDE. -/
theorem isMultitimeHuxleySolOn_reduce_std_iff {m : ℕ} {μ a b : ℝ}
    (hμ : 0 < μ) (ha : 0 < a) (hb : b ≠ 0)
    {Ω : Set (CoordinateSpace m × ℝ)} {uStar : CoordinateSpace m → ℝ → ℝ} :
    IsMultitimeRDSolOn 2 (fun i t' ↦ t' i) μ (huxleyReaction a b)
        {p | (∀ i : Fin m, 0 < p.1 i) ∧
          ((b ^ 2 / a) • logTimeMap m p.1, (|b| / Real.sqrt (μ * a)) * p.2) ∈ Ω}
        (fun t x ↦ huxleyScaleSol μ a b uStar (logTimeMap m t) x) ↔
      IsCanonicalRDSolOn 2 1 stdHuxleyReaction Ω uStar :=
  isMultitimeHuxleySolOn_logTimeMap_iff.trans
    (isCanonicalRDSolOn_huxleyScaleSol_iff hμ ha hb)

/-- Spacetime translation and spatial reflection transform
$\tilde{u}(\tau, x) = u(\tau + \tau_0, \varepsilon x + x_0)$ ($\varepsilon^2 = 1$). -/
def huxleySymmetryTransform {m : ℕ} (τ₀ : CoordinateSpace m) (ε x₀ : ℝ)
    (u : CoordinateSpace m → ℝ → ℝ) (τ : CoordinateSpace m) (x : ℝ) : ℝ :=
  u (τ + τ₀) (ε * x + x₀)

theorem huxleySymmetryTransform_def {m : ℕ} (τ₀ : CoordinateSpace m) (ε x₀ : ℝ)
    (u : CoordinateSpace m → ℝ → ℝ) (τ : CoordinateSpace m) (x : ℝ) :
    huxleySymmetryTransform τ₀ ε x₀ u τ x = u (τ + τ₀) (ε * x + x₀) := (rfl)

/-- Forward symmetry invariance of: if $u(\tau, x)$ solves the normalized
multitime Huxley PDE, then so does $u(\tau + \tau_0, \varepsilon x + x_0)$ for every
$\tau_0 \in \mathbb{R}^m$, $x_0 \in \mathbb{R}$, and $\varepsilon \in \{-1, 1\}$
($\varepsilon^2 = 1$). -/
theorem IsCanonicalRDSolOn.huxleySymmetry {m : ℕ} {Ω : Set (CoordinateSpace m × ℝ)}
    {u : CoordinateSpace m → ℝ → ℝ} (hu : IsCanonicalRDSolOn 2 1 stdHuxleyReaction Ω u)
    (τ₀ : CoordinateSpace m) {ε : ℝ} (hε : ε ^ 2 = 1) (x₀ : ℝ) :
    IsCanonicalRDSolOn 2 1 stdHuxleyReaction {p | (p.1 + τ₀, ε * p.2 + x₀) ∈ Ω}
      (huxleySymmetryTransform τ₀ ε x₀ u) := by
  refine isCanonicalRDSolOn_iff.mpr fun ⟨τ, x⟩ hmem ↦ ?_
  obtain ⟨hu_diff, hu_cd, hu_pde⟩ := isCanonicalRDSolOn_iff.mp hu (τ + τ₀, ε * x + x₀) hmem
  have hmap : Differentiable ℝ (fun q : CoordinateSpace m × ℝ ↦ (q.1 + τ₀, ε * q.2 + x₀)) :=
    (differentiable_fst.add (differentiable_const τ₀)).prodMk
      ((differentiable_snd.const_mul ε).add (differentiable_const x₀))
  have hdiff : DifferentiableAt ℝ
      (Function.uncurry (huxleySymmetryTransform τ₀ ε x₀ u)) (τ, x) := by
    change DifferentiableAt ℝ
      (Function.uncurry u ∘ fun q : CoordinateSpace m × ℝ ↦ (q.1 + τ₀, ε * q.2 + x₀)) (τ, x)
    exact hu_diff.comp (τ, x) (hmap (τ, x))
  have hcd : ContDiffAt ℝ 2 (huxleySymmetryTransform τ₀ ε x₀ u τ) x :=
    hu_cd.comp x ((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const)
  have htime : canonicalMultitimeOp (fun τ' ↦ huxleySymmetryTransform τ₀ ε x₀ u τ' x) τ =
      canonicalMultitimeOp (fun σ ↦ u σ (ε * x + x₀)) (τ + τ₀) := by
    have hslice : HasFDerivAt (fun τ' ↦ u (τ' + τ₀) (ε * x + x₀))
        ((fderiv ℝ (fun σ ↦ u σ (ε * x + x₀)) (τ + τ₀)).comp (ContinuousLinearMap.id ℝ _)) τ := by
      change HasFDerivAt ((fun σ ↦ u σ (ε * x + x₀)) ∘ fun τ' ↦ τ' + τ₀) _ τ
      exact (differentiableAt_fst_of_uncurry hu_diff).hasFDerivAt.comp τ
        ((hasFDerivAt_id τ).add_const τ₀)
    have hfn : (fun τ' ↦ huxleySymmetryTransform τ₀ ε x₀ u τ' x) =
        fun τ' ↦ u (τ' + τ₀) (ε * x + x₀) := rfl
    rw [hfn, canonicalMultitimeOp_eq_fderiv hslice.differentiableAt, hslice.fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      canonicalMultitimeOp_eq_fderiv (differentiableAt_fst_of_uncurry hu_diff)]
  have hx2 : iteratedDeriv 2 (huxleySymmetryTransform τ₀ ε x₀ u τ) x =
      iteratedDeriv 2 (u (τ + τ₀)) (ε * x + x₀) := by
    have hshift : ContDiffAt ℝ 2 (fun y ↦ u (τ + τ₀) (y + x₀)) (ε * x) :=
      hu_cd.comp (ε * x) (contDiffAt_id.add contDiffAt_const)
    have hfn : huxleySymmetryTransform τ₀ ε x₀ u τ =
        fun y ↦ (fun z ↦ u (τ + τ₀) (z + x₀)) (ε * y) := rfl
    rw [hfn, iteratedDeriv_two_comp_const_mul hshift, iteratedDeriv_comp_add_const, hε, one_mul]
  refine ⟨hdiff, hcd, ?_⟩
  simp only [stdHuxleyReaction_apply, spatialJet_two_zero] at hu_pde ⊢
  rw [htime, hx2, hu_pde]
  rfl

/-- Two-way spacetime translation and spatial reflection invariance ($\varepsilon^2 = 1$) of the
normalized multitime Huxley PDE. -/
theorem isCanonicalRDSolOn_huxleySymmetry_iff {m : ℕ} {Ω : Set (CoordinateSpace m × ℝ)}
    {u : CoordinateSpace m → ℝ → ℝ} (τ₀ : CoordinateSpace m) {ε : ℝ} (hε : ε ^ 2 = 1) (x₀ : ℝ) :
    IsCanonicalRDSolOn 2 1 stdHuxleyReaction {p | (p.1 + τ₀, ε * p.2 + x₀) ∈ Ω}
        (huxleySymmetryTransform τ₀ ε x₀ u) ↔
      IsCanonicalRDSolOn 2 1 stdHuxleyReaction Ω u := by
  refine ⟨fun hu ↦ ?_, fun hu ↦ hu.huxleySymmetry τ₀ hε x₀⟩
  have hback := hu.huxleySymmetry (-τ₀) hε (-ε * x₀)
  have hinv : huxleySymmetryTransform (-τ₀) ε (-ε * x₀)
      (huxleySymmetryTransform τ₀ ε x₀ u) = u := by
    ext σ y
    have hy : ε * (ε * y + -(ε * x₀)) + x₀ = y := by
      calc
        ε * (ε * y + -(ε * x₀)) + x₀ = ε ^ 2 * y - ε ^ 2 * x₀ + x₀ := by ring
        _ = y := by rw [hε]; ring
    simp only [huxleySymmetryTransform_def, neg_mul, neg_add_cancel_right, hy]
  have hdom : Ω ⊆ {p : CoordinateSpace m × ℝ |
      ((p.1 + -τ₀) + τ₀, ε * (ε * p.2 + -ε * x₀) + x₀) ∈ Ω} := by
    rintro ⟨σ, y⟩ hmem
    have hy : ε * (ε * y + -(ε * x₀)) + x₀ = y := by
      calc
        ε * (ε * y + -(ε * x₀)) + x₀ = ε ^ 2 * y - ε ^ 2 * x₀ + x₀ := by ring
        _ = y := by rw [hε]; ring
    simp only [mem_ofPred_eq, neg_mul, neg_add_cancel_right, hy]
    exact hmem
  rw [hinv] at hback
  exact hback.mono hdom

end HuxleyReductionAndSymmetry

end Papers.arxiv_2302_12608
