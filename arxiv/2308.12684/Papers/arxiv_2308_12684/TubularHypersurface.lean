module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Raffaelli, "Total torsion of
   three-dimensional lines of curvature", arXiv:2308.12684, https://arxiv.org/abs/2308.12684,
   DOI: https://doi.org/10.1007/s10711-023-00833-8. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_12684.DarbouxCurvatures
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential

import Mathlib.Analysis.Normed.Operator.NormedSpace
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.Translate
import TauCeti.Geometry.Manifold.VectorField.Immersion

/-!
# Normal Exponential Tube Immersion Along a Curve

This module formalizes the geometric hypersurface immersion construction from Section 5
(`\label{ProofTheorem}`, lines 329–334) of Matteo Raffaelli, *Total torsion of three-dimensional
lines of curvature* (`arXiv:2308.12684`):

Given a unit-speed curve $\gamma : \mathbb{R} \to M$ in an $m$-dimensional Riemannian manifold $M$,
a smooth unit normal field $N(\theta)$ along $\gamma$, and a smooth orthonormal frame
$(V_0, \dots, V_{m-3})$ of $\mathcal{H}(N(\theta)) = (\gamma' \oplus N(\theta))^\perp$, define
$$\sigma(t, u) = \exp_{\gamma(t)}\!\left(\sum_{j=0}^{m-3} u^j V_j(t)\right).$$

We prove:
1. **Smoothness on an open tube**: `normalExpTube` is $C^\infty$ on the open neighborhood
   `expTubeDomain` of $\mathbb{R} \times \{0\}$.
2. **Differential along the central curve**: At every $(t, 0)$,
   $d\sigma_{(t, 0)}(\delta t, \delta u) = \delta t\,\gamma'(t) + \sum_j \delta u_j V_j(t)$,
   which is injective and has image orthogonal to $N(\theta)(t)$.
3. **Open-neighborhood hypersurface immersion**: By openness of injective linear maps in finite
   dimensions, there exists an open neighborhood $W \subseteq \mathbb{R} \times \mathbb{R}^{m-2}$
   of $\mathbb{R} \times \{0\}$ on which $\sigma$ is a $C^\infty$ immersed hypersurface
   (`ImmersedHypersurfaceAlong`) with unit normal $N(\theta)$ along $\gamma$.
4. **Periodicity**: When $\gamma$ and each $V_j$ are $\ell$-periodic along $\gamma$,
   $\sigma(t + \ell, u) = \sigma(t, u)$ for all $(t, u)$.

## Main declarations

* `normalExpLift`, `normalExpTube`, `expTubeDomain`: the normal exponential map along $\gamma$ and
  its natural open domain.
* `normalExpTube_zero`, `contMDiffOn_normalExpTube`, `mfderiv_normalExpTube_apply_zero`:
  evaluation along $u = 0$, $C^\infty$ smoothness on `expTubeDomain`, and the differential at
  $(t, 0)$.
* `exists_immersedHypersurfaceAlong_normalExpTube`: construction of a genuine open-tube
  `ImmersedHypersurfaceAlong` around $\gamma$ with unit normal $N(\theta)$.
* `periodic_normalExpTube`: $\ell$-periodicity in $t$ when $\gamma$ and the frame $V$ are
  $\ell$-periodic.

## Source correspondence

* `\label{ProofTheorem}` (`arXiv:2308.12684`, Section 5, lines 329–334):
  `normalExpTube`, `normalExpTube_zero`, `contMDiffOn_normalExpTube`,
  `mfderiv_normalExpTube_apply_zero`, `exists_immersedHypersurfaceAlong_normalExpTube`,
  `periodic_normalExpTube`.

## Formalization Notes

None.
-/

public section

open Bundle CovariantDerivative Filter Function Metric Module Set TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2308_12684

section NormalExpTubeSection

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Coordinate domain `ℝ × ℝ^k` for the normal exponential tube of codimension 1. -/
abbrev TubeCoord (k : ℕ) := ℝ × EuclideanSpace ℝ (Fin k)

/-- Product model with corners on `ℝ × ℝ^k`. -/
abbrev tubeModel (k : ℕ) :=
  𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k))

/-- Dimension of the tube coordinate space `ℝ × ℝ^k`. -/
theorem finrank_tubeCoord (k : ℕ) : Module.finrank ℝ (TubeCoord k) = 1 + k := by
  simp [TubeCoord, Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace]

variable (I) in
/-- The tangent-bundle lift `(t, u) ↦ ⟨γ t, ∑ j, u j • V j t⟩ ∈ TM`. -/
def normalExpLift (γ : ℝ → M) {k : ℕ}
    (V : Fin k → ∀ t : ℝ, TangentSpace I (γ t)) (p : TubeCoord k) :
    TangentBundle I M :=
  TotalSpace.mk' E (γ p.1) (∑ j : Fin k, p.2 j • V j p.1)

variable (I M) in
/-- The normal exponential map $\sigma(t, u) = \exp_{\gamma(t)}(\sum_j u^j V_j(t))$ along `γ`. -/
def normalExpTube (γ : ℝ → M) {k : ℕ}
    (V : Fin k → ∀ t : ℝ, TangentSpace I (γ t)) (p : TubeCoord k) : M :=
  riemannianExp I M (γ p.1) (∑ j : Fin k, p.2 j • V j p.1)

variable (I M) in
/-- The open domain in $\mathbb{R} \times \mathbb{R}^k$ where $\sum_j u^j V_j(t)$ lies in the
natural domain of $\exp_{\gamma(t)}$. -/
def expTubeDomain (γ : ℝ → M) {k : ℕ}
    (V : Fin k → ∀ t : ℝ, TangentSpace I (γ t)) : Set (TubeCoord k) :=
  normalExpLift I γ V ⁻¹' {z : TangentBundle I M | z.2 ∈ expDomain I M z.proj}

theorem zero_mem_expTubeDomain (γ : ℝ → M) {k : ℕ}
    (V : Fin k → ∀ t : ℝ, TangentSpace I (γ t)) (t : ℝ) :
    (t, 0) ∈ expTubeDomain I M γ V := by
  change (∑ j : Fin k, (0 : EuclideanSpace ℝ (Fin k)) j • V j t) ∈ expDomain I M (γ t)
  simp

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem contMDiff_normalExpLift {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) {k : ℕ}
    {V : Fin k → ∀ t : ℝ, TangentSpace I (γ t)}
    (hVs : ∀ j, IsSmoothSectionAlong I γ (V j)) :
    ContMDiff (tubeModel k) I.tangent ∞ (normalExpLift I γ V) := by
  have hbase : ContMDiff (tubeModel k) I ∞ (fun p : TubeCoord k ↦ γ p.1) :=
    hγ.comp contMDiff_fst
  refine ContMDiff.sum_sectionAlong Finset.univ
    (fun j (p : TubeCoord k) ↦ p.2 j • V j p.1) hbase fun j _ ↦ ?_
  have hc : ContMDiff (tubeModel k) 𝓘(ℝ, ℝ) ∞ (fun p : TubeCoord k ↦ p.2 j) :=
    ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).contDiff.contMDiff).comp
      contMDiff_snd
  have hVj : ContMDiff (tubeModel k) I.tangent ∞
      (fun p : TubeCoord k ↦ TotalSpace.mk' E (γ p.1) (V j p.1)) :=
    (hVs j).contMDiff.comp contMDiff_fst
  exact hc.smul_totalSpace hVj

/-- Equality of `normalExpTube` values at two parameters with equal base points and matching
tangent vectors under `tangentSpaceCast`. -/
theorem normalExpTube_eq_of_tangentSpaceCast {γ : ℝ → M} {k : ℕ}
    {V : Fin k → ∀ t : ℝ, TangentSpace I (γ t)}
    {t₁ t₂ : ℝ} {u₁ u₂ : EuclideanSpace ℝ (Fin k)}
    (hpt : γ t₁ = γ t₂)
    (hvec : tangentSpaceCast I (γ t₁) (γ t₂) (∑ j : Fin k, u₁ j • V j t₁) =
      ∑ j : Fin k, u₂ j • V j t₂) :
    normalExpTube I M γ V (t₁, u₁) = normalExpTube I M γ V (t₂, u₂) := by
  have hheq : HEq (∑ j : Fin k, u₁ j • V j t₁) (∑ j : Fin k, u₂ j • V j t₂) :=
    (TauCeti.heq_tangentSpaceCast hpt _).symm.trans (heq_of_eq hvec)
  have haux : ∀ (q : M) (hq : γ t₁ = q) (w : TangentSpace I q),
      HEq (∑ j : Fin k, u₁ j • V j t₁) w →
      riemannianExp I M (γ t₁) (∑ j : Fin k, u₁ j • V j t₁) = riemannianExp I M q w := by
    intro q hq w hw
    subst hq
    cases eq_of_heq hw
    rfl
  exact haux (γ t₂) hpt (∑ j : Fin k, u₂ j • V j t₂) hheq

/-- **Periodicity of the normal exponential tube**: if `γ` and each normal frame field `V_j` are
`ℓ`-periodic along `γ`, then `σ(t + ℓ, u) = σ(t, u)` for all `(t, u)`. -/
theorem periodic_normalExpTube {γ : ℝ → M} {ℓ : ℝ}
    (hγ : Function.Periodic γ ℓ) {k : ℕ}
    {V : Fin k → ∀ t : ℝ, TangentSpace I (γ t)}
    (hVp : ∀ j, IsPeriodicAlong I γ ℓ (V j))
    (t : ℝ) (u : EuclideanSpace ℝ (Fin k)) :
    normalExpTube I M γ V (t + ℓ, u) = normalExpTube I M γ V (t, u) := by
  refine normalExpTube_eq_of_tangentSpaceCast (hγ t) ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, (hVp j).tangentSpaceCast_eq t]

section BoundarylessTube

variable [I.Boundaryless]

@[simp]
theorem normalExpTube_zero [T2Space M] (γ : ℝ → M) {k : ℕ}
    (V : Fin k → ∀ t : ℝ, TangentSpace I (γ t)) (t : ℝ) :
    normalExpTube I M γ V (t, 0) = γ t := by
  simp [normalExpTube]

theorem isOpen_expTubeDomain [T2Space M] {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) {k : ℕ}
    {V : Fin k → ∀ t : ℝ, TangentSpace I (γ t)}
    (hVs : ∀ j, IsSmoothSectionAlong I γ (V j)) :
    IsOpen (expTubeDomain I M γ V) :=
  isOpen_setOfPred_mem_expDomain.preimage (contMDiff_normalExpLift hγ hVs).continuous

theorem contMDiffOn_normalExpTube [T2Space M] {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) {k : ℕ}
    {V : Fin k → ∀ t : ℝ, TangentSpace I (γ t)}
    (hVs : ∀ j, IsSmoothSectionAlong I γ (V j)) :
    ContMDiffOn (tubeModel k) I ∞ (normalExpTube I M γ V) (expTubeDomain I M γ V) := by
  have heq : normalExpTube I M γ V =
      (fun z : TangentBundle I M ↦ riemannianExp I M z.proj z.2) ∘ normalExpLift I γ V := rfl
  rw [heq]
  exact contMDiffOn_riemannianExp_tangentBundle.comp
    (contMDiff_normalExpLift hγ hVs).contMDiffOn fun _ hp ↦ hp

/-- **Differential of the normal exponential tube along the central curve**:
$d\sigma_{(t, 0)}(\delta t, \delta u) = \delta t\,\gamma'(t) +
\sum_{j=0}^{k-1} \delta u_j V_j(t)$. -/
theorem mfderiv_normalExpTube_apply_zero [T2Space M] {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) {k : ℕ}
    {V : Fin k → ∀ t : ℝ, TangentSpace I (γ t)}
    (hVs : ∀ j, IsSmoothSectionAlong I γ (V j))
    (t : ℝ) (δ : TubeCoord k) :
    mfderiv (tubeModel k) I (normalExpTube I M γ V) (t, 0) δ =
      δ.1 • curveVelocity I γ t + ∑ j : Fin k, δ.2 j • V j t := by
  have hsmooth : ContMDiffAt (tubeModel k) I ∞ (normalExpTube I M γ V) (t, 0) :=
    (contMDiffOn_normalExpTube hγ hVs (t, 0) (zero_mem_expTubeDomain γ V t)).contMDiffAt
      ((isOpen_expTubeDomain hγ hVs).mem_nhds (zero_mem_expTubeDomain γ V t))
  have hd : MDifferentiableAt (tubeModel k) I (normalExpTube I M γ V) (t, 0) :=
    hsmooth.mdifferentiableAt (by simp)
  let L : TubeCoord k →L[ℝ] TangentSpace I (normalExpTube I M γ V (t, 0)) :=
    mfderiv (tubeModel k) I (normalExpTube I M γ V) (t, 0)
  have hcv_heq : ∀ {δ₁ δ₂ : ℝ → M}, δ₁ = δ₂ →
      HEq (curveVelocity I δ₁ 0) (curveVelocity I δ₂ 0) := by
    rintro δ₁ _ rfl
    exact HEq.rfl
  have hdir (w : TubeCoord k) :
      L w = curveVelocity I (fun s : ℝ ↦ normalExpTube I M γ V (t + s * w.1, s • w.2)) 0 := by
    let p₀ : TubeCoord k := (t, 0)
    let c : ℝ → TubeCoord k := fun s ↦ (t + s * w.1, s • w.2)
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ ↦ t + s * w.1) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight w.1) := by
      have hd1 : HasDerivAt (fun s : ℝ ↦ t + s * w.1) w.1 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w.1).const_add t
      exact hd1.hasFDerivAt.hasMFDerivAt
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin k))
        (fun s : ℝ ↦ s • w.2) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight w.2) := by
      have hd2 : HasDerivAt (fun s : ℝ ↦ s • w.2) w.2 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const w.2
      exact hd2.hasFDerivAt.hasMFDerivAt
    have hline : HasMFDerivAt 𝓘(ℝ, ℝ) (tubeModel k) c 0
        (((1 : ℝ →L[ℝ] ℝ).smulRight w.1).prod ((1 : ℝ →L[ℝ] ℝ).smulRight w.2)) :=
      h1.prodMk h2
    have h0 : c 0 = p₀ := by simp [c, p₀]
    have hcomp_mf : mfderiv 𝓘(ℝ, ℝ) I (normalExpTube I M γ V ∘ c) 0 =
        (mfderiv (tubeModel k) I (normalExpTube I M γ V) (c 0)).comp
          (mfderiv 𝓘(ℝ, ℝ) (tubeModel k) c 0) :=
      mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := tubeModel k) (I'' := I) 0
        (h0.symm ▸ hd) hline.mdifferentiableAt
    have hcv_eq : curveVelocity I (normalExpTube I M γ V ∘ c) 0 =
        mfderiv (tubeModel k) I (normalExpTube I M γ V) (c 0) w := by
      rw [curveVelocity_apply, hcomp_mf, hline.mfderiv]
      change mfderiv (tubeModel k) I (normalExpTube I M γ V) (c 0)
        ((((1 : ℝ →L[ℝ] ℝ).smulRight w.1).prod ((1 : ℝ →L[ℝ] ℝ).smulRight w.2)) 1) = _
      simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.smulRight_apply,
        one_apply_eq_self, one_smul]
    have hcast : ∀ (p : TubeCoord k), p = p₀ →
        HEq (mfderiv (tubeModel k) I (normalExpTube I M γ V) p w)
          (mfderiv (tubeModel k) I (normalExpTube I M γ V) p₀ w) := by
      rintro p rfl
      exact HEq.rfl
    exact eq_of_heq ((hcast (c 0) h0).symm.trans (heq_of_eq hcv_eq.symm))
  have ht_dir : L (1, 0) = curveVelocity I γ t := by
    have hcurve :
        (fun s : ℝ ↦ normalExpTube I M γ V (t + s * 1, s • (0 : EuclideanSpace ℝ (Fin k)))) =
        fun s : ℝ ↦ γ (t + s) := funext fun s ↦ by
      simp [normalExpTube_zero]
    have hcc : curveVelocity I (fun s : ℝ ↦ γ (t + s)) 0 = curveVelocity I γ (t + 0) := by
      simpa [Function.comp_def] using curveVelocity_comp (I := I) (γ := γ) (φ := fun s ↦ t + s)
        ((hasDerivAt_id (0 : ℝ)).const_add t) (hγ.mdifferentiable (by simp) (t + 0))
    have hheq : HEq (curveVelocity I γ (t + 0)) (curveVelocity I γ t) := by
      have haux : ∀ (r : ℝ), r = t → HEq (curveVelocity I γ r) (curveVelocity I γ t) := by
        rintro r rfl; exact HEq.rfl
      exact haux (t + 0) (add_zero t)
    exact eq_of_heq ((heq_of_eq (hdir (1, 0))).trans
      ((hcv_heq hcurve).trans ((heq_of_eq hcc).trans hheq)))
  have hu_dir (j : Fin k) : L (0, EuclideanSpace.single j 1) = V j t := by
    have hcurve : (fun s : ℝ ↦ normalExpTube I M γ V
        (t + s * 0, s • EuclideanSpace.single j (1 : ℝ))) =
        fun s : ℝ ↦ riemannianExp I M (γ t) (s • V j t) := funext fun s ↦ by
      have harg : (t + s * 0, s • EuclideanSpace.single j (1 : ℝ)) =
          (t, s • EuclideanSpace.single j (1 : ℝ)) := by simp
      rw [harg]
      dsimp only [normalExpTube]
      congr 1
      rw [Finset.sum_eq_single j]
      · simp [EuclideanSpace.single]
      · intro i _ hij
        simp [EuclideanSpace.single, hij]
      · intro hj
        exact False.elim (hj (Finset.mem_univ j))
    exact eq_of_heq ((heq_of_eq (hdir (0, EuclideanSpace.single j 1))).trans
      ((hcv_heq hcurve).trans (heq_of_eq (curveVelocity_riemannianExp_smul_zero (I := I) (M := M)
        (γ t) (V j t)))))
  have hdecomp : δ = δ.1 • ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin k))) +
      ∑ j : Fin k, δ.2 j • ((0 : ℝ), EuclideanSpace.single j 1) := by
    ext
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum, EuclideanSpace.single, Pi.single_apply]
  have h1 : L δ = δ.1 • L (1, 0) + ∑ j : Fin k, δ.2 j • L (0, EuclideanSpace.single j 1) := by
    conv_lhs => rw [hdecomp]
    rw [map_add, map_smul, map_sum]
    refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ map_smul L _ _)
  change L δ = _
  rw [h1, ht_dir]
  refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [hu_dir j]
  rfl

/-- When `(γ'(t), V_0(t), ..., V_{k-1}(t))` is orthonormal, `mfderiv` of `normalExpTube` at
`(t, 0)` is injective. -/
theorem injective_mfderiv_normalExpTube_zero [T2Space M] {γ : ℝ → M}
    (hγ : IsUnitSpeedCurve I γ) {k : ℕ}
    {V : Fin k → ∀ t : ℝ, TangentSpace I (γ t)}
    (hVs : ∀ j, IsSmoothSectionAlong I γ (V j))
    (hVo : ∀ t, Orthonormal ℝ (fun j ↦ V j t))
    (hVγ : ∀ t j, ⟪V j t, curveVelocity I γ t⟫_ℝ = 0) (t : ℝ) :
    Function.Injective (mfderiv (tubeModel k) I (normalExpTube I M γ V) (t, 0)) := by
  intro δ₁ δ₂ hEq
  rw [← sub_eq_zero]
  set δ : TubeCoord k := δ₁ - δ₂
  have hδ0 : mfderiv (tubeModel k) I (normalExpTube I M γ V) (t, 0) δ = 0 := by
    change mfderiv (tubeModel k) I (normalExpTube I M γ V) (t, 0) (δ₁ - δ₂) = 0
    rw [map_sub, hEq, sub_self]
  have hδ : δ.1 • curveVelocity I γ t + ∑ j : Fin k, δ.2 j • V j t = 0 := by
    have hmf := mfderiv_normalExpTube_apply_zero hγ.contMDiff hVs t δ
    have hzero : (0 : TangentSpace I (normalExpTube I M γ V (t, 0))) =
        tangentSpaceCast I (γ t) (normalExpTube I M γ V (t, 0)) 0 := by simp
    have hheq : HEq (δ.1 • curveVelocity I γ t + ∑ j : Fin k, δ.2 j • V j t)
        (0 : TangentSpace I (γ t)) :=
      (heq_of_eq (hmf.symm.trans hδ0)).trans
        ((heq_of_eq hzero).trans (TauCeti.heq_tangentSpaceCast (normalExpTube_zero γ V t).symm 0))
    exact eq_of_heq hheq
  have h1 : δ.1 = 0 := by
    have hi := congrArg (fun v ↦ ⟪v, curveVelocity I γ t⟫_ℝ) hδ
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hγ.norm_curveVelocity t, one_pow, mul_one, sum_inner, inner_zero_left] at hi
    have hsum0 : ∑ j : Fin k, ⟪δ.2 j • V j t, curveVelocity I γ t⟫_ℝ = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [real_inner_smul_left, hVγ t j, mul_zero]
    linarith
  change (δ : TubeCoord k) = (0 : TubeCoord k)
  ext
  · exact h1
  · rename_i j
    have hj := congrArg (fun v ↦ ⟪v, V j t⟫_ℝ) hδ
    rw [h1, zero_smul, zero_add, sum_inner, inner_zero_left] at hj
    simp only [real_inner_smul_left, orthonormal_iff_ite.mp (hVo t), mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hj
    exact hj

/-- Openness of injective continuous linear maps between finite-dimensional normed spaces. -/
private theorem eventually_injective_clm {X F₁ F₂ : Type*} [TopologicalSpace X]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
    {A : X → F₁ →L[ℝ] F₂} {x₀ : X} (hA : ContinuousAt A x₀)
    (hinj : Function.Injective (A x₀)) :
    ∀ᶠ x in 𝓝 x₀, Function.Injective (A x) := by
  obtain ⟨P, hP⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hinj
  have hcont : ContinuousAt (fun x ↦ P.comp (A x)) x₀ :=
    (ContinuousLinearMap.compL ℝ F₁ F₂ F₁ P).continuous.continuousAt.comp hA
  have h1 : P.comp (A x₀) = 1 := by
    ext v
    exact hP v
  have hopen : IsOpen {u : F₁ →L[ℝ] F₁ | IsUnit u} := Units.isOpen
  have hnhds : {u : F₁ →L[ℝ] F₁ | IsUnit u} ∈ 𝓝 (P.comp (A x₀)) := by
    rw [h1]
    exact hopen.mem_nhds isUnit_one
  filter_upwards [hcont hnhds] with x hx
  rcases hx with ⟨u, hu⟩
  intro v₁ v₂ hv
  have hcomp : (u : F₁ →L[ℝ] F₁) v₁ = (u : F₁ →L[ℝ] F₁) v₂ := by
    rw [hu]
    simp [hv]
  have hinv := congrArg (fun w ↦ ((u⁻¹ : (F₁ →L[ℝ] F₁)ˣ) : F₁ →L[ℝ] F₁) w) hcomp
  simpa [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def] using hinv

/-- **Immersed tubular hypersurface around `γ`**: given a unit-speed curve `γ`, a unit normal
field `N`, and a smooth orthonormal frame `V` of `horDistribution I γ N`, there exists an open
neighborhood `W` of `ℝ × {0}` on which `normalExpTube I M γ V` restricts to a genuine
`ImmersedHypersurfaceAlong` with unit normal `N` along `γ`. -/
theorem exists_immersedHypersurfaceAlong_normalExpTube [T2Space M] {γ : ℝ → M}
    (hγ : IsUnitSpeedCurve I γ) {N : ∀ t : ℝ, TangentSpace I (γ t)}
    (hN : IsUnitNormalAlong I γ N)
    {V : Fin (Module.finrank ℝ E - 2) → ∀ t : ℝ, TangentSpace I (γ t)}
    (hVs : ∀ j, IsSmoothSectionAlong I γ (V j))
    (hVo : ∀ t, Orthonormal ℝ (fun j ↦ V j t))
    (hVH : ∀ t j, V j t ∈ horDistribution I γ N t)
    (hm : 2 ≤ Module.finrank ℝ E) :
    ∃ (W : TopologicalSpace.Opens (TubeCoord (Module.finrank ℝ E - 2)))
      (hW0 : ∀ t : ℝ, (t, 0) ∈ W),
      ∃ σ : ImmersedHypersurfaceAlong
        (tubeModel (Module.finrank ℝ E - 2)) W I M γ,
        σ.toFun = (normalExpTube I M γ V) ∘ Subtype.val ∧
        σ.curveIn = (fun t : ℝ ↦ (⟨(t, 0), hW0 t⟩ : W)) ∧
        σ.unitNormalAlong = N := by
  let k := Module.finrank ℝ E - 2
  let σ := normalExpTube I M γ V
  let U := expTubeDomain I M γ V
  have hU_open : IsOpen U := isOpen_expTubeDomain hγ.contMDiff hVs
  have hσ_smooth : ContMDiffOn (tubeModel k) I ∞ σ U :=
    contMDiffOn_normalExpTube hγ.contMDiff hVs
  have hVγ : ∀ t j, ⟪V j t, curveVelocity I γ t⟫_ℝ = 0 := fun t j ↦ by
    rw [real_inner_comm]
    exact ((mem_horDistribution_iff).mp (hVH t j)).1
  have hloc (t : ℝ) :
      ∃ W_t : Set (TubeCoord k), IsOpen W_t ∧ (t, (0 : EuclideanSpace ℝ (Fin k))) ∈ W_t ∧
        W_t ⊆ U ∧ ∀ p ∈ W_t, Function.Injective (mfderiv (tubeModel k) I σ p) := by
    let p₀ : TubeCoord k := (t, 0)
    have hp₀ : p₀ ∈ U := zero_mem_expTubeDomain γ V t
    have hsm : ContMDiffAt (tubeModel k) I ∞ σ p₀ :=
      (hσ_smooth p₀ hp₀).contMDiffAt (hU_open.mem_nhds hp₀)
    have hA_sm := hsm.mfderiv_const (m := 0) (by simp)
    have hx₀ := FiberBundle.mem_baseSet_trivializationAt'
      (F := TubeCoord k) (E := TangentSpace (tubeModel k)) p₀
    have hy₀ := FiberBundle.mem_baseSet_trivializationAt'
      (F := E) (E := TangentSpace I) (σ p₀)
    have hinj0 : Function.Injective
        (inTangentCoordinates (tubeModel k) I _root_.id σ
          (mfderiv (tubeModel k) I σ) p₀ p₀) := by
      rw [inTangentCoordinates, _root_.id_eq, ContinuousLinearMap.inCoordinates_eq hx₀ hy₀]
      exact ((trivializationAt E (TangentSpace I) (σ p₀)).continuousLinearEquivAt ℝ
          (σ p₀) hy₀).injective.comp
        ((injective_mfderiv_normalExpTube_zero hγ hVs hVo hVγ t).comp
          ((trivializationAt (TubeCoord k) (TangentSpace (tubeModel k))
            p₀).continuousLinearEquivAt ℝ p₀ hx₀).symm.injective)
    have hev_inj := eventually_injective_clm hA_sm.continuousAt hinj0
    have hev_U : ∀ᶠ p in 𝓝 p₀, p ∈ U := hU_open.mem_nhds hp₀
    have hev_src : ∀ᶠ p in 𝓝 p₀,
        p ∈ (trivializationAt (TubeCoord k) (TangentSpace (tubeModel k)) p₀).baseSet :=
      (trivializationAt (TubeCoord k) (TangentSpace (tubeModel k))
        p₀).open_baseSet.mem_nhds hx₀
    have hev_tgt : ∀ᶠ p in 𝓝 p₀,
        σ p ∈ (trivializationAt E (TangentSpace I) (σ p₀)).baseSet :=
      hsm.continuousAt.preimage_mem_nhds
        ((trivializationAt E (TangentSpace I) (σ p₀)).open_baseSet.mem_nhds hy₀)
    obtain ⟨W_t, hW_sub, hW_open, htW⟩ := _root_.eventually_nhds_iff.mp
      (hev_inj.and (hev_U.and (hev_src.and hev_tgt)))
    refine ⟨W_t, hW_open, htW, fun p hp ↦ (hW_sub p hp).2.1, fun p hp ↦ ?_⟩
    obtain ⟨hinjp, _, hxp, hyp⟩ := hW_sub p hp
    simp only [inTangentCoordinates, _root_.id_eq] at hinjp
    have hcoord := ContinuousLinearMap.inCoordinates_eq
      (F := TubeCoord k) (E := TangentSpace (tubeModel k))
      (F' := E) (E' := TangentSpace I) (x₀ := p₀) (x := p) (y₀ := σ p₀) (y := σ p)
      (ϕ := mfderiv (tubeModel k) I σ p) hxp hyp
    rw [hcoord] at hinjp
    let eR := (trivializationAt E (TangentSpace I) (σ p₀)).continuousLinearEquivAt ℝ
      (σ p) hyp
    let eL := ((trivializationAt (TubeCoord k) (TangentSpace (tubeModel k))
      p₀).continuousLinearEquivAt ℝ p hxp).symm
    intro v₁ v₂ hv
    have hcomp : eR (mfderiv (tubeModel k) I σ p (eL (eL.symm v₁))) =
        eR (mfderiv (tubeModel k) I σ p (eL (eL.symm v₂))) := by
      simp [hv]
    exact eL.symm.injective (hinjp hcomp)
  choose Wt hWt_open htWt hWtU hWt_inj using hloc
  let W : TopologicalSpace.Opens (TubeCoord k) :=
    ⟨⋃ t : ℝ, Wt t, isOpen_iUnion hWt_open⟩
  have hW0 (t : ℝ) : (t, (0 : EuclideanSpace ℝ (Fin k))) ∈ W := mem_iUnion.mpr ⟨t, htWt t⟩
  have hWU : (W : Set (TubeCoord k)) ⊆ U := by
    rintro p hp
    obtain ⟨t, ht⟩ := mem_iUnion.mp hp
    exact hWtU t ht
  have hW_inj (p : W) : Function.Injective (mfderiv (tubeModel k) I σ p.1) := by
    obtain ⟨t, ht⟩ := mem_iUnion.mp p.2
    exact hWt_inj t p.1 ht
  have hσW_smooth : ContMDiff (tubeModel k) I ∞ (σ ∘ (Subtype.val : W → TubeCoord k)) :=
    (hσ_smooth.mono hWU).comp_contMDiff contMDiff_subtype_val fun p ↦ p.2
  have hσW_inj (x : W) :
      Function.Injective (mfderiv (tubeModel k) I (σ ∘ (Subtype.val : W → TubeCoord k)) x) := by
    have hld := isLocalDiffeomorph_subtype_val (I := tubeModel k) (n := ∞) (U := W) x
    have hsm1 : MDifferentiableAt (tubeModel k) I σ x.1 :=
      ((hσ_smooth x.1 (hWU x.2)).contMDiffAt (hU_open.mem_nhds (hWU x.2))).mdifferentiableAt
        (by simp)
    have hsm2 : MDifferentiableAt (tubeModel k) (tubeModel k) (Subtype.val : W → TubeCoord k) x :=
      hld.contMDiffAt.mdifferentiableAt (by simp)
    rw [mfderiv_comp x hsm1 hsm2]
    obtain ⟨e, he⟩ := hld.isInvertible_mfderiv (by simp)
    exact (hW_inj x).comp (he ▸ e.injective)
  have hcurveIn_smooth : ContMDiff 𝓘(ℝ, ℝ) (tubeModel k) ∞
      (fun t : ℝ ↦ (⟨(t, (0 : EuclideanSpace ℝ (Fin k))), hW0 t⟩ : W)) :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff W
      (fun t : ℝ ↦ (⟨(t, (0 : EuclideanSpace ℝ (Fin k))), hW0 t⟩ : W))).mp
      (contMDiff_id.prodMk contMDiff_const)
  have hcomp_curve : (σ ∘ (Subtype.val : W → TubeCoord k)) ∘
      (fun t : ℝ ↦ (⟨(t, (0 : EuclideanSpace ℝ (Fin k))), hW0 t⟩ : W)) = γ :=
    funext fun t ↦ normalExpTube_zero γ V t
  have hdim : Module.finrank ℝ (TubeCoord k) + 1 = Module.finrank ℝ E := by
    simp only [TubeCoord, k, Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace,
      Fintype.card_fin]
    omega
  refine ⟨W, hW0,
    { toFun := σ ∘ Subtype.val
      contMDiff_toFun := hσW_smooth
      injective_mfderiv := hσW_inj
      finrank_add_one := hdim
      curveIn := fun t : ℝ ↦ (⟨(t, (0 : EuclideanSpace ℝ (Fin k))), hW0 t⟩ : W)
      contMDiff_curveIn := hcurveIn_smooth
      comp_curveIn := hcomp_curve
      unitNormalAlong := N
      smooth_unitNormalAlong := hN.smooth
      norm_unitNormalAlong := hN.norm_eq_one
      inner_unitNormalAlong_mfderiv := fun t v ↦ ?_ },
    rfl, rfl, rfl⟩
  let x : W := ⟨(t, 0), hW0 t⟩
  have hld := isLocalDiffeomorph_subtype_val (I := tubeModel k) (n := ∞) (U := W) x
  have hsm1 : MDifferentiableAt (tubeModel k) I σ (t, 0) :=
    ((hσ_smooth (t, 0) (hWU x.2)).contMDiffAt (hU_open.mem_nhds (hWU x.2))).mdifferentiableAt
      (by simp)
  have hsm2 : MDifferentiableAt (tubeModel k) (tubeModel k) (Subtype.val : W → TubeCoord k) x :=
    hld.contMDiffAt.mdifferentiableAt (by simp)
  have hpt : (σ ∘ (Subtype.val : W → TubeCoord k)) x = γ t := normalExpTube_zero γ V t
  let δ : TubeCoord k := mfderiv (tubeModel k) (tubeModel k) (Subtype.val : W → TubeCoord k) x v
  have hval : tangentSpaceCast I ((σ ∘ (Subtype.val : W → TubeCoord k)) x) (γ t)
      (mfderiv (tubeModel k) I (σ ∘ (Subtype.val : W → TubeCoord k)) x v) =
      δ.1 • curveVelocity I γ t + ∑ j : Fin k, δ.2 j • V j t := by
    have hcomp := congrArg (fun L ↦ L v) (mfderiv_comp x hsm1 hsm2)
    have hmf := mfderiv_normalExpTube_apply_zero hγ.contMDiff hVs t δ
    have hheq : HEq (mfderiv (tubeModel k) I (σ ∘ (Subtype.val : W → TubeCoord k)) x v)
        (δ.1 • curveVelocity I γ t + ∑ j : Fin k, δ.2 j • V j t) :=
      (heq_of_eq hcomp).trans (heq_of_eq hmf)
    exact eq_of_heq ((TauCeti.heq_tangentSpaceCast hpt _).trans hheq)
  change ⟪N t, tangentSpaceCast I ((σ ∘ (Subtype.val : W → TubeCoord k)) x) (γ t)
      (mfderiv (tubeModel k) I (σ ∘ (Subtype.val : W → TubeCoord k)) x v)⟫_ℝ = 0
  rw [hval, inner_add_right, real_inner_smul_right, inner_sum,
    hN.inner_curveVelocity t, mul_zero, zero_add]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [real_inner_smul_right, ((mem_horDistribution_iff).mp (hVH t j)).2, mul_zero]

end BoundarylessTube

end NormalExpTubeSection

end Papers.arxiv_2308_12684
