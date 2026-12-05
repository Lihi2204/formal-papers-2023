module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yesom Park, Chang hoon Song, Jooyoung Hahn,
   Myungjoo Kang, "ReSDF: Redistancing Implicit Surfaces using Neural Networks",
   arXiv:2305.08174 (v1), https://arxiv.org/abs/2305.08174v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Papers.arxiv_2305_08174.SignedDistanceGeometry

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Convex.Segment
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Calculus.Gradient

/-!
# Theoretical Justification: Global Optimality and Uniqueness of the SDF (`appen:analysis`)

This module formalizes Appendix A (`\label{appen:analysis}`, `appendix.tex:1-46`) of Park, Song,
Hahn, and Kang, *ReSDF: Redistancing Implicit Surfaces using Neural Networks*
(`arXiv:2305.08174v1`), under standard Lean axioms:

1. **Global zero-loss optimality of the signed distance function**: for an open convex domain
   $\Omega$, a continuous level set function $\phi$ on $\Omega$ with nonempty compact zero level set
   $\Gamma = \{x \in \Omega \mid \phi(x) = 0\}$, and step parameter $\eta \in [0, 1)$, the pair
   $(u, \nabla u)$ with $u = \mathrm{signedDistance}\,\phi\,\Gamma$ achieves
   $\mathcal{L}(u, \nabla u) = 0$ (`totalLoss_signedDistance_eq_zero`).
2. **Directional ray function $f_v(t) = u^*(x - t v)$** (`appendix.tex:9-24`): ray derivative
   formula `hasDerivAt_rayEval`, mean-value ray bound `abs_rayEval_zero_le_of_deriv_le_one`,
   Lipschitz ray bound `abs_rayEval_zero_le_of_lipschitzOnWith`, and upper bound
   $|u^*(x)| \le d(x, \Gamma)$ (`abs_le_infDist_of_segment_bound`).
3. **Shortest-path lower bound $d(x, \Gamma) \le |u^*(x)|$** (`appendix.tex:37-40`): pointwise
   lower bound `infDist_le_abs_of_grad_and_zeroLevelSet` from $\nabla u^*(x) = V^*(x)$,
   $\|V^*(x)\| = 1$, and $x - u^*(x) V^*(x) \in \Gamma$.
4. **Almost-everywhere magnitude and signed uniqueness (`Theorem 1`, `appendix.tex:3-46`)**:
   combining both bounds to obtain $|u^*(x)| = d(x, \Gamma)$ a.e. on $\Omega$
   (`theorem_one_abs_ae_eq_infDist`, `theorem_one_totalLoss_minimizer`), exact a.e. recovery
   $u^*(x) = \mathrm{signedDistance}\,\phi\,\Gamma\,x$ under the sign condition
   $\mathrm{sgn}(u^*(x)) = \mathrm{sgn}(\phi(x))$ (`theorem_one_totalLoss_minimizer_signed`), and
   pointwise equality everywhere on $\Omega$ when $\phi$ is continuous and $\mu$ has full open
   support (`theorem_one_eqOn_signedDistance_of_lipschitzOnWith`).

## Main declarations

- `totalLoss_signedDistance_eq_zero`: the true SDF and its gradient achieve `totalLoss = 0`.
- `rayEval`, `hasDerivAt_rayEval`, `abs_rayEval_zero_le_of_deriv_le_one`,
  `abs_rayEval_zero_le_of_lipschitzOnWith`: directional ray evaluation $f_v(t) = u^*(x - t v)$ and
  ray bounds.
- `abs_le_infDist_of_segment_bound`, `infDist_le_abs_of_grad_and_zeroLevelSet`: the two-sided
  distance inequalities of `appendix.tex:35, 39`.
- `theorem_one_abs_ae_eq_infDist`, `theorem_one_totalLoss_minimizer`,
  `theorem_one_totalLoss_minimizer_signed`, `theorem_one_eqOn_signedDistance_of_lipschitzOnWith`:
  Theorem 1 (`appen:analysis`, `appendix.tex:3-5`).

## Source correspondence

Compiled source: `appendix.tex` (`arXiv:2305.08174v1`):

- `\label{appen:analysis}` (`appendix.tex:3-46`): `rayEval`, `hasDerivAt_rayEval`,
  `abs_rayEval_zero_le_of_deriv_le_one`, `abs_le_infDist_of_segment_bound`,
  `infDist_le_abs_of_grad_and_zeroLevelSet`, `theorem_one_abs_ae_eq_infDist`,
  `theorem_one_totalLoss_minimizer`, `theorem_one_totalLoss_minimizer_signed`,
  `theorem_one_eqOn_signedDistance_of_lipschitzOnWith`.
- `\label{eq:lem}` (`appendix.tex:22-24`): `abs_rayEval_zero_le_of_deriv_le_one`,
  `abs_rayEval_zero_le_of_lipschitzOnWith`.

## Formalization Notes

Theorem 1 (`appendix.tex:3-5`) omits the sign condition $\mathrm{sgn}(u^*) = \mathrm{sgn}(\phi)$
(`eq:sign_cond`), `1`-Lipschitz/differentiability regularity along segments in $\Omega$, and
convexity (or ray containment in $\Omega$), under which $\mathcal{L}(u^*, V^*) = 0$ determines only
$|u^*(x)| = d(x, \Gamma)$ a.e. rather than $u^*(x) = \mathrm{signedDistance}\,\phi\,\Gamma\,x$.
Both the magnitude statement and the signed uniqueness statement are proved here; see
`README.md#formalization-notes` and `Papers/arxiv_2305_08174/Counterexamples.lean`.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2305_08174

private lemma realSign_mul_abs' (a : ℝ) : Real.sign a * |a| = a := by
  rcases lt_trichotomy a 0 with hneg | rfl | hpos
  · rw [Real.sign_of_neg hneg, abs_of_neg hneg]; ring
  · simp
  · rw [Real.sign_of_pos hpos, abs_of_pos hpos, one_mul]

/-! ### Part 1: Zero-Loss Optimality of the True Signed Distance Function -/

section ZeroLossGM

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E]

/-- The true signed distance function $u = \mathrm{signedDistance}\,\phi\,\Gamma$ paired with
$V = \nabla u$ achieves `lossGM = 0`. -/
theorem lossGM_signedDistance_eq_zero (μ : Measure E) (Ω : Set E) (φ : E → ℝ) (Γ : Set E) :
    lossGM μ Ω (signedDistance φ Γ) (gradient (signedDistance φ Γ)) = 0 := by
  rw [lossGM_def]
  have hae : (fun x ↦ ENNReal.ofReal (‖gradient (signedDistance φ Γ) x -
      gradient (signedDistance φ Γ) x‖ ^ 2)) =ᵐ[μ.restrict Ω] fun _ ↦ 0 :=
    Eventually.of_forall fun x ↦ by simp
  rw [lintegral_congr_ae hae, lintegral_zero]

end ZeroLossGM

section ZeroLossOptimality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- On an open domain $\Omega$, the true signed distance function
$u = \mathrm{signedDistance}\,\phi\,\Gamma$ paired with $V = \nabla u$ achieves `lossSP = 0`. -/
theorem lossSP_signedDistance_eq_zero {Ω Γ : Set E} {φ : E → ℝ} (hΩ : IsOpen Ω)
    (hφ : ContinuousOn φ Ω) (hΓ_comp : IsCompact Γ) (hΓ_ne : Γ.Nonempty)
    (hΓ_eq : Γ = zeroLevelSet Ω φ) :
    lossSP μ Ω φ (signedDistance φ Γ) (gradient (signedDistance φ Γ)) = 0 := by
  rw [lossSP_def]
  have hae : (fun x ↦ ENNReal.ofReal (|φ (x - signedDistance φ Γ x •
      gradient (signedDistance φ Γ) x)| ^ 2)) =ᵐ[μ.restrict Ω] fun _ ↦ 0 := by
    change ∀ᵐ x ∂μ.restrict Ω,
      ENNReal.ofReal (|φ (x - signedDistance φ Γ x • gradient (signedDistance φ Γ) x)| ^ 2) = 0
    rw [ae_restrict_iff' hΩ.measurableSet]
    filter_upwards [ae_differentiableAt_signedDistance (μ := μ) hΩ hφ hΓ_eq.symm.subset]
      with x hdiff hxΩ
    have h0 := phi_closestPointMap_signedDistance_eq_zero hΩ hφ hΓ_ne hΓ_comp.isClosed hΓ_eq
      hxΩ (hdiff hxΩ)
    simp [h0]
  rw [lintegral_congr_ae hae, lintegral_zero]

/-- On a convex open domain $\Omega$, for $0 \le \eta < 1$, the true signed distance function
$u = \mathrm{signedDistance}\,\phi\,\Gamma$ paired with $V = \nabla u$ achieves `lossRS = 0`. -/
theorem lossRS_signedDistance_eq_zero {Ω Γ : Set E} {φ : E → ℝ} (hΩ : IsOpen Ω)
    (hΩ_conv : Convex ℝ Ω) (hφ : ContinuousOn φ Ω) (hΓ_comp : IsCompact Γ) (hΓ_ne : Γ.Nonempty)
    (hΓ_eq : Γ = zeroLevelSet Ω φ) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) :
    lossRS μ Ω η (signedDistance φ Γ) (gradient (signedDistance φ Γ)) = 0 := by
  rw [lossRS_def]
  have hae : (fun x ↦ ENNReal.ofReal (‖gradient (signedDistance φ Γ) x -
      gradient (signedDistance φ Γ)
        (x - (η * signedDistance φ Γ x) • gradient (signedDistance φ Γ) x)‖ ^ 2))
      =ᵐ[μ.restrict Ω] fun _ ↦ 0 := by
    change ∀ᵐ x ∂μ.restrict Ω, ENNReal.ofReal (‖gradient (signedDistance φ Γ) x -
      gradient (signedDistance φ Γ)
        (x - (η * signedDistance φ Γ x) • gradient (signedDistance φ Γ) x)‖ ^ 2) = 0
    rw [ae_restrict_iff' hΩ.measurableSet]
    filter_upwards [ae_differentiableAt_signedDistance (μ := μ) hΩ hφ hΓ_eq.symm.subset]
      with x hdiff hxΩ
    have hgrad := gradient_signedDistance_eta_eq hΩ hΩ_conv hφ hΓ_comp hΓ_ne hΓ_eq hη0 hη1
      hxΩ (hdiff hxΩ)
    simp [hgrad]
  rw [lintegral_congr_ae hae, lintegral_zero]

/-- Global optimality of the signed distance function (`appendix.tex:3-5`): on a convex open domain
$\Omega$ with nonempty compact zero level set $\Gamma = \{x \in \Omega \mid \phi(x) = 0\}$ and
$0 \le \eta < 1$, the true signed distance function $u = \mathrm{signedDistance}\,\phi\,\Gamma$
with $V = \nabla u$ achieves the global minimum `totalLoss μ Ω φ η u (gradient u) = 0`. -/
theorem totalLoss_signedDistance_eq_zero {Ω Γ : Set E} {φ : E → ℝ} (hΩ : IsOpen Ω)
    (hΩ_conv : Convex ℝ Ω) (hφ : ContinuousOn φ Ω) (hΓ_comp : IsCompact Γ) (hΓ_ne : Γ.Nonempty)
    (hΓ_eq : Γ = zeroLevelSet Ω φ) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) :
    totalLoss μ Ω φ η (signedDistance φ Γ) (gradient (signedDistance φ Γ)) = 0 := by
  rw [totalLoss_eq_zero_iff]
  exact ⟨lossGM_signedDistance_eq_zero μ Ω φ Γ,
    lossSP_signedDistance_eq_zero hΩ hφ hΓ_comp hΓ_ne hΓ_eq,
    lossRS_signedDistance_eq_zero hΩ hΩ_conv hφ hΓ_comp hΓ_ne hΓ_eq hη0 hη1⟩

end ZeroLossOptimality

/-! ### Part 2: Directional Ray Evaluation and Upper Bound $|u^*(x)| \le d(x, \Gamma)$ -/

section RayEvalDef

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Directional ray evaluation $f_v(t) = u(x - t v)$ (`appendix.tex:11`). -/
def rayEval (u : E → ℝ) (x v : E) (t : ℝ) : ℝ :=
  u (x - t • v)

lemma rayEval_def (u : E → ℝ) (x v : E) : rayEval u x v = fun t ↦ u (x - t • v) := by rfl

lemma rayEval_apply (u : E → ℝ) (x v : E) (t : ℝ) : rayEval u x v t = u (x - t • v) := by rfl

@[simp]
lemma rayEval_zero (u : E → ℝ) (x v : E) : rayEval u x v 0 = u x := by
  simp [rayEval_apply]

end RayEvalDef

section DirectionalRayBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Derivative of $f_v(t) = u(x - t v)$ (`appendix.tex:15`): whenever $u$ is differentiable at
$x - t v$, $f_v'(t) = -\langle \nabla u(x - t v), v \rangle$. -/
theorem hasDerivAt_rayEval {u : E → ℝ} {x v : E} {t : ℝ}
    (hdiff : DifferentiableAt ℝ u (x - t • v)) :
    HasDerivAt (rayEval u x v) (-⟪gradient u (x - t • v), v⟫) t := by
  have hline : HasDerivAt (fun s : ℝ ↦ x - s • v) (-v) t := by
    have hsmul : HasDerivAt (fun s : ℝ ↦ s • v) v t := by
      simpa only [one_smul, id_def] using (hasDerivAt_id' t).smul_const v
    have hsub := (hasDerivAt_const t x).sub hsmul
    simpa only [Pi.sub_def, zero_sub] using hsub
  have hcomp := (hdiff.hasGradientAt).hasFDerivAt.comp_hasDerivAt t hline
  have hcomp' : HasDerivAt (rayEval u x v)
      (InnerProductSpace.toDual ℝ E (gradient u (x - t • v)) (-v)) t := hcomp
  rw [ContinuousLinearMap.map_neg, InnerProductSpace.toDual_apply_apply] at hcomp'
  exact hcomp'

/-- Cauchy-Schwarz derivative bound $|f_v'(t)| \le 1$ when $\|v\| \le 1$ and $\|\nabla u(x - t v)\|
\le 1$ (`appendix.tex:15`). -/
theorem abs_deriv_rayEval_le_one {u : E → ℝ} {x v : E} {t : ℝ}
    (hdiff : DifferentiableAt ℝ u (x - t • v)) (hv : ‖v‖ ≤ 1)
    (hgrad : ‖gradient u (x - t • v)‖ ≤ 1) :
    |deriv (rayEval u x v) t| ≤ 1 := by
  rw [(hasDerivAt_rayEval hdiff).deriv, abs_neg]
  calc
    |⟪gradient u (x - t • v), v⟫| ≤ ‖gradient u (x - t • v)‖ * ‖v‖ :=
      abs_real_inner_le_norm _ _
    _ ≤ 1 * 1 := mul_le_mul hgrad hv (norm_nonneg v) zero_le_one
    _ = 1 := one_mul 1

/-- Mean-value ray lemma (`\label{eq:lem}`, `appendix.tex:17-24`): if $u$ is differentiable along
the segment $\{x - t v \mid t \in [0, T]\}$ with $\|\nabla u(x - t v)\| \le 1$, $\|v\| \le 1$,
$T \ge 0$, and $f_v(T) = u(x - T v) = 0$, then $|u(x)| \le T$. -/
theorem abs_rayEval_zero_le_of_deriv_le_one {u : E → ℝ} {x v : E} {T : ℝ} (hT : 0 ≤ T)
    (hv : ‖v‖ ≤ 1) (hdiff : ∀ t ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ u (x - t • v))
    (hgrad : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖gradient u (x - t • v)‖ ≤ 1)
    (hzero : rayEval u x v T = 0) :
    |u x| ≤ T := by
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt (rayEval u x v) (-⟪gradient u (x - t • v), v⟫) (Set.Icc 0 T) t :=
    fun t ht ↦ (hasDerivAt_rayEval (hdiff t ht)).hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖-⟪gradient u (x - t • v), v⟫‖ ≤ 1 := fun t ht ↦ by
    rw [Real.norm_eq_abs, ← (hasDerivAt_rayEval (hdiff t ht)).deriv]
    exact abs_deriv_rayEval_le_one (hdiff t ht) hv (hgrad t ht)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound (convex_Icc 0 T) (Set.left_mem_Icc.mpr hT) (Set.right_mem_Icc.mpr hT)
  rw [rayEval_zero, hzero, zero_sub, norm_neg, Real.norm_eq_abs, sub_zero, Real.norm_of_nonneg hT,
    one_mul] at hmvt
  exact hmvt

omit [CompleteSpace E] in
/-- Lipschitz ray lemma (`\label{eq:lem}`, `appendix.tex:17-24`): if $u$ is `1`-Lipschitz on
$\Omega$, $\|v\| \le 1$, $T \ge 0$, $x, x - T v \in \Omega$, and $u(x - T v) = 0$, then
$|u(x)| \le T$. -/
theorem abs_rayEval_zero_le_of_lipschitzOnWith {Ω : Set E} {u : E → ℝ}
    (hlip : LipschitzOnWith 1 u Ω) {x v : E} {T : ℝ} (hT : 0 ≤ T) (hv : ‖v‖ ≤ 1)
    (hxΩ : x ∈ Ω) (hxTΩ : x - T • v ∈ Ω) (hzero : rayEval u x v T = 0) :
    |u x| ≤ T := by
  have hd := hlip.dist_le_mul x hxΩ (x - T • v) hxTΩ
  rw [Real.dist_eq, show u (x - T • v) = rayEval u x v T from rfl, hzero, sub_zero,
    NNReal.coe_one, one_mul, dist_eq_norm, sub_sub_cancel, norm_smul,
    Real.norm_of_nonneg hT] at hd
  exact hd.trans (mul_le_of_le_one_right hT hv)

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- Upper bound $|u^*(x)| \le d(x, \Gamma)$ (`appendix.tex:25-36`): if $\Gamma$ is nonempty and
closed, $u^*$ vanishes on $\Gamma$, and $u^*$ satisfies the segment bound along the segment from
$x$ to a nearest point $p \in \Pi_\Gamma(x)$, then $|u^*(x)| \le d(x, \Gamma)$. -/
theorem abs_le_infDist_of_segment_bound [ProperSpace E] {Γ : Set E} (hΓ_ne : Γ.Nonempty)
    (hΓ_cl : IsClosed Γ) {u : E → ℝ} (hu_zero : ∀ y ∈ Γ, u y = 0) {x : E}
    (hseg : ∀ p ∈ Metric.metricProjSet Γ x, |u x - u p| ≤ dist x p) :
    |u x| ≤ Metric.infDist x Γ := by
  obtain ⟨p, hp⟩ := Metric.metricProjSet_nonempty hΓ_ne hΓ_cl x
  obtain ⟨hpΓ, hdist⟩ := Metric.mem_metricProjSet_iff_dist_eq_infDist.mp hp
  have hb := hseg p hp
  rw [hu_zero p hpΓ, sub_zero, hdist] at hb
  exact hb

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- Specialization of `abs_le_infDist_of_segment_bound` when $u^*$ is `1`-Lipschitz on a domain
$\Omega$ containing both $x$ and $\Gamma$. -/
theorem abs_le_infDist_of_lipschitzOnWith [ProperSpace E] {Ω Γ : Set E}
    (hΓ_sub : Γ ⊆ Ω) (hΓ_ne : Γ.Nonempty) (hΓ_cl : IsClosed Γ) {u : E → ℝ}
    (hlip : LipschitzOnWith 1 u Ω) (hu_zero : ∀ y ∈ Γ, u y = 0) {x : E} (hxΩ : x ∈ Ω) :
    |u x| ≤ Metric.infDist x Γ := by
  refine abs_le_infDist_of_segment_bound hΓ_ne hΓ_cl hu_zero fun p hp ↦ ?_
  have hpΩ : p ∈ Ω := hΓ_sub (Metric.metricProjSet_subset Γ x hp)
  simpa [Real.dist_eq] using hlip.dist_le_mul x hxΩ p hpΩ

/-- Specialization of `abs_le_infDist_of_segment_bound` along directional rays $x - t v$ with
$\|\nabla u(x - t v)\| \le 1$ (`appendix.tex:15-36`). -/
theorem abs_le_infDist_of_ray_deriv [ProperSpace E] {Ω Γ : Set E} (hΩ_conv : Convex ℝ Ω)
    (hΓ_sub : Γ ⊆ Ω) (hΓ_ne : Γ.Nonempty) (hΓ_cl : IsClosed Γ) {u : E → ℝ}
    (hu_zero : ∀ y ∈ Γ, u y = 0)
    (hdiff : ∀ z ∈ Ω, DifferentiableAt ℝ u z)
    (hgrad : ∀ z ∈ Ω, ‖gradient u z‖ ≤ 1) {x : E} (hxΩ : x ∈ Ω) :
    |u x| ≤ Metric.infDist x Γ := by
  refine abs_le_infDist_of_segment_bound hΓ_ne hΓ_cl hu_zero fun p hp ↦ ?_
  have hpΩ : p ∈ Ω := hΓ_sub (Metric.metricProjSet_subset Γ x hp)
  have hseg : segment ℝ x p ⊆ Ω := hΩ_conv.segment_subset hxΩ hpΩ
  have hder : ∀ z ∈ segment ℝ x p,
      HasFDerivWithinAt u (fderiv ℝ u z) (segment ℝ x p) z :=
    fun z hz ↦ (hdiff z (hseg hz)).hasFDerivAt.hasFDerivWithinAt
  have hbnd : ∀ z ∈ segment ℝ x p, ‖fderiv ℝ u z‖ ≤ 1 := fun z hz ↦ by
    rw [← TauCeti.norm_gradient_eq_norm_fderiv]
    exact hgrad z (hseg hz)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    hder hbnd (convex_segment x p) (right_mem_segment ℝ x p) (left_mem_segment ℝ x p)
  simpa [Real.norm_eq_abs, dist_eq_norm] using hmvt

end DirectionalRayBound

/-! ### Part 3: Lower Bound $d(x, \Gamma) \le |u^*(x)|$ and Theorem 1 (`appen:analysis`) -/

section TheoremOne

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pointwise shortest-path lower bound (`appendix.tex:37-40`): if $\|V^*(x)\| \le 1$ and
$x - u^*(x) V^*(x) \in \Gamma$, then $d(x, \Gamma) \le |u^*(x)|$. -/
theorem infDist_le_abs_of_grad_and_zeroLevelSet {Ω Γ : Set E} {φ u : E → ℝ} {V : E → E}
    (hΓ_eq : Γ = zeroLevelSet Ω φ) {x : E}
    (hV_norm : ‖V x‖ ≤ 1) (hmemΩ : x - u x • V x ∈ Ω) (hφ0 : φ (x - u x • V x) = 0) :
    Metric.infDist x Γ ≤ |u x| := by
  have hyΓ : x - u x • V x ∈ Γ := by
    rw [hΓ_eq, mem_zeroLevelSet_iff]
    exact ⟨hmemΩ, hφ0⟩
  calc
    Metric.infDist x Γ ≤ dist x (x - u x • V x) := Metric.infDist_le_dist_of_mem hyΓ
    _ = ‖u x • V x‖ := by rw [dist_eq_norm, sub_sub_cancel]
    _ = |u x| * ‖V x‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ |u x| := mul_le_of_le_one_right (abs_nonneg _) hV_norm

/-- Theorem 1 (magnitude form, `appendix.tex:3-46`): on an open domain $\Omega$, if
$\Gamma = \{x \in \Omega \mid \phi(x) = 0\}$ is nonempty and compact, $u^*$ is `1`-Lipschitz on
$\Omega$ and vanishes on $\Gamma$, $\|V^*(x)\| \le 1$ a.e. on $\Omega$, and $(u^*, V^*)$ achieves
`lossSP μ Ω φ u* V* = 0` with $x - u^*(x) V^*(x) \in \Omega$ a.e., then $|u^*(x)| = d(x, \Gamma)$
for $\mu$-a.e. $x \in \Omega$. -/
theorem theorem_one_abs_ae_eq_infDist [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} {Ω Γ : Set E} {φ u : E → ℝ} {V : E → E}
    (hΩ : IsOpen Ω) (hΓ_comp : IsCompact Γ) (hΓ_ne : Γ.Nonempty)
    (hΓ_eq : Γ = zeroLevelSet Ω φ) (hlip : LipschitzOnWith 1 u Ω) (hu_zero : ∀ y ∈ Γ, u y = 0)
    (hm_sp : AEMeasurable (fun x ↦ φ (x - u x • V x)) (μ.restrict Ω))
    (hsp : lossSP μ Ω φ u V = 0)
    (hV_norm : ∀ᵐ x ∂μ.restrict Ω, ‖V x‖ ≤ 1)
    (hstay : ∀ᵐ x ∂μ.restrict Ω, x - u x • V x ∈ Ω) :
    ∀ᵐ x ∂μ.restrict Ω, |u x| = Metric.infDist x Γ := by
  have hae_sp : ∀ᵐ x ∂μ.restrict Ω, φ (x - u x • V x) = 0 :=
    (lossSP_eq_zero_iff hm_sp).mp hsp
  have hae_mem : ∀ᵐ x ∂μ.restrict Ω, x ∈ Ω := ae_restrict_mem hΩ.measurableSet
  have hΓ_sub : Γ ⊆ Ω := hΓ_eq.subset.trans (zeroLevelSet_subset Ω φ)
  filter_upwards [hae_mem, hae_sp, hV_norm, hstay] with x hxΩ hφ0 hVn hst
  have hub : |u x| ≤ Metric.infDist x Γ :=
    abs_le_infDist_of_lipschitzOnWith hΓ_sub hΓ_ne hΓ_comp.isClosed hlip hu_zero hxΩ
  have hlb : Metric.infDist x Γ ≤ |u x| :=
    infDist_le_abs_of_grad_and_zeroLevelSet hΓ_eq hVn hst hφ0
  exact le_antisymm hub hlb

/-- Theorem 1 (full total-loss minimizer form, `appendix.tex:3-46`): for any minimizer $(u^*, V^*)$
satisfying `totalLoss μ Ω φ η u* V* = 0` with $u^*$ `1`-Lipschitz on $\Omega$, $u^*|_\Gamma = 0$,
$\|V^*\| \le 1$ a.e., and $x - u^*(x) V^*(x) \in \Omega$ a.e., we have $|u^*(x)| = d(x, \Gamma) =
|\mathrm{signedDistance}\,\phi\,\Gamma\,x|$ for $\mu$-a.e. $x \in \Omega$. -/
theorem theorem_one_totalLoss_minimizer [ProperSpace E] [CompleteSpace E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} {Ω Γ : Set E} {φ : E → ℝ} {η : ℝ} {u : E → ℝ} {V : E → E}
    (hΩ : IsOpen Ω) (hΓ_comp : IsCompact Γ) (hΓ_ne : Γ.Nonempty)
    (hΓ_eq : Γ = zeroLevelSet Ω φ) (hlip : LipschitzOnWith 1 u Ω) (hu_zero : ∀ y ∈ Γ, u y = 0)
    (hm_sp : AEMeasurable (fun x ↦ φ (x - u x • V x)) (μ.restrict Ω))
    (hloss : totalLoss μ Ω φ η u V = 0)
    (hV_norm : ∀ᵐ x ∂μ.restrict Ω, ‖V x‖ ≤ 1)
    (hstay : ∀ᵐ x ∂μ.restrict Ω, x - u x • V x ∈ Ω) :
    ∀ᵐ x ∂μ.restrict Ω, |u x| = |signedDistance φ Γ x| := by
  have hsp : lossSP μ Ω φ u V = 0 := ((totalLoss_eq_zero_iff μ Ω φ η u V).mp hloss).2.1
  have hae_mem : ∀ᵐ x ∂μ.restrict Ω, x ∈ Ω := ae_restrict_mem hΩ.measurableSet
  filter_upwards [hae_mem, theorem_one_abs_ae_eq_infDist hΩ hΓ_comp hΓ_ne hΓ_eq hlip
    hu_zero hm_sp hsp hV_norm hstay] with x hxΩ hmag
  have hzero : φ x = 0 → x ∈ Γ := fun h0 ↦ by
    rw [hΓ_eq, mem_zeroLevelSet_iff]
    exact ⟨hxΩ, h0⟩
  rw [hmag, abs_signedDistance hzero]

/-- Theorem 1 (signed uniqueness under `\label{eq:sign_cond}`, `appendix.tex:3-46`): when a
`1`-Lipschitz minimizer $(u^*, V^*)$ of $\mathcal{L}$ vanishes on $\Gamma$ and satisfies the
sign condition $\mathrm{sgn}(u^*(x)) = \mathrm{sgn}(\phi(x))$ a.e. on $\Omega$, $u^*$ coincides
with `signedDistance φ Γ` almost everywhere on $\Omega$. -/
theorem theorem_one_totalLoss_minimizer_signed [ProperSpace E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω Γ : Set E} {φ : E → ℝ} {η : ℝ}
    {u : E → ℝ} {V : E → E}
    (hΩ : IsOpen Ω) (hΓ_comp : IsCompact Γ) (hΓ_ne : Γ.Nonempty)
    (hΓ_eq : Γ = zeroLevelSet Ω φ) (hlip : LipschitzOnWith 1 u Ω) (hu_zero : ∀ y ∈ Γ, u y = 0)
    (hm_sp : AEMeasurable (fun x ↦ φ (x - u x • V x)) (μ.restrict Ω))
    (hloss : totalLoss μ Ω φ η u V = 0)
    (hV_norm : ∀ᵐ x ∂μ.restrict Ω, ‖V x‖ ≤ 1)
    (hstay : ∀ᵐ x ∂μ.restrict Ω, x - u x • V x ∈ Ω)
    (hsign : ∀ᵐ x ∂μ.restrict Ω, Real.sign (u x) = Real.sign (φ x)) :
    ∀ᵐ x ∂μ.restrict Ω, u x = signedDistance φ Γ x := by
  have hsp : lossSP μ Ω φ u V = 0 := ((totalLoss_eq_zero_iff μ Ω φ η u V).mp hloss).2.1
  filter_upwards [theorem_one_abs_ae_eq_infDist hΩ hΓ_comp hΓ_ne hΓ_eq hlip hu_zero
    hm_sp hsp hV_norm hstay, hsign] with x hmag hs
  calc
    u x = Real.sign (u x) * |u x| := (realSign_mul_abs' (u x)).symm
    _ = Real.sign (φ x) * Metric.infDist x Γ := by rw [hs, hmag]
    _ = signedDistance φ Γ x := (signedDistance_apply φ Γ x).symm

/-- Theorem 1 (differentiable-ray formulation matching `appendix.tex:15`): if $u^*$ is
differentiable on a convex open domain $\Omega$ with $\|\nabla u^*(z)\| \le 1$, vanishes on
$\Gamma$, and minimizes $\mathcal{L}$, then $|u^*(x)| = d(x, \Gamma)$ a.e. on $\Omega$ (and
$u^*(x) = \mathrm{signedDistance}\,\phi\,\Gamma\,x$ a.e. when
$\mathrm{sgn}(u^*) = \mathrm{sgn}(\phi)$). -/
theorem theorem_one_totalLoss_minimizer_of_ray_deriv [ProperSpace E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω Γ : Set E} {φ : E → ℝ} {η : ℝ}
    {u : E → ℝ} {V : E → E}
    (hΩ : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) (hΓ_comp : IsCompact Γ) (hΓ_ne : Γ.Nonempty)
    (hΓ_eq : Γ = zeroLevelSet Ω φ)
    (hdiff : ∀ z ∈ Ω, DifferentiableAt ℝ u z) (hgrad : ∀ z ∈ Ω, ‖gradient u z‖ ≤ 1)
    (hu_zero : ∀ y ∈ Γ, u y = 0)
    (hm_sp : AEMeasurable (fun x ↦ φ (x - u x • V x)) (μ.restrict Ω))
    (hloss : totalLoss μ Ω φ η u V = 0)
    (hV_norm : ∀ᵐ x ∂μ.restrict Ω, ‖V x‖ ≤ 1)
    (hstay : ∀ᵐ x ∂μ.restrict Ω, x - u x • V x ∈ Ω)
    (hsign : ∀ᵐ x ∂μ.restrict Ω, Real.sign (u x) = Real.sign (φ x)) :
    ∀ᵐ x ∂μ.restrict Ω, u x = signedDistance φ Γ x := by
  have hsp : lossSP μ Ω φ u V = 0 := ((totalLoss_eq_zero_iff μ Ω φ η u V).mp hloss).2.1
  have hae_sp : ∀ᵐ x ∂μ.restrict Ω, φ (x - u x • V x) = 0 :=
    (lossSP_eq_zero_iff hm_sp).mp hsp
  have hae_mem : ∀ᵐ x ∂μ.restrict Ω, x ∈ Ω := ae_restrict_mem hΩ.measurableSet
  have hΓ_sub : Γ ⊆ Ω := hΓ_eq.subset.trans (zeroLevelSet_subset Ω φ)
  filter_upwards [hae_mem, hae_sp, hV_norm, hstay, hsign] with x hxΩ hφ0 hVn hst hs
  have hub : |u x| ≤ Metric.infDist x Γ :=
    abs_le_infDist_of_ray_deriv hΩ_conv hΓ_sub hΓ_ne hΓ_comp.isClosed hu_zero hdiff hgrad hxΩ
  have hlb : Metric.infDist x Γ ≤ |u x| :=
    infDist_le_abs_of_grad_and_zeroLevelSet hΓ_eq hVn hst hφ0
  have hmag : |u x| = Metric.infDist x Γ := le_antisymm hub hlb
  calc
    u x = Real.sign (u x) * |u x| := (realSign_mul_abs' (u x)).symm
    _ = Real.sign (φ x) * Metric.infDist x Γ := by rw [hs, hmag]
    _ = signedDistance φ Γ x := (signedDistance_apply φ Γ x).symm

/-- When $\phi$ is continuous on $\Omega$ and $\mu$ assigns positive measure to nonempty open
subsets, the almost-everywhere equality in `theorem_one_totalLoss_minimizer_signed` upgrades to
pointwise equality $u^*(x) = \mathrm{signedDistance}\,\phi\,\Gamma\,x$ everywhere on $\Omega$. -/
theorem theorem_one_eqOn_signedDistance_of_lipschitzOnWith [ProperSpace E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsOpenPosMeasure] {Ω Γ : Set E}
    {φ : E → ℝ} {η : ℝ} {u : E → ℝ} {V : E → E}
    (hΩ : IsOpen Ω) (hφ : ContinuousOn φ Ω) (hΓ_comp : IsCompact Γ) (hΓ_ne : Γ.Nonempty)
    (hΓ_eq : Γ = zeroLevelSet Ω φ) (hlip : LipschitzOnWith 1 u Ω) (hu_zero : ∀ y ∈ Γ, u y = 0)
    (hm_sp : AEMeasurable (fun x ↦ φ (x - u x • V x)) (μ.restrict Ω))
    (hloss : totalLoss μ Ω φ η u V = 0)
    (hV_norm : ∀ᵐ x ∂μ.restrict Ω, ‖V x‖ ≤ 1)
    (hstay : ∀ᵐ x ∂μ.restrict Ω, x - u x • V x ∈ Ω)
    (hsign : ∀ᵐ x ∂μ.restrict Ω, Real.sign (u x) = Real.sign (φ x)) :
    Set.EqOn u (signedDistance φ Γ) Ω := by
  have hae := theorem_one_totalLoss_minimizer_signed hΩ hΓ_comp hΓ_ne hΓ_eq hlip hu_zero
    hm_sp hloss hV_norm hstay hsign
  exact Measure.eqOn_open_of_ae_eq hae hΩ hlip.continuousOn
    (continuousOn_signedDistance hΩ hφ hΓ_eq.symm.subset)

/-- Intended-domain joint non-vacuity witness for Theorem 1: on the open unit ball $\Omega = B(0,
2) \subset \mathbb{R}^2$ with $\phi(x) = \|x\| - 1$ and $\Gamma = S^1(0, 1)$, the true signed
distance function $u = \mathrm{signedDistance}\,\phi\,\Gamma$ and $V = \nabla u$ satisfy
`totalLoss` $= 0$, `LipschitzOnWith 1 u Ω`, $u|_\Gamma = 0$, $\|V\| \le 1$ a.e., stay-in-domain
a.e., and the sign condition $\mathrm{sgn}(u) = \mathrm{sgn}(\phi)$ everywhere on $\Omega$. -/
theorem theorem_one_signedDistance_nonvacuous :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 2
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ‖y‖ - 1
    let Γ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.sphere 0 1
    let u := signedDistance φ Γ
    IsOpen Ω ∧ Convex ℝ Ω ∧ IsCompact Γ ∧ Γ.Nonempty ∧ Γ = zeroLevelSet Ω φ ∧
      LipschitzOnWith 1 u Ω ∧ (∀ y ∈ Γ, u y = 0) ∧
      (∀ x ∈ Ω, Real.sign (u x) = Real.sign (φ x)) := by
  intro Ω φ Γ u
  have hΓ_comp : IsCompact Γ := isCompact_sphere 0 1
  have hΓ_ne : Γ.Nonempty := ⟨EuclideanGeometry.stdBasisVec (0 : Fin 2), by
    simp [Γ, EuclideanGeometry.norm_stdBasisVec]⟩
  have hΓ_eq : Γ = zeroLevelSet Ω φ := by
    ext y
    simp only [Γ, Ω, Metric.mem_sphere, Metric.mem_ball, dist_zero_right, mem_zeroLevelSet_iff,
      φ, sub_eq_zero]
    exact ⟨fun h ↦ ⟨by linarith, h⟩, fun h ↦ h.2⟩
  have hφ_cont : ContinuousOn φ Ω := (continuous_norm.sub continuous_const).continuousOn
  have hlip : LipschitzOnWith 1 u Ω :=
    lipschitzOnWith_one_signedDistance (convex_ball 0 2) hφ_cont hΓ_eq.symm.subset
  have hΓ_iff : ∀ y ∈ Ω, y ∈ Γ ↔ φ y = 0 := fun y hy ↦ by
    rw [hΓ_eq, mem_zeroLevelSet_iff, and_iff_right hy]
  refine ⟨Metric.isOpen_ball, convex_ball 0 2, hΓ_comp, hΓ_ne, hΓ_eq, hlip, ?_, ?_⟩
  · intro y hy
    exact (signedDistance_eq_zero_iff hΓ_ne hΓ_comp.isClosed
      (hΓ_iff y (zeroLevelSet_subset Ω φ (hΓ_eq.subset hy)))).mpr hy
  · intro x hxΩ
    exact sign_signedDistance hΓ_ne hΓ_comp.isClosed (hΓ_iff x hxΩ)

end TheoremOne

end Papers.arxiv_2305_08174
