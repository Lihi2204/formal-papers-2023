module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ingemar Kaj, Carina F. Mugal, Rebekka
   Müller, "A Wright-Fisher graph model and the impact of directional selection on genetic
   variation", arXiv:2302.07542, https://arxiv.org/abs/2302.07542. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07542.GraphModel

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Infinitesimal Generator, Green Occupation Measure, and Stationary Distribution

This module formalizes Section 2.3 (jump measure $\nu^x$, Green occupation measure $G(\nu^x, dz')$,
and infinitesimal generator $\mathcal{L}$) and Section 2.4 (`thm:stationary`, edge-reversibility
and stationarity of the invariant measure $\mu$) of Kaj, Mugal, and Müller (`arXiv:2302.07542`).

## Main declarations

* `Papers.arxiv_2302_07542.jumpWeight`, `Papers.arxiv_2302_07542.greenDensity`,
  `Papers.arxiv_2302_07542.stationaryNorm`: first-jump weights $\eta_u^x \lambda_{uv}$,
  interior Green density $G(\nu^x, (u, v, y)) = \eta_u^x \lambda_{uv} G_{\gamma_{uv}}(x, y)$, and
  normalization $\Omega(x) = 1 + \int_{D^\circ} G(\nu^x, dz')$.
* `Papers.arxiv_2302_07542.GeneratorDomainFun`,
  `Papers.arxiv_2302_07542.GeneratorDomainFun.linear`,
  `Papers.arxiv_2302_07542.GeneratorDomainFun.quadratic`,
  `Papers.arxiv_2302_07542.graphGenerator`:
  domain $\mathcal{F}$ of twice continuously differentiable edge functions matching continuously
  at boundary vertices, explicit affine and quadratic non-vacuity witnesses, and the
  jump-diffusion generator $\mathcal{L}$.
* `Papers.arxiv_2302_07542.integral_edgeGenerator_mul_wfGreen`: exact Green-generator duality
  $\int_0^1 \mathcal{L} f_{uv}(y) G_{\gamma_{uv}}(x, y)\,dy = -(f_{uv}(x) - f_{uu}(0)) +
  q_{\gamma_{uv}}(x)(f_{vv}(0) - f_{uu}(0))$.
* `Papers.arxiv_2302_07542.stationaryBoundaryProb`,
  `Papers.arxiv_2302_07542.stationaryInteriorDensity`,
  `Papers.arxiv_2302_07542.stationary_edge_reversible`,
  `Papers.arxiv_2302_07542.stationary_generator_integral_eq_zero`,
  `Papers.arxiv_2302_07542.stationary_total_mass_eq_one`: Theorem 1 (`thm:stationary`),
  establishing edge-reversibility, stationarity $\int_D \mathcal{L} f(z)\,\mu(dz) = 0$, and
  total probability mass $1$.
* `Papers.arxiv_2302_07542.edgeEmbedding`, `Papers.arxiv_2302_07542.firstJumpMeasure`,
  `Papers.arxiv_2302_07542.edgeInteriorMeasure`, `Papers.arxiv_2302_07542.stationaryMeasure`,
  `Papers.arxiv_2302_07542.isProbabilityMeasure_stationaryMeasure`,
  `Papers.arxiv_2302_07542.integral_stationaryMeasure_eq`,
  `Papers.arxiv_2302_07542.integral_graphGenerator_stationaryMeasure_eq_zero`: canonical
  `MeasureTheory.Measure (StateSpace V)` realizations of $\nu^x$ and $\mu$, proving that $\mu$ is
  a probability measure whose Bochner integral annihilates $\mathcal{L} f$ for every
  $f \in \mathcal{F}$.

## Source correspondence

Corresponds to `manuscript.tex`
(`arXiv:2302.07542`, Sections 2.3–2.4):
* Section 2.3:
  `jumpWeight`, `greenDensity`, `intervalIntegrable_wfGreen`, `stationaryNorm`,
  `edgeEmbedding`, `firstJumpMeasure`, `edgeInteriorMeasure`.
* Section 2.3 (lines 304–318): `GeneratorDomainFun`, `GeneratorDomainFun.linear`,
  `GeneratorDomainFun.quadratic`, `edgeGeneratorOnInterval`, `graphGenerator`.
* Section 2.4: `integral_edgeGenerator_mul_wfGreen`,
  `stationaryBoundaryProb`, `stationaryInteriorDensity`, `edgeGeneratorFlux`,
  `stationary_edge_reversible`, `stationary_generator_integral_eq_zero`,
  `stationary_total_mass_eq_one`, `stationaryMeasure`, `stationaryMeasure_univ_eq_one`,
  `isProbabilityMeasure_stationaryMeasure`, `integral_stationaryMeasure_eq`,
  `integral_graphGenerator_stationaryMeasure_eq_zero`.

## Formalization Notes

None in Sections 2.3–2.4.
-/

public section

open MeasureTheory Set Filter Topology
open scoped BigOperators

namespace Papers.arxiv_2302_07542

section GreenIntegrability

private noncomputable def scaleSlopeAtZero (gamma t : ℝ) : ℝ :=
  if t = 0 then 1 else wfScale gamma t / t

private lemma continuous_scaleSlopeAtZero (gamma : ℝ) : Continuous (scaleSlopeAtZero gamma) := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : t = 0
  · subst ht
    have hderiv : HasDerivAt (wfScale gamma) 1 0 := by
      simpa using hasDerivAt_wfScale gamma 0
    have hlim : Tendsto (slope (wfScale gamma) 0) (𝓝[≠] 0) (𝓝 1) :=
      hasDerivAt_iff_tendsto_slope.mp hderiv
    have hlim' : Tendsto (fun s : ℝ ↦ wfScale gamma s / s) (𝓝[≠] 0) (𝓝 1) := by
      refine hlim.congr fun s ↦ ?_
      simp [slope_def_field]
    rw [Metric.tendsto_nhdsWithin_nhds] at hlim'
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := hlim' ε hε
    filter_upwards [Metric.ball_mem_nhds 0 hδ] with s hs
    by_cases hs0 : s = 0
    · subst hs0; simp [scaleSlopeAtZero, hε]
    · simp only [scaleSlopeAtZero, hs0, ↓reduceIte]
      exact hball (mem_compl_singleton_iff.mpr hs0) hs
  · have heq : ∀ᶠ (s : ℝ) in 𝓝 t, scaleSlopeAtZero gamma s = wfScale gamma s / s := by
      filter_upwards [eventually_ne_nhds ht] with s hs
      simp [scaleSlopeAtZero, hs]
    rw [ContinuousAt, tendsto_congr' heq]
    simp only [scaleSlopeAtZero, ht, ↓reduceIte]
    exact ((hasDerivAt_wfScale gamma t).continuousAt).div continuousAt_id ht

private noncomputable def wfGreenLeftExt (gamma x y : ℝ) : ℝ :=
  2 * (1 - wfFixationProb gamma x) * scaleSlopeAtZero gamma y *
    (Real.exp (2 * gamma * y) / (1 - y))

private noncomputable def wfGreenRightExt (gamma x y : ℝ) : ℝ :=
  2 * wfFixationProb gamma x * scaleSlopeAtZero (-gamma) (1 - y) *
    (Real.exp (-2 * gamma * (1 - y)) / y)

private noncomputable def wfGreenCont (gamma x y : ℝ) : ℝ :=
  if x ≤ y then wfGreenRightExt gamma x y else wfGreenLeftExt gamma x y

private lemma wfGreenLeftExt_eq_wfGreen {gamma x y : ℝ} (hy0 : 0 < y) (hyx : y ≤ x) (hx1 : x < 1) :
    wfGreenLeftExt gamma x y = wfGreen gamma x y := by
  have hy1 : y < 1 := hyx.trans_lt hx1
  have h1y : 1 - y ≠ 0 := (sub_pos.mpr hy1).ne'
  simp only [wfGreenLeftExt, scaleSlopeAtZero, hy0.ne', ↓reduceIte]
  by_cases hxy : x ≤ y
  · have heq : x = y := le_antisymm hxy hyx
    subst heq
    rw [wfGreen_eq_of_le le_rfl, wfSpeed_def, wfFixationProb_eq_scale_div]
    have hs1 : wfScale gamma 1 ≠ 0 := wfScale_one_ne_zero gamma
    field_simp [hs1, hy0.ne', h1y]
  · rw [wfGreen_eq_of_gt (not_le.mp hxy), wfSpeed_def, wfScale_zero_arg, sub_zero]
    field_simp [hy0.ne', h1y]

private lemma wfGreenRightExt_eq_wfGreen {gamma x y : ℝ} (hx0 : 0 < x) (hxy : x ≤ y) (hy1 : y < 1) :
    wfGreenRightExt gamma x y = wfGreen gamma x y := by
  have hy0 : 0 < y := hx0.trans_le hxy
  have h1y : 1 - y ≠ 0 := (sub_pos.mpr hy1).ne'
  rw [wfGreen_eq_of_le hxy, wfSpeed_def]
  simp only [wfGreenRightExt, scaleSlopeAtZero, h1y, ↓reduceIte]
  by_cases hg : gamma = 0
  · subst hg
    simp only [neg_zero, wfScale_zero_param, zero_mul, mul_zero, Real.exp_zero]
    field_simp [hy0.ne', h1y]
  · have hng : -gamma ≠ 0 := neg_ne_zero.mpr hg
    have h2g : 2 * gamma ≠ 0 := mul_ne_zero two_ne_zero hg
    have h2ng : 2 * -gamma ≠ 0 := mul_ne_zero two_ne_zero hng
    simp only [wfScale_of_ne_zero hng, wfScale_of_ne_zero hg, mul_one]
    have hexp0 : -2 * -gamma * (1 - y) = 2 * gamma * (1 - y) := by ring
    have hexp1 : Real.exp (2 * gamma * (1 - y)) * Real.exp (-2 * gamma * (1 - y)) = 1 := by
      rw [← Real.exp_add]; simp
    have hexp2 : Real.exp (-2 * gamma) * Real.exp (2 * gamma * y) =
        Real.exp (-2 * gamma * (1 - y)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp3 : Real.exp (-2 * gamma * y) * Real.exp (2 * gamma * y) = 1 := by
      rw [← Real.exp_add]; simp
    have hneg1 : -(2 * gamma * (1 - y)) = -2 * gamma * (1 - y) := by ring
    have hneg2 : -(2 * gamma) = -2 * gamma := by ring
    have hneg3 : -(2 * gamma * y) = -2 * gamma * y := by ring
    rw [hexp0]
    field_simp [h2g, h2ng, hy0.ne', h1y]
    rw [hneg1, hneg2, hneg3]
    calc
      -(wfFixationProb gamma x * (1 - Real.exp (2 * gamma * (1 - y))) *
          Real.exp (-2 * gamma * (1 - y)))
          = wfFixationProb gamma x *
              (Real.exp (2 * gamma * (1 - y)) * Real.exp (-2 * gamma * (1 - y)) -
                Real.exp (-2 * gamma * (1 - y))) := by ring
      _ = wfFixationProb gamma x * (1 - Real.exp (-2 * gamma * (1 - y))) := by rw [hexp1]
      _ = wfFixationProb gamma x *
            (Real.exp (-2 * gamma * y) * Real.exp (2 * gamma * y) -
              Real.exp (-2 * gamma) * Real.exp (2 * gamma * y)) := by rw [hexp2, hexp3]
      _ = wfFixationProb gamma x *
            (1 - Real.exp (-2 * gamma) - (1 - Real.exp (-2 * gamma * y))) *
            Real.exp (2 * gamma * y) := by ring

private lemma wfGreenLeftExt_at_self (gamma x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    wfGreenLeftExt gamma x x = wfGreenRightExt gamma x x := by
  rw [wfGreenLeftExt_eq_wfGreen hx0 le_rfl hx1, wfGreenRightExt_eq_wfGreen hx0 le_rfl hx1]

private lemma continuousOn_wfGreenCont (gamma : ℝ) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    ContinuousOn (wfGreenCont gamma x) (Icc 0 1) := by
  have hcc : Icc 0 1 = Icc 0 x ∪ Icc x 1 := (Icc_union_Icc_eq_Icc hx.1.le hx.2.le).symm
  rw [hcc]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
  · have hcongr : EqOn (wfGreenCont gamma x) (wfGreenLeftExt gamma x) (Icc 0 x) := by
      intro y hy
      by_cases hyx : x ≤ y
      · have heq : y = x := le_antisymm hy.2 hyx
        subst heq
        simp only [wfGreenCont, le_rfl, ↓reduceIte]
        exact (wfGreenLeftExt_at_self gamma y hx.1 hx.2).symm
      · simp [wfGreenCont, hyx]
    refine ContinuousOn.congr ?_ hcongr
    unfold wfGreenLeftExt
    refine ((continuousOn_const.mul (continuous_scaleSlopeAtZero gamma).continuousOn).mul ?_)
    refine ContinuousOn.div ?_ (continuousOn_const.sub continuousOn_id) fun y hy ↦ ?_
    · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    · linarith [hy.2, hx.2]
  · have hcongr : EqOn (wfGreenCont gamma x) (wfGreenRightExt gamma x) (Icc x 1) := by
      intro y hy
      simp [wfGreenCont, hy.1]
    refine ContinuousOn.congr ?_ hcongr
    unfold wfGreenRightExt
    have hslope : Continuous (fun y : ℝ ↦ scaleSlopeAtZero (-gamma) (1 - y)) :=
      (continuous_scaleSlopeAtZero (-gamma)).comp (continuous_const.sub continuous_id)
    refine ((continuousOn_const.mul hslope.continuousOn).mul ?_)
    refine ContinuousOn.div ?_ continuousOn_id fun y hy ↦ ?_
    · have hexp : Continuous (fun y : ℝ ↦ Real.exp (-2 * gamma * (1 - y))) :=
        Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
      exact hexp.continuousOn
    · linarith [hx.1, hy.1]

private lemma wfGreenCont_eq_wfGreen_ae (gamma : ℝ) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    wfGreenCont gamma x =ᵐ[volume.restrict (uIoc 0 1)] wfGreen gamma x := by
  have hne1 : ∀ᵐ (y : ℝ) ∂volume, y ≠ 1 := ae_iff.mpr (by simp)
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [hne1] with y hy1 hy
  rw [uIoc_of_le zero_le_one] at hy
  have hy_lt : y < 1 := lt_of_le_of_ne hy.2 hy1
  by_cases hxy : x ≤ y
  · simp only [wfGreenCont, hxy, ↓reduceIte]
    exact wfGreenRightExt_eq_wfGreen hx.1 hxy hy_lt
  · simp only [wfGreenCont, hxy, ↓reduceIte]
    exact wfGreenLeftExt_eq_wfGreen hy.1 (le_of_not_ge hxy) hx.2

/-- Integrability of the Wright-Fisher Green function $y \mapsto G_\gamma(x, y)$ on $(0, 1)$
for every $x \in (0, 1)$. -/
theorem intervalIntegrable_wfGreen (gamma : ℝ) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    IntervalIntegrable (wfGreen gamma x) volume 0 1 :=
  ((continuousOn_wfGreenCont gamma hx).intervalIntegrable_of_Icc zero_le_one).congr_ae
    (wfGreenCont_eq_wfGreen_ae gamma hx)

/-- Nonnegativity of the total occupation time $\int_0^1 G_\gamma(x, y)\,dy$ for $x \in (0, 1)$. -/
theorem integral_wfGreen_nonneg (gamma : ℝ) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    0 ≤ ∫ y in (0 : ℝ)..1, wfGreen gamma x y := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_nonneg measurableSet_Ioc fun y hy ↦ ?_
  by_cases hy1 : y = 1
  · subst hy1
    rw [wfGreen_eq_of_le hx.2.le, wfSpeed_def]
    simp
  · exact wfGreen_nonneg gamma ⟨hx.1.le, hx.2.le⟩ ⟨hy.1, lt_of_le_of_ne hy.2 hy1⟩

end GreenIntegrability

section JumpMeasureAndGenerator

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Jump weight $\eta_u^x \lambda_{uv}$ of the first exit from $\partial D$ into edge $e_{uv}$
(`def:nu`). -/
@[expose] def jumpWeight (lam : V → V → ℝ) (eta : V → ℝ) (u v : V) : ℝ :=
  if u = v then 0 else eta u * lam u v

/-- Interior occupation density $G(\nu^x, (u, v, y)) = \eta_u^x \lambda_{uv} G_{\gamma_{uv}}(x, y)$
on $D^\circ$ (`eq:green_nu`, `def:G_dz'`). -/
@[expose] noncomputable def greenDensity (lam gamma : V → V → ℝ) (eta : V → ℝ) (x : ℝ)
    (u v : V) (y : ℝ) : ℝ :=
  jumpWeight lam eta u v * wfGreen (gamma u v) x y

/-- Total stationary normalization $\Omega(x) = 1 + \int_{D^\circ} G(\nu^x, dz')$
(Theorem 1, line 350). -/
@[expose] noncomputable def stationaryNorm (lam gamma : V → V → ℝ) (eta : V → ℝ) (x : ℝ) : ℝ :=
  1 + ∑ u : V, ∑ v ∈ Finset.univ.erase u, ∫ y in (0 : ℝ)..1, greenDensity lam gamma eta x u v y

lemma stationaryNorm_ge_one {lam gamma : V → V → ℝ} {eta : V → ℝ} {x : ℝ}
    (hlam : ∀ u v, 0 ≤ lam u v) (heta : ∀ u, 0 ≤ eta u) (hx : x ∈ Ioo 0 1) :
    1 ≤ stationaryNorm lam gamma eta x := by
  unfold stationaryNorm
  suffices hsum : 0 ≤ ∑ u : V, ∑ v ∈ Finset.univ.erase u,
      ∫ y in (0 : ℝ)..1, greenDensity lam gamma eta x u v y by linarith
  refine Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v hv ↦ ?_
  have huv : u ≠ v := (Finset.ne_of_mem_erase hv).symm
  simp only [greenDensity, jumpWeight, huv, ↓reduceIte, intervalIntegral.integral_const_mul]
  exact mul_nonneg (mul_nonneg (heta u) (hlam u v)) (integral_wfGreen_nonneg (gamma u v) hx)

lemma stationaryNorm_pos {lam gamma : V → V → ℝ} {eta : V → ℝ} {x : ℝ}
    (hlam : ∀ u v, 0 ≤ lam u v) (heta : ∀ u, 0 ≤ eta u) (hx : x ∈ Ioo 0 1) :
    0 < stationaryNorm lam gamma eta x :=
  lt_of_lt_of_le zero_lt_one (stationaryNorm_ge_one hlam heta hx)

/-- The domain $\mathcal{F}$ of bounded functions $f : D \to \mathbb{R}$ that are twice
continuously differentiable on every closed edge $[0, 1]$ and match continuously at boundary
vertices ($f_{uv}(0) = f_{uu}(0)$ and $f_{uv}(1) = f_{vv}(0)$, Section 2.3, line 318). -/
structure GeneratorDomainFun (V : Type*) where
  /-- Boundary vertex values $f_{uu}(0)$ for each allele $u \in \mathcal{V}$. -/
  boundary : V → ℝ
  /-- Edge values $f_{uv}(y)$ for $u \ne v$ and $y \in [0, 1]$. -/
  edge : V → V → ℝ → ℝ
  /-- First derivative $\partial_y f_{uv}(y)$ along the edge $(u, v)$. -/
  edgeDeriv : V → V → ℝ → ℝ
  /-- Second derivative $\partial_{yy} f_{uv}(y)$ along the edge $(u, v)$. -/
  edgeDeriv2 : V → V → ℝ → ℝ
  hasDeriv_edge : ∀ u v, u ≠ v → ∀ y ∈ Icc (0 : ℝ) 1,
    HasDerivAt (edge u v) (edgeDeriv u v y) y
  hasDeriv_edgeDeriv : ∀ u v, u ≠ v → ∀ y ∈ Icc (0 : ℝ) 1,
    HasDerivAt (edgeDeriv u v) (edgeDeriv2 u v y) y
  continuousOn_edgeDeriv2 : ∀ u v, u ≠ v → ContinuousOn (edgeDeriv2 u v) (Icc 0 1)
  edge_zero : ∀ u v, u ≠ v → edge u v 0 = boundary u
  edge_one : ∀ u v, u ≠ v → edge u v 1 = boundary v

/-- Evaluation of $f \in \mathcal{F}$ at any state $z \in D$. -/
@[expose] def GeneratorDomainFun.eval (f : GeneratorDomainFun V) (z : StateSpace V) : ℝ :=
  if z.1.1 = z.1.2.1 then f.boundary z.1.1 else f.edge z.1.1 z.1.2.1 z.1.2.2

/-- Affine interpolation witness in `GeneratorDomainFun V` taking prescribed boundary values
$b(u)$ at each vertex $u$ and interpolating linearly along every edge $(u, v)$. -/
def GeneratorDomainFun.linear (b : V → ℝ) : GeneratorDomainFun V where
  boundary := b
  edge u v y := (1 - y) * b u + y * b v
  edgeDeriv u v _ := b v - b u
  edgeDeriv2 _ _ _ := 0
  hasDeriv_edge u v _ y _ := by
    have h : HasDerivAt (fun t : ℝ ↦ (1 - t) * b u + t * b v) ((0 - 1) * b u + 1 * b v) y :=
      (((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)).mul_const (b u)).add
        ((hasDerivAt_id y).mul_const (b v))
    convert h using 1; ring
  hasDeriv_edgeDeriv _ _ _ y _ := hasDerivAt_const y _
  continuousOn_edgeDeriv2 _ _ _ := continuousOn_const
  edge_zero _ _ _ := by ring
  edge_one _ _ _ := by ring

/-- Quadratic interpolation witness in `GeneratorDomainFun V` taking prescribed boundary values
$b(u)$ at each vertex $u$ and edge curvature $c(u, v)$, with second derivative $-2 c(u, v)$. -/
def GeneratorDomainFun.quadratic (b : V → ℝ) (c : V → V → ℝ) : GeneratorDomainFun V where
  boundary := b
  edge u v y := (1 - y) * b u + y * b v + c u v * y * (1 - y)
  edgeDeriv u v y := b v - b u + c u v * (1 - 2 * y)
  edgeDeriv2 u v _ := -2 * c u v
  hasDeriv_edge u v _ y _ := by
    have hlin : HasDerivAt (fun t : ℝ ↦ (1 - t) * b u + t * b v) ((0 - 1) * b u + 1 * b v) y :=
      (((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)).mul_const (b u)).add
        ((hasDerivAt_id y).mul_const (b v))
    have hquad : HasDerivAt (fun t : ℝ ↦ c u v * t * (1 - t))
        (c u v * 1 * (1 - y) + c u v * y * (0 - 1)) y :=
      ((hasDerivAt_id y).const_mul (c u v)).mul ((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y))
    convert hlin.add hquad using 1; ring
  hasDeriv_edgeDeriv u v _ y _ := by
    have h : HasDerivAt (fun t : ℝ ↦ b v - b u + c u v * (1 - 2 * t))
        (0 + c u v * (0 - 2 * 1)) y :=
      (hasDerivAt_const y (b v - b u)).add
        (((hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_id y).const_mul 2)).const_mul (c u v))
    convert h using 1; ring
  continuousOn_edgeDeriv2 _ _ _ := continuousOn_const
  edge_zero _ _ _ := by ring
  edge_one _ _ _ := by ring

/-- Interior diffusion generator $\mathcal{L} f_{uv}(y) = \gamma_{uv} y(1-y) f'_{uv}(y) +
\frac{1}{2} y(1-y) f''_{uv}(y)$ on edge $e_{uv}$ (Section 2.3, line 315). -/
noncomputable def edgeGeneratorOnInterval (gamma : V → V → ℝ) (f : GeneratorDomainFun V)
    (u v : V) (y : ℝ) : ℝ :=
  gamma u v * y * (1 - y) * f.edgeDeriv u v y +
    (1 / 2) * y * (1 - y) * f.edgeDeriv2 u v y

/-- The infinitesimal generator $\mathcal{L} f$ of the Wright-Fisher graph process on
$D = \partial D \cup D^\circ$ (Section 2.3, lines 309–317). -/
noncomputable def graphGenerator (lam gamma : V → V → ℝ) (x : ℝ) (f : GeneratorDomainFun V)
    (z : StateSpace V) : ℝ :=
  if z.1.1 = z.1.2.1 then
    ∑ v ∈ Finset.univ.erase z.1.1, lam z.1.1 v * (f.edge z.1.1 v x - f.boundary z.1.1)
  else
    edgeGeneratorOnInterval gamma f z.1.1 z.1.2.1 z.1.2.2

@[simp]
lemma graphGenerator_boundary (lam gamma : V → V → ℝ) (x : ℝ) (f : GeneratorDomainFun V) (u : V) :
    graphGenerator lam gamma x f (boundaryPoint u) =
      ∑ v ∈ Finset.univ.erase u, lam u v * (f.edge u v x - f.boundary u) := by
  change (if u = u then ∑ v ∈ Finset.univ.erase u, lam u v * (f.edge u v x - f.boundary u)
    else edgeGeneratorOnInterval gamma f u u 0) = _
  simp

@[simp]
lemma graphGenerator_interior (lam gamma : V → V → ℝ) (x : ℝ) (f : GeneratorDomainFun V)
    {u v : V} (huv : u ≠ v) {y : ℝ} (hy : y ∈ Ioo 0 1) :
    graphGenerator lam gamma x f (interiorPoint u v y huv hy) =
      edgeGeneratorOnInterval gamma f u v y := by
  change (if u = v then ∑ w ∈ Finset.univ.erase u, lam u w * (f.edge u w x - f.boundary u)
    else edgeGeneratorOnInterval gamma f u v y) = _
  simp [huv]

end JumpMeasureAndGenerator

section GreenGeneratorDuality

variable {V : Type*}

private lemma edgeGenerator_mul_wfGreen_right {f' f'' : ℝ → ℝ}
    {gamma x y : ℝ} (hx : x ∈ Ioo 0 1) (hxy : x ≤ y) (hy1 : y < 1) :
    (gamma * y * (1 - y) * f' y + (1 / 2) * y * (1 - y) * f'' y) * wfGreen gamma x y =
      if gamma = 0 then
        x * ((1 - y) * f'' y)
      else
        wfFixationProb gamma x *
          ((1 - Real.exp (-2 * gamma * (1 - y))) * (f' y + (1 / (2 * gamma)) * f'' y)) := by
  have hy0 : 0 < y := hx.1.trans_le hxy
  have h1y : 1 - y ≠ 0 := (sub_pos.mpr hy1).ne'
  rw [wfGreen_eq_of_le hxy, wfSpeed_def]
  by_cases hg : gamma = 0
  · subst hg
    simp only [↓reduceIte, wfFixationProb_zero_param, wfScale_zero_param, zero_mul, mul_zero,
      Real.exp_zero]
    field_simp [hy0.ne', h1y]
    ring
  · simp only [hg, ↓reduceIte]
    rw [wfScale_of_ne_zero hg, wfScale_of_ne_zero hg, mul_one]
    have hexp1 : Real.exp (-2 * gamma) * Real.exp (2 * gamma * y) =
        Real.exp (-2 * gamma * (1 - y)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp2 : Real.exp (-2 * gamma * y) * Real.exp (2 * gamma * y) = 1 := by
      rw [← Real.exp_add]; simp
    have h2g : 2 * gamma ≠ 0 := mul_ne_zero two_ne_zero hg
    have hnum : ((1 - Real.exp (-2 * gamma)) / (2 * gamma) -
        (1 - Real.exp (-2 * gamma * y)) / (2 * gamma)) * Real.exp (2 * gamma * y) =
        (1 - Real.exp (-2 * gamma * (1 - y))) / (2 * gamma) := by
      rw [← sub_div, div_mul_eq_mul_div, div_eq_div_iff h2g h2g]
      calc
        ((1 - Real.exp (-2 * gamma)) - (1 - Real.exp (-2 * gamma * y))) *
            Real.exp (2 * gamma * y) * (2 * gamma)
            = (Real.exp (-2 * gamma * y) * Real.exp (2 * gamma * y) -
                Real.exp (-2 * gamma) * Real.exp (2 * gamma * y)) * (2 * gamma) := by ring
        _ = (1 - Real.exp (-2 * gamma * (1 - y))) * (2 * gamma) := by rw [hexp1, hexp2]
    calc
      (gamma * y * (1 - y) * f' y + (1 / 2) * y * (1 - y) * f'' y) *
          (2 * wfFixationProb gamma x *
            ((1 - Real.exp (-2 * gamma)) / (2 * gamma) -
              (1 - Real.exp (-2 * gamma * y)) / (2 * gamma)) *
            (Real.exp (2 * gamma * y) / (y * (1 - y))))
          = 2 * wfFixationProb gamma x *
              (y * (1 - y) / (y * (1 - y))) *
              (gamma * f' y + (1 / 2) * f'' y) *
              (((1 - Real.exp (-2 * gamma)) / (2 * gamma) -
                (1 - Real.exp (-2 * gamma * y)) / (2 * gamma)) * Real.exp (2 * gamma * y)) := by
            ring
      _ = 2 * wfFixationProb gamma x * 1 * (gamma * f' y + (1 / 2) * f'' y) *
            ((1 - Real.exp (-2 * gamma * (1 - y))) / (2 * gamma)) := by
            rw [div_self (mul_ne_zero hy0.ne' h1y), hnum]
      _ = wfFixationProb gamma x *
            ((1 - Real.exp (-2 * gamma * (1 - y))) * (f' y + (1 / (2 * gamma)) * f'' y)) := by
            field_simp [h2g]

private lemma edgeGenerator_mul_wfGreen_left {f' f'' : ℝ → ℝ}
    {gamma x y : ℝ} (hy0 : 0 < y) (hyx : y < x) (hx1 : x < 1) :
    (gamma * y * (1 - y) * f' y + (1 / 2) * y * (1 - y) * f'' y) * wfGreen gamma x y =
      if gamma = 0 then
        (1 - x) * (y * f'' y)
      else
        (1 - wfFixationProb gamma x) *
          ((Real.exp (2 * gamma * y) - 1) * (f' y + (1 / (2 * gamma)) * f'' y)) := by
  have hy1 : y < 1 := hyx.trans hx1
  have h1y : 1 - y ≠ 0 := (sub_pos.mpr hy1).ne'
  rw [wfGreen_eq_of_gt hyx, wfSpeed_def, wfScale_zero_arg, sub_zero]
  by_cases hg : gamma = 0
  · subst hg
    simp only [↓reduceIte, wfFixationProb_zero_param, wfScale_zero_param, zero_mul, mul_zero,
      Real.exp_zero]
    field_simp [hy0.ne', h1y]
    ring
  · simp only [hg, ↓reduceIte]
    rw [wfScale_of_ne_zero hg]
    have hexp : Real.exp (-2 * gamma * y) * Real.exp (2 * gamma * y) = 1 := by
      rw [← Real.exp_add]; simp
    have h2g : 2 * gamma ≠ 0 := mul_ne_zero two_ne_zero hg
    have hnum : ((1 - Real.exp (-2 * gamma * y)) / (2 * gamma)) * Real.exp (2 * gamma * y) =
        (Real.exp (2 * gamma * y) - 1) / (2 * gamma) := by
      rw [div_mul_eq_mul_div, div_eq_div_iff h2g h2g]
      calc
        (1 - Real.exp (-2 * gamma * y)) * Real.exp (2 * gamma * y) * (2 * gamma)
            = (Real.exp (2 * gamma * y) -
                Real.exp (-2 * gamma * y) * Real.exp (2 * gamma * y)) * (2 * gamma) := by ring
        _ = (Real.exp (2 * gamma * y) - 1) * (2 * gamma) := by rw [hexp]
    calc
      (gamma * y * (1 - y) * f' y + (1 / 2) * y * (1 - y) * f'' y) *
          (2 * (1 - wfFixationProb gamma x) *
            ((1 - Real.exp (-2 * gamma * y)) / (2 * gamma)) *
            (Real.exp (2 * gamma * y) / (y * (1 - y))))
          = 2 * (1 - wfFixationProb gamma x) *
              (y * (1 - y) / (y * (1 - y))) *
              (gamma * f' y + (1 / 2) * f'' y) *
              (((1 - Real.exp (-2 * gamma * y)) / (2 * gamma)) * Real.exp (2 * gamma * y)) := by
            ring
      _ = 2 * (1 - wfFixationProb gamma x) * 1 * (gamma * f' y + (1 / 2) * f'' y) *
            ((Real.exp (2 * gamma * y) - 1) / (2 * gamma)) := by
            rw [div_self (mul_ne_zero hy0.ne' h1y), hnum]
      _ = (1 - wfFixationProb gamma x) *
            ((Real.exp (2 * gamma * y) - 1) * (f' y + (1 / (2 * gamma)) * f'' y)) := by
            field_simp [h2g]

private lemma hasDerivAt_antiderivRight {f f' f'' : ℝ → ℝ} {gamma y : ℝ}
    (hf : HasDerivAt f (f' y) y) (hf' : HasDerivAt f' (f'' y) y) :
    HasDerivAt
      (fun t ↦ if gamma = 0 then f t + (1 - t) * f' t
        else f t + ((1 - Real.exp (-2 * gamma * (1 - t))) / (2 * gamma)) * f' t)
      (if gamma = 0 then (1 - y) * f'' y
        else (1 - Real.exp (-2 * gamma * (1 - y))) * (f' y + (1 / (2 * gamma)) * f'' y)) y := by
  by_cases hg : gamma = 0
  · subst hg
    simp only [↓reduceIte]
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (0 - 1) y :=
      (hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)
    have h2 : HasDerivAt (fun t : ℝ ↦ f t + (1 - t) * f' t)
        (f' y + ((0 - 1) * f' y + (1 - y) * f'' y)) y := hf.add (h1.mul hf')
    convert h2 using 1
    ring
  · simp only [hg, ↓reduceIte]
    have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (0 - 1) y :=
      (hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)
    have h1 : HasDerivAt (fun t : ℝ ↦ -2 * gamma * (1 - t)) (2 * gamma) y := by
      convert hsub.const_mul (-2 * gamma) using 1; ring
    have h2 : HasDerivAt (fun t : ℝ ↦ (1 - Real.exp (-2 * gamma * (1 - t))) / (2 * gamma))
        (-Real.exp (-2 * gamma * (1 - y))) y := by
      convert ((hasDerivAt_const y (1 : ℝ)).sub h1.exp).div_const (2 * gamma) using 1
      field_simp [mul_ne_zero two_ne_zero hg]
      ring
    have h3 : HasDerivAt
        (fun t ↦ f t + ((1 - Real.exp (-2 * gamma * (1 - t))) / (2 * gamma)) * f' t)
        (f' y + (-Real.exp (-2 * gamma * (1 - y)) * f' y +
          ((1 - Real.exp (-2 * gamma * (1 - y))) / (2 * gamma)) * f'' y)) y :=
      hf.add (h2.mul hf')
    convert h3 using 1
    field_simp [mul_ne_zero two_ne_zero hg]
    ring

private lemma hasDerivAt_antiderivLeft {f f' f'' : ℝ → ℝ} {gamma y : ℝ}
    (hf : HasDerivAt f (f' y) y) (hf' : HasDerivAt f' (f'' y) y) :
    HasDerivAt
      (fun t ↦ if gamma = 0 then -f t + t * f' t
        else -f t + ((Real.exp (2 * gamma * t) - 1) / (2 * gamma)) * f' t)
      (if gamma = 0 then y * f'' y
        else (Real.exp (2 * gamma * y) - 1) * (f' y + (1 / (2 * gamma)) * f'' y)) y := by
  by_cases hg : gamma = 0
  · subst hg
    simp only [↓reduceIte]
    have h2 : HasDerivAt (fun t : ℝ ↦ -f t + t * f' t)
        (-f' y + (1 * f' y + y * f'' y)) y := hf.neg.add ((hasDerivAt_id y).mul hf')
    convert h2 using 1
    ring
  · simp only [hg, ↓reduceIte]
    have h1 : HasDerivAt (fun t : ℝ ↦ 2 * gamma * t) (2 * gamma) y := by
      simpa using (hasDerivAt_id y).const_mul (2 * gamma)
    have h2 : HasDerivAt (fun t : ℝ ↦ (Real.exp (2 * gamma * t) - 1) / (2 * gamma))
        (Real.exp (2 * gamma * y)) y := by
      convert (h1.exp.sub (hasDerivAt_const y (1 : ℝ))).div_const (2 * gamma) using 1
      rw [sub_zero, mul_div_cancel_right₀ _ (mul_ne_zero two_ne_zero hg)]
    have h3 : HasDerivAt
        (fun t ↦ -f t + ((Real.exp (2 * gamma * t) - 1) / (2 * gamma)) * f' t)
        (-f' y + (Real.exp (2 * gamma * y) * f' y +
          ((Real.exp (2 * gamma * y) - 1) / (2 * gamma)) * f'' y)) y :=
      hf.neg.add (h2.mul hf')
    convert h3 using 1
    field_simp [mul_ne_zero two_ne_zero hg]
    ring

/-- Green-generator integration-by-parts identity on a directed edge $e_{uv}$
(Section 2.4, eq. `eq:generator_stat` and line 403):
$$\int_0^1 \mathcal{L} f_{uv}(y)\, G_{\gamma_{uv}}(x, y)\,dy
= -(f_{uv}(x) - f_{uu}(0)) + q_{\gamma_{uv}}(x)\,(f_{vv}(0) - f_{uu}(0)).$$ -/
theorem integral_edgeGenerator_mul_wfGreen (gamma : V → V → ℝ) (f : GeneratorDomainFun V)
    {u v : V} (huv : u ≠ v) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    (∫ y in (0 : ℝ)..1, edgeGeneratorOnInterval gamma f u v y * wfGreen (gamma u v) x y) =
      -(f.edge u v x - f.boundary u) +
        wfFixationProb (gamma u v) x * (f.boundary v - f.boundary u) := by
  set γ := gamma u v with hγ
  have hf'_cont : ContinuousOn (f.edgeDeriv u v) (Icc 0 1) := fun y hy ↦
    (f.hasDeriv_edgeDeriv u v huv y hy).continuousAt.continuousWithinAt
  have hf''_cont : ContinuousOn (f.edgeDeriv2 u v) (Icc 0 1) :=
    f.continuousOn_edgeDeriv2 u v huv
  let psiR : ℝ → ℝ := fun y ↦
    if γ = 0 then (1 - y) * f.edgeDeriv2 u v y
    else (1 - Real.exp (-2 * γ * (1 - y))) *
      (f.edgeDeriv u v y + (1 / (2 * γ)) * f.edgeDeriv2 u v y)
  let psiL : ℝ → ℝ := fun y ↦
    if γ = 0 then y * f.edgeDeriv2 u v y
    else (Real.exp (2 * γ * y) - 1) *
      (f.edgeDeriv u v y + (1 / (2 * γ)) * f.edgeDeriv2 u v y)
  have hpsiR_cont : ContinuousOn psiR (Icc x 1) := by
    by_cases hg : γ = 0
    · simp only [psiR, hg, ↓reduceIte]
      exact (continuousOn_const.sub continuousOn_id).mul
        (hf''_cont.mono (Icc_subset_Icc_left hx.1.le))
    · simp only [psiR, hg, ↓reduceIte]
      refine ContinuousOn.mul ?_ ((hf'_cont.mono (Icc_subset_Icc_left hx.1.le)).add
        (continuousOn_const.mul (hf''_cont.mono (Icc_subset_Icc_left hx.1.le))))
      exact (continuous_const.sub (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id)))).continuousOn
  have hpsiL_cont : ContinuousOn psiL (Icc 0 x) := by
    by_cases hg : γ = 0
    · simp only [psiL, hg, ↓reduceIte]
      exact continuousOn_id.mul (hf''_cont.mono (Icc_subset_Icc_right hx.2.le))
    · simp only [psiL, hg, ↓reduceIte]
      refine ContinuousOn.mul ?_ ((hf'_cont.mono (Icc_subset_Icc_right hx.2.le)).add
        (continuousOn_const.mul (hf''_cont.mono (Icc_subset_Icc_right hx.2.le))))
      exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
        continuous_const).continuousOn
  have hcongr_L_all : ∀ᵐ (y : ℝ) ∂volume, y ∈ uIoc 0 x →
      edgeGeneratorOnInterval gamma f u v y * wfGreen γ x y =
        (1 - wfFixationProb γ x) * psiL y := by
    have hnex : ∀ᵐ (y : ℝ) ∂volume, y ≠ x := ae_iff.mpr (by simp)
    filter_upwards [hnex] with y hyx hy
    rw [uIoc_of_le hx.1.le] at hy
    have hstep := edgeGenerator_mul_wfGreen_left (f' := f.edgeDeriv u v)
      (f'' := f.edgeDeriv2 u v) (gamma := γ) hy.1 (lt_of_le_of_ne hy.2 hyx) hx.2
    dsimp only [edgeGeneratorOnInterval, psiL]
    rw [← hγ]
    by_cases hg : γ = 0
    · simp only [hg, ↓reduceIte, wfFixationProb_zero_param] at hstep ⊢
      exact hstep
    · simp only [hg, ↓reduceIte] at hstep ⊢
      exact hstep
  have hcongr_R_all : ∀ᵐ (y : ℝ) ∂volume, y ∈ uIoc x 1 →
      edgeGeneratorOnInterval gamma f u v y * wfGreen γ x y =
        wfFixationProb γ x * psiR y := by
    have hne1 : ∀ᵐ (y : ℝ) ∂volume, y ≠ 1 := ae_iff.mpr (by simp)
    filter_upwards [hne1] with y hy1 hy
    rw [uIoc_of_le hx.2.le] at hy
    have hstep := edgeGenerator_mul_wfGreen_right (f' := f.edgeDeriv u v)
      (f'' := f.edgeDeriv2 u v) (gamma := γ) hx hy.1.le (lt_of_le_of_ne hy.2 hy1)
    dsimp only [edgeGeneratorOnInterval, psiR]
    rw [← hγ]
    by_cases hg : γ = 0
    · simp only [hg, ↓reduceIte, wfFixationProb_zero_param] at hstep ⊢
      exact hstep
    · simp only [hg, ↓reduceIte] at hstep ⊢
      exact hstep
  have hint_L : IntervalIntegrable
      (fun y ↦ edgeGeneratorOnInterval gamma f u v y * wfGreen γ x y) volume 0 x :=
    ((hpsiL_cont.intervalIntegrable_of_Icc hx.1.le).const_mul _).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr (hcongr_L_all.mono fun _ h hmem ↦ (h hmem).symm))
  have hint_R : IntervalIntegrable
      (fun y ↦ edgeGeneratorOnInterval gamma f u v y * wfGreen γ x y) volume x 1 :=
    ((hpsiR_cont.intervalIntegrable_of_Icc hx.2.le).const_mul _).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr (hcongr_R_all.mono fun _ h hmem ↦ (h hmem).symm))
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_L hint_R]
  have heq_L : (∫ y in (0 : ℝ)..x, edgeGeneratorOnInterval gamma f u v y * wfGreen γ x y) =
      (1 - wfFixationProb γ x) * ∫ y in (0 : ℝ)..x, psiL y := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr_ae hcongr_L_all
  have heq_R : (∫ y in x..1, edgeGeneratorOnInterval gamma f u v y * wfGreen γ x y) =
      wfFixationProb γ x * ∫ y in x..1, psiR y := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr_ae hcongr_R_all
  have hftc_R : (∫ y in x..1, psiR y) =
      (if γ = 0 then f.edge u v 1 + (1 - 1) * f.edgeDeriv u v 1
        else f.edge u v 1 + ((1 - Real.exp (-2 * γ * (1 - 1))) / (2 * γ)) * f.edgeDeriv u v 1) -
      (if γ = 0 then f.edge u v x + (1 - x) * f.edgeDeriv u v x
        else f.edge u v x + ((1 - Real.exp (-2 * γ * (1 - x))) / (2 * γ)) * f.edgeDeriv u v x) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y hy ↦ by
        rw [uIcc_of_le hx.2.le] at hy
        have hy01 : y ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le.trans hy.1, hy.2⟩
        exact hasDerivAt_antiderivRight (f.hasDeriv_edge u v huv y hy01)
          (f.hasDeriv_edgeDeriv u v huv y hy01))
      (hpsiR_cont.intervalIntegrable_of_Icc hx.2.le)
  have hftc_L : (∫ y in (0 : ℝ)..x, psiL y) =
      (if γ = 0 then -f.edge u v x + x * f.edgeDeriv u v x
        else -f.edge u v x + ((Real.exp (2 * γ * x) - 1) / (2 * γ)) * f.edgeDeriv u v x) -
      (if γ = 0 then -f.edge u v 0 + 0 * f.edgeDeriv u v 0
        else -f.edge u v 0 + ((Real.exp (2 * γ * 0) - 1) / (2 * γ)) * f.edgeDeriv u v 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y hy ↦ by
        rw [uIcc_of_le hx.1.le] at hy
        have hy01 : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1, hy.2.trans hx.2.le⟩
        exact hasDerivAt_antiderivLeft (f.hasDeriv_edge u v huv y hy01)
          (f.hasDeriv_edgeDeriv u v huv y hy01))
      (hpsiL_cont.intervalIntegrable_of_Icc hx.1.le)
  rw [heq_L, heq_R, hftc_L, hftc_R, f.edge_zero u v huv, f.edge_one u v huv]
  by_cases hg : γ = 0
  · simp only [hg, ↓reduceIte, wfFixationProb_zero_param]
    ring
  · simp only [hg, ↓reduceIte, sub_self, mul_zero, Real.exp_zero, zero_div, zero_mul, add_zero]
    rw [wfFixationProb_of_ne_zero hg]
    have hden : 1 - Real.exp (-2 * γ) ≠ 0 := by
      intro heq
      have hexp : Real.exp (-2 * γ) = Real.exp 0 := by linarith [Real.exp_zero]
      exact hg (by linarith [Real.exp_injective hexp])
    have h2g : 2 * γ ≠ 0 := mul_ne_zero two_ne_zero hg
    have hexp1 : Real.exp (-2 * γ) * Real.exp (2 * γ * x) = Real.exp (-2 * γ * (1 - x)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp2 : Real.exp (-2 * γ * x) * Real.exp (2 * γ * x) = 1 := by
      rw [← Real.exp_add]; simp
    have hcancel :
        ((1 - Real.exp (-2 * γ * x)) / (1 - Real.exp (-2 * γ))) *
          ((1 - Real.exp (-2 * γ * (1 - x))) / (2 * γ)) =
        (1 - (1 - Real.exp (-2 * γ * x)) / (1 - Real.exp (-2 * γ))) *
          ((Real.exp (2 * γ * x) - 1) / (2 * γ)) := by
      rw [one_sub_div hden, div_mul_div_comm, div_mul_div_comm,
        div_eq_div_iff (mul_ne_zero hden h2g) (mul_ne_zero hden h2g)]
      calc
        (1 - Real.exp (-2 * γ * x)) * (1 - Real.exp (-2 * γ * (1 - x))) *
            ((1 - Real.exp (-2 * γ)) * (2 * γ))
            = (1 - Real.exp (-2 * γ * x) - Real.exp (-2 * γ * (1 - x)) +
                Real.exp (-2 * γ * x) * Real.exp (-2 * γ * (1 - x))) *
                ((1 - Real.exp (-2 * γ)) * (2 * γ)) := by ring
        _ = (1 - Real.exp (-2 * γ * x) - Real.exp (-2 * γ) * Real.exp (2 * γ * x) +
              Real.exp (-2 * γ) * (Real.exp (-2 * γ * x) * Real.exp (2 * γ * x))) *
              ((1 - Real.exp (-2 * γ)) * (2 * γ)) := by
            rw [← hexp1]; ring
        _ = (1 - Real.exp (-2 * γ * x) - Real.exp (-2 * γ) * Real.exp (2 * γ * x) +
              Real.exp (-2 * γ)) * ((1 - Real.exp (-2 * γ)) * (2 * γ)) := by
            rw [hexp2, mul_one]
        _ = (Real.exp (-2 * γ * x) * Real.exp (2 * γ * x) - Real.exp (-2 * γ * x) -
              Real.exp (-2 * γ) * Real.exp (2 * γ * x) + Real.exp (-2 * γ)) *
              ((1 - Real.exp (-2 * γ)) * (2 * γ)) := by
            rw [hexp2]
        _ = (1 - Real.exp (-2 * γ) - (1 - Real.exp (-2 * γ * x))) *
              (Real.exp (2 * γ * x) - 1) * ((1 - Real.exp (-2 * γ)) * (2 * γ)) := by
            ring
    calc
      (1 - (1 - Real.exp (-2 * γ * x)) / (1 - Real.exp (-2 * γ))) *
          (-f.edge u v x + ((Real.exp (2 * γ * x) - 1) / (2 * γ)) * f.edgeDeriv u v x -
            -f.boundary u) +
        ((1 - Real.exp (-2 * γ * x)) / (1 - Real.exp (-2 * γ))) *
          (f.boundary v -
            (f.edge u v x + ((1 - Real.exp (-2 * γ * (1 - x))) / (2 * γ)) * f.edgeDeriv u v x))
          = (1 - (1 - Real.exp (-2 * γ * x)) / (1 - Real.exp (-2 * γ))) *
              (f.boundary u - f.edge u v x) +
            ((1 - Real.exp (-2 * γ * x)) / (1 - Real.exp (-2 * γ))) *
              (f.boundary v - f.edge u v x) +
            f.edgeDeriv u v x *
              ((1 - (1 - Real.exp (-2 * γ * x)) / (1 - Real.exp (-2 * γ))) *
                ((Real.exp (2 * γ * x) - 1) / (2 * γ)) -
              ((1 - Real.exp (-2 * γ * x)) / (1 - Real.exp (-2 * γ))) *
                ((1 - Real.exp (-2 * γ * (1 - x))) / (2 * γ))) := by ring
      _ = -(f.edge u v x - f.boundary u) +
            ((1 - Real.exp (-2 * γ * x)) / (1 - Real.exp (-2 * γ))) *
              (f.boundary v - f.boundary u) := by
          rw [hcancel, sub_self, mul_zero, add_zero]
          ring

end GreenGeneratorDuality

section StationaryMeasure

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Stationary boundary probability $\mu(u, u, 0) = \eta_u^x / \Omega(x)$
(Theorem 1, line 342). -/
@[expose] noncomputable def stationaryBoundaryProb (lam gamma : V → V → ℝ) (eta : V → ℝ)
    (x : ℝ) (u : V) : ℝ :=
  eta u / stationaryNorm lam gamma eta x

/-- Stationary interior density $\mu(u, v, y) = G(\nu^x, (u, v, y)) / \Omega(x)$
(Theorem 1, line 344). -/
@[expose] noncomputable def stationaryInteriorDensity (lam gamma : V → V → ℝ) (eta : V → ℝ)
    (x : ℝ) (u v : V) (y : ℝ) : ℝ :=
  greenDensity lam gamma eta x u v y / stationaryNorm lam gamma eta x

/-- Total probability mass of the stationary measure $\mu$ on $D = \partial D \cup D^\circ$
equals $1$. -/
theorem stationary_total_mass_eq_one {lam gamma : V → V → ℝ} {eta : V → ℝ} {x : ℝ}
    (hlam : ∀ u v, 0 ≤ lam u v) (hdb : IsBoundaryDetailedBalance lam gamma x eta)
    (hx : x ∈ Ioo 0 1) :
    (∑ u : V, stationaryBoundaryProb lam gamma eta x u) +
      (∑ u : V, ∑ v ∈ Finset.univ.erase u,
        ∫ y in (0 : ℝ)..1, stationaryInteriorDensity lam gamma eta x u v y) = 1 := by
  have hΩ : stationaryNorm lam gamma eta x ≠ 0 :=
    (stationaryNorm_pos hlam hdb.nonneg hx).ne'
  simp only [stationaryBoundaryProb, stationaryInteriorDensity,
    intervalIntegral.integral_div, ← Finset.sum_div, ← add_div]
  rw [hdb.sum_one]
  exact div_self hΩ

/-- Directed-edge contribution $\int_{D_{e_{uv}}} \mathcal{L} f(z)\,\mu(dz)$ to the global
stationary balance equation (`eq:generator_stat`, lines 354–358). -/
noncomputable def edgeGeneratorFlux (lam gamma : V → V → ℝ) (eta : V → ℝ) (x : ℝ)
    (f : GeneratorDomainFun V) (u v : V) : ℝ :=
  (eta u * lam u v / stationaryNorm lam gamma eta x) * (f.edge u v x - f.boundary u) +
    ∫ y in (0 : ℝ)..1,
      edgeGeneratorOnInterval gamma f u v y * stationaryInteriorDensity lam gamma eta x u v y

/-- Decomposition of the full generator expectation $\int_D \mathcal{L} f(z)\,\mu(dz)$ into
the sum of directed-edge fluxes over all ordered pairs $(u, v)$ with $u \ne v$. -/
theorem stationary_generator_integral_eq_sum_flux (lam gamma : V → V → ℝ) (eta : V → ℝ) (x : ℝ)
    (f : GeneratorDomainFun V) :
    (∑ u : V, stationaryBoundaryProb lam gamma eta x u *
        graphGenerator lam gamma x f (boundaryPoint u)) +
      (∑ u : V, ∑ v ∈ Finset.univ.erase u,
        ∫ y in (0 : ℝ)..1,
          edgeGeneratorOnInterval gamma f u v y * stationaryInteriorDensity lam gamma eta x u v y) =
      ∑ u : V, ∑ v ∈ Finset.univ.erase u, edgeGeneratorFlux lam gamma eta x f u v := by
  simp only [edgeGeneratorFlux, Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [graphGenerator_boundary, stationaryBoundaryProb, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  ring

/-- **Theorem 1 (`thm:stationary`), Edge-reversibility**: under boundary detailed balance
(`def:detailed_balance`), the measure $\mu$ satisfies the detailed-balance edge equations
$\int_{D_{e_{uv}}} \mathcal{L} f(z)\,\mu(dz) + \int_{D_{e_{vu}}} \mathcal{L} f(z)\,\mu(dz) = 0$
for every pair of opposite directed edges $e_{uv}, e_{vu}$ and every $f \in \mathcal{F}$. -/
theorem stationary_edge_reversible {lam gamma : V → V → ℝ} {eta : V → ℝ} {x : ℝ}
    (hdb : IsBoundaryDetailedBalance lam gamma x eta) (hx : x ∈ Ioo 0 1)
    (f : GeneratorDomainFun V) {u v : V} (huv : u ≠ v) :
    edgeGeneratorFlux lam gamma eta x f u v + edgeGeneratorFlux lam gamma eta x f v u = 0 := by
  have heval (a b : V) (hab : a ≠ b) :
      edgeGeneratorFlux lam gamma eta x f a b =
        (eta a * lam a b * wfFixationProb (gamma a b) x * (f.boundary b - f.boundary a)) /
          stationaryNorm lam gamma eta x := by
    simp only [edgeGeneratorFlux, stationaryInteriorDensity, greenDensity, jumpWeight, hab,
      ↓reduceIte]
    have hmul : (fun y ↦ edgeGeneratorOnInterval gamma f a b y *
        (eta a * lam a b * wfGreen (gamma a b) x y / stationaryNorm lam gamma eta x)) =
        (fun y ↦ (eta a * lam a b / stationaryNorm lam gamma eta x) *
          (edgeGeneratorOnInterval gamma f a b y * wfGreen (gamma a b) x y)) := by
      ext y; ring
    rw [hmul, intervalIntegral.integral_const_mul,
      integral_edgeGenerator_mul_wfGreen gamma f hab hx]
    ring
  rw [heval u v huv, heval v u (Ne.symm huv), hdb.balance_raw huv]
  ring

/-- **Theorem 1 (`thm:stationary`), Stationarity**: the edge-reversible measure $\mu$ is a
stationary distribution for the Wright-Fisher graph process, satisfying
$\int_D \mathcal{L} f(z)\,\mu(dz) = 0$ for every $f \in \mathcal{F}$. -/
theorem stationary_generator_integral_eq_zero {lam gamma : V → V → ℝ} {eta : V → ℝ} {x : ℝ}
    (hdb : IsBoundaryDetailedBalance lam gamma x eta) (hx : x ∈ Ioo 0 1)
    (f : GeneratorDomainFun V) :
    (∑ u : V, stationaryBoundaryProb lam gamma eta x u *
        graphGenerator lam gamma x f (boundaryPoint u)) +
      (∑ u : V, ∑ v ∈ Finset.univ.erase u,
        ∫ y in (0 : ℝ)..1,
          edgeGeneratorOnInterval gamma f u v y * stationaryInteriorDensity lam gamma eta x u v y) =
      0 := by
  rw [stationary_generator_integral_eq_sum_flux]
  set F : V → V → ℝ := fun u v ↦ if u = v then 0 else edgeGeneratorFlux lam gamma eta x f u v
  have hsum : ∑ u : V, ∑ v ∈ Finset.univ.erase u, edgeGeneratorFlux lam gamma eta x f u v =
      ∑ u : V, ∑ v : V, F u v := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
    simp only [F, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have huv : u ≠ v := (Finset.ne_of_mem_erase hv).symm
    simp [huv]
  rw [hsum]
  have hdouble : 2 * (∑ u : V, ∑ v : V, F u v) = 0 := by
    calc
      2 * (∑ u : V, ∑ v : V, F u v)
          = (∑ u : V, ∑ v : V, F u v) + (∑ v : V, ∑ u : V, F u v) := by
            rw [Finset.sum_comm]; ring
      _ = ∑ u : V, ∑ v : V, (F u v + F v u) := by
            simp_rw [← Finset.sum_add_distrib]
      _ = 0 := by
            refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
            by_cases huv : u = v
            · subst huv; simp [F]
            · simp only [F, huv, Ne.symm huv, ↓reduceIte]
              exact stationary_edge_reversible hdb hx f huv
  linarith

end StationaryMeasure

section CanonicalMeasure

section EdgeEmbedding

variable {V : Type*}

/-- Measurable embedding of $(0, 1)$ into directed edge $e_{uv}$ of $D$, sending $y \in (0, 1)$
to $(u, v, y) \in D^\circ$ and points outside $(0, 1)$ to $(u, u, 0)$. -/
noncomputable def edgeEmbedding (u v : V) (huv : u ≠ v) (y : ℝ) : StateSpace V :=
  if hy : y ∈ Ioo (0 : ℝ) 1 then interiorPoint u v y huv hy else boundaryPoint u

@[simp]
lemma edgeEmbedding_of_mem {u v : V} (huv : u ≠ v) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    edgeEmbedding u v huv y = interiorPoint u v y huv hy := by simp [edgeEmbedding, hy]

/-- Measurability of the edge embedding into the graph state space $D$. -/
theorem measurable_edgeEmbedding [MeasurableSpace V] (u v : V) (huv : u ≠ v) :
    Measurable (edgeEmbedding u v huv) := by
  have hval : (fun y : ℝ ↦ (edgeEmbedding u v huv y).1) =
      fun y : ℝ ↦ if y ∈ Ioo (0 : ℝ) 1 then (u, v, y) else (u, u, (0 : ℝ)) :=
    funext fun y ↦ by by_cases hy : y ∈ Ioo (0 : ℝ) 1 <;> simp [edgeEmbedding, hy]
  have hm : Measurable (fun y : ℝ ↦ (edgeEmbedding u v huv y).1) := by
    rw [hval]
    exact Measurable.ite measurableSet_Ioo
      (measurable_const.prodMk (measurable_const.prodMk measurable_id)) measurable_const
  exact hm.subtype_mk

end EdgeEmbedding

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- First-jump exit measure $\nu^x$ on $D$, assigning mass $\eta_u^x \lambda_{uv}$ to each
interior entry point $(u, v, x) \in D^\circ$ with $u \ne v$. -/
noncomputable def firstJumpMeasure [MeasurableSpace V] (lam : V → V → ℝ) (eta : V → ℝ)
    {x : ℝ} (hx : x ∈ Ioo 0 1) : Measure (StateSpace V) :=
  ∑ u : V, ∑ v : V,
    if huv : u = v then 0
    else ENNReal.ofReal (eta u * lam u v) • Measure.dirac (interiorPoint u v x huv hx)

/-- Interior component of the stationary measure $\mu$ on directed edge $e_{uv}$, defined as the
pushforward along `edgeEmbedding` of Lebesgue measure on $(0, 1)$ with density
`stationaryInteriorDensity`. -/
noncomputable def edgeInteriorMeasure [MeasurableSpace V] (lam gamma : V → V → ℝ)
    (eta : V → ℝ) (x : ℝ) (u v : V) : Measure (StateSpace V) :=
  if huv : u = v then 0
  else Measure.map (edgeEmbedding u v huv)
    ((volume.restrict (Ioo (0 : ℝ) 1)).withDensity
      (fun y ↦ ENNReal.ofReal (stationaryInteriorDensity lam gamma eta x u v y)))

/-- Canonical stationary probability measure $\mu$ on $D = \partial D \cup D^\circ$, combining
discrete boundary masses $\mu(u, u, 0) = \eta_u^x / \Omega(x)$ with continuous edge densities
$G(\nu^x, (u, v, y)) / \Omega(x)\,dy$. -/
noncomputable def stationaryMeasure [MeasurableSpace V] (lam gamma : V → V → ℝ)
    (eta : V → ℝ) (x : ℝ) : Measure (StateSpace V) :=
  (∑ u : V, ENNReal.ofReal (stationaryBoundaryProb lam gamma eta x u) •
      Measure.dirac (boundaryPoint u)) +
    ∑ u : V, ∑ v ∈ Finset.univ.erase u, edgeInteriorMeasure lam gamma eta x u v

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) : (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, ih, Finset.sum_insert ha]

private lemma integrable_and_integral_finset_sum_measure {α ι : Type*} [MeasurableSpace α]
    {s : Finset ι} {μ : ι → Measure α} {g : α → ℝ} (h : ∀ i ∈ s, Integrable g (μ i)) :
    Integrable g (∑ i ∈ s, μ i) ∧ (∫ z, g z ∂(∑ i ∈ s, μ i)) = ∑ i ∈ s, ∫ z, g z ∂(μ i) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨by simp, by simp⟩
  | insert a s ha ih =>
    have ha' := h a (Finset.mem_insert_self a s)
    have hs' := ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨integrable_add_measure.mpr ⟨ha', hs'.1⟩,
      by rw [integral_add_measure ha' hs'.1, hs'.2]⟩

private lemma measurable_stationaryInteriorDensity (lam gamma : V → V → ℝ) (eta : V → ℝ)
    (x : ℝ) (u v : V) : Measurable (stationaryInteriorDensity lam gamma eta x u v) := by
  have hS : Measurable (wfScale (gamma u v)) :=
    (continuous_iff_continuousAt.mpr fun y ↦
      (hasDerivAt_wfScale (gamma u v) y).continuousAt).measurable
  have hm : Measurable (wfSpeed (gamma u v)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.div
      (measurable_id.mul (measurable_const.sub measurable_id))
  exact ((Measurable.ite measurableSet_Ici
    ((measurable_const.mul (measurable_const.sub hS)).mul hm)
    ((measurable_const.mul (hS.sub measurable_const)).mul hm)).const_mul _).div_const _

private lemma wfGreen_pos (gamma : ℝ) {x y : ℝ} (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1) :
    0 < wfGreen gamma x y := by
  have hS01 : 0 < wfScale gamma 1 := by simpa using strictMono_wfScale gamma zero_lt_one
  have hq0 : 0 < wfFixationProb gamma x := by
    rw [wfFixationProb_eq_scale_div]
    exact div_pos (by simpa using strictMono_wfScale gamma hx.1) hS01
  have hq1 : wfFixationProb gamma x < 1 := by
    rw [wfFixationProb_eq_scale_div, div_lt_one hS01]; exact strictMono_wfScale gamma hx.2
  by_cases hxy : x ≤ y
  · rw [wfGreen_eq_of_le hxy]
    exact mul_pos (mul_pos (mul_pos zero_lt_two hq0)
      (sub_pos.mpr (strictMono_wfScale gamma hy.2))) (wfSpeed_pos gamma hy.1 hy.2)
  · rw [wfGreen_eq_of_gt (not_le.mp hxy)]
    exact mul_pos (mul_pos (mul_pos zero_lt_two (sub_pos.mpr hq1))
      (sub_pos.mpr (strictMono_wfScale gamma hy.1))) (wfSpeed_pos gamma hy.1 hy.2)

private lemma stationaryInteriorDensity_nonneg {lam gamma : V → V → ℝ} {eta : V → ℝ} {x : ℝ}
    (hlam : ∀ u v, 0 ≤ lam u v) (heta : ∀ u, 0 ≤ eta u) (hx : x ∈ Ioo 0 1)
    (u v : V) {y : ℝ} (hy : y ∈ Ioo 0 1) : 0 ≤ stationaryInteriorDensity lam gamma eta x u v y := by
  unfold stationaryInteriorDensity greenDensity jumpWeight
  split_ifs
  · simp
  · exact div_nonneg (mul_nonneg (mul_nonneg (heta u) (hlam u v))
      (wfGreen_nonneg (gamma u v) ⟨hx.1.le, hx.2.le⟩ hy)) (stationaryNorm_pos hlam heta hx).le

/-- The total mass of the canonical stationary measure `stationaryMeasure` on $D$ equals $1$. -/
theorem stationaryMeasure_univ_eq_one [MeasurableSpace V]
    {lam gamma : V → V → ℝ} {eta : V → ℝ} {x : ℝ}
    (hlam : ∀ u v, 0 ≤ lam u v) (hdb : IsBoundaryDetailedBalance lam gamma x eta)
    (hx : x ∈ Ioo 0 1) : stationaryMeasure lam gamma eta x Set.univ = 1 := by
  have hbp : ∀ u : V, 0 ≤ stationaryBoundaryProb lam gamma eta x u := fun u ↦
    div_nonneg (hdb.nonneg u) (stationaryNorm_pos hlam hdb.nonneg hx).le
  have hnonneg_uv : ∀ u v : V,
      0 ≤ ∫ y in (0 : ℝ)..1, stationaryInteriorDensity lam gamma eta x u v y := fun u v ↦ by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_nonneg measurableSet_Ioo fun _ hy ↦
      stationaryInteriorDensity_nonneg hlam hdb.nonneg hx u v hy
  unfold stationaryMeasure
  rw [FunLike.coe_add, Pi.add_apply, measure_finset_sum_apply, measure_finset_sum_apply,
    ← ENNReal.ofReal_one, ← stationary_total_mass_eq_one hlam hdb hx,
    ENNReal.ofReal_add (Finset.sum_nonneg fun u _ ↦ hbp u)
      (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ hnonneg_uv u v),
    ENNReal.ofReal_sum_of_nonneg fun u _ ↦ hbp u,
    ENNReal.ofReal_sum_of_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ hnonneg_uv u v]
  congr 1
  · exact Finset.sum_congr rfl fun u _ ↦ by simp
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [measure_finset_sum_apply, ENNReal.ofReal_sum_of_nonneg fun v _ ↦ hnonneg_uv u v]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have huv : u ≠ v := (Finset.ne_of_mem_erase hv).symm
    simp only [edgeInteriorMeasure, huv, ↓reduceDIte]
    rw [Measure.map_apply (measurable_edgeEmbedding u v huv) MeasurableSet.univ,
      preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hint : IntegrableOn (stationaryInteriorDensity lam gamma eta x u v) (Ioo 0 1) :=
      ((((intervalIntegrable_wfGreen (gamma u v) hx).1).mono_set Ioo_subset_Ioc_self).const_mul
        (jumpWeight lam eta u v)).div_const (stationaryNorm lam gamma eta x)
    have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        stationaryInteriorDensity lam gamma eta x u v :=
      (ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall fun _ hy ↦
        stationaryInteriorDensity_nonneg hlam hdb.nonneg hx u v hy)
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

/-- The canonical stationary measure `stationaryMeasure` is a probability measure on
`StateSpace V`. -/
theorem isProbabilityMeasure_stationaryMeasure [MeasurableSpace V]
    {lam gamma : V → V → ℝ} {eta : V → ℝ} {x : ℝ}
    (hlam : ∀ u v, 0 ≤ lam u v) (hdb : IsBoundaryDetailedBalance lam gamma x eta)
    (hx : x ∈ Ioo 0 1) : IsProbabilityMeasure (stationaryMeasure lam gamma eta x) :=
  ⟨stationaryMeasure_univ_eq_one hlam hdb hx⟩

private lemma aestronglyMeasurable_edgeInteriorMeasure
    [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {lam gamma : V → V → ℝ} {eta : V → ℝ} {x : ℝ}
    (hlam : ∀ u v, 0 ≤ lam u v) (heta : ∀ u, 0 ≤ eta u) (hx : x ∈ Ioo 0 1)
    {u v : V} (huv : u ≠ v) {g : StateSpace V → ℝ}
    (hg : AEStronglyMeasurable
      (fun y ↦ g (edgeEmbedding u v huv y) * stationaryInteriorDensity lam gamma eta x u v y)
      (volume.restrict (Ioo 0 1))) :
    AEStronglyMeasurable g (edgeInteriorMeasure lam gamma eta x u v) := by
  set ρ := stationaryInteriorDensity lam gamma eta x u v with hρ_def
  by_cases hzero : eta u * lam u v = 0
  · have hρ0 : (fun y ↦ ENNReal.ofReal (stationaryInteriorDensity lam gamma eta x u v y)) = 0 := by
      ext y; simp [stationaryInteriorDensity, greenDensity, jumpWeight, huv, hzero]
    simp [edgeInteriorMeasure, huv, hρ0]
  · have hpos_w := lt_of_le_of_ne (mul_nonneg (heta u) (hlam u v)) (Ne.symm hzero)
    have hρm : AEStronglyMeasurable (fun y ↦ (ρ y)⁻¹) (volume.restrict (Ioo (0 : ℝ) 1)) :=
      (measurable_stationaryInteriorDensity lam gamma eta x u v).inv.aestronglyMeasurable
    have hcomp : AEStronglyMeasurable (g ∘ edgeEmbedding u v huv)
        (volume.restrict (Ioo (0 : ℝ) 1)) := by
      refine (hg.mul hρm).congr ((ae_restrict_iff' measurableSet_Ioo).mpr
        (Filter.Eventually.of_forall fun y hy ↦ ?_))
      have hρ_pos : 0 < ρ y := by
        simp only [hρ_def, stationaryInteriorDensity, greenDensity, jumpWeight, huv, ↓reduceIte]
        exact div_pos (mul_pos hpos_w (wfGreen_pos (gamma u v) hx hy))
          (stationaryNorm_pos hlam heta hx)
      simp [mul_inv_cancel_right₀ hρ_pos.ne']
    set h := hcomp.mk (g ∘ edgeEmbedding u v huv)
    let π : StateSpace V → ℝ := fun z ↦ z.1.2.2
    have hπ : Measurable π := measurable_snd.comp (measurable_snd.comp measurable_subtype_coe)
    refine ⟨h ∘ π, hcomp.stronglyMeasurable_mk.comp_measurable hπ, ?_⟩
    obtain ⟨M, hM_sub, hM_meas, hM_null⟩ := exists_measurable_superset_of_null hcomp.ae_eq_mk
    let S : Set (StateSpace V) :=
      {z : StateSpace V | z.1.1 = u ∧ z.1.2.1 = v ∧ z.1.2.2 ∈ Ioo (0 : ℝ) 1}
    have hS_meas : MeasurableSet S :=
      ((measurable_fst.comp measurable_subtype_coe) (MeasurableSet.singleton u)).inter
        (((measurable_fst.comp (measurable_snd.comp measurable_subtype_coe))
          (MeasurableSet.singleton v)).inter (hπ measurableSet_Ioo))
    let T : Set (StateSpace V) := Sᶜ ∪ (S ∩ π ⁻¹' M)
    have hsub : {z : StateSpace V | g z ≠ (h ∘ π) z} ⊆ T := fun z hz ↦ by
      by_cases hzS : z ∈ S
      · refine Or.inr ⟨hzS, hM_sub ?_⟩
        have hrec : edgeEmbedding u v huv (π z) = z := by
          rw [edgeEmbedding_of_mem huv hzS.2.2]
          exact Subtype.ext (Prod.ext hzS.1.symm (Prod.ext hzS.2.1.symm rfl))
        simpa [Function.comp_apply, hrec] using hz
      · exact Or.inl hzS
    have hpre : edgeEmbedding u v huv ⁻¹' T ∩ Ioo (0 : ℝ) 1 ⊆ M ∩ Ioo (0 : ℝ) 1 := by
      rintro y ⟨hyT, hyI⟩; refine ⟨?_, hyI⟩
      have hmemS : edgeEmbedding u v huv y ∈ S := by
        rw [edgeEmbedding_of_mem huv hyI]; exact ⟨rfl, rfl, hyI⟩
      rcases hyT with hnotS | ⟨_, hyM⟩
      · exact absurd hmemS hnotS
      · simpa [π, edgeEmbedding_of_mem huv hyI] using hyM
    have hvol_zero : (volume.restrict (Ioo (0 : ℝ) 1)) (edgeEmbedding u v huv ⁻¹' T) = 0 := by
      rw [Measure.restrict_apply' measurableSet_Ioo]
      exact measure_mono_null hpre (by rwa [← Measure.restrict_apply' measurableSet_Ioo])
    rw [Filter.EventuallyEq, ae_iff]; refine measure_mono_null hsub ?_
    simp only [edgeInteriorMeasure, huv, ↓reduceDIte]
    rw [Measure.map_apply (measurable_edgeEmbedding u v huv)
      (hS_meas.compl.union (hS_meas.inter (hπ hM_meas)))]
    exact withDensity_absolutelyContinuous _ _ hvol_zero

private lemma integrable_and_integral_edgeInteriorMeasure [MeasurableSpace V]
    [DiscreteMeasurableSpace V] {lam gamma : V → V → ℝ} {eta : V → ℝ} {x : ℝ}
    (hlam : ∀ u v, 0 ≤ lam u v) (heta : ∀ u, 0 ≤ eta u) (hx : x ∈ Ioo 0 1) {u v : V}
    (huv : u ≠ v) {g : StateSpace V → ℝ}
    (hg_int : IntegrableOn
      (fun y ↦ g (edgeEmbedding u v huv y) * stationaryInteriorDensity lam gamma eta x u v y)
      (Ioo 0 1)) :
    Integrable g (edgeInteriorMeasure lam gamma eta x u v) ∧
      (∫ z, g z ∂(edgeInteriorMeasure lam gamma eta x u v)) = ∫ y in (0 : ℝ)..1,
        g (edgeEmbedding u v huv y) * stationaryInteriorDensity lam gamma eta x u v y := by
  have hg_meas := aestronglyMeasurable_edgeInteriorMeasure hlam heta hx huv
    hg_int.aestronglyMeasurable
  have hρ_meas : Measurable
      (fun y ↦ ENNReal.ofReal (stationaryInteriorDensity lam gamma eta x u v y)) :=
    ENNReal.measurable_ofReal.comp (measurable_stationaryInteriorDensity lam gamma eta x u v)
  have hρ_lt : ∀ᵐ y ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      ENNReal.ofReal (stationaryInteriorDensity lam gamma eta x u v y) < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  simp only [edgeInteriorMeasure, huv, ↓reduceDIte] at hg_meas ⊢
  refine ⟨?_, ?_⟩
  · rw [integrable_map_measure hg_meas (measurable_edgeEmbedding u v huv).aemeasurable,
      integrable_withDensity_iff hρ_meas hρ_lt]
    refine hg_int.congr ((ae_restrict_iff' measurableSet_Ioo).mpr
      (Filter.Eventually.of_forall fun y hy ↦ by
        simp [Function.comp_apply,
          ENNReal.toReal_ofReal (stationaryInteriorDensity_nonneg hlam heta hx u v hy)]))
  · rw [integral_map (measurable_edgeEmbedding u v huv).aemeasurable hg_meas,
      integral_withDensity_eq_integral_toReal_smul hρ_meas hρ_lt,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ by
      rw [ENNReal.toReal_ofReal (stationaryInteriorDensity_nonneg hlam heta hx u v hy),
        smul_eq_mul, mul_comm]

/-- Decomposition of $\int_D g(z)\,\mu(dz)$ with respect to `stationaryMeasure` into the discrete
boundary sum and directed-edge integrals. -/
theorem integral_stationaryMeasure_eq [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {lam gamma : V → V → ℝ} {eta : V → ℝ} {x : ℝ}
    (hlam : ∀ u v, 0 ≤ lam u v) (heta : ∀ u, 0 ≤ eta u) (hx : x ∈ Ioo 0 1) {g : StateSpace V → ℝ}
    (hg_int : ∀ u v (huv : u ≠ v), IntegrableOn
      (fun y ↦ g (edgeEmbedding u v huv y) * stationaryInteriorDensity lam gamma eta x u v y)
      (Ioo 0 1)) :
    (∫ z, g z ∂(stationaryMeasure lam gamma eta x)) =
      (∑ u : V, stationaryBoundaryProb lam gamma eta x u * g (boundaryPoint u)) +
        ∑ u : V, ∑ v : V, if huv : u = v then 0 else ∫ y in (0 : ℝ)..1,
          g (edgeEmbedding u v huv y) * stationaryInteriorDensity lam gamma eta x u v y := by
  have hb := integrable_and_integral_finset_sum_measure (s := (Finset.univ : Finset V))
    (μ := fun u ↦ ENNReal.ofReal (stationaryBoundaryProb lam gamma eta x u) •
      Measure.dirac (boundaryPoint u)) (g := g)
    fun u _ ↦ (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hi_u := fun u : V ↦ integrable_and_integral_finset_sum_measure
    (s := Finset.univ.erase u) (μ := edgeInteriorMeasure lam gamma eta x u) (g := g) fun v hv ↦
      (integrable_and_integral_edgeInteriorMeasure hlam heta hx
        (Finset.ne_of_mem_erase hv).symm (hg_int u v (Finset.ne_of_mem_erase hv).symm)).1
  have hi := integrable_and_integral_finset_sum_measure (s := (Finset.univ : Finset V))
    (g := g) fun u _ ↦ (hi_u u).1
  unfold stationaryMeasure
  rw [integral_add_measure hb.1 hi.1, hb.2, hi.2]
  congr 1
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hbp : 0 ≤ stationaryBoundaryProb lam gamma eta x u :=
      div_nonneg (heta u) (stationaryNorm_pos hlam heta hx).le
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hbp, smul_eq_mul]
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [(hi_u u).2, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
    simp only [↓reduceDIte, zero_add]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have huv : u ≠ v := (Finset.ne_of_mem_erase hv).symm
    simp only [huv, ↓reduceDIte]
    exact (integrable_and_integral_edgeInteriorMeasure hlam heta hx huv (hg_int u v huv)).2

/-- **Theorem 1 (`thm:stationary`), Canonical Bochner-integral stationarity**: for every
$f \in \mathcal{F}$, $\int_D \mathcal{L} f(z)\,\mu(dz) = 0$ with respect to `stationaryMeasure`. -/
theorem integral_graphGenerator_stationaryMeasure_eq_zero [MeasurableSpace V]
    [DiscreteMeasurableSpace V] {lam gamma : V → V → ℝ} {eta : V → ℝ} {x : ℝ}
    (hlam : ∀ u v, 0 ≤ lam u v) (hdb : IsBoundaryDetailedBalance lam gamma x eta)
    (hx : x ∈ Ioo 0 1) (f : GeneratorDomainFun V) :
    (∫ z, graphGenerator lam gamma x f z ∂(stationaryMeasure lam gamma eta x)) = 0 := by
  have hg_int : ∀ u v (huv : u ≠ v), IntegrableOn
      (fun y ↦ graphGenerator lam gamma x f (edgeEmbedding u v huv y) *
        stationaryInteriorDensity lam gamma eta x u v y) (Ioo 0 1) := by
    intro u v huv
    have hf'_cont : ContinuousOn (f.edgeDeriv u v) (Icc 0 1) := fun y hy ↦
      (f.hasDeriv_edgeDeriv u v huv y hy).continuousAt.continuousWithinAt
    have hL_cont : ContinuousOn (edgeGeneratorOnInterval gamma f u v) (Icc 0 1) :=
      ((((continuousOn_const.mul continuousOn_id).mul
          (continuousOn_const.sub continuousOn_id)).mul hf'_cont).add
        (((continuousOn_const.mul continuousOn_id).mul
          (continuousOn_const.sub continuousOn_id)).mul (f.continuousOn_edgeDeriv2 u v huv)))
    have hcont : ContinuousOn
        (fun y ↦ edgeGeneratorOnInterval gamma f u v y *
          (jumpWeight lam eta u v * wfGreenCont (gamma u v) x y /
            stationaryNorm lam gamma eta x)) (Icc 0 1) :=
      hL_cont.mul ((continuousOn_const.mul (continuousOn_wfGreenCont (gamma u v) hx)).div_const _)
    refine (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun (fun y hy ↦ ?_)
      measurableSet_Ioo
    rw [edgeEmbedding_of_mem huv hy, graphGenerator_interior]
    unfold stationaryInteriorDensity greenDensity
    by_cases hxy : x ≤ y
    · simp only [wfGreenCont, hxy, ↓reduceIte, wfGreenRightExt_eq_wfGreen hx.1 hxy hy.2]
    · simp only [wfGreenCont, hxy, ↓reduceIte,
        wfGreenLeftExt_eq_wfGreen hy.1 (le_of_not_ge hxy) hx.2]
  rw [integral_stationaryMeasure_eq hlam hdb.nonneg hx hg_int]
  refine Eq.trans ?_ (stationary_generator_integral_eq_zero hdb hx f)
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
  simp only [↓reduceDIte, zero_add]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have huv : u ≠ v := (Finset.ne_of_mem_erase hv).symm
  simp only [huv, ↓reduceDIte]
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ by
    rw [edgeEmbedding_of_mem huv hy, graphGenerator_interior]

/-- Total mass of the first-jump measure $\nu^x$ on $D$:
$\nu^x(D) = \sum_{u \ne v} \eta_u^x \lambda_{uv}$. -/
theorem firstJumpMeasure_univ [MeasurableSpace V]
    {lam : V → V → ℝ} {eta : V → ℝ} (hlam : ∀ u v, 0 ≤ lam u v) (heta : ∀ u, 0 ≤ eta u)
    {x : ℝ} (hx : x ∈ Ioo 0 1) :
    firstJumpMeasure lam eta hx Set.univ =
      ENNReal.ofReal (∑ u : V, ∑ v : V, if u = v then 0 else eta u * lam u v) := by
  unfold firstJumpMeasure
  rw [measure_finset_sum_apply, ENNReal.ofReal_sum_of_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦
    by split_ifs <;> [exact le_rfl; exact mul_nonneg (heta u) (hlam u v)]]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [measure_finset_sum_apply, ENNReal.ofReal_sum_of_nonneg fun v _ ↦
    by split_ifs <;> [exact le_rfl; exact mul_nonneg (heta u) (hlam u v)]]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases huv : u = v
  · simp [huv]
  · simp [huv]

/-- Integral representation $\int_D g(z)\,\nu^x(dz) = \sum_{u \ne v} \eta_u^x \lambda_{uv}
g(u, v, x)$ of the first-jump measure (`def:nu`, line 292). -/
theorem integral_firstJumpMeasure_eq [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {lam : V → V → ℝ} {eta : V → ℝ} (hlam : ∀ u v, 0 ≤ lam u v) (heta : ∀ u, 0 ≤ eta u)
    {x : ℝ} (hx : x ∈ Ioo 0 1) (g : StateSpace V → ℝ) :
    (∫ z, g z ∂(firstJumpMeasure lam eta hx)) =
      ∑ u : V, ∑ v : V,
        if huv : u = v then 0 else eta u * lam u v * g (interiorPoint u v x huv hx) := by
  have hint_uv : ∀ u v : V, Integrable g
      (if huv : u = v then (0 : Measure (StateSpace V))
        else ENNReal.ofReal (eta u * lam u v) • Measure.dirac (interiorPoint u v x huv hx)) := by
    intro u v
    by_cases huv : u = v
    · simp [huv]
    · simp only [huv, ↓reduceDIte]
      exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hint_u : ∀ u : V, Integrable g
      (∑ v : V, if huv : u = v then (0 : Measure (StateSpace V))
        else ENNReal.ofReal (eta u * lam u v) • Measure.dirac (interiorPoint u v x huv hx)) :=
    fun u ↦ (integrable_and_integral_finset_sum_measure (s := Finset.univ)
      fun v _ ↦ hint_uv u v).1
  have hsum := (integrable_and_integral_finset_sum_measure (s := Finset.univ)
    (μ := fun u : V ↦ ∑ v : V, if huv : u = v then (0 : Measure (StateSpace V))
      else ENNReal.ofReal (eta u * lam u v) • Measure.dirac (interiorPoint u v x huv hx))
    (g := g) fun u _ ↦ hint_u u).2
  unfold firstJumpMeasure
  rw [hsum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [(integrable_and_integral_finset_sum_measure (s := Finset.univ)
    fun v _ ↦ hint_uv u v).2]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases huv : u = v
  · simp [huv]
  · simp only [huv, ↓reduceDIte]
    rw [integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal (mul_nonneg (heta u) (hlam u v)), smul_eq_mul]

end CanonicalMeasure

end Papers.arxiv_2302_07542
