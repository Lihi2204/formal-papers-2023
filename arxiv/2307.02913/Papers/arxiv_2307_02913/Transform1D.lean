module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic Phillips, Charles Matthews,
   Benedict Leimkuhler, "Numerical Methods with Coordinate Transforms for Efficient Brownian
   Dynamics Simulations", arXiv:2307.02913, https://arxiv.org/abs/2307.02913. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Birkhoff.FlowErgodic.ErgodicTheorem
public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
public import Papers.arxiv_2307_02913.Defs

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# One-Dimensional Coordinate Symmetry, Lamperti Transform, and Invariant Measures

Formalizes, under standard Lean axioms, one-dimensional coordinate transformational symmetry,
the 1D Lamperti specialization, phase-space ergodic averages, invariant-density transformation,
and discrete counting-formula reweighting for `arXiv:2307.02913`.

## Main declarations

* `Papers.arxiv_2307_02913.bdDrift1D_coordTransform1D`,
  `Papers.arxiv_2307_02913.bdGenerator1D_comp_coordTransform1D`,
  `Papers.arxiv_2307_02913.isItoProcess_comp_coordTransform1D`,
  `Papers.arxiv_2307_02913.isMartingaleProblemSolution_comp_coordTransform1D_iff`:
  coordinate transformational symmetry, together with erratum witnesses
  `erratum_lamperti1D_bounded_image` and
  `erratum_coordTransformDiffusion1D_vanishes_at_critical_point`.
* `Papers.arxiv_2307_02913.deriv_bdLampertiMap1D`,
  `Papers.arxiv_2307_02913.coordTransformDiffusion1D_bdLampertiMap1D`,
  `Papers.arxiv_2307_02913.coordTransformPotential1D_bdLampertiMap1D`,
  `Papers.arxiv_2307_02913.bdGenerator1D_comp_bdLampertiMap1D`,
  `Papers.arxiv_2307_02913.isItoProcess_comp_bdLampertiMap1D`,
  `Papers.arxiv_2307_02913.isMartingaleProblemSolution_comp_bdLampertiMap1D_iff`,
  `Papers.arxiv_2307_02913.bdLampertiMap1D_shift`: 1D Lamperti specialization, bridge to
  `ProbabilityTheory.lampertiTransform`, and anchor `x₀`-translation invariance.
* `Papers.arxiv_2307_02913.gibbsPartition_coordTransform1D`,
  `Papers.arxiv_2307_02913.integral_bdGibbsMeasure1D_coordTransform1D`,
  `Papers.arxiv_2307_02913.ae_tendsto_flowBirkhoffAverage_bdLamperti1D`:
  partition-function equality `Z = Ẑ`, expectation invariance, and ergodic transfer.
* `Papers.arxiv_2307_02913.bdGibbsDensity1D_coordTransform1D`,
  `Papers.arxiv_2307_02913.bdGibbsDensity1D_bdLamperti1D`,
  `Papers.arxiv_2307_02913.erratum_invariantLamperti_swapped_argument`,
  `Papers.arxiv_2307_02913.erratum_invariantLamperti_missing_abs`,
  `Papers.arxiv_2307_02913.ae_tendsto_countingAverage_bdLamperti1D`:
  repaired invariant-density law, counterexamples to the printed formula, and discrete
  counting-formula convergence.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.02913`):
* Section `sec:OneDimensionTransforms` (L171–221): Equations `eqn:lamperti1DPotentialAndD`,
  `eqn:Lamperti1DIntegral`, `eqn:1DLampertiTransform`, `eqn:1DLampertiErgodicTheorem`, and
  `reweightingLamperti`, plus anchor-shift remark at L206.
* Appendix `appdx:Proofs` (L1062–1146): `thm:transformationalSymmetry`, `thm:LampertiPhaseSpace1D`,
  and `thm:InvariantLamperti`.

## Formalization Notes

1. `thm:transformationalSymmetry` (L179–186, L1062–1082): states "continuous coordinate
   transform" and implicitly assumes `Set.range y = ℝ` (plus a stray `dt` inside `d/dx` at
   L1076). In fact Itô transfer requires `y ∈ C²` and `y' ≠ 0`, and `Set.range y` need not be
   `ℝ` even for smooth `D ≥ 1`, as witnessed by `D(x) = (1 + x^2)^2` (`y = arctan` has range
   `(-π/2, π/2)`, whereas `D(x) = 1 + x^2` yields `arsinh` onto `ℝ`).
2. `thm:InvariantLamperti` (L214, L1128–1146): prints `ρ(x) = ρ̂(x(y)) dy/dx`, swapping `y(x)`
   to `x(y)` and omitting `|·|` for decreasing diffeomorphisms; both flaws are disproved and
   the repaired identity `ρ(z) = ρ̂(y(z)) * |deriv y z|` is proved.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped BigOperators NNReal ENNReal Topology

namespace Papers.arxiv_2307_02913

/-! ### 1. Coordinate Transformational Symmetry (`thm:transformationalSymmetry`) -/

section TransformationalSymmetry

private lemma injective_of_deriv_ne_zero {y : ℝ → ℝ} (hy : Continuous y)
    (hy' : ∀ z, deriv y z ≠ 0) : Function.Injective y := fun a b hab ↦ by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨c, _, hc⟩ := exists_deriv_eq_zero h hy.continuousOn hab
    exact hy' c hc
  · obtain ⟨c, _, hc⟩ := exists_deriv_eq_zero h hy.continuousOn hab.symm
    exact hy' c hc

private lemma hasDerivAt_inv_of_comp {y x : ℝ → ℝ} (hy : ContDiff ℝ 1 y) {z : ℝ}
    (hy' : deriv y z ≠ 0) (hxy : ∀ w, x (y w) = w) : HasDerivAt x (deriv y z)⁻¹ (y z) :=
  ((hy.hasStrictDerivAt (x := z) one_ne_zero).to_local_left_inverse hy'
    (Eventually.of_forall hxy)).hasDerivAt

private lemma contDiff_inv_of_comp {y x : ℝ → ℝ} (hy : ContDiff ℝ 2 y)
    (hy' : ∀ z, deriv y z ≠ 0) (hxy : ∀ z, x (y z) = z) (hyx : ∀ u, y (x u) = u) :
    ContDiff ℝ 2 x := by
  have hd_at : ∀ u, HasDerivAt x (deriv y (x u))⁻¹ u := fun u ↦ by
    simpa only [hyx u] using hasDerivAt_inv_of_comp (hy.of_le one_le_two) (hy' (x u)) hxy
  have hdiff : Differentiable ℝ x := fun u ↦ (hd_at u).differentiableAt
  have hd1 : deriv x = fun u ↦ (deriv y (x u))⁻¹ := funext fun u ↦ (hd_at u).deriv
  have hy_d1 : ContDiff ℝ 1 (deriv y) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv] at hy
    exact hy.2.2
  have hx_c1 : ContDiff ℝ 1 x := contDiff_one_iff_deriv.mpr
    ⟨hdiff, hd1 ▸ ((hy_d1.continuous.comp hdiff.continuous).inv₀ fun u ↦ hy' (x u))⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨hdiff, by simp, hd1 ▸ (hy_d1.comp hx_c1).inv fun u ↦ hy' (x u)⟩

private lemma deriv_comp_contDiffAt {g y : ℝ → ℝ} (hy : ContDiff ℝ 2 y) {z : ℝ}
    (hg : ContDiffAt ℝ 2 g (y z)) :
    deriv (g ∘ y) z = deriv g (y z) * deriv y z ∧
      deriv (deriv (g ∘ y)) z =
        deriv (deriv g) (y z) * deriv y z ^ 2 + deriv g (y z) * deriv (deriv y) z := by
  obtain ⟨u, hu, hgu⟩ := hg.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨s, hsu, hs_open, hzs⟩ := mem_nhds_iff.mp hu
  have hgs : ContDiffOn ℝ 2 g s := hgu.mono hsu
  have hgs_diff : DifferentiableOn ℝ g s := hgs.differentiableOn two_ne_zero
  have hgs'_diff : DifferentiableOn ℝ (deriv g) s :=
    (hgs.deriv_of_isOpen hs_open (by norm_num)).differentiableOn one_ne_zero
  have hy_diff : Differentiable ℝ y := hy.differentiable two_ne_zero
  have hy_d1 : ContDiff ℝ 1 (deriv y) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv] at hy
    exact hy.2.2
  have hmem : ∀ᶠ w in 𝓝 z, y w ∈ s := hy.continuous.continuousAt.tendsto (hs_open.mem_nhds hzs)
  have hd1_ev : deriv (g ∘ y) =ᶠ[𝓝 z] fun w ↦ deriv g (y w) * deriv y w := hmem.mono fun w hw ↦
    (((hgs_diff (y w) hw).differentiableAt (hs_open.mem_nhds hw)).hasDerivAt.comp w
      (hy_diff w).hasDerivAt).deriv
  have hdg_comp : HasDerivAt (fun w ↦ deriv g (y w)) (deriv (deriv g) (y z) * deriv y z) z :=
    ((hgs'_diff (y z) hzs).differentiableAt (hs_open.mem_nhds hzs)).hasDerivAt.comp z
      (hy_diff z).hasDerivAt
  have hmul := hdg_comp.mul ((hy_d1.differentiable one_ne_zero z).hasDerivAt)
  refine ⟨hd1_ev.self_of_nhds, ?_⟩
  rw [hd1_ev.deriv_eq, show (fun w ↦ deriv g (y w) * deriv y w) =
    (fun w ↦ deriv g (y w)) * deriv y from rfl, hmul.deriv]
  ring

private lemma hasDerivAt_comp_inv {f y x : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hy : ContDiff ℝ 1 y)
    {z : ℝ} (hy' : deriv y z ≠ 0) (hxy : ∀ w, x (y w) = w) :
    HasDerivAt (fun u ↦ f (x u)) (deriv f z * (deriv y z)⁻¹) (y z) := by
  have hx_at := hasDerivAt_inv_of_comp hy hy' hxy
  have hf_at : HasDerivAt f (deriv f z) (x (y z)) := by
    simpa only [hxy z] using (hf.differentiable one_ne_zero z).hasDerivAt
  exact hf_at.comp (y z) hx_at

/-- Pointwise derivative of `coordTransformDiffusion1D D y x` at $y(z)$:
$\hat{D}'(y(z)) = D'(z)\,y'(z) + 2\,D(z)\,y''(z)$. -/
theorem hasDerivAt_coordTransformDiffusion1D {D y x : ℝ → ℝ} (hD : ContDiff ℝ 1 D)
    (hy : ContDiff ℝ 2 y) {z : ℝ} (hy' : deriv y z ≠ 0) (hxy : ∀ w, x (y w) = w) :
    HasDerivAt (coordTransformDiffusion1D D y x)
      (deriv D z * deriv y z + 2 * D z * deriv (deriv y) z) (y z) := by
  have hy1 := hy.of_le one_le_two
  have hy_d1 : ContDiff ℝ 1 (deriv y) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv] at hy
    exact hy.2.2
  have hDx := hasDerivAt_comp_inv hD hy1 hy' hxy
  have hy'x := hasDerivAt_comp_inv hy_d1 hy1 hy' hxy
  have hy'x_sq : HasDerivAt (fun u ↦ deriv y (x u) ^ 2)
      (2 * deriv y z * (deriv (deriv y) z * (deriv y z)⁻¹)) (y z) :=
    (hy'x.pow 2).congr_deriv (by rw [hxy z]; ring)
  rw [coordTransformDiffusion1D_def]
  refine (hDx.mul hy'x_sq).congr_deriv ?_
  rw [hxy z]
  field_simp [hy']

/-- Pointwise derivative of `coordTransformPotential1D V y x kT` at $y(z)$:
$\hat{V}'(y(z)) = V'(z)/y'(z) + kT\,y''(z)/y'(z)^2$. -/
theorem hasDerivAt_coordTransformPotential1D {V y x : ℝ → ℝ} (hV : ContDiff ℝ 1 V)
    (hy : ContDiff ℝ 2 y) (kT : ℝ) {z : ℝ} (hy' : deriv y z ≠ 0) (hxy : ∀ w, x (y w) = w) :
    HasDerivAt (coordTransformPotential1D V y x kT)
      (deriv V z / deriv y z + kT * deriv (deriv y) z / deriv y z ^ 2) (y z) := by
  have hy1 := hy.of_le one_le_two
  have hy_d1 : ContDiff ℝ 1 (deriv y) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv] at hy
    exact hy.2.2
  have hVx := hasDerivAt_comp_inv hV hy1 hy' hxy
  have hy'x := hasDerivAt_comp_inv hy_d1 hy1 hy' hxy
  have hlog : HasDerivAt (fun u ↦ Real.log |deriv y (x u)|)
      (deriv (deriv y) z * (deriv y z)⁻¹ / deriv y z) (y z) := by
    simp_rw [Real.log_abs]
    exact (hy'x.log (by rw [hxy z]; exact hy')).congr_deriv (by rw [hxy z])
  rw [coordTransformPotential1D_def]
  refine (hVx.add (hlog.const_mul kT)).congr_deriv ?_
  field_simp [hy']

/-- Exact drift transformation identity under a $C^2$ coordinate diffeomorphism $y$. -/
theorem bdDrift1D_coordTransform1D {D V y x : ℝ → ℝ} {kT z : ℝ} (hkT : 0 ≤ kT)
    (hD_nn : 0 ≤ D z) (hD : ContDiff ℝ 1 D) (hV : ContDiff ℝ 1 V) (hy : ContDiff ℝ 2 y)
    (hy' : deriv y z ≠ 0) (hxy : ∀ w, x (y w) = w) :
    bdDrift1D (coordTransformDiffusion1D D y x) (coordTransformPotential1D V y x kT) kT (y z) =
      deriv y z * bdDrift1D D V kT z +
        (1 / 2 : ℝ) * deriv (deriv y) z * bdVol1D D kT z ^ 2 := by
  have hdD := hasDerivAt_coordTransformDiffusion1D hD hy hy' hxy
  have hdV := hasDerivAt_coordTransformPotential1D hV hy kT hy' hxy
  rw [bdDrift1D_apply, coordTransformDiffusion1D_apply, hxy z, hdD.deriv, hdV.deriv,
    bdDrift1D_apply, bdVol1D_sq hkT hD_nn]
  field_simp [hy']
  ring

/-- Exact volatility magnitude identity under a $C^2$ coordinate diffeomorphism $y$. -/
theorem bdVol1D_coordTransform1D {D y x : ℝ → ℝ} {kT z : ℝ} (hxz : x (y z) = z) :
    bdVol1D (coordTransformDiffusion1D D y x) kT (y z) = |deriv y z| * bdVol1D D kT z := by
  rw [bdVol1D_apply, coordTransformDiffusion1D_apply, hxz, bdVol1D_apply,
    show 2 * kT * (D z * deriv y z ^ 2) = deriv y z ^ 2 * (2 * kT * D z) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-- Coordinate transformational symmetry (generator form):
$(\mathcal{L}_{D,V,kT}(g \circ y))(z) = (\mathcal{L}_{\hat{D},\hat{V},kT} g)(y(z))$. -/
theorem bdGenerator1D_comp_coordTransform1D {D V y x g : ℝ → ℝ} {kT z : ℝ} (hkT : 0 ≤ kT)
    (hD_nn : 0 ≤ D z) (hD : ContDiff ℝ 1 D) (hV : ContDiff ℝ 1 V) (hy : ContDiff ℝ 2 y)
    (hy' : deriv y z ≠ 0) (hxy : ∀ w, x (y w) = w) (hg : ContDiffAt ℝ 2 g (y z)) :
    bdGenerator1D D V kT (g ∘ y) z =
      bdGenerator1D (coordTransformDiffusion1D D y x)
        (coordTransformPotential1D V y x kT) kT g (y z) := by
  obtain ⟨hd1, hd2⟩ := deriv_comp_contDiffAt hy hg
  have hdrift := bdDrift1D_coordTransform1D hkT hD_nn hD hV hy hy' hxy
  have hvol_sq : bdVol1D (coordTransformDiffusion1D D y x) kT (y z) ^ 2 =
      deriv y z ^ 2 * bdVol1D D kT z ^ 2 := by
    rw [bdVol1D_coordTransform1D (hxy z), mul_pow, sq_abs]
  rw [bdGenerator1D_apply, bdGenerator1D_apply, hd1, hd2, hdrift, hvol_sq]
  ring

/-- Global $C^2(\mathbb{R})$ `ProbabilityTheory.itoGenerator` specialization of
`bdGenerator1D_comp_coordTransform1D`. -/
theorem itoGenerator_comp_coordTransform1D {D V y x g : ℝ → ℝ} {kT z : ℝ} (hkT : 0 ≤ kT)
    (hD_nn : 0 ≤ D z) (hD : ContDiff ℝ 1 D) (hV : ContDiff ℝ 1 V) (hy : ContDiff ℝ 2 y)
    (hy' : deriv y z ≠ 0) (hxy : ∀ w, x (y w) = w) (hg : ContDiff ℝ 2 g) :
    itoGenerator (bdDrift1D D V kT) (bdVol1D D kT) (g ∘ y) z =
      bdGenerator1D (coordTransformDiffusion1D D y x)
        (coordTransformPotential1D V y x kT) kT g (y z) := by
  rw [← bdGenerator1D_def]
  exact bdGenerator1D_comp_coordTransform1D hkT hD_nn hD hV hy hy' hxy hg.contDiffAt

/-- **Coordinate transformational symmetry (`IsItoProcess` transfer)**: $Y_t = y(X_t)$ is an
Itô process with drift `bdDrift1D D̂ V̂ kT (Y_t)` and volatility
`y'(X_t) * bdVol1D D kT (X_t)`. -/
theorem isItoProcess_comp_coordTransform1D {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    {D V y x : ℝ → ℝ} {kT : ℝ} (hkT : 0 ≤ kT) (hD_nn : ∀ z, 0 ≤ D z)
    (hD : ContDiff ℝ 1 D) (hV : ContDiff ℝ 1 V) (hy : ContDiff ℝ 2 y)
    (hy' : ∀ z, deriv y z ≠ 0) (hxy : ∀ z, x (y z) = z)
    (hX : IsItoProcess ℱ W P X (fun t ω ↦ bdDrift1D D V kT (X t ω))
      (fun t ω ↦ bdVol1D D kT (X t ω))) :
    IsItoProcess ℱ W P (fun t ω ↦ y (X t ω))
      (fun t ω ↦ bdDrift1D (coordTransformDiffusion1D D y x)
        (coordTransformPotential1D V y x kT) kT (y (X t ω)))
      (fun t ω ↦ deriv y (X t ω) * bdVol1D D kT (X t ω)) := by
  have hcomp := hX.comp_contDiff hy
  have hdrift_eq : (fun t ω ↦ deriv y (X t ω) * bdDrift1D D V kT (X t ω) +
        (1 / 2 : ℝ) * deriv (deriv y) (X t ω) * bdVol1D D kT (X t ω) ^ 2) =
      fun t ω ↦ bdDrift1D (coordTransformDiffusion1D D y x)
        (coordTransformPotential1D V y x kT) kT (y (X t ω)) :=
    funext₂ fun t ω ↦
      (bdDrift1D_coordTransform1D hkT (hD_nn (X t ω)) hD hV hy (hy' (X t ω)) hxy).symm
  rwa [hdrift_eq] at hcomp

/-- Increasing-coordinate specialization of `isItoProcess_comp_coordTransform1D`: when
$y'(z) > 0$, the volatility is `bdVol1D D̂ kT (Y_t)`. -/
theorem isItoProcess_comp_coordTransform1D_of_deriv_pos {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    {D V y x : ℝ → ℝ} {kT : ℝ} (hkT : 0 ≤ kT) (hD_nn : ∀ z, 0 ≤ D z)
    (hD : ContDiff ℝ 1 D) (hV : ContDiff ℝ 1 V) (hy : ContDiff ℝ 2 y)
    (hy_pos : ∀ z, 0 < deriv y z) (hxy : ∀ z, x (y z) = z)
    (hX : IsItoProcess ℱ W P X (fun t ω ↦ bdDrift1D D V kT (X t ω))
      (fun t ω ↦ bdVol1D D kT (X t ω))) :
    IsItoProcess ℱ W P (fun t ω ↦ y (X t ω))
      (fun t ω ↦ bdDrift1D (coordTransformDiffusion1D D y x)
        (coordTransformPotential1D V y x kT) kT (y (X t ω)))
      (fun t ω ↦ bdVol1D (coordTransformDiffusion1D D y x) kT (y (X t ω))) := by
  have hbase := isItoProcess_comp_coordTransform1D hkT hD_nn hD hV hy
    (fun z ↦ (hy_pos z).ne') hxy hX
  have hvol_eq : (fun t ω ↦ deriv y (X t ω) * bdVol1D D kT (X t ω)) =
      fun t ω ↦ bdVol1D (coordTransformDiffusion1D D y x) kT (y (X t ω)) := funext₂ fun t ω ↦ by
    rw [bdVol1D_coordTransform1D (D := D) (y := y) (x := x) (kT := kT) (hxy (X t ω)),
      abs_of_pos (hy_pos (X t ω))]
  rwa [hvol_eq] at hbase

/-- Decreasing-coordinate specialization of `isItoProcess_comp_coordTransform1D`: when
$y'(z) < 0$, the volatility is `-bdVol1D D̂ kT (Y_t)`. -/
theorem isItoProcess_comp_coordTransform1D_of_deriv_neg {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    {D V y x : ℝ → ℝ} {kT : ℝ} (hkT : 0 ≤ kT) (hD_nn : ∀ z, 0 ≤ D z)
    (hD : ContDiff ℝ 1 D) (hV : ContDiff ℝ 1 V) (hy : ContDiff ℝ 2 y)
    (hy_neg : ∀ z, deriv y z < 0) (hxy : ∀ z, x (y z) = z)
    (hX : IsItoProcess ℱ W P X (fun t ω ↦ bdDrift1D D V kT (X t ω))
      (fun t ω ↦ bdVol1D D kT (X t ω))) :
    IsItoProcess ℱ W P (fun t ω ↦ y (X t ω))
      (fun t ω ↦ bdDrift1D (coordTransformDiffusion1D D y x)
        (coordTransformPotential1D V y x kT) kT (y (X t ω)))
      (fun t ω ↦ -bdVol1D (coordTransformDiffusion1D D y x) kT (y (X t ω))) := by
  have hbase := isItoProcess_comp_coordTransform1D hkT hD_nn hD hV hy
    (fun z ↦ (hy_neg z).ne) hxy hX
  have hvol_eq : (fun t ω ↦ deriv y (X t ω) * bdVol1D D kT (X t ω)) =
      fun t ω ↦ -bdVol1D (coordTransformDiffusion1D D y x) kT (y (X t ω)) := funext₂ fun t ω ↦ by
    rw [bdVol1D_coordTransform1D (D := D) (y := y) (x := x) (kT := kT) (hxy (X t ω)),
      abs_of_neg (hy_neg (X t ω)), neg_mul, neg_neg]
  rwa [hvol_eq] at hbase

/-- **Coordinate transformational symmetry (Stroock–Varadhan martingale-problem equivalence)**
for a global $C^2$ diffeomorphism $y : \mathbb{R} \to \mathbb{R}$ with inverse $x$. -/
theorem isMartingaleProblemSolution_comp_coordTransform1D_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {D V y x : ℝ → ℝ} {kT : ℝ}
    (hkT : 0 ≤ kT) (hD_nn : ∀ z, 0 ≤ D z) (hD : ContDiff ℝ 1 D) (hV : ContDiff ℝ 1 V)
    (hy : ContDiff ℝ 2 y) (hy' : ∀ z, deriv y z ≠ 0)
    (hxy : ∀ z, x (y z) = z) (hyx : ∀ u, y (x u) = u) :
    IsMartingaleProblemSolution (bdGenerator1D D V kT) {f | ContDiff ℝ 2 f} ℱ X P ↔
      IsMartingaleProblemSolution
        (bdGenerator1D (coordTransformDiffusion1D D y x)
          (coordTransformPotential1D V y x kT) kT)
        {g | ContDiff ℝ 2 g} ℱ (fun t ω ↦ y (X t ω)) P := by
  have hx : ContDiff ℝ 2 x := contDiff_inv_of_comp hy hy' hxy hyx
  constructor
  · intro hX
    exact hX.map y (𝒟₂ := {g | ContDiff ℝ 2 g}) (fun _ hg ↦ hg.comp hy) fun g hg ↦
      funext fun z ↦ bdGenerator1D_comp_coordTransform1D hkT (hD_nn z) hD hV hy (hy' z) hxy
        hg.contDiffAt
  · intro hY
    have hmap := hY.map x (𝒟₂ := {f | ContDiff ℝ 2 f}) (fun _ hf ↦ hf.comp hx) fun f hf ↦ by
      ext u
      have hfwd := bdGenerator1D_comp_coordTransform1D (D := D) (V := V) (y := y) (x := x)
        (g := f ∘ x) hkT (hD_nn (x u)) hD hV hy (hy' (x u)) hxy (hf.comp hx).contDiffAt
      rw [show (f ∘ x) ∘ y = f from funext fun z ↦ congrArg f (hxy z), hyx u] at hfwd
      exact hfwd.symm
    rwa [show (fun t ω ↦ x (y (X t ω))) = X from funext₂ fun t ω ↦ hxy (X t ω)] at hmap

/-- Bounded-image counterexample for coordinate-transform surjectivity: for the
everywhere-smooth, uniformly positive diffusion $D(x) = (1 + x^2)^2 \ge 1$, `bdLampertiMap1D D 0`
equals $\arctan$, whose range $(-\pi/2, \pi/2)$ is strictly smaller than $\mathbb{R}$. -/
theorem erratum_lamperti1D_bounded_image :
    let D : ℝ → ℝ := fun z ↦ (1 + z ^ 2) ^ 2
    ContDiff ℝ 2 D ∧ (∀ z, 1 ≤ D z) ∧
      (∀ z, bdLampertiMap1D D 0 z = Real.arctan z) ∧
      Set.range (bdLampertiMap1D D 0) = Set.Ioo (-(π / 2)) (π / 2) ∧
      π / 2 ∉ Set.range (bdLampertiMap1D D 0) := by
  intro D
  have hD_c2 : ContDiff ℝ 2 D := (contDiff_const.add (contDiff_id.pow 2)).pow 2
  have hD_ge : ∀ z, 1 ≤ D z := fun z ↦ by nlinarith [sq_nonneg z]
  have hmap : ∀ z, bdLampertiMap1D D 0 z = Real.arctan z := fun z ↦ by
    rw [bdLampertiMap1D_apply, lampertiTransform_apply]
    simp_rw [show ∀ u : ℝ, (Real.sqrt (D u))⁻¹ = (1 + u ^ 2)⁻¹ from
      fun u ↦ by rw [Real.sqrt_sq (by positivity)]]
    have hcont : Continuous (fun u : ℝ ↦ (1 + u ^ 2)⁻¹) :=
      (continuous_const.add (continuous_id.pow 2)).inv₀ fun u ↦
        (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg u)).ne'
    simpa only [Real.arctan_zero, sub_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ ↦ Real.hasDerivAt_arctan' u) (hcont.intervalIntegrable 0 z)
  have hrange : Set.range (bdLampertiMap1D D 0) = Set.Ioo (-(π / 2)) (π / 2) := by
    rw [show bdLampertiMap1D D 0 = Real.arctan from funext hmap, Real.range_arctan]
  refine ⟨hD_c2, hD_ge, hmap, hrange, ?_⟩
  rw [hrange, Set.mem_Ioo]
  exact fun ⟨_, hlt⟩ ↦ lt_irrefl _ hlt

/-- Regularity witness for non-vanishing derivative $y' \ne 0$: the smooth homeomorphism
$y(z) = z^3$ vanishes in derivative at $0$, causing $\hat{D}(0) = 0$ even when $D \equiv 1$ is
strictly positive. -/
theorem erratum_coordTransformDiffusion1D_vanishes_at_critical_point :
    let y : ℝ → ℝ := fun z ↦ z ^ 3
    let x : ℝ → ℝ := Function.invFun y
    StrictMono y ∧ Continuous y ∧ Function.Surjective y ∧
      (∀ z, x (y z) = z) ∧ (∀ u, y (x u) = u) ∧
      deriv y 0 = 0 ∧ coordTransformDiffusion1D (fun _ ↦ 1) y x 0 = 0 := by
  intro y x
  have hmono : StrictMono y := fun a b hab ↦ Odd.strictMono_pow (by decide : Odd 3) hab
  have hcont : Continuous y := continuous_id.pow 3
  have hsurj : Function.Surjective y := fun u ↦
    ⟨if 0 ≤ u then u ^ (1 / 3 : ℝ) else -((-u) ^ (1 / 3 : ℝ)), by
      dsimp only [y]
      split_ifs with hu
      · rw [← Real.rpow_natCast, ← Real.rpow_mul hu]; norm_num
      · rw [neg_pow, show (-1 : ℝ) ^ 3 = -1 by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by linarith : 0 ≤ -u)]; norm_num⟩
  have hxy : ∀ z, x (y z) = z := Function.leftInverse_invFun hmono.injective
  have hyx : ∀ u, y (x u) = u := Function.rightInverse_invFun hsurj
  have hd : deriv y 0 = 0 := by simp [y]
  have hx0 : x 0 = 0 := by convert hxy 0 using 2; simp [y]
  refine ⟨hmono, hcont, hsurj, hxy, hyx, hd, ?_⟩
  rw [coordTransformDiffusion1D_apply, hx0, hd]
  norm_num

end TransformationalSymmetry

/-! ### 2. One-Dimensional Lamperti Specialization and Anchor Translation -/

section Lamperti1DSpecialization

/-- Square root of a strictly positive $C^1$ diffusion coefficient is $C^1$. -/
lemma contDiff_sqrt_diffusion {D : ℝ → ℝ} (hD : ContDiff ℝ 1 D) (hD_pos : ∀ z, 0 < D z) :
    ContDiff ℝ 1 (fun z ↦ Real.sqrt (D z)) := hD.sqrt fun z ↦ (hD_pos z).ne'

/-- Pointwise `HasDerivAt` for `bdLampertiMap1D`: $y'(z) = D(z)^{-1/2}$. -/
theorem hasDerivAt_bdLampertiMap1D {D : ℝ → ℝ} (hD : ContDiff ℝ 1 D) (hD_pos : ∀ z, 0 < D z)
    (x₀ z : ℝ) : HasDerivAt (bdLampertiMap1D D x₀) (Real.sqrt (D z))⁻¹ z := by
  simpa only [bdLampertiMap1D_def, one_div] using hasDerivAt_lampertiTransform
    (contDiff_sqrt_diffusion hD hD_pos) (fun u ↦ Real.sqrt_pos.mpr (hD_pos u)) x₀ z

/-- First derivative formula `deriv (bdLampertiMap1D D x₀) z = (√(D z))⁻¹`. -/
theorem deriv_bdLampertiMap1D {D : ℝ → ℝ} (hD : ContDiff ℝ 1 D) (hD_pos : ∀ z, 0 < D z)
    (x₀ z : ℝ) : deriv (bdLampertiMap1D D x₀) z = (Real.sqrt (D z))⁻¹ :=
  (hasDerivAt_bdLampertiMap1D hD hD_pos x₀ z).deriv

/-- Strict positivity of `deriv (bdLampertiMap1D D x₀)`. -/
theorem deriv_bdLampertiMap1D_pos {D : ℝ → ℝ} (hD : ContDiff ℝ 1 D) (hD_pos : ∀ z, 0 < D z)
    (x₀ z : ℝ) : 0 < deriv (bdLampertiMap1D D x₀) z := by
  rw [deriv_bdLampertiMap1D hD hD_pos x₀ z]
  exact inv_pos.mpr (Real.sqrt_pos.mpr (hD_pos z))

/-- Global $C^2(\mathbb{R})$ regularity of `bdLampertiMap1D`. -/
theorem contDiff_bdLampertiMap1D {D : ℝ → ℝ} (hD : ContDiff ℝ 1 D) (hD_pos : ∀ z, 0 < D z)
    (x₀ : ℝ) : ContDiff ℝ 2 (bdLampertiMap1D D x₀) := by
  rw [bdLampertiMap1D_def]
  exact contDiff_lampertiTransform (contDiff_sqrt_diffusion hD hD_pos)
    (fun u ↦ Real.sqrt_pos.mpr (hD_pos u)) x₀

/-- Strict monotonicity of `bdLampertiMap1D`. -/
theorem strictMono_bdLampertiMap1D {D : ℝ → ℝ} (hD : ContDiff ℝ 1 D) (hD_pos : ∀ z, 0 < D z)
    (x₀ : ℝ) : StrictMono (bdLampertiMap1D D x₀) := by
  rw [bdLampertiMap1D_def]
  exact strictMono_lampertiTransform (contDiff_sqrt_diffusion hD hD_pos)
    (fun u ↦ Real.sqrt_pos.mpr (hD_pos u)) x₀

/-- Surjectivity of `bdLampertiMap1D` when its limits at $\pm\infty$ are $\pm\infty$. -/
theorem surjective_bdLampertiMap1D {D : ℝ → ℝ} {x₀ : ℝ} (hD : ContDiff ℝ 1 D)
    (hD_pos : ∀ z, 0 < D z) (htop : Tendsto (bdLampertiMap1D D x₀) atTop atTop)
    (hbot : Tendsto (bdLampertiMap1D D x₀) atBot atBot) :
    Function.Surjective (bdLampertiMap1D D x₀) := by
  rw [bdLampertiMap1D_def]
  exact surjective_lampertiTransform (contDiff_sqrt_diffusion hD hD_pos)
    (fun u ↦ Real.sqrt_pos.mpr (hD_pos u)) htop hbot

/-- Surjectivity of `bdLampertiMap1D` when $0 < D(z) \le C$ everywhere. -/
theorem surjective_bdLampertiMap1D_of_bddAbove {D : ℝ → ℝ} {C : ℝ} (hD : ContDiff ℝ 1 D)
    (hD_pos : ∀ z, 0 < D z) (hD_le : ∀ z, D z ≤ C) (x₀ : ℝ) :
    Function.Surjective (bdLampertiMap1D D x₀) := by
  have hσ := contDiff_sqrt_diffusion hD hD_pos
  have hσ_pos : ∀ z, 0 < Real.sqrt (D z) := fun z ↦ Real.sqrt_pos.mpr (hD_pos z)
  exact surjective_bdLampertiMap1D hD hD_pos
    (tendsto_lampertiTransform_atTop hσ.continuous hσ_pos
      (fun z ↦ Real.sqrt_le_sqrt (hD_le z)) x₀)
    (tendsto_lampertiTransform_atBot hσ.continuous hσ_pos
      (fun z ↦ Real.sqrt_le_sqrt (hD_le z)) x₀)

/-- Left-inverse cancellation `bdLampertiInv1D D x₀ (bdLampertiMap1D D x₀ z) = z`. -/
lemma bdLampertiInv1D_comp_self {D : ℝ → ℝ} (hD : ContDiff ℝ 1 D) (hD_pos : ∀ z, 0 < D z)
    (x₀ z : ℝ) : bdLampertiInv1D D x₀ (bdLampertiMap1D D x₀ z) = z := by
  rw [bdLampertiInv1D_apply, bdLampertiMap1D_apply]
  exact Function.leftInverse_invFun (strictMono_bdLampertiMap1D hD hD_pos x₀).injective z

/-- Right-inverse cancellation on `Set.range (bdLampertiMap1D D x₀)`. -/
lemma self_comp_bdLampertiInv1D_of_mem_range {D : ℝ → ℝ} {x₀ u : ℝ}
    (hu : u ∈ Set.range (bdLampertiMap1D D x₀)) :
    bdLampertiMap1D D x₀ (bdLampertiInv1D D x₀ u) = u := by
  rw [bdLampertiInv1D_apply, bdLampertiMap1D_apply]
  exact Function.invFun_eq hu

/-- Unit-diffusion normalization $\hat{D}(u) = 1$ on `Set.range (bdLampertiMap1D D x₀)`. -/
theorem coordTransformDiffusion1D_bdLampertiMap1D {D : ℝ → ℝ} (hD : ContDiff ℝ 1 D)
    (hD_pos : ∀ z, 0 < D z) {x₀ u : ℝ} (hu : u ∈ Set.range (bdLampertiMap1D D x₀)) :
    coordTransformDiffusion1D D (bdLampertiMap1D D x₀) (bdLampertiInv1D D x₀) u = 1 := by
  obtain ⟨z, rfl⟩ := hu
  rw [coordTransformDiffusion1D_apply, bdLampertiInv1D_comp_self hD hD_pos,
    deriv_bdLampertiMap1D hD hD_pos, inv_pow, Real.sq_sqrt (hD_pos z).le,
    mul_inv_cancel₀ (hD_pos z).ne']

/-- Identification `coordTransformPotential1D V y x kT u = bdLampertiPotential1D D V kT x₀ u`. -/
theorem coordTransformPotential1D_bdLampertiMap1D {D : ℝ → ℝ} (hD : ContDiff ℝ 1 D)
    (hD_pos : ∀ z, 0 < D z) (V : ℝ → ℝ) (kT x₀ u : ℝ) :
    coordTransformPotential1D V (bdLampertiMap1D D x₀) (bdLampertiInv1D D x₀) kT u =
      bdLampertiPotential1D D V kT x₀ u := by
  set z : ℝ := bdLampertiInv1D D x₀ u
  have hlog : Real.log |deriv (bdLampertiMap1D D x₀) z| = -(1 / 2 : ℝ) * Real.log (D z) := by
    rw [deriv_bdLampertiMap1D hD hD_pos,
      abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (hD_pos z))), Real.log_inv,
      Real.log_sqrt (hD_pos z).le]
    ring
  rw [coordTransformPotential1D_apply, bdLampertiPotential1D_apply,
    show bdLampertiInv1D D x₀ u = z from rfl, hlog]
  ring

/-- Bridge between `ProbabilityTheory.lampertiTransform (bdVol1D D kT)` and `bdLampertiMap1D`
for $kT > 0$. -/
theorem lampertiTransform_bdVol1D_eq {D : ℝ → ℝ} {kT : ℝ} (hkT : 0 < kT) (x₀ z : ℝ) :
    ProbabilityTheory.lampertiTransform (bdVol1D D kT) x₀ z =
      (Real.sqrt (2 * kT))⁻¹ * bdLampertiMap1D D x₀ z := by
  rw [lampertiTransform_apply, bdLampertiMap1D_apply, lampertiTransform_apply,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [bdVol1D_apply, Real.sqrt_mul (by positivity : 0 ≤ 2 * kT), mul_inv, mul_comm]

/-- Direct `ProbabilityTheory.lampertiTransform` martingale-problem equivalence for `(bdDrift1D,
bdVol1D)` via `ProbabilityTheory.isMartingaleProblemSolution_comp_lampertiTransform_iff`. -/
theorem isMartingaleProblemSolution_comp_lampertiTransform_bdVol1D_iff {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {D V : ℝ → ℝ} {kT x₀ : ℝ} (hkT : 0 < kT) (hD : ContDiff ℝ 1 D) (hD_pos : ∀ z, 0 < D z)
    (htop : Tendsto (bdLampertiMap1D D x₀) atTop atTop)
    (hbot : Tendsto (bdLampertiMap1D D x₀) atBot atBot) :
    IsMartingaleProblemSolution (bdGenerator1D D V kT) {f | ContDiff ℝ 2 f} ℱ X P ↔
      IsMartingaleProblemSolution
        (itoGenerator (lampertiReducedDrift (bdDrift1D D V kT) (bdVol1D D kT) x₀) 1)
        {g | ContDiff ℝ 2 g} ℱ
        (fun t ω ↦ (Real.sqrt (2 * kT))⁻¹ * bdLampertiMap1D D x₀ (X t ω)) P := by
  have hσ : ContDiff ℝ 1 (bdVol1D D kT) := by
    rw [bdVol1D_def]
    exact (contDiff_const.mul hD).sqrt fun z ↦ (mul_pos (by positivity) (hD_pos z)).ne'
  have hσ_pos : ∀ z, 0 < bdVol1D D kT z := fun z ↦ by
    rw [bdVol1D_apply]; exact Real.sqrt_pos.mpr (mul_pos (by positivity) (hD_pos z))
  have heq : lampertiTransform (bdVol1D D kT) x₀ =
      fun z ↦ (Real.sqrt (2 * kT))⁻¹ * bdLampertiMap1D D x₀ z :=
    funext (lampertiTransform_bdVol1D_eq hkT x₀)
  have hc : 0 < (Real.sqrt (2 * kT))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hiff := ProbabilityTheory.isMartingaleProblemSolution_comp_lampertiTransform_iff
    (ℱ := ℱ) (X := X) (P := P) (bdDrift1D D V kT) hσ hσ_pos
    (heq ▸ htop.const_mul_atTop hc) (heq ▸ hbot.const_mul_atBot hc)
  have hgen_eq : itoGenerator (bdDrift1D D V kT) (bdVol1D D kT) = bdGenerator1D D V kT :=
    funext fun f ↦ (bdGenerator1D_def D V kT f).symm
  rw [hgen_eq] at hiff
  simp_rw [lampertiTransform_bdVol1D_eq hkT x₀] at hiff
  exact hiff

/-- 1D Lamperti generator intertwining to unit diffusion. -/
theorem bdGenerator1D_comp_bdLampertiMap1D {D V g : ℝ → ℝ} {kT x₀ z : ℝ} (hkT : 0 ≤ kT)
    (hD : ContDiff ℝ 1 D) (hD_pos : ∀ u, 0 < D u) (hV : ContDiff ℝ 1 V)
    (hg : ContDiffAt ℝ 2 g (bdLampertiMap1D D x₀ z)) :
    bdGenerator1D D V kT (g ∘ bdLampertiMap1D D x₀) z =
      bdGenerator1D (fun _ ↦ 1) (bdLampertiPotential1D D V kT x₀) kT g
        (bdLampertiMap1D D x₀ z) := by
  let y := bdLampertiMap1D D x₀
  let x := bdLampertiInv1D D x₀
  have hy_c2 := contDiff_bdLampertiMap1D hD hD_pos x₀
  have hy_pos := deriv_bdLampertiMap1D_pos hD hD_pos x₀
  have hgen := bdGenerator1D_comp_coordTransform1D (V := V) hkT (hD_pos z).le hD hV hy_c2
    (hy_pos z).ne' (bdLampertiInv1D_comp_self hD hD_pos x₀) hg
  have hopen : IsOpen (Set.range y) :=
    (isOpenMap_of_hasStrictDerivAt (fun u ↦ hy_c2.hasStrictDerivAt (x := u) (by norm_num))
      fun u ↦ (hy_pos u).ne').isOpen_range
  have hDhat_ev : coordTransformDiffusion1D D y x =ᶠ[𝓝 (y z)] fun _ ↦ (1 : ℝ) :=
    Filter.mem_of_superset (hopen.mem_nhds ⟨z, rfl⟩) fun u hu ↦
      coordTransformDiffusion1D_bdLampertiMap1D hD hD_pos hu
  have hDhat_z : coordTransformDiffusion1D D y x (y z) = 1 :=
    coordTransformDiffusion1D_bdLampertiMap1D hD hD_pos ⟨z, rfl⟩
  have hDhat'_z : deriv (coordTransformDiffusion1D D y x) (y z) = 0 := by
    rw [hDhat_ev.deriv_eq, deriv_const]
  rw [hgen, bdGenerator1D_apply, bdGenerator1D_apply, bdDrift1D_apply, bdDrift1D_apply,
    bdVol1D_apply, bdVol1D_apply, hDhat_z, hDhat'_z,
    funext (coordTransformPotential1D_bdLampertiMap1D hD hD_pos V kT x₀)]
  simp

/-- 1D Lamperti `IsItoProcess` transfer to unit-diffusion Brownian dynamics. -/
theorem isItoProcess_comp_bdLampertiMap1D {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    {D V : ℝ → ℝ} {kT x₀ : ℝ} (hkT : 0 ≤ kT) (hD : ContDiff ℝ 1 D)
    (hD_pos : ∀ z, 0 < D z) (hV : ContDiff ℝ 1 V)
    (hX : IsItoProcess ℱ W P X (fun t ω ↦ bdDrift1D D V kT (X t ω))
      (fun t ω ↦ bdVol1D D kT (X t ω))) :
    IsItoProcess ℱ W P (fun t ω ↦ bdLampertiMap1D D x₀ (X t ω))
      (fun t ω ↦ -deriv (bdLampertiPotential1D D V kT x₀) (bdLampertiMap1D D x₀ (X t ω)))
      (fun _ _ ↦ Real.sqrt (2 * kT)) := by
  let y := bdLampertiMap1D D x₀
  let x := bdLampertiInv1D D x₀
  have hy_c2 := contDiff_bdLampertiMap1D hD hD_pos x₀
  have hy_pos := deriv_bdLampertiMap1D_pos hD hD_pos x₀
  have hbase := isItoProcess_comp_coordTransform1D_of_deriv_pos hkT (fun z ↦ (hD_pos z).le)
    hD hV hy_c2 hy_pos (bdLampertiInv1D_comp_self hD hD_pos x₀) hX
  have hopen : IsOpen (Set.range y) :=
    (isOpenMap_of_hasStrictDerivAt (fun u ↦ hy_c2.hasStrictDerivAt (x := u) (by norm_num))
      fun u ↦ (hy_pos u).ne').isOpen_range
  have hdrift_eq : (fun t ω ↦ bdDrift1D (coordTransformDiffusion1D D y x)
        (coordTransformPotential1D V y x kT) kT (y (X t ω))) =
      fun t ω ↦ -deriv (bdLampertiPotential1D D V kT x₀) (y (X t ω)) := funext₂ fun t ω ↦ by
    have hDhat_ev : coordTransformDiffusion1D D y x =ᶠ[𝓝 (y (X t ω))] fun _ ↦ (1 : ℝ) :=
      Filter.mem_of_superset (hopen.mem_nhds ⟨X t ω, rfl⟩) fun u hu ↦
        coordTransformDiffusion1D_bdLampertiMap1D hD hD_pos hu
    rw [bdDrift1D_apply, coordTransformDiffusion1D_bdLampertiMap1D hD hD_pos ⟨X t ω, rfl⟩,
      hDhat_ev.deriv_eq, deriv_const,
      funext (coordTransformPotential1D_bdLampertiMap1D hD hD_pos V kT x₀)]
    ring
  have hvol_eq : (fun t ω ↦ bdVol1D (coordTransformDiffusion1D D y x) kT (y (X t ω))) =
      fun _ _ ↦ Real.sqrt (2 * kT) := funext₂ fun t ω ↦ by
    rw [bdVol1D_apply, coordTransformDiffusion1D_bdLampertiMap1D hD hD_pos ⟨X t ω, rfl⟩, mul_one]
  rwa [hdrift_eq, hvol_eq] at hbase

/-- 1D Lamperti martingale-problem equivalence under full-line surjectivity. -/
theorem isMartingaleProblemSolution_comp_bdLampertiMap1D_iff {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {D V : ℝ → ℝ} {kT x₀ : ℝ} (hkT : 0 ≤ kT) (hD : ContDiff ℝ 1 D) (hD_pos : ∀ z, 0 < D z)
    (hV : ContDiff ℝ 1 V) (htop : Tendsto (bdLampertiMap1D D x₀) atTop atTop)
    (hbot : Tendsto (bdLampertiMap1D D x₀) atBot atBot) :
    IsMartingaleProblemSolution (bdGenerator1D D V kT) {f | ContDiff ℝ 2 f} ℱ X P ↔
      IsMartingaleProblemSolution
        (bdGenerator1D (fun _ ↦ 1) (bdLampertiPotential1D D V kT x₀) kT)
        {g | ContDiff ℝ 2 g} ℱ (fun t ω ↦ bdLampertiMap1D D x₀ (X t ω)) P := by
  have hsurj := surjective_bdLampertiMap1D hD hD_pos htop hbot
  have hiff := isMartingaleProblemSolution_comp_coordTransform1D_iff (ℱ := ℱ) (X := X) (P := P)
    (D := D) (V := V) (y := bdLampertiMap1D D x₀) (x := bdLampertiInv1D D x₀) hkT
    (fun z ↦ (hD_pos z).le) hD hV (contDiff_bdLampertiMap1D hD hD_pos x₀)
    (fun z ↦ (deriv_bdLampertiMap1D_pos hD hD_pos x₀ z).ne')
    (bdLampertiInv1D_comp_self hD hD_pos x₀)
    (fun u ↦ self_comp_bdLampertiInv1D_of_mem_range (hsurj u))
  have hD_eq : coordTransformDiffusion1D D (bdLampertiMap1D D x₀) (bdLampertiInv1D D x₀) =
      fun _ ↦ 1 := funext fun u ↦ coordTransformDiffusion1D_bdLampertiMap1D hD hD_pos (hsurj u)
  have hV_eq : coordTransformPotential1D V (bdLampertiMap1D D x₀) (bdLampertiInv1D D x₀) kT =
      bdLampertiPotential1D D V kT x₀ :=
    funext (coordTransformPotential1D_bdLampertiMap1D hD hD_pos V kT x₀)
  rwa [hD_eq, hV_eq] at hiff

/-- Anchor $x_0$-translation identity for `bdLampertiMap1D`. -/
theorem bdLampertiMap1D_shift {D : ℝ → ℝ} (hD : Continuous D) (hD_pos : ∀ z, 0 < D z)
    (x₀ x₁ z : ℝ) :
    bdLampertiMap1D D x₁ z = bdLampertiMap1D D x₀ z - bdLampertiMap1D D x₀ x₁ := by
  have hcont : Continuous (fun u ↦ (Real.sqrt (D u))⁻¹) :=
    (Real.continuous_sqrt.comp hD).inv₀ fun u ↦ (Real.sqrt_pos.mpr (hD_pos u)).ne'
  rw [bdLampertiMap1D_apply, bdLampertiMap1D_apply, bdLampertiMap1D_apply,
    lampertiTransform_apply, lampertiTransform_apply, lampertiTransform_apply]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) x₀ x₁) (hcont.intervalIntegrable (μ := volume) x₁ z)
  linarith

/-- Anchor $x_0$-translation identity for `bdLampertiInv1D`. -/
theorem bdLampertiInv1D_shift {D : ℝ → ℝ} (hD : ContDiff ℝ 1 D) (hD_pos : ∀ z, 0 < D z)
    (x₀ x₁ : ℝ) {u : ℝ} (hu : u ∈ Set.range (bdLampertiMap1D D x₁)) :
    bdLampertiInv1D D x₁ u = bdLampertiInv1D D x₀ (u + bdLampertiMap1D D x₀ x₁) := by
  obtain ⟨z, rfl⟩ := hu
  rw [bdLampertiInv1D_comp_self hD hD_pos x₁ z,
    bdLampertiMap1D_shift hD.continuous hD_pos x₀ x₁ z, sub_add_cancel,
    bdLampertiInv1D_comp_self hD hD_pos x₀ z]

/-- Anchor $x_0$-translation identity for `bdLampertiPotential1D`. -/
theorem bdLampertiPotential1D_shift {D : ℝ → ℝ} (hD : ContDiff ℝ 1 D) (hD_pos : ∀ z, 0 < D z)
    (V : ℝ → ℝ) (kT x₀ x₁ : ℝ) {u : ℝ} (hu : u ∈ Set.range (bdLampertiMap1D D x₁)) :
    bdLampertiPotential1D D V kT x₁ u =
      bdLampertiPotential1D D V kT x₀ (u + bdLampertiMap1D D x₀ x₁) := by
  rw [bdLampertiPotential1D_apply, bdLampertiPotential1D_apply,
    bdLampertiInv1D_shift hD hD_pos x₀ x₁ hu]

end Lamperti1DSpecialization

/-! ### 3. Phase-Space Averages and Ergodic Transfer -/

section LampertiPhaseSpace1D

private lemma abs_deriv_mul_exp_coordTransformPotential1D {V y x : ℝ → ℝ} {kT z : ℝ}
    (hkT : 0 < kT) (hy' : deriv y z ≠ 0) (hxz : x (y z) = z) :
    |deriv y z| *
        Real.exp (-((1 / kT) * coordTransformPotential1D V y x kT (y z))) =
      Real.exp (-((1 / kT) * V z)) := by
  have habs_pos : 0 < |deriv y z| := abs_pos.mpr hy'
  rw [coordTransformPotential1D_apply, hxz,
    show -((1 / kT) * (V z + kT * Real.log |deriv y z|)) =
      -((1 / kT) * V z) + -Real.log |deriv y z| by field_simp [hkT.ne']; ring,
    Real.exp_add, Real.exp_neg (Real.log |deriv y z|), Real.exp_log habs_pos]
  field_simp [habs_pos.ne']

/-- Partition-function equality on `Set.range y` under a $C^1$ coordinate transform. -/
theorem gibbsPartition_coordTransform1D_range {V y x : ℝ → ℝ} {kT : ℝ} (hkT : 0 < kT)
    (hy : ContDiff ℝ 1 y) (hy' : ∀ z, deriv y z ≠ 0) (hxy : ∀ z, x (y z) = z) :
    gibbsPartition volume (1 / kT) V =
      gibbsPartition (volume.restrict (Set.range y)) (1 / kT)
        (coordTransformPotential1D V y x kT) := by
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    MeasurableSet.univ (fun z _ ↦ (hy.differentiable one_ne_zero z).hasDerivAt.hasDerivWithinAt)
    (injective_of_deriv_ne_zero hy.continuous hy').injOn
    (fun u ↦ Real.exp (-((1 / kT) * coordTransformPotential1D V y x kT u)))
  rw [Set.image_univ, Measure.restrict_univ] at hchg
  rw [gibbsPartition_def, gibbsPartition_def, hchg]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simpa only [smul_eq_mul] using
    (abs_deriv_mul_exp_coordTransformPotential1D hkT (hy' z) (hxy z)).symm

/-- Global partition-function equality $Z = \hat{Z}$ under a surjective coordinate transform. -/
theorem gibbsPartition_coordTransform1D {V y x : ℝ → ℝ} {kT : ℝ} (hkT : 0 < kT)
    (hy : ContDiff ℝ 1 y) (hy' : ∀ z, deriv y z ≠ 0)
    (hxy : ∀ z, x (y z) = z) (hyx : ∀ u, y (x u) = u) :
    gibbsPartition volume (1 / kT) V =
      gibbsPartition volume (1 / kT) (coordTransformPotential1D V y x kT) := by
  have h := gibbsPartition_coordTransform1D_range (V := V) hkT hy hy' hxy
  rwa [Set.range_eq_univ.mpr (fun u ↦ ⟨x u, hyx u⟩), Measure.restrict_univ] at h

/-- Lamperti partition-function equality $Z = \hat{Z}$ for `bdLampertiPotential1D`. -/
theorem gibbsPartition_bdLamperti1D {D V : ℝ → ℝ} {kT x₀ : ℝ} (hkT : 0 < kT)
    (hD : ContDiff ℝ 1 D) (hD_pos : ∀ z, 0 < D z)
    (htop : Tendsto (bdLampertiMap1D D x₀) atTop atTop)
    (hbot : Tendsto (bdLampertiMap1D D x₀) atBot atBot) :
    gibbsPartition volume (1 / kT) V =
      gibbsPartition volume (1 / kT) (bdLampertiPotential1D D V kT x₀) := by
  have hsurj := surjective_bdLampertiMap1D hD hD_pos htop hbot
  have h := gibbsPartition_coordTransform1D (V := V) (y := bdLampertiMap1D D x₀)
    (x := bdLampertiInv1D D x₀) hkT ((contDiff_bdLampertiMap1D hD hD_pos x₀).of_le one_le_two)
    (fun z ↦ (deriv_bdLampertiMap1D_pos hD hD_pos x₀ z).ne')
    (bdLampertiInv1D_comp_self hD hD_pos x₀)
    (fun u ↦ self_comp_bdLampertiInv1D_of_mem_range (hsurj u))
  rwa [funext (coordTransformPotential1D_bdLampertiMap1D hD hD_pos V kT x₀)] at h

/-- Gibbs measure pushforward under a coordinate transform. -/
theorem map_bdGibbsMeasure1D_coordTransform1D {V y x : ℝ → ℝ} {kT : ℝ} (hkT : 0 < kT)
    (hy : ContDiff ℝ 1 y) (hy' : ∀ z, deriv y z ≠ 0)
    (hxy : ∀ z, x (y z) = z) (hyx : ∀ u, y (x u) = u) :
    (bdGibbsMeasure1D V kT).map y =
      bdGibbsMeasure1D (coordTransformPotential1D V y x kT) kT := by
  have hZ := gibbsPartition_coordTransform1D (V := V) hkT hy hy' hxy hyx
  have hy_meas : Measurable y := hy.continuous.measurable
  refine Measure.ext fun s hs ↦ ?_
  rw [bdGibbsMeasure1D_def, bdGibbsMeasure1D_def, Measure.map_apply hy_meas hs,
    gibbsMeasure_apply' _ _ _ (hy_meas hs), gibbsMeasure_apply' _ _ _ hs]
  have hlint := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
    (hy_meas hs) (fun z _ ↦ (hy.differentiable one_ne_zero z).hasDerivAt.hasDerivWithinAt)
    (injective_of_deriv_ne_zero hy.continuous hy').injOn
    (fun u ↦ ENNReal.ofReal (Real.exp (-((1 / kT) *
      coordTransformPotential1D V y x kT u)) /
      gibbsPartition volume (1 / kT) (coordTransformPotential1D V y x kT)))
  rw [Set.image_preimage_eq s (fun u ↦ ⟨x u, hyx u⟩)] at hlint
  rw [hlint]
  refine lintegral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  rw [← ENNReal.ofReal_mul (abs_nonneg _), mul_div_assoc', ← hZ,
    abs_deriv_mul_exp_coordTransformPotential1D hkT (hy' z) (hxy z)]

/-- Inverse Gibbs measure pushforward:
`(bdGibbsMeasure1D V̂ kT).map x = bdGibbsMeasure1D V kT`. -/
theorem map_bdGibbsMeasure1D_symm_coordTransform1D {V y x : ℝ → ℝ} {kT : ℝ} (hkT : 0 < kT)
    (hy : ContDiff ℝ 1 y) (hy' : ∀ z, deriv y z ≠ 0)
    (hxy : ∀ z, x (y z) = z) (hyx : ∀ u, y (x u) = u) :
    (bdGibbsMeasure1D (coordTransformPotential1D V y x kT) kT).map x =
      bdGibbsMeasure1D V kT := by
  have hx_diff : Differentiable ℝ x := fun u ↦ by
    have hd : HasDerivAt x (deriv y (x u))⁻¹ u := by
      simpa only [hyx u] using hasDerivAt_inv_of_comp hy (hy' (x u)) hxy
    exact hd.differentiableAt
  rw [← map_bdGibbsMeasure1D_coordTransform1D (V := V) hkT hy hy' hxy hyx,
    Measure.map_map hx_diff.continuous.measurable hy.continuous.measurable,
    show x ∘ y = id from funext hxy, Measure.map_id]

/-- Phase-space expectation invariance under a coordinate transform. -/
theorem integral_bdGibbsMeasure1D_coordTransform1D {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {V y x : ℝ → ℝ} {kT : ℝ} (hkT : 0 < kT) (hy : ContDiff ℝ 1 y)
    (hy' : ∀ z, deriv y z ≠ 0) (hxy : ∀ z, x (y z) = z) (hyx : ∀ u, y (x u) = u)
    (f : ℝ → E) :
    ∫ z, f z ∂(bdGibbsMeasure1D V kT) =
      ∫ u, f (x u) ∂(bdGibbsMeasure1D (coordTransformPotential1D V y x kT) kT) := by
  have hZ := gibbsPartition_coordTransform1D (V := V) hkT hy hy' hxy hyx
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun z _ ↦ (hy.differentiable one_ne_zero z).hasDerivAt.hasDerivWithinAt)
    (injective_of_deriv_ne_zero hy.continuous hy').injOn
    (fun u ↦ (Real.exp (-((1 / kT) * coordTransformPotential1D V y x kT u)) /
      gibbsPartition volume (1 / kT) (coordTransformPotential1D V y x kT)) • f (x u))
  rw [Set.image_univ, Set.range_eq_univ.mpr (fun u ↦ ⟨x u, hyx u⟩), Measure.restrict_univ] at hchg
  rw [bdGibbsMeasure1D_def, bdGibbsMeasure1D_def, integral_gibbsMeasure, integral_gibbsMeasure,
    hchg]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  rw [smul_smul, mul_div_assoc', ← hZ,
    abs_deriv_mul_exp_coordTransformPotential1D hkT (hy' z) (hxy z), hxy z]

/-- Lamperti phase-space expectation equality under `bdLampertiInv1D`. -/
theorem integral_bdGibbsMeasure1D_bdLamperti {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {D V : ℝ → ℝ} {kT x₀ : ℝ} (hkT : 0 < kT) (hD : ContDiff ℝ 1 D)
    (hD_pos : ∀ z, 0 < D z) (htop : Tendsto (bdLampertiMap1D D x₀) atTop atTop)
    (hbot : Tendsto (bdLampertiMap1D D x₀) atBot atBot) (f : ℝ → E) :
    ∫ z, f z ∂(bdGibbsMeasure1D V kT) =
      ∫ u, f (bdLampertiInv1D D x₀ u)
        ∂(bdGibbsMeasure1D (bdLampertiPotential1D D V kT x₀) kT) := by
  have hsurj := surjective_bdLampertiMap1D hD hD_pos htop hbot
  have h := integral_bdGibbsMeasure1D_coordTransform1D (V := V) (y := bdLampertiMap1D D x₀)
    (x := bdLampertiInv1D D x₀) hkT ((contDiff_bdLampertiMap1D hD hD_pos x₀).of_le one_le_two)
    (fun z ↦ (deriv_bdLampertiMap1D_pos hD hD_pos x₀ z).ne')
    (bdLampertiInv1D_comp_self hD hD_pos x₀)
    (fun u ↦ self_comp_bdLampertiInv1D_of_mem_range (hsurj u)) f
  rwa [funext (coordTransformPotential1D_bdLampertiMap1D hD hD_pos V kT x₀)] at h

/-- Coordinate-transformed ergodic theorem for almost-everywhere and $L^1$ Birkhoff averages. -/
theorem ae_tendsto_flowBirkhoffAverage_coordTransform1D {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {φ : ℝ → Ω → Ω} (herg : IsErgodicSemiflow φ P)
    (h0 : ∀ ω, φ 0 ω = ω) (hadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → ∀ ω, φ (s + t) ω = φ t (φ s ω))
    (hφ_meas : Measurable (Function.uncurry φ))
    (hφ_mp : ∀ ⦃t : ℝ⦄, 0 ≤ t → MeasurePreserving (φ t) P P)
    {V y x : ℝ → ℝ} {kT : ℝ} (hkT : 0 < kT) (hy : ContDiff ℝ 1 y)
    (hy' : ∀ z, deriv y z ≠ 0) (hxy : ∀ z, x (y z) = z) (hyx : ∀ u, y (x u) = u)
    {y₀ : Ω → ℝ} (hy₀_meas : Measurable y₀)
    (hy₀_law : P.map y₀ = bdGibbsMeasure1D (coordTransformPotential1D V y x kT) kT)
    {f : ℝ → E} (hf : Integrable f (bdGibbsMeasure1D V kT)) :
    (∀ᵐ ω ∂P, Tendsto (fun T : ℝ ↦
      flowBirkhoffAverage φ (fun ω' ↦ f (x (y₀ ω'))) T ω) atTop
      (𝓝 (∫ z, f z ∂(bdGibbsMeasure1D V kT)))) ∧
    Tendsto (fun T : ℝ ↦ ∫ ω,
      ‖flowBirkhoffAverage φ (fun ω' ↦ f (x (y₀ ω'))) T ω -
        ∫ z, f z ∂(bdGibbsMeasure1D V kT)‖ ∂P) atTop (𝓝 0) := by
  let Vhat := coordTransformPotential1D V y x kT
  have hx_diff : Differentiable ℝ x := fun u ↦ by
    have hd : HasDerivAt x (deriv y (x u))⁻¹ u := by
      simpa only [hyx u] using hasDerivAt_inv_of_comp hy (hy' (x u)) hxy
    exact hd.differentiableAt
  have hx_mp : MeasurePreserving x (bdGibbsMeasure1D Vhat kT) (bdGibbsMeasure1D V kT) :=
    ⟨hx_diff.continuous.measurable, map_bdGibbsMeasure1D_symm_coordTransform1D hkT hy hy' hxy hyx⟩
  have hfx_int : Integrable (fun u ↦ f (x u)) (bdGibbsMeasure1D Vhat kT) :=
    hx_mp.integrable_comp_of_integrable hf
  have hy₀_mp : MeasurePreserving y₀ P (bdGibbsMeasure1D Vhat kT) := ⟨hy₀_meas, hy₀_law⟩
  have hg_int : Integrable (fun ω ↦ f (x (y₀ ω))) P :=
    hy₀_mp.integrable_comp_of_integrable hfx_int
  have hint_eq : ∫ ω, f (x (y₀ ω)) ∂P = ∫ z, f z ∂(bdGibbsMeasure1D V kT) := by
    have hmap_int : ∫ u, f (x u) ∂(P.map y₀) = ∫ ω, f (x (y₀ ω)) ∂P :=
      integral_map hy₀_meas.aemeasurable (hy₀_law.symm ▸ hfx_int.aestronglyMeasurable)
    rw [← hmap_int, hy₀_law, integral_bdGibbsMeasure1D_coordTransform1D hkT hy hy' hxy hyx f]
  have hae := herg.ae_tendsto_flowBirkhoffAverage_integral h0 hadd hφ_meas hφ_mp hg_int
  have hl1 := herg.tendsto_integral_norm_flowBirkhoffAverage_sub_integral
    h0 hadd hφ_meas hφ_mp hg_int
  rw [hint_eq] at hae hl1
  exact ⟨hae, hl1⟩

/-- 1D Lamperti ergodic theorem for almost-everywhere and $L^1$ Birkhoff averages. -/
theorem ae_tendsto_flowBirkhoffAverage_bdLamperti1D {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {φ : ℝ → Ω → Ω} (herg : IsErgodicSemiflow φ P)
    (h0 : ∀ ω, φ 0 ω = ω) (hadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → ∀ ω, φ (s + t) ω = φ t (φ s ω))
    (hφ_meas : Measurable (Function.uncurry φ))
    (hφ_mp : ∀ ⦃t : ℝ⦄, 0 ≤ t → MeasurePreserving (φ t) P P)
    {D V : ℝ → ℝ} {kT x₀ : ℝ} (hkT : 0 < kT) (hD : ContDiff ℝ 1 D) (hD_pos : ∀ z, 0 < D z)
    (htop : Tendsto (bdLampertiMap1D D x₀) atTop atTop)
    (hbot : Tendsto (bdLampertiMap1D D x₀) atBot atBot)
    {y₀ : Ω → ℝ} (hy₀_meas : Measurable y₀)
    (hy₀_law : P.map y₀ = bdGibbsMeasure1D (bdLampertiPotential1D D V kT x₀) kT)
    {f : ℝ → E} (hf : Integrable f (bdGibbsMeasure1D V kT)) :
    (∀ᵐ ω ∂P, Tendsto (fun T : ℝ ↦
      flowBirkhoffAverage φ (fun ω' ↦ f (bdLampertiInv1D D x₀ (y₀ ω'))) T ω) atTop
      (𝓝 (∫ z, f z ∂(bdGibbsMeasure1D V kT)))) ∧
    Tendsto (fun T : ℝ ↦ ∫ ω,
      ‖flowBirkhoffAverage φ (fun ω' ↦ f (bdLampertiInv1D D x₀ (y₀ ω'))) T ω -
        ∫ z, f z ∂(bdGibbsMeasure1D V kT)‖ ∂P) atTop (𝓝 0) := by
  have hsurj := surjective_bdLampertiMap1D hD hD_pos htop hbot
  have hV_eq := funext (coordTransformPotential1D_bdLampertiMap1D hD hD_pos V kT x₀)
  exact ae_tendsto_flowBirkhoffAverage_coordTransform1D herg h0 hadd hφ_meas hφ_mp hkT
    ((contDiff_bdLampertiMap1D hD hD_pos x₀).of_le one_le_two)
    (fun z ↦ (deriv_bdLampertiMap1D_pos hD hD_pos x₀ z).ne')
    (bdLampertiInv1D_comp_self hD hD_pos x₀)
    (fun u ↦ self_comp_bdLampertiInv1D_of_mem_range (hsurj u))
    hy₀_meas (hV_eq ▸ hy₀_law) hf

end LampertiPhaseSpace1D

/-! ### 4. Invariant Density Transformation and Discrete Reweighting -/

section InvariantLampertiAndReweighting

/-- Repaired invariant-density transformation: $\rho(z) = \hat{\rho}(y(z))\,\lvert y'(z)\rvert$. -/
theorem bdGibbsDensity1D_coordTransform1D {V y x : ℝ → ℝ} {kT : ℝ} (hkT : 0 < kT)
    (hy : ContDiff ℝ 1 y) (hy' : ∀ w, deriv y w ≠ 0)
    (hxy : ∀ w, x (y w) = w) (hyx : ∀ u, y (x u) = u) (z : ℝ) :
    bdGibbsDensity1D V kT z =
      bdGibbsDensity1D (coordTransformPotential1D V y x kT) kT (y z) * |deriv y z| := by
  have hZ := gibbsPartition_coordTransform1D (V := V) hkT hy hy' hxy hyx
  rw [bdGibbsDensity1D_apply, bdGibbsDensity1D_apply, ← hZ, div_mul_eq_mul_div,
    mul_comm (Real.exp _)]
  congr 1
  rw [show V z / kT = (1 / kT) * V z by ring,
    show coordTransformPotential1D V y x kT (y z) / kT =
      (1 / kT) * coordTransformPotential1D V y x kT (y z) by ring]
  exact (abs_deriv_mul_exp_coordTransformPotential1D hkT (hy' z) (hxy z)).symm

/-- 1D Lamperti invariant-density transformation in forward and inverse forms. -/
theorem bdGibbsDensity1D_bdLamperti1D {D V : ℝ → ℝ} {kT x₀ : ℝ} (hkT : 0 < kT)
    (hD : ContDiff ℝ 1 D) (hD_pos : ∀ w, 0 < D w)
    (htop : Tendsto (bdLampertiMap1D D x₀) atTop atTop)
    (hbot : Tendsto (bdLampertiMap1D D x₀) atBot atBot) :
    (∀ z, bdGibbsDensity1D V kT z =
      bdGibbsDensity1D (bdLampertiPotential1D D V kT x₀) kT (bdLampertiMap1D D x₀ z) *
        deriv (bdLampertiMap1D D x₀) z) ∧
    (∀ u, bdGibbsDensity1D (bdLampertiPotential1D D V kT x₀) kT u =
      bdGibbsDensity1D V kT (bdLampertiInv1D D x₀ u) *
        Real.sqrt (D (bdLampertiInv1D D x₀ u))) := by
  have hsurj := surjective_bdLampertiMap1D hD hD_pos htop hbot
  have hV_eq := funext (coordTransformPotential1D_bdLampertiMap1D hD hD_pos V kT x₀)
  have hfwd : ∀ z, bdGibbsDensity1D V kT z =
      bdGibbsDensity1D (bdLampertiPotential1D D V kT x₀) kT (bdLampertiMap1D D x₀ z) *
        deriv (bdLampertiMap1D D x₀) z := fun z ↦ by
    have h := bdGibbsDensity1D_coordTransform1D (V := V) hkT
      ((contDiff_bdLampertiMap1D hD hD_pos x₀).of_le one_le_two)
      (fun w ↦ (deriv_bdLampertiMap1D_pos hD hD_pos x₀ w).ne')
      (bdLampertiInv1D_comp_self hD hD_pos x₀)
      (fun u ↦ self_comp_bdLampertiInv1D_of_mem_range (hsurj u)) z
    rwa [hV_eq, abs_of_pos (deriv_bdLampertiMap1D_pos hD hD_pos x₀ z)] at h
  refine ⟨hfwd, fun u ↦ ?_⟩
  have hzu := hfwd (bdLampertiInv1D D x₀ u)
  rw [self_comp_bdLampertiInv1D_of_mem_range (hsurj u), deriv_bdLampertiMap1D hD hD_pos] at hzu
  rw [hzu, mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr (hD_pos _)).ne', mul_one]

/-- Interval-integral identity between `bdGibbsDensity1D V kT` and its 1D Lamperti pushforward
density over `[a, b]`. -/
theorem setIntegral_bdGibbsDensity1D_bdLamperti_Icc {D V : ℝ → ℝ} {kT x₀ a b : ℝ}
    (hkT : 0 < kT) (hD : ContDiff ℝ 1 D) (hD_pos : ∀ w, 0 < D w)
    (htop : Tendsto (bdLampertiMap1D D x₀) atTop atTop)
    (hbot : Tendsto (bdLampertiMap1D D x₀) atBot atBot) :
    ∫ z in Icc a b, bdGibbsDensity1D V kT z =
      ∫ u in Icc (bdLampertiMap1D D x₀ a) (bdLampertiMap1D D x₀ b),
        bdGibbsDensity1D (bdLampertiPotential1D D V kT x₀) kT u := by
  have hmono := strictMono_bdLampertiMap1D hD hD_pos x₀
  have himg := (contDiff_bdLampertiMap1D hD hD_pos x₀).continuous.image_Icc_of_strictMono
    (a := a) (b := b) hmono
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (measurableSet_Icc (a := a) (b := b))
    (fun z _ ↦ (hasDerivAt_bdLampertiMap1D hD hD_pos x₀ z).hasDerivWithinAt) hmono.injective.injOn
    (fun u ↦ bdGibbsDensity1D (bdLampertiPotential1D D V kT x₀) kT u)
  rw [himg] at hchg
  rw [hchg]
  refine setIntegral_congr_fun measurableSet_Icc fun z _ ↦ ?_
  rw [(bdGibbsDensity1D_bdLamperti1D (V := V) hkT hD hD_pos htop hbot).1 z,
    deriv_bdLampertiMap1D hD hD_pos x₀ z, smul_eq_mul,
    abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (hD_pos z))), mul_comm]

/-- Swapped-argument counterexample for invariant density transformation: for $D \equiv 4$,
$V(z) = z^2$, $kT = 1$, and $y(z) = z/2$, both $\hat{\rho}(x(y(1))) y'(1)$ and
$\hat{\rho}(x(1)) y'(1)$ differ from $\rho(1)$, while $\rho(1) = \hat{\rho}(y(1))\,|y'(1)|$. -/
theorem erratum_invariantLamperti_swapped_argument :
    let D : ℝ → ℝ := fun _ ↦ 4
    let V : ℝ → ℝ := fun z ↦ z ^ 2
    let y : ℝ → ℝ := bdLampertiMap1D D 0
    let x : ℝ → ℝ := bdLampertiInv1D D 0
    let Vhat : ℝ → ℝ := bdLampertiPotential1D D V 1 0
    (∀ z, y z = z / 2) ∧ (∀ u, x u = 2 * u) ∧
      bdGibbsDensity1D V 1 1 ≠ bdGibbsDensity1D Vhat 1 (x (y 1)) * deriv y 1 ∧
      bdGibbsDensity1D V 1 1 ≠ bdGibbsDensity1D Vhat 1 (x 1) * deriv y 1 ∧
      bdGibbsDensity1D V 1 1 = bdGibbsDensity1D Vhat 1 (y 1) * |deriv y 1| := by
  intro D V y x Vhat
  have hD_c1 : ContDiff ℝ 1 D := contDiff_const
  have hD_pos : ∀ w, 0 < D w := fun _ ↦ by norm_num
  have hy_eq : ∀ z, y z = z / 2 := fun z ↦ by
    dsimp only [y]
    rw [bdLampertiMap1D_apply, lampertiTransform_apply]
    simp_rw [show ∀ u : ℝ, (Real.sqrt (D u))⁻¹ = (2⁻¹ : ℝ) from fun _ ↦ by
      dsimp [D]; rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, div_eq_mul_inv]
  have hx_eq : ∀ u, x u = 2 * u := fun u ↦ by
    have hinv : y (2 * u) = u := by rw [hy_eq]; ring
    simpa only [x, y] using congrArg (bdLampertiInv1D D 0) hinv.symm |>.trans
      (bdLampertiInv1D_comp_self hD_c1 hD_pos 0 _)
  have hderiv : ∀ z, deriv y z = 1 / 2 := fun z ↦ by
    rw [show y = fun w ↦ w / 2 from funext hy_eq]; simp
  have htop : Tendsto y atTop atTop := by
    rw [show y = fun w ↦ w / 2 from funext hy_eq]
    exact Filter.Tendsto.atTop_div_const (by norm_num) tendsto_id
  have hbot : Tendsto y atBot atBot := by
    rw [show y = fun w ↦ w / 2 from funext hy_eq]
    exact Filter.Tendsto.atBot_div_const (by norm_num) tendsto_id
  have hZ_eq := gibbsPartition_bdLamperti1D (V := V) one_pos hD_c1 hD_pos htop hbot
  have hZ_pos : 0 < gibbsPartition volume (1 / 1) V := gibbsPartition_pos (by
    simpa [V, one_div] using integrable_exp_neg_mul_sq (b := (1 : ℝ)) zero_lt_one)
  have hZ_ne : gibbsPartition volume 1 V ≠ 0 := by simpa only [div_one] using hZ_pos.ne'
  have htrue : bdGibbsDensity1D V 1 1 = bdGibbsDensity1D Vhat 1 (y 1) * |deriv y 1| := by
    have h := (bdGibbsDensity1D_bdLamperti1D (V := V) one_pos hD_c1 hD_pos htop hbot).1 1
    rwa [abs_of_pos (by rw [hderiv]; norm_num)]
  have hVhat_eval : ∀ u, bdGibbsDensity1D Vhat 1 u =
      2 * Real.exp (-(4 * u ^ 2)) / gibbsPartition volume (1 / 1) V := fun u ↦ by
    dsimp only [Vhat]
    rw [bdGibbsDensity1D_apply, ← hZ_eq, bdLampertiPotential1D_apply,
      show bdLampertiInv1D D 0 u = x u from rfl, hx_eq u, div_one]
    have hlog4 : Real.exp (Real.log 4 / 2) = 2 := by
      rw [(Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 4)).symm,
        Real.exp_log (Real.sqrt_pos.mpr (by norm_num)),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [show -((2 * u) ^ 2 - 1 / 2 * Real.log (D (2 * u))) = Real.log 4 / 2 + -(4 * u ^ 2) by
      dsimp [D]; ring, Real.exp_add, hlog4]
  refine ⟨hy_eq, hx_eq, ?_, ?_, htrue⟩
  · intro heq
    rw [bdGibbsDensity1D_apply, hVhat_eval, hx_eq, hy_eq, hderiv] at heq
    have h1 : Real.exp (-1) / gibbsPartition volume 1 V =
        Real.exp (-4) / gibbsPartition volume 1 V := by
      dsimp only [V] at heq ⊢
      norm_num at heq ⊢
      rw [heq]; ring
    have h2 := congrArg (· * gibbsPartition volume 1 V) h1
    rw [div_mul_cancel₀ _ hZ_ne, div_mul_cancel₀ _ hZ_ne] at h2
    linarith [Real.exp_injective h2]
  · intro heq
    rw [bdGibbsDensity1D_apply, hVhat_eval, hx_eq, hderiv] at heq
    have h1 : Real.exp (-1) / gibbsPartition volume 1 V =
        Real.exp (-16) / gibbsPartition volume 1 V := by
      dsimp only [V] at heq ⊢
      norm_num at heq ⊢
      rw [heq]; ring
    have h2 := congrArg (· * gibbsPartition volume 1 V) h1
    rw [div_mul_cancel₀ _ hZ_ne, div_mul_cancel₀ _ hZ_ne] at h2
    linarith [Real.exp_injective h2]

/-- Missing-absolute-value counterexample for invariant density transformation on $y(z) = -z$. -/
theorem erratum_invariantLamperti_missing_abs :
    let V : ℝ → ℝ := fun z ↦ z ^ 2
    let y : ℝ → ℝ := fun z ↦ -z
    let x : ℝ → ℝ := fun u ↦ -u
    let Vhat : ℝ → ℝ := coordTransformPotential1D V y x 1
    bdGibbsDensity1D V 1 0 ≠ bdGibbsDensity1D Vhat 1 (y 0) * deriv y 0 ∧
      bdGibbsDensity1D V 1 0 = bdGibbsDensity1D Vhat 1 (y 0) * |deriv y 0| := by
  intro V y x Vhat
  have hderiv : ∀ w, deriv y w = -1 := fun w ↦ by simp [y]
  have hZ_pos : 0 < gibbsPartition volume (1 / 1) V := gibbsPartition_pos (by
    simpa [V, one_div] using integrable_exp_neg_mul_sq (b := (1 : ℝ)) zero_lt_one)
  have htrue : bdGibbsDensity1D V 1 0 = bdGibbsDensity1D Vhat 1 (y 0) * |deriv y 0| :=
    bdGibbsDensity1D_coordTransform1D one_pos contDiff_neg (fun w ↦ by rw [hderiv]; norm_num)
      neg_neg neg_neg 0
  have hpos : 0 < bdGibbsDensity1D V 1 0 := by
    rw [bdGibbsDensity1D_apply]; exact div_pos (Real.exp_pos _) hZ_pos
  refine ⟨fun heq ↦ ?_, htrue⟩
  have hrhs : bdGibbsDensity1D Vhat 1 (y 0) * deriv y 0 = -bdGibbsDensity1D V 1 0 := by
    rw [htrue, hderiv, abs_neg, abs_one, mul_one, mul_neg_one]
  linarith

private lemma exists_nat_one_le_succ_mul {d : ℝ} (hd : 0 < d) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → 1 ≤ ((k : ℝ) + 1) * d := by
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hd
  refine ⟨K, fun k hk ↦ ?_⟩
  have h1 : (K : ℝ) + 1 ≤ k + 1 := by exact_mod_cast Nat.succ_le_succ hk
  have h2 := mul_lt_mul_of_pos_left hK (by positivity : (0 : ℝ) < K + 1)
  rw [mul_one_div_cancel (by positivity : (K : ℝ) + 1 ≠ 0)] at h2
  exact h2.le.trans (mul_le_mul_of_nonneg_right h1 hd.le)

/-- Discrete Riemann-sum convergence for continuous observables on $[0, T]$. -/
theorem tendsto_riemannSum_continuous {φ : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hφ : ContinuousOn φ (Icc 0 T)) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, φ ((n : ℝ) * (T / N)))
      atTop (𝓝 (T⁻¹ * ∫ t in (0 : ℝ)..T, φ t)) := by
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hφ
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt (div_pos hδ hT)
  refine ⟨max (N₀ + 1) 1, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  let h : ℝ := T / N
  have hh_pos : 0 < h := div_pos hT hN_pos
  have hh_lt : h < δ := by
    have h1 : (1 : ℝ) / N ≤ 1 / ((N₀ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast (le_max_left (N₀ + 1) 1).trans hN)
    calc h = T * (1 / N) := by dsimp [h]; ring
      _ ≤ T * (1 / ((N₀ : ℝ) + 1)) := mul_le_mul_of_nonneg_left h1 hT.le
      _ < T * (δ / T) := mul_lt_mul_of_pos_left hN₀ hT
      _ = δ := mul_div_cancel₀ δ hT.ne'
  have hmem : ∀ n ≤ N, (n : ℝ) * h ∈ Icc 0 T := fun n hn ↦ ⟨by positivity, by
    calc (n : ℝ) * h ≤ (N : ℝ) * (T / N) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hh_pos.le
      _ = T := mul_div_cancel₀ T hN_pos.ne'⟩
  have hsub : ∀ k < N, (k : ℝ) * h ≤ ((k + 1 : ℕ) : ℝ) * h ∧
      Icc ((k : ℝ) * h) (((k + 1 : ℕ) : ℝ) * h) ⊆ Icc 0 T := fun k hk ↦
    ⟨by push_cast; nlinarith [hh_pos.le], fun t ht ↦
      ⟨(hmem k hk.le).1.trans ht.1, ht.2.trans (hmem (k + 1) hk).2⟩⟩
  have hsplit : ∫ t in (0 : ℝ)..T, φ t =
      ∑ n ∈ Finset.range N, ∫ t in (n : ℝ) * h..((n + 1 : ℕ) : ℝ) * h, φ t := by
    have hadj := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun k : ℕ ↦ (k : ℝ) * h) (n := N) (f := φ) fun k hk ↦
      (hφ.mono (hsub k hk).2).intervalIntegrable_of_Icc (μ := volume) (hsub k hk).1
    rw [Nat.cast_zero, zero_mul, show (N : ℝ) * h = T from mul_div_cancel₀ T hN_pos.ne'] at hadj
    exact hadj.symm
  have hterm : ∀ n : ℕ, ∫ _ in (n : ℝ) * h..((n + 1 : ℕ) : ℝ) * h, φ ((n : ℝ) * h) =
      h * φ ((n : ℝ) * h) := fun n ↦ by
    rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
  have hsum_eq : (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, φ ((n : ℝ) * h) = T⁻¹ *
      ∑ n ∈ Finset.range N, ∫ _ in (n : ℝ) * h..((n + 1 : ℕ) : ℝ) * h, φ ((n : ℝ) * h) := by
    simp_rw [hterm, ← Finset.mul_sum, ← mul_assoc]
    congr 1; dsimp [h]; field_simp [hT.ne', hN_pos.ne']
  rw [Real.dist_eq, hsum_eq, hsplit, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_pos (inv_pos.mpr hT)]
  have hpanel : ∀ n ∈ Finset.range N,
      |(∫ _ in (n : ℝ) * h..((n + 1 : ℕ) : ℝ) * h, φ ((n : ℝ) * h)) -
          ∫ t in (n : ℝ) * h..((n + 1 : ℕ) : ℝ) * h, φ t| ≤ h * (ε / 2) := fun n hn ↦ by
    have hn_lt := Finset.mem_range.mp hn
    obtain ⟨hle, hI⟩ := hsub n hn_lt
    have hi2 := (hφ.mono hI).intervalIntegrable_of_Icc (μ := volume) hle
    rw [← intervalIntegral.integral_sub intervalIntegrable_const hi2]
    refine (intervalIntegral.abs_integral_le_integral_abs hle).trans ?_
    have hconst : ∫ _ in (n : ℝ) * h..((n + 1 : ℕ) : ℝ) * h, (ε / 2) = h * (ε / 2) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
    refine (intervalIntegral.integral_mono_on hle (intervalIntegrable_const.sub hi2).abs
      (intervalIntegrable_const (c := ε / 2)) fun t ht ↦ ?_).trans_eq hconst
    have hdist : dist ((n : ℝ) * h) t < δ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.1), neg_sub]
      have hlen : ((n + 1 : ℕ) : ℝ) * h - (n : ℝ) * h = h := by push_cast; ring
      linarith [ht.2]
    rw [← Real.dist_eq]
    exact (hδ_uc ((n : ℝ) * h) (hmem n hn_lt.le) t (hI ht) hdist).le
  calc T⁻¹ * |∑ n ∈ Finset.range N, _| ≤ T⁻¹ * ∑ n ∈ Finset.range N, |_| := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ T⁻¹ * ∑ _n ∈ Finset.range N, (h * (ε / 2)) := by
        gcongr with n hn; exact hpanel n hn
    _ = ε / 2 := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, h]
        field_simp [hT.ne', hN_pos.ne']
    _ < ε := half_lt_self hε

/-- Counting-formula convergence for `[a, b]` indicators along continuous paths. -/
theorem tendsto_countingAverage_indicator_Icc {y x : ℝ → ℝ} {T a b : ℝ} (hT : 0 < T)
    (hz : ContinuousOn (fun t ↦ x (y t)) (Icc 0 T))
    (hnull : volume {t ∈ Icc 0 T | x (y t) = a ∨ x (y t) = b} = 0) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
        (Icc a b).indicator (fun _ ↦ (1 : ℝ)) (x (y ((n : ℝ) * (T / N)))))
      atTop (𝓝 (T⁻¹ * ∫ t in (0 : ℝ)..T,
        (Icc a b).indicator (fun _ ↦ (1 : ℝ)) (x (y t)))) ∧
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range (N + 1),
        (Icc a b).indicator (fun _ ↦ (1 : ℝ)) (x (y ((n : ℝ) * (T / N)))))
      atTop (𝓝 (T⁻¹ * ∫ t in (0 : ℝ)..T,
        (Icc a b).indicator (fun _ ↦ (1 : ℝ)) (x (y t)))) := by
  let z : ℝ → ℝ := fun t ↦ x (y t)
  let ind : ℝ → ℝ := (Icc a b).indicator (fun _ ↦ (1 : ℝ))
  let u (k : ℕ) (w : ℝ) : ℝ := max 0 (min 1 ((k + 1 : ℝ) * min (w - a) (b - w)))
  let v (k : ℕ) (w : ℝ) : ℝ := max 0 (min 1 (1 - (k + 1 : ℝ) * max (a - w) (w - b)))
  have hu_cont : ∀ k, Continuous (u k) := fun k ↦ by fun_prop
  have hv_cont : ∀ k, Continuous (v k) := fun k ↦ by fun_prop
  have hu_le : ∀ k w, u k w ≤ ind w := fun k w ↦ by
    dsimp only [ind, u]
    by_cases hw : w ∈ Ioo a b
    · rw [indicator_of_mem (Ioo_subset_Icc_self hw)]; exact max_le zero_le_one (min_le_left _ _)
    · have hmin : min (w - a) (b - w) ≤ 0 := by
        simp only [mem_Ioo, not_and_or, not_lt] at hw
        rcases hw with h | h <;> [exact min_le_of_left_le (by linarith);
          exact min_le_of_right_le (by linarith)]
      have hnonpos : min 1 ((k + 1 : ℝ) * min (w - a) (b - w)) ≤ 0 :=
        (min_le_right _ _).trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hmin)
      rw [max_eq_left hnonpos]
      exact indicator_nonneg (fun _ _ ↦ zero_le_one) w
  have hv_ge : ∀ k w, ind w ≤ v k w := fun k w ↦ by
    dsimp only [ind, v]
    by_cases hw : w ∈ Icc a b
    · rw [indicator_of_mem hw]
      have hmax : max (a - w) (w - b) ≤ 0 := max_le (by linarith [hw.1]) (by linarith [hw.2])
      have h1 : 1 ≤ 1 - (k + 1 : ℝ) * max (a - w) (w - b) := by
        linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℝ) ≤ k + 1) hmax]
      rw [min_eq_left h1, max_eq_right zero_le_one]
    · rw [indicator_of_notMem hw]; exact le_max_left _ _
  have hu_lim : ∀ w, w ≠ a → w ≠ b → Tendsto (fun k ↦ u k w) atTop (𝓝 (ind w)) := fun w ha hb ↦ by
    dsimp only [ind, u]
    by_cases hw : w ∈ Ioo a b
    · rw [indicator_of_mem (Ioo_subset_Icc_self hw)]
      obtain ⟨K, hK⟩ := exists_nat_one_le_succ_mul (lt_min (sub_pos.mpr hw.1) (sub_pos.mpr hw.2))
      exact tendsto_atTop_of_eventually_const (i₀ := K) fun k hk ↦ by
        rw [min_eq_left (hK k hk), max_eq_right zero_le_one]
    · have hw_n : w ∉ Icc a b := fun h ↦ hw ⟨lt_of_le_of_ne h.1 ha.symm, lt_of_le_of_ne h.2 hb⟩
      have hmin : min (w - a) (b - w) ≤ 0 := by
        simp only [mem_Ioo, not_and_or, not_lt] at hw
        rcases hw with h | h <;> [exact min_le_of_left_le (by linarith);
          exact min_le_of_right_le (by linarith)]
      rw [indicator_of_notMem hw_n]
      exact tendsto_const_nhds.congr fun k ↦ (max_eq_left ((min_le_right _ _).trans
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) hmin))).symm
  have hv_lim : ∀ w, w ≠ a → w ≠ b → Tendsto (fun k ↦ v k w) atTop (𝓝 (ind w)) := fun w ha hb ↦ by
    dsimp only [ind, v]
    by_cases hw : w ∈ Icc a b
    · rw [indicator_of_mem hw]
      refine tendsto_const_nhds.congr fun k ↦ ?_
      have hmax : max (a - w) (w - b) ≤ 0 := max_le (by linarith [hw.1]) (by linarith [hw.2])
      have h1 : 1 ≤ 1 - (k + 1 : ℝ) * max (a - w) (w - b) := by
        linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℝ) ≤ k + 1) hmax]
      rw [min_eq_left h1, max_eq_right zero_le_one]
    · rw [indicator_of_notMem hw]
      have hd : 0 < max (a - w) (w - b) := by
        simp only [mem_Icc, not_and_or, not_le] at hw
        rcases hw with h | h <;> [exact lt_max_of_lt_left (sub_pos.mpr h);
          exact lt_max_of_lt_right (sub_pos.mpr h)]
      obtain ⟨K, hK⟩ := exists_nat_one_le_succ_mul hd
      refine tendsto_atTop_of_eventually_const (i₀ := K) fun k hk ↦ ?_
      have hle0 : min 1 (1 - ((k : ℝ) + 1) * max (a - w) (w - b)) ≤ 0 :=
        (min_le_right _ _).trans (sub_nonpos.mpr (hK k hk))
      exact max_eq_left hle0
  have hae_bd : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), z t ≠ a ∧ z t ≠ b := by
    rw [ae_iff, Measure.restrict_apply' measurableSet_Ioc]
    have hsub : {t | ¬(z t ≠ a ∧ z t ≠ b)} ∩ Ioc 0 T ⊆
        {t ∈ Icc 0 T | x (y t) = a ∨ x (y t) = b} := fun t ⟨hnot, ht⟩ ↦ by
      refine ⟨Ioc_subset_Icc_self ht, ?_⟩
      change ¬(x (y t) ≠ a ∧ x (y t) ≠ b) at hnot
      tauto
    exact measure_mono_null hsub hnull
  have hlim_int : ∀ (w : ℕ → ℝ → ℝ), (∀ k, Continuous (w k)) →
      (∀ k r, 0 ≤ w k r ∧ w k r ≤ 1) →
      (∀ r, r ≠ a → r ≠ b → Tendsto (fun k ↦ w k r) atTop (𝓝 (ind r))) →
      Tendsto (fun k ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, w k (z t)) atTop
        (𝓝 (T⁻¹ * ∫ t in (0 : ℝ)..T, ind (z t))) := fun w hw_c hw_b hw_l ↦ by
    simp_rw [intervalIntegral.integral_of_le hT.le]
    refine (tendsto_const_nhds (x := T⁻¹)).mul (tendsto_integral_of_dominated_convergence
      (fun _ ↦ (1 : ℝ)) (fun k ↦ ((hw_c k).comp_continuousOn hz).aestronglyMeasurable
        measurableSet_Icc |>.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
      (integrableOn_const (by simp))
      (fun k ↦ .of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hw_b k _).1]; exact (hw_b k _).2)
      (hae_bd.mono fun t ⟨ha, hb⟩ ↦ hw_l (z t) ha hb))
  have hu_int_lim := hlim_int u hu_cont (fun k r ↦ ⟨le_max_left _ _,
    max_le zero_le_one (min_le_left _ _)⟩) hu_lim
  have hv_int_lim := hlim_int v hv_cont (fun k r ↦ ⟨le_max_left _ _,
    max_le zero_le_one (min_le_left _ _)⟩) hv_lim
  have hmain : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ind (z ((n : ℝ) * (T / N))))
      atTop (𝓝 (T⁻¹ * ∫ t in (0 : ℝ)..T, ind (z t))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let L : ℝ := T⁻¹ * ∫ t in (0 : ℝ)..T, ind (z t)
    obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hu_int_lim (ε / 2) (half_pos hε)
    obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp hv_int_lim (ε / 2) (half_pos hε)
    let K : ℕ := max K₁ K₂
    have hLu : L - ε / 2 < T⁻¹ * ∫ t in (0 : ℝ)..T, u K (z t) := by
      linarith [(abs_lt.mp (Real.dist_eq _ _ ▸ hK₁ K (le_max_left K₁ K₂))).1]
    have hLv : T⁻¹ * ∫ t in (0 : ℝ)..T, v K (z t) < L + ε / 2 := by
      linarith [(abs_lt.mp (Real.dist_eq _ _ ▸ hK₂ K (le_max_right K₁ K₂))).2]
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp
      (tendsto_riemannSum_continuous hT ((hu_cont K).comp_continuousOn hz)) _ (sub_pos.mpr hLu)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp
      (tendsto_riemannSum_continuous hT ((hv_cont K).comp_continuousOn hz)) _ (sub_pos.mpr hLv)
    refine ⟨max N₁ N₂, fun N hN ↦ ?_⟩
    have hsum_u_le : (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, u K (z ((n : ℝ) * (T / N))) ≤
        (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ind (z ((n : ℝ) * (T / N))) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ hu_le K _) (by positivity)
    have hsum_le_v : (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ind (z ((n : ℝ) * (T / N))) ≤
        (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, v K (z ((n : ℝ) * (T / N))) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ hv_ge K _) (by positivity)
    have hu_c := abs_lt.mp (Real.dist_eq _ _ ▸ hN₁ N ((le_max_left N₁ N₂).trans hN))
    have hv_c := abs_lt.mp (Real.dist_eq _ _ ▸ hN₂ N ((le_max_right N₁ N₂).trans hN))
    dsimp only [Function.comp_def, z] at hu_c hv_c
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  refine ⟨hmain, ?_⟩
  have hdiff : (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range (N + 1),
        ind (z ((n : ℝ) * (T / N)))) =
      fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ind (z ((n : ℝ) * (T / N))) +
        (N : ℝ)⁻¹ * ind (z ((N : ℝ) * (T / N))) := by
    ext N; rw [Finset.sum_range_succ, mul_add]
  have htail : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ind (z ((N : ℝ) * (T / N)))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun N : ℕ ↦ (N : ℝ)⁻¹) (.of_forall fun N ↦ ?_)
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)),
      abs_of_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
    exact mul_le_of_le_one_right (inv_nonneg.mpr (Nat.cast_nonneg N))
      (indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) _)
  rw [hdiff]
  simpa only [add_zero] using hmain.add htail

/-- Stochastic discrete-time Birkhoff reweighting theorem for `[a, b]` occupancy under the
1D Lamperti transform. -/
theorem ae_tendsto_countingAverage_bdLamperti1D {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {φ : ℝ → Ω → Ω}
    (herg : IsErgodicSemiflow φ P) (h0 : ∀ ω, φ 0 ω = ω)
    (hadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → ∀ ω, φ (s + t) ω = φ t (φ s ω))
    (hφ_meas : Measurable (Function.uncurry φ))
    (hφ_mp : ∀ ⦃t : ℝ⦄, 0 ≤ t → MeasurePreserving (φ t) P P)
    {D V : ℝ → ℝ} {kT x₀ a b : ℝ} (hkT : 0 < kT) (hD : ContDiff ℝ 1 D) (hD_pos : ∀ z, 0 < D z)
    (htop : Tendsto (bdLampertiMap1D D x₀) atTop atTop)
    (hbot : Tendsto (bdLampertiMap1D D x₀) atBot atBot)
    {y₀ : Ω → ℝ} (hy₀_meas : Measurable y₀)
    (hy₀_law : P.map y₀ = bdGibbsMeasure1D (bdLampertiPotential1D D V kT x₀) kT)
    (hy_cont : ∀ ω, Continuous (fun t : ℝ ↦ y₀ (φ t ω))) :
    (∀ T : ℝ, 0 < T → ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range (N + 1),
      (Icc a b).indicator (fun _ ↦ (1 : ℝ))
        (bdLampertiInv1D D x₀ (y₀ (φ ((n : ℝ) * (T / N)) ω))))
      atTop (𝓝 (flowBirkhoffAverage φ
        (fun ω' ↦ (Icc a b).indicator (fun _ ↦ (1 : ℝ))
          (bdLampertiInv1D D x₀ (y₀ ω'))) T ω))) ∧
    (∀ᵐ ω ∂P, Tendsto (fun T : ℝ ↦ flowBirkhoffAverage φ
      (fun ω' ↦ (Icc a b).indicator (fun _ ↦ (1 : ℝ)) (bdLampertiInv1D D x₀ (y₀ ω'))) T ω)
      atTop (𝓝 ((bdGibbsMeasure1D V kT).real (Icc a b)))) := by
  let y := bdLampertiMap1D D x₀
  let x := bdLampertiInv1D D x₀
  let Vhat := bdLampertiPotential1D D V kT x₀
  have hy_c1 : ContDiff ℝ 1 y := (contDiff_bdLampertiMap1D hD hD_pos x₀).of_le one_le_two
  have hy_pos := deriv_bdLampertiMap1D_pos hD hD_pos x₀
  have hxy := bdLampertiInv1D_comp_self hD hD_pos x₀
  have hsurj := surjective_bdLampertiMap1D hD hD_pos htop hbot
  have hyx : ∀ u, y (x u) = u := fun u ↦ self_comp_bdLampertiInv1D_of_mem_range (hsurj u)
  have hx_diff : Differentiable ℝ x := fun u ↦ by
    have hd : HasDerivAt x (deriv y (x u))⁻¹ u := by
      simpa only [hyx u] using hasDerivAt_inv_of_comp hy_c1 (hy_pos (x u)).ne' hxy
    exact hd.differentiableAt
  have hV_eq : coordTransformPotential1D V y x kT = Vhat :=
    funext (coordTransformPotential1D_bdLampertiMap1D hD hD_pos V kT x₀)
  have hx_map : (bdGibbsMeasure1D Vhat kT).map x = bdGibbsMeasure1D V kT := by
    rw [← hV_eq]
    exact map_bdGibbsMeasure1D_symm_coordTransform1D hkT hy_c1 (fun z ↦ (hy_pos z).ne') hxy hyx
  have hx_mp : MeasurePreserving x (bdGibbsMeasure1D Vhat kT) (bdGibbsMeasure1D V kT) :=
    ⟨hx_diff.continuous.measurable, hx_map⟩
  have hpart1 : ∀ T : ℝ, 0 < T → ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ *
      ∑ n ∈ Finset.range (N + 1),
        (Icc a b).indicator (fun _ ↦ (1 : ℝ)) (x (y₀ (φ ((n : ℝ) * (T / N)) ω))))
      atTop (𝓝 (flowBirkhoffAverage φ
        (fun ω' ↦ (Icc a b).indicator (fun _ ↦ (1 : ℝ)) (x (y₀ ω'))) T ω)) := fun T hT ↦ by
    have hab_m : MeasurableSet ({a, b} : Set ℝ) :=
      (measurableSet_singleton a).union (measurableSet_singleton b)
    have hbd_null : (bdGibbsMeasure1D V kT) ({a, b} : Set ℝ) = 0 :=
      gibbsMeasure_absolutelyContinuous _ _ _
        (measure_union_null Real.volume_singleton Real.volume_singleton)
    let S : Set (ℝ × Ω) := {p | x (y₀ (φ p.1 p.2)) ∈ ({a, b} : Set ℝ)}
    have hS_m : MeasurableSet S :=
      (hx_diff.continuous.measurable.comp (hy₀_meas.comp hφ_meas)) hab_m
    have hzero_prod : ((volume.restrict (Icc 0 T)).prod P) S = 0 := by
      rw [Measure.prod_apply hS_m, lintegral_eq_zero_iff (measurable_measure_prodMk_left hS_m)]
      refine ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ ?_
      have hlaw : P.map (fun ω ↦ x (y₀ (φ t ω))) = bdGibbsMeasure1D V kT := by
        change P.map (x ∘ (y₀ ∘ φ t)) = bdGibbsMeasure1D V kT
        rw [← Measure.map_map hx_diff.continuous.measurable
            (hy₀_meas.comp (hφ_mp ht.1).measurable),
          ← Measure.map_map hy₀_meas (hφ_mp ht.1).measurable, (hφ_mp ht.1).map_eq,
          hy₀_law, hx_mp.map_eq]
      have hm : Measurable (fun ω ↦ x (y₀ (φ t ω))) :=
        hx_diff.continuous.measurable.comp (hy₀_meas.comp (hφ_mp ht.1).measurable)
      change P ((fun ω ↦ x (y₀ (φ t ω))) ⁻¹' ({a, b} : Set ℝ)) = 0
      rw [← Measure.map_apply hm hab_m, hlaw, hbd_null]
    rw [Measure.prod_apply_symm hS_m,
      lintegral_eq_zero_iff (measurable_measure_prodMk_right hS_m)] at hzero_prod
    have hae_slice : ∀ᵐ ω ∂P,
        volume {t ∈ Icc 0 T | x (y₀ (φ t ω)) = a ∨ x (y₀ (φ t ω)) = b} = 0 := by
      filter_upwards [hzero_prod] with ω hω
      have hset : {t ∈ Icc 0 T | x (y₀ (φ t ω)) = a ∨ x (y₀ (φ t ω)) = b} =
          ((fun t ↦ (t, ω)) ⁻¹' S) ∩ Icc 0 T := by
        ext t; simp [S, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rwa [hset, ← Measure.restrict_apply ((measurable_prodMk_right (y := ω)) hS_m)]
    filter_upwards [hae_slice] with ω hω
    simpa only [flowBirkhoffAverage_def, flowOrbitalIntegral_def, smul_eq_mul] using
      (tendsto_countingAverage_indicator_Icc (y := fun t ↦ y₀ (φ t ω)) (x := x) hT
        (hx_diff.continuous.comp_continuousOn (hy_cont ω).continuousOn) hω).2
  refine ⟨hpart1, ?_⟩
  have hind_int : Integrable ((Icc a b).indicator (fun _ ↦ (1 : ℝ))) (bdGibbsMeasure1D V kT) := by
    rw [bdGibbsMeasure1D_def]; exact (integrable_const (1 : ℝ)).indicator measurableSet_Icc
  have havg := (ae_tendsto_flowBirkhoffAverage_bdLamperti1D herg h0 hadd hφ_meas hφ_mp hkT hD
    hD_pos htop hbot hy₀_meas hy₀_law hind_int).1
  have hint_ind : ∫ z, (Icc a b).indicator (fun _ ↦ (1 : ℝ)) z ∂(bdGibbsMeasure1D V kT) =
      (bdGibbsMeasure1D V kT).real (Icc a b) := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one]
  simpa only [hint_ind] using havg

end InvariantLampertiAndReweighting

end Papers.arxiv_2307_02913
