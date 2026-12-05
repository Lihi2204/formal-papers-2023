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

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2302_12608.Predicates

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Time Coordinate Reductions to Canonical Constant-Coefficient Form

This module formalizes the reduction of variable-coefficient multitime PDEs to
canonical constant-coefficient form under:
1. general multitime coordinate transformations $\tau = H(t)$ solving the decoupled transport system
   $\sum_{i=1}^m h^i(t)\,\partial_{t^i} H^j(t) = 1$, including two-way diffeomorphic equivalence;
2. separable antiderivative transformations $\tau^i = \int_{t_0^i}^{t^i} (h^i(s))^{-1}\,ds$,
   including strict monotonicity/antitonicity, image openness, local differentiable inversion,
   and two-way PDE and linear-constraint equivalences; and
3. the two-time ($m = 2$) first-integral construction $H^j(t) = H_0(t) + W^j(I(t))$ (`\label{A-1}`–
   `\label{A-5}`) from the Appendix, including characteristic-curve differentiation, the
   characteristic-curve integral particular solution, the exact Jacobian non-degeneracy criterion,
   a concrete logarithmic witness, and counterexamples refining the Appendix's linear-independence
   remark.

## Main declarations

* `Papers.arxiv_2302_12608.multitimeTransportOp_comp_eq_sum`,
  `Papers.arxiv_2302_12608.multitimeTransportOp_comp_timeMap`: multitime chain rule.
* `Papers.arxiv_2302_12608.isMultitimeRDSolOn_comp_timeMap_iff`,
  `Papers.arxiv_2302_12608.isMultitimeConvectiveRDSolOn_comp_timeMap_iff`,
  `Papers.arxiv_2302_12608.isMultitimeHomogTransportSolOn_comp_timeMap_iff`,
  `Papers.arxiv_2302_12608.isMultitimeUnitTransportSolOn_comp_timeMap_iff`: two-way reductions.
* `Papers.arxiv_2302_12608.separableTimeMap`, `Papers.arxiv_2302_12608.integralTimeMap`,
  `Papers.arxiv_2302_12608.isMultitimeRDSolOn_comp_integralTimeMap`,
  `Papers.arxiv_2302_12608.isMultitimeRDSolOn_comp_integralTimeMap_iff`,
  `Papers.arxiv_2302_12608.isMultitimeConvectiveRDSolOn_comp_integralTimeMap_iff`,
  `Papers.arxiv_2302_12608.isMultitimeHomogTransportSolOn_comp_integralTimeMap_iff`,
  `Papers.arxiv_2302_12608.isMultitimeUnitTransportSolOn_comp_integralTimeMap_iff`: separable
  antiderivative transformation and two-way PDE/constraint equivalences.
* `Papers.arxiv_2302_12608.twoTimeFirstIntegralMap`,
  `Papers.arxiv_2302_12608.hasDerivAt_comp_characteristicCurve`,
  `Papers.arxiv_2302_12608.isMultitimeUnitTransportSolOn_of_firstIntegral_antideriv`,
  `Papers.arxiv_2302_12608.multitimeTransportOp_twoTimeFirstIntegralMap_coord`,
  `Papers.arxiv_2302_12608.isMultitimeRDSolOn_comp_twoTimeFirstIntegralMap`,
  `Papers.arxiv_2302_12608.twoTimeFirstIntegralMap_jacobianDet`,
  `Papers.arxiv_2302_12608.twoTimeFirstIntegralMap_jacobianDet_ne_zero_iff`,
  `Papers.arxiv_2302_12608.twoTimeFirstIntegralMap_log_witness`,
  `Papers.arxiv_2302_12608.twoTimeFirstIntegralMap_linDep_nondegenerate_counterexample`,
  `Papers.arxiv_2302_12608.twoTimeFirstIntegralMap_linIndep_degenerate_counterexample`: Appendix
  two-time construction (`\label{A-1}`–`\label{A-5}`), characteristic curve derivative,
  characteristic-curve antiderivative particular solution, Jacobian non-degeneracy criterion,
  logarithmic witness, and linear-independence counterexamples.

## Source correspondence

* Source file: `main.tex` (`\label{sec-1}` and Appendix).
* `\label{3}`, `\label{5}`: `separableTimeMap`, `integralTimeMap`,
  `hasDerivAt_integralTimeMap_coord`, `isMultitimeRDSolOn_comp_integralTimeMap`,
  `isOpen_image_integralTimeMap_coord`, `isOpen_image_integralTimeMap`,
  `isMultitimeRDSolOn_comp_integralTimeMap_iff`,
  `isMultitimeConvectiveRDSolOn_comp_integralTimeMap_iff`,
  `isMultitimeHomogTransportSolOn_comp_integralTimeMap_iff`,
  `isMultitimeUnitTransportSolOn_comp_integralTimeMap_iff`.
* `\label{A-1}`, `\label{A-3}`: `multitimeTransportOp_comp_eq_sum`,
  `multitimeTransportOp_comp_timeMap`, `isMultitimeRDSolOn_comp_timeMap_iff`.
* `\label{A-4}`, `\label{A-5}`: `twoTimeFirstIntegralMap`, `hasDerivAt_comp_characteristicCurve`,
  `isMultitimeUnitTransportSolOn_of_firstIntegral_antideriv`,
  `multitimeTransportOp_twoTimeFirstIntegralMap_coord`,
  `isMultitimeRDSolOn_comp_twoTimeFirstIntegralMap`, `twoTimeFirstIntegralMap_jacobianDet`,
  `twoTimeFirstIntegralMap_jacobianDet_ne_zero_iff`, `twoTimeFirstIntegralMap_log_witness`,
  `twoTimeFirstIntegralMap_linDep_nondegenerate_counterexample`,
  `twoTimeFirstIntegralMap_linIndep_degenerate_counterexample`.

## Formalization notes

* In the Appendix (`main.tex`, lines 349–350, `arXiv:2302.12608v1`),
  it is remarked that $W^1$ and $W^2$ in `\label{A-4}` should be linearly independent to avoid a
  degenerate transformation. As established by `twoTimeFirstIntegralMap_jacobianDet` and
  `twoTimeFirstIntegralMap_jacobianDet_ne_zero_iff`, the exact non-degeneracy condition is instead
  $(W^2)'(I(t)) - (W^1)'(I(t)) \neq 0$ (together with non-vanishing of the $(H_0, I)$ Jacobian
  determinant). Both directions of the literal linear-independence remark are refuted under
  standard Lean axioms by `twoTimeFirstIntegralMap_linDep_nondegenerate_counterexample`
  ($W^1(z) = z$, $W^2(z) = 2 z$ are linearly dependent yet yield Jacobian determinant
  $(t^1 t^2)^{-1} \neq 0$) and `twoTimeFirstIntegralMap_linIndep_degenerate_counterexample`
  ($W^1(z) = z$, $W^2(z) = z + 1$ are linearly independent yet yield Jacobian determinant $0$).
-/

public section

noncomputable section

namespace Papers.arxiv_2302_12608

open Set Filter Topology MeasureTheory TauCeti

/-! ### General time coordinate reduction -/

section GeneralTimeCoordinateReduction

variable {m n : ℕ} {h : Fin m → CoordinateSpace m → ℝ} {μ k : ℝ} {f : CoordinateSpace n → ℝ}
  {U V W : Set (CoordinateSpace m)} {Ω : Set (CoordinateSpace m × ℝ)}
  {H G : CoordinateSpace m → CoordinateSpace m} {u : CoordinateSpace m → ℝ → ℝ}
  {w v : CoordinateSpace m → ℝ}

/-- Multitime chain-rule identity under an arbitrary differentiable time transformation
$H : \mathbb{R}^m \to \mathbb{R}^m$:
$\sum_{i=1}^m h^i(t)\,\partial_{t^i}(w \circ H)(t) =
\sum_{j=1}^m \bigl(\sum_{i=1}^m h^i(t)\,\partial_{t^i} H^j(t)\bigr)\,
\frac{\partial w}{\partial \tau^j}(H(t))$. -/
theorem multitimeTransportOp_comp_eq_sum {t : CoordinateSpace m}
    (hH : DifferentiableAt ℝ H t) (hw : DifferentiableAt ℝ w (H t)) :
    multitimeTransportOp h (w ∘ H) t =
      ∑ j : Fin m, multitimeTransportOp h (fun t' ↦ H t' j) t * coordinateDeriv [j] w (H t) := by
  set vec : CoordinateSpace m := WithLp.toLp 2 fun i ↦ h i t
  rw [multitimeTransportOp_eq_fderiv (hw.comp t hH), fderiv_comp t hw hH,
    ContinuousLinearMap.comp_apply, (fderiv ℝ w (H t)).apply_eq_sum_single (fderiv ℝ H t vec)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let projL : CoordinateSpace m →L[ℝ] ℝ := EuclideanSpace.proj j
  have hj_fderiv : HasFDerivAt (fun t' ↦ H t' j) (projL.comp (fderiv ℝ H t)) t :=
    projL.hasFDerivAt.comp t hH.hasFDerivAt
  rw [multitimeTransportOp_eq_fderiv hj_fderiv.differentiableAt, hj_fderiv.fderiv,
    ContinuousLinearMap.comp_apply, coordinateDeriv_cons, coordinateDeriv_nil, smul_eq_mul]
  rfl

/-- Canonical reduction of `multitimeTransportOp` along a time map `H` whose coordinate functions
solve the decoupled system $\sum_{i=1}^m h^i(t)\,\partial_{t^i} H^j(t) = 1$ on `U`. -/
theorem multitimeTransportOp_comp_timeMap (hH_diff : ∀ t ∈ U, DifferentiableAt ℝ H t)
    (hH_op : ∀ t ∈ U, ∀ i : Fin m, multitimeTransportOp h (fun t' ↦ H t' i) t = 1)
    {t : CoordinateSpace m} (ht : t ∈ U) (hw : DifferentiableAt ℝ w (H t)) :
    multitimeTransportOp h (w ∘ H) t = canonicalMultitimeOp w (H t) := by
  rw [multitimeTransportOp_comp_eq_sum (hH_diff t ht) hw, canonicalMultitimeOp_def]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hH_op t ht j, one_mul]

/-- Pullback of a canonical convective reaction-diffusion solution `IsConvectiveRDSolOn` along `H`.
-/
theorem IsConvectiveRDSolOn.comp_timeMap (hu : IsConvectiveRDSolOn n μ k f Ω u)
    (hH_diff : ∀ t ∈ U, DifferentiableAt ℝ H t)
    (hH_op : ∀ t ∈ U, ∀ i : Fin m, multitimeTransportOp h (fun t' ↦ H t' i) t = 1) :
    IsMultitimeConvectiveRDSolOn n h μ k f {p | p.1 ∈ U ∧ (H p.1, p.2) ∈ Ω}
      (fun t x ↦ u (H t) x) := by
  refine isMultitimeConvectiveRDSolOn_iff.mpr fun ⟨t, x⟩ ⟨ht, hmem⟩ ↦ ?_
  obtain ⟨hu_diff, hu_cd, hu_pde⟩ := isConvectiveRDSolOn_iff.mp hu (H t, x) hmem
  have hcomp_diff : DifferentiableAt ℝ (Function.uncurry fun t' x' ↦ u (H t') x') (t, x) := by
    change DifferentiableAt ℝ
      (Function.uncurry u ∘ fun q : CoordinateSpace m × ℝ ↦ (H q.1, q.2)) (t, x)
    exact hu_diff.comp (t, x) (((hH_diff t ht).comp (t, x) differentiableAt_fst).prodMk
      differentiableAt_snd)
  refine ⟨hcomp_diff, hu_cd, ?_⟩
  change multitimeTransportOp h ((fun τ ↦ u τ x) ∘ H) t = _
  rw [multitimeTransportOp_comp_timeMap hH_diff hH_op ht (differentiableAt_fst_of_uncurry hu_diff),
    hu_pde]

/-- Pullback of a canonical reaction-diffusion solution `IsCanonicalRDSolOn` along a time coordinate
transformation `H` whose components satisfy $\sum_{i=1}^m h^i(t)\,\partial_{t^i} H^j(t) = 1$. -/
theorem IsCanonicalRDSolOn.comp_timeMap (hu : IsCanonicalRDSolOn n μ f Ω u)
    (hH_diff : ∀ t ∈ U, DifferentiableAt ℝ H t)
    (hH_op : ∀ t ∈ U, ∀ i : Fin m, multitimeTransportOp h (fun t' ↦ H t' i) t = 1) :
    IsMultitimeRDSolOn n h μ f {p | p.1 ∈ U ∧ (H p.1, p.2) ∈ Ω} (fun t x ↦ u (H t) x) :=
  isMultitimeConvectiveRDSolOn_zero_convection_iff.mp <|
    (isConvectiveRDSolOn_zero_convection_iff.mpr hu).comp_timeMap hH_diff hH_op

/-- Pullback of a canonical homogeneous transport solution `IsHomogTransportSolOn` along `H`. -/
theorem IsHomogTransportSolOn.comp_timeMap (hw : IsHomogTransportSolOn V w)
    (hH_diff : ∀ t ∈ U, DifferentiableAt ℝ H t)
    (hH_op : ∀ t ∈ U, ∀ i : Fin m, multitimeTransportOp h (fun t' ↦ H t' i) t = 1) :
    IsMultitimeHomogTransportSolOn h {t ∈ U | H t ∈ V} (w ∘ H) := by
  refine isMultitimeHomogTransportSolOn_iff.mpr fun t ⟨ht, hHt⟩ ↦ ?_
  obtain ⟨hw_diff, hw_eq⟩ := isHomogTransportSolOn_iff.mp hw (H t) hHt
  exact ⟨hw_diff.comp t (hH_diff t ht),
    (multitimeTransportOp_comp_timeMap hH_diff hH_op ht hw_diff).trans hw_eq⟩

/-- Pullback of a canonical unit-rhs transport solution `IsUnitTransportSolOn` along `H`. -/
theorem IsUnitTransportSolOn.comp_timeMap (hv : IsUnitTransportSolOn V v)
    (hH_diff : ∀ t ∈ U, DifferentiableAt ℝ H t)
    (hH_op : ∀ t ∈ U, ∀ i : Fin m, multitimeTransportOp h (fun t' ↦ H t' i) t = 1) :
    IsMultitimeUnitTransportSolOn h {t ∈ U | H t ∈ V} (v ∘ H) := by
  refine isMultitimeUnitTransportSolOn_iff.mpr fun t ⟨ht, hHt⟩ ↦ ?_
  obtain ⟨hv_diff, hv_eq⟩ := isUnitTransportSolOn_iff.mp hv (H t) hHt
  exact ⟨hv_diff.comp t (hH_diff t ht),
    (multitimeTransportOp_comp_timeMap hH_diff hH_op ht hv_diff).trans hv_eq⟩

private lemma differentiableAt_uncurry_of_comp_timeMap {τ : CoordinateSpace m} {x : ℝ}
    (hV : IsOpen V) (hHG : ∀ τ' ∈ V, H (G τ') = τ') (hτ : τ ∈ V)
    (hG_diff : DifferentiableAt ℝ G τ)
    (huH : DifferentiableAt ℝ (Function.uncurry fun t y ↦ u (H t) y) (G τ, x)) :
    DifferentiableAt ℝ (Function.uncurry u) (τ, x) := by
  have hcomp : DifferentiableAt ℝ (Function.uncurry fun τ' y ↦ u (H (G τ')) y) (τ, x) := by
    change DifferentiableAt ℝ
      ((Function.uncurry fun t y ↦ u (H t) y) ∘
        fun q : CoordinateSpace m × ℝ ↦ (G q.1, q.2)) (τ, x)
    exact huH.comp (τ, x) ((hG_diff.comp (τ, x) differentiableAt_fst).prodMk differentiableAt_snd)
  have hev : Function.uncurry u =ᶠ[𝓝 (τ, x)]
      Function.uncurry fun τ' y ↦ u (H (G τ')) y := by
    filter_upwards [(hV.prod isOpen_univ).mem_nhds ⟨hτ, trivial⟩] with q hq
    simp [Function.uncurry, hHG q.1 hq.1]
  exact hcomp.congr_of_eventuallyEq hev

private lemma differentiableAt_of_comp_timeMap {τ : CoordinateSpace m}
    (hV : IsOpen V) (hHG : ∀ τ' ∈ V, H (G τ') = τ') (hτ : τ ∈ V)
    (hG_diff : DifferentiableAt ℝ G τ) (hwH : DifferentiableAt ℝ (w ∘ H) (G τ)) :
    DifferentiableAt ℝ w τ := by
  have hev : w =ᶠ[𝓝 τ] fun τ' ↦ w (H (G τ')) := by
    filter_upwards [hV.mem_nhds hτ] with τ' hτ' using (congrArg w (hHG τ' hτ')).symm
  exact (hwH.comp τ hG_diff).congr_of_eventuallyEq hev

/-- Two-way equivalence between the variable-coefficient multitime convective reaction-diffusion
PDE and its canonical form under an invertible differentiable time transformation `H : U ↔ V` with
open target `V`. -/
theorem isMultitimeConvectiveRDSolOn_comp_timeMap_iff
    (hV : IsOpen V) (hG_maps : Set.MapsTo G V U) (hHG : ∀ τ ∈ V, H (G τ) = τ)
    (hH_diff : ∀ t ∈ U, DifferentiableAt ℝ H t) (hG_diff : ∀ τ ∈ V, DifferentiableAt ℝ G τ)
    (hH_op : ∀ t ∈ U, ∀ i : Fin m, multitimeTransportOp h (fun t' ↦ H t' i) t = 1)
    (hΩ : ∀ q ∈ Ω, q.1 ∈ V) :
    IsMultitimeConvectiveRDSolOn n h μ k f {p | p.1 ∈ U ∧ (H p.1, p.2) ∈ Ω}
        (fun t x ↦ u (H t) x) ↔
      IsConvectiveRDSolOn n μ k f Ω u := by
  refine ⟨fun huH ↦ isConvectiveRDSolOn_iff.mpr fun ⟨τ, x⟩ hq ↦ ?_,
    fun hu ↦ hu.comp_timeMap hH_diff hH_op⟩
  have hτ : τ ∈ V := hΩ (τ, x) hq
  have ht : G τ ∈ U := hG_maps hτ
  obtain ⟨huH_diff, huH_cd, huH_pde⟩ :=
    isMultitimeConvectiveRDSolOn_iff.mp huH (G τ, x) ⟨ht, by simpa [hHG τ hτ] using hq⟩
  have hu_diff : DifferentiableAt ℝ (Function.uncurry u) (τ, x) :=
    differentiableAt_uncurry_of_comp_timeMap hV hHG hτ (hG_diff τ hτ) huH_diff
  have hslice_diff : DifferentiableAt ℝ (fun τ' ↦ u τ' x) (H (G τ)) := by
    rw [hHG τ hτ]; exact differentiableAt_fst_of_uncurry hu_diff
  have hpde : canonicalMultitimeOp (fun τ' ↦ u τ' x) τ =
      μ * iteratedDeriv n (u τ) x - k * deriv (u τ) x + f (spatialJet n (u τ) x) := by
    have hop := multitimeTransportOp_comp_timeMap hH_diff hH_op ht hslice_diff
    dsimp only at huH_pde
    change multitimeTransportOp h ((fun τ' ↦ u τ' x) ∘ H) (G τ) = _ at huH_pde
    rwa [hop, hHG τ hτ] at huH_pde
  refine ⟨hu_diff, ?_, hpde⟩
  dsimp only at huH_cd; rwa [hHG τ hτ] at huH_cd

/-- Two-way equivalence between the variable-coefficient multitime reaction-diffusion PDE on
`{p | p.1 ∈ U ∧ (H p.1, p.2) ∈ Ω}` and its canonical form on `Ω ⊆ V × ℝ` under an invertible
differentiable time transformation `H : U ↔ V` with open target `V`. -/
theorem isMultitimeRDSolOn_comp_timeMap_iff
    (hV : IsOpen V) (hG_maps : Set.MapsTo G V U) (hHG : ∀ τ ∈ V, H (G τ) = τ)
    (hH_diff : ∀ t ∈ U, DifferentiableAt ℝ H t) (hG_diff : ∀ τ ∈ V, DifferentiableAt ℝ G τ)
    (hH_op : ∀ t ∈ U, ∀ i : Fin m, multitimeTransportOp h (fun t' ↦ H t' i) t = 1)
    (hΩ : ∀ q ∈ Ω, q.1 ∈ V) :
    IsMultitimeRDSolOn n h μ f {p | p.1 ∈ U ∧ (H p.1, p.2) ∈ Ω} (fun t x ↦ u (H t) x) ↔
      IsCanonicalRDSolOn n μ f Ω u := by
  rw [← isMultitimeConvectiveRDSolOn_zero_convection_iff, ← isConvectiveRDSolOn_zero_convection_iff]
  exact isMultitimeConvectiveRDSolOn_comp_timeMap_iff hV hG_maps hHG hH_diff hG_diff hH_op hΩ

/-- Two-way equivalence between the weighted and canonical homogeneous transport constraints under
an invertible differentiable time transformation `H : U ↔ V` with open target `V`. -/
theorem isMultitimeHomogTransportSolOn_comp_timeMap_iff
    (hV : IsOpen V) (hG_maps : Set.MapsTo G V U) (hHG : ∀ τ ∈ V, H (G τ) = τ)
    (hH_diff : ∀ t ∈ U, DifferentiableAt ℝ H t) (hG_diff : ∀ τ ∈ V, DifferentiableAt ℝ G τ)
    (hH_op : ∀ t ∈ U, ∀ i : Fin m, multitimeTransportOp h (fun t' ↦ H t' i) t = 1) (hW : W ⊆ V) :
    IsMultitimeHomogTransportSolOn h {t ∈ U | H t ∈ W} (w ∘ H) ↔ IsHomogTransportSolOn W w := by
  refine ⟨fun hwH ↦ isHomogTransportSolOn_iff.mpr fun τ hτW ↦ ?_,
    fun hw ↦ hw.comp_timeMap hH_diff hH_op⟩
  have hτ : τ ∈ V := hW hτW
  have ht : G τ ∈ U := hG_maps hτ
  obtain ⟨hwH_diff, hwH_eq⟩ :=
    isMultitimeHomogTransportSolOn_iff.mp hwH (G τ) ⟨ht, by simpa [hHG τ hτ] using hτW⟩
  have hw_diff : DifferentiableAt ℝ w τ :=
    differentiableAt_of_comp_timeMap hV hHG hτ (hG_diff τ hτ) hwH_diff
  have hw_diff' : DifferentiableAt ℝ w (H (G τ)) := by rwa [hHG τ hτ]
  rw [multitimeTransportOp_comp_timeMap hH_diff hH_op ht hw_diff', hHG τ hτ] at hwH_eq
  exact ⟨hw_diff, hwH_eq⟩

/-- Two-way equivalence between the weighted and canonical unit-rhs transport constraints under an
invertible differentiable time transformation `H : U ↔ V` with open target `V`. -/
theorem isMultitimeUnitTransportSolOn_comp_timeMap_iff
    (hV : IsOpen V) (hG_maps : Set.MapsTo G V U) (hHG : ∀ τ ∈ V, H (G τ) = τ)
    (hH_diff : ∀ t ∈ U, DifferentiableAt ℝ H t) (hG_diff : ∀ τ ∈ V, DifferentiableAt ℝ G τ)
    (hH_op : ∀ t ∈ U, ∀ i : Fin m, multitimeTransportOp h (fun t' ↦ H t' i) t = 1) (hW : W ⊆ V) :
    IsMultitimeUnitTransportSolOn h {t ∈ U | H t ∈ W} (v ∘ H) ↔ IsUnitTransportSolOn W v := by
  refine ⟨fun hvH ↦ isUnitTransportSolOn_iff.mpr fun τ hτW ↦ ?_,
    fun hv ↦ hv.comp_timeMap hH_diff hH_op⟩
  have hτ : τ ∈ V := hW hτW
  have ht : G τ ∈ U := hG_maps hτ
  obtain ⟨hvH_diff, hvH_eq⟩ :=
    isMultitimeUnitTransportSolOn_iff.mp hvH (G τ) ⟨ht, by simpa [hHG τ hτ] using hτW⟩
  have hv_diff : DifferentiableAt ℝ v τ :=
    differentiableAt_of_comp_timeMap hV hHG hτ (hG_diff τ hτ) hvH_diff
  have hv_diff' : DifferentiableAt ℝ v (H (G τ)) := by rwa [hHG τ hτ]
  rw [multitimeTransportOp_comp_timeMap hH_diff hH_op ht hv_diff', hHG τ hτ] at hvH_eq
  exact ⟨hv_diff, hvH_eq⟩

end GeneralTimeCoordinateReduction

/-! ### Separable antiderivative time transformation -/

section SeparableTimeMap

variable {m n : ℕ} {h Φ : Fin m → ℝ → ℝ} {I : Fin m → Set ℝ} {U V : Set (CoordinateSpace m)}
  {t₀ : CoordinateSpace m} {μ k : ℝ} {f : CoordinateSpace n → ℝ} {Ω : Set (CoordinateSpace m × ℝ)}
  {u : CoordinateSpace m → ℝ → ℝ} {w v : CoordinateSpace m → ℝ}

/-- Componentwise separable time coordinate transformation
$\tau = (\Phi_1(t^1), \dots, \Phi_m(t^m)) \in \mathbb{R}^m$. -/
def separableTimeMap (Φ : Fin m → ℝ → ℝ) (t : CoordinateSpace m) : CoordinateSpace m :=
  WithLp.toLp 2 fun i ↦ Φ i (t i)

theorem separableTimeMap_def (Φ : Fin m → ℝ → ℝ) (t : CoordinateSpace m) :
    separableTimeMap Φ t = WithLp.toLp 2 fun i ↦ Φ i (t i) := (rfl)

@[simp, grind =]
theorem separableTimeMap_apply (Φ : Fin m → ℝ → ℝ) (t : CoordinateSpace m) (i : Fin m) :
    separableTimeMap Φ t i = Φ i (t i) := (rfl)

/-- `separableTimeMap Φ` is differentiable at `t` whenever each scalar component `Φ i` is
differentiable at `t i`. -/
theorem differentiableAt_separableTimeMap {t : CoordinateSpace m}
    (hΦ : ∀ i : Fin m, DifferentiableAt ℝ (Φ i) (t i)) :
    DifferentiableAt ℝ (separableTimeMap Φ) t := by
  rw [differentiableAt_piLp]
  intro i
  let projL : CoordinateSpace m →L[ℝ] ℝ := EuclideanSpace.proj i
  exact (hΦ i).comp t projL.differentiableAt

/-- First-order coordinate derivative `[i]` of the `j`-th component of `separableTimeMap Φ` equals
`d` when `i = j` and `0` otherwise. -/
theorem coordinateDeriv_separableTimeMap_coord {t : CoordinateSpace m} {j : Fin m} {d : ℝ}
    (hΦj : HasDerivAt (Φ j) d (t j)) (i : Fin m) :
    coordinateDeriv [i] (fun t' ↦ separableTimeMap Φ t' j) t = if i = j then d else 0 := by
  let projL : CoordinateSpace m →L[ℝ] ℝ := EuclideanSpace.proj j
  have hcomp : HasFDerivAt (fun t' : CoordinateSpace m ↦ Φ j (t' j)) (d • projL) t :=
    hΦj.comp_hasFDerivAt t projL.hasFDerivAt
  rw [coordinateDeriv_cons, coordinateDeriv_nil]
  change fderiv ℝ (fun t' : CoordinateSpace m ↦ Φ j (t' j)) t (EuclideanSpace.single i 1) = _
  rw [hcomp.fderiv, smul_apply]
  change d • (EuclideanSpace.single i (1 : ℝ) j) = _
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- If each scalar coordinate map `Φ i` has derivative `1 / h i (t i)` at `t i` with
`h i (t i) ≠ 0`, then every component of `separableTimeMap Φ` satisfies the unit transport
identity `multitimeTransportOp (fun i t' ↦ h i (t' i)) (fun t' ↦ separableTimeMap Φ t' j) t = 1`.
-/
theorem multitimeTransportOp_separableTimeMap_coord {t : CoordinateSpace m}
    (hh : ∀ i : Fin m, h i (t i) ≠ 0)
    (hΦ : ∀ i : Fin m, HasDerivAt (Φ i) (1 / h i (t i)) (t i)) (j : Fin m) :
    multitimeTransportOp (fun i t' ↦ h i (t' i)) (fun t' ↦ separableTimeMap Φ t' j) t = 1 := by
  rw [multitimeTransportOp_def]
  have hsum : (∑ i : Fin m, h i (t i) * coordinateDeriv [i] (fun t' ↦ separableTimeMap Φ t' j) t) =
      ∑ i : Fin m, if i = j then h j (t j) * (1 / h j (t j)) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coordinateDeriv_separableTimeMap_coord (hΦ j) i]
    split_ifs with hij
    · subst hij; rfl
    · simp
  rw [hsum, Finset.sum_ite_eq' Finset.univ j]
  simp [hh j]

/-- Separable time coordinate reduction of `multitimeTransportOp` to `canonicalMultitimeOp`. -/
theorem multitimeTransportOp_comp_separableTimeMap
    (hh : ∀ t ∈ U, ∀ i : Fin m, h i (t i) ≠ 0)
    (hΦ : ∀ t ∈ U, ∀ i : Fin m, HasDerivAt (Φ i) (1 / h i (t i)) (t i))
    {t : CoordinateSpace m} (ht : t ∈ U) (hw : DifferentiableAt ℝ w (separableTimeMap Φ t)) :
    multitimeTransportOp (fun i t' ↦ h i (t' i)) (w ∘ separableTimeMap Φ) t =
      canonicalMultitimeOp w (separableTimeMap Φ t) :=
  multitimeTransportOp_comp_timeMap
    (fun t' ht' ↦ differentiableAt_separableTimeMap fun i ↦ (hΦ t' ht' i).differentiableAt)
    (fun t' ht' j ↦ multitimeTransportOp_separableTimeMap_coord (hh t' ht') (hΦ t' ht') j)
    ht hw

/-- Pullback of a canonical reaction-diffusion solution along `separableTimeMap Φ`. -/
theorem IsCanonicalRDSolOn.comp_separableTimeMap (hu : IsCanonicalRDSolOn n μ f Ω u)
    (hh : ∀ t ∈ U, ∀ i : Fin m, h i (t i) ≠ 0)
    (hΦ : ∀ t ∈ U, ∀ i : Fin m, HasDerivAt (Φ i) (1 / h i (t i)) (t i)) :
    IsMultitimeRDSolOn n (fun i t' ↦ h i (t' i)) μ f
      {p | p.1 ∈ U ∧ (separableTimeMap Φ p.1, p.2) ∈ Ω}
      (fun t x ↦ u (separableTimeMap Φ t) x) :=
  hu.comp_timeMap
    (fun t ht ↦ differentiableAt_separableTimeMap fun i ↦ (hΦ t ht i).differentiableAt)
    (fun t ht j ↦ multitimeTransportOp_separableTimeMap_coord (hh t ht) (hΦ t ht) j)

/-- Pullback of a canonical convective reaction-diffusion solution along `separableTimeMap Φ`. -/
theorem IsConvectiveRDSolOn.comp_separableTimeMap (hu : IsConvectiveRDSolOn n μ k f Ω u)
    (hh : ∀ t ∈ U, ∀ i : Fin m, h i (t i) ≠ 0)
    (hΦ : ∀ t ∈ U, ∀ i : Fin m, HasDerivAt (Φ i) (1 / h i (t i)) (t i)) :
    IsMultitimeConvectiveRDSolOn n (fun i t' ↦ h i (t' i)) μ k f
      {p | p.1 ∈ U ∧ (separableTimeMap Φ p.1, p.2) ∈ Ω}
      (fun t x ↦ u (separableTimeMap Φ t) x) :=
  hu.comp_timeMap
    (fun t ht ↦ differentiableAt_separableTimeMap fun i ↦ (hΦ t ht i).differentiableAt)
    (fun t ht j ↦ multitimeTransportOp_separableTimeMap_coord (hh t ht) (hΦ t ht) j)

/-- Pullback of a canonical homogeneous transport solution along `separableTimeMap Φ`. -/
theorem IsHomogTransportSolOn.comp_separableTimeMap (hw : IsHomogTransportSolOn V w)
    (hh : ∀ t ∈ U, ∀ i : Fin m, h i (t i) ≠ 0)
    (hΦ : ∀ t ∈ U, ∀ i : Fin m, HasDerivAt (Φ i) (1 / h i (t i)) (t i)) :
    IsMultitimeHomogTransportSolOn (fun i t' ↦ h i (t' i))
      {t ∈ U | separableTimeMap Φ t ∈ V} (w ∘ separableTimeMap Φ) :=
  hw.comp_timeMap
    (fun t ht ↦ differentiableAt_separableTimeMap fun i ↦ (hΦ t ht i).differentiableAt)
    (fun t ht j ↦ multitimeTransportOp_separableTimeMap_coord (hh t ht) (hΦ t ht) j)

/-- Pullback of a canonical unit-rhs transport solution along `separableTimeMap Φ`. -/
theorem IsUnitTransportSolOn.comp_separableTimeMap (hv : IsUnitTransportSolOn V v)
    (hh : ∀ t ∈ U, ∀ i : Fin m, h i (t i) ≠ 0)
    (hΦ : ∀ t ∈ U, ∀ i : Fin m, HasDerivAt (Φ i) (1 / h i (t i)) (t i)) :
    IsMultitimeUnitTransportSolOn (fun i t' ↦ h i (t' i))
      {t ∈ U | separableTimeMap Φ t ∈ V} (v ∘ separableTimeMap Φ) :=
  hv.comp_timeMap
    (fun t ht ↦ differentiableAt_separableTimeMap fun i ↦ (hΦ t ht i).differentiableAt)
    (fun t ht j ↦ multitimeTransportOp_separableTimeMap_coord (hh t ht) (hΦ t ht) j)

/-- Explicit antiderivative time coordinate transformation
$\tau^i = \int_{t_0^i}^{t^i} (h^i(s))^{-1}\,ds$ ($i = 1, \dots, m$) reducing separable
variable-coefficient multitime PDEs to canonical constant-coefficient form. -/
def integralTimeMap (h : Fin m → ℝ → ℝ) (t₀ t : CoordinateSpace m) : CoordinateSpace m :=
  WithLp.toLp 2 fun i ↦ ∫ s in t₀ i..t i, (h i s)⁻¹

theorem integralTimeMap_def (h : Fin m → ℝ → ℝ) (t₀ t : CoordinateSpace m) :
    integralTimeMap h t₀ t = WithLp.toLp 2 fun i ↦ ∫ s in t₀ i..t i, (h i s)⁻¹ := (rfl)

@[simp, grind =]
theorem integralTimeMap_apply (h : Fin m → ℝ → ℝ) (t₀ t : CoordinateSpace m) (i : Fin m) :
    integralTimeMap h t₀ t i = ∫ s in t₀ i..t i, (h i s)⁻¹ := (rfl)

theorem integralTimeMap_eq_separableTimeMap (h : Fin m → ℝ → ℝ) (t₀ : CoordinateSpace m) :
    integralTimeMap h t₀ = separableTimeMap (fun i s ↦ ∫ r in t₀ i..s, (h i r)⁻¹) := (rfl)

@[simp, grind =]
theorem integralTimeMap_self (h : Fin m → ℝ → ℝ) (t₀ : CoordinateSpace m) :
    integralTimeMap h t₀ t₀ = 0 := by ext i; simp [integralTimeMap_apply]

/-- Fundamental theorem of calculus for each coordinate of `integralTimeMap`: if `I i` is open,
contains the closed interval between `t₀ i` and `t i`, and `h i` is continuous and nonvanishing on
`I i`, then $s \mapsto \int_{t_0^i}^s (h^i(r))^{-1}\,dr$ has derivative `1 / h i (t i)` at `t i`.
-/
theorem hasDerivAt_integralTimeMap_coord {t : CoordinateSpace m} {i : Fin m}
    (hI : IsOpen (I i)) (hsub : Set.uIcc (t₀ i) (t i) ⊆ I i)
    (hcont : ContinuousOn (h i) (I i)) (hne : ∀ s ∈ I i, h i s ≠ 0) :
    HasDerivAt (fun s ↦ ∫ r in t₀ i..s, (h i r)⁻¹) (1 / h i (t i)) (t i) := by
  have hinv_cont : ContinuousOn (fun r ↦ (h i r)⁻¹) (I i) := hcont.inv₀ hne
  have hti : t i ∈ I i := hsub right_mem_uIcc
  have hint : IntervalIntegrable (fun r ↦ (h i r)⁻¹) volume (t₀ i) (t i) :=
    (hinv_cont.mono hsub).intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter (fun r ↦ (h i r)⁻¹) (𝓝 (t i)) volume :=
    hinv_cont.stronglyMeasurableAtFilter hI (t i) hti
  have hcat : ContinuousAt (fun r ↦ (h i r)⁻¹) (t i) := hinv_cont.continuousAt (hI.mem_nhds hti)
  rw [one_div]
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas hcat

/-- Canonical reduction of `multitimeTransportOp` along `integralTimeMap h t₀` on any time domain
`U` whose coordinate segments to `t₀` lie inside open sets `I i` where `h i` is continuous and
nonvanishing. -/
theorem multitimeTransportOp_comp_integralTimeMap
    (hI : ∀ i, IsOpen (I i)) (hsub : ∀ t ∈ U, ∀ i, Set.uIcc (t₀ i) (t i) ⊆ I i)
    (hcont : ∀ i, ContinuousOn (h i) (I i)) (hne : ∀ i, ∀ s ∈ I i, h i s ≠ 0)
    {t : CoordinateSpace m} (ht : t ∈ U) (hw : DifferentiableAt ℝ w (integralTimeMap h t₀ t)) :
    multitimeTransportOp (fun i t' ↦ h i (t' i)) (w ∘ integralTimeMap h t₀) t =
      canonicalMultitimeOp w (integralTimeMap h t₀ t) :=
  multitimeTransportOp_comp_separableTimeMap
    (fun t' ht' i ↦ hne i (t' i) (hsub t' ht' i right_mem_uIcc))
    (fun t' ht' i ↦ hasDerivAt_integralTimeMap_coord (hI i) (hsub t' ht' i) (hcont i) (hne i))
    ht hw

/-- Reduction of the separable variable-coefficient multitime reaction-diffusion PDE to canonical
form via `integralTimeMap h t₀`. -/
theorem isMultitimeRDSolOn_comp_integralTimeMap (hu : IsCanonicalRDSolOn n μ f Ω u)
    (hI : ∀ i, IsOpen (I i)) (hsub : ∀ t ∈ U, ∀ i, Set.uIcc (t₀ i) (t i) ⊆ I i)
    (hcont : ∀ i, ContinuousOn (h i) (I i)) (hne : ∀ i, ∀ s ∈ I i, h i s ≠ 0) :
    IsMultitimeRDSolOn n (fun i t' ↦ h i (t' i)) μ f
      {p | p.1 ∈ U ∧ (integralTimeMap h t₀ p.1, p.2) ∈ Ω}
      (fun t x ↦ u (integralTimeMap h t₀ t) x) :=
  hu.comp_separableTimeMap
    (fun t ht i ↦ hne i (t i) (hsub t ht i right_mem_uIcc))
    (fun t ht i ↦ hasDerivAt_integralTimeMap_coord (hI i) (hsub t ht i) (hcont i) (hne i))

/-- Simultaneous reduction of the separable variable-coefficient multitime convective
reaction-diffusion PDE via `integralTimeMap h t₀`. -/
theorem isMultitimeConvectiveRDSolOn_comp_integralTimeMap (hu : IsConvectiveRDSolOn n μ k f Ω u)
    (hI : ∀ i, IsOpen (I i)) (hsub : ∀ t ∈ U, ∀ i, Set.uIcc (t₀ i) (t i) ⊆ I i)
    (hcont : ∀ i, ContinuousOn (h i) (I i)) (hne : ∀ i, ∀ s ∈ I i, h i s ≠ 0) :
    IsMultitimeConvectiveRDSolOn n (fun i t' ↦ h i (t' i)) μ k f
      {p | p.1 ∈ U ∧ (integralTimeMap h t₀ p.1, p.2) ∈ Ω}
      (fun t x ↦ u (integralTimeMap h t₀ t) x) :=
  hu.comp_separableTimeMap
    (fun t ht i ↦ hne i (t i) (hsub t ht i right_mem_uIcc))
    (fun t ht i ↦ hasDerivAt_integralTimeMap_coord (hI i) (hsub t ht i) (hcont i) (hne i))

/-- Simultaneous reduction of the separable homogeneous multitime transport constraint via
`integralTimeMap h t₀`. -/
theorem isMultitimeHomogTransportSolOn_comp_integralTimeMap (hw : IsHomogTransportSolOn V w)
    (hI : ∀ i, IsOpen (I i)) (hsub : ∀ t ∈ U, ∀ i, Set.uIcc (t₀ i) (t i) ⊆ I i)
    (hcont : ∀ i, ContinuousOn (h i) (I i)) (hne : ∀ i, ∀ s ∈ I i, h i s ≠ 0) :
    IsMultitimeHomogTransportSolOn (fun i t' ↦ h i (t' i))
      {t ∈ U | integralTimeMap h t₀ t ∈ V} (w ∘ integralTimeMap h t₀) :=
  hw.comp_separableTimeMap
    (fun t ht i ↦ hne i (t i) (hsub t ht i right_mem_uIcc))
    (fun t ht i ↦ hasDerivAt_integralTimeMap_coord (hI i) (hsub t ht i) (hcont i) (hne i))

/-- Simultaneous reduction of the separable unit-rhs multitime transport constraint via
`integralTimeMap h t₀`. -/
theorem isMultitimeUnitTransportSolOn_comp_integralTimeMap (hv : IsUnitTransportSolOn V v)
    (hI : ∀ i, IsOpen (I i)) (hsub : ∀ t ∈ U, ∀ i, Set.uIcc (t₀ i) (t i) ⊆ I i)
    (hcont : ∀ i, ContinuousOn (h i) (I i)) (hne : ∀ i, ∀ s ∈ I i, h i s ≠ 0) :
    IsMultitimeUnitTransportSolOn (fun i t' ↦ h i (t' i))
      {t ∈ U | integralTimeMap h t₀ t ∈ V} (v ∘ integralTimeMap h t₀) :=
  hv.comp_separableTimeMap
    (fun t ht i ↦ hne i (t i) (hsub t ht i right_mem_uIcc))
    (fun t ht i ↦ hasDerivAt_integralTimeMap_coord (hI i) (hsub t ht i) (hcont i) (hne i))

private lemma uIcc_subset_Ioo {a b x y : ℝ} (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) :
    uIcc x y ⊆ Ioo a b :=
  ordConnected_Ioo.uIcc_subset hx hy

private lemma hasDerivAt_integralTimeMap_coord_scalar {a b : Fin m → ℝ} {i : Fin m} {s : ℝ}
    (ht₀ : t₀ i ∈ Ioo (a i) (b i)) (hs : s ∈ Ioo (a i) (b i))
    (hcont : ContinuousOn (h i) (Ioo (a i) (b i)))
    (hne : ∀ r ∈ Ioo (a i) (b i), h i r ≠ 0) :
    HasDerivAt (fun r' ↦ ∫ r in t₀ i..r', (h i r)⁻¹) (1 / h i s) s :=
  hasDerivAt_integralTimeMap_coord (I := fun _ ↦ Ioo (a i) (b i))
    (t := WithLp.toLp 2 fun _ ↦ s) isOpen_Ioo (uIcc_subset_Ioo ht₀ hs) hcont hne

private lemma strictMonoOn_or_strictAntiOn_integralTimeMap_coord {a b : Fin m → ℝ} {i : Fin m}
    (ht₀ : t₀ i ∈ Ioo (a i) (b i)) (hcont : ContinuousOn (h i) (Ioo (a i) (b i)))
    (hne : ∀ s ∈ Ioo (a i) (b i), h i s ≠ 0) :
    StrictMonoOn (fun s ↦ ∫ r in t₀ i..s, (h i r)⁻¹) (Ioo (a i) (b i)) ∨
      StrictAntiOn (fun s ↦ ∫ r in t₀ i..s, (h i r)⁻¹) (Ioo (a i) (b i)) := by
  have hΦ_deriv : ∀ s ∈ Ioo (a i) (b i),
      HasDerivAt (fun r' ↦ ∫ r in t₀ i..r', (h i r)⁻¹) (1 / h i s) s :=
    fun s hs ↦ hasDerivAt_integralTimeMap_coord_scalar ht₀ hs hcont hne
  have hΦ_cont : ContinuousOn (fun s ↦ ∫ r in t₀ i..s, (h i r)⁻¹) (Ioo (a i) (b i)) :=
    fun s hs ↦ (hΦ_deriv s hs).continuousAt.continuousWithinAt
  rcases lt_or_gt_of_ne (hne (t₀ i) ht₀) with hneg₀ | hpos₀
  · right
    refine strictAntiOn_of_deriv_neg (convex_Ioo (a i) (b i)) hΦ_cont fun s hs ↦ ?_
    rw [interior_Ioo] at hs
    have hs_neg : h i s < 0 := by
      by_contra! hs_nonneg
      have hsub : uIcc (t₀ i) s ⊆ Ioo (a i) (b i) := uIcc_subset_Ioo ht₀ hs
      have h0 : (0 : ℝ) ∈ uIcc (h i (t₀ i)) (h i s) :=
        mem_uIcc.mpr (Or.inl ⟨hneg₀.le, hs_nonneg⟩)
      obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_uIcc (hcont.mono hsub) h0
      exact hne c (hsub hc_mem) hc_eq
    rw [(hΦ_deriv s hs).deriv]
    exact one_div_neg.mpr hs_neg
  · left
    refine strictMonoOn_of_deriv_pos (convex_Ioo (a i) (b i)) hΦ_cont fun s hs ↦ ?_
    rw [interior_Ioo] at hs
    have hs_pos : 0 < h i s := by
      by_contra! hs_nonpos
      have hsub : uIcc (t₀ i) s ⊆ Ioo (a i) (b i) := uIcc_subset_Ioo ht₀ hs
      have h0 : (0 : ℝ) ∈ uIcc (h i (t₀ i)) (h i s) :=
        mem_uIcc.mpr (Or.inr ⟨hs_nonpos, hpos₀.le⟩)
      obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_uIcc (hcont.mono hsub) h0
      exact hne c (hsub hc_mem) hc_eq
    rw [(hΦ_deriv s hs).deriv]
    exact one_div_pos.mpr hs_pos

private lemma isOpen_image_of_strictMonoOn_or_strictAntiOn {Φ : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hcont : ContinuousOn Φ U)
    (hmon : StrictMonoOn Φ U ∨ StrictAntiOn Φ U) : IsOpen (Φ '' U) := by
  rw [Metric.isOpen_iff]
  rintro y ⟨x, hxU, rfl⟩
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hU x hxU
  have hIcc_sub : Icc (x - r / 2) (x + r / 2) ⊆ U := by
    rintro z ⟨hz₁, hz₂⟩
    apply hr_ball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hu_mem : x - r / 2 ∈ U := hIcc_sub ⟨le_rfl, by linarith⟩
  have hv_mem : x + r / 2 ∈ U := hIcc_sub ⟨by linarith, le_rfl⟩
  have hux : x - r / 2 < x := by linarith
  have hxv : x < x + r / 2 := by linarith
  have huv : x - r / 2 ≤ x + r / 2 := by linarith
  have hIoo_sub : Set.Ioo (x - r / 2) (x + r / 2) ⊆ U :=
    Set.Ioo_subset_Icc_self.trans hIcc_sub
  rcases hmon with hmono | hanti
  · have hfx_mem : Φ x ∈ Ioo (Φ (x - r / 2)) (Φ (x + r / 2)) :=
      ⟨hmono hu_mem hxU hux, hmono hxU hv_mem hxv⟩
    obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.isOpen_iff.mp isOpen_Ioo (Φ x) hfx_mem
    refine ⟨ε, hε_pos, fun z hz ↦ ?_⟩
    obtain ⟨w, hw_Ioo, rfl⟩ := intermediate_value_Ioo huv (hcont.mono hIcc_sub) (hε_ball hz)
    exact ⟨w, hIoo_sub hw_Ioo, rfl⟩
  · have hfx_mem : Φ x ∈ Ioo (Φ (x + r / 2)) (Φ (x - r / 2)) :=
      ⟨hanti hxU hv_mem hxv, hanti hu_mem hxU hux⟩
    obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.isOpen_iff.mp isOpen_Ioo (Φ x) hfx_mem
    refine ⟨ε, hε_pos, fun z hz ↦ ?_⟩
    obtain ⟨w, hw_Ioo, rfl⟩ := intermediate_value_Ioo' huv (hcont.mono hIcc_sub) (hε_ball hz)
    exact ⟨w, hIoo_sub hw_Ioo, rfl⟩

/-- On any open interval `(a i, b i)` containing `t₀ i` where `h i` is continuous and
nonvanishing, the `i`-th coordinate antiderivative $s \mapsto \int_{t_0^i}^s (h^i(r))^{-1}\,dr$
maps `(a i, b i)` onto an open subset of `ℝ`. -/
theorem isOpen_image_integralTimeMap_coord {a b : Fin m → ℝ} {i : Fin m}
    (ht₀ : t₀ i ∈ Ioo (a i) (b i)) (hcont : ContinuousOn (h i) (Ioo (a i) (b i)))
    (hne : ∀ s ∈ Ioo (a i) (b i), h i s ≠ 0) :
    IsOpen ((fun s ↦ ∫ r in t₀ i..s, (h i r)⁻¹) '' Ioo (a i) (b i)) := by
  have hΦ_cont : ContinuousOn (fun s ↦ ∫ r in t₀ i..s, (h i r)⁻¹) (Ioo (a i) (b i)) :=
    fun s hs ↦
      (hasDerivAt_integralTimeMap_coord_scalar ht₀ hs hcont hne).continuousAt.continuousWithinAt
  exact isOpen_image_of_strictMonoOn_or_strictAntiOn isOpen_Ioo hΦ_cont
    (strictMonoOn_or_strictAntiOn_integralTimeMap_coord ht₀ hcont hne)

private lemma image_integralTimeMap_box_eq {a b : Fin m → ℝ} :
    integralTimeMap h t₀ '' {t : CoordinateSpace m | ∀ i, t i ∈ Ioo (a i) (b i)} =
      {τ : CoordinateSpace m |
        ∀ i, τ i ∈ (fun s ↦ ∫ r in t₀ i..s, (h i r)⁻¹) '' Ioo (a i) (b i)} := by
  ext τ
  simp only [mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨t, ht, rfl⟩ i
    exact ⟨t i, ht i, rfl⟩
  · intro hτ
    choose s hs_mem hs_eq using hτ
    refine ⟨WithLp.toLp 2 s, fun i ↦ hs_mem i, ?_⟩
    ext i
    exact hs_eq i

/-- Under the coordinatewise hypotheses of `isOpen_image_integralTimeMap_coord`,
`integralTimeMap h t₀` maps the open box `{t : CoordinateSpace m | ∀ i, t i ∈ Ioo (a i) (b i)}`
onto an open subset of `CoordinateSpace m`. -/
theorem isOpen_image_integralTimeMap {a b : Fin m → ℝ}
    (ht₀ : ∀ i, t₀ i ∈ Ioo (a i) (b i)) (hcont : ∀ i, ContinuousOn (h i) (Ioo (a i) (b i)))
    (hne : ∀ i, ∀ s ∈ Ioo (a i) (b i), h i s ≠ 0) :
    IsOpen (integralTimeMap h t₀ '' {t : CoordinateSpace m | ∀ i, t i ∈ Ioo (a i) (b i)}) := by
  rw [image_integralTimeMap_box_eq]
  have heq : {τ : CoordinateSpace m |
      ∀ i, τ i ∈ (fun s ↦ ∫ r in t₀ i..s, (h i r)⁻¹) '' Ioo (a i) (b i)} =
      ⋂ i : Fin m, (fun τ : CoordinateSpace m ↦ τ i) ⁻¹'
        ((fun s ↦ ∫ r in t₀ i..s, (h i r)⁻¹) '' Ioo (a i) (b i)) := by
    ext τ; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦
    (isOpen_image_integralTimeMap_coord (ht₀ i) (hcont i) (hne i)).preimage
      (EuclideanSpace.proj i).continuous

private lemma differentiableAt_invFunOn_integralTimeMap_coord {a b : Fin m → ℝ} {i : Fin m}
    (ht₀ : t₀ i ∈ Ioo (a i) (b i)) (hcont : ContinuousOn (h i) (Ioo (a i) (b i)))
    (hne : ∀ s ∈ Ioo (a i) (b i), h i s ≠ 0)
    {y : ℝ} (hy : y ∈ (fun s ↦ ∫ r in t₀ i..s, (h i r)⁻¹) '' Ioo (a i) (b i)) :
    DifferentiableAt ℝ
      (Function.invFunOn (fun s ↦ ∫ r in t₀ i..s, (h i r)⁻¹) (Ioo (a i) (b i))) y := by
  set Φi : ℝ → ℝ := fun s ↦ ∫ r in t₀ i..s, (h i r)⁻¹
  set ψi : ℝ → ℝ := Function.invFunOn Φi (Ioo (a i) (b i))
  have hΦ_cont : ContinuousOn Φi (Ioo (a i) (b i)) :=
    fun s hs ↦
      (hasDerivAt_integralTimeMap_coord_scalar ht₀ hs hcont hne).continuousAt.continuousWithinAt
  have hmon := strictMonoOn_or_strictAntiOn_integralTimeMap_coord ht₀ hcont hne
  have hinj : Set.InjOn Φi (Ioo (a i) (b i)) :=
    hmon.elim (fun hm ↦ hm.injOn) (fun ha ↦ ha.injOn)
  have hJ_open : IsOpen (Φi '' Ioo (a i) (b i)) :=
    isOpen_image_integralTimeMap_coord ht₀ hcont hne
  have hψ_mem : ψi y ∈ Ioo (a i) (b i) := Function.invFunOn_mem hy
  have hψ_contAt : ContinuousAt ψi y := by
    rw [continuousAt_def]
    intro s hs
    obtain ⟨u, hu_sub, hu_open, hy_u⟩ := mem_nhds_iff.mp hs
    have huU : IsOpen (u ∩ Ioo (a i) (b i)) := hu_open.inter isOpen_Ioo
    have him_open : IsOpen (Φi '' (u ∩ Ioo (a i) (b i))) :=
      isOpen_image_of_strictMonoOn_or_strictAntiOn huU (hΦ_cont.mono inter_subset_right)
        (hmon.imp (fun hm ↦ hm.mono inter_subset_right) (fun ha ↦ ha.mono inter_subset_right))
    have hy_im : y ∈ Φi '' (u ∩ Ioo (a i) (b i)) :=
      ⟨ψi y, ⟨hy_u, hψ_mem⟩, Function.invFunOn_eq hy⟩
    refine Filter.mem_of_superset (him_open.mem_nhds hy_im) ?_
    rintro z ⟨w, ⟨hwu, hwI⟩, rfl⟩
    have hinv_eq : ψi (Φi w) = w := hinj (Function.invFunOn_apply_mem hwI) hwI
      (Function.invFunOn_apply_eq hwI)
    change ψi (Φi w) ∈ s
    rw [hinv_eq]
    exact hu_sub hwu
  have hΦ_deriv : HasDerivAt Φi (1 / h i (ψi y)) (ψi y) :=
    hasDerivAt_integralTimeMap_coord_scalar ht₀ hψ_mem hcont hne
  have hΦ_deriv_ne : (1 / h i (ψi y)) ≠ 0 := one_div_ne_zero (hne (ψi y) hψ_mem)
  have hev : ∀ᶠ z in 𝓝 y, Φi (ψi z) = z :=
    Filter.eventually_of_mem (hJ_open.mem_nhds hy) fun z hz ↦ Function.invFunOn_eq hz
  exact (HasDerivAt.of_local_left_inverse hψ_contAt hΦ_deriv hΦ_deriv_ne hev).differentiableAt

private lemma integralTimeMap_box_diffeo_data {a b : Fin m → ℝ}
    (ht₀ : ∀ i, t₀ i ∈ Ioo (a i) (b i)) (hcont : ∀ i, ContinuousOn (h i) (Ioo (a i) (b i)))
    (hne : ∀ i, ∀ s ∈ Ioo (a i) (b i), h i s ≠ 0) :
    let UBox : Set (CoordinateSpace m) := {t | ∀ i, t i ∈ Ioo (a i) (b i)}
    let VBox : Set (CoordinateSpace m) := integralTimeMap h t₀ '' UBox
    let G : CoordinateSpace m → CoordinateSpace m :=
      separableTimeMap fun i ↦
        Function.invFunOn (fun s ↦ ∫ r in t₀ i..s, (h i r)⁻¹) (Ioo (a i) (b i))
    IsOpen VBox ∧ Set.MapsTo G VBox UBox ∧ (∀ τ ∈ VBox, integralTimeMap h t₀ (G τ) = τ) ∧
      (∀ t ∈ UBox, DifferentiableAt ℝ (integralTimeMap h t₀) t) ∧
      (∀ τ ∈ VBox, DifferentiableAt ℝ G τ) ∧
      (∀ t ∈ UBox, ∀ j : Fin m,
        multitimeTransportOp (fun i t' ↦ h i (t' i))
          (fun t' ↦ integralTimeMap h t₀ t' j) t = 1) := by
  intro UBox VBox G
  have hV : IsOpen VBox := isOpen_image_integralTimeMap ht₀ hcont hne
  have hV_eq : VBox = {τ : CoordinateSpace m |
      ∀ i, τ i ∈ (fun s ↦ ∫ r in t₀ i..s, (h i r)⁻¹) '' Ioo (a i) (b i)} :=
    image_integralTimeMap_box_eq
  refine ⟨hV, ?_, ?_, ?_, ?_, ?_⟩
  · intro τ hτ
    rw [hV_eq] at hτ
    intro i
    exact Function.invFunOn_mem (hτ i)
  · intro τ hτ
    rw [hV_eq] at hτ
    ext i
    exact Function.invFunOn_eq (hτ i)
  · intro t ht
    exact differentiableAt_separableTimeMap fun i ↦
      (hasDerivAt_integralTimeMap_coord_scalar (ht₀ i) (ht i) (hcont i) (hne i)).differentiableAt
  · intro τ hτ
    rw [hV_eq] at hτ
    exact differentiableAt_separableTimeMap fun i ↦
      differentiableAt_invFunOn_integralTimeMap_coord (ht₀ i) (hcont i) (hne i) (hτ i)
  · intro t ht j
    exact multitimeTransportOp_separableTimeMap_coord
      (fun i ↦ hne i (t i) (ht i))
      (fun i ↦ hasDerivAt_integralTimeMap_coord_scalar (ht₀ i) (ht i) (hcont i) (hne i)) j

/-- Two-way equivalence between the separable variable-coefficient multitime convective
reaction-diffusion PDE on `{p | p.1 ∈ U ∧ (integralTimeMap h t₀ p.1, p.2) ∈ Ω}` and its
canonical form on `Ω` over an open coordinate box `U = {t | ∀ i, t i ∈ Ioo (a i) (b i)}`. -/
theorem isMultitimeConvectiveRDSolOn_comp_integralTimeMap_iff {a b : Fin m → ℝ}
    (ht₀ : ∀ i, t₀ i ∈ Ioo (a i) (b i)) (hcont : ∀ i, ContinuousOn (h i) (Ioo (a i) (b i)))
    (hne : ∀ i, ∀ s ∈ Ioo (a i) (b i), h i s ≠ 0)
    (hΩ : ∀ q ∈ Ω,
      q.1 ∈ integralTimeMap h t₀ '' {t : CoordinateSpace m | ∀ i, t i ∈ Ioo (a i) (b i)}) :
    IsMultitimeConvectiveRDSolOn n (fun i t' ↦ h i (t' i)) μ k f
        {p | p.1 ∈ {t : CoordinateSpace m | ∀ i, t i ∈ Ioo (a i) (b i)} ∧
          (integralTimeMap h t₀ p.1, p.2) ∈ Ω}
        (fun t x ↦ u (integralTimeMap h t₀ t) x) ↔
      IsConvectiveRDSolOn n μ k f Ω u := by
  obtain ⟨hV, hG_maps, hHG, hH_diff, hG_diff, hH_op⟩ :=
    integralTimeMap_box_diffeo_data ht₀ hcont hne
  exact isMultitimeConvectiveRDSolOn_comp_timeMap_iff hV hG_maps hHG hH_diff hG_diff hH_op hΩ

/-- Two-way equivalence between the separable variable-coefficient multitime reaction-diffusion
PDE on `{p | p.1 ∈ U ∧ (integralTimeMap h t₀ p.1, p.2) ∈ Ω}` and its canonical form on `Ω`
over an open coordinate box `U = {t | ∀ i, t i ∈ Ioo (a i) (b i)}`. -/
theorem isMultitimeRDSolOn_comp_integralTimeMap_iff {a b : Fin m → ℝ}
    (ht₀ : ∀ i, t₀ i ∈ Ioo (a i) (b i)) (hcont : ∀ i, ContinuousOn (h i) (Ioo (a i) (b i)))
    (hne : ∀ i, ∀ s ∈ Ioo (a i) (b i), h i s ≠ 0)
    (hΩ : ∀ q ∈ Ω,
      q.1 ∈ integralTimeMap h t₀ '' {t : CoordinateSpace m | ∀ i, t i ∈ Ioo (a i) (b i)}) :
    IsMultitimeRDSolOn n (fun i t' ↦ h i (t' i)) μ f
        {p | p.1 ∈ {t : CoordinateSpace m | ∀ i, t i ∈ Ioo (a i) (b i)} ∧
          (integralTimeMap h t₀ p.1, p.2) ∈ Ω}
        (fun t x ↦ u (integralTimeMap h t₀ t) x) ↔
      IsCanonicalRDSolOn n μ f Ω u := by
  rw [← isMultitimeConvectiveRDSolOn_zero_convection_iff, ← isConvectiveRDSolOn_zero_convection_iff]
  exact isMultitimeConvectiveRDSolOn_comp_integralTimeMap_iff ht₀ hcont hne hΩ

/-- Two-way equivalence between the separable homogeneous multitime transport constraint on
`{t ∈ U | integralTimeMap h t₀ t ∈ W}` and its canonical form on `W` over an open coordinate box
`U = {t | ∀ i, t i ∈ Ioo (a i) (b i)}`. -/
theorem isMultitimeHomogTransportSolOn_comp_integralTimeMap_iff {a b : Fin m → ℝ}
    {W : Set (CoordinateSpace m)}
    (ht₀ : ∀ i, t₀ i ∈ Ioo (a i) (b i)) (hcont : ∀ i, ContinuousOn (h i) (Ioo (a i) (b i)))
    (hne : ∀ i, ∀ s ∈ Ioo (a i) (b i), h i s ≠ 0)
    (hW : W ⊆ integralTimeMap h t₀ '' {t : CoordinateSpace m | ∀ i, t i ∈ Ioo (a i) (b i)}) :
    IsMultitimeHomogTransportSolOn (fun i t' ↦ h i (t' i))
        {t ∈ {t : CoordinateSpace m | ∀ i, t i ∈ Ioo (a i) (b i)} |
          integralTimeMap h t₀ t ∈ W}
        (w ∘ integralTimeMap h t₀) ↔
      IsHomogTransportSolOn W w := by
  obtain ⟨hV, hG_maps, hHG, hH_diff, hG_diff, hH_op⟩ :=
    integralTimeMap_box_diffeo_data ht₀ hcont hne
  exact isMultitimeHomogTransportSolOn_comp_timeMap_iff hV hG_maps hHG hH_diff hG_diff hH_op hW

/-- Two-way equivalence between the separable unit-rhs multitime transport constraint on
`{t ∈ U | integralTimeMap h t₀ t ∈ W}` and its canonical form on `W` over an open coordinate box
`U = {t | ∀ i, t i ∈ Ioo (a i) (b i)}`. -/
theorem isMultitimeUnitTransportSolOn_comp_integralTimeMap_iff {a b : Fin m → ℝ}
    {W : Set (CoordinateSpace m)}
    (ht₀ : ∀ i, t₀ i ∈ Ioo (a i) (b i)) (hcont : ∀ i, ContinuousOn (h i) (Ioo (a i) (b i)))
    (hne : ∀ i, ∀ s ∈ Ioo (a i) (b i), h i s ≠ 0)
    (hW : W ⊆ integralTimeMap h t₀ '' {t : CoordinateSpace m | ∀ i, t i ∈ Ioo (a i) (b i)}) :
    IsMultitimeUnitTransportSolOn (fun i t' ↦ h i (t' i))
        {t ∈ {t : CoordinateSpace m | ∀ i, t i ∈ Ioo (a i) (b i)} |
          integralTimeMap h t₀ t ∈ W}
        (v ∘ integralTimeMap h t₀) ↔
      IsUnitTransportSolOn W v := by
  obtain ⟨hV, hG_maps, hHG, hH_diff, hG_diff, hH_op⟩ :=
    integralTimeMap_box_diffeo_data ht₀ hcont hne
  exact isMultitimeUnitTransportSolOn_comp_timeMap_iff hV hG_maps hHG hH_diff hG_diff hH_op hW

end SeparableTimeMap

/-! ### Appendix two-time first-integral transformation (`\label{A-1}`–`\label{A-5}`) -/

section TwoTimeFirstIntegral

/-- Two-time ($m = 2$) coordinate transformation $H(t) = (H_0(t) + W^1(I(t)), H_0(t) + W^2(I(t)))$
built from a particular solution $H_0$ of $h^1 \partial_{t^1} H_0 + h^2 \partial_{t^2} H_0 = 1$
and arbitrary functions $W^1, W^2$ of a first integral $I(t^1, t^2)$ of
$dt^1 / h^1(t) = dt^2 / h^2(t)$. -/
def twoTimeFirstIntegralMap (H₀ I : CoordinateSpace 2 → ℝ) (W₁ W₂ : ℝ → ℝ)
    (t : CoordinateSpace 2) : CoordinateSpace 2 :=
  WithLp.toLp 2 ![H₀ t + W₁ (I t), H₀ t + W₂ (I t)]

theorem twoTimeFirstIntegralMap_def (H₀ I : CoordinateSpace 2 → ℝ) (W₁ W₂ : ℝ → ℝ)
    (t : CoordinateSpace 2) :
    twoTimeFirstIntegralMap H₀ I W₁ W₂ t = WithLp.toLp 2 ![H₀ t + W₁ (I t), H₀ t + W₂ (I t)] :=
  (rfl)

@[simp, grind =]
theorem twoTimeFirstIntegralMap_zero (H₀ I : CoordinateSpace 2 → ℝ) (W₁ W₂ : ℝ → ℝ)
    (t : CoordinateSpace 2) :
    twoTimeFirstIntegralMap H₀ I W₁ W₂ t 0 = H₀ t + W₁ (I t) := (rfl)

@[simp, grind =]
theorem twoTimeFirstIntegralMap_one (H₀ I : CoordinateSpace 2 → ℝ) (W₁ W₂ : ℝ → ℝ)
    (t : CoordinateSpace 2) :
    twoTimeFirstIntegralMap H₀ I W₁ W₂ t 1 = H₀ t + W₂ (I t) := (rfl)

/-- Differentiability of `twoTimeFirstIntegralMap` at `t`. -/
theorem differentiableAt_twoTimeFirstIntegralMap {H₀ I : CoordinateSpace 2 → ℝ} {W₁ W₂ : ℝ → ℝ}
    {t : CoordinateSpace 2} (hH₀ : DifferentiableAt ℝ H₀ t) (hI : DifferentiableAt ℝ I t)
    (hW₁ : DifferentiableAt ℝ W₁ (I t)) (hW₂ : DifferentiableAt ℝ W₂ (I t)) :
    DifferentiableAt ℝ (twoTimeFirstIntegralMap H₀ I W₁ W₂) t := by
  rw [differentiableAt_piLp]
  intro j
  fin_cases j
  · exact hH₀.add (hW₁.comp t hI)
  · exact hH₀.add (hW₂.comp t hI)

/-- Chain rule for `multitimeTransportOp` applied to `W ∘ I`. -/
theorem multitimeTransportOp_comp_scalar {m : ℕ} {h : Fin m → CoordinateSpace m → ℝ}
    {I : CoordinateSpace m → ℝ} {W : ℝ → ℝ} {t : CoordinateSpace m}
    (hI : DifferentiableAt ℝ I t) (hW : DifferentiableAt ℝ W (I t)) :
    multitimeTransportOp h (W ∘ I) t = deriv W (I t) * multitimeTransportOp h I t := by
  have hcomp : HasFDerivAt (W ∘ I) ((deriv W (I t)) • fderiv ℝ I t) t :=
    (hW.hasDerivAt).comp_hasFDerivAt t hI.hasFDerivAt
  rw [multitimeTransportOp_eq_fderiv hcomp.differentiableAt, hcomp.fderiv,
    smul_apply, smul_eq_mul, multitimeTransportOp_eq_fderiv hI]

/-- Differentiation along a two-time characteristic curve $\gamma : \mathbb{R} \to \mathbb{R}^2$
satisfying $d\gamma^1 / ds = h^1(\gamma(s))$ and $d\gamma^2 / ds = h^2(\gamma(s))$: for any scalar
function $I : \mathbb{R}^2 \to \mathbb{R}$ differentiable at $\gamma(s)$,
$\frac{d}{ds}(I(\gamma(s))) = (h^1 \partial_{t^1} I + h^2 \partial_{t^2} I)(\gamma(s))$. -/
theorem hasDerivAt_comp_characteristicCurve {h : Fin 2 → CoordinateSpace 2 → ℝ}
    {I : CoordinateSpace 2 → ℝ} {γ : ℝ → CoordinateSpace 2} {s : ℝ}
    (hγ₀ : HasDerivAt (fun r ↦ γ r 0) (h 0 (γ s)) s)
    (hγ₁ : HasDerivAt (fun r ↦ γ r 1) (h 1 (γ s)) s)
    (hI : DifferentiableAt ℝ I (γ s)) :
    HasDerivAt (I ∘ γ) (multitimeTransportOp h I (γ s)) s := by
  let v : CoordinateSpace 2 := WithLp.toLp 2 fun i : Fin 2 ↦ h i (γ s)
  have hγ_pi : HasDerivAt (fun r ↦ WithLp.ofLp (γ r)) (WithLp.ofLp v) s := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact hγ₀
    · exact hγ₁
  have hγ : HasDerivAt γ v s :=
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.hasFDerivAt).comp_hasDerivAt
      s hγ_pi
  rw [multitimeTransportOp_eq_fderiv hI]
  exact hI.hasFDerivAt.comp_hasDerivAt s hγ

/-- Characteristic-curve integral particular solution: given a first integral $I$
of $h^1 \partial_{t^1} I + h^2 \partial_{t^2} I = 0$ on $U$ with $h^1(t) \neq 0$, any
differentiable function $F : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ whose first-variable
partial derivative satisfies $\partial_1 F(t^1, I(t)) = (h^1(t))^{-1}$ yields a particular
solution $H_0(t) = F(t^1, I(t))$ of $h^1 \partial_{t^1} H_0 + h^2 \partial_{t^2} H_0 = 1$. -/
theorem isMultitimeUnitTransportSolOn_of_firstIntegral_antideriv
    {h : Fin 2 → CoordinateSpace 2 → ℝ} {U : Set (CoordinateSpace 2)}
    {I : CoordinateSpace 2 → ℝ} {F : ℝ × ℝ → ℝ}
    (hI : IsMultitimeHomogTransportSolOn h U I) (h0_ne : ∀ t ∈ U, h 0 t ≠ 0)
    (hF_diff : ∀ t ∈ U, DifferentiableAt ℝ F (t 0, I t))
    (hF_deriv : ∀ t ∈ U, HasDerivAt (fun s ↦ F (s, I t)) (1 / h 0 t) (t 0)) :
    IsMultitimeUnitTransportSolOn h U (fun t ↦ F (t 0, I t)) := by
  refine isMultitimeUnitTransportSolOn_iff.mpr fun t ht ↦ ?_
  obtain ⟨hI_diff, hI_op⟩ := isMultitimeHomogTransportSolOn_iff.mp hI t ht
  let proj0 : CoordinateSpace 2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hg : HasFDerivAt (fun t' : CoordinateSpace 2 ↦ (t' 0, I t'))
      (proj0.prod (fderiv ℝ I t)) t :=
    proj0.hasFDerivAt.prodMk hI_diff.hasFDerivAt
  have hH₀ : HasFDerivAt (fun t' : CoordinateSpace 2 ↦ F (t' 0, I t'))
      ((fderiv ℝ F (t 0, I t)).comp (proj0.prod (fderiv ℝ I t))) t :=
    (hF_diff t ht).hasFDerivAt.comp t hg
  refine ⟨hH₀.differentiableAt, ?_⟩
  rw [multitimeTransportOp_eq_fderiv hH₀.differentiableAt, hH₀.fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
  have hI_vec : fderiv ℝ I t (WithLp.toLp 2 fun i ↦ h i t) = 0 := by
    rw [← multitimeTransportOp_eq_fderiv hI_diff, hI_op]
  have hproj_vec : proj0 (WithLp.toLp 2 fun i ↦ h i t) = h 0 t := rfl
  rw [hproj_vec, hI_vec]
  have hvec_smul : (h 0 t, (0 : ℝ)) = h 0 t • ((1 : ℝ), (0 : ℝ)) := by
    ext <;> simp
  rw [hvec_smul, map_smul, smul_eq_mul]
  have hslice : HasDerivAt (fun s ↦ F (s, I t)) (fderiv ℝ F (t 0, I t) (1, 0)) (t 0) :=
    (hF_diff t ht).hasFDerivAt.comp_hasDerivAt (t 0)
      ((hasDerivAt_id (t 0)).prodMk (hasDerivAt_const (t 0) (I t)))
  rw [hslice.unique (hF_deriv t ht), mul_one_div_cancel (h0_ne t ht)]

/-- Verification of the decoupled system: if $H_0$ solves
$h^1 \partial_{t^1} H_0 + h^2 \partial_{t^2} H_0 = 1$ and $I$ is a first integral
($h^1 \partial_{t^1} I + h^2 \partial_{t^2} I = 0$), then both components $H^1 = H_0 + W^1 \circ I$
and $H^2 = H_0 + W^2 \circ I$ solve $\sum_{i=1}^2 h^i(t)\,\partial_{t^i} H^j(t) = 1$. -/
theorem multitimeTransportOp_twoTimeFirstIntegralMap_coord {h : Fin 2 → CoordinateSpace 2 → ℝ}
    {H₀ I : CoordinateSpace 2 → ℝ} {W₁ W₂ : ℝ → ℝ} {t : CoordinateSpace 2}
    (hH₀_diff : DifferentiableAt ℝ H₀ t) (hH₀_op : multitimeTransportOp h H₀ t = 1)
    (hI_diff : DifferentiableAt ℝ I t) (hI_op : multitimeTransportOp h I t = 0)
    (hW₁ : DifferentiableAt ℝ W₁ (I t)) (hW₂ : DifferentiableAt ℝ W₂ (I t)) (j : Fin 2) :
    multitimeTransportOp h (fun t' ↦ twoTimeFirstIntegralMap H₀ I W₁ W₂ t' j) t = 1 := by
  fin_cases j
  · change multitimeTransportOp h (fun t' ↦ H₀ t' + (W₁ ∘ I) t') t = 1
    rw [multitimeTransportOp_add h hH₀_diff (hW₁.comp t hI_diff), hH₀_op,
      multitimeTransportOp_comp_scalar hI_diff hW₁, hI_op, mul_zero, add_zero]
  · change multitimeTransportOp h (fun t' ↦ H₀ t' + (W₂ ∘ I) t') t = 1
    rw [multitimeTransportOp_add h hH₀_diff (hW₂.comp t hI_diff), hH₀_op,
      multitimeTransportOp_comp_scalar hI_diff hW₂, hI_op, mul_zero, add_zero]

/-- Reduction of a two-time ($m = 2$) variable-coefficient reaction-diffusion PDE to
canonical constant-coefficient form via `twoTimeFirstIntegralMap H₀ I W₁ W₂`. -/
theorem isMultitimeRDSolOn_comp_twoTimeFirstIntegralMap {n : ℕ}
    {h : Fin 2 → CoordinateSpace 2 → ℝ} {μ : ℝ} {f : CoordinateSpace n → ℝ}
    {U : Set (CoordinateSpace 2)} {Ω : Set (CoordinateSpace 2 × ℝ)}
    {H₀ I : CoordinateSpace 2 → ℝ} {W₁ W₂ : ℝ → ℝ} {u : CoordinateSpace 2 → ℝ → ℝ}
    (hu : IsCanonicalRDSolOn n μ f Ω u)
    (hH₀ : IsMultitimeUnitTransportSolOn h U H₀) (hI : IsMultitimeHomogTransportSolOn h U I)
    (hW₁ : ∀ t ∈ U, DifferentiableAt ℝ W₁ (I t)) (hW₂ : ∀ t ∈ U, DifferentiableAt ℝ W₂ (I t)) :
    IsMultitimeRDSolOn n h μ f
      {p | p.1 ∈ U ∧ (twoTimeFirstIntegralMap H₀ I W₁ W₂ p.1, p.2) ∈ Ω}
      (fun t x ↦ u (twoTimeFirstIntegralMap H₀ I W₁ W₂ t) x) :=
  hu.comp_timeMap
    (fun t ht ↦ differentiableAt_twoTimeFirstIntegralMap
      (isMultitimeUnitTransportSolOn_iff.mp hH₀ t ht).1
      (isMultitimeHomogTransportSolOn_iff.mp hI t ht).1 (hW₁ t ht) (hW₂ t ht))
    (fun t ht j ↦ multitimeTransportOp_twoTimeFirstIntegralMap_coord
      (isMultitimeUnitTransportSolOn_iff.mp hH₀ t ht).1
      (isMultitimeUnitTransportSolOn_iff.mp hH₀ t ht).2
      (isMultitimeHomogTransportSolOn_iff.mp hI t ht).1
      (isMultitimeHomogTransportSolOn_iff.mp hI t ht).2 (hW₁ t ht) (hW₂ t ht) j)

/-- Coordinate partial derivative of `H₀ + W ∘ I` along `i : Fin 2`. -/
private lemma coordinateDeriv_add_comp_scalar {H₀ I : CoordinateSpace 2 → ℝ} {W : ℝ → ℝ}
    {t : CoordinateSpace 2} (hH₀ : DifferentiableAt ℝ H₀ t)
    (hI : DifferentiableAt ℝ I t) (hW : DifferentiableAt ℝ W (I t)) (i : Fin 2) :
    coordinateDeriv [i] (fun t' ↦ H₀ t' + W (I t')) t =
      coordinateDeriv [i] H₀ t + deriv W (I t) * coordinateDeriv [i] I t := by
  have hsum : (fun t' ↦ H₀ t' + W (I t')) = H₀ + (W ∘ I) := rfl
  have hWI : HasFDerivAt (W ∘ I) ((deriv W (I t)) • fderiv ℝ I t) t :=
    hW.hasDerivAt.comp_hasFDerivAt t hI.hasFDerivAt
  rw [hsum, coordinateDeriv_cons, coordinateDeriv_nil, fderiv_add hH₀ hWI.differentiableAt,
    add_apply, hWI.fderiv, smul_apply, smul_eq_mul,
    coordinateDeriv_cons, coordinateDeriv_nil, coordinateDeriv_cons, coordinateDeriv_nil]

/-- Jacobian determinant formula for the two-time transformation
$H(t) = (H_0(t) + W^1(I(t)), H_0(t) + W^2(I(t)))$:
$\det \bigl(\partial_{t^i} H^j(t)\bigr)_{j, i} =
\bigl((W^2)'(I(t)) - (W^1)'(I(t))\bigr)
\det \bigl(\partial_{t^i} H_0(t), \partial_{t^i} I(t)\bigr)$.
In particular, the transformation is non-degenerate at `t` iff $(W^1)'(I(t)) \neq (W^2)'(I(t))$
and $\nabla H_0(t), \nabla I(t)$ are linearly independent (and degenerates whenever $W^2 - W^1$
is constant). -/
theorem twoTimeFirstIntegralMap_jacobianDet {H₀ I : CoordinateSpace 2 → ℝ} {W₁ W₂ : ℝ → ℝ}
    {t : CoordinateSpace 2} (hH₀ : DifferentiableAt ℝ H₀ t) (hI : DifferentiableAt ℝ I t)
    (hW₁ : DifferentiableAt ℝ W₁ (I t)) (hW₂ : DifferentiableAt ℝ W₂ (I t)) :
    (Matrix.of fun j i : Fin 2 ↦
        coordinateDeriv [i] (fun t' ↦ twoTimeFirstIntegralMap H₀ I W₁ W₂ t' j) t).det =
      (deriv W₂ (I t) - deriv W₁ (I t)) *
        (Matrix.of fun j i : Fin 2 ↦
          if j = 0 then coordinateDeriv [i] H₀ t else coordinateDeriv [i] I t).det := by
  simp only [Matrix.det_fin_two, Matrix.of_apply, twoTimeFirstIntegralMap_zero,
    twoTimeFirstIntegralMap_one, coordinateDeriv_add_comp_scalar hH₀ hI hW₁,
    coordinateDeriv_add_comp_scalar hH₀ hI hW₂]
  simp only [↓reduceIte, one_ne_zero]
  ring

/-- Non-degeneracy criterion for the two-time transformation
$H(t) = (H_0(t) + W^1(I(t)), H_0(t) + W^2(I(t)))$: the $2 \times 2$ Jacobian determinant is
nonzero at `t` iff $(W^2)'(I(t)) - (W^1)'(I(t)) \neq 0$ and the $(H_0, I)$ Jacobian determinant
is nonzero. -/
theorem twoTimeFirstIntegralMap_jacobianDet_ne_zero_iff {H₀ I : CoordinateSpace 2 → ℝ}
    {W₁ W₂ : ℝ → ℝ} {t : CoordinateSpace 2} (hH₀ : DifferentiableAt ℝ H₀ t)
    (hI : DifferentiableAt ℝ I t) (hW₁ : DifferentiableAt ℝ W₁ (I t))
    (hW₂ : DifferentiableAt ℝ W₂ (I t)) :
    (Matrix.of fun j i : Fin 2 ↦
        coordinateDeriv [i] (fun t' ↦ twoTimeFirstIntegralMap H₀ I W₁ W₂ t' j) t).det ≠ 0 ↔
      deriv W₂ (I t) - deriv W₁ (I t) ≠ 0 ∧
        (Matrix.of fun j i : Fin 2 ↦
          if j = 0 then coordinateDeriv [i] H₀ t else coordinateDeriv [i] I t).det ≠ 0 := by
  rw [twoTimeFirstIntegralMap_jacobianDet hH₀ hI hW₁ hW₂, mul_ne_zero_iff]

private lemma hasFDerivAt_log_proj {t : CoordinateSpace 2} {j : Fin 2} (htj : t j ≠ 0) :
    HasFDerivAt (fun t' : CoordinateSpace 2 ↦ Real.log (t' j))
      ((t j)⁻¹ • (EuclideanSpace.proj j : CoordinateSpace 2 →L[ℝ] ℝ)) t := by
  let projL : CoordinateSpace 2 →L[ℝ] ℝ := EuclideanSpace.proj j
  change HasFDerivAt (Real.log ∘ projL) ((t j)⁻¹ • projL) t
  exact (Real.hasDerivAt_log htj).comp_hasFDerivAt t projL.hasFDerivAt

private lemma coordinateDeriv_log_proj {t : CoordinateSpace 2} {j : Fin 2} (htj : t j ≠ 0)
    (i : Fin 2) :
    coordinateDeriv [i] (fun t' : CoordinateSpace 2 ↦ Real.log (t' j)) t =
      if i = j then (t j)⁻¹ else 0 := by
  have hf := hasFDerivAt_log_proj htj
  rw [coordinateDeriv_cons, coordinateDeriv_nil]
  change fderiv ℝ (fun t' : CoordinateSpace 2 ↦ Real.log (t' j)) t (EuclideanSpace.single i 1) = _
  rw [hf.fderiv, smul_apply]
  change (t j)⁻¹ • (EuclideanSpace.single i (1 : ℝ) j) = _
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

private lemma coordinateDeriv_log_sub {t : CoordinateSpace 2} (ht0 : t 0 ≠ 0) (ht1 : t 1 ≠ 0)
    (i : Fin 2) :
    coordinateDeriv [i] (fun t' ↦ Real.log (t' 1) - Real.log (t' 0)) t =
      (if i = 1 then (t 1)⁻¹ else 0) - (if i = 0 then (t 0)⁻¹ else 0) := by
  have hf1 := hasFDerivAt_log_proj ht1
  have hf0 := hasFDerivAt_log_proj ht0
  have hsub : (fun t' : CoordinateSpace 2 ↦ Real.log (t' 1) - Real.log (t' 0)) =
      (fun t' ↦ Real.log (t' 1)) - (fun t' ↦ Real.log (t' 0)) := rfl
  rw [hsub, coordinateDeriv_cons, coordinateDeriv_nil]
  change fderiv ℝ ((fun t' : CoordinateSpace 2 ↦ Real.log (t' 1)) -
      (fun t' : CoordinateSpace 2 ↦ Real.log (t' 0))) t
      (EuclideanSpace.single i (1 : ℝ)) = _
  rw [fderiv_sub hf1.differentiableAt hf0.differentiableAt, sub_apply, hf1.fderiv, hf0.fderiv,
    smul_apply, smul_apply]
  change (t 1)⁻¹ • ((EuclideanSpace.single i (1 : ℝ) : CoordinateSpace 2) (1 : Fin 2)) -
      (t 0)⁻¹ • ((EuclideanSpace.single i (1 : ℝ) : CoordinateSpace 2) (0 : Fin 2)) = _
  fin_cases i <;> simp

private lemma isMultitimeUnitTransportSolOn_log_first :
    IsMultitimeUnitTransportSolOn (fun i t ↦ t i) {t : CoordinateSpace 2 | 0 < t 0 ∧ 0 < t 1}
      (fun t ↦ Real.log (t 0)) := by
  refine isMultitimeUnitTransportSolOn_iff.mpr fun t ht ↦ ?_
  refine ⟨(hasFDerivAt_log_proj ht.1.ne').differentiableAt, ?_⟩
  simp only [multitimeTransportOp_def, Fin.sum_univ_two, coordinateDeriv_log_proj ht.1.ne',
    ↓reduceIte, one_ne_zero, mul_zero, add_zero]
  exact mul_inv_cancel₀ ht.1.ne'

private lemma isMultitimeHomogTransportSolOn_log_sub :
    IsMultitimeHomogTransportSolOn (fun i t ↦ t i) {t : CoordinateSpace 2 | 0 < t 0 ∧ 0 < t 1}
      (fun t ↦ Real.log (t 1) - Real.log (t 0)) := by
  refine isMultitimeHomogTransportSolOn_iff.mpr fun t ht ↦ ?_
  refine ⟨(hasFDerivAt_log_proj ht.2.ne').differentiableAt.sub
    (hasFDerivAt_log_proj ht.1.ne').differentiableAt, ?_⟩
  simp only [multitimeTransportOp_def, Fin.sum_univ_two, coordinateDeriv_log_sub ht.1.ne' ht.2.ne',
    ↓reduceIte, zero_ne_one, one_ne_zero, zero_sub, sub_zero]
  rw [mul_neg, mul_inv_cancel₀ ht.1.ne', mul_inv_cancel₀ ht.2.ne', neg_add_cancel]

private lemma log_base_jacobianDet {t : CoordinateSpace 2} (ht0 : t 0 ≠ 0) (ht1 : t 1 ≠ 0) :
    (Matrix.of fun j i : Fin 2 ↦
      if j = 0 then coordinateDeriv [i] (fun s ↦ Real.log (s 0)) t
      else coordinateDeriv [i] (fun s ↦ Real.log (s 1) - Real.log (s 0)) t).det =
      (t 0 * t 1)⁻¹ := by
  simp only [Matrix.det_fin_two, Matrix.of_apply, ↓reduceIte, one_ne_zero, zero_ne_one,
    coordinateDeriv_log_proj ht0, coordinateDeriv_log_sub ht0 ht1, zero_mul, sub_zero,
    mul_inv_rev, mul_comm (t 1)⁻¹ (t 0)⁻¹]

/-- Concrete non-degenerate two-time witness on the positive quadrant
$U = \{t \in \mathbb{R}^2 : t^1 > 0,\, t^2 > 0\}$ for $h^1(t) = t^1$, $h^2(t) = t^2$:
$H_0(t) = \ln(t^1)$ solves $t^1 \partial_{t^1} H_0 + t^2 \partial_{t^2} H_0 = 1$,
$I(t) = \ln(t^2) - \ln(t^1)$ is a first integral ($t^1 \partial_{t^1} I + t^2 \partial_{t^2} I =
0$),
and with $W^1(z) = 0$, $W^2(z) = z$, the Jacobian determinant at every $t \in U$ equals
$(t^1 t^2)^{-1} \neq 0$. -/
theorem twoTimeFirstIntegralMap_log_witness :
    let h : Fin 2 → CoordinateSpace 2 → ℝ := fun i t ↦ t i
    let U : Set (CoordinateSpace 2) := {t | 0 < t 0 ∧ 0 < t 1}
    let H₀ : CoordinateSpace 2 → ℝ := fun t ↦ Real.log (t 0)
    let I : CoordinateSpace 2 → ℝ := fun t ↦ Real.log (t 1) - Real.log (t 0)
    let W₁ : ℝ → ℝ := fun _ ↦ 0
    let W₂ : ℝ → ℝ := fun z ↦ z
    IsMultitimeUnitTransportSolOn h U H₀ ∧
      IsMultitimeHomogTransportSolOn h U I ∧
      ∀ t ∈ U,
        (Matrix.of fun j i : Fin 2 ↦
          coordinateDeriv [i] (fun t' ↦ twoTimeFirstIntegralMap H₀ I W₁ W₂ t' j) t).det =
          (t 0 * t 1)⁻¹ ∧
        (Matrix.of fun j i : Fin 2 ↦
          coordinateDeriv [i] (fun t' ↦ twoTimeFirstIntegralMap H₀ I W₁ W₂ t' j) t).det ≠ 0 := by
  dsimp
  refine ⟨isMultitimeUnitTransportSolOn_log_first, isMultitimeHomogTransportSolOn_log_sub,
    fun t ht ↦ ?_⟩
  have hH₀_diff := (isMultitimeUnitTransportSolOn_iff.mp isMultitimeUnitTransportSolOn_log_first
    t ht).1
  have hI_diff := (isMultitimeHomogTransportSolOn_iff.mp isMultitimeHomogTransportSolOn_log_sub
    t ht).1
  have hW₂_diff : DifferentiableAt ℝ (fun z : ℝ ↦ z) (Real.log (t 1) - Real.log (t 0)) :=
    differentiableAt_id
  have hdet :
      (Matrix.of fun j i : Fin 2 ↦
        coordinateDeriv [i]
          (fun t' ↦ twoTimeFirstIntegralMap (fun s ↦ Real.log (s 0))
            (fun s ↦ Real.log (s 1) - Real.log (s 0)) (fun _ ↦ 0) (fun z ↦ z) t' j) t).det =
        (t 0 * t 1)⁻¹ := by
    rw [twoTimeFirstIntegralMap_jacobianDet hH₀_diff hI_diff
      (differentiableAt_const 0) hW₂_diff, log_base_jacobianDet ht.1.ne' ht.2.ne']
    simp [deriv_id'']
  exact ⟨hdet, by rw [hdet]; exact inv_ne_zero (mul_ne_zero ht.1.ne' ht.2.ne')⟩

/-- Counterexample showing that linear independence of $W^1, W^2$ is not necessary for
non-degeneracy of `twoTimeFirstIntegralMap`: on the positive quadrant with $h^i(t) = t^i$,
$H_0(t) = \ln(t^1)$, and $I(t) = \ln(t^2) - \ln(t^1)$, the nonzero linearly dependent functions
$W^1(z) = z$ and $W^2(z) = 2 z$ satisfy $(W^2)' - (W^1)' = 1 \neq 0$ and yield a non-degenerate
transformation with Jacobian determinant $(t^1 t^2)^{-1} \neq 0$ everywhere on $U$. -/
theorem twoTimeFirstIntegralMap_linDep_nondegenerate_counterexample :
    let h : Fin 2 → CoordinateSpace 2 → ℝ := fun i t ↦ t i
    let U : Set (CoordinateSpace 2) := {t | 0 < t 0 ∧ 0 < t 1}
    let H₀ : CoordinateSpace 2 → ℝ := fun t ↦ Real.log (t 0)
    let I : CoordinateSpace 2 → ℝ := fun t ↦ Real.log (t 1) - Real.log (t 0)
    let W₁ : ℝ → ℝ := fun z ↦ z
    let W₂ : ℝ → ℝ := fun z ↦ 2 * z
    IsMultitimeUnitTransportSolOn h U H₀ ∧
      IsMultitimeHomogTransportSolOn h U I ∧
      W₁ ≠ 0 ∧ W₂ ≠ 0 ∧ ¬ LinearIndependent ℝ ![W₁, W₂] ∧
      ∀ t ∈ U,
        (Matrix.of fun j i : Fin 2 ↦
          coordinateDeriv [i] (fun t' ↦ twoTimeFirstIntegralMap H₀ I W₁ W₂ t' j) t).det =
          (t 0 * t 1)⁻¹ ∧
        (Matrix.of fun j i : Fin 2 ↦
          coordinateDeriv [i] (fun t' ↦ twoTimeFirstIntegralMap H₀ I W₁ W₂ t' j) t).det ≠ 0 := by
  dsimp
  have hW₁_ne : (fun z : ℝ ↦ z) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 1)
  have hW₂_ne : (fun z : ℝ ↦ 2 * z) ≠ 0 := fun h ↦ by
    have h1 := congrFun h 1
    norm_num at h1
  have hnot_li : ¬ LinearIndependent ℝ ![(fun z : ℝ ↦ z), (fun z : ℝ ↦ 2 * z)] := by
    intro hli
    have hzero : ∀ i : Fin 2, (![(2 : ℝ), -1] : Fin 2 → ℝ) i = 0 := by
      refine Fintype.linearIndependent_iff.mp hli ![(2 : ℝ), -1] ?_
      ext z
      simp [Fin.sum_univ_two]
    have h0 := hzero 0
    norm_num at h0
  refine ⟨isMultitimeUnitTransportSolOn_log_first, isMultitimeHomogTransportSolOn_log_sub,
    hW₁_ne, hW₂_ne, hnot_li, fun t ht ↦ ?_⟩
  have hH₀_diff := (isMultitimeUnitTransportSolOn_iff.mp isMultitimeUnitTransportSolOn_log_first
    t ht).1
  have hI_diff := (isMultitimeHomogTransportSolOn_iff.mp isMultitimeHomogTransportSolOn_log_sub
    t ht).1
  have hW₁_diff : DifferentiableAt ℝ (fun z : ℝ ↦ z) (Real.log (t 1) - Real.log (t 0)) :=
    differentiableAt_id
  have hW₂_deriv : HasDerivAt (fun z : ℝ ↦ 2 * z) 2 (Real.log (t 1) - Real.log (t 0)) := by
    simpa using (hasDerivAt_id (Real.log (t 1) - Real.log (t 0))).const_mul (2 : ℝ)
  have hdet :
      (Matrix.of fun j i : Fin 2 ↦
        coordinateDeriv [i]
          (fun t' ↦ twoTimeFirstIntegralMap (fun s ↦ Real.log (s 0))
            (fun s ↦ Real.log (s 1) - Real.log (s 0))
            (fun z ↦ z) (fun z ↦ 2 * z) t' j) t).det =
        (t 0 * t 1)⁻¹ := by
    rw [twoTimeFirstIntegralMap_jacobianDet hH₀_diff hI_diff hW₁_diff
      hW₂_deriv.differentiableAt, hW₂_deriv.deriv, deriv_id'',
      log_base_jacobianDet ht.1.ne' ht.2.ne']
    norm_num
  exact ⟨hdet, by rw [hdet]; exact inv_ne_zero (mul_ne_zero ht.1.ne' ht.2.ne')⟩

/-- Counterexample showing that linear independence of $W^1, W^2$ is not sufficient for
non-degeneracy of `twoTimeFirstIntegralMap`: on the positive quadrant with $h^i(t) = t^i$,
$H_0(t) = \ln(t^1)$, and $I(t) = \ln(t^2) - \ln(t^1)$, the linearly independent functions
$W^1(z) = z$ and $W^2(z) = z + 1$ satisfy $(W^2)' - (W^1)' = 0$ and yield an identically zero
Jacobian determinant everywhere on $U$. -/
theorem twoTimeFirstIntegralMap_linIndep_degenerate_counterexample :
    let h : Fin 2 → CoordinateSpace 2 → ℝ := fun i t ↦ t i
    let U : Set (CoordinateSpace 2) := {t | 0 < t 0 ∧ 0 < t 1}
    let H₀ : CoordinateSpace 2 → ℝ := fun t ↦ Real.log (t 0)
    let I : CoordinateSpace 2 → ℝ := fun t ↦ Real.log (t 1) - Real.log (t 0)
    let W₁ : ℝ → ℝ := fun z ↦ z
    let W₂ : ℝ → ℝ := fun z ↦ z + 1
    IsMultitimeUnitTransportSolOn h U H₀ ∧
      IsMultitimeHomogTransportSolOn h U I ∧
      LinearIndependent ℝ ![W₁, W₂] ∧
      ∀ t ∈ U,
        (Matrix.of fun j i : Fin 2 ↦
          coordinateDeriv [i] (fun t' ↦ twoTimeFirstIntegralMap H₀ I W₁ W₂ t' j) t).det = 0 := by
  dsimp
  have hli : LinearIndependent ℝ ![(fun z : ℝ ↦ z), (fun z : ℝ ↦ z + 1)] := by
    refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
    have h0 : g 1 = 0 := by simpa [Fin.sum_univ_two] using congrFun hg 0
    have h1 : g 0 + g 1 * (1 + 1) = 0 := by simpa [Fin.sum_univ_two] using congrFun hg 1
    fin_cases i
    · dsimp; linarith
    · exact h0
  refine ⟨isMultitimeUnitTransportSolOn_log_first, isMultitimeHomogTransportSolOn_log_sub,
    hli, fun t ht ↦ ?_⟩
  have hH₀_diff := (isMultitimeUnitTransportSolOn_iff.mp isMultitimeUnitTransportSolOn_log_first
    t ht).1
  have hI_diff := (isMultitimeHomogTransportSolOn_iff.mp isMultitimeHomogTransportSolOn_log_sub
    t ht).1
  have hW₁_diff : DifferentiableAt ℝ (fun z : ℝ ↦ z) (Real.log (t 1) - Real.log (t 0)) :=
    differentiableAt_id
  have hW₂_deriv : HasDerivAt (fun z : ℝ ↦ z + 1) 1 (Real.log (t 1) - Real.log (t 0)) :=
    (hasDerivAt_id (Real.log (t 1) - Real.log (t 0))).add_const (1 : ℝ)
  rw [twoTimeFirstIntegralMap_jacobianDet hH₀_diff hI_diff hW₁_diff
    hW₂_deriv.differentiableAt, hW₂_deriv.deriv, deriv_id'', sub_self, zero_mul]

end TwoTimeFirstIntegral

end Papers.arxiv_2302_12608
