module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pham Duy Khanh, Boris S. Mordukhovich, Dat
   Ba Tran, "General Derivative-Free Optimization Methods under Global and Local Lipschitz
   Continuity of Gradients", arXiv:2311.16850, https://arxiv.org/abs/2311.16850v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_16850/README.md.
-/

public import PaperLib.Optimization.FirstOrder.DiscreteKLRate
public import PaperLib.Optimization.TrustRegion.ClusterSet
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Optimization.FirstOrder.Zoutendijk
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 2: Preliminaries

Formalization of Section 2 ("Preliminaries", lines 175–267) of
*General Derivative-Free Optimization Methods under Global and Local Lipschitz Continuity of
Gradients* (`arXiv:2311.16850`) under standard Lean axioms, using `EuclideanSpace ℝ (Fin n)` and
Hilbert gradients `∇ f x`:

1. **Function classes**: globally `L`-Lipschitz-gradient `C¹` functions (`IsC11With`) and locally
   Lipschitz-gradient `C¹` functions (`IsC11`), together with equivalence between compact,
   bounded, and local-neighborhood Lipschitz gradient formulations.
2. **Quadratic descent inequality**: two-sided Taylor sandwich (`abs_sub_sub_inner_gradient_le`) and
   upper quadratic bound (`sub_le_inner_gradient_add_half_mul_norm_sq`) on segments and globally for
   `IsC11With`.
3. **Subsequential extraction**: joint subsequence convergence
   (`exists_infinite_tendsto_of_summable_norm_sub_mul`) when `∑ ‖x (k + 1) - x k‖ * ‖d k‖ < ∞` and
   `xBar` and `0` are cluster points of `x` and `d`.
4. **Ostrowski's theorem**: nonempty, compact, connected cluster set for bounded sequences with
   vanishing steps (`ostrowski_clusterSet_nonempty_compact_connected`) and convergence to an
   isolated cluster point without boundedness (`ostrowski_tendsto_of_isolated_clusterPt`).
5. **Kurdyka–Łojasiewicz (KL) property and exponent**: Absil–Mahony–Andrews smooth KL property
   (`HasKLPropertyAt`), power-type Łojasiewicz specialization (`HasKLExponentAt`), level-set
   transfer (`HasKLPropertyAt.of_mem_eq`, `HasKLExponentAt.of_mem_eq`), automatic KL at
   nonstationary points (`hasKLPropertyAt_of_gradient_ne_zero`), and
   `HasKLExponentAt.hasKLPropertyAt`.
6. **KL descent convergence and rates**: desingularizing integral API (`desingularizingIntegral`,
   `desingularizingIntegral_tendsto_zero`, `div_psi_le_desingularizingIntegral_sub`), global KL
   convergence (`tendsto_of_kl_descent`), line-search verification of `(H1)` and `(H2)`
   (`descent_conditions_of_linesearch`), KL exponent rate dichotomy
   (`convergence_rate_of_kl_exponent`), and Lipschitz-gradient rate transfer at stationary points
   (`rates_of_lipschitz_gradient_at_stationary`).
7. **Canonical benchmark witnesses**: concrete verification on `EuclideanSpace ℝ (Fin n)` separating
   `IsC11` from `IsC11With` and verifying `HasKLExponentAt` on quadratic objectives.

## Main declarations

- `IsC11With`, `isC11With_def`, `isC11With_iff`, `IsC11`, `isC11_def`, `isC11_iff`,
  `IsC11With.isC11`, `isC11_iff_locally_lipschitz_gradient`,
  `isC11_iff_bounded_lipschitz_gradient`, `IsC11.differentiable`, `IsC11With.differentiable`,
  `IsC11.continuous`, `IsC11With.continuous`, `IsC11.continuous_gradient`,
  `IsC11With.continuous_gradient`.
- `abs_sub_sub_inner_gradient_le`, `sub_le_inner_gradient_add_half_mul_norm_sq`,
  `IsC11With.abs_sub_sub_inner_gradient_le`, `IsC11With.sub_le_inner_gradient_add_half_mul_norm_sq`.
- `exists_infinite_tendsto_of_summable_norm_sub_mul`.
- `ostrowski_clusterSet_nonempty_compact_connected`, `ostrowski_tendsto_of_isolated_clusterPt`.
- `HasKLPropertyAt`, `hasKLPropertyAt_def`, `hasKLPropertyAt_iff`, `HasKLExponentAt`,
  `hasKLExponentAt_def`, `hasKLExponentAt_iff`, `HasKLPropertyAt.of_mem_eq`,
  `HasKLExponentAt.of_mem_eq`, `HasKLPropertyAt.exists_isOpen_isBounded`,
  `HasKLExponentAt.exists_isOpen_isBounded`, `hasKLPropertyAt_of_gradient_ne_zero`,
  `HasKLExponentAt.hasKLPropertyAt`.
- `desingularizingIntegral`, `desingularizingIntegral_def`, `desingularizingIntegral_of_nonpos`,
  `desingularizingIntegral_zero`, `desingularizingIntegral_nonneg`,
  `desingularizingIntegral_mono`, `desingularizingIntegral_tendsto_zero`,
  `div_psi_le_desingularizingIntegral_sub`, `tendsto_of_kl_descent`.
- `descent_conditions_of_linesearch`, `convergence_rate_of_kl_exponent`,
  `convergesRLinearlyTo_grad_and_val_of_lipschitz_gradient`,
  `isBigO_grad_and_val_of_lipschitz_gradient`, `rates_of_lipschitz_gradient_at_stationary`.
- `halfNormSq_isC11With`, `halfNormSq_hasKLExponentAt`, `quarticNorm_isC11_not_isC11With`.

## Source correspondence

Read against `main.tex` (lines 175–267):

- Lines 180–186: `IsC11With`, `IsC11`, `IsC11With.isC11`,
  `isC11_iff_locally_lipschitz_gradient`, `isC11_iff_bounded_lipschitz_gradient`.
- `\label{lemma descent}`: `abs_sub_sub_inner_gradient_le`,
  `sub_le_inner_gradient_add_half_mul_norm_sq`, `IsC11With.abs_sub_sub_inner_gradient_le`.
- `\label{stationary point lemma}`: `exists_infinite_tendsto_of_summable_norm_sub_mul`.
- `\label{lemma: ostrowski}`: `ostrowski_clusterSet_nonempty_compact_connected`,
  `ostrowski_tendsto_of_isolated_clusterPt`.
- `\label{KL ine}`: `HasKLPropertyAt`, `HasKLExponentAt`.
- `\label{algebraic}`: `HasKLPropertyAt.of_mem_eq`, `HasKLExponentAt.of_mem_eq`,
  `hasKLPropertyAt_of_gradient_ne_zero`, `HasKLExponentAt.hasKLPropertyAt`.
- `\label{general convergence under KL}`: `tendsto_of_kl_descent`.
- `\label{general rate}`: `convergence_rate_of_kl_exponent`.
- `\label{rmk two KL}`: `descent_conditions_of_linesearch`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Gradient InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2311_16850

/-! ### 1. Smooth function classes with globally and locally Lipschitz gradients -/

section FunctionClasses

/-- Class of `C¹` functions `f : EuclideanSpace ℝ (Fin n) → ℝ` with globally `L`-Lipschitz
continuous gradient (`L > 0`). -/
def IsC11With {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ) : Prop :=
  ContDiff ℝ 1 f ∧ 0 < L ∧ ∀ x y, ‖∇ f x - ∇ f y‖ ≤ L * ‖x - y‖

/-- Definitional equality unfolding `IsC11With`. -/
lemma isC11With_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ) :
    IsC11With f L = (ContDiff ℝ 1 f ∧ 0 < L ∧ ∀ x y, ‖∇ f x - ∇ f y‖ ≤ L * ‖x - y‖) :=
  rfl

/-- Simplification characterization of `IsC11With`. -/
@[simp, grind =]
lemma isC11With_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ} :
    IsC11With f L ↔ ContDiff ℝ 1 f ∧ 0 < L ∧ ∀ x y, ‖∇ f x - ∇ f y‖ ≤ L * ‖x - y‖ :=
  Iff.rfl

/-- Class of `C¹` functions `f : EuclideanSpace ℝ (Fin n) → ℝ` whose gradient is Lipschitz
continuous on every compact subset of `EuclideanSpace ℝ (Fin n)`. -/
def IsC11 {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiff ℝ 1 f ∧ ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K →
    ∃ L > 0, ∀ x ∈ K, ∀ y ∈ K, ‖∇ f x - ∇ f y‖ ≤ L * ‖x - y‖

/-- Definitional equality unfolding `IsC11`. -/
lemma isC11_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsC11 f = (ContDiff ℝ 1 f ∧ ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K →
      ∃ L > 0, ∀ x ∈ K, ∀ y ∈ K, ‖∇ f x - ∇ f y‖ ≤ L * ‖x - y‖) :=
  rfl

/-- Simplification characterization of `IsC11`. -/
@[simp, grind =]
lemma isC11_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsC11 f ↔ ContDiff ℝ 1 f ∧ ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K →
      ∃ L > 0, ∀ x ∈ K, ∀ y ∈ K, ‖∇ f x - ∇ f y‖ ≤ L * ‖x - y‖ :=
  Iff.rfl

/-- Every `IsC11With f L` function is differentiable everywhere. -/
theorem IsC11With.differentiable {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hf : IsC11With f L) : Differentiable ℝ f :=
  hf.1.differentiable one_ne_zero

/-- Every `IsC11 f` function is differentiable everywhere. -/
theorem IsC11.differentiable {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsC11 f) : Differentiable ℝ f :=
  hf.1.differentiable one_ne_zero

/-- Every `IsC11With f L` function is continuous. -/
theorem IsC11With.continuous {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hf : IsC11With f L) : Continuous f :=
  hf.1.continuous

/-- Every `IsC11 f` function is continuous. -/
theorem IsC11.continuous {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsC11 f) : Continuous f :=
  hf.1.continuous

private lemma continuous_gradient_of_contDiff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 1 f) : Continuous (∇ f) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
    (hf.continuous_fderiv one_ne_zero)

/-- Every `IsC11With f L` function has continuous gradient. -/
theorem IsC11With.continuous_gradient {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hf : IsC11With f L) : Continuous (∇ f) :=
  continuous_gradient_of_contDiff hf.1

/-- Every `IsC11 f` function has continuous gradient. -/
theorem IsC11.continuous_gradient {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsC11 f) : Continuous (∇ f) :=
  continuous_gradient_of_contDiff hf.1

/-- Every function with globally `L`-Lipschitz gradient belongs to `IsC11`. -/
theorem IsC11With.isC11 {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hf : IsC11With f L) : IsC11 f :=
  ⟨hf.1, fun _ _ ↦ ⟨L, hf.2.1, fun x _ y _ ↦ hf.2.2 x y⟩⟩

/-- Lipschitz continuity of `∇ f` on every compact set is equivalent to Lipschitz continuity of
`∇ f` on every bounded set. -/
theorem isC11_iff_bounded_lipschitz_gradient {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsC11 f ↔ ContDiff ℝ 1 f ∧ ∀ B : Set (EuclideanSpace ℝ (Fin n)), Bornology.IsBounded B →
      ∃ L > 0, ∀ u ∈ B, ∀ v ∈ B, ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖ := by
  constructor
  · rintro ⟨hcd, hK⟩
    refine ⟨hcd, fun B hB ↦ ?_⟩
    obtain ⟨R, hR⟩ := hB.subset_closedBall 0
    obtain ⟨L, hL, hLip⟩ := hK (Metric.closedBall 0 R) (isCompact_closedBall 0 R)
    exact ⟨L, hL, fun u hu v hv ↦ hLip u (hR hu) v (hR hv)⟩
  · rintro ⟨hcd, hB⟩
    exact ⟨hcd, fun K hK ↦ hB K hK.isBounded⟩

/-- Lipschitz continuity of `∇ f` on every compact set is equivalent to local Lipschitz continuity
of `∇ f` on a neighborhood of every point. -/
theorem isC11_iff_locally_lipschitz_gradient {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsC11 f ↔ ContDiff ℝ 1 f ∧ ∀ x, ∃ U ∈ 𝓝 x, ∃ L > 0,
      ∀ u ∈ U, ∀ v ∈ U, ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖ := by
  constructor
  · intro hf
    have hbdd := (isC11_iff_bounded_lipschitz_gradient.mp hf).2
    refine ⟨hf.1, fun x ↦ ?_⟩
    obtain ⟨L, hL, hLip⟩ := hbdd (Metric.ball x 1) Metric.isBounded_ball
    exact ⟨Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one, L, hL, hLip⟩
  · rintro ⟨hcd, hloc⟩
    refine ⟨hcd, fun K hK ↦ ?_⟩
    classical
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨1, zero_lt_one, fun _ hx ↦ False.elim hx⟩
    have hpt : ∀ x : EuclideanSpace ℝ (Fin n), ∃ r > 0, ∃ L > 0,
        ∀ u ∈ Metric.ball x (2 * r), ∀ v ∈ Metric.ball x (2 * r),
          ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖ := fun x ↦ by
      obtain ⟨U, hU, L, hL, hLip⟩ := hloc x
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
      exact ⟨δ / 2, half_pos hδ, L, hL, fun u hu v hv ↦
        hLip u (hball (by simpa [two_mul] using hu)) v (hball (by simpa [two_mul] using hv))⟩
    choose r hr L hL hLip_ball using hpt
    obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x ↦ Metric.ball x (r x))
      (fun _ ↦ Metric.isOpen_ball) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hr x)⟩)
    have hsne : s.Nonempty := by
      rcases hKne with ⟨x₀, hx₀⟩
      obtain ⟨y, hy⟩ := Set.mem_iUnion₂.mp (hs hx₀)
      exact ⟨y, hy.1⟩
    let r₀ : ℝ := s.inf' hsne r
    let L₀ : ℝ := s.sup' hsne L
    have hr₀ : 0 < r₀ := (Finset.lt_inf'_iff hsne).mpr fun x _ ↦ hr x
    have hL₀ : 0 < L₀ := by
      rcases hsne with ⟨y, hys⟩
      exact lt_of_lt_of_le (hL y) (Finset.le_sup' L hys)
    obtain ⟨M, hM⟩ := (hK.image (continuous_gradient_of_contDiff hcd).norm).bddAbove
    have hM_nn : 0 ≤ M := by
      rcases hKne with ⟨x₀, hx₀⟩
      exact (norm_nonneg _).trans (hM ⟨x₀, hx₀, rfl⟩)
    refine ⟨max L₀ (2 * M / r₀), lt_of_lt_of_le hL₀ (le_max_left _ _), fun u hu v hv ↦ ?_⟩
    by_cases hdist : dist u v < r₀
    · obtain ⟨x, hxs, hux⟩ := Set.mem_iUnion₂.mp (hs hu)
      have hux2 : u ∈ Metric.ball x (2 * r x) :=
        Metric.mem_ball.mpr ((Metric.mem_ball.mp hux).trans (by linarith [hr x]))
      have hvx2 : v ∈ Metric.ball x (2 * r x) := by
        rw [Metric.mem_ball]
        have hr_le : r₀ ≤ r x := Finset.inf'_le r hxs
        calc dist v x ≤ dist v u + dist u x := dist_triangle v u x
          _ = dist u v + dist u x := by rw [dist_comm v u]
          _ < r₀ + r x := add_lt_add hdist (Metric.mem_ball.mp hux)
          _ ≤ 2 * r x := by linarith
      calc ‖∇ f u - ∇ f v‖ ≤ L x * ‖u - v‖ := hLip_ball x u hux2 v hvx2
        _ ≤ L₀ * ‖u - v‖ := mul_le_mul_of_nonneg_right (Finset.le_sup' L hxs) (norm_nonneg _)
        _ ≤ max L₀ (2 * M / r₀) * ‖u - v‖ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    · push Not at hdist
      rw [dist_eq_norm] at hdist
      have hgrad_u : ‖∇ f u‖ ≤ M := hM ⟨u, hu, rfl⟩
      have hgrad_v : ‖∇ f v‖ ≤ M := hM ⟨v, hv, rfl⟩
      have htri : ‖∇ f u - ∇ f v‖ ≤ 2 * M := (norm_sub_le _ _).trans (by linarith)
      have hmul : 2 * M ≤ (2 * M / r₀) * ‖u - v‖ := by
        calc 2 * M = (2 * M / r₀) * r₀ := by field_simp [hr₀.ne']
          _ ≤ (2 * M / r₀) * ‖u - v‖ := mul_le_mul_of_nonneg_left hdist (by positivity)
      exact htri.trans (hmul.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))

end FunctionClasses

/-! ### 2. Quadratic descent inequality on segments and globally -/

section DescentLemma

/-- Two-sided quadratic Taylor bound for functions differentiable on `segment ℝ x y` whose gradient
is `L`-Lipschitz continuous (`L > 0`) on `segment ℝ x y`. -/
theorem abs_sub_sub_inner_gradient_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} {L : ℝ} (hL : 0 < L)
    (hdiff : ∀ z ∈ segment ℝ x y, DifferentiableAt ℝ f z)
    (hlip : ∀ u ∈ segment ℝ x y, ∀ v ∈ segment ℝ x y, ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖) :
    |f y - f x - ⟪∇ f x, y - x⟫_ℝ| ≤ (L / 2) * ‖y - x‖ ^ 2 := by
  let ψ : ℝ → ℝ := fun s ↦ f (x + s • (y - x)) - s * ⟪∇ f x, y - x⟫_ℝ
  let g : ℝ → ℝ := fun s ↦ ⟪∇ f (x + s • (y - x)) - ∇ f x, y - x⟫_ℝ
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ segment ℝ x y := fun t ht ↦
    (convex_segment x y).add_smul_sub_mem (left_mem_segment ℝ x y) (right_mem_segment ℝ x y) ht
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt ψ (g t) t := fun t ht ↦ by
    have ht01 : t ∈ Icc (0 : ℝ) 1 := by rwa [uIcc_of_le zero_le_one] at ht
    have hcomp := Optimization.hasDerivAt_line_eq_inner_gradient (x := x) (d := y - x) (t := t)
      (hdiff _ (hseg t ht01))
    have hlin : HasDerivAt (fun s : ℝ ↦ s * ⟪∇ f x, y - x⟫_ℝ) ⟪∇ f x, y - x⟫_ℝ t := by
      simpa using (hasDerivAt_id t).mul_const ⟪∇ f x, y - x⟫_ℝ
    simpa [ψ, g, inner_sub_left] using hcomp.fun_sub hlin
  have hgrad_lip : LipschitzOnWith (Real.toNNReal (L * ‖y - x‖))
      (fun s : ℝ ↦ ∇ f (x + s • (y - x))) (Icc 0 1) := by
    intro s hs t ht
    rw [edist_dist, edist_dist, dist_eq_norm, Real.dist_eq]
    have hst := hlip _ (hseg s hs) _ (hseg t ht)
    have hsub : (x + s • (y - x)) - (x + t • (y - x)) = (s - t) • (y - x) := by
      rw [sub_smul]; abel
    rw [hsub, norm_smul, Real.norm_eq_abs] at hst
    have hcoe : ((Real.toNNReal (L * ‖y - x‖) : NNReal) : ENNReal) =
        ENNReal.ofReal (L * ‖y - x‖) := rfl
    rw [hcoe, ← ENNReal.ofReal_mul (mul_nonneg hL.le (norm_nonneg _))]
    exact ENNReal.ofReal_le_ofReal (by linarith [hst])
  have hg_cont : ContinuousOn g (Icc 0 1) :=
    (hgrad_lip.continuousOn.sub continuousOn_const).inner continuousOn_const
  have hg_int : IntervalIntegrable g MeasureTheory.volume 0 1 :=
    hg_cont.intervalIntegrable_of_Icc zero_le_one
  have hftc : ∫ t in (0 : ℝ)..1, g t = f y - f x - ⟪∇ f x, y - x⟫_ℝ := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hg_int
    have h2 : ψ 1 - ψ 0 = f y - f x - ⟪∇ f x, y - x⟫_ℝ := by
      simp only [ψ, one_smul, add_sub_cancel, one_mul, zero_smul, add_zero, zero_mul, sub_zero]
      ring
    exact h1.trans h2
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1, |g t| ≤ L * ‖y - x‖ ^ 2 * t := fun t ht ↦ by
    have hcs := abs_real_inner_le_norm (∇ f (x + t • (y - x)) - ∇ f x) (y - x)
    have hlt := hlip _ (hseg t ht) x (left_mem_segment ℝ x y)
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1] at hlt
    calc |g t| ≤ ‖∇ f (x + t • (y - x)) - ∇ f x‖ * ‖y - x‖ := hcs
      _ ≤ (L * (t * ‖y - x‖)) * ‖y - x‖ := mul_le_mul_of_nonneg_right hlt (norm_nonneg _)
      _ = L * ‖y - x‖ ^ 2 * t := by ring
  have hmono : ∫ t in (0 : ℝ)..1, |g t| ≤ ∫ t in (0 : ℝ)..1, L * ‖y - x‖ ^ 2 * t :=
    intervalIntegral.integral_mono_on zero_le_one hg_int.abs
      ((continuous_const.mul continuous_id).intervalIntegrable 0 1) hbound
  have hrhs : ∫ t in (0 : ℝ)..1, L * ‖y - x‖ ^ 2 * t = (L / 2) * ‖y - x‖ ^ 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]; ring
  calc |f y - f x - ⟪∇ f x, y - x⟫_ℝ|
      = |∫ t in (0 : ℝ)..1, g t| := by rw [hftc]
    _ ≤ ∫ t in (0 : ℝ)..1, |g t| := intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, L * ‖y - x‖ ^ 2 * t := hmono
    _ = (L / 2) * ‖y - x‖ ^ 2 := hrhs

/-- Upper quadratic descent inequality along a line segment on which `f` is differentiable and
`∇ f` is `L`-Lipschitz continuous (`L > 0`). -/
theorem sub_le_inner_gradient_add_half_mul_norm_sq {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} {L : ℝ} (hL : 0 < L)
    (hdiff : ∀ z ∈ segment ℝ x y, DifferentiableAt ℝ f z)
    (hlip : ∀ u ∈ segment ℝ x y, ∀ v ∈ segment ℝ x y, ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖) :
    f y - f x ≤ ⟪∇ f x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2 := by
  have h := (abs_le.mp (abs_sub_sub_inner_gradient_le hL hdiff hlip)).2
  linarith

/-- Global two-sided quadratic Taylor bound for `IsC11With f L`. -/
theorem IsC11With.abs_sub_sub_inner_gradient_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {L : ℝ} (hf : IsC11With f L) (x y : EuclideanSpace ℝ (Fin n)) :
    |f y - f x - ⟪∇ f x, y - x⟫_ℝ| ≤ (L / 2) * ‖y - x‖ ^ 2 :=
  Papers.arxiv_2311_16850.abs_sub_sub_inner_gradient_le hf.2.1 (fun z _ ↦ hf.differentiable z)
    (fun u _ v _ ↦ hf.2.2 u v)

/-- Global upper quadratic descent inequality for `IsC11With f L`. -/
theorem IsC11With.sub_le_inner_gradient_add_half_mul_norm_sq {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ} (hf : IsC11With f L)
    (x y : EuclideanSpace ℝ (Fin n)) :
    f y - f x ≤ ⟪∇ f x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2 :=
  Papers.arxiv_2311_16850.sub_le_inner_gradient_add_half_mul_norm_sq hf.2.1
    (fun z _ ↦ hf.differentiable z) (fun u _ v _ ↦ hf.2.2 u v)

end DescentLemma

/-! ### 3. Subsequential extraction and Ostrowski's theorem -/

section SubsequenceAndOstrowski

/-- If `∑ ‖x (k + 1) - x k‖ * ‖d k‖ < ∞`, `xBar` is a cluster point of `x`, and `0` is a cluster
point of `d`, then there is an infinite index set `J ⊆ ℕ` along which `x k → xBar` and
`d k → 0`. -/
theorem exists_infinite_tendsto_of_summable_norm_sub_mul {n : ℕ}
    {x d : ℕ → EuclideanSpace ℝ (Fin n)} {xBar : EuclideanSpace ℝ (Fin n)}
    (hsum : Summable (fun k ↦ ‖x (k + 1) - x k‖ * ‖d k‖))
    (hxBar : MapClusterPt xBar Filter.atTop x)
    (hd0 : MapClusterPt 0 Filter.atTop d) :
    ∃ J : Set ℕ, J.Infinite ∧
      Filter.Tendsto x (Filter.atTop ⊓ Filter.principal J) (𝓝 xBar) ∧
      Filter.Tendsto d (Filter.atTop ⊓ Filter.principal J) (𝓝 0) := by
  classical
  have hstep : ∀ m N : ℕ, ∃ k ≥ N,
      ‖x k - xBar‖ < 1 / ((m : ℝ) + 1) ∧ ‖d k‖ < 1 / ((m : ℝ) + 1) := by
    intro m N
    let ε : ℝ := 1 / ((m : ℝ) + 1)
    have hε : 0 < ε := by positivity
    have hε2 : 0 < ε / 2 := half_pos hε
    have hcauchy : CauchySeq (fun K : ℕ ↦ ∑ j ∈ Finset.range K, ‖x (j + 1) - x j‖ * ‖d j‖) :=
      hsum.hasSum.tendsto_sum_nat.cauchySeq
    obtain ⟨K₀, hK₀⟩ := Metric.cauchySeq_iff.mp hcauchy ((ε / 4) ^ 2) (by positivity)
    obtain ⟨k₁, hk₁_ge, hk₁_ball⟩ :=
      (Filter.frequently_atTop.mp (hxBar.frequently (Metric.ball_mem_nhds xBar hε2))) (max K₀ N)
    have hk₁_dist : ‖x k₁ - xBar‖ < ε / 2 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hk₁_ball
    by_cases hd₁ : ‖d k₁‖ < ε
    · exact ⟨k₁, (le_max_right K₀ N).trans hk₁_ge, hk₁_dist.trans (by linarith), hd₁⟩
    · push Not at hd₁
      obtain ⟨M, hM_gt, hM_ball⟩ :=
        (Filter.frequently_atTop.mp (hd0.frequently (Metric.ball_mem_nhds 0 hε2))) (k₁ + 1)
      have hM_dist : ‖d M‖ < ε / 2 := by
        simpa [Metric.mem_ball, dist_zero_right] using hM_ball
      let S : Finset ℕ := (Finset.Icc (k₁ + 1) M).filter (fun k ↦ ‖d k‖ < ε / 2)
      have hM_mem : M ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hM_gt, le_rfl⟩, hM_dist⟩
      let k₂ : ℕ := S.min' ⟨M, hM_mem⟩
      have hk₂_mem : k₂ ∈ S := Finset.min'_mem S ⟨M, hM_mem⟩
      have hk₂_ge : k₁ + 1 ≤ k₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk₂_mem).1).1
      have hk₂_d : ‖d k₂‖ < ε / 2 := (Finset.mem_filter.mp hk₂_mem).2
      have htail : ∑ j ∈ Finset.Ico k₁ k₂, ‖x (j + 1) - x j‖ * ‖d j‖ < (ε / 4) ^ 2 := by
        have hdist := hK₀ k₂ (le_trans (le_max_left K₀ N) (hk₁_ge.trans (by omega))) k₁
          (le_trans (le_max_left K₀ N) hk₁_ge)
        rw [Real.dist_eq, ← Finset.sum_Ico_eq_sub _ (by omega : k₁ ≤ k₂), abs_of_nonneg] at hdist
        · exact hdist
        · exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
      have hd_lower : ∀ j ∈ Finset.Ico k₁ k₂, ε / 2 ≤ ‖d j‖ := by
        intro j hj
        rw [Finset.mem_Ico] at hj
        rcases eq_or_lt_of_le hj.1 with rfl | hgt
        · linarith
        · by_contra hlt; push Not at hlt
          have hj_mem : j ∈ S := Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hgt, hj.2.le.trans (Finset.mem_Icc.mp
              (Finset.mem_filter.mp hk₂_mem).1).2⟩, hlt⟩
          exact absurd (Finset.min'_le S j hj_mem) (not_le_of_gt hj.2)
      have hsum_bound : (ε / 2) * ‖x k₂ - x k₁‖ < (ε / 4) ^ 2 := by
        have htele : x k₂ - x k₁ = ∑ j ∈ Finset.Ico k₁ k₂, (x (j + 1) - x j) := by
          clear hd_lower hk₂_d hk₂_mem htail
          obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (by omega : k₁ ≤ k₂)
          rw [ht]
          clear ht
          induction t with
          | zero => simp
          | succ t ih =>
            rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right k₁ t), ← ih]; abel
        calc (ε / 2) * ‖x k₂ - x k₁‖
            ≤ (ε / 2) * ∑ j ∈ Finset.Ico k₁ k₂, ‖x (j + 1) - x j‖ :=
              mul_le_mul_of_nonneg_left (htele ▸ norm_sum_le _ _) hε2.le
          _ = ∑ j ∈ Finset.Ico k₁ k₂, ‖x (j + 1) - x j‖ * (ε / 2) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
          _ ≤ ∑ j ∈ Finset.Ico k₁ k₂, ‖x (j + 1) - x j‖ * ‖d j‖ :=
              Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hd_lower j hj)
                (norm_nonneg _)
          _ < (ε / 4) ^ 2 := htail
      have hk₂_diff : ‖x k₂ - x k₁‖ < ε / 2 :=
        lt_of_mul_lt_mul_left (hsum_bound.trans (by nlinarith)) hε2.le
      have hk₂_x : ‖x k₂ - xBar‖ < ε := by
        have htri : ‖x k₂ - xBar‖ ≤ ‖x k₂ - x k₁‖ + ‖x k₁ - xBar‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (x k₂ - x k₁) (x k₁ - xBar)
        linarith
      exact ⟨k₂, by omega, hk₂_x, hk₂_d.trans (by linarith)⟩
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (hstep 0 0))
    (fun m prev ↦ Classical.choose (hstep (m + 1) (prev + 1)))
  have hφ_spec : ∀ m : ℕ, ‖x (φ m) - xBar‖ < 1 / ((m : ℝ) + 1) ∧
      ‖d (φ m)‖ < 1 / ((m : ℝ) + 1) := fun m ↦ by
    cases m with
    | zero => exact (Classical.choose_spec (hstep 0 0)).2
    | succ m => exact (Classical.choose_spec (hstep (m + 1) (φ m + 1))).2
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun m ↦ by
    have hge := (Classical.choose_spec (hstep (m + 1) (φ m + 1))).1
    change φ m < Classical.choose (hstep (m + 1) (φ m + 1)); omega
  refine ⟨Set.range φ, Set.infinite_range_of_injective hφ_strict.injective, ?_, ?_⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
    rw [Filter.eventually_inf_principal, Filter.eventually_atTop]
    refine ⟨φ M, fun k hk ⟨m, hm⟩ ↦ ?_⟩
    subst hm
    have hinv : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) := one_div_le_one_div_of_le
      (by positivity) (by exact_mod_cast Nat.add_le_add_right (hφ_strict.le_iff_le.mp hk) 1)
    rw [dist_eq_norm]; exact (hφ_spec m).1.trans (hinv.trans_lt hM)
  · rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
    rw [Filter.eventually_inf_principal, Filter.eventually_atTop]
    refine ⟨φ M, fun k hk ⟨m, hm⟩ ↦ ?_⟩
    subst hm
    have hinv : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) := one_div_le_one_div_of_le
      (by positivity) (by exact_mod_cast Nat.add_le_add_right (hφ_strict.le_iff_le.mp hk) 1)
    rw [dist_zero_right]; exact (hφ_spec m).2.trans (hinv.trans_lt hM)

/-- **Ostrowski's theorem (i)**: if `‖x (k + 1) - x k‖ → 0` and `x` is bounded, then its
cluster-point set is nonempty, compact, and connected. -/
theorem ostrowski_clusterSet_nonempty_compact_connected {n : ℕ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hstep : Filter.Tendsto (fun k ↦ ‖x (k + 1) - x k‖) Filter.atTop (𝓝 0))
    (hbdd : Bornology.IsBounded (Set.range x)) :
    (Optimization.clusterSet x).Nonempty ∧ IsCompact (Optimization.clusterSet x) ∧
      IsConnected (Optimization.clusterSet x) :=
  ⟨Optimization.clusterSet_nonempty_of_isBounded_properSpace hbdd,
    Optimization.isCompact_clusterSet_of_isBounded_properSpace hbdd,
    Optimization.isConnected_clusterSet_of_isBounded_normed_properSpace hbdd hstep⟩

/-- **Ostrowski's theorem (ii)**: if `‖x (k + 1) - x k‖ → 0` and `xBar` is an isolated cluster
point of `x`, then `x` converges to `xBar` (no global boundedness assumed). -/
theorem ostrowski_tendsto_of_isolated_clusterPt {n : ℕ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {xBar : EuclideanSpace ℝ (Fin n)}
    (hstep : Filter.Tendsto (fun k ↦ ‖x (k + 1) - x k‖) Filter.atTop (𝓝 0))
    (hxBar : xBar ∈ Optimization.clusterSet x)
    (hisol : ∃ U ∈ 𝓝 xBar, U ∩ Optimization.clusterSet x ⊆ {xBar}) :
    Filter.Tendsto x Filter.atTop (𝓝 xBar) := by
  obtain ⟨U, hU, hsub⟩ := hisol
  obtain ⟨r, hr, hclosed⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
  exact Optimization.tendsto_of_isolated_mapClusterPt_normed_properSpace hr hxBar hstep
    fun y hy hyC ↦ mem_singleton_iff.mp (hsub ⟨hclosed hy, hyC⟩)

end SubsequenceAndOstrowski

/-! ### 4. Kurdyka–Łojasiewicz property and Łojasiewicz exponent specialization -/

section KLProperty

/-- Smooth Kurdyka–Łojasiewicz (KL) property at `xBar`: there exist `η > 0`, a neighborhood `U` of
`xBar`, and a nondecreasing function `ψ : (0, η) → (0, ∞)` with `1 / ψ` integrable on `(0, η)` such
that `ψ (f x - f xBar) ≤ ‖∇ f x‖` for all `x ∈ U` with `f xBar < f x < f xBar + η`. -/
def HasKLPropertyAt {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xBar : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ η > 0, ∃ U ∈ 𝓝 xBar, ∃ ψ : ℝ → ℝ,
    MonotoneOn ψ (Set.Ioo 0 η) ∧
    (∀ t ∈ Set.Ioo 0 η, 0 < ψ t) ∧
    MeasureTheory.IntegrableOn (fun t ↦ 1 / ψ t) (Set.Ioo 0 η) MeasureTheory.volume ∧
    ∀ x ∈ U, f xBar < f x → f x < f xBar + η → ψ (f x - f xBar) ≤ ‖∇ f x‖

/-- Definitional equality unfolding `HasKLPropertyAt`. -/
lemma hasKLPropertyAt_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xBar : EuclideanSpace ℝ (Fin n)) :
    HasKLPropertyAt f xBar =
      (∃ η > 0, ∃ U ∈ 𝓝 xBar, ∃ ψ : ℝ → ℝ,
        MonotoneOn ψ (Set.Ioo 0 η) ∧
        (∀ t ∈ Set.Ioo 0 η, 0 < ψ t) ∧
        MeasureTheory.IntegrableOn (fun t ↦ 1 / ψ t) (Set.Ioo 0 η) MeasureTheory.volume ∧
        ∀ x ∈ U, f xBar < f x → f x < f xBar + η → ψ (f x - f xBar) ≤ ‖∇ f x‖) :=
  rfl

/-- Simplification characterization of `HasKLPropertyAt`. -/
@[simp, grind =]
lemma hasKLPropertyAt_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xBar : EuclideanSpace ℝ (Fin n)} :
    HasKLPropertyAt f xBar ↔
      ∃ η > 0, ∃ U ∈ 𝓝 xBar, ∃ ψ : ℝ → ℝ,
        MonotoneOn ψ (Set.Ioo 0 η) ∧
        (∀ t ∈ Set.Ioo 0 η, 0 < ψ t) ∧
        MeasureTheory.IntegrableOn (fun t ↦ 1 / ψ t) (Set.Ioo 0 η) MeasureTheory.volume ∧
        ∀ x ∈ U, f xBar < f x → f x < f xBar + η → ψ (f x - f xBar) ≤ ‖∇ f x‖ :=
  Iff.rfl

/-- Power-type Kurdyka–Łojasiewicz (Łojasiewicz exponent) property at `xBar` with `M > 0` and
`q ∈ (0, 1)`: `M * (f x - f xBar) ^ q ≤ ‖∇ f x‖` on a neighborhood of `xBar` in
`(f xBar, f xBar + η)`. -/
def HasKLExponentAt {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xBar : EuclideanSpace ℝ (Fin n)) (M q : ℝ) : Prop :=
  0 < M ∧ q ∈ Set.Ioo 0 1 ∧ ∃ η > 0, ∃ U ∈ 𝓝 xBar,
    ∀ x ∈ U, f xBar < f x → f x < f xBar + η → M * (f x - f xBar) ^ q ≤ ‖∇ f x‖

/-- Definitional equality unfolding `HasKLExponentAt`. -/
lemma hasKLExponentAt_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xBar : EuclideanSpace ℝ (Fin n)) (M q : ℝ) :
    HasKLExponentAt f xBar M q =
      (0 < M ∧ q ∈ Set.Ioo 0 1 ∧ ∃ η > 0, ∃ U ∈ 𝓝 xBar,
        ∀ x ∈ U, f xBar < f x → f x < f xBar + η → M * (f x - f xBar) ^ q ≤ ‖∇ f x‖) :=
  rfl

/-- Simplification characterization of `HasKLExponentAt`. -/
@[simp, grind =]
lemma hasKLExponentAt_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xBar : EuclideanSpace ℝ (Fin n)} {M q : ℝ} :
    HasKLExponentAt f xBar M q ↔
      0 < M ∧ q ∈ Set.Ioo 0 1 ∧ ∃ η > 0, ∃ U ∈ 𝓝 xBar,
        ∀ x ∈ U, f xBar < f x → f x < f xBar + η → M * (f x - f xBar) ^ q ≤ ‖∇ f x‖ :=
  Iff.rfl

/-- Extracting an open bounded KL neighborhood from `HasKLPropertyAt`. -/
theorem HasKLPropertyAt.exists_isOpen_isBounded {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xBar : EuclideanSpace ℝ (Fin n)} (hKL : HasKLPropertyAt f xBar) :
    ∃ η > 0, ∃ U : Set (EuclideanSpace ℝ (Fin n)),
      IsOpen U ∧ Bornology.IsBounded U ∧ xBar ∈ U ∧ ∃ ψ : ℝ → ℝ,
        MonotoneOn ψ (Set.Ioo 0 η) ∧
        (∀ t ∈ Set.Ioo 0 η, 0 < ψ t) ∧
        MeasureTheory.IntegrableOn (fun t ↦ 1 / ψ t) (Set.Ioo 0 η) MeasureTheory.volume ∧
        ∀ x ∈ U, f xBar < f x → f x < f xBar + η → ψ (f x - f xBar) ≤ ‖∇ f x‖ := by
  rcases hKL with ⟨η, hη, U₀, hU₀, ψ, hmono, hpos, hint, hkl⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU₀
  exact ⟨η, hη, Metric.ball xBar r, Metric.isOpen_ball, Metric.isBounded_ball,
    Metric.mem_ball_self hr, ψ, hmono, hpos, hint, fun x hx hlt hhi ↦ hkl x (hball hx) hlt hhi⟩

/-- Extracting an open bounded KL neighborhood from `HasKLExponentAt`. -/
theorem HasKLExponentAt.exists_isOpen_isBounded {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xBar : EuclideanSpace ℝ (Fin n)} {M q : ℝ} (hKL : HasKLExponentAt f xBar M q) :
    ∃ η > 0, ∃ U : Set (EuclideanSpace ℝ (Fin n)),
      IsOpen U ∧ Bornology.IsBounded U ∧ xBar ∈ U ∧
      ∀ x ∈ U, f xBar < f x → f x < f xBar + η → M * (f x - f xBar) ^ q ≤ ‖∇ f x‖ := by
  rcases hKL with ⟨_, _, η, hη, U₀, hU₀, hkl⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU₀
  exact ⟨η, hη, Metric.ball xBar r, Metric.isOpen_ball, Metric.isBounded_ball,
    Metric.mem_ball_self hr, fun x hx hlt hhi ↦ hkl x (hball hx) hlt hhi⟩

/-- If `f` satisfies the KL inequality on an open set `U` relative to `f xBar`, then
`HasKLPropertyAt` holds at every point `y ∈ U` with `f y = f xBar`. -/
theorem HasKLPropertyAt.of_mem_eq {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xBar y : EuclideanSpace ℝ (Fin n)} {η : ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {ψ : ℝ → ℝ} (hη : 0 < η) (hU : IsOpen U) (hy : y ∈ U) (hfy : f y = f xBar)
    (hmono : MonotoneOn ψ (Set.Ioo 0 η)) (hpos : ∀ t ∈ Set.Ioo 0 η, 0 < ψ t)
    (hint : MeasureTheory.IntegrableOn (fun t ↦ 1 / ψ t) (Set.Ioo 0 η) MeasureTheory.volume)
    (hkl : ∀ x ∈ U, f xBar < f x → f x < f xBar + η → ψ (f x - f xBar) ≤ ‖∇ f x‖) :
    HasKLPropertyAt f y :=
  ⟨η, hη, U, hU.mem_nhds hy, ψ, hmono, hpos, hint, fun x hx hlo hhi ↦ by
    rw [hfy] at hlo hhi ⊢; exact hkl x hx hlo hhi⟩

/-- If `f` satisfies the Łojasiewicz exponent inequality on an open set `U` relative to `f xBar`,
then `HasKLExponentAt` holds at every point `y ∈ U` with `f y = f xBar`. -/
theorem HasKLExponentAt.of_mem_eq {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xBar y : EuclideanSpace ℝ (Fin n)} {M q η : ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hM : 0 < M) (hq : q ∈ Set.Ioo 0 1) (hη : 0 < η) (hU : IsOpen U) (hy : y ∈ U)
    (hfy : f y = f xBar)
    (hkl : ∀ x ∈ U, f xBar < f x → f x < f xBar + η → M * (f x - f xBar) ^ q ≤ ‖∇ f x‖) :
    HasKLExponentAt f y M q :=
  ⟨hM, hq, η, hη, U, hU.mem_nhds hy, fun x hx hlo hhi ↦ by
    rw [hfy] at hlo hhi ⊢; exact hkl x hx hlo hhi⟩

/-- Every `C¹` function satisfies `HasKLPropertyAt` at every nonstationary point `∇ f xBar ≠ 0`. -/
theorem hasKLPropertyAt_of_gradient_ne_zero {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xBar : EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 1 f) (hne : ∇ f xBar ≠ 0) :
    HasKLPropertyAt f xBar := by
  let c : ℝ := ‖∇ f xBar‖ / 2
  have hc : 0 < c := half_pos (norm_pos_iff.mpr hne)
  have hlt : c < ‖∇ f xBar‖ := half_lt_self (norm_pos_iff.mpr hne)
  have hcont : ContinuousAt (fun x ↦ ‖∇ f x‖) xBar :=
    (continuous_gradient_of_contDiff hf).norm.continuousAt
  have hnhds : {x | c < ‖∇ f x‖} ∈ 𝓝 xBar := hcont (isOpen_Ioi.mem_nhds hlt)
  refine ⟨1, zero_lt_one, {x | c < ‖∇ f x‖}, hnhds, fun _ ↦ c,
    fun _ _ _ _ _ ↦ le_rfl, fun _ _ ↦ hc, ?_, fun x hx _ _ ↦ le_of_lt hx⟩
  exact MeasureTheory.integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)

/-- Any function satisfying `HasKLExponentAt f xBar M q` with `M > 0` and `q ∈ (0, 1)` satisfies
`HasKLPropertyAt f xBar`. -/
theorem HasKLExponentAt.hasKLPropertyAt {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xBar : EuclideanSpace ℝ (Fin n)} {M q : ℝ} (hKL : HasKLExponentAt f xBar M q) :
    HasKLPropertyAt f xBar := by
  rcases hKL with ⟨hM, hq, η, hη, U, hU, hkl⟩
  refine ⟨η, hη, U, hU, fun t ↦ M * t ^ q, ?_, ?_, ?_, hkl⟩
  · intro a ha b _ hab
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha.1.le hab hq.1.le) hM.le
  · intro t ht
    exact mul_pos hM (Real.rpow_pos_of_pos ht.1 q)
  · have h_rpow : MeasureTheory.IntegrableOn (fun t : ℝ ↦ t ^ (-q)) (Set.Ioo 0 η) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff hη).mpr (by linarith [hq.2])
    refine MeasureTheory.IntegrableOn.congr_fun (h_rpow.const_mul M⁻¹) (fun t ht ↦ ?_)
      measurableSet_Ioo
    simp only [one_div, mul_inv_rev, mul_comm, Real.rpow_neg ht.1.le]

end KLProperty

/-! ### 5. Desingularizing integral and global KL convergence -/

section KLConvergence

/-- Desingularizing primitive `φ(s) := ∫ t in Ioo 0 s, 1 / ψ t` for a KL desingularizing
function `ψ`. For `s ≤ 0`, `Ioo 0 s = ∅` so `desingularizingIntegral ψ s = 0`. -/
noncomputable def desingularizingIntegral (ψ : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ t in Set.Ioo 0 s, 1 / ψ t

/-- Definitional equality unfolding `desingularizingIntegral`. -/
lemma desingularizingIntegral_def (ψ : ℝ → ℝ) (s : ℝ) :
    desingularizingIntegral ψ s = ∫ t in Set.Ioo 0 s, 1 / ψ t :=
  rfl

/-- `desingularizingIntegral ψ s = 0` whenever `s ≤ 0`. -/
lemma desingularizingIntegral_of_nonpos {ψ : ℝ → ℝ} {s : ℝ} (hs : s ≤ 0) :
    desingularizingIntegral ψ s = 0 := by
  rw [desingularizingIntegral, Set.Ioo_eq_empty_of_le hs, MeasureTheory.setIntegral_empty]

/-- `desingularizingIntegral ψ 0 = 0`. -/
@[simp]
lemma desingularizingIntegral_zero (ψ : ℝ → ℝ) : desingularizingIntegral ψ 0 = 0 :=
  desingularizingIntegral_of_nonpos le_rfl

/-- Nonnegativity of `desingularizingIntegral ψ s` for `s ≤ η` when `ψ > 0` on `Ioo 0 η`. -/
lemma desingularizingIntegral_nonneg {ψ : ℝ → ℝ} {η s : ℝ}
    (hpos : ∀ t ∈ Set.Ioo 0 η, 0 < ψ t) (hs : s ≤ η) :
    0 ≤ desingularizingIntegral ψ s := by
  rcases le_or_gt s 0 with hs0 | hs0
  · rw [desingularizingIntegral_of_nonpos hs0]
  · refine MeasureTheory.setIntegral_nonneg measurableSet_Ioo fun t ht ↦ ?_
    exact div_nonneg zero_le_one (hpos t ⟨ht.1, ht.2.trans_le hs⟩).le

/-- Monotonicity of `desingularizingIntegral ψ` on `[0, η]` when `ψ > 0` and `1 / ψ` is integrable
on `Ioo 0 η`. -/
lemma desingularizingIntegral_mono {ψ : ℝ → ℝ} {η a b : ℝ}
    (hpos : ∀ t ∈ Set.Ioo 0 η, 0 < ψ t)
    (hint : MeasureTheory.IntegrableOn (fun t ↦ 1 / ψ t) (Set.Ioo 0 η) MeasureTheory.volume)
    (hab : a ≤ b) (hb : b ≤ η) :
    desingularizingIntegral ψ a ≤ desingularizingIntegral ψ b := by
  change ∫ t in Set.Ioo 0 a, 1 / ψ t ≤ ∫ t in Set.Ioo 0 b, 1 / ψ t
  refine MeasureTheory.setIntegral_mono_set (hint.mono (Set.Ioo_subset_Ioo_right hb) le_rfl) ?_ ?_
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with t ht
    exact div_nonneg zero_le_one (hpos t ⟨ht.1, ht.2.trans_le hb⟩).le
  · exact Filter.Eventually.of_forall (Set.Ioo_subset_Ioo_right hab)

/-- Right continuity at `0` (and full continuity at `0` by vanishing on `s ≤ 0`) of
`desingularizingIntegral ψ`. -/
theorem desingularizingIntegral_tendsto_zero {ψ : ℝ → ℝ} {η : ℝ} (hη : 0 < η)
    (hint : MeasureTheory.IntegrableOn (fun t ↦ 1 / ψ t) (Set.Ioo 0 η) MeasureTheory.volume) :
    Filter.Tendsto (desingularizingIntegral ψ) (𝓝 0) (𝓝 0) := by
  have hint_icc : MeasureTheory.IntegrableOn (fun t ↦ 1 / ψ t) (Set.Icc 0 η)
      MeasureTheory.volume :=
    MeasureTheory.IntegrableOn.congr_set_ae hint (by
      exact (MeasureTheory.Ioo_ae_eq_Icc (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := η)).symm)
  have hcont_ioc : ContinuousOn (fun s ↦ ∫ t in Set.Ioc 0 s, 1 / ψ t) (Set.Icc 0 η) :=
    intervalIntegral.continuousOn_primitive hint_icc
  have h_eq : ∀ s : ℝ, desingularizingIntegral ψ s = ∫ t in Set.Ioc 0 s, 1 / ψ t := fun s ↦ by
    rw [desingularizingIntegral, MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
  have hcont_icc : ContinuousOn (desingularizingIntegral ψ) (Set.Icc 0 η) := by
    simpa only [← h_eq] using hcont_ioc
  have hright : Filter.Tendsto (desingularizingIntegral ψ) (𝓝[≥] 0) (𝓝 0) := by
    have hwithin : ContinuousWithinAt (desingularizingIntegral ψ) (Set.Icc 0 η) 0 :=
      hcont_icc 0 ⟨le_rfl, hη.le⟩
    rw [ContinuousWithinAt, desingularizingIntegral_zero] at hwithin
    exact hwithin.mono_left (le_inf nhdsWithin_le_nhds
      (Filter.le_principal_iff.mpr (Icc_mem_nhdsGE hη)))
  have hleft : Filter.Tendsto (desingularizingIntegral ψ) (𝓝[≤] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (desingularizingIntegral_of_nonpos hs).symm
  nth_rw 1 [← nhdsLE_sup_nhdsGE]
  exact hleft.sup hright

/-- Finite-step desingularizing integral bound: for a nondecreasing positive function `ψ` with
`1 / ψ` integrable on `(0, η)` and any `0 ≤ b ≤ a < η` (`0 < a`),
`(a - b) / ψ a ≤ desingularizingIntegral ψ a - desingularizingIntegral ψ b`. -/
theorem div_psi_le_desingularizingIntegral_sub {ψ : ℝ → ℝ} {η a b : ℝ}
    (hmono : MonotoneOn ψ (Set.Ioo 0 η))
    (hpos : ∀ t ∈ Set.Ioo 0 η, 0 < ψ t)
    (hint : MeasureTheory.IntegrableOn (fun t ↦ 1 / ψ t) (Set.Ioo 0 η) MeasureTheory.volume)
    (hb : 0 ≤ b) (hba : b ≤ a) (ha : a < η) (ha_pos : 0 < a) :
    (a - b) / ψ a ≤ desingularizingIntegral ψ a - desingularizingIntegral ψ b := by
  have hint_a : MeasureTheory.IntegrableOn (fun t ↦ 1 / ψ t) (Set.Ioc 0 a)
      MeasureTheory.volume :=
    (hint.mono (Set.Ioo_subset_Ioo_right ha.le) le_rfl).congr_set_ae
      MeasureTheory.Ioo_ae_eq_Ioc.symm
  have hint_b : MeasureTheory.IntegrableOn (fun t ↦ 1 / ψ t) (Set.Ioc 0 b)
      MeasureTheory.volume :=
    hint_a.mono (Set.Ioc_subset_Ioc_right hba) le_rfl
  have hint_ba : MeasureTheory.IntegrableOn (fun t ↦ 1 / ψ t) (Set.Ioc b a)
      MeasureTheory.volume :=
    hint_a.mono (Set.Ioc_subset_Ioc_left hb) le_rfl
  have hsplit : desingularizingIntegral ψ a - desingularizingIntegral ψ b =
      ∫ t in Set.Ioo b a, 1 / ψ t := by
    simp only [desingularizingIntegral,
      MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
    have hunion : Set.Ioc 0 a = Set.Ioc 0 b ∪ Set.Ioc b a := (Set.Ioc_union_Ioc_eq_Ioc hb hba).symm
    have hint_eq := MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl)
      measurableSet_Ioc hint_b hint_ba
    rw [← hunion] at hint_eq
    linarith
  rw [hsplit]
  have hconst : (a - b) / ψ a = ∫ _t in Set.Ioo b a, 1 / ψ a := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Ioo,
      max_eq_left (sub_nonneg.mpr hba)]
    ring
  rw [hconst]
  refine MeasureTheory.setIntegral_mono_on
    (MeasureTheory.integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne))
    (hint.mono (Set.Ioo_subset_Ioo hb ha.le) le_rfl) measurableSet_Ioo fun t ht ↦ ?_
  have ht_mem : t ∈ Set.Ioo 0 η := ⟨hb.trans_lt ht.1, ht.2.trans ha⟩
  exact one_div_le_one_div_of_le (hpos t ht_mem) (hmono ht_mem ⟨ha_pos, ha⟩ ht.2.le)

/-- **Absil–Mahony–Andrews global convergence under KL**: if `f` is `C¹`, `(x k)` satisfies the
primary descent condition `(H1)` and complementary descent condition `(H2)`, `xBar` is a cluster
point of `x`, and `f` satisfies `HasKLPropertyAt f xBar`, then `x k → xBar`. -/
theorem tendsto_of_kl_descent {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {xBar : EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    (hf : ContDiff ℝ 1 f) (hσ : 0 < σ)
    (hH1 : ∀ᶠ k in Filter.atTop,
      σ * ‖∇ f (x k)‖ * ‖x (k + 1) - x k‖ ≤ f (x k) - f (x (k + 1)))
    (hH2 : ∀ᶠ k in Filter.atTop, f (x (k + 1)) = f (x k) → x (k + 1) = x k)
    (hacc : MapClusterPt xBar Filter.atTop x)
    (hKL : HasKLPropertyAt f xBar) :
    Filter.Tendsto x Filter.atTop (𝓝 xBar) := by
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hH1
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hH2
  have hanti_step : ∀ k ≥ N₁, f (x (k + 1)) ≤ f (x k) := fun k hk ↦ by
    have h0 : 0 ≤ σ * ‖∇ f (x k)‖ * ‖x (k + 1) - x k‖ :=
      mul_nonneg (mul_nonneg hσ.le (norm_nonneg _)) (norm_nonneg _)
    linarith [hN₁ k hk]
  have hanti_tail : ∀ j k : ℕ, N₁ ≤ j → j ≤ k → f (x k) ≤ f (x j) := by
    intro j k hj hjk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjk
    induction m with
    | zero => simp
    | succ m ih =>
      calc f (x (j + (m + 1))) = f (x (j + m + 1)) := by rw [Nat.add_assoc]
        _ ≤ f (x (j + m)) := hanti_step (j + m) (hj.trans (Nat.le_add_right j m))
        _ ≤ f (x j) := ih (Nat.le_add_right j m)
  have hf_acc : MapClusterPt (f xBar) Filter.atTop (fun k ↦ f (x k)) :=
    hacc.continuousAt_comp hf.continuous.continuousAt
  have hf_ge : ∀ k ≥ N₁, f xBar ≤ f (x k) := by
    intro k hk; by_contra hlt; push Not at hlt
    obtain ⟨m, hm_ge, hm_mem⟩ :=
      (Filter.frequently_atTop.mp (hf_acc.frequently (Ioi_mem_nhds hlt))) k
    have hle := hanti_tail k m hk hm_ge
    linarith
  have hf_lim : Filter.Tendsto (fun k ↦ f (x k)) Filter.atTop (𝓝 (f xBar)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k₀, hk₀_ge, hk₀_mem⟩ :=
      (Filter.frequently_atTop.mp (hf_acc.frequently (Iio_mem_nhds (lt_add_of_pos_right _ hε)))) N₁
    refine ⟨k₀, fun k hk ↦ ?_⟩
    have hlo : f xBar ≤ f (x k) := hf_ge k (hk₀_ge.trans hk)
    have hhi : f (x k) ≤ f (x k₀) := hanti_tail k₀ k hk₀_ge hk
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlo)]
    linarith
  by_cases hhit : ∃ k₀ ≥ N₁, f (x k₀) = f xBar
  · obtain ⟨k₀, hk₀, hfk₀⟩ := hhit
    let K : ℕ := max k₀ N₂
    have hfxK : f (x K) = f xBar :=
      le_antisymm (hfk₀ ▸ hanti_tail k₀ K hk₀ (le_max_left _ _))
        (hf_ge K (hk₀.trans (le_max_left _ _)))
    have hconst : ∀ k ≥ K, x k = x K := by
      intro k hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      induction m with
      | zero => rfl
      | succ m ih =>
        have hmK : K ≤ K + m := Nat.le_add_right K m
        have hfm : f (x (K + m)) = f xBar :=
          le_antisymm (hfxK ▸ hanti_tail K (K + m) (hk₀.trans (le_max_left _ _)) hmK)
            (hf_ge (K + m) (hk₀.trans (le_max_left _ _) |>.trans hmK))
        have hfm1 : f (x (K + m + 1)) = f xBar :=
          le_antisymm (hfxK ▸ hanti_tail K (K + m + 1) (hk₀.trans (le_max_left _ _))
            (by omega)) (hf_ge (K + m + 1) (by omega))
        have heq_x := hN₂ (K + m) ((le_max_right k₀ N₂).trans hmK) (hfm1.trans hfm.symm)
        rw [← Nat.add_assoc, heq_x, ih hmK]
    have hx_const : Filter.Tendsto x Filter.atTop (𝓝 (x K)) :=
      tendsto_const_nhds.congr' ((eventually_ge_atTop K).mono fun k hk ↦ (hconst k hk).symm)
    have hKxBar : x K = xBar := (eq_of_nhds_neBot (hacc.clusterPt.mono hx_const)).symm
    rwa [← hKxBar]
  · push Not at hhit
    have hf_gt : ∀ k ≥ N₁, f xBar < f (x k) := fun k hk ↦
      lt_of_le_of_ne (hf_ge k hk) (Ne.symm (hhit k hk))
    rcases hKL with ⟨η, hη, U, hU, ψ, hmono, hpos, hint, hkl⟩
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
    let φ : ℝ → ℝ := desingularizingIntegral ψ
    obtain ⟨δ, hδ, hφ_small⟩ := Metric.mem_nhds_iff.mp
      ((desingularizingIntegral_tendsto_zero hη hint)
        (Metric.ball_mem_nhds 0 (show (0 : ℝ) < σ * (r / 2) by positivity)))
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (hf_lim (Iio_mem_nhds
      (lt_add_of_pos_right (f xBar) (lt_min hη hδ))))
    obtain ⟨k₀, hk₀_ge, hk₀_ball⟩ :=
      (Filter.frequently_atTop.mp (hacc.frequently (Metric.ball_mem_nhds xBar (half_pos hr))))
        (max N₁ K₁)
    have hk₀_N₁ : N₁ ≤ k₀ := (le_max_left N₁ K₁).trans hk₀_ge
    have hk₀_K₁ : K₁ ≤ k₀ := (le_max_right N₁ K₁).trans hk₀_ge
    have hk₀_lt_min : f (x k₀) < f xBar + min η δ := hK₁ k₀ hk₀_K₁
    have hφ_k0_lt : (1 / σ) * φ (f (x k₀) - f xBar) < r / 2 := by
      have hk₀_delta : f (x k₀) - f xBar ∈ Metric.ball 0 δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero,
          abs_of_nonneg (sub_nonneg.mpr (hf_ge k₀ hk₀_N₁))]
        exact (sub_lt_iff_lt_add'.mpr hk₀_lt_min).trans_le (min_le_right η δ)
      have hmem : φ (f (x k₀) - f xBar) ∈ Metric.ball 0 (σ * (r / 2)) := hφ_small hk₀_delta
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg
        (desingularizingIntegral_nonneg hpos
          ((sub_le_iff_le_add'.mpr hk₀_lt_min.le).trans (min_le_left η δ)))] at hmem
      rw [one_div_mul_eq_div, div_lt_iff₀ hσ]; linarith
    have h_ind : ∀ m : ℕ, x (k₀ + m) ∈ Metric.ball xBar r ∧
        ∑ j ∈ Finset.range m, ‖x (k₀ + j + 1) - x (k₀ + j)‖ ≤
          (1 / σ) * (φ (f (x k₀) - f xBar) - φ (f (x (k₀ + m)) - f xBar)) := by
      intro m
      induction m with
      | zero =>
        simp only [Nat.add_zero, Finset.range_zero, Finset.sum_empty, sub_self, mul_zero,
          le_refl, and_true]
        exact Metric.ball_subset_ball (by linarith) hk₀_ball
      | succ m ih =>
        have hkm_N₁ : N₁ ≤ k₀ + m := hk₀_N₁.trans (Nat.le_add_right k₀ m)
        have hkm_K₁ : K₁ ≤ k₀ + m := hk₀_K₁.trans (Nat.le_add_right k₀ m)
        have hkm_lt_min : f (x (k₀ + m)) < f xBar + min η δ := hK₁ (k₀ + m) hkm_K₁
        have hkm_lt : f (x (k₀ + m)) < f xBar + η :=
          hkm_lt_min.trans_le (add_le_add_right (min_le_left η δ) (f xBar))
        have hkm_gt : f xBar < f (x (k₀ + m)) := hf_gt (k₀ + m) hkm_N₁
        have hψ_le : ψ (f (x (k₀ + m)) - f xBar) ≤ ‖∇ f (x (k₀ + m))‖ :=
          hkl (x (k₀ + m)) (hball ih.1) hkm_gt hkm_lt
        have hψ_pos : 0 < ψ (f (x (k₀ + m)) - f xBar) :=
          hpos _ ⟨sub_pos.mpr hkm_gt, by linarith⟩
        have hdesc_m : σ * ψ (f (x (k₀ + m)) - f xBar) *
            ‖x (k₀ + m + 1) - x (k₀ + m)‖ ≤ f (x (k₀ + m)) - f (x (k₀ + m + 1)) :=
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hψ_le hσ.le)
            (norm_nonneg _)).trans (hN₁ (k₀ + m) hkm_N₁)
        have hstep_phi : ‖x (k₀ + m + 1) - x (k₀ + m)‖ ≤
            (1 / σ) * (φ (f (x (k₀ + m)) - f xBar) - φ (f (x (k₀ + m + 1)) - f xBar)) := by
          have h1 : ‖x (k₀ + m + 1) - x (k₀ + m)‖ ≤
              (1 / σ) * ((f (x (k₀ + m)) - f xBar - (f (x (k₀ + m + 1)) - f xBar)) /
                ψ (f (x (k₀ + m)) - f xBar)) := by
            rw [one_div_mul_eq_div, le_div_iff₀ hσ, mul_comm, le_div_iff₀ hψ_pos]; linarith
          have h2 := div_psi_le_desingularizingIntegral_sub hmono hpos hint
            (sub_nonneg.mpr (hf_ge (k₀ + m + 1) (by omega)))
            (sub_le_sub_right (hanti_step (k₀ + m) hkm_N₁) _) (by linarith) (sub_pos.mpr hkm_gt)
          exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        have hsum_succ : ∑ j ∈ Finset.range (m + 1), ‖x (k₀ + j + 1) - x (k₀ + j)‖ ≤
            (1 / σ) * (φ (f (x k₀) - f xBar) - φ (f (x (k₀ + (m + 1))) - f xBar)) := by
          rw [Finset.sum_range_succ, ← Nat.add_assoc]
          have hadd := add_le_add ih.2 hstep_phi
          rw [Nat.add_assoc] at hadd ⊢
          linarith
        have hφ_nn : 0 ≤ φ (f (x (k₀ + (m + 1))) - f xBar) :=
          desingularizingIntegral_nonneg hpos (by
            have hlt := hanti_tail k₀ (k₀ + (m + 1)) hk₀_N₁ (Nat.le_add_right k₀ _)
            have hk₀_eta : f (x k₀) - f xBar ≤ η :=
              (sub_le_iff_le_add'.mpr hk₀_lt_min.le).trans (min_le_left η δ)
            linarith)
        have htele_norm : ‖x (k₀ + (m + 1)) - x k₀‖ ≤
            ∑ j ∈ Finset.range (m + 1), ‖x (k₀ + j + 1) - x (k₀ + j)‖ := by
          have htele : x (k₀ + (m + 1)) - x k₀ =
              ∑ j ∈ Finset.range (m + 1), (x (k₀ + j + 1) - x (k₀ + j)) := by
            have hs := (Finset.sum_range_sub (fun j ↦ x (k₀ + j)) (m + 1)).symm
            simpa only [Nat.add_zero, Nat.add_assoc] using hs
          rw [htele]; exact norm_sum_le _ _
        have hk₀_dist : ‖x k₀ - xBar‖ < r / 2 := by
          simpa [Metric.mem_ball, dist_eq_norm] using hk₀_ball
        refine ⟨Metric.mem_ball.mpr ?_, hsum_succ⟩
        rw [dist_eq_norm]
        have hsub_phi : (1 / σ) * (φ (f (x k₀) - f xBar) - φ (f (x (k₀ + (m + 1))) - f xBar)) ≤
            (1 / σ) * φ (f (x k₀) - f xBar) :=
          mul_le_mul_of_nonneg_left (sub_le_self _ hφ_nn) (by positivity)
        calc ‖x (k₀ + (m + 1)) - xBar‖
            ≤ ‖x (k₀ + (m + 1)) - x k₀‖ + ‖x k₀ - xBar‖ := by
              simpa [sub_add_sub_cancel] using norm_add_le (x (k₀ + (m + 1)) - x k₀)
                (x k₀ - xBar)
          _ ≤ ∑ j ∈ Finset.range (m + 1), ‖x (k₀ + j + 1) - x (k₀ + j)‖ + ‖x k₀ - xBar‖ :=
              add_le_add htele_norm le_rfl
          _ ≤ (1 / σ) * (φ (f (x k₀) - f xBar) - φ (f (x (k₀ + (m + 1))) - f xBar)) +
              ‖x k₀ - xBar‖ := add_le_add hsum_succ le_rfl
          _ ≤ (1 / σ) * φ (f (x k₀) - f xBar) + ‖x k₀ - xBar‖ :=
              add_le_add hsub_phi le_rfl
          _ < r / 2 + r / 2 := add_lt_add hφ_k0_lt hk₀_dist
          _ = r := add_halves r
    have hsum_step : Summable (fun j : ℕ ↦ dist (x (k₀ + j)) (x (k₀ + j + 1))) := by
      refine summable_of_sum_range_le (c := (1 / σ) * φ (f (x k₀) - f xBar))
        (fun _ ↦ dist_nonneg) fun m ↦ ?_
      have hφ_nn : 0 ≤ φ (f (x (k₀ + m)) - f xBar) :=
        desingularizingIntegral_nonneg hpos (by
          have hlt := hanti_tail k₀ (k₀ + m) hk₀_N₁ (Nat.le_add_right k₀ m)
          have hk₀_eta : f (x k₀) - f xBar ≤ η :=
            (sub_le_iff_le_add'.mpr hk₀_lt_min.le).trans (min_le_left η δ)
          linarith)
      simp only [dist_comm (x (k₀ + _)), dist_eq_norm]
      exact (h_ind m).2.trans (mul_le_mul_of_nonneg_left (sub_le_self _ hφ_nn) (by positivity))
    have hcauchy_shift : CauchySeq (fun m : ℕ ↦ x (k₀ + m)) :=
      cauchySeq_of_summable_dist (by simpa [Nat.add_assoc] using hsum_step)
    obtain ⟨L, hL_lim⟩ := cauchySeq_tendsto_of_complete hcauchy_shift
    have hlim : Filter.Tendsto x Filter.atTop (𝓝 L) :=
      (tendsto_add_atTop_iff_nat k₀).mp (by simpa [Nat.add_comm] using hL_lim)
    have hLxBar : L = xBar := (eq_of_nhds_neBot (hacc.clusterPt.mono hlim)).symm
    rwa [← hLxBar]

end KLConvergence

/-! ### 6. Line-search descent verification, KL exponent rates, and rate transfer -/

section KLRates

/-- Sufficient-decrease line-search bounds and stepsizes bounded away from zero imply both `(H1)`
(with constant `β / α`) and `(H2)`. -/
theorem descent_conditions_of_linesearch {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x d : ℕ → EuclideanSpace ℝ (Fin n)} {τ : ℕ → ℝ} {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hτ_nn : ∀ k, 0 ≤ τ k)
    (hstep : ∀ k, x (k + 1) = x k + τ k • d k)
    (hdec : ∀ᶠ k in Filter.atTop, β * τ k * ‖d k‖ ^ 2 ≤ f (x k) - f (x (k + 1)))
    (hgrad : ∀ᶠ k in Filter.atTop, ‖∇ f (x k)‖ ≤ α * ‖d k‖)
    (hτ_low : ∃ τBar > 0, ∀ᶠ k in Filter.atTop, τBar ≤ τ k) :
    (∀ᶠ k in Filter.atTop,
      (β / α) * ‖∇ f (x k)‖ * ‖x (k + 1) - x k‖ ≤ f (x k) - f (x (k + 1))) ∧
    (∀ᶠ k in Filter.atTop, f (x (k + 1)) = f (x k) → x (k + 1) = x k) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [hdec, hgrad] with k hkdec hkgrad
    have hnorm : ‖x (k + 1) - x k‖ = τ k * ‖d k‖ := by
      rw [hstep k, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hτ_nn k)]
    rw [hnorm]
    calc (β / α) * ‖∇ f (x k)‖ * (τ k * ‖d k‖)
        ≤ (β / α) * (α * ‖d k‖) * (τ k * ‖d k‖) := by
          gcongr; exact mul_nonneg (hτ_nn k) (norm_nonneg _)
      _ = β * τ k * ‖d k‖ ^ 2 := by field_simp [hα.ne']
      _ ≤ f (x k) - f (x (k + 1)) := hkdec
  · obtain ⟨τBar, hτBar, hτ⟩ := hτ_low
    filter_upwards [hdec, hτ] with k hkdec hkτ hfeq
    have hle0 : β * τ k * ‖d k‖ ^ 2 ≤ 0 := by linarith
    have hdn_sq : ‖d k‖ ^ 2 = 0 := by
      nlinarith [mul_pos hβ (hτBar.trans_le hkτ), sq_nonneg ‖d k‖]
    have hd0 : d k = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hdn_sq)
    rw [hstep k, hd0, smul_zero, add_zero]

private lemma one_sub_mul_rpow_neg_mul_sub_le_rpow_sub {a b q : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hba : b ≤ a) (hq : q ∈ Set.Ioo 0 1) :
    (1 - q) * a ^ (-q) * (a - b) ≤ a ^ (1 - q) - b ^ (1 - q) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq.2
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · rw [sub_zero, Real.zero_rpow h1q.ne', sub_zero]
    have hprod : a ^ (-q) * a = a ^ (1 - q) := by
      nth_rw 2 [← Real.rpow_one a]
      rw [← Real.rpow_add ha]; ring_nf
    calc (1 - q) * a ^ (-q) * a = (1 - q) * (a ^ (-q) * a) := by ring
      _ = (1 - q) * a ^ (1 - q) := by rw [hprod]
      _ ≤ 1 * a ^ (1 - q) :=
          mul_le_mul_of_nonneg_right (by linarith [hq.1]) (Real.rpow_nonneg ha.le _)
      _ = a ^ (1 - q) := one_mul _
  · rcases eq_or_lt_of_le hba with rfl | hlt
    · simp
    · have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (1 - q)) (Set.Icc b a) := fun t ht ↦
        (Real.continuousAt_rpow_const t (1 - q)
          (Or.inl (hb_pos.trans_le ht.1).ne')).continuousWithinAt
      have hderiv : ∀ t ∈ Set.Ioo b a,
          HasDerivAt (fun s : ℝ ↦ s ^ (1 - q)) ((1 - q) * t ^ (-q)) t := fun t ht ↦ by
        have ht_pos : 0 < t := hb_pos.trans ht.1
        simpa [show (1 - q) - 1 = -q by ring] using
          Real.hasDerivAt_rpow_const (x := t) (p := 1 - q) (Or.inl ht_pos.ne')
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (1 - q))
        (fun t ↦ (1 - q) * t ^ (-q)) hlt hcont hderiv
      have hc_pos : 0 < c := hb_pos.trans hc_mem.1
      have hdiff_pos : 0 < a - b := sub_pos.mpr hlt
      have hmvt : a ^ (1 - q) - b ^ (1 - q) = (1 - q) * c ^ (-q) * (a - b) := by
        rw [eq_div_iff hdiff_pos.ne'] at hc_eq; linarith
      have hcpow : a ^ (-q) ≤ c ^ (-q) := by
        rw [Real.rpow_neg ha.le, Real.rpow_neg hc_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hc_pos q)
          (Real.rpow_le_rpow hc_pos.le hc_mem.2.le hq.1.le)
      rw [hmvt]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcpow h1q.le) hdiff_pos.le

/-- **Convergence rates under the Łojasiewicz exponent**: line-search descent conditions with
stepsizes bounded away from zero and a cluster point `xBar` at which `f` satisfies
`HasKLExponentAt f xBar M q` yield `x k → xBar`, R-linear convergence when `q ∈ (0, 1 / 2]`, and
polynomial convergence `O(k ^ (-((1 - q) / (2 * q - 1))))` when `q ∈ (1 / 2, 1)`. -/
theorem convergence_rate_of_kl_exponent {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x d : ℕ → EuclideanSpace ℝ (Fin n)} {τ : ℕ → ℝ}
    {xBar : EuclideanSpace ℝ (Fin n)} {α β M q : ℝ}
    (hf : ContDiff ℝ 1 f)
    (hτ_nn : ∀ k, 0 ≤ τ k)
    (hstep : ∀ k, x (k + 1) = x k + τ k • d k)
    (hne : ∀ᶠ k in Filter.atTop, x (k + 1) ≠ x k)
    (hα : 0 < α) (hβ : 0 < β)
    (hdec : ∀ᶠ k in Filter.atTop, β * τ k * ‖d k‖ ^ 2 ≤ f (x k) - f (x (k + 1)))
    (hgrad : ∀ᶠ k in Filter.atTop, ‖∇ f (x k)‖ ≤ α * ‖d k‖)
    (hτ_low : ∃ τBar > 0, ∀ᶠ k in Filter.atTop, τBar ≤ τ k)
    (hacc : MapClusterPt xBar Filter.atTop x)
    (hKL : HasKLExponentAt f xBar M q) :
    Filter.Tendsto x Filter.atTop (𝓝 xBar) ∧
      (q ∈ Set.Ioc 0 (1 / 2) → Optimization.ConvergesRLinearlyTo x xBar) ∧
      (q ∈ Set.Ioo (1 / 2) 1 →
        (fun k : ℕ ↦ ‖x k - xBar‖) =O[Filter.atTop]
          (fun k : ℕ ↦ (k : ℝ) ^ (-((1 - q) / (2 * q - 1))))) := by
  have hdesc_conds := descent_conditions_of_linesearch hα hβ hτ_nn hstep hdec hgrad hτ_low
  have hx : Filter.Tendsto x Filter.atTop (𝓝 xBar) :=
    tendsto_of_kl_descent hf (div_pos hβ hα) hdesc_conds.1 hdesc_conds.2 hacc hKL.hasKLPropertyAt
  refine ⟨hx, ?_⟩
  rcases hKL with ⟨hM, hq, η, hη, U, hU, hkl⟩
  obtain ⟨τBar, hτBar, hτ⟩ := hτ_low
  have hf_lim : Filter.Tendsto (fun k ↦ f (x k)) Filter.atTop (𝓝 (f xBar)) :=
    (hf.continuous.tendsto xBar).comp hx
  have hxU : ∀ᶠ k in Filter.atTop, x k ∈ U := hx.eventually hU
  have hf_lt : ∀ᶠ k in Filter.atTop, f (x k) < f xBar + η :=
    hf_lim.eventually (Iio_mem_nhds (lt_add_of_pos_right (f xBar) hη))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hne.and (hdec.and (hgrad.and (hτ.and
    (hdesc_conds.1.and (hdesc_conds.2.and (hxU.and hf_lt)))))))
  let E : ℕ → ℝ := fun k ↦ f (x k) - f xBar
  have hE_anti : ∀ k ≥ N, E (k + 1) ≤ E k := fun k hk ↦ by
    have hkdec := (hN k hk).2.1
    have h0 : 0 ≤ β * τ k * ‖d k‖ ^ 2 :=
      mul_nonneg (mul_nonneg hβ.le (hτ_nn k)) (sq_nonneg _)
    dsimp [E]; linarith
  have hE_lim : Filter.Tendsto E Filter.atTop (𝓝 0) := by
    simpa [E] using hf_lim.sub_const (f xBar)
  have hE_nn : ∀ k ≥ N, 0 ≤ E k := fun k hk ↦ by
    have hanti : ∀ m : ℕ, E (k + m) ≤ E k := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        calc E (k + (m + 1)) = E (k + m + 1) := by rw [Nat.add_assoc]
          _ ≤ E (k + m) := hE_anti (k + m) (hk.trans (Nat.le_add_right k m))
          _ ≤ E k := ih
    have hneg : ∀ᶠ m in Filter.atTop, E m ≤ E k := eventually_atTop.2 ⟨k, fun m hm ↦ by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm; exact hanti j⟩
    exact le_of_tendsto hE_lim hneg
  have hE_pos : ∀ k ≥ N, 0 < E k := fun k hk ↦ by
    have hkne := (hN k hk).1
    have hH2k := (hN k hk).2.2.2.2.2.1
    have hfne : f (x (k + 1)) ≠ f (x k) := fun h ↦ hkne (hH2k h)
    have hlt : E (k + 1) < E k :=
      lt_of_le_of_ne (hE_anti k hk) (fun h ↦ hfne (by dsimp [E] at h; linarith))
    exact lt_of_le_of_lt (hE_nn (k + 1) (hk.trans (Nat.le_succ k))) hlt
  have h1q : 0 < 1 - q := sub_pos.mpr hq.2
  let C₁ : ℝ := α / (β * M * (1 - q))
  let C₂ : ℝ := α / (M * τBar * (1 - q))
  have hC₁ : 0 < C₁ := by positivity
  have hC₂ : 0 < C₂ := by positivity
  have hdesc_rate : ∀ k ≥ N,
      ‖x (k + 1) - x k‖ ≤ C₁ * (1 * E k ^ (1 - q) - 1 * E (k + 1) ^ (1 - q)) := by
    intro k hk
    have hrec := hN k hk
    have hEk_pos : 0 < E k := hE_pos k hk
    have hkl_k : M * E k ^ q ≤ ‖∇ f (x k)‖ :=
      hkl (x k) hrec.2.2.2.2.2.2.1 (sub_pos.mp hEk_pos) hrec.2.2.2.2.2.2.2
    have hH1_k : (β / α) * (M * E k ^ q) * ‖x (k + 1) - x k‖ ≤ E k - E (k + 1) := by
      have hba : (0 : ℝ) ≤ β / α := by positivity
      have h1 : (β / α) * (M * E k ^ q) ≤ (β / α) * ‖∇ f (x k)‖ :=
        mul_le_mul_of_nonneg_left hkl_k hba
      have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg (x (k + 1) - x k))
      exact h2.trans (by simpa [E] using hrec.2.2.2.2.1)
    have hconc := one_sub_mul_rpow_neg_mul_sub_le_rpow_sub hEk_pos
      (hE_nn (k + 1) (hk.trans (Nat.le_succ k))) (hE_anti k hk) hq
    have hEk_inv : E k ^ (-q) * E k ^ q = 1 := by
      rw [← Real.rpow_add hEk_pos, neg_add_cancel, Real.rpow_zero]
    have hcoef : (α / (β * M)) * ((β / α) * M) = 1 := by
      field_simp [hα.ne', hβ.ne', hM.ne']
    calc ‖x (k + 1) - x k‖
        = ((α / (β * M)) * ((β / α) * M)) * (E k ^ (-q) * E k ^ q) *
            ‖x (k + 1) - x k‖ := by rw [hcoef, hEk_inv, one_mul, one_mul]
      _ = (α / (β * M)) * E k ^ (-q) * ((β / α) * (M * E k ^ q) * ‖x (k + 1) - x k‖) := by ring
      _ ≤ (α / (β * M)) * E k ^ (-q) * (E k - E (k + 1)) :=
          mul_le_mul_of_nonneg_left hH1_k
            (mul_nonneg (by positivity) (Real.rpow_nonneg hEk_pos.le _))
      _ = C₁ * ((1 - q) * E k ^ (-q) * (E k - E (k + 1))) := by
          dsimp [C₁]; field_simp [hα.ne', hβ.ne', hM.ne', h1q.ne']
      _ ≤ C₁ * (1 * E k ^ (1 - q) - 1 * E (k + 1) ^ (1 - q)) := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_left hconc hC₁.le
  have hkl_rate : ∀ k ≥ N,
      0 < E k → 1 ≤ 1 * (1 - q) * E k ^ (-q) * (C₂ * ‖x (k + 1) - x k‖) := by
    intro k hk hEk_pos
    have hrec := hN k hk
    have hkl_k : M * E k ^ q ≤ ‖∇ f (x k)‖ :=
      hkl (x k) hrec.2.2.2.2.2.2.1 (sub_pos.mp hEk_pos) hrec.2.2.2.2.2.2.2
    have hd_le : τBar * ‖d k‖ ≤ ‖x (k + 1) - x k‖ := by
      rw [hstep k, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hτ_nn k)]
      exact mul_le_mul_of_nonneg_right hrec.2.2.2.1 (norm_nonneg _)
    have hgrad_step : M * E k ^ q ≤ (α / τBar) * ‖x (k + 1) - x k‖ := by
      calc M * E k ^ q ≤ ‖∇ f (x k)‖ := hkl_k
        _ ≤ α * ‖d k‖ := hrec.2.2.1
        _ = (α / τBar) * (τBar * ‖d k‖) := by field_simp [hτBar.ne']
        _ ≤ (α / τBar) * ‖x (k + 1) - x k‖ := mul_le_mul_of_nonneg_left hd_le (by positivity)
    have hEk_inv : E k ^ (-q) * E k ^ q = 1 := by
      rw [← Real.rpow_add hEk_pos, neg_add_cancel, Real.rpow_zero]
    have hC₂_eq : C₂ = (α / (M * τBar)) / (1 - q) := by
      dsimp [C₂]; rw [div_div, mul_comm (M * τBar) (1 - q), ← mul_assoc]
    have hstep1 : M * E k ^ q ≤ (M * (α / (M * τBar))) * ‖x (k + 1) - x k‖ := by
      calc M * E k ^ q ≤ (α / τBar) * ‖x (k + 1) - x k‖ := hgrad_step
        _ = (M * (α / (M * τBar))) * ‖x (k + 1) - x k‖ := by
            field_simp [hM.ne', hτBar.ne']
    have hstep2 : E k ^ q ≤ (α / (M * τBar)) * ‖x (k + 1) - x k‖ := by
      have hmul : M * E k ^ q ≤ M * ((α / (M * τBar)) * ‖x (k + 1) - x k‖) := by
        simpa only [mul_assoc] using hstep1
      exact le_of_mul_le_mul_left hmul hM
    calc (1 : ℝ) = E k ^ (-q) * E k ^ q := hEk_inv.symm
      _ ≤ E k ^ (-q) * ((α / (M * τBar)) * ‖x (k + 1) - x k‖) :=
          mul_le_mul_of_nonneg_left hstep2 (Real.rpow_nonneg hEk_pos.le _)
      _ = 1 * (1 - q) * E k ^ (-q) * (C₂ * ‖x (k + 1) - x k‖) := by
          rw [hC₂_eq]; field_simp [h1q.ne']
  have htrich := Optimization.discrete_lojasiewicz_rate_trichotomy
    (x := x) (xBar := xBar) (E := E) (M := 1) (θ := q) (C₁ := C₁) (C₂ := C₂) (N := N)
    zero_lt_one ⟨hq.1.le, hq.2⟩ hC₁ hC₂ hx hE_nn hE_anti hE_lim
    (fun k hk h0 ↦ absurd h0 (hE_pos k hk).ne') hdesc_rate hkl_rate
  refine ⟨htrich.2.1, fun hq_gt ↦ ?_⟩
  obtain ⟨μ, hμ, k₀, hk₀⟩ := htrich.2.2 hq_gt
  rw [Asymptotics.isBigO_iff]
  refine ⟨μ, eventually_atTop.2 ⟨max k₀ 1, fun k hk ↦ ?_⟩⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hrpow_nn : 0 ≤ (k : ℝ) ^ (-((1 - q) / (2 * q - 1))) := Real.rpow_nonneg hk_pos.le _
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg hrpow_nn]
  exact hk₀ k ((le_max_left k₀ 1).trans hk)

/-- R-linear rate transfer from iterates `x k → xBar` to gradients `∇ f (x k) → 0` and values
`f (x k) → f xBar` at a stationary point `∇ f xBar = 0` with `L`-Lipschitz gradient on
`Metric.ball xBar r`. -/
theorem convergesRLinearlyTo_grad_and_val_of_lipschitz_gradient {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {xBar : EuclideanSpace ℝ (Fin n)} {L r : ℝ}
    (hL : 0 < L) (hr : 0 < r)
    (hdiff : ∀ z ∈ Metric.ball xBar r, DifferentiableAt ℝ f z)
    (hlip : ∀ u ∈ Metric.ball xBar r, ∀ v ∈ Metric.ball xBar r, ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖)
    (hstat : ∇ f xBar = 0)
    (hge : ∀ᶠ k in Filter.atTop, f xBar ≤ f (x k))
    (hx : Optimization.ConvergesRLinearlyTo x xBar) :
    Optimization.ConvergesRLinearlyTo (fun k ↦ ∇ f (x k)) 0 ∧
      Optimization.ConvergesRLinearlyTo (fun k ↦ f (x k)) (f xBar) := by
  rcases hx with ⟨μ, hμ, C, hC, k₀, hk₀⟩
  have hx_lim : Filter.Tendsto x Filter.atTop (𝓝 xBar) :=
    (Optimization.convergesRLinearlyTo_iff.mpr ⟨μ, hμ, C, hC, k₀, hk₀⟩).tendsto
  have hball : ∀ᶠ k in Filter.atTop, x k ∈ Metric.ball xBar r :=
    hx_lim (Metric.ball_mem_nhds xBar hr)
  refine ⟨?_, ?_⟩
  · refine Optimization.convergesRLinearlyTo_of_eventually_le hμ.1 hμ.2 (C := L * C) ?_
    filter_upwards [hball, eventually_ge_atTop k₀] with k hk_ball hk
    rw [dist_zero_right]
    have hdiff_g : ‖∇ f (x k)‖ ≤ L * ‖x k - xBar‖ := by
      simpa [hstat] using hlip (x k) hk_ball xBar (Metric.mem_ball_self hr)
    have hx_le := hk₀ k hk
    rw [dist_eq_norm] at hx_le
    calc ‖∇ f (x k)‖ ≤ L * ‖x k - xBar‖ := hdiff_g
      _ ≤ L * (C * μ ^ k) := mul_le_mul_of_nonneg_left hx_le hL.le
      _ = (L * C) * μ ^ k := by ring
  · refine Optimization.convergesRLinearlyTo_of_eventually_le (mul_pos hμ.1 hμ.1)
      (by nlinarith [hμ.1, hμ.2]) (C := (L / 2) * C ^ 2) ?_
    filter_upwards [hball, hge, eventually_ge_atTop k₀] with k hk_ball hkge hk
    have hseg : segment ℝ xBar (x k) ⊆ Metric.ball xBar r :=
      (convex_ball xBar r).segment_subset (Metric.mem_ball_self hr) hk_ball
    have hquad := sub_le_inner_gradient_add_half_mul_norm_sq (x := xBar) (y := x k) hL
      (fun z hz ↦ hdiff z (hseg hz)) (fun u hu v hv ↦ hlip u (hseg hu) v (hseg hv))
    rw [hstat, inner_zero_left, zero_add] at hquad
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hkge)]
    have hx_le := hk₀ k hk
    rw [dist_eq_norm] at hx_le
    calc f (x k) - f xBar ≤ (L / 2) * ‖x k - xBar‖ ^ 2 := hquad
      _ ≤ (L / 2) * (C * μ ^ k) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx_le 2) (by positivity)
      _ = (L / 2 * C ^ 2) * (μ * μ) ^ k := by
          rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, ← sq]; ring

/-- Polynomial `IsBigO` rate transfer from `‖x k - xBar‖ = O(k ^ (-p))` to `‖∇ f (x k)‖` and
`f (x k) - f xBar` at a stationary point `∇ f xBar = 0` with `L`-Lipschitz gradient on
`Metric.ball xBar r`. -/
theorem isBigO_grad_and_val_of_lipschitz_gradient {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {xBar : EuclideanSpace ℝ (Fin n)} {L r p : ℝ}
    (hL : 0 < L) (hr : 0 < r)
    (hdiff : ∀ z ∈ Metric.ball xBar r, DifferentiableAt ℝ f z)
    (hlip : ∀ u ∈ Metric.ball xBar r, ∀ v ∈ Metric.ball xBar r, ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖)
    (hstat : ∇ f xBar = 0)
    (hlim : Filter.Tendsto x Filter.atTop (𝓝 xBar))
    (hge : ∀ᶠ k in Filter.atTop, f xBar ≤ f (x k))
    (hO : (fun k : ℕ ↦ ‖x k - xBar‖) =O[Filter.atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-p))) :
    (fun k : ℕ ↦ ‖∇ f (x k)‖) =O[Filter.atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-p)) ∧
      (fun k : ℕ ↦ f (x k) - f xBar) =O[Filter.atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-(2 * p))) := by
  have hball : ∀ᶠ k in Filter.atTop, x k ∈ Metric.ball xBar r := hlim (Metric.ball_mem_nhds xBar hr)
  refine ⟨?_, ?_⟩
  · refine (Asymptotics.isBigO_iff.mpr ⟨L, ?_⟩).trans hO
    filter_upwards [hball] with k hk_ball
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (norm_nonneg _)]
    simpa [hstat] using hlip (x k) hk_ball xBar (Metric.mem_ball_self hr)
  · have h1 : (fun k : ℕ ↦ f (x k) - f xBar) =O[Filter.atTop] (fun k ↦ ‖x k - xBar‖ ^ 2) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨L / 2, ?_⟩
      filter_upwards [hball, hge] with k hk_ball hkge
      have hseg : segment ℝ xBar (x k) ⊆ Metric.ball xBar r :=
        (convex_ball xBar r).segment_subset (Metric.mem_ball_self hr) hk_ball
      have hquad := sub_le_inner_gradient_add_half_mul_norm_sq (x := xBar) (y := x k) hL
        (fun z hz ↦ hdiff z (hseg hz)) (fun u hu v hv ↦ hlip u (hseg hu) v (hseg hv))
      rw [hstat, inner_zero_left, zero_add] at hquad
      rw [Real.norm_of_nonneg (sub_nonneg.mpr hkge), Real.norm_of_nonneg (sq_nonneg _)]
      exact hquad
    have h2 :
        (fun k : ℕ ↦ ‖x k - xBar‖ ^ 2) =O[Filter.atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-(2 * p))) := by
      rw [Asymptotics.isBigO_iff] at hO ⊢
      rcases hO with ⟨c, hc⟩
      refine ⟨max c 0 ^ 2, ?_⟩
      filter_upwards [hc, eventually_ge_atTop 1] with k hk hk1
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk1
      have hrpow_nn : 0 ≤ (k : ℝ) ^ (-p) := Real.rpow_nonneg hk_pos.le _
      have hrpow2_nn : 0 ≤ (k : ℝ) ^ (-(2 * p)) := Real.rpow_nonneg hk_pos.le _
      rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg hrpow_nn] at hk
      rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg hrpow2_nn]
      have hk' : ‖x k - xBar‖ ≤ max c 0 * (k : ℝ) ^ (-p) :=
        hk.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hrpow_nn)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hk' 2
      have hpow_eq : ((k : ℝ) ^ (-p)) ^ 2 = (k : ℝ) ^ (-(2 * p)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]; congr 1; norm_num; ring
      simpa [mul_pow, hpow_eq] using hsq
    exact h1.trans h2

/-- Combined KL rate transfer for `x k`, `∇ f (x k)`, and `f (x k)` at a stationary limit point
`xBar` with `L`-Lipschitz gradient on `Metric.ball xBar r`. -/
theorem rates_of_lipschitz_gradient_at_stationary {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {xBar : EuclideanSpace ℝ (Fin n)} {L r q : ℝ}
    (hL : 0 < L) (hr : 0 < r)
    (hdiff : ∀ z ∈ Metric.ball xBar r, DifferentiableAt ℝ f z)
    (hlip : ∀ u ∈ Metric.ball xBar r, ∀ v ∈ Metric.ball xBar r, ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖)
    (hstat : ∇ f xBar = 0)
    (hlim : Filter.Tendsto x Filter.atTop (𝓝 xBar))
    (hge : ∀ᶠ k in Filter.atTop, f xBar ≤ f (x k))
    (hq_lin : q ∈ Set.Ioc 0 (1 / 2) → Optimization.ConvergesRLinearlyTo x xBar)
    (hq_poly : q ∈ Set.Ioo (1 / 2) 1 →
      (fun k : ℕ ↦ ‖x k - xBar‖) =O[Filter.atTop]
        (fun k : ℕ ↦ (k : ℝ) ^ (-((1 - q) / (2 * q - 1))))) :
    (q ∈ Set.Ioc 0 (1 / 2) →
      Optimization.ConvergesRLinearlyTo x xBar ∧
      Optimization.ConvergesRLinearlyTo (fun k ↦ ∇ f (x k)) 0 ∧
      Optimization.ConvergesRLinearlyTo (fun k ↦ f (x k)) (f xBar)) ∧
    (q ∈ Set.Ioo (1 / 2) 1 →
      (fun k : ℕ ↦ ‖x k - xBar‖) =O[Filter.atTop]
        (fun k : ℕ ↦ (k : ℝ) ^ (-((1 - q) / (2 * q - 1)))) ∧
      (fun k : ℕ ↦ ‖∇ f (x k)‖) =O[Filter.atTop]
        (fun k : ℕ ↦ (k : ℝ) ^ (-((1 - q) / (2 * q - 1)))) ∧
      (fun k : ℕ ↦ f (x k) - f xBar) =O[Filter.atTop]
        (fun k : ℕ ↦ (k : ℝ) ^ (-((2 - 2 * q) / (2 * q - 1))))) := by
  refine ⟨fun hq ↦ ?_, fun hq ↦ ?_⟩
  · have hx := hq_lin hq
    have htr :=
      convergesRLinearlyTo_grad_and_val_of_lipschitz_gradient hL hr hdiff hlip hstat hge hx
    exact ⟨hx, htr.1, htr.2⟩
  · have hO := hq_poly hq
    have htr := isBigO_grad_and_val_of_lipschitz_gradient hL hr hdiff hlip hstat hlim hge hO
    have hexp : -(2 * ((1 - q) / (2 * q - 1))) = -((2 - 2 * q) / (2 * q - 1)) := by ring
    exact ⟨hO, htr.1, by simpa only [hexp] using htr.2⟩

end KLRates

/-! ### 7. Canonical benchmark witnesses on `EuclideanSpace ℝ (Fin n)` -/

section BenchmarkWitnesses

private lemma hasGradientAt_halfNormSq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x x := by
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2)
      ((2 : ℕ) • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h2 := h1.const_mul (1 / 2 : ℝ)
  have hsmul : (1 / 2 : ℝ) • ((2 : ℕ) • innerSL ℝ x) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) x := by
    ext v
    simp only [smul_apply, two_smul, add_apply, innerSL_apply_apply,
      InnerProductSpace.toDual_apply_apply, smul_eq_mul]
    ring
  rw [hasGradientAt_iff_hasFDerivAt]
  exact hsmul ▸ h2

/-- Benchmark witness: `z ↦ (1 / 2) * ‖z‖ ^ 2` belongs to `IsC11With · 1` on
`EuclideanSpace ℝ (Fin n)`. -/
theorem halfNormSq_isC11With (n : ℕ) :
    IsC11With (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) 1 := by
  have hcd : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) :=
    contDiff_const.mul (contDiff_norm_sq ℝ)
  have hgrad : ∀ z : EuclideanSpace ℝ (Fin n),
      ∇ (fun w : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) z = z := fun z ↦
    (hasGradientAt_halfNormSq z).gradient
  refine ⟨hcd, zero_lt_one, fun x y ↦ ?_⟩
  rw [hgrad x, hgrad y, one_mul]

/-- Benchmark witness: `z ↦ (1 / 2) * ‖z‖ ^ 2` satisfies `HasKLExponentAt` at `0` with
constants `M = 1` and `q = 1 / 2`. -/
theorem halfNormSq_hasKLExponentAt (n : ℕ) :
    HasKLExponentAt (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) 0 1 (1 / 2) := by
  have hgrad : ∀ z : EuclideanSpace ℝ (Fin n),
      ∇ (fun w : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) z = z := fun z ↦
    (hasGradientAt_halfNormSq z).gradient
  refine ⟨zero_lt_one, ⟨by norm_num, by norm_num⟩, 1, zero_lt_one, Set.univ, Filter.univ_mem,
    fun x _ _ _ ↦ ?_⟩
  rw [hgrad x]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    sub_zero, one_mul, ← Real.sqrt_eq_rpow]
  refine Real.sqrt_le_iff.mpr ⟨norm_nonneg x, ?_⟩
  nlinarith [sq_nonneg ‖x‖]

private lemma hasGradientAt_quarticNorm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 / 4 : ℝ) * ‖z‖ ^ 4)
      (‖x‖ ^ 2 • x) x := by
  have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2)
      ((2 : ℕ) • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hpow : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ (‖z‖ ^ 2) ^ 2)
      (((2 : ℕ) • (‖x‖ ^ 2) ^ (2 - 1)) • ((2 : ℕ) • innerSL ℝ x)) x :=
    hsq.pow 2
  have hmul := hpow.const_mul (1 / 4 : ℝ)
  have heq_fn : (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 / 4 : ℝ) * (‖z‖ ^ 2) ^ 2) =
      (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 / 4 : ℝ) * ‖z‖ ^ 4) := by
    ext z; ring
  have heq_du : (1 / 4 : ℝ) •
      (((2 : ℕ) • (‖x‖ ^ 2) ^ (2 - 1)) • ((2 : ℕ) • innerSL ℝ x)) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (‖x‖ ^ 2 • x) := by
    ext v
    simp only [smul_apply, two_smul, add_apply, innerSL_apply_apply,
      InnerProductSpace.toDual_apply_apply, inner_smul_left, starRingEnd_apply, star_trivial,
      smul_eq_mul, Nat.add_one_sub_one, pow_one]
    ring
  rw [hasGradientAt_iff_hasFDerivAt]
  have hres : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 / 4 : ℝ) * ‖z‖ ^ 4)
      ((1 / 4 : ℝ) • (((2 : ℕ) • (‖x‖ ^ 2) ^ (2 - 1)) • ((2 : ℕ) • innerSL ℝ x))) x := by
    simpa only [heq_fn] using hmul
  rw [heq_du] at hres
  exact hres

/-- Separating witness: for `n ≥ 1`, `z ↦ (1 / 4) * ‖z‖ ^ 4` belongs to `IsC11` (locally
Lipschitz gradient) yet fails `IsC11With · L` for every `L : ℝ`. -/
theorem quarticNorm_isC11_not_isC11With {n : ℕ} (hn : 0 < n) :
    let f : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ (1 / 4 : ℝ) * ‖z‖ ^ 4
    IsC11 f ∧ ∀ L : ℝ, ¬ IsC11With f L := by
  dsimp only
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ (1 / 4 : ℝ) * ‖z‖ ^ 4
  have hf_eq : f = fun z ↦ (1 / 4 : ℝ) * (‖z‖ ^ 2) ^ 2 := by
    ext z; dsimp [f]; ring
  have hcd : ContDiff ℝ 1 f := by
    rw [hf_eq]
    exact contDiff_const.mul ((contDiff_norm_sq ℝ).pow 2)
  have hgrad : ∀ z : EuclideanSpace ℝ (Fin n),
      ∇ (fun w : EuclideanSpace ℝ (Fin n) ↦ (1 / 4 : ℝ) * ‖w‖ ^ 4) z = ‖z‖ ^ 2 • z :=
    fun z ↦ (hasGradientAt_quarticNorm z).gradient
  refine ⟨?_, ?_⟩
  · refine isC11_iff_bounded_lipschitz_gradient.mpr ⟨hcd, fun B hB ↦ ?_⟩
    obtain ⟨R, hR⟩ := hB.subset_closedBall 0
    let M : ℝ := max R 0
    refine ⟨3 * M ^ 2 + 1, by positivity, fun u hu v hv ↦ ?_⟩
    have huM : ‖u‖ ≤ M :=
      (dist_zero_right u ▸ Metric.mem_closedBall.mp (hR hu)).trans (le_max_left R 0)
    have hvM : ‖v‖ ≤ M :=
      (dist_zero_right v ▸ Metric.mem_closedBall.mp (hR hv)).trans (le_max_left R 0)
    have hsplit : ∇ f u - ∇ f v = ‖u‖ ^ 2 • (u - v) + (‖u‖ ^ 2 - ‖v‖ ^ 2) • v := by
      change ∇ (fun w : EuclideanSpace ℝ (Fin n) ↦ (1 / 4 : ℝ) * ‖w‖ ^ 4) u -
          ∇ (fun w : EuclideanSpace ℝ (Fin n) ↦ (1 / 4 : ℝ) * ‖w‖ ^ 4) v =
        ‖u‖ ^ 2 • (u - v) + (‖u‖ ^ 2 - ‖v‖ ^ 2) • v
      rw [hgrad u, hgrad v, smul_sub, sub_smul]; abel
    have hnorm_diff : |‖u‖ ^ 2 - ‖v‖ ^ 2| ≤ 2 * M * ‖u - v‖ := by
      rw [sq_sub_sq, abs_mul]
      have h1 : |‖u‖ + ‖v‖| ≤ 2 * M := by
        rw [abs_of_nonneg (add_nonneg (norm_nonneg u) (norm_nonneg v))]; linarith
      calc |‖u‖ + ‖v‖| * |‖u‖ - ‖v‖| ≤ (2 * M) * ‖u - v‖ :=
            mul_le_mul h1 (abs_norm_sub_norm_le u v) (abs_nonneg _) (by positivity)
        _ = 2 * M * ‖u - v‖ := by ring
    calc ‖∇ f u - ∇ f v‖
        ≤ ‖‖u‖ ^ 2 • (u - v)‖ + ‖(‖u‖ ^ 2 - ‖v‖ ^ 2) • v‖ := hsplit ▸ norm_add_le _ _
      _ = ‖u‖ ^ 2 * ‖u - v‖ + |‖u‖ ^ 2 - ‖v‖ ^ 2| * ‖v‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
      _ ≤ M ^ 2 * ‖u - v‖ + (2 * M * ‖u - v‖) * M := by gcongr
      _ = 3 * M ^ 2 * ‖u - v‖ := by ring
      _ ≤ (3 * M ^ 2 + 1) * ‖u - v‖ := by gcongr; linarith
  · intro L hL
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
    have he₀ : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e₀]
    obtain ⟨m, hm⟩ := exists_nat_gt (Real.sqrt (max L 0))
    let r : ℝ := (m : ℝ) + 1
    have hr_pos : 0 < r := by positivity
    have hlip := hL.2.2 (r • e₀) 0
    change ‖∇ (fun w : EuclideanSpace ℝ (Fin n) ↦ (1 / 4 : ℝ) * ‖w‖ ^ 4) (r • e₀) -
        ∇ (fun w : EuclideanSpace ℝ (Fin n) ↦ (1 / 4 : ℝ) * ‖w‖ ^ 4) 0‖ ≤
      L * ‖r • e₀ - 0‖ at hlip
    rw [hgrad (r • e₀), hgrad 0, norm_zero, zero_pow two_ne_zero, zero_smul, sub_zero, sub_zero,
      norm_smul, Real.norm_of_nonneg (sq_nonneg _)] at hlip
    have hnorm_re : ‖r • e₀‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hr_pos.le, he₀, mul_one]
    rw [hnorm_re] at hlip
    have hr_sq : L < r ^ 2 := by
      have hr_gt : Real.sqrt (max L 0) < r := hm.trans (by dsimp [r]; linarith)
      have hsq_lt : max L 0 < r ^ 2 := by
        calc max L 0 = (Real.sqrt (max L 0)) ^ 2 := (Real.sq_sqrt (le_max_right L 0)).symm
          _ < r ^ 2 := pow_lt_pow_left₀ hr_gt (Real.sqrt_nonneg _) two_ne_zero
      exact (le_max_left L 0).trans_lt hsq_lt
    have h1 : r ^ 3 ≤ L * r := by simpa [pow_succ, pow_two] using hlip
    have h2 : r ^ 2 ≤ L := by nlinarith
    linarith

end BenchmarkWitnesses

end Papers.arxiv_2311_16850
