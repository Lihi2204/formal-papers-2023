module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Kon Kam King, Andrea Pandolfi,
   Marco Piretto, Matteo Ruggiero, "Approximate filtering via discrete dual processes",
   arXiv:2310.00599, https://arxiv.org/abs/2310.00599, DOI:
   https://doi.org/10.1016/j.spa.2023.104268. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00599.WFSliceMoments

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Wright–Fisher Semigroup Duality, Finite-Slice Propagation, and Strong Ergodicity

Semigroup-level Wright–Fisher / Moran expectation duality via Jansen–Kurt generator interpolation,
verification of Assumption 3 (`IsDiscreteDualProcess`) on `wfTransitionDensity`, finite-slice
Dirichlet mixture propagation closure, and strong $L^1$ ergodic convergence to the Dirichlet prior
from Guillaume Kon Kam King, Andrea Pandolfi, Marco Piretto, and Matteo Ruggiero, *Approximate
filtering via discrete dual processes* (`arXiv:2310.00599`, Section 5), proved under standard Lean
axioms.

## Main declarations

* `kingmanMomentSum`: Kingman-averaged slice moment function
  $K(s, x, \mathbf{r}) = \sum_{m=0}^\infty d_m(s) M_m(x, \mathbf{r})$ for $s > 0$ (and
  $h(x, \mathbf{r})$ for $s \le 0$), solving $\partial_s K = \mathcal{B} K$ with right limit
  $h(x, \mathbf{r})$ at $s = 0^+$.
* `prop_wf_duality`, `wf_isDiscreteDualProcess`: semigroup-level WF–Moran expectation duality
  (Proposition 5.1) and Assumption 3 (`IsDiscreteDualProcess`) for `wfTransitionDensity α` and
  `moranTransitionProb α`.
* `wf_propOp_dirichletDensity`, `tendsto_l1_wf_propOp_dirichletDensity`,
  `tendsto_l1_moranMixture_dirichletDensity`: finite-slice Dirichlet mixture propagation closure
  and $L^1$ convergence to `wfDirichletDensity α` as $t \to \infty$.

## Source correspondence

- `23.11.25_proofs.tex` (`arXiv:2310.00599`, Section 5, L843–906):
  - Proposition `\ref{prop: WF duality}` (L843–888): `kingmanMomentSum`,
    `integrable_wfDualityFun_mul_wfTransitionDensity`,
    `integral_wfDualityFun_mul_wfTransitionDensity_eq`, `tendsto_kingmanMomentSum_zero_right`,
    `hasDerivAt_kingmanMomentSum`, `prop_wf_duality`, `wf_isDiscreteDualProcess`.
  - `\eqref{WF propagation}` (L893) and $t \to \infty$ ergodic convergence (L902–905):
    `wf_propOp_dirichletDensity`, `tendsto_l1_wf_propOp_dirichletDensity`,
    `tendsto_l1_moranMixture_dirichletDensity`.

## Formalization Notes

None in this module (the missing `x_i` factor in the proof sketch at L863 is proved in
`WFDuality.lean` and witnessed by counterexample in `Counterexamples.lean`).
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2310_00599

/-! ### Local slice-kernel helpers and Kingman-averaged slice moments -/

section WFSemigroupDuality

private lemma wfSliceKernel_nonneg' {K : ℕ} {α : Fin K → ℝ} (hα : ∀ i, 0 < α i) (m : ℕ)
    {x : EuclideanSpace ℝ (Fin K)} (hx : x ∈ wfSimplex K)
    (x' : EuclideanSpace ℝ (Fin K)) : 0 ≤ wfSliceKernel α m x x' := by
  obtain ⟨hx_nn, _⟩ := mem_wfSimplex_iff.mp hx
  rw [wfSliceKernel_apply]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hx_nn i) _))
    (wfDirichletDensity_nonneg (fun i ↦ add_pos_of_pos_of_nonneg (hα i) (Nat.cast_nonneg _)) x')

@[fun_prop]
private lemma measurable_wfSliceKernel' {K : ℕ} (α : Fin K → ℝ) (m : ℕ) :
    Measurable (Function.uncurry (wfSliceKernel α m)) := by
  rw [show Function.uncurry (wfSliceKernel α m) =
      fun p : EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) ↦
        ∑ k ∈ Finset.piAntidiag Finset.univ m,
          ((Nat.multinomial Finset.univ k : ℝ) * ∏ i, p.1 i ^ k i) *
            wfDirichletDensity (fun i ↦ α i + k i) p.2 from funext fun ⟨x, x'⟩ ↦ by
      simp [wfSliceKernel_apply]]
  refine Finset.measurable_sum _ fun k _ ↦ (measurable_const.mul
    (Finset.measurable_prod _ fun i _ ↦
      (((continuous_apply i).comp (PiLp.continuous_ofLp 2
        (fun _ : Fin K ↦ ℝ))).comp continuous_fst).measurable.pow_const _)).mul
    ((measurable_wfDirichletDensity (fun i ↦ α i + k i)).comp measurable_snd)

private lemma wfSliceKernel_zero' {K : ℕ} (α : Fin K → ℝ)
    (x x' : EuclideanSpace ℝ (Fin K)) : wfSliceKernel α 0 x x' = wfDirichletDensity α x' := by
  have h0 : Finset.piAntidiag (Finset.univ : Finset (Fin K)) 0 = {multiIndexOrigin K} := by
    ext k; simp only [Finset.mem_piAntidiag, Finset.mem_univ, implies_true, and_true,
      Finset.mem_singleton, Finset.sum_eq_zero_iff, multiIndexOrigin_def]
    exact ⟨fun h ↦ funext fun i ↦ h i trivial, fun h i _ ↦ by simp [h]⟩
  have hmult : Nat.multinomial Finset.univ (multiIndexOrigin K) = 1 := by
    have h0' : multiIndexOrigin K = 0 := by ext i; simp [multiIndexOrigin_apply]
    rw [h0']
    simpa using Nat.multinomial_spec Finset.univ (0 : MultiIndex K)
  rw [wfSliceKernel_apply, h0, Finset.sum_singleton, hmult, multiIndexOrigin_def]
  simp only [Nat.cast_one, one_mul, Pi.zero_apply, pow_zero, Finset.prod_const_one,
    Nat.cast_zero, add_zero]

private lemma tendsto_finset_sum_zero {ι α : Type*} (s : Finset ι) {l : Filter α}
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) l (nhds 0)) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa only [add_zero] using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_wfDualityFun_mul_wfSliceKernel' {K : ℕ} [NeZero K] {α : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) (m : ℕ) (x : EuclideanSpace ℝ (Fin K)) (r : MultiIndex K) :
    Integrable (fun x' ↦ wfDualityFun α x' r * wfSliceKernel α m x x') (wfBaseMeasure K) := by
  simp_rw [wfSliceKernel_apply, Finset.mul_sum]
  refine MeasureTheory.integrable_finsetSum _ fun k _ ↦ ?_
  have hfun : (fun x' ↦ wfDualityFun α x' r *
      (((Nat.multinomial Finset.univ k : ℝ) * ∏ i, x i ^ k i) *
        wfDirichletDensity (fun i ↦ α i + k i) x')) = fun x' ↦
      (((Nat.multinomial Finset.univ k : ℝ) * ∏ i, x i ^ k i) * wfSliceMomentCoeff α k r) *
        wfDirichletDensity (fun i ↦ α i + (k + r) i) x' := funext fun x' ↦ by
    rw [← wfDualityFun_mul_prior_eq hα k x', ← wfDualityFun_mul_prior_eq hα (k + r) x']
    calc wfDualityFun α x' r * (((Nat.multinomial Finset.univ k : ℝ) * ∏ i, x i ^ k i) *
          (wfDualityFun α x' k * wfDirichletDensity α x'))
        = ((Nat.multinomial Finset.univ k : ℝ) * ∏ i, x i ^ k i) *
            (wfDualityFun α x' k * wfDualityFun α x' r) * wfDirichletDensity α x' := by ring
      _ = _ := by rw [wfDualityFun_mul_wfDualityFun hα k r x']; ring
  rw [hfun]
  exact (integrable_wfDirichletDensity fun i ↦
    add_pos_of_pos_of_nonneg (hα i) (Nat.cast_nonneg _)).const_mul _

/-- Kingman-averaged slice moment function $K(s, x, \mathbf{r}) = \sum_{m=0}^\infty
d_m(s) M_m(x, \mathbf{r})$ for $s > 0$ (and $h(x, \mathbf{r})$ for $s \le 0$). -/
def kingmanMomentSum {K : ℕ} (α : Fin K → ℝ) (x : EuclideanSpace ℝ (Fin K))
    (r : MultiIndex K) (s : ℝ) : ℝ :=
  if 0 < s then ∑' m : ℕ, kingmanEntranceProb (∑ i, α i) s m * wfSliceMoment α m x r
  else wfDualityFun α x r

/-- Definitional equality for `kingmanMomentSum`. -/
lemma kingmanMomentSum_def {K : ℕ} (α : Fin K → ℝ) (x : EuclideanSpace ℝ (Fin K))
    (r : MultiIndex K) :
    kingmanMomentSum α x r = fun s ↦
      if 0 < s then ∑' m : ℕ, kingmanEntranceProb (∑ i, α i) s m * wfSliceMoment α m x r
      else wfDualityFun α x r := by rfl

/-- Pointwise evaluation of `kingmanMomentSum`. -/
@[simp, grind =] lemma kingmanMomentSum_apply {K : ℕ} (α : Fin K → ℝ)
    (x : EuclideanSpace ℝ (Fin K)) (r : MultiIndex K) (s : ℝ) :
    kingmanMomentSum α x r s =
      if 0 < s then ∑' m : ℕ, kingmanEntranceProb (∑ i, α i) s m * wfSliceMoment α m x r
      else wfDualityFun α x r := by rfl

/-- Integrability of `x' ↦ wfDualityFun α x' r * wfTransitionDensity α t x x'` with respect to
`wfBaseMeasure K`. -/
theorem integrable_wfDualityFun_mul_wfTransitionDensity {K : ℕ} [NeZero K] {α : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) {t : ℝ} (ht : 0 < t) {x : EuclideanSpace ℝ (Fin K)}
    (hx : x ∈ wfSimplex K) (r : MultiIndex K) :
    Integrable (fun x' ↦ wfDualityFun α x' r * wfTransitionDensity α t x x')
      (wfBaseMeasure K) := by
  let B : ℝ := (Real.Gamma ((∑ i, α i) + multiIndexTotal r) / Real.Gamma (∑ i, α i)) *
    ∏ i, (Real.Gamma (α i) / Real.Gamma (α i + r i))
  have hmeas : AEStronglyMeasurable
      (fun x' ↦ wfDualityFun α x' r * wfTransitionDensity α t x x') (wfBaseMeasure K) := by
    have hfun : (fun x' ↦ wfDualityFun α x' r * wfTransitionDensity α t x x') =
        fun x' ↦ wfDualityFun α x' r *
          ∑' m : ℕ, kingmanEntranceProb (∑ i, α i) t m * wfSliceKernel α m x x' :=
      funext fun x' ↦ by rw [wfTransitionDensity_of_mem α ht hx x']
    rw [hfun]
    exact ((measurable_wfDualityFun α r).mul (Measurable.tsum fun m ↦ measurable_const.mul
      ((measurable_wfSliceKernel' α m).comp
        (measurable_const.prodMk measurable_id)))).aestronglyMeasurable
  refine ((integrable_wfTransitionDensity hα ht hx).const_mul B).mono hmeas ?_
  filter_upwards [ae_mem_wfOpenSimplex_wfBaseMeasure K] with x' hx'
  have hx'_sim := wfOpenSimplex_subset_wfSimplex K hx'
  have hP_nn : 0 ≤ wfTransitionDensity α t x x' :=
    (wf_isReversibleSignalDensity hα).nonneg_trans t ht x x'
  have hnn : 0 ≤ wfDualityFun α x' r * wfTransitionDensity α t x x' :=
    mul_nonneg (wfDualityFun_nonneg hα hx'_sim r) hP_nn
  have hB_nn : 0 ≤ B := (wfDualityFun_nonneg hα hx r).trans (wfDualityFun_le hα hx r)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hB_nn hP_nn)]
  exact mul_le_mul_of_nonneg_right (wfDualityFun_le hα hx'_sim r) hP_nn

/-- Integral of `wfDualityFun α · r` against `wfTransitionDensity α t x ·` equals
`kingmanMomentSum α x r t`. -/
theorem integral_wfDualityFun_mul_wfTransitionDensity_eq {K : ℕ} [NeZero K] {α : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) {t : ℝ} (ht : 0 < t) {x : EuclideanSpace ℝ (Fin K)}
    (hx : x ∈ wfSimplex K) (r : MultiIndex K) :
    ∫ x', wfDualityFun α x' r * wfTransitionDensity α t x x' ∂wfBaseMeasure K =
      kingmanMomentSum α x r t := by
  set θ : ℝ := ∑ i, α i
  have hθ : 0 < θ := Finset.sum_pos (fun i _ ↦ hα i) ⟨wfLastIdx K, Finset.mem_univ _⟩
  let B : ℝ := (Real.Gamma (θ + multiIndexTotal r) / Real.Gamma θ) *
    ∏ i, (Real.Gamma (α i) / Real.Gamma (α i + r i))
  have hint_m : ∀ m : ℕ, Integrable (fun x' ↦
      wfDualityFun α x' r * (kingmanEntranceProb θ t m * wfSliceKernel α m x x'))
      (wfBaseMeasure K) := fun m ↦ by
    have hfun : (fun x' ↦ wfDualityFun α x' r *
        (kingmanEntranceProb θ t m * wfSliceKernel α m x x')) =
        fun x' ↦ kingmanEntranceProb θ t m * (wfDualityFun α x' r * wfSliceKernel α m x x') :=
      funext fun x' ↦ by ring
    rw [hfun]; exact (integrable_wfDualityFun_mul_wfSliceKernel' hα m x r).const_mul _
  have hnorm_m : ∀ m : ℕ, (∫ x', ‖wfDualityFun α x' r *
        (kingmanEntranceProb θ t m * wfSliceKernel α m x x')‖ ∂wfBaseMeasure K) =
      kingmanEntranceProb θ t m * wfSliceMoment α m x r := fun m ↦ by
    have hnn_ae : ∀ᵐ x' ∂wfBaseMeasure K, ‖wfDualityFun α x' r *
        (kingmanEntranceProb θ t m * wfSliceKernel α m x x')‖ =
        kingmanEntranceProb θ t m * (wfDualityFun α x' r * wfSliceKernel α m x x') := by
      filter_upwards [ae_mem_wfOpenSimplex_wfBaseMeasure K] with x' hx'
      rw [Real.norm_of_nonneg (mul_nonneg (wfDualityFun_nonneg hα
        (wfOpenSimplex_subset_wfSimplex K hx') r)
        (mul_nonneg (kingmanEntranceProb_nonneg θ t m) (wfSliceKernel_nonneg' hα m hx x')))]
      ring
    rw [integral_congr_ae hnn_ae, integral_const_mul,
      integral_wfDualityFun_mul_wfSliceKernel hα m x r]
  have hsum_norm : Summable fun m : ℕ ↦ ∫ x', ‖wfDualityFun α x' r *
      (kingmanEntranceProb θ t m * wfSliceKernel α m x x')‖ ∂wfBaseMeasure K := by
    simp_rw [hnorm_m]
    exact ((summable_kingmanEntranceProb hθ ht).mul_right B).of_nonneg_of_le
      (fun m ↦ mul_nonneg (kingmanEntranceProb_nonneg θ t m) (wfSliceMoment_bounds hα m hx r).1)
      fun m ↦ mul_le_mul_of_nonneg_left (wfSliceMoment_bounds hα m hx r).2
        (kingmanEntranceProb_nonneg θ t m)
  have hexpand : (fun x' ↦ wfDualityFun α x' r * wfTransitionDensity α t x x') =
      fun x' ↦ ∑' m : ℕ, wfDualityFun α x' r *
        (kingmanEntranceProb θ t m * wfSliceKernel α m x x') := funext fun x' ↦ by
    rw [wfTransitionDensity_of_mem α ht hx x',
      (summable_kingmanEntranceProb_mul_wfSliceKernel hα ht hx x').tsum_mul_left]
  rw [hexpand, ← MeasureTheory.integral_tsum_of_summable_integral_norm hint_m hsum_norm,
    kingmanMomentSum_apply, ite_eq_left_iff.mpr fun h ↦ absurd ht h]
  refine tsum_congr fun m ↦ ?_
  have hmul : (fun x' ↦ wfDualityFun α x' r *
      (kingmanEntranceProb θ t m * wfSliceKernel α m x x')) =
      fun x' ↦ kingmanEntranceProb θ t m * (wfDualityFun α x' r * wfSliceKernel α m x x') :=
    funext fun x' ↦ by ring
  rw [hmul, integral_const_mul, integral_wfDualityFun_mul_wfSliceKernel hα m x r]

/-- Continuity from the right at $s = 0$ of `kingmanMomentSum`:
$\lim_{s \to 0^+} K(s, x, \mathbf{r}) = h(x, \mathbf{r})$. -/
theorem tendsto_kingmanMomentSum_zero_right {K : ℕ} [NeZero K] {α : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) {x : EuclideanSpace ℝ (Fin K)} (hx : x ∈ wfSimplex K)
    (r : MultiIndex K) :
    Tendsto (kingmanMomentSum α x r) (nhdsWithin 0 (Ioi 0)) (nhds (wfDualityFun α x r)) := by
  set θ : ℝ := ∑ i, α i
  have hθ : 0 < θ := Finset.sum_pos (fun i _ ↦ hα i) ⟨wfLastIdx K, Finset.mem_univ _⟩
  let B : ℝ := (Real.Gamma (θ + multiIndexTotal r) / Real.Gamma θ) *
    ∏ i, (Real.Gamma (α i) / Real.Gamma (α i + r i))
  have hB_nn : 0 ≤ B := (wfSliceMoment_bounds hα 0 hx r).1.trans (wfSliceMoment_bounds hα 0 hx r).2
  have hh_le : wfDualityFun α x r ≤ B := wfDualityFun_le hα hx r
  have hh_nn : 0 ≤ wfDualityFun α x r := wfDualityFun_nonneg hα hx r
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (tendsto_wfSliceMoment hα hx r) (ε / 2) (half_pos hε)
  let S : Finset ℕ := Finset.range M
  have hhead_lim : Tendsto (fun s : ℝ ↦ ∑ m ∈ S, kingmanEntranceProb θ s m * (2 * B + 1))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
    tendsto_finset_sum_zero S _ fun m _ ↦ by
      simpa using (tendsto_kingmanEntranceProb_zero_right hθ m).mul_const (2 * B + 1)
  obtain ⟨δ, hδ, hδ_bound⟩ := Metric.tendsto_nhdsWithin_nhds.mp hhead_lim (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun s hs hdist ↦ ?_⟩
  have hs_pos : 0 < s := hs
  have hhead_lt : ∑ m ∈ S, kingmanEntranceProb θ s m * (2 * B + 1) < ε / 2 := by
    have h0 := hδ_bound hs hdist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun m _ ↦
      mul_nonneg (kingmanEntranceProb_nonneg θ s m) (by linarith))] at h0
    exact h0
  have hsum_d : Summable (fun m ↦ kingmanEntranceProb θ s m * wfSliceMoment α m x r) :=
    ((summable_kingmanEntranceProb hθ hs_pos).mul_right B).of_nonneg_of_le
      (fun m ↦ mul_nonneg (kingmanEntranceProb_nonneg θ s m) (wfSliceMoment_bounds hα m hx r).1)
      fun m ↦ mul_le_mul_of_nonneg_left (wfSliceMoment_bounds hα m hx r).2
        (kingmanEntranceProb_nonneg θ s m)
  have hsum_const : Summable (fun m ↦ kingmanEntranceProb θ s m * wfDualityFun α x r) :=
    (summable_kingmanEntranceProb hθ hs_pos).mul_right _
  have hconst_eq : wfDualityFun α x r =
      ∑' m : ℕ, kingmanEntranceProb θ s m * wfDualityFun α x r := by
    rw [tsum_mul_right, tsum_kingmanEntranceProb hθ hs_pos, one_mul]
  have hdiff_eq : kingmanMomentSum α x r s - wfDualityFun α x r =
      ∑' m : ℕ, kingmanEntranceProb θ s m * (wfSliceMoment α m x r - wfDualityFun α x r) := by
    calc kingmanMomentSum α x r s - wfDualityFun α x r
        = (∑' m, kingmanEntranceProb θ s m * wfSliceMoment α m x r) -
            ∑' m, kingmanEntranceProb θ s m * wfDualityFun α x r := by
          rw [kingmanMomentSum_apply, ite_eq_left_iff.mpr fun h ↦ absurd hs_pos h]
          conv_lhs => rw [hconst_eq]
      _ = ∑' m, (kingmanEntranceProb θ s m * wfSliceMoment α m x r -
            kingmanEntranceProb θ s m * wfDualityFun α x r) := (hsum_d.tsum_sub hsum_const).symm
      _ = ∑' m, kingmanEntranceProb θ s m * (wfSliceMoment α m x r - wfDualityFun α x r) :=
          tsum_congr fun m ↦ (mul_sub _ _ _).symm
  let U : ℕ → ℝ := fun m ↦
    if m ∈ S then kingmanEntranceProb θ s m * (2 * B + 1) else kingmanEntranceProb θ s m * (ε / 2)
  have hU_sum : Summable U := by
    refine ((summable_kingmanEntranceProb hθ hs_pos).mul_right
        (2 * B + 1 + ε / 2)).of_nonneg_of_le
      (fun m ↦ by
        dsimp [U]; split_ifs
        · exact mul_nonneg (kingmanEntranceProb_nonneg θ s m) (by linarith)
        · exact mul_nonneg (kingmanEntranceProb_nonneg θ s m) (by linarith)) fun m ↦ by
        dsimp [U]; split_ifs
        · exact mul_le_mul_of_nonneg_left (by linarith) (kingmanEntranceProb_nonneg θ s m)
        · exact mul_le_mul_of_nonneg_left (by linarith) (kingmanEntranceProb_nonneg θ s m)
  have hterm_le : ∀ m : ℕ,
      ‖kingmanEntranceProb θ s m * (wfSliceMoment α m x r - wfDualityFun α x r)‖ ≤ U m :=
    fun m ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (kingmanEntranceProb_nonneg θ s m)]
      dsimp [U]; split_ifs with hm
      · refine mul_le_mul_of_nonneg_left ?_ (kingmanEntranceProb_nonneg θ s m)
        have hb := wfSliceMoment_bounds hα m hx r
        rw [abs_le]; constructor <;> linarith
      · refine mul_le_mul_of_nonneg_left ?_ (kingmanEntranceProb_nonneg θ s m)
        have hnot : M ≤ m := by simpa [S, Finset.mem_range, not_lt] using hm
        exact (Real.dist_eq _ _ ▸ hM m hnot).le
  have hU_split : (∑' m : ℕ, U m) ≤
      (∑ m ∈ S, kingmanEntranceProb θ s m * (2 * B + 1)) +
        ∑' m : ℕ, kingmanEntranceProb θ s m * (ε / 2) := by
    have hs1 : Summable
        (fun m : ℕ ↦ if m ∈ S then kingmanEntranceProb θ s m * (2 * B + 1) else 0) :=
      summable_of_ne_finset_zero (s := S) fun m hm ↦ by simp [hm]
    have hs2 : Summable (fun m : ℕ ↦ kingmanEntranceProb θ s m * (ε / 2)) :=
      (summable_kingmanEntranceProb hθ hs_pos).mul_right (ε / 2)
    have hU_le : ∀ m : ℕ, U m ≤
        (if m ∈ S then kingmanEntranceProb θ s m * (2 * B + 1) else 0) +
          kingmanEntranceProb θ s m * (ε / 2) := fun m ↦ by
      dsimp [U]
      split_ifs <;> linarith [mul_nonneg (kingmanEntranceProb_nonneg θ s m) (half_pos hε).le]
    refine (hU_sum.tsum_le_tsum hU_le (hs1.add hs2)).trans_eq ?_
    rw [hs1.tsum_add hs2, tsum_eq_sum (s := S) fun m hm ↦ by simp [hm]]
    congr 1; exact Finset.sum_congr rfl fun m hm ↦ by simp [hm]
  have htail_eq : ∑' m : ℕ, kingmanEntranceProb θ s m * (ε / 2) = ε / 2 := by
    rw [tsum_mul_right, tsum_kingmanEntranceProb hθ hs_pos, one_mul]
  rw [Real.dist_eq, hdiff_eq, ← Real.norm_eq_abs]
  calc ‖∑' m, kingmanEntranceProb θ s m * (wfSliceMoment α m x r - wfDualityFun α x r)‖
      ≤ ∑' m, ‖kingmanEntranceProb θ s m * (wfSliceMoment α m x r - wfDualityFun α x r)‖ :=
        norm_tsum_le_tsum_norm (hU_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le)
    _ ≤ ∑' m, U m := (hU_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le).tsum_le_tsum
        hterm_le hU_sum
    _ ≤ (∑ m ∈ S, kingmanEntranceProb θ s m * (2 * B + 1)) + ε / 2 := htail_eq ▸ hU_split
    _ < ε := by linarith

private lemma tsum_kingmanDeriv_eq_moranGenerator {K : ℕ} [NeZero K] {α : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) {x : EuclideanSpace ℝ (Fin K)} (hx : x ∈ wfSimplex K)
    (r : MultiIndex K) {s₀ : ℝ} (hs₀ : 0 < s₀)
    (ha_sum : Summable fun m : ℕ ↦
      kingmanBlockDeathRate (∑ i, α i) m * kingmanEntranceProb (∑ i, α i) s₀ m *
        wfSliceMoment α m x r)
    (hb_sum : Summable fun m : ℕ ↦
      kingmanBlockDeathRate (∑ i, α i) (m + 1) * kingmanEntranceProb (∑ i, α i) s₀ (m + 1) *
        wfSliceMoment α m x r) :
    (∑' m : ℕ, (-kingmanBlockDeathRate (∑ i, α i) m * kingmanEntranceProb (∑ i, α i) s₀ m +
        kingmanBlockDeathRate (∑ i, α i) (m + 1) * kingmanEntranceProb (∑ i, α i) s₀ (m + 1)) *
          wfSliceMoment α m x r) =
      moranGenerator α (fun u ↦ kingmanMomentSum α x u s₀) r := by
  set θ : ℝ := ∑ i, α i
  have hθ : 0 < θ := Finset.sum_pos (fun i _ ↦ hα i) ⟨wfLastIdx K, Finset.mem_univ _⟩
  let a : ℕ → ℝ := fun m ↦
    kingmanBlockDeathRate θ m * kingmanEntranceProb θ s₀ m * wfSliceMoment α m x r
  let b : ℕ → ℝ := fun m ↦
    kingmanBlockDeathRate θ (m + 1) * kingmanEntranceProb θ s₀ (m + 1) * wfSliceMoment α m x r
  have ha_shift : (∑' m : ℕ, a m) = ∑' m : ℕ, a (m + 1) := by
    have ha0 : kingmanBlockDeathRate θ 0 * kingmanEntranceProb θ s₀ 0 *
        wfSliceMoment α 0 x r = 0 := by simp
    change (∑' m : ℕ, a m) = ∑' m : ℕ, a (m + 1)
    rw [ha_sum.tsum_eq_zero_add]
    dsimp only [a]; rw [ha0, zero_add]
  have ha_succ_sum : Summable (fun m ↦ a (m + 1)) := (summable_nat_add_iff 1).mpr ha_sum
  have hsplit : (∑' m : ℕ, (-kingmanBlockDeathRate θ m * kingmanEntranceProb θ s₀ m +
      kingmanBlockDeathRate θ (m + 1) * kingmanEntranceProb θ s₀ (m + 1)) *
        wfSliceMoment α m x r) = (∑' m, b m) - ∑' m, a m := by
    have hfun : (fun m ↦ (-kingmanBlockDeathRate θ m * kingmanEntranceProb θ s₀ m +
        kingmanBlockDeathRate θ (m + 1) * kingmanEntranceProb θ s₀ (m + 1)) *
          wfSliceMoment α m x r) = fun m ↦ b m - a m := funext fun m ↦ by dsimp [a, b]; ring
    rw [hfun, hb_sum.tsum_sub ha_sum]
  have hshift_eq : (∑' m, b m) - ∑' m, a m =
      ∑' m, kingmanEntranceProb θ s₀ (m + 1) *
        moranGenerator α (fun u ↦ wfSliceMoment α (m + 1) x u) r := by
    rw [ha_shift, ← hb_sum.tsum_sub ha_succ_sum]
    refine tsum_congr fun m ↦ ?_
    have hstep := kingmanDeathRate_mul_sub_wfSliceMoment hα (by omega : 1 ≤ m + 1) hx r
    change kingmanBlockDeathRate θ (m + 1) *
        (wfSliceMoment α m x r - wfSliceMoment α (m + 1) x r) =
      moranGenerator α (fun u ↦ wfSliceMoment α (m + 1) x u) r at hstep
    rw [← hstep]; dsimp only [a, b]; ring
  have hzero_gen : moranGenerator α (fun u ↦ wfSliceMoment α 0 x u) r = 0 := by
    rw [moranGenerator_apply]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_)
    simp [wfSliceMoment_zero hα hx]
  have hfull_sum : Summable (fun m : ℕ ↦
      kingmanEntranceProb θ s₀ m * moranGenerator α (fun u ↦ wfSliceMoment α m x u) r) := by
    rw [← summable_nat_add_iff 1]
    exact (hb_sum.sub ha_succ_sum).congr fun m ↦ by
      have hstep := kingmanDeathRate_mul_sub_wfSliceMoment hα (by omega : 1 ≤ m + 1) hx r
      change kingmanBlockDeathRate θ (m + 1) *
          (wfSliceMoment α m x r - wfSliceMoment α (m + 1) x r) =
        moranGenerator α (fun u ↦ wfSliceMoment α (m + 1) x u) r at hstep
      dsimp only [a, b]; rw [← hstep]; ring
  have hadd0 : (∑' m : ℕ, kingmanEntranceProb θ s₀ (m + 1) *
        moranGenerator α (fun u ↦ wfSliceMoment α (m + 1) x u) r) =
      ∑' m : ℕ, kingmanEntranceProb θ s₀ m *
        moranGenerator α (fun u ↦ wfSliceMoment α m x u) r := by
    rw [hfull_sum.tsum_eq_zero_add, hzero_gen, mul_zero, zero_add]
  have hsum_u : ∀ v : MultiIndex K,
      Summable (fun m : ℕ ↦ kingmanEntranceProb θ s₀ m * wfSliceMoment α m x v) := fun v ↦
    ((summable_kingmanEntranceProb hθ hs₀).mul_right _).of_nonneg_of_le
      (fun m ↦ mul_nonneg (kingmanEntranceProb_nonneg θ s₀ m) (wfSliceMoment_bounds hα m hx v).1)
      fun m ↦ mul_le_mul_of_nonneg_left (wfSliceMoment_bounds hα m hx v).2
        (kingmanEntranceProb_nonneg θ s₀ m)
  have hK_eq : ∀ u : MultiIndex K, kingmanMomentSum α x u s₀ =
      ∑' m : ℕ, kingmanEntranceProb θ s₀ m * wfSliceMoment α m x u := fun u ↦ by
    rw [kingmanMomentSum_apply, ite_eq_left_iff.mpr fun h ↦ absurd hs₀ h]
  rw [hsplit, hshift_eq, hadd0]
  simp_rw [hK_eq]
  rw [moranGenerator_apply]
  have hswap1 : ∀ i : Fin K, ∀ j ∈ Finset.univ.erase i,
      Summable (fun m : ℕ ↦ (r i : ℝ) * (α j + (r j : ℝ)) *
        (kingmanEntranceProb θ s₀ m * wfSliceMoment α m x (moranStep r i j) -
         kingmanEntranceProb θ s₀ m * wfSliceMoment α m x r)) := fun i j _ ↦
    ((hsum_u (moranStep r i j)).sub (hsum_u r)).mul_left _
  have hswap2 : ∀ i : Fin K, Summable (fun m : ℕ ↦ ∑ j ∈ Finset.univ.erase i,
      (r i : ℝ) * (α j + (r j : ℝ)) *
        (kingmanEntranceProb θ s₀ m * wfSliceMoment α m x (moranStep r i j) -
         kingmanEntranceProb θ s₀ m * wfSliceMoment α m x r)) := fun i ↦
    summable_sum (fun j hj ↦ hswap1 i j hj)
  have hcongr_m : (fun m : ℕ ↦ kingmanEntranceProb θ s₀ m *
        moranGenerator α (fun u ↦ wfSliceMoment α m x u) r) =
      fun m ↦ (1 / 2 : ℝ) * ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, (r i : ℝ) * (α j + (r j : ℝ)) *
        (kingmanEntranceProb θ s₀ m * wfSliceMoment α m x (moranStep r i j) -
         kingmanEntranceProb θ s₀ m * wfSliceMoment α m x r) := funext fun m ↦ by
    rw [moranGenerator_apply, ← mul_assoc, mul_comm (kingmanEntranceProb θ s₀ m) (1 / 2 : ℝ),
      mul_assoc]
    refine congrArg ((1 / 2 : ℝ) * ·) ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  rw [hcongr_m, tsum_mul_left]
  refine congrArg ((1 / 2 : ℝ) * ·) ?_
  rw [Summable.tsum_finsetSum fun i _ ↦ hswap2 i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Summable.tsum_finsetSum fun j hj ↦ hswap1 i j hj]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [tsum_mul_left, (hsum_u (moranStep r i j)).tsum_sub (hsum_u r)]

/-- Time derivative of `kingmanMomentSum`: for every $s_0 > 0$ and $x \in \Delta_K$,
$\frac{\mathrm{d}}{\mathrm{d}s} K(s, x, \mathbf{r})\big|_{s=s_0} =
(\mathcal{B} K(s_0, x, \cdot))(\mathbf{r})$. -/
theorem hasDerivAt_kingmanMomentSum {K : ℕ} [NeZero K] {α : Fin K → ℝ} (hα : ∀ i, 0 < α i)
    {x : EuclideanSpace ℝ (Fin K)} (hx : x ∈ wfSimplex K) (r : MultiIndex K)
    {s₀ : ℝ} (hs₀ : 0 < s₀) :
    HasDerivAt (kingmanMomentSum α x r)
      (moranGenerator α (fun u ↦ kingmanMomentSum α x u s₀) r) s₀ := by
  set θ : ℝ := ∑ i, α i
  have hθ : 0 < θ := Finset.sum_pos (fun i _ ↦ hα i) ⟨wfLastIdx K, Finset.mem_univ _⟩
  let B : ℝ := (Real.Gamma (θ + multiIndexTotal r) / Real.Gamma θ) *
    ∏ i, (Real.Gamma (α i) / Real.Gamma (α i + r i))
  have hB_nn : 0 ≤ B := (wfSliceMoment_bounds hα 0 hx r).1.trans (wfSliceMoment_bounds hα 0 hx r).2
  let g : ℕ → ℝ → ℝ := fun m s ↦ kingmanEntranceProb θ s m * wfSliceMoment α m x r
  let g' : ℕ → ℝ → ℝ := fun m s ↦
    (-kingmanBlockDeathRate θ m * kingmanEntranceProb θ s m +
      kingmanBlockDeathRate θ (m + 1) * kingmanEntranceProb θ s (m + 1)) * wfSliceMoment α m x r
  let C_tail : ℝ := 24 * (4 / s₀) ^ 4 * 2 * (θ + 2) * B * 2
  let u : ℕ → ℝ := fun m ↦
    if m < 3 then (kingmanBlockDeathRate θ m + kingmanBlockDeathRate θ (m + 1)) * B
    else C_tail / ((m - 1 : ℕ) : ℝ) ^ 2
  have hu_sum : Summable u := by
    rw [← summable_nat_add_iff 3]
    have hp2 : Summable (fun k : ℕ ↦ C_tail / ((k + 2 : ℕ) : ℝ) ^ 2) := by
      simpa [div_eq_mul_inv] using
        ((summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num))).mul_left
          C_tail
    exact hp2.congr fun k ↦ by
      have hk : ¬(k + 3 < 3) := by omega
      simp [u, hk]
  have htail_bound : ∀ (n : ℕ) (s : ℝ), 2 ≤ n → s₀ / 2 < s →
      kingmanBlockDeathRate θ n * kingmanEntranceProb θ s n * B ≤
        (C_tail / 2) / ((n - 1 : ℕ) : ℝ) ^ 2 := fun n s hn hs ↦ by
    have hn1 : 1 ≤ n - 1 := by omega
    have hprob_le : kingmanEntranceProb θ s n ≤ 1 - kingmanEntranceCDF θ s (n - 1) := by
      have hp : kingmanEntranceProb θ s n =
          kingmanEntranceCDF θ s n - kingmanEntranceCDF θ s (n - 1) := by
        rcases n with _ | n'; · omega
        simp [kingmanEntranceProb_apply, hθ, show 0 < s by linarith]
      have hcdf_le : kingmanEntranceCDF θ s n ≤ 1 := by
        rw [kingmanEntranceCDF_apply,
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨hθ, show 0 < s by linarith⟩ h]
        refine (ciInf_le ⟨0, Set.forall_mem_range.mpr fun k ↦ by
          have hk0 : 0 ≤ ProbabilityTheory.jumpSemigroup (kingmanTruncRate θ k) s
              (fun u : Fin (k + 1) ↦ if u.1 ≤ n then 1 else 0) ⟨k, Nat.lt_succ_self k⟩ :=
            ProbabilityTheory.jumpSemigroup_nonneg (hasNonnegOffDiag_kingmanTruncRate hθ.le k)
              (by linarith) (fun _ ↦ by split_ifs <;> norm_num) _
          simpa using hk0⟩ 0).trans ?_
        have h1 : ProbabilityTheory.jumpSemigroup (kingmanTruncRate θ 0) s
            (fun u : Fin 1 ↦ if u.1 ≤ n then (1 : ℝ) else 0) ⟨0, Nat.zero_lt_one⟩ ≤
            ProbabilityTheory.jumpSemigroup (kingmanTruncRate θ 0) s
              (fun _ : Fin 1 ↦ (1 : ℝ)) ⟨0, Nat.zero_lt_one⟩ :=
          ProbabilityTheory.jumpSemigroup_mono (hasNonnegOffDiag_kingmanTruncRate hθ.le 0)
            (by linarith : 0 ≤ s) (fun _ ↦ by split_ifs <;> norm_num) ⟨0, Nat.zero_lt_one⟩
        simp [ProbabilityTheory.jumpSemigroup_const]
      linarith
    have hcdf4 := one_sub_kingmanEntranceCDF_le_pow hθ (by linarith : 0 < s) hn1 4
    have h4_le : (24 : ℝ) * (2 / (s * ((n - 1 : ℕ) : ℝ))) ^ 4 ≤
        (24 : ℝ) * (4 / s₀) ^ 4 / ((n - 1 : ℕ) : ℝ) ^ 4 := by
      have hs_pos : 0 < s := by linarith
      have hm_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hn1
      have hfrac_base : 2 / s ≤ 4 / s₀ := (div_le_div_iff₀ hs_pos hs₀).mpr (by linarith)
      have hfrac : 2 / (s * ((n - 1 : ℕ) : ℝ)) ≤ (4 / s₀) / ((n - 1 : ℕ) : ℝ) := by
        calc 2 / (s * ((n - 1 : ℕ) : ℝ))
            = (2 / s) / ((n - 1 : ℕ) : ℝ) := by rw [div_div]
          _ ≤ (4 / s₀) / ((n - 1 : ℕ) : ℝ) := div_le_div_of_nonneg_right hfrac_base hm_pos.le
      have hpow4 : (2 / (s * ((n - 1 : ℕ) : ℝ))) ^ 4 ≤ ((4 / s₀) / ((n - 1 : ℕ) : ℝ)) ^ 4 :=
        pow_le_pow_left₀ (by positivity) hfrac 4
      calc (24 : ℝ) * (2 / (s * ((n - 1 : ℕ) : ℝ))) ^ 4
          ≤ (24 : ℝ) * ((4 / s₀) / ((n - 1 : ℕ) : ℝ)) ^ 4 := by gcongr
        _ = (24 : ℝ) * (4 / s₀) ^ 4 / ((n - 1 : ℕ) : ℝ) ^ 4 := by rw [div_pow]; ring
    have hrate_le : kingmanBlockDeathRate θ n ≤
        2 * (θ + 2) * ((n - 1 : ℕ) : ℝ) ^ 2 := by
      rw [kingmanBlockDeathRate_apply]
      have hn_le : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by
        have hnat : n ≤ 2 * (n - 1) := by omega
        exact_mod_cast hnat
      have hθn_le : θ + (n : ℝ) - 1 ≤ (θ + 2) * ((n - 1 : ℕ) : ℝ) := by
        have hm1 : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hn1
        have hm_eq : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        nlinarith [hθ]
      have hprod := mul_le_mul hn_le hθn_le
        (by linarith [hθ, show (1 : ℝ) ≤ (n : ℝ) from by exact_mod_cast (by omega : 1 ≤ n)])
        (by positivity)
      have hnonneg : 0 ≤ (n : ℝ) * (θ + (n : ℝ) - 1) :=
        mul_nonneg (Nat.cast_nonneg _)
          (by linarith [hθ, show (1 : ℝ) ≤ (n : ℝ) from by exact_mod_cast (by omega : 1 ≤ n)])
      linarith
    have hm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hn1
    have hp4_eq : ((n - 1 : ℕ) : ℝ) ^ 4 = ((n - 1 : ℕ) : ℝ) ^ 2 * ((n - 1 : ℕ) : ℝ) ^ 2 := by ring
    calc kingmanBlockDeathRate θ n * kingmanEntranceProb θ s n * B
        ≤ (2 * (θ + 2) * ((n - 1 : ℕ) : ℝ) ^ 2) *
            ((24 : ℝ) * (4 / s₀) ^ 4 / ((n - 1 : ℕ) : ℝ) ^ 4) * B :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hrate_le (hprob_le.trans (hcdf4.trans (by
              simpa [Nat.factorial] using h4_le)))
              (kingmanEntranceProb_nonneg θ s n) (by positivity)) hB_nn
      _ = (C_tail / 2) / ((n - 1 : ℕ) : ℝ) ^ 2 := by
          dsimp only [C_tail]; rw [hp4_eq]; field_simp [hm1_pos.ne']
  have hC_nn : 0 ≤ C_tail / 2 := by
    have h1 : 0 ≤ (24 : ℝ) * (4 / s₀) ^ 4 * 2 * (θ + 2) := by positivity
    dsimp only [C_tail]; positivity
  have hderiv_tsum : HasDerivAt (fun z ↦ ∑' m, g m z) (∑' m, g' m s₀) s₀ := by
    refine hasDerivAt_tsum_of_isPreconnected hu_sum isOpen_Ioi
      (convex_Ioi (s₀ / 2)).isPreconnected
      (fun m s hs ↦ (hasDerivAt_kingmanEntranceProb hθ m
        (by linarith [Set.mem_Ioi.mp hs])).mul_const _)
      (fun m s hs ↦ ?_) (show s₀ ∈ Ioi (s₀ / 2) by simp; linarith)
      (((summable_kingmanEntranceProb hθ hs₀).mul_right B).of_nonneg_of_le
        (fun m ↦ mul_nonneg (kingmanEntranceProb_nonneg θ s₀ m) (wfSliceMoment_bounds hα m hx r).1)
        fun m ↦ mul_le_mul_of_nonneg_left (wfSliceMoment_bounds hα m hx r).2
          (kingmanEntranceProb_nonneg θ s₀ m))
      (show s₀ ∈ Ioi (s₀ / 2) by simp; linarith)
    have hs_pos : 0 < s := by linarith [Set.mem_Ioi.mp hs]
    have hM := wfSliceMoment_bounds hα m hx r
    have htri : ‖g' m s‖ ≤ kingmanBlockDeathRate θ m * kingmanEntranceProb θ s m * B +
        kingmanBlockDeathRate θ (m + 1) * kingmanEntranceProb θ s (m + 1) * B := by
      dsimp only [g']
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hM.1]
      refine (mul_le_mul (abs_add_le _ _) hM.2 hM.1 (by positivity)).trans
        (le_of_eq ?_)
      rw [abs_mul (-kingmanBlockDeathRate θ m), abs_neg, abs_mul,
        abs_of_nonneg (kingmanBlockDeathRate_nonneg hθ.le m),
        abs_of_nonneg (kingmanEntranceProb_nonneg θ s m),
        abs_of_nonneg (kingmanBlockDeathRate_nonneg hθ.le (m + 1)),
        abs_of_nonneg (kingmanEntranceProb_nonneg θ s (m + 1))]; ring
    refine htri.trans ?_
    dsimp only [u]; split_ifs with hm
    · have hp1 : kingmanEntranceProb θ s m ≤ 1 :=
        ((summable_kingmanEntranceProb hθ hs_pos).le_tsum m
          fun k _ ↦ kingmanEntranceProb_nonneg θ s k).trans_eq (tsum_kingmanEntranceProb hθ hs_pos)
      have hp2 : kingmanEntranceProb θ s (m + 1) ≤ 1 :=
        ((summable_kingmanEntranceProb hθ hs_pos).le_tsum (m + 1)
          fun k _ ↦ kingmanEntranceProb_nonneg θ s k).trans_eq (tsum_kingmanEntranceProb hθ hs_pos)
      have h1 := mul_le_mul_of_nonneg_left hp1 (kingmanBlockDeathRate_nonneg hθ.le m)
      have h2 := mul_le_mul_of_nonneg_left hp2 (kingmanBlockDeathRate_nonneg hθ.le (m + 1))
      nlinarith
    · have hm3 : 3 ≤ m := not_lt.mp hm
      have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
      have h1 := htail_bound m s (by omega) (Set.mem_Ioi.mp hs)
      have h2 := htail_bound (m + 1) s (by omega) (Set.mem_Ioi.mp hs)
      have hm_le : ((m - 1 : ℕ) : ℝ) ^ 2 ≤ ((m + 1 - 1 : ℕ) : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _)
          (by exact_mod_cast (by omega : m - 1 ≤ m + 1 - 1)) 2
      have h2' : (C_tail / 2) / ((m + 1 - 1 : ℕ) : ℝ) ^ 2 ≤
          (C_tail / 2) / ((m - 1 : ℕ) : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left hC_nn (pow_pos hm1_pos 2) hm_le
      have hhalf : (C_tail / 2) / ((m - 1 : ℕ) : ℝ) ^ 2 +
          (C_tail / 2) / ((m - 1 : ℕ) : ℝ) ^ 2 = C_tail / ((m - 1 : ℕ) : ℝ) ^ 2 := by ring
      linarith [h1, h2, h2', hhalf]
  have hcongr : kingmanMomentSum α x r =ᶠ[nhds s₀] fun z ↦ ∑' m, g m z := by
    filter_upwards [Ioi_mem_nhds hs₀] with z hz
    rw [kingmanMomentSum_apply, ite_eq_left_iff.mpr fun h ↦ absurd (Set.mem_Ioi.mp hz) h]
  have hderiv_K := hderiv_tsum.congr_of_eventuallyEq hcongr
  have ha_sum : Summable fun m : ℕ ↦
      kingmanBlockDeathRate θ m * kingmanEntranceProb θ s₀ m * wfSliceMoment α m x r := by
    refine hu_sum.of_nonneg_of_le (fun m ↦ mul_nonneg (mul_nonneg
      (kingmanBlockDeathRate_nonneg hθ.le m) (kingmanEntranceProb_nonneg θ s₀ m))
      (wfSliceMoment_bounds hα m hx r).1) fun m ↦ ?_
    have hM := wfSliceMoment_bounds hα m hx r
    have hle := mul_le_mul_of_nonneg_left hM.2
      (mul_nonneg (kingmanBlockDeathRate_nonneg hθ.le m) (kingmanEntranceProb_nonneg θ s₀ m))
    dsimp [u]; split_ifs with hm
    · have hp1 : kingmanEntranceProb θ s₀ m ≤ 1 :=
        ((summable_kingmanEntranceProb hθ hs₀).le_tsum m
          fun k _ ↦ kingmanEntranceProb_nonneg θ s₀ k).trans_eq (tsum_kingmanEntranceProb hθ hs₀)
      have hrate := mul_le_mul_of_nonneg_left hp1 (kingmanBlockDeathRate_nonneg hθ.le m)
      nlinarith [kingmanBlockDeathRate_nonneg hθ.le (m + 1), hB_nn]
    · have h1 := htail_bound m s₀ (by omega) (by linarith)
      have hhalf_nn : 0 ≤ (C_tail / 2) / ((m - 1 : ℕ) : ℝ) ^ 2 := by positivity
      have hhalf : (C_tail / 2) / ((m - 1 : ℕ) : ℝ) ^ 2 +
          (C_tail / 2) / ((m - 1 : ℕ) : ℝ) ^ 2 = C_tail / ((m - 1 : ℕ) : ℝ) ^ 2 := by ring
      linarith [h1, hle, hhalf_nn, hhalf]
  have hb_sum : Summable fun m : ℕ ↦
      kingmanBlockDeathRate θ (m + 1) * kingmanEntranceProb θ s₀ (m + 1) *
        wfSliceMoment α m x r := by
    refine hu_sum.of_nonneg_of_le (fun m ↦ mul_nonneg (mul_nonneg
      (kingmanBlockDeathRate_nonneg hθ.le (m + 1)) (kingmanEntranceProb_nonneg θ s₀ (m + 1)))
      (wfSliceMoment_bounds hα m hx r).1) fun m ↦ ?_
    have hM := wfSliceMoment_bounds hα m hx r
    have hle := mul_le_mul_of_nonneg_left hM.2 (mul_nonneg
      (kingmanBlockDeathRate_nonneg hθ.le (m + 1)) (kingmanEntranceProb_nonneg θ s₀ (m + 1)))
    dsimp [u]; split_ifs with hm
    · have hp2 : kingmanEntranceProb θ s₀ (m + 1) ≤ 1 :=
        ((summable_kingmanEntranceProb hθ hs₀).le_tsum (m + 1)
          fun k _ ↦ kingmanEntranceProb_nonneg θ s₀ k).trans_eq (tsum_kingmanEntranceProb hθ hs₀)
      have hrate := mul_le_mul_of_nonneg_left hp2 (kingmanBlockDeathRate_nonneg hθ.le (m + 1))
      nlinarith [kingmanBlockDeathRate_nonneg hθ.le m, hB_nn]
    · have hm3 : 3 ≤ m := not_lt.mp hm
      have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
      have h2 := htail_bound (m + 1) s₀ (by omega) (by linarith)
      have hm_le : ((m - 1 : ℕ) : ℝ) ^ 2 ≤ ((m + 1 - 1 : ℕ) : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _)
          (by exact_mod_cast (by omega : m - 1 ≤ m + 1 - 1)) 2
      have h2' : (C_tail / 2) / ((m + 1 - 1 : ℕ) : ℝ) ^ 2 ≤
          (C_tail / 2) / ((m - 1 : ℕ) : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left hC_nn (pow_pos hm1_pos 2) hm_le
      have hhalf_nn : 0 ≤ (C_tail / 2) / ((m - 1 : ℕ) : ℝ) ^ 2 := by positivity
      have hhalf : (C_tail / 2) / ((m - 1 : ℕ) : ℝ) ^ 2 +
          (C_tail / 2) / ((m - 1 : ℕ) : ℝ) ^ 2 = C_tail / ((m - 1 : ℕ) : ℝ) ^ 2 := by ring
      linarith [h2, h2', hle, hhalf_nn, hhalf]
  exact (tsum_kingmanDeriv_eq_moranGenerator hα hx r hs₀ ha_sum hb_sum) ▸ hderiv_K

/-- **Wright–Fisher–Moran Semigroup Expectation Duality**: for positive mutation parameters
$\alpha$, $t > 0$, $x \in \Delta_K$, and $\mathbf{r} \in \mathcal{M}$,
$\int h(x', \mathbf{r}) p_t(x, x')\,\mathrm{d}\mu(x') =
\sum_{\mathbf{n} \in \mathcal{M}} p_{\mathbf{r}, \mathbf{n}}(t) h(x, \mathbf{n})$. -/
theorem prop_wf_duality {K : ℕ} [NeZero K] {α : Fin K → ℝ} (hα : ∀ i, 0 < α i) {t : ℝ}
    (ht : 0 < t) {x : EuclideanSpace ℝ (Fin K)} (hx : x ∈ wfSimplex K) (r : MultiIndex K) :
    ∫ x', wfDualityFun α x' r * wfTransitionDensity α t x x' ∂wfBaseMeasure K =
      ∑' n, moranTransitionProb α t r n * wfDualityFun α x n := by
  let S : Finset (MultiIndex K) := Finset.piAntidiag Finset.univ (multiIndexTotal r)
  let Φ : ℝ → ℝ → ℝ := fun s u ↦ ∑ n ∈ S, moranTransitionProb α u r n * kingmanMomentSum α x n s
  have hΦ_eq : ∀ s u : ℝ, Φ s u = ∑' n, moranTransitionProb α u r n * kingmanMomentSum α x n s :=
    fun s u ↦ (tsum_eq_sum (s := S) fun n hn ↦ by
      have hne : multiIndexTotal r ≠ multiIndexTotal n := fun heq ↦ hn (Finset.mem_piAntidiag.mpr
        ⟨by simpa [multiIndexTotal_apply] using heq.symm, fun _ _ ↦ Finset.mem_univ _⟩)
      rw [moranTransitionProb_eq_zero_of_total_ne α u hne, zero_mul]).symm
  have hK_cont : ∀ n : MultiIndex K, ContinuousOn (fun s ↦ kingmanMomentSum α x n s) (Icc 0 t) :=
    fun n s hs ↦ by
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
        intro ε hε
        obtain ⟨δ, hδ, hδ_bd⟩ := Metric.tendsto_nhdsWithin_nhds.mp
          (tendsto_kingmanMomentSum_zero_right hα hx n) ε hε
        refine ⟨δ, hδ, fun y hy hy_dist ↦ ?_⟩
        have h0val : kingmanMomentSum α x n 0 = wfDualityFun α x n := by
          simp [kingmanMomentSum_apply]
        rw [h0val]
        rcases eq_or_lt_of_le hy.1 with rfl | hy_pos
        · simpa [h0val] using hε
        · exact hδ_bd hy_pos hy_dist
      · exact (hasDerivAt_kingmanMomentSum hα hx n hs_pos).continuousAt.continuousWithinAt
  have hp_cont : ∀ n : MultiIndex K, Continuous (fun u ↦ moranTransitionProb α u r n) := fun n ↦ by
    have hfun : (fun u ↦ moranTransitionProb α u r n) =
        fun u ↦ ∑' k, moranTransitionProb α u r k * (if k = n then (1 : ℝ) else 0) :=
      funext fun u ↦ by simp
    rw [hfun]; exact continuous_moranSemigroup α r _
  have hcont : ContinuousOn (fun s ↦ Φ s (t - s)) (Icc 0 t) :=
    continuousOn_finsetSum S fun n _ ↦
      ((hp_cont n).comp (continuous_const.sub continuous_id)).continuousOn.mul (hK_cont n)
  let d : ℝ → ℝ → ℝ := fun s u ↦
    ∑' n, moranTransitionProb α u r n * moranGenerator α (fun v ↦ kingmanMomentSum α x v s) n
  have hdiff : ∀ s ∈ Ioo 0 t, ∀ u ∈ Ioo 0 t,
      HasFDerivAt (Function.uncurry Φ)
        (d s u • ContinuousLinearMap.fst ℝ ℝ ℝ + d s u • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (s, u) := fun s hs u _ ↦ by
    have hs_pos : 0 < s := hs.1
    let dp : MultiIndex K → ℝ := fun n ↦
      ∑' k, moranTransitionProb α u r k *
        moranGenerator α (fun v ↦ if v = n then (1 : ℝ) else 0) k
    have hdp : ∀ n : MultiIndex K,
        HasDerivAt (fun u' ↦ moranTransitionProb α u' r n) (dp n) u := fun n ↦ by
      have hfun : (fun u' ↦ moranTransitionProb α u' r n) =
          fun u' ↦ ∑' k, moranTransitionProb α u' r k * (if k = n then (1 : ℝ) else 0) :=
        funext fun u' ↦ by simp
      rw [hfun]; exact hasDerivAt_moranSemigroup_backward α r _ u
    have hterm_fderiv : ∀ n ∈ S,
        HasFDerivAt (fun p : ℝ × ℝ ↦ moranTransitionProb α p.2 r n * kingmanMomentSum α x n p.1)
          ((moranTransitionProb α u r n * moranGenerator α (fun v ↦ kingmanMomentSum α x v s) n) •
              ContinuousLinearMap.fst ℝ ℝ ℝ +
            (dp n * kingmanMomentSum α x n s) • ContinuousLinearMap.snd ℝ ℝ ℝ) (s, u) :=
      fun n _ ↦ by
        have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ moranTransitionProb α p.2 r n)
            (dp n • ContinuousLinearMap.snd ℝ ℝ ℝ) (s, u) := by
          change HasFDerivAt
            ((fun u' ↦ moranTransitionProb α u' r n) ∘ ContinuousLinearMap.snd ℝ ℝ ℝ)
            (dp n • ContinuousLinearMap.snd ℝ ℝ ℝ) (s, u)
          exact (hdp n).comp_hasFDerivAt (s, u)
            (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
        have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ kingmanMomentSum α x n p.1)
            (moranGenerator α (fun v ↦ kingmanMomentSum α x v s) n •
              ContinuousLinearMap.fst ℝ ℝ ℝ) (s, u) := by
          change HasFDerivAt
            ((fun s' ↦ kingmanMomentSum α x n s') ∘ ContinuousLinearMap.fst ℝ ℝ ℝ)
            (moranGenerator α (fun v ↦ kingmanMomentSum α x v s) n •
              ContinuousLinearMap.fst ℝ ℝ ℝ) (s, u)
          exact (hasDerivAt_kingmanMomentSum hα hx n hs_pos).comp_hasFDerivAt (s, u)
            (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
        refine (h1.mul h2).congr_fderiv ?_
        exact ContinuousLinearMap.ext fun p ↦ by
          simp only [add_apply, smul_apply, smul_eq_mul]
          ring
    have hsum_fderiv := HasFDerivAt.fun_sum hterm_fderiv
    let B : ℝ := ∑ n ∈ S, dp n * kingmanMomentSum α x n s
    have hsum_eq : (∑ n ∈ S,
        ((moranTransitionProb α u r n * moranGenerator α (fun v ↦ kingmanMomentSum α x v s) n) •
            ContinuousLinearMap.fst ℝ ℝ ℝ +
          (dp n * kingmanMomentSum α x n s) • ContinuousLinearMap.snd ℝ ℝ ℝ)) =
        d s u • ContinuousLinearMap.fst ℝ ℝ ℝ + B • ContinuousLinearMap.snd ℝ ℝ ℝ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.sum_smul]
      congr 1
      dsimp only [d]
      rw [tsum_eq_sum (s := S) fun n hn ↦ by
        have hne : multiIndexTotal r ≠ multiIndexTotal n := fun heq ↦ hn (Finset.mem_piAntidiag.mpr
          ⟨by simpa [multiIndexTotal_apply] using heq.symm, fun _ _ ↦ Finset.mem_univ _⟩)
        rw [moranTransitionProb_eq_zero_of_total_ne α u hne, zero_mul]]
    rw [hsum_eq] at hsum_fderiv
    have hsum_fderiv' : HasFDerivAt (Function.uncurry Φ)
        (d s u • ContinuousLinearMap.fst ℝ ℝ ℝ + B • ContinuousLinearMap.snd ℝ ℝ ℝ) (s, u) :=
      hsum_fderiv
    have hB_eq : B = d s u := by
      have hcurve : HasDerivAt (fun u' : ℝ ↦ (s, u')) ((0 : ℝ), (1 : ℝ)) u :=
        (hasDerivAt_const u s).prodMk (hasDerivAt_id u)
      have hcomp := hsum_fderiv'.comp_hasDerivAt u hcurve
      have hcomp_val : (Function.uncurry Φ ∘ fun u' ↦ (s, u')) =
          fun u' ↦ ∑' n, moranTransitionProb α u' r n * kingmanMomentSum α x n s :=
        funext fun u' ↦ hΦ_eq s u'
      have hB_deriv : HasDerivAt (fun u' ↦ ∑' n, moranTransitionProb α u' r n *
          kingmanMomentSum α x n s) B u := by
        rw [← hcomp_val]
        exact hcomp.congr_deriv (by simp)
      have hd_deriv : HasDerivAt (fun u' ↦ ∑' n, moranTransitionProb α u' r n *
          kingmanMomentSum α x n s) (d s u) u :=
        hasDerivAt_moranSemigroup_backward α r (fun n ↦ kingmanMomentSum α x n s) u
      exact hB_deriv.unique hd_deriv
    rw [hB_eq] at hsum_fderiv'
    exact hsum_fderiv'
  have hJK := jansenKurt_semigroup_duality_of_continuousOn ht.le hcont hdiff fun _ _ ↦ rfl
  have hΦt0 : Φ t 0 =
      ∫ x', wfDualityFun α x' r * wfTransitionDensity α t x x' ∂wfBaseMeasure K := by
    rw [hΦ_eq t 0]
    have h0 : ∀ n : MultiIndex K, moranTransitionProb α 0 r n = if n = r then 1 else 0 :=
      fun n ↦ by
        rw [moranTransitionProb_apply]
        by_cases hnr : n = r
        · subst hnr; simp
        · simp only [hnr, ↓reduceIte]
          split_ifs
          · simp [Ne.symm hnr]
          · rfl
    rw [tsum_eq_single r (fun n hn ↦ by simp only [h0 n, hn, ↓reduceIte, zero_mul]), h0 r]
    simp only [↓reduceIte, one_mul]
    exact (integral_wfDualityFun_mul_wfTransitionDensity_eq hα ht hx r).symm
  have hΦ0t : Φ 0 t = ∑' n, moranTransitionProb α t r n * wfDualityFun α x n := by
    rw [hΦ_eq 0 t]; refine tsum_congr fun n ↦ ?_; simp
  exact hΦt0.symm.trans (hJK.trans hΦ0t)

/-- **Wright–Fisher–Moran discrete-dual property**: `moranTransitionProb α` and `wfDualityFun α`
satisfy `IsDiscreteDualProcess` with respect to `wfTransitionDensity α` on `wfSimplex K`. -/
theorem wf_isDiscreteDualProcess {K : ℕ} [NeZero K] {α : Fin K → ℝ} (hα : ∀ i, 0 < α i) :
    IsDiscreteDualProcess (wfBaseMeasure K) (wfSimplex K) (wfTransitionDensity α)
      (fun x n (_ : Unit) ↦ wfDualityFun α x n) (fun _ u ↦ u)
      (fun t _ m n ↦ moranTransitionProb α t m n) where
  nonneg_pDual _ ht _ m n := moranTransitionProb_nonneg hα ht m n
  summable_pDual t _ _ m := summable_moranTransitionProb α t m
  tsum_pDual t _ _ m := tsum_moranTransitionProb_eq_one α t m
  integrable_h_mul_trans _ ht _ hx m _ := integrable_wfDualityFun_mul_wfTransitionDensity hα ht hx m
  summable_pDual_mul_h t _ x _ m _ := summable_moranTransitionProb_mul α t m (wfDualityFun α x)
  duality_identity _ ht _ hx m _ := prop_wf_duality hα ht hx m

end WFSemigroupDuality

/-! ### Finite-slice Dirichlet propagation and strong $L^1$ ergodic convergence -/

section WFPropagationAndErgodicity

/-- **Finite-Slice Dirichlet Mixture Propagation**: for positive mutation rates $\alpha$,
$t > 0$, and $\mathbf{m} \in \mathcal{M}$, forward propagation of $\pi_{\alpha + \mathbf{m}}$
under `wfTransitionDensity α` is an exact finite mixture over the conserved population-size slice
$|\mathbf{n}| = |\mathbf{m}|$ weighted by Moran transition probabilities. -/
theorem wf_propOp_dirichletDensity {K : ℕ} [NeZero K] {α : Fin K → ℝ} (hα : ∀ i, 0 < α i)
    {t : ℝ} (ht : 0 < t) (m : MultiIndex K) (x' : EuclideanSpace ℝ (Fin K)) :
    propOp (wfBaseMeasure K) (wfTransitionDensity α) t
        (wfDirichletDensity (fun i ↦ α i + m i)) x' =
      ∑ n ∈ Finset.piAntidiag Finset.univ (multiIndexTotal m),
        moranTransitionProb α t m n * wfDirichletDensity (fun i ↦ α i + n i) x' := by
  have hfun : (fun x ↦ dualityFamilyDensity (fun x n (_ : Unit) ↦ wfDualityFun α x n)
      (wfDirichletDensity α) x m ()) = wfDirichletDensity (fun i ↦ α i + m i) := by
    ext x; rw [dualityFamilyDensity_apply, wfDualityFun_mul_prior_eq hα m x]
  rw [← hfun, propOp_dualityFamilyDensity (wf_isReversibleSignalDensity hα)
    (wf_isDiscreteDualProcess hα) ht m () x']
  rw [tsum_eq_sum (s := Finset.piAntidiag Finset.univ (multiIndexTotal m)) fun n hn ↦ by
    have hne : multiIndexTotal m ≠ multiIndexTotal n := fun heq ↦ hn (Finset.mem_piAntidiag.mpr
      ⟨by simpa [multiIndexTotal_apply] using heq.symm, fun _ _ ↦ Finset.mem_univ _⟩)
    rw [moranTransitionProb_eq_zero_of_total_ne α t hne, zero_mul]]
  exact Finset.sum_congr rfl fun n _ ↦ by
    rw [dualityFamilyDensity_apply, wfDualityFun_mul_prior_eq hα n x']

/-- **Strong $L^1$ Ergodic Convergence of Wright–Fisher Forward Propagation**: for positive
$\alpha$ and any $\mathbf{m} \in \mathcal{M}$,
$\int |\psi_t(\pi_{\alpha + \mathbf{m}})(x') - \pi_\alpha(x')|\,\mathrm{d}\mu(x') \to 0$ as
$t \to \infty$. -/
theorem tendsto_l1_wf_propOp_dirichletDensity {K : ℕ} [NeZero K] {α : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) (m : MultiIndex K) :
    Tendsto (fun t ↦ ∫ x', |propOp (wfBaseMeasure K) (wfTransitionDensity α) t
        (wfDirichletDensity (fun i ↦ α i + m i)) x' - wfDirichletDensity α x'|
      ∂wfBaseMeasure K) atTop (nhds 0) := by
  set θ : ℝ := ∑ i, α i
  have hθ : 0 < θ := Finset.sum_pos (fun i _ ↦ hα i) ⟨wfLastIdx K, Finset.mem_univ _⟩
  have hbound_lim : Tendsto (fun t ↦ 2 * (1 - kingmanEntranceProb θ t 0)) atTop (nhds 0) := by
    have h := (tendsto_const_nhds (x := (2 : ℝ))).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_kingmanEntranceProb_zero_atTop hθ))
    simpa only [sub_self, mul_zero] using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_lim
    (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) ?_
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t (ht : 0 < t)
  let q := propOp (wfBaseMeasure K) (wfTransitionDensity α) t
    (wfDirichletDensity (fun i ↦ α i + m i))
  let d0 : ℝ := kingmanEntranceProb θ t 0
  have hd0_nn : 0 ≤ d0 := kingmanEntranceProb_nonneg θ t 0
  have hd0_le : d0 ≤ 1 := ((summable_kingmanEntranceProb hθ ht).le_tsum 0
    (fun k _ ↦ kingmanEntranceProb_nonneg θ t k)).trans_eq (tsum_kingmanEntranceProb hθ ht)
  have hαm : ∀ i, 0 < α i + (m i : ℝ) :=
    fun i ↦ add_pos_of_pos_of_nonneg (hα i) (Nat.cast_nonneg _)
  have hq_eq : ∀ x', q x' = ∑ n ∈ Finset.piAntidiag Finset.univ (multiIndexTotal m),
      moranTransitionProb α t m n * wfDirichletDensity (fun i ↦ α i + n i) x' :=
    wf_propOp_dirichletDensity hα ht m
  have hq_int : Integrable q (wfBaseMeasure K) := by
    simp_rw [show q = fun x' ↦ ∑ n ∈ Finset.piAntidiag Finset.univ (multiIndexTotal m),
      moranTransitionProb α t m n * wfDirichletDensity (fun i ↦ α i + n i) x' from funext hq_eq]
    exact MeasureTheory.integrable_finsetSum _ fun n _ ↦
      (integrable_wfDirichletDensity fun i ↦
        add_pos_of_pos_of_nonneg (hα i) (Nat.cast_nonneg _)).const_mul _
  have hq_mass : ∫ x', q x' ∂wfBaseMeasure K = 1 := by
    simp_rw [hq_eq]
    rw [MeasureTheory.integral_finsetSum _ fun n _ ↦ (integrable_wfDirichletDensity fun i ↦
      add_pos_of_pos_of_nonneg (hα i) (Nat.cast_nonneg _)).const_mul _]
    have hsum1 : (∑ n ∈ Finset.piAntidiag Finset.univ (multiIndexTotal m),
        ∫ x', moranTransitionProb α t m n * wfDirichletDensity (fun i ↦ α i + n i) x'
          ∂wfBaseMeasure K) =
        ∑ n ∈ Finset.piAntidiag Finset.univ (multiIndexTotal m), moranTransitionProb α t m n :=
      Finset.sum_congr rfl fun n _ ↦ by
        rw [integral_const_mul, integral_wfDirichletDensity
          (fun i ↦ add_pos_of_pos_of_nonneg (hα i) (Nat.cast_nonneg _)), mul_one]
    have htot1 : (∑ n ∈ Finset.piAntidiag Finset.univ (multiIndexTotal m),
          moranTransitionProb α t m n) = ∑' n, moranTransitionProb α t m n :=
      (tsum_eq_sum (s := Finset.piAntidiag Finset.univ (multiIndexTotal m)) fun n hn ↦ by
        have hne : multiIndexTotal m ≠ multiIndexTotal n := fun heq ↦ hn (Finset.mem_piAntidiag.mpr
          ⟨by simpa [multiIndexTotal_apply] using heq.symm, fun _ _ ↦ Finset.mem_univ _⟩)
        exact moranTransitionProb_eq_zero_of_total_ne α t hne).symm
    rw [hsum1, htot1]
    exact tsum_moranTransitionProb_eq_one α t m
  have hq_ge : ∀ x', d0 * wfDirichletDensity α x' ≤ q x' := fun x' ↦ by
    by_cases hx' : x' ∈ wfSimplex K
    · have hlow_int : Integrable (fun x ↦
          wfDirichletDensity (fun i ↦ α i + m i) x * (d0 * wfDirichletDensity α x'))
          (wfBaseMeasure K) := (integrable_wfDirichletDensity hαm).mul_const _
      have hupp_int : Integrable (fun x ↦
          wfDirichletDensity (fun i ↦ α i + m i) x * wfTransitionDensity α t x x')
          (wfBaseMeasure K) := by
        have hfun : (fun x ↦ wfDirichletDensity (fun i ↦ α i + m i) x *
              wfTransitionDensity α t x x') =
            fun x ↦ wfDirichletDensity α x' *
              (wfDualityFun α x m * wfTransitionDensity α t x' x) := funext fun x ↦ by
          rw [← wfDualityFun_mul_prior_eq hα m x]
          calc (wfDualityFun α x m * wfDirichletDensity α x) * wfTransitionDensity α t x x'
              = wfDualityFun α x m * (wfDirichletDensity α x * wfTransitionDensity α t x x') := by
                  ring
            _ = wfDualityFun α x m *
                  (wfDirichletDensity α x' * wfTransitionDensity α t x' x) := by
                  rw [(wf_isReversibleSignalDensity hα).reversible_everywhere ht x x']
            _ = _ := by ring
        rw [hfun]
        exact (integrable_wfDualityFun_mul_wfTransitionDensity hα ht hx' m).const_mul _
      have hle_pt : ∀ x,
          wfDirichletDensity (fun i ↦ α i + m i) x * (d0 * wfDirichletDensity α x') ≤
            wfDirichletDensity (fun i ↦ α i + m i) x * wfTransitionDensity α t x x' := fun x ↦ by
        by_cases hx : x ∈ wfSimplex K
        · refine mul_le_mul_of_nonneg_left ?_ (wfDirichletDensity_nonneg hαm x)
          rw [wfTransitionDensity_of_mem α ht hx x', ← wfSliceKernel_zero' α x x']
          exact (summable_kingmanEntranceProb_mul_wfSliceKernel hα ht hx x').le_tsum 0
            fun k _ ↦ mul_nonneg (kingmanEntranceProb_nonneg θ t k)
              (wfSliceKernel_nonneg' hα k hx x')
        · rw [wfDirichletDensity_eq_zero_of_notMem _ hx, zero_mul, zero_mul]
      have hint_low : (∫ x,
          wfDirichletDensity (fun i ↦ α i + m i) x * (d0 * wfDirichletDensity α x')
            ∂wfBaseMeasure K) = d0 * wfDirichletDensity α x' := by
        rw [integral_mul_const, integral_wfDirichletDensity hαm, one_mul]
      rw [← hint_low]
      exact (integral_mono hlow_int hupp_int hle_pt).trans_eq (propOp_apply _ _ _ _ _).symm
    · have h0 : wfDirichletDensity α x' = 0 := wfDirichletDensity_eq_zero_of_notMem α hx'
      have hq0 : q x' = 0 := by
        rw [hq_eq x']
        exact Finset.sum_eq_zero fun n _ ↦ by
          rw [wfDirichletDensity_eq_zero_of_notMem _ hx', mul_zero]
      rw [h0, mul_zero, hq0]
  have hint_diff : Integrable (fun x' ↦ |q x' - wfDirichletDensity α x'|) (wfBaseMeasure K) :=
    (hq_int.sub (integrable_wfDirichletDensity hα)).norm
  have hrem_int : Integrable (fun x' ↦
      (q x' - d0 * wfDirichletDensity α x') + (1 - d0) * wfDirichletDensity α x')
      (wfBaseMeasure K) :=
    (hq_int.sub ((integrable_wfDirichletDensity hα).const_mul d0)).add
      ((integrable_wfDirichletDensity hα).const_mul (1 - d0))
  have hpoint : ∀ x', |q x' - wfDirichletDensity α x'| ≤
      (q x' - d0 * wfDirichletDensity α x') + (1 - d0) * wfDirichletDensity α x' := fun x' ↦ by
    have h1 : 0 ≤ q x' - d0 * wfDirichletDensity α x' := sub_nonneg.mpr (hq_ge x')
    have h2 : 0 ≤ (1 - d0) * wfDirichletDensity α x' :=
      mul_nonneg (sub_nonneg.mpr hd0_le) (wfDirichletDensity_nonneg hα x')
    have hsub : q x' - wfDirichletDensity α x' =
        (q x' - d0 * wfDirichletDensity α x') - (1 - d0) * wfDirichletDensity α x' := by ring
    rw [hsub, abs_le]; constructor <;> linarith
  calc ∫ x', |q x' - wfDirichletDensity α x'| ∂wfBaseMeasure K
      ≤ ∫ x', ((q x' - d0 * wfDirichletDensity α x') + (1 - d0) * wfDirichletDensity α x')
          ∂wfBaseMeasure K := integral_mono hint_diff hrem_int hpoint
    _ = (∫ x', q x' ∂wfBaseMeasure K - d0 * ∫ x', wfDirichletDensity α x' ∂wfBaseMeasure K) +
          (1 - d0) * ∫ x', wfDirichletDensity α x' ∂wfBaseMeasure K := by
        rw [integral_add
            (f := fun x' ↦ q x' - d0 * wfDirichletDensity α x')
            (g := fun x' ↦ (1 - d0) * wfDirichletDensity α x')
            (hq_int.sub ((integrable_wfDirichletDensity hα).const_mul d0))
            ((integrable_wfDirichletDensity hα).const_mul (1 - d0)),
          integral_sub (f := q) (g := fun x' ↦ d0 * wfDirichletDensity α x')
            hq_int ((integrable_wfDirichletDensity hα).const_mul d0),
          integral_const_mul, integral_const_mul]
    _ = 2 * (1 - d0) := by
        rw [hq_mass, integral_wfDirichletDensity hα]; ring

/-- **Strong $L^1$ Ergodic Convergence of the Moran Mixture Propagation**: for positive
$\alpha$ and any $\mathbf{m} \in \mathcal{M}$, the finite-slice Moran mixture
$\sum_{|\mathbf{n}| = |\mathbf{m}|} p_{\mathbf{m}, \mathbf{n}}(t) \pi_{\alpha + \mathbf{n}}$
converges in $L^1(\mu)$ to the Dirichlet prior $\pi_\alpha$ as $t \to \infty$. -/
theorem tendsto_l1_moranMixture_dirichletDensity {K : ℕ} [NeZero K] {α : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) (m : MultiIndex K) :
    Tendsto (fun t ↦ ∫ x',
        |(∑ n ∈ Finset.piAntidiag Finset.univ (multiIndexTotal m),
            moranTransitionProb α t m n * wfDirichletDensity (fun i ↦ α i + n i) x') -
          wfDirichletDensity α x'| ∂wfBaseMeasure K)
      atTop (nhds 0) := by
  refine (tendsto_l1_wf_propOp_dirichletDensity hα m).congr' ?_
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t (ht : 0 < t)
  refine integral_congr_ae (Eventually.of_forall fun x' ↦ ?_)
  dsimp only
  rw [wf_propOp_dirichletDensity hα ht m x']

end WFPropagationAndErgodicity

end Papers.arxiv_2310_00599

end
