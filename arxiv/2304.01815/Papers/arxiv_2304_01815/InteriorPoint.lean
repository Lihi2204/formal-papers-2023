module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitchell Black, Dimitra Panagou,
   "Consolidated Control Barrier Functions: Synthesis and Online Verification via Adaptation
   under Input Constraints", arXiv:2304.01815, https://arxiv.org/abs/2304.01815. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Strong
public import Papers.arxiv_2304_01815.Defs

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Order.IntermediateValue

/-!
# Predictor-Corrector Interior Point Optimization (`arXiv:2304.01815`, Section 2.1)

Formalization of Section 2.1 of Mitchell Black and Dimitra Panagou, *"Consolidated Control
Barrier Functions: Synthesis and Online Verification via Adaptation under Input Constraints"*
(`arXiv:2304.01815`), proved under standard Lean axioms: coercivity invertibility, coercive
gradient-flow exponential decay, strong-convexity PL/error bounds, repaired Lemma 1, and the
Erratum 1 nonconvex-domain counterexample.

## Main declarations

* `Papers.arxiv_2304_01815.IsMatrixLowerBound.{isUnit_det, mul_inv_cancel, matMulVec_inv_cancel}`
* `Papers.arxiv_2304_01815.norm_le_exp_mul_of_hasDerivWithinAt_neg_matMulVec`
* `Papers.arxiv_2304_01815.sub_le_norm_grad_sq_div_of_strongConvexOn`
* `Papers.arxiv_2304_01815.norm_sub_le_div_of_strongConvexOn_isMinOn`
* `Papers.arxiv_2304_01815.strictFeasible_of_predictorCorrector`
* `Papers.arxiv_2304_01815.feasible_optimization_solution`
* `Papers.arxiv_2304_01815.counterexample_lemma1_nonconvex`
-/

public section

open Filter Matrix PaperLib.Optimization.FirstOrder Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2304_01815

/-! ## 1. Coercivity Implies Invertibility -/

section Coercivity

/-- A uniformly coercive matrix `M ⪰ a I` with `a > 0` has unit determinant. -/
theorem IsMatrixLowerBound.isUnit_det {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ} {a : ℝ}
    (ha : 0 < a) (hM : IsMatrixLowerBound M a) : IsUnit M.det := by
  rw [isUnit_iff_ne_zero]; intro hdet
  obtain ⟨x, hx0, hMx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let v : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 x
  have hv_ne : v ≠ 0 := fun hv ↦ hx0 <| funext fun i ↦ by
    simpa [v] using congrArg (fun u : EuclideanSpace ℝ (Fin p) ↦ u.ofLp i) hv
  have hMv : matMulVec M v = 0 := by
    ext i; rw [matMulVec_apply]; simpa [v, Matrix.mulVec, dotProduct] using congrFun hMx i
  have hle := (isMatrixLowerBound_iff.mp hM) v
  rw [hMv, inner_zero_right] at hle
  linarith [mul_pos ha (sq_pos_of_pos (norm_pos_iff.mpr hv_ne))]

/-- Right inverse identity `M * M⁻¹ = 1` for a coercive matrix `M ⪰ a I` with `a > 0`. -/
theorem IsMatrixLowerBound.mul_inv_cancel {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ} {a : ℝ}
    (ha : 0 < a) (hM : IsMatrixLowerBound M a) : M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv M (hM.isUnit_det ha)

/-- Matrix-vector right inverse identity `M (M⁻¹ v) = v` for a coercive matrix `M ⪰ a I`. -/
theorem IsMatrixLowerBound.matMulVec_inv_cancel {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ} {a : ℝ}
    (ha : 0 < a) (hM : IsMatrixLowerBound M a) (v : EuclideanSpace ℝ (Fin p)) :
    matMulVec M (matMulVec M⁻¹ v) = v := by
  rw [← matMulVec_mul, hM.mul_inv_cancel ha, matMulVec_one]

end Coercivity

/-! ## 2. Exponential Decay for Coercive Gradient Flows -/

section GradientFlowDecay

/-- Exponential norm decay for the linear gradient ODE `ġ = -P g` when `P ⪰ b I`. -/
theorem norm_le_exp_mul_of_hasDerivWithinAt_neg_matMulVec {p : ℕ}
    {P : Matrix (Fin p) (Fin p) ℝ} {b T : ℝ}
    (hT : 0 ≤ T) (hP : IsMatrixLowerBound P b)
    {g : ℝ → EuclideanSpace ℝ (Fin p)} (hg_cont : ContinuousOn g (Icc 0 T))
    (hg_deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt g (-(matMulVec P (g t))) (Ici t) t) :
    ‖g T‖ ≤ Real.exp (-b * T) * ‖g 0‖ := by
  let φ : ℝ → ℝ := fun t ↦ Real.exp (2 * b * t) * ⟪g t, g t⟫_ℝ
  let φ' : ℝ → ℝ := fun t ↦
    Real.exp (2 * b * t) * (2 * b) * ⟪g t, g t⟫_ℝ +
      Real.exp (2 * b * t) * (⟪g t, -(matMulVec P (g t))⟫_ℝ + ⟪-(matMulVec P (g t)), g t⟫_ℝ)
  have hφ_cont : ContinuousOn φ (Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (hg_cont.inner hg_cont)
  have hφ_le : φ T ≤ φ 0 := by
    refine image_le_of_deriv_right_le_deriv_boundary (f' := φ') (B := fun _ ↦ φ 0) (B' := fun _ ↦ 0)
      hφ_cont (fun t ht ↦ ?_) le_rfl continuousOn_const (fun _ _ ↦ hasDerivWithinAt_const _ _ _)
      (fun t _ ↦ ?_) (right_mem_Icc.mpr hT)
    · have hexp : HasDerivAt (fun τ ↦ Real.exp (2 * b * τ)) (Real.exp (2 * b * t) * (2 * b)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul (2 * b)).exp
      exact hexp.hasDerivWithinAt.mul ((hg_deriv t ht).inner ℝ (hg_deriv t ht))
    · have hle := (isMatrixLowerBound_iff.mp hP) (g t)
      dsimp only [φ']
      rw [real_inner_self_eq_norm_sq, inner_neg_right, inner_neg_left,
        real_inner_comm (g t) (matMulVec P (g t))]
      nlinarith [Real.exp_pos (2 * b * t)]
  have hle' : Real.exp (2 * b * T) * ‖g T‖ ^ 2 ≤ ‖g 0‖ ^ 2 := by
    simpa [φ, real_inner_self_eq_norm_sq] using hφ_le
  have hmul : ‖g T‖ ^ 2 ≤ (Real.exp (-b * T) * ‖g 0‖) ^ 2 := by
    have hcancel : Real.exp (-2 * b * T) * Real.exp (2 * b * T) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have hsq : Real.exp (-2 * b * T) = (Real.exp (-b * T)) ^ 2 := by
      rw [sq, ← Real.exp_add]; ring_nf
    calc ‖g T‖ ^ 2 = Real.exp (-2 * b * T) * (Real.exp (2 * b * T) * ‖g T‖ ^ 2) := by
            rw [← mul_assoc, hcancel, one_mul]
      _ ≤ Real.exp (-2 * b * T) * ‖g 0‖ ^ 2 := mul_le_mul_of_nonneg_left hle' (Real.exp_pos _).le
      _ = (Real.exp (-b * T) * ‖g 0‖) ^ 2 := by rw [hsq]; ring
  have hnonneg : 0 ≤ Real.exp (-b * T) * ‖g 0‖ := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  nlinarith [norm_nonneg (g T)]

end GradientFlowDecay

/-! ## 3. Strong Convexity Polyak-Łojasiewicz and Error Bounds -/

section StrongConvexBounds

/-- Polyak-Łojasiewicz inequality on a strongly convex domain:
`f z - f y ≤ ‖g z‖^2 / (2 * a)` whenever `f` is `a`-strongly convex on `s` with `a > 0`. -/
theorem sub_le_norm_grad_sq_div_of_strongConvexOn {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {s : Set H} {a : ℝ} {f : H → ℝ} {g : H → H} (ha : 0 < a) (hf : StrongConvexOn s a f)
    (hg : ∀ x ∈ s, HasGradientAt f (g x) x) {z y : H} (hz : z ∈ s) (hy : y ∈ s) :
    f z - f y ≤ ‖g z‖ ^ 2 / (2 * a) := by
  have htan := (strongConvexOn_iff_tangent_le_of_hasGradientAt hf.1 hg).mp hf z hz y hy
  have hcs : -⟪g z, y - z⟫_ℝ ≤ ‖g z‖ * ‖y - z‖ := by
    rw [← inner_neg_right, ← norm_neg (y - z)]; exact real_inner_le_norm _ _
  have hsq : 0 ≤ a / 2 * (‖y - z‖ - ‖g z‖ / a) ^ 2 := by positivity
  have hid : ‖g z‖ ^ 2 / (2 * a) - (‖g z‖ * ‖y - z‖ - a / 2 * ‖y - z‖ ^ 2) =
      a / 2 * (‖y - z‖ - ‖g z‖ / a) ^ 2 := by field_simp [ha.ne']; ring
  linarith

/-- Gradient error bound on an open strongly convex domain:
`‖z - yStar‖ ≤ ‖g z‖ / a` when `yStar ∈ s` minimizes `f` on `s`. -/
theorem norm_sub_le_div_of_strongConvexOn_isMinOn {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {s : Set H} {a : ℝ} {f : H → ℝ} {g : H → H} (ha : 0 < a) (hs : IsOpen s)
    (hf : StrongConvexOn s a f) (hg : ∀ x ∈ s, HasGradientAt f (g x) x)
    {yStar z : H} (hyStar : yStar ∈ s) (hmin : IsMinOn f s yStar) (hz : z ∈ s) :
    ‖z - yStar‖ ≤ ‖g z‖ / a := by
  have hzeroSL : innerSL ℝ (g yStar) = 0 :=
    (hmin.isLocalMin (hs.mem_nhds hyStar)).hasFDerivAt_eq_zero
      (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hg yStar hyStar))
  have hg0 : g yStar = 0 := by simpa using congrArg (fun L : H →L[ℝ] ℝ ↦ L (g yStar)) hzeroSL
  have hmono := (strongConvexOn_iff_inner_sub_le_of_hasGradientAt hf.1 hg).mp hf yStar hyStar z hz
  rw [hg0, sub_zero] at hmono
  have hle : a * ‖z - yStar‖ ^ 2 ≤ ‖g z‖ * ‖z - yStar‖ := hmono.trans (real_inner_le_norm _ _)
  by_cases hzn : ‖z - yStar‖ = 0
  · rw [hzn]; positivity
  · have hpos : 0 < ‖z - yStar‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzn)
    rw [le_div_iff₀ ha]; nlinarith

end StrongConvexBounds

/-! ## 4. Repaired Lemma 1: Forward Feasibility and Exponential Convergence -/

section RepairedLemma1

private lemma isOpen_strictFeasibleSet {p q : ℕ}
    {c : Fin q → ℝ → EuclideanSpace ℝ (Fin p) → ℝ}
    (hc_cont : ∀ i : Fin q,
      ContinuousOn (fun x : ℝ × EuclideanSpace ℝ (Fin p) ↦ c i x.1 x.2) (Ici 0 ×ˢ univ))
    {t : ℝ} (ht : 0 ≤ t) :
    IsOpen (strictFeasibleSet c t) := by
  rw [show strictFeasibleSet c t = ⋂ i : Fin q, (c i t) ⁻¹' Iio 0 by
    ext y; simp [mem_strictFeasibleSet_iff]]
  refine isOpen_iInter_of_finite fun i ↦ isOpen_Iio.preimage <| continuousOn_univ.mp ?_
  exact (hc_cont i).comp (continuousOn_const.prodMk continuousOn_id) (fun _ _ ↦ ⟨ht, trivial⟩)

private lemma hasDerivAt_grad_predictorCorrector {p : ℕ}
    {Ψ : ℝ → EuclideanSpace ℝ (Fin p) → ℝ} {P : Matrix (Fin p) (Fin p) ℝ} {a : ℝ} (ha : 0 < a)
    {z : ℝ → EuclideanSpace ℝ (Fin p)} {t : ℝ}
    (h_hess : IsMatrixLowerBound (hessOf Ψ t (z t)) a)
    (h_chain : HasDerivAt (fun τ ↦ gradOf Ψ τ (z τ))
      (matMulVec (hessOf Ψ t (z t)) (deriv z t) + mixedGradT Ψ t (z t)) t)
    (h_ode : deriv z t = predictorCorrectorRhs Ψ P t (z t)) :
    HasDerivAt (fun τ ↦ gradOf Ψ τ (z τ)) (-(matMulVec P (gradOf Ψ t (z t)))) t := by
  rw [h_ode, predictorCorrectorRhs_apply, matMulVec_neg, h_hess.matMulVec_inv_cancel ha] at h_chain
  have hsimp : -(matMulVec P (gradOf Ψ t (z t)) + mixedGradT Ψ t (z t)) + mixedGradT Ψ t (z t) =
      -(matMulVec P (gradOf Ψ t (z t))) := by abel
  rwa [hsimp] at h_chain

private lemma continuousOn_sum_fin {q : ℕ} {S : Set ℝ} {f : Fin q → ℝ → ℝ}
    (hf : ∀ i, ContinuousOn (f i) S) : ContinuousOn (fun t ↦ ∑ i : Fin q, f i t) S := by
  classical
  suffices ∀ s : Finset (Fin q), ContinuousOn (fun t ↦ ∑ i ∈ s, f i t) S from this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert i s hi ih =>
      rw [show (fun t ↦ ∑ j ∈ insert i s, f j t) = fun t ↦ f i t + ∑ j ∈ s, f j t from
        funext fun t ↦ Finset.sum_insert hi]
      exact continuous_add.comp_continuousOn ((hf i).prodMk ih)

/-- Forward strict feasibility of the predictor-corrector interior point trajectory:
under uniform strong convexity of the log-barrier on the strict feasible set, a continuous
trajectory starting in the strict feasible interior never hits the constraint boundary. -/
theorem strictFeasible_of_predictorCorrector {p q : ℕ}
    {J : ℝ → EuclideanSpace ℝ (Fin p) → ℝ}
    {c : Fin q → ℝ → EuclideanSpace ℝ (Fin p) → ℝ}
    {P : Matrix (Fin p) (Fin p) ℝ} {s a b : ℝ}
    (hs : 0 < s) (ha : 0 < a) (hb : 0 < b) (hP : IsMatrixLowerBound P b)
    (hJ_cont : ContinuousOn (fun x : ℝ × EuclideanSpace ℝ (Fin p) ↦ J x.1 x.2) (Ici 0 ×ˢ univ))
    (hc_cont : ∀ i : Fin q,
      ContinuousOn (fun x : ℝ × EuclideanSpace ℝ (Fin p) ↦ c i x.1 x.2) (Ici 0 ×ˢ univ))
    (h_nonempty : ∀ t ≥ (0 : ℝ), (strictFeasibleSet c t).Nonempty)
    (h_sc : ∀ t ≥ (0 : ℝ), StrongConvexOn (strictFeasibleSet c t) a (logBarrierObj J c s t))
    (h_grad : ∀ t ≥ (0 : ℝ), ∀ y ∈ strictFeasibleSet c t,
      HasGradientAt (logBarrierObj J c s t) (gradOf (logBarrierObj J c s) t y) y)
    (h_hess : ∀ t ≥ (0 : ℝ), ∀ y ∈ strictFeasibleSet c t,
      IsMatrixLowerBound (hessOf (logBarrierObj J c s) t y) a)
    {z : ℝ → EuclideanSpace ℝ (Fin p)}
    (hz_cont : ContinuousOn z (Ici 0))
    (hz0 : z 0 ∈ strictFeasibleSet c 0)
    (h_chain : ∀ t ≥ (0 : ℝ), z t ∈ strictFeasibleSet c t →
      HasDerivAt (fun τ ↦ gradOf (logBarrierObj J c s) τ (z τ))
        (matMulVec (hessOf (logBarrierObj J c s) t (z t)) (deriv z t) +
          mixedGradT (logBarrierObj J c s) t (z t)) t)
    (h_ode : ∀ t ≥ (0 : ℝ), z t ∈ strictFeasibleSet c t →
      deriv z t = predictorCorrectorRhs (logBarrierObj J c s) P t (z t)) :
    ∀ t ≥ (0 : ℝ), z t ∈ strictFeasibleSet c t := by
  by_contra hnot; push Not at hnot
  obtain ⟨t₁, ht₁, hnot_sf⟩ := hnot
  rw [mem_strictFeasibleSet_iff] at hnot_sf; push Not at hnot_sf; obtain ⟨i₁, hi₁⟩ := hnot_sf
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ ∃ i : Fin q, 0 ≤ c i t (z t)}
  have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1⟩
  have hφ_cont : ∀ i : Fin q, ContinuousOn (fun t ↦ c i t (z t)) (Ici 0) := fun i ↦
    (hc_cont i).comp (continuousOn_id.prodMk hz_cont) (fun _ ht ↦ ⟨ht, trivial⟩)
  have hS_closed : IsClosed S := by
    rw [show S = ⋃ i : Fin q, Ici (0 : ℝ) ∩ (fun t ↦ c i t (z t)) ⁻¹' Ici 0 by
      ext t; simp only [S, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_Ici, mem_preimage]; tauto]
    exact isClosed_iUnion_of_finite fun i ↦
      (hφ_cont i).preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici
  let T : ℝ := sInf S
  have hT_mem : T ∈ S := hS_closed.csInf_mem ⟨t₁, ht₁, i₁, hi₁⟩ hS_bdd
  obtain ⟨hT_nonneg, i₀, hi₀_ge⟩ := hT_mem
  have hT_pos : 0 < T := lt_of_le_of_ne hT_nonneg fun h0 ↦ by
    rw [← h0] at hi₀_ge; linarith [mem_strictFeasibleSet_iff.mp hz0 i₀]
  have hz_sf_lt : ∀ t ∈ Ico 0 T, z t ∈ strictFeasibleSet c t := fun t ht ↦ by
    rw [mem_strictFeasibleSet_iff]; intro i; by_contra hle; push Not at hle
    exact (csInf_le hS_bdd ⟨ht.1, i, hle⟩).not_gt ht.2
  have hi₀_eq : c i₀ T (z T) = 0 := by
    refine le_antisymm ?_ hi₀_ge
    have hne : (𝓝[Ico 0 T] T).NeBot := mem_closure_iff_nhdsWithin_neBot.mp <| by
      rw [closure_Ico hT_pos.ne]; exact right_mem_Icc.mpr hT_nonneg
    exact le_of_tendsto ((hφ_cont i₀ T hT_nonneg).mono Ico_subset_Ici_self)
      (eventually_nhdsWithin_of_forall fun t ht ↦
        (mem_strictFeasibleSet_iff.mp (hz_sf_lt t ht) i₀).le)
  let Ψ := logBarrierObj J c s
  let g : ℝ → EuclideanSpace ℝ (Fin p) := fun t ↦ gradOf Ψ t (z t)
  have hg_deriv : ∀ t ∈ Ico 0 T, HasDerivAt g (-(matMulVec P (g t))) t := fun t ht ↦
    hasDerivAt_grad_predictorCorrector ha (h_hess t ht.1 (z t) (hz_sf_lt t ht))
      (h_chain t ht.1 (hz_sf_lt t ht)) (h_ode t ht.1 (hz_sf_lt t ht))
  have hg_bound : ∀ t ∈ Ico 0 T, ‖g t‖ ≤ ‖g 0‖ := fun t ht ↦ by
    have hdec := norm_le_exp_mul_of_hasDerivWithinAt_neg_matMulVec ht.1 hP
      (fun τ hτ ↦ (hg_deriv τ ⟨hτ.1, lt_of_le_of_lt hτ.2 ht.2⟩).continuousAt.continuousWithinAt)
      (fun τ hτ ↦ (hg_deriv τ ⟨hτ.1, lt_trans hτ.2 ht.2⟩).hasDerivWithinAt)
    have hexp : Real.exp (-b * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
    calc ‖g t‖ ≤ Real.exp (-b * t) * ‖g 0‖ := hdec
      _ ≤ 1 * ‖g 0‖ := mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
      _ = ‖g 0‖ := one_mul _
  obtain ⟨y₀, hy₀⟩ := h_nonempty T hT_nonneg
  have hy₀_ev : ∀ᶠ t in 𝓝 T, ∀ i : Fin q, c i t y₀ < 0 := by
    rw [Filter.eventually_all]; intro i
    have hci : ContinuousOn (fun t ↦ c i t y₀) (Ici 0) :=
      (hc_cont i).comp (continuousOn_id.prodMk continuousOn_const) (fun _ ht ↦ ⟨ht, trivial⟩)
    exact (hci.continuousAt (Ici_mem_nhds hT_pos)).preimage_mem_nhds
      (isOpen_Iio.mem_nhds (mem_strictFeasibleSet_iff.mp hy₀ i))
  obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.mp hy₀_ev
  let δ : ℝ := min (ε / 2) T
  have hδ_pos : 0 < δ := lt_min (half_pos hε_pos) hT_pos
  have hδ_le_T : δ ≤ T := min_le_right _ _
  have hy₀_Icc : ∀ t ∈ Icc (T - δ) T, y₀ ∈ strictFeasibleSet c t := fun t ht ↦ by
    rw [mem_strictFeasibleSet_iff]; refine hε ?_; rw [Real.dist_eq, abs_lt]
    have : δ ≤ ε / 2 := min_le_left _ _; constructor <;> linarith [ht.1, ht.2]
  have hΨy₀_cont : ContinuousOn (fun t ↦ Ψ t y₀) (Icc (T - δ) T) := by
    have hsub : Icc (T - δ) T ⊆ Ici 0 := fun _ ht ↦ show 0 ≤ _ by linarith [ht.1, hδ_le_T]
    have hJ0 : ContinuousOn (fun t ↦ J t y₀) (Icc (T - δ) T) :=
      hJ_cont.comp (continuousOn_id.prodMk continuousOn_const) (fun _ ht ↦ ⟨hsub ht, trivial⟩)
    have hlog : ContinuousOn (fun t ↦ ∑ i : Fin q, Real.log (-c i t y₀)) (Icc (T - δ) T) :=
      continuousOn_sum_fin fun i ↦
        (continuous_neg.comp_continuousOn <|
          (hc_cont i).comp (continuousOn_id.prodMk continuousOn_const)
            (fun _ ht ↦ ⟨hsub ht, trivial⟩)).log fun t ht ↦ by
              dsimp only [Function.comp_apply, id_eq]
              linarith [mem_strictFeasibleSet_iff.mp (hy₀_Icc t ht) i]
    have hmul : ContinuousOn (fun t ↦ (1 / s) * ∑ i : Fin q, Real.log (-c i t y₀))
        (Icc (T - δ) T) := continuous_mul.comp_continuousOn (continuousOn_const.prodMk hlog)
    simp only [Ψ, logBarrierObj_apply]
    exact continuous_sub.comp_continuousOn (hJ0.prodMk hmul)
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.image_of_continuousOn hΨy₀_cont).bddAbove
  let U : ℝ := M₀ + ‖g 0‖ ^ 2 / (2 * a)
  have hΨ_upper : ∀ t ∈ Ico (T - δ) T, Ψ t (z t) ≤ U := fun t ht ↦ by
    have ht0 : 0 ≤ t := by linarith [ht.1, hδ_le_T]
    have hpl := sub_le_norm_grad_sq_div_of_strongConvexOn ha (h_sc t ht0) (h_grad t ht0)
      (hz_sf_lt t ⟨ht0, ht.2⟩) (hy₀_Icc t ⟨ht.1, ht.2.le⟩)
    have hg_sq : ‖g t‖ ^ 2 ≤ ‖g 0‖ ^ 2 := by
      have := hg_bound t ⟨ht0, ht.2⟩; nlinarith [norm_nonneg (g t), norm_nonneg (g 0)]
    have hdiv := div_le_div_of_nonneg_right hg_sq (show 0 ≤ 2 * a by positivity)
    linarith [hM₀ ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩]
  obtain ⟨mJ, hmJ⟩ := (isCompact_Icc.image_of_continuousOn
    (hJ_cont.comp (continuousOn_id.prodMk (hz_cont.mono Icc_subset_Ici_self))
      (fun _ ht ↦ ⟨ht.1, trivial⟩))).bddBelow
  have hB_ex : ∀ i : Fin q, ∃ Bi : ℝ, ∀ t ∈ Icc 0 T, -c i t (z t) ≤ Bi := fun i ↦ by
    obtain ⟨Bi, hBi⟩ := (isCompact_Icc.image_of_continuousOn
      (continuous_neg.comp_continuousOn ((hφ_cont i).mono Icc_subset_Ici_self))).bddAbove
    exact ⟨Bi, fun t ht ↦ hBi ⟨t, ht, rfl⟩⟩
  choose B hB using hB_ex
  let Bmax : ℝ := 1 + ∑ i : Fin q, max (B i) 0
  have hBmax_ge : ∀ i : Fin q, ∀ t ∈ Icc 0 T, -c i t (z t) ≤ Bmax := fun i t ht ↦
    calc -c i t (z t) ≤ max (B i) 0 := (hB i t ht).trans (le_max_left _ _)
      _ ≤ ∑ j : Fin q, max (B j) 0 := Finset.single_le_sum (f := fun j ↦ max (B j) 0)
            (fun j _ ↦ le_max_right _ _) (Finset.mem_univ i)
      _ ≤ Bmax := by dsimp only [Bmax]; linarith
  let Csum : ℝ := ∑ _i ∈ Finset.univ.erase i₀, Real.log Bmax
  let ε₀ : ℝ := Real.exp (s * (mJ - U) - Csum - 1)
  have hci₀_ev : ∀ᶠ t in 𝓝 T, -c i₀ t (z t) < ε₀ :=
    ((continuous_neg.comp_continuousOn (hφ_cont i₀)).continuousAt
      (Ici_mem_nhds hT_pos)).preimage_mem_nhds (isOpen_Iio.mem_nhds <| by
        change -c i₀ T (z T) < ε₀; rw [hi₀_eq, neg_zero]; exact Real.exp_pos _)
  obtain ⟨η, hη_pos, hη⟩ := Metric.eventually_nhds_iff.mp hci₀_ev
  let tStar : ℝ := T - min (δ / 2) (η / 2)
  have hstep_pos : 0 < min (δ / 2) (η / 2) := lt_min (half_pos hδ_pos) (half_pos hη_pos)
  have htStar_Ico_δ : tStar ∈ Ico (T - δ) T :=
    ⟨by have := min_le_left (δ / 2) (η / 2); linarith, by linarith⟩
  have htStar_Ico : tStar ∈ Ico 0 T := ⟨by linarith [htStar_Ico_δ.1, hδ_le_T], htStar_Ico_δ.2⟩
  have htStar_Icc : tStar ∈ Icc 0 T := ⟨htStar_Ico.1, htStar_Ico.2.le⟩
  have hci₀_lt : -c i₀ tStar (z tStar) < ε₀ := by
    refine hη ?_; rw [Real.dist_eq, abs_lt]
    have := min_le_right (δ / 2) (η / 2); constructor <;> linarith
  have hlog_i₀ : Real.log (-c i₀ tStar (z tStar)) < s * (mJ - U) - Csum - 1 := by
    simpa [ε₀] using Real.log_lt_log
      (by linarith [mem_strictFeasibleSet_iff.mp (hz_sf_lt tStar htStar_Ico) i₀]) hci₀_lt
  have hlog_rest : ∑ i ∈ Finset.univ.erase i₀, Real.log (-c i tStar (z tStar)) ≤ Csum :=
    Finset.sum_le_sum fun i _ ↦ Real.log_le_log
      (by linarith [mem_strictFeasibleSet_iff.mp (hz_sf_lt tStar htStar_Ico) i])
      (hBmax_ge i tStar htStar_Icc)
  have hsum_lt : ∑ i : Fin q, Real.log (-c i tStar (z tStar)) < s * (mJ - U) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]; linarith
  have hdiv_lt : (1 / s) * ∑ i : Fin q, Real.log (-c i tStar (z tStar)) < mJ - U := by
    rw [one_div_mul_eq_div, div_lt_iff₀ hs]; linarith
  have hJ_ge : mJ ≤ J tStar (z tStar) := hmJ ⟨tStar, htStar_Icc, rfl⟩
  have hΨ_gt : U < Ψ tStar (z tStar) := by simp only [Ψ, logBarrierObj_apply]; linarith
  linarith [hΨ_upper tStar htStar_Ico_δ]

/-- Forward feasibility and exponential convergence of the predictor-corrector interior point
trajectory to the time-varying log-barrier minimizer `yHat t` under uniform strong convexity on
the strict feasible set. -/
theorem feasible_optimization_solution {p q : ℕ}
    {J : ℝ → EuclideanSpace ℝ (Fin p) → ℝ}
    {c : Fin q → ℝ → EuclideanSpace ℝ (Fin p) → ℝ}
    {P : Matrix (Fin p) (Fin p) ℝ} {s a b : ℝ}
    (hs : 0 < s) (ha : 0 < a) (hb : 0 < b) (hP : IsMatrixLowerBound P b)
    (hJ_cont : ContinuousOn (fun x : ℝ × EuclideanSpace ℝ (Fin p) ↦ J x.1 x.2) (Ici 0 ×ˢ univ))
    (hc_cont : ∀ i : Fin q,
      ContinuousOn (fun x : ℝ × EuclideanSpace ℝ (Fin p) ↦ c i x.1 x.2) (Ici 0 ×ˢ univ))
    (h_sc : ∀ t ≥ (0 : ℝ), StrongConvexOn (strictFeasibleSet c t) a (logBarrierObj J c s t))
    (h_grad : ∀ t ≥ (0 : ℝ), ∀ y ∈ strictFeasibleSet c t,
      HasGradientAt (logBarrierObj J c s t) (gradOf (logBarrierObj J c s) t y) y)
    (h_hess : ∀ t ≥ (0 : ℝ), ∀ y ∈ strictFeasibleSet c t,
      IsMatrixLowerBound (hessOf (logBarrierObj J c s) t y) a)
    {z yHat : ℝ → EuclideanSpace ℝ (Fin p)}
    (hz_cont : ContinuousOn z (Ici 0)) (hz0 : z 0 ∈ strictFeasibleSet c 0)
    (hyHat : ∀ t ≥ (0 : ℝ), yHat t ∈ strictFeasibleSet c t ∧
      IsMinOn (logBarrierObj J c s t) (strictFeasibleSet c t) (yHat t))
    (h_chain : ∀ t ≥ (0 : ℝ), z t ∈ strictFeasibleSet c t →
      HasDerivAt (fun τ ↦ gradOf (logBarrierObj J c s) τ (z τ))
        (matMulVec (hessOf (logBarrierObj J c s) t (z t)) (deriv z t) +
          mixedGradT (logBarrierObj J c s) t (z t)) t)
    (h_ode : ∀ t ≥ (0 : ℝ), z t ∈ strictFeasibleSet c t →
      deriv z t = predictorCorrectorRhs (logBarrierObj J c s) P t (z t)) :
    ∀ t ≥ (0 : ℝ), z t ∈ strictFeasibleSet c t ∧ z t ∈ feasibleSet c t ∧
      ‖z t - yHat t‖ ≤ (1 / a) * ‖gradOf (logBarrierObj J c s) 0 (z 0)‖ * Real.exp (-b * t) := by
  have hz_sf := strictFeasible_of_predictorCorrector hs ha hb hP hJ_cont hc_cont
    (fun t ht ↦ ⟨yHat t, (hyHat t ht).1⟩) h_sc h_grad h_hess hz_cont hz0 h_chain h_ode
  let Ψ := logBarrierObj J c s
  let g : ℝ → EuclideanSpace ℝ (Fin p) := fun t ↦ gradOf Ψ t (z t)
  have hg_deriv : ∀ τ ≥ (0 : ℝ), HasDerivAt g (-(matMulVec P (g τ))) τ := fun τ hτ ↦
    hasDerivAt_grad_predictorCorrector ha (h_hess τ hτ (z τ) (hz_sf τ hτ))
      (h_chain τ hτ (hz_sf τ hτ)) (h_ode τ hτ (hz_sf τ hτ))
  intro t ht
  refine ⟨hz_sf t ht, strictFeasibleSet_subset_feasibleSet c t (hz_sf t ht), ?_⟩
  have hdec := norm_le_exp_mul_of_hasDerivWithinAt_neg_matMulVec ht hP
    (fun τ hτ ↦ (hg_deriv τ hτ.1).continuousAt.continuousWithinAt)
    (fun τ hτ ↦ (hg_deriv τ hτ.1).hasDerivWithinAt)
  have herr := norm_sub_le_div_of_strongConvexOn_isMinOn ha (isOpen_strictFeasibleSet hc_cont ht)
    (h_sc t ht) (h_grad t ht) (hyHat t ht).1 (hyHat t ht).2 (hz_sf t ht)
  calc ‖z t - yHat t‖ ≤ ‖g t‖ / a := herr
    _ ≤ (Real.exp (-b * t) * ‖g 0‖) / a := div_le_div_of_nonneg_right hdec ha.le
    _ = (1 / a) * ‖g 0‖ * Real.exp (-b * t) := by ring

end RepairedLemma1

/-! ## 5. Erratum 1 Counterexample: Nonconvex Domain Under Assumption 1 -/

section Erratum1Counterexample

private noncomputable def cePsi (x : ℝ) : ℝ := (x + 1 / 2) ^ 2 - Real.log (x ^ 2 - 1)
private noncomputable def cePsiDeriv (x : ℝ) : ℝ := 2 * x + 1 - 2 * x / (x ^ 2 - 1)
private noncomputable def cePsiDeriv2 (x : ℝ) : ℝ := 2 + 2 * (x ^ 2 + 1) / (x ^ 2 - 1) ^ 2

private lemma hasDerivAt_cePsi {x : ℝ} (hx : x ^ 2 - 1 ≠ 0) :
    HasDerivAt cePsi (cePsiDeriv x) x := by
  have h1 : HasDerivAt (fun r : ℝ ↦ (r + 1 / 2) ^ 2) (2 * x + 1) x := by
    convert ((hasDerivAt_id' x).add_const (1 / 2)).fun_pow 2 using 1; ring
  have h2 : HasDerivAt (fun r : ℝ ↦ Real.log (r ^ 2 - 1)) (2 * x / (x ^ 2 - 1)) x := by
    have hb : HasDerivAt (fun r : ℝ ↦ r ^ 2 - 1) (2 * x) x := by
      convert ((hasDerivAt_id' x).fun_pow 2).sub_const 1 using 1; ring
    simpa [div_eq_mul_inv] using hb.log hx
  exact h1.fun_sub h2

private lemma hasDerivAt_cePsiDeriv {x : ℝ} (hx : x ^ 2 - 1 ≠ 0) :
    HasDerivAt cePsiDeriv (cePsiDeriv2 x) x := by
  have h1 : HasDerivAt (fun r : ℝ ↦ 2 * r + 1) 2 x := by
    simpa using ((hasDerivAt_id' x).const_mul 2).add_const 1
  have hnum : HasDerivAt (fun r : ℝ ↦ 2 * r) 2 x := by
    simpa using (hasDerivAt_id' x).const_mul 2
  have hden : HasDerivAt (fun r : ℝ ↦ r ^ 2 - 1) (2 * x) x := by
    convert ((hasDerivAt_id' x).fun_pow 2).sub_const 1 using 1; ring
  have hsub : HasDerivAt cePsiDeriv
      (2 - (2 * (x ^ 2 - 1) - 2 * x * (2 * x)) / (x ^ 2 - 1) ^ 2) x :=
    h1.fun_sub (hnum.fun_div hden hx)
  convert hsub using 1
  simp only [cePsiDeriv2]; field_simp [hx]; ring

private lemma two_le_cePsiDeriv2 (x : ℝ) : 2 ≤ cePsiDeriv2 x := by
  simp only [cePsiDeriv2]; linarith [show 0 ≤ 2 * (x ^ 2 + 1) / (x ^ 2 - 1) ^ 2 by positivity]

private lemma hasGradientAt_of_hasDerivAt_fin1 {f : ℝ → ℝ} {d : ℝ}
    {y : EuclideanSpace ℝ (Fin 1)} (hf : HasDerivAt f d (y.ofLp 0)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ f (z.ofLp 0))
      (WithLp.toLp 2 fun _ ↦ d) y := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hcomp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ f (z.ofLp 0)) (d • L) y :=
    hf.comp_hasFDerivAt y L.hasFDerivAt
  have hL_eq : d • L = innerSL ℝ (WithLp.toLp 2 fun _ : Fin 1 ↦ d) := by
    ext w; simp [L, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  rwa [hL_eq] at hcomp

private lemma fderiv_fin1_comp {g : ℝ → ℝ} {d : ℝ} {y : EuclideanSpace ℝ (Fin 1)}
    (hg : HasDerivAt g d (y.ofLp 0)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ g (z.ofLp 0))
      (d • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) y := by
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  let e : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have h2 := e.hasFDerivAt.comp y (hg.comp_hasFDerivAt y L.hasFDerivAt)
  have hfun : (⇑e ∘ g ∘ ⇑L) =
      fun z : EuclideanSpace ℝ (Fin 1) ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ g (z.ofLp 0) := by
    funext z; ext i; fin_cases i; simp [e, L]
  have hmap : e.comp (d • L) = d • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
    ext w i; fin_cases i; simp [e, L]
  rwa [hfun, hmap] at h2

/-- Counterexample on the disconnected 1D strict feasible set `{y | y^2 > 1}`:
`SatisfiesBarrierStrongConvex J c 1 2` and `P = I ⪰ I` hold, yet a spurious stationary point
`z₀ > 1` yields a constant predictor-corrector trajectory staying distance `> 2` from the global
minimizer `yStar < -1`, violating exponential convergence to the global minimizer. -/
theorem counterexample_lemma1_nonconvex :
    let J : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ y ↦ (y.ofLp 0 + 1 / 2) ^ 2
    let c : Fin 1 → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ y ↦ 1 - (y.ofLp 0) ^ 2
    let Ψ := logBarrierObj J c 1
    let P : Matrix (Fin 1) (Fin 1) ℝ := 1
    SatisfiesBarrierStrongConvex J c 1 2 ∧ IsMatrixLowerBound P 1 ∧
    ∃ yStar ∈ strictFeasibleSet c 0,
      IsMinOn (Ψ 0) (strictFeasibleSet c 0) yStar ∧ yStar.ofLp 0 < -1 ∧
      ∃ z₀ ∈ strictFeasibleSet c 0, 1 < z₀.ofLp 0 ∧
        gradOf Ψ 0 z₀ = 0 ∧ predictorCorrectorRhs Ψ P 0 z₀ = 0 ∧
        let z : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ z₀
        (∀ t ≥ (0 : ℝ), z t ∈ strictFeasibleSet c t ∧
          deriv z t = predictorCorrectorRhs Ψ P t (z t)) ∧
        (∀ t ≥ (0 : ℝ), 2 < ‖z t - yStar‖ ∧
          ¬ ‖z t - yStar‖ ≤ (1 / 2) * ‖gradOf Ψ 0 (z 0)‖ * Real.exp (-1 * t)) ∧
        ¬ ∃ C : ℝ, ∀ t ≥ (0 : ℝ), ‖z t - yStar‖ ≤ C * Real.exp (-1 * t) := by
  dsimp only
  let J : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ y ↦ (y.ofLp 0 + 1 / 2) ^ 2
  let c : Fin 1 → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ y ↦ 1 - (y.ofLp 0) ^ 2
  let Ψ := logBarrierObj J c 1
  let P : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hΨ_eq : ∀ t y, Ψ t y = cePsi (y.ofLp 0) := fun _ _ ↦ by
    simp [Ψ, J, c, cePsi, logBarrierObj_apply]
  have hsf_iff : ∀ t y, y ∈ strictFeasibleSet c t ↔ 1 < (y.ofLp 0) ^ 2 := fun _ _ ↦ by
    simp [mem_strictFeasibleSet_iff, c]
  have hgrad_eq : ∀ t y, y ∈ strictFeasibleSet c t →
      gradient (Ψ t) y = WithLp.toLp 2 fun _ : Fin 1 ↦ cePsiDeriv (y.ofLp 0) := fun t y hy ↦ by
    rw [show Ψ t = fun z : EuclideanSpace ℝ (Fin 1) ↦ cePsi (z.ofLp 0) from funext (hΨ_eq t)]
    exact (hasGradientAt_of_hasDerivAt_fin1
      (hasDerivAt_cePsi (by linarith [(hsf_iff t y).mp hy]))).gradient
  have hsf_open : ∀ t, IsOpen (strictFeasibleSet c t) := fun t ↦ by
    rw [show strictFeasibleSet c t =
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ (y.ofLp 0) ^ 2) ⁻¹' Ioi 1 from by ext y; simp [hsf_iff]]
    exact isOpen_Ioi.preimage (((EuclideanSpace.proj (0 : Fin 1)).continuous).pow 2)
  have hhess_eq : ∀ t y, y ∈ strictFeasibleSet c t →
      hessOf Ψ t y 0 0 = cePsiDeriv2 (y.ofLp 0) := fun t y hy ↦ by
    have hev : (fun z ↦ gradient (Ψ t) z) =ᶠ[𝓝 y]
        (fun z ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ cePsiDeriv (z.ofLp 0)) := by
      filter_upwards [(hsf_open t).mem_nhds hy] with z hz; exact hgrad_eq t z hz
    rw [hessOf_apply, hev.fderiv_eq,
      (fderiv_fin1_comp (hasDerivAt_cePsiDeriv (by linarith [(hsf_iff t y).mp hy]))).fderiv]; simp
  have hSC : SatisfiesBarrierStrongConvex J c 1 2 := by
    rw [satisfiesBarrierStrongConvex_iff]
    refine ⟨by norm_num, by norm_num, fun t _ y hy ↦ ?_⟩
    rw [isMatrixLowerBound_iff]; intro v
    have hnorm : ‖v‖ ^ 2 = (v.ofLp 0) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, sq]
    have hinner : ⟪v, matMulVec (hessOf Ψ t y) v⟫_ℝ = hessOf Ψ t y 0 0 * (v.ofLp 0) ^ 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, Fin.sum_univ_one, matMulVec_apply, sq]; ring
    rw [hnorm, hinner, hhess_eq t y hy]
    nlinarith [two_le_cePsiDeriv2 (y.ofLp 0), sq_nonneg (v.ofLp 0)]
  have hP : IsMatrixLowerBound P 1 := by rw [isMatrixLowerBound_iff]; intro v; simp [P]
  have hcont : ∀ {u v : ℝ}, (∀ x ∈ Icc u v, x ^ 2 - 1 ≠ 0) →
      ContinuousOn cePsiDeriv (Icc u v) := fun hne x hx ↦
    (hasDerivAt_cePsiDeriv (hne x hx)).continuousAt.continuousWithinAt
  obtain ⟨xStar, hxStar_Icc, hxStar_zero⟩ : ∃ xStar ∈ Icc (-2 : ℝ) (-6 / 5), cePsiDeriv xStar = 0 :=
    intermediate_value_Icc (by norm_num) (hcont fun x hx ↦ by nlinarith [hx.1, hx.2])
      ⟨by norm_num [cePsiDeriv], by norm_num [cePsiDeriv]⟩
  have hxStar_lt : xStar < -1 := by linarith [hxStar_Icc.2]
  have hmin_left : ∀ x < (-1 : ℝ), cePsi xStar ≤ cePsi x := fun x hx ↦ by
    have hsc : StrongConvexOn (Iio (-1 : ℝ)) 2 cePsi :=
      strongConvexOn_of_deriv2_ge (convex_Iio (-1))
        (fun r hr ↦ hasDerivAt_cePsi (by nlinarith [Set.mem_Iio.mp hr]))
        (fun r hr ↦ hasDerivAt_cePsiDeriv (by nlinarith [Set.mem_Iio.mp hr]))
        (fun r _ ↦ two_le_cePsiDeriv2 r)
    have htan := (strongConvexOn_iff_tangent_le_of_hasGradientAt (convex_Iio (-1))
      (fun r hr ↦ (hasDerivAt_cePsi (by nlinarith [Set.mem_Iio.mp hr])).hasGradientAt')).mp
      hsc xStar hxStar_lt x hx
    rw [hxStar_zero, inner_zero_left] at htan; nlinarith [sq_nonneg ‖x - xStar‖]
  let yStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ xStar
  have hyStar_sf : yStar ∈ strictFeasibleSet c 0 := by rw [hsf_iff]; simp only [yStar]; nlinarith
  have hyStar_min : IsMinOn (Ψ 0) (strictFeasibleSet c 0) yStar := fun y hy ↦ by
    change Ψ 0 yStar ≤ Ψ 0 y; rw [hΨ_eq, hΨ_eq]
    have hy2 : 1 < (y.ofLp 0) ^ 2 := (hsf_iff 0 y).mp hy
    rcases lt_or_gt_of_ne (by nlinarith : y.ofLp 0 ≠ 0) with hneg | hpos
    · exact hmin_left (y.ofLp 0) (by nlinarith)
    · exact (hmin_left (-(y.ofLp 0)) (by nlinarith)).trans
        (show cePsi (-(y.ofLp 0)) < cePsi (y.ofLp 0) by simp only [cePsi, neg_sq]; nlinarith).le
  obtain ⟨x₀, hx0_Icc, hx0_zero⟩ : ∃ x₀ ∈ Icc (6 / 5 : ℝ) 2, cePsiDeriv x₀ = 0 :=
    intermediate_value_Icc (by norm_num) (hcont fun x hx ↦ by nlinarith [hx.1, hx.2])
      ⟨by norm_num [cePsiDeriv], by norm_num [cePsiDeriv]⟩
  have hx0_gt : 1 < x₀ := by linarith [hx0_Icc.1]
  let z₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ x₀
  have hz0_sf : ∀ t, z₀ ∈ strictFeasibleSet c t := fun t ↦ by
    rw [hsf_iff]; simp only [z₀]; nlinarith
  have hz0_grad : ∀ t, gradOf Ψ t z₀ = 0 := fun t ↦ by
    rw [gradOf_def, hgrad_eq t z₀ (hz0_sf t), hx0_zero]; ext i; simp
  have hz0_rhs : ∀ t, predictorCorrectorRhs Ψ P t z₀ = 0 := fun t ↦ by
    have hmix : mixedGradT Ψ t z₀ = 0 := by
      rw [mixedGradT_def,
        show (fun τ ↦ gradient (Ψ τ) z₀) = fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1)) from
          funext fun τ ↦ by simpa [gradOf_def] using hz0_grad τ, deriv_const]
    rw [predictorCorrectorRhs_apply, hz0_grad t, hmix, matMulVec_zero, add_zero, matMulVec_zero,
      neg_zero]
  have hdist : 2 < ‖z₀ - yStar‖ := by
    have hsq : ‖z₀ - yStar‖ ^ 2 = (x₀ - xStar) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, z₀, yStar, sq]
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq_eq_abs, abs_of_pos (by linarith)]
    linarith
  refine ⟨hSC, hP, yStar, hyStar_sf, hyStar_min, by simpa [yStar] using hxStar_lt,
    z₀, hz0_sf 0, by simpa [z₀] using hx0_gt, hz0_grad 0, hz0_rhs 0,
    fun t _ ↦ ⟨hz0_sf t, by rw [deriv_const, hz0_rhs t]⟩,
    fun t _ ↦ ⟨hdist, by rw [hz0_grad 0, norm_zero, mul_zero, zero_mul]; linarith⟩, ?_⟩
  rintro ⟨C, hC⟩
  let tL : ℝ := max 0 (Real.log (|C| + 1))
  have hpos : 0 < |C| + 1 := by positivity
  have hexp : Real.exp (-1 * tL) ≤ 1 / (|C| + 1) := calc
    Real.exp (-1 * tL) = Real.exp (-tL) := by ring_nf
    _ ≤ Real.exp (-Real.log (|C| + 1)) :=
        Real.exp_le_exp.mpr (by linarith [le_max_right 0 (Real.log (|C| + 1))])
    _ = 1 / (|C| + 1) := by rw [Real.exp_neg, Real.exp_log hpos, one_div]
  have h1 := mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos (-1 * tL)).le
  have h2 := mul_le_mul_of_nonneg_left hexp (abs_nonneg C)
  have h3 : |C| * (1 / (|C| + 1)) ≤ 1 := by rw [mul_one_div, div_le_one hpos]; linarith
  linarith [hC tL (le_max_left _ _)]

end Erratum1Counterexample

end Papers.arxiv_2304_01815
