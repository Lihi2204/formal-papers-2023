/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafał Szlendak, Elnur Gasanov, Peter
   Richtárik, "Understanding Progressive Training Through the Framework of Randomized Coordinate
   Descent", arXiv:2306.03626 (v1), https://arxiv.org/abs/2306.03626. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_03626.SkGD
public import PaperLib.Optimization.FirstOrder.StochasticGradientABC
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Function
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Generic SGD Comparison in Nonconvex and Convex Regimes

Formalizes Appendix D of Szlendak, Gasanov, and Richtárik (2023),
`arXiv:2306.03626v1`, on general probability spaces `(Ω₀, μ₀)` using the canonical
`Optimization.IsStochasticGradABC` and `Optimization.sgdIterates` API:

* **Bridge (`skgdIterate_eq_sgdIterates`)**: identifies `skgdIterate` with
  `Optimization.sgdIterates` driven by the diagonal coordinate-sketch gradient estimator.
* **Theorem 4 (`\label{thm:non-convex}`, `example_paper.tex:914–929`)**:
  `thm_generic_nonconvex` and `thm_generic_nonconvex_complexity` for generic nonconvex SGD under
  the `(A, 0, 0)` expected-smoothness condition on arbitrary `(Ω₀, μ₀)`.
* **Section D.1 (`example_paper.tex:931–945`)**:
  `stronglyMeasurable_skgdGradEst`, `skgd_satisfies_ABC_A`, `skgd_satisfies_ABC_B`, and
  `suboptimal_B_rate_ge_L_P` comparing the `(L_P, 0, 0)` and `(0, λ_max(P⁻¹), 0)` regimes for SkGD.
* **Theorem 5 (`\label{thm:oldConvex}`, `example_paper.tex:950–961`) and Section D.2
  (`example_paper.tex:962–970`)**:
  `sgdErgodicAvg`, `thm_oldConvex`, `thm_rcdConvex_le_oldConvex_bound`, and the non-degenerate
  `Fin 2` + `Bool` witness `generic_sgd_witness`.

## Source correspondence

From `example_paper.tex` (`arXiv:2306.03626v1`):

* Theorem `\label{thm:non-convex}` (L914–929): `thm_generic_nonconvex`,
  `thm_generic_nonconvex_complexity`.
* Section D.1 (L931–947): `stronglyMeasurable_skgdGradEst`, `skgd_satisfies_ABC_A`,
  `skgd_satisfies_ABC_B`, `suboptimal_B_rate_ge_L_P`.
* Theorem `\label{thm:oldConvex}` (L950–961) & Section D.2 (L962–970): `sgdErgodicAvg`,
  `thm_oldConvex`, `thm_rcdConvex_le_oldConvex_bound`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset Matrix MeasureTheory Optimization ProbabilityTheory Set Topology
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2306_03626

/-! ### Bridge to `Optimization.sgdIterates` and Theorem 4 (Nonconvex SGD) -/

section GenericNonconvex

/-- Bridge between `skgdIterate` and the canonical `Optimization.sgdIterates` sequence with the
diagonal coordinate-sketch gradient estimator `C(ω) ∇f(x)`. -/
theorem skgdIterate_eq_sgdIterates {ι Ω₀ : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} (S : UnbiasedCoordSketch ι Ω₀ μ₀)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (γ : ℝ)
    (x₀ : EuclideanSpace ℝ ι) (ω : ℕ → Ω₀) (t : ℕ) :
    skgdIterate S g γ x₀ ω t =
      Optimization.sgdIterates (fun _ ↦ x₀)
        (fun x ω₀ ↦ WithLp.toLp 2 (S.sketchMatrix ω₀ *ᵥ (g x).ofLp))
        γ (fun k ω' ↦ ω' k) t ω := by
  induction t with
  | zero => simp
  | succ t ih => simp [ih]

private lemma nonconvex_geometric_telescoping {δ G : ℕ → ℝ} {r γ : ℝ} {T : ℕ}
    (hr : 1 ≤ r) (hγ : 0 < γ) (hT : 0 < T)
    (hδ_nn : ∀ t, 0 ≤ δ t) (hG_nn : ∀ t, 0 ≤ G t)
    (hrec : ∀ t, δ (t + 1) ≤ r * δ t - (γ / 2) * G t) :
    (Finset.range T).inf' (Finset.nonempty_range_iff.2 hT.ne') G ≤
      2 * r ^ T * δ 0 / (γ * (T : ℝ)) := by
  have hr_pos : 0 < r := by linarith
  have htel : (γ / 2) * ∑ t ∈ Finset.range T, r ^ (T - 1 - t) * G t ≤ r ^ T * δ 0 := by
    have hterm : ∀ t ∈ Finset.range T,
        (γ / 2) * (r ^ (T - 1 - t) * G t) ≤
          r ^ (T - t) * δ t - r ^ (T - 1 - t) * δ (t + 1) := by
      intro t ht
      have ht_lt : t < T := Finset.mem_range.1 ht
      have hpow_eq : r ^ (T - 1 - t) * r = r ^ (T - t) := by
        rw [← pow_succ, show T - 1 - t + 1 = T - t by omega]
      have hmul := mul_le_mul_of_nonneg_left (hrec t) (pow_nonneg hr_pos.le (T - 1 - t))
      calc (γ / 2) * (r ^ (T - 1 - t) * G t)
          = r ^ (T - 1 - t) * (r * δ t) - r ^ (T - 1 - t) * (r * δ t - (γ / 2) * G t) := by ring
        _ ≤ r ^ (T - t) * δ t - r ^ (T - 1 - t) * δ (t + 1) := by
            rw [← mul_assoc, hpow_eq]; linarith
    have hsum := Finset.sum_le_sum hterm
    rw [← Finset.mul_sum] at hsum
    have hsub_sum :
        (∑ t ∈ Finset.range T, (r ^ (T - t) * δ t - r ^ (T - 1 - t) * δ (t + 1))) =
          r ^ T * δ 0 - δ T := by
      have hshift : ∀ t ∈ Finset.range T,
          r ^ (T - t) * δ t - r ^ (T - 1 - t) * δ (t + 1) =
            (fun k ↦ r ^ (T - k) * δ k) t - (fun k ↦ r ^ (T - k) * δ k) (t + 1) := fun t ht ↦ by
        have ht_lt : t < T := Finset.mem_range.1 ht
        dsimp only; rw [show T - (t + 1) = T - 1 - t by omega]
      rw [Finset.sum_congr rfl hshift, Finset.sum_range_sub' (fun k ↦ r ^ (T - k) * δ k) T]
      simp
    linarith [hδ_nn T]
  set gmin := (Finset.range T).inf' (Finset.nonempty_range_iff.2 hT.ne') G
  have hsum_ge : gmin * (T : ℝ) ≤ ∑ t ∈ Finset.range T, r ^ (T - 1 - t) * G t := by
    calc gmin * (T : ℝ) = ∑ _t ∈ Finset.range T, gmin := by simp [mul_comm]
      _ ≤ ∑ t ∈ Finset.range T, r ^ (T - 1 - t) * G t := Finset.sum_le_sum fun t ht ↦ by
          have h1 : gmin ≤ G t := Finset.inf'_le G ht
          have h2 : 1 ≤ r ^ (T - 1 - t) := one_le_pow₀ hr
          nlinarith [hG_nn t]
  have hmul := mul_le_mul_of_nonneg_left hsum_ge (by positivity : (0 : ℝ) ≤ γ / 2)
  exact (le_div_iff₀ (mul_pos hγ (Nat.cast_pos.2 hT))).2 (by linarith [hmul.trans htel])

/-- **Theorem 4, Part 1 (`\label{thm:non-convex}`, `example_paper.tex:914–920`)**:
on an arbitrary probability space `(Ω₀, μ₀)`, for any `L`-smooth lower-bounded function `f`
(`f(x) ≥ f^inf`) and unbiased gradient estimator satisfying `IsStochasticGradABC` with
`B = C = 0`, SGD with any stepsize `0 < γ` satisfies
`min_{0 ≤ t ≤ T-1} 𝔼[‖∇f(x^t)‖²] ≤ 2 (1 + L γ² A)^T (f(x⁰) - f^inf) / (γ T)`. -/
theorem thm_generic_nonconvex {ι Ω₀ : Type*} [Fintype ι] [MeasurableSpace Ω₀]
    {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {L fInf A γ : ℝ} {T : ℕ}
    {f : EuclideanSpace ℝ ι → ℝ} {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {gradEst : EuclideanSpace ℝ ι → Ω₀ → EuclideanSpace ℝ ι}
    (hf : TauCeti.HasLipschitzGrad L f g)
    (hlb : IsLowerBounded f fInf)
    (hABC : Optimization.IsStochasticGradABC f g fInf A 0 0 gradEst μ₀)
    (hG_sm : StronglyMeasurable (Function.uncurry gradEst))
    (hT : 0 < T) (hγ0 : 0 < γ)
    (x₀ : EuclideanSpace ℝ ι) :
    (Finset.range T).inf' (Finset.nonempty_range_iff.2 hT.ne')
      (fun t ↦ ∫ ω,
        ‖g (Optimization.sgdIterates (fun _ ↦ x₀) gradEst γ (fun k ω' ↦ ω' k) t ω)‖ ^ 2
        ∂skgdTrajectoryMeasure μ₀) ≤
      2 * (1 + L * γ ^ 2 * A) ^ T * (f x₀ - fInf) / (γ * (T : ℝ)) := by
  let ξ : ℕ → (ℕ → Ω₀) → Ω₀ := fun k ω' ↦ ω' k
  have hξ_meas : ∀ k, Measurable (ξ k) := fun k ↦ measurable_pi_apply k
  have hξ_map : ∀ k, (skgdTrajectoryMeasure μ₀).map (ξ k) = μ₀ := by
    intro k
    rw [skgdTrajectoryMeasure_def]
    exact Measure.infinitePi_map_eval (fun _ ↦ μ₀) k
  have hξ_indep : iIndepFun ξ (skgdTrajectoryMeasure μ₀) := by
    rw [skgdTrajectoryMeasure_def]
    exact iIndepFun_infinitePi (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
  let δ : ℕ → ℝ := fun t ↦
    ∫ ω, (f (Optimization.sgdIterates (fun _ ↦ x₀) gradEst γ ξ t ω) - fInf)
      ∂skgdTrajectoryMeasure μ₀
  let G : ℕ → ℝ := fun t ↦
    ∫ ω, ‖g (Optimization.sgdIterates (fun _ ↦ x₀) gradEst γ ξ t ω)‖ ^ 2
      ∂skgdTrajectoryMeasure μ₀
  have hr : 1 ≤ 1 + L * γ ^ 2 * A :=
    le_add_of_nonneg_right (mul_nonneg (mul_nonneg hf.nonneg (sq_nonneg γ)) hABC.nonneg_A)
  have hδ_nn : ∀ t, 0 ≤ δ t :=
    fun t ↦ integral_nonneg fun ω ↦ sub_nonneg.2 (isLowerBounded_iff.1 hlb _)
  have hG_nn : ∀ t, 0 ≤ G t := fun t ↦ integral_nonneg fun ω ↦ sq_nonneg _
  have hrec : ∀ t, δ (t + 1) ≤ (1 + L * γ ^ 2 * A) * δ t - (γ / 2) * G t := fun t ↦ by
    simpa only [mul_zero, zero_div, add_zero] using
      (Optimization.sgdIterates_memLp_and_descent hf hABC hG_sm x₀
        hξ_meas hξ_map hξ_indep hγ0.le (by simp) t).2
  have hδ0 : δ 0 = f x₀ - fInf := by
    simp [δ, Optimization.sgdIterates_zero, integral_const, probReal_univ]
  simpa only [hδ0] using nonconvex_geometric_telescoping hr hγ0 hT hδ_nn hG_nn hrec

/-- **Theorem 4, Part 2 (`\label{thm:non-convex}`, `example_paper.tex:921–928`)**:
with `γ = 1 / √(L A T)` and `T ≥ 144 (f(x⁰) - f^inf)² L A / ε²`, generic nonconvex SGD on an
arbitrary probability space `(Ω₀, μ₀)` achieves `min_{0 ≤ t ≤ T-1} 𝔼[‖∇f(x^t)‖²] ≤ ε`. -/
theorem thm_generic_nonconvex_complexity {ι Ω₀ : Type*} [Fintype ι] [MeasurableSpace Ω₀]
    {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {L fInf A γ ε : ℝ} {T : ℕ}
    {f : EuclideanSpace ℝ ι → ℝ} {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {gradEst : EuclideanSpace ℝ ι → Ω₀ → EuclideanSpace ℝ ι}
    {x₀ : EuclideanSpace ℝ ι}
    (hf : TauCeti.HasLipschitzGrad L f g)
    (hlb : IsLowerBounded f fInf)
    (hABC : Optimization.IsStochasticGradABC f g fInf A 0 0 gradEst μ₀)
    (hG_sm : StronglyMeasurable (Function.uncurry gradEst))
    (hA : 0 < A) (hT : 0 < T) (hε : 0 < ε) (hL : 0 < L)
    (hγ_eq : γ = 1 / Real.sqrt (L * A * (T : ℝ)))
    (hT_large : 144 * (f x₀ - fInf) ^ 2 * L * A / ε ^ 2 ≤ (T : ℝ)) :
    (Finset.range T).inf' (Finset.nonempty_range_iff.2 hT.ne')
      (fun t ↦ ∫ ω,
        ‖g (Optimization.sgdIterates (fun _ ↦ x₀) gradEst γ (fun k ω' ↦ ω' k) t ω)‖ ^ 2
        ∂skgdTrajectoryMeasure μ₀) ≤ ε := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 hT
  have hLAT_pos : 0 < L * A * (T : ℝ) := by positivity
  have hγ0 : 0 < γ := by rw [hγ_eq]; exact one_div_pos.2 (Real.sqrt_pos.2 hLAT_pos)
  have hrate := thm_generic_nonconvex hf hlb hABC hG_sm hT hγ0 x₀
  rcases eq_or_lt_of_le (sub_nonneg.2 (isLowerBounded_iff.1 hlb x₀)) with hδ₀ | hδ₀
  · rw [← hδ₀, mul_zero, zero_div] at hrate; exact hrate.trans hε.le
  · have hstep_term : L * γ ^ 2 * A = 1 / (T : ℝ) := by
      rw [hγ_eq, _root_.one_div_pow, Real.sq_sqrt hLAT_pos.le]; field_simp [hL.ne', hA.ne',
        hT_pos.ne']
    have hexp_le : (1 + 1 / (T : ℝ)) ^ T ≤ 3 := by
      have h2 : (1 + 1 / (T : ℝ)) ^ T ≤ (Real.exp (1 / (T : ℝ))) ^ T :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (T : ℝ))]) T
      rw [← Real.exp_nat_mul, mul_one_div_cancel hT_pos.ne'] at h2; linarith [Real.exp_one_lt_d9]
    have hγT : γ * (T : ℝ) = Real.sqrt (T : ℝ) / Real.sqrt (L * A) := by
      rw [hγ_eq, Real.sqrt_mul (by positivity : 0 ≤ L * A)]
      conv_lhs => arg 2; rw [← Real.mul_self_sqrt hT_pos.le]
      field_simp [(Real.sqrt_pos.2 hT_pos).ne', (Real.sqrt_pos.2 (by positivity : 0 < L * A)).ne']
    have hbound1 : 2 * (1 + L * γ ^ 2 * A) ^ T * (f x₀ - fInf) / (γ * (T : ℝ)) ≤
        12 * (f x₀ - fInf) * Real.sqrt (L * A) / Real.sqrt (T : ℝ) := by
      rw [hstep_term, hγT]
      have hnum : 2 * (1 + 1 / (T : ℝ)) ^ T * (f x₀ - fInf) ≤ 12 * (f x₀ - fInf) := by nlinarith
      have hdiv := div_le_div_of_nonneg_right hnum
        (div_pos (Real.sqrt_pos.2 hT_pos) (Real.sqrt_pos.2 (mul_pos hL hA))).le
      have hrew : 12 * (f x₀ - fInf) / (Real.sqrt (T : ℝ) / Real.sqrt (L * A)) =
          12 * (f x₀ - fInf) * Real.sqrt (L * A) / Real.sqrt (T : ℝ) := by
        field_simp [(Real.sqrt_pos.2 hT_pos).ne', (Real.sqrt_pos.2 (by positivity : 0 < L * A)).ne']
      rwa [hrew] at hdiv
    have hbound2 : 12 * (f x₀ - fInf) * Real.sqrt (L * A) / Real.sqrt (T : ℝ) ≤ ε := by
      rw [div_le_iff₀ (Real.sqrt_pos.2 hT_pos)]
      have hsq_ineq : (12 * (f x₀ - fInf) * Real.sqrt (L * A)) ^ 2 ≤
        (ε * Real.sqrt (T : ℝ)) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ L * A),
          Real.sq_sqrt hT_pos.le]
        have h1 := (div_le_iff₀ (sq_pos_of_pos hε)).1 hT_large; nlinarith
      have hlhs_nn : 0 ≤ 12 * (f x₀ - fInf) * Real.sqrt (L * A) := by positivity
      have hrhs_nn : 0 ≤ ε * Real.sqrt (T : ℝ) := by positivity
      nlinarith
    exact hrate.trans (hbound1.trans hbound2)

end GenericNonconvex

/-! ### Section D.1: SkGD instantiations of the ABC condition -/

section SkGDInstantiations

private lemma stronglyMeasurable_sketchMatrix_comp {ι Ω₀ α : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω₀] [MeasurableSpace α] {μ₀ : Measure Ω₀}
    (S : UnbiasedCoordSketch ι Ω₀ μ₀) {φ : α → EuclideanSpace ℝ ι} (hφ : StronglyMeasurable φ)
    {ψ : α → Ω₀} (hψ : Measurable ψ) :
    StronglyMeasurable fun a ↦ WithLp.toLp 2 (S.sketchMatrix (ψ a) *ᵥ (φ a).ofLp) := by
  have heq : (fun a ↦ WithLp.toLp 2 (S.sketchMatrix (ψ a) *ᵥ (φ a).ofLp)) = fun a ↦ ∑ A : Finset ι,
      {q : α | S.activeSet (ψ q) = A}.indicator
        (fun q ↦ WithLp.toLp 2 (S.sketchMatrixOfSet A *ᵥ (φ q).ofLp)) a := by
    ext a; symm; rw [Finset.sum_eq_single (S.activeSet (ψ a))]
    · simp [S.sketchMatrix_eq_sketchMatrixOfSet (ψ a)]
    · intro A _ hA; simp [Ne.symm hA]
    · intro hmem; exact absurd (Finset.mem_univ (S.activeSet (ψ a))) hmem
  rw [heq]
  have hcont : ∀ A : Finset ι, Continuous
      (fun x : EuclideanSpace ℝ ι ↦ WithLp.toLp 2 (S.sketchMatrixOfSet A *ᵥ x.ofLp)) := fun A ↦ by
    refine (EuclideanSpace.equiv ι ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
    simp only [mulVec, dotProduct]
    have hsum_cont : ∀ s : Finset ι, Continuous
        (fun x : EuclideanSpace ℝ ι ↦ ∑ j ∈ s, S.sketchMatrixOfSet A i j * x.ofLp j) := by
      intro s; induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact continuous_const
      | insert j s hj ih =>
          simp only [Finset.sum_insert hj]
          exact (continuous_const.mul
            ((continuous_apply j).comp (EuclideanSpace.equiv ι ℝ).continuous)).add ih
    exact hsum_cont Finset.univ
  have hterm : ∀ A : Finset ι, StronglyMeasurable ({q : α | S.activeSet (ψ q) = A}.indicator
      (fun q ↦ WithLp.toLp 2 (S.sketchMatrixOfSet A *ᵥ (φ q).ofLp))) := fun A ↦
    ((hcont A).comp_stronglyMeasurable hφ).indicator ((S.measurableSet_activeSet_eq A).preimage hψ)
  generalize hs : (Finset.univ : Finset (Finset ι)) = s; clear hs
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact stronglyMeasurable_const
  | insert A s hA ih => simp_rw [Finset.sum_insert hA]; exact (hterm A).add ih

/-- Joint strong measurability of the SkGD gradient estimator `(x, ω₀) ↦ C(ω₀) g(x)` whenever
`g` is continuous, proved by expanding over the finite partition `{p | S.activeSet p.2 = A}`. -/
theorem stronglyMeasurable_skgdGradEst {ι Ω₀ : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} (S : UnbiasedCoordSketch ι Ω₀ μ₀)
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hg : Continuous g) :
    StronglyMeasurable
      (Function.uncurry fun x ω₀ ↦ WithLp.toLp 2 (S.sketchMatrix ω₀ *ᵥ (g x).ofLp)) :=
  stronglyMeasurable_sketchMatrix_comp S (hg.stronglyMeasurable.comp_measurable measurable_fst)
    measurable_snd

private lemma memLp_sketchMatrix_vec {ι Ω₀ : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    (S : UnbiasedCoordSketch ι Ω₀ μ₀) (v : EuclideanSpace ℝ ι) :
    MemLp (fun ω ↦ WithLp.toLp 2 (S.sketchMatrix ω *ᵥ v.ofLp)) 2 μ₀ := by
  have hsm := stronglyMeasurable_sketchMatrix_comp S (stronglyMeasurable_const (b := v))
    measurable_id
  obtain ⟨C, hC⟩ :=
    (Set.finite_range fun A : Finset ι ↦ ‖WithLp.toLp 2 (S.sketchMatrixOfSet A *ᵥ v.ofLp)‖).bddAbove
  refine MemLp.of_bound hsm.aestronglyMeasurable (max C 0) (Eventually.of_forall fun ω ↦ ?_)
  exact (hC ⟨S.activeSet ω,
    by simp [S.sketchMatrix_eq_sketchMatrixOfSet ω]⟩).trans (le_max_left C 0)

private lemma integral_sketchMatrix_vec {ι Ω₀ : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    (S : UnbiasedCoordSketch ι Ω₀ μ₀) (v : EuclideanSpace ℝ ι) :
    ∫ ω, WithLp.toLp 2 (S.sketchMatrix ω *ᵥ v.ofLp) ∂μ₀ = v := by
  apply ext_inner_left ℝ; intro w
  have hint : Integrable (fun ω ↦ WithLp.toLp 2 (S.sketchMatrix ω *ᵥ v.ofLp)) μ₀ :=
    (memLp_sketchMatrix_vec S v).integrable one_le_two
  have hcomm := (innerSL ℝ w).integral_comp_comm hint
  simp only [innerSL_apply_apply] at hcomm
  rw [← hcomm, show (∫ ω, ⟪w, WithLp.toLp 2 (S.sketchMatrix ω *ᵥ v.ofLp)⟫ ∂μ₀) =
      ∫ ω, ⟪WithLp.toLp 2 (S.sketchMatrix ω *ᵥ v.ofLp), w⟫ ∂μ₀ from
    integral_congr_ae (Eventually.of_forall fun ω ↦ real_inner_comm _ _),
    S.integral_inner_sketchMatrix v w, real_inner_comm]

/-- **Section D.1, Case 1 (`example_paper.tex:931`)**:
for any `L`-matrix-smooth lower-bounded function `f` (`f(x) ≥ f^inf`), the SkGD estimator
`gradEst(x, ω) = C(ω) ∇f(x)` satisfies `IsStochasticGradABC` with `A = L_P` and `B = C = 0`. -/
theorem skgd_satisfies_ABC_A {ι Ω₀ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {L : Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hf : IsMatrixSmooth L f g)
    {fInf : ℝ} (hlb : IsLowerBounded f fInf)
    (S : UnbiasedCoordSketch ι Ω₀ μ₀) :
    Optimization.IsStochasticGradABC f g fInf (keySmoothnessConst L hf.posSemidef S) 0 0
      (fun x ω ↦ WithLp.toLp 2 (S.sketchMatrix ω *ᵥ (g x).ofLp)) μ₀ := by
  rw [Optimization.isStochasticGradABC_iff]
  refine ⟨keySmoothnessConst_nonneg L hf.posSemidef S, le_rfl, le_rfl,
    fun x ↦ memLp_sketchMatrix_vec S (g x),
    fun x ↦ integral_sketchMatrix_vec S (g x), fun x ↦ ?_⟩
  have hlem := lem_secondMoment hf hlb S x
  simp only [zero_mul, add_zero]
  exact hlem.1.trans_le hlem.2

/-- **Section D.1, Case 2 (`example_paper.tex:932–935`)**:
the SkGD estimator `gradEst(x, ω) = C(ω) ∇f(x)` also satisfies `IsStochasticGradABC` with
`A = C = 0` and `B = λ_max(P⁻¹)`. -/
theorem skgd_satisfies_ABC_B {ι Ω₀ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    (f : EuclideanSpace ℝ ι → ℝ) (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (S : UnbiasedCoordSketch ι Ω₀ μ₀) (fInf : ℝ) :
    Optimization.IsStochasticGradABC f g fInf 0
      (S.invProbMatrix_posSemidef.isHermitian.maxEigenvalue) 0
      (fun x ω ↦ WithLp.toLp 2 (S.sketchMatrix ω *ᵥ (g x).ofLp)) μ₀ := by
  have hB_nn : 0 ≤ S.invProbMatrix_posSemidef.isHermitian.maxEigenvalue :=
    (S.invProbMatrix_posSemidef.eigenvalues_nonneg _).trans
      (S.invProbMatrix_posSemidef.isHermitian.eigenvalues_le_maxEigenvalue (Classical.arbitrary ι))
  rw [Optimization.isStochasticGradABC_iff]
  refine ⟨le_rfl, hB_nn, le_rfl,
    fun x ↦ memLp_sketchMatrix_vec S (g x),
    fun x ↦ integral_sketchMatrix_vec S (g x), fun x ↦ ?_⟩
  rw [S.integral_norm_sq_sketchMatrix (g x), quadNormSq_apply]
  have hray := S.invProbMatrix_posSemidef.isHermitian.dotProduct_le_maxEigenvalue_mul (g x).ofLp
  have hnorm : dotProduct (g x).ofLp (g x).ofLp = ‖g x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
  rw [hnorm] at hray
  linarith

/-- **Section D.1 complexity factor comparison (`example_paper.tex:943`)**:
the smoothness-spectral product from `B = λ_max(P⁻¹)` satisfies
`L_P ≤ λ_max(L) λ_max(P⁻¹)`. -/
theorem suboptimal_B_rate_ge_L_P {ι Ω₀ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {L : Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hf : IsMatrixSmooth L f g)
    (S : UnbiasedCoordSketch ι Ω₀ μ₀) :
    keySmoothnessConst L hf.posSemidef S ≤
      hf.posSemidef.isHermitian.maxEigenvalue *
        S.invProbMatrix_posSemidef.isHermitian.maxEigenvalue :=
  (lem_key_quantity L hf.posSemidef S).2

end SkGDInstantiations

/-! ### Theorem 5 (Generic Convex SGD) and Section D.2 -/

section GenericConvex

/-- Ergodic average `x̄^T = (1 / T) ∑_{t = 0}^{T - 1} x^t` of canonical SGD iterates. -/
def sgdErgodicAvg {ι Ω₀ : Type*}
    (gradEst : EuclideanSpace ℝ ι → Ω₀ → EuclideanSpace ℝ ι)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ ι) (ω : ℕ → Ω₀) (T : ℕ) :
    EuclideanSpace ℝ ι :=
  ((1 : ℝ) / (T : ℝ)) •
    ∑ t ∈ Finset.range T,
      Optimization.sgdIterates (fun _ ↦ x₀) gradEst γ (fun k ω' ↦ ω' k) t ω

/-- Defining formula for `sgdErgodicAvg`. -/
theorem sgdErgodicAvg_def {ι Ω₀ : Type*}
    (gradEst : EuclideanSpace ℝ ι → Ω₀ → EuclideanSpace ℝ ι)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ ι) (ω : ℕ → Ω₀) (T : ℕ) :
    sgdErgodicAvg gradEst γ x₀ ω T =
      ((1 : ℝ) / (T : ℝ)) •
        ∑ t ∈ Finset.range T,
          Optimization.sgdIterates (fun _ ↦ x₀) gradEst γ (fun k ω' ↦ ω' k) t ω := by
  unfold sgdErgodicAvg; rfl

/-- Evaluation lemma for `sgdErgodicAvg`. -/
@[simp, grind =]
theorem sgdErgodicAvg_apply {ι Ω₀ : Type*}
    (gradEst : EuclideanSpace ℝ ι → Ω₀ → EuclideanSpace ℝ ι)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ ι) (ω : ℕ → Ω₀) (T : ℕ) :
    sgdErgodicAvg gradEst γ x₀ ω T =
      ((1 : ℝ) / (T : ℝ)) •
        ∑ t ∈ Finset.range T,
          Optimization.sgdIterates (fun _ ↦ x₀) gradEst γ (fun k ω' ↦ ω' k) t ω := by
  unfold sgdErgodicAvg; rfl

private lemma sgdIterates_factor_indep {E Ω Ωs : Type*} [Sub E] [SMul ℝ E]
    [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]
    [MeasurableSpace Ωs] [ContinuousSub E] [ContinuousSMul ℝ E]
    {P : Measure Ω} {G : E → Ωs → E} (hG_sm : StronglyMeasurable (Function.uncurry G))
    (x₀ : E) (γ : ℝ) {ξ : ℕ → Ω → Ωs}
    (hξ_meas : ∀ k, Measurable (ξ k)) (hξ_indep : iIndepFun ξ P) (k : ℕ) :
    Measurable (Optimization.sgdIterates (fun _ ↦ x₀) G γ ξ k) ∧
      IndepFun (Optimization.sgdIterates (fun _ ↦ x₀) G γ ξ k) (ξ k) P := by
  have hfactor : ∀ m : ℕ, ∃ φ : (Fin m → Ωs) → E,
      StronglyMeasurable φ ∧
        Optimization.sgdIterates (fun _ ↦ x₀) G γ ξ m = fun ω ↦ φ (fun i : Fin m ↦ ξ i ω) := by
    intro m; induction m with
    | zero =>
      exact ⟨fun _ ↦ x₀, stronglyMeasurable_const,
        funext fun ω ↦ Optimization.sgdIterates_zero _ _ _ _ ω⟩
    | succ m ih =>
      obtain ⟨φ, hφ_sm, hφ_eq⟩ := ih
      let φ' : (Fin (m + 1) → Ωs) → E := fun u ↦
        φ (fun i : Fin m ↦ u i.castSucc) - γ • G (φ (fun i : Fin m ↦ u i.castSucc)) (u (Fin.last m))
      have hcomp1 : StronglyMeasurable (fun u : Fin (m + 1) → Ωs ↦
          φ (fun i : Fin m ↦ u i.castSucc)) :=
        hφ_sm.comp_measurable (measurable_pi_iff.2 fun i ↦ measurable_pi_apply _)
      have hcomp2 : StronglyMeasurable (fun u : Fin (m + 1) → Ωs ↦
          G (φ (fun i : Fin m ↦ u i.castSucc)) (u (Fin.last m))) :=
        hG_sm.comp_measurable (hcomp1.measurable.prodMk (measurable_pi_apply _))
      refine ⟨φ', hcomp1.sub (hcomp2.const_smul γ), funext fun ω ↦ ?_⟩
      simp only [Optimization.sgdIterates_succ, hφ_eq, φ', Fin.val_castSucc, Fin.val_last]
  obtain ⟨φ, hφ_sm, hφ_eq⟩ := hfactor k
  exact ⟨hφ_eq ▸ hφ_sm.measurable.comp (measurable_pi_iff.2 fun i ↦ hξ_meas i),
    hφ_eq ▸ (hξ_indep.indepFun_prefix hξ_meas k).comp hφ_sm.measurable measurable_id⟩

private lemma integrable_comp_of_hasLipschitzGrad {E Ω : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P]
    {L : ℝ} {f : E → ℝ} {gradf : E → E} (hf : TauCeti.HasLipschitzGrad L f gradf)
    {X : Ω → E} (hX : MemLp X 2 P) :
    Integrable (fun ω ↦ f (X ω)) P := by
  have hdom : Integrable (fun ω ↦ |f 0| + ‖gradf 0‖ * ‖X ω‖ + (L / 2) * ‖X ω‖ ^ 2) P :=
    ((integrable_const |f 0|).add ((hX.integrable one_le_two).norm.const_mul ‖gradf 0‖)).add
      ((hX.integrable_norm_pow (by norm_num)).const_mul (L / 2))
  refine hdom.mono' (hf.continuous.comp_aestronglyMeasurable hX.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  have hsand := hf.abs_sub_sub_inner_le 0 (X ω); rw [sub_zero] at hsand
  have hcs := abs_real_inner_le_norm (gradf 0) (X ω)
  have h1 : |f (X ω)| ≤ |f (X ω) - f 0 - ⟪gradf 0, X ω⟫| + |f 0 + ⟪gradf 0, X ω⟫| := by
    simpa only [sub_add_add_cancel, sub_add_cancel] using
      abs_add_le (f (X ω) - f 0 - ⟪gradf 0, X ω⟫) (f 0 + ⟪gradf 0, X ω⟫)
  linarith [abs_add_le (f 0) ⟪gradf 0, X ω⟫]

private lemma integrable_inner_of_memLp {E Ω : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {U V : Ω → E} (hU : MemLp U 2 P) (hV : MemLp V 2 P) :
    Integrable (fun ω ↦ ⟪U ω, V ω⟫) P := by
  have hsum : Integrable (fun ω ↦ (‖U ω‖ ^ 2 + ‖V ω‖ ^ 2) / 2) P :=
    ((hU.integrable_norm_pow (by norm_num)).add (hV.integrable_norm_pow (by norm_num))).div_const 2
  refine hsum.mono' (hU.aestronglyMeasurable.inner hV.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  have hcs := abs_real_inner_le_norm (U ω) (V ω)
  nlinarith [sq_nonneg (‖U ω‖ - ‖V ω‖)]

private lemma oldConvex_one_step {ι Ω Ω₀ : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {mΩ₀ : MeasurableSpace Ω₀}
    {P : Measure Ω} [IsProbabilityMeasure P] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {L A γ : ℝ} {f : EuclideanSpace ℝ ι → ℝ} {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {gradEst : EuclideanSpace ℝ ι → Ω₀ → EuclideanSpace ℝ ι} {xStar : EuclideanSpace ℝ ι}
    (hconv : ConvexOn ℝ Set.univ f) (hf : TauCeti.HasLipschitzGrad L f g)
    (hmin : IsGlobalMin f xStar)
    (hABC : Optimization.IsStochasticGradABC f g (f xStar) A 0 0 gradEst μ₀)
    (hABC1 : Optimization.IsStochasticGradABC f g (f xStar) A 1 0 gradEst μ₀)
    (hG_sm : StronglyMeasurable (Function.uncurry gradEst))
    (hγ0 : 0 < γ) (h4Aγ : γ * (4 * A) ≤ 1) (hL1γ : L * 1 * γ ≤ 1)
    {Xk : Ω → EuclideanSpace ℝ ι} {ξk : Ω → Ω₀}
    (hXk_meas : Measurable Xk) (hXk_L2 : MemLp Xk 2 P)
    (hξk_meas : Measurable ξk) (hξk_map : P.map ξk = μ₀) (hIndep : IndepFun Xk ξk P) :
    γ * ∫ ω, (f (Xk ω) - f xStar) ∂P ≤
      ∫ ω, ‖Xk ω - xStar‖ ^ 2 ∂P -
        ∫ ω, ‖(Xk ω - γ • gradEst (Xk ω) (ξk ω)) - xStar‖ ^ 2 ∂P := by
  have hG_L2 := (Optimization.integral_sub_fLow_succ_le_of_abc hf hABC1 hG_sm
    hXk_meas hXk_L2 hξk_meas hξk_map hIndep hγ0.le hL1γ).1
  have hXsub_L2 : MemLp (fun ω ↦ Xk ω - xStar) 2 P := hXk_L2.sub (memLp_const xStar)
  have h1_int := hXsub_L2.integrable_norm_pow (by norm_num)
  have h2_int := integrable_inner_of_memLp hXsub_L2 hG_L2
  have h3_int := hG_L2.integrable_norm_pow (by norm_num)
  have hpt_expand : (fun ω ↦ ‖(Xk ω - γ • gradEst (Xk ω) (ξk ω)) - xStar‖ ^ 2) =
      fun ω ↦ (‖Xk ω - xStar‖ ^ 2 - 2 * γ * ⟪Xk ω - xStar, gradEst (Xk ω) (ξk ω)⟫) +
        γ ^ 2 * ‖gradEst (Xk ω) (ξk ω)‖ ^ 2 := by
    ext ω
    rw [show (Xk ω - γ • gradEst (Xk ω) (ξk ω)) - xStar =
        (Xk ω - xStar) - γ • gradEst (Xk ω) (ξk ω) by abel,
      norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hγ0.le, mul_pow]
    ring
  have hD_expand :
      ∫ ω, ‖(Xk ω - γ • gradEst (Xk ω) (ξk ω)) - xStar‖ ^ 2 ∂P =
        ∫ ω, ‖Xk ω - xStar‖ ^ 2 ∂P -
          2 * γ * ∫ ω, ⟪Xk ω - xStar, gradEst (Xk ω) (ξk ω)⟫ ∂P +
          γ ^ 2 * ∫ ω, ‖gradEst (Xk ω) (ξk ω)‖ ^ 2 ∂P := by
    have hi1 := integral_add (h1_int.sub (h2_int.const_mul (2 * γ))) (h3_int.const_mul (γ ^ 2))
    have hi2 := integral_sub h1_int (h2_int.const_mul (2 * γ))
    dsimp only [Pi.add_apply, Pi.sub_apply] at hi1 hi2
    rw [hpt_expand, hi1, hi2, integral_const_mul, integral_const_mul]
  have hprod_meas : Measurable (fun ω ↦ (Xk ω, ξk ω)) := hXk_meas.prodMk hξk_meas
  have hmap_eq : P.map (fun ω ↦ (Xk ω, ξk ω)) = (P.map Xk).prod μ₀ :=
    hξk_map ▸ (indepFun_iff_map_prod_eq_prod_map_map hXk_meas.aemeasurable
      hξk_meas.aemeasurable).1 hIndep
  have hFin_sm : StronglyMeasurable
      (fun p : EuclideanSpace ℝ ι × Ω₀ ↦ ⟪p.1 - xStar, gradEst p.1 p.2⟫) :=
    ((continuous_id.sub continuous_const).measurable.comp measurable_fst).stronglyMeasurable.inner
      hG_sm
  have hFin_prod_int : Integrable
      (fun p : EuclideanSpace ℝ ι × Ω₀ ↦ ⟪p.1 - xStar, gradEst p.1 p.2⟫) ((P.map Xk).prod μ₀) :=
    hmap_eq ▸ (integrable_map_measure hFin_sm.aestronglyMeasurable hprod_meas.aemeasurable).2 h2_int
  have hinner_ge : ∫ ω, (f (Xk ω) - f xStar) ∂P ≤
      ∫ ω, ⟪Xk ω - xStar, gradEst (Xk ω) (ξk ω)⟫ ∂P := by
    have hinner_eq :
        ∫ ω, ⟪Xk ω - xStar, gradEst (Xk ω) (ξk ω)⟫ ∂P = ∫ ω, ⟪Xk ω - xStar, g (Xk ω)⟫ ∂P := by
      calc ∫ ω, ⟪Xk ω - xStar, gradEst (Xk ω) (ξk ω)⟫ ∂P
          = ∫ p, ⟪p.1 - xStar, gradEst p.1 p.2⟫ ∂(P.map (fun ω ↦ (Xk ω, ξk ω))) := by
            rw [integral_map hprod_meas.aemeasurable hFin_sm.aestronglyMeasurable]
        _ = ∫ p, ⟪p.1 - xStar, gradEst p.1 p.2⟫ ∂((P.map Xk).prod μ₀) := by rw [hmap_eq]
        _ = ∫ y, (∫ u, ⟪y - xStar, gradEst y u⟫ ∂μ₀) ∂(P.map Xk) := integral_prod _ hFin_prod_int
        _ = ∫ y, ⟪y - xStar, g y⟫ ∂(P.map Xk) := by
            refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_); dsimp only
            rw [integral_inner (𝕜 := ℝ) ((hABC.memLp y).integrable one_le_two) (y - xStar),
              hABC.integral_eq y]
        _ = ∫ ω, ⟪Xk ω - xStar, g (Xk ω)⟫ ∂P :=
            integral_map hXk_meas.aemeasurable
              ((continuous_id.sub continuous_const).measurable.stronglyMeasurable.inner
                hf.continuous_grad.stronglyMeasurable).aestronglyMeasurable
    have hg_L2 : MemLp (fun ω ↦ g (Xk ω)) 2 P := by
      have hbd : MemLp (fun ω ↦ ‖g 0‖ + L * ‖Xk ω‖) 2 P :=
        (memLp_const ‖g 0‖).add (hXk_L2.norm.const_mul L)
      refine hbd.mono' (hf.continuous_grad.comp_aestronglyMeasurable hXk_L2.aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ ?_)
      have hlip := hf.lipschitz (Xk ω) 0; rw [sub_zero] at hlip
      linarith [norm_le_insert' (g (Xk ω)) (g 0)]
    rw [hinner_eq]
    refine integral_mono ((integrable_comp_of_hasLipschitzGrad hf hXk_L2).sub (integrable_const _))
      (integrable_inner_of_memLp hXsub_L2 hg_L2) fun ω ↦ ?_
    have hsupp := hconv.add_inner_le_of_hasFDerivAt (hf.hasFDerivAt (Xk ω)) xStar
    have hin : ⟪g (Xk ω), xStar - Xk ω⟫ = -⟪Xk ω - xStar, g (Xk ω)⟫ := by
      rw [real_inner_comm, ← inner_neg_left, neg_sub]
    linarith
  have hFsq_sm : StronglyMeasurable (fun p : EuclideanSpace ℝ ι × Ω₀ ↦ ‖gradEst p.1 p.2‖ ^ 2) :=
    hG_sm.norm.pow 2
  have hFsq_prod_int : Integrable
      (fun p : EuclideanSpace ℝ ι × Ω₀ ↦ ‖gradEst p.1 p.2‖ ^ 2) ((P.map Xk).prod μ₀) :=
    hmap_eq ▸ (integrable_map_measure hFsq_sm.aestronglyMeasurable hprod_meas.aemeasurable).2 h3_int
  have hsm_y : StronglyMeasurable (fun y : EuclideanSpace ℝ ι ↦ 2 * A * (f y - f xStar)) :=
    ((hf.continuous.sub continuous_const).const_mul (2 * A)).stronglyMeasurable
  have hfx_map_int : Integrable (fun y : EuclideanSpace ℝ ι ↦ 2 * A * (f y - f xStar)) (P.map Xk) :=
    (integrable_map_measure hsm_y.aestronglyMeasurable hXk_meas.aemeasurable).2
      (((integrable_comp_of_hasLipschitzGrad hf hXk_L2).sub (integrable_const _)).const_mul (2 * A))
  have hGsq_le : ∫ ω, ‖gradEst (Xk ω) (ξk ω)‖ ^ 2 ∂P ≤ 2 * A * ∫ ω, (f (Xk ω) - f xStar) ∂P := by
    calc ∫ ω, ‖gradEst (Xk ω) (ξk ω)‖ ^ 2 ∂P
        = ∫ p, ‖gradEst p.1 p.2‖ ^ 2 ∂(P.map (fun ω ↦ (Xk ω, ξk ω))) := by
          rw [integral_map hprod_meas.aemeasurable hFsq_sm.aestronglyMeasurable]
      _ = ∫ p, ‖gradEst p.1 p.2‖ ^ 2 ∂((P.map Xk).prod μ₀) := by rw [hmap_eq]
      _ = ∫ y, (∫ u, ‖gradEst y u‖ ^ 2 ∂μ₀) ∂(P.map Xk) := integral_prod _ hFsq_prod_int
      _ ≤ ∫ y, 2 * A * (f y - f xStar) ∂(P.map Xk) :=
          integral_mono hFsq_prod_int.integral_prod_left hfx_map_int fun y ↦ by
            simpa only [zero_mul, add_zero] using hABC.integral_norm_sq_le y
      _ = 2 * A * ∫ ω, (f (Xk ω) - f xStar) ∂P := by
          rw [integral_map hXk_meas.aemeasurable hsm_y.aestronglyMeasurable, integral_const_mul]
  have hΔ_nn : 0 ≤ ∫ ω, (f (Xk ω) - f xStar) ∂P := integral_nonneg fun ω ↦ sub_nonneg.2 (hmin.le _)
  have hquad_coeff : 2 * γ ^ 2 * A ≤ γ := by nlinarith
  have hterm1 := mul_le_mul_of_nonneg_left hinner_ge (by positivity : 0 ≤ 2 * γ)
  have hterm2 := mul_le_mul_of_nonneg_left hGsq_le (sq_nonneg γ)
  nlinarith

/-- **Theorem 5 (`\label{thm:oldConvex}`, `example_paper.tex:950–961`, Khaled & Richtárik 2020)**:
on an arbitrary probability space `(Ω₀, μ₀)`, for any convex, `L`-smooth function `f` with global
minimizer `xStar` and unbiased gradient estimator satisfying
`IsStochasticGradABC f g (f xStar) A 0 0` (`A > 0`), generic SGD with stepsize
`0 < γ ≤ min(1 / (4 A), 1 / (2 L))` satisfies
`𝔼[f(x̄^T) - f(xStar)] ≤ (2 γ (f(x⁰) - f(xStar)) + ‖x⁰ - xStar‖²) / (γ T)`. -/
theorem thm_oldConvex {ι Ω₀ : Type*} [Fintype ι] [MeasurableSpace Ω₀]
    {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀] {L A γ : ℝ} {T : ℕ}
    {f : EuclideanSpace ℝ ι → ℝ} {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {gradEst : EuclideanSpace ℝ ι → Ω₀ → EuclideanSpace ℝ ι} {xStar : EuclideanSpace ℝ ι}
    (hconv : ConvexOn ℝ Set.univ f) (hf : TauCeti.HasLipschitzGrad L f g)
    (hmin : IsGlobalMin f xStar) (hA0 : 0 < A)
    (hABC : Optimization.IsStochasticGradABC f g (f xStar) A 0 0 gradEst μ₀)
    (hG_sm : StronglyMeasurable (Function.uncurry gradEst))
    (hT : 0 < T) (hγ0 : 0 < γ) (hγ : γ ≤ min (1 / (4 * A)) (1 / (2 * L)))
    (x₀ : EuclideanSpace ℝ ι) :
    ∫ ω, (f (sgdErgodicAvg gradEst γ x₀ ω T) - f xStar) ∂skgdTrajectoryMeasure μ₀ ≤
      (2 * γ * (f x₀ - f xStar) + ‖x₀ - xStar‖ ^ 2) / (γ * (T : ℝ)) := by
  suffices hgen : ∀ (P : Measure (ℕ → Ω₀)) [IsProbabilityMeasure P] (ξ : ℕ → (ℕ → Ω₀) → Ω₀),
      (∀ k, Measurable (ξ k)) → (∀ k, P.map (ξ k) = μ₀) → iIndepFun ξ P →
      ∫ ω, (f (((1 : ℝ) / (T : ℝ)) •
          ∑ t ∈ Finset.range T, Optimization.sgdIterates (fun _ ↦ x₀) gradEst γ ξ t ω) -
          f xStar) ∂P ≤
        (2 * γ * (f x₀ - f xStar) + ‖x₀ - xStar‖ ^ 2) / (γ * (T : ℝ)) by
    simp_rw [sgdErgodicAvg_apply]
    rw [skgdTrajectoryMeasure_def]
    exact hgen (Measure.infinitePi fun _ : ℕ ↦ μ₀) (fun k ω' ↦ ω' k)
      (fun k ↦ measurable_pi_apply k) (fun k ↦ Measure.infinitePi_map_eval (fun _ ↦ μ₀) k)
      (iIndepFun_infinitePi (X := fun _ x ↦ x) (fun _ ↦ measurable_id))
  intro P _ ξ hξ_meas hξ_map hξ_indep
  let X : ℕ → (ℕ → Ω₀) → EuclideanSpace ℝ ι := Optimization.sgdIterates (fun _ ↦ x₀) gradEst γ ξ
  have hABC1 := hABC.mono (fun x ↦ hmin.le x) le_rfl zero_le_one le_rfl
  have hL1γ : L * 1 * γ ≤ 1 := by
    rw [mul_one]
    rcases hf.nonneg.eq_or_lt with hL0 | hLpos
    · rw [← hL0, zero_mul]; exact zero_le_one
    · have h2L := (le_div_iff₀ (by positivity : 0 < 2 * L)).1 (hγ.trans (min_le_right _ _))
      linarith [mul_nonneg hLpos.le hγ0.le]
  have hX_L2 : ∀ k, MemLp (X k) 2 P := fun k ↦
    (Optimization.sgdIterates_memLp_and_descent hf hABC1 hG_sm x₀ hξ_meas hξ_map hξ_indep
      hγ0.le hL1γ k).1
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 hT
  have h4Aγ : γ * (4 * A) ≤ 1 :=
    (le_div_iff₀ (by positivity : 0 < 4 * A)).1 (hγ.trans (min_le_left _ _))
  let D : ℕ → ℝ := fun t ↦ ∫ ω, ‖X t ω - xStar‖ ^ 2 ∂P
  let Δ : ℕ → ℝ := fun t ↦ ∫ ω, (f (X t ω) - f xStar) ∂P
  have hrec : ∀ k, γ * Δ k ≤ D k - D (k + 1) := fun k ↦ by
    obtain ⟨hX_meas, hX_indep⟩ := sgdIterates_factor_indep hG_sm x₀ γ hξ_meas hξ_indep k
    simpa only [D, Δ, X, Optimization.sgdIterates_succ] using
      oldConvex_one_step hconv hf hmin hABC hABC1 hG_sm hγ0 h4Aγ hL1γ
        hX_meas (hX_L2 k) (hξ_meas k) (hξ_map k) hX_indep
  have htel : γ * ∑ t ∈ Finset.range T, Δ t ≤ D 0 := by
    have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦ hrec t
    rw [← Finset.mul_sum, Finset.sum_range_sub' D T] at hsum
    linarith [show 0 ≤ D T from integral_nonneg fun _ ↦ sq_nonneg _]
  have hjensen : ∀ ω : ℕ → Ω₀,
      f (((1 : ℝ) / (T : ℝ)) • ∑ t ∈ Finset.range T, X t ω) - f xStar ≤
        ((1 : ℝ) / (T : ℝ)) * ∑ t ∈ Finset.range T, (f (X t ω) - f xStar) := fun ω ↦ by
    have hw_nn : ∀ t ∈ Finset.range T, (0 : ℝ) ≤ (1 : ℝ) / (T : ℝ) := fun _ _ ↦ by positivity
    have hw_sum : ∑ _t ∈ Finset.range T, ((1 : ℝ) / (T : ℝ)) = 1 := by
      simp [mul_inv_cancel₀ hT_pos.ne']
    have hmem : ∀ t ∈ Finset.range T, X t ω ∈ (Set.univ : Set _) := fun _ _ ↦ Set.mem_univ _
    have hc := hconv.map_sum_le hw_nn hw_sum hmem
    simp only [smul_eq_mul, ← Finset.mul_sum, ← Finset.smul_sum] at hc
    have hsub_sum : ((1 : ℝ) / (T : ℝ)) * ∑ t ∈ Finset.range T, (f (X t ω) - f xStar) =
        ((1 : ℝ) / (T : ℝ)) * ∑ t ∈ Finset.range T, f (X t ω) - f xStar := by
      rw [Finset.sum_sub_distrib, mul_sub]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp [hT_pos.ne']
    linarith
  have hint_erg : Integrable
      (fun ω ↦ f (((1 : ℝ) / (T : ℝ)) • ∑ t ∈ Finset.range T, X t ω) - f xStar) P := by
    have hsum_L2 : MemLp (fun ω ↦ ∑ t ∈ Finset.range T, X t ω) 2 P := by
      rw [show (fun ω ↦ ∑ t ∈ Finset.range T, X t ω) = ∑ t ∈ Finset.range T, X t from
        funext fun _ ↦ by simp]
      exact memLp_finsetSum' (Finset.range T) fun t _ ↦ hX_L2 t
    exact (integrable_comp_of_hasLipschitzGrad hf
      (hsum_L2.const_smul ((1 : ℝ) / (T : ℝ)))).sub (integrable_const _)
  have hint_sub : ∀ t ∈ Finset.range T, Integrable (fun ω ↦ f (X t ω) - f xStar) P :=
    fun t _ ↦ (integrable_comp_of_hasLipschitzGrad hf (hX_L2 t)).sub (integrable_const _)
  have hmono_erg :=
    integral_mono hint_erg ((integrable_finsetSum (Finset.range T) hint_sub).const_mul _) hjensen
  rw [integral_const_mul, integral_finsetSum (Finset.range T) hint_sub] at hmono_erg
  have hD0 : D 0 = ‖x₀ - xStar‖ ^ 2 := by
    simp [D, X, Optimization.sgdIterates_zero, integral_const, probReal_univ]
  have hsub0 : 0 ≤ 2 * γ * (f x₀ - f xStar) :=
    mul_nonneg (by positivity) (sub_nonneg.2 (hmin.le x₀))
  have hsum_bound : ((1 : ℝ) / (T : ℝ)) * ∑ t ∈ Finset.range T, Δ t ≤
      (2 * γ * (f x₀ - f xStar) + ‖x₀ - xStar‖ ^ 2) / (γ * (T : ℝ)) := by
    rw [le_div_iff₀ (mul_pos hγ0 hT_pos)]
    have h1 : (((1 : ℝ) / (T : ℝ)) * ∑ t ∈ Finset.range T, Δ t) * (γ * (T : ℝ)) =
        γ * ∑ t ∈ Finset.range T, Δ t := by field_simp [hT_pos.ne']
    linarith
  exact hmono_erg.trans hsum_bound

/-- **Section D.2 rate comparison (`example_paper.tex:962–970`)**:
with `A = L_P` and `γ = 1 / (4 L_P)`, the specialized convex RCD rate
`2 L_P ‖x⁰ - x*‖² / (T + 1)` is bounded above by the generic Theorem 5 rate
`(2 (1 / (4 L_P)) (f(x⁰) - f(x*)) + ‖x⁰ - x*‖²) / ((1 / (4 L_P)) T)`. -/
theorem thm_rcdConvex_le_oldConvex_bound {ι : Type*} [Fintype ι]
    {L_P : ℝ} {T : ℕ} {f : EuclideanSpace ℝ ι → ℝ} {x₀ xStar : EuclideanSpace ℝ ι}
    (hT : 0 < T) (hLP : 0 < L_P) (hf0 : f xStar ≤ f x₀) :
    2 * L_P * ‖x₀ - xStar‖ ^ 2 / ((T : ℝ) + 1) ≤
      (2 * (1 / (4 * L_P)) * (f x₀ - f xStar) + ‖x₀ - xStar‖ ^ 2) /
        ((1 / (4 * L_P)) * (T : ℝ)) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 hT
  rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (T : ℝ) + 1)
    (by positivity : 0 < (1 / (4 * L_P)) * (T : ℝ))]
  have hsub : 0 ≤ f x₀ - f xStar := sub_nonneg.2 hf0
  have hnorm : 0 ≤ ‖x₀ - xStar‖ ^ 2 := sq_nonneg _
  have h1 : (2 * L_P * ‖x₀ - xStar‖ ^ 2) * ((1 / (4 * L_P)) * (T : ℝ)) =
      (1 / 2) * ‖x₀ - xStar‖ ^ 2 * (T : ℝ) := by field_simp [hLP.ne']; ring
  have h2 : (2 * (1 / (4 * L_P)) * (f x₀ - f xStar) + ‖x₀ - xStar‖ ^ 2) * ((T : ℝ) + 1) =
      (1 / (2 * L_P)) * (f x₀ - f xStar) * ((T : ℝ) + 1) +
        ‖x₀ - xStar‖ ^ 2 * (T : ℝ) + ‖x₀ - xStar‖ ^ 2 := by field_simp [hLP.ne']; ring
  rw [h1, h2]
  have hterm1 : 0 ≤ (1 / (2 * L_P)) * (f x₀ - f xStar) * ((T : ℝ) + 1) := by positivity
  have hterm2 : (1 / 2) * ‖x₀ - xStar‖ ^ 2 * (T : ℝ) ≤ ‖x₀ - xStar‖ ^ 2 * (T : ℝ) := by nlinarith
  linarith

end GenericConvex

/-! ### Non-degenerate joint witness -/

section Witness

/-- Non-degenerate joint witness inhabiting `thm_generic_nonconvex`,
`thm_generic_nonconvex_complexity`, and `thm_oldConvex` on `ℝ²` (`ι = Fin 2`) with the uniform
Bernoulli coordinate-sketch estimator over `Ω₀ = Bool` (`A = 2`, `L = 1`, `γ = 1 / 12`, `T = 72`,
`ε = 1`), non-zero initial gradient `∇f(x⁰) = (1, 0) ≠ 0`, and non-trivial atoms
`μ₀ {true} = μ₀ {false} = 1 / 2`. -/
theorem generic_sgd_witness :
    let μ₀ : Measure Bool :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
    let gradEst : EuclideanSpace ℝ (Fin 2) → Bool → EuclideanSpace ℝ (Fin 2) := fun x b ↦
      if b then WithLp.toLp 2 ![2 * x.ofLp 0, 0] else WithLp.toLp 2 ![0, 2 * x.ofLp 1]
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    IsProbabilityMeasure μ₀ ∧
      μ₀ {true} = 1 / 2 ∧
      μ₀ {false} = 1 / 2 ∧
      g x₀ ≠ 0 ∧
      ConvexOn ℝ Set.univ f ∧
      TauCeti.HasLipschitzGrad 1 f g ∧
      IsGlobalMin f 0 ∧
      Optimization.IsStochasticGradABC f g (f 0) 2 0 0 gradEst μ₀ ∧
      StronglyMeasurable (Function.uncurry gradEst) ∧
      (Finset.range 72).inf' (Finset.nonempty_range_iff.2 (by decide))
        (fun t ↦ ∫ ω,
          ‖g (Optimization.sgdIterates (fun _ ↦ x₀) gradEst (1 / 12)
            (fun k ω' ↦ ω' k) t ω)‖ ^ 2
          ∂skgdTrajectoryMeasure μ₀) ≤
        2 * (1 + 1 * (1 / 12 : ℝ) ^ 2 * 2) ^ 72 * (f x₀ - f 0) / ((1 / 12 : ℝ) * 72) ∧
      (Finset.range 72).inf' (Finset.nonempty_range_iff.2 (by decide))
        (fun t ↦ ∫ ω,
          ‖g (Optimization.sgdIterates (fun _ ↦ x₀) gradEst (1 / 12)
            (fun k ω' ↦ ω' k) t ω)‖ ^ 2
          ∂skgdTrajectoryMeasure μ₀) ≤ 1 ∧
      ∫ ω, (f (sgdErgodicAvg gradEst (1 / 12) x₀ ω 72) - f 0) ∂skgdTrajectoryMeasure μ₀ ≤
        (2 * (1 / 12 : ℝ) * (f x₀ - f 0) + ‖x₀ - 0‖ ^ 2) / ((1 / 12 : ℝ) * 72) := by
  intro μ₀ f g gradEst x₀
  have hprob : IsProbabilityMeasure μ₀ := ⟨by
    simp only [μ₀, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1⟩
  have hgx₀ : g x₀ ≠ 0 := fun h0 ↦ by
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h0
    simp [g, x₀] at hcoord
  have hf : TauCeti.HasLipschitzGrad 1 f g := by
    simpa [f, g] using (TauCeti.hasLipschitzGrad_half_norm_sq (E := EuclideanSpace ℝ (Fin 2)))
  have hconv : ConvexOn ℝ Set.univ f := by
    simpa [f, div_eq_inv_mul] using
      (((convexOn_norm convex_univ).pow (fun _ _ ↦ norm_nonneg _) 2).smul
        (by norm_num : (0 : ℝ) ≤ 1 / 2))
  have hmin : IsGlobalMin f 0 := by
    rw [isGlobalMin_iff]; intro y _
    simp only [f, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
    exact div_nonneg (sq_nonneg _) (by norm_num)
  have hG_sm : StronglyMeasurable (Function.uncurry gradEst) := by
    have hcoord : ∀ j : Fin 2, Continuous
        (fun q : EuclideanSpace ℝ (Fin 2) × Bool ↦ (q.1).ofLp j) := fun j ↦
      (continuous_apply j).comp ((EuclideanSpace.equiv (Fin 2) ℝ).continuous.comp continuous_fst)
    have ht : Continuous
        (fun q : EuclideanSpace ℝ (Fin 2) × Bool ↦ WithLp.toLp 2 ![2 * q.1.ofLp 0, 0]) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i ↦ by
        fin_cases i <;> [exact continuous_const.mul (hcoord 0); exact continuous_const])
    have hf' : Continuous
        (fun q : EuclideanSpace ℝ (Fin 2) × Bool ↦ WithLp.toLp 2 ![0, 2 * q.1.ofLp 1]) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i ↦ by
        fin_cases i <;> [exact continuous_const; exact continuous_const.mul (hcoord 1)])
    exact ht.stronglyMeasurable.ite ((measurableSet_singleton true).preimage measurable_snd)
      hf'.stronglyMeasurable
  have hABC : Optimization.IsStochasticGradABC f g (f 0) 2 0 0 gradEst μ₀ := by
    rw [Optimization.isStochasticGradABC_iff]
    refine ⟨by norm_num, le_rfl, le_rfl, ?_, ?_, ?_⟩
    · intro x
      obtain ⟨C, hC⟩ := (Set.finite_range fun b : Bool ↦ ‖gradEst x b‖).bddAbove
      exact MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable (max C 0)
        (Eventually.of_forall fun b ↦ (hC ⟨b, rfl⟩).trans (le_max_left C 0))
    · intro x
      rw [show (∫ b, gradEst x b ∂μ₀) = ∫ b, gradEst x b ∂((1 / 2 : ℝ≥0∞) • Measure.dirac true +
          (1 / 2 : ℝ≥0∞) • Measure.dirac false) from rfl,
        integral_add_measure ((integrable_dirac (by simp)).smul_measure (by norm_num))
          ((integrable_dirac (by simp)).smul_measure (by norm_num)),
        integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
      ext i; fin_cases i <;> simp [gradEst, g]
    · intro x
      have hnt : ‖gradEst x true‖ ^ 2 = 4 * x.ofLp 0 ^ 2 := by
        simp [gradEst, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; ring
      have hnf : ‖gradEst x false‖ ^ 2 = 4 * x.ofLp 1 ^ 2 := by
        simp [gradEst, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; ring
      have hfx : f x - f 0 = (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) / 2 := by
        simp [f, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      rw [show (∫ b, ‖gradEst x b‖ ^ 2 ∂μ₀) =
          ∫ b, ‖gradEst x b‖ ^ 2 ∂((1 / 2 : ℝ≥0∞) • Measure.dirac true +
            (1 / 2 : ℝ≥0∞) • Measure.dirac false) from rfl,
        integral_add_measure ((integrable_dirac (by simp)).smul_measure (by norm_num))
          ((integrable_dirac (by simp)).smul_measure (by norm_num)),
        integral_smul_measure, integral_smul_measure,
        integral_dirac, integral_dirac, hnt, hnf, hfx]
      simp [smul_eq_mul]; linarith
  have hγ_eq : (1 / 12 : ℝ) = 1 / Real.sqrt (1 * 2 * ((72 : ℕ) : ℝ)) := by
    rw [show (1 : ℝ) * 2 * ((72 : ℕ) : ℝ) = 12 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hT_large : 144 * (f x₀ - f 0) ^ 2 * 1 * 2 / (1 : ℝ) ^ 2 ≤ ((72 : ℕ) : ℝ) := by
    rw [show f x₀ - f 0 = 1 / 2 by simp [f, x₀, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]]
    norm_num
  refine ⟨hprob, by simp [μ₀], by simp [μ₀], hgx₀, hconv, hf, hmin, hABC, hG_sm, ?_, ?_, ?_⟩
  · exact thm_generic_nonconvex hf hmin.isLowerBounded hABC hG_sm (by decide) (by norm_num) x₀
  · exact thm_generic_nonconvex_complexity hf hmin.isLowerBounded hABC hG_sm
      (by norm_num) (by decide) (by norm_num) (by norm_num) hγ_eq hT_large
  · exact thm_oldConvex hconv hf hmin (by norm_num) hABC hG_sm (by decide) (by norm_num)
      (by norm_num) x₀

end Witness

end Papers.arxiv_2306_03626

end
