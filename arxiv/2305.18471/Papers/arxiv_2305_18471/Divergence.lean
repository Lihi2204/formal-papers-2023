module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bohan Wang, Huishuai Zhang, Zhi-Ming Ma,
   Wei Chen, "Convergence of AdaGrad for Non-convex Objectives: Simple Proofs and Relaxed
   Assumptions", arXiv:2305.18471 (v1), https://arxiv.org/abs/2305.18471. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18471.DivergenceCoord
public import Papers.arxiv_2305_18471.DivergenceNorm

/-!
# Theorem 5: Divergence of AdaGrad and AdaGrad-Norm on `(L₀, L₁)`-Smooth Objectives

Exports the complete formalization of Theorem 5 (`Main_Results.tex:422–425`,
`Appendix.tex:635–680`) from `arXiv:2305.18471v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):
- From `DivergenceCoord`: `exists_adaGrad_diverges_of_uniform_gt`,
  `exists_adaGrad_diverges_one_of_gt`, and `exists_adaGrad_diverges_of_gt`.
- From `DivergenceNorm`: `exists_adaGradNorm_diverges_of_pos_gt`,
  `exists_adaGradNorm_diverges_one_of_gt`, and `exists_adaGradNorm_diverges_of_gt`.
- Below: simultaneous Theorem 5 statements for both algorithms and non-convergence corollaries
  showing `‖∇f(w_t)‖` fails to converge to `0` (or any finite limit).
-/

public section

namespace Papers.arxiv_2305_18471

open Filter
open scoped Topology

/-- Simultaneous Theorem 5 (`Main_Results.tex:422–425`, `Appendix.tex:635–680`): for every
dimension `d ≥ 2`, `L₀ ≥ 0`, `L₁ > 0`, and learning rate `η > 9 * √5 / (2 * L₁)`, both
coordinatewise AdaGrad (`detAdaGradIter`) and AdaGrad-Norm (`detAdaGradNormIter`) admit
lower-bounded `(L₀, L₁)`-smooth objectives, initializations, and positive initial conditioners
on which the gradient norm diverges to `+∞`. -/
theorem exists_adaGrad_and_adaGradNorm_diverges_of_gt {d : ℕ} (hd : 2 ≤ d) {L₀ L₁ η : ℝ}
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 < L₁) (hη : 9 * Real.sqrt 5 / (2 * L₁) < η) :
    (∃ (f : EuclideanSpace ℝ (Fin d) → ℝ) (w₁ ν₀ : EuclideanSpace ℝ (Fin d)),
      (∀ l, 0 < ν₀.ofLp l) ∧ IsLowerBoundedBy 0 f ∧ IsL0L1Smooth L₀ L₁ f ∧
        DivergesGradNorm f (detAdaGradIter f η w₁ ν₀)) ∧
    (∃ (f : EuclideanSpace ℝ (Fin d) → ℝ) (w₁ : EuclideanSpace ℝ (Fin d)) (ν₀ : ℝ),
      0 < ν₀ ∧ IsLowerBoundedBy 0 f ∧ IsL0L1Smooth L₀ L₁ f ∧
        DivergesGradNorm f (detAdaGradNormIter f η w₁ ν₀)) :=
  ⟨exists_adaGrad_diverges_of_gt hd hL₀ hL₁ hη,
   exists_adaGradNorm_diverges_of_gt hd hL₀ hL₁ hη⟩

/-- Simultaneous Theorem 5 (`Main_Results.tex:422–425`, `Appendix.tex:635–680`) with fixed unit
initial conditioners (`ν₀ = (1, …, 1)` for coordinatewise AdaGrad and `ν₀ = 1` for AdaGrad-Norm).
-/
theorem exists_adaGrad_and_adaGradNorm_diverges_one_of_gt {d : ℕ} (hd : 2 ≤ d) {L₀ L₁ η : ℝ}
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 < L₁) (hη : 9 * Real.sqrt 5 / (2 * L₁) < η) :
    (∃ (f : EuclideanSpace ℝ (Fin d) → ℝ) (w₁ : EuclideanSpace ℝ (Fin d)),
      IsLowerBoundedBy 0 f ∧ IsL0L1Smooth L₀ L₁ f ∧
        DivergesGradNorm f (detAdaGradIter f η w₁ (WithLp.toLp 2 (fun _ ↦ 1)))) ∧
    (∃ (f : EuclideanSpace ℝ (Fin d) → ℝ) (w₁ : EuclideanSpace ℝ (Fin d)),
      IsLowerBoundedBy 0 f ∧ IsL0L1Smooth L₀ L₁ f ∧
        DivergesGradNorm f (detAdaGradNormIter f η w₁ 1)) :=
  ⟨exists_adaGrad_diverges_one_of_gt hd hL₀ hL₁ hη,
   exists_adaGradNorm_diverges_one_of_gt hd hL₀ hL₁ hη⟩

/-- Gradient-norm divergence (`‖∇f(w_t)‖ → +∞`) precludes convergence of `‖∇f(w_t)‖` to any
finite limit `c : ℝ`. -/
theorem not_tendsto_nhds_of_divergesGradNorm {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {w : ℕ → EuclideanSpace ℝ (Fin d)} (hdiv : DivergesGradNorm f w) (c : ℝ) :
    ¬ Tendsto (fun t ↦ ‖gradient f (w t)‖) atTop (𝓝 c) := by
  intro htend
  rw [divergesGradNorm_iff, Filter.tendsto_atTop] at hdiv
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hdiv (c + 1))
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp htend 1 zero_lt_one
  have h1 := hN₁ (max N₁ N₂) (le_max_left _ _)
  have h2 := hN₂ (max N₁ N₂) (le_max_right _ _)
  rw [Real.dist_eq, abs_lt] at h2
  linarith

/-- Gradient-norm divergence precludes convergence of `‖∇f(w_t)‖` or `‖∇f(w_t)‖²` to `0`. -/
theorem not_tendsto_zero_of_divergesGradNorm {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {w : ℕ → EuclideanSpace ℝ (Fin d)} (hdiv : DivergesGradNorm f w) :
    ¬ Tendsto (fun t ↦ ‖gradient f (w t)‖) atTop (𝓝 0) ∧
    ¬ Tendsto (fun t ↦ ‖gradient f (w t)‖ ^ 2) atTop (𝓝 0) := by
  refine ⟨not_tendsto_nhds_of_divergesGradNorm hdiv 0, fun hsq ↦ ?_⟩
  rw [divergesGradNorm_iff, Filter.tendsto_atTop] at hdiv
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hdiv 1)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hsq 1 zero_lt_one
  have h1 := hN₁ (max N₁ N₂) (le_max_left _ _)
  have h2 := hN₂ (max N₁ N₂) (le_max_right _ _)
  rw [Real.dist_eq, sub_zero, abs_lt] at h2
  nlinarith

/-- Non-convergence corollary of Theorem 5 for coordinatewise AdaGrad (`Main_Results.tex:422–425`):
when `η > 9 * √5 / (2 * L₁)`, there exists a lower-bounded `(L₀, L₁)`-smooth objective on which
the gradient norm fails to converge to `0` (or to any finite limit). -/
theorem exists_adaGrad_not_converges_of_gt {d : ℕ} (hd : 2 ≤ d) {L₀ L₁ η : ℝ}
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 < L₁) (hη : 9 * Real.sqrt 5 / (2 * L₁) < η) :
    ∃ (f : EuclideanSpace ℝ (Fin d) → ℝ) (w₁ ν₀ : EuclideanSpace ℝ (Fin d)),
      (∀ l, 0 < ν₀.ofLp l) ∧ IsLowerBoundedBy 0 f ∧ IsL0L1Smooth L₀ L₁ f ∧
        ∀ c : ℝ, ¬ Tendsto (fun t ↦ ‖gradient f (detAdaGradIter f η w₁ ν₀ t)‖) atTop (𝓝 c) := by
  obtain ⟨f, w₁, ν₀, hν₀, hlb, hsm, hdiv⟩ := exists_adaGrad_diverges_of_gt hd hL₀ hL₁ hη
  exact ⟨f, w₁, ν₀, hν₀, hlb, hsm, not_tendsto_nhds_of_divergesGradNorm hdiv⟩

/-- Non-convergence corollary of Theorem 5 for AdaGrad-Norm (`Appendix.tex:635–680`): when
`η > 9 * √5 / (2 * L₁)`, there exists a lower-bounded `(L₀, L₁)`-smooth objective on which the
gradient norm fails to converge to `0` (or to any finite limit). -/
theorem exists_adaGradNorm_not_converges_of_gt {d : ℕ} (hd : 2 ≤ d) {L₀ L₁ η : ℝ}
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 < L₁) (hη : 9 * Real.sqrt 5 / (2 * L₁) < η) :
    ∃ (f : EuclideanSpace ℝ (Fin d) → ℝ) (w₁ : EuclideanSpace ℝ (Fin d)) (ν₀ : ℝ),
      0 < ν₀ ∧ IsLowerBoundedBy 0 f ∧ IsL0L1Smooth L₀ L₁ f ∧
        ∀ c : ℝ, ¬ Tendsto (fun t ↦ ‖gradient f (detAdaGradNormIter f η w₁ ν₀ t)‖) atTop (𝓝 c) := by
  obtain ⟨f, w₁, ν₀, hν₀, hlb, hsm, hdiv⟩ := exists_adaGradNorm_diverges_of_gt hd hL₀ hL₁ hη
  exact ⟨f, w₁, ν₀, hν₀, hlb, hsm, not_tendsto_nhds_of_divergesGradNorm hdiv⟩

end Papers.arxiv_2305_18471
