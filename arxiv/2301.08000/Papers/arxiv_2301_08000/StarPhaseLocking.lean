module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Miranda, Mattia Frasca, Ernesto
   Estrada, "Topologically-induced suppression of explosive synchronization", arXiv:2301.08000
   (v2), https://arxiv.org/abs/2301.08000, DOI: https://doi.org/10.1063/5.0142418. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2301_08000.Model
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Phase-Locked States and Critical Coupling on Star Graphs

This module formalizes Theorems III.1 and III.2 of Miranda, Frasca, and Estrada
(`arXiv:2301.08000v2`,
Section III): the rotating-frame Kuramoto equations on a star graph `SimpleGraph.starGraph c`, the
exact synchronized angular speed `Ω`, the closed-form locked phases `sin(ϕ_c)` and `cos(ϕ_j)`,
and the backward critical coupling threshold `σ_c`.

## Main declarations

* `Papers.arxiv_2301_08000.star_rotating_frame_hub_deriv` and
  `Papers.arxiv_2301_08000.star_rotating_frame_leaf_deriv`: rotating-frame ODEs `(3.3)` and `(3.4)`
  (`eq:hub`, `eq:leaf`) on `SimpleGraph.starGraph c`.
* `Papers.arxiv_2301_08000.starFinalAngularSpeed` and
  `Papers.arxiv_2301_08000.star_synchronized_final_angular_speed`: Theorem III.2
  (`teor:finalspeed`, Eq. `(3.5)`) giving
  `Ω = ((n-1)^{α+1} + (n-1)^{1-α}) / ((n-1)^α + (n-1)^{1-α})`, together with specializations,
  ordering (`starFinalAngularSpeed_ordering`), and large-star limits
  (`starFinalAngularSpeed_classical_tendsto`, `starFinalAngularSpeed_hubsRepelling_tendsto`,
  `starFinalAngularSpeed_hubsAttracting_linear`).
* `Papers.arxiv_2301_08000.starCriticalCoupling`,
  `Papers.arxiv_2301_08000.exists_aligned_rotating_frame_shift`,
  `Papers.arxiv_2301_08000.star_phase_locked_analytic`,
  `Papers.arxiv_2301_08000.star_phase_locked_exists_of_ge`, and
  `Papers.arxiv_2301_08000.star_phase_locked_exists_iff`: Theorem III.1 (`teor:analytic`,
  Eqs. `(3.1)`–`(3.2)`), proving WLOG rotational gauge alignment, the closed-form expressions for
  `sin(ϕ_c)` and `cos(ϕ_j)` (with the corrected `- (ω_j - Ω) sin(ϕ_c)` sign), and the exact
  necessity-and-sufficiency characterization `σ_c ≤ σ`.
* `Papers.arxiv_2301_08000.starExample_final_angular_speed` and
  `Papers.arxiv_2301_08000.starExample_analytic`: explicit non-degenerate phase-locked
  solution on `SimpleGraph.starGraph (0 : Fin 3)` instantiating both Theorems III.1 and III.2.

## Source correspondence

* Section III (`DraftCayley.tex`): Theorem III.1 (`teor:analytic`, Eqs. `(3.1)`–`(3.4)`) and
  Theorem III.2 (`teor:finalspeed`, Eq. `(3.5)`).
* Section IV.A (`DraftCayley.tex`): closed-form specializations, comparison, and asymptotic scaling
  of `Ω` for classical (`α = 0`), hubs-attracting (`α = 1`), and hubs-repelling (`α = -1`)
  Laplacians.
* See `README.md#formalization-notes` for the sign repair in Eq. `(3.1)` (`eqs:star`) and the
  intermediate proof prefactor typo in Theorem III.2.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2301_08000

section StarGeometry

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma starGraph_neighborFinset_center (c : V) :
    (starGraph c).neighborFinset c = Finset.univ.erase c := by
  ext j
  simp [SimpleGraph.mem_neighborFinset, SimpleGraph.starGraph_adj, ne_comm]

private lemma starGraph_neighborFinset_leaf {c j : V} (hj : j ≠ c) :
    (starGraph c).neighborFinset j = {c} := by
  ext x
  simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.starGraph_adj, Finset.mem_singleton]
  grind

private lemma starGraph_degree_center_real (c : V) (hn : 1 ≤ Fintype.card V) :
    ((starGraph c).degree c : ℝ) = (Fintype.card V : ℝ) - 1 := by
  rw [SimpleGraph.degree_starGraph_center, Nat.cast_sub hn, Nat.cast_one]

private lemma starGraph_degree_leaf_real {c j : V} (hj : j ≠ c) :
    ((starGraph c).degree j : ℝ) = 1 := by
  rw [SimpleGraph.degree_starGraph_of_ne_center hj, Nat.cast_one]

private lemma starGraph_leaf_div_center_rpow {c j : V} (hj : j ≠ c) (hn : 2 ≤ Fintype.card V)
    (α : ℝ) :
    (((starGraph c).degree j : ℝ) / ((starGraph c).degree c : ℝ)) ^ α =
      ((Fintype.card V : ℝ) - 1) ^ (-α) := by
  have hn1 : (0 : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card V := Nat.ofNat_le_cast.mpr hn
    linarith
  rw [starGraph_degree_leaf_real hj, starGraph_degree_center_real c (by omega),
    one_div, Real.inv_rpow hn1, ← Real.rpow_neg hn1]

private lemma starGraph_center_div_leaf_rpow {c j : V} (hj : j ≠ c) (hn : 1 ≤ Fintype.card V)
    (α : ℝ) :
    (((starGraph c).degree c : ℝ) / ((starGraph c).degree j : ℝ)) ^ α =
      ((Fintype.card V : ℝ) - 1) ^ α := by
  rw [starGraph_degree_center_real c hn, starGraph_degree_leaf_real hj, div_one]

end StarGeometry

section RotatingFrame

private lemma hasDerivAt_rotating_frame {V : Type*} {θ : ℝ → V → ℝ} {Ω v t : ℝ} {i : V}
    (hθ : HasDerivAt (fun s ↦ θ s i) v t) :
    HasDerivAt (fun s ↦ θ s i - Ω * s) (v - Ω) t := by
  have hlin : HasDerivAt (fun s ↦ Ω * s) Ω t := by
    simpa using (hasDerivAt_id t).const_mul Ω
  exact hθ.sub hlin

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Rotating-frame differential equation (Eq. `3.3`, `eq:hub`) for the central node `c` of
`starGraph c`. -/
theorem star_rotating_frame_hub_deriv {c : V} (hn : 2 ≤ Fintype.card V) {α σ Ω : ℝ}
    {ω : V → ℝ} {θ : ℝ → V → ℝ} (hsol : IsKuramotoSolution (starGraph c) α σ ω θ) (t : ℝ) :
    HasDerivAt (fun s ↦ θ s c - Ω * s)
      (ω c - Ω + σ * ∑ j ∈ Finset.univ.erase c,
        ((Fintype.card V : ℝ) - 1) ^ (-α) *
          Real.sin ((θ t j - Ω * t) - (θ t c - Ω * t))) t := by
  have h0 := hasDerivAt_rotating_frame (Ω := Ω) ((isKuramotoSolution_iff ..).mp hsol t c)
  convert h0 using 1
  rw [kuramotoRHS_eq_sum_neighbors, starGraph_neighborFinset_center]
  have hsum :
      ∑ j ∈ Finset.univ.erase c,
        (((starGraph c).degree j : ℝ) / ((starGraph c).degree c : ℝ)) ^ α *
          Real.sin (θ t j - θ t c) =
      ∑ j ∈ Finset.univ.erase c,
        ((Fintype.card V : ℝ) - 1) ^ (-α) *
          Real.sin ((θ t j - Ω * t) - (θ t c - Ω * t)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjne : j ≠ c := Finset.ne_of_mem_erase hj
    rw [starGraph_leaf_div_center_rpow hjne hn α]
    have hdiff : θ t j - θ t c = (θ t j - Ω * t) - (θ t c - Ω * t) := by ring
    rw [hdiff]
  rw [hsum]
  ring

/-- Rotating-frame differential equation (Eq. `3.4`, `eq:leaf`) for a leaf `j ≠ c` of
`starGraph c`. -/
theorem star_rotating_frame_leaf_deriv {c j : V} (hj : j ≠ c) (hn : 1 ≤ Fintype.card V)
    {α σ Ω : ℝ} {ω : V → ℝ} {θ : ℝ → V → ℝ}
    (hsol : IsKuramotoSolution (starGraph c) α σ ω θ) (t : ℝ) :
    HasDerivAt (fun s ↦ θ s j - Ω * s)
      (ω j - Ω + σ * ((Fintype.card V : ℝ) - 1) ^ α *
        Real.sin ((θ t c - Ω * t) - (θ t j - Ω * t))) t := by
  have h0 := hasDerivAt_rotating_frame (Ω := Ω) ((isKuramotoSolution_iff ..).mp hsol t j)
  convert h0 using 1
  rw [kuramotoRHS_eq_sum_neighbors, starGraph_neighborFinset_leaf hj, Finset.sum_singleton,
    starGraph_center_div_leaf_rpow hj hn α]
  have hdiff : θ t c - θ t j = (θ t c - Ω * t) - (θ t j - Ω * t) := by ring
  rw [hdiff]
  ring

end RotatingFrame

section FinalAngularSpeed

/-- Closed-form synchronized angular speed `Ω` on an `n`-vertex star graph with bias `α`
(Theorem III.2, Eq. `3.5` of `arXiv:2301.08000v2`):
`((n - 1)^{α + 1} + (n - 1)^{1 - α}) / ((n - 1)^α + (n - 1)^{1 - α})`. -/
noncomputable def starFinalAngularSpeed (n : ℕ) (α : ℝ) : ℝ :=
  (((n : ℝ) - 1) ^ (α + 1) + ((n : ℝ) - 1) ^ (1 - α)) /
    (((n : ℝ) - 1) ^ α + ((n : ℝ) - 1) ^ (1 - α))

/-- Unfolding lemma for `starFinalAngularSpeed`. -/
theorem starFinalAngularSpeed_def (n : ℕ) (α : ℝ) :
    starFinalAngularSpeed n α =
      (((n : ℝ) - 1) ^ (α + 1) + ((n : ℝ) - 1) ^ (1 - α)) /
        (((n : ℝ) - 1) ^ α + ((n : ℝ) - 1) ^ (1 - α)) := by
  rw [starFinalAngularSpeed]

/-- Theorem III.2 (`teor:finalspeed`, Eq. `3.5` of `arXiv:2301.08000v2`):
In a phase-locked rotating-frame solution `θ_i(t) = Ω t + ϕ_i` on a star graph with `n ≥ 2`
vertices and frequency-degree correlation `ω_i = k_i`, the synchronized angular speed `Ω` equals
`starFinalAngularSpeed n α`. -/
theorem star_synchronized_final_angular_speed {V : Type*} [Fintype V] [DecidableEq V]
    {c : V} (hn : 2 ≤ Fintype.card V) {α σ Ω : ℝ} {ϕ : V → ℝ} {θ : ℝ → V → ℝ}
    (hsol : IsKuramotoSolution (starGraph c) α σ (degreeFrequency (starGraph c)) θ)
    (hrot : IsRotatingFrameState Ω ϕ θ) :
    Ω = starFinalAngularSpeed (Fintype.card V) α := by
  have hrot' := (isRotatingFrameState_iff ..).mp hrot
  set n : ℕ := Fintype.card V
  have hnReal : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hmPos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hconst : ∀ i : V, (fun s ↦ θ s i - Ω * s) = fun _ ↦ ϕ i := by
    intro i
    ext s
    rw [hrot' s i]
    ring
  have hhub0 :
      ((n : ℝ) - 1) - Ω + σ * ∑ j ∈ Finset.univ.erase c,
        ((n : ℝ) - 1) ^ (-α) * Real.sin (ϕ j - ϕ c) = 0 := by
    have hd := star_rotating_frame_hub_deriv (c := c) (Ω := Ω) hn hsol 0
    rw [hconst c] at hd
    have hval := hd.unique (hasDerivAt_const (0 : ℝ) (ϕ c))
    simpa [degreeFrequency_apply, starGraph_degree_center_real c (by omega), hrot' 0] using hval
  have hleaf0 : ∀ j ∈ Finset.univ.erase c,
      1 - Ω + σ * ((n : ℝ) - 1) ^ α * Real.sin (ϕ c - ϕ j) = 0 := by
    intro j hj
    have hjne : j ≠ c := Finset.ne_of_mem_erase hj
    have hd := star_rotating_frame_leaf_deriv (c := c) (Ω := Ω) hjne (by omega) hsol 0
    rw [hconst j] at hd
    have hval := hd.unique (hasDerivAt_const (0 : ℝ) (ϕ j))
    simpa [degreeFrequency_apply, starGraph_degree_leaf_real hjne, hrot' 0] using hval
  have hweightHub :
      ((n : ℝ) - 1) ^ α * (((n : ℝ) - 1) - Ω) +
        σ * ∑ j ∈ Finset.univ.erase c, Real.sin (ϕ j - ϕ c) = 0 := by
    have hmul := congrArg (((n : ℝ) - 1) ^ α * ·) hhub0
    simp only [mul_zero, mul_add] at hmul
    have hsum :
        ((n : ℝ) - 1) ^ α *
          (σ * ∑ j ∈ Finset.univ.erase c, ((n : ℝ) - 1) ^ (-α) * Real.sin (ϕ j - ϕ c)) =
        σ * ∑ j ∈ Finset.univ.erase c, Real.sin (ϕ j - ϕ c) := by
      rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hpow : ((n : ℝ) - 1) ^ α * ((n : ℝ) - 1) ^ (-α) = 1 := by
        rw [← Real.rpow_add hmPos, add_neg_cancel, Real.rpow_zero]
      linear_combination σ * Real.sin (ϕ j - ϕ c) * hpow
    linarith [hmul, hsum]
  have hweightLeaves :
      ((n : ℝ) - 1) * (((n : ℝ) - 1) ^ (-α) * (1 - Ω)) +
        σ * ∑ j ∈ Finset.univ.erase c, Real.sin (ϕ c - ϕ j) = 0 := by
    have hsum0 : ∑ j ∈ Finset.univ.erase c,
        (((n : ℝ) - 1) ^ (-α) * (1 - Ω) +
          ((n : ℝ) - 1) ^ (-α) * (σ * ((n : ℝ) - 1) ^ α * Real.sin (ϕ c - ϕ j))) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have h := congrArg (((n : ℝ) - 1) ^ (-α) * ·) (hleaf0 j hj)
        simpa [mul_add] using h
    rw [Finset.sum_add_distrib] at hsum0
    have hcardErase : ((Finset.univ.erase c).card : ℝ) = (n : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ,
        Nat.cast_sub (by omega), Nat.cast_one]
    have hfirst :
        ∑ _j ∈ Finset.univ.erase c, ((n : ℝ) - 1) ^ (-α) * (1 - Ω) =
          ((n : ℝ) - 1) * (((n : ℝ) - 1) ^ (-α) * (1 - Ω)) := by
      rw [Finset.sum_const, nsmul_eq_mul, hcardErase]
    have hsecond :
        ∑ j ∈ Finset.univ.erase c,
          ((n : ℝ) - 1) ^ (-α) * (σ * ((n : ℝ) - 1) ^ α * Real.sin (ϕ c - ϕ j)) =
        σ * ∑ j ∈ Finset.univ.erase c, Real.sin (ϕ c - ϕ j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hpow : ((n : ℝ) - 1) ^ (-α) * ((n : ℝ) - 1) ^ α = 1 := by
        rw [← Real.rpow_add hmPos, neg_add_cancel, Real.rpow_zero]
      linear_combination σ * Real.sin (ϕ c - ϕ j) * hpow
    linarith [hsum0, hfirst, hsecond]
  have hsinCancel :
      (∑ j ∈ Finset.univ.erase c, Real.sin (ϕ j - ϕ c)) +
        (∑ j ∈ Finset.univ.erase c, Real.sin (ϕ c - ϕ j)) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [show ϕ j - ϕ c = -(ϕ c - ϕ j) by ring, Real.sin_neg, neg_add_cancel]
  have hlin :
      ((n : ℝ) - 1) ^ α * (((n : ℝ) - 1) - Ω) +
        ((n : ℝ) - 1) * (((n : ℝ) - 1) ^ (-α) * (1 - Ω)) = 0 := by
    linear_combination hweightHub + hweightLeaves - σ * hsinCancel
  have hpow1 : ((n : ℝ) - 1) ^ α * ((n : ℝ) - 1) = ((n : ℝ) - 1) ^ (α + 1) := by
    conv_lhs => rhs; rw [← Real.rpow_one ((n : ℝ) - 1)]
    rw [← Real.rpow_add hmPos]
  have hpow2 : ((n : ℝ) - 1) * ((n : ℝ) - 1) ^ (-α) = ((n : ℝ) - 1) ^ (1 - α) := by
    conv_lhs => lhs; rw [← Real.rpow_one ((n : ℝ) - 1)]
    rw [← Real.rpow_add hmPos, ← sub_eq_add_neg]
  have hdenPos : (0 : ℝ) < ((n : ℝ) - 1) ^ α + ((n : ℝ) - 1) ^ (1 - α) :=
    add_pos (Real.rpow_pos_of_pos hmPos _) (Real.rpow_pos_of_pos hmPos _)
  rw [starFinalAngularSpeed_def, eq_div_iff hdenPos.ne']
  linear_combination -hlin + hpow1 + hpow2 - Ω * hpow2

/-- Classical Laplacian (`α = 0`) star angular speed: `Ω_c = 2 (n - 1) / n`. -/
theorem starFinalAngularSpeed_classical {n : ℕ} (hn : 2 ≤ n) :
    starFinalAngularSpeed n 0 = 2 * ((n : ℝ) - 1) / (n : ℝ) := by
  have hm : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    linarith
  rw [starFinalAngularSpeed_def]
  simp only [zero_add, sub_zero, Real.rpow_one, Real.rpow_zero]
  rw [div_eq_div_iff (by linarith) (by linarith)]
  ring

/-- Hubs-attracting Laplacian (`α = 1`) star angular speed: `Ω_a = ((n - 1)^2 + 1) / n`. -/
theorem starFinalAngularSpeed_hubsAttracting {n : ℕ} (_hn : 2 ≤ n) :
    starFinalAngularSpeed n 1 = (((n : ℝ) - 1) ^ 2 + 1) / (n : ℝ) := by
  rw [starFinalAngularSpeed_def]
  norm_num

/-- Hubs-repelling Laplacian (`α = -1`) star angular speed:
`Ω_r = (n - 1) ((n - 1)^2 + 1) / ((n - 1)^3 + 1)`. -/
theorem starFinalAngularSpeed_hubsRepelling {n : ℕ} (hn : 2 ≤ n) :
    starFinalAngularSpeed n (-1) =
      ((n : ℝ) - 1) * (((n : ℝ) - 1) ^ 2 + 1) / (((n : ℝ) - 1) ^ 3 + 1) := by
  have hm : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    linarith
  rw [starFinalAngularSpeed_def]
  have h1 : (-1 : ℝ) + 1 = 0 := by norm_num
  have h2 : (1 : ℝ) - (-1 : ℝ) = 2 := by norm_num
  rw [h1, h2, Real.rpow_zero, Real.rpow_two, Real.rpow_neg_one]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  calc (1 + ((n : ℝ) - 1) ^ 2) * (((n : ℝ) - 1) ^ 3 + 1)
      = (((n : ℝ) - 1) ^ 2 + 1) *
          (((n : ℝ) - 1) * ((n : ℝ) - 1)⁻¹ + ((n : ℝ) - 1) ^ 3) := by
          rw [mul_inv_cancel₀ hm.ne']; ring
    _ = ((n : ℝ) - 1) * (((n : ℝ) - 1) ^ 2 + 1) *
          (((n : ℝ) - 1)⁻¹ + ((n : ℝ) - 1) ^ 2) := by ring

/-- Ordering of synchronized star angular speeds for `n ≥ 3`: `Ω_r < Ω_c < Ω_a` (`DraftCayley.tex`
Section IV.A). -/
theorem starFinalAngularSpeed_ordering {n : ℕ} (hn : 3 ≤ n) :
    starFinalAngularSpeed n (-1) < starFinalAngularSpeed n 0 ∧
      starFinalAngularSpeed n 0 < starFinalAngularSpeed n 1 := by
  have hnReal : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hm : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hm2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  rw [starFinalAngularSpeed_hubsRepelling (by omega),
    starFinalAngularSpeed_classical (by omega),
    starFinalAngularSpeed_hubsAttracting (by omega)]
  refine ⟨?_, ?_⟩
  · rw [div_lt_div_iff₀ (by positivity) (by linarith)]
    have hpos : 0 < ((n : ℝ) - 1) * ((n : ℝ) - 2) ^ 2 * (n : ℝ) := by positivity
    linarith [show 2 * ((n : ℝ) - 1) * (((n : ℝ) - 1) ^ 3 + 1) -
        ((n : ℝ) - 1) * (((n : ℝ) - 1) ^ 2 + 1) * (n : ℝ) =
      ((n : ℝ) - 1) * ((n : ℝ) - 2) ^ 2 * (n : ℝ) by ring]
  · rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith [sq_nonneg ((n : ℝ) - 2)]

private lemma tendsto_natCast_inv_zero :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) Filter.atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

private lemma tendsto_one_sub_natCast_inv :
    Filter.Tendsto (fun n : ℕ ↦ 1 - (n : ℝ)⁻¹) Filter.atTop (nhds 1) := by
  simpa using tendsto_const_nhds.sub tendsto_natCast_inv_zero

/-- Large-star limit for the classical Laplacian (`α = 0`): `Ω_c → 2` as `n → ∞`. -/
theorem starFinalAngularSpeed_classical_tendsto :
    Filter.Tendsto (fun n ↦ starFinalAngularSpeed n 0) Filter.atTop (nhds 2) := by
  have hlim :
      Filter.Tendsto (fun n : ℕ ↦ 2 - 2 * (n : ℝ)⁻¹) Filter.atTop (nhds 2) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_natCast_inv_zero)
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [starFinalAngularSpeed_classical hn]
  field_simp [hn0]

/-- Large-star limit for the hubs-repelling Laplacian (`α = -1`): `Ω_r → 1` as `n → ∞`. -/
theorem starFinalAngularSpeed_hubsRepelling_tendsto :
    Filter.Tendsto (fun n ↦ starFinalAngularSpeed n (-1)) Filter.atTop (nhds 1) := by
  have hnum :
      Filter.Tendsto
        (fun n : ℕ ↦ (1 - (n : ℝ)⁻¹) * ((1 - (n : ℝ)⁻¹) ^ 2 + ((n : ℝ)⁻¹) ^ 2))
        Filter.atTop (nhds 1) := by
    simpa using tendsto_one_sub_natCast_inv.mul
      ((tendsto_one_sub_natCast_inv.pow 2).add (tendsto_natCast_inv_zero.pow 2))
  have hden :
      Filter.Tendsto (fun n : ℕ ↦ (1 - (n : ℝ)⁻¹) ^ 3 + ((n : ℝ)⁻¹) ^ 3)
        Filter.atTop (nhds 1) := by
    simpa using (tendsto_one_sub_natCast_inv.pow 3).add (tendsto_natCast_inv_zero.pow 3)
  have hlim :
      Filter.Tendsto
        (fun n : ℕ ↦
          ((1 - (n : ℝ)⁻¹) * ((1 - (n : ℝ)⁻¹) ^ 2 + ((n : ℝ)⁻¹) ^ 2)) /
            ((1 - (n : ℝ)⁻¹) ^ 3 + ((n : ℝ)⁻¹) ^ 3))
        Filter.atTop (nhds 1) :=
    (hnum.div hden one_ne_zero).trans_eq (congrArg nhds (div_one (1 : ℝ)))
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hnReal : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hm : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hq : ((n : ℝ) - 1) ^ 3 + 1 ≠ 0 := by positivity
  rw [starFinalAngularSpeed_hubsRepelling hn]
  field_simp [hn0, hq]

/-- Linear large-star growth rate for the hubs-attracting Laplacian (`α = 1`):
`Ω_a / n → 1` as `n → ∞`. -/
theorem starFinalAngularSpeed_hubsAttracting_linear :
    Filter.Tendsto (fun n ↦ starFinalAngularSpeed n 1 / (n : ℝ)) Filter.atTop (nhds 1) := by
  have hlim :
      Filter.Tendsto (fun n : ℕ ↦ (1 - (n : ℝ)⁻¹) ^ 2 + ((n : ℝ)⁻¹) ^ 2)
        Filter.atTop (nhds 1) := by
    simpa using (tendsto_one_sub_natCast_inv.pow 2).add (tendsto_natCast_inv_zero.pow 2)
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [starFinalAngularSpeed_hubsAttracting hn]
  field_simp [hn0]

end FinalAngularSpeed

section AnalyticStarSolution

/-- Critical backward coupling threshold `σ_c = |ω_j - Ω| (k_c / k_j)^{-α}` for an `n`-node star
graph (Eq. `3.2`, `critical` of `arXiv:2301.08000v2`). -/
noncomputable def starCriticalCoupling (n : ℕ) (α ωLeaf Ω : ℝ) : ℝ :=
  |ωLeaf - Ω| * ((n : ℝ) - 1) ^ (-α)

/-- Unfolding lemma for `starCriticalCoupling`. -/
theorem starCriticalCoupling_def (n : ℕ) (α ωLeaf Ω : ℝ) :
    starCriticalCoupling n α ωLeaf Ω = |ωLeaf - Ω| * ((n : ℝ) - 1) ^ (-α) := by
  rw [starCriticalCoupling]

private lemma exp_ofReal_mul_I_re (x : ℝ) :
    (Complex.exp ((x : ℂ) * Complex.I)).re = Real.cos x := by
  rw [Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
    Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
  ring

private lemma exp_ofReal_mul_I_im (x : ℝ) :
    (Complex.exp ((x : ℂ) * Complex.I)).im = Real.sin x := by
  rw [Complex.exp_mul_I, Complex.add_im, Complex.cos_ofReal_im, zero_add, Complex.mul_im,
    Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Theorem III.1 (`teor:analytic`, Eqs. `3.1` and `3.2` of `arXiv:2301.08000v2`):
In a phase-locked rotating-frame state `θ_i(t) = Ω t + ϕ_i` on `starGraph c` (`n = |V| ≥ 3`) with
`σ > 0`, `r = kuramotoOrderParam ϕ > 0`, and aligned rotating-frame centroid
`kuramotoComplexOrder ϕ = (r : ℂ)`:
1. `sin(ϕ_c) = ((ω_c - Ω) / (σ (k_c + 1) r)) (k_c / k_j)^α` for every leaf `j ≠ c`;
2. `cos(ϕ_j)` satisfies the two-branch quadratic formula with leading numerator
   `-(ω_j - Ω) sin(ϕ_c)` (repairing the missing minus sign in Eq. `3.1` of the preprint);
3. `σ ≥ σ_c = |ω_j - Ω| (k_c / k_j)^{-α}`. -/
theorem star_phase_locked_analytic {V : Type*} [Fintype V] [DecidableEq V]
    {c : V} (hn : 3 ≤ Fintype.card V) {α σ Ω : ℝ} (hσ : 0 < σ)
    {ω ϕ : V → ℝ} {θ : ℝ → V → ℝ}
    (hsol : IsKuramotoSolution (starGraph c) α σ ω θ)
    (hrot : IsRotatingFrameState Ω ϕ θ)
    (hrPos : 0 < kuramotoOrderParam ϕ)
    (halign : kuramotoComplexOrder ϕ = (kuramotoOrderParam ϕ : ℂ))
    {j : V} (hj : j ≠ c) :
    let n := Fintype.card V
    let r := kuramotoOrderParam ϕ
    let kc := ((starGraph c).degree c : ℝ)
    let kj := ((starGraph c).degree j : ℝ)
    let disc := (1 - Real.sin (ϕ c) ^ 2) * (σ ^ 2 * (kc / kj) ^ (2 * α) - (ω j - Ω) ^ 2)
    Real.sin (ϕ c) = (ω c - Ω) / (σ * (kc + 1) * r) * (kc / kj) ^ α ∧
      (Real.cos (ϕ j) =
        (-(ω j - Ω) * Real.sin (ϕ c) + Real.sqrt disc) / (σ * (kc / kj) ^ α) ∨
       Real.cos (ϕ j) =
        (-(ω j - Ω) * Real.sin (ϕ c) - Real.sqrt disc) / (σ * (kc / kj) ^ α)) ∧
      starCriticalCoupling n α (ω j) Ω ≤ σ := by
  intro n r kc kj disc
  have hrot' := (isRotatingFrameState_iff ..).mp hrot
  have hnReal : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hnPos : (0 : ℝ) < (n : ℝ) := by linarith
  have hmPos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hkc : kc = (n : ℝ) - 1 := starGraph_degree_center_real c (by omega)
  have hkj : kj = 1 := starGraph_degree_leaf_real hj
  have hconst : ∀ i : V, (fun s ↦ θ s i - Ω * s) = fun _ ↦ ϕ i := by
    intro i; ext s; rw [hrot' s i]; ring
  have hhub0 :
      ω c - Ω + σ * ∑ l ∈ Finset.univ.erase c,
        ((n : ℝ) - 1) ^ (-α) * Real.sin (ϕ l - ϕ c) = 0 := by
    have hd := star_rotating_frame_hub_deriv (c := c) (Ω := Ω) (by omega) hsol 0
    rw [hconst c] at hd
    have hval := hd.unique (hasDerivAt_const (0 : ℝ) (ϕ c))
    simpa [hrot' 0] using hval
  have hleaf0 : ω j - Ω + σ * ((n : ℝ) - 1) ^ α * Real.sin (ϕ c - ϕ j) = 0 := by
    have hd := star_rotating_frame_leaf_deriv (c := c) (Ω := Ω) hj (by omega) hsol 0
    rw [hconst j] at hd
    have hval := hd.unique (hasDerivAt_const (0 : ℝ) (ϕ j))
    simpa [hrot' 0] using hval
  have hcentroid :
      (∑ l ∈ Finset.univ.erase c, Real.sin (ϕ l - ϕ c)) = -(n : ℝ) * r * Real.sin (ϕ c) := by
    have hrotC := congrArg (· * Complex.exp (-Complex.I * (ϕ c : ℂ))) halign
    rw [kuramotoComplexOrder_def, mul_assoc, Finset.sum_mul] at hrotC
    have him := congrArg Complex.im hrotC
    have himL :
        (((n : ℝ) : ℂ)⁻¹ * ∑ l : V,
          Complex.exp (Complex.I * (ϕ l : ℂ)) * Complex.exp (-Complex.I * (ϕ c : ℂ))).im =
        (n : ℝ)⁻¹ * ∑ l : V, Real.sin (ϕ l - ϕ c) := by
      rw [← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, Complex.im_sum]
      congr 1
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← Complex.exp_add]
      have harg : Complex.I * (ϕ l : ℂ) + -Complex.I * (ϕ c : ℂ) =
          ((ϕ l - ϕ c : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, exp_ofReal_mul_I_im]
    have himR :
        ((r : ℂ) * Complex.exp (-Complex.I * (ϕ c : ℂ))).im = -r * Real.sin (ϕ c) := by
      have harg : -Complex.I * (ϕ c : ℂ) = ((-ϕ c : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        exp_ofReal_mul_I_im, Real.sin_neg]
      ring
    rw [himL, himR] at him
    have hmuln := congrArg ((n : ℝ) * ·) him
    rw [← mul_assoc, mul_inv_cancel₀ hnPos.ne', one_mul,
      ← Finset.sum_erase_add _ _ (Finset.mem_univ c)] at hmuln
    simp only [sub_self, Real.sin_zero, add_zero] at hmuln
    linarith
  have hsin_hub :
      Real.sin (ϕ c) = (ω c - Ω) / (σ * (kc + 1) * r) * (kc / kj) ^ α := by
    have hkc1 : kc + 1 = (n : ℝ) := by rw [hkc]; ring
    have hratio : (kc / kj) ^ α = ((n : ℝ) - 1) ^ α := by rw [hkc, hkj, div_one]
    have hratioInv : ((n : ℝ) - 1) ^ (-α) * ((n : ℝ) - 1) ^ α = 1 := by
      rw [← Real.rpow_add hmPos, neg_add_cancel, Real.rpow_zero]
    have hdenPos : (0 : ℝ) < σ * (kc + 1) * r := by rw [hkc1]; positivity
    rw [← Finset.mul_sum, hcentroid] at hhub0
    rw [hratio, div_mul_eq_mul_div, eq_div_iff hdenPos.ne', hkc1]
    calc Real.sin (ϕ c) * (σ * (n : ℝ) * r)
        = (σ * (n : ℝ) * r * Real.sin (ϕ c)) *
            (((n : ℝ) - 1) ^ (-α) * ((n : ℝ) - 1) ^ α) := by rw [hratioInv]; ring
      _ = (σ * ((n : ℝ) - 1) ^ (-α) * (n : ℝ) * r * Real.sin (ϕ c)) *
            ((n : ℝ) - 1) ^ α := by ring
      _ = (ω c - Ω) * ((n : ℝ) - 1) ^ α := by congr 1; linarith
  set A : ℝ := σ * (kc / kj) ^ α
  have hA : A = σ * ((n : ℝ) - 1) ^ α := by simp [A, hkc, hkj]
  have hAPos : 0 < A := by rw [hA]; exact mul_pos hσ (Real.rpow_pos_of_pos hmPos _)
  have hApow : A ^ 2 = σ ^ 2 * (kc / kj) ^ (2 * α) := by
    simp only [A]
    have hkckj : 0 ≤ kc / kj := by rw [hkc, hkj, div_one]; exact hmPos.le
    rw [mul_pow, ← Real.rpow_natCast ((kc / kj) ^ α) 2, ← Real.rpow_mul hkckj]
    congr 2; norm_num; ring
  have hsinLeaf : A * Real.sin (ϕ j - ϕ c) = ω j - Ω := by
    have hodd : Real.sin (ϕ c - ϕ j) = -Real.sin (ϕ j - ϕ c) := by rw [← Real.sin_neg, neg_sub]
    rw [hA]; rw [hodd] at hleaf0; linarith
  have hcosAdd : Real.cos (ϕ j) =
      Real.cos (ϕ c) * Real.cos (ϕ j - ϕ c) - Real.sin (ϕ c) * Real.sin (ϕ j - ϕ c) := by
    have hsplit : ϕ j = ϕ c + (ϕ j - ϕ c) := by ring
    conv_lhs => rw [hsplit, Real.cos_add]
  have hcosSq1 : Real.cos (ϕ c) ^ 2 = 1 - Real.sin (ϕ c) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (ϕ c)]
  have hcosSqDiff : A ^ 2 * Real.cos (ϕ j - ϕ c) ^ 2 = A ^ 2 - (ω j - Ω) ^ 2 := by
    calc A ^ 2 * Real.cos (ϕ j - ϕ c) ^ 2
        = A ^ 2 * (1 - Real.sin (ϕ j - ϕ c) ^ 2) := by
            congr 1; linarith [Real.sin_sq_add_cos_sq (ϕ j - ϕ c)]
      _ = A ^ 2 - (A * Real.sin (ϕ j - ϕ c)) ^ 2 := by ring
      _ = A ^ 2 - (ω j - Ω) ^ 2 := by rw [hsinLeaf]
  have hdiscNonneg : 0 ≤ disc := by
    have h1 : 0 ≤ 1 - Real.sin (ϕ c) ^ 2 := by rw [← hcosSq1]; exact sq_nonneg _
    have h2 : 0 ≤ σ ^ 2 * (kc / kj) ^ (2 * α) - (ω j - Ω) ^ 2 := by
      rw [← hApow, ← hcosSqDiff]; exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
    exact mul_nonneg h1 h2
  have hbranch :
      A * Real.cos (ϕ c) * Real.cos (ϕ j - ϕ c) = Real.sqrt disc ∨
        A * Real.cos (ϕ c) * Real.cos (ϕ j - ϕ c) = -Real.sqrt disc := by
    refine sq_eq_sq_iff_eq_or_eq_neg.mp ?_
    rw [Real.sq_sqrt hdiscNonneg]
    calc (A * Real.cos (ϕ c) * Real.cos (ϕ j - ϕ c)) ^ 2
        = Real.cos (ϕ c) ^ 2 * (A ^ 2 * Real.cos (ϕ j - ϕ c) ^ 2) := by ring
      _ = (1 - Real.sin (ϕ c) ^ 2) * (A ^ 2 - (ω j - Ω) ^ 2) := by rw [hcosSq1, hcosSqDiff]
      _ = disc := by simp only [disc, hApow]
  have hcosBranch :
      Real.cos (ϕ j) = (-(ω j - Ω) * Real.sin (ϕ c) + Real.sqrt disc) / A ∨
      Real.cos (ϕ j) = (-(ω j - Ω) * Real.sin (ϕ c) - Real.sqrt disc) / A := by
    have hAcos : A * Real.cos (ϕ j) =
        -(ω j - Ω) * Real.sin (ϕ c) + A * Real.cos (ϕ c) * Real.cos (ϕ j - ϕ c) := by
      rw [hcosAdd]; linear_combination -Real.sin (ϕ c) * hsinLeaf
    rcases hbranch with hb | hb
    · left; rw [eq_div_iff hAPos.ne', mul_comm (Real.cos (ϕ j)) A, hAcos, hb]
    · right; rw [eq_div_iff hAPos.ne', mul_comm (Real.cos (ϕ j)) A, hAcos, hb]; ring
  have hcrit : starCriticalCoupling n α (ω j) Ω ≤ σ := by
    have habs : |ω j - Ω| ≤ A := by
      rw [← hsinLeaf, abs_mul, abs_of_pos hAPos]
      exact mul_le_of_le_one_right hAPos.le (Real.abs_sin_le_one _)
    rw [hA] at habs
    rw [starCriticalCoupling_def]
    have hpow : ((n : ℝ) - 1) ^ (-α) * ((n : ℝ) - 1) ^ α = 1 := by
      rw [← Real.rpow_add hmPos, neg_add_cancel, Real.rpow_zero]
    calc |ω j - Ω| * ((n : ℝ) - 1) ^ (-α)
        ≤ (σ * ((n : ℝ) - 1) ^ α) * ((n : ℝ) - 1) ^ (-α) :=
            mul_le_mul_of_nonneg_right habs (Real.rpow_nonneg hmPos.le _)
      _ = σ * (((n : ℝ) - 1) ^ (-α) * ((n : ℝ) - 1) ^ α) := by ring
      _ = σ := by rw [hpow, mul_one]
  exact ⟨hsin_hub, hcosBranch, hcrit⟩

/-- Any rotating-frame Kuramoto solution on `starGraph c` can be globally phase-shifted by a
constant `ψ₀ : ℝ` so that its rotating-frame centroid is aligned along the non-negative real axis
(`kuramotoComplexOrder ϕ' = (kuramotoOrderParam ϕ' : ℂ)`), leaving the Kuramoto ODE and scalar
order parameter invariant. -/
theorem exists_aligned_rotating_frame_shift {V : Type*} [Fintype V] [DecidableEq V]
    {c : V} {α σ Ω : ℝ} {ω ϕ : V → ℝ} {θ : ℝ → V → ℝ}
    (hsol : IsKuramotoSolution (starGraph c) α σ ω θ)
    (hrot : IsRotatingFrameState Ω ϕ θ) :
    ∃ ψ₀ : ℝ,
      let ϕ' : V → ℝ := fun i ↦ ϕ i - ψ₀
      let θ' : ℝ → V → ℝ := fun t i ↦ θ t i - ψ₀
      IsKuramotoSolution (starGraph c) α σ ω θ' ∧
        IsRotatingFrameState Ω ϕ' θ' ∧
        kuramotoOrderParam ϕ' = kuramotoOrderParam ϕ ∧
        kuramotoComplexOrder ϕ' = (kuramotoOrderParam ϕ' : ℂ) := by
  let ψ₀ : ℝ := Complex.arg (kuramotoComplexOrder ϕ)
  have horder : kuramotoComplexOrder (fun i ↦ ϕ i - ψ₀) =
      kuramotoComplexOrder ϕ * Complex.exp (-Complex.I * (ψ₀ : ℂ)) := by
    rw [kuramotoComplexOrder_def (fun i ↦ ϕ i - ψ₀), kuramotoComplexOrder_def ϕ,
      mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hnorm_eq : ‖kuramotoComplexOrder ϕ‖ = kuramotoOrderParam ϕ := by
    rw [kuramotoOrderParam_def, ← kuramotoComplexOrder_def]
  have hexp : kuramotoComplexOrder ϕ * Complex.exp (-Complex.I * (ψ₀ : ℂ)) =
      (kuramotoOrderParam ϕ : ℂ) := by
    have hpolar := Complex.norm_mul_exp_arg_mul_I (kuramotoComplexOrder ϕ)
    calc kuramotoComplexOrder ϕ * Complex.exp (-Complex.I * (ψ₀ : ℂ))
        = ((‖kuramotoComplexOrder ϕ‖ : ℂ) * Complex.exp ((ψ₀ : ℂ) * Complex.I)) *
            Complex.exp (-Complex.I * (ψ₀ : ℂ)) := by
            rw [show (‖kuramotoComplexOrder ϕ‖ : ℂ) * Complex.exp ((ψ₀ : ℂ) * Complex.I) =
              kuramotoComplexOrder ϕ from hpolar]
      _ = (‖kuramotoComplexOrder ϕ‖ : ℂ) *
            (Complex.exp ((ψ₀ : ℂ) * Complex.I) * Complex.exp (-Complex.I * (ψ₀ : ℂ))) := by ring
      _ = (‖kuramotoComplexOrder ϕ‖ : ℂ) := by
          rw [← Complex.exp_add, show (ψ₀ : ℂ) * Complex.I + -Complex.I * (ψ₀ : ℂ) = 0 by ring,
            Complex.exp_zero, mul_one]
      _ = (kuramotoOrderParam ϕ : ℂ) := by rw [hnorm_eq]
  refine ⟨ψ₀, ?_, ?_, ?_, ?_⟩
  · rw [isKuramotoSolution_iff] at hsol ⊢
    intro t i
    have hd := (hsol t i).sub_const ψ₀
    convert hd using 1
    simp only [kuramotoRHS_def, sub_sub_sub_cancel_right]
  · rw [isRotatingFrameState_iff] at hrot ⊢
    intro t i
    rw [hrot t i]
    ring
  · rw [kuramotoOrderParam_def, ← kuramotoComplexOrder_def, horder, norm_mul,
      show -Complex.I * (ψ₀ : ℂ) = ((-ψ₀ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, hnorm_eq]
  · have hnorm' : kuramotoOrderParam (fun i ↦ ϕ i - ψ₀) = kuramotoOrderParam ϕ := by
      rw [kuramotoOrderParam_def, ← kuramotoComplexOrder_def, horder, norm_mul,
        show -Complex.I * (ψ₀ : ℂ) = ((-ψ₀ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one, hnorm_eq]
    rw [horder, hexp, hnorm']

/-- Necessity of `σ_c ≤ σ` for any phase-locked rotating-frame solution on `starGraph c`
(`n = |V| ≥ 3`, `σ > 0`), without requiring positive order parameter or gauge alignment. -/
theorem starCriticalCoupling_le_of_isRotatingFrameState {V : Type*} [Fintype V] [DecidableEq V]
    {c : V} (hn : 3 ≤ Fintype.card V) {α σ Ω : ℝ} (hσ : 0 < σ)
    {ω ϕ : V → ℝ} {θ : ℝ → V → ℝ}
    (hsol : IsKuramotoSolution (starGraph c) α σ ω θ)
    (hrot : IsRotatingFrameState Ω ϕ θ)
    {j : V} (hj : j ≠ c) :
    starCriticalCoupling (Fintype.card V) α (ω j) Ω ≤ σ := by
  have hrot' := (isRotatingFrameState_iff ..).mp hrot
  set n : ℕ := Fintype.card V
  have hnReal : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hmPos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hconst : (fun s ↦ θ s j - Ω * s) = fun _ ↦ ϕ j := by
    ext s; rw [hrot' s j]; ring
  have hleaf0 : ω j - Ω + σ * ((n : ℝ) - 1) ^ α * Real.sin (ϕ c - ϕ j) = 0 := by
    have hd := star_rotating_frame_leaf_deriv (c := c) (Ω := Ω) hj (by omega) hsol 0
    rw [hconst] at hd
    have hval := hd.unique (hasDerivAt_const (0 : ℝ) (ϕ j))
    simpa [hrot' 0] using hval
  have hAPos : 0 < σ * ((n : ℝ) - 1) ^ α := mul_pos hσ (Real.rpow_pos_of_pos hmPos _)
  have hsinLeaf : σ * ((n : ℝ) - 1) ^ α * Real.sin (ϕ j - ϕ c) = ω j - Ω := by
    have hodd : Real.sin (ϕ c - ϕ j) = -Real.sin (ϕ j - ϕ c) := by rw [← Real.sin_neg, neg_sub]
    rw [hodd] at hleaf0
    linarith
  have habs : |ω j - Ω| ≤ σ * ((n : ℝ) - 1) ^ α := by
    rw [← hsinLeaf, abs_mul, abs_of_pos hAPos]
    exact mul_le_of_le_one_right hAPos.le (Real.abs_sin_le_one _)
  rw [starCriticalCoupling_def]
  have hpow : ((n : ℝ) - 1) ^ (-α) * ((n : ℝ) - 1) ^ α = 1 := by
    rw [← Real.rpow_add hmPos, neg_add_cancel, Real.rpow_zero]
  calc |ω j - Ω| * ((n : ℝ) - 1) ^ (-α)
      ≤ (σ * ((n : ℝ) - 1) ^ α) * ((n : ℝ) - 1) ^ (-α) :=
          mul_le_mul_of_nonneg_right habs (Real.rpow_nonneg hmPos.le _)
    _ = σ * (((n : ℝ) - 1) ^ (-α) * ((n : ℝ) - 1) ^ α) := by ring
    _ = σ := by rw [hpow, mul_one]

/-- Excess of the synchronized star angular speed above `1`:
`Ω - 1 = (n - 1)^α (n - 2) / ((n - 1)^α + (n - 1)^{1 - α})`. -/
theorem starFinalAngularSpeed_sub_one {n : ℕ} (hn : 2 ≤ n) (α : ℝ) :
    starFinalAngularSpeed n α - 1 =
      ((n : ℝ) - 1) ^ α * ((n : ℝ) - 2) / (((n : ℝ) - 1) ^ α + ((n : ℝ) - 1) ^ (1 - α)) := by
  have hmPos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  have hdenPos : (0 : ℝ) < ((n : ℝ) - 1) ^ α + ((n : ℝ) - 1) ^ (1 - α) :=
    add_pos (Real.rpow_pos_of_pos hmPos _) (Real.rpow_pos_of_pos hmPos _)
  have hpow1 : ((n : ℝ) - 1) ^ (α + 1) = ((n : ℝ) - 1) ^ α * ((n : ℝ) - 1) := by
    rw [Real.rpow_add hmPos, Real.rpow_one]
  rw [starFinalAngularSpeed_def, div_sub_one hdenPos.ne', hpow1]
  congr 1
  ring

/-- For `n ≥ 3`, the synchronized star angular speed satisfies `1 < Ω`. -/
theorem starFinalAngularSpeed_gt_one {n : ℕ} (hn : 3 ≤ n) (α : ℝ) :
    1 < starFinalAngularSpeed n α := by
  have hmPos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  have hm2Pos : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  have hdenPos : (0 : ℝ) < ((n : ℝ) - 1) ^ α + ((n : ℝ) - 1) ^ (1 - α) :=
    add_pos (Real.rpow_pos_of_pos hmPos _) (Real.rpow_pos_of_pos hmPos _)
  rw [← sub_pos, starFinalAngularSpeed_sub_one (by omega) α]
  exact div_pos (mul_pos (Real.rpow_pos_of_pos hmPos _) hm2Pos) hdenPos

/-- Sufficiency of `σ ≥ σ_c` (Theorem III.1, Eq. `3.2` of `arXiv:2301.08000v2`):
for every star graph `starGraph c` with `n = |V| ≥ 3`, every bias `α : ℝ`, and every coupling
`σ ≥ starCriticalCoupling n α 1 (starFinalAngularSpeed n α)`, there exists an aligned
phase-locked rotating-frame Kuramoto solution `(ϕ, θ)` with `ω_i = k_i`,
`Ω = starFinalAngularSpeed n α`, `0 < kuramotoOrderParam ϕ`, and
`kuramotoComplexOrder ϕ = (kuramotoOrderParam ϕ : ℂ)`. -/
theorem star_phase_locked_exists_of_ge {V : Type*} [Fintype V] [DecidableEq V]
    {c : V} (hn : 3 ≤ Fintype.card V) {α σ : ℝ}
    (hσ : starCriticalCoupling (Fintype.card V) α 1
      (starFinalAngularSpeed (Fintype.card V) α) ≤ σ) :
    ∃ (ϕ : V → ℝ) (θ : ℝ → V → ℝ),
      IsKuramotoSolution (starGraph c) α σ (degreeFrequency (starGraph c)) θ ∧
        IsRotatingFrameState (starFinalAngularSpeed (Fintype.card V) α) ϕ θ ∧
        0 < kuramotoOrderParam ϕ ∧
        kuramotoComplexOrder ϕ = (kuramotoOrderParam ϕ : ℂ) := by
  set n : ℕ := Fintype.card V
  set Ω : ℝ := starFinalAngularSpeed n α
  have hnReal : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hnPos : (0 : ℝ) < (n : ℝ) := by linarith
  have hmPos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hm2Pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have hΩgt : 1 < Ω := starFinalAngularSpeed_gt_one hn α
  have hcritPos : 0 < starCriticalCoupling n α 1 Ω := by
    rw [starCriticalCoupling_def, abs_of_neg (sub_neg.mpr hΩgt), neg_sub]
    exact mul_pos (sub_pos.mpr hΩgt) (Real.rpow_pos_of_pos hmPos _)
  have hσPos : 0 < σ := lt_of_lt_of_le hcritPos hσ
  have hpowPos : 0 < ((n : ℝ) - 1) ^ α := Real.rpow_pos_of_pos hmPos _
  set s : ℝ := (Ω - 1) / (σ * ((n : ℝ) - 1) ^ α)
  have hsNonneg : 0 ≤ s := by
    have : 0 < Ω - 1 := sub_pos.mpr hΩgt
    positivity
  have hsLeOne : s ≤ 1 := by
    rw [div_le_one (mul_pos hσPos hpowPos)]
    rw [starCriticalCoupling_def, abs_of_neg (sub_neg.mpr hΩgt), neg_sub] at hσ
    have hpowInv : ((n : ℝ) - 1) ^ (-α) * ((n : ℝ) - 1) ^ α = 1 := by
      rw [← Real.rpow_add hmPos, neg_add_cancel, Real.rpow_zero]
    calc Ω - 1
        = ((Ω - 1) * ((n : ℝ) - 1) ^ (-α)) * ((n : ℝ) - 1) ^ α := by
            rw [mul_assoc, hpowInv, mul_one]
      _ ≤ σ * ((n : ℝ) - 1) ^ α := mul_le_mul_of_nonneg_right hσ hpowPos.le
  set δ : ℝ := Real.arcsin s
  have hsinδ : Real.sin δ = s := Real.sin_arcsin (by linarith) hsLeOne
  let ϕ₀ : V → ℝ := fun i ↦ if i = c then δ else 0
  let θ₀ : ℝ → V → ℝ := fun t i ↦ Ω * t + ϕ₀ i
  have hrot₀ : IsRotatingFrameState Ω ϕ₀ θ₀ := (isRotatingFrameState_iff ..).mpr fun _ _ ↦ rfl
  have hsol₀ : IsKuramotoSolution (starGraph c) α σ (degreeFrequency (starGraph c)) θ₀ := by
    rw [isKuramotoSolution_iff]
    intro t i
    have hderiv : HasDerivAt (fun s ↦ θ₀ s i) Ω t := by
      simpa [θ₀] using ((hasDerivAt_id t).const_mul Ω).add_const (ϕ₀ i)
    convert hderiv using 1
    rw [kuramotoRHS_eq_sum_neighbors, degreeFrequency_apply]
    by_cases hic : i = c
    · subst hic
      rw [starGraph_neighborFinset_center]
      have hterm : ∀ j ∈ Finset.univ.erase i,
          (((starGraph i).degree j : ℝ) / ((starGraph i).degree i : ℝ)) ^ α *
            Real.sin (θ₀ t j - θ₀ t i) =
          -((n : ℝ) - 1) ^ (-α) * s := by
        intro j hj
        have hjne : j ≠ i := Finset.ne_of_mem_erase hj
        rw [starGraph_leaf_div_center_rpow hjne (by omega) α]
        have hdiff : θ₀ t j - θ₀ t i = -δ := by
          simp [θ₀, ϕ₀, hjne]
        rw [hdiff, Real.sin_neg, hsinδ]
        ring
      rw [Finset.sum_congr rfl hterm, starGraph_degree_center_real i (by omega),
        Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Nat.cast_sub (by omega), Nat.cast_one]
      have hdenPos : 0 < ((n : ℝ) - 1) ^ α + ((n : ℝ) - 1) ^ (1 - α) :=
        add_pos hpowPos (Real.rpow_pos_of_pos hmPos _)
      have hΩsub : Ω - 1 = ((n : ℝ) - 1) ^ α * ((n : ℝ) - 2) /
          (((n : ℝ) - 1) ^ α + ((n : ℝ) - 1) ^ (1 - α)) :=
        starFinalAngularSpeed_sub_one (by omega) α
      have hpow1m : ((n : ℝ) - 1) * ((n : ℝ) - 1) ^ (-α) = ((n : ℝ) - 1) ^ (1 - α) := by
        conv_lhs => lhs; rw [← Real.rpow_one ((n : ℝ) - 1)]
        rw [← Real.rpow_add hmPos, ← sub_eq_add_neg]
      have hpowInv : ((n : ℝ) - 1) ^ (-α) * ((n : ℝ) - 1) ^ α = 1 := by
        rw [← Real.rpow_add hmPos, neg_add_cancel, Real.rpow_zero]
      have hss : σ * ((n : ℝ) - 1) ^ α * s = Ω - 1 := by
        simp only [s]
        field_simp [hσPos.ne', hpowPos.ne']
      have hcoup :
          σ * (((n : ℝ) - 1) * (-((n : ℝ) - 1) ^ (-α) * s)) =
            -((n : ℝ) - 1) ^ (1 - α) * ((n : ℝ) - 2) /
              (((n : ℝ) - 1) ^ α + ((n : ℝ) - 1) ^ (1 - α)) := by
        calc σ * (((n : ℝ) - 1) * (-((n : ℝ) - 1) ^ (-α) * s))
            = -(((n : ℝ) - 1) * ((n : ℝ) - 1) ^ (-α)) * (σ * s) *
                (((n : ℝ) - 1) ^ (-α) * ((n : ℝ) - 1) ^ α) := by
                rw [hpowInv, mul_one]; ring
          _ = -((n : ℝ) - 1) ^ (1 - α) * ((σ * ((n : ℝ) - 1) ^ α * s) *
                ((n : ℝ) - 1) ^ (-α)) := by rw [hpow1m]; ring
          _ = -((n : ℝ) - 1) ^ (1 - α) * ((Ω - 1) * ((n : ℝ) - 1) ^ (-α)) := by rw [hss]
          _ = -((n : ℝ) - 1) ^ (1 - α) * (((n : ℝ) - 1) ^ (-α) * ((n : ℝ) - 1) ^ α) *
                ((n : ℝ) - 2) / (((n : ℝ) - 1) ^ α + ((n : ℝ) - 1) ^ (1 - α)) := by
                rw [hΩsub]; ring
          _ = -((n : ℝ) - 1) ^ (1 - α) * ((n : ℝ) - 2) /
                (((n : ℝ) - 1) ^ α + ((n : ℝ) - 1) ^ (1 - α)) := by
                rw [hpowInv, mul_one]
      rw [hcoup]
      have hhubdiff :
          ((n : ℝ) - 1) - Ω =
            ((n : ℝ) - 1) ^ (1 - α) * ((n : ℝ) - 2) /
              (((n : ℝ) - 1) ^ α + ((n : ℝ) - 1) ^ (1 - α)) := by
        calc ((n : ℝ) - 1) - Ω
            = ((n : ℝ) - 2) - (Ω - 1) := by ring
          _ = ((n : ℝ) - 2) - ((n : ℝ) - 1) ^ α * ((n : ℝ) - 2) /
                (((n : ℝ) - 1) ^ α + ((n : ℝ) - 1) ^ (1 - α)) := by rw [hΩsub]
          _ = ((n : ℝ) - 1) ^ (1 - α) * ((n : ℝ) - 2) /
                (((n : ℝ) - 1) ^ α + ((n : ℝ) - 1) ^ (1 - α)) := by
                field_simp [hdenPos.ne']; ring
      have hn_eq : (Fintype.card V : ℝ) = (n : ℝ) := rfl
      rw [hn_eq]
      calc (n : ℝ) - 1 + -((n : ℝ) - 1) ^ (1 - α) * ((n : ℝ) - 2) /
              (((n : ℝ) - 1) ^ α + ((n : ℝ) - 1) ^ (1 - α))
          = (n : ℝ) - 1 - ((n : ℝ) - 1) ^ (1 - α) * ((n : ℝ) - 2) /
              (((n : ℝ) - 1) ^ α + ((n : ℝ) - 1) ^ (1 - α)) := by ring
        _ = (n : ℝ) - 1 - ((n : ℝ) - 1 - Ω) := by rw [hhubdiff]
        _ = Ω := by ring
    · rw [starGraph_neighborFinset_leaf hic, Finset.sum_singleton,
        starGraph_center_div_leaf_rpow hic (by omega) α, starGraph_degree_leaf_real hic]
      have hdiff : θ₀ t c - θ₀ t i = δ := by simp [θ₀, ϕ₀, hic]
      rw [hdiff, hsinδ]
      simp only [s]
      field_simp [hσPos.ne', hpowPos.ne']
      ring
  have hrPos₀ : 0 < kuramotoOrderParam ϕ₀ := by
    have hrePos : 0 < (kuramotoComplexOrder ϕ₀).re := by
      rw [kuramotoComplexOrder_def, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
      have hterm : ∀ i : V,
          (Complex.exp (Complex.I * (ϕ₀ i : ℂ))).re = if i = c then Real.cos δ else 1 := by
        intro i
        by_cases hic : i = c
        · subst hic
          simp [ϕ₀, mul_comm Complex.I _]
        · simp [ϕ₀, hic]
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
      have hrest :
          ∑ x ∈ Finset.univ.erase c, (if x = c then Real.cos δ else 1) = (n : ℝ) - 1 := by
        have h1 : ∀ x ∈ Finset.univ.erase c, (if x = c then Real.cos δ else (1 : ℝ)) = 1 :=
          fun x hx ↦ by simp [Finset.ne_of_mem_erase hx]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one,
          Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ,
          Nat.cast_sub (by omega), Nat.cast_one]
      have hself : (if c = c then Real.cos δ else (1 : ℝ)) = Real.cos δ := by simp
      rw [hself, hrest]
      have hsumPos : 0 < Real.cos δ + ((n : ℝ) - 1) := by linarith [Real.neg_one_le_cos δ]
      exact mul_pos (inv_pos.mpr hnPos) hsumPos
    rw [kuramotoOrderParam_def, ← kuramotoComplexOrder_def]
    exact lt_of_lt_of_le hrePos (Complex.re_le_norm _)
  obtain ⟨ψ₀, hsol', hrot', hrEq, halign'⟩ :=
    exists_aligned_rotating_frame_shift hsol₀ hrot₀
  exact ⟨fun i ↦ ϕ₀ i - ψ₀, fun t i ↦ θ₀ t i - ψ₀, hsol', hrot', hrEq.symm ▸ hrPos₀, halign'⟩

/-- Exact threshold characterization for Theorem III.1 (`teor:analytic`, Eq. `3.2` of
`arXiv:2301.08000v2`): for every star graph `starGraph c` with `n = |V| ≥ 3`, every bias `α : ℝ`,
and every coupling `σ > 0`, a phase-locked rotating-frame Kuramoto solution `(Ω, ϕ, θ)` with
`ω_i = k_i` exists if and only if `σ_c ≤ σ`. -/
theorem star_phase_locked_exists_iff {V : Type*} [Fintype V] [DecidableEq V]
    {c : V} (hn : 3 ≤ Fintype.card V) {α σ : ℝ} (hσ : 0 < σ) :
    (∃ (Ω : ℝ) (ϕ : V → ℝ) (θ : ℝ → V → ℝ),
      IsKuramotoSolution (starGraph c) α σ (degreeFrequency (starGraph c)) θ ∧
        IsRotatingFrameState Ω ϕ θ) ↔
      starCriticalCoupling (Fintype.card V) α 1
        (starFinalAngularSpeed (Fintype.card V) α) ≤ σ := by
  constructor
  · rintro ⟨Ω, ϕ, θ, hsol, hrot⟩
    have hΩ := star_synchronized_final_angular_speed (c := c) (by omega) hsol hrot
    have hcard : 0 < (Finset.univ.erase c).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ]
      omega
    obtain ⟨j, hjmem⟩ := Finset.card_pos.mp hcard
    have hj : j ≠ c := Finset.ne_of_mem_erase hjmem
    have hbound := starCriticalCoupling_le_of_isRotatingFrameState hn hσ hsol hrot hj
    simpa [hΩ, degreeFrequency_apply, starGraph_degree_leaf_real hj] using hbound
  · intro hge
    obtain ⟨ϕ, θ, hsol, hrot, _, _⟩ := star_phase_locked_exists_of_ge (c := c) hn hge
    exact ⟨starFinalAngularSpeed (Fintype.card V) α, ϕ, θ, hsol, hrot⟩

end AnalyticStarSolution

section ConcreteStarWitness

/-- Offset angle `δ = arctan(1 / (4 + √3))` aligning the centroid of the phase-locked state on
`starGraph (0 : Fin 3)` along the positive real axis. -/
noncomputable def starExampleOffset : ℝ :=
  Real.arctan (1 / (4 + Real.sqrt 3))

/-- Unfolding lemma for `starExampleOffset`. -/
theorem starExampleOffset_def :
    starExampleOffset = Real.arctan (1 / (4 + Real.sqrt 3)) := by
  rw [starExampleOffset]

/-- Explicit stationary phases `ϕ : Fin 3 → ℝ` for the phase-locked state on `starGraph (0 : Fin 3)`
at `α = 0`, `σ = 2 / 3`, `Ω = 4 / 3`. -/
noncomputable def starExamplePhases : Fin 3 → ℝ :=
  fun i ↦ if i = 0 then Real.pi / 6 - starExampleOffset else -starExampleOffset

/-- Unfolding lemma for `starExamplePhases`. -/
theorem starExamplePhases_def (i : Fin 3) :
    starExamplePhases i =
      if i = 0 then Real.pi / 6 - starExampleOffset else -starExampleOffset := by
  rw [starExamplePhases]

/-- Explicit rotating-frame trajectories `θ(t) = (4 / 3) t + ϕ` on `starGraph (0 : Fin 3)`. -/
noncomputable def starExampleTrajectory (t : ℝ) (i : Fin 3) : ℝ :=
  (4 / 3 : ℝ) * t + starExamplePhases i

/-- Unfolding lemma for `starExampleTrajectory`. -/
theorem starExampleTrajectory_def (t : ℝ) (i : Fin 3) :
    starExampleTrajectory t i = (4 / 3 : ℝ) * t + starExamplePhases i := by
  rw [starExampleTrajectory]

/-- `starExampleTrajectory` is a rotating-frame state with angular velocity `Ω = 4 / 3`. -/
theorem starExampleTrajectory_isRotatingFrameState :
    IsRotatingFrameState (4 / 3) starExamplePhases starExampleTrajectory := by
  rw [isRotatingFrameState_iff]
  intro t i
  exact starExampleTrajectory_def t i

/-- `starExampleTrajectory` solves the Kuramoto system on `starGraph (0 : Fin 3)` with
`α = 0`, `σ = 2 / 3`, and degree-correlated frequencies `ω_i = k_i`. -/
theorem starExampleTrajectory_isKuramotoSolution :
    IsKuramotoSolution (starGraph (0 : Fin 3)) 0 (2 / 3)
      (degreeFrequency (starGraph (0 : Fin 3))) starExampleTrajectory := by
  rw [isKuramotoSolution_iff]
  intro t i
  have hderiv : HasDerivAt (fun s ↦ starExampleTrajectory s i) (4 / 3 : ℝ) t := by
    have hfun :
        (fun s ↦ starExampleTrajectory s i) = fun s ↦ (4 / 3 : ℝ) * s + starExamplePhases i := by
      ext s; exact starExampleTrajectory_def s i
    rw [hfun]
    simpa using ((hasDerivAt_id t).const_mul (4 / 3 : ℝ)).add_const (starExamplePhases i)
  convert hderiv using 1
  rw [kuramotoRHS_eq_sum_neighbors, degreeFrequency_apply]
  have hd0 : (starGraph (0 : Fin 3)).degree 0 = 2 := by decide
  have hd1 : (starGraph (0 : Fin 3)).degree 1 = 1 := by decide
  have hd2 : (starGraph (0 : Fin 3)).degree 2 = 1 := by decide
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl
  · have hnbr : (starGraph (0 : Fin 3)).neighborFinset 0 = {1, 2} := by decide
    have h10 : starExampleTrajectory t 1 - starExampleTrajectory t 0 = -(Real.pi / 6) := by
      simp only [starExampleTrajectory_def, starExamplePhases_def, one_ne_zero, ↓reduceIte]; ring
    have h20 : starExampleTrajectory t 2 - starExampleTrajectory t 0 = -(Real.pi / 6) := by
      simp only [starExampleTrajectory_def, starExamplePhases_def, Fin.reduceEq, ↓reduceIte]; ring
    rw [hnbr, Finset.sum_pair (by decide), hd0, hd1, hd2, h10, h20, Real.sin_neg,
      Real.sin_pi_div_six]
    norm_num
  · have hnbr : (starGraph (0 : Fin 3)).neighborFinset 1 = {0} := by decide
    have h01 : starExampleTrajectory t 0 - starExampleTrajectory t 1 = Real.pi / 6 := by
      simp only [starExampleTrajectory_def, starExamplePhases_def, one_ne_zero, ↓reduceIte]; ring
    rw [hnbr, Finset.sum_singleton, hd0, hd1, h01, Real.sin_pi_div_six]
    norm_num
  · have hnbr : (starGraph (0 : Fin 3)).neighborFinset 2 = {0} := by decide
    have h02 : starExampleTrajectory t 0 - starExampleTrajectory t 2 = Real.pi / 6 := by
      simp only [starExampleTrajectory_def, starExamplePhases_def, Fin.reduceEq, ↓reduceIte]; ring
    rw [hnbr, Finset.sum_singleton, hd0, hd2, h02, Real.sin_pi_div_six]
    norm_num

private lemma starExamplePhases_complexOrder_im :
    (kuramotoComplexOrder starExamplePhases).im = 0 := by
  rw [kuramotoComplexOrder_def, Fintype.card_fin, Nat.cast_ofNat, ← Complex.ofReal_inv,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Fin.sum_univ_three]
  have him : ∀ x : ℝ, (Complex.exp (Complex.I * (x : ℂ))).im = Real.sin x := fun x ↦ by
    rw [mul_comm, exp_ofReal_mul_I_im]
  simp only [Complex.add_im, him, starExamplePhases_def, ↓reduceIte, Fin.isValue,
    one_ne_zero, Fin.reduceEq]
  set u : ℝ := 1 / (4 + Real.sqrt 3)
  have hu : (4 + Real.sqrt 3) * u = 1 := mul_one_div_cancel (by positivity)
  rw [Real.sin_sub, Real.sin_pi_div_six, Real.cos_pi_div_six, Real.sin_neg,
    starExampleOffset_def, Real.sin_arctan, Real.cos_arctan]
  calc (3 : ℝ)⁻¹ *
        (1 / 2 * (1 / Real.sqrt (1 + u ^ 2)) - Real.sqrt 3 / 2 * (u / Real.sqrt (1 + u ^ 2)) +
          -(u / Real.sqrt (1 + u ^ 2)) + -(u / Real.sqrt (1 + u ^ 2)))
      = (3 : ℝ)⁻¹ * ((1 - (4 + Real.sqrt 3) * u) / 2 / Real.sqrt (1 + u ^ 2)) := by ring
    _ = 0 := by rw [hu]; norm_num

private lemma starExamplePhases_complexOrder_re_pos :
    0 < (kuramotoComplexOrder starExamplePhases).re := by
  rw [kuramotoComplexOrder_def, Fintype.card_fin, Nat.cast_ofNat, ← Complex.ofReal_inv,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Fin.sum_univ_three]
  have hre : ∀ x : ℝ, (Complex.exp (Complex.I * (x : ℂ))).re = Real.cos x := fun x ↦ by
    rw [mul_comm, exp_ofReal_mul_I_re]
  simp only [Complex.add_re, hre, starExamplePhases_def, ↓reduceIte, Fin.isValue,
    one_ne_zero, Fin.reduceEq, Real.cos_neg]
  have hcosPos : 0 < Real.cos starExampleOffset := Real.cos_arctan_pos _
  have hsinPos : 0 < Real.sin starExampleOffset := Real.sin_arctan_pos.mpr (by positivity)
  have hcos0 : 0 < Real.cos (Real.pi / 6 - starExampleOffset) := by
    rw [Real.cos_sub, Real.cos_pi_div_six, Real.sin_pi_div_six]; positivity
  positivity

/-- The complex centroid of `starExamplePhases` is aligned along the positive real axis:
`kuramotoComplexOrder ϕ = (kuramotoOrderParam ϕ : ℂ)`. -/
theorem starExamplePhases_complexOrder_eq :
    kuramotoComplexOrder starExamplePhases = (kuramotoOrderParam starExamplePhases : ℂ) := by
  have hz :
      kuramotoComplexOrder starExamplePhases =
        ((kuramotoComplexOrder starExamplePhases).re : ℂ) :=
    Complex.ext rfl (by simp [starExamplePhases_complexOrder_im])
  rw [kuramotoOrderParam_def, ← kuramotoComplexOrder_def, hz, Complex.norm_real,
    Real.norm_of_nonneg starExamplePhases_complexOrder_re_pos.le]

/-- The explicit phase configuration `starExamplePhases` has strictly positive order parameter
`r > 0`. -/
theorem starExamplePhases_orderParam_pos :
    0 < kuramotoOrderParam starExamplePhases := by
  have hre :
      (kuramotoOrderParam starExamplePhases : ℂ) = kuramotoComplexOrder starExamplePhases :=
    starExamplePhases_complexOrder_eq.symm
  have hval :
      kuramotoOrderParam starExamplePhases = (kuramotoComplexOrder starExamplePhases).re := by
    simpa using congrArg Complex.re hre
  rw [hval]
  exact starExamplePhases_complexOrder_re_pos

/-- Non-vacuity instantiation of `star_synchronized_final_angular_speed` on `starGraph (0 : Fin 3)`
at `α = 0`, `σ = 2 / 3`, `Ω = 4 / 3`. -/
theorem starExample_final_angular_speed :
    (4 / 3 : ℝ) = starFinalAngularSpeed (Fintype.card (Fin 3)) 0 :=
  star_synchronized_final_angular_speed (c := (0 : Fin 3)) (by decide)
    starExampleTrajectory_isKuramotoSolution starExampleTrajectory_isRotatingFrameState

/-- Non-vacuity instantiation of `star_phase_locked_analytic` on `starGraph (0 : Fin 3)` at
`α = 0`, `σ = 2 / 3`, `Ω = 4 / 3`, and leaf `1 : Fin 3`. -/
theorem starExample_analytic :
    let n := Fintype.card (Fin 3)
    let r := kuramotoOrderParam starExamplePhases
    let kc := ((starGraph (0 : Fin 3)).degree 0 : ℝ)
    let kj := ((starGraph (0 : Fin 3)).degree 1 : ℝ)
    let disc :=
      (1 - Real.sin (starExamplePhases 0) ^ 2) *
        ((2 / 3 : ℝ) ^ 2 * (kc / kj) ^ (2 * (0 : ℝ)) -
          (degreeFrequency (starGraph (0 : Fin 3)) 1 - 4 / 3) ^ 2)
    Real.sin (starExamplePhases 0) =
        (degreeFrequency (starGraph (0 : Fin 3)) 0 - 4 / 3) /
          ((2 / 3) * (kc + 1) * r) * (kc / kj) ^ (0 : ℝ) ∧
      (Real.cos (starExamplePhases 1) =
        (-(degreeFrequency (starGraph (0 : Fin 3)) 1 - 4 / 3) *
            Real.sin (starExamplePhases 0) + Real.sqrt disc) /
          ((2 / 3) * (kc / kj) ^ (0 : ℝ)) ∨
       Real.cos (starExamplePhases 1) =
        (-(degreeFrequency (starGraph (0 : Fin 3)) 1 - 4 / 3) *
            Real.sin (starExamplePhases 0) - Real.sqrt disc) /
          ((2 / 3) * (kc / kj) ^ (0 : ℝ))) ∧
      starCriticalCoupling n 0 (degreeFrequency (starGraph (0 : Fin 3)) 1) (4 / 3) ≤ 2 / 3 :=
  star_phase_locked_analytic (c := (0 : Fin 3)) (by decide) (by norm_num : (0 : ℝ) < 2 / 3)
    starExampleTrajectory_isKuramotoSolution starExampleTrajectory_isRotatingFrameState
    starExamplePhases_orderParam_pos starExamplePhases_complexOrder_eq
    (j := (1 : Fin 3)) (by decide)

end ConcreteStarWitness

end Papers.arxiv_2301_08000
