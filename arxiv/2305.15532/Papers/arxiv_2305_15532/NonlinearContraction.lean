module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto de A. Capistrano-Filho, Boumediène
   Chentouf, Victor H. Gonzalez Martinez, Juan Ricardo Muñoz, "On the boundary stabilization of
   the KdV-KdV system with time-dependent delay", arXiv:2305.15532 (arXiv:2305.15532v1),
   https://arxiv.org/abs/2305.15532, DOI: https://doi.org/10.1016/j.nonrwa2024.104122. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2305.15532/README.md.
-/

public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2305_15532.BilinearEstimate
public import Papers.arxiv_2305_15532.InhomogeneousSource

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonlinear Contraction Well-Posedness for the KdV--KdV Time-Dependent Delay System

This module formalizes Theorem 2.7 (`\label{th:NLinSol}`) from Capistrano-Filho, Chentouf,
Gonzalez Martinez, and Muñoz (`arXiv:2305.15532v1`), proving local-in-time well-posedness and
existence and uniqueness of mild solutions in a closed ball of `BourgainSpace L T` via Banach's
contraction mapping theorem (`ContractingWith.exists_fixedPoint'`,
`ContractingWith.fixedPoint_unique'`).

## Main declarations

* `kdvPicardMap`: nonlinear Picard contraction map `w ↦ S(u₀, -N(w))` on `BourgainSpace L T`,
  combining the inhomogeneous linear operator `kdvSourceBourgainSol` with the spatial bilinear
  nonlinearity `-kdvNonlinBochnerL1 hL w`.
* `kdvPicardMildSol`: full phase-space mild trajectory `t ↦ W(t, 0) u₀ - ∫₀ᵗ W(t, s) (N(w s), 0)`
  in `C([0, T], PhaseSpace L)`.
* `kdvPicardMap_contPart_apply`, `kdvPicardMap_h1Part_mem_h01`: compatibility between the Bourgain
  trajectory and the full Duhamel mild state, and a.e. `[H₀¹(0, L)]²` spatial regularity.
* `norm_kdvPicardMap_le`, `norm_kdvPicardMap_sub_le`: ball-invariance and local Lipschitz estimates
  in `BourgainSpace L T`.
* `kdv_nonlinear_contraction_wellPosed`: Theorem 2.7 (`\label{th:NLinSol}`) giving `δ > 0` such that
  every `u₀ : PhaseSpace L` with `‖u₀‖ < δ` admits a closed ball `Metric.closedBall 0 R` on which
  `kdvPicardMap` is a self-contraction with contraction constant `θ = 1 / 2 < 1` and possesses a
  unique fixed point `w ∈ Metric.closedBall 0 R`, whose induced mild trajectory
  `u := kdvPicardMildSol ... u₀ w` satisfies `u 0 = u₀` and `(u t).fst = w.contPart t`.

## Source correspondence

* `KdV-KdV-Boundary-time-dep-delay.tex` (`arXiv:2305.15532v1`):
  * Theorem 2.7 (`\label{th:NLinSol}`, lines 743--770): `kdvPicardMap`, `kdvPicardMildSol`,
    `norm_kdvPicardMap_le`, `norm_kdvPicardMap_sub_le`, `kdv_nonlinear_contraction_wellPosed`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped NNReal

namespace Papers.arxiv_2305_15532

private lemma kdvNonlinBochnerL1_zero {L T : ℝ} (hL : 0 < L) :
    kdvNonlinBochnerL1 (T := T) hL 0 = 0 := by
  have hz_sp : kdvNonlinSpatial hL 0 = 0 := by
    rw [kdvNonlinSpatial_def]
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ ?_
    · change h1MulDerivCLM hL 0 0 + h1MulDerivCLM hL 0 0 = 0; simp
    · change h1MulDerivCLM hL 0 0 = 0; simp
  apply Lp.ext
  filter_upwards [kdvNonlinBochnerL1_ae hL (0 : BourgainSpace L T),
    Lp.coeFn_zero (PairL2 L) 1 (volume.restrict (Ioo (0 : ℝ) T)),
    Lp.coeFn_zero (PairH1 L) 2 (volume.restrict (Ioo (0 : ℝ) T))] with t h1 hz hh0
  have hh_zero : (0 : BourgainSpace L T).h1Part t = 0 := by
    rw [BourgainSpace.h1Part_zero, hh0]; rfl
  rw [h1, hz, Pi.zero_apply, hh_zero, hz_sp]

private lemma norm_kdvNonlinBochnerL1_le {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (w : BourgainSpace L T) :
    ‖kdvNonlinBochnerL1 hL w‖ ≤ kdvBilinearConst L T * T ^ (1 / 4 : ℝ) * ‖w‖ ^ 2 := by
  have h := norm_kdvNonlinBochnerL1_sub_le hL hT w 0
  rw [kdvNonlinBochnerL1_zero hL, sub_zero, sub_zero, norm_zero, add_zero] at h
  exact h.trans_eq (by ring)

/-- Nonlinear Picard map `Φ(w) := kdvSourceBourgainSol hL hτ hgain hT u₀ (-kdvNonlinBochnerL1 hL w)`
on `BourgainSpace L T` for the nonlinear KdV--KdV time-dependent delay system (`\label{eq:KdV-KdV}`,
Theorem 2.7). -/
def kdvPicardMap {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T)
    (u₀ : PhaseSpace L) (w : BourgainSpace L T) : BourgainSpace L T :=
  kdvSourceBourgainSol hL hτ hgain hT u₀ (-kdvNonlinBochnerL1 hL w)

theorem kdvPicardMap_def {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T)
    (u₀ : PhaseSpace L) (w : BourgainSpace L T) :
    kdvPicardMap hL hτ hgain hT u₀ w =
      kdvSourceBourgainSol hL hτ hgain hT u₀ (-kdvNonlinBochnerL1 hL w) := by rfl

/-- Full phase-space mild trajectory `C([0, T], PhaseSpace L)` associated to `(u₀, w)` via the
Duhamel formula `u(t) = W(t, 0) u₀ - ∫₀ᵗ W(t, s) (kdvNonlinSpatial hL (w.h1Part s), 0) ds`. -/
def kdvPicardMildSol {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T)
    (u₀ : PhaseSpace L) (w : BourgainSpace L T) : C(Icc (0 : ℝ) T, PhaseSpace L) :=
  kdvSourceMildSol hL hτ hgain hT u₀ (-kdvNonlinBochnerL1 hL w)

theorem kdvPicardMildSol_def {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T)
    (u₀ : PhaseSpace L) (w : BourgainSpace L T) :
    kdvPicardMildSol hL hτ hgain hT u₀ w =
      kdvSourceMildSol hL hτ hgain hT u₀ (-kdvNonlinBochnerL1 hL w) := by rfl

/-- Initial condition `kdvPicardMildSol ... u₀ w 0 = u₀`. -/
@[simp]
theorem kdvPicardMildSol_zero {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T)
    (u₀ : PhaseSpace L) (w : BourgainSpace L T) :
    kdvPicardMildSol hL hτ hgain hT u₀ w ⟨0, left_mem_Icc.mpr hT.le⟩ = u₀ :=
  kdvSourceMildSol_zero hL hτ hgain hT u₀ _

/-- Compatibility between `contPart` of `kdvPicardMap` and the spatial component of
`kdvPicardMildSol` on `[0, T]`. -/
@[simp]
theorem kdvPicardMap_contPart_apply {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T)
    (u₀ : PhaseSpace L) (w : BourgainSpace L T) (t : Icc (0 : ℝ) T) :
    (kdvPicardMap hL hτ hgain hT u₀ w).contPart t =
      (kdvPicardMildSol hL hτ hgain hT u₀ w t).fst :=
  kdvSourceBourgainSol_contPart_apply hL hτ hgain hT u₀ (-kdvNonlinBochnerL1 hL w) t

/-- Almost-everywhere homogeneous Dirichlet regularity `(kdvPicardMap ... u₀ w).h1Part t ∈ [H₀¹]²`
on `(0, T)`. -/
theorem kdvPicardMap_h1Part_mem_h01 {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T)
    (u₀ : PhaseSpace L) (w : BourgainSpace L T) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      ((kdvPicardMap hL hτ hgain hT u₀ w).h1Part t).fst ∈ SpatialH01Submodule L ∧
        ((kdvPicardMap hL hτ hgain hT u₀ w).h1Part t).snd ∈ SpatialH01Submodule L :=
  kdvSourceBourgainSol_h1Part_mem_h01 hL hτ hgain hT u₀ (-kdvNonlinBochnerL1 hL w)

/-- Ball-invariance norm bound for `kdvPicardMap` in `BourgainSpace L T` (`\label{th:NLinSol}`). -/
theorem norm_kdvPicardMap_le {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T)
    (u₀ : PhaseSpace L) (w : BourgainSpace L T) :
    ‖kdvPicardMap hL hτ hgain hT u₀ w‖ ≤
      kdvSourceConst α β d (τ 0) L T *
        (‖u₀‖ + kdvBilinearConst L T * T ^ (1 / 4 : ℝ) * ‖w‖ ^ 2) := by
  rw [kdvPicardMap_def]
  have h1 := kdvSourceBourgainSol_norm_le hL hτ hgain hT u₀ (-kdvNonlinBochnerL1 hL w)
  rw [norm_neg] at h1
  have hC_nn := (kdvSourceConst_pos hL hT hτ.tau_zero_pos hgain).le
  exact h1.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (norm_kdvNonlinBochnerL1_le hL hT w)) hC_nn)

/-- Local Lipschitz / contraction difference bound for `kdvPicardMap` in `BourgainSpace L T`
(`\label{th:NLinSol}`). -/
theorem norm_kdvPicardMap_sub_le {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T)
    (u₀ : PhaseSpace L) (w₁ w₂ : BourgainSpace L T) :
    ‖kdvPicardMap hL hτ hgain hT u₀ w₁ - kdvPicardMap hL hτ hgain hT u₀ w₂‖ ≤
      kdvSourceConst α β d (τ 0) L T * kdvBilinearConst L T * T ^ (1 / 4 : ℝ) *
        (‖w₁‖ + ‖w₂‖) * ‖w₁ - w₂‖ := by
  rw [kdvPicardMap_def, kdvPicardMap_def, kdvSourceBourgainSol_sub, sub_self]
  have hsub_eq : -kdvNonlinBochnerL1 hL w₁ - -kdvNonlinBochnerL1 hL w₂ =
      -(kdvNonlinBochnerL1 hL w₁ - kdvNonlinBochnerL1 hL w₂) := by abel
  rw [hsub_eq]
  have h1 := kdvSourceBourgainSol_norm_le hL hτ hgain hT 0
    (-(kdvNonlinBochnerL1 hL w₁ - kdvNonlinBochnerL1 hL w₂))
  rw [norm_zero, zero_add, norm_neg] at h1
  have hC_nn := (kdvSourceConst_pos hL hT hτ.tau_zero_pos hgain).le
  refine h1.trans <| (mul_le_mul_of_nonneg_left (norm_kdvNonlinBochnerL1_sub_le hL hT w₁ w₂)
    hC_nn).trans_eq ?_
  ring

/-- **Theorem 2.7 (`\label{th:NLinSol}`)**: for every `0 < L`, `0 < T`, admissible time-varying
delay `IsAdmissibleDelay M d τ`, and feedback gain `IsFeedbackGain α β d` (including `β = 0`),
there exists a small-data radius `δ > 0` such that for every initial datum `u₀ : PhaseSpace L` with
`‖u₀‖ < δ`, there exist `R > 0` and contraction ratio `θ : ℝ≥0` (`θ < 1`) such that:
1. `kdvPicardMap` maps `Metric.closedBall 0 R` into itself and is `ContractingWith θ` on
   `Metric.closedBall 0 R`.
2. There exists a unique fixed point `w ∈ Metric.closedBall 0 R` of `kdvPicardMap`, whose full
   Duhamel mild trajectory `u := kdvPicardMildSol hL hτ hgain hT u₀ w` satisfies `u 0 = u₀`,
   `(u t).fst = w.contPart t` on `[0, T]`, and `w.h1Part t ∈ [H₀¹(0, L)]²` a.e. on `(0, T)`. -/
theorem kdv_nonlinear_contraction_wellPosed {L M d α β T : ℝ} {τ : ℝ → ℝ}
    (hL : 0 < L) (hτ : IsAdmissibleDelay M d τ) (hgain : IsFeedbackGain α β d) (hT : 0 < T) :
    ∃ δ > 0, ∀ u₀ : PhaseSpace L, ‖u₀‖ < δ →
      ∃ R > 0, ∃ θ : ℝ≥0, θ < 1 ∧
        ∃ hmap : MapsTo (kdvPicardMap hL hτ hgain hT u₀)
            (closedBall (0 : BourgainSpace L T) R) (closedBall (0 : BourgainSpace L T) R),
          ContractingWith θ
            (hmap.restrict (kdvPicardMap hL hτ hgain hT u₀)
              (closedBall (0 : BourgainSpace L T) R)
              (closedBall (0 : BourgainSpace L T) R)) ∧
          ∃! w : BourgainSpace L T,
            w ∈ closedBall (0 : BourgainSpace L T) R ∧
              kdvPicardMap hL hτ hgain hT u₀ w = w ∧
              kdvPicardMildSol hL hτ hgain hT u₀ w ⟨0, left_mem_Icc.mpr hT.le⟩ = u₀ ∧
              (∀ t : Icc (0 : ℝ) T,
                w.contPart t = (kdvPicardMildSol hL hτ hgain hT u₀ w t).fst) ∧
              (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
                (w.h1Part t).fst ∈ SpatialH01Submodule L ∧
                  (w.h1Part t).snd ∈ SpatialH01Submodule L) := by
  have : Fact (0 < T) := ⟨hT⟩
  set C : ℝ := kdvSourceConst α β d (τ 0) L T
  set K : ℝ := kdvBilinearConst L T
  set q : ℝ := T ^ (1 / 4 : ℝ)
  have hC : 0 < C := kdvSourceConst_pos hL hT hτ.tau_zero_pos hgain
  have hK : 0 < K := kdvBilinearConst_pos hL hT
  have hq : 0 < q := Real.rpow_pos_of_pos hT _
  set A : ℝ := C * K * q
  have hA : 0 < A := by positivity
  set R : ℝ := 1 / (4 * A)
  set δ : ℝ := 1 / (8 * C * A)
  have hR : 0 < R := by positivity
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, fun u₀ hu₀ ↦ ?_⟩
  set θ : ℝ≥0 := ⟨(1 / 2 : ℝ), by norm_num⟩
  have hθ_lt : θ < 1 := by exact_mod_cast (by norm_num : (1 / 2 : ℝ) < 1)
  have hCR : A * R = 1 / 4 := by dsimp [R]; field_simp [hA.ne']
  have hmap : MapsTo (kdvPicardMap hL hτ hgain hT u₀)
      (closedBall (0 : BourgainSpace L T) R) (closedBall (0 : BourgainSpace L T) R) := by
    intro w hw
    rw [mem_closedBall, dist_zero_right] at hw ⊢
    have hbd := norm_kdvPicardMap_le hL hτ hgain hT u₀ w
    have hCδ : C * δ = R / 2 := by dsimp [δ, R]; field_simp [hC.ne', hA.ne']; ring
    have hCu₀ : C * ‖u₀‖ ≤ R / 2 := (mul_lt_mul_of_pos_left hu₀ hC).le.trans_eq hCδ
    have hw2 : ‖w‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg w) hw 2
    have hnl : C * (K * q * ‖w‖ ^ 2) ≤ A * R ^ 2 :=
      (by dsimp [A]; ring : C * (K * q * ‖w‖ ^ 2) = A * ‖w‖ ^ 2) ▸
        mul_le_mul_of_nonneg_left hw2 hA.le
    have hAR2 : A * R ^ 2 = R / 4 := by
      calc A * R ^ 2 = (A * R) * R := by ring
        _ = (1 / 4 : ℝ) * R := by rw [hCR]
        _ = R / 4 := by ring
    have hrhs : C * (‖u₀‖ + K * q * ‖w‖ ^ 2) ≤ R := by
      calc C * (‖u₀‖ + K * q * ‖w‖ ^ 2) = C * ‖u₀‖ + C * (K * q * ‖w‖ ^ 2) := by ring
        _ ≤ R / 2 + A * R ^ 2 := add_le_add hCu₀ hnl
        _ = R / 2 + R / 4 := by rw [hAR2]
        _ ≤ R := by linarith only [hR]
    exact hbd.trans hrhs
  have hcontr : ContractingWith θ
      (hmap.restrict (kdvPicardMap hL hτ hgain hT u₀)
        (closedBall (0 : BourgainSpace L T) R)
        (closedBall (0 : BourgainSpace L T) R)) := by
    refine ⟨hθ_lt, LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, MapsTo.val_restrict_apply,
      MapsTo.val_restrict_apply, dist_eq_norm, dist_eq_norm]
    have hw1 : ‖w₁.1‖ ≤ R := by have h := mem_closedBall.mp w₁.2; rwa [dist_zero_right] at h
    have hw2 : ‖w₂.1‖ ≤ R := by have h := mem_closedBall.mp w₂.2; rwa [dist_zero_right] at h
    have hlip := norm_kdvPicardMap_sub_le hL hτ hgain hT u₀ w₁.1 w₂.1
    have hcoef : C * K * q * (‖w₁.1‖ + ‖w₂.1‖) ≤ (θ : ℝ) := by
      calc C * K * q * (‖w₁.1‖ + ‖w₂.1‖) = A * (‖w₁.1‖ + ‖w₂.1‖) := by dsimp [A]
        _ ≤ A * (R + R) := mul_le_mul_of_nonneg_left (add_le_add hw1 hw2) hA.le
        _ = 2 * (A * R) := by ring
        _ = (θ : ℝ) := by rw [hCR]; change 2 * (1 / 4 : ℝ) = (1 / 2 : ℝ); norm_num
    exact hlip.trans (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _))
  obtain ⟨w_fix, hw_mem, hw_fp, _, _⟩ := hcontr.exists_fixedPoint'
    (isClosed_closedBall.isComplete) hmap (mem_closedBall_self hR.le) (edist_ne_top _ _)
  refine ⟨R, hR, θ, hθ_lt, hmap, hcontr, w_fix, ⟨hw_mem, hw_fp,
    kdvPicardMildSol_zero hL hτ hgain hT u₀ w_fix, ?_, ?_⟩, ?_⟩
  · intro t
    have hpt := kdvPicardMap_contPart_apply hL hτ hgain hT u₀ w_fix t
    rwa [hw_fp] at hpt
  · have hmem := kdvPicardMap_h1Part_mem_h01 hL hτ hgain hT u₀ w_fix
    rwa [hw_fp] at hmem
  · rintro w' ⟨hw'_mem, hw'_fp, _⟩
    have h1 : Function.IsFixedPt (hmap.restrict (kdvPicardMap hL hτ hgain hT u₀)
        (closedBall (0 : BourgainSpace L T) R)
        (closedBall (0 : BourgainSpace L T) R)) ⟨w', hw'_mem⟩ :=
      Subtype.ext hw'_fp
    have h2 : Function.IsFixedPt (hmap.restrict (kdvPicardMap hL hτ hgain hT u₀)
        (closedBall (0 : BourgainSpace L T) R)
        (closedBall (0 : BourgainSpace L T) R)) ⟨w_fix, hw_mem⟩ :=
      Subtype.ext hw_fp
    exact congrArg Subtype.val (hcontr.fixedPoint_unique' h1 h2)

end Papers.arxiv_2305_15532

end
