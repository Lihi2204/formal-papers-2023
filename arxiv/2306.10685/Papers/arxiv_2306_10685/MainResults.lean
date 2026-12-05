module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dixi Wang, Cheng Yu, "Learning operators
   for identifying weak solutions to the Navier-Stokes equations", arXiv:2306.10685 (v1),
   https://arxiv.org/abs/2306.10685. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_10685.LerayHopf2D
public import Papers.arxiv_2306_10685.MainResults3D

import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Main Operator-Learning Results (`arXiv:2306.10685v1`, Theorem 2.7 & Non-Vacuity)

This module completes the main results of Dixi Wang and Cheng Yu,
*"Learning operators for identifying weak solutions to the Navier-Stokes equations"*
(`arXiv:2306.10685v1`, `lop83.tex`), proving Theorem 2.7 (`thm:ICNS_2D`, `lop83.tex:761-769`,
`1199-1235`) for arbitrary 2D Leray-Hopf solution operators on `closedBall (0 : H 2) R`,
together with an unconditional non-degenerate joint-hypothesis witness.

See `Papers/arxiv-2306.10685/MainResults3D.lean` for Theorems 2.8 and 2.9 (`thm:ICNS_3D_lowdim`,
`thm:low bound`), multi-mode 3D convectively invariant shear subspaces, and their unconditional
non-degenerate joint-hypothesis witnesses.
-/

public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace NNReal Real UnitAddTorus

namespace Papers.arxiv_2306_10685

/-! ### 1. Theorem 2.7 (`thm:ICNS_2D`, `lop83.tex:761-769, 1199-1235`) -/

section Theorem27

/-- Theorem 2.7 (`thm:ICNS_2D`, `lop83.tex:761-769, 1199-1235`, repaired sharp form):
there exists a universal constant `C₂ > 0` such that for any `ν, T, R, ε > 0`, any Borel
probability measure `P` supported on `closedBall (0 : H 2) R`, and any operator `Ψ : H 2 → Y 2 T`
mapping every initial field `x ∈ closedBall (0 : H 2) R` to a 2D Leray-Hopf weak solution of the
incompressible Navier-Stokes equations:

1. By 2D uniqueness (`lerayHopf2D_unique`), `Ψ` coincides on `closedBall (0 : H 2) R` with the
   canonical solution operator `lerayHopfSolOp2D ν T hν hT.le`, and hence is Lipschitz on
   `closedBall (0 : H 2) R` with uniform-in-`T` constant `LΨ = (1 / √ν) * exp(C₂ R² / ν²)`.
2. There exist encoding/decoding dimensions `dH, dY > 0`, sample size `N > 0`, depth and parameter
   counts `L, r` bounded by the explicit `dH`-only constants
   `NeuralNetwork.ANN.lipRateDepthConst dH` and `NeuralNetwork.ANN.lipRateParamConst dH`, and a
   ReLU neural network `Γ_NN ∈ FNNClass dH dY L r R` achieving double-expectation squared
   `Y`-error `< ε`. -/
theorem approx_2d_lerayHopf :
    ∃ C₂ > 0, ∀ {ν T R ε : ℝ} (hν : 0 < ν) (hT : 0 < T) (hR : 0 < R) (hε : 0 < ε)
      {mH : MeasurableSpace (H 2)} [@BorelSpace (H 2) _ mH]
      {P : @Measure (H 2) mH} [@IsProbabilityMeasure (H 2) mH P],
      P (Metric.closedBall (0 : H 2) R)ᶜ = 0 →
      ∀ {Ψ : H 2 → Y 2 T},
        (∀ x ∈ Metric.closedBall (0 : H 2) R, ∃ u : ℝ → V 2,
          IsLerayHopfWeakSol 2 ν T x u ∧ (Ψ x : ℝ → V 2) =ᵐ[timeMeasure T] u) →
        let _ : MeasurableSpace (H 2) := mH
        let LΨ : ℝ≥0 := ((1 / Real.sqrt ν) * Real.exp (C₂ * R ^ 2 / ν ^ 2)).toNNReal
        LipschitzOnWith LΨ Ψ (Metric.closedBall (0 : H 2) R) ∧
        ∃ (dH dY N : ℕ), 0 < dH ∧ 0 < dY ∧ 0 < N ∧
          ∃ (L r : ℕ), ∃ Γ_NN ∈ FNNClass dH dY L r R,
            (L : ℝ) ≤ NeuralNetwork.ANN.lipRateDepthConst dH *
              (Real.log (R * (Real.sqrt dH * LΨ + 1) * Real.sqrt dY / (Real.sqrt ε / 2) + 1) +
                1) ∧
            (r : ℝ) ≤ NeuralNetwork.ANN.lipRateParamConst dH *
              (R * (Real.sqrt dH * LΨ + 1) * Real.sqrt dY / (Real.sqrt ε / 2) + 1) ^ dH *
              (Real.log (R * (Real.sqrt dH * LΨ + 1) * Real.sqrt dY / (Real.sqrt ε / 2) + 1) +
                1) ∧
            ∫ _ : Fin N → H 2, ∫ x : H 2,
                ‖psiNN 2 (by norm_num) T hT dH dY Γ_NN x - Ψ x‖ ^ 2 ∂P
                  ∂(Measure.pi fun _ ↦ P) < ε := by
  obtain ⟨C₂, hC₂, hlip_all⟩ := exists_lipschitzOnWith_lerayHopfSolOp2D
  refine ⟨C₂, hC₂, fun {ν T R ε} hν hT hR hε {mH} _ {P} _ hsupp {Ψ} hΨ ↦ ?_⟩
  let _ : MeasurableSpace (H 2) := mH
  have hlip_can := hlip_all hν hT.le hR.le
  have hEqOn : Set.EqOn Ψ (lerayHopfSolOp2D ν T hν hT.le) (Metric.closedBall (0 : H 2) R) := by
    intro x hx
    obtain ⟨u, hu_sol, hu_ae⟩ := hΨ x hx
    exact eq_lerayHopfSolOp2D_of_isLerayHopfWeakSol hν hT.le hu_sol hu_ae
  have hlip_Ψ : LipschitzOnWith ((1 / Real.sqrt ν) * Real.exp (C₂ * R ^ 2 / ν ^ 2)).toNNReal Ψ
      (Metric.closedBall (0 : H 2) R) := fun x hx y hy ↦ by
    rw [hEqOn hx, hEqOn hy]
    exact hlip_can hx hy
  obtain ⟨dH, dY, N, hdH_ge, hdY_pos, hN_pos, L, r, Γ_NN, hΓ, hL, hr, herr⟩ :=
    exists_fnn_approx_of_lipschitz (by norm_num : 2 ≤ 2) hT hR hsupp hlip_Ψ hε 1
  exact ⟨hlip_Ψ, dH, dY, N, lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_left 1 1) hdH_ge),
    hdY_pos, hN_pos, L, r, Γ_NN, hΓ, hL, hr, herr⟩

/-- Canonical specialization of Theorem 2.7 (`thm:ICNS_2D`) to `lerayHopfSolOp2D ν T hν hT.le`,
which is globally continuous, Borel measurable, and maps every `x : H 2` to its unique 2D
Leray-Hopf weak solution. -/
theorem approx_2d_lerayHopf_canonical :
    ∃ C₂ > 0, ∀ {ν T R ε : ℝ} (hν : 0 < ν) (hT : 0 < T) (hR : 0 < R) (hε : 0 < ε)
      {mH : MeasurableSpace (H 2)} [@BorelSpace (H 2) _ mH]
      {P : @Measure (H 2) mH} [@IsProbabilityMeasure (H 2) mH P],
      P (Metric.closedBall (0 : H 2) R)ᶜ = 0 →
      let _ : MeasurableSpace (H 2) := mH
      let LΨ : ℝ≥0 := ((1 / Real.sqrt ν) * Real.exp (C₂ * R ^ 2 / ν ^ 2)).toNNReal
      LipschitzOnWith LΨ (lerayHopfSolOp2D ν T hν hT.le) (Metric.closedBall (0 : H 2) R) ∧
      ∃ (dH dY N : ℕ), 0 < dH ∧ 0 < dY ∧ 0 < N ∧
        ∃ (L r : ℕ), ∃ Γ_NN ∈ FNNClass dH dY L r R,
          (L : ℝ) ≤ NeuralNetwork.ANN.lipRateDepthConst dH *
            (Real.log (R * (Real.sqrt dH * LΨ + 1) * Real.sqrt dY / (Real.sqrt ε / 2) + 1) + 1) ∧
          (r : ℝ) ≤ NeuralNetwork.ANN.lipRateParamConst dH *
            (R * (Real.sqrt dH * LΨ + 1) * Real.sqrt dY / (Real.sqrt ε / 2) + 1) ^ dH *
            (Real.log (R * (Real.sqrt dH * LΨ + 1) * Real.sqrt dY / (Real.sqrt ε / 2) + 1) + 1) ∧
          ∫ _ : Fin N → H 2, ∫ x : H 2,
              ‖psiNN 2 (by norm_num) T hT dH dY Γ_NN x - lerayHopfSolOp2D ν T hν hT.le x‖ ^ 2 ∂P
                ∂(Measure.pi fun _ ↦ P) < ε := by
  obtain ⟨C₂, hC₂, hall⟩ := approx_2d_lerayHopf
  exact ⟨C₂, hC₂, fun {ν T R ε} hν hT hR hε {mH} _ {P} _ hsupp ↦
    hall hν hT hR hε hsupp (fun x _ ↦ exists_isLerayHopfWeakSol_two hν hT.le x)⟩

end Theorem27

/-! ### 2. Unconditional Non-Degenerate Joint-Hypothesis Witness for Theorem 2.7 -/

section NonVacuity2D

/-- Unconditional non-degenerate joint-hypothesis witness for `approx_2d_lerayHopf`: exhibits
concrete parameters `ν = T = R = ε = 1`, a non-Dirac Borel probability measure
`P = (1/2) δ_{w₀} + (1/2) δ_{w₁}` supported on two distinct orthonormal 2D Stokes eigenmodes in
`closedBall (0 : H 2) 1` (so `∀ x, P {x} ≠ 1`), and the canonical 2D Leray-Hopf solution operator
`Ψ = lerayHopfSolOp2D 1 1 one_pos zero_le_one`, simultaneously satisfying all hypotheses of
Theorem 2.7 (`approx_2d_lerayHopf`). -/
theorem nonvacuity_approx_2d_lerayHopf :
    let _ : MeasurableSpace (H 2) := borel (H 2)
    ∃ (ν T R ε : ℝ) (P : Measure (H 2)) (Ψ : H 2 → Y 2 T),
      BorelSpace (H 2) ∧
      0 < ν ∧ 0 < T ∧ 0 < R ∧ 0 < ε ∧
      IsProbabilityMeasure P ∧
      (∀ x : H 2, P {x} ≠ 1) ∧
      P (Metric.closedBall (0 : H 2) R)ᶜ = 0 ∧
      (∀ x ∈ Metric.closedBall (0 : H 2) R, ∃ u : ℝ → V 2,
        IsLerayHopfWeakSol 2 ν T x u ∧ (Ψ x : ℝ → V 2) =ᵐ[timeMeasure T] u) := by
  let _ : MeasurableSpace (H 2) := borel (H 2)
  have hBorel : BorelSpace (H 2) := ⟨rfl⟩
  let e := UnitAddTorus.stokesEigenbasis 2 (by norm_num) (2 * Real.pi)
  let u₀ : H 2 := e 0
  let u₁ : H 2 := e 1
  have horth := e.orthonormal
  have hu₀_norm : ‖u₀‖ = 1 := horth.1 0
  have hu₁_norm : ‖u₁‖ = 1 := horth.1 1
  have hu_ne : u₀ ≠ u₁ := fun h ↦ by
    have h0 : ⟪u₀, u₁⟫_ℝ = 0 := horth.2 (by decide : (0 : ℕ) ≠ 1)
    rw [h, real_inner_self_eq_norm_sq, hu₁_norm] at h0
    norm_num at h0
  let P : Measure (H 2) := (1 / 2 : ℝ≥0∞) • Measure.dirac u₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac u₁
  have hP_prob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    simp only [P, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
    exact ENNReal.add_halves 1
  have hhalf_ne : (1 / 2 : ℝ≥0∞) ≠ 1 := fun heq ↦ by
    have hbad := congrArg ENNReal.toReal heq
    norm_num at hbad
  have hP_nonDirac : ∀ x : H 2, P {x} ≠ 1 := by
    intro x
    have hmeas : MeasurableSet ({x} : Set (H 2)) := measurableSet_singleton x
    simp only [P, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hmeas]
    by_cases h0 : u₀ = x
    · have h1 : u₁ ≠ x := fun h ↦ hu_ne (h0.trans h.symm)
      rw [Set.indicator_of_mem (Set.mem_singleton_iff.2 h0),
        Set.indicator_of_notMem (Set.mem_singleton_iff.not.2 h1),
        Pi.one_apply, mul_one, mul_zero, add_zero]
      exact hhalf_ne
    · by_cases h1 : u₁ = x
      · rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.2 h0),
          Set.indicator_of_mem (Set.mem_singleton_iff.2 h1),
          Pi.one_apply, mul_zero, mul_one, zero_add]
        exact hhalf_ne
      · rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.2 h0),
          Set.indicator_of_notMem (Set.mem_singleton_iff.not.2 h1),
          mul_zero, add_zero]
        exact zero_ne_one
  have hB_meas : MeasurableSet (Metric.closedBall (0 : H 2) 1)ᶜ :=
    isClosed_closedBall.measurableSet.compl
  have hu₀_mem : u₀ ∈ Metric.closedBall (0 : H 2) 1 := by
    rw [mem_closedBall, dist_zero_right, hu₀_norm]
  have hu₁_mem : u₁ ∈ Metric.closedBall (0 : H 2) 1 := by
    rw [mem_closedBall, dist_zero_right, hu₁_norm]
  have hP_supp : P (Metric.closedBall (0 : H 2) 1)ᶜ = 0 := by
    have h0 : Measure.dirac u₀ (Metric.closedBall (0 : H 2) 1)ᶜ = 0 := by
      rw [Measure.dirac_apply' _ hB_meas, Set.indicator_of_notMem (Set.notMem_compl_iff.2 hu₀_mem)]
    have h1 : Measure.dirac u₁ (Metric.closedBall (0 : H 2) 1)ᶜ = 0 := by
      rw [Measure.dirac_apply' _ hB_meas, Set.indicator_of_notMem (Set.notMem_compl_iff.2 hu₁_mem)]
    simp [P, h0, h1]
  refine ⟨1, 1, 1, 1, P, lerayHopfSolOp2D 1 1 one_pos zero_le_one, hBorel, one_pos, one_pos,
    one_pos, one_pos, hP_prob, hP_nonDirac, hP_supp, fun x _ ↦
      exists_isLerayHopfWeakSol_two one_pos zero_le_one x⟩

end NonVacuity2D

end Papers.arxiv_2306_10685
