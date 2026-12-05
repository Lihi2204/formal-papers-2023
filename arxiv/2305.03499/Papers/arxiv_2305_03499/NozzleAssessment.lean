module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Ancourt, Jacques Peter, Olivier
   Atinault, "Adjoint and direct characteristic equations for two-dimensional compressible Euler
   flows", arXiv:2305.03499 (v1), https://arxiv.org/abs/2305.03499v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03499.Defs
public import Papers.arxiv_2305_03499.CauchySystem
public import Papers.arxiv_2305_03499.CofactorFormulas
public import Papers.arxiv_2305_03499.StreamtraceEquations
public import Papers.arxiv_2305_03499.CharacteristicEquations
public import Papers.arxiv_2305_03499.PotentialFlow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Nozzle Assessment Integrals, Adjoint Characteristic Compatibility & Discrepancy Counterexamples

Direct and adjoint nozzle characteristic assessment integrals (§4.2–§4.3), derivation of the
adjoint `C±` compatibility equation `adjointCharForm = 0` from the adjoint Cauchy system
(`e_cadj`), non-vacuity witness for supersonic calorically perfect air flow (`γ = 7/5 = 1.4`),
and explicit counterexamples for the three minor statement discrepancies documented in
`Papers/arxiv_2305_03499/README.md` (`## Formalization Notes`).

## Main declarations

- Nozzle characteristic assessment integrals & Cauchy derivations (§2.2, §4.2–§4.3):
  `directCharIntegral_eq_sum_subIntegrals`, `directCharIntegral_eq_zero_of_charEq`,
  `directCharIntegral_eq_zero_of_eulerCauchy`, `adjointStreamtraceIntegral1_eq_zero_of_adjointEq`,
  `adjointStreamtraceIntegral2_eq_zero_of_adjointEq`,
  `adjointStreamtraceIntegrals_eq_zero_of_adjointCauchy`,
  `adjointCharForm_eq_zero_of_adjointCauchy`, `adjointCharIntegral_eq_zero_of_adjointEq`,
  `adjointCharIntegral_eq_zero_of_adjointCauchy`.
- Supersonic physical state witness (`γ = 1.4`): `airSupersonicState`,
  `isSupersonicState2D_airSupersonicState`.
- Compiling discrepancy counterexamples: `minorX_0_2_sign_counterexample`,
  `sonic_streamtrace_minor_counterexample`,
  `pressure_div_rpow_prefactor_counterexample`.

## Source correspondence

- `article_arxiv_v3.tex` §2.2 & §4.2–§4.3 (lines 221–255, 1027–1086): adjoint Cauchy system
  `e_cadj` and direct/adjoint characteristic assessment integrals `Ξ C±`, `Ξ C±_k`,
  `Ξ_{adj} S¹`, `Ξ_{adj} S²`, `Ξ_{adj} C±`.
- `article_arxiv_v3.tex` §2.3 (lines 378, 389), §3.3 (lines 865, 874): discrepancy counterexamples.
-/

public section

namespace Papers.arxiv_2305_03499

open Matrix

noncomputable section

/-! ### 1. Nozzle Characteristic Assessment Integrals & Adjoint Compatibility (§2.2, §4.2–§4.3) -/

/-- Additive decomposition of the direct characteristic residual integral `Ξ C±` into its four
component sub-integrals `Ξ C±_1 + Ξ C±_2 + Ξ C±_3 + Ξ C±_4` (§4.2, line 1047). -/
theorem directCharIntegral_eq_sum_subIntegrals (γ a b : ℝ) (u v t : ℝ → ℝ)
    (dW : ℝ → Fin 4 → ℝ)
    (hint0 : IntervalIntegrable
      (fun s ↦ (γ - 1) * kineticEnergy (u s) (v s) * (u s + t s * v s) * dW s 0)
      MeasureTheory.volume a b)
    (hint1 : IntervalIntegrable
      (fun s ↦ (γ * u s * (u s + t s * v s) - 2 * kineticEnergy (u s) (v s)) * dW s 1)
      MeasureTheory.volume a b)
    (hint2 : IntervalIntegrable
      (fun s ↦ (γ * v s * (u s + t s * v s) - 2 * kineticEnergy (u s) (v s) * t s) * dW s 2)
      MeasureTheory.volume a b)
    (hint3 : IntervalIntegrable
      (fun s ↦ (γ - 1) * (u s + t s * v s) * dW s 3)
      MeasureTheory.volume a b) :
    directCharIntegral γ a b u v t dW =
      ∑ k : Fin 4, directCharSubIntegral γ a b u v t dW k := by
  rw [Fin.sum_univ_four, directCharIntegral_def, directCharSubIntegral_zero,
    directCharSubIntegral_one, directCharSubIntegral_two, directCharSubIntegral_three]
  have hint0' : IntervalIntegrable
      (fun s ↦ (γ - 1) * kineticEnergy (u s) (v s) * (u s + t s * v s) * dW s 0)
      MeasureTheory.volume a b := hint0
  have hint1' : IntervalIntegrable
      (fun s ↦ -((γ * u s * (u s + t s * v s) - 2 * kineticEnergy (u s) (v s)) * dW s 1))
      MeasureTheory.volume a b := hint1.neg
  have hint2' : IntervalIntegrable
      (fun s ↦ -((γ * v s * (u s + t s * v s) - 2 * kineticEnergy (u s) (v s) * t s) * dW s 2))
      MeasureTheory.volume a b := hint2.neg
  have h1 : (-∫ s in a..b,
        (γ * u s * (u s + t s * v s) - 2 * kineticEnergy (u s) (v s)) * dW s 1) =
      ∫ s in a..b,
        -((γ * u s * (u s + t s * v s) - 2 * kineticEnergy (u s) (v s)) * dW s 1) :=
    (intervalIntegral.integral_neg).symm
  have h2 : (-∫ s in a..b,
        (γ * v s * (u s + t s * v s) - 2 * kineticEnergy (u s) (v s) * t s) * dW s 2) =
      ∫ s in a..b,
        -((γ * v s * (u s + t s * v s) - 2 * kineticEnergy (u s) (v s) * t s) * dW s 2) :=
    (intervalIntegral.integral_neg).symm
  rw [h1, h2, ← intervalIntegral.integral_add hint0' hint1',
    ← intervalIntegral.integral_add (hint0'.add hint1') hint2',
    ← intervalIntegral.integral_add ((hint0'.add hint1').add hint2') hint3]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [conservativeCharForm_def]
  ring

private lemma intervalIntegral_eq_zero_of_uIoc {a b : ℝ} {f : ℝ → ℝ}
    (hf : ∀ s ∈ Set.uIoc a b, f s = 0) : ∫ s in a..b, f s = 0 := by
  rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall hf),
    intervalIntegral.integral_zero]

/-- Vanishing of the direct characteristic residual integral `Ξ C±` along any exact `C±`
characteristic curve (§4.2, eq. `e_dcpcm`). -/
theorem directCharIntegral_eq_zero_of_charEq (γ a b : ℝ) (u v t : ℝ → ℝ)
    (dW : ℝ → Fin 4 → ℝ)
    (hchar : ∀ s ∈ Set.uIoc a b, conservativeCharForm γ (u s) (v s) (t s) (dW s) = 0) :
    directCharIntegral γ a b u v t dW = 0 := by
  rw [directCharIntegral_def]
  exact intervalIntegral_eq_zero_of_uIoc hchar

/-- Vanishing of the direct characteristic residual integral `Ξ C±` derived directly from the
Euler Cauchy system `e_cbase` along `C±` (§3.4, §4.2). -/
theorem directCharIntegral_eq_zero_of_eulerCauchy (γ a b : ℝ) (u v H t dx : ℝ → ℝ)
    (dW : ℝ → Fin 4 → ℝ) (sol : ℝ → Fin 4 ⊕ Fin 4 → ℝ)
    (hdx : ∀ s ∈ Set.uIoc a b, dx s ≠ 0)
    (hκ : ∀ s ∈ Set.uIoc a b, u s * t s - v s ≠ 0)
    (hchar : ∀ s ∈ Set.uIoc a b, charQuadResidual γ (u s) (v s) (H s) (t s) = 0)
    (hdet : ∀ s ∈ Set.uIoc a b,
      (cauchyMatrix (dx s) (t s * dx s)
        (eulerFluxJacX γ (u s) (v s) (H s)) (eulerFluxJacY γ (u s) (v s) (H s))).det = 0)
    (hsol : ∀ s ∈ Set.uIoc a b,
      (cauchyMatrix (dx s) (t s * dx s)
        (eulerFluxJacX γ (u s) (v s) (H s)) (eulerFluxJacY γ (u s) (v s) (H s))) *ᵥ
        sol s = Sum.elim (dW s) 0) :
    directCharIntegral γ a b u v t dW = 0 :=
  directCharIntegral_eq_zero_of_charEq γ a b u v t dW fun s hs ↦
    conservativeCharForm_eq_zero_of_compat (hdx s hs) (hκ s hs) (hchar s hs)
      (dW s) (sol s) (hsol s hs) (hdet s hs)

/-- Vanishing of the first adjoint streamtrace residual integral `Ξ_{adj} S¹` along an exact
adjoint streamtrace curve (§4.3). -/
theorem adjointStreamtraceIntegral1_eq_zero_of_adjointEq (a b : ℝ) (u v H : ℝ → ℝ)
    (dψ : ℝ → Fin 4 → ℝ)
    (hadj : ∀ s ∈ Set.uIoc a b, adjointStreamtraceForm1 (u s) (v s) (H s) (dψ s) = 0) :
    adjointStreamtraceIntegral1 a b u v H dψ = 0 := by
  rw [adjointStreamtraceIntegral1_def]
  exact intervalIntegral_eq_zero_of_uIoc hadj

/-- Vanishing of the second adjoint streamtrace residual integral `Ξ_{adj} S²` along an exact
adjoint streamtrace curve (§4.3). -/
theorem adjointStreamtraceIntegral2_eq_zero_of_adjointEq (a b : ℝ) (u v : ℝ → ℝ)
    (dψ : ℝ → Fin 4 → ℝ)
    (hadj : ∀ s ∈ Set.uIoc a b, adjointStreamtraceForm2 (u s) (v s) (dψ s) = 0) :
    adjointStreamtraceIntegral2 a b u v dψ = 0 := by
  rw [adjointStreamtraceIntegral2_def]
  exact intervalIntegral_eq_zero_of_uIoc hadj

/-- Vanishing of both adjoint streamtrace integrals `Ξ_{adj} S¹` and `Ξ_{adj} S²` derived
directly from the adjoint Cauchy system `e_cadj` along a streamtrace `S` (§2.2, §4.3). -/
theorem adjointStreamtraceIntegrals_eq_zero_of_adjointCauchy (γ a b : ℝ) (u v H dx dy : ℝ → ℝ)
    (dψ : ℝ → Fin 4 → ℝ) (sol : ℝ → Fin 4 ⊕ Fin 4 → ℝ)
    (hstream : ∀ s ∈ Set.uIoc a b, -v s * dx s + u s * dy s = 0)
    (hvel : ∀ s ∈ Set.uIoc a b, u s ≠ 0 ∨ v s ≠ 0)
    (hsol : ∀ s ∈ Set.uIoc a b,
      (cauchyMatrix (dx s) (dy s)
        (-(eulerFluxJacX γ (u s) (v s) (H s))ᵀ)
        (-(eulerFluxJacY γ (u s) (v s) (H s))ᵀ)) *ᵥ sol s = Sum.elim (dψ s) 0) :
    adjointStreamtraceIntegral1 a b u v H dψ = 0 ∧
      adjointStreamtraceIntegral2 a b u v dψ = 0 := by
  have hforms : ∀ s ∈ Set.uIoc a b,
      adjointStreamtraceForm1 (u s) (v s) (H s) (dψ s) = 0 ∧
      adjointStreamtraceForm2 (u s) (v s) (dψ s) = 0 :=
    fun s hs ↦ adjointStreamtraceForms_eq_zero_of_adjointCauchy (hstream s hs) (hvel s hs)
      (dψ s) (sol s) (hsol s hs)
  exact ⟨adjointStreamtraceIntegral1_eq_zero_of_adjointEq a b u v H dψ fun s hs ↦ (hforms s hs).1,
    adjointStreamtraceIntegral2_eq_zero_of_adjointEq a b u v dψ fun s hs ↦ (hforms s hs).2⟩

private lemma adjointCharForm_dot_adjointCauchy (γ u v H t : ℝ) (ψx ψy : Fin 4 → ℝ) :
    let w : Fin 4 → ℝ :=
      ![2 * (γ - 1) * (1 + t ^ 2),
        2 * (γ - 1) * (u + t * v),
        2 * (γ - 1) * t * (u + t * v),
        -(γ * t ^ 2 * u ^ 2 - γ * t ^ 2 * v ^ 2 - 4 * γ * t * u * v - γ * u ^ 2 + γ * v ^ 2 -
          3 * t ^ 2 * u ^ 2 + t ^ 2 * v ^ 2 + 8 * t * u * v + u ^ 2 - 3 * v ^ 2)]
    w ⬝ᵥ ((-(eulerFluxJacX γ u v H)ᵀ) *ᵥ ψx + (-(eulerFluxJacY γ u v H)ᵀ) *ᵥ ψy) =
      -2 * (γ - 1) * adjointCharForm u v H t (ψx + t • ψy) +
        2 * charQuadResidual γ u v H t * (u * ψx 3 + v * ψy 3) := by
  intro w
  simp only [w, dotProduct, Matrix.mulVec, Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply,
    Matrix.neg_apply, Matrix.transpose_apply, smul_eq_mul, Fin.isValue, eulerFluxJacX_apply,
    eulerFluxJacY_apply, adjointCharForm_def, charQuadResidual_def, kineticEnergy_def,
    Matrix.of_apply]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val']
  ring

/-- Adjoint `C±` characteristic compatibility equation (§2.2, §4.3): any solution `sol` to the
adjoint Cauchy problem `e_cadj` with `(-Aᵀ, -Bᵀ)` along an acoustic characteristic direction
`dy = t dx` (`γ ≠ 1`, `charQuadResidual γ u v H t = 0`) satisfies `adjointCharForm u v H t dψ = 0`.
-/
theorem adjointCharForm_eq_zero_of_adjointCauchy {γ u v H dx t : ℝ}
    (hγ : γ ≠ 1) (hchar : charQuadResidual γ u v H t = 0)
    (dψ : Fin 4 → ℝ) (sol : Fin 4 ⊕ Fin 4 → ℝ)
    (hsol : (cauchyMatrix dx (t * dx)
      (-(eulerFluxJacX γ u v H)ᵀ) (-(eulerFluxJacY γ u v H)ᵀ)) *ᵥ sol = Sum.elim dψ 0) :
    adjointCharForm u v H t dψ = 0 := by
  let ψx : Fin 4 → ℝ := fun i ↦ sol (Sum.inl i)
  let ψy : Fin 4 → ℝ := fun i ↦ sol (Sum.inr i)
  have htop : ∀ i : Fin 4, dx * (ψx i + t * ψy i) = dψ i := fun i ↦ by
    have h := congrFun hsol (Sum.inl i)
    have h1 : dx * ψx i + t * dx * ψy i = dψ i := by
      simpa [cauchyMatrix_def, Matrix.fromBlocks_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        ψx, ψy] using h
    linear_combination h1
  have hpde : -(eulerFluxJacX γ u v H)ᵀ *ᵥ ψx + -(eulerFluxJacY γ u v H)ᵀ *ᵥ ψy = 0 := by
    ext i
    have h := congrFun hsol (Sum.inr i)
    simpa [cauchyMatrix_def, Matrix.fromBlocks_mulVec, Function.comp_def, ψx, ψy] using h
  have hdot := adjointCharForm_dot_adjointCauchy γ u v H t ψx ψy
  dsimp only at hdot
  rw [hpde, dotProduct_zero, hchar, mul_zero, zero_mul, add_zero] at hdot
  have hadj_comb : adjointCharForm u v H t (ψx + t • ψy) = 0 := by
    have h2γ : -2 * (γ - 1) ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr hγ)
    exact (mul_eq_zero.mp hdot.symm).resolve_left h2γ
  have hdψ : dψ = dx • (ψx + t • ψy) := by
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, ← htop i]
  rw [hdψ]
  simp only [adjointCharForm_def, Pi.smul_apply, smul_eq_mul] at hadj_comb ⊢
  linear_combination dx * hadj_comb

/-- Vanishing of the adjoint `C±` residual integral `Ξ_{adj} C±` along an exact adjoint acoustic
characteristic curve (§4.3). -/
theorem adjointCharIntegral_eq_zero_of_adjointEq (a b : ℝ) (u v H t : ℝ → ℝ)
    (dψ : ℝ → Fin 4 → ℝ)
    (hadj : ∀ s ∈ Set.uIoc a b, adjointCharForm (u s) (v s) (H s) (t s) (dψ s) = 0) :
    adjointCharIntegral a b u v H t dψ = 0 := by
  rw [adjointCharIntegral_def]
  exact intervalIntegral_eq_zero_of_uIoc hadj

/-- Vanishing of the adjoint `C±` residual integral `Ξ_{adj} C±` derived directly from the adjoint
Cauchy system `e_cadj` along `C±` (§2.2, §4.3). -/
theorem adjointCharIntegral_eq_zero_of_adjointCauchy (γ a b : ℝ) (u v H t dx : ℝ → ℝ)
    (dψ : ℝ → Fin 4 → ℝ) (sol : ℝ → Fin 4 ⊕ Fin 4 → ℝ)
    (hγ : γ ≠ 1)
    (hchar : ∀ s ∈ Set.uIoc a b, charQuadResidual γ (u s) (v s) (H s) (t s) = 0)
    (hsol : ∀ s ∈ Set.uIoc a b,
      (cauchyMatrix (dx s) (t s * dx s)
        (-(eulerFluxJacX γ (u s) (v s) (H s))ᵀ)
        (-(eulerFluxJacY γ (u s) (v s) (H s))ᵀ)) *ᵥ sol s = Sum.elim (dψ s) 0) :
    adjointCharIntegral a b u v H t dψ = 0 :=
  adjointCharIntegral_eq_zero_of_adjointEq a b u v H t dψ fun s hs ↦
    adjointCharForm_eq_zero_of_adjointCauchy hγ (hchar s hs) (dψ s) (sol s) (hsol s hs)

/-! ### 2. Non-Vacuity Witness: Supersonic Calorically Perfect Air Flow (`γ = 1.4`) -/

/-- Concrete supersonic 2D conservative state `W = (1, 2, 0, 9/2)` (`ρ = 1`, `u = 2`, `v = 0`,
`p = 1`, `c² = 7/5`, `M² = 20/7 > 1`) for calorically perfect air (`γ = 7/5 = 1.4`, §2.1). -/
def airSupersonicState : Fin 4 → ℝ := ![1, 2, 0, 9 / 2]

/-- Intended-domain witness verifying that `IsSupersonicState2D (7 / 5)` is jointly inhabited and
that `charSlopePlus` satisfies the quadratic characteristic dispersion equation `e_deg2`. -/
theorem isSupersonicState2D_airSupersonicState :
    IsSupersonicState2D (7 / 5) airSupersonicState ∧
      charQuadResidual (7 / 5)
        (velocityX airSupersonicState) (velocityY airSupersonicState)
        (totalEnthalpy (7 / 5) airSupersonicState)
        (charSlopePlus (velocityX airSupersonicState) (velocityY airSupersonicState)
          (soundSpeed (7 / 5) airSupersonicState)) = 0 := by
  have hρ : density airSupersonicState = 1 := by simp [density_def, airSupersonicState]
  have hu : velocityX airSupersonicState = 2 := by
    simp [velocityX_def, airSupersonicState]
  have hv : velocityY airSupersonicState = 0 := by
    simp [velocityY_def, airSupersonicState]
  have hp : pressure (7 / 5) airSupersonicState = 1 := by
    simp [pressure_def, velocityX_def, velocityY_def, kineticEnergy_def, airSupersonicState]
    norm_num
  have hc2 : soundSpeed (7 / 5) airSupersonicState ^ 2 = 7 / 5 := by
    rw [soundSpeed_def, hp, hρ, Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [isSupersonicState2D_iff, isPhysicalState2D_iff, hρ, hp, hc2, hu, hv]
    norm_num
  · apply charQuadResidual_charSlopePlus
    · rw [hc2, totalEnthalpy_def, totalEnergy_def, hp, hρ, hu, hv, kineticEnergy_def]
      simp [airSupersonicState]
      norm_num
    · rw [hu, hc2]; norm_num
    · rw [hu, hv, hc2]; norm_num

/-! ### 3. Compiling Counterexamples for Discrepancies in `README.md` (`## Formalization Notes`) -/

/-- Counterexample to the printed signs of `K^3_{1x}` and `K^3_{1y}` in the `4 × 4` cofactor
displays of §2.3 (lines 378 and 389): at `γ = 7/5, u = 2, v = 0, H = 11/2, dx = 1, t = 1`, the
`4 × 4` determinant `det [A_3, B_2 - t A_2, B_3, B_4 - t A_4]` equals `-8`, so `K^3_{1x} = -8 ≠ 8`
and `K^3_{1y} = 8 ≠ -8`. -/
theorem minorX_0_2_sign_counterexample :
    let A := eulerFluxJacX (7 / 5) 2 0 (11 / 2)
    let B := eulerFluxJacY (7 / 5) 2 0 (11 / 2)
    let M4 := ((B - (1 : ℝ) • A).updateCol 0 (A.col 2)).updateCol 2 (B.col 2)
    cauchyMinorX (1 : ℝ) (1 * 1) A B 2 0 = -8 ∧
      cauchyMinorY (1 : ℝ) (1 * 1) A B 2 0 = 8 ∧
      M4.det = -8 ∧
      cauchyMinorX (1 : ℝ) (1 * 1) A B 2 0 ≠ -(1 : ℝ) ^ 2 * 1 * M4.det ∧
      cauchyMinorY (1 : ℝ) (1 * 1) A B 2 0 ≠ (1 : ℝ) ^ 3 * M4.det := by
  intro A B M4
  have hx : cauchyMinorX (1 : ℝ) (1 * 1) A B 2 0 = -8 := by
    dsimp only [A, B]
    rw [cauchyMinorX_euler_0_2, kineticEnergy_def]
    norm_num
  have hy : cauchyMinorY (1 : ℝ) (1 * 1) A B 2 0 = 8 := by
    dsimp only [A, B]
    rw [cauchyMinorY_euler_0_2]
    norm_num
  have hM4 : M4.det = -8 := by
    dsimp only [M4, A, B]
    rw [Matrix.det_fin_four]
    simp [eulerFluxJacX_apply, eulerFluxJacY_apply, Matrix.col_apply, kineticEnergy_def]
    norm_num
  refine ⟨hx, hy, hM4, ?_, ?_⟩
  · rw [hx, hM4]; norm_num
  · rw [hy, hM4]; norm_num

/-- Counterexample to unconditional non-proportionality of the `(dρ, d(ρE))` columns in
`{e_p2, e_p3}` (§3.3, line 865): at the physical sonic state `W = (1, √(7/5), 0, 16/5)` (`γ = 7/5`,
`ρ = 1`, `p = 1`, `u = c = √(7/5)`, `M = 1`), the `(dρ, d(ρE))` `2 × 2` minor vanishes. -/
theorem sonic_streamtrace_minor_counterexample :
    let W : Fin 4 → ℝ := ![1, Real.sqrt (7 / 5), 0, 16 / 5]
    let u := velocityX W
    let v := velocityY W
    let H := totalEnthalpy (7 / 5) W
    IsPhysicalState2D (7 / 5) W ∧
      streamtraceForm1 u v H ![1, 0, 0, 0] * streamtraceForm2 (7 / 5) u v H ![0, 0, 0, 1] -
        streamtraceForm1 u v H ![0, 0, 0, 1] *
          streamtraceForm2 (7 / 5) u v H ![1, 0, 0, 0] = 0 := by
  intro W u v H
  have hsq : Real.sqrt (7 / 5) ^ 2 = 7 / 5 := Real.sq_sqrt (by norm_num)
  have hW0 : W 0 = 1 := rfl
  have hW1 : W 1 = Real.sqrt (7 / 5) := rfl
  have hW2 : W 2 = 0 := rfl
  have hW3 : W 3 = 16 / 5 := rfl
  have hρ : density W = 1 := by rw [density_def, hW0]
  have hu : u = Real.sqrt (7 / 5) := by
    rw [show u = velocityX W from rfl, velocityX_def, hW0, hW1, div_one]
  have hv : v = 0 := by
    rw [show v = velocityY W from rfl, velocityY_def, hW0, hW2, zero_div]
  have hke : kineticEnergy (Real.sqrt (7 / 5)) 0 = 7 / 10 := by
    rw [kineticEnergy_def, zero_pow two_ne_zero, add_zero, hsq]
    norm_num
  have hp : pressure (7 / 5) W = 1 := by
    rw [pressure_def, velocityX_def, velocityY_def, hW0, hW1, hW2, hW3, div_one, zero_div, hke]
    norm_num
  have hH : H = 21 / 5 := by
    rw [show H = totalEnthalpy (7 / 5) W from rfl, totalEnthalpy_def, totalEnergy_def, hp, hρ,
      hW0, hW3]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [isPhysicalState2D_iff, hρ, hp]; norm_num
  · simp only [streamtraceForm1_def, streamtraceForm2_def, hu, hv, hH, hke]
    have e0 : (![1, 0, 0, 0] : Fin 4 → ℝ) 0 = 1 := rfl
    have e1 : (![1, 0, 0, 0] : Fin 4 → ℝ) 1 = 0 := rfl
    have e2 : (![1, 0, 0, 0] : Fin 4 → ℝ) 2 = 0 := rfl
    have e3 : (![1, 0, 0, 0] : Fin 4 → ℝ) 3 = 0 := rfl
    have f0 : (![0, 0, 0, 1] : Fin 4 → ℝ) 0 = 0 := rfl
    have f1 : (![0, 0, 0, 1] : Fin 4 → ℝ) 1 = 0 := rfl
    have f2 : (![0, 0, 0, 1] : Fin 4 → ℝ) 2 = 0 := rfl
    have f3 : (![0, 0, 0, 1] : Fin 4 → ℝ) 3 = 1 := rfl
    rw [e0, e1, e2, e3, f0, f1, f2, f3]
    norm_num

/-- Counterexample to the omitted `(γ - 1)` factor in `e_q1` (§3.3, line 874): for `γ = 7/5` and
`W(s) = (1, 0, 0, 5/2 + s)`, `ρ^γ d(p/ρ^γ)/ds = 2/5 ≠ 1 = streamtraceForm1`. -/
theorem pressure_div_rpow_prefactor_counterexample :
    let W : ℝ → Fin 4 → ℝ := fun s ↦ ![1, 0, 0, 5 / 2 + s]
    deriv (fun s ↦ pressure (7 / 5) (W s) / density (W s) ^ (7 / 5 : ℝ)) 0 = 2 / 5 ∧
      streamtraceForm1 (velocityX (W 0)) (velocityY (W 0)) (totalEnthalpy (7 / 5) (W 0))
        ![0, 0, 0, 1] = 1 := by
  intro W
  have hW : ∀ i : Fin 4, HasDerivAt (fun s' ↦ W s' i) ((![0, 0, 0, 1] : Fin 4 → ℝ) i) 0 := by
    intro i
    fin_cases i
    · simpa [W] using hasDerivAt_const (0 : ℝ) (1 : ℝ)
    · simpa [W] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · simpa [W] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · simpa [W] using (hasDerivAt_id (0 : ℝ)).const_add (5 / 2 : ℝ)
  have hρ : 0 < density (W 0) := by simp [density_def, W]
  have hd := hasDerivAt_pressure_div_rpow_density (γ := 7 / 5) hW hρ
  have hf1 :
      streamtraceForm1 (velocityX (W 0)) (velocityY (W 0)) (totalEnthalpy (7 / 5) (W 0))
        ![0, 0, 0, 1] = 1 := by
    simp [streamtraceForm1_def, velocityX_def, velocityY_def, totalEnthalpy_def,
      totalEnergy_def, pressure_def, density_def, kineticEnergy_def, W]
  refine ⟨?_, hf1⟩
  have hderiv : deriv (fun s ↦ pressure (7 / 5) (W s) / density (W s) ^ (7 / 5 : ℝ)) 0 =
      (7 / 5 - 1) / density (W 0) ^ (7 / 5 : ℝ) *
        streamtraceForm1 (velocityX (W 0)) (velocityY (W 0)) (totalEnthalpy (7 / 5) (W 0))
          ![0, 0, 0, 1] := hd.deriv
  rw [hderiv, hf1]
  simp [density_def, W]
  norm_num

end

end Papers.arxiv_2305_03499
