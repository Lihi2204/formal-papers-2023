module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Zhang, Yuanwei Liu, Zhaolin Wang,
   Jian Chen, Tony Q. S. Quek, "Dynamic MIMO Architecture Design for Near-Field Communications",
   arXiv:2312.15757 (v1), https://arxiv.org/abs/2312.15757. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15757.DiscretePLI

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2312_15757.PliErrataWitnesses

/-!
# Section 4 PLI Convergence & Finite-`D` Errata Witnesses (`arXiv:2312.15757v1`)

This module formalizes compiling counterexamples under standard Lean axioms for Algorithm 3
inner-layer non-monotonicity and outer-layer / finite-`D` convergence failures in
`NF_MIIMO.tex` (`arXiv:2312.15757v1`), complementing
`ErrataWitnesses.lean` and `PliErrataWitnesses.lean`.

## Main declarations

- **Erratum 9 (Algorithm 3 full inner-sweep `pliInnerStep` non-monotonicity, `L555–557`)**:
  `erratum_pliInnerStep_nonmonotone`.
- **Erratum 10 (Finite-`D` factorization gap, Eq. `(42)` root non-existence, and `runPli`
  zero suboptimal trap, `L548–574`)**:
  `erratum_finite_D_factorization_gap_and_alg3_bisection`.
-/

public section

noncomputable section

open Complex Matrix Real
open scoped ComplexOrder MatrixOrder Matrix.Norms.Frobenius

namespace Papers.arxiv_2312_15757

/-! ### 1. Algorithm 3 Full Inner-Sweep Non-Monotonicity (`L555–557`) -/

/-- Counterexample refuting Algorithm 3 inner-layer monotonicity (`NF_MIIMO.tex:555–557`) for a
**complete** `pliInnerStep` BCD sweep `(Z, Γ, Wbar/sel, P, W)`: starting from a genuinely
`(P2)`-feasible, `(Z, Γ)`-stationary state `st` (`K = 1, M_r = 2, M_t = 4 ≥ M_t^{RF} = 2,
T_s = 2, D = 1`, `0 < σ^2, μ, ϱ, pRF, pA`, `0 < β < 1`), applying `pliInnerStep` strictly
decreases `pliSurrogateObj`. -/
theorem erratum_pliInnerStep_nonmonotone :
    let H : Fin 1 → Matrix (Fin 2) (Fin 4) ℂ :=
      fun _ ↦ Matrix.of ![![2, -1, 0, 0], ![0, 0, 0, 0]]
    let Wbar₀ : Fin 1 → Matrix (Fin 4) (Fin 2) ℂ :=
      fun _ ↦ Matrix.of ![![(3 / 2 : ℂ), 1], ![(3 / 2 : ℂ), 1], ![0, 0], ![0, 0]]
    let P₀ : Matrix (Fin 4) (Fin 2) ℂ := Matrix.of ![![2, 0], ![0, 2], ![0, 0], ![0, 0]]
    let W₀ : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ :=
      fun _ ↦ Matrix.of ![![1, 1], ![1, (4 / 5 : ℂ)]]
    let sel₀ : Fin 1 → Fin 2 → Fin 2 := fun _ _ ↦ 1
    let Z₀ : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ :=
      fun _ ↦ Matrix.of ![![(6 / 17 : ℂ), (4 / 17 : ℂ)], ![0, 0]]
    let Γ₀ : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ :=
      fun _ ↦ Matrix.of ![![(13 / 4 : ℂ), (3 / 2 : ℂ)], ![(3 / 2 : ℂ), 2]]
    let st : PliState 1 2 4 2 := ⟨Wbar₀, Γ₀, Z₀, sel₀, P₀, W₀, 1⟩
    let μ : ℝ := (Real.log 2)⁻¹
    let st' := pliInnerStep H 1 1 μ (1 / 2) (1 / 10) (1 / 80) (1 / 20) st
    (∀ k : Fin 1, (st.Γ k).PosDef) ∧
      IsDiscreteDoublePhase 1 st.P ∧
      (∀ k : Fin 1, st.W k * binaryDiagMatrix (st.sel k) = st.W k) ∧
      DigitalBeamformerFeasible 2 7 st.sel st.Wbar ∧
      pliZStep H 1 st = st ∧
      pliGammaStep H 1 μ st = st ∧
      pliSurrogateObj H st'.Wbar st'.Γ st'.Z st'.sel st'.P st'.W
          1 μ (1 / 2) (1 / 10) (1 / 80) 1 <
        pliSurrogateObj H st.Wbar st.Γ st.Z st.sel st.P st.W
          1 μ (1 / 2) (1 / 10) (1 / 80) 1 := by
  dsimp only
  let H : Fin 1 → Matrix (Fin 2) (Fin 4) ℂ :=
    fun _ ↦ Matrix.of ![![2, -1, 0, 0], ![0, 0, 0, 0]]
  let Wbar₀ : Fin 1 → Matrix (Fin 4) (Fin 2) ℂ :=
    fun _ ↦ Matrix.of ![![(3 / 2 : ℂ), 1], ![(3 / 2 : ℂ), 1], ![0, 0], ![0, 0]]
  let P₀ : Matrix (Fin 4) (Fin 2) ℂ := Matrix.of ![![2, 0], ![0, 2], ![0, 0], ![0, 0]]
  let W₀ : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ Matrix.of ![![1, 1], ![1, (4 / 5 : ℂ)]]
  let sel₀ : Fin 1 → Fin 2 → Fin 2 := fun _ _ ↦ 1
  let Z₀ : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ :=
    fun _ ↦ Matrix.of ![![(6 / 17 : ℂ), (4 / 17 : ℂ)], ![0, 0]]
  let Γ₀ : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ :=
    fun _ ↦ Matrix.of ![![(13 / 4 : ℂ), (3 / 2 : ℂ)], ![(3 / 2 : ℂ), 2]]
  let st : PliState 1 2 4 2 := ⟨Wbar₀, Γ₀, Z₀, sel₀, P₀, W₀, 1⟩
  let μ : ℝ := (Real.log 2)⁻¹
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hμ : 0 < μ := inv_pos.mpr hlog2_pos
  have hdisc : IsDiscreteDoublePhase 1 st.P := by
    refine ⟨Matrix.of ![![1, 1], ![1, 1], ![1, 1], ![1, 1]],
      Matrix.of ![![1, -1], ![-1, 1], ![-1, -1], ![-1, -1]], ?_, ?_, ?_⟩
    · intro i j
      exact (mem_discretePhaseSet_one_iff _).mpr (by fin_cases i <;> fin_cases j <;> simp)
    · intro i j
      exact (mem_discretePhaseSet_one_iff _).mpr (by fin_cases i <;> fin_cases j <;> simp)
    · ext i j; fin_cases i <;> fin_cases j <;> simp [st, P₀] <;> norm_num
  have hmask : ∀ k : Fin 1, st.W k * binaryDiagMatrix (st.sel k) = st.W k := by
    intro k; ext i j
    fin_cases k; fin_cases i <;> fin_cases j <;>
      simp [st, W₀, sel₀, Matrix.mul_apply, binaryDiagMatrix_def, Fin.sum_univ_two]
  have hfeas : DigitalBeamformerFeasible 2 7 st.sel st.Wbar := by
    rw [digitalBeamformerFeasible_iff]
    refine ⟨by simp [st, sel₀, activeStreamCount_def], ?_⟩
    rw [totalTransmitPower_mul_binaryDiagMatrix_eq_streamwise]
    simp only [st, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      Fin.sum_univ_two, Fin.sum_univ_four, sel₀, Wbar₀, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hnorm : ∀ x : ℝ, ‖(x : ℂ)‖ ^ 2 = x ^ 2 := fun x ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by norm_num, hnorm]
    norm_num
  have hT₀ : binaryDiagMatrix (sel₀ 0) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sel₀]
  have hHF₀ : H 0 * (Wbar₀ 0 * binaryDiagMatrix (sel₀ 0)) =
      Matrix.of ![![(3 / 2 : ℂ), 1], ![0, 0]] := by
    rw [hT₀, Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [H, Wbar₀, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have htotInv : (totalCov H (fun j ↦ st.Wbar j * binaryDiagMatrix (st.sel j)) 1 0)⁻¹ =
      Matrix.of ![![(4 / 17 : ℂ), 0], ![0, 1]] := by
    refine Matrix.inv_eq_left_inv ?_
    rw [totalCov_def, interferenceNoiseCov_def, userGram_def]
    have herase : (Finset.univ.erase (0 : Fin 1)) = ∅ := by decide
    simp only [herase, Finset.sum_empty, zero_add, Complex.ofReal_one, one_smul]
    change (Matrix.of ![![(4 / 17 : ℂ), 0], ![0, 1]]) *
        (1 + (H 0 * (Wbar₀ 0 * binaryDiagMatrix (sel₀ 0))) *
          (H 0 * (Wbar₀ 0 * binaryDiagMatrix (sel₀ 0)))ᴴ) = 1
    rw [hHF₀]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, map_div₀, map_ofNat];
      norm_num
  have hZstep : pliZStep H 1 st = st := by
    ext k i j
    · rfl
    · rfl
    · rw [pliZStep_def]
      dsimp only
      obtain rfl : k = 0 := Subsingleton.elim k 0
      rw [optimalCombiner_def]
      have hassoc : H 0 * st.Wbar 0 * binaryDiagMatrix (st.sel 0) =
          H 0 * (Wbar₀ 0 * binaryDiagMatrix (sel₀ 0)) := by simp [st, Matrix.mul_assoc]
      rw [hassoc, htotInv, hHF₀]
      fin_cases i <;> fin_cases j <;>
        simp [st, Z₀, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    · rfl
    · rfl
    · rfl
    · rfl
  have hmse₀ : mseMatrix H st.Wbar st.sel 1 0 (st.Z 0) =
      Matrix.of ![![(8 / 17 : ℂ), -(6 / 17 : ℂ)], ![-(6 / 17 : ℂ), (13 / 17 : ℂ)]] := by
    rw [mseMatrix_def, interferenceNoiseCov_def]
    have herase : (Finset.univ.erase (0 : Fin 1)) = ∅ := by decide
    simp only [herase, Finset.sum_empty, zero_add, Complex.ofReal_one, one_smul]
    have hassoc : (st.Z 0)ᴴ * H 0 * st.Wbar 0 * binaryDiagMatrix (st.sel 0) =
        (Z₀ 0)ᴴ * (H 0 * (Wbar₀ 0 * binaryDiagMatrix (sel₀ 0))) := by
      simp [st, Matrix.mul_assoc]
    rw [hassoc, hHF₀]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [st, Z₀, Matrix.mul_apply, Fin.sum_univ_two, map_div₀, map_ofNat] <;> norm_num
  have hmse₀_inv : (mseMatrix H st.Wbar st.sel 1 0 (st.Z 0))⁻¹ = Γ₀ 0 := by
    refine Matrix.inv_eq_left_inv ?_
    rw [hmse₀]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Γ₀, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hΓ_pd : ∀ k : Fin 1, (st.Γ k).PosDef := by
    intro k
    obtain rfl : k = 0 := Subsingleton.elim k 0
    have hpd := (mseMatrix_posDef H st.Wbar st.sel zero_lt_one 0 (st.Z 0)).inv
    rwa [hmse₀_inv] at hpd
  have hGammastep : pliGammaStep H 1 μ st = st := by
    ext k i j
    · rfl
    · rw [pliGammaStep_def]
      dsimp only
      obtain rfl : k = 0 := Subsingleton.elim k 0
      rw [optimalWeightMatrix_def, hmse₀_inv]
      have hμlog : (μ * Real.log 2)⁻¹ = 1 := by
        dsimp only [μ]; rw [inv_mul_cancel₀ hlog2_pos.ne', inv_one]
      rw [hμlog, Complex.ofReal_one, one_smul]
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  let st₃ := pliBeamformerStep H μ (1 / 2) (1 / 10) (1 / 80) (1 / 20) st
  have hA_eq : channelWeightGram H st.Z st.Γ =
      Matrix.of ![![(52 / 17 : ℂ), -(26 / 17 : ℂ), 0, 0],
        ![-(26 / 17 : ℂ), (13 / 17 : ℂ), 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]] := by
    rw [channelWeightGram_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [st, H, Z₀, Γ₀, Matrix.mul_apply, Fin.sum_univ_two, map_div₀, map_ofNat] <;>
      norm_num
  have hB_inv :
      ((((1 + 2 * (1 : ℝ) * (1 / 20) : ℝ) / (2 * 1) : ℝ) : ℂ) •
          (1 : Matrix (Fin 4) (Fin 4) ℂ) +
        ∑ i : Fin 1, (H i)ᴴ * st.Z i * st.Γ i * (st.Z i)ᴴ * H i)⁻¹ =
      Matrix.of
        ![![(8940 / 16357 : ℂ), (10400 / 16357 : ℂ), 0, 0],
          ![(10400 / 16357 : ℂ), (24540 / 16357 : ℂ), 0, 0],
          ![0, 0, (20 / 11 : ℂ), 0],
          ![0, 0, 0, (20 / 11 : ℂ)]] := by
    refine Matrix.inv_eq_left_inv ?_
    have hsum : (∑ i : Fin 1, (H i)ᴴ * st.Z i * st.Γ i * (st.Z i)ᴴ * H i) =
        channelWeightGram H st.Z st.Γ := (channelWeightGram_def H st.Z st.Γ).symm
    rw [hsum, hA_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have hm0 : pliMatchedVec H st.Z st.Γ st.P st.W 1 0 0 = ![(4 : ℂ), -(1 / 2 : ℂ), 0, 0] := by
    ext m; rw [pliMatchedVec_apply]
    fin_cases m <;>
      simp [st, H, Z₀, Γ₀, P₀, W₀, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat] <;> norm_num
  have hm1 : pliMatchedVec H st.Z st.Γ st.P st.W 1 0 1 = ![(3 : ℂ), -(1 / 5 : ℂ), 0, 0] := by
    ext m; rw [pliMatchedVec_apply]
    fin_cases m <;>
      simp [st, H, Z₀, Γ₀, P₀, W₀, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat] <;> norm_num
  have hw0 : pliOptimalStreamBeamformer (∑ i : Fin 1, (H i)ᴴ * st.Z i * st.Γ i * (st.Z i)ᴴ * H i)
      (pliMatchedVec H st.Z st.Γ st.P st.W 1 0 0) 1 (1 / 20) =
      ![(30560 / 16357 : ℂ), (29330 / 16357 : ℂ), 0, 0] := by
    rw [pliOptimalStreamBeamformer_def, hB_inv, hm0]
    ext m; fin_cases m <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> norm_num
  have hw1 : pliOptimalStreamBeamformer (∑ i : Fin 1, (H i)ᴴ * st.Z i * st.Γ i * (st.Z i)ᴴ * H i)
      (pliMatchedVec H st.Z st.Γ st.P st.W 1 0 1) 1 (1 / 20) =
      ![(24740 / 16357 : ℂ), (26292 / 16357 : ℂ), 0, 0] := by
    rw [pliOptimalStreamBeamformer_def, hB_inv, hm1]
    ext m; fin_cases m <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> norm_num
  have hW3 : st₃.Wbar 0 = Matrix.of
      ![![(30560 / 16357 : ℂ), (24740 / 16357 : ℂ)],
        ![(29330 / 16357 : ℂ), (26292 / 16357 : ℂ)],
        ![0, 0], ![0, 0]] := by
    ext m j
    dsimp only [st₃]
    rw [pliBeamformerStep_Wbar, Matrix.of_apply]
    fin_cases j
    · change pliOptimalStreamBeamformer
          (∑ i : Fin 1, (H i)ᴴ * st.Z i * st.Γ i * (st.Z i)ᴴ * H i)
          (pliMatchedVec H st.Z st.Γ st.P st.W 1 0 0) 1 (1 / 20) m =
        (Matrix.of ![![(30560 / 16357 : ℂ), (24740 / 16357 : ℂ)],
          ![(29330 / 16357 : ℂ), (26292 / 16357 : ℂ)], ![0, 0], ![0, 0]]) m 0
      rw [hw0]; fin_cases m <;> rfl
    · change pliOptimalStreamBeamformer
          (∑ i : Fin 1, (H i)ᴴ * st.Z i * st.Γ i * (st.Z i)ᴴ * H i)
          (pliMatchedVec H st.Z st.Γ st.P st.W 1 0 1) 1 (1 / 20) m =
        (Matrix.of ![![(30560 / 16357 : ℂ), (24740 / 16357 : ℂ)],
          ![(29330 / 16357 : ℂ), (26292 / 16357 : ℂ)], ![0, 0], ![0, 0]]) m 1
      rw [hw1]; fin_cases m <;> rfl
  have hsel3 : st₃.sel = sel₀ := by
    funext k j
    obtain rfl : k = 0 := Subsingleton.elim k 0
    dsimp only [st₃]
    rw [pliBeamformerStep_sel]
    dsimp only
    have hsum : (∑ i : Fin 1, (H i)ᴴ * st.Z i * st.Γ i * (st.Z i)ᴴ * H i) =
        channelWeightGram H st.Z st.Γ := (channelWeightGram_def H st.Z st.Γ).symm
    have hlog_lt : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9
      linarith
    have hhalfμ : 1 / 2 < (1 / 2 : ℝ) * μ := by
      dsimp only [μ]
      have : 1 < (Real.log 2)⁻¹ := (one_lt_inv₀ hlog2_pos).mpr hlog_lt
      linarith
    rw [pliOptimalStreamSelection_def]
    by_cases hj : j = 0
    · subst hj
      let w0 := pliOptimalStreamBeamformer
          (∑ i : Fin 1, (H i)ᴴ * st.Z i * st.Γ i * (st.Z i)ᴴ * H i)
          (pliMatchedVec H st.Z st.Γ st.P st.W st.rho 0 0) st.rho (1 / 20)
      let q0 : ℝ := (star w0 ⬝ᵥ
          (pliPenaltyGram (∑ i : Fin 1, (H i)ᴴ * st.Z i * st.Γ i * (st.Z i)ᴴ * H i) st.rho *ᵥ
            w0)).re -
        2 * (star w0 ⬝ᵥ pliMatchedVec H st.Z st.Γ st.P st.W st.rho 0 0).re
      have hq0 : q0 < -4 := by
        dsimp only [q0, w0]
        have hρ : st.rho = 1 := rfl
        rw [hρ, hw0, hm0, pliPenaltyGram_def, hsum, hA_eq]
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four, map_div₀, map_ofNat]
        norm_num
      have hlt : (1 / 2 : ℝ) * μ * q0 + (1 - 1 / 2) * (1 / 10 + 2 * ((4 : ℕ) : ℝ) * (1 / 80)) <
          0 := by
        push_cast
        nlinarith
      exact ite_eq_left_iff.mpr fun hnot ↦ absurd hlt hnot
    · have hj1 : j = 1 := Fin.ext (by have := j.isLt; have := Fin.ext_iff.not.mp hj; omega)
      subst hj1
      let w1 := pliOptimalStreamBeamformer
          (∑ i : Fin 1, (H i)ᴴ * st.Z i * st.Γ i * (st.Z i)ᴴ * H i)
          (pliMatchedVec H st.Z st.Γ st.P st.W st.rho 0 1) st.rho (1 / 20)
      let q1 : ℝ := (star w1 ⬝ᵥ
          (pliPenaltyGram (∑ i : Fin 1, (H i)ᴴ * st.Z i * st.Γ i * (st.Z i)ᴴ * H i) st.rho *ᵥ
            w1)).re -
        2 * (star w1 ⬝ᵥ pliMatchedVec H st.Z st.Γ st.P st.W st.rho 0 1).re
      have hq1 : q1 < -4 := by
        dsimp only [q1, w1]
        have hρ : st.rho = 1 := rfl
        rw [hρ, hw1, hm1, pliPenaltyGram_def, hsum, hA_eq]
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four, map_div₀, map_ofNat]
        norm_num
      have hlt : (1 / 2 : ℝ) * μ * q1 + (1 - 1 / 2) * (1 / 10 + 2 * ((4 : ℕ) : ℝ) * (1 / 80)) <
          0 := by
        push_cast
        nlinarith
      exact ite_eq_left_iff.mpr fun hnot ↦ absurd hlt hnot
  let Pc_exact : Matrix (Fin 4) (Fin 2) ℂ := Matrix.of
    ![![(1460 / 16357 : ℂ), (29100 / 16357 : ℂ)],
      ![(14140 / 16357 : ℂ), (15190 / 16357 : ℂ)],
      ![0, 0], ![0, 0]]
  have hPc_cont : IsContinuousDoublePhase Pc_exact := by
    rw [isContinuousDoublePhase_iff_entry_norm_le_two]
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Pc_exact, Matrix.of_apply] <;> norm_num
  have hPc_mul : Pc_exact * W₀ 0 = st₃.Wbar 0 := by
    rw [hW3]
    ext m j; fin_cases m <;> fin_cases j <;>
      simp [Pc_exact, W₀, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hPc_eq : pliContinuousAnalogMinimizer st₃.Wbar st₃.sel st₃.W = Pc_exact := by
    have hzero_c : pliAnalogSubproblemObj st₃.Wbar st₃.sel st₃.W Pc_exact = 0 := by
      rw [pliAnalogSubproblemObj_def]
      refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      obtain rfl : k = 0 := Subsingleton.elim k 0
      have hW3_eq : st₃.W 0 = W₀ 0 := rfl
      rw [hW3_eq, hPc_mul]
      simp
    have hle := pliContinuousAnalogMinimizer_spec st₃.Wbar st₃.sel st₃.W hPc_cont
    rw [hzero_c] at hle
    have hnonneg : 0 ≤ pliAnalogSubproblemObj st₃.Wbar st₃.sel st₃.W
        (pliContinuousAnalogMinimizer st₃.Wbar st₃.sel st₃.W) := by
      rw [pliAnalogSubproblemObj_def]
      refine Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun j _ ↦
        mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hzero : pliAnalogSubproblemObj st₃.Wbar st₃.sel st₃.W
        (pliContinuousAnalogMinimizer st₃.Wbar st₃.sel st₃.W) = 0 := le_antisymm hle hnonneg
    have hmul_eq : pliContinuousAnalogMinimizer st₃.Wbar st₃.sel st₃.W * W₀ 0 = st₃.Wbar 0 := by
      rw [pliAnalogSubproblemObj_def] at hzero
      ext m j
      have hterm0 : ‖st₃.Wbar 0 m j -
          (pliContinuousAnalogMinimizer st₃.Wbar st₃.sel st₃.W * st₃.W 0) m j‖ ^ 2 ≤ 0 := by
        have h1 : (∑ m' : Fin 4, ‖st₃.Wbar 0 m' j -
            (pliContinuousAnalogMinimizer st₃.Wbar st₃.sel st₃.W * st₃.W 0) m' j‖ ^ 2) ≤ 0 := by
          have h2 : ∑ j' : Fin 2, ((st₃.sel 0 j' : ℕ) : ℝ) *
              (∑ m' : Fin 4, ‖st₃.Wbar 0 m' j' -
                (pliContinuousAnalogMinimizer st₃.Wbar st₃.sel st₃.W *
                  st₃.W 0) m' j'‖ ^ 2) ≤ 0 := by
            have h0le := hzero.le
            simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
              Finset.sum_singleton] at h0le
            exact h0le
          have hs : ((st₃.sel 0 j : ℕ) : ℝ) * (∑ m' : Fin 4, ‖st₃.Wbar 0 m' j -
              (pliContinuousAnalogMinimizer st₃.Wbar st₃.sel st₃.W * st₃.W 0) m' j‖ ^ 2) ≤
              ∑ j' : Fin 2, ((st₃.sel 0 j' : ℕ) : ℝ) * (∑ m' : Fin 4, ‖st₃.Wbar 0 m' j' -
                (pliContinuousAnalogMinimizer st₃.Wbar st₃.sel st₃.W * st₃.W 0) m' j'‖ ^ 2) :=
            Finset.single_le_sum
              (f := fun j' : Fin 2 ↦ ((st₃.sel 0 j' : ℕ) : ℝ) * (∑ m' : Fin 4,
                ‖st₃.Wbar 0 m' j' -
                  (pliContinuousAnalogMinimizer st₃.Wbar st₃.sel st₃.W * st₃.W 0) m' j'‖ ^ 2))
              (fun j' _ ↦
                mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
              (Finset.mem_univ j)
          have hsel1 : ((st₃.sel 0 j : ℕ) : ℝ) = 1 := by simp [hsel3, sel₀]
          rw [hsel1, one_mul] at hs
          linarith [hs, h2]
        have hs' := Finset.single_le_sum (s := (Finset.univ : Finset (Fin 4)))
          (f := fun m' : Fin 4 ↦ ‖st₃.Wbar 0 m' j -
            (pliContinuousAnalogMinimizer st₃.Wbar st₃.sel st₃.W * st₃.W 0) m' j‖ ^ 2)
          (fun m' _ ↦ sq_nonneg _)
          (Finset.mem_univ m)
        linarith
      have hsub0 : st₃.Wbar 0 m j -
          (pliContinuousAnalogMinimizer st₃.Wbar st₃.sel st₃.W * W₀ 0) m j = 0 := by
        have hW3_eq : st₃.W 0 = W₀ 0 := rfl
        rw [← hW3_eq]
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hterm0 (sq_nonneg _)))
      exact (sub_eq_zero.mp hsub0).symm
    let Winv : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(-4 : ℂ), 5], ![5, -5]]
    have hW_inv : W₀ 0 * Winv = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [W₀, Winv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    calc pliContinuousAnalogMinimizer st₃.Wbar st₃.sel st₃.W
        = pliContinuousAnalogMinimizer st₃.Wbar st₃.sel st₃.W * (W₀ 0 * Winv) := by
            rw [hW_inv, Matrix.mul_one]
      _ = (pliContinuousAnalogMinimizer st₃.Wbar st₃.sel st₃.W * W₀ 0) * Winv :=
            (Matrix.mul_assoc _ _ _).symm
      _ = st₃.Wbar 0 * Winv := by rw [hmul_eq]
      _ = (Pc_exact * W₀ 0) * Winv := by rw [hPc_mul]
      _ = Pc_exact * (W₀ 0 * Winv) := Matrix.mul_assoc _ _ _
      _ = Pc_exact := by rw [hW_inv, Matrix.mul_one]
  let st' := pliInnerStep H 1 1 μ (1 / 2) (1 / 10) (1 / 80) (1 / 20) st
  have hst'_eq : st' = pliBasebandStep (pliAnalogStep 1 st₃) := by
    dsimp only [st', st₃]
    have hact : activeStreamCount
        (pliBeamformerStep H μ (1 / 2) (1 / 10) (1 / 80) (1 / 20)
          (pliGammaStep H 1 μ (pliZStep H 1 st))).sel = 2 := by
      rw [hZstep, hGammastep]
      change activeStreamCount st₃.sel = 2
      rw [hsel3]
      simp [sel₀, activeStreamCount_def]
    rw [pliInnerStep_eq_fixed_of_eq H 1 1 μ (1 / 2) (1 / 10) (1 / 80) (1 / 20) st hact,
      hZstep, hGammastep]
  have hP' : st'.P = Matrix.of ![![0, 2], ![0, 0], ![0, 0], ![0, 0]] := by
    have hq00 : nearestDoubleDiscretePhase 1 (Pc_exact 0 0) = 0 := by
      rw [show Pc_exact 0 0 = ((1460 / 16357 : ℝ) : ℂ) by simp [Pc_exact]]
      exact nearestDoubleDiscretePhase_one_of_re_lt_one (by norm_num) (by norm_num)
    have hq01 : nearestDoubleDiscretePhase 1 (Pc_exact 0 1) = 2 := by
      rw [show Pc_exact 0 1 = ((29100 / 16357 : ℝ) : ℂ) by simp [Pc_exact]]
      exact nearestDoubleDiscretePhase_one_of_one_lt_re (by norm_num)
    have hq10 : nearestDoubleDiscretePhase 1 (Pc_exact 1 0) = 0 := by
      rw [show Pc_exact 1 0 = ((14140 / 16357 : ℝ) : ℂ) by simp [Pc_exact]]
      exact nearestDoubleDiscretePhase_one_of_re_lt_one (by norm_num) (by norm_num)
    have hq11 : nearestDoubleDiscretePhase 1 (Pc_exact 1 1) = 0 := by
      rw [show Pc_exact 1 1 = ((15190 / 16357 : ℝ) : ℂ) by simp [Pc_exact]]
      exact nearestDoubleDiscretePhase_one_of_re_lt_one (by norm_num) (by norm_num)
    have hqZ : ∀ (m : Fin 4) (r : Fin 2), Pc_exact m r = 0 →
        nearestDoubleDiscretePhase 1 (Pc_exact m r) = 0 := by
      intro m r hm
      rw [hm, ← Complex.ofReal_zero]
      exact nearestDoubleDiscretePhase_one_of_re_lt_one (by norm_num) (by norm_num)
    rw [hst'_eq]
    change (pliAnalogStep 1 st₃).P = _
    rw [pliAnalogStep_def, pliAnalogStepFrom_def, hPc_eq]
    dsimp only
    ext m r
    rw [quantizeAnalogMatrix_apply]
    fin_cases m <;> fin_cases r
    · exact hq00
    · exact hq01
    · exact hq10
    · exact hq11
    · exact hqZ 2 0 (by simp [Pc_exact])
    · exact hqZ 2 1 (by simp [Pc_exact])
    · exact hqZ 3 0 (by simp [Pc_exact])
    · exact hqZ 3 1 (by simp [Pc_exact])
  have hst'_Γ : st'.Γ = st.Γ := by rw [hst'_eq]; rfl
  have hst'_Z : st'.Z = st.Z := by rw [hst'_eq]; rfl
  have hst'_sel : st'.sel = st.sel := by rw [hst'_eq]; exact hsel3
  have hst'_Wbar : st'.Wbar = st₃.Wbar := by rw [hst'_eq]; rfl
  have htr_old : (st.Γ 0 * mseMatrix H st.Wbar st.sel 1 0 (st.Z 0)).trace.re = 2 := by
    rw [hmse₀]
    simp [st, Γ₀, Matrix.trace, Fin.sum_univ_two]
    norm_num
  have hpen_old : (∑ k : Fin 1, ∑ j : Fin 2, ((st.sel k j : ℕ) : ℝ) *
      (∑ m : Fin 4, ‖st.Wbar k m j - (st.P * st.W k) m j‖ ^ 2)) = 93 / 50 := by
    simp only [st, sel₀, Wbar₀, P₀, W₀, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton, Fin.sum_univ_two, Fin.sum_univ_four, Matrix.mul_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have htr_new_ge :
      (13 / 17 : ℝ) ≤ (st'.Γ 0 * mseMatrix H st'.Wbar st'.sel 1 0 (st'.Z 0)).trace.re := by
    rw [hst'_Γ, hst'_Z, mseMatrix_def, interferenceNoiseCov_def]
    have herase : (Finset.univ.erase (0 : Fin 1)) = ∅ := by decide
    simp only [herase, Finset.sum_empty, zero_add, Complex.ofReal_one, one_smul]
    set B := 1 - (st.Z 0)ᴴ * H 0 * st'.Wbar 0 * binaryDiagMatrix (st'.sel 0)
    have hpsd1 : (st.Γ 0).PosSemidef := (hΓ_pd 0).posSemidef
    have hpsd2 : (B * Bᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose B
    have hmul_nonneg : 0 ≤ (st.Γ 0 * (B * Bᴴ)).trace.re := by
      have hU := hpsd1.isHermitian
      let U : Matrix (Fin 2) (Fin 2) ℂ := hU.eigenvectorUnitary
      let D : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal (RCLike.ofReal ∘ hU.eigenvalues)
      have hspec : st.Γ 0 = U * D * Uᴴ := by
        simpa [U, D, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hU.spectral_theorem
      have htr : (st.Γ 0 * (B * Bᴴ)).trace = (D * (Uᴴ * (B * Bᴴ) * U)).trace := by
        rw [hspec]
        calc (U * D * Uᴴ * (B * Bᴴ)).trace
            = (U * (D * (Uᴴ * (B * Bᴴ)))).trace := by simp only [Matrix.mul_assoc]
          _ = (D * (Uᴴ * (B * Bᴴ)) * U).trace := Matrix.trace_mul_comm _ _
          _ = (D * (Uᴴ * (B * Bᴴ) * U)).trace := by simp only [Matrix.mul_assoc]
      have hUBU : (Uᴴ * (B * Bᴴ) * U).PosSemidef := hpsd2.conjTranspose_mul_mul_same U
      rw [htr, Matrix.trace, Complex.re_sum]
      refine Finset.sum_nonneg fun i _ ↦ ?_
      have hd : (D * (Uᴴ * (B * Bᴴ) * U)) i i =
          ((hU.eigenvalues i : ℝ) : ℂ) * (Uᴴ * (B * Bᴴ) * U) i i := by
        simp only [Matrix.mul_apply, D, Matrix.diagonal_apply, ite_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Function.comp_apply,
          RCLike.ofReal_eq_complex_ofReal]
      simp only [Matrix.diag_apply, hd, Complex.re_ofReal_mul]
      exact mul_nonneg (hpsd1.eigenvalues_nonneg i) (Complex.nonneg_iff.mp hUBU.diag_nonneg).1
    have hsplit : st.Γ 0 * ((st.Z 0)ᴴ * 1 * st.Z 0 + B * Bᴴ) =
        st.Γ 0 * ((st.Z 0)ᴴ * 1 * st.Z 0) + st.Γ 0 * (B * Bᴴ) := Matrix.mul_add _ _ _
    have hZtr : (st.Γ 0 * ((st.Z 0)ᴴ * 1 * st.Z 0)).trace.re = 13 / 17 := by
      simp [st, Γ₀, Z₀, Matrix.trace, Matrix.vecMul, dotProduct, Matrix.mul_apply,
        Fin.sum_univ_two, map_div₀, map_ofNat]
      norm_num
    rw [hsplit, Matrix.trace_add, Complex.add_re, hZtr]
    linarith
  have hpen_new_ge : (57 / 10 : ℝ) ≤
      (∑ k : Fin 1, ∑ j : Fin 2, ((st'.sel k j : ℕ) : ℝ) *
        (∑ m : Fin 4, ‖st'.Wbar k m j - (st'.P * st'.W k) m j‖ ^ 2)) := by
    have hrow1 : ∀ j : Fin 2, (st'.P * st'.W 0) 1 j = 0 := by
      intro j; rw [Matrix.mul_apply, hP']; simp
    have hle1 : (∑ j : Fin 2, ((st'.sel 0 j : ℕ) : ℝ) *
        ‖st'.Wbar 0 1 j - (st'.P * st'.W 0) 1 j‖ ^ 2) ≤
        ∑ k : Fin 1, ∑ j : Fin 2, ((st'.sel k j : ℕ) : ℝ) *
          (∑ m : Fin 4, ‖st'.Wbar k m j - (st'.P * st'.W k) m j‖ ^ 2) := by
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
      refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      exact Finset.single_le_sum
        (f := fun m : Fin 4 ↦ ‖st'.Wbar 0 m j - (st'.P * st'.W 0) m j‖ ^ 2)
        (fun m _ ↦ sq_nonneg _) (Finset.mem_univ (1 : Fin 4))
    have hval1 : (∑ j : Fin 2, ((st'.sel 0 j : ℕ) : ℝ) *
        ‖st'.Wbar 0 1 j - (st'.P * st'.W 0) 1 j‖ ^ 2) = 1551518164 / 267551449 := by
      simp only [Fin.sum_univ_two, hrow1 0, hrow1 1, sub_zero, hst'_sel, hst'_Wbar, hW3]
      change ((st.sel 0 0 : ℕ) : ℝ) * ‖(29330 / 16357 : ℂ)‖ ^ 2 +
        ((st.sel 0 1 : ℕ) : ℝ) * ‖(26292 / 16357 : ℂ)‖ ^ 2 = _
      dsimp only [st, sel₀]
      norm_num
    linarith
  have hsur_lt :
      pliSurrogateObj H st'.Wbar st'.Γ st'.Z st'.sel st'.P st'.W 1 μ (1 / 2) (1 / 10) (1 / 80) 1 <
        pliSurrogateObj H st.Wbar st.Γ st.Z st.sel st.P st.W
          1 μ (1 / 2) (1 / 10) (1 / 80) 1 := by
    rw [pliSurrogateObj_def, pliSurrogateObj_def, wmmseObjective_def, wmmseObjective_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      hst'_Γ, hst'_sel]
    rw [wmmseUserTerm_def, wmmseUserTerm_def]
    have hhalfμ : 0 < (1 / 2 : ℝ) * μ := by positivity
    have hdiff_core :
        (st.Γ 0 * mseMatrix H st.Wbar st.sel 1 0 (st.Z 0)).trace.re +
            (1 / (2 * 1 : ℝ)) *
              (∑ k : Fin 1, ∑ j : Fin 2, ((st.sel k j : ℕ) : ℝ) *
                (∑ m : Fin 4, ‖st.Wbar k m j - (st.P * st.W k) m j‖ ^ 2)) <
          (st'.Γ 0 * mseMatrix H st'.Wbar st'.sel 1 0 (st'.Z 0)).trace.re +
            (1 / (2 * 1 : ℝ)) *
              (∑ k : Fin 1, ∑ j : Fin 2, ((st'.sel k j : ℕ) : ℝ) *
                (∑ m : Fin 4, ‖st'.Wbar k m j - (st'.P * st'.W k) m j‖ ^ 2)) := by
      rw [htr_old, hpen_old]
      linarith
    have hscaled : ((1 / 2 : ℝ) * μ) *
        ((st.Γ 0 * mseMatrix H st.Wbar st.sel 1 0 (st.Z 0)).trace.re +
          (1 / (2 * 1 : ℝ)) *
            (∑ k : Fin 1, ∑ j : Fin 2, ((st.sel k j : ℕ) : ℝ) *
              (∑ m : Fin 4, ‖st.Wbar k m j - (st.P * st.W k) m j‖ ^ 2))) <
        ((1 / 2 : ℝ) * μ) *
        ((st'.Γ 0 * mseMatrix H st'.Wbar st'.sel 1 0 (st'.Z 0)).trace.re +
          (1 / (2 * 1 : ℝ)) *
            (∑ k : Fin 1, ∑ j : Fin 2, ((st'.sel k j : ℕ) : ℝ) *
              (∑ m : Fin 4, ‖st'.Wbar k m j - (st'.P * st'.W k) m j‖ ^ 2))) :=
      mul_lt_mul_of_pos_left hdiff_core hhalfμ
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      hst'_Γ, hst'_sel] at hscaled
    have hL : (1 / 2 : ℝ) * μ *
        ((st.Γ 0 * mseMatrix H st.Wbar st.sel 1 0 (st.Z 0)).trace.re +
          (1 / (2 * 1 : ℝ)) *
            (∑ j : Fin 2, ((st.sel 0 j : ℕ) : ℝ) *
              (∑ m : Fin 4, ‖st.Wbar 0 m j - (st.P * st.W 0) m j‖ ^ 2))) =
        (1 / 2 : ℝ) * (μ * (st.Γ 0 * mseMatrix H st.Wbar st.sel 1 0 (st.Z 0)).trace.re) +
          (1 / 2 : ℝ) * μ / (2 * 1) *
            (∑ j : Fin 2, ((st.sel 0 j : ℕ) : ℝ) *
              (∑ m : Fin 4, ‖st.Wbar 0 m j - (st.P * st.W 0) m j‖ ^ 2)) := by ring
    have hR : (1 / 2 : ℝ) * μ *
        ((st.Γ 0 * mseMatrix H st'.Wbar st.sel 1 0 (st'.Z 0)).trace.re +
          (1 / (2 * 1 : ℝ)) *
            (∑ j : Fin 2, ((st.sel 0 j : ℕ) : ℝ) *
              (∑ m : Fin 4, ‖st'.Wbar 0 m j - (st'.P * st'.W 0) m j‖ ^ 2))) =
        (1 / 2 : ℝ) * (μ * (st.Γ 0 * mseMatrix H st'.Wbar st.sel 1 0 (st'.Z 0)).trace.re) +
          (1 / 2 : ℝ) * μ / (2 * 1) *
            (∑ j : Fin 2, ((st.sel 0 j : ℕ) : ℝ) *
              (∑ m : Fin 4, ‖st'.Wbar 0 m j - (st'.P * st'.W 0) m j‖ ^ 2)) := by ring
    rw [hL, hR] at hscaled
    linarith
  exact ⟨hΓ_pd, hdisc, hmask, hfeas, hZstep, hGammastep, hsur_lt⟩

/-! ### 2. Erratum 10: Finite-`D` Factorization Gap, Eq. `(42)` & `runPli` Trap (`L548–574`) -/

private lemma zero_trap_pliInnerStep {mt mr Ts D : ℕ}
    (H : Fin 1 → Matrix (Fin mr) (Fin mt) ℂ) {σSq μ β pRF pA ξ : ℝ}
    (hβ : β ≤ 1) (hpRF : 0 ≤ pRF) (hpA : 0 ≤ pA)
    (st : PliState 1 mr mt Ts)
    (hw : st.W = 0) (hsel : st.sel = 0) :
    let st' := pliInnerStep H D σSq μ β pRF pA ξ st
    st'.Wbar = 0 ∧ st'.W = 0 ∧ st'.sel = 0 ∧ st'.rho = st.rho := by
  dsimp only
  let st₁ := pliZStep H σSq st
  let st₂ := pliGammaStep H σSq μ st₁
  have hZ₁ : ∀ k : Fin 1, st₁.Z k = 0 := by
    intro k
    dsimp only [st₁]
    rw [pliZStep_def]
    dsimp only
    rw [optimalCombiner_def, hsel]
    simp [binaryDiagMatrix_def]
  have hm_zero : ∀ k j, pliMatchedVec H st₂.Z st₂.Γ st₂.P st₂.W st₂.rho k j = 0 := by
    intro k j
    ext m
    have hZ₂ : st₂.Z k = 0 := hZ₁ k
    have hW₂ : st₂.W k = 0 := by
      change st.W k = 0
      rw [hw]; rfl
    rw [pliMatchedVec_apply, hZ₂, hW₂]
    simp
  let st₃ := pliBeamformerStep H μ β pRF pA ξ st₂
  have hW₃ : st₃.Wbar = 0 := by
    funext k
    dsimp only [st₃]
    rw [pliBeamformerStep_Wbar]
    ext m j
    rw [Matrix.of_apply, hm_zero k j, pliOptimalStreamBeamformer_def, Matrix.mulVec_zero]
    simp
  have hsel₃ : st₃.sel = 0 := by
    funext k j
    dsimp only [st₃]
    rw [pliBeamformerStep_sel]
    dsimp only
    simp only [hm_zero k j, pliOptimalStreamBeamformer_def, Matrix.mulVec_zero, dotProduct_zero,
      Complex.zero_re, mul_zero, sub_zero, zero_add, pliOptimalStreamSelection_def]
    have hnonneg : 0 ≤ (1 - β) * (pRF + 2 * (mt : ℝ) * pA) :=
      mul_nonneg (sub_nonneg.mpr hβ) (by positivity)
    exact ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt_of_ge hnonneg)
  have hle₃ : activeStreamCount st₃.sel ≤ Ts := by
    rw [hsel₃, activeStreamCount_def]; simp
  have hW' :
      (pliDynamicBasebandStep (pliDynamicAnalogStep D st₃ hle₃) hle₃).W = 0 := by
    funext k
    ext r j
    have hW_step := pliDynamicBasebandStep_W (pliDynamicAnalogStep D st₃ hle₃) hle₃ k
    rw [hW_step, pliDynamicBasebandMatrix_def, pliBasebandExtend_apply]
    split_ifs with h
    · have hact0 : activeStreamCount (pliDynamicAnalogStep D st₃ hle₃).sel = 0 := by
        rw [show (pliDynamicAnalogStep D st₃ hle₃).sel = 0 from hsel₃, activeStreamCount_def]
        simp
      omega
    · rfl
  have hst'_eq : pliInnerStep H D σSq μ β pRF pA ξ st =
      pliDynamicBasebandStep (pliDynamicAnalogStep D st₃ hle₃) hle₃ :=
    pliInnerStep_eq_dynamic H D σSq μ β pRF pA ξ st hle₃
  rw [hst'_eq]
  exact ⟨hW₃, hW', hsel₃, rfl⟩

private lemma zero_trap_pliInnerLoop {mt mr Ts D : ℕ}
    (H : Fin 1 → Matrix (Fin mr) (Fin mt) ℂ) {σSq μ β pRF pA ξ : ℝ}
    (hβ : β ≤ 1) (hpRF : 0 ≤ pRF) (hpA : 0 ≤ pA) :
    ∀ (nInner : ℕ) (st : PliState 1 mr mt Ts),
      st.W = 0 → st.sel = 0 →
      let st' := pliInnerLoop H D σSq μ β pRF pA ξ nInner st
      st'.W = 0 ∧ st'.sel = 0 ∧ (1 ≤ nInner → st'.Wbar = 0) ∧ st'.rho = st.rho
  | 0, st, hw, hsel => by
      dsimp only; rw [pliInnerLoop_zero]
      exact ⟨hw, hsel, fun h ↦ by omega, rfl⟩
  | n + 1, st, hw, hsel => by
      rw [pliInnerLoop_succ]
      obtain ⟨hwbar1, hw1, hsel1, hρ1⟩ := zero_trap_pliInnerStep H hβ hpRF hpA st hw hsel
      obtain ⟨hw2, hsel2, hwbar2, hρ2⟩ :=
        zero_trap_pliInnerLoop H hβ hpRF hpA n (pliInnerStep H D σSq μ β pRF pA ξ st) hw1 hsel1
      refine ⟨hw2, hsel2, fun _ ↦ ?_, hρ2.trans hρ1⟩
      cases n with
      | zero => rw [pliInnerLoop_zero]; exact hwbar1
      | succ m => exact hwbar2 (Nat.succ_le_succ (Nat.zero_le m))

private lemma zero_trap_runPli {mt mr Ts D : ℕ}
    (H : Fin 1 → Matrix (Fin mr) (Fin mt) ℂ) {σSq μ β pRF pA ξ cBar : ℝ}
    (hβ : β ≤ 1) (hpRF : 0 ≤ pRF) (hpA : 0 ≤ pA) {nInner : ℕ} (hnI : 1 ≤ nInner) :
    ∀ (nOuter : ℕ) (st : PliState 1 mr mt Ts),
      st.W = 0 → st.sel = 0 →
      let st' := runPli H D σSq μ β pRF pA ξ cBar nInner nOuter st
      st'.W = 0 ∧ st'.sel = 0 ∧ ((st.Wbar = 0 ∨ 1 ≤ nOuter) → st'.Wbar = 0)
  | 0, st, hw, hsel => by
      dsimp only; rw [runPli_zero]
      exact ⟨hw, hsel, fun h ↦ h.elim id (fun h0 ↦ by omega)⟩
  | n + 1, st, hw, hsel => by
      rw [runPli_succ]
      obtain ⟨hw1, hsel1, hwbar1, _⟩ :=
        zero_trap_pliInnerLoop H hβ hpRF hpA nInner st hw hsel
      have hwbar_loop : (pliInnerLoop H D σSq μ β pRF pA ξ nInner st).Wbar = 0 := hwbar1 hnI
      obtain ⟨hw2, hsel2, hwbar2⟩ := zero_trap_runPli H hβ hpRF hpA hnI n
        (pliOuterStep cBar (pliInnerLoop H D σSq μ β pRF pA ξ nInner st)) hw1 hsel1
      exact ⟨hw2, hsel2, fun _ ↦ hwbar2 (Or.inl hwbar_loop)⟩

private lemma erratum_finite_D_gap_aux :
    let sel₁ : Fin 1 → Fin 2 → Fin 2 := fun _ j ↦ if j = 0 then 1 else 0
    let Wbar₁ : Fin 1 → Matrix (Fin 4) (Fin 2) ℂ :=
      fun _ ↦ Matrix.of ![![1, 0], ![(1 / 2 : ℂ), 0], ![0, 0], ![0, 0]]
    DigitalBeamformerFeasible 2 2 sel₁ Wbar₁ ∧
      ∀ (P : Matrix (Fin 4) (Fin 1) ℂ) (W : Fin 1 → Matrix (Fin 1) (Fin 2) ℂ),
        IsDiscreteDoublePhase 1 P →
        (1 / 8 : ℝ) ≤ ∑ k : Fin 1, ‖Wbar₁ k * binaryDiagMatrix (sel₁ k) - P * W k‖ ^ 2 := by
  dsimp only
  let sel₁ : Fin 1 → Fin 2 → Fin 2 := fun _ j ↦ if j = 0 then 1 else 0
  let Wbar₁ : Fin 1 → Matrix (Fin 4) (Fin 2) ℂ :=
    fun _ ↦ Matrix.of ![![1, 0], ![(1 / 2 : ℂ), 0], ![0, 0], ![0, 0]]
  refine ⟨?_, ?_⟩
  · rw [digitalBeamformerFeasible_iff]
    refine ⟨by simp [activeStreamCount_def], ?_⟩
    rw [totalTransmitPower_mul_binaryDiagMatrix_eq_streamwise]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      Fin.sum_univ_two, Fin.sum_univ_four, ↓reduceIte, Fin.one_eq_zero_iff,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hnorm : ∀ x : ℝ, ‖(x : ℂ)‖ ^ 2 = x ^ 2 := fun x ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, hnorm]
    norm_num
  · intro P W hP
    rcases hP with ⟨P₁, P₂', h₁, h₂, rfl⟩
    have h00 : P₁ 0 0 + P₂' 0 0 ∈ doubleDiscretePhaseSet 1 :=
      ⟨P₁ 0 0, h₁ 0 0, P₂' 0 0, h₂ 0 0, rfl⟩
    have h10 : P₁ 1 0 + P₂' 1 0 ∈ doubleDiscretePhaseSet 1 :=
      ⟨P₁ 1 0, h₁ 1 0, P₂' 1 0, h₂ 1 0, rfl⟩
    rw [mem_doubleDiscretePhaseSet_one_iff] at h00 h10
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
    have hle_col0 : Complex.normSq ((Wbar₁ 0 * binaryDiagMatrix (sel₁ 0) -
          (P₁ + P₂') * W 0) 0 0) +
        Complex.normSq ((Wbar₁ 0 * binaryDiagMatrix (sel₁ 0) - (P₁ + P₂') * W 0) 1 0) ≤
        ∑ m : Fin 4, ∑ j : Fin 2, Complex.normSq
          ((Wbar₁ 0 * binaryDiagMatrix (sel₁ 0) - (P₁ + P₂') * W 0) m j) := by
      have hcol0 : ∀ m : Fin 4, Complex.normSq
          ((Wbar₁ 0 * binaryDiagMatrix (sel₁ 0) - (P₁ + P₂') * W 0) m 0) ≤
          ∑ j : Fin 2, Complex.normSq
            ((Wbar₁ 0 * binaryDiagMatrix (sel₁ 0) - (P₁ + P₂') * W 0) m j) := fun m ↦
        Finset.single_le_sum (fun _ _ ↦ Complex.normSq_nonneg _) (Finset.mem_univ (0 : Fin 2))
      have hsum_ge :
          Complex.normSq ((Wbar₁ 0 * binaryDiagMatrix (sel₁ 0) - (P₁ + P₂') * W 0) 0 0) +
            Complex.normSq ((Wbar₁ 0 * binaryDiagMatrix (sel₁ 0) - (P₁ + P₂') * W 0) 1 0) ≤
            ∑ m : Fin 4, Complex.normSq
              ((Wbar₁ 0 * binaryDiagMatrix (sel₁ 0) - (P₁ + P₂') * W 0) m 0) := by
        simp only [Fin.sum_univ_four]
        linarith [Complex.normSq_nonneg
          ((Wbar₁ 0 * binaryDiagMatrix (sel₁ 0) - (P₁ + P₂') * W 0) 2 0),
          Complex.normSq_nonneg
          ((Wbar₁ 0 * binaryDiagMatrix (sel₁ 0) - (P₁ + P₂') * W 0) 3 0)]
      exact hsum_ge.trans (Finset.sum_le_sum fun m _ ↦ hcol0 m)
    have he00 : (Wbar₁ 0 * binaryDiagMatrix (sel₁ 0) - (P₁ + P₂') * W 0) 0 0 =
        1 - (P₁ 0 0 + P₂' 0 0) * W 0 0 0 := by
      simp [Wbar₁, sel₁, Matrix.mul_apply, Matrix.vecMul, dotProduct, binaryDiagMatrix_def,
        Fin.sum_univ_two]
    have he10 : (Wbar₁ 0 * binaryDiagMatrix (sel₁ 0) - (P₁ + P₂') * W 0) 1 0 =
        1 / 2 - (P₁ 1 0 + P₂' 1 0) * W 0 0 0 := by
      simp [Wbar₁, sel₁, Matrix.mul_apply, Matrix.vecMul, dotProduct, binaryDiagMatrix_def,
        Fin.sum_univ_two]
    rw [he00, he10] at hle_col0
    set w := W 0 0 0
    have hge18 : (1 / 8 : ℝ) ≤
        Complex.normSq (1 - (P₁ 0 0 + P₂' 0 0) * w) +
          Complex.normSq (1 / 2 - (P₁ 1 0 + P₂' 1 0) * w) := by
      rcases h00 with h0 | h0 | h0 <;> rcases h10 with h1 | h1 | h1 <;> rw [h0, h1] <;>
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
          Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
          Complex.re_ofNat, Complex.im_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im,
          zero_mul, sub_zero, add_zero, mul_zero]
      · nlinarith [sq_nonneg (2 * w.re + 3 / 4), sq_nonneg w.im]
      · nlinarith [sq_nonneg (1 + 2 * w.re), sq_nonneg w.im]
      · nlinarith [sq_nonneg (2 * w.re + 1 / 4), sq_nonneg w.im]
      · norm_num; nlinarith [sq_nonneg w.re, sq_nonneg w.im]
      · norm_num
      · norm_num; nlinarith [sq_nonneg w.re, sq_nonneg w.im]
      · nlinarith [sq_nonneg (2 * w.re - 1 / 4), sq_nonneg w.im]
      · nlinarith [sq_nonneg (1 - 2 * w.re), sq_nonneg w.im]
      · nlinarith [sq_nonneg (2 * w.re - 3 / 4), sq_nonneg w.im]
    exact hge18.trans hle_col0

private lemma erratum_alg3_bisection_aux :
    let sel₁ : Fin 1 → Fin 2 → Fin 2 := fun _ j ↦ if j = 0 then 1 else 0
    let H₂ : Fin 1 → Matrix (Fin 2) (Fin 4) ℂ := fun _ ↦ Matrix.of ![![1, 0, 0, 0], ![0, 0, 0, 0]]
    let Wbar₂ : Fin 1 → Matrix (Fin 4) (Fin 2) ℂ :=
      fun _ ↦ Matrix.of ![![1, 0], ![0, 0], ![0, 0], ![0, 0]]
    let P₂ : Matrix (Fin 4) (Fin 2) ℂ := Matrix.of ![![2, 0], ![0, 2], ![0, 0], ![0, 0]]
    let W₂ : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ Matrix.of ![![(1 / 4 : ℂ), 0], ![0, 0]]
    let st_bis_ex : PliState 1 2 4 2 := ⟨Wbar₂, fun _ ↦ 1, fun _ ↦ 1, sel₁, P₂, W₂, 1 / 100⟩
    DigitalBeamformerFeasible 2 1 st_bis_ex.sel st_bis_ex.Wbar ∧
      IsDiscreteDoublePhase 1 st_bis_ex.P ∧
      (∀ k : Fin 1, st_bis_ex.W k * binaryDiagMatrix (st_bis_ex.sel k) = st_bis_ex.W k) ∧
      ∀ ξ : ℝ, 0 < ξ →
        totalTransmitPower (fun k ↦
          (pliBeamformerStep H₂ 1 (1 / 2) (1 / 2) (1 / 16) ξ st_bis_ex).Wbar k *
            binaryDiagMatrix
              ((pliBeamformerStep H₂ 1 (1 / 2) (1 / 2) (1 / 16) ξ st_bis_ex).sel k)) < 1 := by
  dsimp only
  let sel₁ : Fin 1 → Fin 2 → Fin 2 := fun _ j ↦ if j = 0 then 1 else 0
  let H₂ : Fin 1 → Matrix (Fin 2) (Fin 4) ℂ := fun _ ↦ Matrix.of ![![1, 0, 0, 0], ![0, 0, 0, 0]]
  let Wbar₂ : Fin 1 → Matrix (Fin 4) (Fin 2) ℂ :=
    fun _ ↦ Matrix.of ![![1, 0], ![0, 0], ![0, 0], ![0, 0]]
  let P₂ : Matrix (Fin 4) (Fin 2) ℂ := Matrix.of ![![2, 0], ![0, 2], ![0, 0], ![0, 0]]
  let W₂ : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ Matrix.of ![![(1 / 4 : ℂ), 0], ![0, 0]]
  let st_bis_ex : PliState 1 2 4 2 := ⟨Wbar₂, fun _ ↦ 1, fun _ ↦ 1, sel₁, P₂, W₂, 1 / 100⟩
  have hfeas2 : DigitalBeamformerFeasible 2 1 st_bis_ex.sel st_bis_ex.Wbar := by
    rw [digitalBeamformerFeasible_iff]
    refine ⟨by simp [st_bis_ex, sel₁, activeStreamCount_def], ?_⟩
    rw [totalTransmitPower_mul_binaryDiagMatrix_eq_streamwise]
    simp [st_bis_ex, sel₁, Wbar₂, Fin.sum_univ_two, Fin.sum_univ_four]
  have hdisc2 : IsDiscreteDoublePhase 1 st_bis_ex.P := by
    refine ⟨Matrix.of ![![1, 1], ![1, 1], ![1, 1], ![1, 1]],
      Matrix.of ![![1, -1], ![-1, 1], ![-1, -1], ![-1, -1]], ?_, ?_, ?_⟩
    · intro i j
      exact (mem_discretePhaseSet_one_iff _).mpr (by fin_cases i <;> fin_cases j <;> simp)
    · intro i j
      exact (mem_discretePhaseSet_one_iff _).mpr (by fin_cases i <;> fin_cases j <;> simp)
    · ext i j; fin_cases i <;> fin_cases j <;> simp [st_bis_ex, P₂] <;> norm_num
  have hmask2 : ∀ k : Fin 1,
      st_bis_ex.W k * binaryDiagMatrix (st_bis_ex.sel k) = st_bis_ex.W k := by
    intro k; obtain rfl : k = 0 := Subsingleton.elim k 0
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [st_bis_ex, W₂, sel₁, Matrix.mul_apply, binaryDiagMatrix_def, Fin.sum_univ_two]
  have hA2 : (∑ i : Fin 1,
      (H₂ i)ᴴ * st_bis_ex.Z i * st_bis_ex.Γ i * (st_bis_ex.Z i)ᴴ * H₂ i) =
      Matrix.diagonal ![(1 : ℂ), 0, 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [st_bis_ex, H₂, Matrix.mul_apply, Fin.sum_univ_two]
  have hB2_inv : ∀ ξ : ℝ, 0 < ξ →
      ((((1 + 2 * (1 / 100 : ℝ) * ξ) / (2 * (1 / 100)) : ℝ) : ℂ) •
          (1 : Matrix (Fin 4) (Fin 4) ℂ) +
        ∑ i : Fin 1,
          (H₂ i)ᴴ * st_bis_ex.Z i * st_bis_ex.Γ i * (st_bis_ex.Z i)ᴴ * H₂ i)⁻¹ =
      Matrix.diagonal ![(((51 + ξ)⁻¹ : ℝ) : ℂ), (((50 + ξ)⁻¹ : ℝ) : ℂ),
        (((50 + ξ)⁻¹ : ℝ) : ℂ), (((50 + ξ)⁻¹ : ℝ) : ℂ)] := by
    intro ξ hξ
    refine Matrix.inv_eq_left_inv ?_
    rw [hA2]
    have hc : (1 + 2 * (1 / 100 : ℝ) * ξ) / (2 * (1 / 100)) = 50 + ξ := by ring
    have h51 : (51 + (ξ : ℂ)) ≠ 0 := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_add]
      exact Complex.ofReal_ne_zero.mpr (by linarith)
    have h50 : (50 + (ξ : ℂ)) ≠ 0 := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_add]
      exact Complex.ofReal_ne_zero.mpr (by linarith)
    have hsmul : ((50 + ξ : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) =
        Matrix.diagonal fun _ ↦ ((50 + ξ : ℝ) : ℂ) := by
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
    rw [hc, hsmul, Matrix.diagonal_add, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i; fin_cases i
    · simp only [Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_ofNat]
      calc (51 + (ξ : ℂ))⁻¹ * ((50 + (ξ : ℂ)) + 1)
          = (51 + (ξ : ℂ))⁻¹ * (51 + (ξ : ℂ)) := by ring
        _ = 1 := inv_mul_cancel₀ h51
    · simp [inv_mul_cancel₀ h50]
    · simp [inv_mul_cancel₀ h50]
    · simp [inv_mul_cancel₀ h50]
  have hm2_0 : pliMatchedVec H₂ st_bis_ex.Z st_bis_ex.Γ st_bis_ex.P st_bis_ex.W
      (1 / 100) 0 0 = ![(26 : ℂ), 0, 0, 0] := by
    ext m; rw [pliMatchedVec_apply]
    fin_cases m <;>
      simp [st_bis_ex, H₂, P₂, W₂, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hm2_1 : pliMatchedVec H₂ st_bis_ex.Z st_bis_ex.Γ st_bis_ex.P st_bis_ex.W
      (1 / 100) 0 1 = 0 := by
    ext m; rw [pliMatchedVec_apply]
    fin_cases m <;>
      simp [st_bis_ex, H₂, P₂, W₂, Matrix.mul_apply, Fin.sum_univ_two]
  have hlt1 : ∀ ξ : ℝ, 0 < ξ →
      totalTransmitPower (fun k ↦
        (pliBeamformerStep H₂ 1 (1 / 2) (1 / 2) (1 / 16) ξ st_bis_ex).Wbar k *
          binaryDiagMatrix
            ((pliBeamformerStep H₂ 1 (1 / 2) (1 / 2) (1 / 16) ξ st_bis_ex).sel k)) < 1 := by
    intro ξ hξ
    rw [totalTransmitPower_mul_binaryDiagMatrix_eq_streamwise]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      Fin.sum_univ_two]
    let st_b := pliBeamformerStep H₂ 1 (1 / 2) (1 / 2) (1 / 16) ξ st_bis_ex
    have hw2_0 : (fun m : Fin 4 ↦ st_b.Wbar 0 m 0) = ![((26 / (51 + ξ) : ℝ) : ℂ), 0, 0, 0] := by
      dsimp only [st_b]
      rw [pliBeamformerStep_Wbar]
      ext m
      rw [Matrix.of_apply, pliOptimalStreamBeamformer_def, hB2_inv ξ hξ, hm2_0]
      fin_cases m <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, div_eq_mul_inv, mul_comm]
    have hw2_1 : (fun m : Fin 4 ↦ st_b.Wbar 0 m 1) = 0 := by
      dsimp only [st_b]
      rw [pliBeamformerStep_Wbar]
      ext m
      rw [Matrix.of_apply, pliOptimalStreamBeamformer_def, hm2_1, Matrix.mulVec_zero]
    have hs0_le : ((st_b.sel 0 0 : ℕ) : ℝ) ≤ 1 := by
      have hlt : (st_b.sel 0 0 : ℕ) < 2 := Fin.isLt _
      exact_mod_cast (show (st_b.sel 0 0 : ℕ) ≤ 1 by omega)
    have hn0 : (∑ m : Fin 4, ‖st_b.Wbar 0 m 0‖ ^ 2) = 26 ^ 2 / (51 + ξ) ^ 2 := by
      have hfn : (∑ m : Fin 4, ‖(fun m' ↦ st_b.Wbar 0 m' 0) m‖ ^ 2) =
          26 ^ 2 / (51 + ξ) ^ 2 := by
        have hs : (∑ m : Fin 4, ‖(![((26 / (51 + ξ) : ℝ) : ℂ), 0, 0, 0]) m‖ ^ 2) =
            ‖((26 / (51 + ξ) : ℝ) : ℂ)‖ ^ 2 := by
          rw [Fin.sum_univ_four]
          simp
        rw [hw2_0, hs, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow]
      exact hfn
    have hn1 : (∑ m : Fin 4, ‖st_b.Wbar 0 m 1‖ ^ 2) = 0 := by
      have hfn : (∑ m : Fin 4, ‖(fun m' ↦ st_b.Wbar 0 m' 1) m‖ ^ 2) = 0 := by
        rw [hw2_1]; simp
      exact hfn
    change ((st_b.sel 0 0 : ℕ) : ℝ) * (∑ m : Fin 4, ‖st_b.Wbar 0 m 0‖ ^ 2) +
        ((st_b.sel 0 1 : ℕ) : ℝ) * (∑ m : Fin 4, ‖st_b.Wbar 0 m 1‖ ^ 2) < 1
    rw [hn0, hn1, mul_zero, add_zero]
    have hden : (51 : ℝ) ^ 2 < (51 + ξ) ^ 2 := by nlinarith
    have hdiv : 26 ^ 2 / (51 + ξ) ^ 2 < 26 ^ 2 / 51 ^ 2 := by
      exact div_lt_div_of_pos_left (by norm_num) (by norm_num) hden
    have hmul : ((st_b.sel 0 0 : ℕ) : ℝ) * (26 ^ 2 / (51 + ξ) ^ 2) ≤
        1 * (26 ^ 2 / (51 + ξ) ^ 2) :=
      mul_le_mul_of_nonneg_right hs0_le (by positivity)
    linarith
  exact ⟨hfeas2, hdisc2, hmask2, hlt1⟩

private lemma erratum_alg3_trap_aux :
    let sel₁ : Fin 1 → Fin 2 → Fin 2 := fun _ j ↦ if j = 0 then 1 else 0
    let Wbar₂ : Fin 1 → Matrix (Fin 4) (Fin 2) ℂ :=
      fun _ ↦ Matrix.of ![![1, 0], ![0, 0], ![0, 0], ![0, 0]]
    let P₂ : Matrix (Fin 4) (Fin 2) ℂ := Matrix.of ![![2, 0], ![0, 2], ![0, 0], ![0, 0]]
    let H₃ : Fin 1 → Matrix (Fin 2) (Fin 4) ℂ := fun _ ↦ Matrix.of ![![2, 0, 0, 0], ![0, 0, 0, 0]]
    let st_trap : PliState 1 2 4 2 := ⟨Wbar₂, fun _ ↦ 1, fun _ ↦ 0, sel₁, P₂, 0, 1 / 100⟩
    let P_ref : Matrix (Fin 4) (Fin (activeStreamCount sel₁)) ℂ :=
      Matrix.of fun m _ ↦ if m = 0 then 2 else 0
    let W_ref : Fin 1 → Matrix (Fin (activeStreamCount sel₁)) (Fin 2) ℂ :=
      fun _ ↦ Matrix.of fun _ j ↦ if j = 0 then (1 / 2 : ℂ) else 0
    let μ : ℝ := (Real.log 2)⁻¹
    HybridFeasible 2 1 true 1 sel₁ P_ref W_ref ∧
      (1 / 2 : ℝ) < hybridObjective H₃
        (fun k ↦ P_ref * W_ref k * binaryDiagMatrix (sel₁ k)) 1 (1 / 2) (1 / 2) (1 / 16)
        (activeStreamCount sel₁) ∧
      ∀ nInner nOuter : ℕ, 1 ≤ nInner → 1 ≤ nOuter →
        let st_out := runPli H₃ 1 1 μ (1 / 2) (1 / 2) (1 / 16) 1 (1 / 2) nInner nOuter st_trap
        (∀ k : Fin 1, st_out.Wbar k * binaryDiagMatrix (st_out.sel k) = 0) ∧
          st_out.W = 0 ∧ st_out.sel = 0 ∧
          (2 ≤ nInner ∨ 2 ≤ nOuter → st_out.Wbar = 0) ∧
          hybridObjective H₃ (fun k ↦ st_out.Wbar k * binaryDiagMatrix (st_out.sel k))
            1 (1 / 2) (1 / 2) (1 / 16) (activeStreamCount st_out.sel) = 0 := by
  dsimp only
  let sel₁ : Fin 1 → Fin 2 → Fin 2 := fun _ j ↦ if j = 0 then 1 else 0
  let Wbar₂ : Fin 1 → Matrix (Fin 4) (Fin 2) ℂ :=
    fun _ ↦ Matrix.of ![![1, 0], ![0, 0], ![0, 0], ![0, 0]]
  let P₂ : Matrix (Fin 4) (Fin 2) ℂ := Matrix.of ![![2, 0], ![0, 2], ![0, 0], ![0, 0]]
  let H₃ : Fin 1 → Matrix (Fin 2) (Fin 4) ℂ := fun _ ↦ Matrix.of ![![2, 0, 0, 0], ![0, 0, 0, 0]]
  let st_trap : PliState 1 2 4 2 := ⟨Wbar₂, fun _ ↦ 1, fun _ ↦ 0, sel₁, P₂, 0, 1 / 100⟩
  let P_ref : Matrix (Fin 4) (Fin (activeStreamCount sel₁)) ℂ :=
    Matrix.of fun m _ ↦ if m = 0 then 2 else 0
  let W_ref : Fin 1 → Matrix (Fin (activeStreamCount sel₁)) (Fin 2) ℂ :=
    fun _ ↦ Matrix.of fun _ j ↦ if j = 0 then (1 / 2 : ℂ) else 0
  let μ : ℝ := (Real.log 2)⁻¹
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hTs1 : activeStreamCount sel₁ = 1 := by
    rw [activeStreamCount_def]
    simp [sel₁, Fin.sum_univ_two]
  have hPW_ref : P_ref * W_ref 0 * binaryDiagMatrix (sel₁ 0) =
      Matrix.of ![![(1 : ℂ), 0], ![0, 0], ![0, 0], ![0, 0]] := by
    have hmul_raw : P_ref * W_ref 0 = Matrix.of ![![(1 : ℂ), 0], ![0, 0], ![0, 0], ![0, 0]] := by
      ext m j
      rw [Matrix.mul_apply]
      have hconst : (∑ r : Fin (activeStreamCount sel₁), P_ref m r * W_ref 0 r j) =
          (activeStreamCount sel₁ : ℂ) *
            ((if m = 0 then (2 : ℂ) else 0) * (if j = 0 then (1 / 2 : ℂ) else 0)) := by
        simp only [P_ref, W_ref, Matrix.of_apply, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
      rw [hconst, hTs1]
      fin_cases m <;> fin_cases j <;> simp
    rw [hmul_raw]
    ext m j; fin_cases m <;> fin_cases j <;>
      simp [sel₁, Matrix.mul_apply, binaryDiagMatrix_def, Fin.sum_univ_two]
  have hfeas_ref : HybridFeasible 2 1 true 1 sel₁ P_ref W_ref := by
    rw [hybridFeasible_def]
    refine ⟨by rw [hTs1]; decide, ?_, ?_⟩
    · rw [totalTransmitPower_def]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        hPW_ref, Matrix.frobenius_norm_sq_eq_sum_normSq, Fin.sum_univ_four, Fin.sum_univ_two]
      simp [Complex.normSq]
    · simp only [↓reduceIte]
      have hP1 : ∀ m r, P_ref m r ∈ doubleDiscretePhaseSet 1 := by
        intro m r
        fin_cases m
        · exact (mem_doubleDiscretePhaseSet_one_iff _).mpr (Or.inr (Or.inr (by simp [P_ref])))
        · exact (mem_doubleDiscretePhaseSet_one_iff _).mpr (Or.inr (Or.inl (by simp [P_ref])))
        · exact (mem_doubleDiscretePhaseSet_one_iff _).mpr (Or.inr (Or.inl (by simp [P_ref])))
        · exact (mem_doubleDiscretePhaseSet_one_iff _).mpr (Or.inr (Or.inl (by simp [P_ref])))
      have hex : ∀ m r, ∃ p₁ ∈ discretePhaseSet 1, ∃ p₂ ∈ discretePhaseSet 1,
          P_ref m r = p₁ + p₂ := fun m r ↦ hP1 m r
      choose P₁ h₁ P₂' h₂ hsum using hex
      exact ⟨Matrix.of P₁, Matrix.of P₂', h₁, h₂, by ext m r; exact hsum m r⟩
  have hobj_ref : (1 / 2 : ℝ) < hybridObjective H₃
      (fun k ↦ P_ref * W_ref k * binaryDiagMatrix (sel₁ k)) 1 (1 / 2) (1 / 2) (1 / 16)
      (activeStreamCount sel₁) := by
    rw [hybridObjective_def, hardwarePower_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
    rw [achievableRate_def, interferenceNoiseCov_def]
    have hact_cast : ((activeStreamCount sel₁ : ℕ) : ℝ) = 1 := by rw [hTs1]; norm_num
    have herase : (Finset.univ.erase (0 : Fin 1)) = ∅ := by decide
    simp only [herase, Finset.sum_empty, zero_add, Complex.ofReal_one, one_smul, hact_cast]
    have hdet : ((1 + (1 : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ *
        userGram (H₃ 0) (P_ref * W_ref 0 * binaryDiagMatrix (sel₁ 0))).det).re = 5 := by
      rw [inv_one, Matrix.one_mul, userGram_def, hPW_ref]
      have hHF : H₃ 0 * Matrix.of ![![(1 : ℂ), 0], ![0, 0], ![0, 0], ![0, 0]] =
          Matrix.of ![![(2 : ℂ), 0], ![0, 0]] := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [H₃, Matrix.mul_apply, Fin.sum_univ_four]
      rw [hHF]
      have hm : (1 + Matrix.of ![![(2 : ℂ), 0], ![0, 0]] *
          (Matrix.of ![![(2 : ℂ), 0], ![0, 0]])ᴴ) = Matrix.of ![![(5 : ℂ), 0], ![0, 1]] := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, map_ofNat]; norm_num
      rw [hm, Matrix.det_fin_two]
      simp
    rw [hdet]
    have hlog4 : (2 : ℝ) < Real.logb 2 5 := by
      have h4 : Real.logb 2 4 = 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow]
        simp
      have hlt : Real.logb 2 4 < Real.logb 2 5 :=
        Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num)
      linarith
    norm_num
    linarith
  have hstep1 :
      let st1 := pliInnerStep H₃ 1 1 μ (1 / 2) (1 / 2) (1 / 16) 1 st_trap
      st1.W = 0 ∧ st1.sel = 0 := by
    dsimp only
    let st₁ := pliZStep H₃ 1 st_trap
    let st₂ := pliGammaStep H₃ 1 μ st₁
    have hHF_t : H₃ 0 * (st_trap.Wbar 0 * binaryDiagMatrix (st_trap.sel 0)) =
        Matrix.of ![![(2 : ℂ), 0], ![0, 0]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [st_trap, H₃, Wbar₂, sel₁, Matrix.mul_apply, Matrix.vecMul, dotProduct,
          binaryDiagMatrix_def, Fin.sum_univ_four]
    have htot_inv : (totalCov H₃ (fun l ↦ st_trap.Wbar l * binaryDiagMatrix (st_trap.sel l))
        1 0)⁻¹ = Matrix.of ![![(1 / 5 : ℂ), 0], ![0, 1]] := by
      refine Matrix.inv_eq_left_inv ?_
      rw [totalCov_def, interferenceNoiseCov_def, userGram_def]
      have herase : (Finset.univ.erase (0 : Fin 1)) = ∅ := by decide
      simp only [herase, Finset.sum_empty, zero_add, Complex.ofReal_one, one_smul]
      change Matrix.of ![![(1 / 5 : ℂ), 0], ![0, 1]] * (1 + (H₃ 0 *
          (st_trap.Wbar 0 * binaryDiagMatrix (st_trap.sel 0))) *
          (H₃ 0 * (st_trap.Wbar 0 * binaryDiagMatrix (st_trap.sel 0)))ᴴ) = 1
      rw [hHF_t]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, map_ofNat];
        norm_num
    have hZ_t : st₁.Z 0 = Matrix.of ![![(2 / 5 : ℂ), 0], ![0, 0]] := by
      dsimp only [st₁]
      rw [pliZStep_def]
      dsimp only
      rw [optimalCombiner_def]
      have hassoc : H₃ 0 * st_trap.Wbar 0 * binaryDiagMatrix (st_trap.sel 0) =
          H₃ 0 * (st_trap.Wbar 0 * binaryDiagMatrix (st_trap.sel 0)) := Matrix.mul_assoc _ _ _
      rw [hassoc, htot_inv, hHF_t]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    have hmse_t : mseMatrix H₃ st₁.Wbar st₁.sel 1 0 (st₁.Z 0) =
        Matrix.of ![![(1 / 5 : ℂ), 0], ![0, 1]] := by
      rw [mseMatrix_def, interferenceNoiseCov_def]
      have herase : (Finset.univ.erase (0 : Fin 1)) = ∅ := by decide
      simp only [herase, Finset.sum_empty, zero_add, Complex.ofReal_one, one_smul]
      have hW1 : st₁.Wbar 0 = st_trap.Wbar 0 := rfl
      have hs1 : st₁.sel 0 = st_trap.sel 0 := rfl
      have hassoc : (st₁.Z 0)ᴴ * H₃ 0 * st₁.Wbar 0 * binaryDiagMatrix (st₁.sel 0) =
          (st₁.Z 0)ᴴ * (H₃ 0 * (st_trap.Wbar 0 * binaryDiagMatrix (st_trap.sel 0))) := by
        rw [hW1, hs1]; simp only [Matrix.mul_assoc]
      rw [hassoc, hZ_t, hHF_t]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, map_div₀, map_ofNat]; norm_num
    have hΓ_t : st₂.Γ 0 = Matrix.of ![![(5 : ℂ), 0], ![0, 1]] := by
      dsimp only [st₂]
      rw [pliGammaStep_def]
      dsimp only
      rw [hmse_t, optimalWeightMatrix_def]
      have hμlog : (μ * Real.log 2)⁻¹ = 1 := by
        dsimp only [μ]; rw [inv_mul_cancel₀ hlog2_pos.ne', inv_one]
      have hinv5 : (Matrix.of ![![(1 / 5 : ℂ), 0], ![0, 1]])⁻¹ =
          Matrix.of ![![(5 : ℂ), 0], ![0, 1]] := by
        refine Matrix.inv_eq_left_inv ?_
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [hμlog, Complex.ofReal_one, one_smul, hinv5]
    have hA_t : (∑ i : Fin 1, (H₃ i)ᴴ * st₂.Z i * st₂.Γ i * (st₂.Z i)ᴴ * H₃ i) =
        Matrix.diagonal ![(16 / 5 : ℂ), 0, 0, 0] := by
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
      have hZ2 : st₂.Z 0 = st₁.Z 0 := rfl
      rw [hZ2, hZ_t, hΓ_t]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [H₃, Matrix.mul_apply, Fin.sum_univ_two, map_div₀, map_ofNat]; norm_num
    have hB_t_inv :
        ((((1 + 2 * (1 / 100 : ℝ) * 1) / (2 * (1 / 100)) : ℝ) : ℂ) •
            (1 : Matrix (Fin 4) (Fin 4) ℂ) +
          ∑ i : Fin 1, (H₃ i)ᴴ * st₂.Z i * st₂.Γ i * (st₂.Z i)ᴴ * H₃ i)⁻¹ =
        Matrix.diagonal ![(5 / 271 : ℂ), (1 / 51 : ℂ), (1 / 51 : ℂ), (1 / 51 : ℂ)] := by
      refine Matrix.inv_eq_left_inv ?_
      rw [hA_t]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
    have hm_t0 : pliMatchedVec H₃ st₂.Z st₂.Γ st₂.P st₂.W st₂.rho 0 0 = ![(4 : ℂ), 0, 0, 0] := by
      ext m; rw [pliMatchedVec_apply]
      have hZ2 : st₂.Z 0 = st₁.Z 0 := rfl
      have hW2 : st₂.W 0 = 0 := rfl
      rw [hZ2, hZ_t, hΓ_t, hW2]
      fin_cases m <;> simp [H₃, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]; norm_num
    have hm_t1 : pliMatchedVec H₃ st₂.Z st₂.Γ st₂.P st₂.W st₂.rho 0 1 = 0 := by
      ext m; rw [pliMatchedVec_apply]
      have hZ2 : st₂.Z 0 = st₁.Z 0 := rfl
      have hW2 : st₂.W 0 = 0 := rfl
      rw [hZ2, hZ_t, hΓ_t, hW2]
      fin_cases m <;> simp [H₃, Matrix.mul_apply, Fin.sum_univ_two]
    have hw_t0 : pliOptimalStreamBeamformer
        (∑ i : Fin 1, (H₃ i)ᴴ * st₂.Z i * st₂.Γ i * (st₂.Z i)ᴴ * H₃ i)
        (pliMatchedVec H₃ st₂.Z st₂.Γ st₂.P st₂.W st₂.rho 0 0) st₂.rho 1 =
        ![(20 / 271 : ℂ), 0, 0, 0] := by
      have hρ2 : st₂.rho = 1 / 100 := rfl
      rw [pliOptimalStreamBeamformer_def, hm_t0, hρ2, hB_t_inv]
      ext m; fin_cases m <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]; norm_num
    have hw_t1 : pliOptimalStreamBeamformer
        (∑ i : Fin 1, (H₃ i)ᴴ * st₂.Z i * st₂.Γ i * (st₂.Z i)ᴴ * H₃ i)
        (pliMatchedVec H₃ st₂.Z st₂.Γ st₂.P st₂.W st₂.rho 0 1) st₂.rho 1 = 0 := by
      rw [pliOptimalStreamBeamformer_def, hm_t1, Matrix.mulVec_zero]
    let st₃ := pliBeamformerStep H₃ μ (1 / 2) (1 / 2) (1 / 16) 1 st₂
    have hsel_t : st₃.sel = 0 := by
      funext k j
      obtain rfl : k = 0 := Subsingleton.elim k 0
      dsimp only [st₃]
      rw [pliBeamformerStep_sel]
      dsimp only
      rw [pliOptimalStreamSelection_def]
      have hlog_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
      have hhalfμ : (1 / 2 : ℝ) * μ < 3 / 4 := by
        dsimp only [μ]
        rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
        linarith
      by_cases hj : j = 0
      · subst hj
        let wt0 := pliOptimalStreamBeamformer
            (∑ i : Fin 1, (H₃ i)ᴴ * st₂.Z i * st₂.Γ i * (st₂.Z i)ᴴ * H₃ i)
            (pliMatchedVec H₃ st₂.Z st₂.Γ st₂.P st₂.W st₂.rho 0 0) st₂.rho 1
        let qt0 : ℝ := (star wt0 ⬝ᵥ
            (pliPenaltyGram
                (∑ i : Fin 1, (H₃ i)ᴴ * st₂.Z i * st₂.Γ i * (st₂.Z i)ᴴ * H₃ i) st₂.rho *ᵥ
              wt0)).re -
          2 * (star wt0 ⬝ᵥ pliMatchedVec H₃ st₂.Z st₂.Γ st₂.P st₂.W st₂.rho 0 0).re
        have hq_val : -(1 / 2 : ℝ) < qt0 := by
          dsimp only [qt0, wt0]
          have hρ2 : st₂.rho = 1 / 100 := rfl
          rw [hw_t0, hm_t0, pliPenaltyGram_def, hρ2, hA_t]
          simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four, map_div₀, map_ofNat]
          norm_num
        have hpos : 0 < (1 / 2 : ℝ) * μ * qt0 +
            (1 - 1 / 2) * (1 / 2 + 2 * ((4 : ℕ) : ℝ) * (1 / 16)) := by
          have hμ : 0 < μ := inv_pos.mpr hlog2_pos
          push_cast
          have hq0 : -(1 / 2 : ℝ) * μ * (1 / 2) < (1 / 2 : ℝ) * μ * qt0 := by nlinarith
          nlinarith
        exact ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt_of_gt hpos)
      · have hj1 : j = 1 := Fin.ext (by have := j.isLt; have := Fin.ext_iff.not.mp hj; omega)
        subst hj1
        rw [hw_t1]
        simp only [star_zero, zero_dotProduct, Complex.zero_re, mul_zero, sub_zero, zero_add]
        exact ite_eq_right_iff.mpr fun hlt ↦ by norm_num at hlt
    have hle_t : activeStreamCount st₃.sel ≤ 2 := by
      rw [hsel_t, activeStreamCount_def]; simp
    have hW_t : (pliDynamicBasebandStep (pliDynamicAnalogStep 1 st₃ hle_t) hle_t).W = 0 := by
      funext k; ext r j
      have hW_step := pliDynamicBasebandStep_W (pliDynamicAnalogStep 1 st₃ hle_t) hle_t k
      rw [hW_step, pliDynamicBasebandMatrix_def, pliBasebandExtend_apply]
      split_ifs with h
      · have hact0 : activeStreamCount (pliDynamicAnalogStep 1 st₃ hle_t).sel = 0 := by
          rw [show (pliDynamicAnalogStep 1 st₃ hle_t).sel = 0 from hsel_t, activeStreamCount_def]
          simp
        omega
      · rfl
    have hstep1_eq : pliInnerStep H₃ 1 1 μ (1 / 2) (1 / 2) (1 / 16) 1 st_trap =
        pliDynamicBasebandStep (pliDynamicAnalogStep 1 st₃ hle_t) hle_t :=
      pliInnerStep_eq_dynamic H₃ 1 1 μ (1 / 2) (1 / 2) (1 / 16) 1 st_trap hle_t
    rw [hstep1_eq]
    exact ⟨hW_t, hsel_t⟩
  refine ⟨hfeas_ref, hobj_ref, fun nInner nOuter hnI hnO ↦ ?_⟩
  obtain ⟨mI, rfl⟩ : ∃ m, nInner = m + 1 := ⟨nInner - 1, by omega⟩
  obtain ⟨mO, rfl⟩ : ∃ m, nOuter = m + 1 := ⟨nOuter - 1, by omega⟩
  rw [runPli_succ]
  obtain ⟨hW_1, hsel_1⟩ := hstep1
  have hloop :
      let stL := pliInnerLoop H₃ 1 1 μ (1 / 2) (1 / 2) (1 / 16) 1 (mI + 1) st_trap
      stL.W = 0 ∧ stL.sel = 0 ∧
        (1 ≤ mI → stL.Wbar = 0) := by
    rw [pliInnerLoop_succ]
    obtain ⟨hWL, hselL, hwbarL, _⟩ := zero_trap_pliInnerLoop H₃
      (by norm_num : (1 / 2 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 16) mI
      (pliInnerStep H₃ 1 1 μ (1 / 2) (1 / 2) (1 / 16) 1 st_trap) hW_1 hsel_1
    exact ⟨hWL, hselL, hwbarL⟩
  obtain ⟨hWL, hselL, hwbarL⟩ := hloop
  obtain ⟨hWO, hselO, hwbarO⟩ := zero_trap_runPli H₃
    (by norm_num : (1 / 2 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 16) (by omega : 1 ≤ mI + 1) mO
    (pliOuterStep (1 / 2)
      (pliInnerLoop H₃ 1 1 μ (1 / 2) (1 / 2) (1 / 16) 1 (mI + 1) st_trap))
    hWL hselL
  refine ⟨fun k ↦ by rw [hselO]; simp [binaryDiagMatrix_def], hWO, hselO, fun hge ↦ ?_, ?_⟩
  · apply hwbarO
    rcases hge with hgeI | hgeO
    · exact Or.inl (hwbarL (by omega))
    · exact Or.inr (by omega)
  · rw [hybridObjective_def, hardwarePower_def, hselO]
    simp [achievableRate_def, activeStreamCount_def, binaryDiagMatrix_def, userGram_def]

/-- **Finite-`D` factorization gap, Eq. `(42)` root failure, and `runPli` suboptimal zero trap
(`L548–574`)**: on `K = 1, M_r = 2, M_t = 4 ≥ M_t^{RF} = 2, D = 1`:
1. At `T_s = activeStreamCount sel = 1`, no `D = 1` discrete double-phase matrix `P ∈ Φ_3(1)^{4×1}`
   and baseband `W_0 ∈ ℂ^{1×2}` can close `‖Wbar_0 T_0 - P W_0‖_F^2 < 1/8` (`‖·‖_F → 0` fails).
2. At small `ϱ = 1/100`, `P_{PLI}(ξ) < 1 = P_{max}` for every `ξ > 0` (Eq. `(42)` has no root).
3. From a nonzero `(P2)`-feasible initialization while a `D = 1` feasible hybrid point achieves
   `hybridObjective > 1/2`, `runPli` drives `(W, sel)` and `Wbar * T` to `0` (`hybridObjective = 0`)
   for all `nInner ≥ 1, nOuter ≥ 1`, and drives `Wbar = 0` as well whenever
   `2 ≤ nInner ∨ 2 ≤ nOuter`. -/
theorem erratum_finite_D_factorization_gap_and_alg3_bisection :
    let sel₁ : Fin 1 → Fin 2 → Fin 2 := fun _ j ↦ if j = 0 then 1 else 0
    let Wbar₁ : Fin 1 → Matrix (Fin 4) (Fin 2) ℂ :=
      fun _ ↦ Matrix.of ![![1, 0], ![(1 / 2 : ℂ), 0], ![0, 0], ![0, 0]]
    let H₂ : Fin 1 → Matrix (Fin 2) (Fin 4) ℂ := fun _ ↦ Matrix.of ![![1, 0, 0, 0], ![0, 0, 0, 0]]
    let Wbar₂ : Fin 1 → Matrix (Fin 4) (Fin 2) ℂ :=
      fun _ ↦ Matrix.of ![![1, 0], ![0, 0], ![0, 0], ![0, 0]]
    let P₂ : Matrix (Fin 4) (Fin 2) ℂ := Matrix.of ![![2, 0], ![0, 2], ![0, 0], ![0, 0]]
    let W₂ : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ Matrix.of ![![(1 / 4 : ℂ), 0], ![0, 0]]
    let st_bis_ex : PliState 1 2 4 2 := ⟨Wbar₂, fun _ ↦ 1, fun _ ↦ 1, sel₁, P₂, W₂, 1 / 100⟩
    let H₃ : Fin 1 → Matrix (Fin 2) (Fin 4) ℂ := fun _ ↦ Matrix.of ![![2, 0, 0, 0], ![0, 0, 0, 0]]
    let st_trap : PliState 1 2 4 2 := ⟨Wbar₂, fun _ ↦ 1, fun _ ↦ 0, sel₁, P₂, 0, 1 / 100⟩
    let P_ref : Matrix (Fin 4) (Fin (activeStreamCount sel₁)) ℂ :=
      Matrix.of fun m _ ↦ if m = 0 then 2 else 0
    let W_ref : Fin 1 → Matrix (Fin (activeStreamCount sel₁)) (Fin 2) ℂ :=
      fun _ ↦ Matrix.of fun _ j ↦ if j = 0 then (1 / 2 : ℂ) else 0
    let μ : ℝ := (Real.log 2)⁻¹
    (DigitalBeamformerFeasible 2 2 sel₁ Wbar₁ ∧
      ∀ (P : Matrix (Fin 4) (Fin 1) ℂ) (W : Fin 1 → Matrix (Fin 1) (Fin 2) ℂ),
        IsDiscreteDoublePhase 1 P →
        (1 / 8 : ℝ) ≤ ∑ k : Fin 1, ‖Wbar₁ k * binaryDiagMatrix (sel₁ k) - P * W k‖ ^ 2) ∧
    (DigitalBeamformerFeasible 2 1 st_bis_ex.sel st_bis_ex.Wbar ∧
      IsDiscreteDoublePhase 1 st_bis_ex.P ∧
      (∀ k : Fin 1, st_bis_ex.W k * binaryDiagMatrix (st_bis_ex.sel k) = st_bis_ex.W k) ∧
      ∀ ξ : ℝ, 0 < ξ →
        totalTransmitPower (fun k ↦
          (pliBeamformerStep H₂ 1 (1 / 2) (1 / 2) (1 / 16) ξ st_bis_ex).Wbar k *
            binaryDiagMatrix
              ((pliBeamformerStep H₂ 1 (1 / 2) (1 / 2) (1 / 16) ξ st_bis_ex).sel k)) < 1) ∧
    (HybridFeasible 2 1 true 1 sel₁ P_ref W_ref ∧
      (1 / 2 : ℝ) < hybridObjective H₃
        (fun k ↦ P_ref * W_ref k * binaryDiagMatrix (sel₁ k)) 1 (1 / 2) (1 / 2) (1 / 16)
        (activeStreamCount sel₁) ∧
      ∀ nInner nOuter : ℕ, 1 ≤ nInner → 1 ≤ nOuter →
        let st_out := runPli H₃ 1 1 μ (1 / 2) (1 / 2) (1 / 16) 1 (1 / 2) nInner nOuter st_trap
        (∀ k : Fin 1, st_out.Wbar k * binaryDiagMatrix (st_out.sel k) = 0) ∧
          st_out.W = 0 ∧ st_out.sel = 0 ∧
          (2 ≤ nInner ∨ 2 ≤ nOuter → st_out.Wbar = 0) ∧
          hybridObjective H₃ (fun k ↦ st_out.Wbar k * binaryDiagMatrix (st_out.sel k))
            1 (1 / 2) (1 / 2) (1 / 16) (activeStreamCount st_out.sel) = 0) := by
  dsimp only
  exact ⟨erratum_finite_D_gap_aux, erratum_alg3_bisection_aux, erratum_alg3_trap_aux⟩

end Papers.arxiv_2312_15757
