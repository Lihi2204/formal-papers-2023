module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doseon Kim, Sungyoon Cho, Wonjae Shin,
   Jeonghun Park, Dong Ku Kim, "Distributed Precoding for Satellite-Terrestrial Integrated
   Networks Without Sharing CSIT: A Rate-Splitting Approach", arXiv:2309.06325 (v4),
   https://arxiv.org/abs/2309.06325. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_06325.BlockDiagonal
public import Papers.arxiv_2309_06325.ProblemP3

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Positivity
import Papers.arxiv_2309_06325.SignalAndRates

/-!
# Concrete `P₃` KKT Conditions, Stage Decoupling & Blockwise Inversion (`arXiv:2309.06325v4`)

Concrete KKT nonlinear eigenvalue operators, Stage-1/Stage-2 Fréchet derivative decoupling,
unit-sphere KKT ↔ fixed-point eigenvector equivalences, and Section IV-C block-diagonal matrix
inversion of `B(f̄)` and `D(v̄)` for Problem `P₃` (Section IV-B Lemma 1 and Section IV-C lines
1024–1031) of `arXiv:2309.06325v4` under standard Lean axioms.

## Main declarations

- **Concrete KKT eigenvalues & matrices**: `stinP3EigSat`, `stinP3MatA`, `stinP3MatB`,
  `stinP3EigBs`, `stinP3MatC`, `stinP3MatD` (with `_def` unfoldings)
- **Spectral & definiteness properties**: `stinP3EigSat_eq_rpow`, `stinP3EigSat_pos`,
  `stinP3EigBs_eq_rpow`, `stinP3EigBs_pos`, `isHermitian_stinP3MatA`, `posDef_stinP3MatB`,
  `isHermitian_stinP3MatC`, `posSemidef_stinP3MatC`, `posDef_stinP3MatD`
- **Blockwise inversion**: `stinP3MatBBlock`, `stinP3MatB_eq_streamBlockDiag`,
  `posDef_stinP3MatBBlock`, `inv_stinP3MatB_eq_streamBlockDiag`, `stinP3MatDBlock`,
  `stinP3MatD_eq_streamBlockDiag`, `posDef_stinP3MatDBlock`, `inv_stinP3MatD_eq_streamBlockDiag`
- **Stage decoupling, radial derivative & KKT equivalences**:
  `hasFDerivAt_stinProblemP3Obj_sat`, `hasFDerivAt_stinProblemP3Obj_bs`,
  `fderiv_stinSatObjP3_radial`, `fderiv_stinSatObjP3_ne_zero`,
  `fderiv_stinProblemP3Obj_sat_ne_zero`, `stinP3Sat_sphereKKT_iff_invMulVec`,
  `stinP3Bs_eq_zero_iff_invMulVec`
- **Lemma 1 source discrepancy disproofs**: `stinP3MatAOmittedKI`, `stinP3MatBOmittedLeakage`,
  `posDef_stinP3MatBOmittedLeakage`, `stinP3Sat_omitted_leakage_iff_collinear`,
  `counterexample_lemma1_L_deriv_and_epsHat`, `counterexample_lemma1_omitted_KI_and_leakage`

## Source correspondence

In `main.tex` (`arXiv:2309.06325v4`):
- Section IV-B, Lemma 1 (lines 920–968): Eqs. (45)–(52), derivative decoupling
  (line 972), and Appendix A (lines 1284–1335, Eqs. (53)–(63)).
- Section IV-C (commented complexity remark, lines 1024–1031): block-diagonal structure and
  submatrix inversion of `B(f̄)` and `D(v̄)`.

## Formalization Notes

See `LogSumExp.lean` and `NonlinearEigenvalueKKT.lean` for the unified softmax denominator and
`2 ^ f` eigenvalue counterexamples. Here, `fderiv_stinSatObjP3_ne_zero` refutes unconstrained
`∂f_1 / ∂f̄ = 0` (`K_t > 0`, Appendix A Eqs. (53), (57), lines 1288, 1307–1309),
`counterexample_lemma1_L_deriv_and_epsHat` refutes `L(f̄)`-divided private-SU terms,
`+ L(f̄) / (∇L · f̄)`, and missing `2^{ε̂}` in Eqs. (46)–(48) and Appendix A Eqs. (56)–(57), and
`stinP3Sat_omitted_leakage_iff_collinear` / `counterexample_lemma1_omitted_KI_and_leakage` refute
the omission of `+ K_t I` in `A(f̄)` (Eq. (47)) and the leakage sum in `B(f̄)` (Eq. (48)) even at
an exact sphere-KKT stationary point.
-/

public section

namespace Papers.arxiv_2309_06325

open Filter Finset Matrix
open scoped ComplexOrder Topology

/-! ### 1. Concrete `P₃` Generalized Nonlinear Eigenvalues and Matrices -/

/-- Concrete Stage-1 generalized nonlinear eigenvalue `λ^{sat}(f̄)` for Problem `P₃`
(Eq. (46), line 928). -/
noncomputable def stinP3EigSat {M : Type*} [Fintype M] [DecidableEq M] {K_s K_t : ℕ}
    (K_t_int : Finset (Fin K_t)) (P_s P_t σ_sq μ ε_hat : ℝ) (ε ω : Fin K_t → ℝ)
    (g_hat : Fin K_s → M → ℂ) (Ψ_sat : Fin K_s → Matrix M M ℂ)
    (z_hat : Fin K_t → M → ℂ) (Φ_sat : Fin K_t → Matrix M M ℂ)
    (f_bar : Fin (K_s + 1) × M → ℂ) : ℝ :=
  stinSatEig (commonDecoderFinset (K_s := K_s) K_t_int)
    (stinP3CommonNum P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω)
    (stinP3CommonDen P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω) μ ε_hat Finset.univ
    (stinP3PrivNum P_s σ_sq g_hat Ψ_sat) (stinP3PrivDen P_s σ_sq g_hat Ψ_sat) Finset.univ
    (stinP3LeakMat K_s P_s P_t z_hat Φ_sat ε) f_bar

/-- Definitional unfolding of `stinP3EigSat`. -/
theorem stinP3EigSat_def {M : Type*} [Fintype M] [DecidableEq M] {K_s K_t : ℕ}
    (K_t_int : Finset (Fin K_t)) (P_s P_t σ_sq μ ε_hat : ℝ) (ε ω : Fin K_t → ℝ)
    (g_hat : Fin K_s → M → ℂ) (Ψ_sat : Fin K_s → Matrix M M ℂ)
    (z_hat : Fin K_t → M → ℂ) (Φ_sat : Fin K_t → Matrix M M ℂ)
    (f_bar : Fin (K_s + 1) × M → ℂ) :
    stinP3EigSat K_t_int P_s P_t σ_sq μ ε_hat ε ω g_hat Ψ_sat z_hat Φ_sat f_bar =
      stinSatEig (commonDecoderFinset (K_s := K_s) K_t_int)
        (stinP3CommonNum P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω)
        (stinP3CommonDen P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω) μ ε_hat Finset.univ
        (stinP3PrivNum P_s σ_sq g_hat Ψ_sat) (stinP3PrivDen P_s σ_sq g_hat Ψ_sat) Finset.univ
        (stinP3LeakMat K_s P_s P_t z_hat Φ_sat ε) f_bar := by rfl

/-- Concrete Stage-1 left-hand matrix `A(f̄)` for Problem `P₃`
(Eq. (47), lines 937–939). -/
noncomputable def stinP3MatA {M : Type*} [Fintype M] [DecidableEq M] {K_s K_t : ℕ}
    (K_t_int : Finset (Fin K_t)) (P_s P_t σ_sq μ ε_hat : ℝ) (ω : Fin K_t → ℝ)
    (g_hat : Fin K_s → M → ℂ) (Ψ_sat : Fin K_s → Matrix M M ℂ)
    (z_hat : Fin K_t → M → ℂ) (Φ_sat : Fin K_t → Matrix M M ℂ)
    (f_bar : Fin (K_s + 1) × M → ℂ) :
    Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ :=
  stinSatMatA (commonDecoderFinset (K_s := K_s) K_t_int)
    (stinP3CommonNum P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω)
    (stinP3CommonDen P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω) μ ε_hat Finset.univ
    (stinP3PrivNum P_s σ_sq g_hat Ψ_sat) K_t f_bar

/-- Definitional unfolding of `stinP3MatA`. -/
theorem stinP3MatA_def {M : Type*} [Fintype M] [DecidableEq M] {K_s K_t : ℕ}
    (K_t_int : Finset (Fin K_t)) (P_s P_t σ_sq μ ε_hat : ℝ) (ω : Fin K_t → ℝ)
    (g_hat : Fin K_s → M → ℂ) (Ψ_sat : Fin K_s → Matrix M M ℂ)
    (z_hat : Fin K_t → M → ℂ) (Φ_sat : Fin K_t → Matrix M M ℂ)
    (f_bar : Fin (K_s + 1) × M → ℂ) :
    stinP3MatA K_t_int P_s P_t σ_sq μ ε_hat ω g_hat Ψ_sat z_hat Φ_sat f_bar =
      stinSatMatA (commonDecoderFinset (K_s := K_s) K_t_int)
        (stinP3CommonNum P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω)
        (stinP3CommonDen P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω) μ ε_hat Finset.univ
        (stinP3PrivNum P_s σ_sq g_hat Ψ_sat) K_t f_bar := by rfl

/-- Concrete Stage-1 right-hand matrix `B(f̄)` for Problem `P₃`
(Eq. (48), lines 940–942). -/
noncomputable def stinP3MatB {M : Type*} [Fintype M] [DecidableEq M] {K_s K_t : ℕ}
    (K_t_int : Finset (Fin K_t)) (P_s P_t σ_sq μ : ℝ) (ε ω : Fin K_t → ℝ)
    (g_hat : Fin K_s → M → ℂ) (Ψ_sat : Fin K_s → Matrix M M ℂ)
    (z_hat : Fin K_t → M → ℂ) (Φ_sat : Fin K_t → Matrix M M ℂ)
    (f_bar : Fin (K_s + 1) × M → ℂ) :
    Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ :=
  stinSatMatB (commonDecoderFinset (K_s := K_s) K_t_int)
    (stinP3CommonNum P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω)
    (stinP3CommonDen P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω) μ Finset.univ
    (stinP3PrivDen P_s σ_sq g_hat Ψ_sat) Finset.univ
    (stinP3LeakMat K_s P_s P_t z_hat Φ_sat ε) f_bar

/-- Definitional unfolding of `stinP3MatB`. -/
theorem stinP3MatB_def {M : Type*} [Fintype M] [DecidableEq M] {K_s K_t : ℕ}
    (K_t_int : Finset (Fin K_t)) (P_s P_t σ_sq μ : ℝ) (ε ω : Fin K_t → ℝ)
    (g_hat : Fin K_s → M → ℂ) (Ψ_sat : Fin K_s → Matrix M M ℂ)
    (z_hat : Fin K_t → M → ℂ) (Φ_sat : Fin K_t → Matrix M M ℂ)
    (f_bar : Fin (K_s + 1) × M → ℂ) :
    stinP3MatB K_t_int P_s P_t σ_sq μ ε ω g_hat Ψ_sat z_hat Φ_sat f_bar =
      stinSatMatB (commonDecoderFinset (K_s := K_s) K_t_int)
        (stinP3CommonNum P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω)
        (stinP3CommonDen P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω) μ Finset.univ
        (stinP3PrivDen P_s σ_sq g_hat Ψ_sat) Finset.univ
        (stinP3LeakMat K_s P_s P_t z_hat Φ_sat ε) f_bar := by rfl

/-- Concrete Stage-2 generalized nonlinear eigenvalue `λ^{bs}(v̄)` for Problem `P₃`
(Eq. (50), lines 956–958). -/
noncomputable def stinP3EigBs {N : Type*} [Fintype N] [DecidableEq N] {K_t : ℕ}
    (P_t σ_sq : ℝ) (h_hat : Fin K_t → N → ℂ) (Φ_bs : Fin K_t → Matrix N N ℂ)
    (v_bar : Fin K_t × N → ℂ) : ℝ :=
  sumLogRayleighEig Finset.univ (stinP3BsNum h_hat) (stinP3BsDen P_t σ_sq h_hat Φ_bs) v_bar

/-- Definitional unfolding of `stinP3EigBs`. -/
theorem stinP3EigBs_def {N : Type*} [Fintype N] [DecidableEq N] {K_t : ℕ}
    (P_t σ_sq : ℝ) (h_hat : Fin K_t → N → ℂ) (Φ_bs : Fin K_t → Matrix N N ℂ)
    (v_bar : Fin K_t × N → ℂ) :
    stinP3EigBs P_t σ_sq h_hat Φ_bs v_bar =
      sumLogRayleighEig Finset.univ (stinP3BsNum h_hat)
        (stinP3BsDen P_t σ_sq h_hat Φ_bs) v_bar := by rfl

/-- Concrete Stage-2 left-hand matrix `C(v̄)` for Problem `P₃` (Eq. (51), line 962). -/
noncomputable def stinP3MatC {N : Type*} [Fintype N] {K_t : ℕ}
    (h_hat : Fin K_t → N → ℂ) (v_bar : Fin K_t × N → ℂ) :
    Matrix (Fin K_t × N) (Fin K_t × N) ℂ :=
  sumLogRayleighMatC Finset.univ (stinP3BsNum h_hat) v_bar

/-- Definitional unfolding of `stinP3MatC`. -/
theorem stinP3MatC_def {N : Type*} [Fintype N] {K_t : ℕ}
    (h_hat : Fin K_t → N → ℂ) (v_bar : Fin K_t × N → ℂ) :
    stinP3MatC h_hat v_bar = sumLogRayleighMatC Finset.univ (stinP3BsNum h_hat) v_bar := by rfl

/-- Concrete Stage-2 right-hand matrix `D(v̄)` for Problem `P₃`
(Eq. (52), line 963). -/
noncomputable def stinP3MatD {N : Type*} [Fintype N] [DecidableEq N] {K_t : ℕ}
    (P_t σ_sq : ℝ) (h_hat : Fin K_t → N → ℂ) (Φ_bs : Fin K_t → Matrix N N ℂ)
    (v_bar : Fin K_t × N → ℂ) : Matrix (Fin K_t × N) (Fin K_t × N) ℂ :=
  sumLogRayleighMatD Finset.univ (stinP3BsDen P_t σ_sq h_hat Φ_bs) v_bar

/-- Definitional unfolding of `stinP3MatD`. -/
theorem stinP3MatD_def {N : Type*} [Fintype N] [DecidableEq N] {K_t : ℕ}
    (P_t σ_sq : ℝ) (h_hat : Fin K_t → N → ℂ) (Φ_bs : Fin K_t → Matrix N N ℂ)
    (v_bar : Fin K_t × N → ℂ) :
    stinP3MatD P_t σ_sq h_hat Φ_bs v_bar =
      sumLogRayleighMatD Finset.univ (stinP3BsDen P_t σ_sq h_hat Φ_bs) v_bar := by rfl

/-! ### 2. Eigenvalue Exponential Identities, Hermiticity & Positive Definiteness -/

/-- Exact `2 ^ f₁(f̄)` identity for `stinP3EigSat`. -/
theorem stinP3EigSat_eq_rpow {M : Type*} [Fintype M] [DecidableEq M] {K_s K_t : ℕ}
    (K_t_int : Finset (Fin K_t)) (hDec : (commonDecoderFinset (K_s := K_s) K_t_int).Nonempty)
    {P_s P_t σ_sq : ℝ} (hPs : 0 < P_s) (hPt : 0 < P_t) (hσ : 0 < σ_sq)
    (μ ε_hat : ℝ) {ε : Fin K_t → ℝ} (hε : ∀ j, 0 < ε j) (ω : Fin K_t → ℝ)
    (g_hat : Fin K_s → M → ℂ) {Ψ_sat : Fin K_s → Matrix M M ℂ}
    (hΨ : ∀ u, (Ψ_sat u).PosSemidef) (z_hat : Fin K_t → M → ℂ)
    {Φ_sat : Fin K_t → Matrix M M ℂ} (hΦ : ∀ j, (Φ_sat j).PosSemidef)
    {f_bar : Fin (K_s + 1) × M → ℂ} (hf : f_bar ≠ 0) :
    stinP3EigSat K_t_int P_s P_t σ_sq μ ε_hat ε ω g_hat Ψ_sat z_hat Φ_sat f_bar =
      (2 : ℝ) ^ stinSatObjP3 K_t_int P_s P_t σ_sq μ ε_hat ε ω g_hat Ψ_sat z_hat Φ_sat f_bar := by
  rw [stinP3EigSat_def, stinSatObjP3_def]
  exact stinSatEig_eq_rpow_objective hDec _ _ μ ε_hat _ _ _ _ _
    (fun u _ ↦ hermitianQuadForm_pos_of_posDef (posDef_stinP3PrivNum hPs hσ g_hat hΨ u) hf)
    (fun u _ ↦ hermitianQuadForm_pos_of_posDef (posDef_stinP3PrivDen hPs hσ g_hat hΨ u) hf)
    (fun j _ ↦ hermitianQuadForm_pos_of_posDef
      (posDef_stinP3LeakMat K_s hPs.le hPt.le z_hat hΦ hε j) hf)

/-- Strict positivity of `stinP3EigSat` whenever `f_bar ≠ 0`. -/
theorem stinP3EigSat_pos {M : Type*} [Fintype M] [DecidableEq M] {K_s K_t : ℕ}
    (K_t_int : Finset (Fin K_t)) (hDec : (commonDecoderFinset (K_s := K_s) K_t_int).Nonempty)
    {P_s P_t σ_sq : ℝ} (hPs : 0 < P_s) (hPt : 0 < P_t) (hσ : 0 < σ_sq)
    (μ ε_hat : ℝ) {ε : Fin K_t → ℝ} (hε : ∀ j, 0 < ε j) (ω : Fin K_t → ℝ)
    (g_hat : Fin K_s → M → ℂ) {Ψ_sat : Fin K_s → Matrix M M ℂ}
    (hΨ : ∀ u, (Ψ_sat u).PosSemidef) (z_hat : Fin K_t → M → ℂ)
    {Φ_sat : Fin K_t → Matrix M M ℂ} (hΦ : ∀ j, (Φ_sat j).PosSemidef)
    {f_bar : Fin (K_s + 1) × M → ℂ} (hf : f_bar ≠ 0) :
    0 < stinP3EigSat K_t_int P_s P_t σ_sq μ ε_hat ε ω g_hat Ψ_sat z_hat Φ_sat f_bar := by
  rw [stinP3EigSat_eq_rpow K_t_int hDec hPs hPt hσ μ ε_hat hε ω g_hat hΨ z_hat hΦ hf]
  positivity

/-- Exact `2 ^ f₂(v̄)` identity for `stinP3EigBs`. -/
theorem stinP3EigBs_eq_rpow {N : Type*} [Fintype N] [DecidableEq N] {K_t : ℕ}
    {P_t σ_sq : ℝ} (hPt : 0 < P_t) (hσ : 0 < σ_sq) (h_hat : Fin K_t → N → ℂ)
    {Φ_bs : Fin K_t → Matrix N N ℂ} (hΦ : ∀ k, (Φ_bs k).PosSemidef)
    {v_bar : Fin K_t × N → ℂ} (hv : v_bar ≠ 0)
    (hvS : ∀ k, 0 < hermitianQuadForm (stinP3BsNum h_hat k) v_bar) :
    stinP3EigBs P_t σ_sq h_hat Φ_bs v_bar = (2 : ℝ) ^ stinBsObjP3 P_t σ_sq h_hat Φ_bs v_bar := by
  rw [stinP3EigBs_def, stinBsObjP3_def]
  exact sumLogRayleighEig_eq_rpow Finset.univ _ _ (fun k _ ↦ hvS k)
    (fun k _ ↦ hermitianQuadForm_pos_of_posDef (posDef_stinP3BsDen hPt hσ h_hat hΦ k) hv)

/-- Strict positivity of `stinP3EigBs`. -/
theorem stinP3EigBs_pos {N : Type*} [Fintype N] [DecidableEq N] {K_t : ℕ}
    {P_t σ_sq : ℝ} (hPt : 0 < P_t) (hσ : 0 < σ_sq) (h_hat : Fin K_t → N → ℂ)
    {Φ_bs : Fin K_t → Matrix N N ℂ} (hΦ : ∀ k, (Φ_bs k).PosSemidef)
    {v_bar : Fin K_t × N → ℂ} (hv : v_bar ≠ 0)
    (hvS : ∀ k, 0 < hermitianQuadForm (stinP3BsNum h_hat k) v_bar) :
    0 < stinP3EigBs P_t σ_sq h_hat Φ_bs v_bar := by
  rw [stinP3EigBs_eq_rpow hPt hσ h_hat hΦ hv hvS]
  positivity

/-- `stinP3MatA` is Hermitian whenever `Ψ_sat` and `Φ_sat` are Hermitian. -/
theorem isHermitian_stinP3MatA {M : Type*} [Fintype M] [DecidableEq M] {K_s K_t : ℕ}
    (K_t_int : Finset (Fin K_t)) (P_s P_t σ_sq μ ε_hat : ℝ) (ω : Fin K_t → ℝ)
    (g_hat : Fin K_s → M → ℂ) {Ψ_sat : Fin K_s → Matrix M M ℂ}
    (hΨ : ∀ u, (Ψ_sat u).IsHermitian) (z_hat : Fin K_t → M → ℂ)
    {Φ_sat : Fin K_t → Matrix M M ℂ} (hΦ : ∀ k, (Φ_sat k).IsHermitian)
    (f_bar : Fin (K_s + 1) × M → ℂ) :
    (stinP3MatA K_t_int P_s P_t σ_sq μ ε_hat ω g_hat Ψ_sat z_hat Φ_sat f_bar).IsHermitian :=
  isHermitian_stinSatMatA _ _ _ _ _ _ _ K_t
    (fun x _ ↦ isHermitian_stinP3CommonNum P_s P_t σ_sq g_hat hΨ z_hat hΦ ω x)
    (fun u _ ↦ by
      rw [stinP3PrivNum_def]
      exact (isHermitian_matSpSat (g_hat u) u).add
        (isHermitian_matUpSat P_s σ_sq (g_hat u) (hΨ u) u))
    f_bar

/-- `stinP3MatB` is strictly positive definite when `0 < K_s`, `0 < P_s, P_t, σ_sq`,
`0 < ε j`, `0 < ω k`, and `f_bar ≠ 0`. -/
theorem posDef_stinP3MatB {M : Type*} [Fintype M] [DecidableEq M] {K_s K_t : ℕ}
    (hKs : 0 < K_s) (K_t_int : Finset (Fin K_t))
    {P_s P_t σ_sq : ℝ} (hPs : 0 < P_s) (hPt : 0 < P_t) (hσ : 0 < σ_sq)
    (μ : ℝ) {ε : Fin K_t → ℝ} (hε : ∀ j, 0 < ε j) {ω : Fin K_t → ℝ} (hω : ∀ k, 0 < ω k)
    (g_hat : Fin K_s → M → ℂ) {Ψ_sat : Fin K_s → Matrix M M ℂ}
    (hΨ : ∀ u, (Ψ_sat u).PosSemidef) (z_hat : Fin K_t → M → ℂ)
    {Φ_sat : Fin K_t → Matrix M M ℂ} (hΦ : ∀ j, (Φ_sat j).PosSemidef)
    {f_bar : Fin (K_s + 1) × M → ℂ} (hf : f_bar ≠ 0) :
    (stinP3MatB K_t_int P_s P_t σ_sq μ ε ω g_hat Ψ_sat z_hat Φ_sat f_bar).PosDef := by
  let u₀ : Fin K_s := ⟨0, hKs⟩
  have hu₀ : Sum.inr u₀ ∈ commonDecoderFinset (K_s := K_s) K_t_int := by
    rw [commonDecoderFinset_def]
    exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨u₀, Finset.mem_univ _, rfl⟩)
  refine posDef_stinSatMatB (commonDecoderFinset (K_s := K_s) K_t_int) _ _ μ Finset.univ _
    Finset.univ _
    (fun x _ ↦ posSemidef_stinP3CommonDen hPs hPt hσ g_hat hΨ z_hat hΦ
      (fun k ↦ (hω k).le) x)
    (fun u _ ↦ (posDef_stinP3PrivDen hPs hσ g_hat hΨ u).posSemidef)
    (fun j _ ↦ (posDef_stinP3LeakMat K_s hPs.le hPt.le z_hat hΦ hε j).posSemidef)
    (Or.inl ⟨Sum.inr u₀, hu₀, posDef_stinP3CommonDen_inr hPs hσ g_hat hΨ z_hat Φ_sat ω u₀⟩)
    (fun x _ ↦ by
      rcases x with k | u
      · exact hermitianQuadForm_pos_of_posDef
          (posDef_stinP3CommonDen_inl hPs.le hPt.le g_hat Ψ_sat z_hat hΦ hω k) hf
      · exact hermitianQuadForm_pos_of_posDef
          (posDef_stinP3CommonDen_inr hPs hσ g_hat hΨ z_hat Φ_sat ω u) hf)
    (fun u _ ↦ hermitianQuadForm_pos_of_posDef (posDef_stinP3PrivDen hPs hσ g_hat hΨ u) hf)
    (fun j _ ↦ hermitianQuadForm_pos_of_posDef
      (posDef_stinP3LeakMat K_s hPs.le hPt.le z_hat hΦ hε j) hf)

/-- `stinP3MatC` is Hermitian. -/
theorem isHermitian_stinP3MatC {N : Type*} [Fintype N] {K_t : ℕ}
    (h_hat : Fin K_t → N → ℂ) (v_bar : Fin K_t × N → ℂ) :
    (stinP3MatC h_hat v_bar).IsHermitian :=
  isHermitian_sumLogRayleighMatC Finset.univ (stinP3BsNum h_hat)
    (fun k _ ↦ by rw [stinP3BsNum_def]; exact isHermitian_matSpBs (h_hat k) k) v_bar

/-- `stinP3MatC` is positive semidefinite. -/
theorem posSemidef_stinP3MatC {N : Type*} [Fintype N] {K_t : ℕ}
    (h_hat : Fin K_t → N → ℂ) (v_bar : Fin K_t × N → ℂ) :
    (stinP3MatC h_hat v_bar).PosSemidef :=
  posSemidef_sumLogRayleighMatC Finset.univ (stinP3BsNum h_hat)
    (fun k _ ↦ posSemidef_stinP3BsNum h_hat k) v_bar

/-- `stinP3MatD` is strictly positive definite when `0 < K_t`, `0 < P_t, σ_sq`, `Φ_bs` is PSD,
and `v_bar ≠ 0`. -/
theorem posDef_stinP3MatD {N : Type*} [Fintype N] [DecidableEq N] {K_t : ℕ}
    (hKt : 0 < K_t) {P_t σ_sq : ℝ} (hPt : 0 < P_t) (hσ : 0 < σ_sq)
    (h_hat : Fin K_t → N → ℂ) {Φ_bs : Fin K_t → Matrix N N ℂ}
    (hΦ : ∀ k, (Φ_bs k).PosSemidef) {v_bar : Fin K_t × N → ℂ} (hv : v_bar ≠ 0) :
    (stinP3MatD P_t σ_sq h_hat Φ_bs v_bar).PosDef :=
  posDef_sumLogRayleighMatD (Finset.univ_nonempty_iff.mpr ⟨⟨0, hKt⟩⟩) _
    (fun k _ ↦ posDef_stinP3BsDen hPt hσ h_hat hΦ k) hv

/-! ### 3. Block-Diagonal Representation & Blockwise Inversion of `B(f̄)` and `D(v̄)` -/

/-- Explicit `M × M` diagonal block function of `stinP3MatB` indexed by stream `s : Fin (K_s + 1)`
(Section IV-C, lines 1024–1031). -/
noncomputable def stinP3MatBBlock {M : Type*} [Fintype M] [DecidableEq M] {K_s K_t : ℕ}
    (K_t_int : Finset (Fin K_t)) (P_s P_t σ_sq μ : ℝ) (ε ω : Fin K_t → ℝ)
    (g_hat : Fin K_s → M → ℂ) (Ψ_sat : Fin K_s → Matrix M M ℂ)
    (z_hat : Fin K_t → M → ℂ) (Φ_sat : Fin K_t → Matrix M M ℂ)
    (f_bar : Fin (K_s + 1) × M → ℂ) (s : Fin (K_s + 1)) : Matrix M M ℂ :=
  let sAll := commonDecoderFinset (K_s := K_s) K_t_int
  let Y := stinP3CommonDen P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω
  let w := stinSatCommonWeight sAll (stinP3CommonNum P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω) Y μ
    f_bar
  let Q := stinP3PrivDen P_s σ_sq g_hat Ψ_sat
  let L := stinP3LeakMat K_s P_s P_t z_hat Φ_sat ε
  let den := stinSatEigDen Finset.univ Q Finset.univ L f_bar
  let yBlk : Fin K_t ⊕ Fin K_s → Fin (K_s + 1) → Matrix M M ℂ := Sum.elim
    (fun k ↦ Fin.cases (((P_s / P_t : ℝ) : ℂ) • Φ_sat k + (ω k : ℂ) • 1)
      (fun _ : Fin K_s ↦ ((P_s / P_t : ℝ) : ℂ) •
        (Matrix.vecMulVec (z_hat k) (star (z_hat k)) + Φ_sat k) + (ω k : ℂ) • 1))
    (fun u ↦ Fin.cases (Ψ_sat u + ((σ_sq / P_s : ℝ) : ℂ) • 1)
      (fun _ : Fin K_s ↦ Matrix.vecMulVec (g_hat u) (star (g_hat u)) + Ψ_sat u +
        ((σ_sq / P_s : ℝ) : ℂ) • 1))
  let qBlk : Fin K_s → Fin (K_s + 1) → Matrix M M ℂ := fun u ↦
    Fin.cases (((σ_sq / P_s : ℝ) : ℂ) • 1) (fun i : Fin K_s ↦
      if i = u then Ψ_sat u + ((σ_sq / P_s : ℝ) : ℂ) • 1
      else Matrix.vecMulVec (g_hat u) (star (g_hat u)) + Ψ_sat u + ((σ_sq / P_s : ℝ) : ℂ) • 1)
  let lBlk : Fin K_t → Fin (K_s + 1) → Matrix M M ℂ := fun j ↦
    Fin.cases ((ε j : ℂ) • 1) (fun _ : Fin K_s ↦
      ((P_s / P_t : ℝ) : ℂ) • (Matrix.vecMulVec (z_hat j) (star (z_hat j)) + Φ_sat j) +
        (ε j : ℂ) • 1)
  den • (∑ x ∈ sAll, (w x * (hermitianQuadForm (Y x) f_bar)⁻¹) • yBlk x s +
    ∑ u : Fin K_s, (hermitianQuadForm (Q u) f_bar)⁻¹ • qBlk u s +
    ∑ j : Fin K_t, (hermitianQuadForm (L j) f_bar)⁻¹ • lBlk j s)

/-- Definitional unfolding of `stinP3MatBBlock`. -/
theorem stinP3MatBBlock_def {M : Type*} [Fintype M] [DecidableEq M] {K_s K_t : ℕ}
    (K_t_int : Finset (Fin K_t)) (P_s P_t σ_sq μ : ℝ) (ε ω : Fin K_t → ℝ)
    (g_hat : Fin K_s → M → ℂ) (Ψ_sat : Fin K_s → Matrix M M ℂ)
    (z_hat : Fin K_t → M → ℂ) (Φ_sat : Fin K_t → Matrix M M ℂ)
    (f_bar : Fin (K_s + 1) × M → ℂ) (s : Fin (K_s + 1)) :
    stinP3MatBBlock K_t_int P_s P_t σ_sq μ ε ω g_hat Ψ_sat z_hat Φ_sat f_bar s =
      let sAll := commonDecoderFinset (K_s := K_s) K_t_int
      let Y := stinP3CommonDen P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω
      let w := stinSatCommonWeight sAll
        (stinP3CommonNum P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω) Y μ f_bar
      let Q := stinP3PrivDen P_s σ_sq g_hat Ψ_sat
      let L := stinP3LeakMat K_s P_s P_t z_hat Φ_sat ε
      let den := stinSatEigDen Finset.univ Q Finset.univ L f_bar
      let yBlk : Fin K_t ⊕ Fin K_s → Fin (K_s + 1) → Matrix M M ℂ := Sum.elim
        (fun k ↦ Fin.cases (((P_s / P_t : ℝ) : ℂ) • Φ_sat k + (ω k : ℂ) • 1)
          (fun _ : Fin K_s ↦ ((P_s / P_t : ℝ) : ℂ) •
            (Matrix.vecMulVec (z_hat k) (star (z_hat k)) + Φ_sat k) + (ω k : ℂ) • 1))
        (fun u ↦ Fin.cases (Ψ_sat u + ((σ_sq / P_s : ℝ) : ℂ) • 1)
          (fun _ : Fin K_s ↦ Matrix.vecMulVec (g_hat u) (star (g_hat u)) + Ψ_sat u +
            ((σ_sq / P_s : ℝ) : ℂ) • 1))
      let qBlk : Fin K_s → Fin (K_s + 1) → Matrix M M ℂ := fun u ↦
        Fin.cases (((σ_sq / P_s : ℝ) : ℂ) • 1) (fun i : Fin K_s ↦
          if i = u then Ψ_sat u + ((σ_sq / P_s : ℝ) : ℂ) • 1
          else Matrix.vecMulVec (g_hat u) (star (g_hat u)) + Ψ_sat u +
            ((σ_sq / P_s : ℝ) : ℂ) • 1)
      let lBlk : Fin K_t → Fin (K_s + 1) → Matrix M M ℂ := fun j ↦
        Fin.cases ((ε j : ℂ) • 1) (fun _ : Fin K_s ↦
          ((P_s / P_t : ℝ) : ℂ) • (Matrix.vecMulVec (z_hat j) (star (z_hat j)) + Φ_sat j) +
            (ε j : ℂ) • 1)
      den • (∑ x ∈ sAll, (w x * (hermitianQuadForm (Y x) f_bar)⁻¹) • yBlk x s +
        ∑ u : Fin K_s, (hermitianQuadForm (Q u) f_bar)⁻¹ • qBlk u s +
        ∑ j : Fin K_t, (hermitianQuadForm (L j) f_bar)⁻¹ • lBlk j s) := by rfl

private lemma streamBlockDiag_weighted_sum {κ o m : Type*} [DecidableEq o] (s : Finset κ)
    (c : κ → ℝ) (B : κ → o → Matrix m m ℂ) :
    (∑ x ∈ s, c x • streamBlockDiag (B x)) =
      streamBlockDiag (fun s₀ ↦ ∑ x ∈ s, c x • B x s₀) := by
  rw [streamBlockDiag_sum]
  exact Finset.sum_congr rfl fun x _ ↦ (streamBlockDiag_smul (c x) (B x)).symm

/-- Exact block-diagonal representation of Stage-1 matrix `B(f̄)` into `(K_s + 1)` blocks
of size `M × M` (Section IV-C, lines 1024–1031). -/
theorem stinP3MatB_eq_streamBlockDiag {M : Type*} [Fintype M] [DecidableEq M] {K_s K_t : ℕ}
    (K_t_int : Finset (Fin K_t)) (P_s P_t σ_sq μ : ℝ) (ε ω : Fin K_t → ℝ)
    (g_hat : Fin K_s → M → ℂ) (Ψ_sat : Fin K_s → Matrix M M ℂ)
    (z_hat : Fin K_t → M → ℂ) (Φ_sat : Fin K_t → Matrix M M ℂ)
    (f_bar : Fin (K_s + 1) × M → ℂ) :
    stinP3MatB K_t_int P_s P_t σ_sq μ ε ω g_hat Ψ_sat z_hat Φ_sat f_bar =
      streamBlockDiag (stinP3MatBBlock K_t_int P_s P_t σ_sq μ ε ω g_hat Ψ_sat z_hat Φ_sat
        f_bar) := by
  let yBlk : Fin K_t ⊕ Fin K_s → Fin (K_s + 1) → Matrix M M ℂ := Sum.elim
    (fun k ↦ Fin.cases (((P_s / P_t : ℝ) : ℂ) • Φ_sat k + (ω k : ℂ) • 1)
      (fun _ : Fin K_s ↦ ((P_s / P_t : ℝ) : ℂ) •
        (Matrix.vecMulVec (z_hat k) (star (z_hat k)) + Φ_sat k) + (ω k : ℂ) • 1))
    (fun u ↦ Fin.cases (Ψ_sat u + ((σ_sq / P_s : ℝ) : ℂ) • 1)
      (fun _ : Fin K_s ↦ Matrix.vecMulVec (g_hat u) (star (g_hat u)) + Ψ_sat u +
        ((σ_sq / P_s : ℝ) : ℂ) • 1))
  let qBlk : Fin K_s → Fin (K_s + 1) → Matrix M M ℂ := fun u ↦
    Fin.cases (((σ_sq / P_s : ℝ) : ℂ) • 1) (fun i : Fin K_s ↦
      if i = u then Ψ_sat u + ((σ_sq / P_s : ℝ) : ℂ) • 1
      else Matrix.vecMulVec (g_hat u) (star (g_hat u)) + Ψ_sat u + ((σ_sq / P_s : ℝ) : ℂ) • 1)
  let lBlk : Fin K_t → Fin (K_s + 1) → Matrix M M ℂ := fun j ↦
    Fin.cases ((ε j : ℂ) • 1) (fun _ : Fin K_s ↦
      ((P_s / P_t : ℝ) : ℂ) • (Matrix.vecMulVec (z_hat j) (star (z_hat j)) + Φ_sat j) +
        (ε j : ℂ) • 1)
  have hY_blk : ∀ x : Fin K_t ⊕ Fin K_s,
      stinP3CommonDen P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω x = streamBlockDiag (yBlk x) := by
    intro x
    rcases x with k | u
    · simp only [stinP3CommonDen_def, Sum.elim_inl, matCcBs_eq_streamBlockDiag,
        ← streamBlockDiag_one (o := Fin (K_s + 1)) (m := M), ← streamBlockDiag_smul,
        ← streamBlockDiag_add]
      congr 1
      funext s
      induction s using Fin.cases with
      | zero => simp [yBlk]
      | succ _ => simp [yBlk]
    · dsimp [yBlk]
      rw [stinP3CommonDen_def, Sum.elim_inr]
      exact matUcSat_eq_streamBlockDiag K_s P_s σ_sq (g_hat u) (Ψ_sat u)
  have hQ_blk : ∀ u : Fin K_s, stinP3PrivDen P_s σ_sq g_hat Ψ_sat u = streamBlockDiag (qBlk u) :=
    fun u ↦ by
      rw [stinP3PrivDen_def]
      exact matUpSat_eq_streamBlockDiag P_s σ_sq (g_hat u) (Ψ_sat u) u
  have hL_blk : ∀ j : Fin K_t,
      stinP3LeakMat K_s P_s P_t z_hat Φ_sat ε j = streamBlockDiag (lBlk j) := fun j ↦ by
    rw [stinP3LeakMat_def, matCpBs_eq_streamBlockDiag,
      ← streamBlockDiag_one (o := Fin (K_s + 1)) (m := M), ← streamBlockDiag_smul,
      ← streamBlockDiag_add]
    congr 1
    funext s
    induction s using Fin.cases with
    | zero => simp [lBlk]
    | succ _ => simp [lBlk]
  have hSumY :
      (∑ x ∈ commonDecoderFinset (K_s := K_s) K_t_int,
        (stinSatCommonWeight (commonDecoderFinset (K_s := K_s) K_t_int)
          (stinP3CommonNum P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω)
          (stinP3CommonDen P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω) μ f_bar x *
          (hermitianQuadForm (stinP3CommonDen P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω x)
            f_bar)⁻¹) • stinP3CommonDen P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω x) =
      streamBlockDiag (fun s₀ ↦ ∑ x ∈ commonDecoderFinset (K_s := K_s) K_t_int,
        (stinSatCommonWeight (commonDecoderFinset (K_s := K_s) K_t_int)
          (stinP3CommonNum P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω)
          (stinP3CommonDen P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω) μ f_bar x *
          (hermitianQuadForm (stinP3CommonDen P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω x)
            f_bar)⁻¹) • yBlk x s₀) := by
    rw [← streamBlockDiag_weighted_sum]
    exact Finset.sum_congr rfl fun x _ ↦ congrArg (_ • ·) (hY_blk x)
  have hSumQ :
      (∑ u : Fin K_s, (hermitianQuadForm (stinP3PrivDen P_s σ_sq g_hat Ψ_sat u) f_bar)⁻¹ •
        stinP3PrivDen P_s σ_sq g_hat Ψ_sat u) =
      streamBlockDiag (fun s₀ ↦ ∑ u : Fin K_s,
        (hermitianQuadForm (stinP3PrivDen P_s σ_sq g_hat Ψ_sat u) f_bar)⁻¹ • qBlk u s₀) := by
    rw [← streamBlockDiag_weighted_sum]
    exact Finset.sum_congr rfl fun u _ ↦ congrArg (_ • ·) (hQ_blk u)
  have hSumL :
      (∑ j : Fin K_t, (hermitianQuadForm (stinP3LeakMat K_s P_s P_t z_hat Φ_sat ε j) f_bar)⁻¹ •
        stinP3LeakMat K_s P_s P_t z_hat Φ_sat ε j) =
      streamBlockDiag (fun s₀ ↦ ∑ j : Fin K_t,
        (hermitianQuadForm (stinP3LeakMat K_s P_s P_t z_hat Φ_sat ε j) f_bar)⁻¹ •
          lBlk j s₀) := by
    rw [← streamBlockDiag_weighted_sum]
    exact Finset.sum_congr rfl fun j _ ↦ congrArg (_ • ·) (hL_blk j)
  rw [stinP3MatB_def, stinSatMatB_def, hSumY, hSumQ, hSumL, ← streamBlockDiag_add,
    ← streamBlockDiag_add, ← streamBlockDiag_smul]
  rfl

/-- Every `M × M` diagonal block of `stinP3MatB` is strictly positive definite. -/
theorem posDef_stinP3MatBBlock {M : Type*} [Fintype M] [DecidableEq M] {K_s K_t : ℕ}
    (hKs : 0 < K_s) (K_t_int : Finset (Fin K_t))
    {P_s P_t σ_sq : ℝ} (hPs : 0 < P_s) (hPt : 0 < P_t) (hσ : 0 < σ_sq)
    (μ : ℝ) {ε : Fin K_t → ℝ} (hε : ∀ j, 0 < ε j) {ω : Fin K_t → ℝ} (hω : ∀ k, 0 < ω k)
    (g_hat : Fin K_s → M → ℂ) {Ψ_sat : Fin K_s → Matrix M M ℂ}
    (hΨ : ∀ u, (Ψ_sat u).PosSemidef) (z_hat : Fin K_t → M → ℂ)
    {Φ_sat : Fin K_t → Matrix M M ℂ} (hΦ : ∀ j, (Φ_sat j).PosSemidef)
    {f_bar : Fin (K_s + 1) × M → ℂ} (hf : f_bar ≠ 0) (s : Fin (K_s + 1)) :
    (stinP3MatBBlock K_t_int P_s P_t σ_sq μ ε ω g_hat Ψ_sat z_hat Φ_sat f_bar s).PosDef := by
  have hpd := posDef_stinP3MatB hKs K_t_int hPs hPt hσ μ hε hω g_hat hΨ z_hat hΦ hf
  rw [stinP3MatB_eq_streamBlockDiag, posDef_streamBlockDiag_iff] at hpd
  exact hpd s

/-- Blockwise inverse formula `(B(f̄))⁻¹ = streamBlockDiag (fun s ↦ (B_block s)⁻¹)`
(Section IV-C, lines 1024–1031). -/
theorem inv_stinP3MatB_eq_streamBlockDiag {M : Type*} [Fintype M] [DecidableEq M] {K_s K_t : ℕ}
    (hKs : 0 < K_s) (K_t_int : Finset (Fin K_t))
    {P_s P_t σ_sq : ℝ} (hPs : 0 < P_s) (hPt : 0 < P_t) (hσ : 0 < σ_sq)
    (μ : ℝ) {ε : Fin K_t → ℝ} (hε : ∀ j, 0 < ε j) {ω : Fin K_t → ℝ} (hω : ∀ k, 0 < ω k)
    (g_hat : Fin K_s → M → ℂ) {Ψ_sat : Fin K_s → Matrix M M ℂ}
    (hΨ : ∀ u, (Ψ_sat u).PosSemidef) (z_hat : Fin K_t → M → ℂ)
    {Φ_sat : Fin K_t → Matrix M M ℂ} (hΦ : ∀ j, (Φ_sat j).PosSemidef)
    {f_bar : Fin (K_s + 1) × M → ℂ} (hf : f_bar ≠ 0) :
    (stinP3MatB K_t_int P_s P_t σ_sq μ ε ω g_hat Ψ_sat z_hat Φ_sat f_bar)⁻¹ =
      streamBlockDiag (fun s ↦
        (stinP3MatBBlock K_t_int P_s P_t σ_sq μ ε ω g_hat Ψ_sat z_hat Φ_sat f_bar s)⁻¹) := by
  rw [stinP3MatB_eq_streamBlockDiag]
  exact inv_streamBlockDiag_of_posDef
    (posDef_stinP3MatBBlock hKs K_t_int hPs hPt hσ μ hε hω g_hat hΨ z_hat hΦ hf)

/-- Explicit `N × N` diagonal block function of `stinP3MatD` indexed by TU `j : Fin K_t`
(Section IV-C, lines 1024–1031). -/
noncomputable def stinP3MatDBlock {N : Type*} [Fintype N] [DecidableEq N] {K_t : ℕ}
    (P_t σ_sq : ℝ) (h_hat : Fin K_t → N → ℂ) (Φ_bs : Fin K_t → Matrix N N ℂ)
    (v_bar : Fin K_t × N → ℂ) (j : Fin K_t) : Matrix N N ℂ :=
  let U := stinP3BsDen P_t σ_sq h_hat Φ_bs
  let uBlk : Fin K_t → Fin K_t → Matrix N N ℂ := fun k j₀ ↦
    if j₀ = k then Φ_bs k + ((σ_sq / P_t : ℝ) : ℂ) • 1
    else Matrix.vecMulVec (h_hat k) (star (h_hat k)) + Φ_bs k + ((σ_sq / P_t : ℝ) : ℂ) • 1
  sumLogRayleighEigDen Finset.univ U v_bar •
    ∑ k : Fin K_t, (hermitianQuadForm (U k) v_bar)⁻¹ • uBlk k j

/-- Definitional unfolding of `stinP3MatDBlock`. -/
theorem stinP3MatDBlock_def {N : Type*} [Fintype N] [DecidableEq N] {K_t : ℕ}
    (P_t σ_sq : ℝ) (h_hat : Fin K_t → N → ℂ) (Φ_bs : Fin K_t → Matrix N N ℂ)
    (v_bar : Fin K_t × N → ℂ) (j : Fin K_t) :
    stinP3MatDBlock P_t σ_sq h_hat Φ_bs v_bar j =
      let U := stinP3BsDen P_t σ_sq h_hat Φ_bs
      let uBlk : Fin K_t → Fin K_t → Matrix N N ℂ := fun k j₀ ↦
        if j₀ = k then Φ_bs k + ((σ_sq / P_t : ℝ) : ℂ) • 1
        else Matrix.vecMulVec (h_hat k) (star (h_hat k)) + Φ_bs k +
          ((σ_sq / P_t : ℝ) : ℂ) • 1
      sumLogRayleighEigDen Finset.univ U v_bar •
        ∑ k : Fin K_t, (hermitianQuadForm (U k) v_bar)⁻¹ • uBlk k j := by rfl

/-- Exact block-diagonal representation of Stage-2 matrix `D(v̄)` into `K_t` blocks of
size `N × N` (Section IV-C, lines 1024–1031). -/
theorem stinP3MatD_eq_streamBlockDiag {N : Type*} [Fintype N] [DecidableEq N] {K_t : ℕ}
    (P_t σ_sq : ℝ) (h_hat : Fin K_t → N → ℂ) (Φ_bs : Fin K_t → Matrix N N ℂ)
    (v_bar : Fin K_t × N → ℂ) :
    stinP3MatD P_t σ_sq h_hat Φ_bs v_bar =
      streamBlockDiag (stinP3MatDBlock P_t σ_sq h_hat Φ_bs v_bar) := by
  let uBlk : Fin K_t → Fin K_t → Matrix N N ℂ := fun k j₀ ↦
    if j₀ = k then Φ_bs k + ((σ_sq / P_t : ℝ) : ℂ) • 1
    else Matrix.vecMulVec (h_hat k) (star (h_hat k)) + Φ_bs k + ((σ_sq / P_t : ℝ) : ℂ) • 1
  have hU : ∀ k : Fin K_t, stinP3BsDen P_t σ_sq h_hat Φ_bs k = streamBlockDiag (uBlk k) := by
    intro k
    rw [stinP3BsDen_def]
    exact matUpBs_eq_streamBlockDiag P_t σ_sq (h_hat k) (Φ_bs k) k
  have hSumU :
      (∑ k : Fin K_t, (hermitianQuadForm (stinP3BsDen P_t σ_sq h_hat Φ_bs k) v_bar)⁻¹ •
        stinP3BsDen P_t σ_sq h_hat Φ_bs k) =
      streamBlockDiag (fun j₀ ↦ ∑ k : Fin K_t,
        (hermitianQuadForm (stinP3BsDen P_t σ_sq h_hat Φ_bs k) v_bar)⁻¹ • uBlk k j₀) := by
    rw [← streamBlockDiag_weighted_sum]
    exact Finset.sum_congr rfl fun k _ ↦ congrArg (_ • ·) (hU k)
  rw [stinP3MatD_def, sumLogRayleighMatD_def, hSumU, ← streamBlockDiag_smul]
  rfl

/-- Every `N × N` diagonal block of `stinP3MatD` is strictly positive definite. -/
theorem posDef_stinP3MatDBlock {N : Type*} [Fintype N] [DecidableEq N] {K_t : ℕ}
    (hKt : 0 < K_t) {P_t σ_sq : ℝ} (hPt : 0 < P_t) (hσ : 0 < σ_sq)
    (h_hat : Fin K_t → N → ℂ) {Φ_bs : Fin K_t → Matrix N N ℂ}
    (hΦ : ∀ k, (Φ_bs k).PosSemidef) {v_bar : Fin K_t × N → ℂ} (hv : v_bar ≠ 0) (j : Fin K_t) :
    (stinP3MatDBlock P_t σ_sq h_hat Φ_bs v_bar j).PosDef := by
  have hpd := posDef_stinP3MatD hKt hPt hσ h_hat hΦ hv
  rw [stinP3MatD_eq_streamBlockDiag, posDef_streamBlockDiag_iff] at hpd
  exact hpd j

/-- Blockwise inverse formula `(D(v̄))⁻¹ = streamBlockDiag (fun j ↦ (D_block j)⁻¹)`
(Section IV-C, lines 1024–1031). -/
theorem inv_stinP3MatD_eq_streamBlockDiag {N : Type*} [Fintype N] [DecidableEq N] {K_t : ℕ}
    (hKt : 0 < K_t) {P_t σ_sq : ℝ} (hPt : 0 < P_t) (hσ : 0 < σ_sq)
    (h_hat : Fin K_t → N → ℂ) {Φ_bs : Fin K_t → Matrix N N ℂ}
    (hΦ : ∀ k, (Φ_bs k).PosSemidef) {v_bar : Fin K_t × N → ℂ} (hv : v_bar ≠ 0) :
    (stinP3MatD P_t σ_sq h_hat Φ_bs v_bar)⁻¹ =
      streamBlockDiag (fun j ↦ (stinP3MatDBlock P_t σ_sq h_hat Φ_bs v_bar j)⁻¹) := by
  rw [stinP3MatD_eq_streamBlockDiag]
  exact inv_streamBlockDiag_of_posDef (posDef_stinP3MatDBlock hKt hPt hσ h_hat hΦ hv)

/-! ### 4. Stage Derivative Decoupling & Concrete KKT Equivalences (Section IV-B) -/

/-- Stage-1 derivative decoupling: holding `v̄` fixed, the partial Fréchet derivative of
`stinProblemP3Obj` wrt `f̄` equals that of `stinSatObjP3` alone (Section IV-B, line 972). -/
theorem hasFDerivAt_stinProblemP3Obj_sat {M N : Type*} [Fintype M] [DecidableEq M]
    [Fintype N] [DecidableEq N] {K_s K_t : ℕ} (K_t_int : Finset (Fin K_t))
    (hDec : (commonDecoderFinset (K_s := K_s) K_t_int).Nonempty)
    {P_s P_t σ_sq μ : ℝ} (hPs : 0 < P_s) (hPt : 0 < P_t) (hσ : 0 < σ_sq) (hμ : μ ≠ 0)
    (ε_hat : ℝ) {ε : Fin K_t → ℝ} (hε : ∀ j, 0 < ε j) {ω : Fin K_t → ℝ} (hω : ∀ k, 0 < ω k)
    (g_hat : Fin K_s → M → ℂ) {Ψ_sat : Fin K_s → Matrix M M ℂ}
    (hΨ : ∀ u, (Ψ_sat u).PosSemidef) (z_hat : Fin K_t → M → ℂ)
    {Φ_sat : Fin K_t → Matrix M M ℂ} (hΦ : ∀ j, (Φ_sat j).PosSemidef)
    (h_hat : Fin K_t → N → ℂ) (Φ_bs : Fin K_t → Matrix N N ℂ)
    {f_bar : Fin (K_s + 1) × M → ℂ} (hf : f_bar ≠ 0) (v_bar : Fin K_t × N → ℂ) :
    HasFDerivAt
      (fun f ↦ stinProblemP3Obj K_t_int P_s P_t σ_sq μ ε_hat ε ω g_hat Ψ_sat z_hat Φ_sat
        h_hat Φ_bs f v_bar)
      (fderiv ℝ (stinSatObjP3 K_t_int P_s P_t σ_sq μ ε_hat ε ω g_hat Ψ_sat z_hat Φ_sat) f_bar)
      f_bar := by
  have h1 := hasFDerivAt_stinSatObjective hDec _ _ hμ ε_hat Finset.univ _ _ Finset.univ _
    (fun x _ ↦ isHermitian_stinP3CommonNum P_s P_t σ_sq g_hat (fun u ↦ (hΨ u).isHermitian)
      z_hat (fun j ↦ (hΦ j).isHermitian) ω x)
    (fun x _ ↦ isHermitian_stinP3CommonDen P_s P_t σ_sq g_hat (fun u ↦ (hΨ u).isHermitian)
      z_hat (fun j ↦ (hΦ j).isHermitian) ω x)
    (fun u _ ↦ (posDef_stinP3PrivNum hPs hσ g_hat hΨ u).isHermitian)
    (fun u _ ↦ (posDef_stinP3PrivDen hPs hσ g_hat hΨ u).isHermitian)
    (fun j _ ↦ (posDef_stinP3LeakMat K_s hPs.le hPt.le z_hat hΦ hε j).isHermitian)
    (fun x _ ↦ (hermitianQuadForm_pos_of_posDef
      (posDef_stinP3CommonNum hPs hPt hσ g_hat hΨ z_hat hΦ hω x) hf).ne')
    (fun x _ ↦ by
      rcases x with k | u
      · exact (hermitianQuadForm_pos_of_posDef
          (posDef_stinP3CommonDen_inl hPs.le hPt.le g_hat Ψ_sat z_hat hΦ hω k) hf).ne'
      · exact (hermitianQuadForm_pos_of_posDef
          (posDef_stinP3CommonDen_inr hPs hσ g_hat hΨ z_hat Φ_sat ω u) hf).ne')
    (fun u _ ↦ (hermitianQuadForm_pos_of_posDef (posDef_stinP3PrivNum hPs hσ g_hat hΨ u) hf).ne')
    (fun u _ ↦ (hermitianQuadForm_pos_of_posDef (posDef_stinP3PrivDen hPs hσ g_hat hΨ u) hf).ne')
    (fun j _ ↦ (hermitianQuadForm_pos_of_posDef
      (posDef_stinP3LeakMat K_s hPs.le hPt.le z_hat hΦ hε j) hf).ne')
  have heq :
      stinSatObjP3 K_t_int P_s P_t σ_sq μ ε_hat ε ω g_hat Ψ_sat z_hat Φ_sat =
        stinSatObjective (commonDecoderFinset (K_s := K_s) K_t_int)
          (stinP3CommonNum P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω)
          (stinP3CommonDen P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω) μ ε_hat Finset.univ
          (stinP3PrivNum P_s σ_sq g_hat Ψ_sat) (stinP3PrivDen P_s σ_sq g_hat Ψ_sat) Finset.univ
          (stinP3LeakMat K_s P_s P_t z_hat Φ_sat ε) :=
    funext fun f ↦ stinSatObjP3_def K_t_int P_s P_t σ_sq μ ε_hat ε ω g_hat Ψ_sat z_hat Φ_sat f
  rw [← heq] at h1
  rw [h1.fderiv]
  exact (h1.add_const (stinBsObjP3 P_t σ_sq h_hat Φ_bs v_bar)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun f ↦
      stinProblemP3Obj_def K_t_int P_s P_t σ_sq μ ε_hat ε ω g_hat Ψ_sat z_hat Φ_sat h_hat Φ_bs
        f v_bar)

/-- Stage-2 derivative decoupling: holding `f̄` fixed, the partial Fréchet derivative of
`stinProblemP3Obj` wrt `v̄` equals that of `stinBsObjP3` alone (Section IV-B, line 972). -/
theorem hasFDerivAt_stinProblemP3Obj_bs {M N : Type*} [Fintype M] [DecidableEq M]
    [Fintype N] [DecidableEq N] {K_s K_t : ℕ} (K_t_int : Finset (Fin K_t))
    {P_s P_t σ_sq : ℝ} (hPt : 0 < P_t) (hσ : 0 < σ_sq) (μ ε_hat : ℝ) (ε ω : Fin K_t → ℝ)
    (g_hat : Fin K_s → M → ℂ) (Ψ_sat : Fin K_s → Matrix M M ℂ)
    (z_hat : Fin K_t → M → ℂ) (Φ_sat : Fin K_t → Matrix M M ℂ)
    (h_hat : Fin K_t → N → ℂ) {Φ_bs : Fin K_t → Matrix N N ℂ}
    (hΦ : ∀ k, (Φ_bs k).PosSemidef) (f_bar : Fin (K_s + 1) × M → ℂ)
    {v_bar : Fin K_t × N → ℂ} (hv : v_bar ≠ 0)
    (hvS : ∀ k, hermitianQuadForm (stinP3BsNum h_hat k) v_bar ≠ 0) :
    HasFDerivAt
      (fun v ↦ stinProblemP3Obj K_t_int P_s P_t σ_sq μ ε_hat ε ω g_hat Ψ_sat z_hat Φ_sat
        h_hat Φ_bs f_bar v)
      (fderiv ℝ (stinBsObjP3 P_t σ_sq h_hat Φ_bs) v_bar)
      v_bar := by
  have h2 := hasFDerivAt_sumLogRayleigh Finset.univ (stinP3BsNum h_hat)
    (stinP3BsDen P_t σ_sq h_hat Φ_bs)
    (fun k _ ↦ (posSemidef_stinP3BsNum h_hat k).isHermitian)
    (fun k _ ↦ (posDef_stinP3BsDen hPt hσ h_hat hΦ k).isHermitian)
    (fun k _ ↦ hvS k)
    (fun k _ ↦ (hermitianQuadForm_pos_of_posDef (posDef_stinP3BsDen hPt hσ h_hat hΦ k) hv).ne')
  have heq : stinBsObjP3 P_t σ_sq h_hat Φ_bs =
      sumLogRayleigh Finset.univ (stinP3BsNum h_hat) (stinP3BsDen P_t σ_sq h_hat Φ_bs) :=
    funext fun v ↦ stinBsObjP3_def P_t σ_sq h_hat Φ_bs v
  rw [← heq] at h2
  rw [h2.fderiv]
  exact (h2.const_add (stinSatObjP3 K_t_int P_s P_t σ_sq μ ε_hat ε ω g_hat Ψ_sat z_hat Φ_sat
    f_bar)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun v ↦
      stinProblemP3Obj_def K_t_int P_s P_t σ_sq μ ε_hat ε ω g_hat Ψ_sat z_hat Φ_sat h_hat Φ_bs
        f_bar v)

/-- Concrete Stage-1 unit-sphere KKT ↔ fixed-point eigenvector equivalence
`B(f̄)⁻¹ *ᵥ (A(f̄) *ᵥ f̄) = λ^{sat}(f̄) • f̄` (Eq. (45), line 923). -/
theorem stinP3Sat_sphereKKT_iff_invMulVec {M : Type*} [Fintype M] [DecidableEq M] {K_s K_t : ℕ}
    (hKs : 0 < K_s) (K_t_int : Finset (Fin K_t))
    {P_s P_t σ_sq μ : ℝ} (hPs : 0 < P_s) (hPt : 0 < P_t) (hσ : 0 < σ_sq) (hμ : μ ≠ 0)
    (ε_hat : ℝ) {ε : Fin K_t → ℝ} (hε : ∀ j, 0 < ε j) {ω : Fin K_t → ℝ} (hω : ∀ k, 0 < ω k)
    (g_hat : Fin K_s → M → ℂ) {Ψ_sat : Fin K_s → Matrix M M ℂ}
    (hΨ : ∀ u, (Ψ_sat u).PosSemidef) (z_hat : Fin K_t → M → ℂ)
    {Φ_sat : Fin K_t → Matrix M M ℂ} (hΦ : ∀ j, (Φ_sat j).PosSemidef)
    {f_bar : Fin (K_s + 1) × M → ℂ} (hf1 : normSqVec f_bar = 1) :
    (∃ ν : ℝ, ∀ h,
        fderiv ℝ (stinSatObjP3 K_t_int P_s P_t σ_sq μ ε_hat ε ω g_hat Ψ_sat z_hat Φ_sat) f_bar h =
          ν * fderiv ℝ normSqVec f_bar h) ↔
      (stinP3MatB K_t_int P_s P_t σ_sq μ ε ω g_hat Ψ_sat z_hat Φ_sat f_bar)⁻¹ *ᵥ
          (stinP3MatA K_t_int P_s P_t σ_sq μ ε_hat ω g_hat Ψ_sat z_hat Φ_sat f_bar *ᵥ f_bar) =
        stinP3EigSat K_t_int P_s P_t σ_sq μ ε_hat ε ω g_hat Ψ_sat z_hat Φ_sat f_bar • f_bar := by
  have hf_ne : f_bar ≠ 0 := fun h0 ↦ by rw [h0, normSqVec_zero] at hf1; norm_num at hf1
  let u₀ : Fin K_s := ⟨0, hKs⟩
  have hu₀ : Sum.inr u₀ ∈ commonDecoderFinset (K_s := K_s) K_t_int := by
    rw [commonDecoderFinset_def]
    exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨u₀, Finset.mem_univ _, rfl⟩)
  have hDec : (commonDecoderFinset (K_s := K_s) K_t_int).Nonempty := ⟨_, hu₀⟩
  have hobj :
      stinSatObjP3 K_t_int P_s P_t σ_sq μ ε_hat ε ω g_hat Ψ_sat z_hat Φ_sat =
        stinSatObjective (commonDecoderFinset (K_s := K_s) K_t_int)
          (stinP3CommonNum P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω)
          (stinP3CommonDen P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω) μ ε_hat Finset.univ
          (stinP3PrivNum P_s σ_sq g_hat Ψ_sat) (stinP3PrivDen P_s σ_sq g_hat Ψ_sat) Finset.univ
          (stinP3LeakMat K_s P_s P_t z_hat Φ_sat ε) :=
    funext fun f ↦ stinSatObjP3_def K_t_int P_s P_t σ_sq μ ε_hat ε ω g_hat Ψ_sat z_hat Φ_sat f
  rw [hobj, stinP3MatA_def, stinP3MatB_def, stinP3EigSat_def]
  simpa only [Finset.card_fin] using sphereKKT_stinSatObjective_iff_invMulVec hDec
    (stinP3CommonNum P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω)
    (stinP3CommonDen P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω) hμ ε_hat
    Finset.univ (stinP3PrivNum P_s σ_sq g_hat Ψ_sat) (stinP3PrivDen P_s σ_sq g_hat Ψ_sat)
    Finset.univ (stinP3LeakMat K_s P_s P_t z_hat Φ_sat ε)
    (fun x _ ↦ isHermitian_stinP3CommonNum P_s P_t σ_sq g_hat (fun u ↦ (hΨ u).isHermitian)
      z_hat (fun j ↦ (hΦ j).isHermitian) ω x)
    (fun x _ ↦ posSemidef_stinP3CommonDen hPs hPt hσ g_hat hΨ z_hat hΦ
      (fun k ↦ (hω k).le) x)
    (fun u _ ↦ (posDef_stinP3PrivNum hPs hσ g_hat hΨ u).isHermitian)
    (fun u _ ↦ (posDef_stinP3PrivDen hPs hσ g_hat hΨ u).posSemidef)
    (fun j _ ↦ (posDef_stinP3LeakMat K_s hPs.le hPt.le z_hat hΦ hε j).posSemidef)
    (Or.inl ⟨Sum.inr u₀, hu₀, posDef_stinP3CommonDen_inr hPs hσ g_hat hΨ z_hat Φ_sat ω u₀⟩)
    hf1
    (fun x _ ↦ (hermitianQuadForm_pos_of_posDef
      (posDef_stinP3CommonNum hPs hPt hσ g_hat hΨ z_hat hΦ hω x) hf_ne).ne')
    (fun x _ ↦ by
      rcases x with k | u
      · exact hermitianQuadForm_pos_of_posDef
          (posDef_stinP3CommonDen_inl hPs.le hPt.le g_hat Ψ_sat z_hat hΦ hω k) hf_ne
      · exact hermitianQuadForm_pos_of_posDef
          (posDef_stinP3CommonDen_inr hPs hσ g_hat hΨ z_hat Φ_sat ω u) hf_ne)
    (fun u _ ↦ (hermitianQuadForm_pos_of_posDef
      (posDef_stinP3PrivNum hPs hσ g_hat hΨ u) hf_ne).ne')
    (fun u _ ↦ hermitianQuadForm_pos_of_posDef (posDef_stinP3PrivDen hPs hσ g_hat hΨ u) hf_ne)
    (fun j _ ↦ hermitianQuadForm_pos_of_posDef
      (posDef_stinP3LeakMat K_s hPs.le hPt.le z_hat hΦ hε j) hf_ne)

/-- Concrete Stage-2 stationarity ↔ fixed-point eigenvector equivalence
`D(v̄)⁻¹ *ᵥ (C(v̄) *ᵥ v̄) = λ^{bs}(v̄) • v̄` (Eq. (49), line 952). -/
theorem stinP3Bs_eq_zero_iff_invMulVec {N : Type*} [Fintype N] [DecidableEq N] {K_t : ℕ}
    (hKt : 0 < K_t) {P_t σ_sq : ℝ} (hPt : 0 < P_t) (hσ : 0 < σ_sq)
    (h_hat : Fin K_t → N → ℂ) {Φ_bs : Fin K_t → Matrix N N ℂ}
    (hΦ : ∀ k, (Φ_bs k).PosSemidef) {v_bar : Fin K_t × N → ℂ} (hv : v_bar ≠ 0)
    (hvS : ∀ k, hermitianQuadForm (stinP3BsNum h_hat k) v_bar ≠ 0) :
    fderiv ℝ (stinBsObjP3 P_t σ_sq h_hat Φ_bs) v_bar = 0 ↔
      (stinP3MatD P_t σ_sq h_hat Φ_bs v_bar)⁻¹ *ᵥ (stinP3MatC h_hat v_bar *ᵥ v_bar) =
        stinP3EigBs P_t σ_sq h_hat Φ_bs v_bar • v_bar := by
  have hobj : stinBsObjP3 P_t σ_sq h_hat Φ_bs =
      sumLogRayleigh Finset.univ (stinP3BsNum h_hat) (stinP3BsDen P_t σ_sq h_hat Φ_bs) :=
    funext fun v ↦ stinBsObjP3_def P_t σ_sq h_hat Φ_bs v
  rw [hobj, stinP3MatC_def, stinP3MatD_def, stinP3EigBs_def]
  exact fderiv_sumLogRayleigh_eq_zero_iff_invMulVec (Finset.univ_nonempty_iff.mpr ⟨⟨0, hKt⟩⟩)
    (stinP3BsNum h_hat) (stinP3BsDen P_t σ_sq h_hat Φ_bs)
    (fun k _ ↦ (posSemidef_stinP3BsNum h_hat k).isHermitian)
    (fun k _ ↦ posDef_stinP3BsDen hPt hσ h_hat hΦ k) hv (fun k _ ↦ hvS k)

end Papers.arxiv_2309_06325
