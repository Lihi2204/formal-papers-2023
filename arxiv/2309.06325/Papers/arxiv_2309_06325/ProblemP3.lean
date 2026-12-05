module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doseon Kim, Sungyoon Cho, Wonjae Shin,
   Jeonghun Park, Dong Ku Kim, "Distributed Precoding for Satellite-Terrestrial Integrated
   Networks Without Sharing CSIT: A Rate-Splitting Approach", arXiv:2309.06325 (v1),
   https://arxiv.org/abs/2309.06325. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_06325.Decoupling
public import Papers.arxiv_2309_06325.NonlinearEigenvalueKKT

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Positivity
import Papers.arxiv_2309_06325.SignalAndRates

/-!
# Concrete Smoothed Problem `P₃` and `P₃ → P₂` Convergence (`arXiv:2309.06325v1`, Section IV-A)

Concrete instantiation of the smoothed Problem `P₃` matrix families and objectives from Section
IV-A and Section IV-B of
`arXiv:2309.06325v1` under standard Lean axioms:

1. **Concrete `P₃` constituent matrix families**: `stinP3CommonNum`, `stinP3CommonDen`,
   `stinP3PrivNum`, `stinP3PrivDen`, `stinP3LeakMat`, `stinP3BsNum`, `stinP3BsDen`, together with
   Hermitian, `PosSemidef`, and `PosDef` guarantees under standing physical positivity hypotheses.
2. **Concrete `P₃` objective & `P₃ → P₂` approximation**: `stinSatObjP3`, `stinBsObjP3`, and
   `stinProblemP3Obj` summed over `commonDecoderFinset K_t_int`, exact Stage-2 identity
   `stinBsObjP3 = distributedBsObjP2`, Stage-1 upper bound `distributedSatObjP2 ≤ stinSatObjP3`,
   uniform gap `|f^{P₃} - f^{P₂}| ≤ μ * log K^{sat}`, monotonicity in `μ > 0`, and `μ → 0⁺`
   convergence `stinProblemP3Obj → distributedObjP2`.

## Main declarations

- **Matrix families & definiteness**: `stinP3CommonNum`, `stinP3CommonDen`, `stinP3PrivNum`,
  `stinP3PrivDen`, `stinP3LeakMat`, `stinP3BsNum`, `stinP3BsDen`,
  `isHermitian_stinP3CommonNum`, `isHermitian_stinP3CommonDen`, `posSemidef_stinP3CommonNum`,
  `posSemidef_stinP3CommonDen`, `posDef_stinP3CommonDen_inl`, `posDef_stinP3CommonDen_inr`,
  `posDef_stinP3CommonNum`, `posDef_stinP3PrivNum`, `posDef_stinP3PrivDen`,
  `posDef_stinP3LeakMat`, `posSemidef_stinP3BsNum`, `posDef_stinP3BsDen`
- **Problem `P₃` objectives & convergence**: `stinSatObjP3`, `stinBsObjP3`, `stinProblemP3Obj`,
  `stinBsObjP3_eq_distributedBsObjP2`, `distributedSatObjP2_le_stinSatObjP3`,
  `abs_stinSatObjP3_sub_distributedSatObjP2_le`, `abs_stinProblemP3Obj_sub_distributedObjP2_le`,
  `stinSatObjP3_monotone_mu`, `tendsto_stinSatObjP3_zero`, `tendsto_stinProblemP3Obj_zero`

## Source correspondence

In `main.tex` (`arXiv:2309.06325v1`):
- Section IV-A, Eqs. (56)–(57) (`\label{LSE}`, lines 649–658).
- Section IV-B, Eqs. `\label{lag_func}`, and `\label{Leak}` (lines 670, 686–690).

## Formalization Notes

See `LogSumExp.lean`: `stinSatObjP3` sums common-stream rates over the `K^{sat}` decoders
`commonDecoderFinset K_t_int` (rather than all `1..K_t`) and converges to `P₂` as `μ → 0⁺`
rather than large `μ`.
-/

public section

namespace Papers.arxiv_2309_06325

open Filter Finset Matrix
open scoped ComplexOrder Topology

/-! ### 1. Concrete `P₃` Matrix Families and Definiteness -/

/-- Stage-1 common-stream numerator matrix family indexed by `Fin K_t ⊕ Fin K_s` for `P₃`
(Section IV-B, Eqs. `\label{X_Y}`, lines 686–688). -/
noncomputable def stinP3CommonNum {M : Type*} [DecidableEq M] {K_s K_t : ℕ}
    (P_s P_t σ_sq : ℝ) (g_hat : Fin K_s → M → ℂ) (Ψ_sat : Fin K_s → Matrix M M ℂ)
    (z_hat : Fin K_t → M → ℂ) (Φ_sat : Fin K_t → Matrix M M ℂ) (ω : Fin K_t → ℝ) :
    Fin K_t ⊕ Fin K_s → Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ :=
  Sum.elim
    (fun k ↦ matScBs K_s P_s P_t (z_hat k) + matCcBs K_s P_s P_t (z_hat k) (Φ_sat k) +
      (ω k : ℂ) • (1 : Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ))
    (fun u ↦ matScSat K_s (g_hat u) + matUcSat K_s P_s σ_sq (g_hat u) (Ψ_sat u))

/-- Definitional unfolding of `stinP3CommonNum`. -/
theorem stinP3CommonNum_def {M : Type*} [DecidableEq M] {K_s K_t : ℕ}
    (P_s P_t σ_sq : ℝ) (g_hat : Fin K_s → M → ℂ) (Ψ_sat : Fin K_s → Matrix M M ℂ)
    (z_hat : Fin K_t → M → ℂ) (Φ_sat : Fin K_t → Matrix M M ℂ) (ω : Fin K_t → ℝ) :
    stinP3CommonNum P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω =
      Sum.elim
        (fun k ↦ matScBs K_s P_s P_t (z_hat k) + matCcBs K_s P_s P_t (z_hat k) (Φ_sat k) +
          (ω k : ℂ) • (1 : Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ))
        (fun u ↦ matScSat K_s (g_hat u) + matUcSat K_s P_s σ_sq (g_hat u) (Ψ_sat u)) := by rfl

/-- Stage-1 common-stream denominator matrix family indexed by `Fin K_t ⊕ Fin K_s` for `P₃`
(Section IV-B, Eqs. `\label{X_Y}`, lines 686–688). -/
noncomputable def stinP3CommonDen {M : Type*} [DecidableEq M] {K_s K_t : ℕ}
    (P_s P_t σ_sq : ℝ) (g_hat : Fin K_s → M → ℂ) (Ψ_sat : Fin K_s → Matrix M M ℂ)
    (z_hat : Fin K_t → M → ℂ) (Φ_sat : Fin K_t → Matrix M M ℂ) (ω : Fin K_t → ℝ) :
    Fin K_t ⊕ Fin K_s → Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ :=
  Sum.elim
    (fun k ↦ matCcBs K_s P_s P_t (z_hat k) (Φ_sat k) +
      (ω k : ℂ) • (1 : Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ))
    (fun u ↦ matUcSat K_s P_s σ_sq (g_hat u) (Ψ_sat u))

/-- Definitional unfolding of `stinP3CommonDen`. -/
theorem stinP3CommonDen_def {M : Type*} [DecidableEq M] {K_s K_t : ℕ}
    (P_s P_t σ_sq : ℝ) (g_hat : Fin K_s → M → ℂ) (Ψ_sat : Fin K_s → Matrix M M ℂ)
    (z_hat : Fin K_t → M → ℂ) (Φ_sat : Fin K_t → Matrix M M ℂ) (ω : Fin K_t → ℝ) :
    stinP3CommonDen P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω =
      Sum.elim
        (fun k ↦ matCcBs K_s P_s P_t (z_hat k) (Φ_sat k) +
          (ω k : ℂ) • (1 : Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ))
        (fun u ↦ matUcSat K_s P_s σ_sq (g_hat u) (Ψ_sat u)) := by rfl

/-- Stage-1 private-stream numerator matrix `S_{p,u}^{sat} + U_{p,u}^{sat}` for SU `u`. -/
noncomputable def stinP3PrivNum {M : Type*} [DecidableEq M] {K_s : ℕ} (P_s σ_sq : ℝ)
    (g_hat : Fin K_s → M → ℂ) (Ψ_sat : Fin K_s → Matrix M M ℂ) (u : Fin K_s) :
    Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ :=
  matSpSat (g_hat u) u + matUpSat P_s σ_sq (g_hat u) (Ψ_sat u) u

/-- Definitional unfolding of `stinP3PrivNum`. -/
theorem stinP3PrivNum_def {M : Type*} [DecidableEq M] {K_s : ℕ} (P_s σ_sq : ℝ)
    (g_hat : Fin K_s → M → ℂ) (Ψ_sat : Fin K_s → Matrix M M ℂ) (u : Fin K_s) :
    stinP3PrivNum P_s σ_sq g_hat Ψ_sat u =
      matSpSat (g_hat u) u + matUpSat P_s σ_sq (g_hat u) (Ψ_sat u) u := by rfl

/-- Stage-1 private-stream denominator matrix `U_{p,u}^{sat}` for SU `u`. -/
noncomputable def stinP3PrivDen {M : Type*} [DecidableEq M] {K_s : ℕ} (P_s σ_sq : ℝ)
    (g_hat : Fin K_s → M → ℂ) (Ψ_sat : Fin K_s → Matrix M M ℂ) (u : Fin K_s) :
    Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ :=
  matUpSat P_s σ_sq (g_hat u) (Ψ_sat u) u

/-- Definitional unfolding of `stinP3PrivDen`. -/
theorem stinP3PrivDen_def {M : Type*} [DecidableEq M] {K_s : ℕ} (P_s σ_sq : ℝ)
    (g_hat : Fin K_s → M → ℂ) (Ψ_sat : Fin K_s → Matrix M M ℂ) (u : Fin K_s) :
    stinP3PrivDen P_s σ_sq g_hat Ψ_sat u =
      matUpSat P_s σ_sq (g_hat u) (Ψ_sat u) u := by rfl

/-- Stage-1 terrestrial leakage matrix `C_{p,j}^{bs} + ε_j I` for TU `j`. -/
noncomputable def stinP3LeakMat {M : Type*} [DecidableEq M] {K_t : ℕ} (K_s : ℕ) (P_s P_t : ℝ)
    (z_hat : Fin K_t → M → ℂ) (Φ_sat : Fin K_t → Matrix M M ℂ) (ε : Fin K_t → ℝ)
    (j : Fin K_t) : Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ :=
  matCpBs K_s P_s P_t (z_hat j) (Φ_sat j) +
    (ε j : ℂ) • (1 : Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ)

/-- Definitional unfolding of `stinP3LeakMat`. -/
theorem stinP3LeakMat_def {M : Type*} [DecidableEq M] {K_t : ℕ} (K_s : ℕ) (P_s P_t : ℝ)
    (z_hat : Fin K_t → M → ℂ) (Φ_sat : Fin K_t → Matrix M M ℂ) (ε : Fin K_t → ℝ)
    (j : Fin K_t) :
    stinP3LeakMat K_s P_s P_t z_hat Φ_sat ε j =
      matCpBs K_s P_s P_t (z_hat j) (Φ_sat j) +
        (ε j : ℂ) • (1 : Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ) := by rfl

/-- Stage-2 BS private-stream numerator matrix `S_{p,k}^{bs}` for TU `k`. -/
def stinP3BsNum {N : Type*} {K_t : ℕ} (h_hat : Fin K_t → N → ℂ) (k : Fin K_t) :
    Matrix (Fin K_t × N) (Fin K_t × N) ℂ :=
  matSpBs (h_hat k) k

/-- Definitional unfolding of `stinP3BsNum`. -/
theorem stinP3BsNum_def {N : Type*} {K_t : ℕ} (h_hat : Fin K_t → N → ℂ) (k : Fin K_t) :
    stinP3BsNum h_hat k = matSpBs (h_hat k) k := by rfl

/-- Stage-2 BS private-stream denominator matrix `U_{p,k}^{bs}` for TU `k`. -/
noncomputable def stinP3BsDen {N : Type*} [DecidableEq N] {K_t : ℕ} (P_t σ_sq : ℝ)
    (h_hat : Fin K_t → N → ℂ) (Φ_bs : Fin K_t → Matrix N N ℂ) (k : Fin K_t) :
    Matrix (Fin K_t × N) (Fin K_t × N) ℂ :=
  matUpBs P_t σ_sq (h_hat k) (Φ_bs k) k

/-- Definitional unfolding of `stinP3BsDen`. -/
theorem stinP3BsDen_def {N : Type*} [DecidableEq N] {K_t : ℕ} (P_t σ_sq : ℝ)
    (h_hat : Fin K_t → N → ℂ) (Φ_bs : Fin K_t → Matrix N N ℂ) (k : Fin K_t) :
    stinP3BsDen P_t σ_sq h_hat Φ_bs k = matUpBs P_t σ_sq (h_hat k) (Φ_bs k) k := by rfl

private lemma posSemidef_ofReal_smul_one_local {ι : Type*} [Finite ι] [DecidableEq ι]
    {r : ℝ} (hr : 0 ≤ r) : ((r : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef := by
  let _ := Fintype.ofFinite ι
  simpa [Complex.real_smul] using
    (Matrix.PosDef.one (R := ℂ) (n := ι)).posSemidef.smul (Complex.zero_le_real.mpr hr)

private lemma posDef_ofReal_smul_one_local {ι : Type*} [Finite ι] [DecidableEq ι]
    {r : ℝ} (hr : 0 < r) : ((r : ℂ) • (1 : Matrix ι ι ℂ)).PosDef := by
  let _ := Fintype.ofFinite ι
  simpa [Complex.real_smul] using (Matrix.PosDef.one (R := ℂ) (n := ι)).smul hr

private lemma isHermitian_ofReal_smul_one_local {ι : Type*} [DecidableEq ι] (r : ℝ) :
    ((r : ℂ) • (1 : Matrix ι ι ℂ)).IsHermitian := by
  simpa [Complex.real_smul] using Matrix.isHermitian_one.smul (IsSelfAdjoint.all r)

/-- Every `stinP3CommonNum` matrix is Hermitian whenever `Ψ_sat` and `Φ_sat` are Hermitian. -/
theorem isHermitian_stinP3CommonNum {M : Type*} [Finite M] [DecidableEq M] {K_s K_t : ℕ}
    (P_s P_t σ_sq : ℝ) (g_hat : Fin K_s → M → ℂ) {Ψ_sat : Fin K_s → Matrix M M ℂ}
    (hΨ : ∀ u, (Ψ_sat u).IsHermitian) (z_hat : Fin K_t → M → ℂ)
    {Φ_sat : Fin K_t → Matrix M M ℂ} (hΦ : ∀ k, (Φ_sat k).IsHermitian) (ω : Fin K_t → ℝ)
    (x : Fin K_t ⊕ Fin K_s) :
    (stinP3CommonNum P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω x).IsHermitian := by
  rcases x with k | u
  · exact ((isHermitian_matScBs K_s P_s P_t (z_hat k)).add
      (isHermitian_matCcBs K_s P_s P_t (z_hat k) (hΦ k))).add
      (isHermitian_ofReal_smul_one_local (ω k))
  · exact (isHermitian_matScSat K_s (g_hat u)).add
      (isHermitian_matUcSat K_s P_s σ_sq (g_hat u) (hΨ u))

/-- Every `stinP3CommonDen` matrix is Hermitian whenever `Ψ_sat` and `Φ_sat` are Hermitian. -/
theorem isHermitian_stinP3CommonDen {M : Type*} [Finite M] [DecidableEq M] {K_s K_t : ℕ}
    (P_s P_t σ_sq : ℝ) (g_hat : Fin K_s → M → ℂ) {Ψ_sat : Fin K_s → Matrix M M ℂ}
    (hΨ : ∀ u, (Ψ_sat u).IsHermitian) (z_hat : Fin K_t → M → ℂ)
    {Φ_sat : Fin K_t → Matrix M M ℂ} (hΦ : ∀ k, (Φ_sat k).IsHermitian) (ω : Fin K_t → ℝ)
    (x : Fin K_t ⊕ Fin K_s) :
    (stinP3CommonDen P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω x).IsHermitian := by
  rcases x with k | u
  · exact (isHermitian_matCcBs K_s P_s P_t (z_hat k) (hΦ k)).add
      (isHermitian_ofReal_smul_one_local (ω k))
  · exact isHermitian_matUcSat K_s P_s σ_sq (g_hat u) (hΨ u)

/-- Every `stinP3CommonNum` matrix is positive semidefinite under `0 < P_s, P_t, σ_sq`,
`0 ≤ ω k`, and PSD error covariances. -/
theorem posSemidef_stinP3CommonNum {M : Type*} [Finite M] [DecidableEq M] {K_s K_t : ℕ}
    {P_s P_t σ_sq : ℝ} (hPs : 0 < P_s) (hPt : 0 < P_t) (hσ : 0 < σ_sq)
    (g_hat : Fin K_s → M → ℂ) {Ψ_sat : Fin K_s → Matrix M M ℂ}
    (hΨ : ∀ u, (Ψ_sat u).PosSemidef) (z_hat : Fin K_t → M → ℂ)
    {Φ_sat : Fin K_t → Matrix M M ℂ} (hΦ : ∀ k, (Φ_sat k).PosSemidef) {ω : Fin K_t → ℝ}
    (hω : ∀ k, 0 ≤ ω k) (x : Fin K_t ⊕ Fin K_s) :
    (stinP3CommonNum P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω x).PosSemidef := by
  rcases x with k | u
  · exact ((posSemidef_matScBs K_s hPs.le hPt.le (z_hat k)).add
      (posSemidef_matCcBs K_s hPs.le hPt.le (z_hat k) (hΦ k))).add
      (posSemidef_ofReal_smul_one_local (hω k))
  · exact (posSemidef_matScSat K_s (g_hat u)).add
      (posSemidef_matUcSat K_s hPs hσ (g_hat u) (hΨ u))

/-- Every `stinP3CommonDen` matrix is positive semidefinite under `0 < P_s, P_t, σ_sq`,
`0 ≤ ω k`, and PSD error covariances. -/
theorem posSemidef_stinP3CommonDen {M : Type*} [Finite M] [DecidableEq M] {K_s K_t : ℕ}
    {P_s P_t σ_sq : ℝ} (hPs : 0 < P_s) (hPt : 0 < P_t) (hσ : 0 < σ_sq)
    (g_hat : Fin K_s → M → ℂ) {Ψ_sat : Fin K_s → Matrix M M ℂ}
    (hΨ : ∀ u, (Ψ_sat u).PosSemidef) (z_hat : Fin K_t → M → ℂ)
    {Φ_sat : Fin K_t → Matrix M M ℂ} (hΦ : ∀ k, (Φ_sat k).PosSemidef) {ω : Fin K_t → ℝ}
    (hω : ∀ k, 0 ≤ ω k) (x : Fin K_t ⊕ Fin K_s) :
    (stinP3CommonDen P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω x).PosSemidef := by
  rcases x with k | u
  · exact (posSemidef_matCcBs K_s hPs.le hPt.le (z_hat k) (hΦ k)).add
      (posSemidef_ofReal_smul_one_local (hω k))
  · exact posSemidef_matUcSat K_s hPs hσ (g_hat u) (hΨ u)

/-- Every terrestrial `stinP3CommonDen (Sum.inl k)` matrix is strictly positive definite when
`0 < ω k`. -/
theorem posDef_stinP3CommonDen_inl {M : Type*} [Finite M] [DecidableEq M] {K_s K_t : ℕ}
    {P_s P_t σ_sq : ℝ} (hPs : 0 ≤ P_s) (hPt : 0 ≤ P_t)
    (g_hat : Fin K_s → M → ℂ) (Ψ_sat : Fin K_s → Matrix M M ℂ)
    (z_hat : Fin K_t → M → ℂ) {Φ_sat : Fin K_t → Matrix M M ℂ}
    (hΦ : ∀ k, (Φ_sat k).PosSemidef) {ω : Fin K_t → ℝ} (hω : ∀ k, 0 < ω k) (k : Fin K_t) :
    (stinP3CommonDen P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω (Sum.inl k)).PosDef :=
  (posDef_ofReal_smul_one_local (hω k)).posSemidef_add
    (posSemidef_matCcBs K_s hPs hPt (z_hat k) (hΦ k))

/-- Every satellite `stinP3CommonDen (Sum.inr u)` matrix is strictly positive definite when
`0 < P_s` and `0 < σ_sq`. -/
theorem posDef_stinP3CommonDen_inr {M : Type*} [Finite M] [DecidableEq M] {K_s K_t : ℕ}
    {P_s P_t σ_sq : ℝ} (hPs : 0 < P_s) (hσ : 0 < σ_sq)
    (g_hat : Fin K_s → M → ℂ) {Ψ_sat : Fin K_s → Matrix M M ℂ}
    (hΨ : ∀ u, (Ψ_sat u).PosSemidef) (z_hat : Fin K_t → M → ℂ)
    (Φ_sat : Fin K_t → Matrix M M ℂ) (ω : Fin K_t → ℝ) (u : Fin K_s) :
    (stinP3CommonDen P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω (Sum.inr u)).PosDef :=
  posDef_matUcSat K_s hPs hσ (g_hat u) (hΨ u)

/-- Every `stinP3CommonNum` matrix is strictly positive definite when `0 < P_s, P_t, σ_sq` and
`0 < ω k`. -/
theorem posDef_stinP3CommonNum {M : Type*} [Finite M] [DecidableEq M] {K_s K_t : ℕ}
    {P_s P_t σ_sq : ℝ} (hPs : 0 < P_s) (hPt : 0 < P_t) (hσ : 0 < σ_sq)
    (g_hat : Fin K_s → M → ℂ) {Ψ_sat : Fin K_s → Matrix M M ℂ}
    (hΨ : ∀ u, (Ψ_sat u).PosSemidef) (z_hat : Fin K_t → M → ℂ)
    {Φ_sat : Fin K_t → Matrix M M ℂ} (hΦ : ∀ k, (Φ_sat k).PosSemidef) {ω : Fin K_t → ℝ}
    (hω : ∀ k, 0 < ω k) (x : Fin K_t ⊕ Fin K_s) :
    (stinP3CommonNum P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω x).PosDef := by
  rcases x with k | u
  · have hsum : (matScBs K_s P_s P_t (z_hat k) +
        (matCcBs K_s P_s P_t (z_hat k) (Φ_sat k) +
          (ω k : ℂ) • (1 : Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ))).PosDef :=
      Matrix.PosDef.posSemidef_add (posSemidef_matScBs K_s hPs.le hPt.le (z_hat k))
        ((posDef_ofReal_smul_one_local (hω k)).posSemidef_add
          (posSemidef_matCcBs K_s hPs.le hPt.le (z_hat k) (hΦ k)))
    simpa [stinP3CommonNum_def, add_assoc] using hsum
  · exact Matrix.PosDef.posSemidef_add (posSemidef_matScSat K_s (g_hat u))
      (posDef_matUcSat K_s hPs hσ (g_hat u) (hΨ u))

/-- Every `stinP3PrivNum` matrix is strictly positive definite when `0 < P_s`, `0 < σ_sq`, and
`Ψ_sat u` is PSD. -/
theorem posDef_stinP3PrivNum {M : Type*} [Finite M] [DecidableEq M] {K_s : ℕ}
    {P_s σ_sq : ℝ} (hPs : 0 < P_s) (hσ : 0 < σ_sq) (g_hat : Fin K_s → M → ℂ)
    {Ψ_sat : Fin K_s → Matrix M M ℂ} (hΨ : ∀ u, (Ψ_sat u).PosSemidef) (u : Fin K_s) :
    (stinP3PrivNum P_s σ_sq g_hat Ψ_sat u).PosDef :=
  Matrix.PosDef.posSemidef_add (posSemidef_matSpSat (g_hat u) u)
    (posDef_matUpSat hPs hσ (g_hat u) (hΨ u) u)

/-- Every `stinP3PrivDen` matrix is strictly positive definite when `0 < P_s`, `0 < σ_sq`, and
`Ψ_sat u` is PSD. -/
theorem posDef_stinP3PrivDen {M : Type*} [Finite M] [DecidableEq M] {K_s : ℕ}
    {P_s σ_sq : ℝ} (hPs : 0 < P_s) (hσ : 0 < σ_sq) (g_hat : Fin K_s → M → ℂ)
    {Ψ_sat : Fin K_s → Matrix M M ℂ} (hΨ : ∀ u, (Ψ_sat u).PosSemidef) (u : Fin K_s) :
    (stinP3PrivDen P_s σ_sq g_hat Ψ_sat u).PosDef :=
  posDef_matUpSat hPs hσ (g_hat u) (hΨ u) u

/-- Every leakage matrix `stinP3LeakMat` is strictly positive definite when `0 < ε j`. -/
theorem posDef_stinP3LeakMat {M : Type*} [Finite M] [DecidableEq M] {K_t : ℕ} (K_s : ℕ)
    {P_s P_t : ℝ} (hPs : 0 ≤ P_s) (hPt : 0 ≤ P_t) (z_hat : Fin K_t → M → ℂ)
    {Φ_sat : Fin K_t → Matrix M M ℂ} (hΦ : ∀ j, (Φ_sat j).PosSemidef) {ε : Fin K_t → ℝ}
    (hε : ∀ j, 0 < ε j) (j : Fin K_t) :
    (stinP3LeakMat K_s P_s P_t z_hat Φ_sat ε j).PosDef :=
  (posDef_ofReal_smul_one_local (hε j)).posSemidef_add
    (posSemidef_matCpBs K_s hPs hPt (z_hat j) (hΦ j))

/-- Every `stinP3BsNum` matrix is positive semidefinite. -/
theorem posSemidef_stinP3BsNum {N : Type*} [Finite N] {K_t : ℕ}
    (h_hat : Fin K_t → N → ℂ) (k : Fin K_t) : (stinP3BsNum h_hat k).PosSemidef :=
  posSemidef_matSpBs (h_hat k) k

/-- Every `stinP3BsDen` matrix is strictly positive definite when `0 < P_t`, `0 < σ_sq`, and
`Φ_bs k` is PSD. -/
theorem posDef_stinP3BsDen {N : Type*} [Finite N] [DecidableEq N] {K_t : ℕ}
    {P_t σ_sq : ℝ} (hPt : 0 < P_t) (hσ : 0 < σ_sq) (h_hat : Fin K_t → N → ℂ)
    {Φ_bs : Fin K_t → Matrix N N ℂ} (hΦ : ∀ k, (Φ_bs k).PosSemidef) (k : Fin K_t) :
    (stinP3BsDen P_t σ_sq h_hat Φ_bs k).PosDef :=
  posDef_matUpBs hPt hσ (h_hat k) (hΦ k) k

/-! ### 2. Concrete Problem `P₃` Objectives and `P₃ → P₂` Convergence -/

/-- Concrete smoothed Stage-1 satellite objective `f₁(f̄)` of Problem `P₃` on the `K^{sat}`
common-decoder set `commonDecoderFinset K_t_int` (Section IV-A, Eq. `\label{opt_prob_leak}`,
line 656, and Eq. `\label{lag_func}`, line 670). -/
noncomputable def stinSatObjP3 {M : Type*} [Fintype M] [DecidableEq M] {K_s K_t : ℕ}
    (K_t_int : Finset (Fin K_t)) (P_s P_t σ_sq μ ε_hat : ℝ) (ε ω : Fin K_t → ℝ)
    (g_hat : Fin K_s → M → ℂ) (Ψ_sat : Fin K_s → Matrix M M ℂ)
    (z_hat : Fin K_t → M → ℂ) (Φ_sat : Fin K_t → Matrix M M ℂ)
    (f_bar : Fin (K_s + 1) × M → ℂ) : ℝ :=
  stinSatObjective (commonDecoderFinset (K_s := K_s) K_t_int)
    (stinP3CommonNum P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω)
    (stinP3CommonDen P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω) μ ε_hat Finset.univ
    (stinP3PrivNum P_s σ_sq g_hat Ψ_sat) (stinP3PrivDen P_s σ_sq g_hat Ψ_sat) Finset.univ
    (stinP3LeakMat K_s P_s P_t z_hat Φ_sat ε) f_bar

/-- Definitional unfolding of `stinSatObjP3`. -/
theorem stinSatObjP3_def {M : Type*} [Fintype M] [DecidableEq M] {K_s K_t : ℕ}
    (K_t_int : Finset (Fin K_t)) (P_s P_t σ_sq μ ε_hat : ℝ) (ε ω : Fin K_t → ℝ)
    (g_hat : Fin K_s → M → ℂ) (Ψ_sat : Fin K_s → Matrix M M ℂ)
    (z_hat : Fin K_t → M → ℂ) (Φ_sat : Fin K_t → Matrix M M ℂ)
    (f_bar : Fin (K_s + 1) × M → ℂ) :
    stinSatObjP3 K_t_int P_s P_t σ_sq μ ε_hat ε ω g_hat Ψ_sat z_hat Φ_sat f_bar =
      stinSatObjective (commonDecoderFinset (K_s := K_s) K_t_int)
        (stinP3CommonNum P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω)
        (stinP3CommonDen P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω) μ ε_hat Finset.univ
        (stinP3PrivNum P_s σ_sq g_hat Ψ_sat) (stinP3PrivDen P_s σ_sq g_hat Ψ_sat) Finset.univ
        (stinP3LeakMat K_s P_s P_t z_hat Φ_sat ε) f_bar := by rfl

/-- Concrete Stage-2 BS objective `f₂(v̄)` of Problem `P₃`
(Section IV-B, Eq. `\label{lag_func}`, line 670). -/
noncomputable def stinBsObjP3 {N : Type*} [Fintype N] [DecidableEq N] {K_t : ℕ}
    (P_t σ_sq : ℝ) (h_hat : Fin K_t → N → ℂ) (Φ_bs : Fin K_t → Matrix N N ℂ)
    (v_bar : Fin K_t × N → ℂ) : ℝ :=
  sumLogRayleigh Finset.univ (stinP3BsNum h_hat) (stinP3BsDen P_t σ_sq h_hat Φ_bs) v_bar

/-- Definitional unfolding of `stinBsObjP3`. -/
theorem stinBsObjP3_def {N : Type*} [Fintype N] [DecidableEq N] {K_t : ℕ}
    (P_t σ_sq : ℝ) (h_hat : Fin K_t → N → ℂ) (Φ_bs : Fin K_t → Matrix N N ℂ)
    (v_bar : Fin K_t × N → ℂ) :
    stinBsObjP3 P_t σ_sq h_hat Φ_bs v_bar =
      sumLogRayleigh Finset.univ (stinP3BsNum h_hat) (stinP3BsDen P_t σ_sq h_hat Φ_bs) v_bar := by
  rfl

/-- Concrete full smoothed Problem `P₃` objective `f(f̄, v̄) = f₁(f̄) + f₂(v̄)`
(Section IV-A, Eq. `\label{opt_prob_leak}`, line 656, and Eq. `\label{lag_func}`, line 670). -/
noncomputable def stinProblemP3Obj {M N : Type*} [Fintype M] [DecidableEq M]
    [Fintype N] [DecidableEq N] {K_s K_t : ℕ} (K_t_int : Finset (Fin K_t))
    (P_s P_t σ_sq μ ε_hat : ℝ) (ε ω : Fin K_t → ℝ)
    (g_hat : Fin K_s → M → ℂ) (Ψ_sat : Fin K_s → Matrix M M ℂ)
    (z_hat : Fin K_t → M → ℂ) (Φ_sat : Fin K_t → Matrix M M ℂ)
    (h_hat : Fin K_t → N → ℂ) (Φ_bs : Fin K_t → Matrix N N ℂ)
    (f_bar : Fin (K_s + 1) × M → ℂ) (v_bar : Fin K_t × N → ℂ) : ℝ :=
  stinSatObjP3 K_t_int P_s P_t σ_sq μ ε_hat ε ω g_hat Ψ_sat z_hat Φ_sat f_bar +
    stinBsObjP3 P_t σ_sq h_hat Φ_bs v_bar

/-- Definitional unfolding of `stinProblemP3Obj`. -/
theorem stinProblemP3Obj_def {M N : Type*} [Fintype M] [DecidableEq M]
    [Fintype N] [DecidableEq N] {K_s K_t : ℕ} (K_t_int : Finset (Fin K_t))
    (P_s P_t σ_sq μ ε_hat : ℝ) (ε ω : Fin K_t → ℝ)
    (g_hat : Fin K_s → M → ℂ) (Ψ_sat : Fin K_s → Matrix M M ℂ)
    (z_hat : Fin K_t → M → ℂ) (Φ_sat : Fin K_t → Matrix M M ℂ)
    (h_hat : Fin K_t → N → ℂ) (Φ_bs : Fin K_t → Matrix N N ℂ)
    (f_bar : Fin (K_s + 1) × M → ℂ) (v_bar : Fin K_t × N → ℂ) :
    stinProblemP3Obj K_t_int P_s P_t σ_sq μ ε_hat ε ω g_hat Ψ_sat z_hat Φ_sat h_hat Φ_bs
        f_bar v_bar =
      stinSatObjP3 K_t_int P_s P_t σ_sq μ ε_hat ε ω g_hat Ψ_sat z_hat Φ_sat f_bar +
        stinBsObjP3 P_t σ_sq h_hat Φ_bs v_bar := by rfl

/-- Exact equality between Stage-2 objective `stinBsObjP3` and `distributedBsObjP2`. -/
theorem stinBsObjP3_eq_distributedBsObjP2 {N : Type*} [Fintype N] [DecidableEq N] {K_t : ℕ}
    (P_t σ_sq : ℝ) (h_hat : Fin K_t → N → ℂ) (Φ_bs : Fin K_t → Matrix N N ℂ)
    (v_bar : Fin K_t × N → ℂ) :
    stinBsObjP3 P_t σ_sq h_hat Φ_bs v_bar = distributedBsObjP2 P_t σ_sq h_hat Φ_bs v_bar := by
  rw [stinBsObjP3_def, sumLogRayleigh_def, distributedBsObjP2_def]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [decoupledGammaPrivateTu_def, stinP3BsNum_def, stinP3BsDen_def]

private lemma stinSatObjP3_eq_lse_add_decoupledPrivate {M : Type*} [Fintype M] [DecidableEq M]
    {K_s K_t : ℕ} (hKs : 0 < K_s) (K_t_int : Finset (Fin K_t))
    {P_s P_t σ_sq : ℝ} (hPs : 0 < P_s) (hPt : 0 < P_t) (hσ : 0 < σ_sq)
    (μ ε_hat : ℝ) {ε : Fin K_t → ℝ} (hε : ∀ j, 0 < ε j) (ω : Fin K_t → ℝ)
    (g_hat : Fin K_s → M → ℂ) {Ψ_sat : Fin K_s → Matrix M M ℂ}
    (hΨ : ∀ u, (Ψ_sat u).PosSemidef) (z_hat : Fin K_t → M → ℂ)
    {Φ_sat : Fin K_t → Matrix M M ℂ} (hΦ : ∀ j, (Φ_sat j).PosSemidef)
    {f_bar : Fin (K_s + 1) × M → ℂ} (hf : f_bar ≠ 0) :
    stinSatObjP3 K_t_int P_s P_t σ_sq μ ε_hat ε ω g_hat Ψ_sat z_hat Φ_sat f_bar =
      lseMin (commonDecoderFinset (K_s := K_s) K_t_int) μ
          (Sum.elim
            (fun k ↦ decoupledGammaCommonTu P_s P_t (ω k) (z_hat k) (Φ_sat k) f_bar)
            (fun u ↦ stackedRateCommonSu P_s σ_sq (g_hat u) (Ψ_sat u) f_bar)) +
        ∑ u : Fin K_s,
          decoupledGammaPrivateSu P_s P_t σ_sq ε_hat ε
            (g_hat u) (Ψ_sat u) z_hat Φ_sat f_bar u := by
  have hKs_pos : (0 : ℝ) < (K_s : ℝ) := Nat.cast_pos.mpr hKs
  have hNum_pos : ∀ u : Fin K_s,
      0 < hermitianQuadForm (stinP3PrivNum P_s σ_sq g_hat Ψ_sat u) f_bar :=
    fun u ↦ hermitianQuadForm_pos_of_posDef (posDef_stinP3PrivNum hPs hσ g_hat hΨ u) hf
  have hDen_pos : ∀ u : Fin K_s,
      0 < hermitianQuadForm (stinP3PrivDen P_s σ_sq g_hat Ψ_sat u) f_bar :=
    fun u ↦ hermitianQuadForm_pos_of_posDef (posDef_stinP3PrivDen hPs hσ g_hat hΨ u) hf
  have hL_pos : ∀ j : Fin K_t,
      0 < hermitianQuadForm (stinP3LeakMat K_s P_s P_t z_hat Φ_sat ε j) f_bar :=
    fun j ↦ hermitianQuadForm_pos_of_posDef
      (posDef_stinP3LeakMat K_s hPs.le hPt.le z_hat hΦ hε j) hf
  let P_leak : ℝ := ∏ j : Fin K_t,
    hermitianQuadForm (stinP3LeakMat K_s P_s P_t z_hat Φ_sat ε j) f_bar
  have hP_pos : 0 < P_leak := Finset.prod_pos fun j _ ↦ hL_pos j
  have hP_rpow_pos : 0 < P_leak ^ (1 / (K_s : ℝ)) := Real.rpow_pos_of_pos hP_pos _
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (ε_hat / (K_s : ℝ)) := by positivity
  have hlogP : Real.logb 2 P_leak =
      ∑ j : Fin K_t, Real.logb 2
        (hermitianQuadForm (stinP3LeakMat K_s P_s P_t z_hat Φ_sat ε j) f_bar) := by
    simp only [P_leak, Real.logb]
    rw [Real.log_prod fun j _ ↦ (hL_pos j).ne', Finset.sum_div]
  have hterm : ∀ u : Fin K_s,
      decoupledGammaPrivateSu P_s P_t σ_sq ε_hat ε (g_hat u) (Ψ_sat u) z_hat Φ_sat f_bar u =
        ε_hat / (K_s : ℝ) +
          logRayleighQuotient (stinP3PrivNum P_s σ_sq g_hat Ψ_sat u)
            (stinP3PrivDen P_s σ_sq g_hat Ψ_sat u) f_bar -
          (1 / (K_s : ℝ)) * ∑ j : Fin K_t, Real.logb 2
            (hermitianQuadForm (stinP3LeakMat K_s P_s P_t z_hat Φ_sat ε j) f_bar) := by
    intro u
    rw [decoupledGammaPrivateSu_def, logRayleighQuotient_def]
    change Real.logb 2 (((2 : ℝ) ^ (ε_hat / (K_s : ℝ)) *
        hermitianQuadForm (stinP3PrivNum P_s σ_sq g_hat Ψ_sat u) f_bar) /
      (hermitianQuadForm (stinP3PrivDen P_s σ_sq g_hat Ψ_sat u) f_bar *
        P_leak ^ (1 / (K_s : ℝ)))) = _
    rw [Real.logb_div (mul_pos h2pos (hNum_pos u)).ne' (mul_pos (hDen_pos u) hP_rpow_pos).ne',
      Real.logb_mul h2pos.ne' (hNum_pos u).ne',
      Real.logb_mul (hDen_pos u).ne' hP_rpow_pos.ne',
      Real.logb_rpow zero_lt_two one_lt_two.ne', Real.logb_rpow_eq_mul_logb_of_pos hP_pos,
      Real.logb_div (hNum_pos u).ne' (hDen_pos u).ne', hlogP]
    ring
  have hlse_eq :
      (fun x : Fin K_t ⊕ Fin K_s ↦
        logRayleighQuotient (stinP3CommonNum P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω x)
          (stinP3CommonDen P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω x) f_bar) =
      Sum.elim
        (fun k ↦ decoupledGammaCommonTu P_s P_t (ω k) (z_hat k) (Φ_sat k) f_bar)
        (fun u ↦ stackedRateCommonSu P_s σ_sq (g_hat u) (Ψ_sat u) f_bar) := by
    ext x
    rcases x with k | u
    · simp [stinP3CommonNum_def, stinP3CommonDen_def, decoupledGammaCommonTu_def]
    · simp [stinP3CommonNum_def, stinP3CommonDen_def, stackedRateCommonSu_def]
  rw [stinSatObjP3_def, stinSatObjective_def, leakageObjective_def, stinSatHom_def,
    sumLogRayleigh_def, hlse_eq]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hKs_pos.ne']
  have hcancel : (K_s : ℝ) * ((1 / (K_s : ℝ)) * ∑ j : Fin K_t, Real.logb 2
      (hermitianQuadForm (stinP3LeakMat K_s P_s P_t z_hat Φ_sat ε j) f_bar)) =
      ∑ j : Fin K_t, Real.logb 2
        (hermitianQuadForm (stinP3LeakMat K_s P_s P_t z_hat Φ_sat ε j) f_bar) := by
    rw [← mul_assoc, mul_one_div_cancel hKs_pos.ne', one_mul]
  rw [hcancel]
  ring

/-- `P₃` satellite objective upper-bounds `P₂` satellite objective for all `μ > 0`
(Section IV-A, Eqs. (56)–(57)). -/
theorem distributedSatObjP2_le_stinSatObjP3 {M : Type*} [Fintype M] [DecidableEq M] {K_s K_t : ℕ}
    (hKs : 0 < K_s) (K_t_int : Finset (Fin K_t))
    (hDec : (commonDecoderFinset (K_s := K_s) K_t_int).Nonempty)
    {P_s P_t σ_sq μ : ℝ} (hPs : 0 < P_s) (hPt : 0 < P_t) (hσ : 0 < σ_sq) (hμ : 0 < μ)
    (ε_hat : ℝ) {ε : Fin K_t → ℝ} (hε : ∀ j, 0 < ε j) (ω : Fin K_t → ℝ)
    (g_hat : Fin K_s → M → ℂ) {Ψ_sat : Fin K_s → Matrix M M ℂ}
    (hΨ : ∀ u, (Ψ_sat u).PosSemidef) (z_hat : Fin K_t → M → ℂ)
    {Φ_sat : Fin K_t → Matrix M M ℂ} (hΦ : ∀ j, (Φ_sat j).PosSemidef)
    {f_bar : Fin (K_s + 1) × M → ℂ} (hf : f_bar ≠ 0) :
    distributedSatObjP2 K_t_int hDec P_s P_t σ_sq ε_hat ε ω g_hat Ψ_sat z_hat Φ_sat f_bar ≤
      stinSatObjP3 K_t_int P_s P_t σ_sq μ ε_hat ε ω g_hat Ψ_sat z_hat Φ_sat f_bar := by
  rw [stinSatObjP3_eq_lse_add_decoupledPrivate hKs K_t_int hPs hPt hσ μ ε_hat hε ω g_hat hΨ
    z_hat hΦ hf, distributedSatObjP2_def]
  exact add_le_add (inf'_le_lseMin hDec hμ _) le_rfl

/-- Uniform LSE approximation gap `|f₁^{P₃}(f̄) - f₁^{P₂}(f̄)| ≤ μ * log K^{sat}`
(Section IV-A, Eqs. (56)–(57)). -/
theorem abs_stinSatObjP3_sub_distributedSatObjP2_le {M : Type*} [Fintype M] [DecidableEq M]
    {K_s K_t : ℕ} (hKs : 0 < K_s) (K_t_int : Finset (Fin K_t))
    (hDec : (commonDecoderFinset (K_s := K_s) K_t_int).Nonempty)
    {P_s P_t σ_sq μ : ℝ} (hPs : 0 < P_s) (hPt : 0 < P_t) (hσ : 0 < σ_sq) (hμ : 0 < μ)
    (ε_hat : ℝ) {ε : Fin K_t → ℝ} (hε : ∀ j, 0 < ε j) (ω : Fin K_t → ℝ)
    (g_hat : Fin K_s → M → ℂ) {Ψ_sat : Fin K_s → Matrix M M ℂ}
    (hΨ : ∀ u, (Ψ_sat u).PosSemidef) (z_hat : Fin K_t → M → ℂ)
    {Φ_sat : Fin K_t → Matrix M M ℂ} (hΦ : ∀ j, (Φ_sat j).PosSemidef)
    {f_bar : Fin (K_s + 1) × M → ℂ} (hf : f_bar ≠ 0) :
    |stinSatObjP3 K_t_int P_s P_t σ_sq μ ε_hat ε ω g_hat Ψ_sat z_hat Φ_sat f_bar -
        distributedSatObjP2 K_t_int hDec P_s P_t σ_sq ε_hat ε ω g_hat Ψ_sat z_hat Φ_sat f_bar| ≤
      μ * Real.log (satCoverageUsers K_t_int K_s : ℝ) := by
  rw [stinSatObjP3_eq_lse_add_decoupledPrivate hKs K_t_int hPs hPt hσ μ ε_hat hε ω g_hat hΨ
    z_hat hΦ hf, distributedSatObjP2_def, add_sub_add_right_eq_sub,
    ← commonDecoderFinset_card K_t_int]
  exact abs_lseMin_sub_inf'_le hDec hμ _

/-- Uniform LSE approximation gap `|f^{P₃}(f̄, v̄) - f^{P₂}(f̄, v̄)| ≤ μ * log K^{sat}` for the full
Problem `P₃` objective. -/
theorem abs_stinProblemP3Obj_sub_distributedObjP2_le {M N : Type*} [Fintype M] [DecidableEq M]
    [Fintype N] [DecidableEq N] {K_s K_t : ℕ} (hKs : 0 < K_s) (K_t_int : Finset (Fin K_t))
    (hDec : (commonDecoderFinset (K_s := K_s) K_t_int).Nonempty)
    {P_s P_t σ_sq μ : ℝ} (hPs : 0 < P_s) (hPt : 0 < P_t) (hσ : 0 < σ_sq) (hμ : 0 < μ)
    (ε_hat : ℝ) {ε : Fin K_t → ℝ} (hε : ∀ j, 0 < ε j) (ω : Fin K_t → ℝ)
    (g_hat : Fin K_s → M → ℂ) {Ψ_sat : Fin K_s → Matrix M M ℂ}
    (hΨ : ∀ u, (Ψ_sat u).PosSemidef) (z_hat : Fin K_t → M → ℂ)
    {Φ_sat : Fin K_t → Matrix M M ℂ} (hΦ : ∀ j, (Φ_sat j).PosSemidef)
    (h_hat : Fin K_t → N → ℂ) (Φ_bs : Fin K_t → Matrix N N ℂ)
    {f_bar : Fin (K_s + 1) × M → ℂ} (hf : f_bar ≠ 0) (v_bar : Fin K_t × N → ℂ) :
    |stinProblemP3Obj K_t_int P_s P_t σ_sq μ ε_hat ε ω g_hat Ψ_sat z_hat Φ_sat h_hat Φ_bs
          f_bar v_bar -
        distributedObjP2 K_t_int hDec P_s P_t σ_sq ε_hat ε ω g_hat Ψ_sat z_hat Φ_sat h_hat Φ_bs
          f_bar v_bar| ≤
      μ * Real.log (satCoverageUsers K_t_int K_s : ℝ) := by
  rw [stinProblemP3Obj_def, distributedObjP2_eq_add, stinBsObjP3_eq_distributedBsObjP2,
    add_sub_add_right_eq_sub]
  exact abs_stinSatObjP3_sub_distributedSatObjP2_le hKs K_t_int hDec hPs hPt hσ hμ ε_hat hε ω
    g_hat hΨ z_hat hΦ hf

/-- Monotonicity of `stinSatObjP3` wrt `μ` for `0 < μ₁ ≤ μ₂`. -/
theorem stinSatObjP3_monotone_mu {M : Type*} [Fintype M] [DecidableEq M] {K_s K_t : ℕ}
    (hKs : 0 < K_s) (K_t_int : Finset (Fin K_t))
    {P_s P_t σ_sq μ₁ μ₂ : ℝ} (hPs : 0 < P_s) (hPt : 0 < P_t) (hσ : 0 < σ_sq)
    (hμ₁ : 0 < μ₁) (hμ : μ₁ ≤ μ₂) (ε_hat : ℝ) {ε : Fin K_t → ℝ} (hε : ∀ j, 0 < ε j)
    (ω : Fin K_t → ℝ) (g_hat : Fin K_s → M → ℂ) {Ψ_sat : Fin K_s → Matrix M M ℂ}
    (hΨ : ∀ u, (Ψ_sat u).PosSemidef) (z_hat : Fin K_t → M → ℂ)
    {Φ_sat : Fin K_t → Matrix M M ℂ} (hΦ : ∀ j, (Φ_sat j).PosSemidef)
    {f_bar : Fin (K_s + 1) × M → ℂ} (hf : f_bar ≠ 0) :
    stinSatObjP3 K_t_int P_s P_t σ_sq μ₁ ε_hat ε ω g_hat Ψ_sat z_hat Φ_sat f_bar ≤
      stinSatObjP3 K_t_int P_s P_t σ_sq μ₂ ε_hat ε ω g_hat Ψ_sat z_hat Φ_sat f_bar := by
  have hDec : (commonDecoderFinset (K_s := K_s) K_t_int).Nonempty := by
    rw [commonDecoderFinset_def]
    exact ⟨Sum.inr ⟨0, hKs⟩, Finset.mem_union_right _
      (Finset.mem_map.mpr ⟨⟨0, hKs⟩, Finset.mem_univ _, rfl⟩)⟩
  rw [stinSatObjP3_eq_lse_add_decoupledPrivate hKs K_t_int hPs hPt hσ μ₁ ε_hat hε ω g_hat hΨ
    z_hat hΦ hf,
    stinSatObjP3_eq_lse_add_decoupledPrivate hKs K_t_int hPs hPt hσ μ₂ ε_hat hε ω g_hat hΨ
    z_hat hΦ hf]
  exact add_le_add (lseMin_monotone_mu hDec hμ₁ hμ _) le_rfl

/-- Exact `μ → 0⁺` convergence `stinSatObjP3 → distributedSatObjP2`. -/
theorem tendsto_stinSatObjP3_zero {M : Type*} [Fintype M] [DecidableEq M] {K_s K_t : ℕ}
    (hKs : 0 < K_s) (K_t_int : Finset (Fin K_t))
    (hDec : (commonDecoderFinset (K_s := K_s) K_t_int).Nonempty)
    {P_s P_t σ_sq : ℝ} (hPs : 0 < P_s) (hPt : 0 < P_t) (hσ : 0 < σ_sq)
    (ε_hat : ℝ) {ε : Fin K_t → ℝ} (hε : ∀ j, 0 < ε j) (ω : Fin K_t → ℝ)
    (g_hat : Fin K_s → M → ℂ) {Ψ_sat : Fin K_s → Matrix M M ℂ}
    (hΨ : ∀ u, (Ψ_sat u).PosSemidef) (z_hat : Fin K_t → M → ℂ)
    {Φ_sat : Fin K_t → Matrix M M ℂ} (hΦ : ∀ j, (Φ_sat j).PosSemidef)
    {f_bar : Fin (K_s + 1) × M → ℂ} (hf : f_bar ≠ 0) :
    Tendsto
      (fun μ ↦ stinSatObjP3 K_t_int P_s P_t σ_sq μ ε_hat ε ω g_hat Ψ_sat z_hat Φ_sat f_bar)
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (distributedSatObjP2 K_t_int hDec P_s P_t σ_sq ε_hat ε ω g_hat Ψ_sat z_hat Φ_sat
        f_bar)) := by
  have heq : ∀ μ,
      stinSatObjP3 K_t_int P_s P_t σ_sq μ ε_hat ε ω g_hat Ψ_sat z_hat Φ_sat f_bar = _ :=
    fun μ ↦ stinSatObjP3_eq_lse_add_decoupledPrivate hKs K_t_int hPs hPt hσ μ ε_hat hε ω
      g_hat hΨ z_hat hΦ hf
  simp_rw [heq]
  rw [distributedSatObjP2_def]
  exact (tendsto_lseMin_zero hDec _).add_const _

/-- Exact `μ → 0⁺` convergence `stinProblemP3Obj → distributedObjP2`. -/
theorem tendsto_stinProblemP3Obj_zero {M N : Type*} [Fintype M] [DecidableEq M]
    [Fintype N] [DecidableEq N] {K_s K_t : ℕ} (hKs : 0 < K_s) (K_t_int : Finset (Fin K_t))
    (hDec : (commonDecoderFinset (K_s := K_s) K_t_int).Nonempty)
    {P_s P_t σ_sq : ℝ} (hPs : 0 < P_s) (hPt : 0 < P_t) (hσ : 0 < σ_sq)
    (ε_hat : ℝ) {ε : Fin K_t → ℝ} (hε : ∀ j, 0 < ε j) (ω : Fin K_t → ℝ)
    (g_hat : Fin K_s → M → ℂ) {Ψ_sat : Fin K_s → Matrix M M ℂ}
    (hΨ : ∀ u, (Ψ_sat u).PosSemidef) (z_hat : Fin K_t → M → ℂ)
    {Φ_sat : Fin K_t → Matrix M M ℂ} (hΦ : ∀ j, (Φ_sat j).PosSemidef)
    (h_hat : Fin K_t → N → ℂ) (Φ_bs : Fin K_t → Matrix N N ℂ)
    {f_bar : Fin (K_s + 1) × M → ℂ} (hf : f_bar ≠ 0) (v_bar : Fin K_t × N → ℂ) :
    Tendsto
      (fun μ ↦ stinProblemP3Obj K_t_int P_s P_t σ_sq μ ε_hat ε ω g_hat Ψ_sat z_hat Φ_sat
        h_hat Φ_bs f_bar v_bar)
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (distributedObjP2 K_t_int hDec P_s P_t σ_sq ε_hat ε ω g_hat Ψ_sat z_hat Φ_sat
        h_hat Φ_bs f_bar v_bar)) := by
  simp_rw [stinProblemP3Obj_def, distributedObjP2_eq_add, stinBsObjP3_eq_distributedBsObjP2]
  exact (tendsto_stinSatObjP3_zero hKs K_t_int hDec hPs hPt hσ ε_hat hε ω g_hat hΨ z_hat hΦ
    hf).add_const _

end Papers.arxiv_2309_06325
