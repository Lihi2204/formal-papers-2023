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

public import Papers.arxiv_2309_06325.ProblemP3Kkt

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Positivity
import Papers.arxiv_2309_06325.SignalAndRates

/-!
# Concrete Lemma 1 Source Discrepancy Disproofs for Problem `P₃` (`arXiv:2309.06325v4`)

Concrete radial-nonvanishing theorems and explicit standard-Lean-axioms counterexamples refuting
printed Lemma 1 and Appendix A discrepancies on Problem `P₃` (Section IV-B and Appendix A of
`arXiv:2309.06325v4`).

## Main declarations

- **Radial derivative & nonvanishing**: `fderiv_stinSatObjP3_radial`,
  `fderiv_stinSatObjP3_ne_zero`, `fderiv_stinProblemP3Obj_sat_ne_zero`
- **Omitted-`K_t I` / omitted-leakage operators & collinearity criterion**:
  `stinP3MatAOmittedKI`, `stinP3MatBOmittedLeakage`, `posDef_stinP3MatBOmittedLeakage`,
  `stinP3Sat_omitted_leakage_iff_collinear`
- **Concrete Lemma 1 disproof witnesses**: `counterexample_lemma1_L_deriv_and_epsHat`,
  `counterexample_lemma1_omitted_KI_and_leakage`

## Source correspondence

In `main.tex` (`arXiv:2309.06325v4`):
- Section IV-B, Lemma 1 (lines 920–968): Eqs. (46)–(48) (lines 928–942).
- Appendix A (lines 1284–1335): Eqs. (53), (56), (57) (unconstrained stationarity and `L(f̄)`
  derivative terms, lines 1288–1310).

## Formalization Notes

- `fderiv_stinSatObjP3_ne_zero` and `fderiv_stinProblemP3Obj_sat_ne_zero` prove `∂f₁ / ∂f̄ ≠ 0`
  everywhere for `K_t > 0`, refuting Appendix A's unconstrained stationarity at Eq. (53)
  (line 1288) and Eq. (57) (lines 1307–1309).
- `counterexample_lemma1_L_deriv_and_epsHat` refutes `L(f̄)`-divided private-SU terms,
  `+ L(f̄) / (∇L · f̄)`, and missing `2 ^ ε_hat` in Eqs. (46)–(48) and Appendix A Eqs. (56)–(57).
- `stinP3Sat_omitted_leakage_iff_collinear` and `counterexample_lemma1_omitted_KI_and_leakage`
  refute omitting `+ K_t I` in `A(f̄)` (Eq. (47)) and the leakage sum in `B(f̄)` (Eq. (48))
  even at an exact concrete sphere-KKT stationary point.
-/

public section

namespace Papers.arxiv_2309_06325

open Filter Finset Matrix
open scoped ComplexOrder Topology

/-! ### 1. Radial Derivative Nonvanishing for Concrete Problem `P₃` -/

private lemma stinSatHom_smul_p3 {M : Type*} [Fintype M] [DecidableEq M] {K_s K_t : ℕ}
    (K_t_int : Finset (Fin K_t)) (P_s P_t σ_sq μ ε_hat : ℝ) (ω : Fin K_t → ℝ)
    (g_hat : Fin K_s → M → ℂ) (Ψ_sat : Fin K_s → Matrix M M ℂ)
    (z_hat : Fin K_t → M → ℂ) (Φ_sat : Fin K_t → Matrix M M ℂ)
    (f_bar : Fin (K_s + 1) × M → ℂ) {c : ℂ} (hc : c ≠ 0) :
    stinSatHom (commonDecoderFinset (K_s := K_s) K_t_int)
        (stinP3CommonNum P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω)
        (stinP3CommonDen P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω) μ ε_hat Finset.univ
        (stinP3PrivNum P_s σ_sq g_hat Ψ_sat) (stinP3PrivDen P_s σ_sq g_hat Ψ_sat)
        (c • f_bar) =
      stinSatHom (commonDecoderFinset (K_s := K_s) K_t_int)
        (stinP3CommonNum P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω)
        (stinP3CommonDen P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω) μ ε_hat Finset.univ
        (stinP3PrivNum P_s σ_sq g_hat Ψ_sat) (stinP3PrivDen P_s σ_sq g_hat Ψ_sat) f_bar := by
  rw [stinSatHom_def, stinSatHom_def, sumLogRayleigh_smul _ _ _ f_bar hc]
  congr 2
  exact congrArg (lseMin _ μ) (funext fun k ↦ logRayleighQuotient_smul _ _ f_bar hc)

private lemma differentiableAt_stinSatHom_p3 {M : Type*} [Fintype M] [DecidableEq M]
    {K_s K_t : ℕ} (K_t_int : Finset (Fin K_t))
    (hDec : (commonDecoderFinset (K_s := K_s) K_t_int).Nonempty)
    {P_s P_t σ_sq μ : ℝ} (hPs : 0 < P_s) (hPt : 0 < P_t) (hσ : 0 < σ_sq) (hμ : μ ≠ 0)
    (ε_hat : ℝ) {ω : Fin K_t → ℝ} (hω : ∀ k, 0 < ω k)
    (g_hat : Fin K_s → M → ℂ) {Ψ_sat : Fin K_s → Matrix M M ℂ}
    (hΨ : ∀ u, (Ψ_sat u).PosSemidef) (z_hat : Fin K_t → M → ℂ)
    {Φ_sat : Fin K_t → Matrix M M ℂ} (hΦ : ∀ j, (Φ_sat j).PosSemidef)
    {f_bar : Fin (K_s + 1) × M → ℂ} (hf : f_bar ≠ 0) :
    DifferentiableAt ℝ (stinSatHom (commonDecoderFinset (K_s := K_s) K_t_int)
      (stinP3CommonNum P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω)
      (stinP3CommonDen P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω) μ ε_hat Finset.univ
      (stinP3PrivNum P_s σ_sq g_hat Ψ_sat) (stinP3PrivDen P_s σ_sq g_hat Ψ_sat)) f_bar := by
  have h1 := hasFDerivAt_lseMin_comp hDec hμ fun x _ ↦
    hasFDerivAt_logRayleighQuotient
      (isHermitian_stinP3CommonNum P_s P_t σ_sq g_hat (fun u ↦ (hΨ u).isHermitian) z_hat
        (fun j ↦ (hΦ j).isHermitian) ω x)
      (isHermitian_stinP3CommonDen P_s P_t σ_sq g_hat (fun u ↦ (hΨ u).isHermitian) z_hat
        (fun j ↦ (hΦ j).isHermitian) ω x)
      (hermitianQuadForm_pos_of_posDef
        (posDef_stinP3CommonNum hPs hPt hσ g_hat hΨ z_hat hΦ hω x) hf).ne'
      (by
        rcases x with k | u
        · exact (hermitianQuadForm_pos_of_posDef
            (posDef_stinP3CommonDen_inl hPs.le hPt.le g_hat Ψ_sat z_hat hΦ hω k) hf).ne'
        · exact (hermitianQuadForm_pos_of_posDef
            (posDef_stinP3CommonDen_inr hPs hσ g_hat hΨ z_hat Φ_sat ω u) hf).ne')
  have h2 := hasFDerivAt_sumLogRayleigh Finset.univ
    (stinP3PrivNum P_s σ_sq g_hat Ψ_sat) (stinP3PrivDen P_s σ_sq g_hat Ψ_sat)
    (fun u _ ↦ (posDef_stinP3PrivNum hPs hσ g_hat hΨ u).isHermitian)
    (fun u _ ↦ (posDef_stinP3PrivDen hPs hσ g_hat hΨ u).isHermitian)
    (fun u _ ↦ (hermitianQuadForm_pos_of_posDef
      (posDef_stinP3PrivNum hPs hσ g_hat hΨ u) hf).ne')
    (fun u _ ↦ (hermitianQuadForm_pos_of_posDef
      (posDef_stinP3PrivDen hPs hσ g_hat hΨ u) hf).ne')
  have heq : stinSatHom (commonDecoderFinset (K_s := K_s) K_t_int)
      (stinP3CommonNum P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω)
      (stinP3CommonDen P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω) μ ε_hat Finset.univ
      (stinP3PrivNum P_s σ_sq g_hat Ψ_sat) (stinP3PrivDen P_s σ_sq g_hat Ψ_sat) =
      fun x ↦ (lseMin (commonDecoderFinset (K_s := K_s) K_t_int) μ (fun i ↦
        logRayleighQuotient (stinP3CommonNum P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω i)
          (stinP3CommonDen P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω i) x) + ε_hat) +
        sumLogRayleigh Finset.univ (stinP3PrivNum P_s σ_sq g_hat Ψ_sat)
          (stinP3PrivDen P_s σ_sq g_hat Ψ_sat) x :=
    funext fun x ↦ stinSatHom_def _ _ _ μ ε_hat Finset.univ _ _ x
  rw [heq]
  exact ((h1.add_const ε_hat).add h2).differentiableAt

/-- Radial directional derivative of the concrete `P₃` satellite objective:
`fderiv ℝ (stinSatObjP3 ...) f_bar f_bar = -2 * K_t / Real.log 2`. -/
theorem fderiv_stinSatObjP3_radial {M : Type*} [Fintype M] [DecidableEq M] {K_s K_t : ℕ}
    (K_t_int : Finset (Fin K_t))
    (hDec : (commonDecoderFinset (K_s := K_s) K_t_int).Nonempty)
    {P_s P_t σ_sq μ : ℝ} (hPs : 0 < P_s) (hPt : 0 < P_t) (hσ : 0 < σ_sq) (hμ : μ ≠ 0)
    (ε_hat : ℝ) {ε : Fin K_t → ℝ} (hε : ∀ j, 0 < ε j) {ω : Fin K_t → ℝ} (hω : ∀ k, 0 < ω k)
    (g_hat : Fin K_s → M → ℂ) {Ψ_sat : Fin K_s → Matrix M M ℂ}
    (hΨ : ∀ u, (Ψ_sat u).PosSemidef) (z_hat : Fin K_t → M → ℂ)
    {Φ_sat : Fin K_t → Matrix M M ℂ} (hΦ : ∀ j, (Φ_sat j).PosSemidef)
    {f_bar : Fin (K_s + 1) × M → ℂ} (hf : f_bar ≠ 0) :
    fderiv ℝ (stinSatObjP3 K_t_int P_s P_t σ_sq μ ε_hat ε ω g_hat Ψ_sat z_hat Φ_sat)
        f_bar f_bar =
      -2 * (K_t : ℝ) / Real.log 2 := by
  have hobj :
      stinSatObjP3 K_t_int P_s P_t σ_sq μ ε_hat ε ω g_hat Ψ_sat z_hat Φ_sat =
        leakageObjective
          (stinSatHom (commonDecoderFinset (K_s := K_s) K_t_int)
            (stinP3CommonNum P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω)
            (stinP3CommonDen P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω) μ ε_hat Finset.univ
            (stinP3PrivNum P_s σ_sq g_hat Ψ_sat) (stinP3PrivDen P_s σ_sq g_hat Ψ_sat))
          Finset.univ (stinP3LeakMat K_s P_s P_t z_hat Φ_sat ε) :=
    funext fun f ↦ by rw [stinSatObjP3_def, stinSatObjective_def]
  rw [hobj]
  simpa only [Finset.card_fin] using fderiv_leakageObjective_radial Finset.univ
    (stinP3LeakMat K_s P_s P_t z_hat Φ_sat ε)
    (fun j _ ↦ (posDef_stinP3LeakMat K_s hPs.le hPt.le z_hat hΦ hε j).isHermitian)
    (fun r hr ↦ stinSatHom_smul_p3 K_t_int P_s P_t σ_sq μ ε_hat ω g_hat Ψ_sat z_hat Φ_sat f_bar
      (Complex.ofReal_ne_zero.mpr hr.ne'))
    (differentiableAt_stinSatHom_p3 K_t_int hDec hPs hPt hσ hμ ε_hat hω g_hat hΨ z_hat hΦ hf)
    (fun j _ ↦ (hermitianQuadForm_pos_of_posDef
      (posDef_stinP3LeakMat K_s hPs.le hPt.le z_hat hΦ hε j) hf).ne')

/-- Nonvanishing of the unconstrained Fréchet derivative of `stinSatObjP3` whenever `0 < K_t`
(refuting Appendix A's unconstrained `∂f₁ / ∂f̄ = 0` claim at Eqs. (53), (57), lines 1288,
1307–1309). -/
theorem fderiv_stinSatObjP3_ne_zero {M : Type*} [Fintype M] [DecidableEq M] {K_s K_t : ℕ}
    (hKt : 0 < K_t) (K_t_int : Finset (Fin K_t))
    (hDec : (commonDecoderFinset (K_s := K_s) K_t_int).Nonempty)
    {P_s P_t σ_sq μ : ℝ} (hPs : 0 < P_s) (hPt : 0 < P_t) (hσ : 0 < σ_sq) (hμ : μ ≠ 0)
    (ε_hat : ℝ) {ε : Fin K_t → ℝ} (hε : ∀ j, 0 < ε j) {ω : Fin K_t → ℝ} (hω : ∀ k, 0 < ω k)
    (g_hat : Fin K_s → M → ℂ) {Ψ_sat : Fin K_s → Matrix M M ℂ}
    (hΨ : ∀ u, (Ψ_sat u).PosSemidef) (z_hat : Fin K_t → M → ℂ)
    {Φ_sat : Fin K_t → Matrix M M ℂ} (hΦ : ∀ j, (Φ_sat j).PosSemidef)
    {f_bar : Fin (K_s + 1) × M → ℂ} (hf : f_bar ≠ 0) :
    fderiv ℝ (stinSatObjP3 K_t_int P_s P_t σ_sq μ ε_hat ε ω g_hat Ψ_sat z_hat Φ_sat)
        f_bar ≠ 0 := by
  intro h0
  have hrad := fderiv_stinSatObjP3_radial K_t_int hDec hPs hPt hσ hμ ε_hat hε hω g_hat hΨ z_hat hΦ
    hf
  rw [h0, FunLike.coe_zero, Pi.zero_apply] at hrad
  have hnum : -2 * (K_t : ℝ) ≠ 0 := mul_ne_zero (by norm_num) (Nat.cast_pos.mpr hKt).ne'
  exact (div_ne_zero hnum (Real.log_pos one_lt_two).ne') hrad.symm

/-- Nonvanishing of the unconstrained Stage-1 partial Fréchet derivative of `stinProblemP3Obj`
whenever `0 < K_t`. -/
theorem fderiv_stinProblemP3Obj_sat_ne_zero {M N : Type*} [Fintype M] [DecidableEq M]
    [Fintype N] [DecidableEq N] {K_s K_t : ℕ} (hKt : 0 < K_t) (K_t_int : Finset (Fin K_t))
    (hDec : (commonDecoderFinset (K_s := K_s) K_t_int).Nonempty)
    {P_s P_t σ_sq μ : ℝ} (hPs : 0 < P_s) (hPt : 0 < P_t) (hσ : 0 < σ_sq) (hμ : μ ≠ 0)
    (ε_hat : ℝ) {ε : Fin K_t → ℝ} (hε : ∀ j, 0 < ε j) {ω : Fin K_t → ℝ} (hω : ∀ k, 0 < ω k)
    (g_hat : Fin K_s → M → ℂ) {Ψ_sat : Fin K_s → Matrix M M ℂ}
    (hΨ : ∀ u, (Ψ_sat u).PosSemidef) (z_hat : Fin K_t → M → ℂ)
    {Φ_sat : Fin K_t → Matrix M M ℂ} (hΦ : ∀ j, (Φ_sat j).PosSemidef)
    (h_hat : Fin K_t → N → ℂ) (Φ_bs : Fin K_t → Matrix N N ℂ)
    {f_bar : Fin (K_s + 1) × M → ℂ} (hf : f_bar ≠ 0) (v_bar : Fin K_t × N → ℂ) :
    fderiv ℝ (fun f ↦ stinProblemP3Obj K_t_int P_s P_t σ_sq μ ε_hat ε ω g_hat Ψ_sat z_hat Φ_sat
        h_hat Φ_bs f v_bar) f_bar ≠ 0 := by
  rw [(hasFDerivAt_stinProblemP3Obj_sat K_t_int hDec hPs hPt hσ hμ ε_hat hε hω g_hat hΨ z_hat hΦ
    h_hat Φ_bs hf v_bar).fderiv]
  exact fderiv_stinSatObjP3_ne_zero hKt K_t_int hDec hPs hPt hσ hμ ε_hat hε hω g_hat hΨ z_hat hΦ hf

/-! ### 2. Omitted-`K_t I` / Omitted-Leakage Operators and Collinearity Criterion -/

/-- Stage-1 left-hand matrix omitting the unit-sphere `+ K_t I` Lagrange multiplier block
(Eq. (47), lines 937–939, after dropping the malformed `L / (∇L f̄)` term). -/
noncomputable def stinP3MatAOmittedKI {M : Type*} [Fintype M] [DecidableEq M] {K_s K_t : ℕ}
    (K_t_int : Finset (Fin K_t)) (P_s P_t σ_sq μ ε_hat : ℝ) (ω : Fin K_t → ℝ)
    (g_hat : Fin K_s → M → ℂ) (Ψ_sat : Fin K_s → Matrix M M ℂ)
    (z_hat : Fin K_t → M → ℂ) (Φ_sat : Fin K_t → Matrix M M ℂ)
    (f_bar : Fin (K_s + 1) × M → ℂ) :
    Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ :=
  stinSatMatA (commonDecoderFinset (K_s := K_s) K_t_int)
    (stinP3CommonNum P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω)
    (stinP3CommonDen P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω) μ ε_hat Finset.univ
    (stinP3PrivNum P_s σ_sq g_hat Ψ_sat) 0 f_bar

/-- Definitional unfolding of `stinP3MatAOmittedKI`. -/
theorem stinP3MatAOmittedKI_def {M : Type*} [Fintype M] [DecidableEq M] {K_s K_t : ℕ}
    (K_t_int : Finset (Fin K_t)) (P_s P_t σ_sq μ ε_hat : ℝ) (ω : Fin K_t → ℝ)
    (g_hat : Fin K_s → M → ℂ) (Ψ_sat : Fin K_s → Matrix M M ℂ)
    (z_hat : Fin K_t → M → ℂ) (Φ_sat : Fin K_t → Matrix M M ℂ)
    (f_bar : Fin (K_s + 1) × M → ℂ) :
    stinP3MatAOmittedKI K_t_int P_s P_t σ_sq μ ε_hat ω g_hat Ψ_sat z_hat Φ_sat f_bar =
      stinSatMatA (commonDecoderFinset (K_s := K_s) K_t_int)
        (stinP3CommonNum P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω)
        (stinP3CommonDen P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω) μ ε_hat Finset.univ
        (stinP3PrivNum P_s σ_sq g_hat Ψ_sat) 0 f_bar := by rfl

/-- Stage-1 right-hand matrix omitting the terrestrial leakage matrix sum
`∑ j, (f̄ᴴ L_j f̄)⁻¹ L_j` (Eq. (48), lines 940–942, without `L(f̄)` division). -/
noncomputable def stinP3MatBOmittedLeakage {M : Type*} [Fintype M] [DecidableEq M] {K_s K_t : ℕ}
    (K_t_int : Finset (Fin K_t)) (P_s P_t σ_sq μ : ℝ) (ε ω : Fin K_t → ℝ)
    (g_hat : Fin K_s → M → ℂ) (Ψ_sat : Fin K_s → Matrix M M ℂ)
    (z_hat : Fin K_t → M → ℂ) (Φ_sat : Fin K_t → Matrix M M ℂ)
    (f_bar : Fin (K_s + 1) × M → ℂ) :
    Matrix (Fin (K_s + 1) × M) (Fin (K_s + 1) × M) ℂ :=
  let sAll := commonDecoderFinset (K_s := K_s) K_t_int
  let X := stinP3CommonNum P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω
  let Y := stinP3CommonDen P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω
  let Q := stinP3PrivDen P_s σ_sq g_hat Ψ_sat
  let L := stinP3LeakMat K_s P_s P_t z_hat Φ_sat ε
  stinSatEigDen Finset.univ Q Finset.univ L f_bar •
    (∑ k ∈ sAll,
        (stinSatCommonWeight sAll X Y μ f_bar k * (hermitianQuadForm (Y k) f_bar)⁻¹) • Y k +
      ∑ u : Fin K_s, (hermitianQuadForm (Q u) f_bar)⁻¹ • Q u)

/-- Definitional unfolding of `stinP3MatBOmittedLeakage`. -/
theorem stinP3MatBOmittedLeakage_def {M : Type*} [Fintype M] [DecidableEq M] {K_s K_t : ℕ}
    (K_t_int : Finset (Fin K_t)) (P_s P_t σ_sq μ : ℝ) (ε ω : Fin K_t → ℝ)
    (g_hat : Fin K_s → M → ℂ) (Ψ_sat : Fin K_s → Matrix M M ℂ)
    (z_hat : Fin K_t → M → ℂ) (Φ_sat : Fin K_t → Matrix M M ℂ)
    (f_bar : Fin (K_s + 1) × M → ℂ) :
    stinP3MatBOmittedLeakage K_t_int P_s P_t σ_sq μ ε ω g_hat Ψ_sat z_hat Φ_sat f_bar =
      let sAll := commonDecoderFinset (K_s := K_s) K_t_int
      let X := stinP3CommonNum P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω
      let Y := stinP3CommonDen P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω
      let Q := stinP3PrivDen P_s σ_sq g_hat Ψ_sat
      let L := stinP3LeakMat K_s P_s P_t z_hat Φ_sat ε
      stinSatEigDen Finset.univ Q Finset.univ L f_bar •
        (∑ k ∈ sAll,
            (stinSatCommonWeight sAll X Y μ f_bar k * (hermitianQuadForm (Y k) f_bar)⁻¹) • Y k +
          ∑ u : Fin K_s, (hermitianQuadForm (Q u) f_bar)⁻¹ • Q u) := by rfl

private lemma posSemidef_real_smul_p3 {ι : Type*} {M : Matrix ι ι ℂ} (hM : M.PosSemidef)
    {r : ℝ} (hr : 0 ≤ r) : (r • M).PosSemidef := by
  have h : r • M = (r : ℂ) • M := by ext i j; simp [Complex.real_smul]
  rw [h]
  exact hM.smul (Complex.zero_le_real.mpr hr)

private lemma stinP3EigNum_pos {M : Type*} [Fintype M] [DecidableEq M] {K_s K_t : ℕ}
    (K_t_int : Finset (Fin K_t)) (hDec : (commonDecoderFinset (K_s := K_s) K_t_int).Nonempty)
    {P_s : ℝ} (P_t : ℝ) {σ_sq : ℝ} (hPs : 0 < P_s) (hσ : 0 < σ_sq) (μ ε_hat : ℝ)
    (g_hat : Fin K_s → M → ℂ) {Ψ_sat : Fin K_s → Matrix M M ℂ}
    (hΨ : ∀ u, (Ψ_sat u).PosSemidef) (z_hat : Fin K_t → M → ℂ) (Φ_sat : Fin K_t → Matrix M M ℂ)
    (ω : Fin K_t → ℝ) {f_bar : Fin (K_s + 1) × M → ℂ} (hf : f_bar ≠ 0) :
    0 < stinSatEigNum (commonDecoderFinset (K_s := K_s) K_t_int)
      (stinP3CommonNum P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω)
      (stinP3CommonDen P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω) μ ε_hat Finset.univ
      (stinP3PrivNum P_s σ_sq g_hat Ψ_sat) f_bar := by
  rw [stinSatEigNum_def]
  refine mul_pos (mul_pos (Real.rpow_pos_of_pos zero_lt_two ε_hat)
    (Real.rpow_pos_of_pos (div_pos (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hDec)
      (Nat.cast_pos.mpr hDec.card_pos)) _)) ?_
  exact Finset.prod_pos fun u _ ↦
    hermitianQuadForm_pos_of_posDef (posDef_stinP3PrivNum hPs hσ g_hat hΨ u) hf

private lemma stinP3EigDen_pos {M : Type*} [Fintype M] [DecidableEq M] {K_s K_t : ℕ}
    {P_s P_t σ_sq : ℝ} (hPs : 0 < P_s) (hPt : 0 < P_t) (hσ : 0 < σ_sq)
    {ε : Fin K_t → ℝ} (hε : ∀ j, 0 < ε j) (g_hat : Fin K_s → M → ℂ)
    {Ψ_sat : Fin K_s → Matrix M M ℂ} (hΨ : ∀ u, (Ψ_sat u).PosSemidef)
    (z_hat : Fin K_t → M → ℂ) {Φ_sat : Fin K_t → Matrix M M ℂ} (hΦ : ∀ j, (Φ_sat j).PosSemidef)
    {f_bar : Fin (K_s + 1) × M → ℂ} (hf : f_bar ≠ 0) :
    0 < stinSatEigDen Finset.univ (stinP3PrivDen P_s σ_sq g_hat Ψ_sat) Finset.univ
      (stinP3LeakMat K_s P_s P_t z_hat Φ_sat ε) f_bar := by
  rw [stinSatEigDen_def]
  exact mul_pos
    (Finset.prod_pos fun u _ ↦
      hermitianQuadForm_pos_of_posDef (posDef_stinP3PrivDen hPs hσ g_hat hΨ u) hf)
    (Finset.prod_pos fun j _ ↦
      hermitianQuadForm_pos_of_posDef (posDef_stinP3LeakMat K_s hPs.le hPt.le z_hat hΦ hε j) hf)

/-- `stinP3MatBOmittedLeakage` is strictly positive definite when `0 < K_s`, `0 < P_s, P_t, σ_sq`,
`0 < ε j`, `0 < ω k`, and `f_bar ≠ 0`. -/
theorem posDef_stinP3MatBOmittedLeakage {M : Type*} [Fintype M] [DecidableEq M] {K_s K_t : ℕ}
    (hKs : 0 < K_s) (K_t_int : Finset (Fin K_t))
    {P_s P_t σ_sq : ℝ} (hPs : 0 < P_s) (hPt : 0 < P_t) (hσ : 0 < σ_sq) (μ : ℝ)
    {ε : Fin K_t → ℝ} (hε : ∀ j, 0 < ε j) {ω : Fin K_t → ℝ} (hω : ∀ k, 0 < ω k)
    (g_hat : Fin K_s → M → ℂ) {Ψ_sat : Fin K_s → Matrix M M ℂ}
    (hΨ : ∀ u, (Ψ_sat u).PosSemidef) (z_hat : Fin K_t → M → ℂ)
    {Φ_sat : Fin K_t → Matrix M M ℂ} (hΦ : ∀ j, (Φ_sat j).PosSemidef)
    {f_bar : Fin (K_s + 1) × M → ℂ} (hf : f_bar ≠ 0) :
    (stinP3MatBOmittedLeakage K_t_int P_s P_t σ_sq μ ε ω g_hat Ψ_sat z_hat Φ_sat f_bar).PosDef := by
  have hden := stinP3EigDen_pos hPs hPt hσ hε g_hat hΨ z_hat hΦ hf
  have hpsdY :
      (∑ k ∈ commonDecoderFinset (K_s := K_s) K_t_int,
        (stinSatCommonWeight (commonDecoderFinset (K_s := K_s) K_t_int)
          (stinP3CommonNum P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω)
          (stinP3CommonDen P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω) μ f_bar k *
          (hermitianQuadForm (stinP3CommonDen P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω k) f_bar)⁻¹) •
          stinP3CommonDen P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω k).PosSemidef := by
    refine Matrix.posSemidef_sum _ fun x _ ↦ ?_
    have hq : 0 < hermitianQuadForm
        (stinP3CommonDen P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω x) f_bar := by
      rcases x with k | u
      · exact hermitianQuadForm_pos_of_posDef
          (posDef_stinP3CommonDen_inl hPs.le hPt.le g_hat Ψ_sat z_hat hΦ hω k) hf
      · exact hermitianQuadForm_pos_of_posDef
          (posDef_stinP3CommonDen_inr hPs hσ g_hat hΨ z_hat Φ_sat ω u) hf
    have hw : 0 ≤ stinSatCommonWeight (commonDecoderFinset (K_s := K_s) K_t_int)
        (stinP3CommonNum P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω)
        (stinP3CommonDen P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω) μ f_bar x := by
      rw [stinSatCommonWeight_def]
      exact lseWeight_nonneg _ μ _ x
    exact posSemidef_real_smul_p3
      (posSemidef_stinP3CommonDen hPs hPt hσ g_hat hΨ z_hat hΦ (fun k ↦ (hω k).le) x)
      (mul_nonneg hw (inv_nonneg.mpr hq.le))
  have hpdQ :
      (∑ u : Fin K_s,
        (hermitianQuadForm (stinP3PrivDen P_s σ_sq g_hat Ψ_sat u) f_bar)⁻¹ •
          stinP3PrivDen P_s σ_sq g_hat Ψ_sat u).PosDef := by
    refine Matrix.posDef_sum (Finset.univ_nonempty_iff.mpr ⟨⟨0, hKs⟩⟩) fun u _ ↦ ?_
    have hq := hermitianQuadForm_pos_of_posDef (posDef_stinP3PrivDen hPs hσ g_hat hΨ u) hf
    simpa [Complex.real_smul] using (posDef_stinP3PrivDen hPs hσ g_hat hΨ u).smul (inv_pos.mpr hq)
  rw [stinP3MatBOmittedLeakage_def]
  simpa [Complex.real_smul] using (Matrix.PosDef.posSemidef_add hpsdY hpdQ).smul hden

/-- Equivalence characterizing when the omitted-`K_t I` / omitted-leakage eigenvector equation
`(B')⁻¹ A' f̄ = λ^{sat} f̄` holds at a true unit-sphere KKT stationary point: if and only if
the weighted leakage sum `∑ j, (f̄ᴴ L_j f̄)⁻¹ L_j f̄` equals `(K_t : ℝ) • f̄`. -/
theorem stinP3Sat_omitted_leakage_iff_collinear {M : Type*} [Fintype M] [DecidableEq M]
    {K_s K_t : ℕ} (hKs : 0 < K_s) (K_t_int : Finset (Fin K_t))
    {P_s P_t σ_sq μ : ℝ} (hPs : 0 < P_s) (hPt : 0 < P_t) (hσ : 0 < σ_sq) (hμ : μ ≠ 0)
    (ε_hat : ℝ) {ε : Fin K_t → ℝ} (hε : ∀ j, 0 < ε j) {ω : Fin K_t → ℝ} (hω : ∀ k, 0 < ω k)
    (g_hat : Fin K_s → M → ℂ) {Ψ_sat : Fin K_s → Matrix M M ℂ}
    (hΨ : ∀ u, (Ψ_sat u).PosSemidef) (z_hat : Fin K_t → M → ℂ)
    {Φ_sat : Fin K_t → Matrix M M ℂ} (hΦ : ∀ j, (Φ_sat j).PosSemidef)
    {f_bar : Fin (K_s + 1) × M → ℂ} (hf1 : normSqVec f_bar = 1)
    (hKKT : ∃ ν : ℝ, ∀ h,
      fderiv ℝ (stinSatObjP3 K_t_int P_s P_t σ_sq μ ε_hat ε ω g_hat Ψ_sat z_hat Φ_sat)
        f_bar h = ν * fderiv ℝ normSqVec f_bar h) :
    (stinP3MatBOmittedLeakage K_t_int P_s P_t σ_sq μ ε ω g_hat Ψ_sat z_hat Φ_sat f_bar)⁻¹ *ᵥ
        (stinP3MatAOmittedKI K_t_int P_s P_t σ_sq μ ε_hat ω g_hat Ψ_sat z_hat Φ_sat f_bar *ᵥ
          f_bar) =
      stinP3EigSat K_t_int P_s P_t σ_sq μ ε_hat ε ω g_hat Ψ_sat z_hat Φ_sat f_bar • f_bar ↔
      ∑ j : Fin K_t,
        (hermitianQuadForm (stinP3LeakMat K_s P_s P_t z_hat Φ_sat ε j) f_bar)⁻¹ •
          (stinP3LeakMat K_s P_s P_t z_hat Φ_sat ε j *ᵥ f_bar) =
        (K_t : ℝ) • f_bar := by
  have hf_ne : f_bar ≠ 0 := fun h0 ↦ by rw [h0, normSqVec_zero] at hf1; norm_num at hf1
  let u₀ : Fin K_s := ⟨0, hKs⟩
  have hu₀ : Sum.inr u₀ ∈ commonDecoderFinset (K_s := K_s) K_t_int := by
    rw [commonDecoderFinset_def]
    exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨u₀, Finset.mem_univ _, rfl⟩)
  have hDec : (commonDecoderFinset (K_s := K_s) K_t_int).Nonempty := ⟨_, hu₀⟩
  have hB_pd := posDef_stinP3MatB hKs K_t_int hPs hPt hσ μ hε hω g_hat hΨ z_hat hΦ hf_ne
  have hB'_pd := posDef_stinP3MatBOmittedLeakage hKs K_t_int hPs hPt hσ μ hε hω g_hat hΨ z_hat
    hΦ hf_ne
  have hB_det :
      IsUnit (stinP3MatB K_t_int P_s P_t σ_sq μ ε ω g_hat Ψ_sat z_hat Φ_sat f_bar).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hB_pd.isUnit
  have hB'_det : IsUnit (stinP3MatBOmittedLeakage K_t_int P_s P_t σ_sq μ ε ω g_hat Ψ_sat z_hat
      Φ_sat f_bar).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hB'_pd.isUnit
  have hEig_eq := (stinP3Sat_sphereKKT_iff_invMulVec hKs K_t_int hPs hPt hσ hμ ε_hat hε hω g_hat hΨ
    z_hat hΦ hf1).mp hKKT
  have hAB : stinP3MatA K_t_int P_s P_t σ_sq μ ε_hat ω g_hat Ψ_sat z_hat Φ_sat f_bar *ᵥ f_bar =
      stinP3EigSat K_t_int P_s P_t σ_sq μ ε_hat ε ω g_hat Ψ_sat z_hat Φ_sat f_bar •
        (stinP3MatB K_t_int P_s P_t σ_sq μ ε ω g_hat Ψ_sat z_hat Φ_sat f_bar *ᵥ f_bar) := by
    calc stinP3MatA K_t_int P_s P_t σ_sq μ ε_hat ω g_hat Ψ_sat z_hat Φ_sat f_bar *ᵥ f_bar
        = 1 *ᵥ (stinP3MatA K_t_int P_s P_t σ_sq μ ε_hat ω g_hat Ψ_sat z_hat Φ_sat f_bar *ᵥ
            f_bar) := (Matrix.one_mulVec _).symm
      _ = (stinP3MatB K_t_int P_s P_t σ_sq μ ε ω g_hat Ψ_sat z_hat Φ_sat f_bar *
            (stinP3MatB K_t_int P_s P_t σ_sq μ ε ω g_hat Ψ_sat z_hat Φ_sat f_bar)⁻¹) *ᵥ
          (stinP3MatA K_t_int P_s P_t σ_sq μ ε_hat ω g_hat Ψ_sat z_hat Φ_sat f_bar *ᵥ f_bar) := by
          rw [Matrix.mul_nonsing_inv _ hB_det]
      _ = stinP3MatB K_t_int P_s P_t σ_sq μ ε ω g_hat Ψ_sat z_hat Φ_sat f_bar *ᵥ
          ((stinP3MatB K_t_int P_s P_t σ_sq μ ε ω g_hat Ψ_sat z_hat Φ_sat f_bar)⁻¹ *ᵥ
            (stinP3MatA K_t_int P_s P_t σ_sq μ ε_hat ω g_hat Ψ_sat z_hat Φ_sat f_bar *ᵥ
              f_bar)) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = _ := by rw [hEig_eq, Matrix.mulVec_smul]
  have hnum_pos := stinP3EigNum_pos K_t_int hDec P_t hPs hσ μ ε_hat g_hat hΨ z_hat Φ_sat ω hf_ne
  have hden_pos := stinP3EigDen_pos hPs hPt hσ hε g_hat hΨ z_hat hΦ hf_ne
  have hA_split :
      stinP3MatA K_t_int P_s P_t σ_sq μ ε_hat ω g_hat Ψ_sat z_hat Φ_sat f_bar *ᵥ f_bar =
        stinP3MatAOmittedKI K_t_int P_s P_t σ_sq μ ε_hat ω g_hat Ψ_sat z_hat Φ_sat f_bar *ᵥ
            f_bar +
          stinSatEigNum (commonDecoderFinset (K_s := K_s) K_t_int)
            (stinP3CommonNum P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω)
            (stinP3CommonDen P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω) μ ε_hat Finset.univ
            (stinP3PrivNum P_s σ_sq g_hat Ψ_sat) f_bar • ((K_t : ℝ) • f_bar) := by
    simp only [stinP3MatA_def, stinP3MatAOmittedKI_def, stinSatMatA_def, Matrix.smul_mulVec,
      Matrix.add_mulVec, Matrix.one_mulVec, smul_add]
    simp [zero_smul, add_zero]
  have hB_split :
      stinP3MatB K_t_int P_s P_t σ_sq μ ε ω g_hat Ψ_sat z_hat Φ_sat f_bar *ᵥ f_bar =
        stinP3MatBOmittedLeakage K_t_int P_s P_t σ_sq μ ε ω g_hat Ψ_sat z_hat Φ_sat f_bar *ᵥ
            f_bar +
          stinSatEigDen Finset.univ (stinP3PrivDen P_s σ_sq g_hat Ψ_sat) Finset.univ
            (stinP3LeakMat K_s P_s P_t z_hat Φ_sat ε) f_bar •
            (∑ j : Fin K_t,
              (hermitianQuadForm (stinP3LeakMat K_s P_s P_t z_hat Φ_sat ε j) f_bar)⁻¹ •
                (stinP3LeakMat K_s P_s P_t z_hat Φ_sat ε j *ᵥ f_bar)) := by
    simp only [stinP3MatB_def, stinSatMatB_def, stinP3MatBOmittedLeakage_def, Matrix.smul_mulVec,
      Matrix.add_mulVec, Matrix.sum_mulVec, smul_add]
  have hEig_mul :
      stinP3EigSat K_t_int P_s P_t σ_sq μ ε_hat ε ω g_hat Ψ_sat z_hat Φ_sat f_bar *
          stinSatEigDen Finset.univ (stinP3PrivDen P_s σ_sq g_hat Ψ_sat) Finset.univ
            (stinP3LeakMat K_s P_s P_t z_hat Φ_sat ε) f_bar =
        stinSatEigNum (commonDecoderFinset (K_s := K_s) K_t_int)
          (stinP3CommonNum P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω)
          (stinP3CommonDen P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω) μ ε_hat Finset.univ
          (stinP3PrivNum P_s σ_sq g_hat Ψ_sat) f_bar := by
    rw [stinP3EigSat_def, stinSatEig_def, div_mul_cancel₀ _ hden_pos.ne']
  have h_inv_iff :
      (stinP3MatBOmittedLeakage K_t_int P_s P_t σ_sq μ ε ω g_hat Ψ_sat z_hat Φ_sat f_bar)⁻¹ *ᵥ
          (stinP3MatAOmittedKI K_t_int P_s P_t σ_sq μ ε_hat ω g_hat Ψ_sat z_hat Φ_sat f_bar *ᵥ
            f_bar) =
        stinP3EigSat K_t_int P_s P_t σ_sq μ ε_hat ε ω g_hat Ψ_sat z_hat Φ_sat f_bar • f_bar ↔
      stinP3MatAOmittedKI K_t_int P_s P_t σ_sq μ ε_hat ω g_hat Ψ_sat z_hat Φ_sat f_bar *ᵥ f_bar =
        stinP3EigSat K_t_int P_s P_t σ_sq μ ε_hat ε ω g_hat Ψ_sat z_hat Φ_sat f_bar •
          (stinP3MatBOmittedLeakage K_t_int P_s P_t σ_sq μ ε ω g_hat Ψ_sat z_hat Φ_sat f_bar *ᵥ
            f_bar) := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · calc stinP3MatAOmittedKI K_t_int P_s P_t σ_sq μ ε_hat ω g_hat Ψ_sat z_hat Φ_sat f_bar *ᵥ
              f_bar
          = (stinP3MatBOmittedLeakage K_t_int P_s P_t σ_sq μ ε ω g_hat Ψ_sat z_hat Φ_sat f_bar *
              (stinP3MatBOmittedLeakage K_t_int P_s P_t σ_sq μ ε ω g_hat Ψ_sat z_hat Φ_sat
                f_bar)⁻¹) *ᵥ
            (stinP3MatAOmittedKI K_t_int P_s P_t σ_sq μ ε_hat ω g_hat Ψ_sat z_hat Φ_sat f_bar *ᵥ
              f_bar) := by rw [Matrix.mul_nonsing_inv _ hB'_det, Matrix.one_mulVec]
        _ = stinP3MatBOmittedLeakage K_t_int P_s P_t σ_sq μ ε ω g_hat Ψ_sat z_hat Φ_sat f_bar *ᵥ
            ((stinP3MatBOmittedLeakage K_t_int P_s P_t σ_sq μ ε ω g_hat Ψ_sat z_hat Φ_sat
              f_bar)⁻¹ *ᵥ
              (stinP3MatAOmittedKI K_t_int P_s P_t σ_sq μ ε_hat ω g_hat Ψ_sat z_hat Φ_sat f_bar *ᵥ
                f_bar)) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = _ := by rw [h, Matrix.mulVec_smul]
    · calc (stinP3MatBOmittedLeakage K_t_int P_s P_t σ_sq μ ε ω g_hat Ψ_sat z_hat Φ_sat
              f_bar)⁻¹ *ᵥ
            (stinP3MatAOmittedKI K_t_int P_s P_t σ_sq μ ε_hat ω g_hat Ψ_sat z_hat Φ_sat f_bar *ᵥ
              f_bar)
          = (stinP3MatBOmittedLeakage K_t_int P_s P_t σ_sq μ ε ω g_hat Ψ_sat z_hat Φ_sat
              f_bar)⁻¹ *ᵥ
            (stinP3EigSat K_t_int P_s P_t σ_sq μ ε_hat ε ω g_hat Ψ_sat z_hat Φ_sat f_bar •
              (stinP3MatBOmittedLeakage K_t_int P_s P_t σ_sq μ ε ω g_hat Ψ_sat z_hat Φ_sat f_bar *ᵥ
                f_bar)) := by rw [h]
        _ = stinP3EigSat K_t_int P_s P_t σ_sq μ ε_hat ε ω g_hat Ψ_sat z_hat Φ_sat f_bar •
            (((stinP3MatBOmittedLeakage K_t_int P_s P_t σ_sq μ ε ω g_hat Ψ_sat z_hat Φ_sat
                f_bar)⁻¹ *
              stinP3MatBOmittedLeakage K_t_int P_s P_t σ_sq μ ε ω g_hat Ψ_sat z_hat Φ_sat f_bar) *ᵥ
              f_bar) := by rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
        _ = _ := by rw [Matrix.nonsing_inv_mul _ hB'_det, Matrix.one_mulVec]
  rw [h_inv_iff]
  have hR :
      stinP3EigSat K_t_int P_s P_t σ_sq μ ε_hat ε ω g_hat Ψ_sat z_hat Φ_sat f_bar •
          (stinSatEigDen Finset.univ (stinP3PrivDen P_s σ_sq g_hat Ψ_sat) Finset.univ
              (stinP3LeakMat K_s P_s P_t z_hat Φ_sat ε) f_bar •
            ∑ j : Fin K_t,
              (hermitianQuadForm (stinP3LeakMat K_s P_s P_t z_hat Φ_sat ε j) f_bar)⁻¹ •
                (stinP3LeakMat K_s P_s P_t z_hat Φ_sat ε j *ᵥ f_bar)) =
        stinSatEigNum (commonDecoderFinset (K_s := K_s) K_t_int)
            (stinP3CommonNum P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω)
            (stinP3CommonDen P_s P_t σ_sq g_hat Ψ_sat z_hat Φ_sat ω) μ ε_hat Finset.univ
            (stinP3PrivNum P_s σ_sq g_hat Ψ_sat) f_bar •
          ∑ j : Fin K_t,
            (hermitianQuadForm (stinP3LeakMat K_s P_s P_t z_hat Φ_sat ε j) f_bar)⁻¹ •
              (stinP3LeakMat K_s P_s P_t z_hat Φ_sat ε j *ᵥ f_bar) := by
    rw [smul_smul, hEig_mul]
  rw [hA_split, hB_split, smul_add, hR] at hAB
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h] at hAB
    have hsm := add_left_cancel hAB
    exact ((smul_right_inj hnum_pos.ne').mp hsm).symm
  · rw [← h] at hAB
    exact add_right_cancel hAB

/-! ### 3. Concrete Lemma 1 Counterexamples -/

private lemma streamBlockDiag_diag1_mulVec (d : Fin 2 → ℝ) (x : Fin 2 × Fin 1 → ℂ) :
    streamBlockDiag (fun s ↦ (d s : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) *ᵥ x =
      fun sm ↦ (d sm.1 : ℂ) * x sm := by
  ext ⟨s, m⟩
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  fin_cases m; fin_cases s <;>
    simp [streamBlockDiag_apply, Matrix.one_apply]

private lemma hermitianQuadForm_streamBlockDiag_diag1 (d : Fin 2 → ℝ)
    (x : Fin 2 × Fin 1 → ℂ) :
    hermitianQuadForm
        (streamBlockDiag (fun s ↦ (d s : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))) x =
      d 0 * ‖x (0, 0)‖ ^ 2 + d 1 * ‖x (1, 0)‖ ^ 2 := by
  rw [hermitianQuadForm_eq_re_dotProduct_mulVec, streamBlockDiag_diag1_mulVec, dotProduct,
    Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]
  simp only [Pi.star_apply, Complex.add_re]
  have hterm : ∀ i : Fin 2, (star (x (i, 0)) * ((d i : ℂ) * x (i, 0))).re =
      d i * ‖x (i, 0)‖ ^ 2 := fun i ↦ by
    have hz : star (x (i, 0)) * ((d i : ℂ) * x (i, 0)) =
        (d i : ℂ) * ((‖x (i, 0)‖ ^ 2 : ℝ) : ℂ) := by
      calc star (x (i, 0)) * ((d i : ℂ) * x (i, 0))
          = (d i : ℂ) * (starRingEnd ℂ (x (i, 0)) * x (i, 0)) := by rw [RCLike.star_def]; ring
        _ = (d i : ℂ) * ((‖x (i, 0)‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.conj_mul', Complex.ofReal_pow]
    rw [hz, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hterm 0, hterm 1]

private lemma mat1_ext {A B : Matrix (Fin 1) (Fin 1) ℂ} (h : A 0 0 = B 0 0) : A = B := by
  ext i j; fin_cases i; fin_cases j; exact h

private lemma vecMulVec_one_fin1 :
    Matrix.vecMulVec (![(1 : ℂ)] : Fin 1 → ℂ) (star ![1]) = 1 :=
  mat1_ext (by simp [Matrix.vecMulVec_apply])

private lemma vecMulVec_five_fin1 :
    Matrix.vecMulVec (![(5 : ℂ)] : Fin 1 → ℂ) (star ![5]) = (25 : ℂ) • 1 :=
  mat1_ext (by simp [Matrix.vecMulVec_apply]; norm_num)

private lemma matUpSat_fin1_unit (r : ℂ) :
    matUpSat (K_s := 1) 1 1 ![r] 0 0 =
      streamBlockDiag (fun s ↦
        ((![(1 : ℝ), 1] s : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
  rw [matUpSat_eq_streamBlockDiag]
  congr 1
  funext s
  induction s using Fin.cases with
  | zero => exact mat1_ext (by simp)
  | succ i =>
    rw [Fin.cases_succ]
    obtain rfl := Fin.eq_zero i
    exact mat1_ext (by simp)

private lemma stinP3LeakMat_fin1_diag (ε₀ : ℝ) :
    stinP3LeakMat 1 1 1 (fun _ : Fin 1 ↦ ![1]) 0 ![ε₀] 0 =
      streamBlockDiag (fun s ↦
        ((![ε₀, 1 + ε₀] s : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
  rw [stinP3LeakMat_def, matCpBs_eq_streamBlockDiag, ← streamBlockDiag_one,
    ← streamBlockDiag_smul, ← streamBlockDiag_add, vecMulVec_one_fin1]
  congr 1
  funext s
  induction s using Fin.cases with
  | zero => exact mat1_ext (by simp)
  | succ i =>
    simp only [Pi.add_apply, Fin.cases_succ]
    obtain rfl := Fin.eq_zero i
    exact mat1_ext (by simp)

/-- Concrete Lemma 1 counterexample (`K_s = 1, K_t = 1, M = Fin 1`) refuting:
(i) dividing private-SU terms by `L(f̄)` in Eqs. (47), (48) and Appendix A Eqs. (56), (57) (both
individually on `Q₀` at `f_bar0 = ![0, 1]` and on the full private-SU Fréchet derivative
`fderiv ℝ (sumLogRayleigh ...)` at `f_bar1 = ![3/5, 4/5]` where `L(f_bar1) = 57/50 ≠ 1`),
(ii) the malformed `+ L(f̄) / (∇L(f̄) f̄)` sign/quotient in Eq. (47) and Appendix A Eqs. (56), (57)
(`1/2 ≠ -2`, `1 ≠ -1`),
and (iii) omitting `2^{ε̂}` from `λ^{sat}` in Eq. (46). -/
theorem counterexample_lemma1_L_deriv_and_epsHat :
    let K_t_int : Finset (Fin 1) := Finset.univ;
    let P_s : ℝ := 1;
    let P_t : ℝ := 1;
    let σ_sq : ℝ := 1;
    let μ : ℝ := 1;
    let ε : Fin 1 → ℝ := ![1 / 2];
    let ω : Fin 1 → ℝ := ![1];
    let g_hat : Fin 1 → Fin 1 → ℂ := fun _ ↦ ![1];
    let z_hat : Fin 1 → Fin 1 → ℂ := fun _ ↦ ![1];
    let Ψ_sat : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := 0;
    let Φ_sat : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := 0;
    let L := stinP3LeakMat 1 P_s P_t z_hat Φ_sat ε;
    let L_val : (Fin 2 × Fin 1 → ℂ) → ℝ :=
      fun f ↦ (∏ j : Fin 1, hermitianQuadForm (L j) f) ^ (1 / (1 : ℝ));
    let P := stinP3PrivNum P_s σ_sq g_hat Ψ_sat;
    let Q := stinP3PrivDen P_s σ_sq g_hat Ψ_sat;
    let f_bar0 : Fin 2 × Fin 1 → ℂ := stackPrecoderSat ![0] (fun _ ↦ ![1]);
    let f_bar1 : Fin 2 × Fin 1 → ℂ := stackPrecoderSat ![3 / 5] (fun _ ↦ ![4 / 5]);
    normSqVec f_bar0 = 1 ∧ L_val f_bar0 = 3 / 2 ∧ L_val f_bar0 ≠ 1 ∧
      hermitianQuadForm (Q 0) f_bar0 = 1 ∧
      (L_val f_bar0)⁻¹ • ((hermitianQuadForm (Q 0) f_bar0)⁻¹ • (Q 0 *ᵥ f_bar0)) =
        (2 / 3 : ℝ) • ((hermitianQuadForm (Q 0) f_bar0)⁻¹ • (Q 0 *ᵥ f_bar0)) ∧
      (L_val f_bar0)⁻¹ • ((hermitianQuadForm (Q 0) f_bar0)⁻¹ • (Q 0 *ᵥ f_bar0)) ≠
        (hermitianQuadForm (Q 0) f_bar0)⁻¹ • (Q 0 *ᵥ f_bar0) ∧
      L_val f_bar0 / fderiv ℝ L_val f_bar0 f_bar0 = 1 / 2 ∧
      L_val f_bar0 / fderiv ℝ L_val f_bar0 f_bar0 ≠ -2 ∧
      L_val f_bar0 / fderiv ℝ L_val f_bar0 f_bar0 ≠ -1 ∧
      L_val f_bar0 / hermitianQuadForm (L 0) f_bar0 = 1 ∧
      L_val f_bar0 / hermitianQuadForm (L 0) f_bar0 ≠ -1 ∧
      stinP3EigSat K_t_int P_s P_t σ_sq μ 1 ε ω g_hat Ψ_sat z_hat Φ_sat f_bar0 =
        2 * stinP3EigSat K_t_int P_s P_t σ_sq μ 0 ε ω g_hat Ψ_sat z_hat Φ_sat f_bar0 ∧
      stinP3EigSat K_t_int P_s P_t σ_sq μ 1 ε ω g_hat Ψ_sat z_hat Φ_sat f_bar0 ≠
        stinP3EigSat K_t_int P_s P_t σ_sq μ 0 ε ω g_hat Ψ_sat z_hat Φ_sat f_bar0 ∧
      normSqVec f_bar1 = 1 ∧ L_val f_bar1 = 57 / 50 ∧ L_val f_bar1 ≠ 1 ∧
      fderiv ℝ (sumLogRayleigh Finset.univ P Q) f_bar1 ≠ 0 ∧
      (L_val f_bar1)⁻¹ • fderiv ℝ (sumLogRayleigh Finset.univ P Q) f_bar1 ≠
        fderiv ℝ (sumLogRayleigh Finset.univ P Q) f_bar1 := by
  intro K_t_int P_s P_t σ_sq μ ε ω g_hat z_hat Ψ_sat Φ_sat L L_val P Q f_bar0 f_bar1
  let dL : Fin 2 → ℝ := ![1 / 2, 3 / 2]
  let dQ : Fin 2 → ℝ := ![1, 1]
  let dP : Fin 2 → ℝ := ![1, 2]
  have hLmat : L 0 = streamBlockDiag (fun s ↦ (dL s : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
    dsimp [L, P_s, P_t, z_hat, Φ_sat, ε]
    rw [stinP3LeakMat_fin1_diag (1 / 2)]
    congr 1; funext s
    induction s using Fin.cases with
    | zero => exact mat1_ext (by simp [dL])
    | succ i => obtain rfl := Fin.eq_zero i; exact mat1_ext (by simp [dL]; norm_num)
  have hQmat : Q 0 = streamBlockDiag (fun s ↦ (dQ s : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
    dsimp [Q, P_s, σ_sq, g_hat, Ψ_sat]
    rw [stinP3PrivDen_def]
    simp only [Pi.zero_apply]
    rw [matUpSat_fin1_unit 1]
    rfl
  have hPmat : P 0 = streamBlockDiag (fun s ↦ (dP s : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
    dsimp [P, P_s, σ_sq, g_hat, Ψ_sat]
    rw [stinP3PrivNum_def]
    simp only [Pi.zero_apply]
    rw [matSpSat_eq_streamBlockDiag, matUpSat_fin1_unit 1, ← streamBlockDiag_add,
      vecMulVec_one_fin1]
    congr 1; funext s
    induction s using Fin.cases with
    | zero => exact mat1_ext (by simp [dP])
    | succ i =>
      simp only [Pi.add_apply, Fin.cases_succ]
      obtain rfl := Fin.eq_zero i
      exact mat1_ext (by simp [dP]; norm_num)
  have hLval_eq : L_val = hermitianQuadForm (L 0) := by
    funext f
    simp only [L_val, Fin.prod_univ_one, div_one, Real.rpow_one]
  have hf0_0 : f_bar0 (0, 0) = 0 := by simp [f_bar0]
  have hf0_1 : f_bar0 (1, 0) = 1 := by
    dsimp [f_bar0]
    rw [show (1 : Fin 2) = (0 : Fin 1).succ from rfl, stackPrecoderSat_succ]
    simp
  have hf1_0 : f_bar1 (0, 0) = 3 / 5 := by simp [f_bar1]
  have hf1_1 : f_bar1 (1, 0) = 4 / 5 := by
    dsimp [f_bar1]
    rw [show (1 : Fin 2) = (0 : Fin 1).succ from rfl, stackPrecoderSat_succ]
    simp
  have hf0_norm : normSqVec f_bar0 = 1 := by
    rw [show f_bar0 = stackPrecoderSat ![0] (fun _ ↦ ![1]) from rfl, normSqVec_stackPrecoderSat,
      Fin.sum_univ_one]
    simp [normSqVec_def]
  have hf1_norm : normSqVec f_bar1 = 1 := by
    rw [show f_bar1 = stackPrecoderSat ![3 / 5] (fun _ ↦ ![4 / 5]) from rfl,
      normSqVec_stackPrecoderSat, Fin.sum_univ_one]
    simp only [normSqVec_def, Fin.sum_univ_one, Matrix.cons_val_fin_one]
    norm_num
  have hL0_f0 : hermitianQuadForm (L 0) f_bar0 = 3 / 2 := by
    rw [hLmat, hermitianQuadForm_streamBlockDiag_diag1, hf0_0, hf0_1]
    norm_num [dL]
  have hLval_f0 : L_val f_bar0 = 3 / 2 := by rw [hLval_eq, hL0_f0]
  have hL0_f1 : hermitianQuadForm (L 0) f_bar1 = 57 / 50 := by
    rw [hLmat, hermitianQuadForm_streamBlockDiag_diag1, hf1_0, hf1_1]
    norm_num [dL]
  have hLval_f1 : L_val f_bar1 = 57 / 50 := by rw [hLval_eq, hL0_f1]
  have hQ0_f0 : hermitianQuadForm (Q 0) f_bar0 = 1 := by
    rw [hQmat, hermitianQuadForm_streamBlockDiag_diag1, hf0_0, hf0_1]
    norm_num [dQ]
  have hQ0_mul_f0 : Q 0 *ᵥ f_bar0 = f_bar0 := by
    rw [hQmat, streamBlockDiag_diag1_mulVec]
    ext ⟨s, m⟩; fin_cases s <;> simp [dQ]
  have hQ0_smul : (L_val f_bar0)⁻¹ • ((hermitianQuadForm (Q 0) f_bar0)⁻¹ • (Q 0 *ᵥ f_bar0)) =
      (2 / 3 : ℝ) • ((hermitianQuadForm (Q 0) f_bar0)⁻¹ • (Q 0 *ᵥ f_bar0)) := by
    rw [hLval_f0]; norm_num
  have hQ0_ne : (L_val f_bar0)⁻¹ • ((hermitianQuadForm (Q 0) f_bar0)⁻¹ • (Q 0 *ᵥ f_bar0)) ≠
      (hermitianQuadForm (Q 0) f_bar0)⁻¹ • (Q 0 *ᵥ f_bar0) := by
    rw [hQ0_smul, hQ0_f0, hQ0_mul_f0, inv_one, one_smul]
    intro h
    have hv := congrFun h (1, 0)
    rw [Pi.smul_apply, Complex.real_smul, hf0_1] at hv
    have hr := congrArg Complex.re hv
    norm_num at hr
  have hL_herm : (L 0).IsHermitian :=
    (posDef_stinP3LeakMat 1 (by norm_num [P_s]) (by norm_num [P_t]) z_hat
      (fun _ ↦ Matrix.PosSemidef.zero) (fun j ↦ by fin_cases j; norm_num [ε]) 0).isHermitian
  have hL_fderiv : fderiv ℝ L_val f_bar0 f_bar0 = 3 := by
    rw [hLval_eq, (hasFDerivAt_hermitianQuadForm hL_herm f_bar0).fderiv,
      wirtingerFDeriv_mulVec_self, hL0_f0]
    norm_num
  have heig_pos : 0 < stinP3EigSat K_t_int P_s P_t σ_sq μ 0 ε ω g_hat Ψ_sat z_hat Φ_sat
      f_bar0 := by
    refine stinP3EigSat_pos K_t_int ⟨Sum.inl 0, by simp [commonDecoderFinset_def, K_t_int]⟩
      (by norm_num [P_s]) (by norm_num [P_t]) (by norm_num [σ_sq]) μ 0
      (fun j ↦ by fin_cases j; norm_num [ε]) ω g_hat
      (fun _ ↦ Matrix.PosSemidef.zero) z_hat (fun _ ↦ Matrix.PosSemidef.zero) ?_
    intro h0
    rw [h0, normSqVec_zero] at hf0_norm
    norm_num at hf0_norm
  have heig_ratio : stinP3EigSat K_t_int P_s P_t σ_sq μ 1 ε ω g_hat Ψ_sat z_hat Φ_sat f_bar0 =
      2 * stinP3EigSat K_t_int P_s P_t σ_sq μ 0 ε ω g_hat Ψ_sat z_hat Φ_sat f_bar0 := by
    simp [stinP3EigSat_def, stinSatEig_def, stinSatEigNum_def, Real.rpow_zero, Real.rpow_one]
    ring
  have hQ0_f1 : hermitianQuadForm (Q 0) f_bar1 = 1 := by
    rw [hQmat, hermitianQuadForm_streamBlockDiag_diag1, hf1_0, hf1_1]
    norm_num [dQ]
  have hP0_f1 : hermitianQuadForm (P 0) f_bar1 = 41 / 25 := by
    rw [hPmat, hermitianQuadForm_streamBlockDiag_diag1, hf1_0, hf1_1]
    norm_num [dP]
  have hP_herm : ∀ u ∈ (Finset.univ : Finset (Fin 1)), (P u).IsHermitian := fun u _ ↦ by
    have hu : u = 0 := Fin.eq_zero u
    subst hu
    rw [hPmat, isHermitian_streamBlockDiag_iff]
    intro s
    exact Matrix.isHermitian_one.smul (Complex.conj_ofReal (dP s))
  have hQ_herm : ∀ u ∈ (Finset.univ : Finset (Fin 1)), (Q u).IsHermitian := fun u _ ↦ by
    have hu : u = 0 := Fin.eq_zero u
    subst hu
    rw [hQmat, isHermitian_streamBlockDiag_iff]
    intro s
    exact Matrix.isHermitian_one.smul (Complex.conj_ofReal (dQ s))
  have hP_ne : ∀ u ∈ (Finset.univ : Finset (Fin 1)), hermitianQuadForm (P u) f_bar1 ≠ 0 := by
    intro u _; have hu : u = 0 := Fin.eq_zero u; subst hu; rw [hP0_f1]; norm_num
  have hQ_ne : ∀ u ∈ (Finset.univ : Finset (Fin 1)), hermitianQuadForm (Q u) f_bar1 ≠ 0 := by
    intro u _; have hu : u = 0 := Fin.eq_zero u; subst hu; rw [hQ0_f1]; norm_num
  let e₀ : Fin 2 × Fin 1 → ℂ := stackPrecoderSat ![1] (fun _ ↦ ![0])
  have he0_0 : e₀ (0, 0) = 1 := by simp [e₀]
  have he0_1 : e₀ (1, 0) = 0 := by
    dsimp [e₀]
    rw [show (1 : Fin 2) = (0 : Fin 1).succ from rfl, stackPrecoderSat_succ]
    simp
  have hfderiv_e0 : fderiv ℝ (sumLogRayleigh Finset.univ P Q) f_bar1 e₀ =
      (-96 / 205 : ℝ) / Real.log 2 := by
    rw [(hasFDerivAt_sumLogRayleigh Finset.univ P Q hP_herm hQ_herm hP_ne hQ_ne).fderiv,
      wirtingerFDeriv_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, wirtingerFDeriv_apply,
      Fin.sum_univ_one, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [Fin.sum_univ_one]
    rw [hP0_f1, hQ0_f1, hPmat, hQmat, streamBlockDiag_diag1_mulVec, streamBlockDiag_diag1_mulVec]
    simp only [Pi.sub_apply, Pi.smul_apply, Complex.real_smul, he0_0, he0_1, hf1_0, hf1_1]
    simp [dP, dQ]
    ring
  have hfderiv_e0_neg : fderiv ℝ (sumLogRayleigh Finset.univ P Q) f_bar1 e₀ ≠ 0 := by
    rw [hfderiv_e0]
    exact div_ne_zero (by norm_num) (Real.log_pos one_lt_two).ne'
  have hfderiv_ne : fderiv ℝ (sumLogRayleigh Finset.univ P Q) f_bar1 ≠ 0 := fun h0 ↦
    hfderiv_e0_neg (by rw [h0, FunLike.coe_zero, Pi.zero_apply])
  have hfderiv_scale_ne :
      (L_val f_bar1)⁻¹ • fderiv ℝ (sumLogRayleigh Finset.univ P Q) f_bar1 ≠
        fderiv ℝ (sumLogRayleigh Finset.univ P Q) f_bar1 := by
    intro heq
    have hv := DFunLike.congr_fun heq e₀
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hLval_f1] at hv
    have hmul : ((57 / 50 : ℝ)⁻¹ - 1) * fderiv ℝ (sumLogRayleigh Finset.univ P Q) f_bar1 e₀ = 0 :=
      by linarith
    exact (mul_ne_zero (by norm_num) hfderiv_e0_neg) hmul
  refine ⟨hf0_norm, hLval_f0, by rw [hLval_f0]; norm_num, hQ0_f0, hQ0_smul, hQ0_ne, ?_, ?_, ?_,
    ?_, ?_, heig_ratio, ?_, hf1_norm, hLval_f1, by rw [hLval_f1]; norm_num, hfderiv_ne,
    hfderiv_scale_ne⟩
  · rw [hLval_f0, hL_fderiv]; norm_num
  · rw [hLval_f0, hL_fderiv]; norm_num
  · rw [hLval_f0, hL_fderiv]; norm_num
  · rw [hLval_f0, hL0_f0]; norm_num
  · rw [hLval_f0, hL0_f0]; norm_num
  · linarith

/-- Concrete Lemma 1 counterexample (`K_s = 1, K_t = 1, M = Fin 1`) refuting the omission of
`+ K_t I` in `A(f̄)` (Eq. (47)) and the leakage sum in `B(f̄)` (Eq. (48)):
(a) with `ε = ![1]` (`L₀ = diag(1, 2)`), for every `f_c ≠ 0, f_p ≠ 0`, `L₀ f̄` is never collinear
with `f̄`, so `(B')⁻¹ A' f̄ ≠ λ^{sat} f̄` at any unit-sphere KKT point with both streams active;
(b) at the exact concrete true unit-sphere KKT stationary point `f_bar = stackPrecoderSat ![3/5]
(fun _ ↦ ![4/5])` with `μ = (Real.log 2)⁻¹`, `ε = ![30463 / 31850]`, `ω = ![2]`, `g_hat = ![5]`,
`z_hat = ![1]`, `f̄` satisfies both the true sphere-KKT condition and `B⁻¹ A f̄ = λ^{sat} f̄`
while `fderiv stinSatObjP3 f̄ ≠ 0` and `(B')⁻¹ A' f̄ ≠ λ^{sat} f̄`. -/
theorem counterexample_lemma1_omitted_KI_and_leakage :
    let K_t_int : Finset (Fin 1) := Finset.univ;
    let P_s : ℝ := 1;
    let P_t : ℝ := 1;
    let σ_sq : ℝ := 1;
    let g_hat_a : Fin 1 → Fin 1 → ℂ := fun _ ↦ ![1];
    let z_hat_a : Fin 1 → Fin 1 → ℂ := fun _ ↦ ![1];
    let Ψ_sat : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := 0;
    let Φ_sat : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := 0;
    let ε_a : Fin 1 → ℝ := ![1];
    (∀ (f_c : Fin 1 → ℂ) (f_p : Fin 1 → Fin 1 → ℂ), f_c 0 ≠ 0 → f_p 0 0 ≠ 0 →
      let f_bar := stackPrecoderSat f_c f_p;
      ∑ j : Fin 1,
        (hermitianQuadForm (stinP3LeakMat 1 P_s P_t z_hat_a Φ_sat ε_a j) f_bar)⁻¹ •
          (stinP3LeakMat 1 P_s P_t z_hat_a Φ_sat ε_a j *ᵥ f_bar) ≠
        ((1 : ℕ) : ℝ) • f_bar) ∧
    (∀ (μ ε_hat : ℝ) (ω : Fin 1 → ℝ) (f_c : Fin 1 → ℂ) (f_p : Fin 1 → Fin 1 → ℂ),
      μ ≠ 0 → (∀ k, 0 < ω k) → f_c 0 ≠ 0 → f_p 0 0 ≠ 0 →
      let f_bar := stackPrecoderSat f_c f_p;
      normSqVec f_bar = 1 →
      (∃ ν : ℝ, ∀ h,
        fderiv ℝ (stinSatObjP3 K_t_int P_s P_t σ_sq μ ε_hat ε_a ω g_hat_a Ψ_sat z_hat_a Φ_sat)
          f_bar h = ν * fderiv ℝ normSqVec f_bar h) →
      (stinP3MatBOmittedLeakage K_t_int P_s P_t σ_sq μ ε_a ω g_hat_a Ψ_sat z_hat_a
          Φ_sat f_bar)⁻¹ *ᵥ
          (stinP3MatAOmittedKI K_t_int P_s P_t σ_sq μ ε_hat ω g_hat_a Ψ_sat z_hat_a Φ_sat f_bar *ᵥ
            f_bar) ≠
        stinP3EigSat K_t_int P_s P_t σ_sq μ ε_hat ε_a ω g_hat_a Ψ_sat z_hat_a Φ_sat f_bar •
          f_bar) ∧
    (let μ_b : ℝ := (Real.log 2)⁻¹;
     let ε_b : Fin 1 → ℝ := ![30463 / 31850];
     let ω_b : Fin 1 → ℝ := ![2];
     let g_hat_b : Fin 1 → Fin 1 → ℂ := fun _ ↦ ![5];
     let z_hat_b : Fin 1 → Fin 1 → ℂ := fun _ ↦ ![1];
     let f_bar : Fin 2 × Fin 1 → ℂ := stackPrecoderSat ![3 / 5] (fun _ ↦ ![4 / 5]);
     normSqVec f_bar = 1 ∧
       (∃ ν : ℝ, ∀ h,
         fderiv ℝ (stinSatObjP3 K_t_int P_s P_t σ_sq μ_b 0 ε_b ω_b g_hat_b Ψ_sat z_hat_b Φ_sat)
           f_bar h = ν * fderiv ℝ normSqVec f_bar h) ∧
       (stinP3MatB K_t_int P_s P_t σ_sq μ_b ε_b ω_b g_hat_b Ψ_sat z_hat_b Φ_sat f_bar)⁻¹ *ᵥ
           (stinP3MatA K_t_int P_s P_t σ_sq μ_b 0 ω_b g_hat_b Ψ_sat z_hat_b Φ_sat f_bar *ᵥ
             f_bar) =
         stinP3EigSat K_t_int P_s P_t σ_sq μ_b 0 ε_b ω_b g_hat_b Ψ_sat z_hat_b Φ_sat f_bar •
           f_bar ∧
       fderiv ℝ (stinSatObjP3 K_t_int P_s P_t σ_sq μ_b 0 ε_b ω_b g_hat_b Ψ_sat z_hat_b Φ_sat)
         f_bar ≠ 0 ∧
       (stinP3MatBOmittedLeakage K_t_int P_s P_t σ_sq μ_b ε_b ω_b g_hat_b Ψ_sat z_hat_b Φ_sat
           f_bar)⁻¹ *ᵥ
           (stinP3MatAOmittedKI K_t_int P_s P_t σ_sq μ_b 0 ω_b g_hat_b Ψ_sat z_hat_b Φ_sat
             f_bar *ᵥ f_bar) ≠
         stinP3EigSat K_t_int P_s P_t σ_sq μ_b 0 ε_b ω_b g_hat_b Ψ_sat z_hat_b Φ_sat f_bar •
           f_bar ∧
       stinP3MatAOmittedKI K_t_int P_s P_t σ_sq μ_b 0 ω_b g_hat_b Ψ_sat z_hat_b Φ_sat f_bar *ᵥ
           f_bar ≠
         stinP3EigSat K_t_int P_s P_t σ_sq μ_b 0 ε_b ω_b g_hat_b Ψ_sat z_hat_b Φ_sat f_bar •
           (stinP3MatBOmittedLeakage K_t_int P_s P_t σ_sq μ_b ε_b ω_b g_hat_b Ψ_sat z_hat_b
             Φ_sat f_bar *ᵥ f_bar)) := by
  intro K_t_int P_s P_t σ_sq g_hat_a z_hat_a Ψ_sat Φ_sat ε_a
  let dLa : Fin 2 → ℝ := ![1, 2]
  have hLa_mat : stinP3LeakMat 1 P_s P_t z_hat_a Φ_sat ε_a 0 =
      streamBlockDiag (fun s ↦ (dLa s : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
    dsimp [P_s, P_t, z_hat_a, Φ_sat, ε_a]
    rw [stinP3LeakMat_fin1_diag 1]
    congr 1; funext s
    induction s using Fin.cases with
    | zero => exact mat1_ext (by simp [dLa])
    | succ i => obtain rfl := Fin.eq_zero i; exact mat1_ext (by simp [dLa]; norm_num)
  have hcol_a : ∀ (f_c : Fin 1 → ℂ) (f_p : Fin 1 → Fin 1 → ℂ), f_c 0 ≠ 0 → f_p 0 0 ≠ 0 →
      let f_bar := stackPrecoderSat f_c f_p;
      ∑ j : Fin 1,
        (hermitianQuadForm (stinP3LeakMat 1 P_s P_t z_hat_a Φ_sat ε_a j) f_bar)⁻¹ •
          (stinP3LeakMat 1 P_s P_t z_hat_a Φ_sat ε_a j *ᵥ f_bar) ≠
        ((1 : ℕ) : ℝ) • f_bar := by
    intro f_c f_p hfc hfp f_bar heq
    rw [Fin.sum_univ_one, Nat.cast_one, one_smul] at heq
    set q := (hermitianQuadForm (stinP3LeakMat 1 P_s P_t z_hat_a Φ_sat ε_a 0) f_bar)⁻¹
    have heq0 := congrFun heq (0, 0)
    have heq1 := congrFun heq (1, 0)
    rw [Pi.smul_apply, Complex.real_smul, hLa_mat, streamBlockDiag_diag1_mulVec] at heq0 heq1
    have hfb0 : f_bar (0, 0) = f_c 0 := stackPrecoderSat_zero f_c f_p 0
    have hfb1 : f_bar (1, 0) = f_p 0 0 := by
      dsimp [f_bar]
      rw [show (1 : Fin 2) = (0 : Fin 1).succ from rfl, stackPrecoderSat_succ]
    simp only [dLa, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Complex.ofReal_one, one_mul, Complex.ofReal_ofNat, hfb0, hfb1] at heq0 heq1
    have hq1 : (q : ℂ) = 1 := mul_right_cancel₀ hfc (by simpa using heq0)
    have hq2 : (q : ℂ) * 2 = 1 := mul_right_cancel₀ hfp (by
      calc (q : ℂ) * 2 * f_p 0 0 = (q : ℂ) * ((2 : ℂ) * f_p 0 0) := by ring
        _ = 1 * f_p 0 0 := by rw [heq1, one_mul])
    rw [hq1, one_mul] at hq2
    norm_num at hq2
  have ha_eig : ∀ (μ ε_hat : ℝ) (ω : Fin 1 → ℝ) (f_c : Fin 1 → ℂ) (f_p : Fin 1 → Fin 1 → ℂ),
      μ ≠ 0 → (∀ k, 0 < ω k) → f_c 0 ≠ 0 → f_p 0 0 ≠ 0 →
      let f_bar := stackPrecoderSat f_c f_p;
      normSqVec f_bar = 1 →
      (∃ ν : ℝ, ∀ h,
        fderiv ℝ (stinSatObjP3 K_t_int P_s P_t σ_sq μ ε_hat ε_a ω g_hat_a Ψ_sat z_hat_a Φ_sat)
          f_bar h = ν * fderiv ℝ normSqVec f_bar h) →
      (stinP3MatBOmittedLeakage K_t_int P_s P_t σ_sq μ ε_a ω g_hat_a Ψ_sat z_hat_a
          Φ_sat f_bar)⁻¹ *ᵥ
          (stinP3MatAOmittedKI K_t_int P_s P_t σ_sq μ ε_hat ω g_hat_a Ψ_sat z_hat_a Φ_sat f_bar *ᵥ
            f_bar) ≠
        stinP3EigSat K_t_int P_s P_t σ_sq μ ε_hat ε_a ω g_hat_a Ψ_sat z_hat_a Φ_sat f_bar •
          f_bar := by
    intro μ ε_hat ω f_c f_p hμ hω hfc hfp f_bar hf1 hKKT heq
    exact hcol_a f_c f_p hfc hfp ((stinP3Sat_omitted_leakage_iff_collinear (K_s := 1) (K_t := 1)
      one_pos K_t_int one_pos one_pos one_pos hμ ε_hat (fun j ↦ by fin_cases j; norm_num [ε_a])
      hω g_hat_a (fun _ ↦ Matrix.PosSemidef.zero) z_hat_a (fun _ ↦ Matrix.PosSemidef.zero) hf1
      hKKT).mp heq)
  refine ⟨hcol_a, ha_eig, ?_⟩
  intro μ_b ε_b ω_b g_hat_b z_hat_b f_bar
  have hf1 : normSqVec f_bar = 1 := by
    rw [show f_bar = stackPrecoderSat ![3 / 5] (fun _ ↦ ![4 / 5]) from rfl,
      normSqVec_stackPrecoderSat, Fin.sum_univ_one]
    simp only [normSqVec_def, Fin.sum_univ_one, Matrix.cons_val_fin_one]
    norm_num
  have hf_ne : f_bar ≠ 0 := fun h0 ↦ by rw [h0, normSqVec_zero] at hf1; norm_num at hf1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hμ_ne : μ_b ≠ 0 := inv_ne_zero hlog2_pos.ne'
  have hεb_pos : ∀ j : Fin 1, 0 < ε_b j := fun j ↦ by fin_cases j; norm_num [ε_b]
  have hωb_pos : ∀ k : Fin 1, 0 < ω_b k := fun k ↦ by fin_cases k; norm_num [ω_b]
  have hDec : (commonDecoderFinset (K_s := 1) K_t_int).Nonempty :=
    ⟨Sum.inl 0, by simp [commonDecoderFinset_def, K_t_int]⟩
  have hsAll_eq : commonDecoderFinset (K_s := 1) K_t_int = Finset.univ := by
    ext x; rcases x with k | u <;> simp [commonDecoderFinset_def, K_t_int, Fin.eq_zero]
  let X := stinP3CommonNum P_s P_t σ_sq g_hat_b Ψ_sat z_hat_b Φ_sat ω_b
  let Y := stinP3CommonDen P_s P_t σ_sq g_hat_b Ψ_sat z_hat_b Φ_sat ω_b
  let P := stinP3PrivNum P_s σ_sq g_hat_b Ψ_sat
  let Q := stinP3PrivDen P_s σ_sq g_hat_b Ψ_sat
  let L := stinP3LeakMat 1 P_s P_t z_hat_b Φ_sat ε_b
  let dX_inl : Fin 2 → ℝ := ![3, 3]
  let dY_inl : Fin 2 → ℝ := ![2, 3]
  let dX_inr : Fin 2 → ℝ := ![26, 26]
  let dY_inr : Fin 2 → ℝ := ![1, 26]
  let dP0 : Fin 2 → ℝ := ![1, 26]
  let dQ0 : Fin 2 → ℝ := ![1, 1]
  let dL0 : Fin 2 → ℝ := ![30463 / 31850, 1 + 30463 / 31850]
  have hX_inl : X (Sum.inl 0) =
      streamBlockDiag (fun s ↦ (dX_inl s : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
    dsimp [X, P_s, P_t, σ_sq, z_hat_b, Φ_sat, ω_b]
    rw [stinP3CommonNum_def, Sum.elim_inl]
    simp only [Pi.zero_apply]
    rw [matScBs_eq_streamBlockDiag, matCcBs_eq_streamBlockDiag,
      ← streamBlockDiag_one, ← streamBlockDiag_smul, ← streamBlockDiag_add, ← streamBlockDiag_add]
    simp_rw [vecMulVec_one_fin1]
    congr 1; funext s
    simp only [Pi.add_apply]
    induction s using Fin.cases with
    | zero => exact mat1_ext (by simp [dX_inl]; norm_num)
    | succ i =>
      simp only [Fin.cases_succ]
      obtain rfl := Fin.eq_zero i
      exact mat1_ext (by simp [dX_inl]; norm_num)
  have hY_inl : Y (Sum.inl 0) =
      streamBlockDiag (fun s ↦ (dY_inl s : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
    dsimp [Y, P_s, P_t, σ_sq, z_hat_b, Φ_sat, ω_b]
    rw [stinP3CommonDen_def, Sum.elim_inl]
    simp only [Pi.zero_apply]
    rw [matCcBs_eq_streamBlockDiag, ← streamBlockDiag_one,
      ← streamBlockDiag_smul, ← streamBlockDiag_add, vecMulVec_one_fin1]
    congr 1; funext s
    simp only [Pi.add_apply]
    induction s using Fin.cases with
    | zero => exact mat1_ext (by simp [dY_inl])
    | succ i =>
      simp only [Fin.cases_succ]
      obtain rfl := Fin.eq_zero i
      exact mat1_ext (by simp [dY_inl]; norm_num)
  have hX_inr : X (Sum.inr 0) =
      streamBlockDiag (fun s ↦ (dX_inr s : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
    dsimp [X, P_s, P_t, σ_sq, g_hat_b, Ψ_sat]
    rw [stinP3CommonNum_def, Sum.elim_inr]
    simp only [Pi.zero_apply]
    rw [matScSat_eq_streamBlockDiag, matUcSat_eq_streamBlockDiag, ← streamBlockDiag_add]
    simp_rw [vecMulVec_five_fin1]
    congr 1; funext s
    simp only [Pi.add_apply]
    induction s using Fin.cases with
    | zero => exact mat1_ext (by simp [dX_inr]; norm_num)
    | succ i =>
      simp only [Fin.cases_succ]
      obtain rfl := Fin.eq_zero i
      exact mat1_ext (by simp [dX_inr]; norm_num)
  have hY_inr : Y (Sum.inr 0) =
      streamBlockDiag (fun s ↦ (dY_inr s : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
    dsimp [Y, P_s, P_t, σ_sq, g_hat_b, Ψ_sat]
    rw [stinP3CommonDen_def, Sum.elim_inr]
    simp only [Pi.zero_apply]
    rw [matUcSat_eq_streamBlockDiag, vecMulVec_five_fin1]
    congr 1; funext s
    induction s using Fin.cases with
    | zero => exact mat1_ext (by simp [dY_inr])
    | succ i =>
      simp only [Fin.cases_succ]
      obtain rfl := Fin.eq_zero i
      exact mat1_ext (by simp [dY_inr]; norm_num)
  have hP0_mat : P 0 =
      streamBlockDiag (fun s ↦ (dP0 s : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
    dsimp [P, P_s, σ_sq, g_hat_b, Ψ_sat]
    rw [stinP3PrivNum_def]
    simp only [Pi.zero_apply]
    rw [matSpSat_eq_streamBlockDiag, matUpSat_fin1_unit 5, ← streamBlockDiag_add,
      vecMulVec_five_fin1]
    congr 1; funext s
    simp only [Pi.add_apply]
    induction s using Fin.cases with
    | zero => exact mat1_ext (by simp [dP0])
    | succ i =>
      simp only [Fin.cases_succ]
      obtain rfl := Fin.eq_zero i
      exact mat1_ext (by simp [dP0]; norm_num)
  have hQ0_mat : Q 0 =
      streamBlockDiag (fun s ↦ (dQ0 s : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
    dsimp [Q, P_s, σ_sq, g_hat_b, Ψ_sat]
    rw [stinP3PrivDen_def]
    simp only [Pi.zero_apply]
    rw [matUpSat_fin1_unit 5]
    rfl
  have hL0_mat : L 0 =
      streamBlockDiag (fun s ↦ (dL0 s : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
    dsimp [L, P_s, P_t, z_hat_b, Φ_sat, ε_b]
    rw [stinP3LeakMat_fin1_diag (30463 / 31850)]
    rfl
  have hfb0 : f_bar (0, 0) = 3 / 5 := by simp [f_bar]
  have hfb1 : f_bar (1, 0) = 4 / 5 := by
    dsimp [f_bar]
    rw [show (1 : Fin 2) = (0 : Fin 1).succ from rfl, stackPrecoderSat_succ]
    simp
  have hnf0 : ‖f_bar (0, 0)‖ ^ 2 = 9 / 25 := by rw [hfb0]; norm_num
  have hnf1 : ‖f_bar (1, 0)‖ ^ 2 = 16 / 25 := by rw [hfb1]; norm_num
  have hqX_inl : hermitianQuadForm (X (Sum.inl 0)) f_bar = 3 := by
    rw [hX_inl, hermitianQuadForm_streamBlockDiag_diag1, hnf0, hnf1]; norm_num [dX_inl]
  have hqY_inl : hermitianQuadForm (Y (Sum.inl 0)) f_bar = 66 / 25 := by
    rw [hY_inl, hermitianQuadForm_streamBlockDiag_diag1, hnf0, hnf1]; norm_num [dY_inl]
  have hqX_inr : hermitianQuadForm (X (Sum.inr 0)) f_bar = 26 := by
    rw [hX_inr, hermitianQuadForm_streamBlockDiag_diag1, hnf0, hnf1]; norm_num [dX_inr]
  have hqY_inr : hermitianQuadForm (Y (Sum.inr 0)) f_bar = 17 := by
    rw [hY_inr, hermitianQuadForm_streamBlockDiag_diag1, hnf0, hnf1]; norm_num [dY_inr]
  have hqP0 : hermitianQuadForm (P 0) f_bar = 17 := by
    rw [hP0_mat, hermitianQuadForm_streamBlockDiag_diag1, hnf0, hnf1]; norm_num [dP0]
  have hqQ0 : hermitianQuadForm (Q 0) f_bar = 1 := by
    rw [hQ0_mat, hermitianQuadForm_streamBlockDiag_diag1, hnf0, hnf1]; norm_num [dQ0]
  have hqL0 : hermitianQuadForm (L 0) f_bar = 50847 / 31850 := by
    rw [hL0_mat, hermitianQuadForm_streamBlockDiag_diag1, hnf0, hnf1]; norm_num [dL0]
  have hexp_inl : Real.exp (-logRayleighQuotient (X (Sum.inl 0)) (Y (Sum.inl 0)) f_bar / μ_b) =
      22 / 25 := by
    rw [logRayleighQuotient_def, hqX_inl, hqY_inl, Real.logb]
    have hdiv : -(Real.log (3 / (66 / 25)) / Real.log 2) / μ_b = Real.log (22 / 25) := by
      have harg : (3 : ℝ) / (66 / 25) = (22 / 25)⁻¹ := by norm_num
      rw [harg, Real.log_inv, show μ_b = (Real.log 2)⁻¹ from rfl]
      field_simp [hlog2_pos.ne']
    rw [hdiv, Real.exp_log (by norm_num)]
  have hexp_inr : Real.exp (-logRayleighQuotient (X (Sum.inr 0)) (Y (Sum.inr 0)) f_bar / μ_b) =
      17 / 26 := by
    rw [logRayleighQuotient_def, hqX_inr, hqY_inr, Real.logb]
    have hdiv : -(Real.log (26 / 17) / Real.log 2) / μ_b = Real.log (17 / 26) := by
      have harg : (26 : ℝ) / 17 = (17 / 26)⁻¹ := by norm_num
      rw [harg, Real.log_inv, show μ_b = (Real.log 2)⁻¹ from rfl]
      field_simp [hlog2_pos.ne']
    rw [hdiv, Real.exp_log (by norm_num)]
  have hw_inl : stinSatCommonWeight (commonDecoderFinset (K_s := 1) K_t_int) X Y μ_b f_bar
      (Sum.inl 0) = 572 / 997 := by
    rw [stinSatCommonWeight_def, hsAll_eq, lseWeight_def, Fintype.sum_sum_type, Fin.sum_univ_one,
      Fin.sum_univ_one, hexp_inl, hexp_inr]
    norm_num
  have hw_inr : stinSatCommonWeight (commonDecoderFinset (K_s := 1) K_t_int) X Y μ_b f_bar
      (Sum.inr 0) = 425 / 997 := by
    rw [stinSatCommonWeight_def, hsAll_eq, lseWeight_def, Fintype.sum_sum_type, Fin.sum_univ_one,
      Fin.sum_univ_one, hexp_inl, hexp_inr]
    norm_num
  have hKKT : ∃ ν : ℝ, ∀ h,
      fderiv ℝ (stinSatObjP3 K_t_int P_s P_t σ_sq μ_b 0 ε_b ω_b g_hat_b Ψ_sat z_hat_b Φ_sat)
        f_bar h = ν * fderiv ℝ normSqVec f_bar h := by
    refine ⟨-1 / Real.log 2, fun h ↦ ?_⟩
    have hobj :
        stinSatObjP3 K_t_int P_s P_t σ_sq μ_b 0 ε_b ω_b g_hat_b Ψ_sat z_hat_b Φ_sat =
          stinSatObjective (commonDecoderFinset (K_s := 1) K_t_int) X Y μ_b 0 Finset.univ P Q
            Finset.univ L :=
      funext fun f ↦ stinSatObjP3_def K_t_int P_s P_t σ_sq μ_b 0 ε_b ω_b g_hat_b Ψ_sat z_hat_b
        Φ_sat f
    have hfder := hasFDerivAt_stinSatObjective hDec X Y hμ_ne 0 Finset.univ P Q Finset.univ L
      (fun x _ ↦ isHermitian_stinP3CommonNum P_s P_t σ_sq g_hat_b (fun _ ↦ Matrix.isHermitian_zero)
        z_hat_b (fun _ ↦ Matrix.isHermitian_zero) ω_b x)
      (fun x _ ↦ isHermitian_stinP3CommonDen P_s P_t σ_sq g_hat_b (fun _ ↦ Matrix.isHermitian_zero)
        z_hat_b (fun _ ↦ Matrix.isHermitian_zero) ω_b x)
      (fun u _ ↦ (posDef_stinP3PrivNum (by norm_num [P_s]) (by norm_num [σ_sq]) g_hat_b
        (fun _ ↦ Matrix.PosSemidef.zero) u).isHermitian)
      (fun u _ ↦ (posDef_stinP3PrivDen (by norm_num [P_s]) (by norm_num [σ_sq]) g_hat_b
        (fun _ ↦ Matrix.PosSemidef.zero) u).isHermitian)
      (fun j _ ↦ (posDef_stinP3LeakMat 1 (by norm_num [P_s]) (by norm_num [P_t]) z_hat_b
        (fun _ ↦ Matrix.PosSemidef.zero) hεb_pos j).isHermitian)
      (fun x _ ↦ by
        rcases x with k | u
        · have hk : k = 0 := Fin.eq_zero k; subst hk; rw [hqX_inl]; norm_num
        · have hu : u = 0 := Fin.eq_zero u; subst hu; rw [hqX_inr]; norm_num)
      (fun x _ ↦ by
        rcases x with k | u
        · have hk : k = 0 := Fin.eq_zero k; subst hk; rw [hqY_inl]; norm_num
        · have hu : u = 0 := Fin.eq_zero u; subst hu; rw [hqY_inr]; norm_num)
      (fun u _ ↦ by have hu : u = 0 := Fin.eq_zero u; subst hu; rw [hqP0]; norm_num)
      (fun u _ ↦ by have hu : u = 0 := Fin.eq_zero u; subst hu; rw [hqQ0]; norm_num)
      (fun j _ ↦ by have hj : j = 0 := Fin.eq_zero j; subst hj; rw [hqL0]; norm_num)
    rw [hobj, hfder.fderiv, (hasFDerivAt_normSqVec f_bar).fderiv]
    rw [hsAll_eq] at hw_inl hw_inr
    have hvec :
        ((∑ k ∈ commonDecoderFinset (K_s := 1) K_t_int,
            (stinSatCommonWeight (commonDecoderFinset (K_s := 1) K_t_int) X Y μ_b f_bar k *
              (hermitianQuadForm (X k) f_bar)⁻¹) • (X k *ᵥ f_bar) +
          ∑ u : Fin 1, (hermitianQuadForm (P u) f_bar)⁻¹ • (P u *ᵥ f_bar)) -
          (∑ k ∈ commonDecoderFinset (K_s := 1) K_t_int,
            (stinSatCommonWeight (commonDecoderFinset (K_s := 1) K_t_int) X Y μ_b f_bar k *
              (hermitianQuadForm (Y k) f_bar)⁻¹) • (Y k *ᵥ f_bar) +
          ∑ u : Fin 1, (hermitianQuadForm (Q u) f_bar)⁻¹ • (Q u *ᵥ f_bar) +
          ∑ j : Fin 1, (hermitianQuadForm (L j) f_bar)⁻¹ • (L j *ᵥ f_bar))) = -f_bar := by
      rw [hsAll_eq, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one,
        Fin.sum_univ_one, Fin.sum_univ_one, Fintype.sum_sum_type, Fin.sum_univ_one,
        Fin.sum_univ_one, hw_inl, hw_inr, hqX_inl, hqX_inr, hqY_inl, hqY_inr, hqP0, hqQ0, hqL0,
        hX_inl, hX_inr, hY_inl, hY_inr, hP0_mat, hQ0_mat, hL0_mat]
      repeat rw [streamBlockDiag_diag1_mulVec]
      ext ⟨s, m⟩
      have hm : m = 0 := Fin.eq_zero m
      subst hm
      fin_cases s
      · simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Complex.real_smul]
        norm_num [dX_inl, dX_inr, dY_inl, dY_inr, dP0, dQ0, dL0]
        ring
      · simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Complex.real_smul]
        norm_num [dX_inl, dX_inr, dY_inl, dY_inr, dP0, dQ0, dL0]
        ring
    rw [hvec, ← neg_one_smul ℝ f_bar, wirtingerFDeriv_smul, wirtingerFDeriv_smul,
      FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  have htrue_eig := (stinP3Sat_sphereKKT_iff_invMulVec (K_s := 1) (K_t := 1) one_pos K_t_int
    one_pos one_pos one_pos hμ_ne 0 hεb_pos hωb_pos g_hat_b (fun _ ↦ Matrix.PosSemidef.zero)
    z_hat_b (fun _ ↦ Matrix.PosSemidef.zero) hf1).mp hKKT
  have hne_zero := fderiv_stinSatObjP3_ne_zero (K_s := 1) (K_t := 1) one_pos K_t_int hDec
    one_pos one_pos one_pos hμ_ne 0 hεb_pos hωb_pos g_hat_b (fun _ ↦ Matrix.PosSemidef.zero)
    z_hat_b (fun _ ↦ Matrix.PosSemidef.zero) hf_ne
  have hcol_b :
      ∑ j : Fin 1, (hermitianQuadForm (L j) f_bar)⁻¹ • (L j *ᵥ f_bar) ≠
        ((1 : ℕ) : ℝ) • f_bar := by
    intro heq
    rw [Fin.sum_univ_one, Nat.cast_one, one_smul] at heq
    have h0 := congrFun heq (0, 0)
    rw [Pi.smul_apply, Complex.real_smul, hqL0, hL0_mat, streamBlockDiag_diag1_mulVec] at h0
    dsimp only at h0
    rw [hfb0] at h0
    have hr := congrArg Complex.re h0
    norm_num [dL0] at hr
  have h_inv_ne :
      (stinP3MatBOmittedLeakage K_t_int P_s P_t σ_sq μ_b ε_b ω_b g_hat_b Ψ_sat z_hat_b Φ_sat
          f_bar)⁻¹ *ᵥ
          (stinP3MatAOmittedKI K_t_int P_s P_t σ_sq μ_b 0 ω_b g_hat_b Ψ_sat z_hat_b Φ_sat
            f_bar *ᵥ f_bar) ≠
        stinP3EigSat K_t_int P_s P_t σ_sq μ_b 0 ε_b ω_b g_hat_b Ψ_sat z_hat_b Φ_sat f_bar •
          f_bar := fun heq ↦
    hcol_b ((stinP3Sat_omitted_leakage_iff_collinear (K_s := 1) (K_t := 1) one_pos K_t_int
      one_pos one_pos one_pos hμ_ne 0 hεb_pos hωb_pos g_hat_b (fun _ ↦ Matrix.PosSemidef.zero)
      z_hat_b (fun _ ↦ Matrix.PosSemidef.zero) hf1 hKKT).mp heq)
  have hB'_pd := posDef_stinP3MatBOmittedLeakage (K_s := 1) (K_t := 1) one_pos K_t_int one_pos
    one_pos one_pos μ_b hεb_pos hωb_pos g_hat_b (fun _ ↦ Matrix.PosSemidef.zero) z_hat_b
    (fun _ ↦ Matrix.PosSemidef.zero) hf_ne
  have hB'_det : IsUnit (stinP3MatBOmittedLeakage K_t_int P_s P_t σ_sq μ_b ε_b ω_b g_hat_b Ψ_sat
      z_hat_b Φ_sat f_bar).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hB'_pd.isUnit
  have h_mulVec_ne :
      stinP3MatAOmittedKI K_t_int P_s P_t σ_sq μ_b 0 ω_b g_hat_b Ψ_sat z_hat_b Φ_sat f_bar *ᵥ
          f_bar ≠
        stinP3EigSat K_t_int P_s P_t σ_sq μ_b 0 ε_b ω_b g_hat_b Ψ_sat z_hat_b Φ_sat f_bar •
          (stinP3MatBOmittedLeakage K_t_int P_s P_t σ_sq μ_b ε_b ω_b g_hat_b Ψ_sat z_hat_b Φ_sat
            f_bar *ᵥ f_bar) := by
    intro h
    apply h_inv_ne
    calc (stinP3MatBOmittedLeakage K_t_int P_s P_t σ_sq μ_b ε_b ω_b g_hat_b Ψ_sat z_hat_b Φ_sat
            f_bar)⁻¹ *ᵥ
          (stinP3MatAOmittedKI K_t_int P_s P_t σ_sq μ_b 0 ω_b g_hat_b Ψ_sat z_hat_b Φ_sat
            f_bar *ᵥ f_bar)
        = (stinP3MatBOmittedLeakage K_t_int P_s P_t σ_sq μ_b ε_b ω_b g_hat_b Ψ_sat z_hat_b Φ_sat
            f_bar)⁻¹ *ᵥ
          (stinP3EigSat K_t_int P_s P_t σ_sq μ_b 0 ε_b ω_b g_hat_b Ψ_sat z_hat_b Φ_sat f_bar •
            (stinP3MatBOmittedLeakage K_t_int P_s P_t σ_sq μ_b ε_b ω_b g_hat_b Ψ_sat z_hat_b
              Φ_sat f_bar *ᵥ f_bar)) := by rw [h]
      _ = stinP3EigSat K_t_int P_s P_t σ_sq μ_b 0 ε_b ω_b g_hat_b Ψ_sat z_hat_b Φ_sat f_bar •
          (((stinP3MatBOmittedLeakage K_t_int P_s P_t σ_sq μ_b ε_b ω_b g_hat_b Ψ_sat z_hat_b
              Φ_sat f_bar)⁻¹ *
            stinP3MatBOmittedLeakage K_t_int P_s P_t σ_sq μ_b ε_b ω_b g_hat_b Ψ_sat z_hat_b
              Φ_sat f_bar) *ᵥ f_bar) := by rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
      _ = _ := by rw [Matrix.nonsing_inv_mul _ hB'_det, Matrix.one_mulVec]
  exact ⟨hf1, hKKT, htrue_eig, hne_zero, h_inv_ne, h_mulVec_ne⟩

end Papers.arxiv_2309_06325
