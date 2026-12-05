module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaodong Cheng, Tudor C. Ionescu,
   "Time-Domain Moment Matching for Second-Order Systems [Extended Version]", arXiv:2305.01254
   (v3), https://arxiv.org/abs/2305.01254. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01254.FirstOrderDeriv

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Simultaneous Matching of Transfer Functions and Derivatives (Section IV-B Theorem 6)

This module completes the formalization of Section IV-B (`main_V05arXiv_ExtendedVersion.tex`,
lines 1036–1061, and Appendix I, lines 2470–2493) of `arXiv:2305.01254v3` for second-order systems
with position-only output (`C_v = 0`), proving **Theorem 6** (Eq. (42)) along with its repaired
pole-disjointness hypotheses, counterexample, and non-vacuity witness:

1. **Automatic observability/controllability & reduced Sylvester equations**:
   - `isObservable_of_sylvester_isUnit` and `isControllable_of_sylvester_isUnit`: nonsingularity
     of `UpsMat * PiMat` together with `Disjoint (matrixSpectrum S) sys.poleSet` automatically
     ensures both `(S, L)` observability and `(S, Lstar)` controllability.
   - `twoSidedReducedG_deriv_sylvester_identities`, `twoSidedReducedH_deriv_sylvester_identities`,
     and `derivFactorR_twoSidedReducedG`: corrected reduced-model Sylvester equations (repairing the
     misprinted sign `+Lᵀ C Π` to `-Lᵀ C Π` on `line 2487`, missing `Π` in `F₀ = Π† K Π`
     on `line 2473`, and equation reference (14) on `line 2485`).
2. **Exact two-sided error factorization**:
   - `twoSidedReducedG_transferFun_error_factorization`: for any `z ∉ sys.poleSet ∪ redG.poleSet`,
     `Lstar * (sys.transferFun z - redG.transferFun z) * L = (z • 1 - S) * Φ(z) * (z • 1 - S)`
     where `Φ` is `ContDiffAt ℂ ⊤` away from `sys.poleSet ∪ redG.poleSet`.
3. **SISO & MIMO Theorem 6 (`twoSidedReduced_matches_W_and_deriv_siso`,
   `twoSidedReduced_matches_W_and_deriv_mimo_diagonal`)**:
   - SISO simultaneous Hermite matching of all `complexMoment k s` for `k < 2 * mult(s)` and
     `derivComplexMoment k s` for `k < 2 * mult(s) - 1` for both `twoSidedReducedG` and
     `twoSidedReducedH` (in particular matching `W(s)` and `W'(s)` for all `s ∈ σ(S)`), plus the
     diagonal specialization `twoSidedReduced_matches_W_and_deriv_siso_diagonal`.
   - MIMO diagonal tangential matching: right tangential `W_red(α i) *ᵥ l_i = W(α i) *ᵥ l_i`,
     left tangential `r_i ᵥ* W_red(α i) = r_i ᵥ* W(α i)`, and bitangential derivative matching
     `r_i ᵥ* W_red'(α i) *ᵥ l_i = r_i ᵥ* W'(α i) *ᵥ l_i`.
4. **Pole-overlap counterexample & joint non-vacuity witness**:
   - `erratum_thm5_pole_overlap_counterexample`: Hurwitz-stable `Fin 2 → Fin 1` example where
     `0 ∈ σ(S) ∩ redG.poleSet` and `derivComplexMoment redG 0 0 = 0 ≠ 3/4 = derivComplexMoment sys
     0 0`.
   - `exists_firstOrderDeriv_fin2_to_fin1_witness`: Hurwitz-stable `Fin 2 → Fin 1` joint witness
     satisfying Theorems 5 and 6 simultaneously.
-/

public section

namespace Papers.arxiv_2305_01254

open scoped Matrix ContDiff Topology

/-! ### 1. Automatic Observability/Controllability and Reduced Sylvester Identities -/

section SylvesterAndReducedIdentities

/-- Nonsingularity of `UpsMat * PiMat` together with `sys.IsRightSecondOrderSylvester S L PiMat`
and `Disjoint (matrixSpectrum S) sys.poleSet` automatically implies `Matrix.IsObservable S L`. -/
theorem isObservable_of_sylvester_isUnit {n p q ν : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [Fintype ν] [DecidableEq ν] {sys : SecondOrderSystem n p q ℂ}
    {S : Matrix ν ν ℂ} {L : Matrix p ν ℂ} {PiMat : Matrix n ν ℂ} (UpsMat : Matrix ν n ℂ)
    (hSylvR : sys.IsRightSecondOrderSylvester S L PiMat)
    (hdisj : Disjoint (matrixSpectrum S) sys.poleSet) (hUP : IsUnit (UpsMat * PiMat)) :
    Matrix.IsObservable S L := by
  rw [Matrix.isObservable_iff_pbh]
  intro s v hv hSv hLv
  have hs_spec : s ∈ matrixSpectrum S := by
    rw [mem_matrixSpectrum_iff, ← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨v, hv, ?_⟩
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hSv, sub_self]
  have hs_not : s ∉ sys.poleSet := Set.disjoint_left.mp hdisj hs_spec
  have hQdet := (Matrix.isUnit_iff_isUnit_det _).mp
    (SecondOrderSystem.notMem_poleSet_iff_isUnit.mp hs_not)
  have hS2v : (S ^ 2) *ᵥ v = s ^ 2 • v := by
    rw [sq, ← Matrix.mulVec_mulVec, hSv, Matrix.mulVec_smul, hSv, smul_smul, sq]
  have hSylv_v := congrArg (· *ᵥ v) (SecondOrderSystem.isRightSecondOrderSylvester_iff.mp hSylvR)
  simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hS2v, hSv, Matrix.mulVec_smul, hLv,
    Matrix.mulVec_zero] at hSylv_v
  have hQ_Piv : Matrix.quadPencilEval sys.M sys.D sys.K s *ᵥ (PiMat *ᵥ v) = 0 := by
    rwa [Matrix.quadPencilEval_def, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec]
  have hPiv : PiMat *ᵥ v = 0 := by
    have h := congrArg ((Matrix.quadPencilEval sys.M sys.D sys.K s)⁻¹ *ᵥ ·) hQ_Piv
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hQdet, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h
  have hUP_v : (UpsMat * PiMat) *ᵥ v = 0 := by
    rw [← Matrix.mulVec_mulVec, hPiv, Matrix.mulVec_zero]
  have hUPdet := (Matrix.isUnit_iff_isUnit_det _).mp hUP
  have hv0 : v = 0 := by
    have h := congrArg ((UpsMat * PiMat)⁻¹ *ᵥ ·) hUP_v
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hUPdet, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h
  exact hv hv0

/-- Nonsingularity of `UpsMat * PiMat` together with
`S ^ 2 * UpsMat * M + S * UpsMat * D + UpsMat * K = -(Lstar * Cp)` and
`Disjoint (matrixSpectrum S) sys.poleSet` automatically implies `Matrix.IsControllable S Lstar`. -/
theorem isControllable_of_sylvester_isUnit {n p q ν : Type*} [Fintype n] [DecidableEq n]
    [Fintype q] [Fintype ν] [DecidableEq ν] {sys : SecondOrderSystem n p q ℂ}
    {S : Matrix ν ν ℂ} {Lstar : Matrix ν q ℂ} (PiMat : Matrix n ν ℂ) {UpsMat : Matrix ν n ℂ}
    (hSylvL : S ^ 2 * UpsMat * sys.M + S * UpsMat * sys.D + UpsMat * sys.K = -(Lstar * sys.Cp))
    (hdisj : Disjoint (matrixSpectrum S) sys.poleSet) (hUP : IsUnit (UpsMat * PiMat)) :
    Matrix.IsControllable S Lstar := by
  rw [Matrix.isControllable_iff_isObservable_transpose_field, Matrix.isObservable_iff_pbh]
  intro s w hw hSTw hLT
  have hwS : w ᵥ* S = s • w := by rwa [← Matrix.mulVec_transpose]
  have hwL : w ᵥ* Lstar = 0 := by rwa [← Matrix.mulVec_transpose]
  have hs_spec : s ∈ matrixSpectrum S := by
    rw [← matrixSpectrum_transpose, mem_matrixSpectrum_iff, ← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨w, hw, ?_⟩
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hSTw, sub_self]
  have hs_not : s ∉ sys.poleSet := Set.disjoint_left.mp hdisj hs_spec
  have hQdet := (Matrix.isUnit_iff_isUnit_det _).mp
    (SecondOrderSystem.notMem_poleSet_iff_isUnit.mp hs_not)
  have hwS2 : w ᵥ* (S ^ 2) = s ^ 2 • w := by
    rw [sq, ← Matrix.vecMul_vecMul, hwS, Matrix.smul_vecMul, hwS, smul_smul, sq]
  have hwS2M : w ᵥ* (S ^ 2 * UpsMat * sys.M) = s ^ 2 • ((w ᵥ* UpsMat) ᵥ* sys.M) := by
    rw [← Matrix.vecMul_vecMul w (S ^ 2 * UpsMat), ← Matrix.vecMul_vecMul w (S ^ 2), hwS2,
      Matrix.smul_vecMul, Matrix.smul_vecMul]
  have hwSD : w ᵥ* (S * UpsMat * sys.D) = s • ((w ᵥ* UpsMat) ᵥ* sys.D) := by
    rw [← Matrix.vecMul_vecMul w (S * UpsMat), ← Matrix.vecMul_vecMul w S, hwS,
      Matrix.smul_vecMul, Matrix.smul_vecMul]
  have hwK : w ᵥ* (UpsMat * sys.K) = (w ᵥ* UpsMat) ᵥ* sys.K := by rw [← Matrix.vecMul_vecMul]
  have hwR : w ᵥ* (-(Lstar * sys.Cp)) = 0 := by
    rw [Matrix.vecMul_neg, ← Matrix.vecMul_vecMul, hwL, Matrix.zero_vecMul, neg_zero]
  have hSylv_w := congrArg (w ᵥ* ·) hSylvL
  rw [Matrix.vecMul_add, Matrix.vecMul_add, hwS2M, hwSD, hwK, hwR] at hSylv_w
  have hUQ_w : (w ᵥ* UpsMat) ᵥ* Matrix.quadPencilEval sys.M sys.D sys.K s = 0 := by
    rwa [Matrix.quadPencilEval_def, Matrix.vecMul_add, Matrix.vecMul_add, Matrix.vecMul_smul,
      Matrix.vecMul_smul]
  have hwU : w ᵥ* UpsMat = 0 := by
    have h := congrArg (· ᵥ* (Matrix.quadPencilEval sys.M sys.D sys.K s)⁻¹) hUQ_w
    rwa [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hQdet, Matrix.vecMul_one,
      Matrix.zero_vecMul] at h
  have hwUP : w ᵥ* (UpsMat * PiMat) = 0 := by
    rw [← Matrix.vecMul_vecMul, hwU, Matrix.zero_vecMul]
  have hUPdet := (Matrix.isUnit_iff_isUnit_det _).mp hUP
  have hw0 : w = 0 := by
    have h := congrArg (· ᵥ* (UpsMat * PiMat)⁻¹) hwUP
    rwa [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hUPdet, Matrix.vecMul_one,
      Matrix.zero_vecMul] at h
  exact hw hw0

/-- **Corrected reduced-model Sylvester equations for `twoSidedReducedG` (Appendix I,
`main_V05arXiv_ExtendedVersion.tex:2470–2514`)**:
fixes the misprinted sign `+L^* C Π` to `-(Lstar * redG.Cp)` and confirms
`redG.K = (UpsMat * PiMat)⁻¹ * UpsMat * sys.K * PiMat`. -/
theorem twoSidedReducedG_deriv_sylvester_identities {n p q ν 𝕜 : Type*} [Fintype n] [Fintype p]
    [Fintype q] [Fintype ν] [DecidableEq ν] [CommRing 𝕜]
    {sys : SecondOrderSystem n p q 𝕜} {S : Matrix ν ν 𝕜} {L : Matrix p ν 𝕜}
    {Lstar : Matrix ν q 𝕜} {PiMat : Matrix n ν 𝕜} {UpsMat : Matrix ν n 𝕜}
    (hSylvR : sys.IsRightSecondOrderSylvester S L PiMat)
    (hSylvL : S ^ 2 * UpsMat * sys.M + S * UpsMat * sys.D + UpsMat * sys.K = -(Lstar * sys.Cp))
    (hUP : IsUnit (UpsMat * PiMat)) :
    let redG := twoSidedReducedG sys PiMat UpsMat
    redG.IsRightSecondOrderSylvester S L 1 ∧
      S ^ 2 * (UpsMat * PiMat) * redG.M + S * (UpsMat * PiMat) * redG.D +
        (UpsMat * PiMat) * redG.K = -(Lstar * redG.Cp) := by
  have hUPdet := (Matrix.isUnit_iff_isUnit_det _).mp hUP
  have hR_fam := twoSidedReducedG_eq_reducedFamilyG UpsMat hSylvR
  have hR : (twoSidedReducedG sys PiMat UpsMat).IsRightSecondOrderSylvester S L 1 := by
    rw [hR_fam]; exact isRightSecondOrderSylvester_reducedFamilyG_one sys S L PiMat _ _ _ _
  have hcancel : ∀ X : Matrix n ν 𝕜,
      UpsMat * (PiMat * ((UpsMat * PiMat)⁻¹ * (UpsMat * X))) = UpsMat * X := fun X ↦ by
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv _ hUPdet, Matrix.one_mul]
  have hL_raw := congrArg (· * PiMat) hSylvL
  simp only [Matrix.add_mul, Matrix.neg_mul, Matrix.mul_assoc] at hL_raw
  refine ⟨hR, ?_⟩
  simp only [twoSidedReducedG_M, twoSidedReducedG_D, twoSidedReducedG_K, twoSidedReducedG_Cp,
    Matrix.mul_assoc]
  rw [hcancel (sys.M * PiMat), hcancel (sys.D * PiMat), hcancel (sys.K * PiMat)]
  exact hL_raw

/-- **Corrected reduced-model Sylvester equations for `twoSidedReducedH` (Appendix I,
`main_V05arXiv_ExtendedVersion.tex:2470–2514`)**:
`redH.IsRightSecondOrderSylvester S L (UpsMat * PiMat)` and
`S ^ 2 * redH.M + S * redH.D + redH.K = -(Lstar * redH.Cp)`. -/
theorem twoSidedReducedH_deriv_sylvester_identities {n p q ν 𝕜 : Type*} [Fintype n] [Fintype p]
    [Fintype q] [Fintype ν] [DecidableEq ν] [CommRing 𝕜]
    {sys : SecondOrderSystem n p q 𝕜} {S : Matrix ν ν 𝕜} {L : Matrix p ν 𝕜}
    {Lstar : Matrix ν q 𝕜} {PiMat : Matrix n ν 𝕜} {UpsMat : Matrix ν n 𝕜}
    (hSylvR : sys.IsRightSecondOrderSylvester S L PiMat)
    (hSylvL : S ^ 2 * UpsMat * sys.M + S * UpsMat * sys.D + UpsMat * sys.K = -(Lstar * sys.Cp))
    (hUP : IsUnit (UpsMat * PiMat)) :
    let redH := twoSidedReducedH sys PiMat UpsMat
    redH.IsRightSecondOrderSylvester S L (UpsMat * PiMat) ∧
      S ^ 2 * redH.M + S * redH.D + redH.K = -(Lstar * redH.Cp) := by
  refine ⟨isRightSecondOrderSylvester_twoSidedReducedH UpsMat hUP hSylvR, ?_⟩
  have hL_raw := congrArg (· * (PiMat * (UpsMat * PiMat)⁻¹)) hSylvL
  simp only [twoSidedReducedH_M, twoSidedReducedH_D, twoSidedReducedH_K, twoSidedReducedH_Cp,
    Matrix.add_mul, Matrix.neg_mul, Matrix.mul_assoc] at hL_raw ⊢
  exact hL_raw

/-- **Reduced derivative-factor identity (Appendix I,
`main_V05arXiv_ExtendedVersion.tex:2470–2514`)**:
`2 s F₂ + F₁ = P * UpsMat * (2 s M + D) * PiMat` and the corresponding formula for
`derivFactorR (twoSidedReducedG sys PiMat UpsMat) s`. -/
theorem derivFactorR_twoSidedReducedG {n p q ν 𝕜 : Type*} [Fintype n] [Fintype ν]
    [DecidableEq ν] [CommRing 𝕜] (sys : SecondOrderSystem n p q 𝕜)
    (PiMat : Matrix n ν 𝕜) (UpsMat : Matrix ν n 𝕜) (s : 𝕜) :
    let redG := twoSidedReducedG sys PiMat UpsMat
    let P := (UpsMat * PiMat)⁻¹
    (2 : 𝕜) • s • redG.M + redG.D = P * UpsMat * ((2 : 𝕜) • s • sys.M + sys.D) * PiMat ∧
      derivFactorR redG s =
        P * UpsMat * ((2 : 𝕜) • s • sys.M + sys.D) * PiMat *
          (Matrix.quadPencilEval redG.M redG.D redG.K s)⁻¹ * (P * UpsMat * sys.B) := by
  have h1 : (2 : 𝕜) • s • (twoSidedReducedG sys PiMat UpsMat).M +
      (twoSidedReducedG sys PiMat UpsMat).D =
      (UpsMat * PiMat)⁻¹ * UpsMat * ((2 : 𝕜) • s • sys.M + sys.D) * PiMat := by
    simp only [twoSidedReducedG_M, twoSidedReducedG_D, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  refine ⟨h1, ?_⟩
  rw [derivFactorR_def, h1, twoSidedReducedG_B, Matrix.mul_assoc ((UpsMat * PiMat)⁻¹ * UpsMat)]

end SylvesterAndReducedIdentities

/-! ### 2. Exact Two-Sided Error Factorization and Smoothness -/

section ErrorFactorization

private lemma matrix_mul_apply_contDiffAt {a b c : Type*} [Fintype b]
    (A : ℂ → Matrix a b ℂ) (B : ℂ → Matrix b c ℂ) {s : ℂ}
    (hA : ∀ i k, ContDiffAt ℂ ⊤ (fun z ↦ A z i k) s)
    (hB : ∀ k j, ContDiffAt ℂ ⊤ (fun z ↦ B z k j) s) (i : a) (j : c) :
    ContDiffAt ℂ ⊤ (fun z ↦ (A z * B z) i j) s := by
  rw [show (fun z ↦ (A z * B z) i j) = fun z ↦ ∑ k : b, A z i k * B z k j from rfl]
  exact ContDiffAt.sum fun k _ ↦ (hA i k).mul (hB k j)

/-- Exact inner factor `Φ(z)` for the two-sided error
`Lstar * (sys.transferFun z - redG.transferFun z) * L = (z • 1 - S) * Φ(z) * (z • 1 - S)`. -/
noncomputable def twoSidedErrorFactor {n p q ν : Type*} [Fintype n] [DecidableEq n]
    [Fintype ν] [DecidableEq ν] (sys : SecondOrderSystem n p q ℂ)
    (S : Matrix ν ν ℂ) (PiMat : Matrix n ν ℂ) (UpsMat : Matrix ν n ℂ) (z : ℂ) :
    Matrix ν ν ℂ :=
  let redG := twoSidedReducedG sys PiMat UpsMat;
  let PiDag := (UpsMat * PiMat)⁻¹ * UpsMat;
  let E := (Matrix.quadPencilEval sys.M sys.D sys.K z)⁻¹ -
    PiMat * (Matrix.quadPencilEval redG.M redG.D redG.K z)⁻¹ * PiDag;
  -(((z • (1 : Matrix ν ν ℂ) + S) * UpsMat * sys.M + UpsMat * sys.D) * E *
    (sys.M * PiMat * (z • (1 : Matrix ν ν ℂ) + S) + sys.D * PiMat))

theorem twoSidedErrorFactor_def {n p q ν : Type*} [Fintype n] [DecidableEq n]
    [Fintype ν] [DecidableEq ν] (sys : SecondOrderSystem n p q ℂ)
    (S : Matrix ν ν ℂ) (PiMat : Matrix n ν ℂ) (UpsMat : Matrix ν n ℂ) (z : ℂ) :
    twoSidedErrorFactor sys S PiMat UpsMat z =
      let redG := twoSidedReducedG sys PiMat UpsMat;
      let PiDag := (UpsMat * PiMat)⁻¹ * UpsMat;
      let E := (Matrix.quadPencilEval sys.M sys.D sys.K z)⁻¹ -
        PiMat * (Matrix.quadPencilEval redG.M redG.D redG.K z)⁻¹ * PiDag;
      -(((z • (1 : Matrix ν ν ℂ) + S) * UpsMat * sys.M + UpsMat * sys.D) * E *
        (sys.M * PiMat * (z • (1 : Matrix ν ν ℂ) + S) + sys.D * PiMat)) := by rfl

/-- Smoothness (`ContDiffAt ℂ ⊤`) of every entry of `twoSidedErrorFactor` away from
`sys.poleSet ∪ redG.poleSet`. -/
theorem contDiffAt_twoSidedErrorFactor_apply {n p q ν : Type*} [Fintype n] [DecidableEq n]
    [Fintype ν] [DecidableEq ν] (sys : SecondOrderSystem n p q ℂ)
    (S : Matrix ν ν ℂ) (PiMat : Matrix n ν ℂ) (UpsMat : Matrix ν n ℂ) {s : ℂ}
    (hs_sys : s ∉ sys.poleSet)
    (hs_red : s ∉ (twoSidedReducedG sys PiMat UpsMat).poleSet) (i j : ν) :
    ContDiffAt ℂ ⊤ (fun z : ℂ ↦ twoSidedErrorFactor sys S PiMat UpsMat z i j) s := by
  let redG := twoSidedReducedG sys PiMat UpsMat
  let PiDag : Matrix ν n ℂ := (UpsMat * PiMat)⁻¹ * UpsMat
  have hQs := SecondOrderSystem.notMem_poleSet_iff_isUnit.mp hs_sys
  have hQred := SecondOrderSystem.notMem_poleSet_iff_isUnit.mp hs_red
  have hL : ∀ r c, ContDiffAt ℂ ⊤
      (fun z : ℂ ↦ ((z • (1 : Matrix ν ν ℂ) + S) * UpsMat * sys.M + UpsMat * sys.D) r c) s := by
    intro r c
    have hfun : (fun z : ℂ ↦
          ((z • (1 : Matrix ν ν ℂ) + S) * UpsMat * sys.M + UpsMat * sys.D) r c) =
        fun z : ℂ ↦ z * (UpsMat * sys.M) r c + (S * UpsMat * sys.M + UpsMat * sys.D) r c := by
      ext z; simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul]; abel
    rw [hfun]; exact (contDiffAt_id.mul contDiffAt_const).add contDiffAt_const
  have hR : ∀ r c, ContDiffAt ℂ ⊤
      (fun z : ℂ ↦ (sys.M * PiMat * (z • (1 : Matrix ν ν ℂ) + S) + sys.D * PiMat) r c) s := by
    intro r c
    have hfun : (fun z : ℂ ↦
          (sys.M * PiMat * (z • (1 : Matrix ν ν ℂ) + S) + sys.D * PiMat) r c) =
        fun z : ℂ ↦ z * (sys.M * PiMat) r c + (sys.M * PiMat * S + sys.D * PiMat) r c := by
      ext z; simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul]; abel
    rw [hfun]; exact (contDiffAt_id.mul contDiffAt_const).add contDiffAt_const
  have hE : ∀ r c, ContDiffAt ℂ ⊤
      (fun z : ℂ ↦ ((Matrix.quadPencilEval sys.M sys.D sys.K z)⁻¹ -
        PiMat * (Matrix.quadPencilEval redG.M redG.D redG.K z)⁻¹ * PiDag) r c) s :=
    fun r c ↦ by
      refine (contDiffAt_quadPencil_inv_apply sys.M sys.D sys.K hQs r c).sub ?_
      refine matrix_mul_apply_contDiffAt
        (fun z ↦ PiMat * (Matrix.quadPencilEval redG.M redG.D redG.K z)⁻¹) (fun _ ↦ PiDag)
        (matrix_mul_apply_contDiffAt (fun _ ↦ PiMat)
          (fun z ↦ (Matrix.quadPencilEval redG.M redG.D redG.K z)⁻¹)
          (fun _ _ ↦ contDiffAt_const)
          (fun a b ↦ contDiffAt_quadPencil_inv_apply redG.M redG.D redG.K hQred a b))
        (fun _ _ ↦ contDiffAt_const) r c
  have hfull : ContDiffAt ℂ ⊤ (fun z : ℂ ↦
      (((z • (1 : Matrix ν ν ℂ) + S) * UpsMat * sys.M + UpsMat * sys.D) *
        ((Matrix.quadPencilEval sys.M sys.D sys.K z)⁻¹ -
          PiMat * (Matrix.quadPencilEval redG.M redG.D redG.K z)⁻¹ * PiDag) *
        (sys.M * PiMat * (z • (1 : Matrix ν ν ℂ) + S) + sys.D * PiMat)) i j) s :=
    matrix_mul_apply_contDiffAt _ _ (matrix_mul_apply_contDiffAt _ _ hL hE) hR i j
  simpa only [twoSidedErrorFactor_def, Matrix.neg_apply] using hfull.neg

/-- **Exact two-sided matrix error identity (Appendix I,
`main_V05arXiv_ExtendedVersion.tex:2470–2514`)**:
for `sys.Cv = 0` and any regular point `z ∉ sys.poleSet ∪ redG.poleSet`,
`Lstar * (sys.transferFun z - redG.transferFun z) * L =
  (z • 1 - S) * twoSidedErrorFactor sys S PiMat UpsMat z * (z • 1 - S)`. -/
theorem twoSidedReducedG_transferFun_error_factorization {n p q ν : Type*} [Fintype n]
    [DecidableEq n] [Fintype p] [Fintype q] [Fintype ν] [DecidableEq ν]
    {sys : SecondOrderSystem n p q ℂ} (hCv : sys.Cv = 0)
    {S : Matrix ν ν ℂ} {L : Matrix p ν ℂ} {Lstar : Matrix ν q ℂ}
    {PiMat : Matrix n ν ℂ} {UpsMat : Matrix ν n ℂ}
    (hSylvR : sys.IsRightSecondOrderSylvester S L PiMat)
    (hSylvL : S ^ 2 * UpsMat * sys.M + S * UpsMat * sys.D + UpsMat * sys.K = -(Lstar * sys.Cp))
    (hUP : IsUnit (UpsMat * PiMat))
    {z : ℂ} (hz_sys : z ∉ sys.poleSet)
    (hz_red : z ∉ (twoSidedReducedG sys PiMat UpsMat).poleSet) :
    let redG := twoSidedReducedG sys PiMat UpsMat
    Lstar * (sys.transferFun z - redG.transferFun z) * L =
      (z • (1 : Matrix ν ν ℂ) - S) * twoSidedErrorFactor sys S PiMat UpsMat z *
        (z • (1 : Matrix ν ν ℂ) - S) := by
  let redG := twoSidedReducedG sys PiMat UpsMat
  let PiDag : Matrix ν n ℂ := (UpsMat * PiMat)⁻¹ * UpsMat
  let Qz := Matrix.quadPencilEval sys.M sys.D sys.K z
  let Qrz := Matrix.quadPencilEval redG.M redG.D redG.K z
  let E : Matrix n n ℂ := Qz⁻¹ - PiMat * Qrz⁻¹ * PiDag
  have hUPdet := (Matrix.isUnit_iff_isUnit_det _).mp hUP
  have hQzdet := (Matrix.isUnit_iff_isUnit_det _).mp
    (SecondOrderSystem.notMem_poleSet_iff_isUnit.mp hz_sys)
  have hQrzdet := (Matrix.isUnit_iff_isUnit_det _).mp
    (SecondOrderSystem.notMem_poleSet_iff_isUnit.mp hz_red)
  have hQrz_eq : Qrz = PiDag * Qz * PiMat := by
    simp only [Qrz, redG, Qz, PiDag, Matrix.quadPencilEval_def, twoSidedReducedG_M,
      twoSidedReducedG_D, twoSidedReducedG_K, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_assoc]
  have hUP_PiDag : (UpsMat * PiMat) * PiDag = UpsMat := by
    dsimp [PiDag]; rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hUPdet, Matrix.one_mul]
  have hPiDag_E : PiDag * Qz * E = 0 := by
    dsimp [E]
    rw [Matrix.mul_sub, Matrix.mul_assoc PiDag Qz Qz⁻¹, Matrix.mul_nonsing_inv _ hQzdet,
      Matrix.mul_one]
    have h2 : PiDag * Qz * (PiMat * Qrz⁻¹ * PiDag) = PiDag := by
      calc PiDag * Qz * (PiMat * Qrz⁻¹ * PiDag)
          = (PiDag * Qz * PiMat) * Qrz⁻¹ * PiDag := by simp only [Matrix.mul_assoc]
        _ = Qrz * Qrz⁻¹ * PiDag := by rw [← hQrz_eq]
        _ = PiDag := by rw [Matrix.mul_nonsing_inv _ hQrzdet, Matrix.one_mul]
    rw [h2, sub_self]
  have hUps_E : UpsMat * Qz * E = 0 := by
    calc UpsMat * Qz * E = ((UpsMat * PiMat) * PiDag) * Qz * E := by rw [hUP_PiDag]
      _ = (UpsMat * PiMat) * (PiDag * Qz * E) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hPiDag_E, Matrix.mul_zero]
  have hE_Pi : E * Qz * PiMat = 0 := by
    dsimp [E]
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.nonsing_inv_mul _ hQzdet, Matrix.one_mul]
    have h2 : PiMat * Qrz⁻¹ * PiDag * Qz * PiMat = PiMat := by
      calc PiMat * Qrz⁻¹ * PiDag * Qz * PiMat
          = PiMat * (Qrz⁻¹ * (PiDag * Qz * PiMat)) := by simp only [Matrix.mul_assoc]
        _ = PiMat * (Qrz⁻¹ * Qrz) := by rw [← hQrz_eq]
        _ = PiMat := by rw [Matrix.nonsing_inv_mul _ hQrzdet, Matrix.mul_one]
    rw [h2, sub_self]
  have hdiff_tf : sys.transferFun z - redG.transferFun z = sys.Cp * E * sys.B := by
    rw [SecondOrderSystem.transferFun_def, SecondOrderSystem.transferFun_def]
    simp only [redG, twoSidedReducedG_Cv, twoSidedReducedG_Cp, twoSidedReducedG_B, hCv,
      Matrix.zero_mul, smul_zero, add_zero]
    simp only [E, Qz, Qrz, PiDag, redG, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  have hdiffS : (z ^ 2 • (1 : Matrix ν ν ℂ) - S ^ 2) =
      (z • (1 : Matrix ν ν ℂ) - S) * (z • (1 : Matrix ν ν ℂ) + S) := by
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, sq]
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hdiffS' : (z ^ 2 • (1 : Matrix ν ν ℂ) - S ^ 2) =
      (z • (1 : Matrix ν ν ℂ) + S) * (z • (1 : Matrix ν ν ℂ) - S) := by
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, sq]
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hLfac : Lstar * sys.Cp = (z • (1 : Matrix ν ν ℂ) - S) *
      ((z • (1 : Matrix ν ν ℂ) + S) * UpsMat * sys.M + UpsMat * sys.D) - UpsMat * Qz := by
    have hUK : UpsMat * sys.K = -(Lstar * sys.Cp) - S ^ 2 * UpsMat * sys.M - S * UpsMat * sys.D :=
      by rw [← hSylvL]; abel
    have hUQ : UpsMat * Qz =
        (z • (1 : Matrix ν ν ℂ) - S) *
          ((z • (1 : Matrix ν ν ℂ) + S) * UpsMat * sys.M + UpsMat * sys.D) - Lstar * sys.Cp := by
      dsimp [Qz]; rw [Matrix.quadPencilEval_def, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul,
        Matrix.mul_smul, hUK]
      calc z ^ 2 • (UpsMat * sys.M) + z • (UpsMat * sys.D) +
            (-(Lstar * sys.Cp) - S ^ 2 * UpsMat * sys.M - S * UpsMat * sys.D)
          = (z ^ 2 • (1 : Matrix ν ν ℂ) - S ^ 2) * (UpsMat * sys.M) +
              (z • (1 : Matrix ν ν ℂ) - S) * (UpsMat * sys.D) - Lstar * sys.Cp := by
            simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc]; abel
        _ = (z • (1 : Matrix ν ν ℂ) - S) *
              ((z • (1 : Matrix ν ν ℂ) + S) * UpsMat * sys.M + UpsMat * sys.D) -
              Lstar * sys.Cp := by
            rw [hdiffS]; simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    rw [hUQ]; abel
  have hRfac : sys.B * L = Qz * PiMat -
      (sys.M * PiMat * (z • (1 : Matrix ν ν ℂ) + S) + sys.D * PiMat) *
        (z • (1 : Matrix ν ν ℂ) - S) := by
    have hK : sys.K * PiMat = sys.B * L - sys.M * PiMat * S ^ 2 - sys.D * PiMat * S := by
      rw [← SecondOrderSystem.isRightSecondOrderSylvester_iff.mp hSylvR]; abel
    have hQP : Qz * PiMat =
        (sys.M * PiMat * (z • (1 : Matrix ν ν ℂ) + S) + sys.D * PiMat) *
          (z • (1 : Matrix ν ν ℂ) - S) + sys.B * L := by
      dsimp [Qz]; rw [Matrix.quadPencilEval_def, Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul,
        Matrix.smul_mul, hK]
      calc z ^ 2 • (sys.M * PiMat) + z • (sys.D * PiMat) +
            (sys.B * L - sys.M * PiMat * S ^ 2 - sys.D * PiMat * S)
          = (sys.M * PiMat) * (z ^ 2 • (1 : Matrix ν ν ℂ) - S ^ 2) +
              (sys.D * PiMat) * (z • (1 : Matrix ν ν ℂ) - S) + sys.B * L := by
            simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_assoc]; abel
        _ = (sys.M * PiMat * (z • (1 : Matrix ν ν ℂ) + S) + sys.D * PiMat) *
              (z • (1 : Matrix ν ν ℂ) - S) + sys.B * L := by
            rw [hdiffS']; simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    rw [hQP]; abel
  let A_z := (z • (1 : Matrix ν ν ℂ) + S) * UpsMat * sys.M + UpsMat * sys.D
  let B_z := sys.M * PiMat * (z • (1 : Matrix ν ν ℂ) + S) + sys.D * PiMat
  have hstep1 : Lstar * sys.Cp * E = (z • (1 : Matrix ν ν ℂ) - S) * A_z * E := by
    calc Lstar * sys.Cp * E
        = ((z • (1 : Matrix ν ν ℂ) - S) * A_z - UpsMat * Qz) * E := by rw [hLfac]
      _ = (z • (1 : Matrix ν ν ℂ) - S) * A_z * E - UpsMat * Qz * E := by rw [Matrix.sub_mul]
      _ = (z • (1 : Matrix ν ν ℂ) - S) * A_z * E := by rw [hUps_E, sub_zero]
  have hstep2 : E * (sys.B * L) = -(E * B_z * (z • (1 : Matrix ν ν ℂ) - S)) := by
    calc E * (sys.B * L)
        = E * (Qz * PiMat - B_z * (z • (1 : Matrix ν ν ℂ) - S)) := by rw [hRfac]
      _ = E * Qz * PiMat - E * B_z * (z • (1 : Matrix ν ν ℂ) - S) := by
          rw [Matrix.mul_sub]; simp only [Matrix.mul_assoc]
      _ = -(E * B_z * (z • (1 : Matrix ν ν ℂ) - S)) := by rw [hE_Pi, zero_sub]
  calc Lstar * (sys.transferFun z - redG.transferFun z) * L
      = Lstar * (sys.Cp * E * sys.B) * L := by rw [hdiff_tf]
    _ = (Lstar * sys.Cp * E) * (sys.B * L) := by simp only [Matrix.mul_assoc]
    _ = ((z • (1 : Matrix ν ν ℂ) - S) * A_z * E) * (sys.B * L) := by rw [hstep1]
    _ = (z • (1 : Matrix ν ν ℂ) - S) * A_z * (E * (sys.B * L)) := by simp only [Matrix.mul_assoc]
    _ = (z • (1 : Matrix ν ν ℂ) - S) * A_z * (-(E * B_z * (z • (1 : Matrix ν ν ℂ) - S))) := by
        rw [hstep2]
    _ = (z • (1 : Matrix ν ν ℂ) - S) * twoSidedErrorFactor sys S PiMat UpsMat z *
          (z • (1 : Matrix ν ν ℂ) - S) := by
        dsimp only [A_z, B_z, E, Qz, Qrz, PiDag, redG]
        rw [twoSidedErrorFactor_def]
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]

end ErrorFactorization

/-! ### 3. SISO Simultaneous `W` and `W'` (Hermite) Moment Matching (Theorem 5) -/

section SISOTheorem5

open Polynomial in
private lemma smul_one_sub_pow_matching {ν : Type*} [Fintype ν] [DecidableEq ν]
    (S : Matrix ν ν ℂ) (s : ℂ) (r : ℕ) :
    (s • (1 : Matrix ν ν ℂ) - S) ^ r = (-1 : ℂ) ^ r • Polynomial.aeval S ((X - C s) ^ r) := by
  rw [show s • (1 : Matrix ν ν ℂ) - S = (-1 : ℂ) • (S - s • (1 : Matrix ν ν ℂ)) by ext i j; simp,
    smul_pow, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one]

open Polynomial in
private lemma exists_jordan_vec_matching {ν : Type*} [Fintype ν] [DecidableEq ν]
    {S : Matrix ν ν ℂ} {L : Matrix (Fin 1) ν ℂ} (hobs : Matrix.IsObservable S L)
    {s : ℂ} {k : ℕ} (hk : k < S.charpoly.rootMultiplicity s) :
    ∃ v : ν → ℂ, ((s • (1 : Matrix ν ν ℂ) - S) ^ (k + 1)) *ᵥ v = 0 ∧
      ((L * (s • (1 : Matrix ν ν ℂ) - S) ^ k) *ᵥ v) 0 ≠ 0 := by
  have hmin := isNonderogatory_of_isObservable_siso hobs
  obtain ⟨g, hg_eq, _⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd S.charpoly S.charpoly_monic.ne_zero s
  let p₀ : ℂ[X] := (X - C s) ^ (S.charpoly.rootMultiplicity s - (k + 1)) * g
  let q₀ : ℂ[X] := (X - C s) ^ k * p₀
  have hq_mul : (X - C s) * q₀ = S.charpoly := by
    dsimp [q₀, p₀]; rw [← mul_assoc, ← mul_assoc, ← pow_succ', ← pow_add,
      show k + 1 + (S.charpoly.rootMultiplicity s - (k + 1)) = S.charpoly.rootMultiplicity s by
        omega, ← hg_eq]
  have hq_ne : q₀ ≠ 0 := fun h0 ↦ S.charpoly_monic.ne_zero (by rw [← hq_mul, h0, mul_zero])
  have hdeg_lt : q₀.natDegree < (minpoly ℂ S).natDegree := by
    rw [hmin, ← hq_mul, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero s) hq_ne,
      Polynomial.natDegree_X_sub_C]; omega
  have haev_ne : Polynomial.aeval S q₀ ≠ 0 := fun haev0 ↦
    not_le_of_gt hdeg_lt (Polynomial.natDegree_le_of_dvd (minpoly.dvd ℂ S haev0) hq_ne)
  obtain ⟨j, hj⟩ : ∃ j : ν, (Polynomial.aeval S q₀) *ᵥ Pi.single j 1 ≠ 0 := by
    by_contra hall; push Not at hall; apply haev_ne
    ext i j; simpa [Matrix.mulVec_single] using congrFun (hall j) i
  let v : ν → ℂ := (Polynomial.aeval S p₀) *ᵥ Pi.single j 1
  have hv_k : ((s • (1 : Matrix ν ν ℂ) - S) ^ k) *ᵥ v =
      (-1 : ℂ) ^ k • ((Polynomial.aeval S q₀) *ᵥ Pi.single j 1) := by
    dsimp [v, q₀]; rw [smul_one_sub_pow_matching, Matrix.smul_mulVec, Matrix.mulVec_mulVec,
      ← map_mul]
  have hv_succ : ((s • (1 : Matrix ν ν ℂ) - S) ^ (k + 1)) *ᵥ v = 0 := by
    have h1 : (X - C s) ^ (k + 1) * p₀ = S.charpoly := by rw [pow_succ', mul_assoc]; exact hq_mul
    dsimp [v]; rw [smul_one_sub_pow_matching, Matrix.smul_mulVec, Matrix.mulVec_mulVec, ← map_mul,
      h1, Matrix.aeval_self_charpoly, Matrix.zero_mulVec, smul_zero]
  refine ⟨v, hv_succ, fun h0 ↦ ?_⟩
  let w : ν → ℂ := ((s • (1 : Matrix ν ν ℂ) - S) ^ k) *ᵥ v
  have hw_ne : w ≠ 0 := by
    dsimp [w]; rw [hv_k]; exact smul_ne_zero (pow_ne_zero k (by norm_num)) hj
  have hSw : S *ᵥ w = s • w := by
    have hNw : (s • (1 : Matrix ν ν ℂ) - S) *ᵥ w = 0 := by
      dsimp [w]; rw [Matrix.mulVec_mulVec, ← pow_succ', hv_succ]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hNw
    exact hNw.symm
  apply Matrix.isObservable_iff_pbh.mp hobs s w hw_ne hSw
  ext r; rw [Fin.eq_zero r, Pi.zero_apply, Matrix.mulVec_mulVec]; exact h0

private noncomputable def polyJordanLift {ν : Type*} [Fintype ν] [DecidableEq ν]
    (S : Matrix ν ν ℂ) (s : ℂ) (m' : ℕ) (v : ν → ℂ) (z : ℂ) : ν → ℂ :=
  ∑ j ∈ Finset.range (m' + 1),
    ((-1 : ℂ) ^ j * (z - s) ^ (m' - j)) • (((s • (1 : Matrix ν ν ℂ) - S) ^ j) *ᵥ v)

private lemma polyJordanLift_eval {ν : Type*} [Fintype ν] [DecidableEq ν]
    (S : Matrix ν ν ℂ) (s : ℂ) (m' : ℕ) (v : ν → ℂ) :
    polyJordanLift S s m' v s =
      (-1 : ℂ) ^ m' • (((s • (1 : Matrix ν ν ℂ) - S) ^ m') *ᵥ v) := by
  dsimp [polyJordanLift]
  rw [Finset.sum_range_succ]
  have hzero : ∑ j ∈ Finset.range m',
      ((-1 : ℂ) ^ j * (s - s) ^ (m' - j)) • (((s • (1 : Matrix ν ν ℂ) - S) ^ j) *ᵥ v) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjm : j < m' := Finset.mem_range.mp hj
    rw [sub_self, zero_pow (by omega), mul_zero, zero_smul]
  rw [hzero, zero_add, Nat.sub_self, pow_zero, mul_one]

private lemma polyJordanLift_contDiffAt {ν : Type*} [Fintype ν] [DecidableEq ν]
    (S : Matrix ν ν ℂ) (s : ℂ) (m' : ℕ) (v : ν → ℂ) (z₀ : ℂ) (i : ν) :
    ContDiffAt ℂ ⊤ (fun z : ℂ ↦ polyJordanLift S s m' v z i) z₀ := by
  simp only [polyJordanLift, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact ContDiffAt.sum fun j _ ↦
    ((contDiffAt_const.mul ((contDiffAt_id.sub contDiffAt_const).pow (m' - j))).mul
      contDiffAt_const)

private lemma sub_smul_mulVec_polyJordanLift {ν : Type*} [Fintype ν] [DecidableEq ν]
    (S : Matrix ν ν ℂ) (s : ℂ) (m' : ℕ) {v : ν → ℂ}
    (hv : ((s • (1 : Matrix ν ν ℂ) - S) ^ (m' + 1)) *ᵥ v = 0) (z : ℂ) :
    (z • (1 : Matrix ν ν ℂ) - S) *ᵥ polyJordanLift S s m' v z = (z - s) ^ (m' + 1) • v := by
  let N := s • (1 : Matrix ν ν ℂ) - S
  have hdecomp : z • (1 : Matrix ν ν ℂ) - S = (z - s) • (1 : Matrix ν ν ℂ) + N := by
    dsimp [N]; ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]; split_ifs <;> ring
  rw [hdecomp, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  dsimp [polyJordanLift]
  rw [Finset.smul_sum, Matrix.mulVec_sum]
  have hterm1 : (∑ x ∈ Finset.range (m' + 1),
      (z - s) • (((-1 : ℂ) ^ x * (z - s) ^ (m' - x)) • ((N ^ x) *ᵥ v))) =
      ∑ x ∈ Finset.range (m' + 1),
        ((-1 : ℂ) ^ x * (z - s) ^ (m' + 1 - x)) • ((N ^ x) *ᵥ v) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxm : x < m' + 1 := Finset.mem_range.mp hx
    rw [smul_smul, show m' + 1 - x = (m' - x) + 1 by omega, pow_succ']
    congr 1; ring
  have hterm2 : (∑ x ∈ Finset.range (m' + 1),
      N *ᵥ (((-1 : ℂ) ^ x * (z - s) ^ (m' - x)) • ((N ^ x) *ᵥ v))) =
      ∑ x ∈ Finset.range (m' + 1),
        ((-1 : ℂ) ^ x * (z - s) ^ (m' - x)) • ((N ^ (x + 1)) *ᵥ v) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← pow_succ']
  rw [hterm1, hterm2, Finset.sum_range_succ', Finset.sum_range_succ]
  have hzero_head : ((-1 : ℂ) ^ 0 * (z - s) ^ (m' + 1 - 0)) • ((N ^ 0) *ᵥ v) =
      (z - s) ^ (m' + 1) • v := by simp
  have hzero_tail : ((-1 : ℂ) ^ m' * (z - s) ^ (m' - m')) • ((N ^ (m' + 1)) *ᵥ v) = 0 := by
    dsimp [N]; rw [hv, smul_zero]
  rw [hzero_head, hzero_tail, add_zero]
  have hcancel : (∑ k ∈ Finset.range m',
      ((-1 : ℂ) ^ (k + 1) * (z - s) ^ (m' + 1 - (k + 1))) • ((N ^ (k + 1)) *ᵥ v)) +
      ∑ k ∈ Finset.range m',
        ((-1 : ℂ) ^ k * (z - s) ^ (m' - k)) • ((N ^ (k + 1)) *ᵥ v) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [show m' + 1 - (k + 1) = m' - k by omega, ← add_smul, pow_succ']
    have hcoeff : (-1 : ℂ) * (-1 : ℂ) ^ k * (z - s) ^ (m' - k) +
        (-1 : ℂ) ^ k * (z - s) ^ (m' - k) = 0 := by ring
    rw [hcoeff, zero_smul]
  rw [add_assoc, add_comm ((z - s) ^ (m' + 1) • v), ← add_assoc, hcancel, zero_add]

private lemma iteratedDeriv_sub_pow_eq_zero_aux :
    ∀ (j N : ℕ) (s : ℂ), ∃ c : ℂ, ∀ z : ℂ,
      iteratedDeriv j (fun w : ℂ ↦ (w - s) ^ N) z = c * (z - s) ^ (N - j) := by
  intro j
  induction j with
  | zero =>
    intro N s; exact ⟨1, fun z ↦ by simp⟩
  | succ j ih =>
    intro N s
    obtain ⟨c, hc⟩ := ih N s
    have hfun : iteratedDeriv j (fun w : ℂ ↦ (w - s) ^ N) = fun w ↦ c * (w - s) ^ (N - j) :=
      funext hc
    by_cases hNj : N ≤ j
    · refine ⟨0, fun z ↦ ?_⟩
      rw [iteratedDeriv_succ, hfun, show N - j = 0 by omega]
      simp [deriv_const]
    · refine ⟨c * ((N - j : ℕ) : ℂ), fun z ↦ ?_⟩
      rw [iteratedDeriv_succ, hfun]
      have hd : HasDerivAt (fun w : ℂ ↦ c * (w - s) ^ (N - j))
          (c * (((N - j : ℕ) : ℂ) * (z - s) ^ (N - j - 1) * 1)) z :=
        (((hasDerivAt_id z).sub_const s).pow (N - j)).const_mul c
      rw [hd.deriv, show N - (j + 1) = N - j - 1 by omega]; ring

private lemma iteratedDeriv_sub_pow_eq_zero {N j : ℕ} (hj : j < N) (s : ℂ) :
    iteratedDeriv j (fun w : ℂ ↦ (w - s) ^ N) s = 0 := by
  obtain ⟨c, hc⟩ := iteratedDeriv_sub_pow_eq_zero_aux j N s
  rw [hc s, sub_self, zero_pow (by omega), mul_zero]

private lemma isOpen_notMem_poleSet_union {n₁ n₂ p q : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] (sys₁ : SecondOrderSystem n₁ p q ℂ)
    (sys₂ : SecondOrderSystem n₂ p q ℂ) : IsOpen {z : ℂ | z ∉ sys₁.poleSet ∧ z ∉ sys₂.poleSet} := by
  have h1 : IsOpen {z : ℂ | z ∉ sys₁.poleSet} := by
    have hcont : Continuous
        (fun z : ℂ ↦ (Matrix.quadPencilEval sys₁.M sys₁.D sys₁.K z).det) := by
      rw [show (fun z : ℂ ↦ (Matrix.quadPencilEval sys₁.M sys₁.D sys₁.K z).det) =
        fun z : ℂ ↦ (z ^ 2 • sys₁.M + z • sys₁.D + sys₁.K).det from funext fun z ↦ by
          rw [Matrix.quadPencilEval_def]]
      fun_prop
    rw [show {z : ℂ | z ∉ sys₁.poleSet} =
        (fun z : ℂ ↦ (Matrix.quadPencilEval sys₁.M sys₁.D sys₁.K z).det) ⁻¹' {0}ᶜ by
      ext z; simp [SecondOrderSystem.mem_poleSet_iff]]
    exact isOpen_compl_singleton.preimage hcont
  have h2 : IsOpen {z : ℂ | z ∉ sys₂.poleSet} := by
    have hcont : Continuous
        (fun z : ℂ ↦ (Matrix.quadPencilEval sys₂.M sys₂.D sys₂.K z).det) := by
      rw [show (fun z : ℂ ↦ (Matrix.quadPencilEval sys₂.M sys₂.D sys₂.K z).det) =
        fun z : ℂ ↦ (z ^ 2 • sys₂.M + z • sys₂.D + sys₂.K).det from funext fun z ↦ by
          rw [Matrix.quadPencilEval_def]]
      fun_prop
    rw [show {z : ℂ | z ∉ sys₂.poleSet} =
        (fun z : ℂ ↦ (Matrix.quadPencilEval sys₂.M sys₂.D sys₂.K z).det) ⁻¹' {0}ᶜ by
      ext z; simp [SecondOrderSystem.mem_poleSet_iff]]
    exact isOpen_compl_singleton.preimage hcont
  exact h1.inter h2

/-- **Theorem 6, SISO Hermite / simultaneous `W` and `W'` matching
(`main_V05arXiv_ExtendedVersion.tex:1036–1061`, Appendix I, repaired)**:
under `sys.Cv = 0`, `IsUnit (UpsMat * PiMat)`, and spectrum disjointness
`Disjoint (matrixSpectrum S) sys.poleSet` and `Disjoint (matrixSpectrum S) redG.poleSet` (from
which `(S, L)` observability and `(S, Lstar)` controllability follow automatically), both
`twoSidedReducedG sys PiMat UpsMat` and `twoSidedReducedH sys PiMat UpsMat` are
coordinate-equivalent and match `complexMoment k s` for all `k < 2 * mult(s)` and
`derivComplexMoment k s` for all `k < 2 * mult(s) - 1` at every `s ∈ matrixSpectrum S`
(in particular matching `W(s)` and `W'(s)`). -/
theorem twoSidedReduced_matches_W_and_deriv_siso {n ν : Type*} [Fintype n] [DecidableEq n]
    [Fintype ν] [DecidableEq ν] {sys : SecondOrderSystem n (Fin 1) (Fin 1) ℂ}
    {S : Matrix ν ν ℂ} {L : Matrix (Fin 1) ν ℂ} {Lstar : Matrix ν (Fin 1) ℂ}
    {PiMat : Matrix n ν ℂ} {UpsMat : Matrix ν n ℂ}
    (hCv : sys.Cv = 0) (hSylvR : sys.IsRightSecondOrderSylvester S L PiMat)
    (hSylvL : S ^ 2 * UpsMat * sys.M + S * UpsMat * sys.D + UpsMat * sys.K = -(Lstar * sys.Cp))
    (hUP : IsUnit (UpsMat * PiMat))
    (hdisj_sys : Disjoint (matrixSpectrum S) sys.poleSet)
    (hdisj_red : Disjoint (matrixSpectrum S) (twoSidedReducedG sys PiMat UpsMat).poleSet) :
    let redG := twoSidedReducedG sys PiMat UpsMat
    let redH := twoSidedReducedH sys PiMat UpsMat
    IsCoordinateEquivalent redG redH ∧
      SecondOrderMomentsEqAtSpectrum redG sys S ∧
      SecondOrderMomentsEqAtSpectrum redH sys S ∧
      (∀ s ∈ matrixSpectrum S, ∀ k < 2 * S.charpoly.rootMultiplicity s,
        redG.complexMoment k s = sys.complexMoment k s ∧
        redH.complexMoment k s = sys.complexMoment k s) ∧
      (∀ s ∈ matrixSpectrum S, ∀ k < 2 * S.charpoly.rootMultiplicity s - 1,
        derivComplexMoment redG k s = derivComplexMoment sys k s ∧
        derivComplexMoment redH k s = derivComplexMoment sys k s) := by
  intro redG redH
  have heq := twoSidedReducedG_isCoordinateEquivalent_twoSidedReducedH sys PiMat UpsMat hUP
  have hobs := isObservable_of_sylvester_isUnit UpsMat hSylvR hdisj_sys hUP
  have hctrl := isControllable_of_sylvester_isUnit PiMat hSylvL hdisj_sys hUP
  have hobsT := Matrix.isControllable_iff_isObservable_transpose_field.mp hctrl
  have hmom2 : ∀ s ∈ matrixSpectrum S, ∀ k < 2 * S.charpoly.rootMultiplicity s,
      redG.complexMoment k s = sys.complexMoment k s := by
    intro s hs k hk
    have hs_sys : s ∉ sys.poleSet := Set.disjoint_left.mp hdisj_sys hs
    have hs_red : s ∉ redG.poleSet := Set.disjoint_left.mp hdisj_red hs
    have hm_pos : 0 < S.charpoly.rootMultiplicity s :=
      (Polynomial.rootMultiplicity_pos S.charpoly_monic.ne_zero).mpr
        (mem_matrixSpectrum_iff_isRoot_charpoly.mp hs)
    obtain ⟨m', hm'⟩ : ∃ m', S.charpoly.rootMultiplicity s = m' + 1 :=
      ⟨S.charpoly.rootMultiplicity s - 1, by omega⟩
    obtain ⟨v, hv_zero, hv_Lne⟩ :=
      exists_jordan_vec_matching hobs (by omega : m' < S.charpoly.rootMultiplicity s)
    obtain ⟨w, hw_zero, hw_Lne⟩ := exists_jordan_vec_matching hobsT
      (by rw [Matrix.charpoly_transpose]; omega : m' < Sᵀ.charpoly.rootMultiplicity s)
    let P_v := polyJordanLift S s m' v
    let Q_w := polyJordanLift Sᵀ s m' w
    let g : ℂ → ℂ := fun z ↦ (Lstarᵀ *ᵥ Q_w z) 0 * (L *ᵥ P_v z) 0
    let h : ℂ → ℂ := fun z ↦ dotProduct w (twoSidedErrorFactor sys S PiMat UpsMat z *ᵥ v)
    have hP_s : (L *ᵥ P_v s) 0 ≠ 0 := by
      dsimp [P_v]; rw [polyJordanLift_eval, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec_mulVec]
      exact mul_ne_zero (pow_ne_zero m' (by norm_num)) hv_Lne
    have hQ_s : (Lstarᵀ *ᵥ Q_w s) 0 ≠ 0 := by
      dsimp [Q_w]; rw [polyJordanLift_eval, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec_mulVec]
      exact mul_ne_zero (pow_ne_zero m' (by norm_num)) hw_Lne
    have hg_ne : g s ≠ 0 := mul_ne_zero hQ_s hP_s
    have hcd_P : ∀ i, ContDiffAt ℂ ⊤ (fun z ↦ P_v z i) s :=
      polyJordanLift_contDiffAt S s m' v s
    have hcd_Q : ∀ i, ContDiffAt ℂ ⊤ (fun z ↦ Q_w z i) s :=
      polyJordanLift_contDiffAt Sᵀ s m' w s
    have hcd_g : ContDiffAt ℂ ⊤ g s := by
      have h1 : ContDiffAt ℂ ⊤ (fun z ↦ (Lstarᵀ *ᵥ Q_w z) 0) s := by
        simp only [Matrix.mulVec, dotProduct]
        exact ContDiffAt.sum fun i _ ↦ contDiffAt_const.mul (hcd_Q i)
      have h2 : ContDiffAt ℂ ⊤ (fun z ↦ (L *ᵥ P_v z) 0) s := by
        simp only [Matrix.mulVec, dotProduct]
        exact ContDiffAt.sum fun i _ ↦ contDiffAt_const.mul (hcd_P i)
      exact h1.mul h2
    have hcd_h : ContDiffAt ℂ ⊤ h s := by
      simp only [h, dotProduct, Matrix.mulVec]
      exact ContDiffAt.sum fun i _ ↦ contDiffAt_const.mul
        (ContDiffAt.sum fun j _ ↦
          (contDiffAt_twoSidedErrorFactor_apply sys S PiMat UpsMat hs_sys hs_red i j).mul
            contDiffAt_const)
    have hcd_psi : ContDiffAt ℂ ⊤ (fun z ↦ h z / g z) s := hcd_h.div hcd_g hg_ne
    have hev_poles : ∀ᶠ z in 𝓝 s, z ∉ sys.poleSet ∧ z ∉ redG.poleSet :=
      (isOpen_notMem_poleSet_union sys redG).mem_nhds ⟨hs_sys, hs_red⟩
    have hev_g : ∀ᶠ z in 𝓝 s, g z ≠ 0 := hcd_g.continuousAt.eventually_ne hg_ne
    have hev_eq : (fun z : ℂ ↦ sys.transferFun z 0 0 - redG.transferFun z 0 0) =ᶠ[𝓝 s]
        fun z : ℂ ↦ (z - s) ^ (2 * S.charpoly.rootMultiplicity s) * (h z / g z) := by
      refine (hev_poles.and hev_g).mono fun z ⟨⟨hz_sys, hz_red⟩, hz_g⟩ ↦ ?_
      have hfac := congrArg (fun M ↦ dotProduct (Q_w z) (M *ᵥ P_v z))
        (twoSidedReducedG_transferFun_error_factorization hCv hSylvR hSylvL hUP hz_sys hz_red)
      have hLHS : dotProduct (Q_w z) ((Lstar * (sys.transferFun z - redG.transferFun z) * L) *ᵥ
          P_v z) = g z * (sys.transferFun z 0 0 - redG.transferFun z 0 0) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec]
        simp only [dotProduct, Matrix.mulVec, Matrix.vecMul, Fin.sum_univ_one, Matrix.sub_apply,
          Matrix.transpose_apply, g]
        simp_rw [mul_comm (Q_w z _) (Lstar _ 0)]; ring
      have hP_eq : (z • (1 : Matrix ν ν ℂ) - S) *ᵥ P_v z = (z - s) ^ (m' + 1) • v :=
        sub_smul_mulVec_polyJordanLift S s m' (hm' ▸ hv_zero) z
      have hQ_eq : Q_w z ᵥ* (z • (1 : Matrix ν ν ℂ) - S) = (z - s) ^ (m' + 1) • w := by
        rw [← Matrix.mulVec_transpose, Matrix.transpose_sub, Matrix.transpose_smul,
          Matrix.transpose_one]
        exact sub_smul_mulVec_polyJordanLift Sᵀ s m' (hm' ▸ hw_zero) z
      have hRHS : dotProduct (Q_w z)
          (((z • (1 : Matrix ν ν ℂ) - S) * twoSidedErrorFactor sys S PiMat UpsMat z *
            (z • (1 : Matrix ν ν ℂ) - S)) *ᵥ P_v z) =
          (z - s) ^ (2 * S.charpoly.rootMultiplicity s) * h z := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, hQ_eq, hP_eq, Matrix.mulVec_smul, smul_dotProduct,
          dotProduct_smul, smul_eq_mul, smul_eq_mul, hm', two_mul, pow_add]
        simp only [h]; ring
      rw [hLHS, hRHS] at hfac
      dsimp only
      rw [← mul_div_assoc]
      exact eq_div_of_mul_eq hz_g (by rw [mul_comm, hfac])
    have hderiv0 :
        iteratedDeriv k (fun z : ℂ ↦ sys.transferFun z 0 0 - redG.transferFun z 0 0) s = 0 := by
      rw [hev_eq.iteratedDeriv_eq]
      have hcd_pow : ContDiffAt ℂ ⊤
          (fun z : ℂ ↦ (z - s) ^ (2 * S.charpoly.rootMultiplicity s)) s :=
        (contDiffAt_id.sub contDiffAt_const).pow _
      have hmul := iteratedDeriv_mul (n := k) (hcd_pow.of_le le_top) (hcd_psi.of_le le_top)
      change iteratedDeriv k (fun z : ℂ ↦
        (z - s) ^ (2 * S.charpoly.rootMultiplicity s) * (h z / g z)) s = _ at hmul
      rw [hmul]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjk : j < 2 * S.charpoly.rootMultiplicity s :=
        Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hk
      rw [iteratedDeriv_sub_pow_eq_zero hjk s, mul_zero, zero_mul]
    have hcd_sys : ContDiffAt ℂ ⊤ (fun z ↦ sys.transferFun z 0 0) s :=
      sys.contDiffAt_transferFun_of_notMem_poleSet hs_sys 0 0
    have hcd_red : ContDiffAt ℂ ⊤ (fun z ↦ redG.transferFun z 0 0) s :=
      redG.contDiffAt_transferFun_of_notMem_poleSet hs_red 0 0
    have hsub : iteratedDeriv k (fun z ↦ sys.transferFun z 0 0) s -
        iteratedDeriv k (fun z ↦ redG.transferFun z 0 0) s = 0 := by
      have hid := iteratedDeriv_fun_sub (n := k) (hcd_sys.of_le le_top) (hcd_red.of_le le_top)
      exact hid.symm.trans hderiv0
    have heq_id := (sub_eq_zero.mp hsub).symm
    rw [SecondOrderSystem.complexMoment_def, SecondOrderSystem.complexMoment_def, heq_id]
  have hmom_both : ∀ s ∈ matrixSpectrum S, ∀ k < 2 * S.charpoly.rootMultiplicity s,
      redG.complexMoment k s = sys.complexMoment k s ∧
      redH.complexMoment k s = sys.complexMoment k s := fun s hs k hk ↦
    ⟨hmom2 s hs k hk, by rw [heq.complexMoment_eq k s]; exact hmom2 s hs k hk⟩
  have hS_G : SecondOrderMomentsEqAtSpectrum redG sys S := by
    rw [secondOrderMomentsEqAtSpectrum_iff]; intro s hs k hk
    have hm_pos : 0 < S.charpoly.rootMultiplicity s :=
      (Polynomial.rootMultiplicity_pos S.charpoly_monic.ne_zero).mpr
        (mem_matrixSpectrum_iff_isRoot_charpoly.mp hs)
    exact (hmom_both s hs k (by omega)).1
  have hS_H : SecondOrderMomentsEqAtSpectrum redH sys S := by
    rw [secondOrderMomentsEqAtSpectrum_iff]; intro s hs k hk
    have hm_pos : 0 < S.charpoly.rootMultiplicity s :=
      (Polynomial.rootMultiplicity_pos S.charpoly_monic.ne_zero).mpr
        (mem_matrixSpectrum_iff_isRoot_charpoly.mp hs)
    exact (hmom_both s hs k (by omega)).2
  have hderiv_both : ∀ s ∈ matrixSpectrum S, ∀ k < 2 * S.charpoly.rootMultiplicity s - 1,
      derivComplexMoment redG k s = derivComplexMoment sys k s ∧
      derivComplexMoment redH k s = derivComplexMoment sys k s := fun s hs k hk ↦ by
    have hm_pos : 0 < S.charpoly.rootMultiplicity s :=
      (Polynomial.rootMultiplicity_pos S.charpoly_monic.ne_zero).mpr
        (mem_matrixSpectrum_iff_isRoot_charpoly.mp hs)
    have hsucc := hmom_both s hs (k + 1) (by omega)
    exact ⟨(derivComplexMoment_eq_iff_complexMoment_succ_eq redG sys k s).mpr hsucc.1,
      (derivComplexMoment_eq_iff_complexMoment_succ_eq redH sys k s).mpr hsucc.2⟩
  exact ⟨heq, hS_G, hS_H, hmom_both, hderiv_both⟩

/-- **SISO diagonal specialization of Theorem 6 (`main_V05arXiv_ExtendedVersion.tex:1036–1061`)**:
when `S = Matrix.diagonal α`, both `twoSidedReducedG` and `twoSidedReducedH` match both `W(α i)`
and `W'(α i)` at every point `α i`. -/
theorem twoSidedReduced_matches_W_and_deriv_siso_diagonal {n ν : Type*} [Fintype n]
    [DecidableEq n] [Fintype ν] [DecidableEq ν]
    {sys : SecondOrderSystem n (Fin 1) (Fin 1) ℂ} {α : ν → ℂ}
    {L : Matrix (Fin 1) ν ℂ} {Lstar : Matrix ν (Fin 1) ℂ}
    {PiMat : Matrix n ν ℂ} {UpsMat : Matrix ν n ℂ}
    (hCv : sys.Cv = 0) (hSylvR : sys.IsRightSecondOrderSylvester (Matrix.diagonal α) L PiMat)
    (hSylvL : (Matrix.diagonal α) ^ 2 * UpsMat * sys.M +
      (Matrix.diagonal α) * UpsMat * sys.D + UpsMat * sys.K = -(Lstar * sys.Cp))
    (hUP : IsUnit (UpsMat * PiMat))
    (hα_sys : ∀ i : ν, α i ∉ sys.poleSet)
    (hα_red : ∀ i : ν, α i ∉ (twoSidedReducedG sys PiMat UpsMat).poleSet) :
    let redG := twoSidedReducedG sys PiMat UpsMat
    let redH := twoSidedReducedH sys PiMat UpsMat
    (∀ i : ν, redG.transferFun (α i) = sys.transferFun (α i) ∧
      redH.transferFun (α i) = sys.transferFun (α i)) ∧
      (∀ i : ν, deriv (fun z : ℂ ↦ redG.transferFun z 0 0) (α i) =
        deriv (fun z : ℂ ↦ sys.transferFun z 0 0) (α i) ∧
      deriv (fun z : ℂ ↦ redH.transferFun z 0 0) (α i) =
        deriv (fun z : ℂ ↦ sys.transferFun z 0 0) (α i)) := by
  have hdisj_sys : Disjoint (matrixSpectrum (Matrix.diagonal α)) sys.poleSet := by
    rw [matrixSpectrum_diagonal, Set.disjoint_left]; rintro _ ⟨i, rfl⟩; exact hα_sys i
  have hdisj_red : Disjoint (matrixSpectrum (Matrix.diagonal α))
      (twoSidedReducedG sys PiMat UpsMat).poleSet := by
    rw [matrixSpectrum_diagonal, Set.disjoint_left]; rintro _ ⟨i, rfl⟩; exact hα_red i
  obtain ⟨_, _, _, hmom, hder⟩ := twoSidedReduced_matches_W_and_deriv_siso
    hCv hSylvR hSylvL hUP hdisj_sys hdisj_red
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · have hi_spec : α i ∈ matrixSpectrum (Matrix.diagonal α) := by
      rw [matrixSpectrum_diagonal]; exact ⟨i, rfl⟩
    have hm_pos : 0 < (Matrix.diagonal α).charpoly.rootMultiplicity (α i) :=
      (Polynomial.rootMultiplicity_pos (Matrix.diagonal α).charpoly_monic.ne_zero).mpr
        (mem_matrixSpectrum_iff_isRoot_charpoly.mp hi_spec)
    obtain ⟨hG0, hH0⟩ := hmom (α i) hi_spec 0 (by omega)
    rw [SecondOrderSystem.complexMoment_zero, SecondOrderSystem.complexMoment_zero] at hG0 hH0
    exact ⟨by ext r c; rw [Fin.eq_zero r, Fin.eq_zero c]; exact hG0,
      by ext r c; rw [Fin.eq_zero r, Fin.eq_zero c]; exact hH0⟩
  · have hi_spec : α i ∈ matrixSpectrum (Matrix.diagonal α) := by
      rw [matrixSpectrum_diagonal]; exact ⟨i, rfl⟩
    have hm_pos : 0 < (Matrix.diagonal α).charpoly.rootMultiplicity (α i) :=
      (Polynomial.rootMultiplicity_pos (Matrix.diagonal α).charpoly_monic.ne_zero).mpr
        (mem_matrixSpectrum_iff_isRoot_charpoly.mp hi_spec)
    obtain ⟨hG0, hH0⟩ := hder (α i) hi_spec 0 (by omega)
    simpa only [derivComplexMoment_zero] using And.intro hG0 hH0

end SISOTheorem5

/-! ### 4. MIMO Diagonal Tangential Matching of `W` and Bitangential `W'` (Theorem 6) -/

section MIMOTheorem5

/-- **Theorem 6, MIMO diagonal tangential interpolation
(`main_V05arXiv_ExtendedVersion.tex:1036–1061`)**:
for diagonal `S = Matrix.diagonal α`, `sys.Cv = 0`, `IsUnit (UpsMat * PiMat)`, and `α i ∉
sys.poleSet ∪ redG.poleSet`, both `twoSidedReducedG` and `twoSidedReducedH` match the right
tangential values `W(α i) l_i`, the left tangential values `r_iᵀ W(α i)`, and the bitangential
derivatives `r_iᵀ W'(α i) l_i` simultaneously at every `α i`. -/
theorem twoSidedReduced_matches_W_and_deriv_mimo_diagonal {n p q ν : Type*} [Fintype n]
    [DecidableEq n] [Fintype p] [Fintype q] [Fintype ν] [DecidableEq ν]
    {sys : SecondOrderSystem n p q ℂ} {α : ν → ℂ}
    {L : Matrix p ν ℂ} {Lstar : Matrix ν q ℂ}
    {PiMat : Matrix n ν ℂ} {UpsMat : Matrix ν n ℂ}
    (hCv : sys.Cv = 0) (hSylvR : sys.IsRightSecondOrderSylvester (Matrix.diagonal α) L PiMat)
    (hSylvL : (Matrix.diagonal α) ^ 2 * UpsMat * sys.M +
      (Matrix.diagonal α) * UpsMat * sys.D + UpsMat * sys.K = -(Lstar * sys.Cp))
    (hUP : IsUnit (UpsMat * PiMat))
    (hα_sys : ∀ i : ν, α i ∉ sys.poleSet)
    (hα_red : ∀ i : ν, α i ∉ (twoSidedReducedG sys PiMat UpsMat).poleSet) :
    let redG := twoSidedReducedG sys PiMat UpsMat
    let redH := twoSidedReducedH sys PiMat UpsMat
    IsCoordinateEquivalent redG redH ∧
      (∀ i : ν, redG.transferFun (α i) *ᵥ (fun c : p ↦ L c i) =
        sys.transferFun (α i) *ᵥ (fun c : p ↦ L c i)) ∧
      (∀ i : ν, (fun r : q ↦ Lstar i r) ᵥ* redG.transferFun (α i) =
        (fun r : q ↦ Lstar i r) ᵥ* sys.transferFun (α i)) ∧
      (∀ i : ν, ∑ row : q, ∑ col : p,
        Lstar i row * deriv (fun z : ℂ ↦ redG.transferFun z row col) (α i) * L col i =
        ∑ row : q, ∑ col : p,
          Lstar i row * deriv (fun z : ℂ ↦ sys.transferFun z row col) (α i) * L col i) ∧
      (∀ i : ν, redH.transferFun (α i) *ᵥ (fun c : p ↦ L c i) =
        sys.transferFun (α i) *ᵥ (fun c : p ↦ L c i)) ∧
      (∀ i : ν, (fun r : q ↦ Lstar i r) ᵥ* redH.transferFun (α i) =
        (fun r : q ↦ Lstar i r) ᵥ* sys.transferFun (α i)) ∧
      (∀ i : ν, ∑ row : q, ∑ col : p,
        Lstar i row * deriv (fun z : ℂ ↦ redH.transferFun z row col) (α i) * L col i =
        ∑ row : q, ∑ col : p,
          Lstar i row * deriv (fun z : ℂ ↦ sys.transferFun z row col) (α i) * L col i) := by
  intro redG redH
  have hSylvL' : sys.IsLeftSecondOrderSylvester (Matrix.diagonal α) (-Lstar) UpsMat := by
    rw [SecondOrderSystem.isLeftSecondOrderSylvester_iff, hCv, Matrix.mul_zero, add_zero,
      Matrix.neg_mul]
    exact hSylvL
  obtain ⟨heq, hGR, hGL_neg, hHR, hHL_neg⟩ :=
    twoSidedReduced_matches_mimo_diagonal hSylvR hSylvL' hUP hα_sys hα_sys hα_red hα_red
  have hGL : ∀ i : ν, (fun r : q ↦ Lstar i r) ᵥ* redG.transferFun (α i) =
      (fun r : q ↦ Lstar i r) ᵥ* sys.transferFun (α i) := fun i ↦ by
    have h := congrArg (-·) (hGL_neg i)
    rwa [show (fun r : q ↦ (-Lstar) i r) = -(fun r : q ↦ Lstar i r) from rfl,
      Matrix.neg_vecMul, Matrix.neg_vecMul, neg_neg, neg_neg] at h
  have hHL : ∀ i : ν, (fun r : q ↦ Lstar i r) ᵥ* redH.transferFun (α i) =
      (fun r : q ↦ Lstar i r) ᵥ* sys.transferFun (α i) := fun i ↦ by
    have h := congrArg (-·) (hHL_neg i)
    rwa [show (fun r : q ↦ (-Lstar) i r) = -(fun r : q ↦ Lstar i r) from rfl,
      Matrix.neg_vecMul, Matrix.neg_vecMul, neg_neg, neg_neg] at h
  have hG_deriv : ∀ i : ν, ∑ row : q, ∑ col : p,
      Lstar i row * deriv (fun z : ℂ ↦ redG.transferFun z row col) (α i) * L col i =
      ∑ row : q, ∑ col : p,
        Lstar i row * deriv (fun z : ℂ ↦ sys.transferFun z row col) (α i) * L col i := by
    intro i
    have hev_poles : ∀ᶠ z in 𝓝 (α i), z ∉ sys.poleSet ∧ z ∉ redG.poleSet :=
      (isOpen_notMem_poleSet_union sys redG).mem_nhds ⟨hα_sys i, hα_red i⟩
    have hev_eq : (fun z : ℂ ↦
          (Lstar * (sys.transferFun z - redG.transferFun z) * L) i i) =ᶠ[𝓝 (α i)]
        fun z : ℂ ↦
          (z - α i) ^ 2 * twoSidedErrorFactor sys (Matrix.diagonal α) PiMat UpsMat z i i := by
      refine hev_poles.mono fun z ⟨hz_sys, hz_red⟩ ↦ ?_
      have hfac := congrFun (congrFun
        (twoSidedReducedG_transferFun_error_factorization hCv hSylvR hSylvL hUP hz_sys hz_red)
        i) i
      have hdiag : z • (1 : Matrix ν ν ℂ) - Matrix.diagonal α =
          Matrix.diagonal (fun k ↦ z - α k) := by
        ext r c; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
          Matrix.diagonal_apply, smul_eq_mul]; split_ifs with hrc <;> simp [hrc]
      rw [hdiag, Matrix.mul_diagonal, Matrix.diagonal_mul] at hfac
      dsimp only [redG]; rw [hfac]; ring
    have hcd_phi : ContDiffAt ℂ ⊤
        (fun z : ℂ ↦ twoSidedErrorFactor sys (Matrix.diagonal α) PiMat UpsMat z i i) (α i) :=
      contDiffAt_twoSidedErrorFactor_apply sys (Matrix.diagonal α) PiMat UpsMat
        (hα_sys i) (hα_red i) i i
    have hderiv_rhs : deriv (fun z : ℂ ↦
        (z - α i) ^ 2 * twoSidedErrorFactor sys (Matrix.diagonal α) PiMat UpsMat z i i)
        (α i) = 0 := by
      have h1 : HasDerivAt (fun z : ℂ ↦ (z - α i) ^ 2) ((2 : ℂ) * (α i - α i) ^ 1 * 1) (α i) :=
        ((hasDerivAt_id (α i)).sub_const (α i)).pow 2
      have h2 := (hcd_phi.differentiableAt (by simp)).hasDerivAt
      have hprod := h1.mul h2
      exact (hprod.deriv).trans (by simp)
    have hderiv_lhs : deriv (fun z : ℂ ↦
        (Lstar * (sys.transferFun z - redG.transferFun z) * L) i i) (α i) = 0 := by
      rw [hev_eq.deriv_eq, hderiv_rhs]
    have hdiff_sys : ∀ row col,
        HasDerivAt (fun z : ℂ ↦ sys.transferFun z row col)
          (deriv (fun z : ℂ ↦ sys.transferFun z row col) (α i)) (α i) := fun row col ↦
      ((sys.contDiffAt_transferFun_of_notMem_poleSet (hα_sys i) row col).differentiableAt
        (by simp)).hasDerivAt
    have hdiff_red : ∀ row col,
        HasDerivAt (fun z : ℂ ↦ redG.transferFun z row col)
          (deriv (fun z : ℂ ↦ redG.transferFun z row col) (α i)) (α i) := fun row col ↦
      ((redG.contDiffAt_transferFun_of_notMem_poleSet (hα_red i) row col).differentiableAt
        (by simp)).hasDerivAt
    have hd_all :
        HasDerivAt (fun z : ℂ ↦ (Lstar * (sys.transferFun z - redG.transferFun z) * L) i i)
          (∑ row : q, ∑ col : p,
            (Lstar i row * deriv (fun z ↦ sys.transferFun z row col) (α i) * L col i -
             Lstar i row * deriv (fun z ↦ redG.transferFun z row col) (α i) * L col i))
          (α i) := by
      have hfun_eq : (fun z : ℂ ↦ (Lstar * (sys.transferFun z - redG.transferFun z) * L) i i) =
          fun z : ℂ ↦ ∑ row : q, ∑ col : p,
            (Lstar i row * sys.transferFun z row col * L col i -
             Lstar i row * redG.transferFun z row col * L col i) := by
        ext z; simp only [Matrix.mul_apply, Matrix.sub_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun row _ ↦ Finset.sum_congr rfl fun col _ ↦ by ring
      rw [hfun_eq]
      exact HasDerivAt.fun_sum fun row _ ↦ HasDerivAt.fun_sum fun col _ ↦
        (((hdiff_sys row col).const_mul (Lstar i row)).mul_const (L col i)).sub
          (((hdiff_red row col).const_mul (Lstar i row)).mul_const (L col i))
    rw [hd_all.deriv] at hderiv_lhs
    simp_rw [Finset.sum_sub_distrib] at hderiv_lhs
    rw [sub_eq_zero] at hderiv_lhs
    exact hderiv_lhs.symm
  have htf_eq := heq.poleSet_and_transferFun_eq.2
  have hH_deriv : ∀ i : ν, ∑ row : q, ∑ col : p,
      Lstar i row * deriv (fun z : ℂ ↦ redH.transferFun z row col) (α i) * L col i =
      ∑ row : q, ∑ col : p,
        Lstar i row * deriv (fun z : ℂ ↦ sys.transferFun z row col) (α i) * L col i := fun i ↦ by
    have heq_fun : ∀ row col, (fun z : ℂ ↦ redH.transferFun z row col) =
        fun z : ℂ ↦ redG.transferFun z row col := fun row col ↦
      funext fun z ↦ congrFun (congrFun (htf_eq z) row) col
    simp_rw [heq_fun]; exact hG_deriv i
  exact ⟨heq, hGR, hGL, hG_deriv, hHR, hHL, hH_deriv⟩

end MIMOTheorem5

/-! ### 5. Pole-Overlap Erratum Counterexample and Joint Non-Vacuity Witness -/

section CounterexampleAndWitness

private lemma isObservable_fin1_one_matching (S : Matrix (Fin 1) (Fin 1) ℂ) :
    Matrix.IsObservable S (1 : Matrix (Fin 1) (Fin 1) ℂ) :=
  Matrix.isObservable_iff_pbh.mpr fun _ v hv _ hLv ↦ hv (by simpa using hLv)

private lemma isControllable_fin1_one_matching (Q : Matrix (Fin 1) (Fin 1) ℂ) :
    Matrix.IsControllable Q (1 : Matrix (Fin 1) (Fin 1) ℂ) :=
  Matrix.isControllable_iff_isObservable_transpose_field.mpr <|
    Matrix.isObservable_iff_pbh.mpr fun _ v hv _ hLv ↦ hv (by simpa using hLv)

private lemma re_neg_of_quad_one_c {k : ℝ} (hk : 0 < k) {s : ℂ}
    (hs : s ^ 2 + s + (k : ℂ) = 0) : s.re < 0 := by
  have him : (2 * s.re + 1) * s.im = 0 := by
    have h := congrArg Complex.im hs
    simp only [Complex.add_im, Complex.mul_im, sq, Complex.ofReal_im, Complex.zero_im] at h
    linarith
  rcases mul_eq_zero.mp him with hlin | him0
  · linarith
  · have hre : s.re ^ 2 + s.re + k = 0 := by
      have h := congrArg Complex.re hs
      simp only [Complex.add_re, Complex.mul_re, sq, him0, mul_zero, sub_zero,
        Complex.ofReal_re, Complex.zero_re] at h
      linear_combination h
    nlinarith [sq_nonneg s.re]

/-- **Counterexample for Section IV-B Theorem 6 (`main_V05arXiv_ExtendedVersion.tex:1036–1061`,
Appendix I)**:
constructs an asymptotically stable `Fin 2 → Fin 1` system with `IsUnit sys.M`, `C_v = 0`,
`(S, L)` observable, `(S, Lstar)` controllable (`Lstar = Lᴴ`),
`Disjoint (matrixSpectrum S) sys.poleSet`, `UpsMat * PiMat = [3/4]` nonsingular (`IsUnit`), yet
`0 ∈ σ(S) ∩ redG.poleSet`, causing `redG` to have a pole at `0` and fail `W'(0)` matching
(`derivComplexMoment redG 0 0 = 0 ≠ 3/4 = derivComplexMoment sys 0 0`), demonstrating that
`Disjoint (matrixSpectrum S) redG.poleSet` cannot be omitted. -/
theorem erratum_thm5_pole_overlap_counterexample :
    ∃ (sys : SecondOrderSystem (Fin 2) (Fin 1) (Fin 1) ℂ)
      (S : Matrix (Fin 1) (Fin 1) ℂ) (L : Matrix (Fin 1) (Fin 1) ℂ)
      (Lstar : Matrix (Fin 1) (Fin 1) ℂ)
      (PiMat : Matrix (Fin 2) (Fin 1) ℂ) (UpsMat : Matrix (Fin 1) (Fin 2) ℂ),
      let redG := twoSidedReducedG sys PiMat UpsMat
      IsUnit sys.M ∧ sys.Cv = 0 ∧ sys.IsAsymptoticallyStable ∧
      Lstar = Lᴴ ∧ Matrix.IsObservable S L ∧ Matrix.IsControllable S Lstar ∧
      Disjoint (matrixSpectrum S) sys.poleSet ∧
      sys.IsRightSecondOrderSylvester S L PiMat ∧
      (S ^ 2 * UpsMat * sys.M + S * UpsMat * sys.D + UpsMat * sys.K = -(Lstar * sys.Cp)) ∧
      IsUnit (UpsMat * PiMat) ∧
      (0 : ℂ) ∈ matrixSpectrum S ∧ (0 : ℂ) ∈ redG.poleSet ∧
      derivComplexMoment redG 0 0 ≠ derivComplexMoment sys 0 0 := by
  let sys : SecondOrderSystem (Fin 2) (Fin 1) (Fin 1) ℂ :=
    { M := 1, D := 1, K := Matrix.diagonal ![1, 4], B := Matrix.of ![![1], ![1]]
      Cp := Matrix.of ![![-1, 4]], Cv := 0 }
  let S : Matrix (Fin 1) (Fin 1) ℂ := 0
  let L : Matrix (Fin 1) (Fin 1) ℂ := 1
  let Lstar : Matrix (Fin 1) (Fin 1) ℂ := 1
  let PiMat : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![1], ![1 / 4]]
  let UpsMat : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of ![![1, -1]]
  have hLstar : Lstar = Lᴴ := by ext i j; fin_cases i; fin_cases j; simp [L, Lstar]
  refine ⟨sys, S, L, Lstar, PiMat, UpsMat, isUnit_one, rfl, ?_⟩
  have hspecS : matrixSpectrum S = {0} := by ext z; simp [S, mem_matrixSpectrum_iff]
  have hstab : sys.IsAsymptoticallyStable := by
    rw [SecondOrderSystem.isAsymptoticallyStable_iff]
    intro s hs; rw [SecondOrderSystem.mem_poleSet_iff] at hs
    have hdiag : Matrix.quadPencilEval sys.M sys.D sys.K s =
        Matrix.diagonal ![s ^ 2 + s + 1, s ^ 2 + s + 4] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [sys]
    rw [hdiag, Matrix.det_diagonal, Fin.prod_univ_two, mul_eq_zero] at hs
    rcases hs with h1 | h2
    · exact re_neg_of_quad_one_c (k := 1) (by norm_num) (by simpa using h1)
    · exact re_neg_of_quad_one_c (k := 4) (by norm_num) (by simpa using h2)
  have h0_sys : (0 : ℂ) ∉ sys.poleSet := by
    rw [SecondOrderSystem.mem_poleSet_iff,
      show Matrix.quadPencilEval sys.M sys.D sys.K 0 = Matrix.diagonal ![1, 4] by
        ext i j; fin_cases i <;> fin_cases j <;> simp [sys],
      Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
  have hdisj : Disjoint (matrixSpectrum S) sys.poleSet := by rw [hspecS]; simpa using h0_sys
  have hSylvR : sys.IsRightSecondOrderSylvester S L PiMat := by
    rw [SecondOrderSystem.isRightSecondOrderSylvester_iff]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [sys, S, L, PiMat]
  have hSylvL :
      S ^ 2 * UpsMat * sys.M + S * UpsMat * sys.D + UpsMat * sys.K = -(Lstar * sys.Cp) := by
    ext i j; fin_cases i; fin_cases j <;>
      simp [sys, S, Lstar, UpsMat, Matrix.vecMul_diagonal]
  have hUP_eq : UpsMat * PiMat = Matrix.of ![![3 / 4]] := by
    ext i j; fin_cases i; fin_cases j
    simp only [UpsMat, PiMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num
  have hUP : IsUnit (UpsMat * PiMat) := by
    rw [Matrix.isUnit_iff_isUnit_det, hUP_eq, Matrix.det_fin_one]; simp
  have hUPinv : (UpsMat * PiMat)⁻¹ = Matrix.of ![![4 / 3]] := by
    refine Matrix.inv_eq_right_inv ?_; rw [hUP_eq]
    ext i j; fin_cases i; fin_cases j; simp
  have hredK : (twoSidedReducedG sys PiMat UpsMat).K = 0 := by
    rw [twoSidedReducedG_K, hUPinv]; ext i j; fin_cases i; fin_cases j
    simp only [sys, PiMat, UpsMat, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply,
      Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, ↓reduceIte, Fin.zero_eta, Fin.reduceEq]; norm_num
  have h0_red : (0 : ℂ) ∈ (twoSidedReducedG sys PiMat UpsMat).poleSet := by
    rw [SecondOrderSystem.mem_poleSet_iff, Matrix.quadPencilEval_def, hredK,
      zero_pow two_ne_zero, zero_smul, zero_add, zero_smul, zero_add, Matrix.det_zero]
  have hredB : (twoSidedReducedG sys PiMat UpsMat).B = 0 := by
    rw [twoSidedReducedG_B, hUPinv]; ext i j; fin_cases i; fin_cases j
    simp only [sys, UpsMat, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.sum_univ_one,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.zero_apply]; norm_num
  have hred_d : derivComplexMoment (twoSidedReducedG sys PiMat UpsMat) 0 0 = 0 := by
    rw [derivComplexMoment_zero]
    have h0 : (fun z : ℂ ↦ (twoSidedReducedG sys PiMat UpsMat).transferFun z 0 0) = fun _ ↦ 0 :=
      funext fun z ↦ by rw [SecondOrderSystem.transferFun_apply, hredB, Matrix.mul_zero]; rfl
    rw [h0, deriv_const']
  have hsys_d : derivComplexMoment sys 0 0 = 3 / 4 := by
    rw [derivComplexMoment_zero, deriv_transferFun_eq_factorL_mul_factorR rfl h0_sys,
      derivFactorL_def, derivFactorR_def]
    have hKinv : (Matrix.quadPencilEval sys.M sys.D sys.K 0)⁻¹ =
        Matrix.diagonal ![1, 1 / 4] := by
      refine Matrix.inv_eq_right_inv ?_; ext i j; fin_cases i <;> fin_cases j <;> simp [sys]
    rw [hKinv]; simp only [sys, zero_smul, smul_zero, add_zero, zero_add,
      Matrix.neg_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.diagonal_apply, Fin.sum_univ_two,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply, ↓reduceIte,
      Fin.reduceEq, mul_zero, mul_one]; norm_num
  refine ⟨hstab, hLstar, isObservable_fin1_one_matching S, isControllable_fin1_one_matching S,
    hdisj, hSylvR, hSylvL, hUP, by simp [hspecS], h0_red, ?_⟩
  rw [hred_d, hsys_d]; norm_num

/-- Joint `Fin 2 → Fin 1` Hurwitz-stable non-vacuity witness satisfying both Theorem 4
(`cascade_steadyState_recovery`) and Theorem 5 (`twoSidedReduced_matches_W_and_deriv_siso`),
confirming matching of `W(0)` (`complexMoment 0 0`), `W'(0)` (`derivComplexMoment 0 0`), and
`W''(0)` (`complexMoment 1 0`) between `sys`, `twoSidedReducedG`, and `twoSidedReducedH`. -/
theorem exists_firstOrderDeriv_fin2_to_fin1_witness :
    ∃ (sys : SecondOrderSystem (Fin 2) (Fin 1) (Fin 1) ℂ)
      (S : Matrix (Fin 1) (Fin 1) ℂ) (L : Matrix (Fin 1) (Fin 1) ℂ)
      (Lstar : Matrix (Fin 1) (Fin 1) ℂ)
      (PiMat PiZ : Matrix (Fin 2) (Fin 1) ℂ) (UpsMat : Matrix (Fin 1) (Fin 2) ℂ),
      let redG := twoSidedReducedG sys PiMat UpsMat
      let redH := twoSidedReducedH sys PiMat UpsMat
      sys.Cv = 0 ∧ sys.IsAsymptoticallyStable ∧
      Matrix.IsObservable S L ∧ Matrix.IsControllable S Lstar ∧
      Disjoint (matrixSpectrum S) sys.poleSet ∧
      Disjoint (matrixSpectrum S) redG.poleSet ∧
      sys.IsRightSecondOrderSylvester S L PiMat ∧
      IsCascadeSylvester sys S PiMat PiZ ∧
      (S ^ 2 * UpsMat * sys.M + S * UpsMat * sys.D + UpsMat * sys.K = -(Lstar * sys.Cp)) ∧
      IsUnit (UpsMat * PiMat) ∧
      (∀ k < 2, redG.complexMoment k 0 = sys.complexMoment k 0 ∧
        redH.complexMoment k 0 = sys.complexMoment k 0) ∧
      derivComplexMoment redG 0 0 = derivComplexMoment sys 0 0 ∧
      derivComplexMoment redH 0 0 = derivComplexMoment sys 0 0 := by
  let sys : SecondOrderSystem (Fin 2) (Fin 1) (Fin 1) ℂ :=
    { M := 1, D := Matrix.diagonal ![2, 4], K := Matrix.diagonal ![1, 3]
      B := Matrix.of ![![1], ![1]], Cp := Matrix.of ![![1, 1]], Cv := 0 }
  let S : Matrix (Fin 1) (Fin 1) ℂ := 0
  let L : Matrix (Fin 1) (Fin 1) ℂ := 1
  let Lstar : Matrix (Fin 1) (Fin 1) ℂ := 1
  let PiMat : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![1], ![1 / 3]]
  let PiZ : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![2], ![4 / 9]]
  let UpsMat : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of ![![-1, -1 / 3]]
  refine ⟨sys, S, L, Lstar, PiMat, PiZ, UpsMat, rfl, ?_⟩
  have hspecS : matrixSpectrum S = {0} := by ext z; simp [S, mem_matrixSpectrum_iff]
  have hstab : sys.IsAsymptoticallyStable := by
    rw [SecondOrderSystem.isAsymptoticallyStable_iff]
    intro s hs; rw [SecondOrderSystem.mem_poleSet_iff] at hs
    have hdiag : Matrix.quadPencilEval sys.M sys.D sys.K s =
        Matrix.diagonal ![s ^ 2 + 2 * s + 1, s ^ 2 + 4 * s + 3] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [sys] <;> ring
    rw [hdiag, Matrix.det_diagonal, Fin.prod_univ_two, mul_eq_zero] at hs
    rcases hs with h1 | h2
    · simp only [Matrix.cons_val_zero] at h1
      have hsq : (s + 1) ^ 2 = 0 := by linear_combination h1
      have hs1 : s = -1 := by linear_combination sq_eq_zero_iff.mp hsq
      rw [hs1]; norm_num
    · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at h2
      have hfac : (s + 1) * (s + 3) = 0 := by linear_combination h2
      rcases mul_eq_zero.mp hfac with hs1 | hs3
      · rw [show s = -1 by linear_combination hs1]; norm_num
      · rw [show s = -3 by linear_combination hs3]; norm_num
  have h0_sys : (0 : ℂ) ∉ sys.poleSet := by
    rw [SecondOrderSystem.mem_poleSet_iff,
      show Matrix.quadPencilEval sys.M sys.D sys.K 0 = Matrix.diagonal ![1, 3] by
        ext i j; fin_cases i <;> fin_cases j <;> simp [sys],
      Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
  have hdisj_sys : Disjoint (matrixSpectrum S) sys.poleSet := by
    rw [hspecS]; simpa using h0_sys
  have hSylvR : sys.IsRightSecondOrderSylvester S L PiMat := by
    rw [SecondOrderSystem.isRightSecondOrderSylvester_iff]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [sys, S, L, PiMat]
  have hCasc : IsCascadeSylvester sys S PiMat PiZ := by
    rw [isCascadeSylvester_iff]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [sys, S, PiMat, PiZ]; norm_num
  have hSylvL :
      S ^ 2 * UpsMat * sys.M + S * UpsMat * sys.D + UpsMat * sys.K = -(Lstar * sys.Cp) := by
    ext i j; fin_cases i; fin_cases j <;>
      simp [sys, S, Lstar, UpsMat, Matrix.vecMul_diagonal]
  have hUP_eq : UpsMat * PiMat = Matrix.of ![![-10 / 9]] := by
    ext i j; fin_cases i; fin_cases j
    simp only [UpsMat, PiMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num
  have hUP : IsUnit (UpsMat * PiMat) := by
    rw [Matrix.isUnit_iff_isUnit_det, hUP_eq, Matrix.det_fin_one]; norm_num
  have hUPinv : (UpsMat * PiMat)⁻¹ = Matrix.of ![![-9 / 10]] := by
    refine Matrix.inv_eq_right_inv ?_; rw [hUP_eq]
    ext i j; fin_cases i; fin_cases j; simp; norm_num
  have hredK : (twoSidedReducedG sys PiMat UpsMat).K = Matrix.of ![![6 / 5]] := by
    rw [twoSidedReducedG_K, hUPinv]; ext i j; fin_cases i; fin_cases j
    simp only [sys, PiMat, UpsMat, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply,
      Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, ↓reduceIte, Fin.zero_eta, Fin.reduceEq]; norm_num
  have hdisj_red : Disjoint (matrixSpectrum S) (twoSidedReducedG sys PiMat UpsMat).poleSet := by
    rw [hspecS, Set.disjoint_singleton_left, SecondOrderSystem.mem_poleSet_iff,
      Matrix.quadPencilEval_def, hredK, zero_pow two_ne_zero, zero_smul, zero_add, zero_smul,
      zero_add, Matrix.det_fin_one]
    simp
  obtain ⟨_, _, _, hmom, hder⟩ := twoSidedReduced_matches_W_and_deriv_siso
    rfl hSylvR hSylvL hUP hdisj_sys hdisj_red
  have h0_spec : (0 : ℂ) ∈ matrixSpectrum S := by simp [hspecS]
  have hm_ge : 1 ≤ S.charpoly.rootMultiplicity 0 :=
    (Polynomial.rootMultiplicity_pos S.charpoly_monic.ne_zero).mpr
      (mem_matrixSpectrum_iff_isRoot_charpoly.mp h0_spec)
  obtain ⟨hGd, hHd⟩ := hder 0 h0_spec 0 (by omega)
  exact ⟨hstab, isObservable_fin1_one_matching S, isControllable_fin1_one_matching S, hdisj_sys,
    hdisj_red, hSylvR, hCasc, hSylvL, hUP, fun k hk ↦ hmom 0 h0_spec k (by omega), hGd, hHd⟩

end CounterexampleAndWitness

end Papers.arxiv_2305_01254
