module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhihui Zhu, Joseph M. Lukens, Brian T.
   Kirby, "On the connection between least squares, regularization, and classical shadows",
   arXiv:2310.16921 (v2), https://arxiv.org/abs/2310.16921, DOI:
   https://doi.org/10.22331/q-2024-08-29-1455. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.UnitaryDesign.HaarTwirl
public import Papers.arxiv_2310_16921.MultishotMSE

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Matrix.PEquiv
import TauCeti.Topology.Instances.Matrix

/-!
# Haar Rank-1 Unitary Classical Shadows, Spectrum, and Intended-Domain Witnesses

Formalization of the Haar-random rank-1 unitary classical shadows formulas (`Eqs. 16–18`),
eigenvalue spectrum `{D, -1, ..., -1}`, single-shot MSE specialization, intended-domain single-qubit
(`Fin 2`) witnesses, and `README.md#formalization-notes` counterexamples for Zhihui Zhu, Joseph M.
Lukens, and
Brian T. Kirby, *On the connection between least squares, regularization, and classical shadows*
(`arXiv:2310.16921v2`, *Quantum* 8, 1455 (2024)).

## Main declarations

- `haarRankOnePOVM`, `measurable_haarRankOnePOVM`, `isPOVM_haarRankOnePOVM`: the rank-1 orthonormal
  POVM family `U ↦ rankOnePOVMOfUnitary U` on `Matrix.unitaryGroup d ℂ`.
- `haarShadowChannel`, `haarShadowChannel_eq`, `haarShadowChannelInverse`,
  `haarShadowChannel_haarShadowChannelInverse`, `haarShadowChannelInverse_haarShadowChannel`,
  `isUnit_haarShadowChannel`, `haarShadowChannelEquiv_symm_eq`:
  **Eq. (16)** (`\label{eq:expectation-M}`) proving
  `M(X) = (D + 1)⁻¹ • X + (X.trace / (D + 1)) • 1` via elementary Haar left/right equivariance on
  `Matrix.unitaryGroup d ℂ`, and **Eq. (17)** (`\label{eq:M-inverse}`) proving
  `M⁻¹(X) = (D + 1) • X - X.trace • 1`.
- `haarSingleShotShadow_eq`, `trace_haarSingleShotShadow_eq_one`,
  `eigenvalues₀_haarSingleShotShadow`:
  **Eq. (18)** (`\label{eq:shadow-unitary}`) proving
  `wh ρ_m = (D + 1) • (U_mᴴ p̂_m)(U_mᴴ p̂_m)ᴴ - 1`, trace `1`, and exact sorted eigenvalues
  `(D, -1, ..., -1)` (`eigenvalues₀ 0 = D` and `eigenvalues₀ i = -1` for `i ≠ 0`).
- `integral_trace_haar_csEstimator_sub_sq_one_shot`: single-shot (`L = 1`) Haar CS observable MSE
  specialization of Theorem 1.
- `qubitZeroState`, `qubitZeroState_def`, `isDensityMatrix_qubitZeroState`,
  `rlsConditionNumber_strictAnti_computationalBasis`, `qubitIntendedDomain_joint_witness`,
  `erratum_eq12_mu_zero_noninvertible`, `erratum_sec44_rls_duplication_ne`:
  concrete intended-domain `Fin 2` witnesses verifying joint satisfiability of all main theorems
  and proving counterexamples for the two source discrepancies documented in
  `README.md#formalization-notes`.

## Source correspondence

- `\label{eq:expectation-M}` (`Eq. 16`): `haarShadowChannel_eq`.
- `\label{eq:M-inverse}` (`Eq. 17`): `haarShadowChannelInverse`,
  `haarShadowChannel_haarShadowChannelInverse`, `haarShadowChannelInverse_haarShadowChannel`,
  `isUnit_haarShadowChannel`, `isUnit_shadowChannel_haarProb`, `haarShadowChannelEquiv_symm_eq`.
- `\label{eq:shadow-unitary}` (`Eq. 18` & eigenvalue paragraph): `haarSingleShotShadow_eq`,
  `trace_haarSingleShotShadow_eq_one`, `eigenvalues₀_haarSingleShotShadow`.
- Section 4.4 (`L = 1` Haar reduction): `integral_trace_haar_csEstimator_sub_sq_one_shot`.

## Formalization notes

- `erratum_eq12_mu_zero_noninvertible`: concrete `Fin 2` (`D = 2`, `M = 1`, computational-basis
  rank-1 POVM) witness showing `rlsGramOp A 0 = ensembleGramOp A` is not invertible (`¬ IsUnit`)
  and `rlsObjective A 0 p` has infinitely many distinct global minimizers at `μ = 0` (`Eq. 12`).
- `erratum_sec44_rls_duplication_ne`: concrete `Fin 2` (`D = 2`, `M = 1`, `L = 2`, `μ = 1`)
  witness showing `rlsEstimator (dupPOVM A 2) hμ (dupOneHot outcome) ≠ rlsEstimator A hμ p` when
  `μ` is left unscaled in Section 4.4.
-/

public section

noncomputable section

open Convexity MeasureTheory ProbabilityTheory
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace Matrix
open scoped Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2310_16921

section HaarSecondMomentAndChannel

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Rank-1 orthonormal POVM family `U ↦ rankOnePOVMOfUnitary (U : Matrix d d ℂ)` on the compact
unitary group `Matrix.unitaryGroup d ℂ`. -/
def haarRankOnePOVM (U : Matrix.unitaryGroup d ℂ) : d → Matrix d d ℂ :=
  rankOnePOVMOfUnitary (U : Matrix d d ℂ)

/-- Pointwise evaluation of `haarRankOnePOVM`. -/
@[simp, grind =]
theorem haarRankOnePOVM_apply (U : Matrix.unitaryGroup d ℂ) (k : d) :
    haarRankOnePOVM U k = rankOnePOVMOfUnitary (U : Matrix d d ℂ) k := by rfl

/-- Continuity of `haarRankOnePOVM` on `Matrix.unitaryGroup d ℂ`. -/
theorem continuous_haarRankOnePOVM :
    Continuous (haarRankOnePOVM (d := d)) := by
  refine continuous_pi fun k ↦ continuous_matrix fun i j ↦ ?_
  simp only [haarRankOnePOVM_apply, rankOnePOVMOfUnitary_apply, RCLike.star_def]
  exact (Complex.continuous_conj.comp (continuous_subtype_val.matrix_elem k i)).mul
    (continuous_subtype_val.matrix_elem k j)

/-- Measurability of `haarRankOnePOVM` on `Matrix.unitaryGroup d ℂ`. -/
theorem measurable_haarRankOnePOVM :
    Measurable (haarRankOnePOVM (d := d)) :=
  continuous_haarRankOnePOVM.measurable

/-- Every `haarRankOnePOVM U` is a valid POVM. -/
theorem isPOVM_haarRankOnePOVM (U : Matrix.unitaryGroup d ℂ) :
    Matrix.IsPOVM (haarRankOnePOVM U) :=
  isPOVM_rankOnePOVMOfUnitary U.2

/-- Haar-averaged rank-1 shadow channel `M(X) = E_{U ~ Haar}[povmGramOp (haarRankOnePOVM U) X]`
(`Eq. 16`, `\label{eq:expectation-M}`). -/
def haarShadowChannel : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ :=
  shadowChannel (TauCeti.haarProb (Matrix.unitaryGroup d ℂ))
    measurable_haarRankOnePOVM isPOVM_haarRankOnePOVM

/-- Definitional unfolding of `haarShadowChannel`. -/
theorem haarShadowChannel_def :
    haarShadowChannel (d := d) =
      shadowChannel (TauCeti.haarProb (Matrix.unitaryGroup d ℂ))
        measurable_haarRankOnePOVM isPOVM_haarRankOnePOVM := by rfl

private def mulLeftRightCLM (A B : Matrix d d ℂ) : Matrix d d ℂ →L[ℂ] Matrix d d ℂ :=
  LinearMap.mkContinuous
    { toFun := fun X ↦ A * X * B
      map_add' := fun _ _ ↦ by simp [mul_add, add_mul]
      map_smul' := fun _ _ ↦ by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
    (‖A‖ * ‖B‖) fun X ↦ by
      calc ‖A * X * B‖ ≤ ‖A * X‖ * ‖B‖ := Matrix.l2_opNorm_mul (A * X) B
        _ ≤ (‖A‖ * ‖X‖) * ‖B‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul A X) (norm_nonneg B)
        _ = (‖A‖ * ‖B‖) * ‖X‖ := by ring

private def traceCLM : Matrix d d ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous (Matrix.traceLinearMap d ℂ ℂ) (Fintype.card d)
    Matrix.norm_trace_le_card_mul_l2_opNorm

private lemma rankOnePOVMOfUnitary_conj {d' : Type*} [Fintype d']
    (U V : Matrix d' d' ℂ) (k : d') :
    V * rankOnePOVMOfUnitary U k * Vᴴ = rankOnePOVMOfUnitary (U * Vᴴ) k := by
  ext i j
  simp only [Matrix.mul_apply, rankOnePOVMOfUnitary_apply, Matrix.conjTranspose_apply,
    RCLike.star_def, map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

private lemma povmGramOp_haarRankOnePOVM_conj (U V : Matrix.unitaryGroup d ℂ) (X : Matrix d d ℂ) :
    (V : Matrix d d ℂ) * povmGramOp (haarRankOnePOVM U) ((V : Matrix d d ℂ)ᴴ * X * V) *
        (V : Matrix d d ℂ)ᴴ =
      povmGramOp (haarRankOnePOVM (U * V⁻¹)) X := by
  have hVinv : ((V⁻¹ : Matrix.unitaryGroup d ℂ) : Matrix d d ℂ) = (V : Matrix d d ℂ)ᴴ := by
    rw [← Matrix.star_eq_conjTranspose]
    rfl
  have hUV : ((U * V⁻¹ : Matrix.unitaryGroup d ℂ) : Matrix d d ℂ) =
      (U : Matrix d d ℂ) * (V : Matrix d d ℂ)ᴴ := by
    rw [Submonoid.coe_mul, hVinv]
  have hHermU : ∀ k, (haarRankOnePOVM U k).IsHermitian :=
    fun k ↦ isHermitian_rankOnePOVMOfUnitary (U : Matrix d d ℂ) k
  have hHermUV : ∀ k, (haarRankOnePOVM (U * V⁻¹) k).IsHermitian :=
    fun k ↦ isHermitian_rankOnePOVMOfUnitary ((U * V⁻¹ : Matrix.unitaryGroup d ℂ) : Matrix d d ℂ) k
  rw [povmGramOp_apply hHermU, povmGramOp_apply hHermUV, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [haarRankOnePOVM_apply]
  rw [Matrix.mul_smul, Matrix.smul_mul, rankOnePOVMOfUnitary_conj, ← hUV]
  congr 1
  have hcyc :
      (rankOnePOVMOfUnitary (U : Matrix d d ℂ) k *
          ((V : Matrix d d ℂ)ᴴ * X * (V : Matrix d d ℂ))).trace =
        (((V : Matrix d d ℂ) * rankOnePOVMOfUnitary (U : Matrix d d ℂ) k *
            (V : Matrix d d ℂ)ᴴ) * X).trace := by
    calc (rankOnePOVMOfUnitary (U : Matrix d d ℂ) k *
            ((V : Matrix d d ℂ)ᴴ * X * (V : Matrix d d ℂ))).trace
        = ((rankOnePOVMOfUnitary (U : Matrix d d ℂ) k * (V : Matrix d d ℂ)ᴴ * X) *
            (V : Matrix d d ℂ)).trace := by simp only [Matrix.mul_assoc]
      _ = ((V : Matrix d d ℂ) *
            (rankOnePOVMOfUnitary (U : Matrix d d ℂ) k * (V : Matrix d d ℂ)ᴴ * X)).trace :=
          Matrix.trace_mul_comm _ _
      _ = (((V : Matrix d d ℂ) * rankOnePOVMOfUnitary (U : Matrix d d ℂ) k *
            (V : Matrix d d ℂ)ᴴ) * X).trace := by simp only [Matrix.mul_assoc]
  rw [hcyc, rankOnePOVMOfUnitary_conj, ← hUV]

/-- Unitary equivariance of `haarShadowChannel`:
`V * haarShadowChannel X * Vᴴ = haarShadowChannel (V * X * Vᴴ)` for all `V ∈ U(d)`. -/
theorem unitary_conj_haarShadowChannel (V : Matrix.unitaryGroup d ℂ) (X : Matrix d d ℂ) :
    (V : Matrix d d ℂ) * haarShadowChannel X * (V : Matrix d d ℂ)ᴴ =
      haarShadowChannel ((V : Matrix d d ℂ) * X * (V : Matrix d d ℂ)ᴴ) := by
  let Y := (V : Matrix d d ℂ) * X * (V : Matrix d d ℂ)ᴴ
  have hX : (V : Matrix d d ℂ)ᴴ * Y * (V : Matrix d d ℂ) = X := by
    dsimp only [Y]
    have h1 : (V : Matrix d d ℂ)ᴴ * (V : Matrix d d ℂ) = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp V.2)
    calc (V : Matrix d d ℂ)ᴴ * ((V : Matrix d d ℂ) * X * (V : Matrix d d ℂ)ᴴ) *
            (V : Matrix d d ℂ)
        = ((V : Matrix d d ℂ)ᴴ * (V : Matrix d d ℂ)) * X *
            ((V : Matrix d d ℂ)ᴴ * (V : Matrix d d ℂ)) := by simp only [Matrix.mul_assoc]
      _ = X := by rw [h1, Matrix.one_mul, Matrix.mul_one]
  have hint := integrable_povmGramOp (P := TauCeti.haarProb (Matrix.unitaryGroup d ℂ))
    measurable_haarRankOnePOVM isPOVM_haarRankOnePOVM X
  have hcomm := ((mulLeftRightCLM (V : Matrix d d ℂ) (V : Matrix d d ℂ)ᴴ).integral_comp_comm
    hint).symm
  have heval : ∀ Z : Matrix d d ℂ,
      mulLeftRightCLM (V : Matrix d d ℂ) (V : Matrix d d ℂ)ᴴ Z =
        (V : Matrix d d ℂ) * Z * (V : Matrix d d ℂ)ᴴ := fun _ ↦ rfl
  simp_rw [heval] at hcomm
  rw [haarShadowChannel_def, shadowChannel_apply, hcomm, shadowChannel_apply]
  conv_lhs =>
    arg 2; ext U
    rw [← hX, povmGramOp_haarRankOnePOVM_conj U V Y]
  exact Matrix.integral_unitaryGroup_mul_right
    (fun U : Matrix.unitaryGroup d ℂ ↦ povmGramOp (haarRankOnePOVM U) Y) V⁻¹

/-- `haarShadowChannel` fixes `(1 : Matrix d d ℂ)`. -/
@[simp]
theorem haarShadowChannel_one :
    haarShadowChannel (1 : Matrix d d ℂ) = 1 := by
  rw [haarShadowChannel_def, shadowChannel_apply]
  have hconst : (fun U : Matrix.unitaryGroup d ℂ ↦
      povmGramOp (haarRankOnePOVM U) (1 : Matrix d d ℂ)) = fun _ ↦ 1 := by
    funext U
    have hHerm : ∀ k, (haarRankOnePOVM U k).IsHermitian :=
      fun k ↦ isHermitian_rankOnePOVMOfUnitary (U : Matrix d d ℂ) k
    rw [povmGramOp_apply hHerm]
    simp only [haarRankOnePOVM_apply, Matrix.mul_one, trace_rankOnePOVMOfUnitary U.2, one_smul]
    exact (isPOVM_rankOnePOVMOfUnitary U.2).2
  rw [hconst, integral_const, probReal_univ, one_smul]

/-- `haarShadowChannel` preserves trace: `(haarShadowChannel X).trace = X.trace`. -/
@[simp]
theorem trace_haarShadowChannel (X : Matrix d d ℂ) :
    (haarShadowChannel X).trace = X.trace := by
  have hint := integrable_povmGramOp (P := TauCeti.haarProb (Matrix.unitaryGroup d ℂ))
    measurable_haarRankOnePOVM isPOVM_haarRankOnePOVM X
  have hcomm := (traceCLM.integral_comp_comm hint).symm
  have heval : ∀ Z : Matrix d d ℂ, traceCLM Z = Z.trace := fun _ ↦ rfl
  simp_rw [heval] at hcomm
  rw [haarShadowChannel_def, shadowChannel_apply, hcomm]
  have hconst : (fun U : Matrix.unitaryGroup d ℂ ↦
      (povmGramOp (haarRankOnePOVM U) X).trace) = fun _ ↦ X.trace := by
    funext U
    have hHerm : ∀ k, (haarRankOnePOVM U k).IsHermitian :=
      fun k ↦ isHermitian_rankOnePOVMOfUnitary (U : Matrix d d ℂ) k
    rw [povmGramOp_apply hHerm, Matrix.trace_sum]
    simp only [haarRankOnePOVM_apply, Matrix.trace_smul, trace_rankOnePOVMOfUnitary U.2,
      smul_eq_mul, mul_one, ← Matrix.trace_sum, ← Finset.sum_mul,
      (isPOVM_rankOnePOVMOfUnitary U.2).2, Matrix.one_mul]
  rw [hconst, integral_const, probReal_univ, one_smul]

omit [Fintype d] in
private lemma diagonal_conjTranspose (f : d → ℂ) :
    (Matrix.diagonal f)ᴴ = Matrix.diagonal (fun x ↦ star (f x)) := by
  ext a b
  by_cases hab : a = b
  · subst hab; simp
  · simp [Matrix.diagonal_apply_ne _ hab, Matrix.diagonal_apply_ne _ (Ne.symm hab)]

private lemma phaseAt_mem_unitaryGroup (i : d) (z : ℂ) (hz : z * star z = 1) :
    (Matrix.diagonal fun x : d ↦ if x = i then z else 1) ∈ Matrix.unitaryGroup d ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal]
  ext a b
  by_cases hab : a = b
  · subst hab
    by_cases hai : a = i
    · subst hai
      simp only [Matrix.diagonal_apply_eq, ↓reduceIte, Matrix.one_apply_eq]
      exact hz
    · simp [hai]
  · simp [Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]

private lemma swapPerm_mem_unitary (i j : d) :
    ((Equiv.swap i j).toPEquiv.toMatrix : Matrix d d ℂ) ∈ Matrix.unitaryGroup d ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hstar : star ((Equiv.swap i j).toPEquiv.toMatrix : Matrix d d ℂ) =
      ((Equiv.swap i j).symm.toPEquiv.toMatrix : Matrix d d ℂ) := by
    rw [Matrix.star_eq_conjTranspose, Equiv.toPEquiv_symm, PEquiv.toMatrix_symm]
    ext a b
    simp [PEquiv.toMatrix_apply]
  rw [hstar, ← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans, Equiv.self_trans_symm,
    Equiv.toPEquiv_refl, PEquiv.toMatrix_refl]

private def rotTwoMatrix {d' : Type*} [DecidableEq d'] (i j : d') : Matrix d' d' ℂ :=
  let r : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  Matrix.of fun a b : d' ↦
    if a = i ∧ b = i then r
    else if a = i ∧ b = j then r
    else if a = j ∧ b = i then r
    else if a = j ∧ b = j then -r
    else if a = b then 1 else 0

private lemma rotTwoMatrix_apply_ii {d' : Type*} [DecidableEq d'] (i j : d') :
    rotTwoMatrix i j i i = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  simp [rotTwoMatrix]

private lemma rotTwoMatrix_apply_ij {d' : Type*} [DecidableEq d'] (i j : d') :
    rotTwoMatrix i j i j = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  simp [rotTwoMatrix]

private lemma rotTwoMatrix_apply_ji {d' : Type*} [DecidableEq d'] {i j : d'} (hij : i ≠ j) :
    rotTwoMatrix i j j i = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  simp [rotTwoMatrix, hij.symm]

private lemma rotTwoMatrix_apply_jj {d' : Type*} [DecidableEq d'] {i j : d'} (hij : i ≠ j) :
    rotTwoMatrix i j j j = -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  simp [rotTwoMatrix, hij.symm]

private lemma rotTwoMatrix_apply_i_other {d' : Type*} [DecidableEq d'] {i j x : d'}
    (hxi : x ≠ i) (hxj : x ≠ j) :
    rotTwoMatrix i j i x = 0 := by
  have hix : ¬(i = x) := hxi.symm
  simp [rotTwoMatrix, hxi, hxj, hix]

private lemma rotTwoMatrix_apply_j_other {d' : Type*} [DecidableEq d'] {i j x : d'}
    (hij : i ≠ j) (hxi : x ≠ i) (hxj : x ≠ j) :
    rotTwoMatrix i j j x = 0 := by
  have hjx : ¬(j = x) := hxj.symm
  simp [rotTwoMatrix, hij.symm, hxi, hxj, hjx]

private lemma rotTwoMatrix_apply_other_i {d' : Type*} [DecidableEq d'] {i j x : d'}
    (hxi : x ≠ i) (hxj : x ≠ j) :
    rotTwoMatrix i j x i = 0 := by
  simp [rotTwoMatrix, hxi, hxj]

private lemma rotTwoMatrix_apply_other_diag {d' : Type*} [DecidableEq d'] {i j x : d'}
    (hxi : x ≠ i) (hxj : x ≠ j) :
    rotTwoMatrix i j x x = 1 := by
  simp [rotTwoMatrix, hxi, hxj]

private lemma rotTwoMatrix_apply_other_off {d' : Type*} [DecidableEq d'] {i j x y : d'}
    (hxi : x ≠ i) (hxj : x ≠ j) (hxy : x ≠ y) :
    rotTwoMatrix i j x y = 0 := by
  simp [rotTwoMatrix, hxi, hxj, hxy]

private lemma rotTwoMatrix_conjTranspose {d' : Type*} [DecidableEq d'] {i j : d'} (hij : i ≠ j) :
    (rotTwoMatrix i j)ᴴ = rotTwoMatrix i j := by
  have hr_conj : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    simp
  ext a b
  rw [Matrix.conjTranspose_apply]
  by_cases hai : a = i
  · subst hai
    by_cases hbi : b = a
    · subst hbi
      rw [rotTwoMatrix_apply_ii, hr_conj]
    · by_cases hbj : b = j
      · subst hbj
        rw [rotTwoMatrix_apply_ji hij, rotTwoMatrix_apply_ij, hr_conj]
      · rw [rotTwoMatrix_apply_other_i hbi hbj, rotTwoMatrix_apply_i_other hbi hbj, star_zero]
  · by_cases haj : a = j
    · subst haj
      by_cases hbi : b = i
      · subst hbi
        rw [rotTwoMatrix_apply_ij, rotTwoMatrix_apply_ji hij, hr_conj]
      · by_cases hbj : b = a
        · subst hbj
          rw [rotTwoMatrix_apply_jj hij, star_neg, hr_conj]
        · have hbji : b ≠ i := hbi
          have hbjj : b ≠ a := hbj
          have h1 : rotTwoMatrix i a b a = 0 :=
            rotTwoMatrix_apply_other_off hbji hbjj hbj
          rw [h1, rotTwoMatrix_apply_j_other hij hbi hbj, star_zero]
    · by_cases hbi : b = i
      · subst hbi
        rw [rotTwoMatrix_apply_i_other hai haj, rotTwoMatrix_apply_other_i hai haj, star_zero]
      · by_cases hbj : b = j
        · subst hbj
          rw [rotTwoMatrix_apply_j_other hij hai haj,
            rotTwoMatrix_apply_other_off hai haj haj, star_zero]
        · by_cases hab : a = b
          · subst hab
            rw [rotTwoMatrix_apply_other_diag hai haj, star_one]
          · rw [rotTwoMatrix_apply_other_off hbi hbj (Ne.symm hab),
              rotTwoMatrix_apply_other_off hai haj hab, star_zero]

private lemma rotTwo_mem_unitaryGroup {i j : d} (hij : i ≠ j) :
    rotTwoMatrix i j ∈ Matrix.unitaryGroup d ℂ := by
  let r : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  have hr2 : r * r + r * r = 1 := by
    dsimp only [r]
    have h2 : (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = 2 := by
      norm_cast
      exact Real.sq_sqrt (by norm_num)
    have hne : (((Real.sqrt 2 : ℝ) : ℂ)) ≠ 0 := by
      norm_cast
      positivity
    field_simp [hne]
    linear_combination -h2
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, rotTwoMatrix_conjTranspose hij]
  ext a b
  rw [Matrix.mul_apply]
  by_cases hai : a = i
  · subst hai
    have hrest : ∀ x ∉ ({a, j} : Finset d), rotTwoMatrix a j a x * rotTwoMatrix a j x b = 0 :=
      fun x hx ↦ by
        have hxa : x ≠ a := fun h ↦ hx (by simp [h])
        have hxj : x ≠ j := fun h ↦ hx (by simp [h])
        rw [rotTwoMatrix_apply_i_other hxa hxj, zero_mul]
    rw [← Finset.sum_subset (Finset.subset_univ {a, j}) (fun x _ hx ↦ hrest x hx),
      Finset.sum_pair hij]
    rw [rotTwoMatrix_apply_ii, rotTwoMatrix_apply_ij]
    by_cases hba : b = a
    · subst hba
      rw [rotTwoMatrix_apply_ii, rotTwoMatrix_apply_ji hij, Matrix.one_apply_eq]
      exact hr2
    · by_cases hbj : b = j
      · subst hbj
        rw [rotTwoMatrix_apply_ij, rotTwoMatrix_apply_jj hij, Matrix.one_apply_ne hij]
        ring
      · rw [rotTwoMatrix_apply_i_other hba hbj, rotTwoMatrix_apply_j_other hij hba hbj,
          Matrix.one_apply_ne (Ne.symm hba)]
        ring
  · by_cases haj : a = j
    · subst haj
      have hrest : ∀ x ∉ ({i, a} : Finset d), rotTwoMatrix i a a x * rotTwoMatrix i a x b = 0 :=
        fun x hx ↦ by
          have hxi : x ≠ i := fun h ↦ hx (by simp [h])
          have hxa : x ≠ a := fun h ↦ hx (by simp [h])
          rw [rotTwoMatrix_apply_j_other hij hxi hxa, zero_mul]
      rw [← Finset.sum_subset (Finset.subset_univ {i, a}) (fun x _ hx ↦ hrest x hx),
        Finset.sum_pair hij]
      rw [rotTwoMatrix_apply_ji hij, rotTwoMatrix_apply_jj hij]
      by_cases hbi : b = i
      · subst hbi
        rw [rotTwoMatrix_apply_ii, rotTwoMatrix_apply_ji hij, Matrix.one_apply_ne hij.symm]
        ring
      · by_cases hba : b = a
        · subst hba
          rw [rotTwoMatrix_apply_ij, rotTwoMatrix_apply_jj hij, Matrix.one_apply_eq]
          linear_combination hr2
        · rw [rotTwoMatrix_apply_i_other hbi hba, rotTwoMatrix_apply_j_other hij hbi hba,
            Matrix.one_apply_ne (Ne.symm hba)]
          ring
    · rw [Finset.sum_eq_single a]
      · rw [rotTwoMatrix_apply_other_diag hai haj, one_mul]
        by_cases hab : a = b
        · subst hab; rw [rotTwoMatrix_apply_other_diag hai haj, Matrix.one_apply_eq]
        · rw [rotTwoMatrix_apply_other_off hai haj hab, Matrix.one_apply_ne hab]
      · intro x _ hxa
        rw [rotTwoMatrix_apply_other_off hai haj (Ne.symm hxa), zero_mul]
      · intro ha'; exact (ha' (Finset.mem_univ a)).elim

private lemma haarShadowChannel_single_diag (i : d) :
    ∃ α β : ℂ, haarShadowChannel (Matrix.single i i (1 : ℂ)) =
      α • Matrix.single i i (1 : ℂ) + β • (1 : Matrix d d ℂ) := by
  set S := haarShadowChannel (Matrix.single i i (1 : ℂ))
  have hdiag_S : ∀ a b : d, a ≠ b → S a b = 0 := fun a b hab ↦ by
    let D : Matrix.unitaryGroup d ℂ := ⟨_, phaseAt_mem_unitaryGroup a (-1) (by simp)⟩
    have hfix : (D : Matrix d d ℂ) * Matrix.single i i (1 : ℂ) * (D : Matrix d d ℂ)ᴴ =
        Matrix.single i i (1 : ℂ) := by
      ext x y
      simp only [D, diagonal_conjTranspose, Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases hxi : x = i
      · subst hxi
        by_cases hyx : y = x
        · subst y
          by_cases hxa : x = a <;> simp [hxa]
        · simp [Ne.symm hyx]
      · simp [Ne.symm hxi]
    have heq := unitary_conj_haarShadowChannel D (Matrix.single i i (1 : ℂ))
    rw [hfix] at heq
    have hentry : ((D : Matrix d d ℂ) * S * (D : Matrix d d ℂ)ᴴ) a b = S a b :=
      congrFun (congrFun heq a) b
    simp only [D, diagonal_conjTranspose, Matrix.diagonal_mul, Matrix.mul_diagonal,
      ↓reduceIte, hab.symm, star_one, mul_one, neg_one_mul] at hentry
    have h2 : (2 : ℂ) * S a b = 0 := by linear_combination -hentry
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  by_cases hex : ∃ j₀ : d, j₀ ≠ i
  · obtain ⟨j₀, hj₀⟩ := hex
    have hconst_off : ∀ j : d, j ≠ i → S j j = S j₀ j₀ := fun j hj ↦ by
      let P : Matrix.unitaryGroup d ℂ := ⟨_, swapPerm_mem_unitary j j₀⟩
      have hP_ct : (P : Matrix d d ℂ)ᴴ = ((Equiv.swap j j₀).symm.toPEquiv.toMatrix :
          Matrix d d ℂ) := by
        rw [← Matrix.star_eq_conjTranspose, Equiv.toPEquiv_symm, PEquiv.toMatrix_symm]
        ext x y; simp [P, PEquiv.toMatrix_apply]
      have hfix : (P : Matrix d d ℂ) * Matrix.single i i (1 : ℂ) * (P : Matrix d d ℂ)ᴴ =
          Matrix.single i i (1 : ℂ) := by
        ext x y
        simp only [P, hP_ct, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv,
          Matrix.submatrix_apply, id_eq, Equiv.symm_swap]
        have hswap_i : ∀ z : d, (i = Equiv.swap j j₀ z) ↔ (i = z) := fun z ↦ by
          constructor <;> intro hz
          · have := congrArg (Equiv.swap j j₀) hz.symm
            rw [Equiv.swap_apply_self, Equiv.swap_apply_of_ne_of_ne hj.symm hj₀.symm] at this
            exact this.symm
          · subst hz
            exact (Equiv.swap_apply_of_ne_of_ne hj.symm hj₀.symm).symm
        simp only [Matrix.single_apply, hswap_i]
      have heq := unitary_conj_haarShadowChannel P (Matrix.single i i (1 : ℂ))
      rw [hfix] at heq
      have hentry := congrFun (congrFun heq j) j
      change ((P : Matrix d d ℂ) * S * (P : Matrix d d ℂ)ᴴ) j j = S j j at hentry
      simpa only [P, hP_ct, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv,
        Matrix.submatrix_apply, id_eq, Equiv.symm_swap, Equiv.swap_apply_left] using hentry.symm
    refine ⟨S i i - S j₀ j₀, S j₀ j₀, ?_⟩
    ext a b
    by_cases hab : a = b
    · subst hab
      by_cases hai : a = i
      · subst hai; simp
      · simp [Ne.symm hai, hconst_off a hai]
    · have hsingle : Matrix.single i i (1 : ℂ) a b = 0 := by
        rw [Matrix.single_apply]
        simp only [ite_eq_right_iff, and_imp]
        intro hia hib
        exact (hab (hia.symm.trans hib)).elim
      simp only [Matrix.add_apply, Matrix.smul_apply, hdiag_S a b hab, hsingle,
        Matrix.one_apply_ne hab, smul_zero, add_zero]
  · push Not at hex
    refine ⟨0, S i i, ?_⟩
    ext a b
    rw [hex a, hex b]
    simp

private lemma haarShadowChannel_single_eq (i : d) :
    haarShadowChannel (Matrix.single i i (1 : ℂ)) =
      ((Fintype.card d : ℂ) + 1)⁻¹ • Matrix.single i i (1 : ℂ) +
        ((Fintype.card d : ℂ) + 1)⁻¹ • (1 : Matrix d d ℂ) := by
  have hcard1 : ((Fintype.card d : ℂ) + 1) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero (Fintype.card d)
  obtain ⟨α, β, hS⟩ := haarShadowChannel_single_diag i
  by_cases hex : ∃ j : d, j ≠ i
  · obtain ⟨j, hj⟩ := hex
    have hij : i ≠ j := hj.symm
    let R : Matrix.unitaryGroup d ℂ := ⟨rotTwoMatrix i j, rotTwo_mem_unitaryGroup hij⟩
    let r : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
    have hr2 : r * r = (2 : ℂ)⁻¹ := by
      dsimp only [r]
      rw [← mul_inv]
      congr 1
      norm_cast
      simp
    have hR_Herm : (R : Matrix d d ℂ)ᴴ = (R : Matrix d d ℂ) :=
      rotTwoMatrix_conjTranspose hij
    have hconj_Eii : (R : Matrix d d ℂ) * Matrix.single i i (1 : ℂ) * (R : Matrix d d ℂ)ᴴ =
        (2 : ℂ)⁻¹ • (Matrix.single i i (1 : ℂ) + Matrix.single i j (1 : ℂ) +
          Matrix.single j i (1 : ℂ) + Matrix.single j j (1 : ℂ)) := by
      rw [hR_Herm]
      ext a b
      have hmul1 : ((R : Matrix d d ℂ) * Matrix.single i i (1 : ℂ) * (R : Matrix d d ℂ)) a b =
          rotTwoMatrix i j a i * rotTwoMatrix i j i b := by
        change (rotTwoMatrix i j * Matrix.single i i (1 : ℂ) * rotTwoMatrix i j) a b = _
        simp only [Matrix.mul_apply, Matrix.single_apply]
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single i]
          · simp
          · intro x _ hxi; simp [hxi.symm]
          · intro hi; exact (hi (Finset.mem_univ i)).elim
        · intro x _ hxi
          have h0 : ∑ y : d, rotTwoMatrix i j a y * (if i = y ∧ i = x then (1 : ℂ) else 0) = 0 :=
            Finset.sum_eq_zero fun y _ ↦ by simp [hxi.symm]
          rw [h0, zero_mul]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      rw [hmul1]
      by_cases hai : a = i
      · subst hai
        by_cases hbi : b = a
        · subst hbi
          rw [rotTwoMatrix_apply_ii]
          simp [r, hr2, hij.symm]
        · by_cases hbj : b = j
          · subst hbj
            rw [rotTwoMatrix_apply_ii, rotTwoMatrix_apply_ij]
            simp [r, hr2, hij, hij.symm]
          · rw [rotTwoMatrix_apply_i_other hbi hbj, mul_zero]
            simp [Ne.symm hbi, Ne.symm hbj]
      · by_cases haj : a = j
        · subst haj
          by_cases hbi : b = i
          · subst hbi
            rw [rotTwoMatrix_apply_ji hij, rotTwoMatrix_apply_ii]
            simp [r, hr2, hij, hij.symm]
          · by_cases hbj : b = a
            · subst hbj
              rw [rotTwoMatrix_apply_ji hij, rotTwoMatrix_apply_ij]
              simp [r, hr2, hij]
            · rw [rotTwoMatrix_apply_i_other hbi hbj, mul_zero]
              simp [hij, Ne.symm hbi, Ne.symm hbj]
        · rw [rotTwoMatrix_apply_other_i hai haj, zero_mul]
          simp [Ne.symm hai, Ne.symm haj]
    have hOff_ij : ∀ a b : d, a ≠ b →
        ∃ γ : ℂ, haarShadowChannel (Matrix.single a b (1 : ℂ)) = γ • Matrix.single a b (1 : ℂ) :=
      fun a b hab ↦ by
        set T := haarShadowChannel (Matrix.single a b (1 : ℂ))
        let Da : Matrix.unitaryGroup d ℂ := ⟨_, phaseAt_mem_unitaryGroup a Complex.I (by simp)⟩
        let Db : Matrix.unitaryGroup d ℂ := ⟨_, phaseAt_mem_unitaryGroup b Complex.I (by simp)⟩
        have hDa_Eab : (Da : Matrix d d ℂ) * Matrix.single a b (1 : ℂ) *
            (Da : Matrix d d ℂ)ᴴ = Complex.I • Matrix.single a b (1 : ℂ) := by
          ext u v
          simp only [Da, diagonal_conjTranspose, Matrix.diagonal_mul, Matrix.mul_diagonal]
          by_cases hua : u = a
          · subst hua
            by_cases hvb : v = b
            · subst hvb; simp [hab.symm]
            · simp [Ne.symm hvb]
          · simp [Ne.symm hua]
        have hDb_Eab : (Db : Matrix d d ℂ) * Matrix.single a b (1 : ℂ) *
            (Db : Matrix d d ℂ)ᴴ = (-Complex.I) • Matrix.single a b (1 : ℂ) := by
          ext u v
          simp only [Db, diagonal_conjTranspose, Matrix.diagonal_mul, Matrix.mul_diagonal]
          by_cases hua : u = a
          · subst hua
            by_cases hvb : v = b
            · subst hvb; simp [hab]
            · simp [Ne.symm hvb]
          · simp [Ne.symm hua]
        have heq_a := unitary_conj_haarShadowChannel Da (Matrix.single a b (1 : ℂ))
        rw [hDa_Eab, map_smul] at heq_a
        have heq_b := unitary_conj_haarShadowChannel Db (Matrix.single a b (1 : ℂ))
        rw [hDb_Eab, map_smul] at heq_b
        have hzero : ∀ x y : d, ¬(x = a ∧ y = b) → T x y = 0 := fun x y hxy ↦ by
          by_cases hxa : x = a
          · subst hxa
            have hyb : y ≠ b := fun hyb ↦ hxy ⟨rfl, hyb⟩
            have hentry : ((Db : Matrix d d ℂ) * T * (Db : Matrix d d ℂ)ᴴ) x y =
                ((-Complex.I) • T) x y :=
              congrFun (congrFun heq_b x) y
            simp only [Db, diagonal_conjTranspose, Matrix.diagonal_mul, Matrix.mul_diagonal,
              hab, hyb, ↓reduceIte, star_one, one_mul, mul_one, Matrix.smul_apply,
              smul_eq_mul] at hentry
            have hI : (1 + Complex.I) * T x y = 0 := by linear_combination hentry
            have h1I : (1 + Complex.I : ℂ) ≠ 0 := by
              intro h0; have := congrArg Complex.im h0; simp at this
            exact (mul_eq_zero.mp hI).resolve_left h1I
          · have hentry : ((Da : Matrix d d ℂ) * T * (Da : Matrix d d ℂ)ᴴ) x y =
                (Complex.I • T) x y :=
              congrFun (congrFun heq_a x) y
            simp only [Da, diagonal_conjTranspose, Matrix.diagonal_mul, Matrix.mul_diagonal,
              hxa, ↓reduceIte, one_mul, Matrix.smul_apply, smul_eq_mul] at hentry
            by_cases hya : y = a
            · subst hya
              simp only [↓reduceIte, RCLike.star_def, Complex.conj_I] at hentry
              have h2I : (2 * Complex.I) * T x y = 0 := by linear_combination -hentry
              have h2I_ne : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
              exact (mul_eq_zero.mp h2I).resolve_left h2I_ne
            · simp only [hya, ↓reduceIte, star_one, mul_one] at hentry
              have hI : (1 - Complex.I) * T x y = 0 := by linear_combination hentry
              have h1I : (1 - Complex.I : ℂ) ≠ 0 := by
                intro h0; have := congrArg Complex.im h0; simp at this
              exact (mul_eq_zero.mp hI).resolve_left h1I
        refine ⟨T a b, ?_⟩
        ext x y
        by_cases h : x = a ∧ y = b
        · rcases h with ⟨rfl, rfl⟩; simp
        · have hs : Matrix.single a b (1 : ℂ) x y = 0 := by
            rw [Matrix.single_apply]
            simp only [ite_eq_right_iff, and_imp]
            intro hax hby
            exact (h ⟨hax.symm, hby.symm⟩).elim
          simp [hzero x y h, hs]
    obtain ⟨γ, hEij⟩ := hOff_ij i j hij
    have hEji : haarShadowChannel (Matrix.single j i (1 : ℂ)) =
        star γ • Matrix.single j i (1 : ℂ) := by
      have hct_ij : (Matrix.single i j (1 : ℂ))ᴴ = Matrix.single j i (1 : ℂ) := by
        ext a b; simp [Matrix.single_apply, and_comm]
      have h1 := shadowChannel_conjTranspose
        (TauCeti.haarProb (Matrix.unitaryGroup d ℂ)) measurable_haarRankOnePOVM
        isPOVM_haarRankOnePOVM (Matrix.single i j (1 : ℂ))
      rw [← haarShadowChannel_def, hct_ij, hEij, Matrix.conjTranspose_smul, hct_ij] at h1
      exact h1.symm
    let P : Matrix.unitaryGroup d ℂ := ⟨_, swapPerm_mem_unitary i j⟩
    have hP_ct : (P : Matrix d d ℂ)ᴴ = ((Equiv.swap i j).symm.toPEquiv.toMatrix :
        Matrix d d ℂ) := by
      rw [← Matrix.star_eq_conjTranspose, Equiv.toPEquiv_symm, PEquiv.toMatrix_symm]
      ext a b; simp [P, PEquiv.toMatrix_apply]
    have hP_Eii : (P : Matrix d d ℂ) * Matrix.single i i (1 : ℂ) * (P : Matrix d d ℂ)ᴴ =
        Matrix.single j j (1 : ℂ) := by
      ext a b
      simp only [P, hP_ct, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv,
        Matrix.submatrix_apply, id_eq, Equiv.symm_swap, Matrix.single_apply]
      have hsw : ∀ z : d, i = Equiv.swap i j z ↔ j = z := fun z ↦ by
        constructor <;> intro hz
        · have := congrArg (Equiv.swap i j) hz; simpa using this
        · subst hz; simp
      simp [hsw]
    have hSjj_ij : haarShadowChannel (Matrix.single j j (1 : ℂ)) i j = 0 := by
      have heq := unitary_conj_haarShadowChannel P (Matrix.single i i (1 : ℂ))
      rw [hP_Eii, hS] at heq
      have hentry := congrFun (congrFun heq i) j
      have h0 : ((P : Matrix d d ℂ) * (α • Matrix.single i i (1 : ℂ) + β • 1) *
          (P : Matrix d d ℂ)ᴴ) i j = 0 := by
        simp [P, hP_ct, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv,
          Matrix.submatrix_apply, Equiv.symm_swap, hij, hij.symm]
      exact hentry.symm.trans h0
    have hSii_ij : haarShadowChannel (Matrix.single i i (1 : ℂ)) i j = 0 := by
      rw [hS]; simp [hij]
    have hrot_eq := unitary_conj_haarShadowChannel R (Matrix.single i i (1 : ℂ))
    have hrot_lhs_ij : ((R : Matrix d d ℂ) * haarShadowChannel (Matrix.single i i (1 : ℂ)) *
        (R : Matrix d d ℂ)ᴴ) i j = (2 : ℂ)⁻¹ * α := by
      have hlin : (R : Matrix d d ℂ) * (α • Matrix.single i i (1 : ℂ) + β • 1) *
          (R : Matrix d d ℂ)ᴴ =
          α • ((R : Matrix d d ℂ) * Matrix.single i i (1 : ℂ) * (R : Matrix d d ℂ)ᴴ) +
            β • ((R : Matrix d d ℂ) * 1 * (R : Matrix d d ℂ)ᴴ) := by
        rw [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]
      have hR2 : (R : Matrix d d ℂ) * 1 * (R : Matrix d d ℂ)ᴴ = 1 := by
        rw [Matrix.mul_one, ← Matrix.star_eq_conjTranspose]
        exact Matrix.mem_unitaryGroup_iff.mp R.2
      rw [hS, hlin, hconj_Eii, hR2]
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply, hij, hij.symm,
        true_and, false_and, and_false, ↓reduceIte, Matrix.one_apply_ne hij, smul_eq_mul]
      ring
    have hrot_rhs_ij : haarShadowChannel
        ((R : Matrix d d ℂ) * Matrix.single i i (1 : ℂ) * (R : Matrix d d ℂ)ᴴ) i j =
        (2 : ℂ)⁻¹ * γ := by
      rw [hconj_Eii, map_smul, map_add, map_add, map_add, hEij, hEji]
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, hSii_ij, hSjj_ij,
        Matrix.single_apply, hij.symm, true_and, false_and, ↓reduceIte]
      ring
    have hα_eq_γ : α = γ := by
      have hij_eq := congrFun (congrFun hrot_eq i) j
      rw [hrot_lhs_ij, hrot_rhs_ij] at hij_eq
      exact mul_left_cancel₀ (inv_ne_zero two_ne_zero) hij_eq
    have hγ_eq_β : γ = β := by
      let applyCLM : Matrix d d ℂ →L[ℂ] ℂ :=
        LinearMap.mkContinuous
          { toFun := fun M ↦ M i j
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
          1 fun M ↦ by
            change ‖M i j‖ ≤ 1 * ‖M‖
            rw [one_mul]
            exact Matrix.norm_apply_le_l2_opNorm M i j
      let applyCLM_jj : Matrix d d ℂ →L[ℂ] ℂ :=
        LinearMap.mkContinuous
          { toFun := fun M ↦ M j j
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
          1 fun M ↦ by
            change ‖M j j‖ ≤ 1 * ‖M‖
            rw [one_mul]
            exact Matrix.norm_apply_le_l2_opNorm M j j
      have hint_ij := integrable_povmGramOp (P := TauCeti.haarProb (Matrix.unitaryGroup d ℂ))
        measurable_haarRankOnePOVM isPOVM_haarRankOnePOVM (Matrix.single i j (1 : ℂ))
      have hint_ii := integrable_povmGramOp (P := TauCeti.haarProb (Matrix.unitaryGroup d ℂ))
        measurable_haarRankOnePOVM isPOVM_haarRankOnePOVM (Matrix.single i i (1 : ℂ))
      have hcomm_ij : haarShadowChannel (Matrix.single i j (1 : ℂ)) i j =
          ∫ U : Matrix.unitaryGroup d ℂ,
            povmGramOp (haarRankOnePOVM U) (Matrix.single i j (1 : ℂ)) i j
              ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ) := by
        rw [haarShadowChannel_def, shadowChannel_apply]
        exact (applyCLM.integral_comp_comm hint_ij).symm
      have hcomm_ii : haarShadowChannel (Matrix.single i i (1 : ℂ)) j j =
          ∫ U : Matrix.unitaryGroup d ℂ,
            povmGramOp (haarRankOnePOVM U) (Matrix.single i i (1 : ℂ)) j j
              ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ) := by
        rw [haarShadowChannel_def, shadowChannel_apply]
        exact (applyCLM_jj.integral_comp_comm hint_ii).symm
      have hpt : ∀ U : Matrix.unitaryGroup d ℂ,
          povmGramOp (haarRankOnePOVM U) (Matrix.single i j (1 : ℂ)) i j =
            povmGramOp (haarRankOnePOVM U) (Matrix.single i i (1 : ℂ)) j j := fun U ↦ by
        have hHerm : ∀ k, (haarRankOnePOVM U k).IsHermitian :=
          fun k ↦ isHermitian_rankOnePOVMOfUnitary (U : Matrix d d ℂ) k
        rw [povmGramOp_apply hHerm, povmGramOp_apply hHerm, Matrix.sum_apply, Matrix.sum_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [haarRankOnePOVM_apply, Matrix.smul_apply, smul_eq_mul]
        have htr_ab : ∀ (M : Matrix d d ℂ) (a b : d),
            (M * Matrix.single a b (1 : ℂ)).trace = M b a := fun M a b ↦ by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
          rw [Finset.sum_eq_single b]
          · rw [Finset.sum_eq_single a]
            · simp
            · intro x _ hxa; simp [hxa.symm]
            · intro ha; exact (ha (Finset.mem_univ a)).elim
          · intro x _ hxb
            exact Finset.sum_eq_zero fun y _ ↦ by simp [hxb.symm]
          · intro hb; exact (hb (Finset.mem_univ b)).elim
        rw [htr_ab _ i j, htr_ab _ i i]
        simp only [rankOnePOVMOfUnitary_apply]
        ring
      have hint_eq : haarShadowChannel (Matrix.single i j (1 : ℂ)) i j =
          haarShadowChannel (Matrix.single i i (1 : ℂ)) j j := by
        rw [hcomm_ij, hcomm_ii]
        congr 1
        funext U
        exact hpt U
      have hlhs : haarShadowChannel (Matrix.single i j (1 : ℂ)) i j = γ := by
        rw [hEij]; simp
      have hrhs : haarShadowChannel (Matrix.single i i (1 : ℂ)) j j = β := by
        rw [hS]; simp [hij]
      exact hlhs.symm.trans (hint_eq.trans hrhs)
    have hα_eq_β : α = β := hα_eq_γ.trans hγ_eq_β
    have htr : α + (Fintype.card d : ℂ) * β = 1 := by
      have ht := trace_haarShadowChannel (Matrix.single i i (1 : ℂ))
      rw [hS, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one,
        smul_eq_mul, smul_eq_mul] at ht
      have htr1 : (Matrix.single i i (1 : ℂ)).trace = 1 := by
        rw [Matrix.trace, Finset.sum_eq_single i]
        · simp
        · intro x _ hxi; simp [hxi.symm]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      rw [htr1] at ht
      linear_combination ht
    have hβ : β = ((Fintype.card d : ℂ) + 1)⁻¹ := by
      apply mul_left_cancel₀ hcard1
      rw [mul_inv_cancel₀ hcard1]
      linear_combination htr - hα_eq_β
    rw [hS, hα_eq_β, hβ]
  · push Not at hex
    have hcard_one : Fintype.card d = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨i, fun x ↦ hex x⟩
    have hone_eq : Matrix.single i i (1 : ℂ) = (1 : Matrix d d ℂ) := by
      ext a b
      rw [hex a, hex b]
      simp
    rw [hone_eq, haarShadowChannel_one, hcard_one]
    ext a b
    rw [hex a, hex b]
    norm_num

/-- **Eq. (16)** (`\label{eq:expectation-M}`): for Haar-random unitary rank-1 POVMs on
`Matrix d d ℂ`, the expected shadow channel is the depolarizing map
`M(X) = (D + 1)⁻¹ • X + (X.trace / (D + 1)) • 1`, where `D = Fintype.card d`. -/
theorem haarShadowChannel_eq (X : Matrix d d ℂ) :
    haarShadowChannel X =
      ((Fintype.card d : ℂ) + 1)⁻¹ • X +
        (X.trace / ((Fintype.card d : ℂ) + 1)) • (1 : Matrix d d ℂ) := by
  have hlin_herm : ∀ H : Matrix d d ℂ, H.IsHermitian →
      haarShadowChannel H =
        ((Fintype.card d : ℂ) + 1)⁻¹ • H +
           (H.trace / ((Fintype.card d : ℂ) + 1)) • (1 : Matrix d d ℂ) := by
    intro H hH
    let U := hH.eigenvectorUnitary
    let D_eig : Matrix d d ℂ := Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)
    have hspec : H = (U : Matrix d d ℂ) * D_eig * (U : Matrix d d ℂ)ᴴ := by
      simpa [U, D_eig, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
        hH.spectral_theorem
    have hD_sum : D_eig = ∑ i : d, (hH.eigenvalues i : ℂ) • Matrix.single i i (1 : ℂ) := by
      ext a b
      simp only [D_eig, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      by_cases hab : a = b
      · subst hab
        rw [Matrix.diagonal_apply_eq, Finset.sum_eq_single a]
        · simp
        · intro x _ hxa; simp [hxa]
        · intro ha; exact (ha (Finset.mem_univ a)).elim
      · rw [Matrix.diagonal_apply_ne _ hab]
        refine (Finset.sum_eq_zero fun x _ ↦ ?_).symm
        by_cases hxa : x = a
        · subst hxa; simp [hab]
        · simp [hxa]
    have hMD : haarShadowChannel D_eig =
        ((Fintype.card d : ℂ) + 1)⁻¹ • D_eig +
          (D_eig.trace / ((Fintype.card d : ℂ) + 1)) • (1 : Matrix d d ℂ) := by
      rw [hD_sum, map_sum, Finset.smul_sum, Matrix.trace_sum]
      simp_rw [map_smul, haarShadowChannel_single_eq, smul_add, Finset.sum_add_distrib,
        smul_smul, mul_comm _ (((Fintype.card d : ℂ) + 1)⁻¹), ← smul_smul, ← Finset.smul_sum]
      congr 1
      have htr_sum : (∑ i : d, ((hH.eigenvalues i : ℂ) • Matrix.single i i (1 : ℂ)).trace) =
          ∑ i : d, (hH.eigenvalues i : ℂ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Matrix.trace_smul, smul_eq_mul]
        have h1 : (Matrix.single i i (1 : ℂ)).trace = 1 := by
          rw [Matrix.trace, Finset.sum_eq_single i]
          · simp
          · intro x _ hxi; simp [hxi.symm]
          · intro hi; exact (hi (Finset.mem_univ i)).elim
        rw [h1, mul_one]
      rw [htr_sum, div_eq_inv_mul, mul_smul, Finset.sum_smul]
    have hUU : (U : Matrix d d ℂ) * 1 * (U : Matrix d d ℂ)ᴴ = 1 := by
      rw [Matrix.mul_one, ← Matrix.star_eq_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff.mp U.2
    have htrH : D_eig.trace = H.trace := by
      rw [hspec, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.star_eq_conjTranspose,
        Unitary.star_mul_self_of_mem U.2, Matrix.one_mul]
    rw [← htrH, hspec, ← unitary_conj_haarShadowChannel U D_eig, hMD]
    rw [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, hUU]
  let H₁ : Matrix d d ℂ := (2 : ℂ)⁻¹ • (X + Xᴴ)
  let H₂ : Matrix d d ℂ := (2 * Complex.I)⁻¹ • (X - Xᴴ)
  have hH₁ : H₁.IsHermitian := by
    dsimp only [H₁]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_conjTranspose, add_comm]
    have hst : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by simp
    rw [hst]
  have hH₂ : H₂.IsHermitian := by
    dsimp only [H₂]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose]
    have hstar : star ((2 * Complex.I)⁻¹ : ℂ) = -(2 * Complex.I)⁻¹ := by
      simp [star_inv₀, star_mul']
    rw [hstar, neg_smul, smul_sub, neg_sub, ← smul_sub]
  have hdecomp : X = H₁ + Complex.I • H₂ := by
    dsimp only [H₁, H₂]
    have hI2 : Complex.I * (2 * Complex.I)⁻¹ = (2 : ℂ)⁻¹ := by
      have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
      apply mul_right_cancel₀ h2I
      rw [mul_assoc, inv_mul_cancel₀ h2I]
      ring
    rw [smul_smul, hI2]
    ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    have h2inv : (2 : ℂ)⁻¹ * 2 = 1 := inv_mul_cancel₀ two_ne_zero
    linear_combination -X a b * h2inv
  have hmap : haarShadowChannel (H₁ + Complex.I • H₂) =
      haarShadowChannel H₁ + Complex.I • haarShadowChannel H₂ :=
    (LinearMap.map_add haarShadowChannel H₁ (Complex.I • H₂)).trans
      (congrArg (haarShadowChannel H₁ + ·) (haarShadowChannel.map_smul Complex.I H₂))
  have hRHS :
      haarShadowChannel H₁ + Complex.I • haarShadowChannel H₂ =
        ((Fintype.card d : ℂ) + 1)⁻¹ • (H₁ + Complex.I • H₂) +
          ((H₁ + Complex.I • H₂).trace / ((Fintype.card d : ℂ) + 1)) • (1 : Matrix d d ℂ) := by
    rw [hlin_herm H₁ hH₁, hlin_herm H₂ hH₂]
    ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.trace_add, Matrix.trace_smul,
      smul_eq_mul]
    ring
  calc
    haarShadowChannel X
      = haarShadowChannel (H₁ + Complex.I • H₂) := congrArg haarShadowChannel hdecomp
    _ = haarShadowChannel H₁ + Complex.I • haarShadowChannel H₂ := hmap
    _ = ((Fintype.card d : ℂ) + 1)⁻¹ • (H₁ + Complex.I • H₂) +
          ((H₁ + Complex.I • H₂).trace / ((Fintype.card d : ℂ) + 1)) • (1 : Matrix d d ℂ) := hRHS
    _ = ((Fintype.card d : ℂ) + 1)⁻¹ • X +
          (X.trace / ((Fintype.card d : ℂ) + 1)) • (1 : Matrix d d ℂ) := by
        rw [← hdecomp]

/-- Explicit inverse superoperator `M⁻¹(X) = (D + 1) • X - X.trace • 1` from **Eq. (17)**
(`\label{eq:M-inverse}`). -/
def haarShadowChannelInverse : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ where
  toFun X := ((Fintype.card d : ℂ) + 1) • X - X.trace • (1 : Matrix d d ℂ)
  map_add' X Y := by
    simp only [smul_add, Matrix.trace_add, add_smul]
    abel
  map_smul' c X := by
    simp only [RingHom.id_apply, smul_sub, Matrix.trace_smul, smul_eq_mul, mul_smul]
    rw [smul_comm]

/-- Pointwise evaluation of `haarShadowChannelInverse` (`Eq. 17`). -/
@[grind =]
theorem haarShadowChannelInverse_apply (X : Matrix d d ℂ) :
    haarShadowChannelInverse X =
      ((Fintype.card d : ℂ) + 1) • X - X.trace • (1 : Matrix d d ℂ) := by rfl

/-- **Eq. (17), Right Inverse**: `M(M⁻¹(X)) = X`. -/
@[simp]
theorem haarShadowChannel_haarShadowChannelInverse (X : Matrix d d ℂ) :
    haarShadowChannel (haarShadowChannelInverse X) = X := by
  have hcard1 : ((Fintype.card d : ℂ) + 1) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero (Fintype.card d)
  rw [haarShadowChannelInverse_apply, map_sub, map_smul, map_smul, haarShadowChannel_one,
    haarShadowChannel_eq, smul_add, smul_smul, mul_inv_cancel₀ hcard1, one_smul, smul_smul,
    mul_div_cancel₀ _ hcard1, add_sub_cancel_right]

/-- **Eq. (17), Left Inverse**: `M⁻¹(M(X)) = X`. -/
@[simp]
theorem haarShadowChannelInverse_haarShadowChannel (X : Matrix d d ℂ) :
    haarShadowChannelInverse (haarShadowChannel X) = X := by
  have hcard1 : ((Fintype.card d : ℂ) + 1) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero (Fintype.card d)
  rw [haarShadowChannelInverse_apply, trace_haarShadowChannel, haarShadowChannel_eq, smul_add,
    smul_smul, mul_inv_cancel₀ hcard1, one_smul, smul_smul, mul_div_cancel₀ _ hcard1,
    add_sub_cancel_right]

/-- `haarShadowChannel` is invertible (`IsUnit`). -/
theorem isUnit_haarShadowChannel :
    IsUnit (haarShadowChannel (d := d)) := by
  rw [Module.End.isUnit_iff]
  exact ⟨Function.LeftInverse.injective haarShadowChannelInverse_haarShadowChannel,
    Function.RightInverse.surjective haarShadowChannel_haarShadowChannelInverse⟩

/-- The Haar-averaged `shadowChannel` is invertible (`IsUnit`). -/
theorem isUnit_shadowChannel_haarProb :
    IsUnit (shadowChannel (TauCeti.haarProb (Matrix.unitaryGroup d ℂ))
      (measurable_haarRankOnePOVM (d := d)) isPOVM_haarRankOnePOVM) := by
  rw [← haarShadowChannel_def]
  exact isUnit_haarShadowChannel

/-- **Eq. (17)**: `(shadowChannelEquiv ... isUnit_shadowChannel_haarProb).symm` equals
`haarShadowChannelInverse`. -/
theorem haarShadowChannelEquiv_symm_eq (X : Matrix d d ℂ) :
    (shadowChannelEquiv (TauCeti.haarProb (Matrix.unitaryGroup d ℂ))
        measurable_haarRankOnePOVM isPOVM_haarRankOnePOVM isUnit_shadowChannel_haarProb).symm X =
      haarShadowChannelInverse X := by
  let E := shadowChannelEquiv (TauCeti.haarProb (Matrix.unitaryGroup d ℂ))
    measurable_haarRankOnePOVM isPOVM_haarRankOnePOVM isUnit_shadowChannel_haarProb
  apply E.injective
  rw [E.apply_symm_apply]
  dsimp only [E]
  rw [shadowChannelEquiv_apply, ← haarShadowChannel_def,
    haarShadowChannel_haarShadowChannelInverse]

end HaarSecondMomentAndChannel

section SingleShotHaarShadowAndSpectrum

variable {d ι : Type*} [Fintype d] [DecidableEq d]

/-- **Eq. (18)** (`\label{eq:shadow-unitary}`): for any unitary `U ∈ U(d)` and single-shot outcome
`k₀ : d` (`p̂_m = Pi.single k₀ 1`), the Haar CS shadow equals
`(D + 1) • (Uᴴ e_{k₀})(Uᴴ e_{k₀})ᴴ - 1`. -/
theorem haarSingleShotShadow_eq {U : Matrix d d ℂ}
    (hU : U ∈ Matrix.unitaryGroup d ℂ) (k₀ : d) :
    csShadow haarShadowChannelInverse (rankOnePOVMOfUnitary U) (Pi.single k₀ 1) =
      ((Fintype.card d : ℂ) + 1) •
          Matrix.vecMulVec (Uᴴ *ᵥ Pi.single k₀ (1 : ℂ)) (star (Uᴴ *ᵥ Pi.single k₀ (1 : ℂ))) -
        (1 : Matrix d d ℂ) := by
  have hproj : Matrix.vecMulVec (Uᴴ *ᵥ Pi.single k₀ (1 : ℂ))
      (star (Uᴴ *ᵥ Pi.single k₀ (1 : ℂ))) = rankOnePOVMOfUnitary U k₀ := by
    rw [← povmAdjoint_oneHot_rankOne U k₀,
      povmAdjoint_realVecToC (isHermitian_rankOnePOVMOfUnitary U)]
    rw [Finset.sum_eq_single k₀]
    · simp
    · intro k _ hk; simp [hk]
    · intro hk₀; exact (hk₀ (Finset.mem_univ k₀)).elim
  rw [csShadow_def, povmAdjoint_oneHot_rankOne, haarShadowChannelInverse_apply]
  congr 1
  rw [hproj, trace_rankOnePOVMOfUnitary hU k₀, one_smul]

/-- Every single-shot Haar CS shadow is Hermitian. -/
theorem isHermitian_haarSingleShotShadow (U : Matrix d d ℂ) (k₀ : d) :
    (csShadow haarShadowChannelInverse (rankOnePOVMOfUnitary U) (Pi.single k₀ 1)).IsHermitian := by
  refine isHermitian_csShadow (fun X hX ↦ ?_) (isHermitian_rankOnePOVMOfUnitary U) _
  rw [haarShadowChannelInverse_apply, Matrix.IsHermitian, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hX.eq]
  have htr : star X.trace = X.trace := by rw [← Matrix.trace_conjTranspose, hX.eq]
  rw [htr]
  simp

/-- **Section 3.2 Trace Identity**: every single-shot Haar CS shadow has trace `1`. -/
theorem trace_haarSingleShotShadow_eq_one {U : Matrix d d ℂ}
    (hU : U ∈ Matrix.unitaryGroup d ℂ) (k₀ : d) :
    (csShadow haarShadowChannelInverse (rankOnePOVMOfUnitary U) (Pi.single k₀ 1)).trace = 1 := by
  have : Nonempty d := ⟨k₀⟩
  have hproj : Matrix.vecMulVec (Uᴴ *ᵥ Pi.single k₀ (1 : ℂ))
      (star (Uᴴ *ᵥ Pi.single k₀ (1 : ℂ))) = rankOnePOVMOfUnitary U k₀ := by
    rw [← povmAdjoint_oneHot_rankOne U k₀,
      povmAdjoint_realVecToC (isHermitian_rankOnePOVMOfUnitary U), Finset.sum_eq_single k₀]
    · simp
    · intro k _ hk; simp [hk]
    · intro hk₀; exact (hk₀ (Finset.mem_univ k₀)).elim
  rw [haarSingleShotShadow_eq hU k₀, hproj, Matrix.trace_sub, Matrix.trace_smul,
    trace_rankOnePOVMOfUnitary hU k₀, Matrix.trace_one, smul_eq_mul, mul_one, add_sub_cancel_left]

/-- **Section 3.2 Spectrum of Haar Single-Shot Shadow** (lines 795–796): the sorted real
eigenvalues `eigenvalues₀` of `wh ρ_m = (D + 1) (U_mᴴ p̂_m)(U_mᴴ p̂_m)ᴴ - I` consist of one
positive eigenvalue `D = Fintype.card d` at index `0` and `D - 1` negative eigenvalues `-1`
at all remaining indices `i ≠ 0`. -/
theorem eigenvalues₀_haarSingleShotShadow {U : Matrix d d ℂ}
    (hU : U ∈ Matrix.unitaryGroup d ℂ) (k₀ : d)
    (i : Fin (Fintype.card d)) :
    (isHermitian_haarSingleShotShadow U k₀).eigenvalues₀ i =
      if i.1 = 0 then (Fintype.card d : ℝ) else -1 := by
  have : Nonempty d := ⟨k₀⟩
  set W := csShadow haarShadowChannelInverse (rankOnePOVMOfUnitary U) (Pi.single k₀ 1)
  have hW_eq : W = (U : Matrix d d ℂ)ᴴ *
      Matrix.diagonal (fun x : d ↦ if x = k₀ then ((Fintype.card d : ℂ)) else -1) * U := by
    have hU_mul : Uᴴ * U = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hU)
    have hrank1 : rankOnePOVMOfUnitary U k₀ =
        Uᴴ * Matrix.diagonal (fun x : d ↦ if x = k₀ then (1 : ℂ) else 0) * U := by
      ext a b
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
        rankOnePOVMOfUnitary_apply]
      rw [Finset.sum_eq_single k₀]
      · rw [Finset.sum_eq_single k₀]
        · simp
        · intro x _ hx; simp [hx]
        · intro hk₀; exact (hk₀ (Finset.mem_univ k₀)).elim
      · intro x _ hx
        have h0 : ∑ y : d, star (U y a) * (if y = x then if y = k₀ then (1 : ℂ) else 0 else 0) =
            0 := Finset.sum_eq_zero fun y _ ↦ by
              by_cases hyx : y = x
              · subst hyx; simp [hx]
              · simp [hyx]
        rw [h0, zero_mul]
      · intro hk₀; exact (hk₀ (Finset.mem_univ k₀)).elim
    have hproj : Matrix.vecMulVec (Uᴴ *ᵥ Pi.single k₀ (1 : ℂ))
        (star (Uᴴ *ᵥ Pi.single k₀ (1 : ℂ))) = rankOnePOVMOfUnitary U k₀ := by
      rw [← povmAdjoint_oneHot_rankOne U k₀,
        povmAdjoint_realVecToC (isHermitian_rankOnePOVMOfUnitary U), Finset.sum_eq_single k₀]
      · simp
      · intro k _ hk; simp [hk]
      · intro hk₀; exact (hk₀ (Finset.mem_univ k₀)).elim
    dsimp only [W]
    rw [haarSingleShotShadow_eq hU k₀, hproj, hrank1]
    calc ((Fintype.card d : ℂ) + 1) •
            (Uᴴ * Matrix.diagonal (fun x : d ↦ if x = k₀ then (1 : ℂ) else 0) * U) - 1
        = Uᴴ * (((Fintype.card d : ℂ) + 1) •
            Matrix.diagonal (fun x : d ↦ if x = k₀ then (1 : ℂ) else 0)) * U - Uᴴ * 1 * U := by
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_mul]
      _ = Uᴴ * (((Fintype.card d : ℂ) + 1) •
            Matrix.diagonal (fun x : d ↦ if x = k₀ then (1 : ℂ) else 0) - 1) * U := by
            simp [sub_mul, mul_sub]
      _ = Uᴴ * Matrix.diagonal (fun x : d ↦ if x = k₀ then (Fintype.card d : ℂ) else -1) * U := by
            congr 2
            ext a b
            by_cases hab : a = b
            · subst hab
              by_cases hak : a = k₀ <;> simp [hak]
            · simp [Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]
  have hchar : W.charpoly =
      ∏ x : d, (Polynomial.X - Polynomial.C (if x = k₀ then (Fintype.card d : ℂ) else -1)) := by
    have hUU : U * Uᴴ = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hU)
    rw [hW_eq, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul,
      Matrix.charpoly_diagonal]
  have hroots : W.charpoly.roots =
      Multiset.map (fun x : d ↦ if x = k₀ then (Fintype.card d : ℂ) else -1) Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun _ _ ↦
      Polynomial.X_sub_C_ne_zero _)]
    simp only [Polynomial.roots_X_sub_C]
    exact Multiset.bind_singleton Finset.univ.val _
  let g : Fin (Fintype.card d) → ℝ := fun j ↦
    if j.1 = 0 then (Fintype.card d : ℝ) else -1
  have hmult : Multiset.map RCLike.re W.charpoly.roots = Multiset.map g Finset.univ.val := by
    rw [hroots, Multiset.map_map]
    have hcomp : (@RCLike.re ℂ _ ∘ fun x : d ↦ if x = k₀ then (Fintype.card d : ℂ) else -1) =
        fun x : d ↦ if x = k₀ then (Fintype.card d : ℝ) else -1 := by
      ext x; by_cases hx : x = k₀ <;> simp [hx]
    rw [hcomp]
    have hsplit1 : (Finset.univ : Finset d).val = k₀ ::ₘ (Finset.univ.erase k₀).val := by
      rw [Finset.erase_val]
      exact (Multiset.cons_erase (Finset.mem_univ k₀)).symm
    have h0_lt : 0 < Fintype.card d := Fintype.card_pos
    let z0 : Fin (Fintype.card d) := ⟨0, h0_lt⟩
    have hsplit2 : (Finset.univ : Finset (Fin (Fintype.card d))).val =
        z0 ::ₘ (Finset.univ.erase z0).val := by
      rw [Finset.erase_val]
      exact (Multiset.cons_erase (Finset.mem_univ z0)).symm
    rw [hsplit1, hsplit2, Multiset.map_cons, Multiset.map_cons]
    simp only [↓reduceIte, g, z0]
    congr 1
    have hmap1 : Multiset.map (fun x : d ↦ if x = k₀ then (Fintype.card d : ℝ) else -1)
        (Finset.univ.erase k₀).val =
        Multiset.replicate (Fintype.card d - 1) (-1 : ℝ) := by
      have hconst : ∀ x ∈ (Finset.univ.erase k₀).val,
          (if x = k₀ then (Fintype.card d : ℝ) else -1) = Function.const d (-1 : ℝ) x :=
        fun x hx ↦ by
          have hne : x ≠ k₀ := (Finset.mem_erase.mp (Finset.mem_def.mpr hx)).1
          simp [hne]
      rw [Multiset.map_congr rfl hconst, Multiset.map_const, Finset.card_val,
        Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ]
    have hmap2 : Multiset.map (fun j : Fin (Fintype.card d) ↦
        if j.1 = 0 then (Fintype.card d : ℝ) else -1) (Finset.univ.erase z0).val =
        Multiset.replicate (Fintype.card d - 1) (-1 : ℝ) := by
      have hconst : ∀ j ∈ (Finset.univ.erase z0).val,
          (if j.1 = 0 then (Fintype.card d : ℝ) else -1) =
            Function.const (Fin (Fintype.card d)) (-1 : ℝ) j := fun j hj ↦ by
        have hjz : j ≠ z0 := (Finset.mem_erase.mp (Finset.mem_def.mpr hj)).1
        have hj0 : j.1 ≠ 0 := fun h ↦ hjz (Fin.ext h)
        simp [hj0]
      rw [Multiset.map_congr rfl hconst, Multiset.map_const, Finset.card_val,
        Finset.card_erase_of_mem (Finset.mem_univ z0), Finset.card_univ, Fintype.card_fin]
    rw [hmap1, hmap2]
  have hanti_g : Antitone g := by
    intro a b hab
    dsimp only [g]
    by_cases ha0 : a.1 = 0
    · by_cases hb0 : b.1 = 0
      · simp [ha0, hb0]
      · simp only [ha0, hb0, ↓reduceIte]
        linarith [(Nat.cast_nonneg (Fintype.card d) : (0 : ℝ) ≤ Fintype.card d)]
    · have hb0 : b.1 ≠ 0 := by omega
      simp [ha0, hb0]
  have hsortR : (Multiset.map RCLike.re W.charpoly.roots).sort (· ≥ ·) = List.ofFn g := by
    rw [hmult, Fin.univ_val_map, Multiset.coe_sort]
    refine List.mergeSort_of_pairwise ?_
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact hanti_g.sortedGE_ofFn
  have hsortL := (isHermitian_haarSingleShotShadow U k₀).sort_roots_charpoly_eq_eigenvalues₀
  have hlist : List.ofFn (isHermitian_haarSingleShotShadow U k₀).eigenvalues₀ = List.ofFn g :=
    hsortL.symm.trans hsortR
  exact congrFun (List.ofFn_inj.mp hlist) i

/-- **Section 4.4 Single-Shot Haar CS MSE Specialization**: specializing Theorem 1 (`L = 1`) to
Haar-random rank-1 unitary POVMs expresses the MSE directly in terms of `haarShadowChannelInverse`
(`Eq. 17`). -/
theorem integral_trace_haar_csEstimator_sub_sq_one_shot [Fintype ι] [Nonempty ι]
    {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix) {Λ : Matrix d d ℂ} (hΛ : Λ.IsHermitian) :
    let P_Haar := TauCeti.haarProb (Matrix.unitaryGroup d ℂ)
    let M_inv := (shadowChannelEquiv P_Haar measurable_haarRankOnePOVM
      isPOVM_haarRankOnePOVM isUnit_shadowChannel_haarProb).symm
    ∫ ω : ι → Matrix.unitaryGroup d ℂ × (d → ℕ),
        ((Λ * csEstimator M_inv.toLinearMap
            (fun m ↦ haarRankOnePOVM (ω m).1) (fun m ↦ empiricalFreq 1 (ω m).2)).trace -
          (Λ * ρ).trace) ^ 2
        ∂(ensembleMeasure P_Haar measurable_haarRankOnePOVM isPOVM_haarRankOnePOVM hρ 1) =
      (Fintype.card ι : ℂ)⁻¹ *
        (∫ U : Matrix.unitaryGroup d ℂ,
          ∑ k : d, (haarRankOnePOVM U k * ρ).trace *
            (haarShadowChannelInverse Λ * haarRankOnePOVM U k).trace ^ 2 ∂P_Haar) -
      (Fintype.card ι : ℂ)⁻¹ * (Λ * ρ).trace ^ 2 := by
  intro P_Haar M_inv
  rw [integral_trace_csEstimator_sub_sq_one_shot_selfAdjoint P_Haar measurable_haarRankOnePOVM
    isPOVM_haarRankOnePOVM hρ isUnit_shadowChannel_haarProb hΛ]
  congr 2
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [haarShadowChannelEquiv_symm_eq Λ]

end SingleShotHaarShadowAndSpectrum

section IntendedDomainAndErrataWitnesses

/-- Ground-truth single-qubit pure state `ρ = |0⟩⟨0| = E_{0,0}` on `Fin 2` (`D = 2`), matching
Section 2.2 (`\vrho = \ve_0 \ve_0^\dagger`). -/
def qubitZeroState : Matrix (Fin 2) (Fin 2) ℂ :=
  rankOnePOVMOfUnitary (1 : Matrix (Fin 2) (Fin 2) ℂ) 0

/-- Definitional unfolding of `qubitZeroState`. -/
theorem qubitZeroState_def :
    qubitZeroState = rankOnePOVMOfUnitary (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 := by rfl

/-- `qubitZeroState` is a genuine `2 × 2` density matrix (`PosSemidef` and `trace = 1`). -/
theorem isDensityMatrix_qubitZeroState : qubitZeroState.IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr
    ⟨posSemidef_rankOnePOVMOfUnitary (1 : Matrix (Fin 2) (Fin 2) ℂ) 0,
      trace_rankOnePOVMOfUnitary (OneMemClass.one_mem (Matrix.unitaryGroup (Fin 2) ℂ)) 0⟩

/-- Concrete intended-domain single-qubit (`Fin 2`, `D = 2`) instantiation of
`rlsConditionNumber_strictAnti` on the computational-basis rank-1 POVM (`λ_min = 0 < 1 = λ_max`). -/
theorem rlsConditionNumber_strictAnti_computationalBasis {μ₁ μ₂ : ℝ}
    (hμ₁ : 0 < μ₁) (hμ : μ₁ < μ₂) :
    let A : Fin 1 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
      fun _ ↦ rankOnePOVMOfUnitary (1 : Matrix (Fin 2) (Fin 2) ℂ)
    rlsConditionNumber A μ₂ < rlsConditionNumber A μ₁ := by
  intro A
  refine rlsConditionNumber_strictAnti A ?_ hμ₁ hμ
  have hv0_ne : matVecEquiv (Fin 2) (Matrix.single 0 1 (1 : ℂ)) ≠ 0 := by
    intro hc
    have h0 := (matVecEquiv (Fin 2)).injective (hc.trans (map_zero _).symm)
    have h01 := congrFun (congrFun h0 0) 1
    simp at h01
  have hv1_ne : matVecEquiv (Fin 2) (Matrix.single 0 0 (1 : ℂ)) ≠ 0 := by
    intro hc
    have h0 := (matVecEquiv (Fin 2)).injective (hc.trans (map_zero _).symm)
    have h00 := congrFun (congrFun h0 0) 0
    simp at h00
  have hker0 : ensembleGramOp A (Matrix.single 0 1 (1 : ℂ)) = 0 := by
    have hHerm : ∀ m k, (A m k).IsHermitian := fun _ k ↦ isHermitian_rankOnePOVMOfUnitary 1 k
    rw [ensembleGramOp_apply hHerm]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [A, Fin.sum_univ_two, rankOnePOVMOfUnitary_apply, Matrix.trace, Matrix.mul_apply,
        Matrix.single_apply]
  have heig1 : ensembleGramOp A (Matrix.single 0 0 (1 : ℂ)) = Matrix.single 0 0 (1 : ℂ) := by
    have hHerm : ∀ m k, (A m k).IsHermitian := fun _ k ↦ isHermitian_rankOnePOVMOfUnitary 1 k
    rw [ensembleGramOp_apply hHerm]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [A, Fin.sum_univ_two, rankOnePOVMOfUnitary_apply, Matrix.trace, Matrix.mul_apply,
        Matrix.single_apply]
  have hEv0 : Module.End.HasEigenvalue (ensembleGramOpVec A) 0 := by
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hv0_ne⟩
    rw [Module.End.mem_eigenspace_iff, zero_smul, ← matVecEquiv_ensembleGramOp, hker0, map_zero]
  have hEv1 : Module.End.HasEigenvalue (ensembleGramOpVec A) 1 := by
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hv1_ne⟩
    rw [Module.End.mem_eigenspace_iff, one_smul, ← matVecEquiv_ensembleGramOp, heig1]
  obtain ⟨j₀, hj₀⟩ := exists_gramEigenvalues_eq A hEv0
  obtain ⟨j₁, hj₁⟩ := exists_gramEigenvalues_eq A hEv1
  have hj₀_re : gramEigenvalues A j₀ = 0 := by exact_mod_cast hj₀
  have hj₁_re : gramEigenvalues A j₁ = 1 := by exact_mod_cast hj₁
  set i_max : Fin (Fintype.card (Fin 2) ^ 2) := ⟨0, sq_pos_of_pos Fintype.card_pos⟩
  set i_min : Fin (Fintype.card (Fin 2) ^ 2) :=
    ⟨Fintype.card (Fin 2) ^ 2 - 1, Nat.sub_lt (sq_pos_of_pos Fintype.card_pos) Nat.one_pos⟩
  have hle_min : gramEigenvalues A i_min ≤ gramEigenvalues A j₀ := by
    refine gramEigenvalues_antitone A (Fin.mk_le_mk.mpr ?_)
    exact Nat.le_sub_one_of_lt j₀.2
  have hle_max : gramEigenvalues A j₁ ≤ gramEigenvalues A i_max :=
    gramEigenvalues_antitone A (Fin.mk_le_mk.mpr (Nat.zero_le _))
  linarith

/-- Concrete intended-domain single-qubit (`Fin 2`, `D = 2`) joint non-vacuity witness for the
Haar rank-1 shadow channel (`Eqs. 16–18`), unbiasedness (`Eq. 15`), and Theorem 1 (`Eq. 19`). -/
theorem qubitIntendedDomain_joint_witness :
    let P_Haar := TauCeti.haarProb (Matrix.unitaryGroup (Fin 2) ℂ)
    let hM := isUnit_shadowChannel_haarProb (d := Fin 2)
    let M_inv := (shadowChannelEquiv P_Haar measurable_haarRankOnePOVM
      isPOVM_haarRankOnePOVM hM).symm
    qubitZeroState.IsDensityMatrix ∧
      haarShadowChannel qubitZeroState =
        (3 : ℂ)⁻¹ • qubitZeroState + (3 : ℂ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      (∫ ω : Fin 4 → Matrix.unitaryGroup (Fin 2) ℂ × (Fin 2 → ℕ),
          csEstimator M_inv.toLinearMap
            (fun m ↦ haarRankOnePOVM (ω m).1) (fun m ↦ empiricalFreq 2 (ω m).2)
          ∂(ensembleMeasure P_Haar measurable_haarRankOnePOVM isPOVM_haarRankOnePOVM
              isDensityMatrix_qubitZeroState 2) =
        qubitZeroState) := by
  refine ⟨isDensityMatrix_qubitZeroState, ?_, ?_⟩
  · rw [haarShadowChannel_eq, isDensityMatrix_qubitZeroState.trace]
    norm_num
  · exact integral_csEstimator_ensemble _ measurable_haarRankOnePOVM isPOVM_haarRankOnePOVM
      isDensityMatrix_qubitZeroState isUnit_shadowChannel_haarProb (by norm_num)

/-- **Erratum 1 Counterexample (`Eq. 12` at `μ = 0`)**: for a single computational-basis rank-1
POVM on `Fin 2` (`D = 2`, `M = 1`, `K = 2`, underdetermined `M K = 2 < D^2 = 4`), `rlsGramOp A 0`
is **not** invertible (`¬ IsUnit (rlsGramOp A 0)`), and `rlsObjective A 0 p` admits infinitely
many distinct global minimizers (disproving invertibility and unique argmin at `μ = 0`). -/
theorem erratum_eq12_mu_zero_noninvertible :
    let A : Fin 1 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
      fun _ ↦ rankOnePOVMOfUnitary (1 : Matrix (Fin 2) (Fin 2) ℂ)
    let p : Fin 1 → Fin 2 → ℝ := fun _ ↦ Pi.single 0 1
    (∀ m, Matrix.IsPOVM (A m)) ∧
      ¬ IsUnit (rlsGramOp A 0) ∧
      ∀ c : ℂ,
        rlsObjective A 0 p (lsEstimator A p + c • Matrix.single 0 1 (1 : ℂ)) =
          rlsObjective A 0 p (lsEstimator A p) := by
  intro A p
  have hPOVM : ∀ m, Matrix.IsPOVM (A m) :=
    fun _ ↦ isPOVM_rankOnePOVMOfUnitary (OneMemClass.one_mem (Matrix.unitaryGroup (Fin 2) ℂ))
  have hker : ensembleOp A (Matrix.single 0 1 (1 : ℂ)) = 0 := by
    ext mk
    rcases mk with ⟨m, k⟩
    fin_cases k <;>
      simp [A, ensembleOp_apply, rankOnePOVMOfUnitary_apply, Matrix.trace, Fin.sum_univ_two,
        Matrix.mul_apply, Matrix.single_apply]
  refine ⟨hPOVM, ?_, fun c ↦ ?_⟩
  · intro hUnit
    have hinj := ((Module.End.isUnit_iff _).mp hUnit).1
    have h0 : rlsGramOp A 0 (Matrix.single 0 1 (1 : ℂ)) = rlsGramOp A 0 0 := by
      simp [rlsGramOp_def, ensembleGramOp_def, hker]
    have hne : Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ) ≠ 0 := by
      intro hc
      have := congrFun (congrFun hc 0) 1
      simp at this
    exact hne (hinj h0)
  · open scoped Matrix.Norms.Frobenius in
    rw [rlsObjective_def, rlsObjective_def, map_add, map_smul, hker, smul_zero, add_zero, zero_mul,
      zero_mul]

/-- **Erratum 2 Counterexample (Section 4.4 Unscaled RLS Duplication)**: on `Fin 2` (`D = 2`)
with `M = 1` computational-basis POVM, `L = 2` shots with outcomes `(0, 0)`, and `μ = 1 > 0`,
the single-shot duplicated RLS estimator with unscaled `μ = 1` strictly differs from the
multishot RLS estimator (`(2/3) E_{0,0} ≠ (1/2) E_{0,0}`). -/
theorem erratum_sec44_rls_duplication_ne :
    let A : Fin 1 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
      fun _ ↦ rankOnePOVMOfUnitary (1 : Matrix (Fin 2) (Fin 2) ℂ)
    let outcome : Fin 1 → Fin 2 → Fin 2 := fun _ _ ↦ 0
    have hμ : (0 : ℝ) < 1 := zero_lt_one
    (∀ m, Matrix.IsPOVM (A m)) ∧
      rlsEstimator (dupPOVM A 2) hμ (dupOneHot outcome) ≠
        rlsEstimator A hμ (fun m ↦ empiricalFreq 2 (shotCounts outcome m)) := by
  intro A outcome hμ
  have hPOVM : ∀ m, Matrix.IsPOVM (A m) :=
    fun _ ↦ isPOVM_rankOnePOVMOfUnitary (OneMemClass.one_mem (Matrix.unitaryGroup (Fin 2) ℂ))
  refine ⟨hPOVM, ?_⟩
  have hHerm : ∀ m k, (A m k).IsHermitian := fun _ k ↦ isHermitian_rankOnePOVMOfUnitary 1 k
  have hE00_gram : ensembleGramOp A (Matrix.single 0 0 (1 : ℂ)) = Matrix.single 0 0 (1 : ℂ) := by
    rw [ensembleGramOp_apply hHerm]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, Fin.sum_univ_two, rankOnePOVMOfUnitary_apply, Matrix.trace, Matrix.mul_apply,
        Matrix.single_apply]
  have hE00_adj : ensembleAdjoint A
      (realEnsembleVecToC (fun m ↦ empiricalFreq 2 (shotCounts outcome m))) =
      Matrix.single 0 0 (1 : ℂ) := by
    rw [ensembleAdjoint_realEnsembleVecToC hHerm]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, outcome, shotCounts_apply, empiricalFreq_apply, Fin.sum_univ_two,
        rankOnePOVMOfUnitary_apply]
  have hrls_multi : rlsEstimator A hμ (fun m ↦ empiricalFreq 2 (shotCounts outcome m)) =
      (2 : ℂ)⁻¹ • Matrix.single 0 0 (1 : ℂ) := by
    apply injective_rlsGramOp A hμ
    rw [rlsEstimator_def, ← rlsGramEquiv_apply A hμ, (rlsGramEquiv A hμ).apply_symm_apply,
      hE00_adj, map_smul, rlsGramOp_def, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply, hE00_gram]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Complex.ofReal_one, one_mul]
    ring
  have hrls_dup : rlsEstimator (dupPOVM A 2) hμ (dupOneHot outcome) =
      ((3 : ℂ)⁻¹ * 2) • Matrix.single 0 0 (1 : ℂ) := by
    have hμ2 : (0 : ℝ) < 1 / (2 : ℝ) := by norm_num
    rw [rlsEstimator_dup_unscaled_eq hHerm (by norm_num : 0 < 2) hμ outcome]
    apply injective_rlsGramOp A hμ2
    rw [rlsEstimator_def, ← rlsGramEquiv_apply A hμ2, (rlsGramEquiv A hμ2).apply_symm_apply,
      hE00_adj, map_smul, rlsGramOp_def, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply, hE00_gram]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    push_cast
    ring
  intro heq
  rw [hrls_dup, hrls_multi] at heq
  have h00 := congrFun (congrFun heq 0) 0
  simp at h00
  norm_num at h00

end IntendedDomainAndErrataWitnesses

end Papers.arxiv_2310_16921
