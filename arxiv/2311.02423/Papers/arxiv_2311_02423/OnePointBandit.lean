module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyriakos Lotidis, Panayotis Mertikopoulos,
   Nicholas Bambos, Jose Blanchet, "Payoff-based learning with matrix multiplicative weights in
   quantum games", arXiv:2311.02423 (v1), https://arxiv.org/abs/2311.02423. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_02423.SpectraplexBasis
public import Papers.arxiv_2311_02423.MirrorStep
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# One-Point Bandit Estimator `(1PE)`, Algorithm 1 (`alg:B-SPSA`), Proposition 4, and Lemma D.1

Formalizes `(1PE)` (`eq:1point`), Algorithm 1 (`alg:B-SPSA`), Proposition 4 (`prop:1point`),
Lemma D.1 (`lem:general-statistics`), an infinite-horizon `Kernel.trajMeasure` realization, and
the trace-projection necessity counterexample (`App-BMMW.tex:127`) for `arXiv:2311.02423v1`.
-/

public section
noncomputable section
namespace Papers.arxiv_2311_02423

open MeasureTheory ProbabilityTheory
open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### Section 1: Deterministic `(1PE)` Estimator, Multilinear Expectation, and Bounds -/

section DeterministicOnePoint
variable {ι : Type*} {d : ι → Type*} {Outcomes : Type*}

private lemma card_basisIndex_pos {m : Type*} [Fintype m] [Nontrivial m] :
    0 < Fintype.card (BasisIndex m) := by
  rw [card_basisIndex]; have h2 : 2 ≤ Fintype.card m := Fintype.one_lt_card
  have : 4 ≤ Fintype.card m ^ 2 := by nlinarith
  omega

private lemma norm_weighted_signedDir_sq_le [Fintype ι] [∀ i, Fintype (d i)]
    [∀ i, DecidableEq (d i)] {D B δ : ℝ} (f : ι → ℝ)
    (hD : ∀ i, (Fintype.card (BasisIndex (d i)) : ℝ) ≤ D) (hf : ∀ i, |f i| ≤ B)
    (s : ∀ i, SignedDirIdx (d i)) :
    ‖(WithLp.toLp 2 fun i ↦ (((Fintype.card (BasisIndex (d i)) : ℝ) / δ) * f i) •
        signedSamplingDir (d i) (s i) : JointMatrix d)‖ ^ 2 ≤
      (Fintype.card ι : ℝ) * D ^ 2 * B ^ 2 / δ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine (Finset.sum_le_sum (g := fun _ ↦ (D ^ 2 * B ^ 2) / δ ^ 2) fun i _ ↦ ?_).trans_eq <| by
    simp [Finset.sum_const, nsmul_eq_mul, mul_div_assoc, mul_assoc]
  rw [norm_smul, norm_signedSamplingDir, mul_one, Real.norm_eq_abs, abs_mul, abs_div,
    abs_of_nonneg (Nat.cast_nonneg _), mul_pow, div_pow, sq_abs, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (hD i) 2)
    (pow_le_pow_left₀ (abs_nonneg _) (hf i) 2) (sq_nonneg _) (sq_nonneg D)) (sq_nonneg δ)

/-- Maximum tangent-space dimension `D = max_{i ∈ ι} (d_i ^ 2 - 1)` across players. -/
def onePointMaxTangentDim [Fintype ι] (d : ι → Type*) [∀ i, Fintype (d i)] : ℕ :=
  Finset.univ.sup fun i ↦ Fintype.card (BasisIndex (d i))
theorem onePointMaxTangentDim_def [Fintype ι] (d : ι → Type*) [∀ i, Fintype (d i)] :
    onePointMaxTangentDim d = Finset.univ.sup fun i ↦ Fintype.card (BasisIndex (d i)) := by rfl
theorem card_basisIndex_le_onePointMaxTangentDim [Fintype ι] (d : ι → Type*)
    [∀ i, Fintype (d i)] (i : ι) :
    (Fintype.card (BasisIndex (d i)) : ℝ) ≤ (onePointMaxTangentDim d : ℝ) := by
  exact_mod_cast Finset.le_sup (f := fun j ↦ Fintype.card (BasisIndex (d j))) (Finset.mem_univ i)

/-- Perturbed query profile `X^(δ) + δ • Z(s)` played by the agents in Algorithm 1. -/
def onePointQuery [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
    (X : JointMatrix d) (δ : ℝ) (s : ∀ i, SignedDirIdx (d i)) : JointMatrix d :=
  jointPivot d X δ + δ • WithLp.toLp 2 fun i ↦ signedSamplingDir (d i) (s i)
theorem onePointQuery_def [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
    (X : JointMatrix d) (δ : ℝ) (s : ∀ i, SignedDirIdx (d i)) : onePointQuery X δ s =
      jointPivot d X δ + δ • WithLp.toLp 2 fun i ↦ signedSamplingDir (d i) (s i) := by rfl
@[simp] theorem onePointQuery_apply [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
    (X : JointMatrix d) (δ : ℝ) (s : ∀ i, SignedDirIdx (d i)) (i : ι) :
    onePointQuery X δ s i = pivotMatrix (d i) (X i) δ + δ • signedSamplingDir (d i) (s i) := by
  simp [onePointQuery_def]
theorem onePointQuery_mem_jointSpectraplex [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
    [∀ i, Nontrivial (d i)] {X : JointMatrix d} (hX : X ∈ jointSpectraplex d) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδr : ∀ i, δ ≤ safetyRadius (d i)) (s : ∀ i, SignedDirIdx (d i)) :
    onePointQuery X δ s ∈ jointSpectraplex d :=
  mem_jointSpectraplex_of_forall fun i ↦ by
    rw [onePointQuery_apply]
    exact mem_spectraplex_iff.mp <| pivotMatrix_add_smul_mem_spectraplex
      (Fintype.one_lt_card (α := d i)) (mem_spectraplex_iff.mpr (mem_jointSpectraplex_iff.mp hX i))
      hδ0 (hδr i) (s i)

private lemma tensorProfile_update_zero [Fintype ι] [DecidableEq ι]
    (Y : ∀ j, Matrix (d j) (d j) ℂ) (k : ι) : tensorProfile (Function.update Y k 0) = 0 := by
  ext a b; simp only [tensorProfile_apply, Matrix.zero_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)
private lemma sum_tensorProfile_update {α : Type*} [Fintype ι] [DecidableEq ι]
    (Y : ∀ j, Matrix (d j) (d j) ℂ) (k : ι) (s : Finset α) (A : α → Matrix (d k) (d k) ℂ) :
    ∑ x ∈ s, tensorProfile (Function.update Y k (A x)) =
      tensorProfile (Function.update Y k (∑ x ∈ s, A x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tensorProfile_update_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, ← tensorProfile_update_add]

section EstimatorAPI
variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
  [Fintype Outcomes]

/-- The one-point bandit gradient estimator `(1PE)` (`\label{eq:1point}`, `Body/BMMW.tex:168`). -/
def onePointEst (G : QuantumGame ι d Outcomes) (δ : ℝ) (s : ∀ i, SignedDirIdx (d i))
    (ω : Outcomes) : JointMatrix d := WithLp.toLp 2 fun i ↦
  (((Fintype.card (BasisIndex (d i)) : ℝ) / δ) * G.payoffObs i ω) • signedSamplingDir (d i) (s i)
theorem onePointEst_def (G : QuantumGame ι d Outcomes) (δ : ℝ) (s : ∀ i, SignedDirIdx (d i))
    (ω : Outcomes) : onePointEst G δ s ω = WithLp.toLp 2 fun i ↦
      (((Fintype.card (BasisIndex (d i)) : ℝ) / δ) * G.payoffObs i ω) •
        signedSamplingDir (d i) (s i) := by rfl
@[simp] theorem onePointEst_apply (G : QuantumGame ι d Outcomes) (δ : ℝ)
    (s : ∀ i, SignedDirIdx (d i)) (ω : Outcomes) (i : ι) : onePointEst G δ s ω i =
      (((Fintype.card (BasisIndex (d i)) : ℝ) / δ) * G.payoffObs i ω) •
        signedSamplingDir (d i) (s i) := by rfl
theorem onePointEst_mem_tangentSpace (G : QuantumGame ι d Outcomes) (δ : ℝ)
    (s : ∀ i, SignedDirIdx (d i)) (ω : Outcomes) (i : ι) :
    onePointEst G δ s ω i ∈ tangentSpace (d i) := by
  have hZ := mem_tangentSpace_iff.mp (signedSamplingDir_mem_tangentSpace (d i) (s i))
  rw [onePointEst_apply, mem_tangentSpace_iff]
  exact ⟨hZ.1.smul (IsSelfAdjoint.all _), by rw [Matrix.trace_smul, hZ.2, smul_zero]⟩
theorem onePointEst_isHermitian (G : QuantumGame ι d Outcomes) (δ : ℝ)
    (s : ∀ i, SignedDirIdx (d i)) (ω : Outcomes) (i : ι) : (onePointEst G δ s ω i).IsHermitian :=
  (mem_tangentSpace_iff.mp (onePointEst_mem_tangentSpace G δ s ω i)).1
theorem norm_onePointEst_sq_le (G : QuantumGame ι d Outcomes) {D B δ : ℝ} {ω : Outcomes}
    (hD : ∀ i, (Fintype.card (BasisIndex (d i)) : ℝ) ≤ D) (hB : ∀ i, |G.payoffObs i ω| ≤ B)
    (s : ∀ i, SignedDirIdx (d i)) :
    ‖onePointEst G δ s ω‖ ^ 2 ≤ (Fintype.card ι : ℝ) * D ^ 2 * B ^ 2 / δ ^ 2 :=
  norm_weighted_signedDir_sq_le (fun i ↦ G.payoffObs i ω) hD hB s

/-- Outcome-averaged `(1PE)` estimator for a fixed query direction profile `s`. -/
def onePointInnerAvg (G : QuantumGame ι d Outcomes) (X : JointMatrix d) (δ : ℝ)
    (s : ∀ i, SignedDirIdx (d i)) : JointMatrix d := WithLp.toLp 2 fun i ↦
  (((Fintype.card (BasisIndex (d i)) : ℝ) / δ) * G.expectedPayoff i (onePointQuery X δ s)) •
    signedSamplingDir (d i) (s i)
theorem onePointInnerAvg_def (G : QuantumGame ι d Outcomes) (X : JointMatrix d) (δ : ℝ)
    (s : ∀ i, SignedDirIdx (d i)) : onePointInnerAvg G X δ s = WithLp.toLp 2 fun i ↦
      (((Fintype.card (BasisIndex (d i)) : ℝ) / δ) * G.expectedPayoff i (onePointQuery X δ s)) •
        signedSamplingDir (d i) (s i) := by rfl
@[simp] theorem onePointInnerAvg_apply (G : QuantumGame ι d Outcomes) (X : JointMatrix d) (δ : ℝ)
    (s : ∀ i, SignedDirIdx (d i)) (i : ι) : onePointInnerAvg G X δ s i =
      (((Fintype.card (BasisIndex (d i)) : ℝ) / δ) * G.expectedPayoff i (onePointQuery X δ s)) •
        signedSamplingDir (d i) (s i) := by rfl
theorem sum_bornProb_smul_onePointEst (G : QuantumGame ι d Outcomes) (X : JointMatrix d)
    (δ : ℝ) (s : ∀ i, SignedDirIdx (d i)) :
    ∑ ω : Outcomes, G.bornProb ω (onePointQuery X δ s) • onePointEst G δ s ω =
      onePointInnerAvg G X δ s := by
  apply PiLp.ext; intro i
  rw [show (∑ ω : Outcomes, G.bornProb ω (onePointQuery X δ s) • onePointEst G δ s ω) i =
      ∑ ω : Outcomes, G.bornProb ω (onePointQuery X δ s) • onePointEst G δ s ω i by
    simp [WithLp.ofLp_sum], onePointInnerAvg_apply, QuantumGame.expectedPayoff_def]
  simp only [onePointEst_apply, smul_smul, ← Finset.sum_smul, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private def splitDir (k : ι) : (∀ j, SignedDirIdx (d j)) ≃
    SignedDirIdx (d k) × (∀ j : {j : ι // j ≠ k}, SignedDirIdx (d j.1)) where
  toFun s := (s k, fun j ↦ s j.1)
  invFun p j := if h : j = k then h ▸ p.1 else p.2 ⟨j, h⟩
  left_inv s := funext fun j ↦ by rcases eq_or_ne j k with rfl | h <;> simp [*]
  right_inv p := by rcases p with ⟨a, b⟩; exact Prod.ext (by simp) (funext fun j ↦ by simp [j.2])

/-- Exact multilinear expectation identity for `(1PE)`: averaging `onePointInnerAvg G X δ s`
uniformly over all signed direction profiles `s` yields `jointProjTraceless (V (X^(δ)))`. -/
theorem avg_onePointInnerAvg_eq_projTraceless_pivot [∀ i, Nontrivial (d i)]
    (G : QuantumGame ι d Outcomes) (X : JointMatrix d) {δ : ℝ} (hδ : δ ≠ 0) :
    (Fintype.card (∀ j, SignedDirIdx (d j)) : ℝ)⁻¹ •
        ∑ s : (∀ j, SignedDirIdx (d j)), onePointInnerAvg G X δ s =
      jointProjTraceless (G.jointPayoffGrad (jointPivot d X δ)) := by
  let Dir := ∀ j, SignedDirIdx (d j); let Xδ := jointPivot d X δ
  let Z (j : ι) := signedSamplingDir (d j)
  apply PiLp.ext; intro i
  let P : ℝ := ∏ j ∈ Finset.univ.erase i, (Fintype.card (SignedDirIdx (d j)) : ℝ)
  let term (S : Finset ι) (s : Dir) := RCLike.re (G.payoffOp i * tensorProfile (fun j ↦
    if j ∈ S then δ • Z j (s j) else Xδ j)).trace • Z i (s i)
  rw [show (((Fintype.card Dir : ℝ)⁻¹ • ∑ s : Dir, onePointInnerAvg G X δ s) i) =
      (Fintype.card Dir : ℝ)⁻¹ • ∑ s : Dir, onePointInnerAvg G X δ s i by simp [WithLp.ofLp_sum],
    jointProjTraceless_apply, QuantumGame.jointPayoffGrad_apply]
  have hzero (S : Finset ι) (hS : S ≠ {i}) : ∑ s : Dir, term S s = 0 := by
    by_cases hother : ∃ k ∈ S, k ≠ i
    · obtain ⟨k, hkS, hki⟩ := hother
      rw [← Equiv.sum_comp (splitDir (d := d) k).symm, Fintype.sum_prod_type_right]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      let base : ∀ j, Matrix (d j) (d j) ℂ := fun j ↦
        if hj : j = k then 0 else if j ∈ S then δ • Z j (r ⟨j, hj⟩) else Xδ j
      have hi_eq (sk : SignedDirIdx (d k)) : (splitDir (d := d) k).symm (sk, r) i =
          r ⟨i, Ne.symm hki⟩ := by simp [splitDir, Ne.symm hki]
      have hten (sk : SignedDirIdx (d k)) : tensorProfile (fun j ↦ if j ∈ S then
            δ • Z j ((splitDir (d := d) k).symm (sk, r) j) else Xδ j) =
          tensorProfile (Function.update base k (δ • Z k sk)) := by
        congr 1; funext j; rcases eq_or_ne j k with rfl | h <;> simp [splitDir, base, *]
      simp_rw [term, hi_eq, hten, ← Finset.sum_smul, ← map_sum, ← Matrix.trace_sum,
        ← Finset.mul_sum, sum_tensorProfile_update, ← Finset.smul_sum, Z,
        sum_signedSamplingDir_eq_zero, smul_zero, tensorProfile_update_zero, mul_zero,
        Matrix.trace_zero, map_zero, zero_smul]
    · push Not at hother
      have hSempty : S = ∅ := by
        ext j; simp only [Finset.notMem_empty, iff_false]; intro hjS
        have hji : j = i := hother j hjS; subst hji
        exact hS (Finset.eq_singleton_iff_unique_mem.mpr ⟨hjS, hother⟩)
      subst hSempty; rw [← Equiv.sum_comp (splitDir (d := d) i).symm, Fintype.sum_prod_type_right]
      exact Finset.sum_eq_zero fun _ _ ↦ by
        simp [term, splitDir, Z, ← Finset.smul_sum, sum_signedSamplingDir_eq_zero]
  have hsingle : ∑ s : Dir, term {i} s = (δ * (2 : ℝ) * P) • projTraceless (G.payoffGrad i Xδ) := by
    have hterm (s : Dir) : term {i} s =
        δ • (RCLike.re (G.payoffGrad i Xδ * Z i (s i)).trace • Z i (s i)) := by
      dsimp only [term]
      rw [show (fun j ↦ if j ∈ ({i} : Finset ι) then δ • Z j (s j) else Xδ j) =
          Function.update (WithLp.ofLp Xδ) i (δ • Z i (s i)) from
          funext fun j ↦ by rcases eq_or_ne j i with rfl | h <;> simp [*],
        ← G.trace_mul_payoffGrad, Matrix.trace_mul_comm, mul_smul_comm,
        Matrix.trace_smul, RCLike.smul_re, smul_smul]
    simp_rw [hterm, ← Finset.smul_sum]
    rw [← Equiv.sum_comp (splitDir (d := d) i).symm, Fintype.sum_prod_type]
    have hconst : (∑ a : SignedDirIdx (d i), ∑ _b : (∀ j : {j : ι // j ≠ i}, SignedDirIdx (d j.1)),
          RCLike.re (G.payoffGrad i Xδ * Z i a).trace • Z i a) =
        (P * (2 : ℝ)) • projTraceless (G.payoffGrad i Xδ) := by
      simp_rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, ← Finset.smul_sum,
        Z, sum_re_trace_smul_signedSamplingDir, smul_smul, Fintype.card_pi]
      rw [Nat.cast_prod, ← Finset.prod_subtype (Finset.univ.erase i) (p := fun j ↦ j ≠ i)
        (fun _ ↦ by simp) (fun j ↦ (Fintype.card (SignedDirIdx (d j)) : ℝ))]
    simpa [splitDir, smul_smul, mul_assoc, mul_comm, mul_left_comm] using congrArg (δ • ·) hconst
  have hexp (s : Dir) : G.expectedPayoff i (onePointQuery X δ s) • Z i (s i) =
      ∑ S ∈ (Finset.univ : Finset ι).powerset, term S s := by
    rw [onePointQuery_def, G.expectedPayoff_add_eq_sum_powerset i Xδ
      (δ • WithLp.toLp 2 fun j ↦ Z j (s j)), Finset.sum_smul]; rfl
  rw [show ∑ s : Dir, onePointInnerAvg G X δ s i = ((Fintype.card (BasisIndex (d i)) : ℝ) / δ) •
      ∑ s : Dir, G.expectedPayoff i (onePointQuery X δ s) • Z i (s i) by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [onePointInnerAvg_apply, smul_smul]]
  simp_rw [hexp]; rw [Finset.sum_comm,
    Finset.sum_eq_single ({i} : Finset ι) (fun S _ hS ↦ hzero S hS) (by simp), hsingle, smul_smul,
    smul_smul]
  have hP_ne : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
    rw [card_signedDirIdx, ← card_basisIndex, Nat.cast_mul, Nat.cast_ofNat]
    exact mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (card_basisIndex_pos (m := d j)).ne')
  have hDi_ne : (Fintype.card (BasisIndex (d i)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_basisIndex_pos (m := d i)).ne'
  rw [show (Fintype.card Dir : ℝ)⁻¹ * ((Fintype.card (BasisIndex (d i)) : ℝ) / δ) *
      (δ * 2 * P) = 1 by
    rw [show (Fintype.card Dir : ℝ) = (2 * (Fintype.card (BasisIndex (d i)) : ℝ)) * P by
      rw [Fintype.card_pi, Nat.cast_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        card_signedDirIdx, ← card_basisIndex, Nat.cast_mul, Nat.cast_ofNat]]
    field_simp [hδ, hDi_ne, hP_ne], one_smul]

/-- General `N`-player deterministic bias bound matching Lemma D.1 (`lem:general-statistics`):
`‖avg onePointInnerAvg - jointProjTraceless (V X)‖ ≤ (1 / 2) * D * L * N^(3/2) * δ`. -/
theorem norm_avg_onePointInnerAvg_sub_projTraceless_le [Nonempty ι] [∀ i, Nontrivial (d i)]
    (G : QuantumGame ι d Outcomes) {X : JointMatrix d} (hX : X ∈ jointSpectraplex d) {D L δ : ℝ}
    (hD : ∀ i, (Fintype.card (BasisIndex (d i)) : ℝ) ≤ D) (hL0 : 0 ≤ L)
    (hL : ∀ i, ∀ Z ∈ jointSpectraplex d, ∀ Z' ∈ jointSpectraplex d,
      ‖G.payoffGrad i Z - G.payoffGrad i Z'‖ ≤ L * ‖Z - Z'‖)
    (hδ0 : 0 < δ) (hδr : ∀ i, δ ≤ safetyRadius (d i)) :
    ‖(Fintype.card (∀ j, SignedDirIdx (d j)) : ℝ)⁻¹ •
        (∑ s : (∀ j, SignedDirIdx (d j)), onePointInnerAvg G X δ s) -
      jointProjTraceless (G.jointPayoffGrad X)‖ ≤
      (1 / 2 : ℝ) * D * L * (Fintype.card ι : ℝ) ^ (3 / 2 : ℝ) * δ := by
  let Xδ := jointPivot d X δ; let N : ℝ := Fintype.card ι
  have hDnn : 0 ≤ D := le_trans (Nat.cast_nonneg _) (hD (Classical.arbitrary ι))
  rw [avg_onePointInnerAvg_eq_projTraceless_pivot G X hδ0.ne']
  have hpiv : Xδ ∈ jointSpectraplex d := mem_jointSpectraplex_of_forall fun i ↦ by
    rw [jointPivot_apply]
    exact mem_spectraplex_iff.mp <| pivotMatrix_mem_spectraplex (Fintype.one_lt_card (α := d i))
      (mem_spectraplex_iff.mpr (mem_jointSpectraplex_iff.mp hX i)) hδ0.le (hδr i)
  have hpiv_dist : ‖Xδ - X‖ ≤ (1 / 2 : ℝ) * D * Real.sqrt N * δ := by
    have hc (i : ι) : ‖Xδ i - X i‖ ≤ (1 / 2 : ℝ) * D * δ := by
      have h2 : 2 ≤ Fintype.card (d i) := Fintype.one_lt_card
      have hD0 : (Fintype.card (d i) : ℝ) - 1 ≤ (1 / 2 : ℝ) * D := by
        have h2r : (2 : ℝ) ≤ Fintype.card (d i) := by exact_mod_cast h2
        have hDi := hD i
        rw [card_basisIndex, Nat.cast_sub (by nlinarith)] at hDi; push_cast at hDi; nlinarith
      rw [show Xδ i - X i = (δ / safetyRadius (d i)) • (refMatrix (d i) - X i) by
          rw [jointPivot_apply, pivotMatrix_def]; abel,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hδ0.le (pos_safetyRadius h2).le),
        div_eq_mul_inv, mul_assoc]
      exact (mul_le_mul_of_nonneg_left (inv_safetyRadius_mul_norm_refMatrix_sub_le h2
        (mem_spectraplex_iff.mpr (mem_jointSpectraplex_iff.mp hX i))) hδ0.le).trans <|
        (mul_le_mul_of_nonneg_left hD0 hδ0.le).trans_eq (by ring)
    rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
    exact (Real.sqrt_le_sqrt <| Finset.sum_le_sum (g := fun _ ↦ ((1 / 2 : ℝ) * D * δ) ^ 2)
      fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hc i) 2).trans_eq <| by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [Real.sqrt_mul (Nat.cast_nonneg _),
        Real.sqrt_sq (mul_nonneg (mul_nonneg (by norm_num) hDnn) hδ0.le)]; ring
  have hcoord (i : ι) : ‖projTraceless (G.payoffGrad i Xδ) - projTraceless (G.payoffGrad i X)‖ ≤
      (1 / 2 : ℝ) * D * L * Real.sqrt N * δ := by
    rw [show projTraceless (G.payoffGrad i Xδ) - projTraceless (G.payoffGrad i X) =
        projTraceless (G.payoffGrad i Xδ - G.payoffGrad i X) by
      rw [sub_eq_add_neg (G.payoffGrad i _), projTraceless_add, ← neg_one_smul ℝ (G.payoffGrad i X),
        projTraceless_smul, neg_one_smul, ← sub_eq_add_neg]]
    exact (norm_projTraceless_le _).trans <| (hL i _ hpiv _ hX).trans <|
      (mul_le_mul_of_nonneg_left hpiv_dist hL0).trans_eq (by ring)
  have hlin : ‖jointProjTraceless (G.jointPayoffGrad Xδ) -
      jointProjTraceless (G.jointPayoffGrad X)‖ ≤ (1 / 2 : ℝ) * D * L * N * δ := by
    rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
    refine (Real.sqrt_le_sqrt <| Finset.sum_le_sum
      (f := fun i ↦ ‖(jointProjTraceless (G.jointPayoffGrad Xδ) -
        jointProjTraceless (G.jointPayoffGrad X)) i‖ ^ 2)
      (g := fun _ ↦ ((1 / 2 : ℝ) * D * L * Real.sqrt N * δ) ^ 2) fun i _ ↦ by
      rw [PiLp.sub_apply, jointProjTraceless_apply, jointProjTraceless_apply,
        QuantumGame.jointPayoffGrad_apply, QuantumGame.jointPayoffGrad_apply]
      exact pow_le_pow_left₀ (norm_nonneg _) (hcoord i) 2).trans_eq <| by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hsqN : Real.sqrt N ^ 2 = N := Real.sq_sqrt (Nat.cast_nonneg _)
      rw [show N * ((1 / 2 : ℝ) * D * L * Real.sqrt N * δ) ^ 2 =
          ((1 / 2 : ℝ) * D * L * N * δ) ^ 2 by simp only [mul_pow, hsqN]; ring]
      exact Real.sqrt_sq <| mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hDnn)
        hL0) (Nat.cast_nonneg _)) hδ0.le
  have hpow : N ≤ N ^ (3 / 2 : ℝ) := by
    have h1N : (1 : ℝ) ≤ N := by
      have hpos : 1 ≤ Fintype.card ι := Fintype.card_pos
      dsimp [N]; exact_mod_cast hpos
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h1N
      (by norm_num : (1 : ℝ) ≤ 3 / 2)
  exact hlin.trans <| mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpow (mul_nonneg (mul_nonneg (by norm_num) hDnn) hL0)) hδ0.le

end EstimatorAPI
end DeterministicOnePoint

/-! ### Section 2: Algorithm 1 (`alg:B-SPSA`), `OnePointProcess`, Prop 4, and Lemma D.1 -/

section StochasticOnePoint

private lemma mmwPrimalSeq_eq_jointMmwMap {ι : Type*} {d : ι → Type*} [∀ i, Fintype (d i)]
    [∀ i, DecidableEq (d i)] (Y₀ : JointMatrix d) (γ : ℕ → ℝ) (Vhat : ℕ → JointMatrix d)
    (t : ℕ) : mmwPrimalSeq Y₀ γ Vhat t = jointMmwMap (mmwDualSeq Y₀ γ Vhat t) := by ext i a b; simp

private lemma stronglyMeasurable_comp_of_measurable_top {Ω α E : Type*} {m : MeasurableSpace Ω}
    [Finite α] [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    {X : Ω → α} (hX : Measurable[m, ⊤] X) (g : α → E) :
    StronglyMeasurable[m] (fun ω ↦ g (X ω)) := by
  classical
  let _ := Fintype.ofFinite α
  rw [show (fun ω ↦ g (X ω)) = fun ω ↦ ∑ a : α, Set.indicator (X ⁻¹' {a}) (fun _ ↦ g a) ω by
    funext ω; rw [Finset.sum_eq_single (X ω) (fun _ _ ha ↦ by simp [Set.indicator, Ne.symm ha])
      (by simp)]; simp]
  exact Finset.stronglyMeasurable_fun_sum Finset.univ fun a _ ↦
    (stronglyMeasurable_const (b := g a)).indicator (hX (by trivial : MeasurableSet[⊤] {a}))

private lemma stronglyMeasurable_jointMmwMap_comp {Ω ι : Type*} [Finite ι] {d : ι → Type*}
    [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] {m : MeasurableSpace Ω}
    {Y : Ω → JointMatrix d} (hY_sm : StronglyMeasurable[m] Y) :
    StronglyMeasurable[m] (fun ω ↦ jointMmwMap (Y ω)) := by
  classical
  let _ := Fintype.ofFinite ι
  have : ContinuousAdd (JointMatrix d) :=
    SeminormedAddCommGroup.toIsTopologicalAddGroup.toContinuousAdd
  have hcoord (i : ι) : StronglyMeasurable[m] (fun ω ↦ mmwMap (Y ω i)) := by
    have hexp : StronglyMeasurable[m] (fun ω ↦ NormedSpace.exp (Y ω i)) :=
      (NormedSpace.exp_continuous (𝔸 := Matrix (d i) (d i) ℂ)).comp_stronglyMeasurable <|
        (PiLp.continuous_apply 2 (fun j ↦ Matrix (d j) (d j) ℂ) i).comp_stronglyMeasurable hY_sm
    have htr : StronglyMeasurable[m] (fun ω ↦ RCLike.re (NormedSpace.exp (Y ω i)).trace) :=
      Complex.continuous_re.comp_stronglyMeasurable <| Finset.stronglyMeasurable_fun_sum
        Finset.univ fun a _ ↦ (((continuous_apply a).comp (continuous_apply a) :
          Continuous (fun M : Matrix (d i) (d i) ℂ ↦ M a a))).comp_stronglyMeasurable hexp
    rw [show (fun ω ↦ mmwMap (Y ω i)) =
        fun ω ↦ (RCLike.re (NormedSpace.exp (Y ω i)).trace)⁻¹ • NormedSpace.exp (Y ω i) by
      funext ω; simp [mmwMap_def, Matrix.gibbsDensity_def]]
    exact (measurable_inv.comp htr.measurable).stronglyMeasurable.smul hexp
  rw [show (fun ω ↦ jointMmwMap (Y ω)) =
      fun ω ↦ ∑ i : ι, WithLp.toLp 2 (Pi.single i (mmwMap (Y ω i))) by
    funext ω; apply PiLp.ext; intro i
    rw [jointMmwMap_apply, show (∑ j : ι, WithLp.toLp 2 (Pi.single j (mmwMap (Y ω j)))) i =
        ∑ j : ι, (Pi.single j (mmwMap (Y ω j)) : ∀ k, Matrix (d k) (d k) ℂ) i by
      simp [WithLp.ofLp_sum], Finset.sum_eq_single i
      (fun _ _ hji ↦ by simp [Pi.single_eq_of_ne (Ne.symm hji)]) (by simp), Pi.single_eq_same]]
  refine Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
  have hcont : Continuous (fun A : Matrix (d i) (d i) ℂ ↦
      WithLp.toLp 2 (Pi.single (M := fun j ↦ Matrix (d j) (d j) ℂ) i A)) := by
    refine (PiLp.continuous_toLp 2 (fun j ↦ Matrix (d j) (d j) ℂ)).comp (continuous_pi fun j ↦ ?_)
    rcases eq_or_ne j i with rfl | hji
    · simp only [Pi.single_eq_same]; exact continuous_id
    · simpa [Pi.single_eq_of_ne hji] using continuous_const
  exact hcont.comp_stronglyMeasurable (hcoord i)

/-- Filtered probability space carrying Algorithm 1 (`alg:B-SPSA`, `Body/BMMW.tex:174-202`). -/
structure OnePointProcess {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → Type*}
    [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] [∀ i, Nontrivial (d i)]
    {Outcomes : Type*} [Fintype Outcomes]
    (G : QuantumGame ι d Outcomes) (Ω : Type*) [mΩ : MeasurableSpace Ω] where
  /-- Background probability measure on `Ω`. -/
  μ : Measure Ω
  /-- `μ` is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure μ
  /-- Natural filtration `(ℱ_t)_{t ≥ 0}` of the learning process. -/
  ℱ : Filtration ℕ mΩ
  /-- Initial dual profile `Y₀`. -/
  Y₀ : Ω → JointMatrix d
  /-- `Y₀` is `ℱ 0`-strongly measurable. -/
  Y₀_measurable : StronglyMeasurable[ℱ 0] Y₀
  /-- Every coordinate of `Y₀ ω` is Hermitian. -/
  Y₀_hermitian : ∀ ω i, (Y₀ ω i).IsHermitian
  /-- Step-size schedule `γ_t`. -/
  γ : ℕ → ℝ
  /-- Sampling-radius schedule `δ_t`. -/
  δ : ℕ → ℝ
  /-- Strict positivity `0 < δ_t`. -/
  δ_pos : ∀ t, 0 < δ t
  /-- Feasibility bound `δ_t ≤ safetyRadius (d i)` for every player `i`. -/
  δ_le_safetyRadius : ∀ t i, δ t ≤ safetyRadius (d i)
  /-- Random signed sampling direction profile `s_t` drawn at step `t`. -/
  dirIdx : ℕ → Ω → (∀ i, SignedDirIdx (d i))
  /-- Random `POVM` outcome `ω_t` observed at step `t`. -/
  outcome : ℕ → Ω → Outcomes
  /-- `dirIdx t` is `ℱ (t + 1)`-measurable. -/
  dirIdx_measurable : ∀ t, Measurable[ℱ (t + 1), ⊤] (dirIdx t)
  /-- `outcome t` is `ℱ (t + 1)`-measurable. -/
  outcome_measurable : ∀ t, Measurable[ℱ (t + 1), ⊤] (outcome t)
  /-- Conditional law of `dirIdx t` given `ℱ t`: uniform over `∀ i, SignedDirIdx (d i)`. -/
  dirIdx_condExp : ∀ (t : ℕ) (f : (∀ i, SignedDirIdx (d i)) → ℝ),
    μ[fun ω ↦ f (dirIdx t ω) | ℱ t] =ᵐ[μ]
      fun _ ↦ (Fintype.card (∀ i, SignedDirIdx (d i)) : ℝ)⁻¹ * ∑ s, f s
  /-- Conditional law of `outcome t` given `ℱ t ⊔ σ(dirIdx t)`: Born-rule distribution. -/
  outcome_condExp : ∀ (t : ℕ) (f : Outcomes → ℝ),
    μ[fun ω ↦ f (outcome t ω) | ℱ t ⊔ MeasurableSpace.comap (dirIdx t) ⊤] =ᵐ[μ]
      fun ω ↦ ∑ ω₀ : Outcomes, G.bornProb ω₀ (onePointQuery
        (mmwPrimalSeq (Y₀ ω) γ (fun k ↦ onePointEst G (δ k) (dirIdx k ω) (outcome k ω)) t)
        (δ t) (dirIdx t ω)) * f ω₀

private lemma condExp_discrete_kernel {ι : Type*} [Fintype ι] {d : ι → Type*}
    [∀ i, Fintype (d i)] {Ω α : Type*} [Fintype α] [DecidableEq α]
    (m : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → α} (hX : Measurable[mΩ, ⊤] X)
    {w : Ω → α → ℝ}
    (hlaw : ∀ a : α, μ[fun ω ↦ if X ω = a then (1 : ℝ) else 0 | m] =ᵐ[μ] fun ω ↦ w ω a)
    {g : Ω → α → JointMatrix d} (hg_sm : ∀ a, StronglyMeasurable[m] (fun ω ↦ g ω a))
    (hg_bdd : ∀ a, ∃ C, ∀ ω, ‖g ω a‖ ≤ C) :
    μ[fun ω ↦ g ω (X ω) | m] =ᵐ[μ] fun ω ↦ ∑ a : α, w ω a • g ω a := by
  let _ : ContinuousENorm (JointMatrix d) :=
    SeminormedAddGroup.toESeminormedAddMonoid.toContinuousENorm
  have : ContinuousAdd (JointMatrix d) :=
    SeminormedAddCommGroup.toIsTopologicalAddGroup.toContinuousAdd
  have : ContinuousSMul ℝ (JointMatrix d) := IsBoundedSMul.continuousSMul
  let ind (a : α) (ω : Ω) : ℝ := if X ω = a then 1 else 0
  have hsm_ind (a : α) : StronglyMeasurable (ind a) :=
    stronglyMeasurable_comp_of_measurable_top hX (fun x ↦ if x = a then (1 : ℝ) else 0)
  have hint_ind (a : α) : Integrable (ind a) μ :=
    Integrable.of_bound (hsm_ind a).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun _ ↦ by dsimp [ind]; split_ifs <;> simp)
  have hint_term (a : α) : Integrable (ind a • fun ω ↦ g ω a) μ := by
    obtain ⟨C, hC⟩ := hg_bdd a
    refine Integrable.of_bound ((hsm_ind a).smul ((hg_sm a).mono hm)).aestronglyMeasurable
      (max C 0) (Filter.Eventually.of_forall fun ω ↦ ?_)
    change ‖ind a ω • g ω a‖ ≤ max C 0; rw [norm_smul, Real.norm_eq_abs]; dsimp [ind]; split_ifs
    · simpa only [abs_one, one_mul] using (hC ω).trans (le_max_left C 0)
    · simpa only [abs_zero, zero_mul] using le_max_right C 0
  have h2 (a : α) : μ[ind a • fun ω ↦ g ω a | m] =ᵐ[μ] fun ω ↦ w ω a • g ω a := by
    filter_upwards [condExp_smul_of_aestronglyMeasurable_right (m := m) (hint_ind a) (hint_term a)
      ((hg_sm a).aestronglyMeasurable), hlaw a] with ω hω1 hω2
    change μ[ind a • fun ω ↦ g ω a | m] ω = w ω a • g ω a; rw [hω1]
    change μ[ind a | m] ω • g ω a = w ω a • g ω a; rw [hω2]
  rw [show (fun ω ↦ g ω (X ω)) = ∑ a : α, ind a • fun ω ↦ g ω a by
    funext ω; simp [ind, Finset.sum_apply]]
  filter_upwards [condExp_finsetSum (fun a _ ↦ hint_term a) m, ae_all_iff.mpr h2] with ω hω1 hω2
  rw [hω1, Finset.sum_apply]; exact Finset.sum_congr rfl fun a _ ↦ hω2 a

namespace OnePointProcess
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → Type*} [∀ i, Fintype (d i)]
  [∀ i, DecidableEq (d i)] [∀ i, Nontrivial (d i)] {Outcomes : Type*} [Fintype Outcomes]
  {G : QuantumGame ι d Outcomes} {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : OnePointProcess G Ω)

/-- The `(1PE)` gradient estimator sequence `V̂_t` along `P`. -/
def est (t : ℕ) (ω : Ω) : JointMatrix d := onePointEst G (P.δ t) (P.dirIdx t ω) (P.outcome t ω)
theorem est_def (t : ℕ) (ω : Ω) :
    P.est t ω = onePointEst G (P.δ t) (P.dirIdx t ω) (P.outcome t ω) := by rfl
/-- The dual `(3MW)` iterate sequence `Y_t` driven by `P.est`. -/
def dualSeq (ω : Ω) (t : ℕ) : JointMatrix d := mmwDualSeq (P.Y₀ ω) P.γ (fun s ↦ P.est s ω) t
theorem dualSeq_def (ω : Ω) (t : ℕ) :
    P.dualSeq ω t = mmwDualSeq (P.Y₀ ω) P.γ (fun s ↦ P.est s ω) t := by rfl
/-- The primal `(3MW)` iterate sequence `X_t = jointMmwMap Y_t` driven by `P.est`. -/
def primalSeq (ω : Ω) (t : ℕ) : JointMatrix d := mmwPrimalSeq (P.Y₀ ω) P.γ (fun s ↦ P.est s ω) t
theorem primalSeq_def (ω : Ω) (t : ℕ) :
    P.primalSeq ω t = mmwPrimalSeq (P.Y₀ ω) P.γ (fun s ↦ P.est s ω) t := by rfl
theorem est_mem_tangentSpace (t : ℕ) (ω : Ω) (i : ι) : P.est t ω i ∈ tangentSpace (d i) :=
  onePointEst_mem_tangentSpace G (P.δ t) (P.dirIdx t ω) (P.outcome t ω) i
theorem est_isHermitian (t : ℕ) (ω : Ω) (i : ι) : (P.est t ω i).IsHermitian :=
  onePointEst_isHermitian G (P.δ t) (P.dirIdx t ω) (P.outcome t ω) i
theorem dualSeq_isHermitian (ω : Ω) (t : ℕ) (i : ι) : (P.dualSeq ω t i).IsHermitian := by
  induction t with
  | zero => rw [dualSeq_def, mmwDualSeq_zero]; exact P.Y₀_hermitian ω i
  | succ t ih =>
    rw [dualSeq_def, mmwDualSeq_succ, PiLp.add_apply, PiLp.smul_apply]
    exact ih.add ((P.est_isHermitian t ω i).smul (IsSelfAdjoint.all (P.γ t)))
theorem primalSeq_mem_jointSpectraplex (ω : Ω) (t : ℕ) : P.primalSeq ω t ∈ jointSpectraplex d := by
  rw [primalSeq_def, mmwPrimalSeq_eq_jointMmwMap]
  exact jointMmwMap_mem_jointSpectraplex (P.dualSeq_isHermitian ω t)
theorem est_stronglyMeasurable_succ (t : ℕ) : StronglyMeasurable[P.ℱ (t + 1)] (P.est t) := by
  have : ContinuousAdd (JointMatrix d) :=
    SeminormedAddCommGroup.toIsTopologicalAddGroup.toContinuousAdd
  refine stronglyMeasurable_comp_of_measurable_top (X := fun ω ↦ (P.dirIdx t ω, P.outcome t ω))
    (fun s _ ↦ ?_) (fun p ↦ onePointEst G (P.δ t) p.1 p.2)
  rw [show s = ⋃ p ∈ s, {(p.1, p.2)} by ext ⟨a, b⟩; simp, Set.preimage_iUnion₂]
  refine MeasurableSet.biUnion (Set.to_countable s) fun p _ ↦ ?_
  rw [show (fun ω ↦ (P.dirIdx t ω, P.outcome t ω)) ⁻¹' {(p.1, p.2)} =
    (P.dirIdx t ⁻¹' {p.1}) ∩ (P.outcome t ⁻¹' {p.2}) by ext ω; simp [Prod.ext_iff]]
  exact (P.dirIdx_measurable t (by trivial : MeasurableSet[⊤] {p.1})).inter
    (P.outcome_measurable t (by trivial : MeasurableSet[⊤] {p.2}))
theorem dualSeq_stronglyMeasurable (t : ℕ) : StronglyMeasurable[P.ℱ t] (fun ω ↦ P.dualSeq ω t) := by
  have : ContinuousAdd (JointMatrix d) :=
    SeminormedAddCommGroup.toIsTopologicalAddGroup.toContinuousAdd
  have : ContinuousSMul ℝ (JointMatrix d) := IsBoundedSMul.continuousSMul
  induction t with
  | zero => simpa [dualSeq_def] using P.Y₀_measurable
  | succ t ih =>
    convert (ih.mono (P.ℱ.mono (Nat.le_succ t))).add
      ((P.est_stronglyMeasurable_succ t).const_smul (P.γ t)) using 1
    funext ω; simp [dualSeq_def, mmwDualSeq_succ]
theorem primalSeq_stronglyMeasurable (t : ℕ) :
    StronglyMeasurable[P.ℱ t] (fun ω ↦ P.primalSeq ω t) := by
  rw [show (fun ω ↦ P.primalSeq ω t) = fun ω ↦ jointMmwMap (P.dualSeq ω t) by
    funext ω; rw [primalSeq_def, dualSeq_def, mmwPrimalSeq_eq_jointMmwMap]]
  exact stronglyMeasurable_jointMmwMap_comp (P.dualSeq_stronglyMeasurable t)

/-- Exact conditional expectation of `(1PE)` given `ℱ_t`:
`E[V̂_t | ℱ_t] = jointProjTraceless (V (X_t^(δ_t)))` a.e. -/
theorem condExp_est_ae_eq (t : ℕ) :
    P.μ[P.est t | P.ℱ t] =ᵐ[P.μ]
      fun ω ↦ jointProjTraceless (G.jointPayoffGrad (jointPivot d (P.primalSeq ω t) (P.δ t))) := by
  let _ : Nonempty Outcomes := by
    by_contra h; rw [not_nonempty_iff] at h
    have h01 : (0 : Matrix (∀ i, d i) (∀ i, d i) ℂ) = 1 :=
      (Finset.sum_eq_zero fun ω _ ↦ isEmptyElim ω).symm.trans G.povm_sum_eq_one
    let a : ∀ i, d i := fun i ↦ Classical.arbitrary (d i)
    have hval := congrArg (fun M : Matrix (∀ i, d i) (∀ i, d i) ℂ ↦ M a a) h01
    simp at hval
  let _ : DecidableEq Outcomes := Classical.decEq Outcomes
  let _ : DecidableEq (∀ i, SignedDirIdx (d i)) := Classical.decEq _
  let _ := P.isProbabilityMeasure
  have : ContinuousAdd (JointMatrix d) :=
    SeminormedAddCommGroup.toIsTopologicalAddGroup.toContinuousAdd
  let 𝒢 := P.ℱ t ⊔ MeasurableSpace.comap (P.dirIdx t) ⊤
  let _ : MeasurableSpace Ω := mΩ
  have h𝒢m : 𝒢 ≤ mΩ :=
    sup_le (P.ℱ.le t) (le_trans (P.dirIdx_measurable t).comap_le (P.ℱ.le (t + 1)))
  have hdir_𝒢 : Measurable[𝒢, ⊤] (P.dirIdx t) :=
    (Measurable.of_comap_le le_rfl).mono le_sup_right le_rfl
  obtain ⟨B, _, _, _, _, _, hB_obs, hB_pay, _, _⟩ := G.exists_payoff_bounds
  let C := Real.sqrt
    ((Fintype.card ι : ℝ) * (onePointMaxTangentDim d : ℝ) ^ 2 * B ^ 2 / (P.δ t) ^ 2)
  have hinner : P.μ[P.est t | 𝒢] =ᵐ[P.μ]
      fun ω ↦ onePointInnerAvg G (P.primalSeq ω t) (P.δ t) (P.dirIdx t ω) := by
    rw [show P.est t = fun ω ↦ onePointEst G (P.δ t) (P.dirIdx t ω) (P.outcome t ω) from rfl]
    filter_upwards [condExp_discrete_kernel 𝒢 h𝒢m (μ := P.μ)
      ((P.outcome_measurable t).mono (P.ℱ.le (t + 1)) le_rfl)
      (w := fun ω ω₀ ↦ G.bornProb ω₀ (onePointQuery (P.primalSeq ω t) (P.δ t) (P.dirIdx t ω)))
      (fun ω₀ ↦ by
        filter_upwards [P.outcome_condExp t (fun o ↦ if o = ω₀ then (1 : ℝ) else 0)] with ω hω
        simpa [primalSeq_def, est_def] using hω)
      (g := fun ω ω₀ ↦ onePointEst G (P.δ t) (P.dirIdx t ω) ω₀)
      (fun ω₀ ↦ stronglyMeasurable_comp_of_measurable_top hdir_𝒢 (onePointEst G (P.δ t) · ω₀))
      (fun ω₀ ↦ ⟨C, fun ω ↦ by
        rw [← Real.sqrt_sq (norm_nonneg _)]
        exact Real.sqrt_le_sqrt <| norm_onePointEst_sq_le G
          (card_basisIndex_le_onePointMaxTangentDim d) (fun i ↦ hB_obs i ω₀) (P.dirIdx t ω)⟩)]
      with ω hω; simpa [sum_bornProb_smul_onePointEst] using hω
  have houter_sm (s : ∀ i, SignedDirIdx (d i)) :
      StronglyMeasurable[P.ℱ t] (fun ω ↦ onePointInnerAvg G (P.primalSeq ω t) (P.δ t) s) := by
    have hq : Continuous (fun X : JointMatrix d ↦ onePointQuery X (P.δ t) s) := by
      rw [show (fun X : JointMatrix d ↦ onePointQuery X (P.δ t) s) =
          fun X ↦ WithLp.toLp 2 fun j ↦ X j + (P.δ t / safetyRadius (d j)) •
            (refMatrix (d j) - X j) + P.δ t • signedSamplingDir (d j) (s j) by
        funext X; ext j a b; simp [onePointQuery_apply, pivotMatrix_def]]
      refine (PiLp.continuous_toLp 2 (fun i ↦ Matrix (d i) (d i) ℂ)).comp (continuous_pi fun j ↦ ?_)
      have hj := PiLp.continuous_apply 2 (fun i ↦ Matrix (d i) (d i) ℂ) j
      exact (hj.add ((continuous_const.sub hj).const_smul (P.δ t / safetyRadius (d j)))).add
        continuous_const
    have hcont : Continuous (fun X : JointMatrix d ↦ onePointInnerAvg G X (P.δ t) s) :=
      (PiLp.continuous_toLp 2 (fun i ↦ Matrix (d i) (d i) ℂ)).comp <| continuous_pi fun i ↦
        (continuous_const.mul ((G.continuous_expectedPayoff i).comp hq)).smul continuous_const
    exact hcont.comp_stronglyMeasurable (P.primalSeq_stronglyMeasurable t)
  have houter := condExp_discrete_kernel (P.ℱ t) (P.ℱ.le t) (μ := P.μ)
    ((P.dirIdx_measurable t).mono (P.ℱ.le (t + 1)) le_rfl)
    (w := fun _ _ ↦ (Fintype.card (∀ i, SignedDirIdx (d i)) : ℝ)⁻¹)
    (fun s ↦ by
      filter_upwards [P.dirIdx_condExp t (fun s' ↦ if s' = s then (1 : ℝ) else 0)] with ω hω
      simpa using hω)
    (g := fun ω s ↦ onePointInnerAvg G (P.primalSeq ω t) (P.δ t) s) houter_sm fun s ↦ ⟨C, fun ω ↦ by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt <| norm_weighted_signedDir_sq_le
        (fun i ↦ G.expectedPayoff i (onePointQuery (P.primalSeq ω t) (P.δ t) s))
        (card_basisIndex_le_onePointMaxTangentDim d)
        (fun i ↦ hB_pay i _ (onePointQuery_mem_jointSpectraplex
          (P.primalSeq_mem_jointSpectraplex ω t) (P.δ_pos t).le (P.δ_le_safetyRadius t) s)) s⟩
  filter_upwards [condExp_condExp_of_le (le_sup_left : P.ℱ t ≤ 𝒢) h𝒢m (f := P.est t) (μ := P.μ),
    condExp_congr_ae (m := P.ℱ t) hinner, houter] with ω ht hc ha
  rw [← ht, hc, ha, ← Finset.smul_sum,
    avg_onePointInnerAvg_eq_projTraceless_pivot G _ (P.δ_pos t).ne']

/-- **Lemma D.1, part (i) (`\label{lem:general-statistics}`, `App-General.tex:7-111`)**. -/
theorem condExp_bias_le_general [Nonempty ι] (t : ℕ) {D L : ℝ}
    (hD : ∀ i, (Fintype.card (BasisIndex (d i)) : ℝ) ≤ D) (hL0 : 0 ≤ L)
    (hL : ∀ i, ∀ Z ∈ jointSpectraplex d, ∀ Z' ∈ jointSpectraplex d,
      ‖G.payoffGrad i Z - G.payoffGrad i Z'‖ ≤ L * ‖Z - Z'‖) :
    (fun ω ↦ ‖P.μ[P.est t | P.ℱ t] ω - jointProjTraceless (G.jointPayoffGrad (P.primalSeq ω t))‖)
      ≤ᵐ[P.μ] fun _ ↦ (1 / 2 : ℝ) * D * L * (Fintype.card ι : ℝ) ^ (3 / 2 : ℝ) * P.δ t := by
  filter_upwards [P.condExp_est_ae_eq t] with ω hω
  rw [hω, ← avg_onePointInnerAvg_eq_projTraceless_pivot G (P.primalSeq ω t) (P.δ_pos t).ne']
  exact norm_avg_onePointInnerAvg_sub_projTraceless_le G (P.primalSeq_mem_jointSpectraplex ω t)
    hD hL0 hL (P.δ_pos t) (P.δ_le_safetyRadius t)

/-- **Lemma D.1, part (ii) (`\label{lem:general-statistics}`, `App-General.tex:7-111`)**. -/
theorem condExp_norm_est_sq_le_general (t : ℕ) {D B : ℝ}
    (hD : ∀ i, (Fintype.card (BasisIndex (d i)) : ℝ) ≤ D) (hB : ∀ i ω, |G.payoffObs i ω| ≤ B) :
    P.μ[fun ω ↦ ‖P.est t ω‖ ^ 2 | P.ℱ t] ≤ᵐ[P.μ]
      fun _ ↦ (D ^ 2 * B ^ 2 * (Fintype.card ι : ℝ)) / (P.δ t) ^ 2 := by
  let _ := P.isProbabilityMeasure
  let C : ℝ := (D ^ 2 * B ^ 2 * (Fintype.card ι : ℝ)) / (P.δ t) ^ 2
  have hle (ω : Ω) : ‖P.est t ω‖ ^ 2 ≤ C := by
    simpa [est_def, C, mul_assoc, mul_comm, mul_left_comm] using
      norm_onePointEst_sq_le G hD (fun i ↦ hB i (P.outcome t ω)) (P.dirIdx t ω)
  have hint : Integrable (fun ω ↦ ‖P.est t ω‖ ^ 2) P.μ := Integrable.of_bound
    ((continuous_norm.pow 2).comp_stronglyMeasurable
      ((P.est_stronglyMeasurable_succ t).mono (P.ℱ.le (t + 1)))).aestronglyMeasurable C <|
    Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hle ω
  simpa only [condExp_const (P.ℱ.le t) C] using
    condExp_mono (m := P.ℱ t) hint (integrable_const C) (Filter.Eventually.of_forall hle)

/-- Lemma D.1, part (ii) under the short name `condExp_norm_sq_le_general`. -/
theorem condExp_norm_sq_le_general (t : ℕ) {D B : ℝ}
    (hD : ∀ i, (Fintype.card (BasisIndex (d i)) : ℝ) ≤ D) (hB : ∀ i ω, |G.payoffObs i ω| ≤ B) :
    P.μ[fun ω ↦ ‖P.est t ω‖ ^ 2 | P.ℱ t] ≤ᵐ[P.μ]
      fun _ ↦ (D ^ 2 * B ^ 2 * (Fintype.card ι : ℝ)) / (P.δ t) ^ 2 :=
  P.condExp_norm_est_sq_le_general t hD hB

section TwoPlayerProp4
variable {d : Fin 2 → Type*} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] [∀ i, Nontrivial (d i)]
  {G : QuantumGame (Fin 2) d Outcomes} (P : OnePointProcess G Ω)

/-- **Proposition 4, part (i) (`\label{prop:1point}`, `Body/BMMW.tex:206-222`)**. -/
theorem condExp_bias_le_two (t : ℕ) {D L : ℝ}
    (hD : ∀ i, (Fintype.card (BasisIndex (d i)) : ℝ) ≤ D) (hL0 : 0 ≤ L)
    (hL : ∀ i, ∀ Z ∈ jointSpectraplex d, ∀ Z' ∈ jointSpectraplex d,
      ‖G.payoffGrad i Z - G.payoffGrad i Z'‖ ≤ L * ‖Z - Z'‖) :
    (fun ω ↦ ‖P.μ[P.est t | P.ℱ t] ω - jointProjTraceless (G.jointPayoffGrad (P.primalSeq ω t))‖)
      ≤ᵐ[P.μ] fun _ ↦ 4 * D * L * P.δ t := by
  have hDnn : 0 ≤ D := le_trans (Nat.cast_nonneg _) (hD 0)
  have h2pow : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (3 / 2 : ℝ) ≤ 2)).trans_eq
      (by norm_num)
  filter_upwards [P.condExp_bias_le_general t hD hL0 hL] with ω hω
  rw [show (Fintype.card (Fin 2) : ℝ) = 2 by norm_num] at hω
  nlinarith [mul_nonneg (mul_nonneg hDnn hL0) (P.δ_pos t).le]

/-- **Proposition 4, part (ii) (`\label{prop:1point}`, `Body/BMMW.tex:206-222`)**. -/
theorem condExp_norm_sq_le_two (t : ℕ) {D B : ℝ}
    (hD : ∀ i, (Fintype.card (BasisIndex (d i)) : ℝ) ≤ D) (hB : ∀ i ω, |G.payoffObs i ω| ≤ B) :
    P.μ[fun ω ↦ ‖P.est t ω‖ ^ 2 | P.ℱ t] ≤ᵐ[P.μ] fun _ ↦ 4 * D ^ 2 * B ^ 2 / (P.δ t) ^ 2 := by
  filter_upwards [P.condExp_norm_est_sq_le_general t hD hB] with ω hω
  rw [show (Fintype.card (Fin 2) : ℝ) = 2 by norm_num] at hω
  exact hω.trans <| div_le_div_of_nonneg_right (by nlinarith [sq_nonneg D, sq_nonneg B])
    (sq_nonneg _)

end TwoPlayerProp4
end OnePointProcess
end StochasticOnePoint

/-! ### Section 3: Concrete Infinite-Horizon Realization via `Kernel.trajMeasure` -/

section ConcreteRealization

private lemma mmwDualSeq_congr_lt {ι : Type*} {d : ι → Type*} (Y₀ : JointMatrix d)
    (γ : ℕ → ℝ) {V₁ V₂ : ℕ → JointMatrix d} :
    ∀ t : ℕ, (∀ k < t, V₁ k = V₂ k) → mmwDualSeq Y₀ γ V₁ t = mmwDualSeq Y₀ γ V₂ t
  | 0, _ => by simp
  | t + 1, h => by
    simp only [mmwDualSeq_succ,
      mmwDualSeq_congr_lt Y₀ γ t fun k hk ↦ h k (Nat.lt_succ_of_lt hk), h t (Nat.lt_succ_self t)]

private lemma measurableSpace_pi_eq_top_of_finite {α : Type*} [Finite α] {β : α → Type*}
    [∀ a, Finite (β a)] : (@MeasurableSpace.pi α β (fun _ ↦ ⊤)) = ⊤ := by
  refine le_antisymm le_top fun s _ ↦ ?_; let _ : ∀ a, MeasurableSpace (β a) := fun _ ↦ ⊤
  rw [show s = ⋃ x ∈ s, {x} by ext x; simp]
  refine MeasurableSet.biUnion (Set.to_countable s) fun x _ ↦ ?_
  rw [show ({x} : Set (∀ a, β a)) = ⋂ a : α, (fun y : ∀ a, β a ↦ y a) ⁻¹' {x a} by
    ext y; simp [funext_iff]]
  exact MeasurableSet.iInter fun a ↦ (measurable_pi_apply a) trivial

private lemma measurableSpace_prod_top_of_finite {α β : Type*} [Finite α] [Finite β] :
    (@MeasurableSpace.prod α β ⊤ ⊤) = ⊤ := by
  refine le_antisymm le_top fun s _ ↦ ?_
  let _ : MeasurableSpace α := ⊤; let _ : MeasurableSpace β := ⊤
  rw [show s = ⋃ p ∈ s, ({p.1} ×ˢ {p.2}) by ext ⟨a, b⟩; simp]
  exact MeasurableSet.biUnion (Set.to_countable s) fun _ _ ↦ MeasurableSet.prod trivial trivial

private lemma integrable_comp_finite {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Finite α] [Nonempty α] {X : Ω → α} {f : α → ℝ}
    (hsm : StronglyMeasurable (fun x ↦ f (X x))) : Integrable (fun x ↦ f (X x)) μ := by
  let _ := Fintype.ofFinite α
  exact Integrable.of_bound hsm.aestronglyMeasurable
    (Finset.univ.sup' Finset.univ_nonempty fun a : α ↦ ‖f a‖) <|
    Filter.Eventually.of_forall fun _ ↦ Finset.le_sup' (f := fun a : α ↦ ‖f a‖) (Finset.mem_univ _)

/-- **Concrete infinite-horizon realization of Algorithm 1 (`alg:B-SPSA`)** via Ionescu–Tulcea
(`ProbabilityTheory.Kernel.trajMeasure`). -/
theorem exists_onePointProcess.{u, v, w} {ι : Type u} [Fintype ι] [DecidableEq ι]
    {d : ι → Type v} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] [∀ i, Nontrivial (d i)]
    {Outcomes : Type w} [Fintype Outcomes] [Nonempty Outcomes]
    (G : QuantumGame ι d Outcomes) (Y₀ : JointMatrix d) (hY₀ : ∀ i, (Y₀ i).IsHermitian)
    (γ δ : ℕ → ℝ) (hδ_pos : ∀ t, 0 < δ t) (hδ_safe : ∀ t i, δ t ≤ safetyRadius (d i)) :
    ∃ (Ω : Type (max u w)) (mΩ : MeasurableSpace Ω)
      (P : @OnePointProcess _ _ _ _ _ _ _ _ _ G Ω mΩ),
      (∀ ω, P.Y₀ ω = Y₀) ∧ P.γ = γ ∧ P.δ = δ := by
  classical
  let Dir := ∀ i, SignedDirIdx (d i)
  have hDir_ne : Nonempty Dir :=
    ⟨fun i ↦ (Classical.choice (Fintype.card_pos_iff.mp (card_basisIndex_pos (m := d i))), true)⟩
  let Step := Dir × Outcomes; let Ω : Type (max u w) := ℕ → Step
  let Hist (t : ℕ) := (i : Finset.Iic t) → Step
  let _ : MeasurableSpace Step := ⊤; have _ : MeasurableSingletonClass Step := ⟨fun _ ↦ trivial⟩
  let mΩ : MeasurableSpace Ω := MeasurableSpace.pi
  let res (t : ℕ) : Ω → Hist t := Preorder.frestrictLe t
  let histV (t : ℕ) (h : Hist t) (k : ℕ) : JointMatrix d :=
    if hk : k < t then
      let s := h ⟨k + 1, Finset.mem_Iic.mpr (Nat.succ_le_of_lt hk)⟩; onePointEst G (δ k) s.1 s.2
    else 0
  let histPrimal (t : ℕ) (h : Hist t) := mmwPrimalSeq Y₀ γ (histV t h) t
  let Q (t : ℕ) (h : Hist t) (s : Dir) := onePointQuery (histPrimal t h) (δ t) s
  have hhist_eq (t : ℕ) (x : Ω) : histPrimal t (res t x) =
      mmwPrimalSeq Y₀ γ (fun k ↦ onePointEst G (δ k) (x (k + 1)).1 (x (k + 1)).2) t := by
    simp only [histPrimal, mmwPrimalSeq_eq_jointMmwMap]
    congr 1; exact mmwDualSeq_congr_lt Y₀ γ t fun k hk ↦ by simp [histV, res, hk]
  have hhist_spec (t : ℕ) (h : Hist t) : histPrimal t h ∈ jointSpectraplex d := by
    simp only [histPrimal, mmwPrimalSeq_eq_jointMmwMap]
    refine jointMmwMap_mem_jointSpectraplex fun i ↦ ?_
    suffices ∀ n, (mmwDualSeq Y₀ γ (histV t h) n i).IsHermitian from this t
    intro n; induction n with
    | zero => rw [mmwDualSeq_zero]; exact hY₀ i
    | succ n ih =>
      rw [mmwDualSeq_succ, PiLp.add_apply, PiLp.smul_apply]
      refine ih.add ((?_ : (histV t h n i).IsHermitian).smul (IsSelfAdjoint.all (γ n)))
      dsimp only [histV]; split_ifs
      · exact onePointEst_isHermitian G (δ n) _ _ i
      · exact Matrix.isHermitian_zero
  have hDir_pos : (0 : ℝ) < (Fintype.card Dir : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hq_mem (t : ℕ) (h : Hist t) (s : Dir) : Q t h s ∈ jointSpectraplex d :=
    onePointQuery_mem_jointSpectraplex (hhist_spec t h) (hδ_pos t).le (hδ_safe t) s
  let weight (t : ℕ) (h : Hist t) (p : Step) : ℝ :=
    (Fintype.card Dir : ℝ)⁻¹ * G.bornProb p.2 (Q t h p.1)
  have hweight_nn (t : ℕ) (h : Hist t) (p : Step) : 0 ≤ weight t h p :=
    mul_nonneg (inv_nonneg.mpr hDir_pos.le) (G.bornProb_nonneg (hq_mem t h p.1) p.2)
  have hweight_sum (t : ℕ) (h : Hist t) : ∑ p : Step, weight t h p = 1 := by
    simp only [weight, Step, Fintype.sum_prod_type, ← Finset.mul_sum]
    simp_rw [G.sum_bornProb_eq_one (hq_mem t h _), Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one]; exact inv_mul_cancel₀ hDir_pos.ne'
  let κ (t : ℕ) : Kernel (Hist t) Step :=
    { toFun := fun h ↦ (mixedStrategyPMF (weight t h) (hweight_nn t h) (hweight_sum t h)).toMeasure
      measurable' := by rw [measurableSpace_pi_eq_top_of_finite]; exact fun _ _ ↦ trivial }
  have _ : ∀ t, IsMarkovKernel (κ t) := fun _ ↦ ⟨fun _ ↦ PMF.toMeasure.isProbabilityMeasure _⟩
  let μ₀ : Measure Step := Measure.dirac (Classical.choice hDir_ne, Classical.arbitrary Outcomes)
  have _ : IsProbabilityMeasure μ₀ := Measure.dirac.isProbabilityMeasure
  let μ : Measure Ω := Kernel.trajMeasure (X := fun _ : ℕ ↦ Step) μ₀ κ
  have _ : IsProbabilityMeasure μ := inferInstance
  let ℱ : Filtration ℕ mΩ := Filtration.piLE (X := fun _ : ℕ ↦ Step)
  have hint_pair (t : ℕ) (g : Hist t → Step → ℝ) :
      ∫ x, g (res t x) (x (t + 1)) ∂μ = ∫ h, ∑ p : Step, weight t h p * g h p ∂(μ.map (res t)) := by
    have hφm : Measurable (fun x : Ω ↦ (res t x, x (t + 1))) :=
      (Preorder.measurable_frestrictLe (X := fun _ : ℕ ↦ Step) t).prodMk (measurable_pi_apply _)
    have hgm : Measurable (Function.uncurry g) := fun s _ ↦ by
      change @MeasurableSet _ (MeasurableSpace.prod MeasurableSpace.pi ⊤) _
      rw [measurableSpace_pi_eq_top_of_finite, measurableSpace_prod_top_of_finite]; trivial
    calc ∫ x, g (res t x) (x (t + 1)) ∂μ
        = ∫ q, Function.uncurry g q ∂(μ.map fun x : Ω ↦ (res t x, x (t + 1))) :=
          (integral_map hφm.aemeasurable hgm.aestronglyMeasurable).symm
      _ = ∫ h, ∫ y, g h y ∂(κ t h) ∂(μ.map (res t)) := by
          rw [← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
            (X := fun _ : ℕ ↦ Step) (μ₀ := μ₀) (κ := κ) (a := t)]
          exact Measure.integral_compProd (integrable_comp_finite (X := id) hgm.stronglyMeasurable)
      _ = ∫ h, ∑ p : Step, weight t h p * g h p ∂(μ.map (res t)) := by
          congr 1; funext h; rw [integral_fintype Integrable.of_finite]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [smul_eq_mul, measureReal_def, show κ t h {p} = ENNReal.ofReal (weight t h p) by
            change (mixedStrategyPMF _ _ _).toMeasure {p} = _
            rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
              mixedStrategyPMF_apply], ENNReal.toReal_ofReal (hweight_nn t h p)]
  have hstep_meas (t : ℕ) : Measurable[ℱ (t + 1), ⊤] (fun x : Ω ↦ x (t + 1)) := by
    rw [show (fun x : Ω ↦ x (t + 1)) =
        (fun h : Hist (t + 1) ↦ h ⟨t + 1, Finset.mem_Iic.mpr le_rfl⟩) ∘ res (t + 1) from rfl,
      show ℱ (t + 1) = MeasurableSpace.pi.comap (res (t + 1)) from
        Filtration.piLE_eq_comap_frestrictLe (t + 1)]
    exact Measurable.comp (measurable_pi_apply _) (Measurable.of_comap_le le_rfl)
  have hdir_meas (t : ℕ) : Measurable[ℱ (t + 1), ⊤] (fun x : Ω ↦ (x (t + 1)).1) :=
    Measurable.comp (mβ := ⊤) (fun _ _ ↦ trivial) (hstep_meas t)
  have hcond_pair {α : Type (max u w)} [Finite α] [Nonempty α] {t : ℕ}
      (φ : Hist t × Step → α) (m : MeasurableSpace Ω) (hm : m ≤ mΩ)
      (hm_eq : m = MeasurableSpace.comap (fun x ↦ φ (res t x, x (t + 1))) ⊤)
      {u : Step → ℝ} {v : α → ℝ}
      (hsum : ∀ h (S : Set α),
        ∑ p : Step, weight t h p * (S.indicator (fun _ ↦ (1 : ℝ)) (φ (h, p)) * v (φ (h, p))) =
        ∑ p : Step, weight t h p * (S.indicator (fun _ ↦ (1 : ℝ)) (φ (h, p)) * u p)) :
      μ[fun x ↦ u (x (t + 1)) | m] =ᵐ[μ] fun x ↦ v (φ (res t x, x (t + 1))) := by
    let _ : MeasurableSpace Ω := mΩ
    have hφm : Measurable[m, ⊤] (fun x ↦ φ (res t x, x (t + 1))) := by
      rw [hm_eq]; exact Measurable.of_comap_le le_rfl
    have hv_sm := stronglyMeasurable_comp_of_measurable_top hφm v
    refine (ae_eq_condExp_of_forall_setIntegral_eq hm
      (integrable_comp_finite ((stronglyMeasurable_comp_of_measurable_top (hstep_meas t) u).mono
        (ℱ.le (t + 1))))
      (fun _ _ _ ↦ (integrable_comp_finite (hv_sm.mono hm)).integrableOn) (fun A hA _ ↦ ?_)
      hv_sm.aestronglyMeasurable).symm
    rw [hm_eq] at hA; obtain ⟨S, _, rfl⟩ := hA
    have hset (q : Ω → ℝ) : ∫ x in (fun x ↦ φ (res t x, x (t + 1))) ⁻¹' S, q x ∂μ =
        ∫ x, S.indicator (fun _ ↦ (1 : ℝ)) (φ (res t x, x (t + 1))) * q x ∂μ := by
      rw [← integral_indicator (hm _ (hφm trivial))]; congr 1; funext x
      by_cases hx : φ (res t x, x (t + 1)) ∈ S <;> simp [hx]
    rw [hset, hset,
      hint_pair t (fun h p ↦ S.indicator (fun _ ↦ (1 : ℝ)) (φ (h, p)) * v (φ (h, p))),
      hint_pair t (fun h p ↦ S.indicator (fun _ ↦ (1 : ℝ)) (φ (h, p)) * u p)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun h ↦ hsum h S)
  refine ⟨Ω, mΩ,
    { μ := μ, isProbabilityMeasure := inferInstance, ℱ := ℱ
      Y₀ := fun _ ↦ Y₀, Y₀_measurable := stronglyMeasurable_const, Y₀_hermitian := fun _ ↦ hY₀
      γ := γ, δ := δ, δ_pos := hδ_pos, δ_le_safetyRadius := hδ_safe
      dirIdx := fun t x ↦ (x (t + 1)).1, outcome := fun t x ↦ (x (t + 1)).2
      dirIdx_measurable := hdir_meas
      outcome_measurable := fun t ↦ Measurable.comp (mβ := ⊤) (fun _ _ ↦ trivial) (hstep_meas t)
      dirIdx_condExp := fun t f ↦ by
        refine hcond_pair (t := t) Prod.fst (ℱ t) (ℱ.le t) (by
          rw [Filtration.piLE_eq_comap_frestrictLe (X := fun _ : ℕ ↦ Step) t,
            measurableSpace_pi_eq_top_of_finite]) (u := fun p ↦ f p.1)
          (v := fun _ ↦ (Fintype.card Dir : ℝ)⁻¹ * ∑ s : Dir, f s) fun h B ↦ ?_
        dsimp only; rw [← Finset.sum_mul, hweight_sum t h, one_mul]
        simp only [weight, Step, Fintype.sum_prod_type]; symm
        calc ∑ s : Dir, ∑ ω₀ : Outcomes, (Fintype.card Dir : ℝ)⁻¹ * G.bornProb ω₀ (Q t h s) *
              (B.indicator (fun _ ↦ (1 : ℝ)) h * f s)
            = B.indicator (fun _ ↦ (1 : ℝ)) h * ((Fintype.card Dir : ℝ)⁻¹ * ∑ s : Dir,
                (∑ ω₀ : Outcomes, G.bornProb ω₀ (Q t h s)) * f s) := by
              simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = B.indicator (fun _ ↦ (1 : ℝ)) h * ((Fintype.card Dir : ℝ)⁻¹ * ∑ s : Dir, f s) := by
              simp_rw [G.sum_bornProb_eq_one (hq_mem t h _), one_mul]
      outcome_condExp := fun t f ↦ by
        let g : Hist t × Dir → ℝ := fun q ↦ ∑ ω₀ : Outcomes, G.bornProb ω₀ (Q t q.1 q.2) * f ω₀
        have h𝒢_eq : ℱ t ⊔ MeasurableSpace.comap (fun x : Ω ↦ (x (t + 1)).1) ⊤ =
            MeasurableSpace.comap (fun x : Ω ↦ (res t x, (x (t + 1)).1)) ⊤ := by
          rw [show (⊤ : MeasurableSpace (Hist t × Dir)) =
              @MeasurableSpace.prod _ _ MeasurableSpace.pi ⊤ by
            rw [measurableSpace_pi_eq_top_of_finite, measurableSpace_prod_top_of_finite],
            MeasurableSpace.comap_prodMk,
            ← Filtration.piLE_eq_comap_frestrictLe (X := fun _ : ℕ ↦ Step) t]
        rw [show (fun x : Ω ↦ ∑ ω₀ : Outcomes, G.bornProb ω₀ (onePointQuery
              (mmwPrimalSeq Y₀ γ (fun k ↦ onePointEst G (δ k) (x (k + 1)).1 (x (k + 1)).2) t)
              (δ t) (x (t + 1)).1) * f ω₀) = fun x : Ω ↦ g (res t x, (x (t + 1)).1) by
          funext x; simp only [g, Q, hhist_eq]]
        refine hcond_pair (t := t) (fun q ↦ (q.1, q.2.1)) _
          (sup_le (ℱ.le t) (le_trans (hdir_meas t).comap_le (ℱ.le (t + 1)))) h𝒢_eq
          (u := fun p ↦ f p.2) (v := g) fun h C ↦ ?_
        simp only [weight, Step, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have h1 (gv : ℝ) : ∑ ω₀ : Outcomes, (Fintype.card Dir : ℝ)⁻¹ * G.bornProb ω₀ (Q t h s) *
              (C.indicator (fun _ ↦ (1 : ℝ)) (h, s) * gv) =
            (Fintype.card Dir : ℝ)⁻¹ * C.indicator (fun _ ↦ (1 : ℝ)) (h, s) * gv := by
          rw [← mul_one ((Fintype.card Dir : ℝ)⁻¹ * _ * gv), ← G.sum_bornProb_eq_one (hq_mem t h s),
            Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [h1 (g (h, s))]; dsimp only [g]; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring },
    fun _ ↦ rfl, rfl, rfl⟩

end ConcreteRealization

/-! ### Section 4: Necessity of Traceless Projection (`Appendix/App-BMMW.tex:127`) -/

section TraceProjectionCounterexample

/-- Constant-payoff `2`-qubit quantum game with `V_i(X) = 1` (trace `2`, `0`-Lipschitz). -/
def constantUnitQubitGame : QuantumGame (Fin 2) (fun _ ↦ Fin 2) Unit where
  povm := fun _ ↦ 1
  povm_posSemidef := fun _ ↦ Matrix.PosSemidef.one
  povm_sum_eq_one := by simp
  payoffObs := fun _ _ ↦ 1

theorem constantUnitQubitGame_payoffGrad_eq_one (i : Fin 2)
    {X : JointMatrix (fun _ : Fin 2 ↦ Fin 2)} (hX : X ∈ jointSpectraplex (fun _ ↦ Fin 2)) :
    constantUnitQubitGame.payoffGrad i X = 1 := by
  have hsingle (A : Matrix (Fin 2) (Fin 2) ℂ) (s r : Fin 2) :
      (Matrix.single r s (1 : ℂ) * A).trace = A s r := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_single r (fun _ _ hkr ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hkr.symm])
      (by simp), Finset.sum_eq_single s (fun _ _ hks ↦ by simp [hks.symm]) (by simp)]; simp
  ext s r
  have h : (Matrix.single r s (1 : ℂ) * constantUnitQubitGame.payoffGrad i X).trace =
      (Matrix.single r s (1 : ℂ) * 1).trace := by
    rw [constantUnitQubitGame.trace_mul_payoffGrad,
      show constantUnitQubitGame.payoffOp i = 1 by
        simp [QuantumGame.payoffOp_def, constantUnitQubitGame],
      one_mul, trace_tensorProfile, mul_one,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self,
      Finset.prod_eq_one fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        exact (mem_jointSpectraplex_iff.mp hX j).trace, mul_one]
  rwa [hsingle, hsingle] at h

/-- **Trace-projection necessity (`Appendix/App-BMMW.tex:127`)**: `constantUnitQubitGame` has
`0`-Lipschitz payoff gradient (`L = 0`), yet `E[V̂_t | ℱ_t] = 0` while `‖V(X_t)‖ > 0`. -/
theorem exists_constantPayoff_unprojected_bias_gt :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω)
      (P : @OnePointProcess _ _ _ _ _ _ _ _ _ constantUnitQubitGame Ω mΩ),
      (∀ i, ∀ Z ∈ jointSpectraplex (fun _ : Fin 2 ↦ Fin 2),
        ∀ Z' ∈ jointSpectraplex (fun _ : Fin 2 ↦ Fin 2),
          ‖constantUnitQubitGame.payoffGrad i Z - constantUnitQubitGame.payoffGrad i Z'‖ ≤
            (0 : ℝ) * ‖Z - Z'‖) ∧
      ∀ t : ℕ, ∀ᵐ ω ∂P.μ,
        4 * (onePointMaxTangentDim (fun _ : Fin 2 ↦ Fin 2) : ℝ) * (0 : ℝ) * P.δ t <
          ‖P.μ[P.est t | P.ℱ t] ω -
            constantUnitQubitGame.jointPayoffGrad (P.primalSeq ω t)‖ := by
  obtain ⟨Ω, mΩ, P, _, _, _⟩ := exists_onePointProcess constantUnitQubitGame 0
    (fun _ ↦ Matrix.isHermitian_zero) (fun _ ↦ 1) (fun _ ↦ safetyRadius (Fin 2))
    (fun _ ↦ pos_safetyRadius (by decide)) (fun _ _ ↦ le_rfl)
  refine ⟨Ω, mΩ, P, fun i Z hZ Z' hZ' ↦ by
    rw [constantUnitQubitGame_payoffGrad_eq_one i hZ,
      constantUnitQubitGame_payoffGrad_eq_one i hZ', sub_self, norm_zero, zero_mul], fun t ↦ ?_⟩
  filter_upwards [P.condExp_est_ae_eq t] with ω hω
  have hX := P.primalSeq_mem_jointSpectraplex ω t
  have hpiv : jointPivot (fun _ : Fin 2 ↦ Fin 2) (P.primalSeq ω t) (P.δ t) ∈
      jointSpectraplex (fun _ : Fin 2 ↦ Fin 2) := mem_jointSpectraplex_of_forall fun i ↦ by
    rw [jointPivot_apply]
    exact mem_spectraplex_iff.mp <| pivotMatrix_mem_spectraplex (by decide)
      (mem_spectraplex_iff.mpr (mem_jointSpectraplex_iff.mp hX i))
      (P.δ_pos t).le (P.δ_le_safetyRadius t i)
  have hproj0 : jointProjTraceless (constantUnitQubitGame.jointPayoffGrad
      (jointPivot (fun _ : Fin 2 ↦ Fin 2) (P.primalSeq ω t) (P.δ t))) = 0 := by
    ext i a b
    rw [jointProjTraceless_apply, QuantumGame.jointPayoffGrad_apply,
      constantUnitQubitGame_payoffGrad_eq_one i hpiv,
      projTraceless_of_isHermitian Matrix.isHermitian_one]; simp [Matrix.trace_one]
  rw [hω, hproj0, zero_sub, norm_neg]; simp only [mul_zero, zero_mul, norm_pos_iff]
  intro h0
  have h00 := congrArg (fun M : JointMatrix (fun _ : Fin 2 ↦ Fin 2) ↦ M 0 0 0) h0
  rw [QuantumGame.jointPayoffGrad_apply, constantUnitQubitGame_payoffGrad_eq_one 0 hX] at h00
  simp at h00

end TraceProjectionCounterexample
end Papers.arxiv_2311_02423
