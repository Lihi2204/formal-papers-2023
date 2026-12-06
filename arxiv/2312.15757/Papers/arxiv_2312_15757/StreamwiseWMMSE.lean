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

public import Papers.arxiv_2312_15757.ContinuousWMMSE

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Streamwise Beamforming Reformulation `(P2.4)`–`(P2.5)` and EVD Identities

This module formalizes the beamformer and data-selection subproblem `(P2.4)`, its streamwise
reformulation `(P2.5)`, the closed-form optimal stream beamformers via regularized Gram matrix
inversion, and the eigenvalue decomposition (EVD) power and quadratic-linear identities from
Section 3.B.3 (Eqs. `(26a)`–`(30)`, `L312`–`360`) of Zhang–Liu–Wang–Chen–Quek,
*"Dynamic MIMO Architecture Design for Near-Field Communications"* (`arXiv:2312.15757v1`). All
results are proved under standard Lean axioms.

## Main declarations

- **Subproblem `(P2.4)` & streamwise reformulation `(P2.5)` (Eqs. `(26a)`–`(27c)`)**:
  `beamformerSubproblemObj`, `wmmseObjective_eq_sub_beamformerSubproblemObj`, `channelWeightGram`,
  `channelWeightGram_posSemidef`, `streamMatchedVec`, `beamformerSubproblemObj_eq_streamwise`,
  `totalTransmitPower_mul_binaryDiagMatrix_eq_streamwise`.
- **Optimal stream beamformer & Lagrangian optimality (Eq. `(28)`)**:
  `shiftedChannelGram`, `shiftedChannelGram_posDef`, `optimalStreamBeamformer`,
  `streamLagrangian_optimalStreamBeamformer_le`.
- **EVD diagonalization & stream contribution (Eqs. `(29)`–`(30)`)**:
  `evdProjEnergy`, `norm_sq_optimalStreamBeamformer_eq_evd`,
  `quadratic_sub_two_re_optimalStreamBeamformer_eq_evd`, `streamContribution`,
  `streamContribution_nonpos`.

## Source correspondence

- `NF_MIIMO.tex` (`arXiv:2312.15757v1`, Section 3.B.3):
  - Subproblem `(P2.4)` and streamwise decomposition `(P2.5)` (Eqs. `(26a)`–`(27c)`, `L314`–`333`):
    `beamformerSubproblemObj`, `wmmseObjective_eq_sub_beamformerSubproblemObj`,
    `channelWeightGram`, `streamMatchedVec`, `beamformerSubproblemObj_eq_streamwise`,
    `totalTransmitPower_mul_binaryDiagMatrix_eq_streamwise`.
  - Optimal stream beamformer `w̄_{j,k}^*(ξ)` (Eq. `(28)`, `L334`–`339`):
    `shiftedChannelGram`, `optimalStreamBeamformer`, `streamLagrangian_optimalStreamBeamformer_le`.
  - EVD power and objective expressions (Eqs. `(29)`–`(30)`, `L340`–`360`):
    `evdProjEnergy`, `norm_sq_optimalStreamBeamformer_eq_evd`,
    `quadratic_sub_two_re_optimalStreamBeamformer_eq_evd`, `streamContribution`.
-/

public section

noncomputable section

namespace Papers.arxiv_2312_15757

open Complex Matrix Real
open scoped ComplexOrder MatrixOrder Matrix.Norms.Frobenius

/-! ### 1. Subproblem `(P2.4)` and Streamwise Reformulation `(P2.5)` (Eqs. `(26a)`–`(27c)`) -/

section StreamwiseReformulation

/-- Minimization objective of beamformer and stream-selection subproblem `(P2.4)` in Eq. `(26a)`:
`β μ ∑_{k=1}^K Re Tr(Γ_k 𝔼_k) + (1 - β) P_h`. -/
@[nolint defsWithUnderscore]
def beamformerSubproblemObj {K mr mt : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ)
    (Γ Z : Fin K → Matrix (Fin mr) (Fin mr) ℂ)
    (sel : Fin K → Fin mr → Fin 2) (σSq μ β pRF pA : ℝ) : ℝ :=
  β * μ * (∑ k : Fin K, (Γ k * mseMatrix H Wbar sel σSq k (Z k)).trace.re) +
    (1 - β) * hardwarePower mt pRF pA (activeStreamCount sel)

theorem beamformerSubproblemObj_def {K mr mt : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ)
    (Γ Z : Fin K → Matrix (Fin mr) (Fin mr) ℂ)
    (sel : Fin K → Fin mr → Fin 2) (σSq μ β pRF pA : ℝ) :
    beamformerSubproblemObj H Wbar Γ Z sel σSq μ β pRF pA =
      β * μ * (∑ k : Fin K, (Γ k * mseMatrix H Wbar sel σSq k (Z k)).trace.re) +
        (1 - β) * hardwarePower mt pRF pA (activeStreamCount sel) := by rfl

/-- Exact relation between the maximization objective `wmmseObjective` of `(P2.1)` (Eq. `(21a)`)
and the minimization objective `beamformerSubproblemObj` of `(P2.4)` (Eq. `(26a)`). -/
theorem wmmseObjective_eq_sub_beamformerSubproblemObj {K mr mt : ℕ}
    (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ)
    (Γ Z : Fin K → Matrix (Fin mr) (Fin mr) ℂ)
    (sel : Fin K → Fin mr → Fin 2) (σSq μ β pRF pA : ℝ) :
    wmmseObjective H Wbar Γ Z sel σSq μ β pRF pA =
      β * (∑ k : Fin K, Real.logb 2 ((Γ k).det).re) + β * μ * (K : ℝ) * (mr : ℝ) -
        beamformerSubproblemObj H Wbar Γ Z sel σSq μ β pRF pA := by
  rw [wmmseObjective_def H Wbar Γ Z sel σSq μ β pRF pA, beamformerSubproblemObj_def]
  simp_rw [wmmseUserTerm_def, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  ring

/-- Weighted channel Gram matrix `A = ∑_{i=1}^K H_i^H Z_i Γ_i Z_i^H H_i` appearing in Eqs. `(27a)`
and `(28)`. -/
@[nolint defsWithUnderscore]
def channelWeightGram {K mr mt : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (Z Γ : Fin K → Matrix (Fin mr) (Fin mr) ℂ) : Matrix (Fin mt) (Fin mt) ℂ :=
  ∑ i : Fin K, (H i)ᴴ * Z i * Γ i * (Z i)ᴴ * H i

theorem channelWeightGram_def {K mr mt : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (Z Γ : Fin K → Matrix (Fin mr) (Fin mr) ℂ) :
    channelWeightGram H Z Γ = ∑ i : Fin K, (H i)ᴴ * Z i * Γ i * (Z i)ᴴ * H i := by rfl

private lemma posSemidef_sum_univ {n : ℕ} {ι : Type*} [Fintype ι]
    (f : ι → Matrix (Fin n) (Fin n) ℂ) (hf : ∀ i : ι, (f i).PosSemidef) :
    (∑ i : ι, f i).PosSemidef := by
  classical
  have h : ∀ s : Finset ι, (∑ i ∈ s, f i).PosSemidef := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using Matrix.PosSemidef.zero
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact (hf a).add ih
  exact h Finset.univ

/-- When every weight matrix `Γ_i` is positive semidefinite, `channelWeightGram H Z Γ` is
Hermitian positive semidefinite. -/
theorem channelWeightGram_posSemidef {K mr mt : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (Z Γ : Fin K → Matrix (Fin mr) (Fin mr) ℂ) (hΓ : ∀ i : Fin K, (Γ i).PosSemidef) :
    (channelWeightGram H Z Γ).PosSemidef := by
  rw [channelWeightGram_def]
  refine posSemidef_sum_univ _ fun i ↦ ?_
  have hterm : ((Z i)ᴴ * H i)ᴴ * Γ i * ((Z i)ᴴ * H i) =
      (H i)ᴴ * Z i * Γ i * (Z i)ᴴ * H i := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← hterm]
  exact (hΓ i).conjTranspose_mul_mul_same ((Z i)ᴴ * H i)

/-- Matched-filter stream vector `f_{j,k}`, column `j` of `H_k^H Z_k Γ_k` (`L333`). -/
@[nolint defsWithUnderscore]
def streamMatchedVec {K mr mt : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (Z Γ : Fin K → Matrix (Fin mr) (Fin mr) ℂ) (k : Fin K) (j : Fin mr) : Fin mt → ℂ :=
  fun m ↦ ((H k)ᴴ * Z k * Γ k) m j

theorem streamMatchedVec_def {K mr mt : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (Z Γ : Fin K → Matrix (Fin mr) (Fin mr) ℂ) (k : Fin K) (j : Fin mr) :
    streamMatchedVec H Z Γ k j = fun m ↦ ((H k)ᴴ * Z k * Γ k) m j := by rfl

@[simp]
theorem streamMatchedVec_apply {K mr mt : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (Z Γ : Fin K → Matrix (Fin mr) (Fin mr) ℂ) (k : Fin K) (j : Fin mr) (m : Fin mt) :
    streamMatchedVec H Z Γ k j m = ((H k)ᴴ * Z k * Γ k) m j := by rfl

private lemma mul_binaryDiagMatrix_entry {mt mr : ℕ} (W : Matrix (Fin mt) (Fin mr) ℂ)
    (sel : Fin mr → Fin 2) (m : Fin mt) (j : Fin mr) :
    (W * binaryDiagMatrix sel) m j = W m j * ((sel j : ℕ) : ℂ) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [binaryDiagMatrix_apply_same]
  · intro c _ hcj
    rw [binaryDiagMatrix_apply_ne sel hcj, mul_zero]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

private lemma fin2_star_mul_self (b : Fin 2) :
    star ((b : ℕ) : ℂ) * ((b : ℕ) : ℂ) = (((b : ℕ) : ℝ) : ℂ) := by
  fin_cases b <;> simp

private lemma trace_conjTranspose_mul_streamVec {mt mr : ℕ}
    (W : Matrix (Fin mt) (Fin mr) ℂ) (sel : Fin mr → Fin 2)
    (M : Matrix (Fin mt) (Fin mr) ℂ) :
    ((W * binaryDiagMatrix sel)ᴴ * M).trace.re =
      ∑ j : Fin mr, ((sel j : ℕ) : ℝ) *
        (star (fun m ↦ W m j) ⬝ᵥ (fun m ↦ M m j)).re := by
  have htr : ((W * binaryDiagMatrix sel)ᴴ * M).trace =
      ∑ j : Fin mr, (((sel j : ℕ) : ℝ) : ℂ) *
        (star (fun m ↦ W m j) ⬝ᵥ (fun m ↦ M m j)) := by
    simp only [Matrix.trace, Matrix.diag_apply, dotProduct, Pi.star_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Matrix.conjTranspose_apply, mul_binaryDiagMatrix_entry, star_mul]
    have hstar : star ((sel j : ℕ) : ℂ) = (((sel j : ℕ) : ℝ) : ℂ) := by
      generalize hx : sel j = x
      fin_cases x <;> simp
    rw [hstar]
    ring
  rw [htr, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.re_ofReal_mul]

private lemma trace_conjTranspose_mul_quad_streamVec {mt mr : ℕ}
    (W : Matrix (Fin mt) (Fin mr) ℂ) (sel : Fin mr → Fin 2)
    (A : Matrix (Fin mt) (Fin mt) ℂ) :
    ((W * binaryDiagMatrix sel)ᴴ * A * (W * binaryDiagMatrix sel)).trace.re =
      ∑ j : Fin mr, ((sel j : ℕ) : ℝ) *
        (star (fun m ↦ W m j) ⬝ᵥ (A *ᵥ (fun m ↦ W m j))).re := by
  have htr : ((W * binaryDiagMatrix sel)ᴴ * A * (W * binaryDiagMatrix sel)).trace =
      ∑ j : Fin mr, (((sel j : ℕ) : ℝ) : ℂ) *
        (star (fun m ↦ W m j) ⬝ᵥ (A *ᵥ (fun m ↦ W m j))) := by
    simp only [Matrix.trace, Matrix.diag_apply, dotProduct, Matrix.mulVec, Pi.star_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mul_apply (M := (W * binaryDiagMatrix sel)ᴴ * A) (N := W * binaryDiagMatrix sel)]
    simp_rw [Matrix.mul_apply (M := (W * binaryDiagMatrix sel)ᴴ) (N := A),
      Finset.sum_mul _ _ ((W * binaryDiagMatrix sel) _ j)]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    rw [Finset.mul_sum Finset.univ _ (star (W m₁ j)),
      Finset.mul_sum Finset.univ _ (((sel j : ℕ) : ℝ) : ℂ)]
    refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
    rw [Matrix.conjTranspose_apply, mul_binaryDiagMatrix_entry,
      mul_binaryDiagMatrix_entry, star_mul]
    have hsq := fin2_star_mul_self (sel j)
    calc (star ((sel j : ℕ) : ℂ) * star (W m₁ j)) * A m₁ m₂ * (W m₂ j * ((sel j : ℕ) : ℂ))
        = (star ((sel j : ℕ) : ℂ) * ((sel j : ℕ) : ℂ)) *
            (star (W m₁ j) * (A m₁ m₂ * W m₂ j)) := by ring
      _ = (((sel j : ℕ) : ℝ) : ℂ) * (star (W m₁ j) * (A m₁ m₂ * W m₂ j)) := by rw [hsq]
  rw [htr, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.re_ofReal_mul]

/-- **Streamwise reformulation `(P2.5)` (Eq. `(27a)`)**: when each weight matrix `Γ_k` is
Hermitian, `beamformerSubproblemObj` splits into a `(Wbar, sel)`-independent trace term plus
an additive sum over users `k` and streams `j` weighted by `T_k^{[j,j]}`. -/
theorem beamformerSubproblemObj_eq_streamwise {K mr mt : ℕ}
    (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ)
    (Γ Z : Fin K → Matrix (Fin mr) (Fin mr) ℂ)
    (hΓ : ∀ k : Fin K, (Γ k).IsHermitian)
    (sel : Fin K → Fin mr → Fin 2) (σSq μ β pRF pA : ℝ) :
    beamformerSubproblemObj H Wbar Γ Z sel σSq μ β pRF pA =
      β * μ * (∑ k : Fin K, (Γ k * (1 + (σSq : ℂ) • ((Z k)ᴴ * Z k))).trace.re) +
        ∑ k : Fin K, ∑ j : Fin mr, ((sel k j : ℕ) : ℝ) *
          (β * μ *
            ((star (fun m ↦ Wbar k m j) ⬝ᵥ
                (channelWeightGram H Z Γ *ᵥ (fun m ↦ Wbar k m j))).re -
              2 * (star (fun m ↦ Wbar k m j) ⬝ᵥ streamMatchedVec H Z Γ k j).re) +
            (1 - β) * (pRF + 2 * (mt : ℝ) * pA)) := by
  let F : Fin K → Matrix (Fin mt) (Fin mr) ℂ := fun l ↦ Wbar l * binaryDiagMatrix (sel l)
  have hmse_exp : ∀ k : Fin K,
      (Γ k * mseMatrix H Wbar sel σSq k (Z k)).trace.re =
        (Γ k * (1 + (σSq : ℂ) • ((Z k)ᴴ * Z k))).trace.re +
          (∑ i : Fin K,
            ((F i)ᴴ * ((H k)ᴴ * Z k * Γ k * (Z k)ᴴ * H k) * F i).trace.re) -
          2 * ((F k)ᴴ * ((H k)ᴴ * Z k * Γ k)).trace.re := by
    intro k
    have hE : mseMatrix H Wbar sel σSq k (Z k) =
        (1 + (σSq : ℂ) • ((Z k)ᴴ * Z k)) +
          (∑ i : Fin K, (Z k)ᴴ * (H k * F i) * (H k * F i)ᴴ * Z k) -
          (Z k)ᴴ * (H k * F k) - (H k * F k)ᴴ * Z k := by
      rw [mseMatrix_def]
      dsimp only [F]
      rw [interferenceNoiseCov_def, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
        Matrix.mul_add, Matrix.add_mul]
      have hsum_all : (∑ i ∈ Finset.univ.erase k, userGram (H k) (F i)) +
          userGram (H k) (F k) = ∑ i : Fin K, userGram (H k) (F i) := by
        rw [add_comm]
        exact Finset.add_sum_erase Finset.univ (fun i ↦ userGram (H k) (F i)) (Finset.mem_univ k)
      have hq_exp : ((Z k)ᴴ * ∑ i ∈ Finset.univ.erase k, userGram (H k) (F i)) * Z k +
          (Z k)ᴴ * ((H k * F k) * (H k * F k)ᴴ) * Z k =
          ∑ i : Fin K, (Z k)ᴴ * (H k * F i) * (H k * F i)ᴴ * Z k := by
        calc ((Z k)ᴴ * ∑ i ∈ Finset.univ.erase k, userGram (H k) (F i)) * Z k +
              (Z k)ᴴ * ((H k * F k) * (H k * F k)ᴴ) * Z k
            = ((Z k)ᴴ * (∑ i ∈ Finset.univ.erase k, userGram (H k) (F i)) +
                (Z k)ᴴ * userGram (H k) (F k)) * Z k := by
                rw [Matrix.add_mul, userGram_def]
          _ = ((Z k)ᴴ * ((∑ i ∈ Finset.univ.erase k, userGram (H k) (F i)) +
                userGram (H k) (F k))) * Z k := by rw [← Matrix.mul_add]
          _ = ((Z k)ᴴ * ∑ i : Fin K, userGram (H k) (F i)) * Z k := by rw [hsum_all]
          _ = ∑ i : Fin K, (Z k)ᴴ * (H k * F i) * (H k * F i)ᴴ * Z k := by
                rw [Matrix.mul_sum, Matrix.sum_mul]
                simp only [userGram_def, ← Matrix.mul_assoc]
      have hring : ((Z k)ᴴ * ∑ i ∈ Finset.univ.erase k, userGram (H k) (F i)) * Z k +
          (Z k)ᴴ * ((σSq : ℂ) • 1) * Z k +
          (1 - (Z k)ᴴ * (H k * F k)) * (1 - ((H k * F k)ᴴ * Z k)) =
          (1 + (σSq : ℂ) • ((Z k)ᴴ * Z k)) +
          (((Z k)ᴴ * ∑ i ∈ Finset.univ.erase k, userGram (H k) (F i)) * Z k +
            (Z k)ᴴ * ((H k * F k) * (H k * F k)ᴴ) * Z k) -
          (Z k)ᴴ * (H k * F k) - (H k * F k)ᴴ * Z k := by
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
        noncomm_ring
      have hassoc : (1 - (Z k)ᴴ * H k * Wbar k * binaryDiagMatrix (sel k)) *
          (1 - ((Z k)ᴴ * H k * Wbar k * binaryDiagMatrix (sel k))ᴴ) =
          (1 - (Z k)ᴴ * (H k * F k)) * (1 - ((H k * F k)ᴴ * Z k)) := by
        simp only [F, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc]
      dsimp only [F] at hring hq_exp
      rw [hassoc, hring, hq_exp]
    have hquad_tr : ∀ i : Fin K,
        (Γ k * ((Z k)ᴴ * (H k * F i) * (H k * F i)ᴴ * Z k)).trace =
          ((F i)ᴴ * ((H k)ᴴ * Z k * Γ k * (Z k)ᴴ * H k) * F i).trace := by
      intro i
      calc (Γ k * ((Z k)ᴴ * (H k * F i) * (H k * F i)ᴴ * Z k)).trace
          = ((Γ k * (Z k)ᴴ * H k * F i) * ((F i)ᴴ * (H k)ᴴ * Z k)).trace := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = (((F i)ᴴ * (H k)ᴴ * Z k) * (Γ k * (Z k)ᴴ * H k * F i)).trace :=
              Matrix.trace_mul_comm _ _
        _ = ((F i)ᴴ * ((H k)ᴴ * Z k * Γ k * (Z k)ᴴ * H k) * F i).trace := by
              simp only [Matrix.mul_assoc]
    have hlin1 : (Γ k * ((Z k)ᴴ * (H k * F k))).trace =
        star (((F k)ᴴ * ((H k)ᴴ * Z k * Γ k)).trace) := by
      have hconj : ((F k)ᴴ * ((H k)ᴴ * Z k * Γ k))ᴴ = Γ k * ((Z k)ᴴ * (H k * F k)) := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          (hΓ k).eq, Matrix.mul_assoc]
      rw [← hconj, Matrix.trace_conjTranspose]
    have hlin2 : (Γ k * ((H k * F k)ᴴ * Z k)).trace =
        ((F k)ᴴ * ((H k)ᴴ * Z k * Γ k)).trace := by
      calc (Γ k * ((H k * F k)ᴴ * Z k)).trace
          = (Γ k * ((F k)ᴴ * (H k)ᴴ * Z k)).trace := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = (((F k)ᴴ * (H k)ᴴ * Z k) * Γ k).trace := Matrix.trace_mul_comm _ _
        _ = ((F k)ᴴ * ((H k)ᴴ * Z k * Γ k)).trace := by simp only [Matrix.mul_assoc]
    rw [hE, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_add, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_add, Matrix.mul_sum, Matrix.trace_sum]
    simp_rw [hquad_tr]
    rw [hlin1, hlin2, Complex.sub_re, Complex.sub_re, Complex.add_re, Complex.re_sum,
      Complex.star_def, Complex.conj_re]
    ring
  have hsum_mse : ∑ k : Fin K, (Γ k * mseMatrix H Wbar sel σSq k (Z k)).trace.re =
      (∑ k : Fin K, (Γ k * (1 + (σSq : ℂ) • ((Z k)ᴴ * Z k))).trace.re) +
        (∑ k : Fin K, ∑ j : Fin mr, ((sel k j : ℕ) : ℝ) *
          (star (fun m ↦ Wbar k m j) ⬝ᵥ
            (channelWeightGram H Z Γ *ᵥ (fun m ↦ Wbar k m j))).re) -
        2 * (∑ k : Fin K, ∑ j : Fin mr, ((sel k j : ℕ) : ℝ) *
          (star (fun m ↦ Wbar k m j) ⬝ᵥ streamMatchedVec H Z Γ k j).re) := by
    simp_rw [hmse_exp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hswap : (∑ k : Fin K, ∑ i : Fin K,
        ((F i)ᴴ * ((H k)ᴴ * Z k * Γ k * (Z k)ᴴ * H k) * F i).trace.re) =
        ∑ k : Fin K, ∑ j : Fin mr, ((sel k j : ℕ) : ℝ) *
          (star (fun m ↦ Wbar k m j) ⬝ᵥ
            (channelWeightGram H Z Γ *ᵥ (fun m ↦ Wbar k m j))).re := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsum_gram : (∑ k : Fin K,
          ((F i)ᴴ * ((H k)ᴴ * Z k * Γ k * (Z k)ᴴ * H k) * F i).trace.re) =
          ((F i)ᴴ * channelWeightGram H Z Γ * F i).trace.re := by
        rw [channelWeightGram_def, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
      rw [hsum_gram]
      exact trace_conjTranspose_mul_quad_streamVec (Wbar i) (sel i) (channelWeightGram H Z Γ)
    have hlin_sum : (∑ k : Fin K, ((F k)ᴴ * ((H k)ᴴ * Z k * Γ k)).trace.re) =
        ∑ k : Fin K, ∑ j : Fin mr, ((sel k j : ℕ) : ℝ) *
          (star (fun m ↦ Wbar k m j) ⬝ᵥ streamMatchedVec H Z Γ k j).re := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      exact trace_conjTranspose_mul_streamVec (Wbar k) (sel k) ((H k)ᴴ * Z k * Γ k)
    rw [hswap, hlin_sum]
  have hhpc : (1 - β) * hardwarePower mt pRF pA (activeStreamCount sel) =
      ∑ k : Fin K, ∑ j : Fin mr,
        ((sel k j : ℕ) : ℝ) * ((1 - β) * (pRF + 2 * (mt : ℝ) * pA)) := by
    rw [hardwarePower_def, activeStreamCount_def]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [beamformerSubproblemObj_def, hsum_mse, hhpc]
  set c0 : ℝ := β * μ * (∑ k : Fin K, (Γ k * (1 + (σSq : ℂ) • ((Z k)ᴴ * Z k))).trace.re)
  set qSum : ℝ := ∑ k : Fin K, ∑ j : Fin mr, ((sel k j : ℕ) : ℝ) *
    (star (fun m ↦ Wbar k m j) ⬝ᵥ
      (channelWeightGram H Z Γ *ᵥ (fun m ↦ Wbar k m j))).re
  set lSum : ℝ := ∑ k : Fin K, ∑ j : Fin mr, ((sel k j : ℕ) : ℝ) *
    (star (fun m ↦ Wbar k m j) ⬝ᵥ streamMatchedVec H Z Γ k j).re
  have hcombine : β * μ * qSum - β * μ * (2 * lSum) +
      (∑ k : Fin K, ∑ j : Fin mr,
        ((sel k j : ℕ) : ℝ) * ((1 - β) * (pRF + 2 * (mt : ℝ) * pA))) =
      ∑ k : Fin K, ∑ j : Fin mr, ((sel k j : ℕ) : ℝ) *
        (β * μ *
          ((star (fun m ↦ Wbar k m j) ⬝ᵥ
              (channelWeightGram H Z Γ *ᵥ (fun m ↦ Wbar k m j))).re -
            2 * (star (fun m ↦ Wbar k m j) ⬝ᵥ streamMatchedVec H Z Γ k j).re) +
          (1 - β) * (pRF + 2 * (mt : ℝ) * pA)) := by
    dsimp only [qSum, lSum]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  calc β * μ *
      ((∑ k : Fin K, (Γ k * (1 + (σSq : ℂ) • ((Z k)ᴴ * Z k))).trace.re) + qSum - 2 * lSum) +
      (∑ k : Fin K, ∑ j : Fin mr,
        ((sel k j : ℕ) : ℝ) * ((1 - β) * (pRF + 2 * (mt : ℝ) * pA)))
      = c0 + (β * μ * qSum - β * μ * (2 * lSum) +
          (∑ k : Fin K, ∑ j : Fin mr,
            ((sel k j : ℕ) : ℝ) * ((1 - β) * (pRF + 2 * (mt : ℝ) * pA)))) := by
          dsimp only [c0]; ring
    _ = c0 + ∑ k : Fin K, ∑ j : Fin mr, ((sel k j : ℕ) : ℝ) *
          (β * μ *
            ((star (fun m ↦ Wbar k m j) ⬝ᵥ
                (channelWeightGram H Z Γ *ᵥ (fun m ↦ Wbar k m j))).re -
              2 * (star (fun m ↦ Wbar k m j) ⬝ᵥ streamMatchedVec H Z Γ k j).re) +
            (1 - β) * (pRF + 2 * (mt : ℝ) * pA)) := by rw [hcombine]

/-- Streamwise decomposition of the total transmit power constraint LHS in Eq. `(27b)`:
`∑_{k=1}^K ‖Wbar_k T_k‖_F^2 = ∑_{k=1}^K ∑_{j=1}^{M_r} T_k^{[j,j]} ‖w̄_{j,k}‖^2`. -/
theorem totalTransmitPower_mul_binaryDiagMatrix_eq_streamwise {K mt mr : ℕ}
    (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ) (sel : Fin K → Fin mr → Fin 2) :
    totalTransmitPower (fun k ↦ Wbar k * binaryDiagMatrix (sel k)) =
      ∑ k : Fin K, ∑ j : Fin mr, ((sel k j : ℕ) : ℝ) * (∑ m : Fin mt, ‖Wbar k m j‖ ^ 2) := by
  rw [totalTransmitPower_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
  simp only [Complex.normSq_eq_norm_sq, mul_binaryDiagMatrix_entry]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  generalize hx : sel k j = x
  fin_cases x <;> simp

end StreamwiseReformulation

/-! ### 2. Optimal Stream Beamformer `w̄_{j,k}^*(ξ)` (Eq. `(28)`) and Lagrangian Optimality -/

section OptimalBeamformer

/-- Regularized channel Gram matrix `ξ I_{M_t} + A` in Eq. `(28)`. -/
@[nolint defsWithUnderscore]
def shiftedChannelGram {mt : ℕ} (A : Matrix (Fin mt) (Fin mt) ℂ) (ξ : ℝ) :
    Matrix (Fin mt) (Fin mt) ℂ :=
  (ξ : ℂ) • (1 : Matrix (Fin mt) (Fin mt) ℂ) + A

theorem shiftedChannelGram_def {mt : ℕ} (A : Matrix (Fin mt) (Fin mt) ℂ) (ξ : ℝ) :
    shiftedChannelGram A ξ = (ξ : ℂ) • (1 : Matrix (Fin mt) (Fin mt) ℂ) + A := by rfl

/-- When `0 < ξ` and `A ⪰ 0`, `ξ I_{M_t} + A` is Hermitian positive definite. -/
theorem shiftedChannelGram_posDef {mt : ℕ} {A : Matrix (Fin mt) (Fin mt) ℂ}
    (hA : A.PosSemidef) {ξ : ℝ} (hξ : 0 < ξ) :
    (shiftedChannelGram A ξ).PosDef :=
  (Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr hξ)).add_posSemidef hA

/-- Closed-form optimal stream beamformer `w̄_{j,k}^*(ξ) = (ξ I_{M_t} + A)⁻¹ f_{j,k}` in
Eq. `(28)`. -/
@[nolint defsWithUnderscore]
def optimalStreamBeamformer {mt : ℕ} (A : Matrix (Fin mt) (Fin mt) ℂ)
    (f : Fin mt → ℂ) (ξ : ℝ) : Fin mt → ℂ :=
  (shiftedChannelGram A ξ)⁻¹ *ᵥ f

theorem optimalStreamBeamformer_def {mt : ℕ} (A : Matrix (Fin mt) (Fin mt) ℂ)
    (f : Fin mt → ℂ) (ξ : ℝ) :
    optimalStreamBeamformer A f ξ = (shiftedChannelGram A ξ)⁻¹ *ᵥ f := by rfl

@[simp]
theorem optimalStreamBeamformer_apply {mt : ℕ} (A : Matrix (Fin mt) (Fin mt) ℂ)
    (f : Fin mt → ℂ) (ξ : ℝ) (m : Fin mt) :
    optimalStreamBeamformer A f ξ m = ((shiftedChannelGram A ξ)⁻¹ *ᵥ f) m := by rfl

private lemma re_star_dot_smul_one_vec {mt : ℕ} (ξ : ℝ) (v : Fin mt → ℂ) :
    (star v ⬝ᵥ (((ξ : ℂ) • (1 : Matrix (Fin mt) (Fin mt) ℂ)) *ᵥ v)).re =
      ξ * ∑ m : Fin mt, ‖v m‖ ^ 2 := by
  have h1 : ∀ m : Fin mt,
      (star (v m) * (((ξ : ℂ) • (1 : Matrix (Fin mt) (Fin mt) ℂ)) *ᵥ v) m).re =
        ξ * ‖v m‖ ^ 2 := by
    intro m
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
    have hconj : star (v m) * v m = ((‖v m‖ ^ 2 : ℝ) : ℂ) := by
      rw [← starRingEnd_apply, Complex.conj_mul']
      norm_cast
    calc (star (v m) * ((ξ : ℂ) * v m)).re
        = ((ξ : ℂ) * (star (v m) * v m)).re := by ring_nf
      _ = ((ξ * ‖v m‖ ^ 2 : ℝ) : ℂ).re := by rw [hconj, Complex.ofReal_mul]
      _ = ξ * ‖v m‖ ^ 2 := Complex.ofReal_re _
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, h1, ← Finset.mul_sum]

private lemma re_star_dot_hermitian_symm {mt : ℕ} {B : Matrix (Fin mt) (Fin mt) ℂ}
    (hB : B.IsHermitian) (u v : Fin mt → ℂ) :
    (star u ⬝ᵥ (B *ᵥ v)).re = (star v ⬝ᵥ (B *ᵥ u)).re := by
  have h1 : star (star v ⬝ᵥ (B *ᵥ u)) = star (B *ᵥ u) ⬝ᵥ v := by
    simp only [dotProduct, star_sum, star_mul, Pi.star_apply, Complex.star_def, Complex.conj_conj,
      mul_comm]
  have hconj : star (star v ⬝ᵥ (B *ᵥ u)) = star u ⬝ᵥ (B *ᵥ v) := by
    calc star (star v ⬝ᵥ (B *ᵥ u))
        = star (B *ᵥ u) ⬝ᵥ v := h1
      _ = (star u ᵥ* Bᴴ) ⬝ᵥ v := by rw [Matrix.star_mulVec]
      _ = star u ⬝ᵥ (Bᴴ *ᵥ v) := (Matrix.dotProduct_mulVec (star u) Bᴴ v).symm
      _ = star u ⬝ᵥ (B *ᵥ v) := by rw [hB.eq]
  rw [← hconj, Complex.star_def, Complex.conj_re]

/-- **Streamwise Lagrangian optimality (Eq. `(28)`)**: for `0 < ξ` and `A ⪰ 0`,
`w^* = optimalStreamBeamformer A f ξ` globally minimizes the quadratic Lagrangian
`w ↦ Re(w^H A w) - 2 Re(w^H f) + ξ ‖w‖^2` over all `w : Fin mt → ℂ`. -/
theorem streamLagrangian_optimalStreamBeamformer_le {mt : ℕ}
    {A : Matrix (Fin mt) (Fin mt) ℂ} (hA : A.PosSemidef)
    (f : Fin mt → ℂ) {ξ : ℝ} (hξ : 0 < ξ) (w : Fin mt → ℂ) :
    let wstar := optimalStreamBeamformer A f ξ
    (star wstar ⬝ᵥ (A *ᵥ wstar)).re - 2 * (star wstar ⬝ᵥ f).re +
        ξ * (∑ m : Fin mt, ‖wstar m‖ ^ 2) ≤
      (star w ⬝ᵥ (A *ᵥ w)).re - 2 * (star w ⬝ᵥ f).re +
        ξ * (∑ m : Fin mt, ‖w m‖ ^ 2) := by
  dsimp only
  let B := shiftedChannelGram A ξ
  let wstar := optimalStreamBeamformer A f ξ
  have hB : B.PosDef := shiftedChannelGram_posDef hA hξ
  have hB_unit : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit
  have hBw : B *ᵥ wstar = f := by
    dsimp only [wstar, optimalStreamBeamformer]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hB_unit, Matrix.one_mulVec]
  have hL_eq : ∀ u : Fin mt → ℂ,
      (star u ⬝ᵥ (A *ᵥ u)).re - 2 * (star u ⬝ᵥ f).re + ξ * (∑ m : Fin mt, ‖u m‖ ^ 2) =
        (star u ⬝ᵥ (B *ᵥ u)).re - 2 * (star u ⬝ᵥ f).re := by
    intro u
    have hBu : (star u ⬝ᵥ (B *ᵥ u)).re =
        ξ * (∑ m : Fin mt, ‖u m‖ ^ 2) + (star u ⬝ᵥ (A *ᵥ u)).re := by
      dsimp only [B]
      rw [shiftedChannelGram_def, Matrix.add_mulVec, dotProduct_add, Complex.add_re,
        re_star_dot_smul_one_vec]
    linarith
  let d : Fin mt → ℂ := w - wstar
  have hw_split : w = wstar + d := (add_sub_cancel wstar w).symm
  have hquad : (star (wstar + d) ⬝ᵥ (B *ᵥ (wstar + d))).re =
      (star wstar ⬝ᵥ (B *ᵥ wstar)).re + 2 * (star d ⬝ᵥ f).re +
        (star d ⬝ᵥ (B *ᵥ d)).re := by
    have hlin : star (wstar + d) ⬝ᵥ (B *ᵥ (wstar + d)) =
        star wstar ⬝ᵥ (B *ᵥ wstar) + star wstar ⬝ᵥ (B *ᵥ d) +
          star d ⬝ᵥ (B *ᵥ wstar) + star d ⬝ᵥ (B *ᵥ d) := by
      rw [star_add, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
      ring
    rw [hlin, Complex.add_re, Complex.add_re, Complex.add_re,
      re_star_dot_hermitian_symm hB.isHermitian wstar d, hBw]
    ring
  have hf_add : (star (wstar + d) ⬝ᵥ f).re =
      (star wstar ⬝ᵥ f).re + (star d ⬝ᵥ f).re := by
    rw [star_add, add_dotProduct, Complex.add_re]
  rw [hL_eq wstar, hL_eq w, hw_split, hquad, hf_add]
  have hd_nonneg : 0 ≤ (star d ⬝ᵥ (B *ᵥ d)).re := by
    have h := Complex.nonneg_iff.mp (hB.posSemidef.dotProduct_mulVec_nonneg d)
    exact h.1
  linarith

end OptimalBeamformer

/-! ### 3. EVD Diagonalization (Eqs. `(29)`–`(30)`) and Stream Contribution `C_{j,k}` -/

section EVDDiagonalization

/-- EVD modal energy `x_{i,j,k} = ‖(G^H f_{j,k})_i‖^2 = (G^H f_{j,k} f_{j,k}^H G)^{[i,i]}.re`
defined in `L344`. -/
@[nolint defsWithUnderscore]
def evdProjEnergy {mt : ℕ} (G : Matrix (Fin mt) (Fin mt) ℂ) (f : Fin mt → ℂ)
    (i : Fin mt) : ℝ :=
  ‖(Gᴴ *ᵥ f) i‖ ^ 2

theorem evdProjEnergy_def {mt : ℕ} (G : Matrix (Fin mt) (Fin mt) ℂ) (f : Fin mt → ℂ)
    (i : Fin mt) :
    evdProjEnergy G f i = ‖(Gᴴ *ᵥ f) i‖ ^ 2 := by rfl

@[simp]
theorem evdProjEnergy_apply {mt : ℕ} (G : Matrix (Fin mt) (Fin mt) ℂ) (f : Fin mt → ℂ)
    (i : Fin mt) :
    evdProjEnergy G f i = ‖(Gᴴ *ᵥ f) i‖ ^ 2 := by rfl

theorem evdProjEnergy_nonneg {mt : ℕ} (G : Matrix (Fin mt) (Fin mt) ℂ) (f : Fin mt → ℂ)
    (i : Fin mt) :
    0 ≤ evdProjEnergy G f i :=
  sq_nonneg _

private lemma shiftedChannelGram_inv_eq_evd {mt : ℕ}
    {A : Matrix (Fin mt) (Fin mt) ℂ} (hA : A.PosSemidef) {ξ : ℝ} (hξ : 0 < ξ) :
    let hAh := hA.isHermitian
    let G : Matrix (Fin mt) (Fin mt) ℂ := hAh.eigenvectorUnitary
    let J : Fin mt → ℝ := hAh.eigenvalues
    (shiftedChannelGram A ξ)⁻¹ =
      G * Matrix.diagonal (fun i ↦ (((J i + ξ)⁻¹ : ℝ) : ℂ)) * Gᴴ := by
  dsimp only
  let hAh := hA.isHermitian
  let G : Matrix (Fin mt) (Fin mt) ℂ := hAh.eigenvectorUnitary
  let J : Fin mt → ℝ := hAh.eigenvalues
  have hGGh : G * Gᴴ = 1 := Unitary.coe_mul_star_self _
  have hGhG : Gᴴ * G = 1 := Unitary.coe_star_mul_self _
  have hA_spec : A = G * Matrix.diagonal (RCLike.ofReal ∘ J) * Gᴴ := by
    simpa [G, J, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hAh.spectral_theorem
  have hB_spec : shiftedChannelGram A ξ =
      G * Matrix.diagonal (fun i ↦ ((J i + ξ : ℝ) : ℂ)) * Gᴴ := by
    rw [shiftedChannelGram_def, hA_spec]
    have hd : Matrix.diagonal (fun _ : Fin mt ↦ ((ξ : ℝ) : ℂ)) =
        (ξ : ℂ) • (1 : Matrix (Fin mt) (Fin mt) ℂ) := by
      ext i j
      simp [Matrix.diagonal_apply, Matrix.one_apply]
    have h1 : (ξ : ℂ) • (1 : Matrix (Fin mt) (Fin mt) ℂ) =
        G * Matrix.diagonal (fun _ ↦ ((ξ : ℝ) : ℂ)) * Gᴴ := by
      rw [hd]
      calc (ξ : ℂ) • (1 : Matrix (Fin mt) (Fin mt) ℂ)
          = (ξ : ℂ) • (G * 1 * Gᴴ) := by rw [Matrix.mul_one, hGGh]
        _ = G * ((ξ : ℂ) • 1) * Gᴴ := by simp only [Matrix.mul_smul, Matrix.smul_mul]
    rw [h1, ← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]
    congr 2; ext i; simp [add_comm]
  refine Matrix.inv_eq_left_inv ?_
  rw [hB_spec]
  calc (G * Matrix.diagonal (fun i ↦ (((J i + ξ)⁻¹ : ℝ) : ℂ)) * Gᴴ) *
        (G * Matrix.diagonal (fun i ↦ ((J i + ξ : ℝ) : ℂ)) * Gᴴ)
      = G * (Matrix.diagonal (fun i ↦ (((J i + ξ)⁻¹ : ℝ) : ℂ)) * (Gᴴ * G) *
          Matrix.diagonal (fun i ↦ ((J i + ξ : ℝ) : ℂ))) * Gᴴ := by
          simp only [Matrix.mul_assoc]
    _ = G * (Matrix.diagonal (fun i ↦ (((J i + ξ)⁻¹ : ℝ) : ℂ)) *
          Matrix.diagonal (fun i ↦ ((J i + ξ : ℝ) : ℂ))) * Gᴴ := by
          rw [hGhG, Matrix.mul_one]
    _ = G * 1 * Gᴴ := by
          rw [Matrix.diagonal_mul_diagonal]
          have hdiag1 : Matrix.diagonal (fun i : Fin mt ↦
              (((J i + ξ)⁻¹ : ℝ) : ℂ) * ((J i + ξ : ℝ) : ℂ)) = 1 := by
            rw [← Matrix.diagonal_one]
            congr 1; ext i
            have hpos : 0 < J i + ξ := add_pos_of_nonneg_of_pos (hA.eigenvalues_nonneg i) hξ
            rw [← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]
          rw [hdiag1]
    _ = 1 := by rw [Matrix.mul_one, hGGh]

private lemma unitary_sum_norm_sq {mt : ℕ} {G : Matrix (Fin mt) (Fin mt) ℂ}
    (hGhG : Gᴴ * G = 1) (u : Fin mt → ℂ) :
    ∑ m : Fin mt, ‖(G *ᵥ u) m‖ ^ 2 = ∑ i : Fin mt, ‖u i‖ ^ 2 := by
  have h1 : ∀ v : Fin mt → ℂ, (star v ⬝ᵥ v).re = ∑ i : Fin mt, ‖v i‖ ^ 2 := by
    intro v
    have hitem : ∀ i : Fin mt, (star (v i) * v i).re = ‖v i‖ ^ 2 := by
      intro i
      rw [← starRingEnd_apply, Complex.conj_mul']
      norm_cast
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, hitem]
  have hquad : star (G *ᵥ u) ⬝ᵥ (G *ᵥ u) = star u ⬝ᵥ u := by
    calc star (G *ᵥ u) ⬝ᵥ (G *ᵥ u)
        = (star u ᵥ* Gᴴ) ⬝ᵥ (G *ᵥ u) := by rw [Matrix.star_mulVec]
      _ = star u ⬝ᵥ (Gᴴ *ᵥ (G *ᵥ u)) := (Matrix.dotProduct_mulVec (star u) Gᴴ (G *ᵥ u)).symm
      _ = star u ⬝ᵥ ((Gᴴ * G) *ᵥ u) := by rw [Matrix.mulVec_mulVec]
      _ = star u ⬝ᵥ u := by rw [hGhG, Matrix.one_mulVec]
  rw [← h1 (G *ᵥ u), hquad, h1 u]

/-- **EVD stream power identity (Eq. `(29)`)**: for `0 < ξ`,
`‖w̄_{j,k}^*(ξ)‖^2 = ∑_{i=1}^{M_t} x_{i,j,k} / (J^{[i,i]} + ξ)^2`. -/
theorem norm_sq_optimalStreamBeamformer_eq_evd {mt : ℕ}
    {A : Matrix (Fin mt) (Fin mt) ℂ} (hA : A.PosSemidef)
    (f : Fin mt → ℂ) {ξ : ℝ} (hξ : 0 < ξ) :
    let hAh := hA.isHermitian
    let G : Matrix (Fin mt) (Fin mt) ℂ := hAh.eigenvectorUnitary
    let J : Fin mt → ℝ := hAh.eigenvalues
    ∑ m : Fin mt, ‖optimalStreamBeamformer A f ξ m‖ ^ 2 =
      ∑ i : Fin mt, evdProjEnergy G f i / (J i + ξ) ^ 2 := by
  dsimp only
  let hAh := hA.isHermitian
  let G : Matrix (Fin mt) (Fin mt) ℂ := hAh.eigenvectorUnitary
  let J : Fin mt → ℝ := hAh.eigenvalues
  have hGhG : Gᴴ * G = 1 := Unitary.coe_star_mul_self _
  let Dinv := Matrix.diagonal (fun i : Fin mt ↦ (((J i + ξ)⁻¹ : ℝ) : ℂ))
  have hw : optimalStreamBeamformer A f ξ = G *ᵥ (Dinv *ᵥ (Gᴴ *ᵥ f)) := by
    rw [optimalStreamBeamformer_def, shiftedChannelGram_inv_eq_evd hA hξ]
    dsimp only [G, J]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [hw, unitary_sum_norm_sq hGhG]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpos : 0 < J i + ξ := add_pos_of_nonneg_of_pos (hA.eigenvalues_nonneg i) hξ
  simp only [Dinv, Matrix.mulVec_diagonal, evdProjEnergy_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
  rw [mul_pow, inv_pow, div_eq_inv_mul, mul_comm]

/-- **EVD stream quadratic-linear objective identity (Eq. `(30)`)**: for `0 < ξ`,
`Re(w^{*H} A w^*) - 2 Re(w^{*H} f)` equals
`- ∑_{i=1}^{M_t} x_{i,j,k} (J^{[i,i]} + 2ξ) / (J^{[i,i]} + ξ)^2`. -/
theorem quadratic_sub_two_re_optimalStreamBeamformer_eq_evd {mt : ℕ}
    {A : Matrix (Fin mt) (Fin mt) ℂ} (hA : A.PosSemidef)
    (f : Fin mt → ℂ) {ξ : ℝ} (hξ : 0 < ξ) :
    let hAh := hA.isHermitian
    let G : Matrix (Fin mt) (Fin mt) ℂ := hAh.eigenvectorUnitary
    let J : Fin mt → ℝ := hAh.eigenvalues
    let wstar := optimalStreamBeamformer A f ξ
    (star wstar ⬝ᵥ (A *ᵥ wstar)).re - 2 * (star wstar ⬝ᵥ f).re =
      - ∑ i : Fin mt, evdProjEnergy G f i * (J i + 2 * ξ) / (J i + ξ) ^ 2 := by
  dsimp only
  let hAh := hA.isHermitian
  let G : Matrix (Fin mt) (Fin mt) ℂ := hAh.eigenvectorUnitary
  let J : Fin mt → ℝ := hAh.eigenvalues
  have hGhG : Gᴴ * G = 1 := Unitary.coe_star_mul_self _
  have hA_spec : A = G * Matrix.diagonal (RCLike.ofReal ∘ J) * Gᴴ := by
    simpa [G, J, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hAh.spectral_theorem
  let Dinv := Matrix.diagonal (fun i : Fin mt ↦ (((J i + ξ)⁻¹ : ℝ) : ℂ))
  let g : Fin mt → ℂ := Gᴴ *ᵥ f
  let u : Fin mt → ℂ := Dinv *ᵥ g
  have hw : optimalStreamBeamformer A f ξ = G *ᵥ u := by
    rw [optimalStreamBeamformer_def, shiftedChannelGram_inv_eq_evd hA hξ]
    dsimp only [G, J]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hquad_term : (star (G *ᵥ u) ⬝ᵥ (A *ᵥ (G *ᵥ u))).re =
      ∑ i : Fin mt, evdProjEnergy G f i * J i / (J i + ξ) ^ 2 := by
    have hAGu : A *ᵥ (G *ᵥ u) = G *ᵥ (Matrix.diagonal (RCLike.ofReal ∘ J) *ᵥ u) := by
      rw [hA_spec]
      calc (G * Matrix.diagonal (RCLike.ofReal ∘ J) * Gᴴ) *ᵥ (G *ᵥ u)
          = ((G * Matrix.diagonal (RCLike.ofReal ∘ J) * Gᴴ) * G) *ᵥ u :=
              Matrix.mulVec_mulVec _ _ _
        _ = (G * Matrix.diagonal (RCLike.ofReal ∘ J) * (Gᴴ * G)) *ᵥ u := by
              simp only [Matrix.mul_assoc]
        _ = (G * Matrix.diagonal (RCLike.ofReal ∘ J)) *ᵥ u := by
              rw [hGhG, Matrix.mul_one]
        _ = G *ᵥ (Matrix.diagonal (RCLike.ofReal ∘ J) *ᵥ u) :=
              (Matrix.mulVec_mulVec _ _ _).symm
    have hdot : star (G *ᵥ u) ⬝ᵥ (A *ᵥ (G *ᵥ u)) =
        star u ⬝ᵥ (Matrix.diagonal (RCLike.ofReal ∘ J) *ᵥ u) := by
      rw [hAGu]
      calc star (G *ᵥ u) ⬝ᵥ (G *ᵥ (Matrix.diagonal (RCLike.ofReal ∘ J) *ᵥ u))
          = (star u ᵥ* Gᴴ) ⬝ᵥ (G *ᵥ (Matrix.diagonal (RCLike.ofReal ∘ J) *ᵥ u)) := by
              rw [Matrix.star_mulVec]
        _ = star u ⬝ᵥ (Gᴴ *ᵥ (G *ᵥ (Matrix.diagonal (RCLike.ofReal ∘ J) *ᵥ u))) :=
              (Matrix.dotProduct_mulVec _ _ _).symm
        _ = star u ⬝ᵥ ((Gᴴ * G) *ᵥ (Matrix.diagonal (RCLike.ofReal ∘ J) *ᵥ u)) := by
              rw [Matrix.mulVec_mulVec]
        _ = star u ⬝ᵥ (Matrix.diagonal (RCLike.ofReal ∘ J) *ᵥ u) := by
              rw [hGhG, Matrix.one_mulVec]
    rw [hdot, dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hui : u i = (((J i + ξ)⁻¹ : ℝ) : ℂ) * g i := by
      simp [u, Dinv, Matrix.mulVec_diagonal]
    have hconj : star (g i) * g i = ((evdProjEnergy G f i : ℝ) : ℂ) := by
      rw [evdProjEnergy_apply, ← starRingEnd_apply, Complex.conj_mul']
      norm_cast
    have hstar_real : star (((J i + ξ)⁻¹ : ℝ) : ℂ) = (((J i + ξ)⁻¹ : ℝ) : ℂ) := by simp
    simp only [Pi.star_apply, Matrix.mulVec_diagonal, Function.comp_apply,
      RCLike.ofReal_eq_complex_ofReal, hui, star_mul, hstar_real]
    have halg : (star (g i) * (((J i + ξ)⁻¹ : ℝ) : ℂ)) *
        (((J i : ℝ) : ℂ) * ((((J i + ξ)⁻¹ : ℝ) : ℂ) * g i)) =
        ((evdProjEnergy G f i * J i / (J i + ξ) ^ 2 : ℝ) : ℂ) := by
      calc (star (g i) * (((J i + ξ)⁻¹ : ℝ) : ℂ)) *
            (((J i : ℝ) : ℂ) * ((((J i + ξ)⁻¹ : ℝ) : ℂ) * g i))
          = (star (g i) * g i) * ((J i : ℝ) : ℂ) *
              ((((J i + ξ)⁻¹ : ℝ) : ℂ) * (((J i + ξ)⁻¹ : ℝ) : ℂ)) := by ring
        _ = ((evdProjEnergy G f i : ℝ) : ℂ) * ((J i : ℝ) : ℂ) *
              ((((J i + ξ)⁻¹ * (J i + ξ)⁻¹ : ℝ)) : ℂ) := by rw [hconj, Complex.ofReal_mul]
        _ = ((evdProjEnergy G f i * J i / (J i + ξ) ^ 2 : ℝ) : ℂ) := by
              rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, div_eq_mul_inv, sq, mul_inv]
    rw [halg, Complex.ofReal_re]
  have hlin_term : (star (G *ᵥ u) ⬝ᵥ f).re =
      ∑ i : Fin mt, evdProjEnergy G f i / (J i + ξ) := by
    have hdot : star (G *ᵥ u) ⬝ᵥ f = star u ⬝ᵥ g := by
      calc star (G *ᵥ u) ⬝ᵥ f
          = (star u ᵥ* Gᴴ) ⬝ᵥ f := by rw [Matrix.star_mulVec]
        _ = star u ⬝ᵥ (Gᴴ *ᵥ f) := (Matrix.dotProduct_mulVec (star u) Gᴴ f).symm
        _ = star u ⬝ᵥ g := by rfl
    rw [hdot, dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hui : u i = (((J i + ξ)⁻¹ : ℝ) : ℂ) * g i := by
      simp [u, Dinv, Matrix.mulVec_diagonal]
    have hconj : star (g i) * g i = ((evdProjEnergy G f i : ℝ) : ℂ) := by
      rw [evdProjEnergy_apply, ← starRingEnd_apply, Complex.conj_mul']
      norm_cast
    have hstar_real : star (((J i + ξ)⁻¹ : ℝ) : ℂ) = (((J i + ξ)⁻¹ : ℝ) : ℂ) := by simp
    simp only [Pi.star_apply, hui, star_mul, hstar_real]
    have halg : (star (g i) * (((J i + ξ)⁻¹ : ℝ) : ℂ)) * g i =
        ((evdProjEnergy G f i / (J i + ξ) : ℝ) : ℂ) := by
      calc (star (g i) * (((J i + ξ)⁻¹ : ℝ) : ℂ)) * g i
          = (star (g i) * g i) * (((J i + ξ)⁻¹ : ℝ) : ℂ) := by ring
        _ = ((evdProjEnergy G f i : ℝ) : ℂ) * (((J i + ξ)⁻¹ : ℝ) : ℂ) := by rw [hconj]
        _ = ((evdProjEnergy G f i / (J i + ξ) : ℝ) : ℂ) := by
              rw [← Complex.ofReal_mul, div_eq_mul_inv]
    rw [halg, Complex.ofReal_re]
  rw [hw, hquad_term, hlin_term, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  dsimp only [G, J]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpos : 0 < hAh.eigenvalues i + ξ := add_pos_of_nonneg_of_pos (hA.eigenvalues_nonneg i) hξ
  field_simp [hpos.ne']
  ring

/-- Stream contribution
`C_{j,k}(ξ) = - ∑_{i=1}^{M_t} x_{i,j,k} (J^{[i,i]} + 2ξ) / (J^{[i,i]} + ξ)^2` appearing in
Eq. `(31)` (`L359`). -/
@[nolint defsWithUnderscore]
def streamContribution {mt : ℕ} (J : Fin mt → ℝ) (x : Fin mt → ℝ) (ξ : ℝ) : ℝ :=
  - ∑ i : Fin mt, x i * (J i + 2 * ξ) / (J i + ξ) ^ 2

theorem streamContribution_def {mt : ℕ} (J : Fin mt → ℝ) (x : Fin mt → ℝ) (ξ : ℝ) :
    streamContribution J x ξ = - ∑ i : Fin mt, x i * (J i + 2 * ξ) / (J i + ξ) ^ 2 := by rfl

/-- When `0 < ξ`, `0 ≤ J i`, and `0 ≤ x i`, the stream contribution `C_{j,k}(ξ)` is
nonpositive. -/
theorem streamContribution_nonpos {mt : ℕ} {J x : Fin mt → ℝ} {ξ : ℝ}
    (hξ : 0 < ξ) (hJ : ∀ i : Fin mt, 0 ≤ J i) (hx : ∀ i : Fin mt, 0 ≤ x i) :
    streamContribution J x ξ ≤ 0 := by
  rw [streamContribution_def, neg_nonpos]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hJi := hJ i
  have hxi := hx i
  positivity

end EVDDiagonalization

end Papers.arxiv_2312_15757
