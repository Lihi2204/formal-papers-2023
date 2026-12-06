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

public import Papers.arxiv_2312_15757.DiscretePLIPenalty

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# PLI Subproblems `(P3.3)`–`(P3.4)` and Optimal Stream Beamformer (Eq. `(39)`)

This module formalizes the Block 2 `(Wbar_k, T_k)` minimization subproblems `(P3.3)`–`(P3.4)`,
the exact streamwise surrogate decomposition, and the closed-form optimal stream beamformer
`w̄_{j,k}^*(ξ)` from Section 4.B.2 (Eqs. `(37a)`–`(39)`, `L457`–`484`) of
Zhang–Liu–Wang–Chen–Quek, *"Dynamic MIMO Architecture Design for Near-Field Communications"*
(`arXiv:2312.15757v1`). All results are proved under standard Lean axioms.

## Main declarations

- **Penalty-augmented Gram matrix & matched vector (`(38a)`, `L481`)**: `pliPenaltyGram`,
  `pliPenaltyGram_posDef`, `pliMatchedVec`, `pliSubproblemP34Obj`,
  `pliSurrogateObj_eq_sub_pliSubproblemP34Obj`.
- **Optimal PLI stream beamformer (Eq. `(39)`)**: `pliOptimalStreamBeamformer`,
  `pliStreamLagrangian_optimalStreamBeamformer_le`.

## Source correspondence

- `NF_MIIMO.tex` (`arXiv:2312.15757v1`, Section 4.B.2):
  - Subproblems `(P3.3)`–`(P3.4)` and penalty Gram decomposition (`(37a)`–`(38a)`, `L460`–`481`):
    `pliPenaltyGram`, `pliMatchedVec`, `pliSubproblemP34Obj`,
    `pliSurrogateObj_eq_sub_pliSubproblemP34Obj`.
  - Optimal PLI stream beamformer `w̄_{j,k}^*(ξ)` (`(39)`, `L482`–`484`):
    `pliOptimalStreamBeamformer`, `pliStreamLagrangian_optimalStreamBeamformer_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_2312_15757

open Complex Matrix Real
open scoped ComplexOrder MatrixOrder Matrix.Norms.Frobenius

/-! ### 1. Subproblems `(P3.3)`–`(P3.4)` and Streamwise Surrogate Decomposition -/

section PliSubproblemP34

/-- Penalty-augmented channel Gram matrix `(1 / (2ϱ)) I_{M_t} + A_W` appearing in Eqs. `(38a)`
and `(39)`. -/
@[nolint defsWithUnderscore]
def pliPenaltyGram {mt : ℕ} (A_W : Matrix (Fin mt) (Fin mt) ℂ) (ϱ : ℝ) :
    Matrix (Fin mt) (Fin mt) ℂ :=
  ((1 / (2 * ϱ) : ℝ) : ℂ) • (1 : Matrix (Fin mt) (Fin mt) ℂ) + A_W

theorem pliPenaltyGram_def {mt : ℕ} (A_W : Matrix (Fin mt) (Fin mt) ℂ) (ϱ : ℝ) :
    pliPenaltyGram A_W ϱ =
      ((1 / (2 * ϱ) : ℝ) : ℂ) • (1 : Matrix (Fin mt) (Fin mt) ℂ) + A_W := by rfl

/-- When `0 < ϱ` and `A_W ⪰ 0`, `(1 / (2ϱ)) I_{M_t} + A_W` is Hermitian positive definite. -/
theorem pliPenaltyGram_posDef {mt : ℕ} {A_W : Matrix (Fin mt) (Fin mt) ℂ}
    (hA : A_W.PosSemidef) {ϱ : ℝ} (hϱ : 0 < ϱ) :
    (pliPenaltyGram A_W ϱ).PosDef :=
  (Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr (by positivity))).add_posSemidef hA

/-- Penalty-augmented matched vector `m_{j,k} = (H_k^H Z_k Γ_k)_{:,j} + (1 / (2ϱ)) (P W_k)_{:,j}`
defined in `L481`. -/
@[nolint defsWithUnderscore]
def pliMatchedVec {K mr mt Ts : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (Z Γ : Fin K → Matrix (Fin mr) (Fin mr) ℂ)
    (P : Matrix (Fin mt) (Fin Ts) ℂ)
    (W : Fin K → Matrix (Fin Ts) (Fin mr) ℂ)
    (ϱ : ℝ) (k : Fin K) (j : Fin mr) : Fin mt → ℂ :=
  (fun m ↦ ((H k)ᴴ * Z k * Γ k) m j) +
    ((1 / (2 * ϱ) : ℝ) : ℂ) • (fun m ↦ (P * W k) m j)

theorem pliMatchedVec_def {K mr mt Ts : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (Z Γ : Fin K → Matrix (Fin mr) (Fin mr) ℂ)
    (P : Matrix (Fin mt) (Fin Ts) ℂ)
    (W : Fin K → Matrix (Fin Ts) (Fin mr) ℂ)
    (ϱ : ℝ) (k : Fin K) (j : Fin mr) :
    pliMatchedVec H Z Γ P W ϱ k j =
      (fun m ↦ ((H k)ᴴ * Z k * Γ k) m j) +
        ((1 / (2 * ϱ) : ℝ) : ℂ) • (fun m ↦ (P * W k) m j) := by rfl

@[simp]
theorem pliMatchedVec_apply {K mr mt Ts : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (Z Γ : Fin K → Matrix (Fin mr) (Fin mr) ℂ)
    (P : Matrix (Fin mt) (Fin Ts) ℂ)
    (W : Fin K → Matrix (Fin Ts) (Fin mr) ℂ)
    (ϱ : ℝ) (k : Fin K) (j : Fin mr) (m : Fin mt) :
    pliMatchedVec H Z Γ P W ϱ k j m =
      ((H k)ᴴ * Z k * Γ k) m j + ((1 / (2 * ϱ) : ℝ) : ℂ) * (P * W k) m j := by rfl

/-- Streamwise minimization objective of subproblem `(P3.4)` in Eq. `(38a)`. -/
@[nolint defsWithUnderscore]
def pliSubproblemP34Obj {K mr mt Ts : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ)
    (Γ Z : Fin K → Matrix (Fin mr) (Fin mr) ℂ)
    (sel : Fin K → Fin mr → Fin 2)
    (P : Matrix (Fin mt) (Fin Ts) ℂ)
    (W : Fin K → Matrix (Fin Ts) (Fin mr) ℂ)
    (μ β pRF pA ϱ : ℝ) : ℝ :=
  let A_W := ∑ i : Fin K, (H i)ᴴ * Z i * Γ i * (Z i)ᴴ * H i
  ∑ k : Fin K, ∑ j : Fin mr, ((sel k j : ℕ) : ℝ) *
    (β * μ *
      ((star (fun m ↦ Wbar k m j) ⬝ᵥ
          (pliPenaltyGram A_W ϱ *ᵥ (fun m ↦ Wbar k m j))).re -
        2 * (star (fun m ↦ Wbar k m j) ⬝ᵥ pliMatchedVec H Z Γ P W ϱ k j).re) +
      (1 - β) * (pRF + 2 * (mt : ℝ) * pA))

theorem pliSubproblemP34Obj_def {K mr mt Ts : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ)
    (Γ Z : Fin K → Matrix (Fin mr) (Fin mr) ℂ)
    (sel : Fin K → Fin mr → Fin 2)
    (P : Matrix (Fin mt) (Fin Ts) ℂ)
    (W : Fin K → Matrix (Fin Ts) (Fin mr) ℂ)
    (μ β pRF pA ϱ : ℝ) :
    pliSubproblemP34Obj H Wbar Γ Z sel P W μ β pRF pA ϱ =
      let A_W := ∑ i : Fin K, (H i)ᴴ * Z i * Γ i * (Z i)ᴴ * H i
      ∑ k : Fin K, ∑ j : Fin mr, ((sel k j : ℕ) : ℝ) *
        (β * μ *
          ((star (fun m ↦ Wbar k m j) ⬝ᵥ
              (pliPenaltyGram A_W ϱ *ᵥ (fun m ↦ Wbar k m j))).re -
            2 * (star (fun m ↦ Wbar k m j) ⬝ᵥ pliMatchedVec H Z Γ P W ϱ k j).re) +
          (1 - β) * (pRF + 2 * (mt : ℝ) * pA)) := by rfl

private lemma mul_binaryDiagMatrix_entry_p34 {mt mr : ℕ} (W : Matrix (Fin mt) (Fin mr) ℂ)
    (sel : Fin mr → Fin 2) (m : Fin mt) (j : Fin mr) :
    (W * binaryDiagMatrix sel) m j = W m j * ((sel j : ℕ) : ℂ) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [binaryDiagMatrix_apply_same]
  · intro c _ hcj; rw [binaryDiagMatrix_apply_ne sel hcj, mul_zero]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

private lemma trace_conjTranspose_mul_streamVec_pli {mt mr : ℕ}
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
    rw [Matrix.conjTranspose_apply, mul_binaryDiagMatrix_entry_p34, star_mul]
    have hstar : star ((sel j : ℕ) : ℂ) = (((sel j : ℕ) : ℝ) : ℂ) := by
      generalize hx : sel j = x; fin_cases x <;> simp
    rw [hstar]; ring
  rw [htr, Complex.re_sum]
  exact Finset.sum_congr rfl fun j _ ↦ Complex.re_ofReal_mul _ _

private lemma trace_conjTranspose_mul_quad_streamVec_pli {mt mr : ℕ}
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
    rw [Matrix.mul_apply]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
    rw [mul_binaryDiagMatrix_entry_p34, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    rw [Matrix.conjTranspose_apply, mul_binaryDiagMatrix_entry_p34, star_mul]
    have hsq : star ((sel j : ℕ) : ℂ) * ((sel j : ℕ) : ℂ) = (((sel j : ℕ) : ℝ) : ℂ) := by
      generalize hx : sel j = x; fin_cases x <;> simp
    calc (star ((sel j : ℕ) : ℂ) * star (W m₁ j)) * A m₁ m₂ * (W m₂ j * ((sel j : ℕ) : ℂ))
        = (star ((sel j : ℕ) : ℂ) * ((sel j : ℕ) : ℂ)) *
            (star (W m₁ j) * (A m₁ m₂ * W m₂ j)) := by ring
      _ = (((sel j : ℕ) : ℝ) : ℂ) * (star (W m₁ j) * (A m₁ m₂ * W m₂ j)) := by rw [hsq]
  rw [htr, Complex.re_sum]
  exact Finset.sum_congr rfl fun j _ ↦ Complex.re_ofReal_mul _ _

private lemma re_star_dot_smul_one_vec_pli {mt : ℕ} (c : ℝ) (v : Fin mt → ℂ) :
    (star v ⬝ᵥ (((c : ℂ) • (1 : Matrix (Fin mt) (Fin mt) ℂ)) *ᵥ v)).re =
      c * ∑ m : Fin mt, ‖v m‖ ^ 2 := by
  have h1 : ∀ m : Fin mt,
      (star (v m) * (((c : ℂ) • (1 : Matrix (Fin mt) (Fin mt) ℂ)) *ᵥ v) m).re =
        c * ‖v m‖ ^ 2 := by
    intro m
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
    have hconj : star (v m) * v m = ((‖v m‖ ^ 2 : ℝ) : ℂ) := by
      rw [← starRingEnd_apply, Complex.conj_mul']; norm_cast
    calc (star (v m) * ((c : ℂ) * v m)).re = ((c : ℂ) * (star (v m) * v m)).re := by ring_nf
      _ = ((c * ‖v m‖ ^ 2 : ℝ) : ℂ).re := by rw [hconj, Complex.ofReal_mul]
      _ = c * ‖v m‖ ^ 2 := Complex.ofReal_re _
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, h1, ← Finset.mul_sum]

private lemma norm_sub_sq_expand_vec {mt : ℕ} (u v : Fin mt → ℂ) :
    (∑ m : Fin mt, ‖u m - v m‖ ^ 2) =
      (∑ m : Fin mt, ‖u m‖ ^ 2) - 2 * (star u ⬝ᵥ v).re + (∑ m : Fin mt, ‖v m‖ ^ 2) := by
  have hitem : ∀ m : Fin mt,
      ‖u m - v m‖ ^ 2 = ‖u m‖ ^ 2 - 2 * (star (u m) * v m).re + ‖v m‖ ^ 2 := by
    intro m
    rw [sub_eq_add_neg, norm_add_sq (𝕜 := ℂ), norm_neg, RCLike.inner_apply', starRingEnd_apply,
      mul_neg, RCLike.re_eq_complex_re, Complex.neg_re]
    ring
  simp only [hitem, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, dotProduct,
    Pi.star_apply, Complex.re_sum]

/-- **Exact streamwise decomposition of `pliSurrogateObj` (Eqs. `(37a)`–`(38a)`)**: when each
weight matrix `Γ_k` is Hermitian, `pliSurrogateObj` equals the `(Wbar, sel)`-independent log-det
offset minus `pliSubproblemP34Obj` and the baseband penalty norm term. -/
theorem pliSurrogateObj_eq_sub_pliSubproblemP34Obj {K mr mt Ts : ℕ}
    (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ)
    (Γ Z : Fin K → Matrix (Fin mr) (Fin mr) ℂ)
    (hΓ : ∀ k : Fin K, (Γ k).IsHermitian)
    (sel : Fin K → Fin mr → Fin 2)
    (P : Matrix (Fin mt) (Fin Ts) ℂ)
    (W : Fin K → Matrix (Fin Ts) (Fin mr) ℂ)
    (σSq μ β pRF pA ϱ : ℝ) :
    pliSurrogateObj H Wbar Γ Z sel P W σSq μ β pRF pA ϱ =
      β * (∑ k : Fin K, Real.logb 2 ((Γ k).det).re) + β * μ * (K : ℝ) * (mr : ℝ) -
        β * μ * (∑ k : Fin K, (Γ k * (1 + (σSq : ℂ) • ((Z k)ᴴ * Z k))).trace.re) -
        pliSubproblemP34Obj H Wbar Γ Z sel P W μ β pRF pA ϱ -
        β * μ / (2 * ϱ) *
          ∑ k : Fin K, ∑ j : Fin mr, ((sel k j : ℕ) : ℝ) *
            (∑ m : Fin mt, ‖(P * W k) m j‖ ^ 2) := by
  let F : Fin K → Matrix (Fin mt) (Fin mr) ℂ := fun l ↦ Wbar l * binaryDiagMatrix (sel l)
  let A_W : Matrix (Fin mt) (Fin mt) ℂ := ∑ i : Fin K, (H i)ᴴ * Z i * Γ i * (Z i)ᴴ * H i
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
            = ((Z k)ᴴ * ((∑ i ∈ Finset.univ.erase k, userGram (H k) (F i)) +
                userGram (H k) (F k))) * Z k := by
                  rw [← Matrix.add_mul, ← Matrix.mul_add, userGram_def]
          _ = ∑ i : Fin K, (Z k)ᴴ * (H k * F i) * (H k * F i)ᴴ * Z k := by
                rw [hsum_all, Matrix.mul_sum, Matrix.sum_mul]
                simp only [userGram_def, ← Matrix.mul_assoc]
      have hring : ((Z k)ᴴ * ∑ i ∈ Finset.univ.erase k, userGram (H k) (F i)) * Z k +
          (Z k)ᴴ * ((σSq : ℂ) • 1) * Z k +
          (1 - (Z k)ᴴ * (H k * F k)) * (1 - ((H k * F k)ᴴ * Z k)) =
          (1 + (σSq : ℂ) • ((Z k)ᴴ * Z k)) +
          (((Z k)ᴴ * ∑ i ∈ Finset.univ.erase k, userGram (H k) (F i)) * Z k +
            (Z k)ᴴ * ((H k * F k) * (H k * F k)ᴴ) * Z k) -
          (Z k)ᴴ * (H k * F k) - (H k * F k)ᴴ * Z k := by
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]; noncomm_ring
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
          (star (fun m ↦ Wbar k m j) ⬝ᵥ (A_W *ᵥ (fun m ↦ Wbar k m j))).re) -
        2 * (∑ k : Fin K, ∑ j : Fin mr, ((sel k j : ℕ) : ℝ) *
          (star (fun m ↦ Wbar k m j) ⬝ᵥ (fun m ↦ ((H k)ᴴ * Z k * Γ k) m j)).re) := by
    simp_rw [hmse_exp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hswap : (∑ k : Fin K, ∑ i : Fin K,
        ((F i)ᴴ * ((H k)ᴴ * Z k * Γ k * (Z k)ᴴ * H k) * F i).trace.re) =
        ∑ k : Fin K, ∑ j : Fin mr, ((sel k j : ℕ) : ℝ) *
          (star (fun m ↦ Wbar k m j) ⬝ᵥ (A_W *ᵥ (fun m ↦ Wbar k m j))).re := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsum_gram : (∑ k : Fin K,
          ((F i)ᴴ * ((H k)ᴴ * Z k * Γ k * (Z k)ᴴ * H k) * F i).trace.re) =
          ((F i)ᴴ * A_W * F i).trace.re := by
        dsimp only [A_W]; rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
      rw [hsum_gram]
      exact trace_conjTranspose_mul_quad_streamVec_pli (Wbar i) (sel i) A_W
    have hlin_sum : (∑ k : Fin K, ((F k)ᴴ * ((H k)ᴴ * Z k * Γ k)).trace.re) =
        ∑ k : Fin K, ∑ j : Fin mr, ((sel k j : ℕ) : ℝ) *
          (star (fun m ↦ Wbar k m j) ⬝ᵥ (fun m ↦ ((H k)ᴴ * Z k * Γ k) m j)).re :=
      Finset.sum_congr rfl fun k _ ↦
        trace_conjTranspose_mul_streamVec_pli (Wbar k) (sel k) ((H k)ᴴ * Z k * Γ k)
    rw [hswap, hlin_sum]
  have hhpc : (1 - β) * hardwarePower mt pRF pA (activeStreamCount sel) =
      ∑ k : Fin K, ∑ j : Fin mr,
        ((sel k j : ℕ) : ℝ) * ((1 - β) * (pRF + 2 * (mt : ℝ) * pA)) := by
    rw [hardwarePower_def, activeStreamCount_def]; push_cast
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hpen_exp :
      β * μ / (2 * ϱ) *
        ∑ k : Fin K, ∑ j : Fin mr, ((sel k j : ℕ) : ℝ) *
          (∑ m : Fin mt, ‖Wbar k m j - (P * W k) m j‖ ^ 2) =
      (∑ k : Fin K, ∑ j : Fin mr, ((sel k j : ℕ) : ℝ) *
        (β * μ *
          ((star (fun m ↦ Wbar k m j) ⬝ᵥ
              (((1 / (2 * ϱ) : ℝ) : ℂ) • (1 : Matrix (Fin mt) (Fin mt) ℂ) *ᵥ
                (fun m ↦ Wbar k m j))).re -
            2 * (star (fun m ↦ Wbar k m j) ⬝ᵥ
              (((1 / (2 * ϱ) : ℝ) : ℂ) • (fun m ↦ (P * W k) m j))).re))) +
      β * μ / (2 * ϱ) *
        ∑ k : Fin K, ∑ j : Fin mr, ((sel k j : ℕ) : ℝ) *
          (∑ m : Fin mt, ‖(P * W k) m j‖ ^ 2) := by
    have hterm : ∀ k : Fin K, ∀ j : Fin mr,
        β * μ / (2 * ϱ) * (((sel k j : ℕ) : ℝ) *
          (∑ m : Fin mt, ‖Wbar k m j - (P * W k) m j‖ ^ 2)) =
        ((sel k j : ℕ) : ℝ) *
          (β * μ *
            ((star (fun m ↦ Wbar k m j) ⬝ᵥ
                (((1 / (2 * ϱ) : ℝ) : ℂ) • (1 : Matrix (Fin mt) (Fin mt) ℂ) *ᵥ
                  (fun m ↦ Wbar k m j))).re -
              2 * (star (fun m ↦ Wbar k m j) ⬝ᵥ
                (((1 / (2 * ϱ) : ℝ) : ℂ) • (fun m ↦ (P * W k) m j))).re)) +
        β * μ / (2 * ϱ) * (((sel k j : ℕ) : ℝ) * (∑ m : Fin mt, ‖(P * W k) m j‖ ^ 2)) := by
      intro k j
      rw [Matrix.one_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        Complex.re_ofReal_mul, Complex.re_ofReal_mul,
        norm_sub_sq_expand_vec (fun m ↦ Wbar k m j) (fun m ↦ (P * W k) m j)]
      have h1 : (star (fun m ↦ Wbar k m j) ⬝ᵥ (fun m ↦ Wbar k m j)).re =
          ∑ m : Fin mt, ‖Wbar k m j‖ ^ 2 := by
        simpa using re_star_dot_smul_one_vec_pli 1 (fun m ↦ Wbar k m j)
      rw [h1]
      ring
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ hterm k j
  have hp34_combine :
      β * μ * (∑ k : Fin K, ∑ j : Fin mr, ((sel k j : ℕ) : ℝ) *
        (star (fun m ↦ Wbar k m j) ⬝ᵥ (A_W *ᵥ (fun m ↦ Wbar k m j))).re) -
      β * μ * (2 * ∑ k : Fin K, ∑ j : Fin mr, ((sel k j : ℕ) : ℝ) *
        (star (fun m ↦ Wbar k m j) ⬝ᵥ (fun m ↦ ((H k)ᴴ * Z k * Γ k) m j)).re) +
      (∑ k : Fin K, ∑ j : Fin mr, ((sel k j : ℕ) : ℝ) *
        (β * μ *
          ((star (fun m ↦ Wbar k m j) ⬝ᵥ
              (((1 / (2 * ϱ) : ℝ) : ℂ) • (1 : Matrix (Fin mt) (Fin mt) ℂ) *ᵥ
                (fun m ↦ Wbar k m j))).re -
            2 * (star (fun m ↦ Wbar k m j) ⬝ᵥ
              (((1 / (2 * ϱ) : ℝ) : ℂ) • (fun m ↦ (P * W k) m j))).re))) +
      (∑ k : Fin K, ∑ j : Fin mr,
        ((sel k j : ℕ) : ℝ) * ((1 - β) * (pRF + 2 * (mt : ℝ) * pA))) =
      pliSubproblemP34Obj H Wbar Γ Z sel P W μ β pRF pA ϱ := by
    rw [pliSubproblemP34Obj_def]
    dsimp only [A_W]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pliPenaltyGram_def, Matrix.add_mulVec, dotProduct_add, Complex.add_re,
      pliMatchedVec_def, dotProduct_add, Complex.add_re]
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec]
    ring
  rw [pliSurrogateObj_def, wmmseObjective_def]
  simp_rw [wmmseUserTerm_def, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  rw [hsum_mse, hhpc, hpen_exp]
  linarith [hp34_combine]

end PliSubproblemP34

/-! ### 2. Closed-Form Optimal PLI Stream Beamformer (Eq. `(39)`) -/

section PliOptimalBeamformer

/-- Closed-form optimal stream beamformer in Eq. `(39)`:
`w̄_{j,k}^*(ξ) = (((1 + 2ϱξ) / (2ϱ)) I_{M_t} + A_W)⁻¹ m_{j,k}`. -/
@[nolint defsWithUnderscore]
def pliOptimalStreamBeamformer {mt : ℕ} (A_W : Matrix (Fin mt) (Fin mt) ℂ)
    (m_vec : Fin mt → ℂ) (ϱ ξ : ℝ) : Fin mt → ℂ :=
  ((((1 + 2 * ϱ * ξ) / (2 * ϱ) : ℝ) : ℂ) • (1 : Matrix (Fin mt) (Fin mt) ℂ) + A_W)⁻¹ *ᵥ
    m_vec

theorem pliOptimalStreamBeamformer_def {mt : ℕ} (A_W : Matrix (Fin mt) (Fin mt) ℂ)
    (m_vec : Fin mt → ℂ) (ϱ ξ : ℝ) :
    pliOptimalStreamBeamformer A_W m_vec ϱ ξ =
      ((((1 + 2 * ϱ * ξ) / (2 * ϱ) : ℝ) : ℂ) • (1 : Matrix (Fin mt) (Fin mt) ℂ) + A_W)⁻¹ *ᵥ
        m_vec := by rfl

@[simp]
theorem pliOptimalStreamBeamformer_apply {mt : ℕ} (A_W : Matrix (Fin mt) (Fin mt) ℂ)
    (m_vec : Fin mt → ℂ) (ϱ ξ : ℝ) (m : Fin mt) :
    pliOptimalStreamBeamformer A_W m_vec ϱ ξ m =
      (((((1 + 2 * ϱ * ξ) / (2 * ϱ) : ℝ) : ℂ) • (1 : Matrix (Fin mt) (Fin mt) ℂ) + A_W)⁻¹ *ᵥ
        m_vec) m := by rfl

private lemma pliLagrangianGram_eq_add_smul {mt : ℕ} (A_W : Matrix (Fin mt) (Fin mt) ℂ)
    {ϱ : ℝ} (hϱ : 0 < ϱ) (ξ : ℝ) :
    (((1 + 2 * ϱ * ξ) / (2 * ϱ) : ℝ) : ℂ) • (1 : Matrix (Fin mt) (Fin mt) ℂ) + A_W =
      (ξ : ℂ) • (1 : Matrix (Fin mt) (Fin mt) ℂ) + pliPenaltyGram A_W ϱ := by
  have hsplit : (1 + 2 * ϱ * ξ) / (2 * ϱ) = ξ + 1 / (2 * ϱ) := by
    field_simp [hϱ.ne']; ring
  rw [hsplit, Complex.ofReal_add, add_smul, add_assoc, pliPenaltyGram_def]

private lemma re_star_dot_hermitian_symm_pli {mt : ℕ} {B : Matrix (Fin mt) (Fin mt) ℂ}
    (hB : B.IsHermitian) (u v : Fin mt → ℂ) :
    (star u ⬝ᵥ (B *ᵥ v)).re = (star v ⬝ᵥ (B *ᵥ u)).re := by
  have h1 : star (star v ⬝ᵥ (B *ᵥ u)) = star (B *ᵥ u) ⬝ᵥ v := by
    simp only [dotProduct, star_sum, star_mul, Pi.star_apply, star_star, mul_comm]
  have hconj : star (star v ⬝ᵥ (B *ᵥ u)) = star u ⬝ᵥ (B *ᵥ v) := by
    calc star (star v ⬝ᵥ (B *ᵥ u)) = star (B *ᵥ u) ⬝ᵥ v := h1
      _ = (star u ᵥ* Bᴴ) ⬝ᵥ v := by rw [Matrix.star_mulVec]
      _ = star u ⬝ᵥ (Bᴴ *ᵥ v) := (Matrix.dotProduct_mulVec (star u) Bᴴ v).symm
      _ = star u ⬝ᵥ (B *ᵥ v) := by rw [hB.eq]
  rw [← hconj, Complex.star_def, Complex.conj_re]

/-- **Streamwise Lagrangian optimality for `(P3.4)` (Eq. `(39)`)**: for `0 < ϱ`, `0 < ξ`, and
`A_W ⪰ 0`, `w^* = pliOptimalStreamBeamformer A_W m_vec ϱ ξ` globally minimizes
`w ↦ Re(w^H (pliPenaltyGram A_W ϱ) w) - 2 Re(w^H m_vec) + ξ ‖w‖^2` over all `w : Fin mt → ℂ`. -/
theorem pliStreamLagrangian_optimalStreamBeamformer_le {mt : ℕ}
    {A_W : Matrix (Fin mt) (Fin mt) ℂ} (hA : A_W.PosSemidef)
    (m_vec : Fin mt → ℂ) {ϱ ξ : ℝ} (hϱ : 0 < ϱ) (hξ : 0 < ξ) (w : Fin mt → ℂ) :
    let wstar := pliOptimalStreamBeamformer A_W m_vec ϱ ξ
    (star wstar ⬝ᵥ (pliPenaltyGram A_W ϱ *ᵥ wstar)).re - 2 * (star wstar ⬝ᵥ m_vec).re +
        ξ * (∑ m : Fin mt, ‖wstar m‖ ^ 2) ≤
      (star w ⬝ᵥ (pliPenaltyGram A_W ϱ *ᵥ w)).re - 2 * (star w ⬝ᵥ m_vec).re +
        ξ * (∑ m : Fin mt, ‖w m‖ ^ 2) := by
  dsimp only
  let B := (((1 + 2 * ϱ * ξ) / (2 * ϱ) : ℝ) : ℂ) • (1 : Matrix (Fin mt) (Fin mt) ℂ) + A_W
  let wstar := pliOptimalStreamBeamformer A_W m_vec ϱ ξ
  have hB_eq : B = (ξ : ℂ) • (1 : Matrix (Fin mt) (Fin mt) ℂ) + pliPenaltyGram A_W ϱ :=
    pliLagrangianGram_eq_add_smul A_W hϱ ξ
  have hB : B.PosDef := by
    rw [hB_eq]
    exact (Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr hξ)).add_posSemidef
      (pliPenaltyGram_posDef hA hϱ).posSemidef
  have hB_unit : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit
  have hBw : B *ᵥ wstar = m_vec := by
    dsimp only [wstar, pliOptimalStreamBeamformer]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hB_unit, Matrix.one_mulVec]
  have hL_eq : ∀ u : Fin mt → ℂ,
      (star u ⬝ᵥ (pliPenaltyGram A_W ϱ *ᵥ u)).re - 2 * (star u ⬝ᵥ m_vec).re +
          ξ * (∑ m : Fin mt, ‖u m‖ ^ 2) =
        (star u ⬝ᵥ (B *ᵥ u)).re - 2 * (star u ⬝ᵥ m_vec).re := by
    intro u
    have hBu : (star u ⬝ᵥ (B *ᵥ u)).re =
        ξ * (∑ m : Fin mt, ‖u m‖ ^ 2) + (star u ⬝ᵥ (pliPenaltyGram A_W ϱ *ᵥ u)).re := by
      rw [hB_eq, Matrix.add_mulVec, dotProduct_add, Complex.add_re, re_star_dot_smul_one_vec_pli]
    linarith
  let d : Fin mt → ℂ := w - wstar
  have hw_split : w = wstar + d := (add_sub_cancel wstar w).symm
  have hquad : (star (wstar + d) ⬝ᵥ (B *ᵥ (wstar + d))).re =
      (star wstar ⬝ᵥ (B *ᵥ wstar)).re + 2 * (star d ⬝ᵥ m_vec).re +
        (star d ⬝ᵥ (B *ᵥ d)).re := by
    have hlin : star (wstar + d) ⬝ᵥ (B *ᵥ (wstar + d)) =
        star wstar ⬝ᵥ (B *ᵥ wstar) + star wstar ⬝ᵥ (B *ᵥ d) +
          star d ⬝ᵥ (B *ᵥ wstar) + star d ⬝ᵥ (B *ᵥ d) := by
      rw [star_add, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]; ring
    rw [hlin, Complex.add_re, Complex.add_re, Complex.add_re,
      re_star_dot_hermitian_symm_pli hB.isHermitian wstar d, hBw]
    ring
  have hf_add : (star (wstar + d) ⬝ᵥ m_vec).re =
      (star wstar ⬝ᵥ m_vec).re + (star d ⬝ᵥ m_vec).re := by
    rw [star_add, add_dotProduct, Complex.add_re]
  rw [hL_eq wstar, hL_eq w, hw_split, hquad, hf_add]
  have hd_nonneg : 0 ≤ (star d ⬝ᵥ (B *ᵥ d)).re :=
    (Complex.nonneg_iff.mp (hB.posSemidef.dotProduct_mulVec_nonneg d)).1
  linarith

end PliOptimalBeamformer

end Papers.arxiv_2312_15757
