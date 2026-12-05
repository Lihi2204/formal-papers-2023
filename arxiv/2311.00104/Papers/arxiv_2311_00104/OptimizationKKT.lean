module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yumeng Zhang, Sundar Aditya, Bruno Clerckx,
   "Multi-functional OFDM Signal Design for Integrated Sensing, Communications, and Power
   Transfer", arXiv:2311.00104 (v1), https://arxiv.org/abs/2311.00104. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.ConvexSlater
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2311_00104.ChannelMatrices
public import Papers.arxiv_2311_00104.OptimizationP
public import Papers.arxiv_2311_00104.OptimizationU
public import Papers.arxiv_2311_00104.PoweringMoments
public import Papers.arxiv_2311_00104.SensingAndComm
public import Papers.arxiv_2311_00104.SignalModel

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FinCases

/-!
# KKT Stationarity, Bisection Monotonicity, ADMM Outer Loop & Non-Vacuity for OFDM ISCAP

This module formalizes the Lagrangian `L(P, u₁, u₂)` of the convex QCQP subproblem `(P5)`,
its first-order matrix gradient `∂L/∂P`, the closed-form off-diagonal update `eq_KKT_P_2`,
the bordered KKT linear system `eq_p^D` and `eq_KKT_P_1`, global optimality and strict uniqueness
via `Optimization.IsStdKKT`, Algorithm 1 (`SCP-P`) bisection monotonicity in `u₂`, Algorithm 3
(`ADMM`) outer-loop rank-1 extraction, an unconditional non-degenerate joint-hypothesis witness
for `(P1)`, and a counterexample to the scalar broadcast typo in `eq_p^D`.
-/

public section
noncomputable section

namespace Papers.arxiv_2311_00104

open MeasureTheory Matrix Finset Real
open scoped InnerProductSpace

/-! ### 1. Lagrangian, First-Order Gradient, and Diagonal/Off-Diagonal KKT System -/

section P5KKTSystem

/-- Lagrangian `L(P, u₁, u₂)` of convex QCQP subproblem `(P5)` (`eq_KKT_P`, repairing the
extraneous `-∑_n` typo on line 639). -/
def lagrangianP5 (K K_G M : ℕ) {L : ℕ} (a : Fin L → ℂ) (k₂ k₄ σnP ρ Pmax Smax : ℝ)
    (P_t U_l V_l : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) (σ_l : Fin 2 × Fin K → ℝ)
    (P : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) (u₁ u₂ : ℝ) : ℝ :=
  -((gradP_G K K_G a k₂ k₄ σnP P_t U_l)ᵀ * P).trace +
    (ρ / 2) * ∑ i : Fin 2 × Fin K, ∑ j : Fin 2 × Fin K,
      (P i j - U_l i j - Matrix.diagonal σ_l i j + V_l i j) ^ 2 +
    u₁ * (P.trace - Pmax) + u₂ * (aISPLDMatUpperBound K K_G M P_t U_l P - Smax)

/-- Definitional unfolding of `lagrangianP5`. -/
theorem lagrangianP5_def (K K_G M : ℕ) {L : ℕ} (a : Fin L → ℂ) (k₂ k₄ σnP ρ Pmax Smax : ℝ)
    (P_t U_l V_l : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) (σ_l : Fin 2 × Fin K → ℝ)
    (P : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) (u₁ u₂ : ℝ) :
    lagrangianP5 K K_G M a k₂ k₄ σnP ρ Pmax Smax P_t U_l V_l σ_l P u₁ u₂ =
      -((gradP_G K K_G a k₂ k₄ σnP P_t U_l)ᵀ * P).trace +
        (ρ / 2) * ∑ i : Fin 2 × Fin K, ∑ j : Fin 2 × Fin K,
          (P i j - U_l i j - Matrix.diagonal σ_l i j + V_l i j) ^ 2 +
        u₁ * (P.trace - Pmax) + u₂ * (aISPLDMatUpperBound K K_G M P_t U_l P - Smax) := by rfl

/-- Expression of `lagrangianP5` in terms of `objP5`. -/
theorem lagrangianP5_eq_objP5 (K K_G M : ℕ) {L : ℕ} (a : Fin L → ℂ) (k₂ k₄ σnP ρ Pmax Smax : ℝ)
    (P_t U_l V_l : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) (σ_l : Fin 2 × Fin K → ℝ)
    (P : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) (u₁ u₂ : ℝ) :
    lagrangianP5 K K_G M a k₂ k₄ σnP ρ Pmax Smax P_t U_l V_l σ_l P u₁ u₂ =
      objP5 K K_G a k₂ k₄ σnP ρ P_t U_l V_l σ_l P +
        u₁ * (P.trace - Pmax) + u₂ * (aISPLDMatUpperBound K K_G M P_t U_l P - Smax) := by
  rw [lagrangianP5_def, objP5_def]

/-- Diagonal KKT Hessian matrix `Q^{(t)}(u₂)` in `eq_p^D` (line 674). -/
def kktDiagQ (K K_G M : ℕ) (ρ u₂ : ℝ)
    (P_t U_l : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) :
    Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ :=
  ρ • (1 : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) +
    u₂ • ∑ rv ∈ (Finset.univ ×ˢ velRange M).filter
      (fun rv : Fin K_G × ℤ ↦ (rv.1 : ℕ) ≠ 0 ∨ rv.2 ≠ 0),
      (2 / alphaRV K K_G M P_t U_l rv.1 rv.2) •
        (Matrix.vecMulVec (fSensingR K M rv.1 rv.2) (fSensingR K M rv.1 rv.2) +
          Matrix.vecMulVec (fSensingI K M rv.1 rv.2) (fSensingI K M rv.1 rv.2) +
          (2 * (M : ℝ)) • (1 : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ))

/-- Definitional unfolding of `kktDiagQ`. -/
theorem kktDiagQ_def (K K_G M : ℕ) (ρ u₂ : ℝ)
    (P_t U_l : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) :
    kktDiagQ K K_G M ρ u₂ P_t U_l =
      ρ • (1 : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) +
        u₂ • ∑ rv ∈ (Finset.univ ×ˢ velRange M).filter
          (fun rv : Fin K_G × ℤ ↦ (rv.1 : ℕ) ≠ 0 ∨ rv.2 ≠ 0),
          (2 / alphaRV K K_G M P_t U_l rv.1 rv.2) •
            (Matrix.vecMulVec (fSensingR K M rv.1 rv.2) (fSensingR K M rv.1 rv.2) +
              Matrix.vecMulVec (fSensingI K M rv.1 rv.2) (fSensingI K M rv.1 rv.2) +
              (2 * (M : ℝ)) • (1 : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ)) := by rfl

/-- Symmetry of `kktDiagQ`. -/
theorem kktDiagQ_isSymm (K K_G M : ℕ) (ρ u₂ : ℝ)
    (P_t U_l : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) :
    (kktDiagQ K K_G M ρ u₂ P_t U_l).IsSymm := by
  rw [kktDiagQ_def]
  have hvec : ∀ w : Fin 2 × Fin K → ℝ, (Matrix.vecMulVec w w).IsSymm := fun w ↦ by
    ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
  refine (Matrix.isSymm_one.smul ρ).add (Matrix.IsSymm.smul ?_ u₂)
  ext i j
  simp only [Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.one_apply, smul_eq_mul, (hvec _).apply]
  refine Finset.sum_congr rfl fun rv _ ↦ ?_
  by_cases hij : i = j
  · simp [hij]
  · simp [hij, Ne.symm hij]

/-- Positive definiteness of `kktDiagQ` when `0 < ρ`, `0 ≤ u₂`, and `alphaRV > 0`. -/
theorem kktDiagQ_posDef (K K_G M : ℕ) {ρ u₂ : ℝ} (hρ : 0 < ρ) (hu₂ : 0 ≤ u₂)
    (P_t U_l : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ)
    (hα : ∀ rv ∈ (Finset.univ ×ˢ velRange M).filter
      (fun rv : Fin K_G × ℤ ↦ (rv.1 : ℕ) ≠ 0 ∨ rv.2 ≠ 0),
      0 < alphaRV K K_G M P_t U_l rv.1 rv.2) :
    (kktDiagQ K K_G M ρ u₂ P_t U_l).PosDef := by
  refine ⟨kktDiagQ_isSymm K K_G M ρ u₂ P_t U_l, fun x hx ↦ ?_⟩
  let v : Fin 2 × Fin K → ℝ := fun i ↦ x i
  have hv : v ≠ 0 := fun h ↦ hx (Finsupp.ext fun i ↦ congrFun h i)
  have hsum_eq :
      (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * kktDiagQ K K_G M ρ u₂ P_t U_l i j * xj) =
        v ⬝ᵥ (kktDiagQ K K_G M ρ u₂ P_t U_l *ᵥ v) := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    have hinner : ∀ i : Fin 2 × Fin K,
        (x.sum fun j xj ↦ star (x i) * kktDiagQ K K_G M ρ u₂ P_t U_l i j * xj) =
          ∑ j : Fin 2 × Fin K, star (x i) * kktDiagQ K K_G M ρ u₂ P_t U_l i j * x j := fun i ↦
      Finsupp.sum_fintype _ _ (fun _ ↦ by simp)
    simp_rw [hinner, star_trivial]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, v]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum_eq, kktDiagQ_def, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul, Matrix.sum_mulVec, dotProduct_sum]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  have hvv : 0 < v ⬝ᵥ v := Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (v i))
    ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
  have hterm : 0 ≤ ∑ rv ∈ (Finset.univ ×ˢ velRange M).filter
      (fun rv : Fin K_G × ℤ ↦ (rv.1 : ℕ) ≠ 0 ∨ rv.2 ≠ 0),
      v ⬝ᵥ (((2 / alphaRV K K_G M P_t U_l rv.1 rv.2) •
        (Matrix.vecMulVec (fSensingR K M rv.1 rv.2) (fSensingR K M rv.1 rv.2) +
          Matrix.vecMulVec (fSensingI K M rv.1 rv.2) (fSensingI K M rv.1 rv.2) +
          (2 * (M : ℝ)) • (1 : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ))) *ᵥ v) := by
    refine Finset.sum_nonneg fun rv hrv ↦ ?_
    have hdot_vec : ∀ w : Fin 2 × Fin K → ℝ,
        v ⬝ᵥ (Matrix.vecMulVec w w *ᵥ v) = (w ⬝ᵥ v) ^ 2 := fun w ↦ by
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum,
        Finset.sum_mul, sq]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    simp only [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_smul,
      dotProduct_add, smul_eq_mul, hdot_vec]
    have hαpos : 0 < 2 / alphaRV K K_G M P_t U_l rv.1 rv.2 := div_pos two_pos (hα rv hrv)
    exact mul_nonneg hαpos.le (by positivity)
  nlinarith

/-- Diagonal KKT linear offset vector `q^{(t)}(u₂)` in `eq_p^D` (line 674, repairing the scalar
`-u₂ M(K_G M - 1)` to vector `(-u₂ * M * (K_G * M - 1)) • 1`). -/
def kktDiagRHS (K K_G M : ℕ) {L : ℕ} (a : Fin L → ℂ) (k₂ k₄ σnP ρ u₂ : ℝ)
    (P_t U_l V_l : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) (σ_l : Fin 2 × Fin K → ℝ) :
    Fin 2 × Fin K → ℝ :=
  (-u₂ * (M : ℝ) * ((K_G : ℝ) * (M : ℝ) - 1)) • (1 : Fin 2 × Fin K → ℝ) -
    (gradP_G K K_G a k₂ k₄ σnP P_t U_l).diag + ρ • (-U_l.diag - σ_l + V_l.diag)

/-- Definitional unfolding of `kktDiagRHS`. -/
theorem kktDiagRHS_def (K K_G M : ℕ) {L : ℕ} (a : Fin L → ℂ) (k₂ k₄ σnP ρ u₂ : ℝ)
    (P_t U_l V_l : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) (σ_l : Fin 2 × Fin K → ℝ) :
    kktDiagRHS K K_G M a k₂ k₄ σnP ρ u₂ P_t U_l V_l σ_l =
      (-u₂ * (M : ℝ) * ((K_G : ℝ) * (M : ℝ) - 1)) • (1 : Fin 2 × Fin K → ℝ) -
        (gradP_G K K_G a k₂ k₄ σnP P_t U_l).diag + ρ • (-U_l.diag - σ_l + V_l.diag) := by rfl

/-- Closed-form off-diagonal `(P5)` update (`eq_KKT_P_2`, line 655). -/
def p5OffDiagUpdate (K K_G : ℕ) {L : ℕ} (a : Fin L → ℂ) (k₂ k₄ σnP ρ : ℝ)
    (P_t U_l V_l : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ)
    (k j : Fin 2 × Fin K) : ℝ :=
  (1 / ρ) * gradP_G K K_G a k₂ k₄ σnP P_t U_l k j + U_l k j - V_l k j

/-- Definitional unfolding of `p5OffDiagUpdate`. -/
theorem p5OffDiagUpdate_def (K K_G : ℕ) {L : ℕ} (a : Fin L → ℂ) (k₂ k₄ σnP ρ : ℝ)
    (P_t U_l V_l : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ)
    (k j : Fin 2 × Fin K) :
    p5OffDiagUpdate K K_G a k₂ k₄ σnP ρ P_t U_l V_l k j =
      (1 / ρ) * gradP_G K K_G a k₂ k₄ σnP P_t U_l k j + U_l k j - V_l k j := by rfl

/-- First-order matrix gradient `∂L(P, u₁, u₂)/∂P` (`eq_KKT_P_first_order`, lines 646–649). -/
def gradLagrangianP5 (K K_G M : ℕ) {L : ℕ} (a : Fin L → ℂ) (k₂ k₄ σnP ρ : ℝ)
    (P_t U_l V_l : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) (σ_l : Fin 2 × Fin K → ℝ)
    (P : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) (u₁ u₂ : ℝ) :
    Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ :=
  -gradP_G K K_G a k₂ k₄ σnP P_t U_l +
    ρ • (P - U_l - Matrix.diagonal σ_l + V_l) +
    (u₁ - u₂ * (M : ℝ) * ((K_G : ℝ) * (M : ℝ) - 1)) •
      (1 : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) +
    u₂ • Matrix.diagonal
      ((∑ rv ∈ (Finset.univ ×ˢ velRange M).filter
          (fun rv : Fin K_G × ℤ ↦ (rv.1 : ℕ) ≠ 0 ∨ rv.2 ≠ 0),
        (2 / alphaRV K K_G M P_t U_l rv.1 rv.2) •
          (Matrix.vecMulVec (fSensingR K M rv.1 rv.2) (fSensingR K M rv.1 rv.2) +
            Matrix.vecMulVec (fSensingI K M rv.1 rv.2) (fSensingI K M rv.1 rv.2) +
            (2 * (M : ℝ)) • (1 : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ))) *ᵥ P.diag)

/-- Definitional unfolding of `gradLagrangianP5`. -/
theorem gradLagrangianP5_def (K K_G M : ℕ) {L : ℕ} (a : Fin L → ℂ) (k₂ k₄ σnP ρ : ℝ)
    (P_t U_l V_l : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) (σ_l : Fin 2 × Fin K → ℝ)
    (P : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) (u₁ u₂ : ℝ) :
    gradLagrangianP5 K K_G M a k₂ k₄ σnP ρ P_t U_l V_l σ_l P u₁ u₂ =
      -gradP_G K K_G a k₂ k₄ σnP P_t U_l +
        ρ • (P - U_l - Matrix.diagonal σ_l + V_l) +
        (u₁ - u₂ * (M : ℝ) * ((K_G : ℝ) * (M : ℝ) - 1)) •
          (1 : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) +
        u₂ • Matrix.diagonal
          ((∑ rv ∈ (Finset.univ ×ˢ velRange M).filter
              (fun rv : Fin K_G × ℤ ↦ (rv.1 : ℕ) ≠ 0 ∨ rv.2 ≠ 0),
            (2 / alphaRV K K_G M P_t U_l rv.1 rv.2) •
              (Matrix.vecMulVec (fSensingR K M rv.1 rv.2) (fSensingR K M rv.1 rv.2) +
                Matrix.vecMulVec (fSensingI K M rv.1 rv.2) (fSensingI K M rv.1 rv.2) +
                (2 * (M : ℝ)) • (1 : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ))) *ᵥ P.diag) := by
  rfl

/-- Off-diagonal entry of `gradLagrangianP5` for `k ≠ j`. -/
theorem gradLagrangianP5_offDiag (K K_G M : ℕ) {L : ℕ} (a : Fin L → ℂ) (k₂ k₄ σnP ρ : ℝ)
    (P_t U_l V_l : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) (σ_l : Fin 2 × Fin K → ℝ)
    (P : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) (u₁ u₂ : ℝ)
    {k j : Fin 2 × Fin K} (hkj : k ≠ j) :
    gradLagrangianP5 K K_G M a k₂ k₄ σnP ρ P_t U_l V_l σ_l P u₁ u₂ k j =
      -gradP_G K K_G a k₂ k₄ σnP P_t U_l k j + ρ * (P k j - U_l k j + V_l k j) := by
  simp only [gradLagrangianP5_def, Matrix.add_apply, Matrix.neg_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.diagonal_apply, Matrix.one_apply, hkj, ↓reduceIte, smul_eq_mul]
  ring

/-- Equivalence between the closed-form off-diagonal update `p5OffDiagUpdate` (`eq_KKT_P_2`) and
off-diagonal stationarity `∂L/∂P_{k,j} = 0` for `ρ ≠ 0` and `k ≠ j`. -/
theorem p5OffDiagUpdate_iff (K K_G M : ℕ) {L : ℕ} (a : Fin L → ℂ) (k₂ k₄ σnP : ℝ)
    {ρ : ℝ} (hρ : ρ ≠ 0) (P_t U_l V_l : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ)
    (σ_l : Fin 2 × Fin K → ℝ) (P : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) (u₁ u₂ : ℝ)
    {k j : Fin 2 × Fin K} (hkj : k ≠ j) :
    P k j = p5OffDiagUpdate K K_G a k₂ k₄ σnP ρ P_t U_l V_l k j ↔
      gradLagrangianP5 K K_G M a k₂ k₄ σnP ρ P_t U_l V_l σ_l P u₁ u₂ k j = 0 := by
  rw [p5OffDiagUpdate_def,
    gradLagrangianP5_offDiag K K_G M a k₂ k₄ σnP ρ P_t U_l V_l σ_l P u₁ u₂ hkj]
  constructor
  · intro h; rw [h]; field_simp [hρ]; ring
  · intro h
    have hmul : ρ * (P k j - U_l k j + V_l k j) = gradP_G K K_G a k₂ k₄ σnP P_t U_l k j := by
      linarith
    have hdiv : P k j - U_l k j + V_l k j = (1 / ρ) * gradP_G K K_G a k₂ k₄ σnP P_t U_l k j := by
      calc P k j - U_l k j + V_l k j
          = (1 / ρ) * (ρ * (P k j - U_l k j + V_l k j)) := by field_simp [hρ]
        _ = (1 / ρ) * gradP_G K K_G a k₂ k₄ σnP P_t U_l k j := by rw [hmul]
    linarith

/-- Diagonal vector of `gradLagrangianP5` equals `Q^{(t)}(u₂) p + u₁ 1 + q^{(t)}(u₂)`
(`eq_p^D`). -/
theorem gradLagrangianP5_diag (K K_G M : ℕ) {L : ℕ} (a : Fin L → ℂ) (k₂ k₄ σnP ρ : ℝ)
    (P_t U_l V_l : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) (σ_l : Fin 2 × Fin K → ℝ)
    (P : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) (u₁ u₂ : ℝ) :
    (gradLagrangianP5 K K_G M a k₂ k₄ σnP ρ P_t U_l V_l σ_l P u₁ u₂).diag =
      kktDiagQ K K_G M ρ u₂ P_t U_l *ᵥ P.diag + u₁ • (1 : Fin 2 × Fin K → ℝ) +
        kktDiagRHS K K_G M a k₂ k₄ σnP ρ u₂ P_t U_l V_l σ_l := by
  ext i
  simp only [Matrix.diag_apply, gradLagrangianP5_def, kktDiagQ_def, kktDiagRHS_def,
    Matrix.add_apply, Matrix.neg_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply,
    Matrix.one_apply, ↓reduceIte, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply,
    Pi.one_apply, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, smul_eq_mul]
  ring

/-- Vanishing of `gradLagrangianP5` is equivalent to the off-diagonal closed-form update
`p5OffDiagUpdate` together with the diagonal KKT equation `eq_p^D`. -/
theorem gradLagrangianP5_eq_zero_iff (K K_G M : ℕ) {L : ℕ} (a : Fin L → ℂ) (k₂ k₄ σnP : ℝ)
    {ρ : ℝ} (hρ : ρ ≠ 0) (P_t U_l V_l : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ)
    (σ_l : Fin 2 × Fin K → ℝ) (P : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) (u₁ u₂ : ℝ) :
    gradLagrangianP5 K K_G M a k₂ k₄ σnP ρ P_t U_l V_l σ_l P u₁ u₂ = 0 ↔
      (∀ k j, k ≠ j → P k j = p5OffDiagUpdate K K_G a k₂ k₄ σnP ρ P_t U_l V_l k j) ∧
        kktDiagQ K K_G M ρ u₂ P_t U_l *ᵥ P.diag + u₁ • (1 : Fin 2 × Fin K → ℝ) +
          kktDiagRHS K K_G M a k₂ k₄ σnP ρ u₂ P_t U_l V_l σ_l = 0 := by
  rw [← gradLagrangianP5_diag]
  constructor
  · intro h
    refine ⟨fun k j hkj ↦ (p5OffDiagUpdate_iff K K_G M a k₂ k₄ σnP hρ P_t U_l V_l σ_l P u₁ u₂
      hkj).mpr (by rw [h]; rfl), by rw [h]; ext i; rfl⟩
  · rintro ⟨hoff, hdiag⟩
    ext k j
    by_cases hkj : k = j
    · subst hkj; exact congrFun hdiag k
    · exact (p5OffDiagUpdate_iff K K_G M a k₂ k₄ σnP hρ P_t U_l V_l σ_l P u₁ u₂ hkj).mp
        (hoff k j hkj)

/-- Bordered KKT matrix `[Q^{(t)}(u₂), 1; 1ᵀ, 0]` (`eq_KKT_P_1`, line 660). -/
def kktBorderedMat (K K_G M : ℕ) (ρ u₂ : ℝ)
    (P_t U_l : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) :
    Matrix ((Fin 2 × Fin K) ⊕ Unit) ((Fin 2 × Fin K) ⊕ Unit) ℝ :=
  Matrix.fromBlocks
    (kktDiagQ K K_G M ρ u₂ P_t U_l)
    (Matrix.replicateCol Unit (1 : Fin 2 × Fin K → ℝ))
    (Matrix.replicateRow Unit (1 : Fin 2 × Fin K → ℝ))
    0

/-- Definitional unfolding of `kktBorderedMat`. -/
theorem kktBorderedMat_def (K K_G M : ℕ) (ρ u₂ : ℝ)
    (P_t U_l : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) :
    kktBorderedMat K K_G M ρ u₂ P_t U_l =
      Matrix.fromBlocks
        (kktDiagQ K K_G M ρ u₂ P_t U_l)
        (Matrix.replicateCol Unit (1 : Fin 2 × Fin K → ℝ))
        (Matrix.replicateRow Unit (1 : Fin 2 × Fin K → ℝ))
        0 := by rfl

/-- Equivalence between the bordered KKT linear system (`eq_KKT_P_1`) and the diagonal
stationarity + trace budget equations (`eq_p^D` and `∑ i, p i = Pmax`). -/
theorem kktBorderedMat_mulVec_iff (K K_G M : ℕ) {L : ℕ} (a : Fin L → ℂ)
    (k₂ k₄ σnP ρ u₁ u₂ Pmax : ℝ)
    (P_t U_l V_l : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ)
    (σ_l p : Fin 2 × Fin K → ℝ) :
    kktBorderedMat K K_G M ρ u₂ P_t U_l *ᵥ Sum.elim p (fun _ : Unit ↦ u₁) =
        Sum.elim (-kktDiagRHS K K_G M a k₂ k₄ σnP ρ u₂ P_t U_l V_l σ_l)
          (fun _ : Unit ↦ Pmax) ↔
      kktDiagQ K K_G M ρ u₂ P_t U_l *ᵥ p + u₁ • (1 : Fin 2 × Fin K → ℝ) +
          kktDiagRHS K K_G M a k₂ k₄ σnP ρ u₂ P_t U_l V_l σ_l = 0 ∧
        ∑ i : Fin 2 × Fin K, p i = Pmax := by
  rw [kktBorderedMat_def, Matrix.fromBlocks_mulVec]
  have hcol : (Matrix.replicateCol Unit (1 : Fin 2 × Fin K → ℝ)).mulVec
      ((Sum.elim p (fun _ : Unit ↦ u₁)) ∘ Sum.inr) = u₁ • (1 : Fin 2 × Fin K → ℝ) := by
    ext i; simp [Matrix.mulVec, dotProduct, mul_comm]
  have hrow : (Matrix.replicateRow Unit (1 : Fin 2 × Fin K → ℝ)).mulVec p +
      (0 : Matrix Unit Unit ℝ).mulVec ((Sum.elim p (fun _ : Unit ↦ u₁)) ∘ Sum.inr) =
      fun _ : Unit ↦ ∑ i : Fin 2 × Fin K, p i := by
    ext ⟨⟩; simp [Matrix.mulVec, dotProduct]
  change Sum.elim ((kktDiagQ K K_G M ρ u₂ P_t U_l).mulVec
      ((Sum.elim p (fun _ : Unit ↦ u₁)) ∘ Sum.inl) +
      (Matrix.replicateCol Unit (1 : Fin 2 × Fin K → ℝ)).mulVec
      ((Sum.elim p (fun _ : Unit ↦ u₁)) ∘ Sum.inr))
      ((Matrix.replicateRow Unit (1 : Fin 2 × Fin K → ℝ)).mulVec
      ((Sum.elim p (fun _ : Unit ↦ u₁)) ∘ Sum.inl) +
      (0 : Matrix Unit Unit ℝ).mulVec ((Sum.elim p (fun _ : Unit ↦ u₁)) ∘ Sum.inr)) = _ ↔ _
  have hinl : (Sum.elim p (fun _ : Unit ↦ u₁)) ∘ Sum.inl = p := rfl
  rw [hinl, hcol, hrow]
  constructor
  · intro h
    refine ⟨?_, congrFun (congrArg (fun f ↦ f ∘ Sum.inr) h) ()⟩
    have htop := congrArg (fun f ↦ f ∘ Sum.inl) h
    dsimp only [Function.comp_def, Sum.elim_inl] at htop
    ext i
    have hi := congrFun htop i
    simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hi ⊢
    linarith
  · rintro ⟨h1, h2⟩
    ext (i | ⟨⟩)
    · simp only [Sum.elim_inl]
      have hi := congrFun h1 i
      simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hi ⊢
      linarith
    · exact h2

end P5KKTSystem

/-! ### 2. Euclidean Matrix Bridge, `Optimization.IsStdKKT`, and Uniqueness for `(P5)` -/

section P5StdKKTBridge

/-- Convert an element of `EuclideanSpace ℝ ((Fin 2 × Fin K) × (Fin 2 × Fin K))` into a real
`(2K) × (2K)` matrix. -/
def euclToMat {K : ℕ}
    (x : EuclideanSpace ℝ ((Fin 2 × Fin K) × (Fin 2 × Fin K))) :
    Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ :=
  Matrix.of fun i j ↦ x.ofLp (i, j)

/-- Definitional unfolding of `euclToMat`. -/
theorem euclToMat_def {K : ℕ}
    (x : EuclideanSpace ℝ ((Fin 2 × Fin K) × (Fin 2 × Fin K))) :
    euclToMat x = Matrix.of fun i j ↦ x.ofLp (i, j) := by rfl

/-- Embed a real `(2K) × (2K)` matrix into
`EuclideanSpace ℝ ((Fin 2 × Fin K) × (Fin 2 × Fin K))`. -/
def matToEucl {K : ℕ} (P : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) :
    EuclideanSpace ℝ ((Fin 2 × Fin K) × (Fin 2 × Fin K)) :=
  WithLp.toLp 2 fun ij ↦ P ij.1 ij.2

/-- Definitional unfolding of `matToEucl`. -/
theorem matToEucl_def {K : ℕ} (P : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) :
    matToEucl P = WithLp.toLp 2 fun ij ↦ P ij.1 ij.2 := by rfl

/-- Left inverse of `matToEucl`. -/
@[simp] theorem euclToMat_matToEucl {K : ℕ}
    (P : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) :
    euclToMat (matToEucl P) = P := by
  ext i j; rfl

/-- Right inverse of `matToEucl`. -/
@[simp] theorem matToEucl_euclToMat {K : ℕ}
    (x : EuclideanSpace ℝ ((Fin 2 × Fin K) × (Fin 2 × Fin K))) :
    matToEucl (euclToMat x) = x := by
  ext ij; rfl

/-- Continuous linear trace functional `x ↦ (euclToMat x).trace` on `EuclideanSpace`. -/
def traceCLM (K : ℕ) :
    EuclideanSpace ℝ ((Fin 2 × Fin K) × (Fin 2 × Fin K)) →L[ℝ] ℝ :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ((Fin 2 × Fin K) × (Fin 2 × Fin K))))
    (matToEucl 1)

/-- Definitional unfolding of `traceCLM`. -/
theorem traceCLM_def (K : ℕ) :
    traceCLM K =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ((Fin 2 × Fin K) × (Fin 2 × Fin K))))
        (matToEucl 1) := by rfl

@[simp] theorem traceCLM_apply {K : ℕ}
    (x : EuclideanSpace ℝ ((Fin 2 × Fin K) × (Fin 2 × Fin K))) :
    traceCLM K x = (euclToMat x).trace := by
  simp only [traceCLM_def, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, matToEucl_def, euclToMat_def, Matrix.of_apply,
    Matrix.one_apply, Matrix.trace, Matrix.diag_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Ne.symm hji])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  simp

private lemma inner_matToEucl_eq_trace {K : ℕ}
    (A B : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) :
    ⟪matToEucl A, matToEucl B⟫_ℝ = (Aᵀ * B).trace := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, matToEucl_def,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma norm_sub_sq_matToEucl {K : ℕ}
    (P C : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) :
    ‖matToEucl P - matToEucl C‖ ^ 2 =
      ∑ i : Fin 2 × Fin K, ∑ j : Fin 2 × Fin K, (P i j - C i j) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [matToEucl_def, Real.norm_eq_abs, sq_abs, Fintype.sum_prod_type]

private lemma hasGradientAt_of_fderiv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {g x : E}
    (hf : HasFDerivAt f (InnerProductSpace.toDual ℝ E g) x) : HasGradientAt f g x :=
  hasGradientAt_iff_hasFDerivAt.mpr hf

private lemma hasGradientAt_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f g : E → ℝ} {f' g' x : E}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun y ↦ f y + g y) (f' + g') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]; exact hf.add hg

private lemma hasGradientAt_neg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {f' x : E}
    (hf : HasGradientAt f f' x) : HasGradientAt (fun y ↦ -f y) (-f') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_neg]; exact hf.neg

private lemma hasGradientAt_const_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (c : ℝ) {f : E → ℝ} {f' x : E}
    (hf : HasGradientAt f f' x) : HasGradientAt (fun y ↦ c * f y) (c • f') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]; exact hf.const_smul c

private lemma hasGradientAt_add_const {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (c : ℝ) {f : E → ℝ} {f' x : E}
    (hf : HasGradientAt f f' x) : HasGradientAt (fun y ↦ f y + c) f' x := by
  rw [hasGradientAt_iff_hasFDerivAt]; exact hf.add_const c

private lemma hasGradientAt_sub_const {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (c : ℝ) {f : E → ℝ} {f' x : E}
    (hf : HasGradientAt f f' x) : HasGradientAt (fun y ↦ f y - c) f' x := by
  rw [hasGradientAt_iff_hasFDerivAt]; exact hf.sub_const c

private lemma hasGradientAt_sum {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (s : Finset ι) {f : ι → E → ℝ} {f' : ι → E} {x : E}
    (hf : ∀ i ∈ s, HasGradientAt (f i) (f' i) x) :
    HasGradientAt (fun y ↦ ∑ i ∈ s, f i y) (∑ i ∈ s, f' i) x := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa [hasGradientAt_iff_hasFDerivAt] using hasFDerivAt_const (0 : ℝ) x
  | @insert a s ha ih =>
    have h1 : (fun y ↦ ∑ i ∈ insert a s, f i y) = fun y ↦ f a y + ∑ i ∈ s, f i y := by
      ext y; rw [Finset.sum_insert ha]
    rw [h1, Finset.sum_insert ha]
    exact hasGradientAt_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hasGradientAt_inner_const {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (c x : E) : HasGradientAt (fun y ↦ ⟪c, y⟫_ℝ) c x :=
  hasGradientAt_of_fderiv (InnerProductSpace.toDual ℝ E c).hasFDerivAt

private lemma hasGradientAt_inner_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (w x : E) :
    HasGradientAt (fun y ↦ ⟪w, y⟫_ℝ ^ 2) ((2 * ⟪w, x⟫_ℝ) • w) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]
  have h1 := ((InnerProductSpace.toDual ℝ E w).hasFDerivAt (x := x)).pow 2
  simpa [two_mul, add_smul] using h1

private lemma hasGradientAt_norm_sub_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (c x : E) :
    HasGradientAt (fun y ↦ ‖y - c‖ ^ 2) ((2 : ℝ) • (x - c)) x := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : E) hε] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hdiff : ‖x + h - c‖ ^ 2 - ‖x - c‖ ^ 2 -
      (InnerProductSpace.toDual ℝ E ((2 : ℝ) • (x - c))) h = ‖h‖ ^ 2 := by
    have hcomm : ⟪h, x - c⟫_ℝ = ⟪x - c, h⟫_ℝ := real_inner_comm _ _
    rw [show x + h - c = (x - c) + h by abel, ← real_inner_self_eq_norm_sq ((x - c) + h),
      ← real_inner_self_eq_norm_sq (x - c), ← real_inner_self_eq_norm_sq h,
      inner_add_left, inner_add_right, inner_add_right, hcomm,
      InnerProductSpace.toDual_apply_apply, real_inner_smul_left]
    ring
  change ‖‖x + h - c‖ ^ 2 - ‖x - c‖ ^ 2 -
      (InnerProductSpace.toDual ℝ E ((2 : ℝ) • (x - c))) h‖ ≤ ε * ‖h‖
  rw [hdiff, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖h‖), sq]
  exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)

private lemma hasGradientAt_objP5 (K K_G : ℕ) {L : ℕ} (a : Fin L → ℂ) (k₂ k₄ σnP ρ : ℝ)
    (P_t U_l V_l : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) (σ_l : Fin 2 × Fin K → ℝ)
    (x : EuclideanSpace ℝ ((Fin 2 × Fin K) × (Fin 2 × Fin K))) :
    HasGradientAt (fun y ↦ objP5 K K_G a k₂ k₄ σnP ρ P_t U_l V_l σ_l (euclToMat y))
      (matToEucl (-gradP_G K K_G a k₂ k₄ σnP P_t U_l +
        ρ • (euclToMat x - U_l - Matrix.diagonal σ_l + V_l))) x := by
  let G := gradP_G K K_G a k₂ k₄ σnP P_t U_l
  let C := U_l + Matrix.diagonal σ_l - V_l
  have hfun : (fun y : EuclideanSpace ℝ ((Fin 2 × Fin K) × (Fin 2 × Fin K)) ↦
      objP5 K K_G a k₂ k₄ σnP ρ P_t U_l V_l σ_l (euclToMat y)) =
      fun y ↦ -⟪matToEucl G, y⟫_ℝ + (ρ / 2) * ‖y - matToEucl C‖ ^ 2 := by
    ext y
    rw [objP5_def, ← matToEucl_euclToMat y, inner_matToEucl_eq_trace, euclToMat_matToEucl,
      norm_sub_sq_matToEucl]
    congr 2; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [C]; simp only [Matrix.add_apply, Matrix.sub_apply]; ring_nf
  rw [hfun]
  have hg := hasGradientAt_add (hasGradientAt_neg (hasGradientAt_inner_const (matToEucl G) x))
    (hasGradientAt_const_smul (ρ / 2) (hasGradientAt_norm_sub_sq (matToEucl C) x))
  convert hg using 1
  ext ⟨i, j⟩
  simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, PiLp.sub_apply, matToEucl_def,
    euclToMat_def, Matrix.of_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, C, G]
  ring

private lemma hasGradientAt_aISPLDMatUpperBound (K K_G M : ℕ)
    (P_t U_l : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ)
    (x : EuclideanSpace ℝ ((Fin 2 × Fin K) × (Fin 2 × Fin K))) :
    HasGradientAt (fun y ↦ aISPLDMatUpperBound K K_G M P_t U_l (euclToMat y))
      (matToEucl ((-((M : ℝ) * ((K_G : ℝ) * (M : ℝ) - 1))) •
          (1 : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) +
        Matrix.diagonal
          ((∑ rv ∈ (Finset.univ ×ˢ velRange M).filter
              (fun rv : Fin K_G × ℤ ↦ (rv.1 : ℕ) ≠ 0 ∨ rv.2 ≠ 0),
            (2 / alphaRV K K_G M P_t U_l rv.1 rv.2) •
              (Matrix.vecMulVec (fSensingR K M rv.1 rv.2) (fSensingR K M rv.1 rv.2) +
                Matrix.vecMulVec (fSensingI K M rv.1 rv.2) (fSensingI K M rv.1 rv.2) +
                (2 * (M : ℝ)) • (1 : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ))) *ᵥ
            (euclToMat x).diag))) x := by
  let S := (Finset.univ ×ˢ velRange M).filter
    (fun rv : Fin K_G × ℤ ↦ (rv.1 : ℕ) ≠ 0 ∨ rv.2 ≠ 0)
  let cTr : ℝ := -((M : ℝ) * ((K_G : ℝ) * (M : ℝ) - 1))
  have htr : HasGradientAt (fun y : EuclideanSpace ℝ ((Fin 2 × Fin K) × (Fin 2 × Fin K)) ↦
      cTr * ⟪matToEucl 1, y⟫_ℝ + alphaConst K K_G M P_t U_l)
      (cTr • matToEucl 1) x :=
    hasGradientAt_add_const _ (hasGradientAt_const_smul cTr (hasGradientAt_inner_const _ x))
  have hrv : ∀ rv ∈ S, HasGradientAt
      (fun y : EuclideanSpace ℝ ((Fin 2 × Fin K) × (Fin 2 × Fin K)) ↦
        gTildeRV K M rv.1 rv.2 (euclToMat y) / alphaRV K K_G M P_t U_l rv.1 rv.2)
      (matToEucl (Matrix.diagonal
        (((2 / alphaRV K K_G M P_t U_l rv.1 rv.2) •
          (Matrix.vecMulVec (fSensingR K M rv.1 rv.2) (fSensingR K M rv.1 rv.2) +
            Matrix.vecMulVec (fSensingI K M rv.1 rv.2) (fSensingI K M rv.1 rv.2) +
            (2 * (M : ℝ)) • (1 : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ))) *ᵥ
          (euclToMat x).diag))) x := by
    intro rv _
    let fR := fSensingR K M rv.1 rv.2
    let fI := fSensingI K M rv.1 rv.2
    let α := alphaRV K K_G M P_t U_l rv.1 rv.2
    have hdot : ∀ w : Fin 2 × Fin K → ℝ, ∀ y : EuclideanSpace ℝ ((Fin 2 × Fin K) × (Fin 2 × Fin K)),
        w ⬝ᵥ (euclToMat y).diag = ⟪matToEucl (Matrix.diagonal w), y⟫_ℝ := fun w y ↦ by
      rw [← matToEucl_euclToMat y, inner_matToEucl_eq_trace, euclToMat_matToEucl]
      simp [dotProduct, Matrix.trace, Matrix.mul_apply, Matrix.diagonal_apply]
    have hdiagSq : HasGradientAt (fun y : EuclideanSpace ℝ ((Fin 2 × Fin K) × (Fin 2 × Fin K)) ↦
        ∑ i : Fin 2 × Fin K, (euclToMat y).diag i ^ 2)
        (matToEucl (Matrix.diagonal ((2 : ℝ) • (euclToMat x).diag))) x := by
      have hsum : HasGradientAt (fun y : EuclideanSpace ℝ ((Fin 2 × Fin K) × (Fin 2 × Fin K)) ↦
          ∑ i : Fin 2 × Fin K, ⟪matToEucl (Matrix.single i i 1), y⟫_ℝ ^ 2)
          (∑ i : Fin 2 × Fin K, (2 * ⟪matToEucl (Matrix.single i i 1), x⟫_ℝ) •
            matToEucl (Matrix.single i i 1)) x :=
        hasGradientAt_sum Finset.univ fun i _ ↦ hasGradientAt_inner_sq _ x
      have hinner_single : ∀ (k : Fin 2 × Fin K)
          (y : EuclideanSpace ℝ ((Fin 2 × Fin K) × (Fin 2 × Fin K))),
          ⟪matToEucl (Matrix.single k k 1), y⟫_ℝ = euclToMat y k k := fun k y ↦ by
        rw [← matToEucl_euclToMat y, inner_matToEucl_eq_trace, euclToMat_matToEucl]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
        rw [Finset.sum_eq_single k (fun a _ hka ↦ Finset.sum_eq_zero fun b _ ↦ by
            simp [Ne.symm hka]) (fun hk ↦ absurd (Finset.mem_univ _) hk)]
        rw [Finset.sum_eq_single k (fun b _ hkb ↦ by simp [Ne.symm hkb])
          (fun hk ↦ absurd (Finset.mem_univ _) hk)]
        simp
      have heq_f : (fun y : EuclideanSpace ℝ ((Fin 2 × Fin K) × (Fin 2 × Fin K)) ↦
          ∑ i : Fin 2 × Fin K, (euclToMat y).diag i ^ 2) =
          fun y ↦ ∑ i : Fin 2 × Fin K, ⟪matToEucl (Matrix.single i i 1), y⟫_ℝ ^ 2 := by
        ext y; simp_rw [hinner_single]; rfl
      rw [heq_f]; convert hsum using 1
      ext ⟨i, j⟩
      have hsum_lp : ∀ (g : (Fin 2 × Fin K) → EuclideanSpace ℝ ((Fin 2 × Fin K) × (Fin 2 × Fin K)))
          (ab : (Fin 2 × Fin K) × (Fin 2 × Fin K)),
          (∑ k : Fin 2 × Fin K, g k).ofLp ab = ∑ k : Fin 2 × Fin K, (g k).ofLp ab := by
        intro g ab
        induction (Finset.univ : Finset (Fin 2 × Fin K)) using Finset.induction with
        | empty => simp
        | @insert k s hk ih => simp [Finset.sum_insert hk, ih]
      rw [hsum_lp]
      have hinner_single_x : ∀ k : Fin 2 × Fin K,
          ⟪matToEucl (Matrix.single k k 1), x⟫_ℝ = euclToMat x k k := fun k ↦ hinner_single k x
      have hsum_rw : (∑ k : Fin 2 × Fin K,
          ((2 * ⟪matToEucl (Matrix.single k k 1), x⟫_ℝ) •
            matToEucl (Matrix.single k k 1)).ofLp (i, j)) =
          ∑ k : Fin 2 × Fin K,
            ((2 * euclToMat x k k) • matToEucl (Matrix.single k k 1)).ofLp (i, j) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [hinner_single_x k]
      rw [hsum_rw]
      simp only [matToEucl_def, PiLp.smul_apply, Matrix.diagonal_apply, Matrix.single_apply,
        Pi.smul_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij
        rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki])
          (fun hi ↦ absurd (Finset.mem_univ _) hi)]
        simp
      · simp only [hij, ↓reduceIte]
        exact (Finset.sum_eq_zero fun k _ ↦ by
          by_cases hki : k = i <;> simp [hki, hij]).symm
    have htot := hasGradientAt_const_smul α⁻¹
      (hasGradientAt_add
        (hasGradientAt_add (hasGradientAt_inner_sq (matToEucl (Matrix.diagonal fR)) x)
          (hasGradientAt_inner_sq (matToEucl (Matrix.diagonal fI)) x))
        (hasGradientAt_const_smul (2 * (M : ℝ)) hdiagSq))
    have hfun_rv : (fun y : EuclideanSpace ℝ ((Fin 2 × Fin K) × (Fin 2 × Fin K)) ↦
        gTildeRV K M rv.1 rv.2 (euclToMat y) / α) =
        fun y ↦ α⁻¹ * ((⟪matToEucl (Matrix.diagonal fR), y⟫_ℝ ^ 2 +
          ⟪matToEucl (Matrix.diagonal fI), y⟫_ℝ ^ 2) +
          (2 * (M : ℝ)) * ∑ i : Fin 2 × Fin K, (euclToMat y).diag i ^ 2) := by
      ext y; rw [gTildeRV_def, hdot fR y, hdot fI y, div_eq_inv_mul]
    rw [hfun_rv]; convert htot using 1
    ext ⟨i, j⟩
    by_cases hij : i = j
    · subst hij
      rw [← hdot fR x, ← hdot fI x]
      simp only [matToEucl_def, PiLp.smul_apply, PiLp.add_apply, Matrix.diagonal_apply,
        ↓reduceIte, α, fR, fI, dotProduct, Matrix.mulVec, Matrix.smul_apply,
        Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.one_apply, smul_eq_mul,
        mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      have hite : (∑ x_1 : Fin 2 × Fin K,
          2 / alphaRV K K_G M P_t U_l rv.1 rv.2 * (2 * (M : ℝ) * if i = x_1 then 1 else 0) *
            (euclToMat x).diag x_1) =
          (alphaRV K K_G M P_t U_l rv.1 rv.2)⁻¹ *
            (2 * (M : ℝ) * ((2 : ℝ) • (euclToMat x).diag) i) := by
        rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [Ne.symm hki])
          (fun hi ↦ absurd (Finset.mem_univ _) hi)]
        simp [div_eq_inv_mul]; ring
      rw [hite]
      simp only [Finset.mul_sum, Finset.sum_mul, div_eq_inv_mul]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_)
        (rfl : (alphaRV K K_G M P_t U_l rv.1 rv.2)⁻¹ *
          (2 * (M : ℝ) * ((2 : ℝ) • (euclToMat x).diag) i) = _)
      · refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
      · refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
    · simp [matToEucl_def, hij]
  have hfun_all : (fun y : EuclideanSpace ℝ ((Fin 2 × Fin K) × (Fin 2 × Fin K)) ↦
      aISPLDMatUpperBound K K_G M P_t U_l (euclToMat y)) =
      fun y ↦ (cTr * ⟪matToEucl 1, y⟫_ℝ + alphaConst K K_G M P_t U_l) +
        ∑ rv ∈ S, gTildeRV K M rv.1 rv.2 (euclToMat y) / alphaRV K K_G M P_t U_l rv.1 rv.2 := by
    ext y
    rw [aISPLDMatUpperBound_def, ← matToEucl_euclToMat y, inner_matToEucl_eq_trace,
      Matrix.transpose_one, Matrix.one_mul, euclToMat_matToEucl]
    dsimp only [cTr, S]; ring
  rw [hfun_all]
  convert hasGradientAt_add htr (hasGradientAt_sum S hrv) using 1
  have hsum_lp : ∀ (g : (Fin K_G × ℤ) → EuclideanSpace ℝ ((Fin 2 × Fin K) × (Fin 2 × Fin K)))
      (ab : (Fin 2 × Fin K) × (Fin 2 × Fin K)),
      (∑ rv ∈ S, g rv).ofLp ab = ∑ rv ∈ S, (g rv).ofLp ab := by
    intro g ab
    induction S using Finset.induction with
    | empty => simp
    | @insert r s hr ih => simp [Finset.sum_insert hr, ih]
  ext ⟨i, j⟩
  simp only [PiLp.add_apply, hsum_lp, matToEucl_def, PiLp.smul_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.diagonal_apply, Matrix.sum_mulVec, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; dsimp only [cTr, S]; simp
  · simp [hij]

/-- Convexity of `objP5` on `EuclideanSpace ℝ ((Fin 2 × Fin K) × (Fin 2 × Fin K))` for `0 ≤ ρ`. -/
theorem convexOn_objP5_eucl (K K_G : ℕ) {L : ℕ} (a : Fin L → ℂ) (k₂ k₄ σnP : ℝ) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (P_t U_l V_l : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ)
    (σ_l : Fin 2 × Fin K → ℝ) :
    ConvexOn ℝ Set.univ
      (fun x : EuclideanSpace ℝ ((Fin 2 × Fin K) × (Fin 2 × Fin K)) ↦
        objP5 K K_G a k₂ k₄ σnP ρ P_t U_l V_l σ_l (euclToMat x)) := by
  refine ⟨convex_univ, fun x _ y _ a₁ b₁ ha hb hab ↦ ?_⟩
  have hlin : euclToMat (a₁ • x + b₁ • y) = a₁ • euclToMat x + b₁ • euclToMat y := by
    ext i j; rfl
  dsimp only; rw [hlin]
  exact (convexOn_objP5 K K_G a k₂ k₄ σnP hρ P_t U_l V_l σ_l).2
    (Set.mem_univ _) (Set.mem_univ _) ha hb hab

/-- Strict convexity of `objP5` on `EuclideanSpace` for `0 < ρ`. -/
theorem strictConvexOn_objP5_eucl (K K_G : ℕ) {L : ℕ} (a : Fin L → ℂ) (k₂ k₄ σnP : ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) (P_t U_l V_l : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ)
    (σ_l : Fin 2 × Fin K → ℝ) :
    StrictConvexOn ℝ Set.univ
      (fun x : EuclideanSpace ℝ ((Fin 2 × Fin K) × (Fin 2 × Fin K)) ↦
        objP5 K K_G a k₂ k₄ σnP ρ P_t U_l V_l σ_l (euclToMat x)) := by
  refine ⟨convex_univ, fun x _ y _ hne a₁ b₁ ha hb hab ↦ ?_⟩
  have hlin : euclToMat (a₁ • x + b₁ • y) = a₁ • euclToMat x + b₁ • euclToMat y := by
    ext i j; rfl
  have hne' : euclToMat x ≠ euclToMat y := fun h ↦
    hne (by rw [← matToEucl_euclToMat x, ← matToEucl_euclToMat y, h])
  dsimp only; rw [hlin]
  exact (strictConvexOn_objP5 K K_G a k₂ k₄ σnP hρ P_t U_l V_l σ_l).2
    (Set.mem_univ _) (Set.mem_univ _) hne' ha hb hab

/-- Convexity of `aISPLDMatUpperBound` on `EuclideanSpace` when `0 < alphaRV`. -/
theorem convexOn_aISPLDMatUpperBound_eucl (K K_G M : ℕ)
    (P_t U_l : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ)
    (hα : ∀ rv ∈ (Finset.univ ×ˢ velRange M).filter
      (fun rv : Fin K_G × ℤ ↦ (rv.1 : ℕ) ≠ 0 ∨ rv.2 ≠ 0),
      0 < alphaRV K K_G M P_t U_l rv.1 rv.2) :
    ConvexOn ℝ Set.univ
      (fun x : EuclideanSpace ℝ ((Fin 2 × Fin K) × (Fin 2 × Fin K)) ↦
        aISPLDMatUpperBound K K_G M P_t U_l (euclToMat x)) := by
  refine ⟨convex_univ, fun x _ y _ a₁ b₁ ha hb hab ↦ ?_⟩
  have hlin : euclToMat (a₁ • x + b₁ • y) = a₁ • euclToMat x + b₁ • euclToMat y := by
    ext i j; rfl
  dsimp only; rw [hlin]
  exact (convexOn_aISPLDMatUpperBound K K_G M P_t U_l hα).2
    (Set.mem_univ _) (Set.mem_univ _) ha hb hab

/-- Any symmetric matrix `P` satisfying the closed-form off-diagonal update `p5OffDiagUpdate`,
diagonal KKT system `Q^{(t)}(u₂) p + u₁ 1 + q^{(t)}(u₂) = 0`, complementary slackness, and
primal feasibility satisfies `Optimization.IsStdKKT` for `(P5)`. -/
theorem p5_isStdKKT (K K_G M : ℕ) {L : ℕ} (a : Fin L → ℂ) (k₂ k₄ σnP : ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (Pmax Smax : ℝ)
    (P_t U_l V_l : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) (σ_l : Fin 2 × Fin K → ℝ)
    {P : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ} (_hP : P.IsSymm)
    {u₁ u₂ : ℝ} (hu₂ : 0 ≤ u₂)
    (hoff : ∀ k j, k ≠ j → P k j = p5OffDiagUpdate K K_G a k₂ k₄ σnP ρ P_t U_l V_l k j)
    (hdiag : kktDiagQ K K_G M ρ u₂ P_t U_l *ᵥ P.diag + u₁ • (1 : Fin 2 × Fin K → ℝ) +
      kktDiagRHS K K_G M a k₂ k₄ σnP ρ u₂ P_t U_l V_l σ_l = 0)
    (hcompl : u₂ * (aISPLDMatUpperBound K K_G M P_t U_l P - Smax) = 0)
    (hUB : aISPLDMatUpperBound K K_G M P_t U_l P ≤ Smax)
    (htr : P.trace = Pmax) :
    Optimization.IsStdKKT Set.univ
      (fun x : EuclideanSpace ℝ ((Fin 2 × Fin K) × (Fin 2 × Fin K)) ↦
        objP5 K K_G a k₂ k₄ σnP ρ P_t U_l V_l σ_l (euclToMat x))
      (fun _ : Unit ↦ fun x : EuclideanSpace ℝ ((Fin 2 × Fin K) × (Fin 2 × Fin K)) ↦
        aISPLDMatUpperBound K K_G M P_t U_l (euclToMat x) - Smax)
      (traceCLM K) Pmax (matToEucl P) (fun _ : Unit ↦ u₂) u₁ := by
  refine ⟨Set.mem_univ _, ?_, fun _ ↦ ?_, fun _ ↦ hu₂, fun _ ↦ ?_, ?_⟩
  · simp [htr]
  · simp [hUB]
  · simp [hcompl]
  · have hgrad_f := (hasGradientAt_objP5 K K_G a k₂ k₄ σnP ρ P_t U_l V_l σ_l (matToEucl P)).gradient
    have hgrad_g := (hasGradientAt_sub_const Smax
      (hasGradientAt_aISPLDMatUpperBound K K_G M P_t U_l (matToEucl P))).gradient
    have hadj : (traceCLM K).adjoint u₁ = u₁ • matToEucl 1 := by
      refine ext_inner_left ℝ fun v ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_right, traceCLM_def,
        InnerProductSpace.toDual_apply_apply, real_inner_smul_right, real_inner_comm]
      simp [mul_comm, real_inner_comm]
    rw [hgrad_f, Finset.univ_unique, Finset.sum_singleton, hgrad_g, hadj]
    have hzero : gradLagrangianP5 K K_G M a k₂ k₄ σnP ρ P_t U_l V_l σ_l P u₁ u₂ = 0 :=
      (gradLagrangianP5_eq_zero_iff K K_G M a k₂ k₄ σnP hρ.ne' P_t U_l V_l σ_l P u₁ u₂).mpr
        ⟨hoff, hdiag⟩
    rw [euclToMat_matToEucl]
    calc matToEucl (-gradP_G K K_G a k₂ k₄ σnP P_t U_l +
          ρ • (P - U_l - Matrix.diagonal σ_l + V_l)) +
        u₂ • matToEucl ((-((M : ℝ) * ((K_G : ℝ) * (M : ℝ) - 1))) •
            (1 : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) +
          Matrix.diagonal
            ((∑ rv ∈ (Finset.univ ×ˢ velRange M).filter
                (fun rv : Fin K_G × ℤ ↦ (rv.1 : ℕ) ≠ 0 ∨ rv.2 ≠ 0),
              (2 / alphaRV K K_G M P_t U_l rv.1 rv.2) •
                (Matrix.vecMulVec (fSensingR K M rv.1 rv.2) (fSensingR K M rv.1 rv.2) +
                  Matrix.vecMulVec (fSensingI K M rv.1 rv.2) (fSensingI K M rv.1 rv.2) +
                  (2 * (M : ℝ)) • (1 : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ))) *ᵥ
              P.diag)) +
        u₁ • matToEucl 1
        = matToEucl (gradLagrangianP5 K K_G M a k₂ k₄ σnP ρ P_t U_l V_l σ_l P u₁ u₂) := by
          ext ⟨i, j⟩
          simp only [matToEucl_def, gradLagrangianP5_def, PiLp.add_apply, PiLp.smul_apply,
            Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          ring
      _ = matToEucl 0 := by rw [hzero]
      _ = 0 := by ext ⟨i, j⟩; rfl

/-- Global optimality and strict uniqueness of a `(P5)` KKT point `P` over all matrices
satisfying `P'.trace = Pmax` and `aISPLDMatUpperBound K K_G M P_t U_l P' ≤ Smax`. -/
theorem p5_global_min_and_unique (K K_G M : ℕ) {L : ℕ} (a : Fin L → ℂ) (k₂ k₄ σnP : ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (Pmax Smax : ℝ)
    (P_t U_l V_l : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) (σ_l : Fin 2 × Fin K → ℝ)
    (hα : ∀ rv ∈ (Finset.univ ×ˢ velRange M).filter
      (fun rv : Fin K_G × ℤ ↦ (rv.1 : ℕ) ≠ 0 ∨ rv.2 ≠ 0),
      0 < alphaRV K K_G M P_t U_l rv.1 rv.2)
    {P : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ} (hP : P.IsSymm)
    {u₁ u₂ : ℝ} (hu₂ : 0 ≤ u₂)
    (hoff : ∀ k j, k ≠ j → P k j = p5OffDiagUpdate K K_G a k₂ k₄ σnP ρ P_t U_l V_l k j)
    (hdiag : kktDiagQ K K_G M ρ u₂ P_t U_l *ᵥ P.diag + u₁ • (1 : Fin 2 × Fin K → ℝ) +
      kktDiagRHS K K_G M a k₂ k₄ σnP ρ u₂ P_t U_l V_l σ_l = 0)
    (hcompl : u₂ * (aISPLDMatUpperBound K K_G M P_t U_l P - Smax) = 0)
    (hUB : aISPLDMatUpperBound K K_G M P_t U_l P ≤ Smax)
    (htr : P.trace = Pmax) :
    (∀ P' : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ,
      P'.trace = Pmax → aISPLDMatUpperBound K K_G M P_t U_l P' ≤ Smax →
      objP5 K K_G a k₂ k₄ σnP ρ P_t U_l V_l σ_l P ≤
        objP5 K K_G a k₂ k₄ σnP ρ P_t U_l V_l σ_l P') ∧
    (∀ P' : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ,
      P'.trace = Pmax → aISPLDMatUpperBound K K_G M P_t U_l P' ≤ Smax → P' ≠ P →
      objP5 K K_G a k₂ k₄ σnP ρ P_t U_l V_l σ_l P <
        objP5 K K_G a k₂ k₄ σnP ρ P_t U_l V_l σ_l P') := by
  have hkkt := p5_isStdKKT K K_G M a k₂ k₄ σnP hρ Pmax Smax P_t U_l V_l σ_l hP hu₂ hoff hdiag
    hcompl hUB htr
  have hf_conv := convexOn_objP5_eucl K K_G a k₂ k₄ σnP hρ.le P_t U_l V_l σ_l
  have hf_sconv := strictConvexOn_objP5_eucl K K_G a k₂ k₄ σnP hρ P_t U_l V_l σ_l
  have hg_conv : ∀ _ : Unit, ConvexOn ℝ Set.univ
      (fun x : EuclideanSpace ℝ ((Fin 2 × Fin K) × (Fin 2 × Fin K)) ↦
        aISPLDMatUpperBound K K_G M P_t U_l (euclToMat x) - Smax) := fun _ ↦
    (convexOn_aISPLDMatUpperBound_eucl K K_G M P_t U_l hα).add_const (-Smax)
  have hf_diff := (hasGradientAt_objP5 K K_G a k₂ k₄ σnP ρ P_t U_l V_l σ_l
    (matToEucl P)).differentiableAt
  have hg_diff : ∀ _ : Unit, DifferentiableAt ℝ
      (fun x : EuclideanSpace ℝ ((Fin 2 × Fin K) × (Fin 2 × Fin K)) ↦
        aISPLDMatUpperBound K K_G M P_t U_l (euclToMat x) - Smax) (matToEucl P) := fun _ ↦
    (hasGradientAt_sub_const Smax
      (hasGradientAt_aISPLDMatUpperBound K K_G M P_t U_l (matToEucl P))).differentiableAt
  refine ⟨fun P' htr' hUB' ↦ ?_, fun P' htr' hUB' hne ↦ ?_⟩
  · have hy : matToEucl P' ∈ Optimization.stdConvexFeasibleSet Set.univ
        (fun _ : Unit ↦ fun x ↦ aISPLDMatUpperBound K K_G M P_t U_l (euclToMat x) - Smax)
        (traceCLM K) Pmax :=
      ⟨Set.mem_univ _, fun _ ↦ by simp [hUB'], by simp [htr']⟩
    simpa using hkkt.isMinOn hf_conv hg_conv hf_diff hg_diff hy
  · have hy : matToEucl P' ∈ Optimization.stdConvexFeasibleSet Set.univ
        (fun _ : Unit ↦ fun x ↦ aISPLDMatUpperBound K K_G M P_t U_l (euclToMat x) - Smax)
        (traceCLM K) Pmax :=
      ⟨Set.mem_univ _, fun _ ↦ by simp [hUB'], by simp [htr']⟩
    have hne' : matToEucl P' ≠ matToEucl P := fun h ↦
      hne (by rw [← euclToMat_matToEucl P', ← euclToMat_matToEucl P, h])
    simpa using hkkt.lt_of_ne_of_strictConvexOn hf_sconv hg_conv hf_diff hg_diff hy hne'

end P5StdKKTBridge

/-! ### 3. Algorithm 1 (`SCP-P`) Bisection Monotonicity & Algorithm 3 (`ADMM`) Outer Loop -/

section BisectionAndADMM

private lemma p5_lagrangian_trace_min (K K_G M : ℕ) {L : ℕ} (a : Fin L → ℂ) (k₂ k₄ σnP : ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (Pmax Smax : ℝ)
    (P_t U_l V_l : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) (σ_l : Fin 2 × Fin K → ℝ)
    (hα : ∀ rv ∈ (Finset.univ ×ˢ velRange M).filter
      (fun rv : Fin K_G × ℤ ↦ (rv.1 : ℕ) ≠ 0 ∨ rv.2 ≠ 0),
      0 < alphaRV K K_G M P_t U_l rv.1 rv.2)
    {P : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ}
    {u₁ u₂ : ℝ} (hu₂ : 0 ≤ u₂)
    (hoff : ∀ k j, k ≠ j → P k j = p5OffDiagUpdate K K_G a k₂ k₄ σnP ρ P_t U_l V_l k j)
    (hdiag : kktDiagQ K K_G M ρ u₂ P_t U_l *ᵥ P.diag + u₁ • (1 : Fin 2 × Fin K → ℝ) +
      kktDiagRHS K K_G M a k₂ k₄ σnP ρ u₂ P_t U_l V_l σ_l = 0)
    (htr : P.trace = Pmax)
    {P' : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ} (htr' : P'.trace = Pmax) :
    objP5 K K_G a k₂ k₄ σnP ρ P_t U_l V_l σ_l P +
        u₂ * (aISPLDMatUpperBound K K_G M P_t U_l P - Smax) ≤
      objP5 K K_G a k₂ k₄ σnP ρ P_t U_l V_l σ_l P' +
        u₂ * (aISPLDMatUpperBound K K_G M P_t U_l P' - Smax) := by
  let fL : EuclideanSpace ℝ ((Fin 2 × Fin K) × (Fin 2 × Fin K)) → ℝ := fun x ↦
    objP5 K K_G a k₂ k₄ σnP ρ P_t U_l V_l σ_l (euclToMat x) +
      u₂ * (aISPLDMatUpperBound K K_G M P_t U_l (euclToMat x) - Smax)
  have hf_conv : ConvexOn ℝ Set.univ fL := by
    refine ⟨convex_univ, fun x _ y _ a₁ b₁ ha hb hab ↦ ?_⟩
    have h1 := (convexOn_objP5_eucl K K_G a k₂ k₄ σnP hρ.le P_t U_l V_l σ_l).2
      (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    have h2 : ConvexOn ℝ Set.univ
        (fun z : EuclideanSpace ℝ ((Fin 2 × Fin K) × (Fin 2 × Fin K)) ↦
          aISPLDMatUpperBound K K_G M P_t U_l (euclToMat z) - Smax) :=
      (convexOn_aISPLDMatUpperBound_eucl K K_G M P_t U_l hα).add_const (-Smax)
    have h3 := h2.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    dsimp only [fL, smul_eq_mul] at h1 h3 ⊢
    nlinarith
  have hgrad : HasGradientAt fL
      (matToEucl (gradLagrangianP5 K K_G M a k₂ k₄ σnP ρ P_t U_l V_l σ_l
        (euclToMat (matToEucl P)) u₁ u₂) - u₁ • matToEucl 1) (matToEucl P) := by
    have hg1 := hasGradientAt_objP5 K K_G a k₂ k₄ σnP ρ P_t U_l V_l σ_l (matToEucl P)
    have hg2 := hasGradientAt_const_smul u₂
      (hasGradientAt_sub_const Smax
        (hasGradientAt_aISPLDMatUpperBound K K_G M P_t U_l (matToEucl P)))
    convert hasGradientAt_add hg1 hg2 using 1
    ext ⟨i, j⟩
    simp only [matToEucl_def, gradLagrangianP5_def, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hkkt : Optimization.IsStdKKT Set.univ fL (Empty.elim : Empty → _) (traceCLM K) Pmax
      (matToEucl P) Empty.elim u₁ := by
    refine ⟨Set.mem_univ _, by simp [htr], fun e ↦ e.elim, fun e ↦ e.elim, fun e ↦ e.elim, ?_⟩
    have hadj : (traceCLM K).adjoint u₁ = u₁ • matToEucl 1 := by
      refine ext_inner_left ℝ fun v ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_right, traceCLM_def,
        InnerProductSpace.toDual_apply_apply, real_inner_smul_right, real_inner_comm]
      simp [mul_comm, real_inner_comm]
    have hzero : gradLagrangianP5 K K_G M a k₂ k₄ σnP ρ P_t U_l V_l σ_l P u₁ u₂ = 0 :=
      (gradLagrangianP5_eq_zero_iff K K_G M a k₂ k₄ σnP hρ.ne' P_t U_l V_l σ_l P u₁ u₂).mpr
        ⟨hoff, hdiag⟩
    rw [hgrad.gradient, Fintype.sum_empty, add_zero, hadj, euclToMat_matToEucl, hzero]
    ext ⟨i, j⟩; simp [matToEucl_def]
  have hy : matToEucl P' ∈ Optimization.stdConvexFeasibleSet Set.univ (Empty.elim : Empty → _)
      (traceCLM K) Pmax :=
    ⟨Set.mem_univ _, fun e ↦ e.elim, by simp [htr']⟩
  simpa [fL] using hkkt.isMinOn hf_conv (fun e ↦ e.elim) hgrad.differentiableAt (fun e ↦ e.elim) hy

/-- **Algorithm 1 (`SCP-P`) bisection monotonicity**: for two `(P5)` KKT primal-dual pairs
`(P₁, u₁, u₂)` and `(P₂, u₁', u₂')` with `0 < ρ` and `0 ≤ u₂ < u₂'`, the sensing upper bound
`aISPLDMatUpperBound` decreases monotonically (`UB(P₂) ≤ UB(P₁)`), justifying bisection on `u₂`. -/
theorem scpP_bisection_monotone (K K_G M : ℕ) {L : ℕ} (a : Fin L → ℂ) (k₂ k₄ σnP : ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (Pmax Smax : ℝ)
    (P_t U_l V_l : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) (σ_l : Fin 2 × Fin K → ℝ)
    (hα : ∀ rv ∈ (Finset.univ ×ˢ velRange M).filter
      (fun rv : Fin K_G × ℤ ↦ (rv.1 : ℕ) ≠ 0 ∨ rv.2 ≠ 0),
      0 < alphaRV K K_G M P_t U_l rv.1 rv.2)
    {P₁ P₂ : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ}
    {u₁ u₂ u₁' u₂' : ℝ} (hu₂ : 0 ≤ u₂) (hlt : u₂ < u₂')
    (hoff₁ : ∀ k j, k ≠ j → P₁ k j = p5OffDiagUpdate K K_G a k₂ k₄ σnP ρ P_t U_l V_l k j)
    (hdiag₁ : kktDiagQ K K_G M ρ u₂ P_t U_l *ᵥ P₁.diag + u₁ • (1 : Fin 2 × Fin K → ℝ) +
      kktDiagRHS K K_G M a k₂ k₄ σnP ρ u₂ P_t U_l V_l σ_l = 0)
    (htr₁ : P₁.trace = Pmax)
    (hoff₂ : ∀ k j, k ≠ j → P₂ k j = p5OffDiagUpdate K K_G a k₂ k₄ σnP ρ P_t U_l V_l k j)
    (hdiag₂ : kktDiagQ K K_G M ρ u₂' P_t U_l *ᵥ P₂.diag + u₁' • (1 : Fin 2 × Fin K → ℝ) +
      kktDiagRHS K K_G M a k₂ k₄ σnP ρ u₂' P_t U_l V_l σ_l = 0)
    (htr₂ : P₂.trace = Pmax) :
    aISPLDMatUpperBound K K_G M P_t U_l P₂ ≤ aISPLDMatUpperBound K K_G M P_t U_l P₁ := by
  have h1 := p5_lagrangian_trace_min K K_G M a k₂ k₄ σnP hρ Pmax Smax P_t U_l V_l σ_l hα
    hu₂ hoff₁ hdiag₁ htr₁ htr₂
  have h2 := p5_lagrangian_trace_min K K_G M a k₂ k₄ σnP hρ Pmax Smax P_t U_l V_l σ_l hα
    (hu₂.trans hlt.le) hoff₂ hdiag₂ htr₂ htr₁
  have hdiff : 0 < u₂' - u₂ := sub_pos.mpr hlt
  have hmul : (u₂' - u₂) * aISPLDMatUpperBound K K_G M P_t U_l P₂ ≤
      (u₂' - u₂) * aISPLDMatUpperBound K K_G M P_t U_l P₁ := by linarith
  exact le_of_mul_le_mul_left hmul hdiff

/-- **Algorithm 3 (`ADMM` outer loop) rank-1 extraction and feasibility**: any fixed point
`(P, U, σ)` of the ADMM outer loop (`U + diag(σ) - P = 0`, `IsFeasibleP1Relaxed`) whose `U` has
rank `1` fixes the dual variable `V`, is feasible for the original rank-1 problem `(P1)`, and
recovers the subcarrier power vector `p⋆_k = μ⋆_k^2 + σ⋆_k` (`Algorithm 3`, lines 795–817). -/
theorem admm_outer_loop_fixedPoint_feasibleP1 {K K_G M : ℕ} {B σnC Pmax Cmin Smax : ℝ}
    {hC : Fin K → ℂ} {P U V : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ}
    {σ : Fin 2 × Fin K → ℝ}
    (hrel : IsFeasibleP1Relaxed K K_G M B σnC Pmax Cmin Smax hC P U σ)
    (hsplit : U + Matrix.diagonal σ - P = 0) (hrank : U.rank = 1) :
    admmDualUpdate V P U σ = V ∧
      IsFeasibleP1 K K_G M B σnC Pmax Cmin Smax hC P U σ ∧
      ∃ μ : Fin 2 × Fin K → ℝ, U = Matrix.vecMulVec μ μ ∧
        ∀ k : Fin 2 × Fin K, P.diag k = μ k ^ 2 + σ k := by
  rw [isFeasibleP1Relaxed_def] at hrel
  rw [isFeasibleP1_def]
  refine ⟨admmDualUpdate_eq_self_of_split hsplit,
    ⟨hrel.1, hrel.2.1, hrel.2.2.1, hrel.2.2.2.1, hrank, hrel.2.2.2.2.1, hrel.2.2.2.2.2⟩, ?_⟩
  obtain ⟨μ, hU⟩ := posSemidef_rank_one_eq_vecMulVec hrel.2.2.2.1 hrank
  refine ⟨μ, hU, fun k ↦ ?_⟩
  have hdiag := (admm_rank1_extraction hU hrel.2.2.2.2.1).2.2.1
  rw [hrel.2.2.2.2.2]; exact congrFun hdiag k

end BisectionAndADMM

/-! ### 4. Standing-Hypothesis Non-Vacuity & Counterexamples -/

section NonVacuityAndCounterexamples

private lemma trace_symm_diag_sq_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.IsSymm) {p u : ι → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hup : ∀ i, u i ≤ p i) :
    0 ≤ (S * Matrix.diagonal p * S * Matrix.diagonal p).trace -
      (S * Matrix.diagonal u * S * Matrix.diagonal u).trace := by
  have htr : ∀ d : ι → ℝ,
      (S * Matrix.diagonal d * S * Matrix.diagonal d).trace =
        ∑ i : ι, ∑ j : ι, S i j ^ 2 * (d i * d j) := fun d ↦ by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    simp only [↓reduceIte, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    simp only [↓reduceIte, hS.apply i j]; ring
  rw [htr p, htr u, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  have hdiff : S i j ^ 2 * (p i * p j) - S i j ^ 2 * (u i * u j) =
      S i j ^ 2 * (p i * p j - u i * u j) := by ring
  rw [hdiff]
  exact mul_nonneg (sq_nonneg _) (by nlinarith [hu i, hu j, hup i, hup j])

private lemma trace_rank2_mul_diagonal_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x y : ι → ℝ) {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) :
    0 ≤ ((Matrix.vecMulVec x x + Matrix.vecMulVec y y) * Matrix.diagonal d).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.add_apply,
    Matrix.vecMulVec_apply, Matrix.diagonal_apply]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  simp only [↓reduceIte]
  exact mul_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (hd i)

private lemma witness_zDC_pos :
    let μR : Fin 2 → ℝ := fun k ↦ if (k : ℕ) = 0 then 1 else 0
    let U := ofdmUMat μR 0
    let P := U + Matrix.diagonal (fun _ : Fin 2 × Fin 2 ↦ (1 / 2 : ℝ))
    0 < zDC 2 1 (fun _ : Fin 1 ↦ (1 : ℂ)) 0.024 19.145 1 P U := by
  intro μR U P
  let σ : Fin 2 × Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hU_diag : U = Matrix.diagonal (ofdmMeanVec μR 0) := by
    ext ⟨j₁, k₁⟩ ⟨j₂, k₂⟩
    fin_cases j₁ <;> fin_cases j₂ <;> fin_cases k₁ <;> fin_cases k₂ <;>
      simp [U, ofdmUMat_apply, ofdmMeanVec_apply, μR]
  have hP_diag : P = Matrix.diagonal (fun i ↦ ofdmMeanVec μR 0 i + σ i) := by
    rw [show P = U + Matrix.diagonal σ from rfl, hU_diag, Matrix.diagonal_add]
  have hu0 : ∀ i, 0 ≤ ofdmMeanVec μR 0 i := fun ⟨j, k⟩ ↦ by
    fin_cases j <;> fin_cases k <;> simp [ofdmMeanVec_apply, μR]
  have hup : ∀ i, ofdmMeanVec μR 0 i ≤ ofdmMeanVec μR 0 i + σ i := fun i ↦ by norm_num [σ]
  have hp0 : ∀ i, 0 ≤ ofdmMeanVec μR 0 i + σ i := fun i ↦ (hu0 i).trans (hup i)
  have hdata : ∀ (c : Fin 1 → ℂ) (r : ℕ),
      0 ≤ zData2 2 c 1 r P ∧ 0 ≤ zData4 2 c 1 r P U := fun c r ↦ by
    refine ⟨?_, ?_⟩
    · rw [zData2_def, AData_def, hP_diag]
      have h1 := trace_rank2_mul_diagonal_nonneg (aDataR 2 c r) (aDataI 2 c r) hp0
      linarith
    · rw [zData4_def]
      have htr : 0 ≤ (AData 2 c r * P).trace := by
        rw [AData_def, hP_diag]; exact trace_rank2_mul_diagonal_nonneg _ _ hp0
      have hdiff : 0 ≤ (AData 2 c r * P * AData 2 c r * P).trace -
          (AData 2 c r * U * AData 2 c r * U).trace := by
        rw [hP_diag, hU_diag]; exact trace_symm_diag_sq_nonneg (AData_isSymm 2 c r) hu0 hup
      nlinarith [sq_nonneg (AData 2 c r * P).trace]
  have hexp : Complex.exp (2 * Real.pi * Complex.I / 2) = -1 := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I / 2 = Real.pi * Complex.I by ring,
      Complex.exp_pi_mul_I]
  have hb1_of_real : ∀ (c : Fin 1 → ℂ) (r : ℝ), c 0 = (r : ℂ) →
      bCP1 2 1 c 0 = fun k ↦ ((![r, -r] k : ℝ) : ℂ) := fun c r hc ↦ by
    ext k; fin_cases k <;>
      simp [bCP1_apply, idftVec_apply, aCP1_apply, hc, Fin.sum_univ_two,
        Matrix.unnormalizedDftMatrix_apply, hexp]
  have hb2_zero : ∀ (c : Fin 1 → ℂ), bCP2 2 1 c 0 = 0 := fun c ↦ by
    ext k; fin_cases k <;> simp [bCP2_apply, idftVec_apply, aCP2_apply, Fin.sum_univ_two]
  have haT0 : aTilde (fun _ : Fin 1 ↦ (1 : ℂ)) 0 = ((2 / Real.pi : ℝ) : ℂ) := by
    have hsinc : sincPi (2⁻¹ : ℝ) = 2 / Real.pi := by
      rw [sincPi_def, Real.sinc_of_ne_zero (by positivity),
        show Real.pi * (2⁻¹ : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]; ring
    rw [aTilde_def, Fin.sum_univ_one]; simp [hsinc]
  have hdiagU : ∀ N : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ,
      (N * U).trace = N (0, 0) (0, 0) := fun N ↦ by
    rw [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    simp [U, ofdmUMat_apply, ofdmMeanVec_apply, μR]
  have hcp2 : 0 < zCP2 2 1 (fun _ : Fin 1 ↦ (1 : ℂ)) 1 0 P U := by
    rw [zCP2_def, trace_add, trace_smul, nsmul_eq_mul, Nat.cast_ofNat, BCP_def, BCP1_def,
      BCP2_def, hP_diag, Matrix.add_mul, trace_add]
    have h1 := trace_rank2_mul_diagonal_nonneg
      (bCP1R 2 1 (fun _ : Fin 1 ↦ (1 : ℂ)) 0) (bCP1I 2 1 (fun _ : Fin 1 ↦ (1 : ℂ)) 0) hp0
    have h2 := trace_rank2_mul_diagonal_nonneg
      (bCP2R 2 1 (fun _ : Fin 1 ↦ (1 : ℂ)) 0) (bCP2I 2 1 (fun _ : Fin 1 ↦ (1 : ℂ)) 0) hp0
    have hDU : (DCP 2 1 (fun _ : Fin 1 ↦ (1 : ℂ)) 0 * U).trace = 0 := by
      rw [hdiagU, DCP_def, bCP2R_def, bCP2I_def, hb2_zero]
      simp [Matrix.vecMulVec_apply, cRealPart_apply, cImagPart_apply]
    linarith
  have hcp4_of_real : ∀ (c : Fin 1 → ℂ) (r : ℝ), c 0 = (r : ℂ) →
      0 ≤ zCP4 2 1 c 1 0 P U := fun c r hc ↦ by
    have h1 := hb1_of_real c r hc
    have h2 := hb2_zero c
    have hB2_0 : BCP2 2 1 c 0 = 0 := by
      ext i j; simp [BCP2_def, bCP2R_def, bCP2I_def, h2, Matrix.vecMulVec_apply,
        cRealPart_apply, cImagPart_apply]
    have hD_0 : DCP 2 1 c 0 = 0 := by
      ext i j; simp [DCP_def, bCP2R_def, bCP2I_def, h2, Matrix.vecMulVec_apply,
        cRealPart_apply, cImagPart_apply]
    have hB_eq : BCP 2 1 c 0 = BCP1 2 1 c 0 := by rw [BCP_def, hB2_0, add_zero]
    have hE_eq : ECP 2 1 c 0 = BCP1 2 1 c 0 := by
      rw [ECP_def, hB2_0, hD_0]; simp
    rw [zCP4_def, hB_eq, hB2_0, hD_0, hE_eq]
    have htr_nn : 0 ≤ (BCP1 2 1 c 0 * P).trace := by
      rw [BCP1_def, hP_diag]; exact trace_rank2_mul_diagonal_nonneg _ _ hp0
    have hdiff : 0 ≤ (BCP1 2 1 c 0 * P * BCP1 2 1 c 0 * P).trace -
        (BCP1 2 1 c 0 * U * BCP1 2 1 c 0 * U).trace := by
      rw [hP_diag, hU_diag]; exact trace_symm_diag_sq_nonneg (BCP1_isSymm 2 1 c 0) hu0 hup
    have hsq2 : (BCP1 2 1 c 0 * U * (BCP1 2 1 c 0)ᵀ * U).trace =
        (BCP1 2 1 c 0 * U * BCP1 2 1 c 0 * U).trace := by
      rw [(BCP1_isSymm 2 1 c 0).eq]
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.transpose_zero, smul_zero, trace_zero,
      add_zero]
    rw [hsq2]
    nlinarith [sq_nonneg (BCP1 2 1 c 0 * P).trace]
  rw [zDC_def]
  have hcp4_a : 0 ≤ zCP4 2 1 (fun _ : Fin 1 ↦ (1 : ℂ)) 1 0 P U :=
    hcp4_of_real _ 1 rfl
  have hcp4_aT : 0 ≤ zCP4Tilde 2 1 (fun _ : Fin 1 ↦ (1 : ℂ)) 1 0 P U := by
    rw [zCP4Tilde_def]; exact hcp4_of_real _ (2 / Real.pi) (by simp [aTildeVec_apply, haT0])
  have hsum1 : 0 < ∑ n ∈ Finset.range 1,
      ((0.024 : ℝ) * zCP2 2 1 (fun _ : Fin 1 ↦ (1 : ℂ)) 1 n P U + (3 * 19.145 / 4) *
        (zCP4 2 1 (fun _ : Fin 1 ↦ (1 : ℂ)) 1 n P U +
          zCP4Tilde 2 1 (fun _ : Fin 1 ↦ (1 : ℂ)) 1 n P U)) := by
    rw [Finset.sum_range_one]; nlinarith
  have hsum2 : 0 ≤ ∑ n ∈ Finset.Ico 1 (2 + 1),
      ((0.024 : ℝ) * zData2 2 (fun _ : Fin 1 ↦ (1 : ℂ)) 1 (n - 1) P + (3 * 19.145 / 4) *
        (zData4 2 (fun _ : Fin 1 ↦ (1 : ℂ)) 1 (n - 1) P U +
          zData4Tilde 2 (fun _ : Fin 1 ↦ (1 : ℂ)) 1 (n - 1) P U)) := by
    refine Finset.sum_nonneg fun n _ ↦ ?_
    have hd1 := hdata (fun _ : Fin 1 ↦ (1 : ℂ)) (n - 1)
    have hd2 := hdata (aTildeVec (fun _ : Fin 1 ↦ (1 : ℂ))) (n - 1)
    rw [zData4Tilde_def]; nlinarith
  linarith

/-- Unconditional non-degenerate joint witness for `(P1)` (`K = 2, K_G = 1, M = 2, L = 1, B = 1,
σnC = 1, σnP = 1, k₂ = 0.024, k₄ = 19.145, Pmax = 4, Cmin = 0, Smax = 10`) with `U ≠ 0`, `σ ≠ 0`,
`U.rank = 1`, `IsFeasibleP1`, `0 < zDC`, and `0 < commRateMat`. -/
theorem iscap_joint_nonvacuity :
    let K : ℕ := 2; let K_G : ℕ := 1; let M : ℕ := 2; let L : ℕ := 1
    let B : ℝ := 1; let σnC : ℝ := 1; let σnP : ℝ := 1
    let k₂ : ℝ := 0.024; let k₄ : ℝ := 19.145
    let Pmax : ℝ := 4; let Cmin : ℝ := 0; let Smax : ℝ := 10
    let hC : Fin K → ℂ := fun _ ↦ 1
    let a : Fin L → ℂ := fun _ ↦ 1
    ∃ (P U : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ) (σ : Fin 2 × Fin K → ℝ),
      U ≠ 0 ∧ σ ≠ 0 ∧ U.rank = 1 ∧
        IsFeasibleP1 K K_G M B σnC Pmax Cmin Smax hC P U σ ∧
        0 < zDC K K_G a k₂ k₄ σnP P U ∧
        0 < commRateMat K B σnC hC σ := by
  intro K K_G M L B σnC σnP k₂ k₄ Pmax Cmin Smax hC a
  let μR : Fin 2 → ℝ := fun k ↦ if (k : ℕ) = 0 then 1 else 0
  let U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := ofdmUMat μR 0
  let σ : Fin 2 × Fin 2 → ℝ := fun _ ↦ 1 / 2
  let P : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := U + Matrix.diagonal σ
  have hU_diag : U = Matrix.diagonal (ofdmMeanVec μR 0) := by
    ext ⟨j₁, k₁⟩ ⟨j₂, k₂⟩
    fin_cases j₁ <;> fin_cases j₂ <;> fin_cases k₁ <;> fin_cases k₂ <;>
      simp [U, ofdmUMat_apply, ofdmMeanVec_apply, μR]
  have hP_diag : P = Matrix.diagonal (fun i ↦ ofdmMeanVec μR 0 i + σ i) := by
    rw [show P = U + Matrix.diagonal σ from rfl, hU_diag, Matrix.diagonal_add]
  have hPtr : P.trace = 3 := by
    rw [hP_diag, Matrix.trace_diagonal, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp [ofdmMeanVec_apply, μR, σ]; norm_num
  have hrate : commRateMat 2 1 1 (fun _ : Fin 2 ↦ (1 : ℂ)) σ = Real.log 3 := by
    rw [commRateMat_eq_sum_log (by norm_num) (by norm_num) _ (fun _ ↦ by norm_num [σ])]
    have hterm : ∀ i : Fin 2 × Fin 2,
        Real.log (1 + 2 * ((2 : ℕ) : ℝ) * ‖(1 : ℂ)‖ ^ 2 * σ i / (1 * 1)) = Real.log 3 := fun i ↦ by
      congr 1; simp [σ]; norm_num
    simp_rw [hterm]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  have hS : (Finset.univ ×ˢ velRange 2).filter
      (fun rv : Fin 1 × ℤ ↦ (rv.1 : ℕ) ≠ 0 ∨ rv.2 ≠ 0) =
      {((0 : Fin 1), (-1 : ℤ))} := by
    rw [velRange_def]; decide
  have hUB : aISPLDMat 2 1 2 P U ≤ 10 := by
    rw [aISPLDMat_def, hS, Finset.sum_singleton, hPtr, gTildeRV_def, gTilde2_def]
    have hsqP : (∑ i : Fin 2 × Fin 2, P.diag i ^ 2) = 3 := by
      rw [hP_diag, Matrix.diag_diagonal, Fintype.sum_prod_type, Fin.sum_univ_two,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp [ofdmMeanVec_apply, μR, σ]; norm_num
    have hsqU : (∑ i : Fin 2 × Fin 2, U.diag i ^ 2) = 1 := by
      rw [hU_diag, Matrix.diag_diagonal, Fintype.sum_prod_type, Fin.sum_univ_two,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp [ofdmMeanVec_apply, μR]
    rw [hsqP, hsqU]
    have hR0 : fSensingR 2 2 ((0 : Fin 1) : ℕ) (-1 : ℤ) = 0 := by
      ext i; simp [fSensingR_apply]
    have hI0 : fSensingI 2 2 ((0 : Fin 1) : ℕ) (-1 : ℤ) = 0 := by
      ext i; simp [fSensingI_apply]
    rw [hR0, hI0]
    have hsqrt : Real.sqrt 8 ≤ 16 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    norm_num at hsqrt ⊢; linarith
  have hrank : U.rank = 1 := ofdmUMat_rank_eq_one fun h0 ↦ by
    have h00 := congrFun h0 (0, 0); simp [ofdmMeanVec_apply, μR] at h00
  dsimp only [K, K_G, M, L, B, σnC, σnP, k₂, k₄, Pmax, Cmin, Smax, hC, a]
  refine ⟨P, U, σ, ?_, ?_, hrank, ?_, witness_zDC_pos, ?_⟩
  · intro h0
    have h00 := congrFun (congrFun h0 (0, 0)) (0, 0)
    simp [U, ofdmUMat_apply, ofdmMeanVec_apply, μR] at h00
  · intro h0
    have h00 := congrFun h0 (0, 0); norm_num [σ] at h00
  · rw [isFeasibleP1_def]
    exact ⟨by linarith, by rw [hrate]; exact (Real.log_pos (by norm_num)).le, hUB,
      ofdmUMat_posSemidef μR 0, hrank, fun _ ↦ by norm_num [σ], rfl⟩
  · rw [hrate]; exact Real.log_pos (by norm_num)

/-- Non-degenerate witness (`K = 2, K_G = 1, M = 2, L = 1, a = ![1], k₂ = 0.024,
k₄ = 19.145, P_t = I, U_l = 0, P = I, u₂ = 1`) satisfying all standing OFDM hypotheses (`K_G ≤ K`,
`L ≤ K_G`, `0 < k₂`, `0 < k₄`, `0 < alphaRV`) showing that writing the scalar `-u₂ M(K_G M - 1)`
without multiplying by the all-ones vector `1` in `eq_p^D` (line 674) fails to broadcast across
coordinates and mismatches the diagonal KKT gradient `∂L/∂p`. -/
theorem eq_pD_scalar_typo_counterexample :
    let K : ℕ := 2; let K_G : ℕ := 1; let M : ℕ := 2; let L : ℕ := 1
    let a : Fin L → ℂ := ![1]
    let k₂ : ℝ := 24 / 1000; let k₄ : ℝ := 19145 / 1000; let σnP : ℝ := 1; let ρ : ℝ := 1
    let u₁ : ℝ := 2; let u₂ : ℝ := 1
    let P_t : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ := 1
    let U_l : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ := 0
    let V_l : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ := 0
    let σ_l : Fin 2 × Fin K → ℝ := 0
    let P : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℝ := 1
    let scalarTerm : ℝ := -u₂ * (M : ℝ) * ((K_G : ℝ) * (M : ℝ) - 1)
    let qSingle : Fin 2 × Fin K → ℝ :=
      Pi.single (0, 0) scalarTerm - (gradP_G K K_G a k₂ k₄ σnP P_t U_l).diag +
        ρ • (-U_l.diag - σ_l + V_l.diag)
    K_G ≤ K ∧ L ≤ K_G ∧ 0 < k₂ ∧ 0 < k₄ ∧
      (∀ rv ∈ (Finset.univ ×ˢ velRange M).filter
        (fun rv : Fin K_G × ℤ ↦ (rv.1 : ℕ) ≠ 0 ∨ rv.2 ≠ 0),
        0 < alphaRV K K_G M P_t U_l rv.1 rv.2) ∧
      scalarTerm = -2 ∧
      qSingle (1, 0) ≠ kktDiagRHS K K_G M a k₂ k₄ σnP ρ u₂ P_t U_l V_l σ_l (1, 0) ∧
      (kktDiagQ K K_G M ρ u₂ P_t U_l *ᵥ P.diag + u₁ • (1 : Fin 2 × Fin K → ℝ) + qSingle) (1, 0) ≠
        (gradLagrangianP5 K K_G M a k₂ k₄ σnP ρ P_t U_l V_l σ_l P u₁ u₂).diag (1, 0) := by
  intro K K_G M L a k₂ k₄ σnP ρ u₁ u₂ P_t U_l V_l σ_l P scalarTerm qSingle
  have hsc : scalarTerm = -2 := by dsimp [scalarTerm, u₂, M, K_G]; norm_num
  have hα : ∀ rv ∈ (Finset.univ ×ˢ velRange M).filter
      (fun rv : Fin K_G × ℤ ↦ (rv.1 : ℕ) ≠ 0 ∨ rv.2 ≠ 0),
      0 < alphaRV K K_G M P_t U_l rv.1 rv.2 := by
    intro rv _
    rw [alphaRV_def, gTildeRV_def, gTilde2_def]
    have hU0 : ∑ i : Fin 2 × Fin K, U_l.diag i ^ 2 = 0 := by simp [U_l]
    have hP1 : ∑ i : Fin 2 × Fin K, P_t.diag i ^ 2 = 4 := by
      simp [P_t, K, Finset.sum_const, Fintype.card_prod]
    rw [hU0, hP1]
    have hpos : 0 < (fSensingR K M (rv.1 : ℕ) rv.2 ⬝ᵥ P_t.diag) ^ 2 +
        (fSensingI K M (rv.1 : ℕ) rv.2 ⬝ᵥ P_t.diag) ^ 2 + 2 * (M : ℝ) * 4 + -(2 * (M : ℝ) * 0) := by
      dsimp [M]; positivity
    exact mul_pos (by norm_num) (Real.sqrt_pos.mpr hpos)
  have hdiff : qSingle (1, 0) -
      kktDiagRHS K K_G M a k₂ k₄ σnP ρ u₂ P_t U_l V_l σ_l (1, 0) = -scalarTerm := by
    simp only [qSingle, kktDiagRHS_def, scalarTerm, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      Pi.one_apply, smul_eq_mul, mul_one, Pi.single_apply]
    have hne : ((1 : Fin 2), (0 : Fin K)) ≠ ((0 : Fin 2), (0 : Fin K)) := by decide
    simp [hne]; ring
  have hqne : qSingle (1, 0) ≠ kktDiagRHS K K_G M a k₂ k₄ σnP ρ u₂ P_t U_l V_l σ_l (1, 0) := by
    intro h; linarith
  have hgradne :
      (kktDiagQ K K_G M ρ u₂ P_t U_l *ᵥ P.diag + u₁ • (1 : Fin 2 × Fin K → ℝ) + qSingle) (1, 0) ≠
        (gradLagrangianP5 K K_G M a k₂ k₄ σnP ρ P_t U_l V_l σ_l P u₁ u₂).diag (1, 0) := by
    rw [gradLagrangianP5_diag]
    simp only [Pi.add_apply]
    intro h; linarith
  exact ⟨by omega, by omega, by norm_num [k₂], by norm_num [k₄], hα, hsc, hqne, hgradne⟩

end NonVacuityAndCounterexamples

end Papers.arxiv_2311_00104

end
