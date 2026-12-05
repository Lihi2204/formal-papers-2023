module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadhossein Mohammadisiahroudi, Brandon
   Augustino, Pouya Sampourmahani, Tamás Terlaky, "Quantum computing inspired iterative
   refinement for semidefinite optimization", arXiv:2312.11253,
   https://arxiv.org/abs/2312.11253, DOI: https://doi.org/10.1007/s10107-024-02183-z. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.SymmetricBarrier
public import Papers.arxiv_2312_11253.CentralPath

import TauCeti.Analysis.Matrix.Sqrt

/-!
# Monteiro–Zhang Scaling Family and Classical Short-Step Feasible IPM

Formalizes Table 1 (`\label{t:P}`, lines 487–503) and Algorithm 1
(`\label{alg:IPM}`, lines 504–522) of Mohammadisiahroudi, Augustino, Sampourmahani, and Terlaky
(`arXiv:2312.11253`), *Quantum Computing Inspired Iterative Refinement for Semidefinite
Optimization*.

## Main declarations

- **Table 1 scaling family (AHO, HKM, Dual HKM, and Nesterov–Todd)**: `ahoScalingMatrix`,
  `isUnit_ahoScalingMatrix`, `zhangTransform_ahoScalingMatrix`, `hkmScalingMatrix`,
  `isUnit_hkmScalingMatrix`, `zhangTransform_hkmScalingMatrix_mul`, `dualHkmScalingMatrix`,
  `isUnit_dualHkmScalingMatrix`, `zhangTransform_dualHkmScalingMatrix_mul`,
  `isUnit_sdpNtScalingG`, `sdpNtMatrixW_eq_inv_sqrt_mul_sqrt_mul_inv_sqrt`,
  `sdpNtScalingG_eq_inv_sqrt_sdpNtMatrixW`.
- **Classical short-step feasible IPM and `Fin 2` trajectory witnesses**:
  `classicalIpmIterBound`, `IsClassicalShortStepIpmStep`, `IsClassicalShortStepIpmRun`,
  `classicalShortStepIpm_converges`, `exists_classicalShortStepIpmRun_pos_neg_fin_two`.

## Source correspondence

`sn-article.tex`, Section 2.1:
- `\label{t:P}`, `\label{e:NTdir}` (lines 487–503): AHO, HKM, Dual HKM, and Nesterov–Todd scaling
  matrices and symmetrized products.
- `\label{alg:IPM}` (lines 504–522): classical short-step feasible IPM trajectory and polynomial
  $\mathcal{O}(\sqrt{n} \ln(n \mu_0 / \epsilon))$ iteration complexity
  (`classicalShortStepIpm_converges`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_11253

open Matrix

/-! ### 1. Scaling Choices (AHO, HKM, Dual HKM, and Nesterov–Todd) -/

section ScalingFamily
open Ring
open scoped MatrixOrder

/-- Alizadeh–Haeberly–Overton (AHO) scaling matrix $P = I$. -/
def ahoScalingMatrix (n : Type*) [DecidableEq n] : Matrix n n ℝ := 1

lemma ahoScalingMatrix_def (n : Type*) [DecidableEq n] :
    ahoScalingMatrix n = (1 : Matrix n n ℝ) := by rfl

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `ahoScalingMatrix n` is nonsingular (`IsUnit`). -/
theorem isUnit_ahoScalingMatrix : IsUnit (ahoScalingMatrix n) := by
  rw [ahoScalingMatrix_def]; exact isUnit_one

/-- Under AHO scaling $P = I$, `zhangTransform` reduces to $\frac{1}{2}(M + M^\top)$. -/
theorem zhangTransform_ahoScalingMatrix (M : Matrix n n ℝ) :
    zhangTransform (ahoScalingMatrix n) M = (1 / 2 : ℝ) • (M + Mᵀ) := by
  simp [zhangTransform_def, ahoScalingMatrix_def]

/-- Helmberg–Kojima–Monteiro (HKM) scaling matrix $P = S^{1/2}$. -/
noncomputable def hkmScalingMatrix (S : Matrix n n ℝ) : Matrix n n ℝ := CFC.sqrt S

lemma hkmScalingMatrix_def (S : Matrix n n ℝ) : hkmScalingMatrix S = CFC.sqrt S := by rfl

/-- For `S.PosDef`, `hkmScalingMatrix S` is nonsingular (`IsUnit`). -/
theorem isUnit_hkmScalingMatrix {S : Matrix n n ℝ} (hS : S.PosDef) :
    IsUnit (hkmScalingMatrix S) := by
  rw [hkmScalingMatrix_def]; exact hS.isStrictlyPositive.isUnit_cfcSqrt S

private lemma zhangTransform_eq_of_isSymm {P M : Matrix n n ℝ} (h : (P * M * P⁻¹).IsSymm) :
    zhangTransform P M = P * M * P⁻¹ := by
  have ht : P⁻¹ᵀ * Mᵀ * Pᵀ = P * M * P⁻¹ := by
    calc P⁻¹ᵀ * Mᵀ * Pᵀ = (P * M * P⁻¹)ᵀ := by rw [transpose_mul, transpose_mul, Matrix.mul_assoc]
      _ = P * M * P⁻¹ := h.eq
  rw [zhangTransform_def, ht, ← two_smul ℝ (P * M * P⁻¹), smul_smul]; norm_num

/-- Under HKM scaling $P = S^{1/2}$ with `X.IsSymm` and `S.PosDef`,
$H_{S^{1/2}}(X S) = S^{1/2} X S^{1/2}$. -/
theorem zhangTransform_hkmScalingMatrix_mul {X S : Matrix n n ℝ}
    (hX : X.IsSymm) (hS : S.PosDef) :
    zhangTransform (hkmScalingMatrix S) (X * S) = CFC.sqrt S * X * CFC.sqrt S := by
  obtain ⟨hRs, hRsq, hRdet, -, -⟩ := posDef_cfcSqrt_props hS
  set R := CFC.sqrt S
  have h1 : R * (X * S) * R⁻¹ = R * X * R := by
    calc R * (X * S) * R⁻¹ = R * X * R * (R * R⁻¹) := by rw [← hRsq]; simp only [Matrix.mul_assoc]
      _ = R * X * R := by rw [mul_nonsing_inv R hRdet, Matrix.mul_one]
  rw [hkmScalingMatrix_def, zhangTransform_eq_of_isSymm (by
    rw [h1, IsSymm, transpose_mul, transpose_mul, hRs.eq, hX.eq, Matrix.mul_assoc]), h1]

/-- Dual HKM scaling matrix $P = X^{-1/2}$ (`(CFC.sqrt X)⁻¹`). -/
noncomputable def dualHkmScalingMatrix (X : Matrix n n ℝ) : Matrix n n ℝ := (CFC.sqrt X)⁻¹

lemma dualHkmScalingMatrix_def (X : Matrix n n ℝ) :
    dualHkmScalingMatrix X = (CFC.sqrt X)⁻¹ := by rfl

/-- For `X.PosDef`, `dualHkmScalingMatrix X` is nonsingular (`IsUnit`). -/
theorem isUnit_dualHkmScalingMatrix {X : Matrix n n ℝ} (hX : X.PosDef) :
    IsUnit (dualHkmScalingMatrix X) := by
  obtain ⟨-, -, hQdet, -, -⟩ := posDef_cfcSqrt_props hX
  rw [dualHkmScalingMatrix_def, isUnit_iff_isUnit_det]; exact isUnit_nonsing_inv_det _ hQdet

/-- Under dual HKM scaling $P = X^{-1/2}$ with `X.PosDef` and `S.IsSymm`,
$H_{X^{-1/2}}(X S) = X^{1/2} S X^{1/2}$. -/
theorem zhangTransform_dualHkmScalingMatrix_mul {X S : Matrix n n ℝ}
    (hX : X.PosDef) (hS : S.IsSymm) :
    zhangTransform (dualHkmScalingMatrix X) (X * S) = CFC.sqrt X * S * CFC.sqrt X := by
  obtain ⟨hQs, hQsq, hQdet, -, -⟩ := posDef_cfcSqrt_props hX
  set Q := CFC.sqrt X
  have h1 : Q⁻¹ * (X * S) * Q⁻¹⁻¹ = Q * S * Q := by
    rw [nonsing_inv_nonsing_inv Q hQdet, ← hQsq]
    calc Q⁻¹ * (Q * Q * S) * Q = (Q⁻¹ * Q) * Q * S * Q := by simp only [Matrix.mul_assoc]
      _ = Q * S * Q := by rw [nonsing_inv_mul Q hQdet, Matrix.one_mul]
  rw [dualHkmScalingMatrix_def, zhangTransform_eq_of_isSymm (by
    rw [h1, IsSymm, transpose_mul, transpose_mul, hQs.eq, hS.eq, Matrix.mul_assoc]), h1]

/-- For `X.PosDef` and `S.PosDef`, `sdpNtScalingG X S` is nonsingular (`IsUnit`). -/
theorem isUnit_sdpNtScalingG {X S : Matrix n n ℝ} (hX : X.PosDef) (hS : S.PosDef) :
    IsUnit (sdpNtScalingG X S) := (sdpNtScalingG_posDef hX hS).isUnit

/-- **Dual square-root formula for the Nesterov–Todd matrix**: for positive definite `S`,
$W = S^{-1/2} (S^{1/2} X S^{1/2})^{1/2} S^{-1/2}$. -/
theorem sdpNtMatrixW_eq_inv_sqrt_mul_sqrt_mul_inv_sqrt {X S : Matrix n n ℝ} (hS : S.PosDef) :
    sdpNtMatrixW X S =
      (CFC.sqrt S)⁻¹ * CFC.sqrt (CFC.sqrt S * X * CFC.sqrt S) * (CFC.sqrt S)⁻¹ := by
  rw [sdpNtMatrixW_def]; exact hS.geometricMean_ringInverse_eq_sqrt_mul_mul_sqrt

/-- **Nesterov–Todd scaling identity**: for positive definite `X` and `S`,
`sdpNtScalingG X S = (CFC.sqrt (sdpNtMatrixW X S))⁻¹`. -/
theorem sdpNtScalingG_eq_inv_sqrt_sdpNtMatrixW {X S : Matrix n n ℝ}
    (hX : X.PosDef) (hS : S.PosDef) :
    sdpNtScalingG X S = (CFC.sqrt (sdpNtMatrixW X S))⁻¹ := by
  rw [(sdpNtMatrixW_posDef hX hS).posSemidef.inv_sqrt, sdpNtMatrixW_def, sdpNtScalingG_def,
    hS.inv_geometricMean_ringInverse hX]

end ScalingFamily

/-! ### 2. Classical Short-Step Feasible IPM and `Fin 2` Trajectory Witnesses -/

section ClassicalShortStepIPM

/-- Explicit polynomial iteration complexity bound
$\lceil \frac{\sqrt{n}}{\delta} \ln(\frac{n \mu_0}{\epsilon}) \rceil$ for the classical short-step
feasible SDO IPM. -/
noncomputable def classicalIpmIterBound (n : ℕ) (δ μ₀ ε : ℝ) : ℕ :=
  Nat.ceil ((Real.sqrt n / δ) * Real.log (n * μ₀ / ε))

lemma classicalIpmIterBound_def (n : ℕ) (δ μ₀ ε : ℝ) :
    classicalIpmIterBound n δ μ₀ ε = Nat.ceil ((Real.sqrt n / δ) * Real.log (n * μ₀ / ε)) := by rfl

/-- Single-iteration transition predicate for `IsClassicalShortStepIpmRun`. -/
def IsClassicalShortStepIpmStep {n : ℕ} {m : Type*} [Fintype m]
    (A : m → Matrix (Fin n) (Fin n) ℝ) (b : m → ℝ) (C : Matrix (Fin n) (Fin n) ℝ)
    (γ δ ε : ℝ) (Xk Xk1 : Matrix (Fin n) (Fin n) ℝ) (yk yk1 : m → ℝ)
    (Sk Sk1 : Matrix (Fin n) (Fin n) ℝ) (μk μk1 : ℝ) : Prop :=
  ((Xk * Sk).trace ≤ ε → Xk1 = Xk ∧ yk1 = yk ∧ Sk1 = Sk ∧ μk1 = μk) ∧
  ((Xk * Sk).trace > ε →
    ∃ (P ΔX ΔS : Matrix (Fin n) (Fin n) ℝ) (Δy : m → ℝ) (σ α : ℝ),
      IsUnit P ∧ 0 ≤ σ ∧ σ < 1 ∧ 0 < α ∧ α ≤ 1 ∧ δ / Real.sqrt n ≤ α * (1 - σ) ∧
      IsSymmSdoNewtonStep A P Xk Sk σ μk ΔX Δy ΔS ∧
      Xk1 = Xk + α • ΔX ∧ yk1 = yk + α • Δy ∧ Sk1 = Sk + α • ΔS ∧
      (Xk1 * Sk1).trace = (n : ℝ) * μk1 ∧ IsInFrobeniusNeighborhood A b C γ Xk1 yk1 Sk1)

lemma isClassicalShortStepIpmStep_def {n : ℕ} {m : Type*} [Fintype m]
    (A : m → Matrix (Fin n) (Fin n) ℝ) (b : m → ℝ) (C : Matrix (Fin n) (Fin n) ℝ)
    (γ δ ε : ℝ) (Xk Xk1 : Matrix (Fin n) (Fin n) ℝ) (yk yk1 : m → ℝ)
    (Sk Sk1 : Matrix (Fin n) (Fin n) ℝ) (μk μk1 : ℝ) :
    IsClassicalShortStepIpmStep A b C γ δ ε Xk Xk1 yk yk1 Sk Sk1 μk μk1 =
      (((Xk * Sk).trace ≤ ε → Xk1 = Xk ∧ yk1 = yk ∧ Sk1 = Sk ∧ μk1 = μk) ∧
      ((Xk * Sk).trace > ε →
        ∃ (P ΔX ΔS : Matrix (Fin n) (Fin n) ℝ) (Δy : m → ℝ) (σ α : ℝ),
          IsUnit P ∧ 0 ≤ σ ∧ σ < 1 ∧ 0 < α ∧ α ≤ 1 ∧ δ / Real.sqrt n ≤ α * (1 - σ) ∧
          IsSymmSdoNewtonStep A P Xk Sk σ μk ΔX Δy ΔS ∧
          Xk1 = Xk + α • ΔX ∧ yk1 = yk + α • Δy ∧ Sk1 = Sk + α • ΔS ∧
          (Xk1 * Sk1).trace = (n : ℝ) * μk1 ∧
          IsInFrobeniusNeighborhood A b C γ Xk1 yk1 Sk1)) := by rfl

@[simp, grind =] lemma isClassicalShortStepIpmStep_iff {n : ℕ} {m : Type*} [Fintype m]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {b : m → ℝ} {C : Matrix (Fin n) (Fin n) ℝ}
    {γ δ ε : ℝ} {Xk Xk1 : Matrix (Fin n) (Fin n) ℝ} {yk yk1 : m → ℝ}
    {Sk Sk1 : Matrix (Fin n) (Fin n) ℝ} {μk μk1 : ℝ} :
    IsClassicalShortStepIpmStep A b C γ δ ε Xk Xk1 yk yk1 Sk Sk1 μk μk1 ↔
      ((Xk * Sk).trace ≤ ε → Xk1 = Xk ∧ yk1 = yk ∧ Sk1 = Sk ∧ μk1 = μk) ∧
      ((Xk * Sk).trace > ε →
        ∃ (P ΔX ΔS : Matrix (Fin n) (Fin n) ℝ) (Δy : m → ℝ) (σ α : ℝ),
          IsUnit P ∧ 0 ≤ σ ∧ σ < 1 ∧ 0 < α ∧ α ≤ 1 ∧ δ / Real.sqrt n ≤ α * (1 - σ) ∧
          IsSymmSdoNewtonStep A P Xk Sk σ μk ΔX Δy ΔS ∧
          Xk1 = Xk + α • ΔX ∧ yk1 = yk + α • Δy ∧ Sk1 = Sk + α • ΔS ∧
          (Xk1 * Sk1).trace = (n : ℝ) * μk1 ∧
          IsInFrobeniusNeighborhood A b C γ Xk1 yk1 Sk1) := by rfl

/-- Trajectory predicate for the classical short-step feasible IPM on `Matrix (Fin n) (Fin n) ℝ`:
initialized at `(X 0, y 0, S 0) ∈ \mathcal{N}_F(\gamma)` with `γ, δ ∈ (0, 1)` and
`n * μ 0 = (X 0 * S 0).trace`, executing `IsClassicalShortStepIpmStep` at every iteration `k`. -/
def IsClassicalShortStepIpmRun {n : ℕ} {m : Type*} [Fintype m]
    (A : m → Matrix (Fin n) (Fin n) ℝ) (b : m → ℝ) (C : Matrix (Fin n) (Fin n) ℝ)
    (γ δ ε : ℝ) (X : ℕ → Matrix (Fin n) (Fin n) ℝ) (y : ℕ → m → ℝ)
    (S : ℕ → Matrix (Fin n) (Fin n) ℝ) (μ : ℕ → ℝ) : Prop :=
  0 < γ ∧ γ < 1 ∧ 0 < δ ∧ δ < 1 ∧ IsInFrobeniusNeighborhood A b C γ (X 0) (y 0) (S 0) ∧
  (X 0 * S 0).trace = (n : ℝ) * μ 0 ∧
  ∀ k : ℕ, IsClassicalShortStepIpmStep A b C γ δ ε (X k) (X (k + 1)) (y k) (y (k + 1))
    (S k) (S (k + 1)) (μ k) (μ (k + 1))

lemma isClassicalShortStepIpmRun_def {n : ℕ} {m : Type*} [Fintype m]
    (A : m → Matrix (Fin n) (Fin n) ℝ) (b : m → ℝ) (C : Matrix (Fin n) (Fin n) ℝ)
    (γ δ ε : ℝ) (X : ℕ → Matrix (Fin n) (Fin n) ℝ) (y : ℕ → m → ℝ)
    (S : ℕ → Matrix (Fin n) (Fin n) ℝ) (μ : ℕ → ℝ) :
    IsClassicalShortStepIpmRun A b C γ δ ε X y S μ =
      (0 < γ ∧ γ < 1 ∧ 0 < δ ∧ δ < 1 ∧ IsInFrobeniusNeighborhood A b C γ (X 0) (y 0) (S 0) ∧
      (X 0 * S 0).trace = (n : ℝ) * μ 0 ∧
      ∀ k : ℕ, IsClassicalShortStepIpmStep A b C γ δ ε (X k) (X (k + 1)) (y k) (y (k + 1))
        (S k) (S (k + 1)) (μ k) (μ (k + 1))) := by rfl

@[simp, grind =] lemma isClassicalShortStepIpmRun_iff {n : ℕ} {m : Type*} [Fintype m]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {b : m → ℝ} {C : Matrix (Fin n) (Fin n) ℝ}
    {γ δ ε : ℝ} {X : ℕ → Matrix (Fin n) (Fin n) ℝ} {y : ℕ → m → ℝ}
    {S : ℕ → Matrix (Fin n) (Fin n) ℝ} {μ : ℕ → ℝ} :
    IsClassicalShortStepIpmRun A b C γ δ ε X y S μ ↔
      0 < γ ∧ γ < 1 ∧ 0 < δ ∧ δ < 1 ∧ IsInFrobeniusNeighborhood A b C γ (X 0) (y 0) (S 0) ∧
      (X 0 * S 0).trace = (n : ℝ) * μ 0 ∧
      ∀ k : ℕ, IsClassicalShortStepIpmStep A b C γ δ ε (X k) (X (k + 1)) (y k) (y (k + 1))
        (S k) (S (k + 1)) (μ k) (μ (k + 1)) := by rfl

/-- **Polynomial $\mathcal{O}(\sqrt{n} \ln(n \mu_0 / \epsilon))$ convergence of the classical
short-step IPM**: for `[NeZero n]` and `0 < ε`, every `IsClassicalShortStepIpmRun` satisfies
`(X K * S K).trace ≤ ε` for all `K ≥ classicalIpmIterBound n δ (μ 0) ε`. -/
theorem classicalShortStepIpm_converges {n : ℕ} [NeZero n] {m : Type*} [Fintype m]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {b : m → ℝ} {C : Matrix (Fin n) (Fin n) ℝ}
    {γ δ ε : ℝ} {X : ℕ → Matrix (Fin n) (Fin n) ℝ} {y : ℕ → m → ℝ}
    {S : ℕ → Matrix (Fin n) (Fin n) ℝ} {μ : ℕ → ℝ}
    (hε : 0 < ε) (hrun : IsClassicalShortStepIpmRun A b C γ δ ε X y S μ)
    {K : ℕ} (hK : classicalIpmIterBound n δ (μ 0) ε ≤ K) :
    (X K * S K).trace ≤ ε := by
  rcases isClassicalShortStepIpmRun_iff.mp hrun with ⟨_, _, hδ0, hδ1, hinit, hμ0, hstep⟩
  have hn_pos : 0 < n := Nat.pos_of_ne_zero NeZero.out
  have hsqrtn_one : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hn_pos)
  have hsqrtn_pos : 0 < Real.sqrt n := lt_of_lt_of_le zero_lt_one hsqrtn_one
  have hratio_pos : 0 < δ / Real.sqrt n := div_pos hδ0 hsqrtn_pos
  have hratio_lt : δ / Real.sqrt n < 1 := (div_lt_one hsqrtn_pos).mpr (hδ1.trans_le hsqrtn_one)
  have hnonempty : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  have hnμ0_pos : 0 < (n : ℝ) * μ 0 :=
    hμ0 ▸ trace_mul_pos_of_posDef
      (isSdoPrimalInterior_iff.mp (isInFrobeniusNeighborhood_iff.mp hinit).1).1
      (isSdoDualInterior_iff.mp (isInFrobeniusNeighborhood_iff.mp hinit).2.1).2
  have halt_mono : ∀ {k j : ℕ}, k ≤ j → (X k * S k).trace ≤ ε → (X j * S j).trace ≤ ε := by
    intro k j hkj hle
    induction hkj with
    | refl => exact hle
    | step _ ih =>
      obtain ⟨hX_eq, -, hS_eq, -⟩ := (isClassicalShortStepIpmStep_iff.mp (hstep _)).1 ih
      rwa [hX_eq, hS_eq]
  by_cases hearly : ∃ k < K, (X k * S k).trace ≤ ε
  · obtain ⟨k, hkK, hle⟩ := hearly; exact halt_mono hkK.le hle
  · push Not at hearly
    have hact_inv : ∀ k ≤ K,
        (X k * S k).trace ≤ (1 - δ / Real.sqrt n) ^ k * ((n : ℝ) * μ 0) ∧
        (X k * S k).trace = (n : ℝ) * μ k := by
      intro k
      induction k with
      | zero => simp [hμ0]
      | succ k ih =>
        intro hk1
        have hk_lt : k < K := Nat.lt_of_succ_le hk1
        obtain ⟨hbound, hμk⟩ := ih hk_lt.le
        have hgt : (X k * S k).trace > ε := hearly k hk_lt
        obtain ⟨P, ΔX, ΔS, Δy, σ, α, hP, _, _, _, _, hrate, hN, hX_eq, _, hS_eq, hμ_next, _⟩ :=
          (isClassicalShortStepIpmStep_iff.mp (hstep k)).2 hgt
        have hμk_card : (X k * S k).trace = (Fintype.card (Fin n) : ℝ) * μ k := by
          simpa [Fintype.card_fin] using hμk
        have hupd := trace_update_mul_of_isSymmSdoNewtonStep (α := α) hP hμk_card hN
        rw [← hX_eq, ← hS_eq] at hupd
        refine ⟨?_, hμ_next⟩
        have h1 : (X (k + 1) * S (k + 1)).trace ≤
            (1 - δ / Real.sqrt n) * (X k * S k).trace := by
          rw [hupd]; exact mul_le_mul_of_nonneg_right (by linarith) (hε.trans hgt).le
        calc (X (k + 1) * S (k + 1)).trace
          _ ≤ (1 - δ / Real.sqrt n) * ((1 - δ / Real.sqrt n) ^ k * ((n : ℝ) * μ 0)) :=
              h1.trans (mul_le_mul_of_nonneg_left hbound (by linarith))
          _ = (1 - δ / Real.sqrt n) ^ (k + 1) * ((n : ℝ) * μ 0) := by rw [pow_succ']; ring
    have hpow_exp : (1 - δ / Real.sqrt n) ^ K ≤ Real.exp (-(K : ℝ) * (δ / Real.sqrt n)) := by
      have hexp_step : 1 - δ / Real.sqrt n ≤ Real.exp (-(δ / Real.sqrt n)) := by
        linarith [Real.add_one_le_exp (-(δ / Real.sqrt n))]
      calc (1 - δ / Real.sqrt n) ^ K
        _ ≤ Real.exp (-(δ / Real.sqrt n)) ^ K := pow_le_pow_left₀ (by linarith) hexp_step K
        _ = Real.exp ((K : ℝ) * (-(δ / Real.sqrt n))) := (Real.exp_nat_mul _ K).symm
        _ = Real.exp (-(K : ℝ) * (δ / Real.sqrt n)) := by ring_nf
    have hlog_le : Real.log ((n : ℝ) * μ 0 / ε) ≤ (K : ℝ) * (δ / Real.sqrt n) := by
      rw [classicalIpmIterBound_def] at hK
      have hm := mul_le_mul_of_nonneg_left (Nat.ceil_le.mp hK) hratio_pos.le
      have hcancel : (δ / Real.sqrt n) * ((Real.sqrt n / δ) *
          Real.log ((n : ℝ) * μ 0 / ε)) = Real.log ((n : ℝ) * μ 0 / ε) := by
        field_simp [hδ0.ne', hsqrtn_pos.ne']
      linarith
    have hneg_log : -(K : ℝ) * (δ / Real.sqrt n) ≤ Real.log (ε / ((n : ℝ) * μ 0)) := by
      rw [Real.log_div hε.ne' hnμ0_pos.ne']
      rw [Real.log_div hnμ0_pos.ne' hε.ne'] at hlog_le; linarith
    have hexp_le : Real.exp (-(K : ℝ) * (δ / Real.sqrt n)) ≤ ε / ((n : ℝ) * μ 0) := by
      have he := Real.exp_le_exp.mpr hneg_log
      rwa [Real.exp_log (div_pos hε hnμ0_pos)] at he
    calc (X K * S K).trace
      _ ≤ (1 - δ / Real.sqrt n) ^ K * ((n : ℝ) * μ 0) := (hact_inv K le_rfl).1
      _ ≤ (ε / ((n : ℝ) * μ 0)) * ((n : ℝ) * μ 0) :=
          mul_le_mul_of_nonneg_right (hpow_exp.trans hexp_le) hnμ0_pos.le
      _ = ε := div_mul_cancel₀ ε hnμ0_pos.ne'

private def fin2TracelessA' : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ :=
  fun _ ↦ diagonal fun i ↦ if i = 0 then 1 else -1

private lemma posDef_smul_one_fin2' {μ : ℝ} (hμ : 0 < μ) :
    (μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := by
  have heq : μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) = diagonal fun _ ↦ μ := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [heq, posDef_diagonal_iff]; exact fun _ ↦ hμ

private noncomputable def witnessIpmMu : ℕ → ℝ
  | 0 => 1
  | k + 1 =>
    if 2 * witnessIpmMu k ≤ 1 / 2 then witnessIpmMu k
    else (1 - (1 / 2 : ℝ) / Real.sqrt 2) * witnessIpmMu k

private lemma witnessIpmMu_pos (k : ℕ) : 0 < witnessIpmMu k := by
  induction k with
  | zero => exact zero_lt_one
  | succ k ih =>
    simp only [witnessIpmMu]; split_ifs
    · exact ih
    · have hrt : 1 < Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
      have hdiv : (1 / 2 : ℝ) / Real.sqrt 2 < 1 :=
        (div_lt_one (zero_lt_one.trans hrt)).mpr (by linarith)
      exact mul_pos (by linarith) ih

/-- Concrete `Fin 2` positive and negative witnesses for `IsClassicalShortStepIpmRun`: an active
multi-step central-path trajectory starting at `(X 0 * S 0).trace = 2 > 1 / 2` and converging below
`1 / 2`, contrasted with a stationary strictly feasible trajectory refuting the active Newton-step
transition. -/
theorem exists_classicalShortStepIpmRun_pos_neg_fin_two :
    (∃ (A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 1 → ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ)
        (X S : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (y : ℕ → Fin 1 → ℝ) (μ : ℕ → ℝ),
      (X 0 * S 0).trace > 1 / 2 ∧
      IsClassicalShortStepIpmRun A b C (1 / 2) (1 / 2) (1 / 2) X y S μ) ∧
    (∃ (A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 1 → ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ)
        (X S : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (y : ℕ → Fin 1 → ℝ) (μ : ℕ → ℝ),
      IsInFrobeniusNeighborhood A b C (1 / 2) (X 0) (y 0) (S 0) ∧
      ¬ IsClassicalShortStepIpmRun A b C (1 / 2) (1 / 2) (1 / 2) X y S μ) := by
  let Xpos : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦ witnessIpmMu k • 1
  let Sconst : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let yconst : ℕ → Fin 1 → ℝ := fun _ ↦ 0
  have hcp : ∀ μ > 0, IsSdoCentralPath fin2TracelessA' 0 1 μ (μ • 1) 0 1 := fun μ hμ ↦
    isSdoCentralPath_iff.mpr
      ⟨isSdoPrimalInterior_iff.mpr
        ⟨posDef_smul_one_fin2' hμ, fun i ↦ by fin_cases i; simp [fin2TracelessA', trace]⟩,
      isSdoDualInterior_iff.mpr ⟨by simp, by simpa using posDef_smul_one_fin2' zero_lt_one⟩,
      by simp⟩
  have htr_mu : ∀ c : ℝ, ((c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * 1).trace = (2 : ℕ) * c :=
    fun c ↦ by simp [trace_smul, mul_comm]
  refine ⟨⟨fin2TracelessA', 0, 1, Xpos, Sconst, yconst, witnessIpmMu, ?_, ?_⟩,
    ⟨fin2TracelessA', 0, 1, Sconst, Sconst, yconst, fun _ ↦ 1, ?_, ?_⟩⟩
  · dsimp [Xpos, Sconst, witnessIpmMu]; rw [htr_mu 1]; norm_num
  · refine isClassicalShortStepIpmRun_iff.mpr ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      (hcp (witnessIpmMu 0) (witnessIpmMu_pos 0)).isInFrobeniusNeighborhood
        (witnessIpmMu_pos 0) (by norm_num),
      by dsimp [Xpos, Sconst]; exact htr_mu (witnessIpmMu 0),
      fun k ↦ isClassicalShortStepIpmStep_iff.mpr ⟨?_, ?_⟩⟩
    · intro hle
      have hle' : 2 * witnessIpmMu k ≤ 1 / 2 := by
        dsimp [Xpos, Sconst] at hle; rw [htr_mu] at hle; norm_num at hle ⊢; exact hle
      have hμ_eq : witnessIpmMu (k + 1) = witnessIpmMu k := by
        simp only [witnessIpmMu]; split_ifs with hc
        · rfl
        · exact absurd hle' hc
      exact ⟨by dsimp [Xpos]; rw [hμ_eq], rfl, rfl, hμ_eq⟩
    · intro hgt
      have hgt' : ¬ (2 * witnessIpmMu k ≤ 1 / 2) := by
        dsimp [Xpos, Sconst] at hgt; rw [htr_mu] at hgt; norm_num at hgt; linarith
      set σ : ℝ := 1 - (1 / 2 : ℝ) / Real.sqrt 2
      have hrt : 1 < Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
      have hdiv_pos : 0 < (1 / 2 : ℝ) / Real.sqrt 2 := div_pos (by norm_num) (zero_lt_one.trans hrt)
      have hdiv_lt : (1 / 2 : ℝ) / Real.sqrt 2 < 1 :=
        (div_lt_one (zero_lt_one.trans hrt)).mpr (by linarith)
      have hμ_next : witnessIpmMu (k + 1) = σ * witnessIpmMu k := by
        simp only [witnessIpmMu, σ]; split_ifs with hc
        · exact absurd hc hgt'
        · rfl
      refine ⟨1, ((σ - 1) * witnessIpmMu k) • 1, 0, 0, σ, 1, isUnit_one, by dsimp [σ]; linarith,
        by dsimp [σ]; linarith, zero_lt_one, le_rfl, by dsimp [σ]; norm_num, ?_, ?_,
        by simp [yconst], by simp [Sconst], ?_,
        (hcp _ (witnessIpmMu_pos _)).isInFrobeniusNeighborhood (witnessIpmMu_pos _) (by norm_num)⟩
      · refine isSymmSdoNewtonStep_iff.mpr ⟨isSymm_one.smul _,
          fun i ↦ by fin_cases i; simp [fin2TracelessA', trace], by simp, ?_⟩
        dsimp [Xpos, Sconst]
        rw [Matrix.mul_zero, zero_add, Matrix.mul_one, Matrix.mul_one,
          zhangTransform_smul_one isUnit_one, zhangTransform_smul_one isUnit_one, ← sub_smul]
        congr 1; ring
      · dsimp [Xpos]; rw [one_smul, hμ_next, ← add_smul]; congr 1; ring
      · dsimp [Xpos, Sconst]; exact htr_mu (witnessIpmMu (k + 1))
  · simpa [Sconst, yconst] using
      (hcp 1 zero_lt_one).isInFrobeniusNeighborhood zero_lt_one (by norm_num)
  · intro hbad
    have hconv := classicalShortStepIpm_converges (n := 2) (by norm_num : (0 : ℝ) < 1 / 2) hbad
      (le_refl (classicalIpmIterBound 2 (1 / 2) 1 (1 / 2)))
    dsimp [Sconst] at hconv; norm_num [trace_one] at hconv

end ClassicalShortStepIPM

end Papers.arxiv_2312_11253
