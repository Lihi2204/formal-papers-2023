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

public import Papers.arxiv_2312_11253.InfeasibleNonInteriorIR

/-!
# Infeasible Interior Iterative Refinement for SDO

Formalizes the dual matrix residual and the infeasible interior iterative refinement framework
(`O_II` and `IR-II`, Appendix A.2, and `\label{alg:IR-II}`, lines 1331–1414) of
Mohammadisiahroudi, Augustino, Sampourmahani, and Terlaky (`arXiv:2312.11253`), *Quantum
Computing Inspired Iterative Refinement for Semidefinite Optimization*.

## Main declarations

- **Dual matrix residual**: `infeasibleDualResidual`, `infeasibleDualResidual_eq_sdoDualSlack_sub`,
  `infeasibleDualResidual_apply`, `infeasibleDualResidual_add_slack`,
  `infeasibleDualResidual_eq_zero_iff`, `infeasibleDualResidual_add_inv_smul`.
- **Infeasible interior precision (`\mathcal{PD}_\epsilon^{\mathrm{II}}`)**:
  `IsSdpInfeasibleInteriorPrecise`, `IsSdpInfeasibleInteriorL2Precise`,
  `IsSdpStrictInfeasibleInteriorPrecise`,
  `IsSdpInfeasibleInteriorL2Precise.to_isSdpInfeasibleInteriorPrecise`,
  `IsSdpStrictInfeasibleInteriorPrecise.to_isSdpInfeasibleInteriorPrecise`,
  `nonneg_of_isSdpInfeasibleInteriorPrecise`, `nonneg_of_isSdpInfeasibleInteriorL2Precise`,
  `IsSdpInfeasibleInteriorPrecise.mono`, `IsSdpInfeasibleInteriorL2Precise.mono`,
  `isSdpInfeasibleInteriorPrecise_zero_iff`, `optimal_of_isSdpInfeasibleInteriorPrecise_zero`.
- **Refining problem pair (unshifted and shifted dual) and step-update theorems**:
  `irIiRefiningPrimalObj`, `irIiRefiningDualUnshiftedObj`, `IsIrIiRefiningDualUnshiftedFeasible`,
  `irIiRefiningDualShiftedObj`, `irIiRefiningDualShiftedObj_eq_unshifted`,
  `IsIrIiRefiningDualShiftedFeasible`, `isIrIiRefiningDualShiftedFeasible_iff_unshifted`,
  `irIiRefining_duality_gap_eq`, `irIiRefining_duality_gap_shifted_eq`, `irIiRefining_weak_duality`,
  `IsIrIiRefiningPrecise`, `IsIrIiRefiningL2Precise`, `IsIrIiRefiningStrictPrecise`,
  `isIrIiRefiningPrecise_iff_isSdpInfeasibleInteriorPrecise`,
  `isSdpInfeasibleInteriorPrecise_update`, `isSdpInfeasibleInteriorL2Precise_update`,
  `isSdpStrictInfeasibleInteriorPrecise_update`.
- **Residual characterization, premature-stopping counterexample, and `Fin 2` witnesses**:
  `infeasibleInteriorResidual`, `infeasibleInteriorResidual_nonneg`,
  `isSdpInfeasibleInteriorPrecise_iff_residual`, `exists_alg_ir_ii_premature_stop_fin_two`,
  `exists_isSdpInfeasibleInteriorPrecise_pos_neg_fin_two`.

## Source correspondence

`sn-article.tex`, Appendix A.2:
- Lines 1333–1338 (`\mathcal{PD}_\epsilon` for $O_{\mathrm{II}}$): `infeasibleDualResidual`,
  `IsSdpInfeasibleInteriorPrecise`, `IsSdpInfeasibleInteriorL2Precise`,
  `IsSdpStrictInfeasibleInteriorPrecise`, `isSdpInfeasibleInteriorPrecise_zero_iff`,
  `optimal_of_isSdpInfeasibleInteriorPrecise_zero`,
  `exists_isSdpInfeasibleInteriorPrecise_pos_neg_fin_two`.
- Definition 5 (`\label{def:IRII}`, lines 1340–1361): `irIiRefiningPrimalObj`,
  `irIiRefiningDualUnshiftedObj`, `IsIrIiRefiningDualUnshiftedFeasible`,
  `irIiRefiningDualShiftedObj`, `IsIrIiRefiningDualShiftedFeasible`,
  `isIrIiRefiningDualShiftedFeasible_iff_unshifted`, `irIiRefining_duality_gap_eq`,
  `irIiRefining_duality_gap_shifted_eq`, `irIiRefining_weak_duality`.
- Theorem 9 (`\label{theorem:iterative refinement idea II}`, lines 1365–1392):
  `IsIrIiRefiningPrecise`, `IsIrIiRefiningL2Precise`, `IsIrIiRefiningStrictPrecise`,
  `isIrIiRefiningPrecise_iff_isSdpInfeasibleInteriorPrecise`,
  `isSdpInfeasibleInteriorPrecise_update`, `isSdpInfeasibleInteriorL2Precise_update`,
  `isSdpStrictInfeasibleInteriorPrecise_update`.
- Algorithm 6 (`\label{alg:IR-II}`, lines 1394–1414): `infeasibleInteriorResidual`,
  `isSdpInfeasibleInteriorPrecise_iff_residual`, `exists_alg_ir_ii_premature_stop_fin_two`.

## Formalization Notes

1. **Premature `While`-loop termination in Algorithm 6 (`\label{alg:IR-II}`, line 1400)**: The
   loop guards exclusively on the complementarity inner product
   $X^{(k)} \bullet S^{(k)} > \tilde{\epsilon}$ rather than on the full infeasibility-and-gap
   residual $r^{(k)} > \tilde{\epsilon}$. A strictly interior $\epsilon$-precise iterate
   ($X^{(1)} \succ 0, S^{(1)} \succ 0$) can satisfy $X^{(1)} \bullet S^{(1)} \le \tilde{\epsilon}$
   while violating primal feasibility by $\epsilon > \tilde{\epsilon}$, causing immediate
   termination outside $\mathcal{PD}_{\tilde{\epsilon}}$. Exhibited on `Fin 2` in
   `exists_alg_ir_ii_premature_stop_fin_two`; repaired via the residual guard
   $r^{(k)} > \tilde{\epsilon}$.
-/

public section

namespace Papers.arxiv_2312_11253

open Matrix

/-! ### 1. Infeasible Dual Matrix Residual -/

section DualResidual
variable {n m : Type*} [Fintype m]

/-- Dual matrix residual `C - ∑ i, y i • A i - S` of an infeasible interior SDO iterate. -/
def infeasibleDualResidual (A : m → Matrix n n ℝ) (C : Matrix n n ℝ) (y : m → ℝ)
    (S : Matrix n n ℝ) : Matrix n n ℝ :=
  C - ∑ i : m, y i • A i - S

lemma infeasibleDualResidual_def (A : m → Matrix n n ℝ) (C : Matrix n n ℝ) (y : m → ℝ)
    (S : Matrix n n ℝ) :
    infeasibleDualResidual A C y S = C - ∑ i : m, y i • A i - S := by rfl

/-- Exact bridge expressing `infeasibleDualResidual` as `sdoDualSlack A C y - S`. -/
@[simp, grind =]
theorem infeasibleDualResidual_eq_sdoDualSlack_sub (A : m → Matrix n n ℝ) (C : Matrix n n ℝ)
    (y : m → ℝ) (S : Matrix n n ℝ) :
    infeasibleDualResidual A C y S = sdoDualSlack A C y - S := by
  rw [infeasibleDualResidual_def, sdoDualSlack_def]

/-- Entrywise formula for `infeasibleDualResidual`. -/
theorem infeasibleDualResidual_apply (A : m → Matrix n n ℝ) (C : Matrix n n ℝ) (y : m → ℝ)
    (S : Matrix n n ℝ) (j k : n) :
    infeasibleDualResidual A C y S j k = C j k - (∑ i : m, y i * A i j k) - S j k := by
  simp [infeasibleDualResidual_eq_sdoDualSlack_sub, sdoDualSlack_apply]

/-- Adding `S` to `infeasibleDualResidual A C y S` recovers `sdoDualSlack A C y`. -/
theorem infeasibleDualResidual_add_slack (A : m → Matrix n n ℝ) (C : Matrix n n ℝ) (y : m → ℝ)
    (S : Matrix n n ℝ) :
    infeasibleDualResidual A C y S + S = sdoDualSlack A C y := by
  simp [infeasibleDualResidual_eq_sdoDualSlack_sub]

/-- `infeasibleDualResidual A C y S = 0` holds if and only if `S = sdoDualSlack A C y`. -/
theorem infeasibleDualResidual_eq_zero_iff {A : m → Matrix n n ℝ} {C : Matrix n n ℝ}
    {y : m → ℝ} {S : Matrix n n ℝ} :
    infeasibleDualResidual A C y S = 0 ↔ S = sdoDualSlack A C y := by
  rw [infeasibleDualResidual_eq_sdoDualSlack_sub, sub_eq_zero, eq_comm]

/-- Updating `(y, S)` to `(y + η⁻¹ • yBar, S + η⁻¹ • SBar)` scales the shifted dual residual by
`η⁻¹`. -/
theorem infeasibleDualResidual_add_inv_smul (A : m → Matrix n n ℝ) (C : Matrix n n ℝ)
    (y yBar : m → ℝ) (S SBar : Matrix n n ℝ) {η : ℝ} (hη : η ≠ 0) :
    infeasibleDualResidual A C (y + η⁻¹ • yBar) (S + η⁻¹ • SBar) =
      η⁻¹ • (η • infeasibleDualResidual A C y S - ∑ i : m, yBar i • A i - SBar) := by
  ext j k
  simp only [infeasibleDualResidual_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, add_mul,
    Finset.sum_add_distrib]
  have hsum : ∑ x : m, η⁻¹ * yBar x * A x j k = η⁻¹ * ∑ x : m, yBar x * A x j k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hsum]
  field_simp [hη]
  ring

end DualResidual

/-! ### 2. Infeasible Interior Iterative Refinement (`O_II` and `IR-II`) -/

section InfeasibleInterior

section Core
variable {n m : Type*} [Fintype n] [Fintype m]

/-- Membership `(X, y, S) ∈ \mathcal{PD}_\epsilon^{\mathrm{II}}` using the Frobenius matrix norm
on `infeasibleDualResidual A C y S` and coordinate supremum bound `|sdpPrimalResidual A b X i| ≤ ε`.
-/
def IsSdpInfeasibleInteriorPrecise (A : m → Matrix n n ℝ) (b : m → ℝ) (C : Matrix n n ℝ)
    (ε : ℝ) (X : Matrix n n ℝ) (y : m → ℝ) (S : Matrix n n ℝ) : Prop :=
  X.PosSemidef ∧ S.PosSemidef ∧
    matrixFrobNorm (infeasibleDualResidual A C y S) ≤ ε ∧
    (∀ i : m, |sdpPrimalResidual A b X i| ≤ ε) ∧
    (X * S).trace ≤ ε

lemma isSdpInfeasibleInteriorPrecise_def (A : m → Matrix n n ℝ) (b : m → ℝ)
    (C : Matrix n n ℝ) (ε : ℝ) (X : Matrix n n ℝ) (y : m → ℝ) (S : Matrix n n ℝ) :
    IsSdpInfeasibleInteriorPrecise A b C ε X y S =
      (X.PosSemidef ∧ S.PosSemidef ∧
        matrixFrobNorm (infeasibleDualResidual A C y S) ≤ ε ∧
        (∀ i : m, |sdpPrimalResidual A b X i| ≤ ε) ∧
        (X * S).trace ≤ ε) := by rfl

@[simp, grind =]
lemma isSdpInfeasibleInteriorPrecise_iff {A : m → Matrix n n ℝ} {b : m → ℝ}
    {C : Matrix n n ℝ} {ε : ℝ} {X : Matrix n n ℝ} {y : m → ℝ} {S : Matrix n n ℝ} :
    IsSdpInfeasibleInteriorPrecise A b C ε X y S ↔
      X.PosSemidef ∧ S.PosSemidef ∧
        matrixFrobNorm (infeasibleDualResidual A C y S) ≤ ε ∧
        (∀ i : m, |sdpPrimalResidual A b X i| ≤ ε) ∧
        (X * S).trace ≤ ε := by rfl

/-- Membership `(X, y, S) ∈ \mathcal{PD}_\epsilon^{\mathrm{II}}` using the Euclidean `ℓ₂` norm on
`sdpPrimalResidual A b X`. -/
def IsSdpInfeasibleInteriorL2Precise (A : m → Matrix n n ℝ) (b : m → ℝ) (C : Matrix n n ℝ)
    (ε : ℝ) (X : Matrix n n ℝ) (y : m → ℝ) (S : Matrix n n ℝ) : Prop :=
  X.PosSemidef ∧ S.PosSemidef ∧
    matrixFrobNorm (infeasibleDualResidual A C y S) ≤ ε ∧
    ‖WithLp.toLp 2 (sdpPrimalResidual A b X)‖ ≤ ε ∧
    (X * S).trace ≤ ε

lemma isSdpInfeasibleInteriorL2Precise_def (A : m → Matrix n n ℝ) (b : m → ℝ)
    (C : Matrix n n ℝ) (ε : ℝ) (X : Matrix n n ℝ) (y : m → ℝ) (S : Matrix n n ℝ) :
    IsSdpInfeasibleInteriorL2Precise A b C ε X y S =
      (X.PosSemidef ∧ S.PosSemidef ∧
        matrixFrobNorm (infeasibleDualResidual A C y S) ≤ ε ∧
        ‖WithLp.toLp 2 (sdpPrimalResidual A b X)‖ ≤ ε ∧
        (X * S).trace ≤ ε) := by rfl

@[simp, grind =]
lemma isSdpInfeasibleInteriorL2Precise_iff {A : m → Matrix n n ℝ} {b : m → ℝ}
    {C : Matrix n n ℝ} {ε : ℝ} {X : Matrix n n ℝ} {y : m → ℝ} {S : Matrix n n ℝ} :
    IsSdpInfeasibleInteriorL2Precise A b C ε X y S ↔
      X.PosSemidef ∧ S.PosSemidef ∧
        matrixFrobNorm (infeasibleDualResidual A C y S) ≤ ε ∧
        ‖WithLp.toLp 2 (sdpPrimalResidual A b X)‖ ≤ ε ∧
        (X * S).trace ≤ ε := by rfl

/-- Strictly positive definite variant `X ≻ 0, S ≻ 0` of `IsSdpInfeasibleInteriorPrecise`. -/
def IsSdpStrictInfeasibleInteriorPrecise (A : m → Matrix n n ℝ) (b : m → ℝ) (C : Matrix n n ℝ)
    (ε : ℝ) (X : Matrix n n ℝ) (y : m → ℝ) (S : Matrix n n ℝ) : Prop :=
  X.PosDef ∧ S.PosDef ∧
    matrixFrobNorm (infeasibleDualResidual A C y S) ≤ ε ∧
    (∀ i : m, |sdpPrimalResidual A b X i| ≤ ε) ∧
    (X * S).trace ≤ ε

lemma isSdpStrictInfeasibleInteriorPrecise_def (A : m → Matrix n n ℝ) (b : m → ℝ)
    (C : Matrix n n ℝ) (ε : ℝ) (X : Matrix n n ℝ) (y : m → ℝ) (S : Matrix n n ℝ) :
    IsSdpStrictInfeasibleInteriorPrecise A b C ε X y S =
      (X.PosDef ∧ S.PosDef ∧
        matrixFrobNorm (infeasibleDualResidual A C y S) ≤ ε ∧
        (∀ i : m, |sdpPrimalResidual A b X i| ≤ ε) ∧
        (X * S).trace ≤ ε) := by rfl

@[simp, grind =]
lemma isSdpStrictInfeasibleInteriorPrecise_iff {A : m → Matrix n n ℝ} {b : m → ℝ}
    {C : Matrix n n ℝ} {ε : ℝ} {X : Matrix n n ℝ} {y : m → ℝ} {S : Matrix n n ℝ} :
    IsSdpStrictInfeasibleInteriorPrecise A b C ε X y S ↔
      X.PosDef ∧ S.PosDef ∧
        matrixFrobNorm (infeasibleDualResidual A C y S) ≤ ε ∧
        (∀ i : m, |sdpPrimalResidual A b X i| ≤ ε) ∧
        (X * S).trace ≤ ε := by rfl

/-- Every `ℓ₂`-precise infeasible interior solution is also coordinate-supremum precise. -/
theorem IsSdpInfeasibleInteriorL2Precise.to_isSdpInfeasibleInteriorPrecise
    {A : m → Matrix n n ℝ} {b : m → ℝ} {C : Matrix n n ℝ} {ε : ℝ}
    {X : Matrix n n ℝ} {y : m → ℝ} {S : Matrix n n ℝ}
    (h : IsSdpInfeasibleInteriorL2Precise A b C ε X y S) :
    IsSdpInfeasibleInteriorPrecise A b C ε X y S := by
  rcases isSdpInfeasibleInteriorL2Precise_iff.mp h with ⟨hX, hS, hC, hb, hXS⟩
  refine isSdpInfeasibleInteriorPrecise_iff.mpr ⟨hX, hS, hC, fun i ↦ ?_, hXS⟩
  simpa [Real.norm_eq_abs] using
    (PiLp.norm_apply_le (WithLp.toLp 2 (sdpPrimalResidual A b X)) i).trans hb

/-- Every strict infeasible interior solution satisfies `IsSdpInfeasibleInteriorPrecise`. -/
theorem IsSdpStrictInfeasibleInteriorPrecise.to_isSdpInfeasibleInteriorPrecise
    {A : m → Matrix n n ℝ} {b : m → ℝ} {C : Matrix n n ℝ} {ε : ℝ}
    {X : Matrix n n ℝ} {y : m → ℝ} {S : Matrix n n ℝ}
    (h : IsSdpStrictInfeasibleInteriorPrecise A b C ε X y S) :
    IsSdpInfeasibleInteriorPrecise A b C ε X y S := by
  rcases isSdpStrictInfeasibleInteriorPrecise_iff.mp h with ⟨hX, hS, hrest⟩
  exact isSdpInfeasibleInteriorPrecise_iff.mpr ⟨hX.posSemidef, hS.posSemidef, hrest⟩

/-- Every `ε`-precise infeasible interior solution forces `0 ≤ ε`. -/
theorem nonneg_of_isSdpInfeasibleInteriorPrecise {A : m → Matrix n n ℝ} {b : m → ℝ}
    {C : Matrix n n ℝ} {ε : ℝ} {X : Matrix n n ℝ} {y : m → ℝ} {S : Matrix n n ℝ}
    (h : IsSdpInfeasibleInteriorPrecise A b C ε X y S) :
    0 ≤ ε :=
  (matrixFrobNorm_nonneg _).trans (isSdpInfeasibleInteriorPrecise_iff.mp h).2.2.1

/-- Every `ε`-precise `ℓ₂` infeasible interior solution forces `0 ≤ ε`. -/
theorem nonneg_of_isSdpInfeasibleInteriorL2Precise {A : m → Matrix n n ℝ} {b : m → ℝ}
    {C : Matrix n n ℝ} {ε : ℝ} {X : Matrix n n ℝ} {y : m → ℝ} {S : Matrix n n ℝ}
    (h : IsSdpInfeasibleInteriorL2Precise A b C ε X y S) :
    0 ≤ ε :=
  (matrixFrobNorm_nonneg _).trans (isSdpInfeasibleInteriorL2Precise_iff.mp h).2.2.1

/-- Monotonicity of `IsSdpInfeasibleInteriorPrecise` in the tolerance `ε`. -/
theorem IsSdpInfeasibleInteriorPrecise.mono {A : m → Matrix n n ℝ} {b : m → ℝ}
    {C : Matrix n n ℝ} {ε₁ ε₂ : ℝ} {X : Matrix n n ℝ} {y : m → ℝ} {S : Matrix n n ℝ}
    (h : IsSdpInfeasibleInteriorPrecise A b C ε₁ X y S) (hε : ε₁ ≤ ε₂) :
    IsSdpInfeasibleInteriorPrecise A b C ε₂ X y S := by
  rcases isSdpInfeasibleInteriorPrecise_iff.mp h with ⟨hX, hS, hC, hb, hXS⟩
  exact isSdpInfeasibleInteriorPrecise_iff.mpr
    ⟨hX, hS, hC.trans hε, fun i ↦ (hb i).trans hε, hXS.trans hε⟩

/-- Monotonicity of `IsSdpInfeasibleInteriorL2Precise` in the tolerance `ε`. -/
theorem IsSdpInfeasibleInteriorL2Precise.mono {A : m → Matrix n n ℝ} {b : m → ℝ}
    {C : Matrix n n ℝ} {ε₁ ε₂ : ℝ} {X : Matrix n n ℝ} {y : m → ℝ} {S : Matrix n n ℝ}
    (h : IsSdpInfeasibleInteriorL2Precise A b C ε₁ X y S) (hε : ε₁ ≤ ε₂) :
    IsSdpInfeasibleInteriorL2Precise A b C ε₂ X y S := by
  rcases isSdpInfeasibleInteriorL2Precise_iff.mp h with ⟨hX, hS, hC, hb, hXS⟩
  exact isSdpInfeasibleInteriorL2Precise_iff.mpr
    ⟨hX, hS, hC.trans hε, hb.trans hε, hXS.trans hε⟩

/-- At `ε = 0`, `IsSdpInfeasibleInteriorPrecise` characterizes exact primal and dual feasible
solutions with zero trace inner product `(X * S).trace = 0`. -/
theorem isSdpInfeasibleInteriorPrecise_zero_iff {A : m → Matrix n n ℝ} {b : m → ℝ}
    {C : Matrix n n ℝ} {X : Matrix n n ℝ} {y : m → ℝ} {S : Matrix n n ℝ} :
    IsSdpInfeasibleInteriorPrecise A b C 0 X y S ↔
      IsSdpPrimalFeasible A b X ∧ IsSdoDualFeasible A C y S ∧ (X * S).trace = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hXp, hyS, htr0⟩ ↦ ?_⟩
  · rcases isSdpInfeasibleInteriorPrecise_iff.mp h with ⟨hX, hS, hC0, hb0, hXS⟩
    have hC : infeasibleDualResidual A C y S = 0 :=
      matrixFrobNorm_eq_zero_iff.mp (le_antisymm hC0 (matrixFrobNorm_nonneg _))
    have hAx : ∀ i : m, (A i * X).trace = b i := fun i ↦ by
      have hi := abs_nonpos_iff.mp (hb0 i)
      rw [sdpPrimalResidual_apply] at hi
      linarith
    exact ⟨isSdpPrimalFeasible_iff.mpr ⟨hX, hAx⟩,
      isSdoDualFeasible_iff.mpr ⟨infeasibleDualResidual_eq_zero_iff.mp hC, hS⟩,
      le_antisymm hXS (hX.trace_mul_nonneg hS)⟩
  · rcases isSdpPrimalFeasible_iff.mp hXp with ⟨hX, hAx⟩
    rcases isSdoDualFeasible_iff.mp hyS with ⟨hSeq, hS⟩
    refine isSdpInfeasibleInteriorPrecise_iff.mpr ⟨hX, hS, ?_, ?_, htr0.le⟩
    · rw [infeasibleDualResidual_eq_zero_iff.mpr hSeq, matrixFrobNorm_zero]
    · intro i; simp [sdpPrimalResidual_apply, hAx i]

/-- Every `0`-precise infeasible interior solution satisfies exact complementary slackness
`X * S = 0` and `S * X = 0`, zero duality gap `sdpPrimalObj C X = sdpDualObj b y`, primal
optimality `IsSdoPrimalOptimal A b C X`, and dual optimality `IsSdoDualOptimal A b C y S`. -/
theorem optimal_of_isSdpInfeasibleInteriorPrecise_zero {A : m → Matrix n n ℝ} {b : m → ℝ}
    {C : Matrix n n ℝ} {X : Matrix n n ℝ} {y : m → ℝ} {S : Matrix n n ℝ}
    (h : IsSdpInfeasibleInteriorPrecise A b C 0 X y S) :
    X * S = 0 ∧ S * X = 0 ∧ sdpPrimalObj C X = sdpDualObj b y ∧
      IsSdoPrimalOptimal A b C X ∧ IsSdoDualOptimal A b C y S := by
  obtain ⟨hXp, hyS, htr0⟩ := isSdpInfeasibleInteriorPrecise_zero_iff.mp h
  have hcomm0 : X * S = 0 ∧ S * X = 0 :=
    (sdo_complementary_slackness_iff (isSdpPrimalFeasible_iff.mp hXp).1
      (isSdoDualFeasible_iff.mp hyS).2).mp htr0
  have hgap0 : sdpPrimalObj C X = sdpDualObj b y := (sdo_zero_gap_iff hXp hyS).mpr hcomm0
  obtain ⟨hP_opt, hD_opt⟩ := sdo_optimal_of_zero_gap hXp hyS hgap0
  exact ⟨hcomm0.1, hcomm0.2, hgap0, hP_opt, hD_opt⟩

end Core

section Refining
variable {n m : Type*} [Fintype n] [Fintype m]

/-- Primal objective `η * ((infeasibleDualResidual A C y S + S) * XBar).trace` of the infeasible
interior refining problem `(\bar{P})`. -/
def irIiRefiningPrimalObj (A : m → Matrix n n ℝ) (C : Matrix n n ℝ) (y : m → ℝ)
    (S : Matrix n n ℝ) (η : ℝ) (XBar : Matrix n n ℝ) : ℝ :=
  η * ((infeasibleDualResidual A C y S + S) * XBar).trace

lemma irIiRefiningPrimalObj_def (A : m → Matrix n n ℝ) (C : Matrix n n ℝ) (y : m → ℝ)
    (S : Matrix n n ℝ) (η : ℝ) (XBar : Matrix n n ℝ) :
    irIiRefiningPrimalObj A C y S η XBar =
      η * ((infeasibleDualResidual A C y S + S) * XBar).trace := by rfl

@[simp, grind =]
lemma irIiRefiningPrimalObj_zero_right (A : m → Matrix n n ℝ) (C : Matrix n n ℝ) (y : m → ℝ)
    (S : Matrix n n ℝ) (η : ℝ) :
    irIiRefiningPrimalObj A C y S η 0 = 0 := by
  simp [irIiRefiningPrimalObj_def]

/-- Dual objective `η * sdpDualObj (sdpPrimalResidual A b X) yBar - η * (X * S').trace` of the
unshifted infeasible interior refining dual `(\bar{D})` in variables `(yBar, S')`. -/
def irIiRefiningDualUnshiftedObj (A : m → Matrix n n ℝ) (b : m → ℝ) (X : Matrix n n ℝ) (η : ℝ)
    (yBar : m → ℝ) (S' : Matrix n n ℝ) : ℝ :=
  η * sdpDualObj (sdpPrimalResidual A b X) yBar - η * (X * S').trace

lemma irIiRefiningDualUnshiftedObj_def (A : m → Matrix n n ℝ) (b : m → ℝ) (X : Matrix n n ℝ)
    (η : ℝ) (yBar : m → ℝ) (S' : Matrix n n ℝ) :
    irIiRefiningDualUnshiftedObj A b X η yBar S' =
      η * sdpDualObj (sdpPrimalResidual A b X) yBar - η * (X * S').trace := by rfl

@[simp, grind =]
lemma irIiRefiningDualUnshiftedObj_zero (A : m → Matrix n n ℝ) (b : m → ℝ) (X : Matrix n n ℝ)
    (η : ℝ) :
    irIiRefiningDualUnshiftedObj A b X η 0 0 = 0 := by
  simp [irIiRefiningDualUnshiftedObj_def]

omit [Fintype n] in
/-- Feasibility of `(yBar, S')` for the unshifted infeasible interior refining dual `(\bar{D})`:
`(∑ i, yBar i • A i) + S' = η • infeasibleDualResidual A C y S + η • S` and `S'.PosSemidef`. -/
def IsIrIiRefiningDualUnshiftedFeasible (A : m → Matrix n n ℝ) (C : Matrix n n ℝ) (y : m → ℝ)
    (S : Matrix n n ℝ) (η : ℝ) (yBar : m → ℝ) (S' : Matrix n n ℝ) : Prop :=
  (∑ i : m, yBar i • A i) + S' = η • infeasibleDualResidual A C y S + η • S ∧ S'.PosSemidef

omit [Fintype n] in
lemma isIrIiRefiningDualUnshiftedFeasible_def (A : m → Matrix n n ℝ) (C : Matrix n n ℝ)
    (y : m → ℝ) (S : Matrix n n ℝ) (η : ℝ) (yBar : m → ℝ) (S' : Matrix n n ℝ) :
    IsIrIiRefiningDualUnshiftedFeasible A C y S η yBar S' =
      ((∑ i : m, yBar i • A i) + S' = η • infeasibleDualResidual A C y S + η • S ∧
        S'.PosSemidef) := by rfl

omit [Fintype n] in
@[simp, grind =]
lemma isIrIiRefiningDualUnshiftedFeasible_iff {A : m → Matrix n n ℝ} {C : Matrix n n ℝ}
    {y : m → ℝ} {S : Matrix n n ℝ} {η : ℝ} {yBar : m → ℝ} {S' : Matrix n n ℝ} :
    IsIrIiRefiningDualUnshiftedFeasible A C y S η yBar S' ↔
      (∑ i : m, yBar i • A i) + S' = η • infeasibleDualResidual A C y S + η • S ∧
        S'.PosSemidef := by rfl

/-- Dual objective `η * sdpDualObj (sdpPrimalResidual A b X) yBar - η * (X * (SBar + η • S)).trace`
of the shifted infeasible interior refining dual `(\bar{D})` in variables `(yBar, SBar)`. -/
def irIiRefiningDualShiftedObj (A : m → Matrix n n ℝ) (b : m → ℝ) (X S : Matrix n n ℝ) (η : ℝ)
    (yBar : m → ℝ) (SBar : Matrix n n ℝ) : ℝ :=
  η * sdpDualObj (sdpPrimalResidual A b X) yBar - η * (X * (SBar + η • S)).trace

lemma irIiRefiningDualShiftedObj_def (A : m → Matrix n n ℝ) (b : m → ℝ) (X S : Matrix n n ℝ)
    (η : ℝ) (yBar : m → ℝ) (SBar : Matrix n n ℝ) :
    irIiRefiningDualShiftedObj A b X S η yBar SBar =
      η * sdpDualObj (sdpPrimalResidual A b X) yBar - η * (X * (SBar + η • S)).trace := by rfl

/-- Under `S' = SBar + η • S`, the shifted and unshifted refining dual objectives coincide. -/
theorem irIiRefiningDualShiftedObj_eq_unshifted (A : m → Matrix n n ℝ) (b : m → ℝ)
    (X S : Matrix n n ℝ) (η : ℝ) (yBar : m → ℝ) (SBar : Matrix n n ℝ) :
    irIiRefiningDualShiftedObj A b X S η yBar SBar =
      irIiRefiningDualUnshiftedObj A b X η yBar (SBar + η • S) := by rfl

omit [Fintype n] in
/-- Feasibility of `(yBar, SBar)` for the shifted infeasible interior refining dual `(\bar{D})`:
`(∑ i, yBar i • A i) + SBar = η • infeasibleDualResidual A C y S` and
`(SBar + η • S).PosSemidef`. -/
def IsIrIiRefiningDualShiftedFeasible (A : m → Matrix n n ℝ) (C : Matrix n n ℝ) (y : m → ℝ)
    (S : Matrix n n ℝ) (η : ℝ) (yBar : m → ℝ) (SBar : Matrix n n ℝ) : Prop :=
  (∑ i : m, yBar i • A i) + SBar = η • infeasibleDualResidual A C y S ∧
    (SBar + η • S).PosSemidef

omit [Fintype n] in
lemma isIrIiRefiningDualShiftedFeasible_def (A : m → Matrix n n ℝ) (C : Matrix n n ℝ)
    (y : m → ℝ) (S : Matrix n n ℝ) (η : ℝ) (yBar : m → ℝ) (SBar : Matrix n n ℝ) :
    IsIrIiRefiningDualShiftedFeasible A C y S η yBar SBar =
      ((∑ i : m, yBar i • A i) + SBar = η • infeasibleDualResidual A C y S ∧
        (SBar + η • S).PosSemidef) := by rfl

omit [Fintype n] in
@[simp, grind =]
lemma isIrIiRefiningDualShiftedFeasible_iff {A : m → Matrix n n ℝ} {C : Matrix n n ℝ}
    {y : m → ℝ} {S : Matrix n n ℝ} {η : ℝ} {yBar : m → ℝ} {SBar : Matrix n n ℝ} :
    IsIrIiRefiningDualShiftedFeasible A C y S η yBar SBar ↔
      (∑ i : m, yBar i • A i) + SBar = η • infeasibleDualResidual A C y S ∧
        (SBar + η • S).PosSemidef := by rfl

omit [Fintype n] in
/-- Exact equivalence between shifted dual feasibility of `(yBar, SBar)` and unshifted dual
feasibility of `(yBar, SBar + η • S)`. -/
theorem isIrIiRefiningDualShiftedFeasible_iff_unshifted {A : m → Matrix n n ℝ} {C : Matrix n n ℝ}
    {y : m → ℝ} {S : Matrix n n ℝ} {η : ℝ} {yBar : m → ℝ} {SBar : Matrix n n ℝ} :
    IsIrIiRefiningDualShiftedFeasible A C y S η yBar SBar ↔
      IsIrIiRefiningDualUnshiftedFeasible A C y S η yBar (SBar + η • S) := by
  rw [isIrIiRefiningDualShiftedFeasible_iff, isIrIiRefiningDualUnshiftedFeasible_iff]
  refine and_congr_left' ?_
  rw [← add_assoc]
  exact ⟨fun h ↦ by rw [h], add_right_cancel⟩

/-- Exact duality-gap identity for the infeasible interior refining pair under the unshifted dual
variable `S'`. -/
theorem irIiRefining_duality_gap_eq {A : m → Matrix n n ℝ} {b : m → ℝ}
    {C X S XBar S' : Matrix n n ℝ} {y yBar : m → ℝ} {η : ℝ}
    (hP : ∀ i : m, (A i * XBar).trace = η * sdpPrimalResidual A b X i)
    (hD : (∑ i : m, yBar i • A i) + S' = η • infeasibleDualResidual A C y S + η • S) :
    irIiRefiningPrimalObj A C y S η XBar - irIiRefiningDualUnshiftedObj A b X η yBar S' =
      ((XBar + η • X) * S').trace := by
  have hS'eq : S' = η • (infeasibleDualResidual A C y S + S) - ∑ i : m, yBar i • A i := by
    rw [smul_add]; exact eq_sub_of_add_eq' hD
  have hsum : η * sdpDualObj (sdpPrimalResidual A b X) yBar =
      ((∑ i : m, yBar i • A i) * XBar).trace := by
    rw [sdpDualObj_def, Finset.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ← mul_assoc, hP i, mul_comm]
  have hXBarS' : (XBar * S').trace =
      η * ((infeasibleDualResidual A C y S + S) * XBar).trace -
        ((∑ i : m, yBar i • A i) * XBar).trace := by
    rw [hS'eq, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      Matrix.trace_mul_comm XBar (infeasibleDualResidual A C y S + S), Matrix.mul_sum,
      Matrix.trace_sum]
    congr 1
    rw [Matrix.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_mul_comm]
  rw [irIiRefiningPrimalObj_def, irIiRefiningDualUnshiftedObj_def]
  have hRHS : ((XBar + η • X) * S').trace = (XBar * S').trace + η * (X * S').trace := by
    rw [Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rw [hRHS, hXBarS', hsum, Matrix.add_mul, Matrix.trace_add]
  ring

/-- Shifted duality-gap identity `((XBar + η • X) * (SBar + η • S)).trace` for the infeasible
interior refining pair in shifted dual variables `(yBar, SBar)`. -/
theorem irIiRefining_duality_gap_shifted_eq {A : m → Matrix n n ℝ} {b : m → ℝ}
    {C X S XBar SBar : Matrix n n ℝ} {y yBar : m → ℝ} {η : ℝ}
    (hP : ∀ i : m, (A i * XBar).trace = η * sdpPrimalResidual A b X i)
    (hD : (∑ i : m, yBar i • A i) + SBar = η • infeasibleDualResidual A C y S) :
    irIiRefiningPrimalObj A C y S η XBar - irIiRefiningDualShiftedObj A b X S η yBar SBar =
      ((XBar + η • X) * (SBar + η • S)).trace := by
  rw [irIiRefiningDualShiftedObj_eq_unshifted]
  refine irIiRefining_duality_gap_eq hP ?_
  rw [← add_assoc, hD]

/-- Weak duality for the infeasible interior refining pair `(\bar{P})`–`(\bar{D})`. -/
theorem irIiRefining_weak_duality {A : m → Matrix n n ℝ} {b : m → ℝ}
    {C X S XBar SBar : Matrix n n ℝ} {y yBar : m → ℝ} {η : ℝ}
    (hP : IsIrInRefiningPrimalFeasible A b X η XBar)
    (hD : IsIrIiRefiningDualShiftedFeasible A C y S η yBar SBar) :
    irIiRefiningDualShiftedObj A b X S η yBar SBar ≤ irIiRefiningPrimalObj A C y S η XBar := by
  rcases isIrInRefiningPrimalFeasible_iff.mp hP with ⟨hP1, hP2⟩
  rcases isIrIiRefiningDualShiftedFeasible_iff.mp hD with ⟨hD1, hD2⟩
  have hnn : 0 ≤ ((XBar + η • X) * (SBar + η • S)).trace := hP2.trace_mul_nonneg hD2
  linarith [irIiRefining_duality_gap_shifted_eq hP1 hD1]

/-- An `ε`-precise infeasible interior solution `(XBar, yBar, SBar)` to the refining problem. -/
def IsIrIiRefiningPrecise (A : m → Matrix n n ℝ) (b : m → ℝ) (C X : Matrix n n ℝ) (y : m → ℝ)
    (S : Matrix n n ℝ) (η ε : ℝ) (XBar : Matrix n n ℝ) (yBar : m → ℝ)
    (SBar : Matrix n n ℝ) : Prop :=
  (XBar + η • X).PosSemidef ∧ (SBar + η • S).PosSemidef ∧
    matrixFrobNorm (η • infeasibleDualResidual A C y S - ∑ i : m, yBar i • A i - SBar) ≤ ε ∧
    (∀ i : m, |η * sdpPrimalResidual A b X i - (A i * XBar).trace| ≤ ε) ∧
    ((XBar + η • X) * (SBar + η • S)).trace ≤ ε

lemma isIrIiRefiningPrecise_def (A : m → Matrix n n ℝ) (b : m → ℝ) (C X : Matrix n n ℝ)
    (y : m → ℝ) (S : Matrix n n ℝ) (η ε : ℝ) (XBar : Matrix n n ℝ) (yBar : m → ℝ)
    (SBar : Matrix n n ℝ) :
    IsIrIiRefiningPrecise A b C X y S η ε XBar yBar SBar =
      ((XBar + η • X).PosSemidef ∧ (SBar + η • S).PosSemidef ∧
        matrixFrobNorm (η • infeasibleDualResidual A C y S - ∑ i : m, yBar i • A i - SBar) ≤ ε ∧
        (∀ i : m, |η * sdpPrimalResidual A b X i - (A i * XBar).trace| ≤ ε) ∧
        ((XBar + η • X) * (SBar + η • S)).trace ≤ ε) := by rfl

@[simp, grind =]
lemma isIrIiRefiningPrecise_iff {A : m → Matrix n n ℝ} {b : m → ℝ} {C X : Matrix n n ℝ}
    {y : m → ℝ} {S : Matrix n n ℝ} {η ε : ℝ} {XBar : Matrix n n ℝ} {yBar : m → ℝ}
    {SBar : Matrix n n ℝ} :
    IsIrIiRefiningPrecise A b C X y S η ε XBar yBar SBar ↔
      (XBar + η • X).PosSemidef ∧ (SBar + η • S).PosSemidef ∧
        matrixFrobNorm (η • infeasibleDualResidual A C y S - ∑ i : m, yBar i • A i - SBar) ≤ ε ∧
        (∀ i : m, |η * sdpPrimalResidual A b X i - (A i * XBar).trace| ≤ ε) ∧
        ((XBar + η • X) * (SBar + η • S)).trace ≤ ε := by rfl

/-- `ℓ₂` primal-residual variant of `IsIrIiRefiningPrecise`. -/
def IsIrIiRefiningL2Precise (A : m → Matrix n n ℝ) (b : m → ℝ) (C X : Matrix n n ℝ)
    (y : m → ℝ) (S : Matrix n n ℝ) (η ε : ℝ) (XBar : Matrix n n ℝ) (yBar : m → ℝ)
    (SBar : Matrix n n ℝ) : Prop :=
  (XBar + η • X).PosSemidef ∧ (SBar + η • S).PosSemidef ∧
    matrixFrobNorm (η • infeasibleDualResidual A C y S - ∑ i : m, yBar i • A i - SBar) ≤ ε ∧
    ‖WithLp.toLp 2 (fun i : m ↦ η * sdpPrimalResidual A b X i - (A i * XBar).trace)‖ ≤ ε ∧
    ((XBar + η • X) * (SBar + η • S)).trace ≤ ε

lemma isIrIiRefiningL2Precise_def (A : m → Matrix n n ℝ) (b : m → ℝ) (C X : Matrix n n ℝ)
    (y : m → ℝ) (S : Matrix n n ℝ) (η ε : ℝ) (XBar : Matrix n n ℝ) (yBar : m → ℝ)
    (SBar : Matrix n n ℝ) :
    IsIrIiRefiningL2Precise A b C X y S η ε XBar yBar SBar =
      ((XBar + η • X).PosSemidef ∧ (SBar + η • S).PosSemidef ∧
        matrixFrobNorm (η • infeasibleDualResidual A C y S - ∑ i : m, yBar i • A i - SBar) ≤ ε ∧
        ‖WithLp.toLp 2 (fun i : m ↦ η * sdpPrimalResidual A b X i - (A i * XBar).trace)‖ ≤ ε ∧
        ((XBar + η • X) * (SBar + η • S)).trace ≤ ε) := by rfl

@[simp, grind =]
lemma isIrIiRefiningL2Precise_iff {A : m → Matrix n n ℝ} {b : m → ℝ} {C X : Matrix n n ℝ}
    {y : m → ℝ} {S : Matrix n n ℝ} {η ε : ℝ} {XBar : Matrix n n ℝ} {yBar : m → ℝ}
    {SBar : Matrix n n ℝ} :
    IsIrIiRefiningL2Precise A b C X y S η ε XBar yBar SBar ↔
      (XBar + η • X).PosSemidef ∧ (SBar + η • S).PosSemidef ∧
        matrixFrobNorm (η • infeasibleDualResidual A C y S - ∑ i : m, yBar i • A i - SBar) ≤ ε ∧
        ‖WithLp.toLp 2 (fun i : m ↦ η * sdpPrimalResidual A b X i - (A i * XBar).trace)‖ ≤ ε ∧
        ((XBar + η • X) * (SBar + η • S)).trace ≤ ε := by rfl

/-- Strict positive-definite interior refining precision (`XBar + η • X ≻ 0` and
`SBar + η • S ≻ 0`). -/
def IsIrIiRefiningStrictPrecise (A : m → Matrix n n ℝ) (b : m → ℝ) (C X : Matrix n n ℝ)
    (y : m → ℝ) (S : Matrix n n ℝ) (η ε : ℝ) (XBar : Matrix n n ℝ) (yBar : m → ℝ)
    (SBar : Matrix n n ℝ) : Prop :=
  (XBar + η • X).PosDef ∧ (SBar + η • S).PosDef ∧
    matrixFrobNorm (η • infeasibleDualResidual A C y S - ∑ i : m, yBar i • A i - SBar) ≤ ε ∧
    (∀ i : m, |η * sdpPrimalResidual A b X i - (A i * XBar).trace| ≤ ε) ∧
    ((XBar + η • X) * (SBar + η • S)).trace ≤ ε

lemma isIrIiRefiningStrictPrecise_def (A : m → Matrix n n ℝ) (b : m → ℝ) (C X : Matrix n n ℝ)
    (y : m → ℝ) (S : Matrix n n ℝ) (η ε : ℝ) (XBar : Matrix n n ℝ) (yBar : m → ℝ)
    (SBar : Matrix n n ℝ) :
    IsIrIiRefiningStrictPrecise A b C X y S η ε XBar yBar SBar =
      ((XBar + η • X).PosDef ∧ (SBar + η • S).PosDef ∧
        matrixFrobNorm (η • infeasibleDualResidual A C y S - ∑ i : m, yBar i • A i - SBar) ≤ ε ∧
        (∀ i : m, |η * sdpPrimalResidual A b X i - (A i * XBar).trace| ≤ ε) ∧
        ((XBar + η • X) * (SBar + η • S)).trace ≤ ε) := by rfl

@[simp, grind =]
lemma isIrIiRefiningStrictPrecise_iff {A : m → Matrix n n ℝ} {b : m → ℝ} {C X : Matrix n n ℝ}
    {y : m → ℝ} {S : Matrix n n ℝ} {η ε : ℝ} {XBar : Matrix n n ℝ} {yBar : m → ℝ}
    {SBar : Matrix n n ℝ} :
    IsIrIiRefiningStrictPrecise A b C X y S η ε XBar yBar SBar ↔
      (XBar + η • X).PosDef ∧ (SBar + η • S).PosDef ∧
        matrixFrobNorm (η • infeasibleDualResidual A C y S - ∑ i : m, yBar i • A i - SBar) ≤ ε ∧
        (∀ i : m, |η * sdpPrimalResidual A b X i - (A i * XBar).trace| ≤ ε) ∧
        ((XBar + η • X) * (SBar + η • S)).trace ≤ ε := by rfl

/-- Exact equivalence between `IsIrIiRefiningPrecise` for `(XBar, yBar, SBar)` and membership of
`(XBar + η • X, yBar, SBar + η • S)` in `\mathcal{PD}_\epsilon^{\mathrm{II}}` for the shifted
standard-form problem `(A, η • b, η • sdoDualSlack A C y)`. -/
theorem isIrIiRefiningPrecise_iff_isSdpInfeasibleInteriorPrecise {A : m → Matrix n n ℝ}
    {b : m → ℝ} {C X : Matrix n n ℝ} {y : m → ℝ} {S : Matrix n n ℝ} {η ε : ℝ}
    {XBar : Matrix n n ℝ} {yBar : m → ℝ} {SBar : Matrix n n ℝ} :
    IsIrIiRefiningPrecise A b C X y S η ε XBar yBar SBar ↔
      IsSdpInfeasibleInteriorPrecise A (η • b) (η • (infeasibleDualResidual A C y S + S)) ε
        (XBar + η • X) yBar (SBar + η • S) := by
  rw [isIrIiRefiningPrecise_iff, isSdpInfeasibleInteriorPrecise_iff]
  have hC_id : infeasibleDualResidual A (η • (infeasibleDualResidual A C y S + S)) yBar
      (SBar + η • S) = η • infeasibleDualResidual A C y S - ∑ i : m, yBar i • A i - SBar := by
    rw [infeasibleDualResidual_def, smul_add]
    abel
  have hb_id : ∀ i : m, sdpPrimalResidual A (η • b) (XBar + η • X) i =
      η * sdpPrimalResidual A b X i - (A i * XBar).trace := fun i ↦ by
    simp only [sdpPrimalResidual_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_add,
      Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul]
    ring
  simp_rw [hC_id, hb_id]

/-- **Infeasible interior iterative refinement step**: if `(XBar, yBar, SBar)` is an `ε`-precise
solution to the infeasible interior refining problem at scaling `1 ≤ η`, then the updated triple
`(X + η⁻¹ • XBar, y + η⁻¹ • yBar, S + η⁻¹ • SBar)` belongs to
`\mathcal{PD}_{\epsilon / \eta}^{\mathrm{II}}` for `(A, b, C)` and satisfies quadratic
complementarity reduction `((X + η⁻¹ • XBar) * (S + η⁻¹ • SBar)).trace ≤ ε / η ^ 2`. -/
theorem isSdpInfeasibleInteriorPrecise_update {A : m → Matrix n n ℝ} {b : m → ℝ}
    {C X S XBar SBar : Matrix n n ℝ} {y yBar : m → ℝ} {η ε : ℝ}
    (hη : 1 ≤ η) (href : IsIrIiRefiningPrecise A b C X y S η ε XBar yBar SBar) :
    IsSdpInfeasibleInteriorPrecise A b C (ε / η)
      (X + η⁻¹ • XBar) (y + η⁻¹ • yBar) (S + η⁻¹ • SBar) ∧
      ((X + η⁻¹ • XBar) * (S + η⁻¹ • SBar)).trace ≤ ε / η ^ 2 := by
  have hη_pos : 0 < η := lt_of_lt_of_le zero_lt_one hη
  have hη_inv_nn : 0 ≤ η⁻¹ := inv_nonneg.mpr hη_pos.le
  rcases isIrIiRefiningPrecise_iff.mp href with ⟨hXhat, hShat, hC_res, hb_res, hXS_res⟩
  have hε0 : 0 ≤ ε := (matrixFrobNorm_nonneg _).trans hC_res
  have hXnew_eq : X + η⁻¹ • XBar = η⁻¹ • (XBar + η • X) := by
    rw [smul_add, smul_smul, inv_mul_cancel₀ hη_pos.ne', one_smul, add_comm]
  have hSnew_eq : S + η⁻¹ • SBar = η⁻¹ • (SBar + η • S) := by
    rw [smul_add, smul_smul, inv_mul_cancel₀ hη_pos.ne', one_smul, add_comm]
  have hXnew_psd : (X + η⁻¹ • XBar).PosSemidef := hXnew_eq ▸ hXhat.smul hη_inv_nn
  have hSnew_psd : (S + η⁻¹ • SBar).PosSemidef := hSnew_eq ▸ hShat.smul hη_inv_nn
  have hCnew : matrixFrobNorm (infeasibleDualResidual A C (y + η⁻¹ • yBar) (S + η⁻¹ • SBar)) ≤
      ε / η := by
    rw [infeasibleDualResidual_add_inv_smul A C y yBar S SBar hη_pos.ne', matrixFrobNorm_smul,
      Real.norm_eq_abs, abs_of_nonneg hη_inv_nn, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hC_res hη_inv_nn
  have hbnew : ∀ i : m, |sdpPrimalResidual A b (X + η⁻¹ • XBar) i| ≤ ε / η := fun i ↦ by
    rw [sdpPrimalResidual_add_inv_smul A b X XBar hη_pos.ne' i, abs_mul, abs_of_nonneg hη_inv_nn,
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hb_res i) hη_inv_nn
  have hXS_sq : ((X + η⁻¹ • XBar) * (S + η⁻¹ • SBar)).trace ≤ ε / η ^ 2 := by
    rw [hXnew_eq, hSnew_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
      Matrix.trace_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, div_eq_inv_mul, ← inv_pow]
    exact mul_le_mul_of_nonneg_left hXS_res (pow_nonneg hη_inv_nn 2)
  have hsq_le : ε / η ^ 2 ≤ ε / η := div_le_div_of_nonneg_left hε0 hη_pos (by nlinarith)
  exact ⟨isSdpInfeasibleInteriorPrecise_iff.mpr
    ⟨hXnew_psd, hSnew_psd, hCnew, hbnew, hXS_sq.trans hsq_le⟩, hXS_sq⟩

/-- `ℓ₂` primal-residual version of `isSdpInfeasibleInteriorPrecise_update`. -/
theorem isSdpInfeasibleInteriorL2Precise_update {A : m → Matrix n n ℝ} {b : m → ℝ}
    {C X S XBar SBar : Matrix n n ℝ} {y yBar : m → ℝ} {η ε : ℝ}
    (hη : 1 ≤ η) (href : IsIrIiRefiningL2Precise A b C X y S η ε XBar yBar SBar) :
    IsSdpInfeasibleInteriorL2Precise A b C (ε / η)
      (X + η⁻¹ • XBar) (y + η⁻¹ • yBar) (S + η⁻¹ • SBar) ∧
      ((X + η⁻¹ • XBar) * (S + η⁻¹ • SBar)).trace ≤ ε / η ^ 2 := by
  have hη_pos : 0 < η := lt_of_lt_of_le zero_lt_one hη
  have hη_inv_nn : 0 ≤ η⁻¹ := inv_nonneg.mpr hη_pos.le
  rcases isIrIiRefiningL2Precise_iff.mp href with ⟨hXhat, hShat, hC_res, hb_l2, hXS_res⟩
  have hε0 : 0 ≤ ε := (matrixFrobNorm_nonneg _).trans hC_res
  have hXnew_eq : X + η⁻¹ • XBar = η⁻¹ • (XBar + η • X) := by
    rw [smul_add, smul_smul, inv_mul_cancel₀ hη_pos.ne', one_smul, add_comm]
  have hSnew_eq : S + η⁻¹ • SBar = η⁻¹ • (SBar + η • S) := by
    rw [smul_add, smul_smul, inv_mul_cancel₀ hη_pos.ne', one_smul, add_comm]
  have hCnew : matrixFrobNorm (infeasibleDualResidual A C (y + η⁻¹ • yBar) (S + η⁻¹ • SBar)) ≤
      ε / η := by
    rw [infeasibleDualResidual_add_inv_smul A C y yBar S SBar hη_pos.ne', matrixFrobNorm_smul,
      Real.norm_eq_abs, abs_of_nonneg hη_inv_nn, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hC_res hη_inv_nn
  have hbnew : ‖WithLp.toLp 2 (sdpPrimalResidual A b (X + η⁻¹ • XBar))‖ ≤ ε / η := by
    rw [toLp_sdpPrimalResidual_add_inv_smul A b X XBar hη_pos.ne', norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hη_inv_nn, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hb_l2 hη_inv_nn
  have hXS_sq : ((X + η⁻¹ • XBar) * (S + η⁻¹ • SBar)).trace ≤ ε / η ^ 2 := by
    rw [hXnew_eq, hSnew_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
      Matrix.trace_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, div_eq_inv_mul, ← inv_pow]
    exact mul_le_mul_of_nonneg_left hXS_res (pow_nonneg hη_inv_nn 2)
  have hsq_le : ε / η ^ 2 ≤ ε / η := div_le_div_of_nonneg_left hε0 hη_pos (by nlinarith)
  exact ⟨isSdpInfeasibleInteriorL2Precise_iff.mpr
    ⟨hXnew_eq ▸ hXhat.smul hη_inv_nn, hSnew_eq ▸ hShat.smul hη_inv_nn, hCnew, hbnew,
      hXS_sq.trans hsq_le⟩, hXS_sq⟩

/-- Strict positive-definiteness preservation in `isSdpInfeasibleInteriorPrecise_update`. -/
theorem isSdpStrictInfeasibleInteriorPrecise_update {A : m → Matrix n n ℝ} {b : m → ℝ}
    {C X S XBar SBar : Matrix n n ℝ} {y yBar : m → ℝ} {η ε : ℝ}
    (hη : 1 ≤ η) (href : IsIrIiRefiningStrictPrecise A b C X y S η ε XBar yBar SBar) :
    IsSdpStrictInfeasibleInteriorPrecise A b C (ε / η)
      (X + η⁻¹ • XBar) (y + η⁻¹ • yBar) (S + η⁻¹ • SBar) ∧
      ((X + η⁻¹ • XBar) * (S + η⁻¹ • SBar)).trace ≤ ε / η ^ 2 := by
  have hη_pos : 0 < η := lt_of_lt_of_le zero_lt_one hη
  have hη_inv_pos : 0 < η⁻¹ := inv_pos.mpr hη_pos
  have hXnew_eq : X + η⁻¹ • XBar = η⁻¹ • (XBar + η • X) := by
    rw [smul_add, smul_smul, inv_mul_cancel₀ hη_pos.ne', one_smul, add_comm]
  have hSnew_eq : S + η⁻¹ • SBar = η⁻¹ • (SBar + η • S) := by
    rw [smul_add, smul_smul, inv_mul_cancel₀ hη_pos.ne', one_smul, add_comm]
  rcases isIrIiRefiningStrictPrecise_iff.mp href with ⟨hXpd, hSpd, hrest⟩
  obtain ⟨hweak, hsq⟩ := isSdpInfeasibleInteriorPrecise_update hη
    (isIrIiRefiningPrecise_iff.mpr ⟨hXpd.posSemidef, hSpd.posSemidef, hrest⟩)
  rcases isSdpInfeasibleInteriorPrecise_iff.mp hweak with ⟨-, -, hweak_rest⟩
  exact ⟨isSdpStrictInfeasibleInteriorPrecise_iff.mpr
    ⟨hXnew_eq ▸ hXpd.smul hη_inv_pos, hSnew_eq ▸ hSpd.smul hη_inv_pos, hweak_rest⟩, hsq⟩

/-- Combined primal, complementarity, and dual-Frobenius residual `r` of the infeasible interior
iterative refinement method. -/
noncomputable def infeasibleInteriorResidual (A : m → Matrix n n ℝ) (b : m → ℝ)
    (C X : Matrix n n ℝ) (y : m → ℝ) (S : Matrix n n ℝ) : ℝ :=
  max (max (sdpPrimalResidualSup A b X) ((X * S).trace))
    (matrixFrobNorm (infeasibleDualResidual A C y S))

lemma infeasibleInteriorResidual_def (A : m → Matrix n n ℝ) (b : m → ℝ)
    (C X : Matrix n n ℝ) (y : m → ℝ) (S : Matrix n n ℝ) :
    infeasibleInteriorResidual A b C X y S =
      max (max (sdpPrimalResidualSup A b X) ((X * S).trace))
        (matrixFrobNorm (infeasibleDualResidual A C y S)) := by rfl

/-- `infeasibleInteriorResidual` is always nonnegative. -/
theorem infeasibleInteriorResidual_nonneg (A : m → Matrix n n ℝ) (b : m → ℝ)
    (C X : Matrix n n ℝ) (y : m → ℝ) (S : Matrix n n ℝ) :
    0 ≤ infeasibleInteriorResidual A b C X y S := by
  rw [infeasibleInteriorResidual_def]
  exact le_max_of_le_right (matrixFrobNorm_nonneg _)

/-- Exact residual characterization of `IsSdpInfeasibleInteriorPrecise`. -/
theorem isSdpInfeasibleInteriorPrecise_iff_residual {A : m → Matrix n n ℝ} {b : m → ℝ}
    {C X : Matrix n n ℝ} {y : m → ℝ} {S : Matrix n n ℝ} {r : ℝ} :
    IsSdpInfeasibleInteriorPrecise A b C r X y S ↔
      X.PosSemidef ∧ S.PosSemidef ∧ infeasibleInteriorResidual A b C X y S ≤ r := by
  refine ⟨fun h ↦ ?_, fun ⟨hX, hS, hr⟩ ↦ ?_⟩
  · have hr0 : 0 ≤ r := nonneg_of_isSdpInfeasibleInteriorPrecise h
    rcases isSdpInfeasibleInteriorPrecise_iff.mp h with ⟨hX, hS, hC, hb, hXS⟩
    refine ⟨hX, hS, ?_⟩
    rw [infeasibleInteriorResidual_def, max_le_iff, max_le_iff, sdpPrimalResidualSup_le_iff hr0]
    exact ⟨⟨hb, hXS⟩, hC⟩
  · have hr0 : 0 ≤ r := (infeasibleInteriorResidual_nonneg A b C X y S).trans hr
    rw [infeasibleInteriorResidual_def, max_le_iff, max_le_iff,
      sdpPrimalResidualSup_le_iff hr0] at hr
    exact isSdpInfeasibleInteriorPrecise_iff.mpr ⟨hX, hS, hr.2, hr.1.1, hr.1.2⟩

end Refining

/-! ### 3. Premature-Stopping Counterexample and `Fin 2` Separation Witness -/

/-- **Premature-termination counterexample on `Fin 2`** for the literal `X^{(k)} • S^{(k)} > ε̃`
stopping test in the infeasible interior IR loop: for every `0 < ε̃ < ε`, there exist a strictly
primal–dual feasible `2 × 2` SDO `(A, b, C)` (with strictly interior witness `(X₀, y₀, S₀)`) and a
strictly interior `ε`-precise iterate `(X₁, y₁, S₁)` (`X₁ ≻ 0`, `S₁ ≻ 0`) such that
`(X₁ * S₁).trace ≤ ε̃` (terminating the unedited loop immediately), yet
`(X₁, y₁, S₁) ∉ \mathcal{PD}_{\tilde{\epsilon}}^{\mathrm{II}}` while
`infeasibleInteriorResidual > ε̃`. -/
theorem exists_alg_ir_ii_premature_stop_fin_two {εTilde ε : ℝ}
    (hεTilde : 0 < εTilde) (hεlt : εTilde < ε) :
    ∃ (A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 1 → ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ)
      (X₀ : Matrix (Fin 2) (Fin 2) ℝ) (y₀ : Fin 1 → ℝ) (S₀ : Matrix (Fin 2) (Fin 2) ℝ)
      (X₁ : Matrix (Fin 2) (Fin 2) ℝ) (y₁ : Fin 1 → ℝ) (S₁ : Matrix (Fin 2) (Fin 2) ℝ),
      (∀ i, (A i).IsSymm) ∧ C.IsSymm ∧
      IsSdoPrimalInterior A b X₀ ∧ IsSdoDualInterior A C y₀ S₀ ∧
      IsSdpStrictInfeasibleInteriorPrecise A b C ε X₁ y₁ S₁ ∧
      ¬ ((X₁ * S₁).trace > εTilde) ∧
      ¬ IsSdpInfeasibleInteriorPrecise A b C εTilde X₁ y₁ S₁ ∧
      infeasibleInteriorResidual A b C X₁ y₁ S₁ > εTilde := by
  have hε0 : 0 < ε := hεTilde.trans hεlt
  let A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let b : Fin 1 → ℝ := fun _ ↦ ε + εTilde / 2
  let C : Matrix (Fin 2) (Fin 2) ℝ := 1
  let X₀ : Matrix (Fin 2) (Fin 2) ℝ := ((ε + εTilde / 2) / 2) • 1
  let y₀ : Fin 1 → ℝ := fun _ ↦ 1 / 2
  let S₀ : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
  let X₁ : Matrix (Fin 2) (Fin 2) ℝ := (εTilde / 4) • 1
  let y₁ : Fin 1 → ℝ := 0
  let S₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
  have htr_one : ((1 : Matrix (Fin 2) (Fin 2) ℝ)).trace = 2 := by simp [Matrix.trace]
  have hX₀_int : IsSdoPrimalInterior A b X₀ := by
    refine isSdoPrimalInterior_iff.mpr ⟨PosDef.one.smul (by positivity), fun i ↦ ?_⟩
    fin_cases i
    simp [A, b, X₀, htr_one]
  have hyS₀_int : IsSdoDualInterior A C y₀ S₀ := by
    refine isSdoDualInterior_iff.mpr ⟨?_, PosDef.one.smul (by positivity)⟩
    ext j k
    fin_cases j <;> fin_cases k <;> simp [S₀, C, y₀, A, sdoDualSlack_apply] <;> norm_num
  have hC₁ : infeasibleDualResidual A C y₁ S₁ = 0 := by
    simp [C, y₁, S₁]
  have htr₁ : (X₁ * S₁).trace = εTilde / 2 := by
    simp [X₁, S₁, htr_one]; ring
  have hprec : IsSdpStrictInfeasibleInteriorPrecise A b C ε X₁ y₁ S₁ := by
    refine isSdpStrictInfeasibleInteriorPrecise_iff.mpr
      ⟨PosDef.one.smul (by positivity), PosDef.one, ?_, ?_, ?_⟩
    · rw [hC₁, matrixFrobNorm_zero]; exact hε0.le
    · intro i; fin_cases i
      have hres : sdpPrimalResidual A b X₁ 0 = ε := by
        simp [sdpPrimalResidual_apply, b, A, X₁, htr_one]; ring
      change |sdpPrimalResidual A b X₁ 0| ≤ ε
      rw [hres, abs_of_pos hε0]
    · rw [htr₁]; linarith
  have hnot_prec : ¬ IsSdpInfeasibleInteriorPrecise A b C εTilde X₁ y₁ S₁ := by
    intro hbad
    rcases isSdpInfeasibleInteriorPrecise_iff.mp hbad with ⟨-, -, -, hb, -⟩
    have h0 := hb 0
    have hres : sdpPrimalResidual A b X₁ 0 = ε := by
      simp [sdpPrimalResidual_apply, b, A, X₁, htr_one]; ring
    rw [hres, abs_of_pos hε0] at h0
    linarith
  have hres_gt : infeasibleInteriorResidual A b C X₁ y₁ S₁ > εTilde := by
    by_contra! hle
    rcases isSdpStrictInfeasibleInteriorPrecise_iff.mp hprec with ⟨hX₁pd, hS₁pd, -⟩
    exact hnot_prec (isSdpInfeasibleInteriorPrecise_iff_residual.mpr
      ⟨hX₁pd.posSemidef, hS₁pd.posSemidef, hle⟩)
  exact ⟨A, b, C, X₀, y₀, S₀, X₁, y₁, S₁, fun _ ↦ isSymm_one, isSymm_one,
    hX₀_int, hyS₀_int, hprec, by rw [htr₁]; linarith, hnot_prec, hres_gt⟩

/-- Non-vacuity and sharpness witness on `Fin 2` for `IsSdpInfeasibleInteriorPrecise` and
`IsSdpStrictInfeasibleInteriorPrecise`: produces an SDO `(A, b, C)` with a strictly interior
`(1 / 2)`-precise iterate that violates tolerance `ε = 1 / 4`. -/
theorem exists_isSdpInfeasibleInteriorPrecise_pos_neg_fin_two :
    ∃ (A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 1 → ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ)
      (X S : Matrix (Fin 2) (Fin 2) ℝ) (y : Fin 1 → ℝ),
      IsSdpStrictInfeasibleInteriorPrecise A b C (1 / 2) X y S ∧
      IsSdpInfeasibleInteriorPrecise A b C (1 / 2) X y S ∧
      ¬ IsSdpInfeasibleInteriorPrecise A b C (1 / 4) X y S := by
  let A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let b : Fin 1 → ℝ := fun _ ↦ 1
  let C : Matrix (Fin 2) (Fin 2) ℝ := 1
  let X : Matrix (Fin 2) (Fin 2) ℝ := (1 / 4 : ℝ) • 1
  let y : Fin 1 → ℝ := fun _ ↦ 1 / 2
  let S : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
  have htr_one : ((1 : Matrix (Fin 2) (Fin 2) ℝ)).trace = 2 := by simp [Matrix.trace]
  have hC : infeasibleDualResidual A C y S = 0 := by
    ext j k; fin_cases j <;> fin_cases k <;> simp [C, y, A, S, sdoDualSlack_apply] <;> norm_num
  have hres : sdpPrimalResidual A b X 0 = 1 / 2 := by
    simp [sdpPrimalResidual_apply, b, A, X, htr_one]; norm_num
  have hstrict : IsSdpStrictInfeasibleInteriorPrecise A b C (1 / 2) X y S := by
    refine isSdpStrictInfeasibleInteriorPrecise_iff.mpr
      ⟨PosDef.one.smul (by positivity), PosDef.one.smul (by positivity), ?_, fun i ↦ ?_, ?_⟩
    · rw [hC, matrixFrobNorm_zero]; norm_num
    · fin_cases i; change |sdpPrimalResidual A b X 0| ≤ 1 / 2; rw [hres]; norm_num
    · simp [X, S, htr_one]; norm_num
  have hneg : ¬ IsSdpInfeasibleInteriorPrecise A b C (1 / 4) X y S := by
    intro hbad
    rcases isSdpInfeasibleInteriorPrecise_iff.mp hbad with ⟨-, -, -, hb, -⟩
    have h0 := hb 0
    rw [hres] at h0
    norm_num at h0
  exact ⟨A, b, C, X, S, y, hstrict, hstrict.to_isSdpInfeasibleInteriorPrecise, hneg⟩

end InfeasibleInterior

end Papers.arxiv_2312_11253
