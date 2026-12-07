module
/- Source paper attribution (adapted work):
   Title: Sliding Mode Observer for Set-valued Lur'e Systems and Chattering Removing
   Authors: Samir Adly, Ba Khiet Le — arXiv:2303.18052 (v2), https://arxiv.org/abs/2303.18052
   Copyright © 2023 Samir Adly, Ba Khiet Le. Licensed under Creative Commons Attribution 4.0
   International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
   Legal code & disclaimer of warranties (Sec. 5):
   https://creativecommons.org/licenses/by/4.0/legalcode — provided without warranties.
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: Neither the authors nor licensors endorse this adaptation. -/

public import Papers.arxiv_2303_18052.BlockMatrices
public import Papers.arxiv_2303_18052.Preliminaries

import PaperLib.Analysis.ODE.UnitBallSignum

/-!
# Reduced-Order Sliding Mode Observer and Asymptotic Convergence

Formalization of Section 4 (*Reduced-order observer*) of Samir Adly and Ba Khiet Le,
*Sliding Mode Observer for Set-valued Lur'e Systems and Chattering Removing*
(`arXiv:2303.18052v2`), building on `Papers.arxiv_2303_18052.BlockMatrices`:

1. **Reduced-order observer assumption and uncertainty matching**:
   `IsLureReducedObserverAssump4Prime` (Assumption 4''), reduced gain annihilation
   $(K \;\; I_d) f_2(x, u) = 0$ for $K = P_{22}^{-1} P_{21}$, and derivation of
   $(P_{21} \;\; P_{22}) f_2(x, u) = 0$ from full-order uncertainty matching
   $f_2(x, u)^{\mathrm{T}} P = h(x, u) (F_q \;\; 0)$ for symmetric block $P$.
2. **Decomposed plant, coordinate transformation, and global observer existence**:
   block characterization of `lurePlantField` and `lureOutput`, the reduced-order observer
   inclusion field `lureReducedObserverField`, `IsLureReducedObserverSolFrom`,
   `lureReducedStateEst`, coordinate transformation `isLureReducedObserverSolFrom_transformed`,
   and global forward Filippov existence `exists_isLureReducedObserverSolFrom`.
3. **Exponential decay, monotone convergence, and strictness witness**:
   quadratic Lyapunov dissipation `reducedObserver_lyapunov_dissipation`, exponential decay
   `reducedOrderObserver_exp_bound`, monotone convergence
   `reducedOrderObserver_tendsto_zero_of_isSetMonotone`, `reducedOrderObserver_tendsto_zero`,
   and the `q = 1, d = 1` strictness witness `exists_reducedObserverAssump4Prime_strict_witness`.

## Source correspondence

- `arXiv:2303.18052v2` (`Adly_Le_R1.tex`, Section 4, lines 639–775):
  - Assumption 4'', Eqs. (18)–(20) (lines 667–674): `IsLureReducedObserverAssump4Prime`,
    `IsLureReducedObserverAssump4Prime.gain_mul_f2_eq_zero`.
  - Decomposed plant, Eqs. (21)–(22) (lines 676–712): `mem_lurePlantField_block_iff`,
    `lureOutput_blockColsFin_zero`, `isLureReducedObserverSolFrom_transformed`.
  - Reduced-order observer, Eq. (23) (lines 713–726): `lureReducedObserverField`,
    `IsLureReducedObserverSolFrom`, `lureReducedStateEst`,
    `exists_isLureReducedObserverSolFrom`.
  - Theorem 6, Eq. (24), Remark 3(ii), and Lyapunov proof (lines 637, 728–767):
    `reducedObserver_lyapunov_dissipation`, `reducedOrderObserver_exp_bound`,
    `reducedOrderObserver_tendsto_zero_of_isSetMonotone`,
    `reducedOrderObserver_tendsto_zero`.
  - Remark 4(i)–(ii) (lines 768–775):
    `blockColsFin_mul_f2_eq_zero_of_transpose_mul_block2x2Fin`,
    `IsLureObserverLMIAssump4With.blockColsFin_mul_f2_eq_zero`,
    `exists_reducedObserverAssump4Prime_strict_witness`.

## Formalization notes

- On line 664, $F_q \in R^{q \times q}$ writes $R$ for $\mathbb{R}$; `IsUnit F_q` is made explicit
  in `reducedOrderObserver_tendsto_zero_of_isSetMonotone` and `reducedOrderObserver_tendsto_zero`.
- On line 769 (Remark 4(i)), transposing $f_2(x, u)^{\mathrm{T}} P = h(x, u) F$ for symmetric $P$
  yields $P f_2(x, u) = F^{\mathrm{T}} h(x, u)^{\mathrm{T}}$ (written without transpose on $h$);
  `blockColsFin_mul_f2_eq_zero_of_transpose_mul_block2x2Fin` proves
  $(P_{21} \;\; P_{22}) f_2(x, u) = 0$ directly.
-/

public section

open Filter MeasureTheory Set ODE
open scoped Matrix MatrixOrder InnerProductSpace Pointwise Topology

namespace Papers.arxiv_2303_18052

/-! ### 1. Reduced-Order Observer Structural Assumption and Uncertainty Matching -/

section ReducedObserverAssumption

/-- Structural LMI, passivity matching, and uncertainty annihilation conditions for the
reduced-order Lur'e observer on `Fin (q + d)` with reduced gain `K = P₂₂⁻¹ * P₂₁`. -/
def IsLureReducedObserverAssump4Prime {q d m r l : ℕ}
    (A₁₂ : Matrix (Fin q) (Fin d) ℝ) (A₂₂ : Matrix (Fin d) (Fin d) ℝ)
    (B₁ : Matrix (Fin q) (Fin m) ℝ) (B₂ : Matrix (Fin d) (Fin m) ℝ)
    (C₂ : Matrix (Fin m) (Fin d) ℝ)
    (f₂ : EuclideanSpace ℝ (Fin (q + d)) → EuclideanSpace ℝ (Fin r) →
      Matrix (Fin (q + d)) (Fin l) ℝ)
    (L₁ ε : ℝ) (Q P₂₂ : Matrix (Fin d) (Fin d) ℝ) (P₂₁ : Matrix (Fin d) (Fin q) ℝ) : Prop :=
  let K := P₂₂⁻¹ * P₂₁
  0 < ε ∧ Q.PosDef ∧ IsUnit P₂₂ ∧
    Q * (A₂₂ + K * A₁₂) + (A₂₂ + K * A₁₂)ᵀ * Q + L₁ • (Q * (K * Kᵀ + 1) * Q) +
      (L₁ + ε) • 1 ≤ 0 ∧
    (B₂ + K * B₁)ᵀ * Q = C₂ ∧
    ∀ x u, blockColsFin P₂₁ P₂₂ * f₂ x u = 0

/-- Definitional unfolding of `IsLureReducedObserverAssump4Prime`. -/
theorem isLureReducedObserverAssump4Prime_def {q d m r l : ℕ}
    (A₁₂ : Matrix (Fin q) (Fin d) ℝ) (A₂₂ : Matrix (Fin d) (Fin d) ℝ)
    (B₁ : Matrix (Fin q) (Fin m) ℝ) (B₂ : Matrix (Fin d) (Fin m) ℝ)
    (C₂ : Matrix (Fin m) (Fin d) ℝ)
    (f₂ : EuclideanSpace ℝ (Fin (q + d)) → EuclideanSpace ℝ (Fin r) →
      Matrix (Fin (q + d)) (Fin l) ℝ)
    (L₁ ε : ℝ) (Q P₂₂ : Matrix (Fin d) (Fin d) ℝ) (P₂₁ : Matrix (Fin d) (Fin q) ℝ) :
    IsLureReducedObserverAssump4Prime A₁₂ A₂₂ B₁ B₂ C₂ f₂ L₁ ε Q P₂₂ P₂₁ =
      (let K := P₂₂⁻¹ * P₂₁;
        0 < ε ∧ Q.PosDef ∧ IsUnit P₂₂ ∧
          Q * (A₂₂ + K * A₁₂) + (A₂₂ + K * A₁₂)ᵀ * Q + L₁ • (Q * (K * Kᵀ + 1) * Q) +
            (L₁ + ε) • 1 ≤ 0 ∧
          (B₂ + K * B₁)ᵀ * Q = C₂ ∧
          ∀ x u, blockColsFin P₂₁ P₂₂ * f₂ x u = 0) := by rfl

/-- Characterization of `IsLureReducedObserverAssump4Prime`. -/
@[grind =]
theorem isLureReducedObserverAssump4Prime_iff {q d m r l : ℕ}
    {A₁₂ : Matrix (Fin q) (Fin d) ℝ} {A₂₂ : Matrix (Fin d) (Fin d) ℝ}
    {B₁ : Matrix (Fin q) (Fin m) ℝ} {B₂ : Matrix (Fin d) (Fin m) ℝ}
    {C₂ : Matrix (Fin m) (Fin d) ℝ}
    {f₂ : EuclideanSpace ℝ (Fin (q + d)) → EuclideanSpace ℝ (Fin r) →
      Matrix (Fin (q + d)) (Fin l) ℝ}
    {L₁ ε : ℝ} {Q P₂₂ : Matrix (Fin d) (Fin d) ℝ} {P₂₁ : Matrix (Fin d) (Fin q) ℝ} :
    IsLureReducedObserverAssump4Prime A₁₂ A₂₂ B₁ B₂ C₂ f₂ L₁ ε Q P₂₂ P₂₁ ↔
      let K := P₂₂⁻¹ * P₂₁
      0 < ε ∧ Q.PosDef ∧ IsUnit P₂₂ ∧
        Q * (A₂₂ + K * A₁₂) + (A₂₂ + K * A₁₂)ᵀ * Q + L₁ • (Q * (K * Kᵀ + 1) * Q) +
          (L₁ + ε) • 1 ≤ 0 ∧
        (B₂ + K * B₁)ᵀ * Q = C₂ ∧
        ∀ x u, blockColsFin P₂₁ P₂₂ * f₂ x u = 0 := Iff.rfl

/-- Positive-definiteness of `Q` under `IsLureReducedObserverAssump4Prime`. -/
theorem IsLureReducedObserverAssump4Prime.posDef_Q {q d m r l : ℕ}
    {A₁₂ : Matrix (Fin q) (Fin d) ℝ} {A₂₂ : Matrix (Fin d) (Fin d) ℝ}
    {B₁ : Matrix (Fin q) (Fin m) ℝ} {B₂ : Matrix (Fin d) (Fin m) ℝ}
    {C₂ : Matrix (Fin m) (Fin d) ℝ}
    {f₂ : EuclideanSpace ℝ (Fin (q + d)) → EuclideanSpace ℝ (Fin r) →
      Matrix (Fin (q + d)) (Fin l) ℝ}
    {L₁ ε : ℝ} {Q P₂₂ : Matrix (Fin d) (Fin d) ℝ} {P₂₁ : Matrix (Fin d) (Fin q) ℝ}
    (h : IsLureReducedObserverAssump4Prime A₁₂ A₂₂ B₁ B₂ C₂ f₂ L₁ ε Q P₂₂ P₂₁) :
    Q.PosDef := h.2.1

/-- Invertibility of `P₂₂` under `IsLureReducedObserverAssump4Prime`. -/
theorem IsLureReducedObserverAssump4Prime.isUnit_P22 {q d m r l : ℕ}
    {A₁₂ : Matrix (Fin q) (Fin d) ℝ} {A₂₂ : Matrix (Fin d) (Fin d) ℝ}
    {B₁ : Matrix (Fin q) (Fin m) ℝ} {B₂ : Matrix (Fin d) (Fin m) ℝ}
    {C₂ : Matrix (Fin m) (Fin d) ℝ}
    {f₂ : EuclideanSpace ℝ (Fin (q + d)) → EuclideanSpace ℝ (Fin r) →
      Matrix (Fin (q + d)) (Fin l) ℝ}
    {L₁ ε : ℝ} {Q P₂₂ : Matrix (Fin d) (Fin d) ℝ} {P₂₁ : Matrix (Fin d) (Fin q) ℝ}
    (h : IsLureReducedObserverAssump4Prime A₁₂ A₂₂ B₁ B₂ C₂ f₂ L₁ ε Q P₂₂ P₂₁) :
    IsUnit P₂₂ := h.2.2.1

/-- Left-multiplying `blockColsFin P₂₁ P₂₂ * f₂ x u = 0` by `P₂₂⁻¹` when `IsUnit P₂₂`
yields `blockColsFin (P₂₂⁻¹ * P₂₁) 1 * f₂ x u = 0`. -/
theorem gain_mul_f2_eq_zero_of_blockColsFin_mul_eq_zero {q d r l : ℕ}
    {P₂₂ : Matrix (Fin d) (Fin d) ℝ} {P₂₁ : Matrix (Fin d) (Fin q) ℝ}
    {f₂ : EuclideanSpace ℝ (Fin (q + d)) → EuclideanSpace ℝ (Fin r) →
      Matrix (Fin (q + d)) (Fin l) ℝ}
    (hP₂₂ : IsUnit P₂₂) (hf₂ : ∀ x u, blockColsFin P₂₁ P₂₂ * f₂ x u = 0)
    (x : EuclideanSpace ℝ (Fin (q + d))) (u : EuclideanSpace ℝ (Fin r)) :
    blockColsFin (P₂₂⁻¹ * P₂₁) (1 : Matrix (Fin d) (Fin d) ℝ) * f₂ x u = 0 := by
  have hinv : P₂₂⁻¹ * P₂₂ = 1 :=
    Matrix.nonsing_inv_mul P₂₂ (P₂₂.isUnit_iff_isUnit_det.mp hP₂₂)
  calc blockColsFin (P₂₂⁻¹ * P₂₁) (1 : Matrix (Fin d) (Fin d) ℝ) * f₂ x u
      = blockColsFin (P₂₂⁻¹ * P₂₁) (P₂₂⁻¹ * P₂₂) * f₂ x u := by rw [hinv]
    _ = (P₂₂⁻¹ * blockColsFin P₂₁ P₂₂) * f₂ x u := by rw [mul_blockColsFin]
    _ = P₂₂⁻¹ * (blockColsFin P₂₁ P₂₂ * f₂ x u) := Matrix.mul_assoc _ _ _
    _ = 0 := by rw [hf₂ x u, Matrix.mul_zero]

/-- Under `IsLureReducedObserverAssump4Prime`, the normalized transformation row
`blockColsFin (P₂₂⁻¹ * P₂₁) 1` annihilates `f₂ x u` for all `(x, u)`. -/
theorem IsLureReducedObserverAssump4Prime.gain_mul_f2_eq_zero {q d m r l : ℕ}
    {A₁₂ : Matrix (Fin q) (Fin d) ℝ} {A₂₂ : Matrix (Fin d) (Fin d) ℝ}
    {B₁ : Matrix (Fin q) (Fin m) ℝ} {B₂ : Matrix (Fin d) (Fin m) ℝ}
    {C₂ : Matrix (Fin m) (Fin d) ℝ}
    {f₂ : EuclideanSpace ℝ (Fin (q + d)) → EuclideanSpace ℝ (Fin r) →
      Matrix (Fin (q + d)) (Fin l) ℝ}
    {L₁ ε : ℝ} {Q P₂₂ : Matrix (Fin d) (Fin d) ℝ} {P₂₁ : Matrix (Fin d) (Fin q) ℝ}
    (hAssump : IsLureReducedObserverAssump4Prime A₁₂ A₂₂ B₁ B₂ C₂ f₂ L₁ ε Q P₂₂ P₂₁)
    (x : EuclideanSpace ℝ (Fin (q + d))) (u : EuclideanSpace ℝ (Fin r)) :
    blockColsFin (P₂₂⁻¹ * P₂₁) (1 : Matrix (Fin d) (Fin d) ℝ) * f₂ x u = 0 :=
  gain_mul_f2_eq_zero_of_blockColsFin_mul_eq_zero hAssump.2.2.1 hAssump.2.2.2.2.2 x u

/-- If `P = block2x2Fin P₁₁ P₁₂ P₂₁ P₂₂` is symmetric and satisfies the full-order
uncertainty matching identity `(f₂ x u)ᵀ * P = h x u * blockColsFin F_q 0`, then its bottom
row block annihilates `f₂`: `blockColsFin P₂₁ P₂₂ * f₂ x u = 0`. -/
theorem blockColsFin_mul_f2_eq_zero_of_transpose_mul_block2x2Fin {q d r l : ℕ}
    {P₁₁ : Matrix (Fin q) (Fin q) ℝ} {P₁₂ : Matrix (Fin q) (Fin d) ℝ}
    {P₂₁ : Matrix (Fin d) (Fin q) ℝ} {P₂₂ : Matrix (Fin d) (Fin d) ℝ}
    {F_q : Matrix (Fin q) (Fin q) ℝ}
    {f₂ : EuclideanSpace ℝ (Fin (q + d)) → EuclideanSpace ℝ (Fin r) →
      Matrix (Fin (q + d)) (Fin l) ℝ}
    {h : EuclideanSpace ℝ (Fin (q + d)) → EuclideanSpace ℝ (Fin r) → Matrix (Fin l) (Fin q) ℝ}
    (hP : (block2x2Fin P₁₁ P₁₂ P₂₁ P₂₂).IsSymm)
    (hf₂ : ∀ x u, (f₂ x u)ᵀ * block2x2Fin P₁₁ P₁₂ P₂₁ P₂₂ =
      h x u * blockColsFin F_q 0) :
    ∀ x u, blockColsFin P₂₁ P₂₂ * f₂ x u = 0 := by
  intro x u
  have hPf₂ : block2x2Fin P₁₁ P₁₂ P₂₁ P₂₂ * f₂ x u =
      (blockColsFin F_q 0)ᵀ * (h x u)ᵀ := by
    have ht := congrArg Matrix.transpose (hf₂ x u)
    rwa [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hP.eq] at ht
  rw [block2x2Fin_eq_blockRowsFin_blockColsFin, blockRowsFin_mul,
    transpose_blockColsFin, Matrix.transpose_zero, blockRowsFin_mul,
    Matrix.zero_mul, blockRowsFin_eq_iff] at hPf₂
  exact hPf₂.2

/-- Full-order `IsLureObserverLMIAssump4With` with block `P = block2x2Fin P₁₁ P₁₂ P₂₁
P₂₂` and `F = blockColsFin F_q 0` implies `blockColsFin P₂₁ P₂₂ * f₂ x u = 0`. -/
theorem IsLureObserverLMIAssump4With.blockColsFin_mul_f2_eq_zero {q d m r l : ℕ}
    {A : Matrix (Fin (q + d)) (Fin (q + d)) ℝ} {B : Matrix (Fin (q + d)) (Fin m) ℝ}
    {C : Matrix (Fin m) (Fin (q + d)) ℝ} {F_q : Matrix (Fin q) (Fin q) ℝ}
    {f₂ : EuclideanSpace ℝ (Fin (q + d)) → EuclideanSpace ℝ (Fin r) →
      Matrix (Fin (q + d)) (Fin l) ℝ}
    {γ ε : ℝ} {P₁₁ : Matrix (Fin q) (Fin q) ℝ} {P₁₂ : Matrix (Fin q) (Fin d) ℝ}
    {P₂₁ : Matrix (Fin d) (Fin q) ℝ} {P₂₂ : Matrix (Fin d) (Fin d) ℝ}
    {L : Matrix (Fin (q + d)) (Fin q) ℝ} {K : Matrix (Fin m) (Fin q) ℝ}
    {h : EuclideanSpace ℝ (Fin (q + d)) → EuclideanSpace ℝ (Fin r) → Matrix (Fin l) (Fin q) ℝ}
    (hAssump : IsLureObserverLMIAssump4With A B C (blockColsFin F_q 0) f₂ γ ε
      (block2x2Fin P₁₁ P₁₂ P₂₁ P₂₂) L K h) :
    ∀ x u, blockColsFin P₂₁ P₂₂ * f₂ x u = 0 := by
  rw [isLureObserverLMIAssump4With_iff] at hAssump
  exact blockColsFin_mul_f2_eq_zero_of_transpose_mul_block2x2Fin
    hAssump.2.1.isHermitian.isSymm hAssump.2.2.2.2

end ReducedObserverAssumption

/-! ### 2. Decomposed Plant, Coordinate Transformation, and Reduced-Order Observer -/

section ReducedOrderObserver

/-- Blockwise membership characterization for `lurePlantField` when the plant matrices are
given in `Fin (q + d)` block form. -/
theorem mem_lurePlantField_block_iff {q d m r l : ℕ}
    {A₁₁ : Matrix (Fin q) (Fin q) ℝ} {A₁₂ : Matrix (Fin q) (Fin d) ℝ}
    {A₂₁ : Matrix (Fin d) (Fin q) ℝ} {A₂₂ : Matrix (Fin d) (Fin d) ℝ}
    {B₁ : Matrix (Fin q) (Fin m) ℝ} {B₂ : Matrix (Fin d) (Fin m) ℝ}
    {C₁ : Matrix (Fin m) (Fin q) ℝ} {C₂ : Matrix (Fin m) (Fin d) ℝ}
    {𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))}
    {f₁ : EuclideanSpace ℝ (Fin (q + d)) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin (q + d))}
    {f₂ : EuclideanSpace ℝ (Fin (q + d)) → EuclideanSpace ℝ (Fin r) →
      Matrix (Fin (q + d)) (Fin l) ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin r)}
    {θ : ℝ → EuclideanSpace ℝ (Fin (q + d)) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin l)}
    {t : ℝ} {x₁ : EuclideanSpace ℝ (Fin q)} {x₂ : EuclideanSpace ℝ (Fin d)}
    {v : EuclideanSpace ℝ (Fin (q + d))} :
    v ∈ lurePlantField (block2x2Fin A₁₁ A₁₂ A₂₁ A₂₂) (blockRowsFin B₁ B₂)
        (blockColsFin C₁ C₂) 𝓕 f₁ f₂ u θ t (finAddVec x₁ x₂) ↔
      ∃ ω ∈ -𝓕 (euclideanCLM C₁ x₁ + euclideanCLM C₂ x₂),
        finAddFst v = euclideanCLM A₁₁ x₁ + euclideanCLM A₁₂ x₂ + euclideanCLM B₁ ω +
          finAddFst (f₁ (finAddVec x₁ x₂) (u t)) +
          finAddFst ((euclideanCLM (f₂ (finAddVec x₁ x₂) (u t)))
            (θ t (finAddVec x₁ x₂) (u t))) ∧
        finAddSnd v = euclideanCLM A₂₁ x₁ + euclideanCLM A₂₂ x₂ + euclideanCLM B₂ ω +
          finAddSnd (f₁ (finAddVec x₁ x₂) (u t)) +
          finAddSnd ((euclideanCLM (f₂ (finAddVec x₁ x₂) (u t)))
            (θ t (finAddVec x₁ x₂) (u t))) := by
  rw [mem_lurePlantField_iff]
  simp only [blockColsFin_euclideanCLM_finAddVec, block2x2Fin_euclideanCLM_finAddVec,
    blockRowsFin_euclideanCLM_apply]
  refine ⟨fun ⟨ω, hω, hv⟩ ↦ ⟨ω, hω, by simp [hv, add_assoc], by simp [hv, add_assoc]⟩,
    fun ⟨ω, hω, hv₁, hv₂⟩ ↦ ⟨ω, hω, ext_finAdd (by simpa [add_assoc] using hv₁)
      (by simpa [add_assoc] using hv₂)⟩⟩

/-- For `F = blockColsFin F_q 0`, the Lur'e output trajectory evaluates to
`(euclideanCLM F_q) (finAddFst (x t))`. -/
theorem lureOutput_blockColsFin_zero {q d : ℕ} (F_q : Matrix (Fin q) (Fin q) ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin (q + d))) (t : ℝ) :
    lureOutput (blockColsFin F_q 0) x t = euclideanCLM F_q (finAddFst (x t)) := by
  rw [lureOutput_apply, blockColsFin_euclideanCLM_apply, euclideanCLM_zero, zero_apply,
    add_zero]

/-- Set-valued vector field of the reduced-order Lur'e observer on `EuclideanSpace ℝ (Fin d)`
driven by the control input `u` and measured first state block `x₁`. -/
noncomputable def lureReducedObserverField {q d m r : ℕ}
    (A₁₁ : Matrix (Fin q) (Fin q) ℝ) (A₁₂ : Matrix (Fin q) (Fin d) ℝ)
    (A₂₁ : Matrix (Fin d) (Fin q) ℝ) (A₂₂ : Matrix (Fin d) (Fin d) ℝ)
    (B₁ : Matrix (Fin q) (Fin m) ℝ) (B₂ : Matrix (Fin d) (Fin m) ℝ)
    (C₁ : Matrix (Fin m) (Fin q) ℝ) (C₂ : Matrix (Fin m) (Fin d) ℝ)
    (𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m)))
    (f₁ : EuclideanSpace ℝ (Fin (q + d)) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin (q + d)))
    (K : Matrix (Fin d) (Fin q) ℝ) (u : ℝ → EuclideanSpace ℝ (Fin r))
    (x₁ : ℝ → EuclideanSpace ℝ (Fin q)) (t : ℝ) (zTilde : EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {v | ∃ ωTilde ∈ -𝓕 (euclideanCLM C₂ zTilde + euclideanCLM (C₁ - C₂ * K) (x₁ t)),
    v = euclideanCLM (A₂₂ + K * A₁₂) zTilde + euclideanCLM (B₂ + K * B₁) ωTilde +
      (euclideanCLM ((A₂₁ + K * A₁₁) - (A₂₂ + K * A₁₂) * K)) (x₁ t) +
      euclideanCLM (blockColsFin K 1)
        (f₁ (finAddVec (x₁ t) (zTilde - euclideanCLM K (x₁ t))) (u t))}

/-- Definitional unfolding of `lureReducedObserverField`. -/
theorem lureReducedObserverField_def {q d m r : ℕ}
    (A₁₁ : Matrix (Fin q) (Fin q) ℝ) (A₁₂ : Matrix (Fin q) (Fin d) ℝ)
    (A₂₁ : Matrix (Fin d) (Fin q) ℝ) (A₂₂ : Matrix (Fin d) (Fin d) ℝ)
    (B₁ : Matrix (Fin q) (Fin m) ℝ) (B₂ : Matrix (Fin d) (Fin m) ℝ)
    (C₁ : Matrix (Fin m) (Fin q) ℝ) (C₂ : Matrix (Fin m) (Fin d) ℝ)
    (𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m)))
    (f₁ : EuclideanSpace ℝ (Fin (q + d)) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin (q + d)))
    (K : Matrix (Fin d) (Fin q) ℝ) (u : ℝ → EuclideanSpace ℝ (Fin r))
    (x₁ : ℝ → EuclideanSpace ℝ (Fin q)) (t : ℝ) (zTilde : EuclideanSpace ℝ (Fin d)) :
    lureReducedObserverField A₁₁ A₁₂ A₂₁ A₂₂ B₁ B₂ C₁ C₂ 𝓕 f₁ K u x₁ t zTilde =
      {v | ∃ ωTilde ∈ -𝓕 (euclideanCLM C₂ zTilde + euclideanCLM (C₁ - C₂ * K) (x₁ t)),
        v = euclideanCLM (A₂₂ + K * A₁₂) zTilde + euclideanCLM (B₂ + K * B₁) ωTilde +
          (euclideanCLM ((A₂₁ + K * A₁₁) - (A₂₂ + K * A₁₂) * K)) (x₁ t) +
          euclideanCLM (blockColsFin K 1)
            (f₁ (finAddVec (x₁ t) (zTilde - euclideanCLM K (x₁ t))) (u t))} := by rfl

/-- Membership characterization for `lureReducedObserverField`. -/
@[simp, grind =]
theorem mem_lureReducedObserverField_iff {q d m r : ℕ}
    {A₁₁ : Matrix (Fin q) (Fin q) ℝ} {A₁₂ : Matrix (Fin q) (Fin d) ℝ}
    {A₂₁ : Matrix (Fin d) (Fin q) ℝ} {A₂₂ : Matrix (Fin d) (Fin d) ℝ}
    {B₁ : Matrix (Fin q) (Fin m) ℝ} {B₂ : Matrix (Fin d) (Fin m) ℝ}
    {C₁ : Matrix (Fin m) (Fin q) ℝ} {C₂ : Matrix (Fin m) (Fin d) ℝ}
    {𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))}
    {f₁ : EuclideanSpace ℝ (Fin (q + d)) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin (q + d))}
    {K : Matrix (Fin d) (Fin q) ℝ} {u : ℝ → EuclideanSpace ℝ (Fin r)}
    {x₁ : ℝ → EuclideanSpace ℝ (Fin q)} {t : ℝ} {zTilde v : EuclideanSpace ℝ (Fin d)} :
    v ∈ lureReducedObserverField A₁₁ A₁₂ A₂₁ A₂₂ B₁ B₂ C₁ C₂ 𝓕 f₁ K u x₁ t zTilde ↔
      ∃ ωTilde ∈ -𝓕 (euclideanCLM C₂ zTilde + euclideanCLM (C₁ - C₂ * K) (x₁ t)),
        v = euclideanCLM (A₂₂ + K * A₁₂) zTilde + euclideanCLM (B₂ + K * B₁) ωTilde +
          (euclideanCLM ((A₂₁ + K * A₁₁) - (A₂₂ + K * A₁₂) * K)) (x₁ t) +
          euclideanCLM (blockColsFin K 1)
            (f₁ (finAddVec (x₁ t) (zTilde - euclideanCLM K (x₁ t))) (u t)) := Iff.rfl

/-- Global forward Bochner-integral solution predicate on `[t₀, ∞)` for the reduced-order Lur'e
observer differential inclusion. -/
def IsLureReducedObserverSolFrom {q d m r : ℕ}
    (A₁₁ : Matrix (Fin q) (Fin q) ℝ) (A₁₂ : Matrix (Fin q) (Fin d) ℝ)
    (A₂₁ : Matrix (Fin d) (Fin q) ℝ) (A₂₂ : Matrix (Fin d) (Fin d) ℝ)
    (B₁ : Matrix (Fin q) (Fin m) ℝ) (B₂ : Matrix (Fin d) (Fin m) ℝ)
    (C₁ : Matrix (Fin m) (Fin q) ℝ) (C₂ : Matrix (Fin m) (Fin d) ℝ)
    (𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m)))
    (f₁ : EuclideanSpace ℝ (Fin (q + d)) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin (q + d)))
    (K : Matrix (Fin d) (Fin q) ℝ) (u : ℝ → EuclideanSpace ℝ (Fin r))
    (x₁ : ℝ → EuclideanSpace ℝ (Fin q)) (t₀ : ℝ) (zTilde : ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsNonautDiffInclusionSolFrom
    (lureReducedObserverField A₁₁ A₁₂ A₂₁ A₂₂ B₁ B₂ C₁ C₂ 𝓕 f₁ K u x₁) t₀ zTilde

/-- Definitional unfolding of `IsLureReducedObserverSolFrom`. -/
theorem isLureReducedObserverSolFrom_def {q d m r : ℕ}
    (A₁₁ : Matrix (Fin q) (Fin q) ℝ) (A₁₂ : Matrix (Fin q) (Fin d) ℝ)
    (A₂₁ : Matrix (Fin d) (Fin q) ℝ) (A₂₂ : Matrix (Fin d) (Fin d) ℝ)
    (B₁ : Matrix (Fin q) (Fin m) ℝ) (B₂ : Matrix (Fin d) (Fin m) ℝ)
    (C₁ : Matrix (Fin m) (Fin q) ℝ) (C₂ : Matrix (Fin m) (Fin d) ℝ)
    (𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m)))
    (f₁ : EuclideanSpace ℝ (Fin (q + d)) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin (q + d)))
    (K : Matrix (Fin d) (Fin q) ℝ) (u : ℝ → EuclideanSpace ℝ (Fin r))
    (x₁ : ℝ → EuclideanSpace ℝ (Fin q)) (t₀ : ℝ) (zTilde : ℝ → EuclideanSpace ℝ (Fin d)) :
    IsLureReducedObserverSolFrom A₁₁ A₁₂ A₂₁ A₂₂ B₁ B₂ C₁ C₂ 𝓕 f₁ K u x₁ t₀ zTilde =
      IsNonautDiffInclusionSolFrom
        (lureReducedObserverField A₁₁ A₁₂ A₂₁ A₂₂ B₁ B₂ C₁ C₂ 𝓕 f₁ K u x₁) t₀ zTilde := by rfl

/-- Characterization of `IsLureReducedObserverSolFrom`. -/
@[simp, grind =]
theorem isLureReducedObserverSolFrom_iff {q d m r : ℕ}
    {A₁₁ : Matrix (Fin q) (Fin q) ℝ} {A₁₂ : Matrix (Fin q) (Fin d) ℝ}
    {A₂₁ : Matrix (Fin d) (Fin q) ℝ} {A₂₂ : Matrix (Fin d) (Fin d) ℝ}
    {B₁ : Matrix (Fin q) (Fin m) ℝ} {B₂ : Matrix (Fin d) (Fin m) ℝ}
    {C₁ : Matrix (Fin m) (Fin q) ℝ} {C₂ : Matrix (Fin m) (Fin d) ℝ}
    {𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))}
    {f₁ : EuclideanSpace ℝ (Fin (q + d)) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin (q + d))}
    {K : Matrix (Fin d) (Fin q) ℝ} {u : ℝ → EuclideanSpace ℝ (Fin r)}
    {x₁ : ℝ → EuclideanSpace ℝ (Fin q)} {t₀ : ℝ} {zTilde : ℝ → EuclideanSpace ℝ (Fin d)} :
    IsLureReducedObserverSolFrom A₁₁ A₁₂ A₂₁ A₂₂ B₁ B₂ C₁ C₂ 𝓕 f₁ K u x₁ t₀ zTilde ↔
      IsNonautDiffInclusionSolFrom
        (lureReducedObserverField A₁₁ A₁₂ A₂₁ A₂₂ B₁ B₂ C₁ C₂ 𝓕 f₁ K u x₁) t₀ zTilde := Iff.rfl

/-- Reconstructed estimate `x̃₂(t) = z̃(t) - K x₁(t)` of the unmeasured second state block. -/
noncomputable def lureReducedStateEst {q d : ℕ} (K : Matrix (Fin d) (Fin q) ℝ)
    (x₁ : ℝ → EuclideanSpace ℝ (Fin q)) (zTilde : ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  zTilde t - euclideanCLM K (x₁ t)

/-- Definitional unfolding of `lureReducedStateEst`. -/
theorem lureReducedStateEst_def {q d : ℕ} (K : Matrix (Fin d) (Fin q) ℝ)
    (x₁ : ℝ → EuclideanSpace ℝ (Fin q)) (zTilde : ℝ → EuclideanSpace ℝ (Fin d)) :
    lureReducedStateEst K x₁ zTilde = fun t ↦ zTilde t - euclideanCLM K (x₁ t) := by rfl

/-- Pointwise evaluation of `lureReducedStateEst`. -/
@[simp, grind =]
theorem lureReducedStateEst_apply {q d : ℕ} (K : Matrix (Fin d) (Fin q) ℝ)
    (x₁ : ℝ → EuclideanSpace ℝ (Fin q)) (zTilde : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    lureReducedStateEst K x₁ zTilde t = zTilde t - euclideanCLM K (x₁ t) := by rfl

private lemma isLureReducedObserverSolFrom_of_gain_mul_f2_eq_zero {q d m r l : ℕ}
    {A₁₁ : Matrix (Fin q) (Fin q) ℝ} {A₁₂ : Matrix (Fin q) (Fin d) ℝ}
    {A₂₁ : Matrix (Fin d) (Fin q) ℝ} {A₂₂ : Matrix (Fin d) (Fin d) ℝ}
    {B₁ : Matrix (Fin q) (Fin m) ℝ} {B₂ : Matrix (Fin d) (Fin m) ℝ}
    {C₁ : Matrix (Fin m) (Fin q) ℝ} {C₂ : Matrix (Fin m) (Fin d) ℝ}
    {𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))}
    {f₁ : EuclideanSpace ℝ (Fin (q + d)) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin (q + d))}
    {f₂ : EuclideanSpace ℝ (Fin (q + d)) → EuclideanSpace ℝ (Fin r) →
      Matrix (Fin (q + d)) (Fin l) ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin r)}
    {θ : ℝ → EuclideanSpace ℝ (Fin (q + d)) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin l)}
    {K : Matrix (Fin d) (Fin q) ℝ} {t₀ : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin (q + d))}
    (hKf₂ : ∀ y v, blockColsFin K (1 : Matrix (Fin d) (Fin d) ℝ) * f₂ y v = 0)
    (hx : IsLurePlantSolFrom (block2x2Fin A₁₁ A₁₂ A₂₁ A₂₂) (blockRowsFin B₁ B₂)
      (blockColsFin C₁ C₂) 𝓕 f₁ f₂ u θ t₀ x) :
    IsLureReducedObserverSolFrom A₁₁ A₁₂ A₂₁ A₂₂ B₁ B₂ C₁ C₂ 𝓕 f₁ K u
      (fun s ↦ finAddFst (x s)) t₀
      (fun t ↦ finAddSnd (x t) + euclideanCLM K (finAddFst (x t))) := by
  let z : ℝ → EuclideanSpace ℝ (Fin d) :=
    fun t ↦ finAddSnd (x t) + euclideanCLM K (finAddFst (x t))
  let L : EuclideanSpace ℝ (Fin (q + d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    euclideanCLM (blockColsFin K 1)
  have hz_eq_L : ∀ t, z t = L (x t) := fun t ↦ by
    simp only [z, L, blockColsFin_euclideanCLM_apply, euclideanCLM_one,
      ContinuousLinearMap.id_apply, add_comm]
  have hx_decomp : ∀ t,
      x t = finAddVec (finAddFst (x t)) (z t - euclideanCLM K (finAddFst (x t))) :=
    fun t ↦ by rw [add_sub_cancel_right, finAddVec_fst_snd]
  obtain ⟨hx_cont, hx_sol⟩ := isNonautDiffInclusionSolFrom_iff.mp (isLurePlantSolFrom_iff.mp hx)
  rw [isLureReducedObserverSolFrom_iff, isNonautDiffInclusionSolFrom_iff]
  refine ⟨(L.continuous.comp_continuousOn hx_cont).congr fun t _ ↦ hz_eq_L t, fun T hT ↦ ?_⟩
  obtain ⟨v, hv_int, hv_rep, hv_ae⟩ := isNonautDiffInclusionSolOn_iff.mp (hx_sol T hT)
  rw [isNonautDiffInclusionSolOn_iff]
  refine ⟨fun s ↦ L (v s), ⟨L.integrable_comp hv_int.1, L.integrable_comp hv_int.2⟩,
    fun t ht ↦ ?_, ?_⟩
  · have hv_t : IntervalIntegrable v volume t₀ t := hv_int.mono_set (by
      rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le hT.le]; exact Set.Icc_subset_Icc_right ht.2)
    change z t = z t₀ + ∫ s in t₀..t, L (v s)
    rw [hz_eq_L t, hz_eq_L t₀, hv_rep t ht, map_add, ← L.intervalIntegral_comp_comm hv_t]
  · filter_upwards [hv_ae] with s hs
    obtain ⟨ω, hω, hv_eq⟩ := mem_lurePlantField_iff.mp hs
    rw [mem_lureReducedObserverField_iff]
    have hC_eq : (euclideanCLM (blockColsFin C₁ C₂)) (x s) =
        euclideanCLM C₂ (z s) + euclideanCLM (C₁ - C₂ * K) (finAddFst (x s)) := by
      conv_lhs => rw [hx_decomp s]
      rw [blockColsFin_euclideanCLM_finAddVec, map_sub, euclideanCLM_sub, sub_apply,
        euclideanCLM_mul_apply]
      abel
    rw [hC_eq] at hω
    refine ⟨ω, hω, ?_⟩
    have hLA : L (euclideanCLM (block2x2Fin A₁₁ A₁₂ A₂₁ A₂₂) (x s)) =
        euclideanCLM (A₂₂ + K * A₁₂) (z s) +
          (euclideanCLM ((A₂₁ + K * A₁₁) - (A₂₂ + K * A₁₂) * K)) (finAddFst (x s)) := by
      dsimp only [L]
      rw [← euclideanCLM_mul_apply, blockColsFin_mul_block2x2Fin, Matrix.one_mul,
        Matrix.one_mul]
      conv_lhs => rw [hx_decomp s]
      rw [blockColsFin_euclideanCLM_finAddVec, add_comm (K * A₁₁) A₂₁, add_comm (K * A₁₂) A₂₂,
        map_sub, euclideanCLM_sub, sub_apply, euclideanCLM_mul_apply]
      abel
    have hLB : L (euclideanCLM (blockRowsFin B₁ B₂) ω) =
        euclideanCLM (B₂ + K * B₁) ω := by
      dsimp only [L]
      rw [← euclideanCLM_mul_apply, blockColsFin_mul_blockRowsFin, Matrix.one_mul,
        add_comm]
    have hLf₁ : L (f₁ (x s) (u s)) =
        euclideanCLM (blockColsFin K 1)
          (f₁ (finAddVec (finAddFst (x s)) (z s - euclideanCLM K (finAddFst (x s)))) (u s)) := by
      dsimp only [L]
      rw [← hx_decomp s]
    have hLf₂ : L ((euclideanCLM (f₂ (x s) (u s))) (θ s (x s) (u s))) = 0 := by
      dsimp only [L]
      rw [← euclideanCLM_mul_apply, hKf₂, euclideanCLM_zero, zero_apply]
    rw [hv_eq, map_add, map_add, map_add, hLA, hLB, hLf₁, hLf₂, add_zero]
    abel

/-- **Coordinate transformation to reduced $z$-dynamics.** If `P₂₂` is invertible,
`blockColsFin P₂₁ P₂₂ * f₂ x u = 0` for all `(x, u)` (annihilating the unknown uncertainty
`θ`), and `x` solves the block-partitioned Lur'e plant from `t₀`, then
`z(t) := finAddSnd (x t) + K (finAddFst (x t))` with `K := P₂₂⁻¹ * P₂₁` solves
`IsLureReducedObserverSolFrom` from `t₀` driven by `x₁(t) := finAddFst (x t)` and satisfies
`finAddSnd (x t) = z(t) - K (finAddFst (x t))` for all `t`. -/
theorem isLureReducedObserverSolFrom_transformed {q d m r l : ℕ}
    {A₁₁ : Matrix (Fin q) (Fin q) ℝ} {A₁₂ : Matrix (Fin q) (Fin d) ℝ}
    {A₂₁ : Matrix (Fin d) (Fin q) ℝ} {A₂₂ : Matrix (Fin d) (Fin d) ℝ}
    {B₁ : Matrix (Fin q) (Fin m) ℝ} {B₂ : Matrix (Fin d) (Fin m) ℝ}
    {C₁ : Matrix (Fin m) (Fin q) ℝ} {C₂ : Matrix (Fin m) (Fin d) ℝ}
    {𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))}
    {f₁ : EuclideanSpace ℝ (Fin (q + d)) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin (q + d))}
    {f₂ : EuclideanSpace ℝ (Fin (q + d)) → EuclideanSpace ℝ (Fin r) →
      Matrix (Fin (q + d)) (Fin l) ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin r)}
    {θ : ℝ → EuclideanSpace ℝ (Fin (q + d)) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin l)}
    {P₂₂ : Matrix (Fin d) (Fin d) ℝ} {P₂₁ : Matrix (Fin d) (Fin q) ℝ}
    {t₀ : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin (q + d))}
    (hP₂₂ : IsUnit P₂₂)
    (hf₂ : ∀ y v, blockColsFin P₂₁ P₂₂ * f₂ y v = 0)
    (hx : IsLurePlantSolFrom (block2x2Fin A₁₁ A₁₂ A₂₁ A₂₂) (blockRowsFin B₁ B₂)
      (blockColsFin C₁ C₂) 𝓕 f₁ f₂ u θ t₀ x) :
    let K := P₂₂⁻¹ * P₂₁
    let z : ℝ → EuclideanSpace ℝ (Fin d) :=
      fun t ↦ finAddSnd (x t) + euclideanCLM K (finAddFst (x t))
    IsLureReducedObserverSolFrom A₁₁ A₁₂ A₂₁ A₂₂ B₁ B₂ C₁ C₂ 𝓕 f₁ K u
      (fun s ↦ finAddFst (x s)) t₀ z ∧
      ∀ t, finAddSnd (x t) = z t - euclideanCLM K (finAddFst (x t)) :=
  ⟨isLureReducedObserverSolFrom_of_gain_mul_f2_eq_zero
      (gain_mul_f2_eq_zero_of_blockColsFin_mul_eq_zero hP₂₂ hf₂) hx,
    fun t ↦ (add_sub_cancel_right (finAddSnd (x t)) _).symm⟩

private lemma continuous_eval_on_compact {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {t₀ T : ℝ} (hg : ContinuousOn g (Set.Ici t₀)) :
    ∃ M ≥ 0, ∀ t ∈ Set.Icc t₀ T, ‖g t‖ ≤ M := by
  by_cases hT : t₀ ≤ T
  · obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn
      (hg.mono Set.Icc_subset_Ici_self).norm).bddAbove
    refine ⟨max 0 M, le_max_left 0 M, fun t ht ↦ ?_⟩
    exact (hM ⟨t, ht, rfl⟩).trans (le_max_right 0 M)
  · exact ⟨0, le_rfl, fun t ht ↦ False.elim (hT (ht.1.trans ht.2))⟩

private lemma continuous_finAddVec (q d : ℕ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin d) ↦
      finAddVec p.1 p.2) := by
  let L : (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin d)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (q + d)) :=
    { toFun := fun p ↦ finAddVec p.1 p.2
      map_add' := fun p₁ p₂ ↦ (finAddVec_add p₁.1 p₂.1 p₁.2 p₂.2).symm
      map_smul' := fun c p ↦ (finAddVec_smul c p.1 p.2).symm }
  exact L.continuous_of_finiteDimensional

/-- Global forward existence of solutions on `[t₀, ∞)` for the reduced-order Lur'e observer
under Marchaud monotone feedback `𝓕` of affine linear growth, continuous Lipschitz nonlinearity
`f₁`, and continuous `u` and `x₁`. -/
theorem exists_isLureReducedObserverSolFrom {q d m r l : ℕ}
    {A₁₁ : Matrix (Fin q) (Fin q) ℝ} {A₁₂ : Matrix (Fin q) (Fin d) ℝ}
    {A₂₁ : Matrix (Fin d) (Fin q) ℝ} {A₂₂ : Matrix (Fin d) (Fin d) ℝ}
    {B₁ : Matrix (Fin q) (Fin m) ℝ} {B₂ : Matrix (Fin d) (Fin m) ℝ}
    {C₁ : Matrix (Fin m) (Fin q) ℝ} {C₂ : Matrix (Fin m) (Fin d) ℝ}
    {𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))}
    {f₁ : EuclideanSpace ℝ (Fin (q + d)) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin (q + d))}
    {f₂ : EuclideanSpace ℝ (Fin (q + d)) → EuclideanSpace ℝ (Fin r) →
      Matrix (Fin (q + d)) (Fin l) ℝ}
    {K : Matrix (Fin d) (Fin q) ℝ} {u : ℝ → EuclideanSpace ℝ (Fin r)}
    {x₁ : ℝ → EuclideanSpace ℝ (Fin q)} {L₁ L₂ t₀ : ℝ}
    (hA1 : IsLureFeedbackAssump1 𝓕)
    (hF_growth : ∃ aF ≥ 0, ∃ bF ≥ 0, ∀ z, ∀ w ∈ 𝓕 z, ‖w‖ ≤ aF + bF * ‖z‖)
    (hf₁_cont : Continuous (Function.uncurry f₁))
    (hA2 : IsLureLipschitzAssump2 f₁ f₂ L₁ L₂)
    (hu_cont : ContinuousOn u (Set.Ici t₀))
    (hx₁_cont : ContinuousOn x₁ (Set.Ici t₀))
    (zTilde₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ zTilde : ℝ → EuclideanSpace ℝ (Fin d), zTilde t₀ = zTilde₀ ∧
      IsLureReducedObserverSolFrom A₁₁ A₁₂ A₂₁ A₂₂ B₁ B₂ C₁ C₂ 𝓕 f₁ K u x₁ t₀ zTilde := by
  have hM : IsMarchaudMap 𝓕 := hA1.isMarchaudMap
  obtain ⟨aF, haF, bF, hbF, hFb⟩ := hF_growth
  obtain ⟨hL₁_pos, _, hf₁_lip, _⟩ := isLureLipschitzAssump2_iff.mp hA2
  refine ODE.exists_isNonautDiffInclusionSolFrom_of_linear_growth
    (F := lureReducedObserverField A₁₁ A₁₂ A₂₁ A₂₂ B₁ B₂ C₁ C₂ 𝓕 f₁ K u x₁)
    (t₀ := t₀) ?_ ?_ ?_ ?_ zTilde₀
  · intro t _ zTilde
    obtain ⟨w, hw⟩ := hM.nonempty (euclideanCLM C₂ zTilde + euclideanCLM (C₁ - C₂ * K) (x₁ t))
    exact ⟨euclideanCLM (A₂₂ + K * A₁₂) zTilde + euclideanCLM (B₂ + K * B₁) (-w) +
      (euclideanCLM ((A₂₁ + K * A₁₁) - (A₂₂ + K * A₁₂) * K)) (x₁ t) +
      euclideanCLM (blockColsFin K 1)
        (f₁ (finAddVec (x₁ t) (zTilde - euclideanCLM K (x₁ t))) (u t)),
      -w, Set.mem_neg.mpr (by simpa using hw), rfl⟩
  · intro t _ zTilde v₁ ⟨ω₁, hω₁, hv₁⟩ v₂ ⟨ω₂, hω₂, hv₂⟩ a b ha hb hab
    have hconv :
        Convex ℝ (-𝓕 (euclideanCLM C₂ zTilde + euclideanCLM (C₁ - C₂ * K) (x₁ t))) :=
      (hM.convex _).neg
    refine ⟨a • ω₁ + b • ω₂, hconv hω₁ hω₂ ha hb hab, ?_⟩
    rw [hv₁, hv₂]
    set c₁ := (euclideanCLM ((A₂₁ + K * A₁₁) - (A₂₂ + K * A₁₂) * K)) (x₁ t)
    set c₂ := euclideanCLM (blockColsFin K 1)
      (f₁ (finAddVec (x₁ t) (zTilde - euclideanCLM K (x₁ t))) (u t))
    have hc₁ : a • c₁ + b • c₁ = c₁ := by rw [← add_smul, hab, one_smul]
    have hc₂ : a • c₂ + b • c₂ = c₂ := by rw [← add_smul, hab, one_smul]
    calc a • (euclideanCLM (A₂₂ + K * A₁₂) zTilde + euclideanCLM (B₂ + K * B₁) ω₁ + c₁ + c₂) +
          b • (euclideanCLM (A₂₂ + K * A₁₂) zTilde + euclideanCLM (B₂ + K * B₁) ω₂ + c₁ + c₂)
        = (a + b) • euclideanCLM (A₂₂ + K * A₁₂) zTilde +
            (a • euclideanCLM (B₂ + K * B₁) ω₁ + b • euclideanCLM (B₂ + K * B₁) ω₂) +
            (a • c₁ + b • c₁) + (a • c₂ + b • c₂) := by
          simp only [smul_add, add_smul]; abel
      _ = euclideanCLM (A₂₂ + K * A₁₂) zTilde + euclideanCLM (B₂ + K * B₁) (a • ω₁ + b • ω₂) +
            c₁ + c₂ := by
          rw [hab, one_smul, ← map_smul, ← map_smul, ← map_add, hc₁, hc₂]
  · intro T _
    let uc : ℝ → EuclideanSpace ℝ (Fin r) := fun t ↦ u (max t₀ t)
    let x₁c : ℝ → EuclideanSpace ℝ (Fin q) := fun t ↦ x₁ (max t₀ t)
    have huc : Continuous uc :=
      hu_cont.comp_continuous (continuous_const.max continuous_id) fun _ ↦ le_max_left _ _
    have hx₁c : Continuous x₁c :=
      hx₁_cont.comp_continuous (continuous_const.max continuous_id) fun _ ↦ le_max_left _ _
    have hht : Continuous (fun p : (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
        p.1.1) := continuous_fst.comp continuous_fst
    have hhz : Continuous (fun p : (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
        p.1.2) := continuous_snd.comp continuous_fst
    have hx₁t := hx₁c.comp hht
    have hf₁_p : Continuous (fun p : (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
        f₁ (finAddVec (x₁c p.1.1) (p.1.2 - euclideanCLM K (x₁c p.1.1))) (uc p.1.1)) :=
      hf₁_cont.comp (((continuous_finAddVec q d).comp
        (hx₁t.prodMk (hhz.sub ((euclideanCLM K).continuous.comp hx₁t)))).prodMk (huc.comp hht))
    let Bop : EuclideanSpace ℝ (Fin m) →L[ℝ]
        EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin d) :=
      (0 : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)).prod
        (-euclideanCLM (B₂ + K * B₁))
    let Cop : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin d) →L[ℝ]
        EuclideanSpace ℝ (Fin m) :=
      ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin d))
    have hcl := (isMarchaudMap_image_comp_clm hM Bop Cop).hasClosedGraph
    let Ψ : (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) →
        (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin d)) ×
          (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin d)) :=
      fun p ↦ ((euclideanCLM C₂ p.1.2 + euclideanCLM (C₁ - C₂ * K) (x₁c p.1.1), 0),
        (0, p.2 - euclideanCLM (A₂₂ + K * A₁₂) p.1.2 -
          (euclideanCLM ((A₂₁ + K * A₁₁) - (A₂₂ + K * A₁₂) * K)) (x₁c p.1.1) -
          euclideanCLM (blockColsFin K 1)
            (f₁ (finAddVec (x₁c p.1.1) (p.1.2 - euclideanCLM K (x₁c p.1.1))) (uc p.1.1))))
    have hΨ : Continuous Ψ :=
      ((((euclideanCLM C₂).continuous.comp hhz).add
          ((euclideanCLM (C₁ - C₂ * K)).continuous.comp hx₁t)).prodMk continuous_const).prodMk
        (continuous_const.prodMk
          ((((continuous_snd.sub ((euclideanCLM (A₂₂ + K * A₁₂)).continuous.comp hhz)).sub
            ((euclideanCLM ((A₂₁ + K * A₁₁) - (A₂₂ + K * A₁₂) * K)).continuous.comp hx₁t)).sub
            ((euclideanCLM (blockColsFin K 1)).continuous.comp hf₁_p))))
    have heq : {p : (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) |
        p.1.1 ∈ Set.Icc t₀ T ∧
          p.2 ∈ lureReducedObserverField A₁₁ A₁₂ A₂₁ A₂₂ B₁ B₂ C₁ C₂ 𝓕 f₁ K u x₁
            p.1.1 p.1.2} =
        ((fun p : (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦ p.1.1) ⁻¹'
          Set.Icc t₀ T) ∩
          Ψ ⁻¹' {r : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin d)) ×
              (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin d)) |
            r.2 ∈ Bop '' 𝓕 (Cop r.1)} := by
      ext p
      simp only [Ψ, Bop, Cop, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_image,
        ContinuousLinearMap.prod_apply, zero_apply, neg_apply, ContinuousLinearMap.coe_fst',
        Prod.mk.injEq, true_and, mem_lureReducedObserverField_iff]
      refine and_congr_right fun hpt ↦ ?_
      have huc_eq : uc p.1.1 = u p.1.1 := by simp [uc, max_eq_right hpt.1]
      have hx₁c_eq : x₁c p.1.1 = x₁ p.1.1 := by simp [x₁c, max_eq_right hpt.1]
      rw [huc_eq, hx₁c_eq]
      refine ⟨fun ⟨ω, hω, hv⟩ ↦ ⟨-ω, Set.mem_neg.mp hω, ?_⟩,
        fun ⟨w, hw, hv⟩ ↦ ⟨-w, Set.mem_neg.mpr (by simpa using hw), ?_⟩⟩
      · rw [map_neg, neg_neg, hv]; abel
      · rw [map_neg]; exact eq_of_sub_eq_zero (by rw [hv]; abel)
    rw [heq]
    exact (isClosed_Icc.preimage hht).inter (hcl.preimage hΨ)
  · intro T _
    obtain ⟨Mx₁, hMx₁, hx₁b⟩ := continuous_eval_on_compact hx₁_cont (T := T)
    obtain ⟨M₁, hM₁, hf₁0⟩ := continuous_eval_on_compact
      (g := fun t ↦ f₁ 0 (u t)) (t₀ := t₀) (T := T)
      (hf₁_cont.comp_continuousOn (continuousOn_const.prodMk hu_cont))
    let opA := ‖euclideanCLM (A₂₂ + K * A₁₂)‖
    let opB := ‖euclideanCLM (B₂ + K * B₁)‖
    let opC₁ := ‖euclideanCLM (C₁ - C₂ * K)‖
    let opC₂ := ‖euclideanCLM C₂‖
    let opAx := ‖euclideanCLM ((A₂₁ + K * A₁₁) - (A₂₂ + K * A₁₂) * K)‖
    let opK1 := ‖euclideanCLM (blockColsFin K (1 : Matrix (Fin d) (Fin d) ℝ))‖
    let opK := ‖euclideanCLM K‖
    let α := opB * (aF + bF * (opC₁ * Mx₁)) + opAx * Mx₁ +
      opK1 * (M₁ + L₁ * (1 + opK) * Mx₁)
    let β := opA + opB * bF * opC₂ + opK1 * L₁
    refine ⟨α, by positivity, β, by positivity, fun t ht zTilde v ⟨ωTilde, hωT, hv⟩ ↦ ?_⟩
    subst hv
    have hωn : ‖ωTilde‖ ≤ aF + bF * (opC₂ * ‖zTilde‖ + opC₁ * Mx₁) := by
      have h1 := hFb _ (-ωTilde) (Set.mem_neg.mp hωT)
      rw [norm_neg] at h1
      have harg : ‖euclideanCLM C₂ zTilde + euclideanCLM (C₁ - C₂ * K) (x₁ t)‖ ≤
          opC₂ * ‖zTilde‖ + opC₁ * Mx₁ := by
        have ht1 := norm_add_le (euclideanCLM C₂ zTilde) (euclideanCLM (C₁ - C₂ * K) (x₁ t))
        have ht2 := (euclideanCLM C₂).le_opNorm zTilde
        have ht3 := ((euclideanCLM (C₁ - C₂ * K)).le_opNorm (x₁ t)).trans
          (mul_le_mul_of_nonneg_left (hx₁b t ht) (norm_nonneg _))
        dsimp only [opC₂, opC₁]; linarith
      exact h1.trans (add_le_add_right (mul_le_mul_of_nonneg_left harg hbF) aF)
    have hstate_n : ‖finAddVec (x₁ t) (zTilde - euclideanCLM K (x₁ t))‖ ≤
        ‖zTilde‖ + (1 + opK) * Mx₁ := by
      have hsplit : ‖finAddVec (x₁ t) (zTilde - euclideanCLM K (x₁ t))‖ ≤
          ‖x₁ t‖ + ‖zTilde - euclideanCLM K (x₁ t)‖ := by
        calc ‖finAddVec (x₁ t) (zTilde - euclideanCLM K (x₁ t))‖
            = ‖finAddVec (x₁ t) 0 + finAddVec 0 (zTilde - euclideanCLM K (x₁ t))‖ := by
              rw [finAddVec_add, add_zero, zero_add]
          _ ≤ ‖finAddVec (x₁ t) 0‖ + ‖finAddVec 0 (zTilde - euclideanCLM K (x₁ t))‖ :=
              norm_add_le _ _
          _ = ‖x₁ t‖ + ‖zTilde - euclideanCLM K (x₁ t)‖ := by
              rw [norm_finAddVec_zero_right, norm_finAddVec_zero_left]
      have hsub_n : ‖zTilde - euclideanCLM K (x₁ t)‖ ≤ ‖zTilde‖ + opK * Mx₁ := by
        have ht1 := norm_sub_le zTilde (euclideanCLM K (x₁ t))
        have ht2 := ((euclideanCLM K).le_opNorm (x₁ t)).trans
          (mul_le_mul_of_nonneg_left (hx₁b t ht) (norm_nonneg _))
        dsimp only [opK]; linarith
      have hx₁t := hx₁b t ht; linarith
    have hf₁n : ‖f₁ (finAddVec (x₁ t) (zTilde - euclideanCLM K (x₁ t))) (u t)‖ ≤
        M₁ + L₁ * (1 + opK) * Mx₁ + L₁ * ‖zTilde‖ := by
      set st := finAddVec (x₁ t) (zTilde - euclideanCLM K (x₁ t))
      have h1 := norm_add_le (f₁ st (u t) - f₁ 0 (u t)) (f₁ 0 (u t))
      have h2 := hf₁_lip st 0 (u t)
      rw [sub_add_cancel] at h1; rw [sub_zero] at h2
      have h3 := mul_le_mul_of_nonneg_left hstate_n hL₁_pos.le
      have h4 := hf₁0 t ht; linarith
    have htri1 := norm_add_le
      (euclideanCLM (A₂₂ + K * A₁₂) zTilde + euclideanCLM (B₂ + K * B₁) ωTilde +
        (euclideanCLM ((A₂₁ + K * A₁₁) - (A₂₂ + K * A₁₂) * K)) (x₁ t))
      (euclideanCLM (blockColsFin K 1)
        (f₁ (finAddVec (x₁ t) (zTilde - euclideanCLM K (x₁ t))) (u t)))
    have htri2 := norm_add_le
      (euclideanCLM (A₂₂ + K * A₁₂) zTilde + euclideanCLM (B₂ + K * B₁) ωTilde)
      ((euclideanCLM ((A₂₁ + K * A₁₁) - (A₂₂ + K * A₁₂) * K)) (x₁ t))
    have htri3 := norm_add_le
      (euclideanCLM (A₂₂ + K * A₁₂) zTilde) (euclideanCLM (B₂ + K * B₁) ωTilde)
    have hnA : ‖(euclideanCLM (A₂₂ + K * A₁₂)) zTilde‖ ≤ opA * ‖zTilde‖ :=
      (euclideanCLM (A₂₂ + K * A₁₂)).le_opNorm zTilde
    have hnB : ‖(euclideanCLM (B₂ + K * B₁)) ωTilde‖ ≤
        opB * (aF + bF * (opC₁ * Mx₁)) + (opB * bF * opC₂) * ‖zTilde‖ := by
      have h1 := ((euclideanCLM (B₂ + K * B₁)).le_opNorm ωTilde).trans
        (mul_le_mul_of_nonneg_left hωn (norm_nonneg _))
      have h2 : opB * (aF + bF * (opC₂ * ‖zTilde‖ + opC₁ * Mx₁)) =
          opB * (aF + bF * (opC₁ * Mx₁)) + (opB * bF * opC₂) * ‖zTilde‖ := by ring
      linarith
    have hnAx : ‖(euclideanCLM ((A₂₁ + K * A₁₁) - (A₂₂ + K * A₁₂) * K)) (x₁ t)‖ ≤ opAx * Mx₁ :=
      ((euclideanCLM ((A₂₁ + K * A₁₁) - (A₂₂ + K * A₁₂) * K)).le_opNorm (x₁ t)).trans
        (mul_le_mul_of_nonneg_left (hx₁b t ht) (norm_nonneg _))
    have hnK1 : ‖(euclideanCLM (blockColsFin K 1))
        (f₁ (finAddVec (x₁ t) (zTilde - euclideanCLM K (x₁ t))) (u t))‖ ≤
        opK1 * (M₁ + L₁ * (1 + opK) * Mx₁) + (opK1 * L₁) * ‖zTilde‖ := by
      have h1 := ((euclideanCLM (blockColsFin K 1)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hf₁n (norm_nonneg _))
      have h2 : opK1 * (M₁ + L₁ * (1 + opK) * Mx₁ + L₁ * ‖zTilde‖) =
          opK1 * (M₁ + L₁ * (1 + opK) * Mx₁) + (opK1 * L₁) * ‖zTilde‖ := by ring
      linarith
    have hβ_eq : β * ‖zTilde‖ =
        opA * ‖zTilde‖ + (opB * bF * opC₂) * ‖zTilde‖ + (opK1 * L₁) * ‖zTilde‖ := by
      dsimp only [β]; ring
    dsimp only [α]; linarith

end ReducedOrderObserver

/-! ### 3. Exponential Decay, Asymptotic Convergence, and Strictness Witness -/

section ReducedOrderConvergence

/-- **Pointwise quadratic Lyapunov dissipation for the reduced-order observer.** Along any two
velocities `v₁ ∈ lureReducedObserverField ... t z₁` and `v₂ ∈ lureReducedObserverField ... t z₂`
at a common time `t`, monotonicity of `𝓕`, state-Lipschitz continuity of `f₁`, and
`IsLureReducedObserverAssump4Prime` yield
`2 * ⟪Q (v₁ - v₂), z₁ - z₂⟫_ℝ ≤ -ε * ‖z₁ - z₂‖ ^ 2`. -/
theorem reducedObserver_lyapunov_dissipation {q d m r l : ℕ}
    {A₁₁ : Matrix (Fin q) (Fin q) ℝ} {A₁₂ : Matrix (Fin q) (Fin d) ℝ}
    {A₂₁ : Matrix (Fin d) (Fin q) ℝ} {A₂₂ : Matrix (Fin d) (Fin d) ℝ}
    {B₁ : Matrix (Fin q) (Fin m) ℝ} {B₂ : Matrix (Fin d) (Fin m) ℝ}
    {C₁ : Matrix (Fin m) (Fin q) ℝ} {C₂ : Matrix (Fin m) (Fin d) ℝ}
    {𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))}
    {f₁ : EuclideanSpace ℝ (Fin (q + d)) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin (q + d))}
    {f₂ : EuclideanSpace ℝ (Fin (q + d)) → EuclideanSpace ℝ (Fin r) →
      Matrix (Fin (q + d)) (Fin l) ℝ}
    {L₁ L₂ ε : ℝ} {Q P₂₂ : Matrix (Fin d) (Fin d) ℝ} {P₂₁ : Matrix (Fin d) (Fin q) ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin r)} {x₁ : ℝ → EuclideanSpace ℝ (Fin q)}
    {t : ℝ} {z₁ z₂ v₁ v₂ : EuclideanSpace ℝ (Fin d)}
    (h𝓕 : MonotoneOperator.IsSetMonotone 𝓕)
    (hLip : IsLureLipschitzAssump2 f₁ f₂ L₁ L₂)
    (hAssump : IsLureReducedObserverAssump4Prime A₁₂ A₂₂ B₁ B₂ C₂ f₂ L₁ ε Q P₂₂ P₂₁)
    (hv₁ : v₁ ∈ lureReducedObserverField A₁₁ A₁₂ A₂₁ A₂₂ B₁ B₂ C₁ C₂ 𝓕 f₁
      (P₂₂⁻¹ * P₂₁) u x₁ t z₁)
    (hv₂ : v₂ ∈ lureReducedObserverField A₁₁ A₁₂ A₂₁ A₂₂ B₁ B₂ C₁ C₂ 𝓕 f₁
      (P₂₂⁻¹ * P₂₁) u x₁ t z₂) :
    2 * inner ℝ (euclideanCLM Q (v₁ - v₂)) (z₁ - z₂) ≤ -ε * ‖z₁ - z₂‖ ^ 2 := by
  let K := P₂₂⁻¹ * P₂₁
  let ez := z₁ - z₂
  obtain ⟨hL₁_pos, _, hf₁_lip, _⟩ := isLureLipschitzAssump2_iff.mp hLip
  obtain ⟨_, hQ_pd, _, hLMI, hB₂Q, _⟩ := isLureReducedObserverAssump4Prime_iff.mp hAssump
  have hQs : Q.IsSymm := hQ_pd.isHermitian.isSymm
  obtain ⟨ω₁, hω₁, hv₁_eq⟩ := mem_lureReducedObserverField_iff.mp hv₁
  obtain ⟨ω₂, hω₂, hv₂_eq⟩ := mem_lureReducedObserverField_iff.mp hv₂
  let Δf₁ := f₁ (finAddVec (x₁ t) (z₁ - euclideanCLM K (x₁ t))) (u t) -
    f₁ (finAddVec (x₁ t) (z₂ - euclideanCLM K (x₁ t))) (u t)
  have hsub_v : v₁ - v₂ = euclideanCLM (A₂₂ + K * A₁₂) ez +
      euclideanCLM (B₂ + K * B₁) (ω₁ - ω₂) +
      (euclideanCLM (blockColsFin K (1 : Matrix (Fin d) (Fin d) ℝ))) Δf₁ := by
    rw [hv₁_eq, hv₂_eq]
    simp only [ez, K, Δf₁, map_sub]
    abel
  have hpass : inner ℝ (euclideanCLM Q (euclideanCLM (B₂ + K * B₁) (ω₁ - ω₂))) ez ≤ 0 := by
    have hmono := MonotoneOperator.isSetMonotone_iff.mp h𝓕
      (Set.mem_neg.mp hω₁) (Set.mem_neg.mp hω₂)
    have harg : (euclideanCLM C₂ z₁ + euclideanCLM (C₁ - C₂ * K) (x₁ t)) -
        (euclideanCLM C₂ z₂ + euclideanCLM (C₁ - C₂ * K) (x₁ t)) = euclideanCLM C₂ ez := by
      simp only [ez, map_sub]; abel
    have hneg : -ω₁ - -ω₂ = -(ω₁ - ω₂) := by abel
    rw [harg, hneg, inner_neg_right] at hmono
    have htr : inner ℝ (euclideanCLM Q (euclideanCLM (B₂ + K * B₁) (ω₁ - ω₂))) ez =
        inner ℝ (euclideanCLM C₂ ez) (ω₁ - ω₂) := by
      rw [← euclideanCLM_mul_apply, inner_euclideanCLM_left, Matrix.transpose_mul,
        hQs.eq, hB₂Q, real_inner_comm]
    linarith
  let M := (blockColsFin K (1 : Matrix (Fin d) (Fin d) ℝ))ᵀ * Q
  have hΔf₁_norm : ‖Δf₁‖ ≤ L₁ * ‖ez‖ := by
    calc ‖Δf₁‖
        ≤ L₁ * ‖finAddVec (x₁ t) (z₁ - euclideanCLM K (x₁ t)) -
            finAddVec (x₁ t) (z₂ - euclideanCLM K (x₁ t))‖ := hf₁_lip _ _ (u t)
      _ = L₁ * ‖(z₁ - euclideanCLM K (x₁ t)) - (z₂ - euclideanCLM K (x₁ t))‖ := by
          rw [norm_finAddVec_sub_same_fst]
      _ = L₁ * ‖ez‖ := by rw [sub_sub_sub_cancel_right]
  have hcs :
      inner ℝ (euclideanCLM Q
        ((euclideanCLM (blockColsFin K (1 : Matrix (Fin d) (Fin d) ℝ))) Δf₁)) ez ≤
        L₁ * ‖ez‖ * ‖(euclideanCLM M) ez‖ := by
    have htr :
        inner ℝ (euclideanCLM Q
          ((euclideanCLM (blockColsFin K (1 : Matrix (Fin d) (Fin d) ℝ))) Δf₁)) ez =
          inner ℝ Δf₁ (euclideanCLM M ez) := by
      rw [← euclideanCLM_mul_apply, inner_euclideanCLM_left, Matrix.transpose_mul,
        hQs.eq]
    rw [htr]
    exact (real_inner_le_norm Δf₁ (euclideanCLM M ez)).trans
      (mul_le_mul_of_nonneg_right hΔf₁_norm (norm_nonneg _))
  have hyoung : 2 * (L₁ * ‖ez‖ * ‖(euclideanCLM M) ez‖) ≤
      L₁ * ‖(euclideanCLM M) ez‖ ^ 2 + L₁ * ‖ez‖ ^ 2 := by
    nlinarith [sq_nonneg (‖(euclideanCLM M) ez‖ - ‖ez‖), hL₁_pos]
  have hgram : ‖(euclideanCLM M) ez‖ ^ 2 =
      inner ℝ ((euclideanCLM (Q * (K * Kᵀ + 1) * Q)) ez) ez := by
    rw [← real_inner_self_eq_norm_sq, inner_euclideanCLM_left]
    have hMTM : Mᵀ * M = Q * (K * Kᵀ + 1) * Q := by
      simp only [M, Matrix.transpose_mul, Matrix.transpose_transpose, hQs.eq]
      calc (Q * blockColsFin K (1 : Matrix (Fin d) (Fin d) ℝ)) *
              ((blockColsFin K (1 : Matrix (Fin d) (Fin d) ℝ))ᵀ * Q)
          = Q * (blockColsFin K (1 : Matrix (Fin d) (Fin d) ℝ) *
              (blockColsFin K (1 : Matrix (Fin d) (Fin d) ℝ))ᵀ) * Q := by
              simp only [Matrix.mul_assoc]
        _ = Q * (K * Kᵀ + 1) * Q := by rw [blockColsFin_one_mul_transpose]
    rw [← euclideanCLM_mul_apply, hMTM, real_inner_comm]
  have hlmi_quad := inner_euclideanCLM_nonpos_of_le_zero hLMI ez
  simp only [euclideanCLM_add, euclideanCLM_smul, euclideanCLM_one,
    add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq] at hlmi_quad
  have ht1 : inner ℝ ((euclideanCLM (Q * (A₂₂ + K * A₁₂))) ez) ez =
      inner ℝ (euclideanCLM Q (euclideanCLM (A₂₂ + K * A₁₂) ez)) ez := by
    rw [euclideanCLM_mul_apply]
  have ht2 : inner ℝ ((euclideanCLM ((A₂₂ + K * A₁₂)ᵀ * Q)) ez) ez =
      inner ℝ (euclideanCLM Q (euclideanCLM (A₂₂ + K * A₁₂) ez)) ez := by
    rw [inner_euclideanCLM_left, Matrix.transpose_mul, Matrix.transpose_transpose, hQs.eq,
      euclideanCLM_mul_apply, real_inner_comm]
  rw [ht1, ht2, ← hgram] at hlmi_quad
  rw [hsub_v, map_add, map_add, inner_add_left, inner_add_left]
  linarith

/-- **Quantitative exponential state-estimation bound for the reduced-order Lur'e observer.** For
positive unmeasured state dimension (`[NeZero d]`), if `𝓕` is monotone,
`IsLureLipschitzAssump2` and `IsLureReducedObserverAssump4Prime` hold, `x` solves the
block Lur'e plant from `t₀`, and `zTilde` solves the reduced-order observer from `t₀` driven by
`x₁(s) = finAddFst (x s)`, then the second-block estimation error decays exponentially on
`[t₀, ∞)`. -/
theorem reducedOrderObserver_exp_bound {q d m r l : ℕ} [NeZero d]
    {A₁₁ : Matrix (Fin q) (Fin q) ℝ} {A₁₂ : Matrix (Fin q) (Fin d) ℝ}
    {A₂₁ : Matrix (Fin d) (Fin q) ℝ} {A₂₂ : Matrix (Fin d) (Fin d) ℝ}
    {B₁ : Matrix (Fin q) (Fin m) ℝ} {B₂ : Matrix (Fin d) (Fin m) ℝ}
    {C₁ : Matrix (Fin m) (Fin q) ℝ} {C₂ : Matrix (Fin m) (Fin d) ℝ}
    {𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))}
    {f₁ : EuclideanSpace ℝ (Fin (q + d)) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin (q + d))}
    {f₂ : EuclideanSpace ℝ (Fin (q + d)) → EuclideanSpace ℝ (Fin r) →
      Matrix (Fin (q + d)) (Fin l) ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin r)}
    {θ : ℝ → EuclideanSpace ℝ (Fin (q + d)) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin l)}
    {L₁ L₂ ε : ℝ} {Q P₂₂ : Matrix (Fin d) (Fin d) ℝ} {P₂₁ : Matrix (Fin d) (Fin q) ℝ}
    {t₀ : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin (q + d))} {zTilde : ℝ → EuclideanSpace ℝ (Fin d)}
    (h𝓕 : MonotoneOperator.IsSetMonotone 𝓕)
    (hLip : IsLureLipschitzAssump2 f₁ f₂ L₁ L₂)
    (hAssump : IsLureReducedObserverAssump4Prime A₁₂ A₂₂ B₁ B₂ C₂ f₂ L₁ ε Q P₂₂ P₂₁)
    (hx : IsLurePlantSolFrom (block2x2Fin A₁₁ A₁₂ A₂₁ A₂₂) (blockRowsFin B₁ B₂)
      (blockColsFin C₁ C₂) 𝓕 f₁ f₂ u θ t₀ x)
    (hzTilde : IsLureReducedObserverSolFrom A₁₁ A₁₂ A₂₁ A₂₂ B₁ B₂ C₁ C₂ 𝓕 f₁ (P₂₂⁻¹ * P₂₁) u
      (fun s ↦ finAddFst (x s)) t₀ zTilde) :
    let hQ := hAssump.posDef_Q
    ∀ t ≥ t₀,
      ‖finAddSnd (x t) -
          lureReducedStateEst (P₂₂⁻¹ * P₂₁) (fun s ↦ finAddFst (x s)) zTilde t‖ ≤
        Real.exp (-(ε * (t - t₀)) / (2 * hQ.isHermitian.isSymm.maxEigenvalue)) *
          Real.sqrt
            (inner ℝ
              (euclideanCLM Q
                (zTilde t₀ -
                  (finAddSnd (x t₀) + euclideanCLM (P₂₂⁻¹ * P₂₁) (finAddFst (x t₀)))))
              (zTilde t₀ -
                (finAddSnd (x t₀) + euclideanCLM (P₂₂⁻¹ * P₂₁) (finAddFst (x t₀)))) /
              hQ.isHermitian.isSymm.minEigenvalue) := by
  intro hQ
  let K := P₂₂⁻¹ * P₂₁
  let x₁ : ℝ → EuclideanSpace ℝ (Fin q) := fun s ↦ finAddFst (x s)
  let z : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ finAddSnd (x s) + euclideanCLM K (x₁ s)
  obtain ⟨hz, hx₂_eq⟩ :=
    isLureReducedObserverSolFrom_transformed hAssump.isUnit_P22 hAssump.2.2.2.2.2 hx
  let e : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ zTilde s - z s
  let BQ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    (innerSL ℝ).comp (euclideanCLM Q)
  have hQs : Q.IsSymm := hQ.isHermitian.isSymm
  have hBQ_apply : ∀ u v : EuclideanSpace ℝ (Fin d), BQ u v = inner ℝ (euclideanCLM Q u) v :=
    fun _ _ ↦ rfl
  have hBQ_symm : ∀ u v : EuclideanSpace ℝ (Fin d), BQ u v = BQ v u := fun u v ↦ by
    rw [hBQ_apply, hBQ_apply, inner_euclideanCLM_left, hQs.eq, real_inner_comm]
  let W : ℝ → ℝ := fun s ↦ inner ℝ (euclideanCLM Q (e s)) (e s)
  have hW_ac : ∀ T > t₀, IsAbsolutelyContinuousOn W t₀ T := fun T hT ↦ by
    obtain ⟨v₁, hv₁_int, hv₁_rep, _⟩ :=
      isNonautDiffInclusionSolOn_iff.mp ((isLureReducedObserverSolFrom_iff.mp hzTilde).2 T hT)
    obtain ⟨v₂, hv₂_int, hv₂_rep, _⟩ :=
      isNonautDiffInclusionSolOn_iff.mp ((isLureReducedObserverSolFrom_iff.mp hz).2 T hT)
    have he_rep : ∀ s ∈ Set.Icc t₀ T, e s = e t₀ + ∫ τ in t₀..s, (v₁ τ - v₂ τ) := fun s hs ↦ by
      have hi₁ : IntervalIntegrable v₁ volume t₀ s := hv₁_int.mono_set (by
        rw [Set.uIcc_of_le hs.1, Set.uIcc_of_le hT.le]; exact Set.Icc_subset_Icc_right hs.2)
      have hi₂ : IntervalIntegrable v₂ volume t₀ s := hv₂_int.mono_set (by
        rw [Set.uIcc_of_le hs.1, Set.uIcc_of_le hT.le]; exact Set.Icc_subset_Icc_right hs.2)
      dsimp only [e, z, K, x₁]
      rw [hv₁_rep s hs, hv₂_rep s hs, intervalIntegral.integral_sub hi₁ hi₂]
      abel
    have hsym := (symm_bilinear_sub_eq_intervalIntegral ((2 : ℝ) • BQ)
      (fun u v ↦ by simp [hBQ_symm u v]) hT.le (hv₁_int.sub hv₂_int) he_rep).1
    have hW_eq : (fun s ↦ (1 / 2 : ℝ) * (((2 : ℝ) • BQ) (e s) (e s))) = W := by
      ext s
      simp only [smul_apply, smul_eq_mul, hBQ_apply, W]
      ring
    rwa [hW_eq] at hsym
  have hε_pos : 0 < ε := hAssump.1
  have hmax_pos : 0 < hQs.maxEigenvalue := hQ.maxEigenvalue_pos
  have hmin_pos : 0 < hQs.minEigenvalue := hQ.isSymm_minEigenvalue_pos
  have hW_deriv : ∀ T > t₀, ∀ᵐ s ∂(volume.restrict (Set.Icc t₀ T)),
      deriv W s ≤ -(ε / hQs.maxEigenvalue) * W s := fun T hT ↦ by
    have hae₁ := (isLureReducedObserverSolFrom_iff.mp hzTilde).ae_hasDerivAt_mem hT.le
    have hae₂ := (isLureReducedObserverSolFrom_iff.mp hz).ae_hasDerivAt_mem hT.le
    filter_upwards [hae₁, hae₂] with s ⟨hd₁, hm₁⟩ ⟨hd₂, hm₂⟩
    have hde : HasDerivAt e (deriv zTilde s - deriv z s) s := hd₁.sub hd₂
    have hdW : HasDerivAt W
        (2 * inner ℝ (euclideanCLM Q (deriv zTilde s - deriv z s)) (e s)) s := by
      have hraw : HasDerivAt (fun τ ↦ BQ (e τ) (e τ))
          (BQ (deriv zTilde s - deriv z s) (e s) + BQ (e s) (deriv zTilde s - deriv z s)) s :=
        (BQ.hasFDerivAt.comp_hasDerivAt s hde).clm_apply hde
      refine hraw.congr_deriv ?_
      rw [hBQ_symm (e s) (deriv zTilde s - deriv z s), hBQ_apply]
      ring
    rw [hdW.deriv]
    have hdiss := reducedObserver_lyapunov_dissipation h𝓕 hLip hAssump hm₁ hm₂
    have hray := inner_le_maxEigenvalue_mul_norm_sq hQs (e s)
    have hdiv : W s / hQs.maxEigenvalue ≤ ‖e s‖ ^ 2 := (div_le_iff₀ hmax_pos).mpr (by
      simpa only [W, mul_comm] using hray)
    have hmul : -ε * ‖e s‖ ^ 2 ≤ -(ε / hQs.maxEigenvalue) * W s := by
      have h := mul_le_mul_of_nonneg_left hdiv hε_pos.le
      have heq : ε * (W s / hQs.maxEigenvalue) = (ε / hQs.maxEigenvalue) * W s := by ring
      linarith
    exact hdiss.trans hmul
  have hW_decay := le_mul_exp_of_isAbsolutelyContinuousOn_ae_deriv_le hW_ac hW_deriv
  intro t ht
  have hW_t := hW_decay t ht
  have hlo_t := minEigenvalue_mul_norm_sq_le_inner hQs (e t)
  have hW0_nonneg : 0 ≤ W t₀ :=
    le_trans (mul_nonneg hmin_pos.le (sq_nonneg _)) (minEigenvalue_mul_norm_sq_le_inner hQs (e t₀))
  have hsq_le : ‖e t‖ ^ 2 ≤
      (Real.exp (-(ε * (t - t₀)) / (2 * hQs.maxEigenvalue)) *
        Real.sqrt (W t₀ / hQs.minEigenvalue)) ^ 2 := by
    have h1 : ‖e t‖ ^ 2 ≤ W t / hQs.minEigenvalue :=
      (le_div_iff₀ hmin_pos).mpr (by simpa only [W, mul_comm] using hlo_t)
    have h2 : W t / hQs.minEigenvalue ≤
        (W t₀ / hQs.minEigenvalue) * Real.exp (-(ε / hQs.maxEigenvalue) * (t - t₀)) := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hW_t hmin_pos.le
    have hexp_sq : Real.exp (-(ε / hQs.maxEigenvalue) * (t - t₀)) =
        Real.exp (-(ε * (t - t₀)) / (2 * hQs.maxEigenvalue)) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [mul_pow, Real.sq_sqrt (div_nonneg hW0_nonneg hmin_pos.le), ← hexp_sq, mul_comm]
    exact h1.trans h2
  have herr_norm :
      ‖finAddSnd (x t) - lureReducedStateEst K x₁ zTilde t‖ = ‖e t‖ := by
    rw [lureReducedStateEst_apply, hx₂_eq t]
    have hneg_eq : (z t - euclideanCLM K (x₁ t)) - (zTilde t - euclideanCLM K (x₁ t)) = -e t := by
      dsimp only [e, z, K, x₁]; abel
    rw [hneg_eq, norm_neg]
  rw [herr_norm]
  have hrhs_nonneg : 0 ≤ Real.exp (-(ε * (t - t₀)) / (2 * hQs.maxEigenvalue)) *
      Real.sqrt (W t₀ / hQs.minEigenvalue) :=
    mul_nonneg (Real.exp_nonneg _) (Real.sqrt_nonneg _)
  nlinarith [norm_nonneg (e t)]

/-- **Asymptotic convergence of the reduced-order Lur'e observer under monotone feedback.**
Assuming only set-valued monotonicity `MonotoneOperator.IsSetMonotone 𝓕` (without boundedness of
`𝓕`) and without `IsLureUncertaintyAssump3` (since `(P₂₁ P₂₂) f₂ = 0` annihilates `θ`), for
every solution `x` of the block-partitioned Lur'e plant from `t₀` with measurable output
`y = lureOutput (blockColsFin F_q 0) x` and every solution `zTilde` of the reduced-order observer
from `t₀` driven by `s ↦ F_q⁻¹ (y s)`, the estimation error `x₂(t) - x̃₂(t)` converges to `0` as
`t → ∞`. -/
theorem reducedOrderObserver_tendsto_zero_of_isSetMonotone {q d m r l : ℕ}
    {A₁₁ : Matrix (Fin q) (Fin q) ℝ} {A₁₂ : Matrix (Fin q) (Fin d) ℝ}
    {A₂₁ : Matrix (Fin d) (Fin q) ℝ} {A₂₂ : Matrix (Fin d) (Fin d) ℝ}
    {B₁ : Matrix (Fin q) (Fin m) ℝ} {B₂ : Matrix (Fin d) (Fin m) ℝ}
    {C₁ : Matrix (Fin m) (Fin q) ℝ} {C₂ : Matrix (Fin m) (Fin d) ℝ}
    {F_q : Matrix (Fin q) (Fin q) ℝ}
    {𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))}
    {f₁ : EuclideanSpace ℝ (Fin (q + d)) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin (q + d))}
    {f₂ : EuclideanSpace ℝ (Fin (q + d)) → EuclideanSpace ℝ (Fin r) →
      Matrix (Fin (q + d)) (Fin l) ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin r)}
    {θ : ℝ → EuclideanSpace ℝ (Fin (q + d)) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin l)}
    {L₁ L₂ ε : ℝ} {Q P₂₂ : Matrix (Fin d) (Fin d) ℝ} {P₂₁ : Matrix (Fin d) (Fin q) ℝ}
    {t₀ : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin (q + d))} {zTilde : ℝ → EuclideanSpace ℝ (Fin d)}
    (hF1 : MonotoneOperator.IsSetMonotone 𝓕)
    (hA2 : IsLureLipschitzAssump2 f₁ f₂ L₁ L₂)
    (hFq : IsUnit F_q)
    (hA4' : IsLureReducedObserverAssump4Prime A₁₂ A₂₂ B₁ B₂ C₂ f₂ L₁ ε Q P₂₂ P₂₁)
    (hx : IsLurePlantSolFrom (block2x2Fin A₁₁ A₁₂ A₂₁ A₂₂) (blockRowsFin B₁ B₂)
      (blockColsFin C₁ C₂) 𝓕 f₁ f₂ u θ t₀ x)
    (hzTilde : IsLureReducedObserverSolFrom A₁₁ A₁₂ A₂₁ A₂₂ B₁ B₂ C₁ C₂ 𝓕 f₁ (P₂₂⁻¹ * P₂₁) u
      (fun s ↦ (euclideanCLM F_q⁻¹) (lureOutput (blockColsFin F_q 0) x s)) t₀ zTilde) :
    Tendsto
      (fun t ↦ finAddSnd (x t) -
        lureReducedStateEst (P₂₂⁻¹ * P₂₁)
          (fun s ↦ (euclideanCLM F_q⁻¹) (lureOutput (blockColsFin F_q 0) x s)) zTilde t)
      atTop (𝓝 0) := by
  rcases eq_or_ne d 0 with rfl | hd
  · have hzero :
        (fun t ↦ finAddSnd (x t) -
          lureReducedStateEst (P₂₂⁻¹ * P₂₁)
            (fun s ↦ (euclideanCLM F_q⁻¹) (lureOutput (blockColsFin F_q 0) x s))
            zTilde t) = fun _ ↦ 0 :=
      funext fun _ ↦ Subsingleton.elim _ 0
    rw [hzero]
    exact tendsto_const_nhds
  · have : NeZero d := ⟨hd⟩
    have hx₁_eq :
        (fun s ↦ (euclideanCLM F_q⁻¹) (lureOutput (blockColsFin F_q 0) x s)) =
          fun s ↦ finAddFst (x s) :=
      funext fun s ↦ by rw [lureOutput_apply, inv_euclideanCLM_blockColsFin_zero hFq]
    rw [hx₁_eq] at hzTilde ⊢
    have hexp := reducedOrderObserver_exp_bound hF1 hA2 hA4' hx hzTilde
    let hQ := hA4'.posDef_Q
    let αmax := hQ.isHermitian.isSymm.maxEigenvalue
    let C₀ := Real.sqrt
      (inner ℝ
        (euclideanCLM Q
          (zTilde t₀ - (finAddSnd (x t₀) + euclideanCLM (P₂₂⁻¹ * P₂₁) (finAddFst (x t₀)))))
        (zTilde t₀ - (finAddSnd (x t₀) + euclideanCLM (P₂₂⁻¹ * P₂₁) (finAddFst (x t₀)))) /
        hQ.isHermitian.isSymm.minEigenvalue)
    have hr_pos : 0 < ε / (2 * αmax) :=
      div_pos hA4'.1 (mul_pos zero_lt_two hQ.maxEigenvalue_pos)
    have hlin_bot : Tendsto (fun t ↦ -(ε * (t - t₀)) / (2 * αmax)) atTop atBot := by
      have hshift : Tendsto (fun t : ℝ ↦ t + -t₀) atTop atTop :=
        tendsto_atTop_add_const_right atTop (-t₀) tendsto_id
      have hmul := Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hr_pos) hshift
      exact hmul.congr fun t ↦ by ring
    have hrhs_lim :
        Tendsto (fun t ↦ Real.exp (-(ε * (t - t₀)) / (2 * αmax)) * C₀) atTop (𝓝 0) := by
      simpa only [Function.comp_def, zero_mul] using
        (Real.tendsto_exp_atBot.comp hlin_bot).mul_const C₀
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hrhs_lim)
    filter_upwards [eventually_ge_atTop t₀] with t ht
    exact hexp t ht

/-- **Asymptotic convergence of the reduced-order Lur'e observer.** Under
`IsLureFeedbackAssump1`, `IsLureLipschitzAssump2`, `IsLureUncertaintyAssump3`,
invertible `F_q`, and `IsLureReducedObserverAssump4Prime`, for every solution `x` of the
block-partitioned Lur'e plant from `t₀` with measurable output
`y = lureOutput (blockColsFin F_q 0) x` and every solution `zTilde` of the
reduced-order observer from `t₀` driven by `s ↦ F_q⁻¹ (y s)`, the estimation error
`x₂(t) - x̃₂(t)` converges to `0` as `t → ∞`. -/
theorem reducedOrderObserver_tendsto_zero {q d m r l : ℕ}
    {A₁₁ : Matrix (Fin q) (Fin q) ℝ} {A₁₂ : Matrix (Fin q) (Fin d) ℝ}
    {A₂₁ : Matrix (Fin d) (Fin q) ℝ} {A₂₂ : Matrix (Fin d) (Fin d) ℝ}
    {B₁ : Matrix (Fin q) (Fin m) ℝ} {B₂ : Matrix (Fin d) (Fin m) ℝ}
    {C₁ : Matrix (Fin m) (Fin q) ℝ} {C₂ : Matrix (Fin m) (Fin d) ℝ}
    {F_q : Matrix (Fin q) (Fin q) ℝ}
    {𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))}
    {f₁ : EuclideanSpace ℝ (Fin (q + d)) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin (q + d))}
    {f₂ : EuclideanSpace ℝ (Fin (q + d)) → EuclideanSpace ℝ (Fin r) →
      Matrix (Fin (q + d)) (Fin l) ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin r)}
    {θ : ℝ → EuclideanSpace ℝ (Fin (q + d)) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin l)}
    {L₁ L₂ L₃ ε : ℝ} {Q P₂₂ : Matrix (Fin d) (Fin d) ℝ} {P₂₁ : Matrix (Fin d) (Fin q) ℝ}
    {t₀ : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin (q + d))} {zTilde : ℝ → EuclideanSpace ℝ (Fin d)}
    (hA1 : IsLureFeedbackAssump1 𝓕)
    (hA2 : IsLureLipschitzAssump2 f₁ f₂ L₁ L₂)
    (_hA3 : IsLureUncertaintyAssump3 θ L₃)
    (hFq : IsUnit F_q)
    (hA4' : IsLureReducedObserverAssump4Prime A₁₂ A₂₂ B₁ B₂ C₂ f₂ L₁ ε Q P₂₂ P₂₁)
    (hx : IsLurePlantSolFrom (block2x2Fin A₁₁ A₁₂ A₂₁ A₂₂) (blockRowsFin B₁ B₂)
      (blockColsFin C₁ C₂) 𝓕 f₁ f₂ u θ t₀ x)
    (hzTilde : IsLureReducedObserverSolFrom A₁₁ A₁₂ A₂₁ A₂₂ B₁ B₂ C₁ C₂ 𝓕 f₁ (P₂₂⁻¹ * P₂₁) u
      (fun s ↦ (euclideanCLM F_q⁻¹) (lureOutput (blockColsFin F_q 0) x s)) t₀ zTilde) :
    Tendsto
      (fun t ↦ finAddSnd (x t) -
        lureReducedStateEst (P₂₂⁻¹ * P₂₁)
          (fun s ↦ (euclideanCLM F_q⁻¹) (lureOutput (blockColsFin F_q 0) x s)) zTilde t)
      atTop (𝓝 0) :=
  reducedOrderObserver_tendsto_zero_of_isSetMonotone hA1.isSetMonotone hA2 hFq hA4' hx hzTilde

private lemma isSetMonotone_euclideanSetValuedSgn_local (m : ℕ) :
    MonotoneOperator.IsSetMonotone (euclideanSetValuedSgn (ι := Fin m)) := by
  rw [MonotoneOperator.isSetMonotone_iff]
  intro x y u v hu hv
  rw [PiLp.inner_apply]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  obtain ⟨hu_le, hu_mul⟩ := mem_setValuedSgn_iff.mp (mem_euclideanSetValuedSgn_iff.mp hu i)
  obtain ⟨hv_le, hv_mul⟩ := mem_setValuedSgn_iff.mp (mem_euclideanSetValuedSgn_iff.mp hv i)
  have hxv : x i * v i ≤ |x i| := by
    calc x i * v i ≤ |x i * v i| := le_abs_self _
      _ = |x i| * |v i| := abs_mul (x i) (v i)
      _ ≤ |x i| * 1 := mul_le_mul_of_nonneg_left hv_le (abs_nonneg _)
      _ = |x i| := mul_one _
  have hyu : y i * u i ≤ |y i| := by
    calc y i * u i ≤ |y i * u i| := le_abs_self _
      _ = |y i| * |u i| := abs_mul (y i) (u i)
      _ ≤ |y i| * 1 := mul_le_mul_of_nonneg_left hu_le (abs_nonneg _)
      _ = |y i| := mul_one _
  change 0 ≤ (u i - v i) * (x i - y i)
  nlinarith

/-- **Strictness and joint consistency witness on `q = 1, d = 1`.** There exists a genuinely
set-valued perturbed Lur'e plant with `q = 1`, `d = 1` satisfying `IsLureFeedbackAssump1`,
`IsLureLipschitzAssump2`, `IsLureUncertaintyAssump3`, `IsUnit F_q`, and
`IsLureReducedObserverAssump4Prime`, witnessed by an indefinite symmetric matrix
`P = block2x2Fin (-1) 0 0 1` (`¬ P.PosDef`, `IsUnit P₂₂`), full-order uncertainty matching
`(f₂ x u)ᵀ * P = h x u * blockColsFin F_q 0`, and `Q = (2 : ℝ) • 1 ≠ P₂₂`, together with
nontrivial plant and reduced-order observer trajectories (`x₂(0) ≠ x̃₂(0)`), for which no
full-order parameters `(ε', P', L', K', h')` can satisfy `IsLureObserverLMIAssump4`. -/
theorem exists_reducedObserverAssump4Prime_strict_witness :
    ∃ (A₁₁ A₁₂ A₂₁ A₂₂ B₁ B₂ C₁ C₂ F_q : Matrix (Fin 1) (Fin 1) ℝ)
      (𝓕 : EuclideanSpace ℝ (Fin 1) → Set (EuclideanSpace ℝ (Fin 1)))
      (f₁ : EuclideanSpace ℝ (Fin (1 + 1)) → EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin (1 + 1)))
      (f₂ : EuclideanSpace ℝ (Fin (1 + 1)) → EuclideanSpace ℝ (Fin 1) →
        Matrix (Fin (1 + 1)) (Fin 1) ℝ)
      (u : ℝ → EuclideanSpace ℝ (Fin 1))
      (θ : ℝ → EuclideanSpace ℝ (Fin (1 + 1)) → EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1))
      (P₁₁ P₁₂ P₂₁ P₂₂ Q : Matrix (Fin 1) (Fin 1) ℝ)
      (h : EuclideanSpace ℝ (Fin (1 + 1)) → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ)
      (x : ℝ → EuclideanSpace ℝ (Fin (1 + 1)))
      (zTilde : ℝ → EuclideanSpace ℝ (Fin 1)),
      let P := block2x2Fin P₁₁ P₁₂ P₂₁ P₂₂
      let A := block2x2Fin A₁₁ A₁₂ A₂₁ A₂₂
      let B := blockRowsFin B₁ B₂
      let C := blockColsFin C₁ C₂
      let F := blockColsFin F_q 0
      P₁₁ = -1 ∧ P₂₂ = 1 ∧ Q = (2 : ℝ) • 1 ∧ Q ≠ P₂₂ ∧
      P.IsSymm ∧ ¬ P.PosDef ∧ IsUnit P₂₂ ∧ IsUnit F_q ∧
      (∀ y v, (f₂ y v)ᵀ * P = h y v * F) ∧
      (∃ y₁ ∈ 𝓕 0, ∃ y₂ ∈ 𝓕 0, y₁ ≠ y₂) ∧
      IsLureFeedbackAssump1 𝓕 ∧
      IsLureLipschitzAssump2 f₁ f₂ 1 2 ∧
      IsLureUncertaintyAssump3 θ 2 ∧
      IsLureReducedObserverAssump4Prime A₁₂ A₂₂ B₁ B₂ C₂ f₂ 1 1 Q P₂₂ P₂₁ ∧
      (¬ ∃ ε' P' L' K' h', IsLureObserverLMIAssump4 A B C F f₂ 1 2 2 ε' P' L' K' h') ∧
      IsLurePlantSolFrom A B C 𝓕 f₁ f₂ u θ 0 x ∧
      IsLureReducedObserverSolFrom A₁₁ A₁₂ A₂₁ A₂₂ B₁ B₂ C₁ C₂ 𝓕 f₁ (P₂₂⁻¹ * P₂₁) u
        (fun s ↦ (euclideanCLM F_q⁻¹) (lureOutput F x s)) 0 zTilde ∧
      finAddSnd (x 0) ≠
        lureReducedStateEst (P₂₂⁻¹ * P₂₁)
          (fun s ↦ (euclideanCLM F_q⁻¹) (lureOutput F x s)) zTilde 0 := by
  let A₁₁ : Matrix (Fin 1) (Fin 1) ℝ := (-2 : ℝ) • 1
  let A₁₂ : Matrix (Fin 1) (Fin 1) ℝ := 0
  let A₂₁ : Matrix (Fin 1) (Fin 1) ℝ := 0
  let A₂₂ : Matrix (Fin 1) (Fin 1) ℝ := (-2 : ℝ) • 1
  let B₁ : Matrix (Fin 1) (Fin 1) ℝ := 0
  let B₂ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let C₁ : Matrix (Fin 1) (Fin 1) ℝ := 0
  let C₂ : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
  let F_q : Matrix (Fin 1) (Fin 1) ℝ := 1
  let 𝓕 : EuclideanSpace ℝ (Fin 1) → Set (EuclideanSpace ℝ (Fin 1)) := euclideanSetValuedSgn
  let f₁ : EuclideanSpace ℝ (Fin (1 + 1)) → EuclideanSpace ℝ (Fin 1) →
      EuclideanSpace ℝ (Fin (1 + 1)) := fun y _ ↦ y
  let f₂ : EuclideanSpace ℝ (Fin (1 + 1)) → EuclideanSpace ℝ (Fin 1) →
      Matrix (Fin (1 + 1)) (Fin 1) ℝ := fun _ _ ↦ blockRowsFin 1 0
  let u : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let e1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have he1_sq : ‖e1‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [e1]
  have he1_norm : ‖e1‖ = 1 := by nlinarith [norm_nonneg e1]
  let θ : ℝ → EuclideanSpace ℝ (Fin (1 + 1)) → EuclideanSpace ℝ (Fin 1) →
      EuclideanSpace ℝ (Fin 1) := fun _ _ _ ↦ (2 : ℝ) • e1
  let P₁₁ : Matrix (Fin 1) (Fin 1) ℝ := -1
  let P₁₂ : Matrix (Fin 1) (Fin 1) ℝ := 0
  let P₂₁ : Matrix (Fin 1) (Fin 1) ℝ := 0
  let P₂₂ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let Q : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
  let h : EuclideanSpace ℝ (Fin (1 + 1)) → EuclideanSpace ℝ (Fin 1) →
      Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ -1
  let x : ℝ → EuclideanSpace ℝ (Fin (1 + 1)) := fun _ ↦ finAddVec ((2 : ℝ) • e1) 0
  let negId : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
  let Kset : EuclideanSpace ℝ (Fin 1) → Set (EuclideanSpace ℝ (Fin 1)) :=
    fun z ↦ negId '' euclideanSetValuedSgn (euclideanCLM C₂ z)
  have hKset_marchaud : IsMarchaudMap Kset :=
    isMarchaudMap_image_comp_clm isMarchaudMap_euclideanSetValuedSgn negId (euclideanCLM C₂)
  have hKset_bdd : ∀ z, ∀ w ∈ Kset z, ‖w‖ ≤ Real.sqrt 1 := by
    rintro z _ ⟨η, hη, rfl⟩
    simpa [negId] using norm_le_sqrt_card_of_mem_euclideanSetValuedSgn hη
  obtain ⟨zTilde, hz0, hz_cont, hz_on⟩ :=
    exists_isNonautDiffInclusionSolFrom_affine_marchaud
      (t₀ := 0) (g := fun _ ↦ 0) negId hKset_marchaud (Real.sqrt_nonneg 1)
      hKset_bdd (fun _ _ ↦ aestronglyMeasurable_const)
      (fun _ _ ↦ ⟨0, le_rfl, Eventually.of_forall fun _ ↦ by simp⟩) e1
  refine ⟨A₁₁, A₁₂, A₂₁, A₂₂, B₁, B₂, C₁, C₂, F_q, 𝓕, f₁, f₂, u, θ,
    P₁₁, P₁₂, P₂₁, P₂₂, Q, h, x, zTilde, rfl, rfl, rfl, ?_, ?_, ?_, isUnit_one, isUnit_one,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hQP
    have h00 := congrFun (congrFun hQP 0) 0
    simp [Q, P₂₂] at h00
  · rw [isSymm_block2x2Fin_iff]
    exact ⟨by simp [P₁₁, Matrix.IsSymm], by simp [P₁₂, P₂₁], Matrix.isSymm_one⟩
  · intro hPpd
    obtain ⟨_, a, ha_pos, hcoer⟩ := posDef_iff_isSymm_and_exists_pos_inner_ge.mp hPpd
    have hv := hcoer (finAddVec e1 0)
    rw [block2x2Fin_euclideanCLM_finAddVec] at hv
    simp only [P₁₁, P₁₂, P₂₁, P₂₂, euclideanCLM_neg, euclideanCLM_one,
      euclideanCLM_zero, neg_apply, ContinuousLinearMap.id_apply, zero_apply, add_zero,
      inner_finAddVec, inner_neg_left, inner_zero_left, real_inner_self_eq_norm_sq,
      norm_finAddVec_zero_right, he1_sq] at hv
    linarith
  · intro y v
    simp only [f₂, h, F_q, P₁₁, P₁₂, P₂₁, P₂₂, transpose_blockRowsFin,
      Matrix.transpose_one, Matrix.transpose_zero, blockColsFin_mul_block2x2Fin,
      mul_blockColsFin]
    simp
  · refine ⟨-e1, ?_, e1, ?_, ?_⟩
    · rw [mem_euclideanSetValuedSgn_iff]; intro i; fin_cases i; simp [e1]
    · rw [mem_euclideanSetValuedSgn_iff]; intro i; fin_cases i; simp [e1]
    · intro heq
      have h0 := congrFun (congrArg WithLp.ofLp heq) 0
      simp only [WithLp.ofLp_neg, Pi.neg_apply, e1, Matrix.cons_val_zero] at h0
      norm_num at h0
  · exact isLureFeedbackAssump1_iff_isSetMonotone_and_isMarchaudMap.mpr
      ⟨isSetMonotone_euclideanSetValuedSgn_local 1, isMarchaudMap_euclideanSetValuedSgn⟩
  · rw [isLureLipschitzAssump2_iff]
    refine ⟨zero_lt_one, zero_lt_two, fun x₁ x₂ _ ↦ by simp [f₁], fun x₁ x₂ _ ↦ ?_⟩
    simp only [f₂, sub_self, euclideanCLM_zero, norm_zero]
    exact mul_nonneg zero_le_two (norm_nonneg _)
  · rw [isLureUncertaintyAssump3_iff]
    exact ⟨zero_lt_two, fun _ _ _ ↦ by simp [θ, norm_smul, he1_norm]⟩
  · rw [isLureReducedObserverAssump4Prime_iff]
    have hQpd : Q.PosDef := by
      rw [posDef_iff_isSymm_and_exists_pos_inner_ge]
      refine ⟨by simp [Q, Matrix.IsSymm], 2, zero_lt_two, fun z ↦ ?_⟩
      simp [Q, real_inner_smul_left]
    have hLMI4' :
        let K := P₂₂⁻¹ * P₂₁
        Q * (A₂₂ + K * A₁₂) + (A₂₂ + K * A₁₂)ᵀ * Q + (1 : ℝ) • (Q * (K * Kᵀ + 1) * Q) +
          ((1 : ℝ) + 1) • 1 ≤ 0 := by
      dsimp only
      have hEq :
          Q * (A₂₂ + P₂₂⁻¹ * P₂₁ * A₁₂) + (A₂₂ + P₂₂⁻¹ * P₂₁ * A₁₂)ᵀ * Q +
            (1 : ℝ) • (Q * (P₂₂⁻¹ * P₂₁ * (P₂₂⁻¹ * P₂₁)ᵀ + 1) * Q) +
            ((1 : ℝ) + 1) • (1 : Matrix (Fin 1) (Fin 1) ℝ) =
            (-2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        ext i j; fin_cases i; fin_cases j; simp [Q, A₂₂, P₂₂, P₂₁, A₁₂]; norm_num
      rw [hEq, Matrix.le_iff]
      have hsub : (0 : Matrix (Fin 1) (Fin 1) ℝ) - (-2 : ℝ) • 1 = Q := by
        ext i j; fin_cases i; fin_cases j; simp [Q]
      rw [hsub]
      exact hQpd.posSemidef
    refine ⟨zero_lt_one, hQpd, isUnit_one, hLMI4', ?_, fun _ _ ↦ ?_⟩
    · ext i j; fin_cases i; fin_cases j; simp [B₂, P₂₂, P₂₁, B₁, Q, C₂]
    · simp only [P₂₁, P₂₂, f₂, blockColsFin_mul_blockRowsFin]; simp
  · rintro ⟨ε', P', L', K', h', h4⟩
    obtain ⟨hε', hP', hLMI', _, _⟩ :=
      isLureObserverLMIAssump4With_iff.mp (isLureObserverLMIAssump4_iff.mp h4)
    let e₂ := finAddVec (0 : EuclideanSpace ℝ (Fin 1)) e1
    have he₂_norm : ‖e₂‖ ^ 2 = 1 := by rw [norm_finAddVec_zero_left, he1_sq]
    have he₂_norm1 : ‖e₂‖ = 1 := by nlinarith [norm_nonneg e₂]
    have hALFe₂ :
        (euclideanCLM (block2x2Fin A₁₁ A₁₂ A₂₁ A₂₂ - L' * blockColsFin F_q 0)) e₂ =
          (-2 : ℝ) • e₂ := by
      rw [euclideanCLM_sub, sub_apply, euclideanCLM_mul_apply]
      have hFe₂ : (euclideanCLM (blockColsFin F_q 0)) e₂ = 0 := by
        dsimp only [e₂, F_q]; rw [blockColsFin_euclideanCLM_finAddVec]; simp
      rw [hFe₂, map_zero, sub_zero]
      dsimp only [e₂, A₁₁, A₁₂, A₂₁, A₂₂]
      rw [block2x2Fin_euclideanCLM_finAddVec, finAddVec_smul, smul_zero]
      simp [euclideanCLM_smul]
    have hquad := lmi_quadratic_bound hP'.isHermitian.isSymm hLMI' e₂
    rw [hALFe₂, map_smul, real_inner_smul_left, he₂_norm] at hquad
    have hcs := real_inner_le_norm (euclideanCLM P' e₂) e₂
    rw [he₂_norm1, mul_one] at hcs
    nlinarith [sq_nonneg (5 * ‖(euclideanCLM P') e₂‖ - 2)]
  · rw [isLurePlantSolFrom_iff, isNonautDiffInclusionSolFrom_iff]
    refine ⟨continuousOn_const, fun T _ ↦ isNonautDiffInclusionSolOn_iff.mpr
      ⟨fun _ ↦ 0, intervalIntegrable_const, fun _ _ ↦ by simp [x],
        Eventually.of_forall fun s ↦ ?_⟩⟩
    rw [mem_lurePlantField_iff]
    have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈
        -𝓕 (euclideanCLM (blockColsFin C₁ C₂) (x s)) := by
      simp only [x, blockColsFin_euclideanCLM_finAddVec, C₁, C₂, euclideanCLM_zero,
        zero_apply, map_zero, add_zero, Set.mem_neg, neg_zero]
      rw [mem_euclideanSetValuedSgn_iff]
      intro i; fin_cases i; simp
    refine ⟨0, h0_mem, ?_⟩
    simp only [x, A₁₁, A₁₂, A₂₁, A₂₂, B₁, B₂, f₁, f₂, θ, block2x2Fin_euclideanCLM_finAddVec,
      blockRowsFin_euclideanCLM_apply, euclideanCLM_smul, euclideanCLM_one,
      euclideanCLM_zero, smul_apply, ContinuousLinearMap.id_apply, zero_apply, map_zero,
      add_zero, finAddVec_add]
    ext k
    rcases hk : finSumFinEquiv.symm k with i | j
    · fin_cases i; simp [finAddVec_def, hk, e1]; ring
    · fin_cases j; simp [finAddVec_def, hk]
  · rw [isLureReducedObserverSolFrom_iff, isNonautDiffInclusionSolFrom_iff]
    refine ⟨hz_cont, fun T hT ↦ (hz_on T hT).mono_field fun s _ z v hv ↦ ?_⟩
    obtain ⟨w, ⟨η, hη, rfl⟩, rfl⟩ := hv
    rw [mem_lureReducedObserverField_iff]
    have hK0 : P₂₂⁻¹ * P₂₁ = 0 := by simp [P₂₁]
    have hC_arg :
        (euclideanCLM C₂) z +
          (euclideanCLM (C₁ - C₂ * (P₂₂⁻¹ * P₂₁)))
            (euclideanCLM F_q⁻¹ (lureOutput (blockColsFin F_q 0) x s)) =
          euclideanCLM C₂ z := by
      rw [hK0]; simp [C₁]
    refine ⟨-η, by rw [hC_arg, Set.mem_neg, neg_neg]; exact hη, ?_⟩
    rw [hK0]
    simp only [A₂₂, A₂₁, B₂, Matrix.zero_mul, Matrix.mul_zero, add_zero, sub_zero,
      euclideanCLM_zero, zero_apply, f₁, blockColsFin_euclideanCLM_finAddVec,
      euclideanCLM_one, ContinuousLinearMap.id_apply, euclideanCLM_smul, smul_apply,
      zero_add, negId, neg_apply, map_neg]
    ext i; fin_cases i; simp; ring
  · have hK0 : P₂₂⁻¹ * P₂₁ = 0 := by simp [P₂₁]
    rw [hK0]
    simp only [x, lureReducedStateEst_apply, euclideanCLM_zero, zero_apply, sub_zero, hz0,
      finAddSnd_finAddVec]
    intro h0eq
    have h0 := congrFun (congrArg WithLp.ofLp h0eq) 0
    simp [e1] at h0

end ReducedOrderConvergence

end Papers.arxiv_2303_18052
