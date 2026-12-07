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

public import Papers.arxiv_2303_18052.ReducedOrderObserver

import PaperLib.Optimization.Conic.SProcedure
import Papers.arxiv_2303_18052.FullOrderExistence
import Papers.arxiv_2303_18052.FullOrderObserver

/-!
# Reduced-Order Observer LMI Reduction and Growth-Free Existence Analysis

Companion analytical results for Section 4 (*Reduced-order observer*) of Samir Adly and Ba Khiet
Le, *Sliding Mode Observer for Set-valued Lur'e Systems and Chattering Removing*
(`arXiv:2303.18052v2`), extending `Papers.arxiv_2303_18052.ReducedOrderObserver`:

1. **Full-order Assumption 4 implies reduced-order Assumption 4'' with $Q = P_{22}$**
   (`IsLureObserverLMIAssump4With.to_reducedObserverAssump4Prime`,
   `IsLureObserverLMIAssump4.to_reducedObserverAssump4Prime`): block projection of the full-order
   LMI, passivity relation, and uncertainty matching along $E_2 = (0 \;\; I_d)^{\mathrm{T}}$
   establishes Assumption 4'' whenever $L_1 \le \gamma$ (in particular under full-order
   `IsLureObserverLMIAssump4` with $0 \le L_2, L_3$).
2. **Local and growth-free global reduced-order observer existence**
   (`exists_local_isLureReducedObserverSolOn`, `exists_isLureReducedObserverSolFrom_of_plantSol`):
   growth-free local Filippov existence on $[t_0, t_0 + \delta]$ from any initial state via radial
   retraction, and growth-free global forward existence on $[t_0, \infty)$ given any global plant
   trajectory $x$ via a priori quadratic Lyapunov confinement on unit intervals.

## Main declarations

- `IsLureObserverLMIAssump4With.to_reducedObserverAssump4Prime`,
  `IsLureObserverLMIAssump4.to_reducedObserverAssump4Prime`: derivation of
  `IsLureReducedObserverAssump4Prime` (Assumption 4'') with $Q = P_{22}$ from full-order
  Assumption 4.
- `exists_local_isLureReducedObserverSolOn`: growth-free local forward Filippov existence for the
  reduced-order observer on $[t_0, t_0 + \delta]$.
- `exists_isLureReducedObserverSolFrom_of_plantSol`: growth-free global forward existence for the
  reduced-order observer given any global plant trajectory $x$.

## Source correspondence

- `arXiv:2303.18052v2` (`Adly_Le_R1.tex`, Section 4):
  - Remark 4(ii) (lines 770–774): `IsLureObserverLMIAssump4With.to_reducedObserverAssump4Prime`,
    `IsLureObserverLMIAssump4.to_reducedObserverAssump4Prime`.
  - Reduced-order observer Eq. (23) and Theorem 6 (lines 713–767):
    `exists_local_isLureReducedObserverSolOn`,
    `exists_isLureReducedObserverSolFrom_of_plantSol`.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Set ODE
open scoped Matrix MatrixOrder InnerProductSpace Pointwise Topology

namespace Papers.arxiv_2303_18052

/-! ### 1. Derivation of Assumption 4'' with `Q = P₂₂` from Full-Order Assumption 4 -/

section Assump4ToAssump4Prime

/-- Full-order `IsLureObserverLMIAssump4With` in `Fin (q + d)` block form with `L₁ ≤ γ` implies
reduced-order `IsLureReducedObserverAssump4Prime` with `Q = P₂₂` (Remark 4(ii)). -/
theorem IsLureObserverLMIAssump4With.to_reducedObserverAssump4Prime {q d m r l : ℕ}
    {A₁₁ : Matrix (Fin q) (Fin q) ℝ} {A₁₂ : Matrix (Fin q) (Fin d) ℝ}
    {A₂₁ : Matrix (Fin d) (Fin q) ℝ} {A₂₂ : Matrix (Fin d) (Fin d) ℝ}
    {B₁ : Matrix (Fin q) (Fin m) ℝ} {B₂ : Matrix (Fin d) (Fin m) ℝ}
    {C₁ : Matrix (Fin m) (Fin q) ℝ} {C₂ : Matrix (Fin m) (Fin d) ℝ}
    {F_q : Matrix (Fin q) (Fin q) ℝ}
    {f₂ : EuclideanSpace ℝ (Fin (q + d)) → EuclideanSpace ℝ (Fin r) →
      Matrix (Fin (q + d)) (Fin l) ℝ}
    {L₁ γ ε : ℝ}
    {P₁₁ : Matrix (Fin q) (Fin q) ℝ} {P₁₂ : Matrix (Fin q) (Fin d) ℝ}
    {P₂₁ : Matrix (Fin d) (Fin q) ℝ} {P₂₂ : Matrix (Fin d) (Fin d) ℝ}
    {L : Matrix (Fin (q + d)) (Fin q) ℝ} {K_full : Matrix (Fin m) (Fin q) ℝ}
    {h : EuclideanSpace ℝ (Fin (q + d)) → EuclideanSpace ℝ (Fin r) → Matrix (Fin l) (Fin q) ℝ}
    (hAssump : IsLureObserverLMIAssump4With (block2x2Fin A₁₁ A₁₂ A₂₁ A₂₂) (blockRowsFin B₁ B₂)
      (blockColsFin C₁ C₂) (blockColsFin F_q 0) f₂ γ ε (block2x2Fin P₁₁ P₁₂ P₂₁ P₂₂)
      L K_full h)
    (hL₁ : L₁ ≤ γ) :
    IsLureReducedObserverAssump4Prime A₁₂ A₂₂ B₁ B₂ C₂ f₂ L₁ ε P₂₂ P₂₂ P₂₁ := by
  have hf2P : ∀ x u, blockColsFin P₂₁ P₂₂ * f₂ x u = 0 :=
    hAssump.blockColsFin_mul_f2_eq_zero
  obtain ⟨hε, hP, hLMI, hBTP, _⟩ := isLureObserverLMIAssump4With_iff.mp hAssump
  let F : Matrix (Fin q) (Fin (q + d)) ℝ := blockColsFin F_q 0
  let P : Matrix (Fin (q + d)) (Fin (q + d)) ℝ := block2x2Fin P₁₁ P₁₂ P₂₁ P₂₂
  have hPsymm : P.IsSymm := hP.isHermitian.isSymm
  obtain ⟨-, hP21T, hP22symm⟩ := isSymm_block2x2Fin_iff.mp hPsymm
  have hP₂₂_pd : P₂₂.PosDef := by
    rw [posDef_iff_isSymm_and_exists_pos_inner_ge]
    obtain ⟨_, a, ha_pos, hcoer⟩ := posDef_iff_isSymm_and_exists_pos_inner_ge.mp hP
    refine ⟨hP22symm, a, ha_pos, fun z ↦ ?_⟩
    have hz := hcoer (finAddVec (0 : EuclideanSpace ℝ (Fin q)) z)
    rw [norm_finAddVec_zero_left, block2x2Fin_euclideanCLM_finAddVec, inner_finAddVec] at hz
    simpa only [map_zero, zero_add, inner_zero_right] using hz
  have hP₂₂_unit : IsUnit P₂₂ := hP₂₂_pd.isUnit
  have hP₂₂_mul_inv : P₂₂ * P₂₂⁻¹ = 1 :=
    Matrix.mul_nonsing_inv P₂₂ (P₂₂.isUnit_iff_isUnit_det.mp hP₂₂_unit)
  let K : Matrix (Fin d) (Fin q) ℝ := P₂₂⁻¹ * P₂₁
  have hP₂₂K : P₂₂ * K = P₂₁ := by
    dsimp only [K]
    rw [← Matrix.mul_assoc, hP₂₂_mul_inv, Matrix.one_mul]
  have hKT_P₂₂ : Kᵀ * P₂₂ = P₁₂ := by
    calc Kᵀ * P₂₂
        = Kᵀ * P₂₂ᵀ := by rw [hP22symm.eq]
      _ = (P₂₂ * K)ᵀ := (Matrix.transpose_mul P₂₂ K).symm
      _ = P₂₁ᵀ := by rw [hP₂₂K]
      _ = P₁₂ := hP21T
  have hB_match : (B₂ + K * B₁)ᵀ * P₂₂ = C₂ := by
    have hB_eq := congrArg (· * blockRowsFin (0 : Matrix (Fin q) (Fin d) ℝ) 1) hBTP
    simp only [transpose_blockRowsFin, blockColsFin_mul_block2x2Fin, Matrix.sub_mul,
      Matrix.mul_assoc, blockColsFin_mul_blockRowsFin, Matrix.mul_zero, Matrix.mul_one,
      zero_add, sub_zero] at hB_eq
    calc (B₂ + K * B₁)ᵀ * P₂₂
        = (B₂ᵀ + B₁ᵀ * Kᵀ) * P₂₂ := by rw [Matrix.transpose_add, Matrix.transpose_mul]
      _ = B₂ᵀ * P₂₂ + B₁ᵀ * (Kᵀ * P₂₂) := by rw [Matrix.add_mul, Matrix.mul_assoc]
      _ = B₁ᵀ * P₁₂ + B₂ᵀ * P₂₂ := by rw [hKT_P₂₂, add_comm]
      _ = C₂ := hB_eq
  let E₂ : Matrix (Fin (q + d)) (Fin d) ℝ := blockRowsFin 0 1
  have hE₂T : E₂ᵀ = blockColsFin (0 : Matrix (Fin d) (Fin q) ℝ) 1 := by
    simp only [E₂, transpose_blockRowsFin, Matrix.transpose_zero, Matrix.transpose_one]
  have hFE₂ : F * E₂ = 0 := by
    simp only [F, E₂, blockColsFin_mul_blockRowsFin, Matrix.mul_zero, Matrix.zero_mul, add_zero]
  have hAE₂ : (block2x2Fin A₁₁ A₁₂ A₂₁ A₂₂ - L * F) * E₂ = blockRowsFin A₁₂ A₂₂ := by
    rw [Matrix.sub_mul, Matrix.mul_assoc, hFE₂, Matrix.mul_zero, sub_zero]
    rw [block2x2Fin_eq_blockRowsFin_blockColsFin]
    simp only [E₂, blockRowsFin_mul, blockColsFin_mul_blockRowsFin, Matrix.mul_zero,
      Matrix.mul_one, zero_add]
  have hE₂TP : E₂ᵀ * P = blockColsFin P₂₁ P₂₂ := by
    rw [hE₂T]
    simp only [P, blockColsFin_mul_block2x2Fin, Matrix.zero_mul, Matrix.one_mul, zero_add]
  have hPE₂ : P * E₂ = blockRowsFin P₁₂ P₂₂ := by
    calc P * E₂
        = (E₂ᵀ * Pᵀ)ᵀ := by simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = (E₂ᵀ * P)ᵀ := by rw [hPsymm.eq]
      _ = blockRowsFin P₂₁ᵀ P₂₂ᵀ := by rw [hE₂TP, transpose_blockColsFin]
      _ = blockRowsFin P₁₂ P₂₂ := by rw [hP21T, hP22symm.eq]
  have hE₂TPAE₂ :
      E₂ᵀ * (P * (block2x2Fin A₁₁ A₁₂ A₂₁ A₂₂ - L * F)) * E₂ = P₂₂ * (A₂₂ + K * A₁₂) := by
    calc E₂ᵀ * (P * (block2x2Fin A₁₁ A₁₂ A₂₁ A₂₂ - L * F)) * E₂
        = (E₂ᵀ * P) * ((block2x2Fin A₁₁ A₁₂ A₂₁ A₂₂ - L * F) * E₂) := by
          simp only [Matrix.mul_assoc]
      _ = blockColsFin P₂₁ P₂₂ * blockRowsFin A₁₂ A₂₂ := by rw [hE₂TP, hAE₂]
      _ = P₂₁ * A₁₂ + P₂₂ * A₂₂ := blockColsFin_mul_blockRowsFin _ _ _ _
      _ = P₂₂ * K * A₁₂ + P₂₂ * A₂₂ := by rw [hP₂₂K]
      _ = P₂₂ * (A₂₂ + K * A₁₂) := by rw [Matrix.mul_add, Matrix.mul_assoc, add_comm]
  have hE₂TATPE₂ :
      E₂ᵀ * ((block2x2Fin A₁₁ A₁₂ A₂₁ A₂₂ - L * F)ᵀ * P) * E₂ = (A₂₂ + K * A₁₂)ᵀ * P₂₂ := by
    calc E₂ᵀ * ((block2x2Fin A₁₁ A₁₂ A₂₁ A₂₂ - L * F)ᵀ * P) * E₂
        = (E₂ᵀ * (block2x2Fin A₁₁ A₁₂ A₂₁ A₂₂ - L * F)ᵀ) * (P * E₂) := by
          simp only [Matrix.mul_assoc]
      _ = ((block2x2Fin A₁₁ A₁₂ A₂₁ A₂₂ - L * F) * E₂)ᵀ * (P * E₂) := by
          rw [Matrix.transpose_mul]
      _ = (blockRowsFin A₁₂ A₂₂)ᵀ * blockRowsFin P₁₂ P₂₂ := by rw [hAE₂, hPE₂]
      _ = blockColsFin A₁₂ᵀ A₂₂ᵀ * blockRowsFin P₁₂ P₂₂ := by rw [transpose_blockRowsFin]
      _ = A₁₂ᵀ * P₁₂ + A₂₂ᵀ * P₂₂ := blockColsFin_mul_blockRowsFin _ _ _ _
      _ = A₁₂ᵀ * (Kᵀ * P₂₂) + A₂₂ᵀ * P₂₂ := by rw [hKT_P₂₂]
      _ = (K * A₁₂)ᵀ * P₂₂ + A₂₂ᵀ * P₂₂ := by
          rw [← Matrix.mul_assoc, ← Matrix.transpose_mul]
      _ = (A₂₂ + K * A₁₂)ᵀ * P₂₂ := by
          rw [← Matrix.add_mul, ← Matrix.transpose_add, add_comm]
  let Q_gram : Matrix (Fin d) (Fin d) ℝ := P₂₂ * (K * Kᵀ + 1) * P₂₂
  have hE₂TP2E₂ : E₂ᵀ * P ^ 2 * E₂ = Q_gram := by
    calc E₂ᵀ * P ^ 2 * E₂
        = E₂ᵀ * (P * P) * E₂ := by rw [sq]
      _ = (E₂ᵀ * P) * (P * E₂) := by simp only [Matrix.mul_assoc]
      _ = blockColsFin P₂₁ P₂₂ * blockRowsFin P₁₂ P₂₂ := by rw [hE₂TP, hPE₂]
      _ = P₂₁ * P₁₂ + P₂₂ * P₂₂ := blockColsFin_mul_blockRowsFin _ _ _ _
      _ = (P₂₂ * K) * (Kᵀ * P₂₂) + P₂₂ * 1 * P₂₂ := by
            rw [hP₂₂K, hKT_P₂₂, Matrix.mul_one]
      _ = P₂₂ * (K * Kᵀ + 1) * P₂₂ := by
            rw [Matrix.mul_add, Matrix.add_mul]
            simp only [Matrix.mul_assoc]
  have hQ_gram_eq : Q_gram = (P * E₂)ᴴ * (P * E₂) := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    calc Q_gram
        = E₂ᵀ * P ^ 2 * E₂ := hE₂TP2E₂.symm
      _ = E₂ᵀ * (P * P) * E₂ := by rw [sq]
      _ = (E₂ᵀ * Pᵀ) * (P * E₂) := by rw [hPsymm.eq]; simp only [Matrix.mul_assoc]
      _ = (P * E₂)ᵀ * (P * E₂) := by rw [Matrix.transpose_mul]
  have hE₂T1E₂ : E₂ᵀ * (1 : Matrix (Fin (q + d)) (Fin (q + d)) ℝ) * E₂ = 1 := by
    rw [Matrix.mul_one, hE₂T]
    simp only [E₂, blockColsFin_mul_blockRowsFin, Matrix.zero_mul, Matrix.one_mul, zero_add]
  have hproj := Matrix.transpose_mul_mul_le_zero_of_le_zero hLMI E₂
  have hproj_rw :
      E₂ᵀ * (P * (block2x2Fin A₁₁ A₁₂ A₂₁ A₂₂ - L * F) +
          (block2x2Fin A₁₁ A₁₂ A₂₁ A₂₂ - L * F)ᵀ * P + γ • P ^ 2 + γ • 1 + ε • 1) * E₂ =
        P₂₂ * (A₂₂ + K * A₁₂) + (A₂₂ + K * A₁₂)ᵀ * P₂₂ +
          γ • Q_gram + (γ + ε) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      hE₂TPAE₂, hE₂TATPE₂, hE₂TP2E₂, hE₂T1E₂]
    rw [add_smul]
    abel
  rw [hproj_rw] at hproj
  have hQ_psd : Q_gram.PosSemidef := by
    rw [hQ_gram_eq]; exact Matrix.posSemidef_conjTranspose_mul_self (P * E₂)
  have hdiff_psd : ((γ - L₁) • Q_gram + (γ - L₁) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    (hQ_psd.smul (sub_nonneg.mpr hL₁)).add (Matrix.PosDef.one.posSemidef.smul (sub_nonneg.mpr hL₁))
  have hLMI_red :
      P₂₂ * (A₂₂ + K * A₁₂) + (A₂₂ + K * A₁₂)ᵀ * P₂₂ + L₁ • Q_gram + (L₁ + ε) • 1 ≤ 0 := by
    rw [Matrix.le_iff, zero_sub] at hproj ⊢
    have hsplit :
        -(P₂₂ * (A₂₂ + K * A₁₂) + (A₂₂ + K * A₁₂)ᵀ * P₂₂ + L₁ • Q_gram + (L₁ + ε) • 1) =
          -(P₂₂ * (A₂₂ + K * A₁₂) + (A₂₂ + K * A₁₂)ᵀ * P₂₂ + γ • Q_gram + (γ + ε) • 1) +
            ((γ - L₁) • Q_gram + (γ - L₁) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
      rw [sub_smul, sub_smul, add_smul, add_smul]
      abel
    rw [hsplit]
    exact hproj.add hdiff_psd
  exact isLureReducedObserverAssump4Prime_iff.mpr
    ⟨hε, hP₂₂_pd, hP₂₂_unit, hLMI_red, hB_match, hf2P⟩

/-- Full-order `IsLureObserverLMIAssump4` in `Fin (q + d)` block form with `0 ≤ L₂` and `0 ≤ L₃`
implies reduced-order `IsLureReducedObserverAssump4Prime` with `Q = P₂₂` (Remark 4(ii)). -/
theorem IsLureObserverLMIAssump4.to_reducedObserverAssump4Prime {q d m r l : ℕ}
    {A₁₁ : Matrix (Fin q) (Fin q) ℝ} {A₁₂ : Matrix (Fin q) (Fin d) ℝ}
    {A₂₁ : Matrix (Fin d) (Fin q) ℝ} {A₂₂ : Matrix (Fin d) (Fin d) ℝ}
    {B₁ : Matrix (Fin q) (Fin m) ℝ} {B₂ : Matrix (Fin d) (Fin m) ℝ}
    {C₁ : Matrix (Fin m) (Fin q) ℝ} {C₂ : Matrix (Fin m) (Fin d) ℝ}
    {F_q : Matrix (Fin q) (Fin q) ℝ}
    {f₂ : EuclideanSpace ℝ (Fin (q + d)) → EuclideanSpace ℝ (Fin r) →
      Matrix (Fin (q + d)) (Fin l) ℝ}
    {L₁ L₂ L₃ ε : ℝ}
    {P₁₁ : Matrix (Fin q) (Fin q) ℝ} {P₁₂ : Matrix (Fin q) (Fin d) ℝ}
    {P₂₁ : Matrix (Fin d) (Fin q) ℝ} {P₂₂ : Matrix (Fin d) (Fin d) ℝ}
    {L : Matrix (Fin (q + d)) (Fin q) ℝ} {K_full : Matrix (Fin m) (Fin q) ℝ}
    {h : EuclideanSpace ℝ (Fin (q + d)) → EuclideanSpace ℝ (Fin r) → Matrix (Fin l) (Fin q) ℝ}
    (hAssump : IsLureObserverLMIAssump4 (block2x2Fin A₁₁ A₁₂ A₂₁ A₂₂) (blockRowsFin B₁ B₂)
      (blockColsFin C₁ C₂) (blockColsFin F_q 0) f₂ L₁ L₂ L₃ ε (block2x2Fin P₁₁ P₁₂ P₂₁ P₂₂)
      L K_full h)
    (hL₂ : 0 ≤ L₂) (hL₃ : 0 ≤ L₃) :
    IsLureReducedObserverAssump4Prime A₁₂ A₂₂ B₁ B₂ C₂ f₂ L₁ ε P₂₂ P₂₂ P₂₁ :=
  IsLureObserverLMIAssump4With.to_reducedObserverAssump4Prime
    (isLureObserverLMIAssump4_iff.mp hAssump) (le_add_of_nonneg_right (mul_nonneg hL₂ hL₃))

end Assump4ToAssump4Prime

/-! ### 2. Local and Growth-Free Global Reduced-Order Observer Existence -/

section ReducedObserverExistence

private lemma continuous_eval_on_compact_ro {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {t₀ T : ℝ} (hg : ContinuousOn g (Set.Ici t₀)) :
    ∃ M ≥ 0, ∀ t ∈ Set.Icc t₀ T, ‖g t‖ ≤ M := by
  by_cases hT : t₀ ≤ T
  · obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn
      (hg.mono Set.Icc_subset_Ici_self).norm).bddAbove
    refine ⟨max 0 M, le_max_left 0 M, fun t ht ↦ ?_⟩
    exact (hM ⟨t, ht, rfl⟩).trans (le_max_right 0 M)
  · exact ⟨0, le_rfl, fun t ht ↦ False.elim (hT (ht.1.trans ht.2))⟩

private lemma continuous_finAddVec_ro (q d : ℕ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin d) ↦
      finAddVec p.1 p.2) := by
  let L : (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin d)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (q + d)) :=
    { toFun := fun p ↦ finAddVec p.1 p.2
      map_add' := fun p₁ p₂ ↦ (finAddVec_add p₁.1 p₂.1 p₁.2 p₂.2).symm
      map_smul' := fun c p ↦ (finAddVec_smul c p.1 p.2).symm }
  exact L.continuous_of_finiteDimensional

private noncomputable def radialRetractRO {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : ℝ) (z : E) : E :=
  (R / max R ‖z‖) • z

private lemma continuous_radialRetractRO {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR_pos : 0 < R) : Continuous (radialRetractRO (E := E) R) :=
  (continuous_const.div (continuous_const.max continuous_norm)
    fun z ↦ (hR_pos.trans_le (le_max_left R ‖z‖)).ne').smul continuous_id

private lemma norm_radialRetractRO_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR_pos : 0 < R) (z : E) : ‖radialRetractRO R z‖ ≤ R := by
  have hm : 0 < max R ‖z‖ := hR_pos.trans_le (le_max_left R ‖z‖)
  have hd : 0 ≤ R / max R ‖z‖ := div_nonneg hR_pos.le hm.le
  rw [radialRetractRO, norm_smul, Real.norm_of_nonneg hd]
  exact (mul_le_mul_of_nonneg_left (le_max_right R ‖z‖) hd).trans_eq (div_mul_cancel₀ R hm.ne')

private lemma radialRetractRO_eq_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR_pos : 0 < R) {z : E} (hz : ‖z‖ ≤ R) : radialRetractRO R z = z := by
  simp [radialRetractRO, max_eq_left hz, div_self hR_pos.ne']

private lemma lureReducedObserverField_nonempty {q d m r : ℕ}
    (A₁₁ : Matrix (Fin q) (Fin q) ℝ) (A₁₂ : Matrix (Fin q) (Fin d) ℝ)
    (A₂₁ : Matrix (Fin d) (Fin q) ℝ) (A₂₂ : Matrix (Fin d) (Fin d) ℝ)
    (B₁ : Matrix (Fin q) (Fin m) ℝ) (B₂ : Matrix (Fin d) (Fin m) ℝ)
    (C₁ : Matrix (Fin m) (Fin q) ℝ) (C₂ : Matrix (Fin m) (Fin d) ℝ)
    {𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))}
    (hM : IsMarchaudMap 𝓕)
    (f₁ : EuclideanSpace ℝ (Fin (q + d)) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin (q + d)))
    (K : Matrix (Fin d) (Fin q) ℝ) (u : ℝ → EuclideanSpace ℝ (Fin r))
    (x₁ : ℝ → EuclideanSpace ℝ (Fin q)) (t : ℝ) (zTilde : EuclideanSpace ℝ (Fin d)) :
    (lureReducedObserverField A₁₁ A₁₂ A₂₁ A₂₂ B₁ B₂ C₁ C₂ 𝓕 f₁ K u x₁ t zTilde).Nonempty := by
  obtain ⟨w, hw⟩ := hM.nonempty (euclideanCLM C₂ zTilde + euclideanCLM (C₁ - C₂ * K) (x₁ t))
  exact ⟨euclideanCLM (A₂₂ + K * A₁₂) zTilde + euclideanCLM (B₂ + K * B₁) (-w) +
    (euclideanCLM ((A₂₁ + K * A₁₁) - (A₂₂ + K * A₁₂) * K)) (x₁ t) +
    euclideanCLM (blockColsFin K 1)
      (f₁ (finAddVec (x₁ t) (zTilde - euclideanCLM K (x₁ t))) (u t)),
    mem_lureReducedObserverField_iff.mpr ⟨-w, Set.mem_neg.mpr (by simpa using hw), rfl⟩⟩

private lemma lureReducedObserverField_convex {q d m r : ℕ}
    (A₁₁ : Matrix (Fin q) (Fin q) ℝ) (A₁₂ : Matrix (Fin q) (Fin d) ℝ)
    (A₂₁ : Matrix (Fin d) (Fin q) ℝ) (A₂₂ : Matrix (Fin d) (Fin d) ℝ)
    (B₁ : Matrix (Fin q) (Fin m) ℝ) (B₂ : Matrix (Fin d) (Fin m) ℝ)
    (C₁ : Matrix (Fin m) (Fin q) ℝ) (C₂ : Matrix (Fin m) (Fin d) ℝ)
    {𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))}
    (hM : IsMarchaudMap 𝓕)
    (f₁ : EuclideanSpace ℝ (Fin (q + d)) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin (q + d)))
    (K : Matrix (Fin d) (Fin q) ℝ) (u : ℝ → EuclideanSpace ℝ (Fin r))
    (x₁ : ℝ → EuclideanSpace ℝ (Fin q)) (t : ℝ) (zTilde : EuclideanSpace ℝ (Fin d)) :
    Convex ℝ (lureReducedObserverField A₁₁ A₁₂ A₂₁ A₂₂ B₁ B₂ C₁ C₂ 𝓕 f₁ K u x₁ t zTilde) := by
  intro v₁ hv₁_mem v₂ hv₂_mem a b ha hb hab
  obtain ⟨ω₁, hω₁, hv₁⟩ := mem_lureReducedObserverField_iff.mp hv₁_mem
  obtain ⟨ω₂, hω₂, hv₂⟩ := mem_lureReducedObserverField_iff.mp hv₂_mem
  have hconv :
      Convex ℝ (-𝓕 (euclideanCLM C₂ zTilde + euclideanCLM (C₁ - C₂ * K) (x₁ t))) :=
    (hM.convex _).neg
  refine mem_lureReducedObserverField_iff.mpr ⟨a • ω₁ + b • ω₂, hconv hω₁ hω₂ ha hb hab, ?_⟩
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

private lemma isClosed_lureReducedObserver_graph {q d m r : ℕ}
    (A₁₁ : Matrix (Fin q) (Fin q) ℝ) (A₁₂ : Matrix (Fin q) (Fin d) ℝ)
    (A₂₁ : Matrix (Fin d) (Fin q) ℝ) (A₂₂ : Matrix (Fin d) (Fin d) ℝ)
    (B₁ : Matrix (Fin q) (Fin m) ℝ) (B₂ : Matrix (Fin d) (Fin m) ℝ)
    (C₁ : Matrix (Fin m) (Fin q) ℝ) (C₂ : Matrix (Fin m) (Fin d) ℝ)
    {𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))}
    (hM : IsMarchaudMap 𝓕)
    {f₁ : EuclideanSpace ℝ (Fin (q + d)) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin (q + d))}
    (hf₁_cont : Continuous (Function.uncurry f₁))
    (K : Matrix (Fin d) (Fin q) ℝ) {u : ℝ → EuclideanSpace ℝ (Fin r)}
    {x₁ : ℝ → EuclideanSpace ℝ (Fin q)} {t₀ a b : ℝ} (ha : t₀ ≤ a)
    (hu_cont : ContinuousOn u (Set.Ici t₀)) (hx₁_cont : ContinuousOn x₁ (Set.Ici t₀))
    {R : ℝ} (hR_pos : 0 < R) :
    IsClosed {p : (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) |
      p.1.1 ∈ Set.Icc a b ∧
        p.2 ∈ lureReducedObserverField A₁₁ A₁₂ A₂₁ A₂₂ B₁ B₂ C₁ C₂ 𝓕 f₁ K u x₁
          p.1.1 (radialRetractRO R p.1.2)} := by
  let retr : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := radialRetractRO R
  have hretr_cont : Continuous retr := continuous_radialRetractRO hR_pos
  let uc : ℝ → EuclideanSpace ℝ (Fin r) := fun t ↦ u (max t₀ t)
  let x₁c : ℝ → EuclideanSpace ℝ (Fin q) := fun t ↦ x₁ (max t₀ t)
  have huc : Continuous uc :=
    hu_cont.comp_continuous (continuous_const.max continuous_id) fun _ ↦ le_max_left _ _
  have hx₁c : Continuous x₁c :=
    hx₁_cont.comp_continuous (continuous_const.max continuous_id) fun _ ↦ le_max_left _ _
  have hht : Continuous (fun p : (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
      p.1.1) := continuous_fst.comp continuous_fst
  have hhz : Continuous (fun p : (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
      retr p.1.2) := hretr_cont.comp (continuous_snd.comp continuous_fst)
  have hx₁t := hx₁c.comp hht
  have hf₁_p : Continuous (fun p : (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
      f₁ (finAddVec (x₁c p.1.1) (retr p.1.2 - euclideanCLM K (x₁c p.1.1))) (uc p.1.1)) :=
    hf₁_cont.comp (((continuous_finAddVec_ro q d).comp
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
    fun p ↦ ((euclideanCLM C₂ (retr p.1.2) + euclideanCLM (C₁ - C₂ * K) (x₁c p.1.1), 0),
      (0, p.2 - euclideanCLM (A₂₂ + K * A₁₂) (retr p.1.2) -
        (euclideanCLM ((A₂₁ + K * A₁₁) - (A₂₂ + K * A₁₂) * K)) (x₁c p.1.1) -
        euclideanCLM (blockColsFin K 1)
          (f₁ (finAddVec (x₁c p.1.1) (retr p.1.2 - euclideanCLM K (x₁c p.1.1))) (uc p.1.1))))
  have hΨ : Continuous Ψ :=
    ((((euclideanCLM C₂).continuous.comp hhz).add
        ((euclideanCLM (C₁ - C₂ * K)).continuous.comp hx₁t)).prodMk continuous_const).prodMk
      (continuous_const.prodMk
        (((continuous_snd.sub ((euclideanCLM (A₂₂ + K * A₁₂)).continuous.comp hhz)).sub
          ((euclideanCLM ((A₂₁ + K * A₁₁) - (A₂₂ + K * A₁₂) * K)).continuous.comp hx₁t)).sub
          ((euclideanCLM (blockColsFin K 1)).continuous.comp hf₁_p)))
  have heq : {p : (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) |
      p.1.1 ∈ Set.Icc a b ∧
        p.2 ∈ lureReducedObserverField A₁₁ A₁₂ A₂₁ A₂₂ B₁ B₂ C₁ C₂ 𝓕 f₁ K u x₁
          p.1.1 (retr p.1.2)} =
      ((fun p : (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦ p.1.1) ⁻¹'
        Set.Icc a b) ∩
        Ψ ⁻¹' {r : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin d)) ×
            (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin d)) |
          r.2 ∈ Bop '' 𝓕 (Cop r.1)} := by
    ext p
    simp only [Ψ, Bop, Cop, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_image,
      ContinuousLinearMap.prod_apply, zero_apply, neg_apply, ContinuousLinearMap.coe_fst',
      Prod.mk.injEq, true_and, mem_lureReducedObserverField_iff]
    refine and_congr_right fun hpt ↦ ?_
    have ht0 : t₀ ≤ p.1.1 := ha.trans hpt.1
    have huc_eq : uc p.1.1 = u p.1.1 := by simp [uc, max_eq_right ht0]
    have hx₁c_eq : x₁c p.1.1 = x₁ p.1.1 := by simp [x₁c, max_eq_right ht0]
    rw [huc_eq, hx₁c_eq]
    refine ⟨fun ⟨ω, hω, hv⟩ ↦ ⟨-ω, Set.mem_neg.mp hω, ?_⟩,
      fun ⟨w, hw, hv⟩ ↦ ⟨-w, Set.mem_neg.mpr (by simpa using hw), ?_⟩⟩
    · rw [map_neg, neg_neg, hv]; abel
    · rw [map_neg]; exact eq_of_sub_eq_zero (by rw [hv]; abel)
  rw [heq]
  exact (isClosed_Icc.preimage hht).inter (hcl.preimage hΨ)

private lemma exists_retracted_reducedObserver_solOn {q d m r : ℕ}
    {A₁₁ : Matrix (Fin q) (Fin q) ℝ} {A₁₂ : Matrix (Fin q) (Fin d) ℝ}
    {A₂₁ : Matrix (Fin d) (Fin q) ℝ} {A₂₂ : Matrix (Fin d) (Fin d) ℝ}
    {B₁ : Matrix (Fin q) (Fin m) ℝ} {B₂ : Matrix (Fin d) (Fin m) ℝ}
    {C₁ : Matrix (Fin m) (Fin q) ℝ} {C₂ : Matrix (Fin m) (Fin d) ℝ}
    {𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))}
    {f₁ : EuclideanSpace ℝ (Fin (q + d)) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin (q + d))}
    {K : Matrix (Fin d) (Fin q) ℝ} {u : ℝ → EuclideanSpace ℝ (Fin r)}
    {x₁ : ℝ → EuclideanSpace ℝ (Fin q)} {t₀ a b R : ℝ}
    (hM : IsMarchaudMap 𝓕)
    (hf₁_cont : Continuous (Function.uncurry f₁))
    (hu_cont : ContinuousOn u (Set.Ici t₀))
    (hx₁_cont : ContinuousOn x₁ (Set.Ici t₀))
    (ha : t₀ ≤ a) (hab : a < b) (hR_pos : 0 < R)
    (y₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ M ≥ 0,
      (∀ t ∈ Set.Icc a b, ∀ z,
        ∀ v ∈ lureReducedObserverField A₁₁ A₁₂ A₂₁ A₂₂ B₁ B₂ C₁ C₂ 𝓕 f₁ K u x₁ t
          (radialRetractRO R z), ‖v‖ ≤ M) ∧
      ∃ zT : ℝ → EuclideanSpace ℝ (Fin d), zT a = y₀ ∧
        IsNonautDiffInclusionSolOn
          (fun t z ↦ lureReducedObserverField A₁₁ A₁₂ A₂₁ A₂₂ B₁ B₂ C₁ C₂ 𝓕 f₁ K u x₁ t
            (radialRetractRO R z)) a b zT := by
  let retr := radialRetractRO (E := EuclideanSpace ℝ (Fin d)) R
  have hretr_norm : ∀ z, ‖retr z‖ ≤ R := norm_radialRetractRO_le hR_pos
  have hclosed := isClosed_lureReducedObserver_graph A₁₁ A₁₂ A₂₁ A₂₂ B₁ B₂ C₁ C₂ hM hf₁_cont K
    (b := b) ha hu_cont hx₁_cont hR_pos
  obtain ⟨Mu, _, hMu⟩ := continuous_eval_on_compact_ro hu_cont (T := b)
  obtain ⟨Mx₁, hMx₁_nn, hMx₁⟩ := continuous_eval_on_compact_ro hx₁_cont (T := b)
  let R_arg : ℝ := ‖euclideanCLM C₂‖ * R + ‖euclideanCLM (C₁ - C₂ * K)‖ * Mx₁
  obtain ⟨MF, hMF_nn, hMF⟩ := hM.isLocallyBounded.exists_bound_on_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) R_arg)
  let R_x : ℝ := Mx₁ + (R + ‖euclideanCLM K‖ * Mx₁)
  have hK_zu : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin (q + d))) R_x ×ˢ
      closedBall (0 : EuclideanSpace ℝ (Fin r)) Mu) :=
    (isCompact_closedBall 0 R_x).prod (isCompact_closedBall 0 Mu)
  obtain ⟨Mf₁_r, hMf₁_r⟩ := (hK_zu.image hf₁_cont.norm).bddAbove
  let Mf₁ := max 0 Mf₁_r
  have hMf₁_nn : 0 ≤ Mf₁ := le_max_left 0 Mf₁_r
  let M : ℝ := ‖euclideanCLM (A₂₂ + K * A₁₂)‖ * R + ‖euclideanCLM (B₂ + K * B₁)‖ * MF +
    ‖euclideanCLM ((A₂₁ + K * A₁₁) - (A₂₂ + K * A₁₂) * K)‖ * Mx₁ +
    ‖euclideanCLM (blockColsFin K (1 : Matrix (Fin d) (Fin d) ℝ))‖ * Mf₁
  have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
  have hv_bdd : ∀ t ∈ Set.Icc a b, ∀ z,
      ∀ v ∈ lureReducedObserverField A₁₁ A₁₂ A₂₁ A₂₂ B₁ B₂ C₁ C₂ 𝓕 f₁ K u x₁ t (retr z),
      ‖v‖ ≤ M := by
    intro t ht z v hv_mem
    obtain ⟨ωTilde, hωT, hv⟩ := mem_lureReducedObserverField_iff.mp hv_mem
    subst hv
    let w := retr z
    have ht0b : t ∈ Set.Icc t₀ b := ⟨ha.trans ht.1, ht.2⟩
    have hw : ‖w‖ ≤ R := hretr_norm z
    have harg : ‖euclideanCLM C₂ w + euclideanCLM (C₁ - C₂ * K) (x₁ t)‖ ≤ R_arg := by
      have h1 := norm_add_le (euclideanCLM C₂ w) (euclideanCLM (C₁ - C₂ * K) (x₁ t))
      have h2 := ((euclideanCLM C₂).le_opNorm w).trans
        (mul_le_mul_of_nonneg_left hw (norm_nonneg _))
      have h3 := ((euclideanCLM (C₁ - C₂ * K)).le_opNorm (x₁ t)).trans
        (mul_le_mul_of_nonneg_left (hMx₁ t ht0b) (norm_nonneg _))
      dsimp only [R_arg]; linarith
    have hω : ‖ωTilde‖ ≤ MF := by
      simpa [norm_neg] using hMF _ (by simpa [mem_closedBall, dist_zero_right] using harg)
        (-ωTilde) (Set.mem_neg.mp hωT)
    have hst_norm : ‖finAddVec (x₁ t) (w - euclideanCLM K (x₁ t))‖ ≤ R_x := by
      have hsplit : ‖finAddVec (x₁ t) (w - euclideanCLM K (x₁ t))‖ ≤
          ‖x₁ t‖ + ‖w - euclideanCLM K (x₁ t)‖ := by
        calc ‖finAddVec (x₁ t) (w - euclideanCLM K (x₁ t))‖
            = ‖finAddVec (x₁ t) 0 + finAddVec 0 (w - euclideanCLM K (x₁ t))‖ := by
              rw [finAddVec_add, add_zero, zero_add]
          _ ≤ ‖finAddVec (x₁ t) 0‖ + ‖finAddVec 0 (w - euclideanCLM K (x₁ t))‖ :=
              norm_add_le _ _
          _ = ‖x₁ t‖ + ‖w - euclideanCLM K (x₁ t)‖ := by
              rw [norm_finAddVec_zero_right, norm_finAddVec_zero_left]
      have hsub : ‖w - euclideanCLM K (x₁ t)‖ ≤ R + ‖euclideanCLM K‖ * Mx₁ := by
        have h1 := norm_sub_le w (euclideanCLM K (x₁ t))
        have h2 := ((euclideanCLM K).le_opNorm (x₁ t)).trans
          (mul_le_mul_of_nonneg_left (hMx₁ t ht0b) (norm_nonneg _))
        linarith
      have hx₁t := hMx₁ t ht0b
      dsimp only [R_x]; linarith
    have hwu : (finAddVec (x₁ t) (w - euclideanCLM K (x₁ t)), u t) ∈
        closedBall 0 R_x ×ˢ closedBall 0 Mu := by
      simp [mem_closedBall, dist_zero_right, hst_norm, hMu t ht0b]
    have hf₁_le : ‖f₁ (finAddVec (x₁ t) (w - euclideanCLM K (x₁ t))) (u t)‖ ≤ Mf₁ :=
      (hMf₁_r ⟨_, hwu, rfl⟩).trans (le_max_right _ _)
    have htri1 := norm_add_le
      (euclideanCLM (A₂₂ + K * A₁₂) w + euclideanCLM (B₂ + K * B₁) ωTilde +
        (euclideanCLM ((A₂₁ + K * A₁₁) - (A₂₂ + K * A₁₂) * K)) (x₁ t))
      (euclideanCLM (blockColsFin K 1)
        (f₁ (finAddVec (x₁ t) (w - euclideanCLM K (x₁ t))) (u t)))
    have htri2 := norm_add_le
      (euclideanCLM (A₂₂ + K * A₁₂) w + euclideanCLM (B₂ + K * B₁) ωTilde)
      ((euclideanCLM ((A₂₁ + K * A₁₁) - (A₂₂ + K * A₁₂) * K)) (x₁ t))
    have htri3 := norm_add_le
      (euclideanCLM (A₂₂ + K * A₁₂) w) (euclideanCLM (B₂ + K * B₁) ωTilde)
    have hAn := ((euclideanCLM (A₂₂ + K * A₁₂)).le_opNorm w).trans
      (mul_le_mul_of_nonneg_left hw (norm_nonneg _))
    have hBn := ((euclideanCLM (B₂ + K * B₁)).le_opNorm ωTilde).trans
      (mul_le_mul_of_nonneg_left hω (norm_nonneg _))
    have hAxn := ((euclideanCLM ((A₂₁ + K * A₁₁) - (A₂₂ + K * A₁₂) * K)).le_opNorm (x₁ t)).trans
      (mul_le_mul_of_nonneg_left (hMx₁ t ht0b) (norm_nonneg _))
    have hKn := ((euclideanCLM (blockColsFin K (1 : Matrix (Fin d) (Fin d) ℝ))).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hf₁_le (norm_nonneg _))
    dsimp only [M, w] at *; linarith
  obtain ⟨zT, hzT_a, hzT_sol⟩ := exists_isNonautDiffInclusionSolOn_of_linear_growth hab hM_nn le_rfl
    (fun t _ z ↦ lureReducedObserverField_nonempty A₁₁ A₁₂ A₂₁ A₂₂ B₁ B₂ C₁ C₂ hM f₁ K u x₁ t
      (retr z))
    (fun t _ z ↦ lureReducedObserverField_convex A₁₁ A₁₂ A₂₁ A₂₂ B₁ B₂ C₁ C₂ hM f₁ K u x₁ t
      (retr z))
    hclosed (fun t ht z v hv ↦ by simpa only [zero_mul, add_zero] using hv_bdd t ht z v hv) y₀
  exact ⟨M, hM_nn, hv_bdd, zT, hzT_a, hzT_sol⟩

/-- **Local forward Filippov existence for the reduced-order observer** on `[t₀, t₀ + δ]`
(`0 < δ`) from any initial state `zTilde₀` under `IsLureFeedbackAssump1 𝓕` and continuity of
`f₁, u, x₁`, without any growth condition on `𝓕` (Eq. (23)). -/
theorem exists_local_isLureReducedObserverSolOn {q d m r : ℕ}
    {A₁₁ : Matrix (Fin q) (Fin q) ℝ} {A₁₂ : Matrix (Fin q) (Fin d) ℝ}
    {A₂₁ : Matrix (Fin d) (Fin q) ℝ} {A₂₂ : Matrix (Fin d) (Fin d) ℝ}
    {B₁ : Matrix (Fin q) (Fin m) ℝ} {B₂ : Matrix (Fin d) (Fin m) ℝ}
    {C₁ : Matrix (Fin m) (Fin q) ℝ} {C₂ : Matrix (Fin m) (Fin d) ℝ}
    {𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))}
    {f₁ : EuclideanSpace ℝ (Fin (q + d)) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin (q + d))}
    {K : Matrix (Fin d) (Fin q) ℝ} {u : ℝ → EuclideanSpace ℝ (Fin r)}
    {x₁ : ℝ → EuclideanSpace ℝ (Fin q)} {t₀ : ℝ}
    (hA1 : IsLureFeedbackAssump1 𝓕)
    (hf₁_cont : Continuous (Function.uncurry f₁))
    (hu_cont : ContinuousOn u (Set.Ici t₀))
    (hx₁_cont : ContinuousOn x₁ (Set.Ici t₀))
    (zTilde₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ δ > 0, ∃ zTilde : ℝ → EuclideanSpace ℝ (Fin d), zTilde t₀ = zTilde₀ ∧
      IsNonautDiffInclusionSolOn
        (lureReducedObserverField A₁₁ A₁₂ A₂₁ A₂₂ B₁ B₂ C₁ C₂ 𝓕 f₁ K u x₁)
        t₀ (t₀ + δ) zTilde := by
  let R : ℝ := ‖zTilde₀‖ + 1
  have hR_pos : 0 < R := by positivity
  obtain ⟨M, hM_nn, hv_bdd, zT, hzT0, hzT_retr⟩ :=
    exists_retracted_reducedObserver_solOn (A₁₁ := A₁₁) (A₁₂ := A₁₂) (A₂₁ := A₂₁) (A₂₂ := A₂₂)
      (B₁ := B₁) (B₂ := B₂) (C₁ := C₁) (C₂ := C₂) (K := K)
      hA1.isMarchaudMap hf₁_cont hu_cont hx₁_cont le_rfl (by linarith : t₀ < t₀ + 1) hR_pos
      zTilde₀
  let δ : ℝ := min 1 (1 / (M + 1))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ_le_one : δ ≤ 1 := min_le_left 1 _
  have hδ_mul_M : δ * M ≤ 1 := by
    calc δ * M ≤ (1 / (M + 1)) * M := mul_le_mul_of_nonneg_right (min_le_right 1 _) hM_nn
      _ ≤ 1 := by rw [one_div, inv_mul_le_iff₀ (by linarith)]; linarith
  have hzT_sub : IsNonautDiffInclusionSolOn
      (fun t z ↦ lureReducedObserverField A₁₁ A₁₂ A₂₁ A₂₂ B₁ B₂ C₁ C₂ 𝓕 f₁ K u x₁ t
        (radialRetractRO R z))
      t₀ (t₀ + δ) zT :=
    hzT_retr.mono le_rfl (by linarith) (by linarith)
  have hstay : ∀ t ∈ Set.Icc t₀ (t₀ + δ), ‖zT t‖ ≤ R := by
    obtain ⟨v, hv, hrep, hae⟩ := hzT_sub
    intro t ht
    have hsub : Set.uIcc t₀ t ⊆ Set.uIcc t₀ (t₀ + δ) := by
      rw [uIcc_of_le ht.1, uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc_right ht.2
    have hv_sub : IntervalIntegrable v volume t₀ t := hv.mono_set hsub
    have hv_norm : ∀ᵐ s ∂(volume.restrict (Set.Icc t₀ t)), ‖v s‖ ≤ M := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc_right ht.2) hae,
        ae_restrict_mem measurableSet_Icc] with s hs hsmem
      exact hv_bdd s ⟨hsmem.1, hsmem.2.trans (ht.2.trans (by linarith))⟩ (zT s) (v s) hs
    have hint_le : ‖∫ s in t₀..t, v s‖ ≤ M * (t - t₀) := by
      calc ‖∫ s in t₀..t, v s‖
          ≤ ∫ s in t₀..t, ‖v s‖ := intervalIntegral.norm_integral_le_integral_norm ht.1
        _ ≤ ∫ _s in t₀..t, M := intervalIntegral.integral_mono_ae_restrict ht.1
              hv_sub.norm intervalIntegrable_const hv_norm
        _ = M * (t - t₀) := by
              rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    have htri := norm_add_le (zT t₀) (∫ s in t₀..t, v s)
    rw [← hrep t ht, hzT0] at htri
    have hMt : M * (t - t₀) ≤ M * δ :=
      mul_le_mul_of_nonneg_left (by linarith [ht.2]) hM_nn
    dsimp only [R]; linarith [mul_comm M δ]
  exact ⟨δ, hδ_pos, zT, hzT0,
    isNonautDiffInclusionSolOn_of_comp hzT_sub
      fun t ht ↦ radialRetractRO_eq_self hR_pos (hstay t ht)⟩

private lemma reducedObserver_lyapunov_deriv_le_on_Icc {q d m r l : ℕ}
    {A₁₁ : Matrix (Fin q) (Fin q) ℝ} {A₁₂ : Matrix (Fin q) (Fin d) ℝ}
    {A₂₁ : Matrix (Fin d) (Fin q) ℝ} {A₂₂ : Matrix (Fin d) (Fin d) ℝ}
    {B₁ : Matrix (Fin q) (Fin m) ℝ} {B₂ : Matrix (Fin d) (Fin m) ℝ}
    {C₁ : Matrix (Fin m) (Fin q) ℝ} {C₂ : Matrix (Fin m) (Fin d) ℝ}
    {𝓕 : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))}
    {f₁ : EuclideanSpace ℝ (Fin (q + d)) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin (q + d))}
    {f₂ : EuclideanSpace ℝ (Fin (q + d)) → EuclideanSpace ℝ (Fin r) →
      Matrix (Fin (q + d)) (Fin l) ℝ}
    {L₁ L₂ ε a b : ℝ} {Q P₂₂ : Matrix (Fin d) (Fin d) ℝ} {P₂₁ : Matrix (Fin d) (Fin q) ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin r)} {x₁ : ℝ → EuclideanSpace ℝ (Fin q)}
    (hF1 : MonotoneOperator.IsSetMonotone 𝓕)
    (hLip : IsLureLipschitzAssump2 f₁ f₂ L₁ L₂)
    (hAssump : IsLureReducedObserverAssump4Prime A₁₂ A₂₂ B₁ B₂ C₂ f₂ L₁ ε Q P₂₂ P₂₁)
    (hab : a ≤ b) {z zTilde : ℝ → EuclideanSpace ℝ (Fin d)}
    (hz : IsNonautDiffInclusionSolOn
      (lureReducedObserverField A₁₁ A₁₂ A₂₁ A₂₂ B₁ B₂ C₁ C₂ 𝓕 f₁ (P₂₂⁻¹ * P₂₁) u x₁) a b z)
    (hzT : IsNonautDiffInclusionSolOn
      (lureReducedObserverField A₁₁ A₁₂ A₂₁ A₂₂ B₁ B₂ C₁ C₂ 𝓕 f₁ (P₂₂⁻¹ * P₂₁) u x₁)
      a b zTilde) :
    IsAbsolutelyContinuousOn
        (fun t ↦ inner ℝ (euclideanCLM Q (zTilde t - z t)) (zTilde t - z t)) a b ∧
      ∀ᵐ t ∂(volume.restrict (Set.Icc a b)),
        deriv (fun s ↦ inner ℝ (euclideanCLM Q (zTilde s - z s)) (zTilde s - z s)) t ≤
          -ε * ‖zTilde t - z t‖ ^ 2 := by
  have hQ := hAssump.posDef_Q
  have hQ_symm := hQ.isHermitian.isSymm
  obtain ⟨vz, hvz, hrep_z, hae_z⟩ := hz
  obtain ⟨vzT, hvzT, hrep_zT, hae_zT⟩ := hzT
  obtain ⟨_, _, hAC, hderiv⟩ := error_isAC_and_lyapunov_sub hQ_symm hab hvz hrep_z hvzT hrep_zT
  refine ⟨hAC, ?_⟩
  filter_upwards [hae_z, hae_zT, hderiv] with t htz htzT hdt
  rw [hdt.deriv]
  exact reducedObserver_lyapunov_dissipation hF1 hLip hAssump htzT htz

private lemma exists_reducedObserver_solOn_retracted_of_plantSol {q d m r l : ℕ} [NeZero d]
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
    {L₁ L₂ ε t₀ a b : ℝ} {Q P₂₂ : Matrix (Fin d) (Fin d) ℝ} {P₂₁ : Matrix (Fin d) (Fin q) ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin (q + d))}
    (hA1 : IsLureFeedbackAssump1 𝓕)
    (hA2 : IsLureLipschitzAssump2 f₁ f₂ L₁ L₂)
    (hA4' : IsLureReducedObserverAssump4Prime A₁₂ A₂₂ B₁ B₂ C₂ f₂ L₁ ε Q P₂₂ P₂₁)
    (hf₁_cont : Continuous (Function.uncurry f₁))
    (hu_cont : ContinuousOn u (Set.Ici t₀))
    (hx : IsLurePlantSolFrom (block2x2Fin A₁₁ A₁₂ A₂₁ A₂₂) (blockRowsFin B₁ B₂)
      (blockColsFin C₁ C₂) 𝓕 f₁ f₂ u θ t₀ x)
    (ha : t₀ ≤ a) (hab : a < b) (y₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ zT : ℝ → EuclideanSpace ℝ (Fin d), zT a = y₀ ∧
      IsNonautDiffInclusionSolOn
        (lureReducedObserverField A₁₁ A₁₂ A₂₁ A₂₂ B₁ B₂ C₁ C₂ 𝓕 f₁ (P₂₂⁻¹ * P₂₁) u
          (fun s ↦ finAddFst (x s))) a b zT := by
  let x₁ : ℝ → EuclideanSpace ℝ (Fin q) := fun s ↦ finAddFst (x s)
  let z : ℝ → EuclideanSpace ℝ (Fin d) :=
    fun s ↦ finAddSnd (x s) + euclideanCLM (P₂₂⁻¹ * P₂₁) (x₁ s)
  obtain ⟨hz, _⟩ := isLureReducedObserverSolFrom_transformed hA4'.isUnit_P22
    (isLureReducedObserverAssump4Prime_iff.mp hA4').2.2.2.2.2 hx
  have hx_cont : ContinuousOn x (Set.Ici t₀) := (isLurePlantSolFrom_iff.mp hx).1
  have hx₁_cont : ContinuousOn x₁ (Set.Ici t₀) := by
    let Lfst : EuclideanSpace ℝ (Fin (q + d)) →ₗ[ℝ] EuclideanSpace ℝ (Fin q) :=
      { toFun := finAddFst
        map_add' := finAddFst_add
        map_smul' := finAddFst_smul }
    exact Lfst.continuous_of_finiteDimensional.comp_continuousOn hx_cont
  have hz_cont : ContinuousOn z (Set.Ici t₀) := (isLureReducedObserverSolFrom_iff.mp hz).1
  obtain ⟨Mz, _, hMz⟩ := continuous_eval_on_compact_ro hz_cont (T := b)
  have hQ := hA4'.posDef_Q
  have hQ_symm := hQ.isHermitian.isSymm
  have hmin_pos : 0 < hQ_symm.minEigenvalue := hQ.isSymm_minEigenvalue_pos
  let V₀ : ℝ := inner ℝ (euclideanCLM Q (y₀ - z a)) (y₀ - z a)
  let Re : ℝ := Real.sqrt (V₀ / hQ_symm.minEigenvalue) + 1
  let R : ℝ := Mz + Re
  have hR_pos : 0 < R := by dsimp only [R, Re]; positivity
  have herr_of_V : ∀ {e : EuclideanSpace ℝ (Fin d)},
      inner ℝ (euclideanCLM Q e) e ≤ V₀ → ‖e‖ ≤ Re - 1 := fun {e} hle ↦ by
    have hlow := minEigenvalue_mul_norm_sq_le_inner hQ_symm e
    have hsq : ‖e‖ ^ 2 ≤ V₀ / hQ_symm.minEigenvalue := (le_div_iff₀ hmin_pos).mpr (by linarith)
    have hsq' := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg e)] at hsq'; dsimp only [Re]; linarith
  obtain ⟨_, _, _, zT, hzT_a, hzT_sol⟩ := exists_retracted_reducedObserver_solOn
    (A₁₁ := A₁₁) (A₁₂ := A₁₂) (A₂₁ := A₂₁) (A₂₂ := A₂₂)
    (B₁ := B₁) (B₂ := B₂) (C₁ := C₁) (C₂ := C₂) (K := P₂₂⁻¹ * P₂₁)
    hA1.isMarchaudMap hf₁_cont hu_cont hx₁_cont ha hab hR_pos y₀
  have hzT_cont : ContinuousOn zT (Set.Icc a b) :=
    hzT_sol.isAbsolutelyContinuousOn.continuousOn hab.le
  have hy0_lt_R : ‖y₀‖ < R := by
    have he0 : ‖y₀ - z a‖ ≤ Re - 1 := herr_of_V le_rfl
    have hza : ‖z a‖ ≤ Mz := hMz a ⟨ha, hab.le⟩
    have htri : ‖y₀‖ ≤ ‖y₀ - z a‖ + ‖z a‖ := by
      simpa only [sub_add_cancel] using norm_add_le (y₀ - z a) (z a)
    dsimp only [R]; linarith
  have hstay : ∀ t ∈ Set.Icc a b, ‖zT t‖ ≤ R := by
    by_contra hnot; push Not at hnot
    obtain ⟨t, ht, hgt⟩ := hnot
    obtain ⟨τ, hτ, hτ_gt, hτ_ge, hle_Icc⟩ := exists_first_hit_on_Icc hab.le hzT_cont.norm
      (hzT_a.symm ▸ hy0_lt_R) ⟨t, ht, hgt.le⟩
    have hzT_tau : IsNonautDiffInclusionSolOn
        (lureReducedObserverField A₁₁ A₁₂ A₂₁ A₂₂ B₁ B₂ C₁ C₂ 𝓕 f₁ (P₂₂⁻¹ * P₂₁) u x₁)
        a τ zT :=
      isNonautDiffInclusionSolOn_of_comp (hzT_sol.mono le_rfl hτ_gt.le hτ.2)
        fun s hs ↦ radialRetractRO_eq_self hR_pos (hle_Icc s hs)
    have hz_tau : IsNonautDiffInclusionSolOn
        (lureReducedObserverField A₁₁ A₁₂ A₂₁ A₂₂ B₁ B₂ C₁ C₂ 𝓕 f₁ (P₂₂⁻¹ * P₂₁) u x₁)
        a τ z :=
      ((isLureReducedObserverSolFrom_iff.mp hz).2 τ (ha.trans_lt hτ_gt)).mono ha hτ_gt.le le_rfl
    obtain ⟨hV_ac, hV_deriv⟩ :=
      reducedObserver_lyapunov_deriv_le_on_Icc hA1.isSetMonotone hA2 hA4' hτ_gt.le hz_tau hzT_tau
    have hV_nonpos : ∀ᵐ s ∂(volume.restrict (Set.Icc a τ)),
        deriv (fun r ↦ inner ℝ (euclideanCLM Q (zT r - z r)) (zT r - z r)) s ≤ 0 :=
      hV_deriv.mono fun s hs ↦ hs.trans (by
        nlinarith [(isLureReducedObserverAssump4Prime_iff.mp hA4').1, sq_nonneg ‖zT s - z s‖])
    have hV_tau_le : inner ℝ (euclideanCLM Q (zT τ - z τ)) (zT τ - z τ) ≤ V₀ := by
      have h1 := antitone_of_isAbsolutelyContinuousOn_ae_deriv_nonpos hτ_gt.le hV_ac hV_nonpos
      rwa [hzT_a] at h1
    have he_tau : ‖zT τ - z τ‖ ≤ Re - 1 := herr_of_V hV_tau_le
    have hz_tau_le : ‖z τ‖ ≤ Mz := hMz τ ⟨ha.trans hτ.1, hτ.2⟩
    have htri : ‖zT τ‖ ≤ ‖zT τ - z τ‖ + ‖z τ‖ := by
      simpa only [sub_add_cancel] using norm_add_le (zT τ - z τ) (z τ)
    dsimp only [R] at hτ_ge; linarith
  exact ⟨zT, hzT_a,
    isNonautDiffInclusionSolOn_of_comp hzT_sol
      fun t ht ↦ radialRetractRO_eq_self hR_pos (hstay t ht)⟩

private lemma exists_solFrom_of_unit_steps_ro {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : ℝ → E → Set E} {t₀ : ℝ}
    (hex_unit : ∀ (k : ℕ) (y : E), ∃ σ : ℝ → E,
      σ (t₀ + k) = y ∧ IsNonautDiffInclusionSolOn G (t₀ + k) (t₀ + (k + 1 : ℕ)) σ) (x₀ : E) :
    ∃ γ : ℝ → E, γ t₀ = x₀ ∧ IsNonautDiffInclusionSolFrom G t₀ γ := by
  classical
  let step : ℕ → ℝ → E := Nat.rec (hex_unit 0 x₀).choose fun k prev ↦
    let c := t₀ + (k + 1 : ℕ)
    fun t ↦ if t ≤ c then prev t else (hex_unit (k + 1) (prev c)).choose t
  have hstep_sol (N : ℕ) :
      step N t₀ = x₀ ∧ IsNonautDiffInclusionSolOn G t₀ (t₀ + (N + 1 : ℕ)) (step N) := by
    induction N with
    | zero =>
      refine ⟨?_, ?_⟩
      · change (hex_unit 0 x₀).choose t₀ = x₀
        simpa only [Nat.cast_zero, add_zero] using (hex_unit 0 x₀).choose_spec.1
      · change IsNonautDiffInclusionSolOn G t₀ (t₀ + (0 + 1 : ℕ)) (hex_unit 0 x₀).choose
        simpa only [Nat.cast_zero, add_zero] using (hex_unit 0 x₀).choose_spec.2
    | succ N ih =>
      exact ⟨by dsimp [step]; rw [ite_eq_left (by push_cast; linarith)]; exact ih.1,
        ih.2.concat (by push_cast; linarith) (by push_cast; linarith)
          (hex_unit (N + 1) _).choose_spec.2 (hex_unit (N + 1) _).choose_spec.1⟩
  have hstep_agree {N M : ℕ} (hNM : N ≤ M) :
      ∀ t ≤ t₀ + (N + 1 : ℕ), step M t = step N t := by
    induction hNM with
    | refl => exact fun _ _ ↦ rfl
    | @step m hNm ih =>
      intro t ht; dsimp [step]
      have hle_m : (N + 1 : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast Nat.add_le_add_right hNm 1
      rw [ite_eq_left (by push_cast; push_cast at ht; linarith)]; exact ih t ht
  let γ : ℝ → E := fun t ↦ step ⌊max 0 (t - t₀)⌋₊ t
  have hγ_eq (N : ℕ) {t : ℝ} (ht : t ∈ Set.Icc t₀ (t₀ + N + 1 / 2)) : γ t = step N t := by
    have hlt : max 0 (t - t₀) < (N + 1 : ℕ) :=
      max_lt (by positivity) (by push_cast; linarith [ht.2])
    have hle : ⌊max 0 (t - t₀)⌋₊ ≤ N :=
      Nat.lt_succ_iff.mp ((Nat.floor_lt (le_max_left _ _)).mpr hlt)
    have ht_le : t ≤ t₀ + (⌊max 0 (t - t₀)⌋₊ + 1 : ℕ) := by
      have h1 := Nat.lt_floor_add_one (max 0 (t - t₀))
      push_cast at h1 ⊢; linarith [le_max_right 0 (t - t₀)]
    exact (hstep_agree hle t ht_le).symm
  have hsol_all : ∀ T > t₀, IsNonautDiffInclusionSolOn G t₀ T γ := fun T hT ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt (T - t₀)
    obtain ⟨v, hv, hrep, hae⟩ := (hstep_sol N).2.mono le_rfl hT.le (by push_cast; linarith)
    refine ⟨v, hv, fun t ht ↦ ?_, ?_⟩
    · rw [hγ_eq (N + 1) ⟨ht.1, by push_cast; linarith [ht.2]⟩,
        hγ_eq (N + 1) ⟨le_rfl, by push_cast; linarith⟩]
      have h1 := hstep_agree (Nat.le_succ N) t (ht.2.trans (by push_cast; linarith))
      have h2 := hstep_agree (Nat.le_succ N) t₀ (by push_cast; linarith)
      rw [h1, h2]; exact hrep t ht
    · filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t ht htmem
      rw [hγ_eq (N + 1) ⟨htmem.1, by push_cast; linarith [htmem.2]⟩,
        hstep_agree (Nat.le_succ N) t (htmem.2.trans (by push_cast; linarith))]
      exact ht
  refine ⟨γ, (hγ_eq 0 ⟨le_rfl, by push_cast; linarith⟩).trans (hstep_sol 0).1,
    fun t ht ↦ ?_, hsol_all⟩
  exact ((hsol_all (t + 1) (by linarith [mem_Ici.mp ht])).isAbsolutelyContinuousOn.continuousOn
    (by linarith [mem_Ici.mp ht]) t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Set.Iio (t + 1), isOpen_Iio, by change t < t + 1; linarith,
        fun s ⟨hs1, hs2⟩ ↦ ⟨hs2, hs1.le⟩⟩)

/-- **Growth-free global forward existence for the reduced-order observer given any global plant
solution `x`.** Under `IsLureFeedbackAssump1 𝓕` (without linear growth on `𝓕`),
`IsLureLipschitzAssump2`, invertible `F_q`, `IsLureReducedObserverAssump4Prime`, and continuous
`f₁, u`, every initial state `zTilde₀` admits a global reduced-order observer trajectory `zTilde` on
`[t₀, ∞)` driven by `s ↦ F_q⁻¹ (y s)`. -/
theorem exists_isLureReducedObserverSolFrom_of_plantSol {q d m r l : ℕ}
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
    {t₀ : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin (q + d))}
    (hA1 : IsLureFeedbackAssump1 𝓕)
    (hA2 : IsLureLipschitzAssump2 f₁ f₂ L₁ L₂)
    (hFq : IsUnit F_q)
    (hA4' : IsLureReducedObserverAssump4Prime A₁₂ A₂₂ B₁ B₂ C₂ f₂ L₁ ε Q P₂₂ P₂₁)
    (hf₁_cont : Continuous (Function.uncurry f₁))
    (hu_cont : ContinuousOn u (Set.Ici t₀))
    (hx : IsLurePlantSolFrom (block2x2Fin A₁₁ A₁₂ A₂₁ A₂₂) (blockRowsFin B₁ B₂)
      (blockColsFin C₁ C₂) 𝓕 f₁ f₂ u θ t₀ x)
    (zTilde₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ zTilde : ℝ → EuclideanSpace ℝ (Fin d), zTilde t₀ = zTilde₀ ∧
      IsLureReducedObserverSolFrom A₁₁ A₁₂ A₂₁ A₂₂ B₁ B₂ C₁ C₂ 𝓕 f₁ (P₂₂⁻¹ * P₂₁) u
        (fun s ↦ (euclideanCLM F_q⁻¹) (lureOutput (blockColsFin F_q 0) x s)) t₀ zTilde := by
  have hx₁_eq :
      (fun s ↦ (euclideanCLM F_q⁻¹) (lureOutput (blockColsFin F_q 0) x s)) =
        fun s ↦ finAddFst (x s) :=
    funext fun s ↦ by rw [lureOutput_apply, inv_euclideanCLM_blockColsFin_zero hFq]
  rw [hx₁_eq]
  rcases eq_or_ne d 0 with rfl | hd
  · refine ⟨fun _ ↦ 0, Subsingleton.elim _ _, isLureReducedObserverSolFrom_iff.mpr
      ⟨continuousOn_const, fun T _ ↦ ⟨fun _ ↦ 0, intervalIntegrable_const,
        fun _ _ ↦ by simp, Eventually.of_forall fun t ↦ ?_⟩⟩⟩
    obtain ⟨v, hv⟩ := lureReducedObserverField_nonempty A₁₁ A₁₂ A₂₁ A₂₂ B₁ B₂ C₁ C₂
      hA1.isMarchaudMap f₁ (P₂₂⁻¹ * P₂₁) u (fun s ↦ finAddFst (x s)) t 0
    have hv0 : v = 0 := Subsingleton.elim v 0
    rwa [hv0] at hv
  · have : NeZero d := ⟨hd⟩
    obtain ⟨zTilde, hzT0, hzT⟩ := exists_solFrom_of_unit_steps_ro
      (G := lureReducedObserverField A₁₁ A₁₂ A₂₁ A₂₂ B₁ B₂ C₁ C₂ 𝓕 f₁ (P₂₂⁻¹ * P₂₁) u
        (fun s ↦ finAddFst (x s)))
      (t₀ := t₀)
      (fun k y₀ ↦ exists_reducedObserver_solOn_retracted_of_plantSol hA1 hA2 hA4' hf₁_cont hu_cont
        hx (by linarith) (by push_cast; linarith) y₀)
      zTilde₀
    exact ⟨zTilde, hzT0, isLureReducedObserverSolFrom_iff.mpr hzT⟩

end ReducedObserverExistence

end Papers.arxiv_2303_18052
