module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zishun Liu, Yongxin Chen, "Data-Driven
   Adversarial Online Control for Unknown Linear Systems", arXiv:2308.08138 (v1),
   https://arxiv.org/abs/2308.08138. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08138.Definitions

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# $L$-Step Hankel Representations and Unrolled Geometry

This module formalizes the block decomposition of the minimum-norm Hankel linear predictor, its
exact state-space identification on clean persistently exciting trajectories, Lemmas 2 and 3 of
the paper (the true and fictitious $(L - 1)$-step state-space representations), and the unrolled
geometric expansion along $(L - 1)$-step blocks:

1. **Hankel predictor block decomposition**: column-block projections `predictorH1`,
   `predictorH0`, and `predictorH2` of `hankelPredictor = [H_1 | H_0 | H_2]`, input window
   slice `uStepBlock`, and the block-action identity `hankelPredictor_mulVec_eq`.
2. **Exact block formulas and operator norm bounds**: invertibility of the stacked Hankel Gram
   matrix (`isUnit_hankelStackedUI_mul_transpose`), exact identification
   `H_2 = A^{L-1}`, `H_0 = 0`, `H_1 = [A^{L-2}B \cdots B]` (`hankelPredictor_blocks_eq`), and
   operator norm bounds `norm_predictorH2_le` and `norm_predictorH1_mulVec_le`.
3. **True and fictitious $(L - 1)$-step representations**: equivalence of the one-step noisy LTI
   dynamics with the $(L - 1)$-step predictor dynamics (`lStep_representation`, Lemma 2) and the
   fictitious-system representation induced by Algorithm 1 (`fictitious_lStep_representation`,
   Lemma 3).
4. **Unrolled $(L - 1)$-step expansion**: geometric-series unrolling `lStep_unroll` of any
   $(L - 1)$-step recurrence driven by a disturbance sequence.

All results are proved under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2308_08138

open Matrix Optimization
open scoped Matrix.Norms.L2Operator InnerProductSpace

/-! ### 1. Block Decomposition of the Hankel Predictor -/

section PredictorBlocks

/-- Input-history block $H_1 \in \mathbb{R}^{n \times (L - 1)m}$ consisting of the first
$(L - 1)m$ columns of `hankelPredictor`. -/
noncomputable def predictorH1 {m n : ℕ} (L N : ℕ) (hL : 0 < L)
    (u : ℕ → Fin m → ℝ) (x : ℕ → Fin n → ℝ) :
    Matrix (Fin n) (Fin (L - 1) × Fin m) ℝ :=
  Matrix.of fun r (p : Fin (L - 1) × Fin m) ↦
    hankelPredictor L N hL u x r
      (Sum.inl (⟨p.1.1, Nat.lt_of_lt_of_le p.1.2 (Nat.sub_le L 1)⟩, p.2))

@[simp, grind =]
lemma predictorH1_apply {m n : ℕ} (L N : ℕ) (hL : 0 < L)
    (u : ℕ → Fin m → ℝ) (x : ℕ → Fin n → ℝ) (r : Fin n) (p : Fin (L - 1) × Fin m) :
    predictorH1 L N hL u x r p =
      hankelPredictor L N hL u x r
        (Sum.inl (⟨p.1.1, Nat.lt_of_lt_of_le p.1.2 (Nat.sub_le L 1)⟩, p.2)) := rfl

/-- Current-step input block $H_0 \in \mathbb{R}^{n \times m}$ consisting of the $m$ columns of
`hankelPredictor` corresponding to time index $L - 1$. -/
noncomputable def predictorH0 {m n : ℕ} (L N : ℕ) (hL : 0 < L)
    (u : ℕ → Fin m → ℝ) (x : ℕ → Fin n → ℝ) :
    Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun r j ↦
    hankelPredictor L N hL u x r (Sum.inl (⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩, j))

@[simp, grind =]
lemma predictorH0_apply {m n : ℕ} (L N : ℕ) (hL : 0 < L)
    (u : ℕ → Fin m → ℝ) (x : ℕ → Fin n → ℝ) (r : Fin n) (j : Fin m) :
    predictorH0 L N hL u x r j =
      hankelPredictor L N hL u x r (Sum.inl (⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩, j)) := rfl

/-- Initial-state block $H_2 \in \mathbb{R}^{n \times n}$ consisting of the last $n$ columns of
`hankelPredictor`. -/
noncomputable def predictorH2 {m n : ℕ} (L N : ℕ) (hL : 0 < L)
    (u : ℕ → Fin m → ℝ) (x : ℕ → Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r c ↦ hankelPredictor L N hL u x r (Sum.inr c)

@[simp, grind =]
lemma predictorH2_apply {m n : ℕ} (L N : ℕ) (hL : 0 < L)
    (u : ℕ → Fin m → ℝ) (x : ℕ → Fin n → ℝ) (r c : Fin n) :
    predictorH2 L N hL u x r c = hankelPredictor L N hL u x r (Sum.inr c) := rfl

/-- Flattened $(L - 1)$-step input block $\mathbf{u}_{t, L-1} = (u_{t-L+2}, \dots, u_t)$ with
zero padding for negative indices. -/
def uStepBlock {m : ℕ} (L : ℕ) (u : ℕ → Fin m → ℝ) (t : ℕ) : Fin (L - 1) × Fin m → ℝ :=
  fun p ↦ histVec u (t + 1) (L - 1 - p.1.1) p.2

@[simp, grind =]
lemma uStepBlock_apply {m : ℕ} (L : ℕ) (u : ℕ → Fin m → ℝ) (t : ℕ)
    (p : Fin (L - 1) × Fin m) :
    uStepBlock L u t p = histVec u (t + 1) (L - 1 - p.1.1) p.2 := rfl

lemma uStepWindow_last_eq_zero {m : ℕ} (L : ℕ) (hL : 0 < L) (u : ℕ → Fin m → ℝ) (t : ℕ) :
    uStepWindow L u t ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ = 0 :=
  ite_eq_right_iff.mpr fun h ↦ by dsimp only at h; omega

lemma uStepWindow_slice_eq_uStepBlock {m : ℕ} (L : ℕ) (hL : 0 < L)
    (u : ℕ → Fin m → ℝ) (t : ℕ) :
    (fun p : Fin (L - 1) × Fin m ↦
      uStepWindow L u t ⟨p.1.1, Nat.lt_of_lt_of_le p.1.2 (Nat.sub_le L 1)⟩ p.2) =
      uStepBlock L u t := by
  ext p
  change (if p.1.1 + 1 < L then histVec u (t + 1) (L - 1 - p.1.1) else 0) p.2 =
    histVec u (t + 1) (L - 1 - p.1.1) p.2
  rw [ite_eq_left_iff.mpr fun h ↦ absurd (show p.1.1 + 1 < L by omega) h]

/-- Block-matrix action of `hankelPredictor = [H_1 | H_0 | H_2]` on a stacked predictor input
whose final control slot vanishes (`uWin (L - 1) = 0`). -/
theorem hankelPredictor_mulVec_eq {m n : ℕ} (L N : ℕ) (hL : 0 < L)
    (u : ℕ → Fin m → ℝ) (x : ℕ → Fin n → ℝ)
    (uWin : Fin L → Fin m → ℝ) (huLast : uWin ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ = 0)
    (xInit accWInit : Fin n → ℝ) :
    hankelPredictor L N hL u x *ᵥ stackedPredictorInput uWin xInit accWInit =
      predictorH1 L N hL u x *ᵥ
        (fun p : Fin (L - 1) × Fin m ↦
          uWin ⟨p.1.1, Nat.lt_of_lt_of_le p.1.2 (Nat.sub_le L 1)⟩ p.2) +
      predictorH2 L N hL u x *ᵥ (xInit - accWInit) := by
  change hankelPredictor L N hL u x *ᵥ Sum.elim (Function.uncurry uWin) (xInit - accWInit) = _
  ext r
  simp only [mulVec, dotProduct, Pi.add_apply, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, Function.uncurry_apply_pair,
    Fintype.sum_prod_type, predictorH1_apply, predictorH2_apply]
  congr 1
  let lastIdx : Fin L := ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ lastIdx)]
  have hlast :
      (∑ j : Fin m, hankelPredictor L N hL u x r (Sum.inl (lastIdx, j)) * uWin lastIdx j) = 0 := by
    simp [lastIdx, huLast]
  rw [hlast, zero_add]
  symm
  refine Finset.sum_bij
    (fun (k : Fin (L - 1)) _ ↦ (⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.sub_le L 1)⟩ : Fin L))
    (fun k _ ↦ Finset.mem_erase.mpr
      ⟨by intro h; have := congr_arg Fin.val h; dsimp [lastIdx] at this; omega,
       Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Fin.ext (congr_arg (Fin.val : Fin L → ℕ) h))
    (fun k hk ↦ ⟨⟨k.1, by
        have hne := (Finset.mem_erase.mp hk).1
        have hval : k.1 ≠ L - 1 := fun hv ↦ hne (Fin.ext hv)
        omega⟩, Finset.mem_univ _, by ext; rfl⟩)
    (fun _ _ ↦ rfl)

end PredictorBlocks

/-! ### 2. Exact Block Formulas and Operator Norm Bounds -/

section CleanPredictorBlocks

private lemma isUnit_mul_transpose_of_surjective_mulVec {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    (M : Matrix ι κ ℝ) (hsurj : Function.Surjective M.mulVec) :
    IsUnit (M * Mᵀ) := by
  have hinj : Function.Injective (Matrix.mulVecLin (M * Mᵀ)) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    change (M * Mᵀ) *ᵥ v = 0 at hv
    have hdot : (Mᵀ *ᵥ v) ⬝ᵥ (Mᵀ *ᵥ v) = 0 := by
      calc (Mᵀ *ᵥ v) ⬝ᵥ (Mᵀ *ᵥ v)
          = (v ᵥ* M) ⬝ᵥ (Mᵀ *ᵥ v) := by rw [mulVec_transpose]
        _ = v ⬝ᵥ (M *ᵥ (Mᵀ *ᵥ v)) := (dotProduct_mulVec v M (Mᵀ *ᵥ v)).symm
        _ = v ⬝ᵥ ((M * Mᵀ) *ᵥ v) := by rw [mulVec_mulVec]
        _ = v ⬝ᵥ 0 := by rw [hv]
        _ = 0 := dotProduct_zero v
    have hMt : Mᵀ *ᵥ v = 0 := by
      ext j
      have hsq : ∑ i : κ, (Mᵀ *ᵥ v) i * (Mᵀ *ᵥ v) i = 0 := hdot
      have hnonneg : ∀ i ∈ (Finset.univ : Finset κ), 0 ≤ (Mᵀ *ᵥ v) i * (Mᵀ *ᵥ v) i :=
        fun i _ ↦ mul_self_nonneg _
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsq j (Finset.mem_univ j)
      exact mul_self_eq_zero.mp h0
    have hvM : v ᵥ* M = 0 := by rwa [← mulVec_transpose]
    exact (surjective_mulVec_iff_forall_vecMul_eq_zero M).mp hsurj v hvM
  have hbij : Function.Bijective (Matrix.mulVecLin (M * Mᵀ)) :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let g : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) := LinearEquiv.ofBijective (Matrix.mulVecLin (M * Mᵀ)) hbij
  let B : Matrix ι ι ℝ := LinearMap.toMatrix' g.symm.toLinearMap
  have hMB : (M * Mᵀ) * B = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix']
    exact LinearMap.ext fun v ↦ g.apply_symm_apply v
  have hBM : B * (M * Mᵀ) = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix']
    exact LinearMap.ext fun v ↦ g.symm_apply_apply v
  exact ⟨⟨M * Mᵀ, B, hMB, hBM⟩, rfl⟩

/-- Under controllability of $(A, B)$ and persistence of excitation of order $L + 2n$, the
stacked Hankel Gram matrix $H_{ux} H_{ux}^\top$ is invertible. -/
theorem isUnit_hankelStackedUI_mul_transpose {n m L N : ℕ}
    {lti : LTIMatrices n m} {ρ : ℝ}
    (hab : IsControllableStable lti ρ) (hL : 1 ≤ L) (hN : L + 2 * n ≤ N)
    {uData : ℕ → Fin m → ℝ} {xData : ℕ → Fin n → ℝ}
    (hclean : IsCleanLTITrajectory lti.A lti.B N uData xData)
    (hpe : IsSeqPersistentlyExciting (L + 2 * n) N uData) :
    IsUnit (hankelStackedUI L N hL uData xData * (hankelStackedUI L N hL uData xData)ᵀ) := by
  have hpe1 : IsSeqPersistentlyExciting (L + Fintype.card (Fin n)) N uData := by
    rw [Fintype.card_fin]
    exact isPersistentlyExciting_of_le hpe (by omega)
  have hN1 : L + Fintype.card (Fin n) ≤ N := by rw [Fintype.card_fin]; omega
  have hsurj :=
    surjective_blockHankel_input_init_of_isControllable hab.1 hclean hL hN1 hpe1
  exact isUnit_mul_transpose_of_surjective_mulVec (hankelStackedUI L N hL uData xData) hsurj

/-- Exact identification of the three blocks of `hankelPredictor = [H_1 | H_0 | H_2]` on a
clean trajectory with persistently exciting inputs: $H_2 = A^{L-1}$, $H_0 = 0$, and
$H_1 = [A^{L-2}B \;\cdots\; B]$. -/
theorem hankelPredictor_blocks_eq {n m L N : ℕ}
    {lti : LTIMatrices n m} {ρ : ℝ}
    (hab : IsControllableStable lti ρ) (hL : 1 ≤ L) (hN : L + 2 * n ≤ N)
    {uData : ℕ → Fin m → ℝ} {xData : ℕ → Fin n → ℝ}
    (hclean : IsCleanLTITrajectory lti.A lti.B N uData xData)
    (hpe : IsSeqPersistentlyExciting (L + 2 * n) N uData) :
    IsUnit (hankelStackedUI L N hL uData xData * (hankelStackedUI L N hL uData xData)ᵀ) ∧
    predictorH2 L N hL uData xData = lti.A ^ (L - 1) ∧
    predictorH0 L N hL uData xData = 0 ∧
    predictorH1 L N hL uData xData =
      Matrix.of fun r (p : Fin (L - 1) × Fin m) ↦ (lti.A ^ (L - 2 - p.1.1) * lti.B) r p.2 := by
  have hGram := isUnit_hankelStackedUI_mul_transpose hab hL hN hclean hpe
  let M : Matrix (Fin n) (Fin L × Fin m ⊕ Fin n) ℝ :=
    Matrix.of fun r idx ↦
      match idx with
      | Sum.inl (k, j) => if k.1 < L - 1 then (lti.A ^ (L - 2 - k.1) * lti.B) r j else 0
      | Sum.inr c => (lti.A ^ (L - 1)) r c
  have hMHux :
      M * hankelStackedUI L N hL uData xData =
        blockHankelRow L N xData ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ := by
    ext r col
    dsimp only [M]
    simp only [Matrix.mul_apply, of_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
      hankelStackedUI_apply_inl, hankelStackedUI_apply_inr, blockHankelRow_apply]
    have hshift := hclean.eq_pow_add_sum_shift (j := col.1) (r := L - 1) (by omega)
    have hshift_r := congr_fun hshift r
    simp only [Pi.add_apply, mulVec, dotProduct, Finset.sum_apply] at hshift_r
    rw [hshift_r]
    rw [add_comm (∑ x, (lti.A ^ (L - 1)) r x * xData col.1 x)]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun k ↦
      ∑ j : Fin m,
        (if k < L - 1 then ∑ x, (lti.A ^ (L - 2 - k)) r x * lti.B x j else 0) *
          uData (col.1 + k) j)]
    conv_lhs => arg 1; rw [← Nat.sub_add_cancel hL]
    rw [Finset.sum_range_succ]
    have hlast :
        (∑ j : Fin m,
          (if L - 1 < L - 1 then
            ∑ x, (lti.A ^ (L - 2 - (L - 1))) r x * lti.B x j
          else 0) * uData (col.1 + (L - 1)) j) = 0 := by
      simp
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hklt : k < L - 1 := Finset.mem_range.mp hk
    simp only [Matrix.mul_apply, hklt, ↓reduceIte, show L - 1 - 1 - k = L - 2 - k by omega]
  have hpred : hankelPredictor L N hL uData xData = M := by
    calc hankelPredictor L N hL uData xData
        = (M * hankelStackedUI L N hL uData xData) *
            (hankelStackedUI L N hL uData xData)ᵀ *
            ((hankelStackedUI L N hL uData xData) *
              (hankelStackedUI L N hL uData xData)ᵀ)⁻¹ := by
          rw [hMHux]
          rfl
      _ = M := by
          rw [Matrix.mul_assoc M (hankelStackedUI L N hL uData xData),
            Matrix.mul_assoc M (hankelStackedUI L N hL uData xData * _),
            Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hGram),
            Matrix.mul_one]
  refine ⟨hGram, ?_, ?_, ?_⟩
  · ext r c
    simp [predictorH2, hpred, M]
  · ext r j
    simp [predictorH0, hpred, M]
  · ext r p
    simp [predictorH1, hpred, M]

/-- Operator norm bound $\|H_2\| \le \rho^{L - 1}$ under Assumption 1. -/
theorem norm_predictorH2_le {n m L N : ℕ}
    {lti : LTIMatrices n m} {ρ : ℝ}
    (hab : IsControllableStable lti ρ) (hL : 1 ≤ L) (hN : L + 2 * n ≤ N)
    {uData : ℕ → Fin m → ℝ} {xData : ℕ → Fin n → ℝ}
    (hclean : IsCleanLTITrajectory lti.A lti.B N uData xData)
    (hpe : IsSeqPersistentlyExciting (L + 2 * n) N uData) :
    ‖predictorH2 L N hL uData xData‖ ≤ ρ ^ (L - 1) := by
  rw [(hankelPredictor_blocks_eq hab hL hN hclean hpe).2.1]
  exact hab.2.norm_pow_le_one (L - 1)

/-- Uniform $\ell^2$-norm bound $\|H_1 \mathbf{u}\|_2 \le \frac{\|B\|}{1 - \rho} U$ whenever each
slice $\mathbf{u}_k \in \mathbb{R}^m$ satisfies $\|\mathbf{u}_k\|_2 \le U$. -/
theorem norm_predictorH1_mulVec_le_of_forall {n m L N : ℕ}
    {lti : LTIMatrices n m} {ρ : ℝ}
    (hab : IsControllableStable lti ρ) (hL : 1 ≤ L) (hN : L + 2 * n ≤ N)
    {uData : ℕ → Fin m → ℝ} {xData : ℕ → Fin n → ℝ}
    (hclean : IsCleanLTITrajectory lti.A lti.B N uData xData)
    (hpe : IsSeqPersistentlyExciting (L + 2 * n) N uData)
    (uBlock : Fin (L - 1) × Fin m → ℝ) {U : ℝ} (hU_nonneg : 0 ≤ U)
    (hU : ∀ k : Fin (L - 1), euclideanVecNorm (Function.curry uBlock k) ≤ U) :
    euclideanVecNorm (predictorH1 L N hL uData xData *ᵥ uBlock) ≤
      (‖lti.B‖ / (1 - ρ)) * U := by
  have hH1 := (hankelPredictor_blocks_eq hab hL hN hclean hpe).2.2.2
  have hvec :
      predictorH1 L N hL uData xData *ᵥ uBlock =
        ∑ k : Fin (L - 1), (lti.A ^ (L - 2 - k.1) * lti.B) *ᵥ Function.curry uBlock k := by
    ext r
    simp only [hH1, mulVec, dotProduct, of_apply, Fintype.sum_prod_type, Finset.sum_apply,
      Function.curry_apply]
  have hρ_pos : 0 < ρ := hab.2.rho_pos
  have hρ_lt : ρ < 1 := hab.2.rho_lt_one
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ_lt
  have hterm : ∀ k ∈ (Finset.univ : Finset (Fin (L - 1))),
      euclideanVecNorm ((lti.A ^ (L - 2 - k.1) * lti.B) *ᵥ Function.curry uBlock k) ≤
        (‖lti.B‖ * U) * ρ ^ (L - 2 - k.1) := by
    intro k _
    calc euclideanVecNorm ((lti.A ^ (L - 2 - k.1) * lti.B) *ᵥ Function.curry uBlock k)
        = euclideanVecNorm
            ((lti.A ^ (L - 2 - k.1)) *ᵥ (lti.B *ᵥ Function.curry uBlock k)) := by
          rw [mulVec_mulVec]
      _ ≤ ‖lti.A ^ (L - 2 - k.1)‖ * euclideanVecNorm (lti.B *ᵥ Function.curry uBlock k) :=
          euclideanVecNorm_mulVec_le _ _
      _ ≤ ‖lti.A ^ (L - 2 - k.1)‖ * (‖lti.B‖ * euclideanVecNorm (Function.curry uBlock k)) :=
          mul_le_mul_of_nonneg_left (euclideanVecNorm_mulVec_le _ _) (norm_nonneg _)
      _ ≤ ρ ^ (L - 2 - k.1) * (‖lti.B‖ * U) :=
          mul_le_mul (hab.2.norm_pow_le_one _)
            (mul_le_mul_of_nonneg_left (hU k) (norm_nonneg _))
            (mul_nonneg (norm_nonneg _) (euclideanVecNorm_nonneg _))
            (pow_nonneg (le_of_lt hρ_pos) _)
      _ = (‖lti.B‖ * U) * ρ ^ (L - 2 - k.1) := by ring
  have hgeom : (∑ k : Fin (L - 1), ρ ^ (L - 2 - k.1)) ≤ 1 / (1 - ρ) := by
    rcases Nat.eq_zero_or_pos (L - 1) with h0 | hpos
    · have hempty : IsEmpty (Fin (L - 1)) := by rw [h0]; exact Fin.isEmpty
      simp [le_of_lt hρ_lt]
    · have hbij :
          (∑ k : Fin (L - 1), ρ ^ (L - 2 - k.1)) = ∑ i ∈ Finset.range (L - 1), ρ ^ i := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Fintype.sum_bijective
          (fun k : Fin (L - 1) ↦ (⟨L - 2 - k.1, by omega⟩ : Fin (L - 1)))
          ⟨fun a b hab_eq ↦ by
            have := congr_arg Fin.val hab_eq
            dsimp at this
            ext; omega,
           fun i ↦ ⟨⟨L - 2 - i.1, by omega⟩, by ext; dsimp; omega⟩⟩ _ _ fun k ↦ rfl
      rw [hbij, geom_sum_eq (ne_of_lt hρ_lt)]
      have hpow : 0 ≤ ρ ^ (L - 1) := pow_nonneg (le_of_lt hρ_pos) (L - 1)
      rw [← neg_div_neg_eq, neg_sub, neg_sub]
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt h1ρ)
  calc euclideanVecNorm (predictorH1 L N hL uData xData *ᵥ uBlock)
      = euclideanVecNorm
          (∑ k : Fin (L - 1), (lti.A ^ (L - 2 - k.1) * lti.B) *ᵥ Function.curry uBlock k) := by
        rw [hvec]
    _ ≤ ∑ k : Fin (L - 1),
          euclideanVecNorm ((lti.A ^ (L - 2 - k.1) * lti.B) *ᵥ Function.curry uBlock k) :=
        euclideanVecNorm_sum_le _ _
    _ ≤ ∑ k : Fin (L - 1), (‖lti.B‖ * U) * ρ ^ (L - 2 - k.1) := Finset.sum_le_sum hterm
    _ = (‖lti.B‖ * U) * ∑ k : Fin (L - 1), ρ ^ (L - 2 - k.1) := (Finset.mul_sum _ _ _).symm
    _ ≤ (‖lti.B‖ * U) * (1 / (1 - ρ)) :=
        mul_le_mul_of_nonneg_left hgeom (mul_nonneg (norm_nonneg _) hU_nonneg)
    _ = (‖lti.B‖ / (1 - ρ)) * U := by ring

/-- Operator-style $\ell^2$-norm bound
$\|H_1 \mathbf{u}\|_2 \le \frac{\|B\|}{1 - \rho} \sup_k \|\mathbf{u}_k\|_2$. -/
theorem norm_predictorH1_mulVec_le {n m L N : ℕ}
    {lti : LTIMatrices n m} {ρ : ℝ}
    (hab : IsControllableStable lti ρ) (hL : 1 ≤ L) (hN : L + 2 * n ≤ N)
    {uData : ℕ → Fin m → ℝ} {xData : ℕ → Fin n → ℝ}
    (hclean : IsCleanLTITrajectory lti.A lti.B N uData xData)
    (hpe : IsSeqPersistentlyExciting (L + 2 * n) N uData)
    (uBlock : Fin (L - 1) × Fin m → ℝ) :
    euclideanVecNorm (predictorH1 L N hL uData xData *ᵥ uBlock) ≤
      (‖lti.B‖ / (1 - ρ)) *
        ⨆ k : Fin (L - 1), euclideanVecNorm (Function.curry uBlock k) := by
  have hbdd :
      BddAbove (Set.range fun k : Fin (L - 1) ↦ euclideanVecNorm (Function.curry uBlock k)) :=
    (Set.finite_range _).bddAbove
  have hnonneg : 0 ≤ ⨆ k : Fin (L - 1), euclideanVecNorm (Function.curry uBlock k) := by
    rcases isEmpty_or_nonempty (Fin (L - 1)) with hempty | ⟨⟨k0⟩⟩
    · simp
    · exact le_trans (euclideanVecNorm_nonneg _) (le_ciSup hbdd k0)
  exact norm_predictorH1_mulVec_le_of_forall hab hL hN hclean hpe uBlock hnonneg
    fun k ↦ le_ciSup hbdd k

end CleanPredictorBlocks

/-! ### 3. True and Fictitious $(L - 1)$-Step Representations (Lemmas 2 and 3) -/

section LStepRepresentations

private lemma trajectory_eq_noisyTrajectory {n m : ℕ} {lti : LTIMatrices n m}
    {u : ℕ → Fin m → ℝ} {x w : ℕ → Fin n → ℝ}
    (hx0 : x 0 = 0)
    (htraj : ∀ t : ℕ, x (t + 1) = lti.A *ᵥ x t + lti.B *ᵥ u t + w t) (t : ℕ) :
    x t = noisyTrajectory lti 0 u w t := by
  induction t with
  | zero => exact hx0
  | succ t ih => rw [htraj t, ih, noisyTrajectory_succ]

/-- Forward direction of Lemma 2: every zero-initialized noisy LTI trajectory satisfies the
$(L - 1)$-step predictor recurrence for all $t \in \mathbb{N}$ (assuming $1 \le L$). -/
theorem lStep_representation_of_trajectory {n m L N : ℕ}
    {lti : LTIMatrices n m} {ρ : ℝ}
    (hab : IsControllableStable lti ρ) (hL : 1 ≤ L) (hN : L + 2 * n ≤ N)
    {uData : ℕ → Fin m → ℝ} {xData : ℕ → Fin n → ℝ}
    (hclean : IsCleanLTITrajectory lti.A lti.B N uData xData)
    (hpe : IsSeqPersistentlyExciting (L + 2 * n) N uData)
    {u : ℕ → Fin m → ℝ} {x w : ℕ → Fin n → ℝ}
    (hx0 : x 0 = 0)
    (htraj : ∀ t : ℕ, x (t + 1) = lti.A *ᵥ x t + lti.B *ᵥ u t + w t) (t : ℕ) :
    x (t + 1) =
      predictorH2 L N hL uData xData *ᵥ histVec x (t + 1) (L - 1) +
      predictorH1 L N hL uData xData *ᵥ uStepBlock L u t +
      (accDisturbance lti.A w t -
        predictorH2 L N hL uData xData *ᵥ histVec (accDisturbance lti.A w) t (L - 1)) := by
  obtain ⟨_, hH2, _, hH1⟩ := hankelPredictor_blocks_eq hab hL hN hclean hpe
  rw [hH2, hH1]
  have hx_eq : ∀ s, x s = noisyTrajectory lti 0 u w s :=
    trajectory_eq_noisyTrajectory hx0 htraj
  have hH1_sum :
      (Matrix.of fun r (p : Fin (L - 1) × Fin m) ↦ (lti.A ^ (L - 2 - p.1.1) * lti.B) r p.2) *ᵥ
        uStepBlock L u t =
      ∑ k ∈ Finset.range (L - 1),
        (lti.A ^ (L - 2 - k) * lti.B) *ᵥ histVec u (t + 1) (L - 1 - k) := by
    ext r
    simp only [mulVec, dotProduct, of_apply, Fintype.sum_prod_type, Finset.sum_apply,
      uStepBlock_apply]
    exact Fin.sum_univ_eq_sum_range
      (fun k ↦ ∑ j : Fin m, (lti.A ^ (L - 2 - k) * lti.B) r j * histVec u (t + 1) (L - 1 - k) j)
      (L - 1)
  rw [hH1_sum, hx_eq (t + 1), noisyState_eq_cleanState_add_accDisturbance]
  by_cases ht : L - 1 < t + 1
  · have hx_hist :
        histVec x (t + 1) (L - 1) =
          controlTrajectory lti.A lti.B 0 u (t + 1 - (L - 1)) +
            accDisturbance lti.A w (t - (L - 1)) := by
      rw [histVec_of_le x (by omega), hx_eq (t + 1 - (L - 1)),
        show t + 1 - (L - 1) = (t - (L - 1)) + 1 by omega,
        noisyState_eq_cleanState_add_accDisturbance]
    have hw_hist :
        histVec (accDisturbance lti.A w) t (L - 1) =
          accDisturbance lti.A w (t - (L - 1)) :=
      histVec_of_le (accDisturbance lti.A w) (by omega)
    have hclean_shift :=
      (isCleanLTITrajectory_controlTrajectory lti.A lti.B (t + 2) 0 u).eq_pow_add_sum_shift
        (j := t + 1 - (L - 1)) (r := L - 1) (by omega)
    rw [show t + 1 - (L - 1) + (L - 1) = t + 1 by omega] at hclean_shift
    rw [hx_hist, hw_hist, hclean_shift, mulVec_add]
    have hu_match :
        (∑ k ∈ Finset.range (L - 1),
          (lti.A ^ (L - 2 - k) * lti.B) *ᵥ histVec u (t + 1) (L - 1 - k)) =
        ∑ s ∈ Finset.range (L - 1),
          (lti.A ^ ((L - 1) - 1 - s) * lti.B) *ᵥ u (t + 1 - (L - 1) + s) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hklt : k < L - 1 := Finset.mem_range.mp hk
      rw [histVec_of_le u (by omega), show L - 1 - 1 - k = L - 2 - k by omega]
      congr 2
      omega
    rw [hu_match]
    abel
  · have htle : t + 1 ≤ L - 1 := Nat.not_lt.mp ht
    have hx_hist : histVec x (t + 1) (L - 1) = 0 := by
      by_cases hteq : t + 1 = L - 1
      · rw [histVec_of_le x (by omega), show t + 1 - (L - 1) = 0 by omega, hx0]
      · rw [histVec_of_lt x (by omega)]
    rw [hx_hist, histVec_of_lt (accDisturbance lti.A w) (by omega),
      mulVec_zero, sub_zero, zero_add, controlTrajectory_eq_pow_add_sum,
      mulVec_zero, zero_add]
    have hu_split :
        (∑ k ∈ Finset.range (L - 1),
          (lti.A ^ (L - 2 - k) * lti.B) *ᵥ histVec u (t + 1) (L - 1 - k)) =
        ∑ i ∈ Finset.range (t + 1), (lti.A ^ (t - i) * lti.B) *ᵥ u i := by
      rw [← Finset.sum_subset
        (Finset.filter_subset (fun k ↦ L - 2 - t ≤ k) (Finset.range (L - 1)))]
      · refine Finset.sum_bij
          (fun k _ ↦ k - (L - 2 - t))
          (fun k hk ↦ by
            simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
            omega)
          (fun k₁ hk₁ k₂ hk₂ heq ↦ by
            simp only [Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
            omega)
          (fun i hi ↦ ⟨L - 2 - t + i, by
            simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
            omega, by omega⟩)
          (fun k hk ↦ by
            simp only [Finset.mem_filter, Finset.mem_range] at hk
            rw [histVec_of_le u (by omega), show L - 2 - k = t - (k - (L - 2 - t)) by omega]
            congr 2
            omega)
      · intro k hk hnot
        simp only [Finset.mem_filter, Finset.mem_range, not_and, not_le] at hk hnot
        rw [histVec_of_lt u (by omega), mulVec_zero]
    rw [hu_split]
    congr 1

/-- Lemma 2 (`\label{lemma: L-step}`): provided $x_0 = 0$ and $2 \le L$, the one-step noisy LTI
system $x_{t+1} = A x_t + B u_t + w_t$ is equivalent to the $(L - 1)$-step predictor
representation $x_{t+1} = H_2 x_{t-L+2} + H_1 \mathbf{u}_{t, L-1} + (\mathbf{w}_t - H_2
\mathbf{w}_{t-L+1})$. -/
theorem lStep_representation {n m L N : ℕ}
    {lti : LTIMatrices n m} {ρ : ℝ}
    (hab : IsControllableStable lti ρ) (hL : 0 < L) (hL2 : 2 ≤ L) (hN : L + 2 * n ≤ N)
    {uData : ℕ → Fin m → ℝ} {xData : ℕ → Fin n → ℝ}
    (hclean : IsCleanLTITrajectory lti.A lti.B N uData xData)
    (hpe : IsSeqPersistentlyExciting (L + 2 * n) N uData)
    (u : ℕ → Fin m → ℝ) (x w : ℕ → Fin n → ℝ) (hx0 : x 0 = 0) :
    (∀ t : ℕ, x (t + 1) = lti.A *ᵥ x t + lti.B *ᵥ u t + w t) ↔
    ∀ t : ℕ,
      x (t + 1) =
        predictorH2 L N hL uData xData *ᵥ histVec x (t + 1) (L - 1) +
        predictorH1 L N hL uData xData *ᵥ uStepBlock L u t +
        (accDisturbance lti.A w t -
          predictorH2 L N hL uData xData *ᵥ histVec (accDisturbance lti.A w) t (L - 1)) := by
  refine ⟨fun htraj t ↦ lStep_representation_of_trajectory hab hL hN hclean hpe hx0 htraj t, ?_⟩
  intro hlstep
  let y := noisyTrajectory lti 0 u w
  have hy_lstep : ∀ t : ℕ,
      y (t + 1) =
        predictorH2 L N hL uData xData *ᵥ histVec y (t + 1) (L - 1) +
        predictorH1 L N hL uData xData *ᵥ uStepBlock L u t +
        (accDisturbance lti.A w t -
          predictorH2 L N hL uData xData *ᵥ histVec (accDisturbance lti.A w) t (L - 1)) :=
    fun t ↦ lStep_representation_of_trajectory hab hL hN hclean hpe rfl
      (fun s ↦ noisyTrajectory_succ lti 0 u w s) t
  have hxy : ∀ s : ℕ, x s = y s := by
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      cases s with
      | zero => exact hx0
      | succ t =>
        have hhist : histVec x (t + 1) (L - 1) = histVec y (t + 1) (L - 1) := by
          by_cases ht : L - 1 ≤ t + 1
          · rw [histVec_of_le x ht, histVec_of_le y ht]
            exact ih (t + 1 - (L - 1)) (by omega)
          · have htlt : t + 1 < L - 1 := Nat.not_le.mp ht
            rw [histVec_of_lt x htlt, histVec_of_lt y htlt]
        rw [hlstep t, hy_lstep t, hhist]
  intro t
  rw [hxy (t + 1), hxy t]
  exact noisyTrajectory_succ lti 0 u w t

/-- Lemma 3 (`\label{lemma: simulation}`): whenever $\hat{\mathbf{w}}_t$ is generated by
Algorithm 1 (`accNoiseAlg`) using the estimated clean trajectory $(u^d, \hat{x}^d)$, the closed-loop
trajectory $(u_t, x_t)$ obeys the fictitious $(L - 1)$-step representation
$x_{t+1} = \hat{H}_2 x_{t-L+2} + \hat{H}_1 \mathbf{u}_{t, L-1} + (\hat{\mathbf{w}}_t -
\hat{H}_2 \hat{\mathbf{w}}_{t-L+1})$. -/
theorem fictitious_lStep_representation {m n L N : ℕ} (hL : 0 < L)
    (uData : ℕ → Fin m → ℝ) (xHatData : ℕ → Fin n → ℝ)
    (u : ℕ → Fin m → ℝ) (x wHat : ℕ → Fin n → ℝ) (t : ℕ)
    (hwHat : wHat t =
      accNoiseAlg L N hL uData xHatData (uStepWindow L u t)
        (histVec x (t + 1) (L - 1)) (x (t + 1)) (histVec wHat t (L - 1))) :
    x (t + 1) =
      predictorH2 L N hL uData xHatData *ᵥ histVec x (t + 1) (L - 1) +
      predictorH1 L N hL uData xHatData *ᵥ uStepBlock L u t +
      (wHat t - predictorH2 L N hL uData xHatData *ᵥ histVec wHat t (L - 1)) := by
  have hdecomp := hankelPredictor_mulVec_eq L N hL uData xHatData
    (uStepWindow L u t) (uStepWindow_last_eq_zero L hL u t)
    (histVec x (t + 1) (L - 1)) (histVec wHat t (L - 1))
  rw [uStepWindow_slice_eq_uStepBlock L hL u t] at hdecomp
  have hacc :
      wHat t =
        x (t + 1) -
          (predictorH1 L N hL uData xHatData *ᵥ uStepBlock L u t +
            predictorH2 L N hL uData xHatData *ᵥ
              (histVec x (t + 1) (L - 1) - histVec wHat t (L - 1))) := by
    rw [hwHat]
    exact congr_arg (x (t + 1) - ·) hdecomp
  rw [hacc, mulVec_sub]
  abel

end LStepRepresentations

/-! ### 4. Unrolled $(L - 1)$-Step Geometric Expansion -/

section UnrolledExpansion

/-- Zero-extended past sequence lookup returning $v(t - k)$ for $k \le t$ and $0$ for $t < k$. -/
def histBlock {α : Type*} [Zero α] (v : ℕ → α) (t k : ℕ) : α :=
  if k ≤ t then v (t - k) else 0

@[simp]
lemma histBlock_of_le {α : Type*} [Zero α] (v : ℕ → α) {t k : ℕ} (hk : k ≤ t) :
    histBlock v t k = v (t - k) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hk h

@[simp]
lemma histBlock_of_lt {α : Type*} [Zero α] (v : ℕ → α) {t k : ℕ} (ht : t < k) :
    histBlock v t k = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_le.mpr ht)

/-- Unrolled $(L - 1)$-step expansion: for $2 \le L$ and any sequence $(z_t)$ with $z_0 = 0$
satisfying $z_{t+1} = H_2 z_{t-L+2} + H_1 \mathbf{u}_{t, L-1} + (w_t - H_2 w_{t-L+1})$, we have
$z_{t+1} - w_t = \sum_{k=0}^{\lfloor (t+1)/(L-1) \rfloor} H_2^k H_1 \mathbf{u}_{t - k(L-1), L-1}$
with zero-extended past windows. -/
theorem lStep_unroll {m n L : ℕ} (hL2 : 2 ≤ L)
    (H₁ : Matrix (Fin n) (Fin (L - 1) × Fin m) ℝ)
    (H₂ : Matrix (Fin n) (Fin n) ℝ)
    (uBlock : ℕ → Fin (L - 1) × Fin m → ℝ)
    (z wSeq : ℕ → Fin n → ℝ) (hz0 : z 0 = 0)
    (hstep : ∀ t : ℕ,
      z (t + 1) =
        H₂ *ᵥ histVec z (t + 1) (L - 1) +
        H₁ *ᵥ uBlock t +
        (wSeq t - H₂ *ᵥ histVec wSeq t (L - 1)))
    (t : ℕ) :
    z (t + 1) - wSeq t =
      ∑ k ∈ Finset.range ((t + 1) / (L - 1) + 1),
        (H₂ ^ k) *ᵥ (H₁ *ᵥ histBlock uBlock t (k * (L - 1))) := by
  let d := L - 1
  have hd : 1 ≤ d := by omega
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases ht : d ≤ t
    · obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le' ht
      have hz_hist : histVec z (t' + d + 1) d = z (t' + 1) := by
        rw [histVec_of_le z (by omega)]
        congr 1
        omega
      have hw_hist : histVec wSeq (t' + d) d = wSeq t' := by
        rw [histVec_of_le wSeq (by omega)]
        congr 1
        omega
      have hrec :
          z (t' + d + 1) - wSeq (t' + d) =
            H₁ *ᵥ uBlock (t' + d) + H₂ *ᵥ (z (t' + 1) - wSeq t') := by
        rw [hstep (t' + d), hz_hist, hw_hist, mulVec_sub]
        abel
      have hdiv : (t' + d + 1) / d + 1 = ((t' + 1) / d + 1) + 1 := by
        rw [show t' + d + 1 = (t' + 1) + d by omega, Nat.add_div_right _ (by omega)]
      have hsum_mul :
          H₂ *ᵥ (∑ k ∈ Finset.range ((t' + 1) / d + 1),
            (H₂ ^ k) *ᵥ (H₁ *ᵥ histBlock uBlock t' (k * d))) =
          ∑ k ∈ Finset.range ((t' + 1) / d + 1),
            (H₂ ^ (k + 1)) *ᵥ (H₁ *ᵥ histBlock uBlock (t' + d) ((k + 1) * d)) := by
        rw [← mulVecLin_apply, map_sum H₂.mulVecLin]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hu_hist : histBlock uBlock (t' + d) ((k + 1) * d) = histBlock uBlock t' (k * d) := by
          rw [show (k + 1) * d = k * d + d by ring]
          by_cases hk : k * d ≤ t'
          · rw [histBlock_of_le uBlock (by omega), histBlock_of_le uBlock hk]
            congr 1
            omega
          · have hklt : t' < k * d := Nat.not_le.mp hk
            rw [histBlock_of_lt uBlock (by omega), histBlock_of_lt uBlock hklt]
        rw [hu_hist, pow_succ', mulVecLin_apply, mulVec_mulVec]
      rw [hrec, ih t' (by omega), hdiv, hsum_mul]
      conv_rhs => rw [Finset.sum_range_succ']
      rw [add_comm]
      simp only [d, Nat.zero_mul, histBlock_of_le uBlock (Nat.zero_le _), Nat.sub_zero, pow_zero,
        Matrix.one_mulVec]
    · have htlt : t < d := Nat.not_le.mp ht
      have hz_hist : histVec z (t + 1) d = 0 := by
        by_cases hteq : t + 1 = d
        · rw [histVec_of_le z (by omega), show t + 1 - d = 0 by omega, hz0]
        · rw [histVec_of_lt z (by omega)]
      have hw_hist : histVec wSeq t d = 0 := histVec_of_lt wSeq htlt
      have hrec : z (t + 1) - wSeq t = H₁ *ᵥ uBlock t := by
        rw [hstep t, hz_hist, hw_hist, mulVec_zero, sub_zero, zero_add]
        abel
      rw [hrec, ← Finset.sum_subset (Finset.singleton_subset_iff.mpr
        (Finset.mem_range.mpr (Nat.zero_lt_succ _)))]
      · simp
      · intro k hk hne
        have hkpos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (Finset.mem_singleton.not.mp hne)
        have hkd : t < k * d := by
          have : 1 * d ≤ k * d := Nat.mul_le_mul_right d hkpos
          omega
        rw [histBlock_of_lt uBlock hkd, mulVec_zero, mulVec_zero]

end UnrolledExpansion

end Papers.arxiv_2308_08138
