module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Pan, Yuxing Liu, Xiaoyu Wang, Tong
   Zhang, "Accelerated Convergence of Stochastic Heavy Ball Method under Anisotropic Gradient
   Noise", arXiv:2312.14567 (v2), https://arxiv.org/abs/2312.14567. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_14567.SpectralRadius

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Perturbation Monotonicity, Time-Varying Companion Products, and Stage Contraction

Formalization of non-commutative top-left stepsize perturbation monotonicity, Frobenius and
Euclidean `ℓ²` operator norm bounds on products `T_{t+k-1,j} ⋯ T_{t,j}` under non-increasing
stepsizes, and the stagewise contraction bound `‖(T'_{ℓ,j})^K‖ ≤ 1` in the complex-eigenvalue
regime.

## Main declarations

- `Papers.arxiv_2312_14567.topLeftPerturb` (`_def`, `momentumMatrix_add_topLeftPerturb`),
  `perturbProdLeft`, `frobenius_norm_perturbProdLeft_mono`,
  `frobenius_norm_prod_add_topLeftPerturb_le_pow`: top-left perturbation matrix and Frobenius norm
  monotonicity of perturbed companion products (`Matrix.Norms.Frobenius`).
- `Papers.arxiv_2312_14567.momentumProd` (`_def`, `_zero`, `_succ`, `_add`, `_const`),
  `momentumProdLeft`: right-to-left and left-to-right time-varying companion matrix products.
- `Papers.arxiv_2312_14567.frobenius_norm_momentumProd_le_pow`,
  `frobenius_norm_momentumProdLeft_le_pow`, `l2_opNorm_momentumProd_le_linear`,
  `l2_opNorm_momentumProd_le_inv_sqrt`, `l2_opNorm_momentumProd_le_min`,
  `l2_opNorm_momentumProdLeft_le_min`: matrix product norm bounds under non-increasing stepsizes.
- `Papers.arxiv_2312_14567.frobenius_norm_momentumMatrix_pow_stage_le_one`,
  `l2_opNorm_momentumMatrix_pow_stage_le_one`: stagewise power contraction bound `‖T^K‖ ≤ 1`.
- `Papers.arxiv_2312_14567.lem2_fails_without_one_add_beta_sub_eta_lam_nonneg`,
  `lem_matrix_main_fails_without_nonincreasing_lr`,
  `lem_stage_less_1_fails_without_eta_lam_le_one`: boundary counterexamples.

## Source correspondence

Anchored to `new_proof.tex`:
- `\label{lem:2}` / `\eqref{eq:lem_2}` (`new_proof.tex` lines 301–413):
  `topLeftPerturb`, `perturbProdLeft`, `frobenius_norm_perturbProdLeft_mono`,
  `frobenius_norm_prod_add_topLeftPerturb_le_pow`.
- `\label{lem:matrix_main}` / `\eqref{eq:lem_main}` (`new_proof.tex` lines 416–439):
  `momentumProd`, `momentumProdLeft`, `frobenius_norm_momentumProd_le_pow`,
  `frobenius_norm_momentumProdLeft_le_pow`, `l2_opNorm_momentumProd_le_linear`,
  `l2_opNorm_momentumProd_le_inv_sqrt`, `l2_opNorm_momentumProd_le_min`,
  `l2_opNorm_momentumProdLeft_le_min`.
- `\label{lem:stage_less_1}` / `\eqref{eq:lem_stage_less_1}` (`new_proof.tex` lines 557–584):
  `frobenius_norm_momentumMatrix_pow_stage_le_one`, `l2_opNorm_momentumMatrix_pow_stage_le_one`.

## Formalization Notes

Boundary-hypothesis clarifications logged in `README.md#formalization-notes`:
- Lemma 7 (`lem:2`, `new_proof.tex:301–319`): omits `0 ≤ β` and `0 ≤ 1 + β - η * lam` needed
  for nonnegative real eigenvalues and entrywise sign-alternation; see
  `lem2_fails_without_one_add_beta_sub_eta_lam_nonneg`.
- Lemma 8 (`lem:matrix_main`, `new_proof.tex:416–439`): inherits non-increasing stepsizes
  `η_{t+1} ≥ ⋯ ≥ η_{t+k} ≥ 0`, `η_{t+k} * lam ≤ 1`, and `Δ_{t+k} ≠ 0` from the Theorem 2 and
  Lemma 6 context (and its proof at line 428 inverts the sign of `(η_{t'} - η_t) * λ_j`); see
  `lem_matrix_main_fails_without_nonincreasing_lr`.
- Lemma 11 (`lem:stage_less_1`, `new_proof.tex:557–584`): inherits `κ ≥ 4`,
  `β = (1 - 1 / √κ)^2`, `1 ≤ K ≤ T`, and `η'_\ell * λ_j ≤ 1` from Theorem 2; see
  `lem_stage_less_1_fails_without_eta_lam_le_one`.
-/

public section

namespace Papers.arxiv_2312_14567

open Optimization
open scoped Matrix Matrix.Norms.L2Operator

/-! ### 1. Top-Left Perturbation Monotonicity -/

/-- The `2 × 2` rank-one top-left perturbation matrix `[[δ, 0], [0, 0]]`. -/
def topLeftPerturb (δ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => δ
    | _, _ => 0

/-- Definitional unfolding of `topLeftPerturb`. -/
theorem topLeftPerturb_def (δ : ℝ) :
    topLeftPerturb δ =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => δ
        | _, _ => 0 := by rfl

@[simp, grind =]
theorem topLeftPerturb_zero_zero (δ : ℝ) : topLeftPerturb δ 0 0 = δ := by rfl

@[simp, grind =]
theorem topLeftPerturb_zero_one (δ : ℝ) : topLeftPerturb δ 0 1 = 0 := by rfl

@[simp, grind =]
theorem topLeftPerturb_one_zero (δ : ℝ) : topLeftPerturb δ 1 0 = 0 := by rfl

@[simp, grind =]
theorem topLeftPerturb_one_one (δ : ℝ) : topLeftPerturb δ 1 1 = 0 := by rfl

/-- Adding `topLeftPerturb ((η - η') * lam)` shifts the stepsize of `heavyBallCompanion` from `η`
to `η'`. -/
theorem momentumMatrix_add_topLeftPerturb (η η' β lam : ℝ) :
    heavyBallCompanion η β lam + topLeftPerturb ((η - η') * lam) = heavyBallCompanion η' β lam := by
  rw [← Matrix.ext_iff, Fin.forall_fin_two]
  simp only [Fin.forall_fin_two, Matrix.add_apply, heavyBallCompanion_zero_zero,
    heavyBallCompanion_zero_one, heavyBallCompanion_one_zero, heavyBallCompanion_one_one,
    topLeftPerturb_zero_zero, topLeftPerturb_zero_one, topLeftPerturb_one_zero,
    topLeftPerturb_one_one]
  refine ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩

private lemma mul_topLeftPerturb_mul_apply (A B : Matrix (Fin 2) (Fin 2) ℝ) (δ : ℝ)
    (i j : Fin 2) :
    (A * topLeftPerturb δ * B) i j = δ * A i 0 * B 0 j := by
  simp only [Matrix.mul_apply, Fin.sum_univ_two, topLeftPerturb_zero_zero,
    topLeftPerturb_zero_one, topLeftPerturb_one_zero, topLeftPerturb_one_one]
  ring

private lemma momentumSeq_nonneg_of_real_eigs {η β lam : ℝ} (hβ : 0 ≤ β)
    (hΔ : 0 ≤ momentumDiscriminant η β lam) (ha : 0 ≤ 1 + β - η * lam) (m : ℕ) :
    0 ≤ momentumSeq η β lam m := by
  let a : ℝ := 1 + β - η * lam
  let s : ℝ := Real.sqrt (momentumDiscriminant η β lam)
  have hs2 : s ^ 2 = a ^ 2 - 4 * β := by
    dsimp [s, a]
    rw [Real.sq_sqrt hΔ, momentumDiscriminant_def]
  have hs_le_a : s ≤ a := (sq_le_sq₀ (Real.sqrt_nonneg _) ha).mp (by linarith)
  let γ₁ : ℝ := (a + s) / 2
  let γ₂ : ℝ := (a - s) / 2
  have hγ₁ : 0 ≤ γ₁ := by dsimp [γ₁]; linarith [Real.sqrt_nonneg (momentumDiscriminant η β lam)]
  have hγ₂ : 0 ≤ γ₂ := by dsimp [γ₂]; linarith
  have hsum : γ₁ + γ₂ = 1 + β - η * lam := by dsimp [γ₁, γ₂, a]; ring
  have hmul : γ₁ * γ₂ = β := by dsimp [γ₁, γ₂]; linear_combination -(1 / 4 : ℝ) * hs2
  have hrec : ∀ r : ℕ, momentumSeq η β lam (r + 1) = γ₁ * momentumSeq η β lam r + γ₂ ^ r := by
    intro r
    have hC := momentumSeq_succ_eq_of_roots_complex (η := η) (β := β) (lam := lam)
      (γ₁ := (γ₁ : ℂ)) (γ₂ := (γ₂ : ℂ)) (by exact_mod_cast hsum) (by exact_mod_cast hmul) r
    exact_mod_cast hC
  induction m with
  | zero => simp
  | succ m ih => rw [hrec m]; positivity

private lemma momentumMatrix_pow_col0_nonneg {η β lam : ℝ} (hβ : 0 ≤ β)
    (hΔ : 0 ≤ momentumDiscriminant η β lam) (ha : 0 ≤ 1 + β - η * lam) (r : ℕ) (i : Fin 2) :
    0 ≤ ((heavyBallCompanion η β lam) ^ r) i 0 := by
  cases r with
  | zero => fin_cases i <;> simp
  | succ m =>
    rcases momentumMatrix_pow_succ_entries η β lam m with ⟨e00, _, e10, _⟩
    fin_cases i
    · change 0 ≤ ((heavyBallCompanion η β lam) ^ (m + 1)) 0 0
      rw [e00]; exact momentumSeq_nonneg_of_real_eigs hβ hΔ ha (m + 2)
    · change 0 ≤ ((heavyBallCompanion η β lam) ^ (m + 1)) 1 0
      rw [e10]; exact momentumSeq_nonneg_of_real_eigs hβ hΔ ha (m + 1)

private lemma momentumMatrix_pow_zero_one_nonpos {η β lam : ℝ} (hβ : 0 ≤ β)
    (hΔ : 0 ≤ momentumDiscriminant η β lam) (ha : 0 ≤ 1 + β - η * lam) (r : ℕ) :
    ((heavyBallCompanion η β lam) ^ r) 0 1 ≤ 0 := by
  cases r with
  | zero => simp
  | succ m =>
    rcases momentumMatrix_pow_succ_entries η β lam m with ⟨_, e01, _, _⟩
    rw [e01]; nlinarith [momentumSeq_nonneg_of_real_eigs hβ hΔ ha (m + 1)]

private lemma momentumMatrix_pow_succ_col1_nonpos {η β lam : ℝ} (hβ : 0 ≤ β)
    (hΔ : 0 ≤ momentumDiscriminant η β lam) (ha : 0 ≤ 1 + β - η * lam) (m : ℕ) (i : Fin 2) :
    ((heavyBallCompanion η β lam) ^ (m + 1)) i 1 ≤ 0 := by
  rcases momentumMatrix_pow_succ_entries η β lam m with ⟨_, e01, _, e11⟩
  fin_cases i
  · change ((heavyBallCompanion η β lam) ^ (m + 1)) 0 1 ≤ 0
    rw [e01]; nlinarith [momentumSeq_nonneg_of_real_eigs hβ hΔ ha (m + 1)]
  · change ((heavyBallCompanion η β lam) ^ (m + 1)) 1 1 ≤ 0
    rw [e11]; nlinarith [momentumSeq_nonneg_of_real_eigs hβ hΔ ha m]

/-- Left-to-right ordered product `(T + Δ_0) * (T + Δ_1) * ... * (T + Δ_{k-1})` of top-left
perturbed matrices. -/
def perturbProdLeft (T : Matrix (Fin 2) (Fin 2) ℝ) (δ : ℕ → ℝ) : ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => 1
  | k + 1 => perturbProdLeft T δ k * (T + topLeftPerturb (δ k))

/-- Definitional unfolding of `perturbProdLeft`. -/
theorem perturbProdLeft_def (T : Matrix (Fin 2) (Fin 2) ℝ) (δ : ℕ → ℝ) (k : ℕ) :
    perturbProdLeft T δ k =
      match k with
      | 0 => 1
      | m + 1 => perturbProdLeft T δ m * (T + topLeftPerturb (δ m)) := by
  cases k <;> rfl

@[simp, grind =]
theorem perturbProdLeft_zero (T : Matrix (Fin 2) (Fin 2) ℝ) (δ : ℕ → ℝ) :
    perturbProdLeft T δ 0 = 1 := by rfl

@[simp, grind =]
theorem perturbProdLeft_succ (T : Matrix (Fin 2) (Fin 2) ℝ) (δ : ℕ → ℝ) (k : ℕ) :
    perturbProdLeft T δ (k + 1) = perturbProdLeft T δ k * (T + topLeftPerturb (δ k)) := by rfl

/-- For a constant perturbation `δ_i = δ_0`, `perturbProdLeft T δ k` reduces to
`(T + topLeftPerturb δ_0) ^ k`. -/
theorem perturbProdLeft_const (T : Matrix (Fin 2) (Fin 2) ℝ) {δ : ℕ → ℝ} {δ₀ : ℝ} {k : ℕ}
    (hδ : ∀ i < k, δ i = δ₀) :
    perturbProdLeft T δ k = (T + topLeftPerturb δ₀) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [perturbProdLeft_succ, ih (fun i hi ↦ hδ i (Nat.lt_succ_of_lt hi)),
      hδ k (Nat.lt_succ_self k), pow_succ]

private lemma perturbProdLeft_eq_pow_add_sum (T : Matrix (Fin 2) (Fin 2) ℝ) (δ : ℕ → ℝ) (k : ℕ) :
    perturbProdLeft T δ k =
      T ^ k + ∑ m ∈ Finset.range k,
        perturbProdLeft T δ m * topLeftPerturb (δ m) * T ^ (k - 1 - m) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmulT : perturbProdLeft T δ k * T =
        T ^ (k + 1) + ∑ m ∈ Finset.range k,
          perturbProdLeft T δ m * topLeftPerturb (δ m) * T ^ (k - 1 - m + 1) := by
      rw [ih, Matrix.add_mul, Finset.sum_mul, pow_succ]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Matrix.mul_assoc, ← pow_succ]
    rw [perturbProdLeft_succ, Matrix.mul_add, hmulT, Finset.sum_range_succ, add_assoc]
    have hlast : k + 1 - 1 - k = 0 := by omega
    rw [hlast, pow_zero, Matrix.mul_one]
    congr 2
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_lt : m < k := Finset.mem_range.mp hm
    have hexp : k - 1 - m + 1 = k + 1 - 1 - m := by omega
    rw [hexp]

private lemma perturbProdLeft_apply_eq (T : Matrix (Fin 2) (Fin 2) ℝ) (δ : ℕ → ℝ) (k : ℕ)
    (i j : Fin 2) :
    perturbProdLeft T δ k i j =
      (T ^ k) i j + ∑ m ∈ Finset.range k,
        δ m * perturbProdLeft T δ m i 0 * (T ^ (k - 1 - m)) 0 j := by
  rw [perturbProdLeft_eq_pow_add_sum, Matrix.add_apply, Matrix.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  exact mul_topLeftPerturb_mul_apply (perturbProdLeft T δ m) (T ^ (k - 1 - m)) (δ m) i j

private lemma perturbProdLeft_col0_mono {η β lam : ℝ} (hβ : 0 ≤ β)
    (hΔ : 0 ≤ momentumDiscriminant η β lam) (ha : 0 ≤ 1 + β - η * lam)
    {δ δ' : ℕ → ℝ} (k : ℕ) (hδ0 : ∀ m < k, 0 ≤ δ m) (hδle : ∀ m < k, δ m ≤ δ' m) (i : Fin 2) :
    0 ≤ perturbProdLeft (heavyBallCompanion η β lam) δ k i 0 ∧
      perturbProdLeft (heavyBallCompanion η β lam) δ k i 0 ≤
        perturbProdLeft (heavyBallCompanion η β lam) δ' k i 0 := by
  let T := heavyBallCompanion η β lam
  induction k using Nat.strongRecOn generalizing i with
  | ind k ih =>
    rw [perturbProdLeft_apply_eq T δ k i 0, perturbProdLeft_apply_eq T δ' k i 0]
    have hTk0 : 0 ≤ (T ^ k) i 0 := momentumMatrix_pow_col0_nonneg hβ hΔ ha k i
    refine ⟨add_nonneg hTk0 (Finset.sum_nonneg fun m hm ↦ ?_),
      add_le_add le_rfl (Finset.sum_le_sum fun m hm ↦ ?_)⟩
    · have hm_lt : m < k := Finset.mem_range.mp hm
      have hm_ih := (ih m hm_lt (fun r hr ↦ hδ0 r (hr.trans hm_lt))
        (fun r hr ↦ hδle r (hr.trans hm_lt)) i).1
      have hT_nn := momentumMatrix_pow_col0_nonneg hβ hΔ ha (k - 1 - m) 0
      exact mul_nonneg (mul_nonneg (hδ0 m hm_lt) hm_ih) hT_nn
    · have hm_lt : m < k := Finset.mem_range.mp hm
      rcases ih m hm_lt (fun r hr ↦ hδ0 r (hr.trans hm_lt))
        (fun r hr ↦ hδle r (hr.trans hm_lt)) i with ⟨hm_nn, hm_le⟩
      have hT_nn := momentumMatrix_pow_col0_nonneg hβ hΔ ha (k - 1 - m) 0
      have hmul1 : δ m * perturbProdLeft T δ m i 0 ≤ δ' m * perturbProdLeft T δ' m i 0 :=
        mul_le_mul (hδle m hm_lt) hm_le hm_nn ((hδ0 m hm_lt).trans (hδle m hm_lt))
      exact mul_le_mul_of_nonneg_right hmul1 hT_nn

private lemma perturbProdLeft_col1_mono {η β lam : ℝ} (hβ : 0 ≤ β)
    (hΔ : 0 ≤ momentumDiscriminant η β lam) (ha : 0 ≤ 1 + β - η * lam)
    {δ δ' : ℕ → ℝ} (m : ℕ) (hδ0 : ∀ r < m + 1, 0 ≤ δ r) (hδle : ∀ r < m + 1, δ r ≤ δ' r)
    (i : Fin 2) :
    0 ≤ -perturbProdLeft (heavyBallCompanion η β lam) δ (m + 1) i 1 ∧
      -perturbProdLeft (heavyBallCompanion η β lam) δ (m + 1) i 1 ≤
        -perturbProdLeft (heavyBallCompanion η β lam) δ' (m + 1) i 1 := by
  let T := heavyBallCompanion η β lam
  rw [perturbProdLeft_apply_eq T δ (m + 1) i 1, perturbProdLeft_apply_eq T δ' (m + 1) i 1,
    neg_add, neg_add, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
  have hTk1 : 0 ≤ -(T ^ (m + 1)) i 1 :=
    neg_nonneg.mpr (momentumMatrix_pow_succ_col1_nonpos hβ hΔ ha m i)
  refine ⟨add_nonneg hTk1 (Finset.sum_nonneg fun r hr ↦ ?_),
    add_le_add le_rfl (Finset.sum_le_sum fun r hr ↦ ?_)⟩
  · have hr_lt : r < m + 1 := Finset.mem_range.mp hr
    have hr_nn := (perturbProdLeft_col0_mono hβ hΔ ha r
      (fun j hj ↦ hδ0 j (hj.trans hr_lt)) (fun j hj ↦ hδle j (hj.trans hr_lt)) i).1
    have hT01 : 0 ≤ -(T ^ (m - r)) 0 1 :=
      neg_nonneg.mpr (momentumMatrix_pow_zero_one_nonpos hβ hΔ ha (m - r))
    have hrew : -(δ r * perturbProdLeft T δ r i 0 * (T ^ (m + 1 - 1 - r)) 0 1) =
        δ r * perturbProdLeft T δ r i 0 * (-(T ^ (m - r)) 0 1) := by
      have hsub : m + 1 - 1 - r = m - r := by omega
      rw [hsub]; ring
    rw [hrew]
    exact mul_nonneg (mul_nonneg (hδ0 r hr_lt) hr_nn) hT01
  · have hr_lt : r < m + 1 := Finset.mem_range.mp hr
    rcases perturbProdLeft_col0_mono hβ hΔ ha r
      (fun j hj ↦ hδ0 j (hj.trans hr_lt)) (fun j hj ↦ hδle j (hj.trans hr_lt)) i with
      ⟨hr_nn, hr_le⟩
    have hT01 : 0 ≤ -(T ^ (m - r)) 0 1 :=
      neg_nonneg.mpr (momentumMatrix_pow_zero_one_nonpos hβ hΔ ha (m - r))
    have hsub : m + 1 - 1 - r = m - r := by omega
    rw [hsub, ← mul_neg, ← mul_neg]
    have hmul1 : δ r * perturbProdLeft T δ r i 0 ≤ δ' r * perturbProdLeft T δ' r i 0 :=
      mul_le_mul (hδle r hr_lt) hr_le hr_nn ((hδ0 r hr_lt).trans (hδle r hr_lt))
    exact mul_le_mul_of_nonneg_right hmul1 hT01

open scoped Matrix.Norms.Frobenius in
/-- Frobenius norm monotonicity of `perturbProdLeft (heavyBallCompanion η β lam) δ k` under
entrywise nonnegative top-left perturbations `0 ≤ δ i ≤ δ' i` in the real-eigenvalue regime
(`Matrix.Norms.Frobenius`). -/
theorem frobenius_norm_perturbProdLeft_mono {η β lam : ℝ} (hβ : 0 ≤ β)
    (hΔ : 0 ≤ momentumDiscriminant η β lam) (ha : 0 ≤ 1 + β - η * lam)
    {δ δ' : ℕ → ℝ} (k : ℕ) (hδ0 : ∀ i < k, 0 ≤ δ i) (hδle : ∀ i < k, δ i ≤ δ' i) :
    ‖perturbProdLeft (heavyBallCompanion η β lam) δ k‖ ≤
      ‖perturbProdLeft (heavyBallCompanion η β lam) δ' k‖ := by
  cases k with
  | zero => simp
  | succ m =>
    let P := perturbProdLeft (heavyBallCompanion η β lam) δ (m + 1)
    let P' := perturbProdLeft (heavyBallCompanion η β lam) δ' (m + 1)
    refine (sq_le_sq₀ (norm_nonneg P) (norm_nonneg P')).mp ?_
    rw [frobenius_norm_fin2_sq P, frobenius_norm_fin2_sq P']
    rcases perturbProdLeft_col0_mono hβ hΔ ha (m + 1) hδ0 hδle 0 with ⟨h00_nn, h00_le⟩
    rcases perturbProdLeft_col0_mono hβ hΔ ha (m + 1) hδ0 hδle 1 with ⟨h10_nn, h10_le⟩
    rcases perturbProdLeft_col1_mono hβ hΔ ha m hδ0 hδle 0 with ⟨h01_nn, h01_le⟩
    rcases perturbProdLeft_col1_mono hβ hΔ ha m hδ0 hδle 1 with ⟨h11_nn, h11_le⟩
    have hsq00 : P 0 0 ^ 2 ≤ P' 0 0 ^ 2 := pow_le_pow_left₀ h00_nn h00_le 2
    have hsq10 : P 1 0 ^ 2 ≤ P' 1 0 ^ 2 := pow_le_pow_left₀ h10_nn h10_le 2
    have hsq01 : P 0 1 ^ 2 ≤ P' 0 1 ^ 2 := by
      rw [← neg_sq (P 0 1), ← neg_sq (P' 0 1)]; exact pow_le_pow_left₀ h01_nn h01_le 2
    have hsq11 : P 1 1 ^ 2 ≤ P' 1 1 ^ 2 := by
      rw [← neg_sq (P 1 1), ← neg_sq (P' 1 1)]; exact pow_le_pow_left₀ h11_nn h11_le 2
    linarith

open scoped Matrix.Norms.Frobenius in
/-- Bounding the Frobenius norm (`Matrix.Norms.Frobenius`) of a product of top-left perturbed
momentum matrices by a matrix power: when `0 ≤ β`, `0 ≤ momentumDiscriminant η β lam`,
`0 ≤ 1 + β - η * lam`, and `0 ≤ δ i ≤ δ_max` for all `i < k`,
`‖perturbProdLeft (heavyBallCompanion η β lam) δ k‖ ≤
  ‖(heavyBallCompanion η β lam + topLeftPerturb δ_max) ^ k‖`. -/
theorem frobenius_norm_prod_add_topLeftPerturb_le_pow {η β lam δ_max : ℝ} (hβ : 0 ≤ β)
    (hΔ : 0 ≤ momentumDiscriminant η β lam) (ha : 0 ≤ 1 + β - η * lam)
    {δ : ℕ → ℝ} (k : ℕ) (hδ0 : ∀ i < k, 0 ≤ δ i) (hδmax : ∀ i < k, δ i ≤ δ_max) :
    ‖perturbProdLeft (heavyBallCompanion η β lam) δ k‖ ≤
      ‖(heavyBallCompanion η β lam + topLeftPerturb δ_max) ^ k‖ := by
  have hmono := frobenius_norm_perturbProdLeft_mono hβ hΔ ha k hδ0
    (δ' := fun _ ↦ δ_max) hδmax
  rwa [perturbProdLeft_const (heavyBallCompanion η β lam) (δ₀ := δ_max) (fun _ _ ↦ rfl)] at hmono

/-! ### 2. Time-Varying Companion Matrix Products -/

/-- Right-to-left momentum matrix product
`momentumProd η β lam start k = T_{start+k-1} * T_{start+k-2} * ... * T_{start}`
governing `k` steps of Heavy Ball iteration from step `start` to `start + k`. -/
def momentumProd (η : ℕ → ℝ) (β lam : ℝ) (start : ℕ) : ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => 1
  | k + 1 => heavyBallCompanion (η (start + k)) β lam * momentumProd η β lam start k

/-- Definitional unfolding of `momentumProd`. -/
theorem momentumProd_def (η : ℕ → ℝ) (β lam : ℝ) (start k : ℕ) :
    momentumProd η β lam start k =
      match k with
      | 0 => 1
      | m + 1 => heavyBallCompanion (η (start + m)) β lam * momentumProd η β lam start m := by
  cases k <;> rfl

@[simp, grind =]
theorem momentumProd_zero (η : ℕ → ℝ) (β lam : ℝ) (start : ℕ) :
    momentumProd η β lam start 0 = 1 := by rfl

@[simp, grind =]
theorem momentumProd_succ (η : ℕ → ℝ) (β lam : ℝ) (start k : ℕ) :
    momentumProd η β lam start (k + 1) =
      heavyBallCompanion (η (start + k)) β lam * momentumProd η β lam start k := by rfl

/-- Product splitting identity:
`momentumProd η β lam start (k₁ + k₂) =
  momentumProd η β lam (start + k₁) k₂ * momentumProd η β lam start k₁`. -/
theorem momentumProd_add (η : ℕ → ℝ) (β lam : ℝ) (start k₁ k₂ : ℕ) :
    momentumProd η β lam start (k₁ + k₂) =
      momentumProd η β lam (start + k₁) k₂ * momentumProd η β lam start k₁ := by
  induction k₂ with
  | zero => simp
  | succ k₂ ih =>
    rw [← Nat.add_assoc, momentumProd_succ, ih, momentumProd_succ,
      Nat.add_assoc start k₁ k₂, Matrix.mul_assoc]

/-- When `η` is constant on `[start, start + k)`, `momentumProd` equals
`(heavyBallCompanion η₀ β lam) ^ k`. -/
theorem momentumProd_const {η : ℕ → ℝ} {η₀ : ℝ} (β lam : ℝ) (start k : ℕ)
    (hη : ∀ i < k, η (start + i) = η₀) :
    momentumProd η β lam start k = (heavyBallCompanion η₀ β lam) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [momentumProd_succ, hη k (Nat.lt_succ_self k),
      ih (fun i hi ↦ hη i (Nat.lt_succ_of_lt hi)), pow_succ']

/-- Left-to-right momentum matrix product
`momentumProdLeft η β lam start k = T_{start} * T_{start+1} * ... * T_{start+k-1}`. -/
def momentumProdLeft (η : ℕ → ℝ) (β lam : ℝ) (start : ℕ) : ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => 1
  | k + 1 => momentumProdLeft η β lam start k * heavyBallCompanion (η (start + k)) β lam

/-- Definitional unfolding of `momentumProdLeft`. -/
theorem momentumProdLeft_def (η : ℕ → ℝ) (β lam : ℝ) (start k : ℕ) :
    momentumProdLeft η β lam start k =
      match k with
      | 0 => 1
      | m + 1 => momentumProdLeft η β lam start m * heavyBallCompanion (η (start + m)) β lam := by
  cases k <;> rfl

@[simp, grind =]
theorem momentumProdLeft_zero (η : ℕ → ℝ) (β lam : ℝ) (start : ℕ) :
    momentumProdLeft η β lam start 0 = 1 := by rfl

@[simp, grind =]
theorem momentumProdLeft_succ (η : ℕ → ℝ) (β lam : ℝ) (start k : ℕ) :
    momentumProdLeft η β lam start (k + 1) =
      momentumProdLeft η β lam start k * heavyBallCompanion (η (start + k)) β lam := by rfl

private lemma momentumProdLeft_eq_perturbProdLeft (η : ℕ → ℝ) (β lam : ℝ) (start k : ℕ) :
    momentumProdLeft η β lam start k =
      perturbProdLeft (heavyBallCompanion (η start) β lam)
        (fun i ↦ (η start - η (start + i)) * lam) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [momentumProdLeft_succ, perturbProdLeft_succ, ih,
      momentumMatrix_add_topLeftPerturb (η start) (η (start + k)) β lam]

private lemma mul_perturbProdLeft (T : Matrix (Fin 2) (Fin 2) ℝ) (δ : ℕ → ℝ) (d : ℝ) (k : ℕ) :
    (T + topLeftPerturb d) * perturbProdLeft T δ k =
      perturbProdLeft T (fun i ↦ Nat.casesOn i d δ) (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [perturbProdLeft_succ, ← Matrix.mul_assoc, ih]; rfl

private lemma exists_perturbProdLeft_eq_momentumProd (η : ℕ → ℝ) (β lam η₀ : ℝ) (start k : ℕ) :
    ∃ δ : ℕ → ℝ,
      momentumProd η β lam start k = perturbProdLeft (heavyBallCompanion η₀ β lam) δ k ∧
      ∀ i < k, ∃ j < k, δ i = (η₀ - η (start + j)) * lam := by
  induction k with
  | zero => exact ⟨fun _ ↦ 0, rfl, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  | succ k ih =>
    rcases ih with ⟨δ, hEq, hδ⟩
    let d : ℝ := (η₀ - η (start + k)) * lam
    refine ⟨fun i ↦ Nat.casesOn i d δ, ?_, fun i hi ↦ ?_⟩
    · rw [momentumProd_succ, hEq,
        ← momentumMatrix_add_topLeftPerturb η₀ (η (start + k)) β lam, mul_perturbProdLeft]
    · cases i with
      | zero => exact ⟨k, Nat.lt_succ_self k, rfl⟩
      | succ i =>
        rcases hδ i (Nat.lt_of_succ_lt_succ hi) with ⟨j, hj, hEqj⟩
        exact ⟨j, Nat.lt_succ_of_lt hj, hEqj⟩

private lemma eta_end_mul_lam_mem_Icc {η : ℕ → ℝ} {β lam : ℝ}
    (hβ : 0 ≤ β) (hlam : 0 ≤ lam) {start k : ℕ} (hk : 1 ≤ k)
    (hη_nonneg : ∀ i < k, 0 ≤ η (start + i))
    (hη_mono : ∀ i j, i ≤ j → j < k → η (start + j) ≤ η (start + i))
    (hη_start : η start * lam ≤ (1 - Real.sqrt β) ^ 2) :
    0 ≤ momentumDiscriminant (η start) β lam ∧
    0 ≤ 1 + β - η start * lam ∧
    (∀ j < k, 0 ≤ (η start - η (start + j)) * lam ∧
      (η start - η (start + j)) * lam ≤ (η start - η (start + k - 1)) * lam) ∧
    0 ≤ η (start + k - 1) * lam ∧
    η (start + k - 1) * lam ≤ (1 - Real.sqrt β) ^ 2 := by
  have hstart_le_one : η start * lam ≤ 1 + β := by
    have hs : 0 ≤ Real.sqrt β := Real.sqrt_nonneg β
    have hsq : Real.sqrt β ^ 2 = β := Real.sq_sqrt hβ
    nlinarith
  have hkm1_lt : k - 1 < k := Nat.sub_lt (by omega) zero_lt_one
  have hstart_eq : start + (k - 1) = start + k - 1 := by omega
  have hle_end : η (start + k - 1) ≤ η start := by
    rw [← hstart_eq]; simpa using hη_mono 0 (k - 1) (Nat.zero_le _) hkm1_lt
  refine ⟨(momentumDiscriminant_nonneg_iff hβ hstart_le_one).mpr hη_start, by linarith,
    fun j hj ↦ ⟨?_, ?_⟩, ?_, ?_⟩
  · have hle : η (start + j) ≤ η start := by simpa using hη_mono 0 j (Nat.zero_le j) hj
    exact mul_nonneg (sub_nonneg.mpr hle) hlam
  · have hle : η (start + k - 1) ≤ η (start + j) := by
      rw [← hstart_eq]; exact hη_mono j (k - 1) (Nat.le_sub_one_of_lt hj) hkm1_lt
    exact mul_le_mul_of_nonneg_right (by linarith) hlam
  · rw [← hstart_eq]; exact mul_nonneg (hη_nonneg (k - 1) hkm1_lt) hlam
  · exact (mul_le_mul_of_nonneg_right hle_end hlam).trans hη_start

private lemma eta_end_mul_lam_mem_Icc_one {η : ℕ → ℝ} {β lam : ℝ}
    (hβ : β ∈ Set.Ico (1 / 4 : ℝ) 1) (hlam : 0 ≤ lam) {start k : ℕ} (hk : 1 ≤ k)
    (hη_nonneg : ∀ i < k, 0 ≤ η (start + i))
    (hη_mono : ∀ i j, i ≤ j → j < k → η (start + j) ≤ η (start + i))
    (hη_start : η start * lam ≤ (1 - Real.sqrt β) ^ 2) :
    0 ≤ β ∧ 0 ≤ η (start + k - 1) * lam ∧ η (start + k - 1) * lam ≤ 1 := by
  have hβ0 : 0 ≤ β := by linarith [hβ.1]
  rcases eta_end_mul_lam_mem_Icc hβ0 hlam hk hη_nonneg hη_mono hη_start with ⟨_, _, _, hnn, hle⟩
  have hs0 : 0 ≤ Real.sqrt β := Real.sqrt_nonneg β
  have hs1 : Real.sqrt β ≤ 1 := (Real.sqrt_le_one).mpr hβ.2.le
  exact ⟨hβ0, hnn, by nlinarith⟩

open scoped Matrix.Norms.Frobenius in
/-- Under non-increasing stepsizes `η (start + j) ≤ η (start + i)` (`i ≤ j < k`) in the
real-eigenvalue regime at `start`, the Frobenius norm (`Matrix.Norms.Frobenius`) of
`momentumProd η β lam start k` is bounded by
`‖(heavyBallCompanion (η (start + k - 1)) β lam) ^ k‖`. -/
theorem frobenius_norm_momentumProd_le_pow {η : ℕ → ℝ} {β lam : ℝ} (hβ : 0 ≤ β)
    (hlam : 0 ≤ lam) {start k : ℕ} (hk : 1 ≤ k)
    (hη_nonneg : ∀ i < k, 0 ≤ η (start + i))
    (hη_mono : ∀ i j, i ≤ j → j < k → η (start + j) ≤ η (start + i))
    (hη_start : η start * lam ≤ (1 - Real.sqrt β) ^ 2) :
    ‖momentumProd η β lam start k‖ ≤
      ‖(heavyBallCompanion (η (start + k - 1)) β lam) ^ k‖ := by
  rcases eta_end_mul_lam_mem_Icc hβ hlam hk hη_nonneg hη_mono hη_start with
    ⟨hΔ, ha, hstep, _, _⟩
  obtain ⟨δ, hEq, hδ⟩ := exists_perturbProdLeft_eq_momentumProd η β lam (η start) start k
  have hδ0 : ∀ i < k, 0 ≤ δ i := fun i hi ↦ by
    rcases hδ i hi with ⟨j, hj, hδi⟩; rw [hδi]; exact (hstep j hj).1
  have hδmax : ∀ i < k, δ i ≤ (η start - η (start + k - 1)) * lam := fun i hi ↦ by
    rcases hδ i hi with ⟨j, hj, hδi⟩; rw [hδi]; exact (hstep j hj).2
  have hbound := frobenius_norm_prod_add_topLeftPerturb_le_pow hβ hΔ ha k hδ0 hδmax
  rwa [← hEq, momentumMatrix_add_topLeftPerturb (η start) (η (start + k - 1)) β lam] at hbound

open scoped Matrix.Norms.Frobenius in
/-- Under non-increasing stepsizes `η (start + j) ≤ η (start + i)` (`i ≤ j < k`) in the
real-eigenvalue regime at `start`, the Frobenius norm (`Matrix.Norms.Frobenius`) of
`momentumProdLeft η β lam start k` is bounded by
`‖(heavyBallCompanion (η (start + k - 1)) β lam) ^ k‖`. -/
theorem frobenius_norm_momentumProdLeft_le_pow {η : ℕ → ℝ} {β lam : ℝ} (hβ : 0 ≤ β)
    (hlam : 0 ≤ lam) {start k : ℕ} (hk : 1 ≤ k)
    (hη_nonneg : ∀ i < k, 0 ≤ η (start + i))
    (hη_mono : ∀ i j, i ≤ j → j < k → η (start + j) ≤ η (start + i))
    (hη_start : η start * lam ≤ (1 - Real.sqrt β) ^ 2) :
    ‖momentumProdLeft η β lam start k‖ ≤
      ‖(heavyBallCompanion (η (start + k - 1)) β lam) ^ k‖ := by
  rcases eta_end_mul_lam_mem_Icc hβ hlam hk hη_nonneg hη_mono hη_start with
    ⟨hΔ, ha, hstep, _, _⟩
  have hbound := frobenius_norm_prod_add_topLeftPerturb_le_pow hβ hΔ ha k
    (fun i hi ↦ (hstep i hi).1) (fun i hi ↦ (hstep i hi).2)
  rwa [← momentumProdLeft_eq_perturbProdLeft,
    momentumMatrix_add_topLeftPerturb (η start) (η (start + k - 1)) β lam] at hbound

/-- Linear-in-`k` Euclidean operator norm bound on `momentumProd η β lam start k` under
non-increasing stepsizes:
`‖momentumProd η β lam start k‖ ≤
  8 * k * (momentumSpectralRadius (η (start + k - 1)) β lam) ^ k`. -/
theorem l2_opNorm_momentumProd_le_linear {η : ℕ → ℝ} {β lam : ℝ}
    (hβ : β ∈ Set.Ico (1 / 4 : ℝ) 1) (hlam : 0 ≤ lam) {start k : ℕ} (hk : 1 ≤ k)
    (hη_nonneg : ∀ i < k, 0 ≤ η (start + i))
    (hη_mono : ∀ i j, i ≤ j → j < k → η (start + j) ≤ η (start + i))
    (hη_start : η start * lam ≤ (1 - Real.sqrt β) ^ 2) :
    ‖momentumProd η β lam start k‖ ≤
      8 * (k : ℝ) * (momentumSpectralRadius (η (start + k - 1)) β lam) ^ k := by
  rcases eta_end_mul_lam_mem_Icc_one hβ hlam hk hη_nonneg hη_mono hη_start with ⟨hβ0, hnn, hle1⟩
  exact (l2_opNorm_le_frobenius_fin2 _).trans
    ((frobenius_norm_momentumProd_le_pow hβ0 hlam hk hη_nonneg hη_mono hη_start).trans
      (frobenius_norm_momentumMatrix_pow_le_linear hβ.1 hβ.2.le hnn hle1 hk))

/-- Inverse-square-root-discriminant Euclidean operator norm bound on `momentumProd` under
non-increasing stepsizes in the real-eigenvalue regime. -/
theorem l2_opNorm_momentumProd_le_inv_sqrt {η : ℕ → ℝ} {β lam : ℝ}
    (hβ : β ∈ Set.Ico (1 / 4 : ℝ) 1) (hlam : 0 ≤ lam) {start k : ℕ} (hk : 1 ≤ k)
    (hη_nonneg : ∀ i < k, 0 ≤ η (start + i))
    (hη_mono : ∀ i j, i ≤ j → j < k → η (start + j) ≤ η (start + i))
    (hη_start : η start * lam ≤ (1 - Real.sqrt β) ^ 2)
    (hΔ_end : (1 + β - η (start + k - 1) * lam) ^ 2 - 4 * β ≠ 0) :
    ‖momentumProd η β lam start k‖ ≤
      (8 / Real.sqrt |(1 + β - η (start + k - 1) * lam) ^ 2 - 4 * β|) *
        (momentumSpectralRadius (η (start + k - 1)) β lam) ^ k := by
  rcases eta_end_mul_lam_mem_Icc_one hβ hlam hk hη_nonneg hη_mono hη_start with ⟨hβ0, hnn, hle1⟩
  exact (l2_opNorm_le_frobenius_fin2 _).trans
    ((frobenius_norm_momentumProd_le_pow hβ0 hlam hk hη_nonneg hη_mono hη_start).trans
      (frobenius_norm_momentumMatrix_pow_le_inv_sqrt hβ0 hβ.2.le hnn hle1 hΔ_end hk))

/-- Full Euclidean operator norm bound on `momentumProd η β lam start k` under non-increasing
stepsizes (right-to-left product convention). -/
theorem l2_opNorm_momentumProd_le_min {η : ℕ → ℝ} {β lam : ℝ}
    (hβ : β ∈ Set.Ico (1 / 4 : ℝ) 1) (hlam : 0 ≤ lam) {start k : ℕ} (hk : 1 ≤ k)
    (hη_nonneg : ∀ i < k, 0 ≤ η (start + i))
    (hη_mono : ∀ i j, i ≤ j → j < k → η (start + j) ≤ η (start + i))
    (hη_start : η start * lam ≤ (1 - Real.sqrt β) ^ 2)
    (hΔ_end : (1 + β - η (start + k - 1) * lam) ^ 2 - 4 * β ≠ 0) :
    ‖momentumProd η β lam start k‖ ≤
      min (8 * (k : ℝ))
        (8 / Real.sqrt |(1 + β - η (start + k - 1) * lam) ^ 2 - 4 * β|) *
        (momentumSpectralRadius (η (start + k - 1)) β lam) ^ k := by
  rcases eta_end_mul_lam_mem_Icc_one hβ hlam hk hη_nonneg hη_mono hη_start with ⟨hβ0, hnn, hle1⟩
  exact (l2_opNorm_le_frobenius_fin2 _).trans
    ((frobenius_norm_momentumProd_le_pow hβ0 hlam hk hη_nonneg hη_mono hη_start).trans
      (frobenius_norm_momentumMatrix_pow_le_min hβ.1 hβ.2.le hnn hle1 hΔ_end hk))

/-- Full Euclidean operator norm bound on `momentumProdLeft η β lam start k` under non-increasing
stepsizes (left-to-right product convention). -/
theorem l2_opNorm_momentumProdLeft_le_min {η : ℕ → ℝ} {β lam : ℝ}
    (hβ : β ∈ Set.Ico (1 / 4 : ℝ) 1) (hlam : 0 ≤ lam) {start k : ℕ} (hk : 1 ≤ k)
    (hη_nonneg : ∀ i < k, 0 ≤ η (start + i))
    (hη_mono : ∀ i j, i ≤ j → j < k → η (start + j) ≤ η (start + i))
    (hη_start : η start * lam ≤ (1 - Real.sqrt β) ^ 2)
    (hΔ_end : (1 + β - η (start + k - 1) * lam) ^ 2 - 4 * β ≠ 0) :
    ‖momentumProdLeft η β lam start k‖ ≤
      min (8 * (k : ℝ))
        (8 / Real.sqrt |(1 + β - η (start + k - 1) * lam) ^ 2 - 4 * β|) *
        (momentumSpectralRadius (η (start + k - 1)) β lam) ^ k := by
  rcases eta_end_mul_lam_mem_Icc_one hβ hlam hk hη_nonneg hη_mono hη_start with ⟨hβ0, hnn, hle1⟩
  exact (l2_opNorm_le_frobenius_fin2 _).trans
    ((frobenius_norm_momentumProdLeft_le_pow hβ0 hlam hk hη_nonneg hη_mono hη_start).trans
      (frobenius_norm_momentumMatrix_pow_le_min hβ.1 hβ.2.le hnn hle1 hΔ_end hk))

/-! ### 3. Stagewise Power Contraction Bound -/

open scoped Matrix.Norms.Frobenius in
/-- Frobenius norm (`Matrix.Norms.Frobenius`) stagewise contraction bound:
for `4 ≤ κ`, `β = (1 - 1 / √κ) ^ 2`, `1 ≤ K ≤ T`, `(1 - √β) ^ 2 ≤ η * lam ≤ 1`, and
`√κ * log (8 * T) ≤ K`, `‖(heavyBallCompanion η β lam) ^ K‖ ≤ 1`. -/
theorem frobenius_norm_momentumMatrix_pow_stage_le_one {η β lam κ : ℝ} {K T : ℕ}
    (hκ : 4 ≤ κ) (hβ : β = (1 - 1 / Real.sqrt κ) ^ 2)
    (hK : 1 ≤ K) (hKT : K ≤ T)
    (hη0 : (1 - Real.sqrt β) ^ 2 ≤ η * lam) (hη1 : η * lam ≤ 1)
    (hstage : Real.sqrt κ * Real.log (8 * (T : ℝ)) ≤ (K : ℝ)) :
    ‖(heavyBallCompanion η β lam) ^ K‖ ≤ 1 := by
  have hsqrt_κ : 2 ≤ Real.sqrt κ := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by linarith)
  have hsqrt_κ_pos : 0 < Real.sqrt κ := by linarith
  have hinv_le : 1 / Real.sqrt κ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hsqrt_κ
  have hinv_pos : 0 < 1 / Real.sqrt κ := one_div_pos.mpr hsqrt_κ_pos
  have hβ_ge : 1 / 4 ≤ β := by rw [hβ]; nlinarith
  have hβ_le : β ≤ 1 := by rw [hβ]; nlinarith
  have hβ0 : 0 ≤ β := by linarith
  have hsqrt_β : Real.sqrt β = 1 - 1 / Real.sqrt κ := by rw [hβ, Real.sqrt_sq (by linarith)]
  have hΔ_nonpos : momentumDiscriminant η β lam ≤ 0 := by
    rw [momentumDiscriminant_eq_mul hβ0]
    have hs : 0 ≤ Real.sqrt β := Real.sqrt_nonneg β
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hη0) (by nlinarith)
  have hfrob := frobenius_norm_momentumMatrix_pow_le_linear hβ_ge hβ_le
    ((sq_nonneg _).trans hη0) hη1 hK
  rw [momentumSpectralRadius_eq_complex hβ0 hΔ_nonpos, hsqrt_β] at hfrob
  have hbase_le_exp : 1 - 1 / Real.sqrt κ ≤ Real.exp (-(1 / Real.sqrt κ)) := by
    linarith [Real.add_one_le_exp (-(1 / Real.sqrt κ))]
  have hpow_le_exp : (1 - 1 / Real.sqrt κ) ^ K ≤ Real.exp (-((K : ℝ) / Real.sqrt κ)) := by
    calc (1 - 1 / Real.sqrt κ) ^ K
        ≤ (Real.exp (-(1 / Real.sqrt κ))) ^ K :=
          pow_le_pow_left₀ (by linarith) hbase_le_exp K
      _ = Real.exp ((K : ℝ) * (-(1 / Real.sqrt κ))) := (Real.exp_nat_mul _ K).symm
      _ = Real.exp (-((K : ℝ) / Real.sqrt κ)) := by ring_nf
  have hlog_le : Real.log (8 * (T : ℝ)) ≤ (K : ℝ) / Real.sqrt κ := by
    rw [le_div_iff₀ hsqrt_κ_pos, mul_comm]; exact hstage
  have h8T_pos : 0 < 8 * (T : ℝ) := by
    have hT_pos : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (hK.trans hKT)
    linarith
  have hexp_le : Real.exp (-((K : ℝ) / Real.sqrt κ)) ≤ (8 * (T : ℝ))⁻¹ := by
    calc Real.exp (-((K : ℝ) / Real.sqrt κ))
        ≤ Real.exp (-Real.log (8 * (T : ℝ))) := Real.exp_le_exp.mpr (neg_le_neg hlog_le)
      _ = (Real.exp (Real.log (8 * (T : ℝ))))⁻¹ := Real.exp_neg _
      _ = (8 * (T : ℝ))⁻¹ := by rw [Real.exp_log h8T_pos]
  have hK_le_T : 8 * (K : ℝ) ≤ 8 * (T : ℝ) := by
    have hKT_real : (K : ℝ) ≤ (T : ℝ) := by exact_mod_cast hKT
    linarith
  calc ‖(heavyBallCompanion η β lam) ^ K‖
      ≤ 8 * (K : ℝ) * (1 - 1 / Real.sqrt κ) ^ K := hfrob
    _ ≤ (8 * (T : ℝ)) * (8 * (T : ℝ))⁻¹ :=
        mul_le_mul hK_le_T (hpow_le_exp.trans hexp_le) (pow_nonneg (by linarith) K) (by positivity)
    _ = 1 := mul_inv_cancel₀ h8T_pos.ne'

/-- Euclidean `ℓ²` operator norm stagewise contraction bound:
for `4 ≤ κ`, `β = (1 - 1 / √κ) ^ 2`, `1 ≤ K ≤ T`, `(1 - √β) ^ 2 ≤ η * lam ≤ 1`, and
`√κ * log (8 * T) ≤ K`, `‖(heavyBallCompanion η β lam) ^ K‖ ≤ 1`. -/
theorem l2_opNorm_momentumMatrix_pow_stage_le_one {η β lam κ : ℝ} {K T : ℕ}
    (hκ : 4 ≤ κ) (hβ : β = (1 - 1 / Real.sqrt κ) ^ 2)
    (hK : 1 ≤ K) (hKT : K ≤ T)
    (hη0 : (1 - Real.sqrt β) ^ 2 ≤ η * lam) (hη1 : η * lam ≤ 1)
    (hstage : Real.sqrt κ * Real.log (8 * (T : ℝ)) ≤ (K : ℝ)) :
    ‖(heavyBallCompanion η β lam) ^ K‖ ≤ 1 :=
  (l2_opNorm_le_frobenius_fin2 _).trans
    (frobenius_norm_momentumMatrix_pow_stage_le_one hκ hβ hK hKT hη0 hη1 hstage)

/-- Uniform Euclidean operator norm bound `‖(heavyBallCompanion η β lam) ^ m‖ ≤ 8 * K` for any
partial stage length `m ≤ K` (`1 ≤ K`) when `1 / 4 ≤ β ≤ 1` and `0 ≤ η * lam ≤ 1`. -/
theorem l2_opNorm_momentumMatrix_pow_le_eight_mul {η β lam : ℝ} (hβ0 : 1 / 4 ≤ β) (hβ1 : β ≤ 1)
    (h0 : 0 ≤ η * lam) (h1 : η * lam ≤ 1) {m K : ℕ} (hK : 1 ≤ K) (hmK : m ≤ K) :
    ‖(heavyBallCompanion η β lam) ^ m‖ ≤ 8 * (K : ℝ) := by
  cases m with
  | zero =>
    have h1_le : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ 1 := Matrix.l2_opNorm_one_le
    have hK_real : (1 : ℝ) ≤ 8 * (K : ℝ) := by
      have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      linarith
    simpa using h1_le.trans hK_real
  | succ r =>
    have hρ1 : momentumSpectralRadius η β lam ≤ 1 :=
      momentumSpectralRadius_le_one (by linarith) hβ1 h0 h1
    have hρ0 : 0 ≤ momentumSpectralRadius η β lam := momentumSpectralRadius_nonneg η β lam
    have hpow1 : (momentumSpectralRadius η β lam) ^ (r + 1) ≤ 1 :=
      pow_le_one₀ hρ0 hρ1
    have hm_real : ((r + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hmK
    have hfrob := frobenius_norm_momentumMatrix_pow_le_linear hβ0 hβ1 h0 h1
      (Nat.succ_le_succ (Nat.zero_le r))
    have hlin := (l2_opNorm_le_frobenius_fin2 _).trans hfrob
    calc ‖(heavyBallCompanion η β lam) ^ (r + 1)‖
        ≤ 8 * ((r + 1 : ℕ) : ℝ) * (momentumSpectralRadius η β lam) ^ (r + 1) := hlin
      _ ≤ 8 * (K : ℝ) * 1 :=
          mul_le_mul (by linarith) hpow1 (pow_nonneg hρ0 _) (by positivity)
      _ = 8 * (K : ℝ) := mul_one _

/-! ### 4. Source Discrepancy Counterexamples for Lemmas 7, 8, and 11 -/

open scoped Matrix.Norms.Frobenius in
/-- Counterexample for Lemma 7 (`lem:2`, `new_proof.tex:301–319`): assuming only
`0 ≤ momentumDiscriminant η β lam` and `0 ≤ δ i ≤ δ_max` without `0 ≤ 1 + β - η * lam` fails
at `η = 5`, `β = 1`, `lam = 1`, `k = 2`, `δ 0 = 0`, `δ 1 = 3`, `δ_max = 3`
(`‖(T + Δ_max)^2‖_F^2 = 2 < 11 = ‖(T + Δ_0)(T + Δ_1)‖_F^2`). -/
theorem lem2_fails_without_one_add_beta_sub_eta_lam_nonneg :
    ∃ (η β lam δ_max : ℝ) (δ : ℕ → ℝ) (k : ℕ),
      0 ≤ β ∧ 0 ≤ momentumDiscriminant η β lam ∧ (∀ i < k, 0 ≤ δ i) ∧
        (∀ i < k, δ i ≤ δ_max) ∧
        ‖(heavyBallCompanion η β lam + topLeftPerturb δ_max) ^ k‖ <
          ‖perturbProdLeft (heavyBallCompanion η β lam) δ k‖ := by
  refine ⟨5, 1, 1, 3, (fun i ↦ if i = 1 then 3 else 0), 2, zero_le_one,
    by rw [momentumDiscriminant_def]; norm_num,
    (fun i _ ↦ by dsimp only; split_ifs <;> norm_num),
    (fun i _ ↦ by dsimp only; split_ifs <;> norm_num), ?_⟩
  refine (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_fin2_sq, frobenius_norm_fin2_sq]
  simp only [pow_two, perturbProdLeft_succ, perturbProdLeft_zero, Matrix.one_mul,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, heavyBallCompanion_zero_zero,
    heavyBallCompanion_zero_one, heavyBallCompanion_one_zero, heavyBallCompanion_one_one,
    topLeftPerturb_zero_zero, topLeftPerturb_zero_one, topLeftPerturb_one_zero,
    topLeftPerturb_one_one]
  norm_num

/-- Counterexample for Lemma 8 (`lem:matrix_main`, `new_proof.tex:416–439`): without
non-increasing stepsizes `η (start + j) ≤ η (start + i)` (`i ≤ j < k`), taking `start = 0`,
`k = 5`, `β = 1 / 4`, `lam = 1`, and `η s = if s = 4 then 1 else 0` violates the bound for
both right-to-left `momentumProd` (`341 / 256 > 1 / √15`) and left-to-right `momentumProdLeft`
(`85 / 256 > 1 / √15`). -/
theorem lem_matrix_main_fails_without_nonincreasing_lr :
    ∃ (η : ℕ → ℝ) (β lam : ℝ) (start k : ℕ),
      β ∈ Set.Ico (1 / 4 : ℝ) 1 ∧ 0 ≤ lam ∧ 1 ≤ k ∧
        (∀ i < k, 0 ≤ η (start + i) ∧ η (start + i) * lam ≤ 1) ∧
        0 ≤ momentumDiscriminant (η start) β lam ∧
        (1 + β - η (start + k - 1) * lam) ^ 2 - 4 * β ≠ 0 ∧
        min (8 * (k : ℝ)) (8 / Real.sqrt |(1 + β - η (start + k - 1) * lam) ^ 2 - 4 * β|) *
            (momentumSpectralRadius (η (start + k - 1)) β lam) ^ k <
          ‖momentumProd η β lam start k‖ ∧
        min (8 * (k : ℝ)) (8 / Real.sqrt |(1 + β - η (start + k - 1) * lam) ^ 2 - 4 * β|) *
            (momentumSpectralRadius (η (start + k - 1)) β lam) ^ k <
          ‖momentumProdLeft η β lam start k‖ := by
  let η : ℕ → ℝ := fun s ↦ if s = 4 then 1 else 0
  refine ⟨η, 1 / 4, 1, 0, 5, ⟨by norm_num, by norm_num⟩, zero_le_one, by omega,
    (fun i _ ↦ by dsimp [η]; split_ifs <;> norm_num),
    by rw [momentumDiscriminant_def]; dsimp [η]; norm_num,
    by dsimp [η]; norm_num, ?_, ?_⟩
  · have hρ : momentumSpectralRadius (η (0 + 5 - 1)) (1 / 4) 1 = 1 / 2 := by
      have h4 : η (0 + 5 - 1) = 1 := by simp [η]
      rw [h4, momentumSpectralRadius_eq_complex (by norm_num)
        (by rw [momentumDiscriminant_def]; norm_num)]
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsqrt15_pos : 0 < Real.sqrt 15 := Real.sqrt_pos.mpr (by norm_num)
    have hsqrt15_gt : (16 / 5 : ℝ) < Real.sqrt 15 := by
      have hsq : Real.sqrt ((16 / 5 : ℝ) ^ 2) = 16 / 5 := Real.sqrt_sq (by norm_num)
      exact hsq ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hinv_lt : 1 / Real.sqrt 15 < 5 / 16 := by
      have h1 : 1 / Real.sqrt 15 < 1 / (16 / 5 : ℝ) :=
        one_div_lt_one_div_of_lt (by norm_num) hsqrt15_gt
      linarith
    have hrhs : min (8 * ((5 : ℕ) : ℝ))
          (8 / Real.sqrt |(1 + (1 / 4 : ℝ) - η (0 + 5 - 1) * 1) ^ 2 - 4 * (1 / 4)|) *
        (momentumSpectralRadius (η (0 + 5 - 1)) (1 / 4) 1) ^ 5 ≤ 1 / Real.sqrt 15 := by
      have hmin : min (8 * ((5 : ℕ) : ℝ))
          (8 / Real.sqrt |(1 + (1 / 4 : ℝ) - η (0 + 5 - 1) * 1) ^ 2 - 4 * (1 / 4)|) ≤
          8 / Real.sqrt |(1 + (1 / 4 : ℝ) - η (0 + 5 - 1) * 1) ^ 2 - 4 * (1 / 4)| :=
        min_le_right _ _
      have hsq_abs : |(1 + (1 / 4 : ℝ) - η (0 + 5 - 1) * 1) ^ 2 - 4 * (1 / 4)| =
          15 / 16 := by simp [η]; norm_num
      have hsqrt_eq : Real.sqrt (15 / 16 : ℝ) = Real.sqrt 15 / 4 := by
        rw [Real.sqrt_div (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      have hmul := mul_le_mul_of_nonneg_right hmin
        (a := (momentumSpectralRadius (η (0 + 5 - 1)) (1 / 4) 1) ^ 5) (by rw [hρ]; norm_num)
      refine hmul.trans_eq ?_
      rw [hρ, hsq_abs, hsqrt_eq]
      field_simp [hsqrt15_pos.ne']
      ring
    have hentry : (341 / 256 : ℝ) ≤ ‖momentumProd η (1 / 4) 1 0 5‖ := by
      have h10 := Matrix.norm_apply_le_l2_opNorm (momentumProd η (1 / 4) 1 0 5) 1 0
      have hval : momentumProd η (1 / 4) 1 0 5 1 0 = 341 / 256 := by
        simp only [momentumProd_succ, momentumProd_zero, Matrix.mul_one, Matrix.mul_apply,
          Fin.sum_univ_two, heavyBallCompanion_zero_zero, heavyBallCompanion_zero_one,
          heavyBallCompanion_one_zero, heavyBallCompanion_one_one, η]
        norm_num
      rw [hval, Real.norm_eq_abs, abs_of_nonneg (by norm_num)] at h10
      exact h10
    linarith
  · have hρ : momentumSpectralRadius (η (0 + 5 - 1)) (1 / 4) 1 = 1 / 2 := by
      have h4 : η (0 + 5 - 1) = 1 := by simp [η]
      rw [h4, momentumSpectralRadius_eq_complex (by norm_num)
        (by rw [momentumDiscriminant_def]; norm_num)]
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsqrt15_pos : 0 < Real.sqrt 15 := Real.sqrt_pos.mpr (by norm_num)
    have hsqrt15_gt : (16 / 5 : ℝ) < Real.sqrt 15 := by
      have hsq : Real.sqrt ((16 / 5 : ℝ) ^ 2) = 16 / 5 := Real.sqrt_sq (by norm_num)
      exact hsq ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hinv_lt : 1 / Real.sqrt 15 < 5 / 16 := by
      have h1 : 1 / Real.sqrt 15 < 1 / (16 / 5 : ℝ) :=
        one_div_lt_one_div_of_lt (by norm_num) hsqrt15_gt
      linarith
    have hrhs : min (8 * ((5 : ℕ) : ℝ))
          (8 / Real.sqrt |(1 + (1 / 4 : ℝ) - η (0 + 5 - 1) * 1) ^ 2 - 4 * (1 / 4)|) *
        (momentumSpectralRadius (η (0 + 5 - 1)) (1 / 4) 1) ^ 5 ≤ 1 / Real.sqrt 15 := by
      have hmin : min (8 * ((5 : ℕ) : ℝ))
          (8 / Real.sqrt |(1 + (1 / 4 : ℝ) - η (0 + 5 - 1) * 1) ^ 2 - 4 * (1 / 4)|) ≤
          8 / Real.sqrt |(1 + (1 / 4 : ℝ) - η (0 + 5 - 1) * 1) ^ 2 - 4 * (1 / 4)| :=
        min_le_right _ _
      have hsq_abs : |(1 + (1 / 4 : ℝ) - η (0 + 5 - 1) * 1) ^ 2 - 4 * (1 / 4)| =
          15 / 16 := by simp [η]; norm_num
      have hsqrt_eq : Real.sqrt (15 / 16 : ℝ) = Real.sqrt 15 / 4 := by
        rw [Real.sqrt_div (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      have hmul := mul_le_mul_of_nonneg_right hmin
        (a := (momentumSpectralRadius (η (0 + 5 - 1)) (1 / 4) 1) ^ 5) (by rw [hρ]; norm_num)
      refine hmul.trans_eq ?_
      rw [hρ, hsq_abs, hsqrt_eq]
      field_simp [hsqrt15_pos.ne']
      ring
    have hentry : (85 / 256 : ℝ) ≤ ‖momentumProdLeft η (1 / 4) 1 0 5‖ := by
      have h11 := Matrix.norm_apply_le_l2_opNorm (momentumProdLeft η (1 / 4) 1 0 5) 1 1
      have hval : momentumProdLeft η (1 / 4) 1 0 5 1 1 = -(85 / 256) := by
        simp only [momentumProdLeft_succ, momentumProdLeft_zero, Matrix.one_mul, Matrix.mul_apply,
          Fin.sum_univ_two, heavyBallCompanion_zero_zero, heavyBallCompanion_zero_one,
          heavyBallCompanion_one_zero, heavyBallCompanion_one_one, η]
        norm_num
      rw [hval, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by norm_num)] at h11
      exact h11
    linarith

/-- Counterexample for Lemma 11 (`lem:stage_less_1`, `new_proof.tex:557–570`): without the
Theorem 2 step-size bound `η * lam ≤ 1`, the assumptions `(1 - √β) ^ 2 < η * lam` and
`√κ * log (8 * T) ≤ K` fail to imply `‖(heavyBallCompanion η β lam) ^ K‖ ≤ 1` (at `κ = 4`,
`β = 1 / 4`, `η = 4`, `lam = 1`, `K = T = 16`). -/
theorem lem_stage_less_1_fails_without_eta_lam_le_one :
    ∃ (η β lam κ : ℝ) (K T : ℕ), 4 ≤ κ ∧ β = (1 - 1 / Real.sqrt κ) ^ 2 ∧
      1 ≤ K ∧ K ≤ T ∧ (1 - Real.sqrt β) ^ 2 < η * lam ∧
      Real.sqrt κ * Real.log (8 * (T : ℝ)) ≤ (K : ℝ) ∧
      1 < ‖(heavyBallCompanion η β lam) ^ K‖ := by
  have hs4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs_quarter : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨4, 1 / 4, 1, 4, 16, 16, le_rfl, ?_, by omega, le_rfl, ?_, ?_, ?_⟩
  · rw [hs4]; norm_num
  · rw [hs_quarter]; norm_num
  · have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hpow : (8 : ℝ) * 16 ≤ Real.exp 8 := by
      calc (8 : ℝ) * (16 : ℕ) = 128 := by norm_num
        _ ≤ (2 : ℝ) ^ 8 := by norm_num
        _ ≤ (Real.exp 1) ^ 8 := pow_le_pow_left₀ (by norm_num) he 8
        _ = Real.exp 8 := by rw [← Real.exp_nat_mul]; norm_num
    have hlog : Real.log (8 * ((16 : ℕ) : ℝ)) ≤ 8 := (Real.log_le_iff_le_exp (by norm_num)).mpr hpow
    rw [hs4]; push_cast at hlog ⊢; linarith
  · let u : ℕ → ℝ := fun m ↦ (-1 : ℝ) ^ m * momentumSeq 4 (1 / 4) 1 (m + 1)
    have hu0 : u 0 = 1 := by simp [u]
    have hu1 : u 1 = 11 / 4 := by norm_num [u]
    have hurec : ∀ m : ℕ, u (m + 2) = (11 / 4) * u (m + 1) - (1 / 4) * u m := fun m ↦ by
      dsimp [u]; rw [momentumSeq_add_two]; norm_num; ring
    have hind : ∀ m : ℕ, 1 ≤ u m ∧ 2 * u m ≤ u (m + 1) := fun m ↦ by
      induction m with
      | zero => rw [hu0, hu1]; constructor <;> norm_num
      | succ m ih =>
        rcases ih with ⟨hm1, hstep⟩
        refine ⟨by linarith, ?_⟩
        rw [hurec m]
        linarith
    have h15 : 2 ≤ u 15 := by
      have h14_1 := (hind 14).1
      have h14_2 := (hind 14).2
      change 2 * u 14 ≤ u 15 at h14_2
      linarith
    have h10_entry := (momentumMatrix_pow_succ_entries 4 (1 / 4) 1 15).2.2.1
    have hnorm := Matrix.norm_apply_le_l2_opNorm ((heavyBallCompanion 4 (1 / 4) 1) ^ 16) 1 0
    rw [h10_entry, Real.norm_eq_abs] at hnorm
    have habs : |momentumSeq 4 (1 / 4) 1 16| = u 15 := by
      have habs_u : |u 15| = |momentumSeq 4 (1 / 4) 1 16| := by
        dsimp [u]; rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      rw [← habs_u, abs_of_nonneg (by linarith)]
    rw [habs] at hnorm
    linarith

end Papers.arxiv_2312_14567
