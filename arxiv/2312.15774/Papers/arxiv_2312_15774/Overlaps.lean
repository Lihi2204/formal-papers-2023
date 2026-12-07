module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yueqi Sheng, Qiang Wu, "Central limit
   theorem of overlap for the mean field Ghatak–Sherrington model", arXiv:2312.15774 (v2),
   https://arxiv.org/abs/2312.15774, DOI: https://doi.org/10.1063/5.0213436. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15774.Defs

import Mathlib.Tactic

/-!
# Overlaps, Last-Spin Observables, and Site Symmetry

This module formalizes site overlaps $R_{k, l}$, last-spin observables $\epsilon_k$ and
$\epsilon_{k, l}$, truncated overlaps $R^-_{k, l}$, uniform magnitude bounds, and the
site-permutation overlap replacement identity for the mean-field Ghatak-Sherrington model.

## Main declarations

- **Overlaps and last-spin observables**: `overlap`, `lastSpin`, `lastSpinProd`, `overlapMinus`,
  `overlap_comm`, `lastSpinProd_comm`, `overlapMinus_comm`, `overlap_sitePerm`,
  `abs_overlap_le`, `abs_lastSpin_le`, `abs_lastSpinProd_le`, `overlapMinus_eq_sum_init`,
  `abs_overlapMinus_le`, `nu_overlap_mul_eq_lastSpinProd_mul`,
  `nu_overlap_sub_mul_eq_lastSpinProd_sub_mul`.

## Source correspondence

- `main.tex`:
  - Section 3 (`\label{ssec:notation}`, lines 442–510): `overlap`, `lastSpin`, `lastSpinProd`,
    `overlapMinus`, `nu_overlap_mul_eq_lastSpinProd_mul`.
-/

public section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2312_15774

open ProbabilityTheory

/-- Normalized site overlap $R_{k, l} = \frac{1}{N} \sum_{i=1}^N \sigma_i^k \sigma_i^l$ between
replicas `k` and `l` (self-overlap when `k = l`). -/
noncomputable def overlap {N S n : ℕ} (k l : Fin n) (σ : Fin n → Config N S) : ℝ :=
  (∑ i : Fin N, Spin.toReal (σ k i) * Spin.toReal (σ l i)) / (N : ℝ)

theorem overlap_def {N S n : ℕ} (k l : Fin n) (σ : Fin n → Config N S) :
    overlap k l σ = (∑ i : Fin N, Spin.toReal (σ k i) * Spin.toReal (σ l i)) / (N : ℝ) := by rfl

/-- Last-spin coordinate $\epsilon_k := \sigma_N^k$ of replica `k` when `1 ≤ N`. -/
noncomputable def lastSpin {N S n : ℕ} (hN : 1 ≤ N) (k : Fin n) (σ : Fin n → Config N S) : ℝ :=
  Spin.toReal (σ k ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩)

theorem lastSpin_def {N S n : ℕ} (hN : 1 ≤ N) (k : Fin n) (σ : Fin n → Config N S) :
    lastSpin hN k σ = Spin.toReal (σ k ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) := by rfl

/-- Product of last-spin coordinates $\epsilon_{k, l} := \epsilon_k \epsilon_l$ when `1 ≤ N`. -/
noncomputable def lastSpinProd {N S n : ℕ} (hN : 1 ≤ N) (k l : Fin n)
    (σ : Fin n → Config N S) : ℝ :=
  lastSpin hN k σ * lastSpin hN l σ

theorem lastSpinProd_def {N S n : ℕ} (hN : 1 ≤ N) (k l : Fin n) (σ : Fin n → Config N S) :
    lastSpinProd hN k l σ = lastSpin hN k σ * lastSpin hN l σ := by rfl

/-- Truncated overlap $R^-_{k, l} := R_{k, l} - \frac{1}{N} \epsilon_{k, l}$ omitting the last
site contribution. -/
noncomputable def overlapMinus {N S n : ℕ} (hN : 1 ≤ N) (k l : Fin n)
    (σ : Fin n → Config N S) : ℝ :=
  overlap k l σ - lastSpinProd hN k l σ / (N : ℝ)

theorem overlapMinus_def {N S n : ℕ} (hN : 1 ≤ N) (k l : Fin n) (σ : Fin n → Config N S) :
    overlapMinus hN k l σ = overlap k l σ - lastSpinProd hN k l σ / (N : ℝ) := by rfl

theorem overlap_comm {N S n : ℕ} (k l : Fin n) (σ : Fin n → Config N S) :
    overlap k l σ = overlap l k σ := by
  rw [overlap_def, overlap_def]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

theorem lastSpinProd_comm {N S n : ℕ} (hN : 1 ≤ N) (k l : Fin n) (σ : Fin n → Config N S) :
    lastSpinProd hN k l σ = lastSpinProd hN l k σ := by
  rw [lastSpinProd_def, lastSpinProd_def, mul_comm]

theorem overlapMinus_comm {N S n : ℕ} (hN : 1 ≤ N) (k l : Fin n) (σ : Fin n → Config N S) :
    overlapMinus hN k l σ = overlapMinus hN l k σ := by
  rw [overlapMinus_def, overlapMinus_def, overlap_comm, lastSpinProd_comm]

@[simp]
theorem overlap_sitePerm {N S n : ℕ} (π : Equiv.Perm (Fin N)) (k l : Fin n)
    (σ : Fin n → Config N S) :
    overlap k l (fun r ↦ Config.sitePerm π (σ r)) = overlap k l σ := by
  rw [overlap_def, overlap_def]
  simp only [Config.sitePerm_apply]
  congr 1
  exact Equiv.sum_comp π (fun i ↦ Spin.toReal (σ k i) * Spin.toReal (σ l i))

/-- Uniform magnitude bound $|R_{k, l}| \le \mathcal{S}^2$. -/
theorem abs_overlap_le {N S n : ℕ} (k l : Fin n) (σ : Fin n → Config N S) :
    |overlap k l σ| ≤ (S : ℝ) ^ 2 := by
  rw [overlap_def]
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    rw [abs_div, abs_of_pos hN_pos, div_le_iff₀ hN_pos]
    calc
      |∑ i : Fin N, Spin.toReal (σ k i) * Spin.toReal (σ l i)|
        ≤ ∑ i : Fin N, |Spin.toReal (σ k i) * Spin.toReal (σ l i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin N, (S : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul, sq]
          exact mul_le_mul (Spin.abs_toReal_le _) (Spin.abs_toReal_le _)
            (abs_nonneg _) (Nat.cast_nonneg S)
      _ = (S : ℝ) ^ 2 * (N : ℝ) := by simp [mul_comm]

/-- Uniform magnitude bound $|\epsilon_k| \le \mathcal{S}$. -/
theorem abs_lastSpin_le {N S n : ℕ} (hN : 1 ≤ N) (k : Fin n) (σ : Fin n → Config N S) :
    |lastSpin hN k σ| ≤ (S : ℝ) := by
  rw [lastSpin_def]
  exact Spin.abs_toReal_le _

/-- Uniform magnitude bound $|\epsilon_{k, l}| \le \mathcal{S}^2$. -/
theorem abs_lastSpinProd_le {N S n : ℕ} (hN : 1 ≤ N) (k l : Fin n) (σ : Fin n → Config N S) :
    |lastSpinProd hN k l σ| ≤ (S : ℝ) ^ 2 := by
  rw [lastSpinProd_def, abs_mul, sq]
  exact mul_le_mul (abs_lastSpin_le hN k σ) (abs_lastSpin_le hN l σ)
    (abs_nonneg _) (Nat.cast_nonneg S)

/-- Expression of $R^-_{k, l}$ as the normalized sum over the first $N - 1$ sites only. -/
theorem overlapMinus_eq_sum_init {N S n : ℕ} (hN : 1 ≤ N) (k l : Fin n)
    (σ : Fin n → Config N S) :
    overlapMinus hN k l σ =
      (∑ i : Fin (N - 1),
          Spin.toReal (σ k (Fin.castLT i (by omega))) *
            Spin.toReal (σ l (Fin.castLT i (by omega)))) / (N : ℝ) := by
  rw [overlapMinus_def, overlap_def, lastSpinProd_def, lastSpin_def, lastSpin_def, ← sub_div]
  congr 1
  let e : Fin (N - 1 + 1) ≃ Fin N := finCongr (by omega)
  rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc]
  have heLast : e (Fin.last (N - 1)) = ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ := by
    ext; simp [e]
  have heCast : ∀ i : Fin (N - 1), e i.castSucc = Fin.castLT i (by omega) := by
    intro i; ext; simp [e]
  rw [heLast, add_sub_cancel_right]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [heCast]

/-- Uniform magnitude bound $|R^-_{k, l}| \le \mathcal{S}^2$. -/
theorem abs_overlapMinus_le {N S n : ℕ} (hN : 1 ≤ N) (k l : Fin n) (σ : Fin n → Config N S) :
    |overlapMinus hN k l σ| ≤ (S : ℝ) ^ 2 := by
  rw [overlapMinus_eq_sum_init hN k l σ]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  rw [abs_div, abs_of_pos hN_pos, div_le_iff₀ hN_pos]
  calc
    |∑ i : Fin (N - 1),
        Spin.toReal (σ k (Fin.castLT i (by omega))) *
          Spin.toReal (σ l (Fin.castLT i (by omega)))|
      ≤ ∑ i : Fin (N - 1),
          |Spin.toReal (σ k (Fin.castLT i (by omega))) *
            Spin.toReal (σ l (Fin.castLT i (by omega)))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (N - 1), (S : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_mul, sq]
        exact mul_le_mul (Spin.abs_toReal_le _) (Spin.abs_toReal_le _)
          (abs_nonneg _) (Nat.cast_nonneg S)
    _ = ((N - 1 : ℕ) : ℝ) * (S : ℝ) ^ 2 := by simp
    _ ≤ (S : ℝ) ^ 2 * (N : ℝ) := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le N 1)) (sq_nonneg _)

/-- Site-symmetry identity replacing a full overlap $R_{k, l}$ by the last-spin product
$\epsilon_{k, l}$ against any site-permutation-invariant observable $f$. -/
theorem nu_overlap_mul_eq_lastSpinProd_mul {N S n : ℕ} (hN : 1 ≤ N) (β D h : ℝ) (k l : Fin n)
    {f : (Fin n → Config N S) → ℝ}
    (hf : ∀ (π : Equiv.Perm (Fin N)) (σ : Fin n → Config N S),
      f (fun r ↦ Config.sitePerm π (σ r)) = f σ) :
    nu β D h (fun σ ↦ overlap k l σ * f σ) =
      nu β D h (fun σ ↦ lastSpinProd hN k l σ * f σ) := by
  have hsite : ∀ i : Fin N,
      nu β D h (fun σ ↦ Spin.toReal (σ k i) * Spin.toReal (σ l i) * f σ) =
        nu β D h (fun σ ↦ lastSpinProd hN k l σ * f σ) := by
    intro i
    let last : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
    let π := Equiv.swap i last
    rw [← nu_sitePerm β D h π
      (fun σ ↦ Spin.toReal (σ k i) * Spin.toReal (σ l i) * f σ)]
    refine congrArg (nu β D h) ?_
    ext σ
    simp only [Config.sitePerm_apply, π, Equiv.swap_apply_left, hf π σ]
    rfl
  calc
    nu β D h (fun σ ↦ overlap k l σ * f σ)
      = nu β D h (fun σ ↦ (∑ i : Fin N, Spin.toReal (σ k i) * Spin.toReal (σ l i) * f σ) /
          (N : ℝ)) := by
        refine congrArg (nu β D h) ?_
        ext σ
        rw [overlap_def, div_mul_eq_mul_div, Finset.sum_mul]
    _ = (∑ i : Fin N, nu β D h (fun σ ↦ Spin.toReal (σ k i) * Spin.toReal (σ l i) * f σ)) /
          (N : ℝ) := by rw [nu_div_const, nu_finset_sum]
    _ = (∑ _i : Fin N, nu β D h (fun σ ↦ lastSpinProd hN k l σ * f σ)) / (N : ℝ) := by
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ hsite i
    _ = nu β D h (fun σ ↦ lastSpinProd hN k l σ * f σ) := by
        have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        simp [hN_ne]

/-- Centered site-symmetry identity replacing $(R_{k, l} - c) f(\sigma)$ by
$(\epsilon_{k, l} - c) f(\sigma)$ for any site-permutation-invariant observable $f$. -/
theorem nu_overlap_sub_mul_eq_lastSpinProd_sub_mul {N S n : ℕ} (hN : 1 ≤ N) (β D h c : ℝ)
    (k l : Fin n) {f : (Fin n → Config N S) → ℝ}
    (hf : ∀ (π : Equiv.Perm (Fin N)) (σ : Fin n → Config N S),
      f (fun r ↦ Config.sitePerm π (σ r)) = f σ) :
    nu β D h (fun σ ↦ (overlap k l σ - c) * f σ) =
      nu β D h (fun σ ↦ (lastSpinProd hN k l σ - c) * f σ) := by
  have h1 : (fun σ : Fin n → Config N S ↦ (overlap k l σ - c) * f σ) =
      fun σ ↦ overlap k l σ * f σ - c * f σ := by ext σ; ring
  have h2 : (fun σ : Fin n → Config N S ↦ (lastSpinProd hN k l σ - c) * f σ) =
      fun σ ↦ lastSpinProd hN k l σ * f σ - c * f σ := by ext σ; ring
  rw [h1, h2, nu_sub, nu_sub, nu_overlap_mul_eq_lastSpinProd_mul hN β D h k l hf]

end Papers.arxiv_2312_15774
