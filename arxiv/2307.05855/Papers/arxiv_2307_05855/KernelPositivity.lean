module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
André L. Marchildon and David W. Zingg, "A Solution to the Ill-Conditioning of Gradient-Enhanced
Covariance Matrices for Gaussian Processes", arXiv:2307.05855 (v1),
https://arxiv.org/abs/2307.05855v1. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2307_05855.KernelDefs

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Data.Fintype.Pi

/-!
# Positive Semidefiniteness, Correlation-Matrix Characterizations, and Trace Nugget Bounds

This module proves positive semidefiniteness of `precondGradKernelMatrix` (`K̃_∇`),
`gradKernelMatrix` (`K_∇`), and `gaussianKernelMatrix` (`K`) via multidimensional real
Hermite-monomial series expansions, establishes that `K` and `K̃_∇` are correlation matrices for
all evaluation sets `X` and hyperparameters `γ` whereas `K_∇` (for `n_x ≥ 1`, `γ > 0`) is a
correlation matrix if and only if `γ = 1`, and proves the trace-based nugget condition-number
bounds (`Eq_etaK`, `Eq_etaKg_w_trace`, `Eq_req_etaKgtil_w_trace`).

## Main declarations

- `Papers.arxiv_2307_05855.posSemidef_precondGradKernelMatrix`,
  `Papers.arxiv_2307_05855.posSemidef_gradKernelMatrix`,
  `Papers.arxiv_2307_05855.posSemidef_gaussianKernelMatrix`.
- `Papers.arxiv_2307_05855.isCorrelationMatrix_gaussianKernelMatrix`,
  `Papers.arxiv_2307_05855.isCorrelationMatrix_precondGradKernelMatrix`,
  `Papers.arxiv_2307_05855.abs_precondGradKernelMatrix_le_one`,
  `Papers.arxiv_2307_05855.isCorrelationMatrix_gradKernelMatrix_iff`.
- `Papers.arxiv_2307_05855.etaK`, `Papers.arxiv_2307_05855.etaKgTrace`,
  `Papers.arxiv_2307_05855.etaKgtilTrace`,
  `Papers.arxiv_2307_05855.l2CondNumber_regCovMatrix_le`,
  `Papers.arxiv_2307_05855.l2CondNumber_gradCovMatrix_le`,
  `Papers.arxiv_2307_05855.l2CondNumber_precondGradCovMatrix_le_of_trace`.

## Source correspondence

- `Sections/paper_core.tex` (`arXiv:2307.05855v1`):
  - `Def_corr_matrix` for `K`, `K_∇`, and `K̃_∇` (l. 39–48, l. 109–115, l. 226–232, l. 299).
  - `Eq_etaK` (l. 325), `Eq_etaKg_w_trace` (l. 327), `Eq_req_etaKgtil_w_trace` (l. 329).

## Formalization Notes

None.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator BigOperators Topology

namespace Papers.arxiv_2307_05855

/-! ### Positive semidefiniteness via real Hermite-monomial series -/

section PositiveSemidefinite

/-- 1D feature function `φ_m(s) = exp(-s²/2) * s^m / √(m!)`. -/
private noncomputable def hermiteFeat (m : ℕ) (s : ℝ) : ℝ :=
  Real.exp (-(s ^ 2 / 2)) * s ^ m / Real.sqrt (Nat.factorial m)

/-- Derivative feature function `φ'_m(s) = exp(-s²/2) * (m s^{m-1} - s^{m+1}) / √(m!)`. -/
private noncomputable def hermiteFeatDeriv (m : ℕ) (s : ℝ) : ℝ :=
  Real.exp (-(s ^ 2 / 2)) *
    ((match m with | 0 => (0 : ℝ) | k + 1 => ((k + 1 : ℕ) : ℝ) * s ^ k) - s ^ (m + 1)) /
    Real.sqrt (Nat.factorial m)

private lemma hasSum_exp_term (u : ℝ) :
    HasSum (fun m : ℕ ↦ u ^ m / (Nat.factorial m : ℝ)) (Real.exp u) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) u
  simpa [Real.exp_eq_exp_ℝ] using h

private lemma hasSum_hermiteFeat_mul (s t : ℝ) :
    HasSum (fun m : ℕ ↦ hermiteFeat m s * hermiteFeat m t)
      (Real.exp (-(1 / 2 : ℝ) * (s - t) ^ 2)) := by
  have h1 := hasSum_exp_term (s * t)
  have h2 := h1.mul_left (Real.exp (-(s ^ 2 / 2)) * Real.exp (-(t ^ 2 / 2)))
  have hval : Real.exp (-(s ^ 2 / 2)) * Real.exp (-(t ^ 2 / 2)) * Real.exp (s * t) =
      Real.exp (-(1 / 2 : ℝ) * (s - t) ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  rw [hval] at h2
  refine h2.congr_fun fun m ↦ ?_
  have hfpos : (0 : ℝ) < (Nat.factorial m : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  rw [hermiteFeat, hermiteFeat, mul_pow]
  have hsq_p : (Real.sqrt (Nat.factorial m)) ^ 2 = (Nat.factorial m : ℝ) :=
    Real.sq_sqrt hfpos.le
  have hne : Real.sqrt (Nat.factorial m) ≠ 0 := Real.sqrt_ne_zero'.mpr hfpos
  have hterm : Real.exp (-(s ^ 2 / 2)) * Real.exp (-(t ^ 2 / 2)) *
        (s ^ m * t ^ m / (Nat.factorial m : ℝ)) =
      Real.exp (-(s ^ 2 / 2)) * s ^ m / Real.sqrt (Nat.factorial m) *
        (Real.exp (-(t ^ 2 / 2)) * t ^ m / Real.sqrt (Nat.factorial m)) := by
    field_simp [hne]
    rw [hsq_p]
  exact hterm.symm

private lemma hasSum_shift_exp_term (u : ℝ) :
    HasSum (fun m : ℕ ↦
        (match m with | 0 => (0 : ℝ) | k + 1 => u ^ k / (Nat.factorial k : ℝ)))
      (Real.exp u) := by
  rw [← hasSum_nat_add_iff' (k := 1)]
  simpa using hasSum_exp_term u

private lemma hasSum_mul_index_exp_term (u : ℝ) :
    HasSum (fun m : ℕ ↦
        (match m with
        | 0 => (0 : ℝ)
        | k + 1 => ((k + 1 : ℕ) : ℝ) * u ^ k / (Nat.factorial k : ℝ)))
      ((1 + u) * Real.exp u) := by
  have h0 := hasSum_exp_term u
  have h1 := (hasSum_shift_exp_term u).mul_left u
  have hsum : HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * u ^ k / (Nat.factorial k : ℝ))
      ((1 + u) * Real.exp u) := by
    have hadd := h0.add h1
    rw [show Real.exp u + u * Real.exp u = (1 + u) * Real.exp u by ring] at hadd
    refine hadd.congr_fun fun k ↦ ?_
    cases k with
    | zero => simp
    | succ j =>
      have hj : (Nat.factorial (j + 1) : ℝ) = ((j + 1 : ℕ) : ℝ) * (Nat.factorial j : ℝ) := by
        exact_mod_cast Nat.factorial_succ j
      have hpos : (0 : ℝ) < (Nat.factorial j : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
      have hjp : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
      rw [hj, pow_succ]
      push_cast
      field_simp [hpos.ne', hjp]
      ring
  rw [← hasSum_nat_add_iff' (k := 1)]
  simpa using hsum

private lemma hasSum_hermiteFeatDeriv_mul (s t : ℝ) :
    HasSum (fun m : ℕ ↦ hermiteFeatDeriv m s * hermiteFeat m t)
      (-(s - t) * Real.exp (-(1 / 2 : ℝ) * (s - t) ^ 2)) := by
  have hA : HasSum (fun m : ℕ ↦
      t * (match m with | 0 => (0 : ℝ) | k + 1 => (s * t) ^ k / (Nat.factorial k : ℝ)))
      (t * Real.exp (s * t)) := (hasSum_shift_exp_term (s * t)).mul_left t
  have hB : HasSum (fun m : ℕ ↦ s * ((s * t) ^ m / (Nat.factorial m : ℝ)))
      (s * Real.exp (s * t)) := (hasSum_exp_term (s * t)).mul_left s
  have hsub := (hA.sub hB).mul_left (Real.exp (-(s ^ 2 / 2)) * Real.exp (-(t ^ 2 / 2)))
  have hval : Real.exp (-(s ^ 2 / 2)) * Real.exp (-(t ^ 2 / 2)) *
        (t * Real.exp (s * t) - s * Real.exp (s * t)) =
      -(s - t) * Real.exp (-(1 / 2 : ℝ) * (s - t) ^ 2) := by
    have he : Real.exp (-(s ^ 2 / 2)) * Real.exp (-(t ^ 2 / 2)) * Real.exp (s * t) =
        Real.exp (-(1 / 2 : ℝ) * (s - t) ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc
      Real.exp (-(s ^ 2 / 2)) * Real.exp (-(t ^ 2 / 2)) *
          (t * Real.exp (s * t) - s * Real.exp (s * t))
        = -(s - t) * (Real.exp (-(s ^ 2 / 2)) * Real.exp (-(t ^ 2 / 2)) * Real.exp (s * t)) := by
          ring
      _ = -(s - t) * Real.exp (-(1 / 2 : ℝ) * (s - t) ^ 2) := by rw [he]
  rw [hval] at hsub
  refine hsub.congr_fun fun m ↦ ?_
  cases m with
  | zero =>
    simp [hermiteFeatDeriv, hermiteFeat]
    ring
  | succ k =>
    have hfpos : (0 : ℝ) < (Nat.factorial (k + 1) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hkpos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hfac : (Nat.factorial (k + 1) : ℝ) = ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by
      exact_mod_cast Nat.factorial_succ k
    have hsq_p : (Real.sqrt (Nat.factorial (k + 1))) ^ 2 = (Nat.factorial (k + 1) : ℝ) :=
      Real.sq_sqrt hfpos.le
    rw [hermiteFeatDeriv, hermiteFeat]
    have hkp : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hne : Real.sqrt (Nat.factorial (k + 1)) ≠ 0 := Real.sqrt_ne_zero'.mpr hfpos
    have hpow_st : (s * t) ^ k = s ^ k * t ^ k := mul_pow s t k
    have hpow_st1 : (s * t) ^ (k + 1) = s ^ k * s * (t ^ k * t) := by
      rw [mul_pow, pow_succ s k, pow_succ t k]
    have hnum : t * ((s * t) ^ k / (Nat.factorial k : ℝ)) -
          s * ((s * t) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) =
        (((k + 1 : ℕ) : ℝ) * s ^ k - s ^ (k + 1 + 1)) * t ^ (k + 1) /
          (Real.sqrt (Nat.factorial (k + 1))) ^ 2 := by
      rw [hsq_p, hfac, hpow_st, hpow_st1, pow_succ s (k + 1), pow_succ s k, pow_succ t k]
      push_cast
      field_simp [hkpos.ne', hkp]
    rw [hnum]
    have hpow_eq : (k.succ + 1 : ℕ) = k + 1 + 1 := rfl
    rw [hpow_eq]
    field_simp [hne]

private lemma hasSum_hermiteFeat_mul_deriv (s t : ℝ) :
    HasSum (fun m : ℕ ↦ hermiteFeat m s * hermiteFeatDeriv m t)
      ((s - t) * Real.exp (-(1 / 2 : ℝ) * (s - t) ^ 2)) := by
  have h := hasSum_hermiteFeatDeriv_mul t s
  have hval : -(t - s) * Real.exp (-(1 / 2 : ℝ) * (t - s) ^ 2) =
      (s - t) * Real.exp (-(1 / 2 : ℝ) * (s - t) ^ 2) := by
    congr 1
    · ring
    · congr 1; ring
  rw [hval] at h
  exact h.congr_fun fun m ↦ mul_comm _ _

private lemma hasSum_hermiteFeatDeriv_mul_deriv (s t : ℝ) :
    HasSum (fun m : ℕ ↦ hermiteFeatDeriv m s * hermiteFeatDeriv m t)
      ((1 - (s - t) ^ 2) * Real.exp (-(1 / 2 : ℝ) * (s - t) ^ 2)) := by
  have h1 := hasSum_mul_index_exp_term (s * t)
  have h2 := (hasSum_shift_exp_term (s * t)).mul_left (s ^ 2 + t ^ 2)
  have h3 : HasSum (fun m : ℕ ↦ (s * t) * ((s * t) ^ m / (Nat.factorial m : ℝ)))
      ((s * t) * Real.exp (s * t)) := (hasSum_exp_term (s * t)).mul_left (s * t)
  have hcomb := ((h1.sub h2).add h3).mul_left (Real.exp (-(s ^ 2 / 2)) * Real.exp (-(t ^ 2 / 2)))
  have hval : Real.exp (-(s ^ 2 / 2)) * Real.exp (-(t ^ 2 / 2)) *
        ((1 + s * t) * Real.exp (s * t) - (s ^ 2 + t ^ 2) * Real.exp (s * t) +
          s * t * Real.exp (s * t)) =
      (1 - (s - t) ^ 2) * Real.exp (-(1 / 2 : ℝ) * (s - t) ^ 2) := by
    have he : Real.exp (-(s ^ 2 / 2)) * Real.exp (-(t ^ 2 / 2)) * Real.exp (s * t) =
        Real.exp (-(1 / 2 : ℝ) * (s - t) ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc
      Real.exp (-(s ^ 2 / 2)) * Real.exp (-(t ^ 2 / 2)) *
          ((1 + s * t) * Real.exp (s * t) - (s ^ 2 + t ^ 2) * Real.exp (s * t) +
            s * t * Real.exp (s * t))
        = (1 - (s - t) ^ 2) *
            (Real.exp (-(s ^ 2 / 2)) * Real.exp (-(t ^ 2 / 2)) * Real.exp (s * t)) := by ring
      _ = (1 - (s - t) ^ 2) * Real.exp (-(1 / 2 : ℝ) * (s - t) ^ 2) := by rw [he]
  rw [hval] at hcomb
  refine hcomb.congr_fun fun m ↦ ?_
  cases m with
  | zero =>
    simp [hermiteFeatDeriv]
    ring
  | succ k =>
    have hfpos : (0 : ℝ) < (Nat.factorial (k + 1) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hkpos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hfac : (Nat.factorial (k + 1) : ℝ) = ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by
      exact_mod_cast Nat.factorial_succ k
    have hsq_p : (Real.sqrt (Nat.factorial (k + 1))) ^ 2 = (Nat.factorial (k + 1) : ℝ) :=
      Real.sq_sqrt hfpos.le
    rw [hermiteFeatDeriv, hermiteFeatDeriv]
    have hkp : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hne : Real.sqrt (Nat.factorial (k + 1)) ≠ 0 := Real.sqrt_ne_zero'.mpr hfpos
    have hpow_st : (s * t) ^ k = s ^ k * t ^ k := mul_pow s t k
    have hpow_st1 : (s * t) ^ (k + 1) = s ^ k * s * (t ^ k * t) := by
      rw [mul_pow, pow_succ s k, pow_succ t k]
    have hnum : ((k + 1 : ℕ) : ℝ) * (s * t) ^ k / (Nat.factorial k : ℝ) -
          (s ^ 2 + t ^ 2) * ((s * t) ^ k / (Nat.factorial k : ℝ)) +
          s * t * ((s * t) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) =
        (((k + 1 : ℕ) : ℝ) * s ^ k - s ^ (k + 1 + 1)) *
          (((k + 1 : ℕ) : ℝ) * t ^ k - t ^ (k + 1 + 1)) /
          (Real.sqrt (Nat.factorial (k + 1))) ^ 2 := by
      rw [hsq_p, hfac, hpow_st, hpow_st1, pow_succ s (k + 1), pow_succ t (k + 1),
        pow_succ s k, pow_succ t k]
      push_cast
      field_simp [hkpos.ne', hkp]
      ring
    rw [hnum]
    have hpow_eq : (k.succ + 1 : ℕ) = k + 1 + 1 := rfl
    rw [hpow_eq]
    field_simp [hne]

private lemma prod_fin_tsum_eq {d : ℕ} (f : Fin d → ℕ → ℝ) (L : Fin d → ℝ)
    (hf : ∀ i, HasSum (f i) (L i)) :
    Filter.Tendsto
      (fun N : ℕ ↦
        ∑ α ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range N), ∏ i : Fin d, f i (α i))
      Filter.atTop (nhds (∏ i : Fin d, L i)) := by
  have heq : ∀ N : ℕ,
      (∑ α ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range N), ∏ i : Fin d, f i (α i)) =
        ∏ i : Fin d, ∑ m ∈ Finset.range N, f i m := fun N ↦ by
    symm
    simpa [Fintype.piFinset] using (Finset.prod_univ_sum (f := fun (i : Fin d) (m : ℕ) ↦ f i m)
      (t := fun _ : Fin d ↦ Finset.range N))
  simp_rw [heq]
  exact tendsto_finsetProd Finset.univ fun i _ ↦ (hf i).tendsto_sum_nat

/-- Multi-dimensional Hermite feature map for the unit-scale gradient-enhanced Gaussian kernel. -/
private noncomputable def multiHermiteFeat {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ)
    (α : Fin d → ℕ) (u : GradIdx n_x d) : ℝ :=
  match u with
  | Sum.inl a => ∏ l : Fin d, hermiteFeat (α l) (X a l)
  | Sum.inr (i, a) =>
      ∏ l : Fin d, if l = i then hermiteFeatDeriv (α l) (X a l) else hermiteFeat (α l) (X a l)

private lemma tendsto_sum_multiHermiteFeat {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ)
    (u v : GradIdx n_x d) :
    Filter.Tendsto
      (fun N : ℕ ↦ ∑ α ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range N),
        multiHermiteFeat X α u * multiHermiteFeat X α v)
      Filter.atTop (nhds (gradKernelMatrix X (fun _ ↦ 1) u v)) := by
  rcases u with a | ⟨i, a⟩ <;> rcases v with b | ⟨j, b⟩
  · have hprod : ∀ α, multiHermiteFeat X α (Sum.inl a) * multiHermiteFeat X α (Sum.inl b) =
        ∏ l : Fin d, hermiteFeat (α l) (X a l) * hermiteFeat (α l) (X b l) := fun α ↦ by
      simp [multiHermiteFeat, Finset.prod_mul_distrib]
    simp_rw [hprod]
    have ht := prod_fin_tsum_eq
      (fun l m ↦ hermiteFeat m (X a l) * hermiteFeat m (X b l))
      (fun l ↦ Real.exp (-(1 / 2 : ℝ) * (X a l - X b l) ^ 2))
      (fun l ↦ hasSum_hermiteFeat_mul (X a l) (X b l))
    convert ht using 2
    rw [gradKernelMatrix_inl_inl, gaussianKernel_eq_prod]
    refine Finset.prod_congr rfl fun l _ ↦ by simp
  · have hprod : ∀ α, multiHermiteFeat X α (Sum.inl a) * multiHermiteFeat X α (Sum.inr (j, b)) =
        ∏ l : Fin d, if l = j then hermiteFeat (α l) (X a l) * hermiteFeatDeriv (α l) (X b l)
          else hermiteFeat (α l) (X a l) * hermiteFeat (α l) (X b l) := fun α ↦ by
      simp only [multiHermiteFeat, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun l _ ↦ by split_ifs <;> rfl
    simp_rw [hprod]
    have ht := prod_fin_tsum_eq
      (fun l m ↦ if l = j then hermiteFeat m (X a l) * hermiteFeatDeriv m (X b l)
        else hermiteFeat m (X a l) * hermiteFeat m (X b l))
      (fun l ↦ (if l = j then X a l - X b l else 1) *
        Real.exp (-(1 / 2 : ℝ) * (X a l - X b l) ^ 2))
      (fun l ↦ by
        by_cases hlj : l = j
        · simp only [hlj, ↓reduceIte]; exact hasSum_hermiteFeat_mul_deriv (X a j) (X b j)
        · simp only [hlj, ↓reduceIte, one_mul]; exact hasSum_hermiteFeat_mul (X a l) (X b l))
    convert ht using 2
    rw [gradKernelMatrix_inl_inr, gaussianKernelDerivRight_def, gaussianKernel_eq_prod,
      Finset.prod_mul_distrib, Finset.prod_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, one_pow, one_mul]
    congr 1
    refine Finset.prod_congr rfl fun l _ ↦ by simp
  · have hprod : ∀ α, multiHermiteFeat X α (Sum.inr (i, a)) * multiHermiteFeat X α (Sum.inl b) =
        ∏ l : Fin d, if l = i then hermiteFeatDeriv (α l) (X a l) * hermiteFeat (α l) (X b l)
          else hermiteFeat (α l) (X a l) * hermiteFeat (α l) (X b l) := fun α ↦ by
      simp only [multiHermiteFeat, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun l _ ↦ by split_ifs <;> rfl
    simp_rw [hprod]
    have ht := prod_fin_tsum_eq
      (fun l m ↦ if l = i then hermiteFeatDeriv m (X a l) * hermiteFeat m (X b l)
        else hermiteFeat m (X a l) * hermiteFeat m (X b l))
      (fun l ↦ (if l = i then -(X a l - X b l) else 1) *
        Real.exp (-(1 / 2 : ℝ) * (X a l - X b l) ^ 2))
      (fun l ↦ by
        by_cases hli : l = i
        · simp only [hli, ↓reduceIte]; exact hasSum_hermiteFeatDeriv_mul (X a i) (X b i)
        · simp only [hli, ↓reduceIte, one_mul]; exact hasSum_hermiteFeat_mul (X a l) (X b l))
    convert ht using 2
    rw [gradKernelMatrix_inr_inl, gaussianKernelDerivLeft_def, gaussianKernel_eq_prod,
      Finset.prod_mul_distrib, Finset.prod_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, one_pow, neg_mul, one_mul, mul_one]
  · have hprod : ∀ α,
        multiHermiteFeat X α (Sum.inr (i, a)) * multiHermiteFeat X α (Sum.inr (j, b)) =
        ∏ l : Fin d,
          (if l = i then hermiteFeatDeriv (α l) (X a l) else hermiteFeat (α l) (X a l)) *
          (if l = j then hermiteFeatDeriv (α l) (X b l) else hermiteFeat (α l) (X b l)) :=
      fun α ↦ by simp only [multiHermiteFeat, Finset.prod_mul_distrib]
    simp_rw [hprod]
    by_cases hij : i = j
    · subst hij
      have ht := prod_fin_tsum_eq
        (fun l m ↦ (if l = i then hermiteFeatDeriv m (X a l) else hermiteFeat m (X a l)) *
          (if l = i then hermiteFeatDeriv m (X b l) else hermiteFeat m (X b l)))
        (fun l ↦ (if l = i then 1 - (X a l - X b l) ^ 2 else 1) *
          Real.exp (-(1 / 2 : ℝ) * (X a l - X b l) ^ 2))
        (fun l ↦ by
          by_cases hli : l = i
          · simp only [hli, ↓reduceIte]
            exact hasSum_hermiteFeatDeriv_mul_deriv (X a i) (X b i)
          · simp only [hli, ↓reduceIte, one_mul]
            exact hasSum_hermiteFeat_mul (X a l) (X b l))
      convert ht using 2
      rw [gradKernelMatrix_inr_inr, gaussianKernelMixedDeriv_def, gaussianKernel_eq_prod,
        Finset.prod_mul_distrib, Finset.prod_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte, one_pow, one_mul, mul_one]
      ring
    · have ht := prod_fin_tsum_eq
        (fun l m ↦ (if l = i then hermiteFeatDeriv m (X a l) else hermiteFeat m (X a l)) *
          (if l = j then hermiteFeatDeriv m (X b l) else hermiteFeat m (X b l)))
        (fun l ↦ (if l = i then -(X a l - X b l) else if l = j then X a l - X b l else 1) *
          Real.exp (-(1 / 2 : ℝ) * (X a l - X b l) ^ 2))
        (fun l ↦ by
          by_cases hli : l = i
          · subst hli
            simp only [↓reduceIte, hij]
            exact hasSum_hermiteFeatDeriv_mul (X a l) (X b l)
          · by_cases hlj : l = j
            · subst hlj
              simp only [↓reduceIte, Ne.symm hij]
              exact hasSum_hermiteFeat_mul_deriv (X a l) (X b l)
            · simp only [hli, hlj, ↓reduceIte, one_mul]
              exact hasSum_hermiteFeat_mul (X a l) (X b l))
      convert ht using 2
      rw [gradKernelMatrix_inr_inr, gaussianKernelMixedDeriv_def, gaussianKernel_eq_prod,
        Finset.prod_mul_distrib]
      have hfactor :
          (∏ l : Fin d, if l = i then -(X a l - X b l) else if l = j then X a l - X b l else 1) =
            -((X a i - X b i) * (X a j - X b j)) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
        have hrem : (∏ l ∈ Finset.univ.erase i,
            if l = i then -(X a l - X b l) else if l = j then X a l - X b l else 1) =
            X a j - X b j := by
          have hjmem : j ∈ Finset.univ.erase i :=
            Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
          rw [Finset.prod_eq_single j]
          · simp [Ne.symm hij]
          · intro l hl hlj
            have hli : l ≠ i := (Finset.mem_erase.mp hl).1
            simp [hli, hlj]
          · intro hj'; exact absurd hjmem hj'
        rw [hrem]; ring
      rw [hfactor]
      simp only [hij, ↓reduceIte, one_pow, one_mul, mul_one, zero_sub]

/-- The unit-hyperparameter gradient-enhanced Gaussian kernel matrix is positive semidefinite. -/
private theorem posSemidef_gradKernelMatrix_one {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ) :
    (gradKernelMatrix X (fun _ ↦ 1)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isSymm_gradKernelMatrix X (fun _ ↦ 1)) ?_
  intro c
  have ht : Filter.Tendsto
      (fun N : ℕ ↦ ∑ α ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range N),
        (∑ u : GradIdx n_x d, c u * multiHermiteFeat X α u) ^ 2)
      Filter.atTop (nhds (c ⬝ᵥ (gradKernelMatrix X (fun _ ↦ 1) *ᵥ c))) := by
    have hquad : ∀ N : ℕ,
        (∑ α ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range N),
          (∑ u : GradIdx n_x d, c u * multiHermiteFeat X α u) ^ 2) =
        ∑ u : GradIdx n_x d, ∑ v : GradIdx n_x d,
          c u * c v * (∑ α ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range N),
            multiHermiteFeat X α u * multiHermiteFeat X α v) := fun N ↦ by
      simp_rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      refine Finset.sum_congr rfl fun α _ ↦ by ring
    simp_rw [hquad]
    have hlim : c ⬝ᵥ (gradKernelMatrix X (fun _ ↦ 1) *ᵥ c) =
        ∑ u : GradIdx n_x d, ∑ v : GradIdx n_x d,
          c u * c v * gradKernelMatrix X (fun _ ↦ 1) u v := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
    rw [hlim]
    refine tendsto_finsetSum Finset.univ fun u _ ↦
      tendsto_finsetSum Finset.univ fun v _ ↦ ?_
    exact (tendsto_sum_multiHermiteFeat X u v).const_mul (c u * c v)
  have hnonneg : ∀ N : ℕ,
      0 ≤ ∑ α ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range N),
        (∑ u : GradIdx n_x d, c u * multiHermiteFeat X α u) ^ 2 :=
    fun N ↦ Finset.sum_nonneg fun α _ ↦ sq_nonneg _
  exact ge_of_tendsto ht (Filter.Eventually.of_forall hnonneg)

/-- **Positive semidefiniteness of `precondGradKernelMatrix`**: for all evaluation points `X` and
all real hyperparameters `γ`, `K̃_∇(X; γ)` is positive semidefinite. -/
theorem posSemidef_precondGradKernelMatrix {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ)
    (γ : Fin d → ℝ) : (precondGradKernelMatrix X γ).PosSemidef := by
  rw [precondGradKernelMatrix_def]
  exact posSemidef_gradKernelMatrix_one (scaledPoints X γ)

/-- **Positive semidefiniteness of `gradKernelMatrix`**: for all evaluation points `X` and all real
hyperparameters `γ`, `K_∇(X; γ)` is positive semidefinite. -/
theorem posSemidef_gradKernelMatrix {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ) :
    (gradKernelMatrix X γ).PosSemidef := by
  rw [gradKernelMatrix_eq_precond_mul X γ]
  have hP : (precondMatrix (n_x := n_x) γ)ᵀ = precondMatrix (n_x := n_x) γ := by
    simp [precondMatrix_def]
  have hcon := (posSemidef_precondGradKernelMatrix X γ).mul_mul_conjTranspose_same
    (precondMatrix (n_x := n_x) γ)
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial, hP] using hcon

/-- **Positive semidefiniteness of `gaussianKernelMatrix`**: `K(X; γ)` is positive semidefinite
as the top-left principal submatrix of `K_∇(X; γ)`. -/
theorem posSemidef_gaussianKernelMatrix {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ) :
    (gaussianKernelMatrix X γ).PosSemidef := by
  have h := (posSemidef_gradKernelMatrix X γ).submatrix (Sum.inl : Fin n_x → GradIdx n_x d)
  have heq : (gradKernelMatrix X γ).submatrix Sum.inl Sum.inl = gaussianKernelMatrix X γ := by
    ext a b; simp
  rwa [heq] at h

/-- The gradient-free Gaussian kernel matrix `K(X; γ)` is always a correlation matrix
(`Def_corr_matrix`). -/
theorem isCorrelationMatrix_gaussianKernelMatrix {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ)
    (γ : Fin d → ℝ) : IsCorrelationMatrix (gaussianKernelMatrix X γ) :=
  isCorrelationMatrix_iff_posSemidef_and_isStandardized.mpr
    ⟨posSemidef_gaussianKernelMatrix X γ, isStandardized_gaussianKernelMatrix X γ⟩

/-- The preconditioned gradient-enhanced kernel matrix `K̃_∇(X; γ)` is always a correlation matrix
(`Sections/paper_core.tex`, Sec. 3). -/
theorem isCorrelationMatrix_precondGradKernelMatrix {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ)
    (γ : Fin d → ℝ) : IsCorrelationMatrix (precondGradKernelMatrix X γ) :=
  isCorrelationMatrix_iff_posSemidef_and_isStandardized.mpr
    ⟨posSemidef_precondGradKernelMatrix X γ, isStandardized_precondGradKernelMatrix X γ⟩

/-- Every entry of `precondGradKernelMatrix X γ` lies in `[-1, 1]`. -/
theorem abs_precondGradKernelMatrix_le_one {n_x d : ℕ} (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ)
    (u v : GradIdx n_x d) : |precondGradKernelMatrix X γ u v| ≤ 1 :=
  abs_le.mpr ((isCorrelationMatrix_iff.mp (isCorrelationMatrix_precondGradKernelMatrix X γ)).1 u v)

/-- For `n_x ≥ 1` and `γ > 0`, the unpreconditioned gradient-enhanced kernel matrix `K_∇(X; γ)` is
a correlation matrix if and only if `γ_j = 1` for all `j` (`Sections/paper_core.tex`, l. 115). -/
theorem isCorrelationMatrix_gradKernelMatrix_iff {n_x d : ℕ} (hn : 0 < n_x)
    (X : Fin n_x → Fin d → ℝ) {γ : Fin d → ℝ} (hγ : ∀ j, 0 < γ j) :
    IsCorrelationMatrix (gradKernelMatrix X γ) ↔ ∀ j, γ j = 1 := by
  rw [isCorrelationMatrix_iff_posSemidef_and_isStandardized]
  constructor
  · rintro ⟨-, hstd⟩ j
    have h1 := hstd (Sum.inr (j, ⟨0, hn⟩))
    rw [gradKernelMatrix_diag] at h1
    nlinarith [hγ j]
  · intro h1
    refine ⟨posSemidef_gradKernelMatrix X γ, fun u ↦ ?_⟩
    rw [gradKernelMatrix_diag]
    rcases u with a | ⟨j, a⟩
    · rfl
    · simp [h1 j]

end PositiveSemidefinite

/-! ### Trace-based nugget bounds (`Eq_etaK`, `Eq_etaKg_w_trace`, `Eq_req_etaKgtil_w_trace`) -/

section TraceNuggetBounds

/-- Sufficient gradient-free nugget `η_K = n_x / (κ_max - 1)` (`Eq_etaK`). -/
noncomputable def etaK (n_x : ℕ) (κ_max : ℝ) : ℝ :=
  (n_x : ℝ) / (κ_max - 1)

/-- Definitional expansion of `etaK`. -/
theorem etaK_def (n_x : ℕ) (κ_max : ℝ) : etaK n_x κ_max = (n_x : ℝ) / (κ_max - 1) := by rfl

/-- Trace-based unpreconditioned gradient-enhanced nugget
`η_{K_∇}(γ) = n_x (∑ γ_j² + 1) / (κ_max - 1)` (`Eq_etaKg_w_trace`). -/
noncomputable def etaKgTrace {d : ℕ} (n_x : ℕ) (γ : Fin d → ℝ) (κ_max : ℝ) : ℝ :=
  (n_x : ℝ) * ((∑ j : Fin d, (γ j) ^ 2) + 1) / (κ_max - 1)

/-- Definitional expansion of `etaKgTrace`. -/
theorem etaKgTrace_def {d : ℕ} (n_x : ℕ) (γ : Fin d → ℝ) (κ_max : ℝ) :
    etaKgTrace n_x γ κ_max = (n_x : ℝ) * ((∑ j : Fin d, (γ j) ^ 2) + 1) / (κ_max - 1) := by
  rfl

/-- Trace-based preconditioned gradient-enhanced nugget
`η_{K̃_∇}^{tr} = n_x (d + 1) / (κ_max - 1)` (`Eq_req_etaKgtil_w_trace`). -/
noncomputable def etaKgtilTrace (n_x d : ℕ) (κ_max : ℝ) : ℝ :=
  (n_x : ℝ) * ((d : ℝ) + 1) / (κ_max - 1)

/-- Definitional expansion of `etaKgtilTrace`. -/
theorem etaKgtilTrace_def (n_x d : ℕ) (κ_max : ℝ) :
    etaKgtilTrace n_x d κ_max = (n_x : ℝ) * ((d : ℝ) + 1) / (κ_max - 1) := by
  rfl

/-- `Eq_etaK`: with `η ≥ n_x / (κ_max - 1)` (`n_x ≥ 1`, `κ_max > 1`, `σ_K ≠ 0`),
`κ₂(Σ(X; γ, η)) ≤ κ_max`. -/
theorem l2CondNumber_regCovMatrix_le {n_x d : ℕ} (hn : 0 < n_x) {σ_K κ_max η : ℝ} (hσ : σ_K ≠ 0)
    (hκ : 1 < κ_max) (hη : etaK n_x κ_max ≤ η) (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ) :
    (regCovMatrix σ_K X γ η).l2CondNumber ≤ κ_max := by
  rw [regCovMatrix_def]
  have hηpos : 0 < η := lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr hn) (sub_pos.mpr hκ)) hη
  have hpsd := posSemidef_gaussianKernelMatrix X γ
  refine l2CondNumber_sq_smul_add_smul_one_le_trace hpsd hσ hκ hηpos ?_
  simpa [trace_gaussianKernelMatrix, etaK_def] using hη

/-- `Eq_etaKg_w_trace`: with `η ≥ n_x (∑ γ_j² + 1) / (κ_max - 1)` (`n_x ≥ 1`, `κ_max > 1`,
`σ_K ≠ 0`), `κ₂(Σ_∇(X; γ, η)) ≤ κ_max`. -/
theorem l2CondNumber_gradCovMatrix_le {n_x d : ℕ} (hn : 0 < n_x) {σ_K κ_max η : ℝ} (hσ : σ_K ≠ 0)
    (hκ : 1 < κ_max) (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ)
    (hη : etaKgTrace n_x γ κ_max ≤ η) :
    (gradCovMatrix σ_K X γ η).l2CondNumber ≤ κ_max := by
  rw [gradCovMatrix_def]
  have htr_pos : 0 < (n_x : ℝ) * ((∑ j : Fin d, (γ j) ^ 2) + 1) := by
    have hsum : 0 ≤ ∑ j : Fin d, (γ j) ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    exact mul_pos (Nat.cast_pos.mpr hn) (by linarith)
  have hηpos : 0 < η := lt_of_lt_of_le (div_pos htr_pos (sub_pos.mpr hκ)) hη
  have hpsd := posSemidef_gradKernelMatrix X γ
  refine l2CondNumber_sq_smul_add_smul_one_le_trace hpsd hσ hκ hηpos ?_
  simpa [trace_gradKernelMatrix, etaKgTrace_def] using hη

/-- `Eq_req_etaKgtil_w_trace`: with `η ≥ n_x (d + 1) / (κ_max - 1)` (`n_x ≥ 1`, `κ_max > 1`,
`σ_K ≠ 0`), `κ₂(Σ̃_∇(X; γ, η)) ≤ κ_max` uniformly for all `γ : Fin d → ℝ`. -/
theorem l2CondNumber_precondGradCovMatrix_le_of_trace {n_x d : ℕ} (hn : 0 < n_x) {σ_K κ_max η : ℝ}
    (hσ : σ_K ≠ 0) (hκ : 1 < κ_max) (hη : etaKgtilTrace n_x d κ_max ≤ η)
    (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ) :
    (precondGradCovMatrix σ_K X γ η).l2CondNumber ≤ κ_max := by
  rw [precondGradCovMatrix_def]
  have htr_pos : 0 < (n_x : ℝ) * ((d : ℝ) + 1) :=
    mul_pos (Nat.cast_pos.mpr hn) (by positivity)
  have hηpos : 0 < η := lt_of_lt_of_le (div_pos htr_pos (sub_pos.mpr hκ)) hη
  have hpsd := posSemidef_precondGradKernelMatrix X γ
  refine l2CondNumber_sq_smul_add_smul_one_le_trace hpsd hσ hκ hηpos ?_
  simpa [trace_precondGradKernelMatrix, etaKgtilTrace_def] using hη

end TraceNuggetBounds

end Papers.arxiv_2307_05855
