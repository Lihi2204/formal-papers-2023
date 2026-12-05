module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Z. Kiss, Iacopo Iacopini, Péter L.
   Simon, Nicos Georgiou, "Insights from exact social contagion dynamics on networks with
   higher-order structures", arXiv:2309.12752 (v1), https://arxiv.org/abs/2309.12752v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2309_12752.Hydrodynamic
public import Papers.arxiv_2309_12752.Model

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Non-Vacuity Witnesses for the Simplicial SIS Hydrodynamic Limit Theorems

This module constructs genuine, strictly positive continuous-time Markov chain (CTMC) trajectory
families witnessing the joint hypotheses of `twoSimplex_hydrodynamicLimit`,
`threeSimplex_hydrodynamicLimit`, and `mSimplex_hydrodynamicLimit` on `[0, 1]` with interior
limiting infected fraction `m_I(t) = 1 / 2 ∈ (0, 1)`.

## Main results

- `twoSimplex_hydrodynamicLimit_nonvacuous`: non-degenerate CTMC witness for the `2`-simplex
  hydrodynamic limit at `(T, γ, λ, μ) = (1, 1, 3 / 2, 2)`.
- `threeSimplex_hydrodynamicLimit_nonvacuous`: non-degenerate CTMC witness for the `3`-simplex
  hydrodynamic limit at `(T, γ, λ, μ, θ) = (1, 1, 5 / 4, 2, 6)`.
- `mSimplex_hydrodynamicLimit_nonvacuous`: non-degenerate CTMC witness for the general `M`-simplex
  hydrodynamic limit at `M = 2`, `(T, γ, s₁, s₂) = (1, 1, 3 / 2, 2)`.
-/

public section

namespace Papers.arxiv_2309_12752

open Finset Filter Topology

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedRing
  Matrix.linftyOpNormedAlgebra

/-! ### Matrix-Exponential CTMC Semigroup Positivity and Normalization -/

private noncomputable abbrev matExp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  @NormedSpace.exp (Matrix (Fin n) (Fin n) ℝ)
    Matrix.linftyOpNormedRing.toRing
    PseudoMetricSpace.toUniformSpace.toTopologicalSpace _ A

private noncomputable def matrixExpSol (N : ℕ) (b d : ℕ → ℝ) (p₀ : Fin (N + 1) → ℝ)
    (k : ℕ) (t : ℝ) : ℝ :=
  if hk : k < N + 1 then
    ∑ j : Fin (N + 1), p₀ j * matExp (t • birthDeathGenerator N b d) j ⟨k, hk⟩
  else 0

private lemma matrixExpSol_isKolmogorovSolution (N : ℕ) (b d : ℕ → ℝ) (p₀ : Fin (N + 1) → ℝ) :
    IsKolmogorovSolution N b d (matrixExpSol N b d p₀) :=
  kolmogorov_matrixExp_isKolmogorovSolution b d p₀

private lemma matrixExpSol_zero (N : ℕ) (b d : ℕ → ℝ) (p₀ : Fin (N + 1) → ℝ) (k : ℕ) :
    matrixExpSol N b d p₀ k 0 = if hk : k < N + 1 then p₀ ⟨k, hk⟩ else 0 := by
  unfold matrixExpSol matExp
  split_ifs with hk
  · simp only [zero_smul, NormedSpace.exp_zero, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · rfl

private lemma matrixExpSol_sum_eq_one {N : ℕ} {b d : ℕ → ℝ} (hbN : b N = 0) (hd0 : d 0 = 0)
    {p₀ : Fin (N + 1) → ℝ} (hp₀ : ∑ j : Fin (N + 1), p₀ j = 1) (t : ℝ) :
    ∑ k ∈ Finset.range (N + 1), matrixExpSol N b d p₀ k t = 1 := by
  rw [sum_prob_eq_of_isKolmogorovSolution hbN hd0 (matrixExpSol_isKolmogorovSolution N b d p₀) t,
    ← Fin.sum_univ_eq_sum_range (fun k => matrixExpSol N b d p₀ k 0), ← hp₀]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [matrixExpSol_zero, j.2, dite_true]

private lemma matrix_pow_entry_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) : ∀ m : ℕ, ∀ i j, 0 ≤ (A ^ m) i j
  | 0, i, j => by simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | m + 1, i, j => by
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (matrix_pow_entry_nonneg hA m i k) (hA k j)

private lemma matrix_entry_lipschitz {n : ℕ} (i j : Fin n) :
    LipschitzWith 1 (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) :=
  LipschitzWith.of_dist_le_mul fun M₁ M₂ => by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← coe_nnNorm,
      Matrix.linfty_opNorm_def]
    have h1 : ‖(M₁ - M₂) i j‖₊ ≤ ∑ k : Fin n, ‖(M₁ - M₂) i k‖₊ :=
      Finset.single_le_sum (f := fun k => ‖(M₁ - M₂) i k‖₊)
        (fun _ _ => by positivity) (Finset.mem_univ j)
    have h2 : ∑ k : Fin n, ‖(M₁ - M₂) i k‖₊ ≤
        Finset.univ.sup fun u : Fin n => ∑ k : Fin n, ‖(M₁ - M₂) u k‖₊ :=
      Finset.le_sup (f := fun u : Fin n => ∑ k : Fin n, ‖(M₁ - M₂) u k‖₊) (Finset.mem_univ i)
    exact NNReal.coe_le_coe.mpr (h1.trans h2)

private lemma matrix_sum_apply_aux {n : ℕ} (s : Finset ℕ)
    (f : ℕ → Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (∑ m ∈ s, f m) i j = ∑ m ∈ s, f m i j := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg (f a i j + ·) ih

private lemma matrix_exp_entry_tendsto {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    Tendsto (fun K : ℕ => ∑ m ∈ Finset.range K, ((m.factorial : ℝ)⁻¹) * (A ^ m) i j)
      Filter.atTop (𝓝 (matExp A i j)) := by
  have hhas := NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) A
  have hcomp := ((matrix_entry_lipschitz i j).continuous.tendsto (matExp A)).comp
    hhas.tendsto_sum_nat
  refine hcomp.congr fun K => ?_
  change (∑ m ∈ Finset.range K,
    NormedSpace.expSeries ℝ (Matrix (Fin n) (Fin n) ℝ) m fun _ => A) i j = _
  rw [matrix_sum_apply_aux]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [NormedSpace.expSeries_apply_eq]
  rfl

private lemma matrix_exp_entry_nonneg_of_entry_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (i j : Fin n) :
    0 ≤ matExp A i j :=
  ge_of_tendsto' (matrix_exp_entry_tendsto A i j) fun _ =>
    Finset.sum_nonneg fun m _ =>
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (matrix_pow_entry_nonneg hA m i j)

private lemma matExp_smul_one {n : ℕ} (a : ℝ) :
    matExp (a • (1 : Matrix (Fin n) (Fin n) ℝ)) = Real.exp a • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have hpow : ∀ m : ℕ, (a • (1 : Matrix (Fin n) (Fin n) ℝ)) ^ m =
      (a ^ m) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ih, smul_mul_smul_comm, one_mul, pow_succ]
  ext i j
  have h1 := matrix_exp_entry_tendsto (a • (1 : Matrix (Fin n) (Fin n) ℝ)) i j
  have h2 : Tendsto (fun K : ℕ => ∑ m ∈ Finset.range K, ((m.factorial : ℝ)⁻¹) * (a ^ m))
      Filter.atTop (𝓝 (Real.exp a)) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa only [NormedSpace.expSeries_apply_eq, smul_eq_mul] using
      (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) a).tendsto_sum_nat
  have h2' : Tendsto
      (fun K : ℕ => ∑ m ∈ Finset.range K, ((m.factorial : ℝ)⁻¹) *
        ((a • (1 : Matrix (Fin n) (Fin n) ℝ)) ^ m) i j)
      Filter.atTop (𝓝 ((Real.exp a • (1 : Matrix (Fin n) (Fin n) ℝ)) i j)) := by
    have hmul := h2.mul_const ((1 : Matrix (Fin n) (Fin n) ℝ) i j)
    refine hmul.congr fun K => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hpow m, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  exact tendsto_nhds_unique h1 h2'

private lemma matrix_exp_shift_eq {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (c t : ℝ) :
    Real.exp (t * c) • matExp (t • Q) = matExp (t • (Q + c • 1)) := by
  have hsplit : t • (Q + c • 1) = t • Q + (t * c) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [smul_add, smul_smul]
  have hcomm : Commute (t • Q) ((t * c) • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
    (Commute.one_right (t • Q)).smul_right (t * c)
  have hadd : matExp (t • Q + (t * c) • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      matExp (t • Q) * matExp ((t * c) • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
    NormedSpace.exp_add_of_commute hcomm
  rw [hsplit, hadd, matExp_smul_one, mul_smul_comm, mul_one]

private lemma birthDeathGenerator_entry (N : ℕ) (b d : ℕ → ℝ) (i j : Fin (N + 1)) :
    birthDeathGenerator N b d i j =
      if j.1 = i.1 + 1 then b i.1
      else if i.1 = j.1 + 1 then d i.1
      else if i = j then -(b i.1 + d i.1)
      else 0 :=
  rfl

private lemma birthDeathGenerator_exp_nonneg {N : ℕ} {b d : ℕ → ℝ}
    (hb : ∀ k ≤ N, 0 ≤ b k) (hd : ∀ k ≤ N, 0 ≤ d k) {t : ℝ} (ht : 0 ≤ t)
    (i j : Fin (N + 1)) :
    0 ≤ matExp (t • birthDeathGenerator N b d) i j := by
  let Q := birthDeathGenerator N b d
  let c : ℝ := ∑ k ∈ Finset.range (N + 1), (b k + d k)
  let A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := Q + c • 1
  have hA : ∀ u v : Fin (N + 1), 0 ≤ A u v := by
    intro u v
    have huN : u.1 ≤ N := Nat.lt_succ_iff.mp u.2
    have hle : b u.1 + d u.1 ≤ c :=
      Finset.single_le_sum (fun k hk =>
        add_nonneg (hb k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
          (hd k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))))
        (Finset.mem_range.mpr u.2)
    have hQ : A u v = birthDeathGenerator N b d u v + c * (if u = v then 1 else 0) := by
      simp [A, Q, Matrix.one_apply]
    rw [hQ, birthDeathGenerator_entry]
    by_cases huv : u = v
    · subst huv
      have h1 : ¬ u.1 = u.1 + 1 := by omega
      simp only [h1, ite_false, ite_true, mul_one]
      linarith
    · simp only [huv, ite_false, mul_zero, add_zero]
      split_ifs
      · exact hb u.1 huN
      · exact hd u.1 huN
      · exact le_refl 0
  have hshift := congrArg (fun M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ => M i j)
    (matrix_exp_shift_eq Q c t)
  simp only [Matrix.smul_apply, smul_eq_mul] at hshift
  have hnonneg : 0 ≤ matExp (t • A) i j :=
    matrix_exp_entry_nonneg_of_entry_nonneg (fun u v => mul_nonneg ht (hA u v)) i j
  exact nonneg_of_mul_nonneg_right (hshift.symm ▸ hnonneg) (Real.exp_pos (t * c))

private lemma matrixExpSol_nonneg {N : ℕ} {b d : ℕ → ℝ}
    (hb : ∀ k ≤ N, 0 ≤ b k) (hd : ∀ k ≤ N, 0 ≤ d k)
    {p₀ : Fin (N + 1) → ℝ} (hp₀ : ∀ j, 0 ≤ p₀ j) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    0 ≤ matrixExpSol N b d p₀ k t := by
  unfold matrixExpSol
  split_ifs with hk
  · exact Finset.sum_nonneg fun j _ =>
      mul_nonneg (hp₀ j) (birthDeathGenerator_exp_nonneg hb hd ht j ⟨k, hk⟩)
  · exact le_refl 0

/-! ### Exact Second-Moment Derivative and Zero-Gronwall Concentration -/

private noncomputable def secondMomentHalf (N : ℕ) (q : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), ((k : ℝ) / (N : ℝ) - 1 / 2) ^ 2 * q k

private lemma sum_fn_mul_kolmogorovRhs {N : ℕ} {b d : ℕ → ℝ} (hbN : b N = 0) (hd0 : d 0 = 0)
    (f q : ℕ → ℝ) :
    ∑ k ∈ Finset.range (N + 1), f k * kolmogorovRhs N b d q k =
      ∑ k ∈ Finset.range (N + 1),
        ((f (k + 1) - f k) * b k + (f (k - 1) - f k) * d k) * q k := by
  simp_rw [kolmogorovRhs_apply]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hb :
      ∑ k ∈ Finset.range (N + 1), f k * (if k = 0 then 0 else b (k - 1) * q (k - 1)) =
        ∑ k ∈ Finset.range (N + 1), f (k + 1) * b k * q k := by
    rw [Finset.sum_range_succ']
    simp only [ite_true, mul_zero, add_zero, Nat.add_sub_cancel_right]
    rw [Finset.sum_range_succ, hbN, mul_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
    ring
  have hd :
      ∑ k ∈ Finset.range (N + 1), f k * (if k = N then 0 else d (k + 1) * q (k + 1)) =
        ∑ k ∈ Finset.range (N + 1), f (k - 1) * d k * q k := by
    rw [Finset.sum_range_succ]
    simp only [ite_true, mul_zero, add_zero]
    rw [Finset.sum_range_succ', hd0, mul_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkN : k ≠ N := Nat.ne_of_lt (Finset.mem_range.mp hk)
    simp only [hkN, ite_false, Nat.add_sub_cancel_right]
    ring
  rw [hb, hd, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

private lemma hasDerivAt_secondMomentHalf {N : ℕ} (hN : 1 ≤ N) {b d : ℕ → ℝ}
    (hbN : b N = 0) (hd0 : d 0 = 0) {p : ℕ → ℝ → ℝ}
    (hp : IsKolmogorovSolution N b d p) (t : ℝ) :
    HasDerivAt (fun s => secondMomentHalf N (fun k => p k s))
      (∑ k ∈ Finset.range (N + 1),
        (2 * ((k : ℝ) / (N : ℝ) - 1 / 2) * ((b k - d k) / (N : ℝ)) +
          (b k + d k) / (N : ℝ) ^ 2) * p k t) t := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let f : ℕ → ℝ := fun k => ((k : ℝ) / (N : ℝ) - 1 / 2) ^ 2
  have hsum :
      HasDerivAt (fun s => ∑ k ∈ Finset.range (N + 1), f k * p k s)
        (∑ k ∈ Finset.range (N + 1), f k * kolmogorovRhs N b d (fun j => p j t) k) t :=
    HasDerivAt.fun_sum fun k hk =>
      (hp t k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).const_mul (f k)
  rw [sum_fn_mul_kolmogorovRhs hbN hd0] at hsum
  unfold secondMomentHalf
  convert hsum using 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [f, Nat.cast_zero, zero_div, zero_sub, hd0, mul_zero, add_zero, sub_zero,
      Nat.zero_add, Nat.cast_one]
    field_simp [hN_ne]
    ring
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    simp only [f, Nat.cast_add, Nat.cast_one, Nat.cast_sub hk1]
    field_simp [hN_ne]
    ring

private noncomputable def halfDelta (M : ℕ) : Fin (M + 1) → ℝ :=
  fun j => if j = ⟨M / 2, by omega⟩ then 1 else 0

private lemma halfDelta_secondMomentHalf_le (N : ℕ) :
    ((((N + 1) / 2 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) - 1 / 2) ^ 2 ≤ 1 / ((N + 1 : ℕ) : ℝ) := by
  have hN_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
  have hN_ge1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
  have hlo : 2 * (((N + 1) / 2 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_div_le (N + 1) 2
  have hhi : ((N + 1 : ℕ) : ℝ) ≤ 2 * (((N + 1) / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (by omega : N + 1 ≤ 2 * ((N + 1) / 2) + 1)
  have habs : |(((N + 1) / 2 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) - 1 / 2| ≤
      1 / ((N + 1 : ℕ) : ℝ) := by
    rw [abs_le]
    have h1 : (((N + 1) / 2 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) ≤ 1 / 2 :=
      (div_le_div_iff₀ hN_pos (by norm_num)).mpr (by linarith)
    have h2 : 1 / 2 - 1 / ((N + 1 : ℕ) : ℝ) ≤
        (((N + 1) / 2 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) := by
      have hsub : 1 / 2 - 1 / ((N + 1 : ℕ) : ℝ) =
          (((N + 1 : ℕ) : ℝ) - 2) / (2 * ((N + 1 : ℕ) : ℝ)) := by field_simp [hN_pos.ne']
      rw [hsub, div_le_div_iff₀ (by positivity) hN_pos]
      nlinarith
    exact ⟨by linarith, by linarith⟩
  calc
    ((((N + 1) / 2 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) - 1 / 2) ^ 2
      ≤ (1 / ((N + 1 : ℕ) : ℝ)) ^ 2 := by
        rw [← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg ((((N + 1) / 2 : ℕ) : ℝ) /
          ((N + 1 : ℕ) : ℝ) - 1 / 2)]) habs
    _ ≤ 1 / ((N + 1 : ℕ) : ℝ) := by
        rw [div_pow, one_pow]
        exact div_le_div_of_nonneg_left zero_le_one hN_pos (by nlinarith)

private lemma hydrodynamic_witness_of_drift_bound
    (b d : ℕ → ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hb_nonneg : ∀ N : ℕ, ∀ k ≤ N + 1, 0 ≤ b (N + 1) k)
    (hd_nonneg : ∀ N : ℕ, ∀ k ≤ N + 1, 0 ≤ d (N + 1) k)
    (hb_end : ∀ N : ℕ, b (N + 1) (N + 1) = 0)
    (hd_zero : ∀ N : ℕ, d (N + 1) 0 = 0)
    (hdrift : ∀ N : ℕ, ∀ k : ℕ, k ≤ N + 1 →
      2 * ((k : ℝ) / ((N + 1 : ℕ) : ℝ) - 1 / 2) *
          ((b (N + 1) k - d (N + 1) k) / ((N + 1 : ℕ) : ℝ)) +
        (b (N + 1) k + d (N + 1) k) / ((N + 1 : ℕ) : ℝ) ^ 2 ≤
          C / ((N + 1 : ℕ) : ℝ)) :
    ∃ p : ℕ → ℕ → ℝ → ℝ,
      (∀ N, IsKolmogorovSolution (N + 1) (b (N + 1)) (d (N + 1)) (p (N + 1))) ∧
      (∀ N, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k ≤ N + 1, 0 ≤ p (N + 1) k t) ∧
      (∀ N, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∑ k ∈ Finset.range (N + 2), p (N + 1) k t = 1) ∧
      TendstoUniformlyOn
        (fun N t => expectedFraction (N + 1) (fun k => p (N + 1) k t))
        (fun _ => 1 / 2) Filter.atTop (Set.Icc (0 : ℝ) 1) ∧
      (∀ ε > 0, ∃ N₀, ∀ N ≥ N₀, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ∑ k ∈ Finset.range (N + 2),
          |(k : ℝ) / ((N + 1 : ℕ) : ℝ) -
            expectedFraction (N + 1) (fun j => p (N + 1) j t)| *
            p (N + 1) k t < ε) := by
  let p : ℕ → ℕ → ℝ → ℝ := fun M => matrixExpSol M (b M) (d M) (halfDelta M)
  have hdelta_nonneg : ∀ M j, 0 ≤ halfDelta M j := fun M j => by
    unfold halfDelta; split_ifs <;> norm_num
  have hdelta_sum : ∀ M, ∑ j : Fin (M + 1), halfDelta M j = 1 := fun M => by
    unfold halfDelta; rw [Finset.sum_ite_eq']; simp
  have hp_sol : ∀ N, IsKolmogorovSolution (N + 1) (b (N + 1)) (d (N + 1)) (p (N + 1)) :=
    fun N => kolmogorov_matrixExp_isKolmogorovSolution (b (N + 1)) (d (N + 1)) (halfDelta (N + 1))
  have hp_nonneg : ∀ N, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k ≤ N + 1, 0 ≤ p (N + 1) k t :=
    fun N t ht k _ => matrixExpSol_nonneg (hb_nonneg N) (hd_nonneg N) (hdelta_nonneg (N + 1)) ht.1 k
  have hp_sum : ∀ N, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∑ k ∈ Finset.range (N + 2), p (N + 1) k t = 1 :=
    fun N t _ => matrixExpSol_sum_eq_one (hb_end N) (hd_zero N) (hdelta_sum (N + 1)) t
  have hV_bound : ∀ N, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      secondMomentHalf (N + 1) (fun k => p (N + 1) k t) ≤ (1 + C) / ((N + 1 : ℕ) : ℝ) := by
    intro N t ht
    have hN_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
    let V : ℝ → ℝ := fun s => secondMomentHalf (N + 1) (fun k => p (N + 1) k s)
    let V' : ℝ → ℝ := fun s => ∑ k ∈ Finset.range (N + 2),
      (2 * ((k : ℝ) / ((N + 1 : ℕ) : ℝ) - 1 / 2) *
          ((b (N + 1) k - d (N + 1) k) / ((N + 1 : ℕ) : ℝ)) +
        (b (N + 1) k + d (N + 1) k) / ((N + 1 : ℕ) : ℝ) ^ 2) * p (N + 1) k s
    have hV_deriv : ∀ s : ℝ, HasDerivAt V (V' s) s :=
      fun s => hasDerivAt_secondMomentHalf (Nat.succ_pos N) (hb_end N) (hd_zero N) (hp_sol N) s
    have hV0 : V 0 ≤ 1 / ((N + 1 : ℕ) : ℝ) := by
      have hV0_eq : V 0 = ((((N + 1) / 2 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) - 1 / 2) ^ 2 := by
        simp only [V, secondMomentHalf]
        rw [← Fin.sum_univ_eq_sum_range]
        have hterm : ∀ j : Fin (N + 2),
            ((j.1 : ℝ) / ((N + 1 : ℕ) : ℝ) - 1 / 2) ^ 2 * p (N + 1) j.1 0 =
              if j = ⟨(N + 1) / 2, by omega⟩ then
                ((j.1 : ℝ) / ((N + 1 : ℕ) : ℝ) - 1 / 2) ^ 2 else 0 := fun j => by
          simp only [p, matrixExpSol_zero, j.2, dite_true, halfDelta, mul_ite, mul_one, mul_zero]
        simp_rw [hterm]
        rw [Finset.sum_ite_eq']
        simp
      rw [hV0_eq]
      exact halfDelta_secondMomentHalf_le N
    have hV'_le : ∀ s ∈ Set.Icc (0 : ℝ) 1, V' s ≤ C / ((N + 1 : ℕ) : ℝ) := fun s hs => by
      calc
        V' s ≤ ∑ k ∈ Finset.range (N + 2), (C / ((N + 1 : ℕ) : ℝ)) * p (N + 1) k s :=
          Finset.sum_le_sum fun k hk =>
            mul_le_mul_of_nonneg_right (hdrift N k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
              (hp_nonneg N s hs k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
        _ = C / ((N + 1 : ℕ) : ℝ) := by rw [← Finset.mul_sum, hp_sum N s hs, mul_one]
    have hVt : V t ≤ V 0 + C / ((N + 1 : ℕ) : ℝ) := by
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · linarith [div_nonneg hC hN_pos.le]
      · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope V V' ht_pos
          (fun s _ => (hV_deriv s).continuousAt.continuousWithinAt) (fun s _ => hV_deriv s)
        have hV'c := hV'_le c ⟨le_of_lt hc.1, le_of_lt (hc.2.trans_le ht.2)⟩
        rw [sub_zero] at hslope
        have hmul : V t - V 0 = V' c * t := ((eq_div_iff ht_pos.ne').mp hslope).symm
        nlinarith [div_nonneg hC hN_pos.le, ht.1, ht.2]
    have hadd : 1 / ((N + 1 : ℕ) : ℝ) + C / ((N + 1 : ℕ) : ℝ) =
        (1 + C) / ((N + 1 : ℕ) : ℝ) := by ring
    linarith
  have hE_unif : ∀ ε > 0, ∃ N₀, ∀ N ≥ N₀, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∑ k ∈ Finset.range (N + 2),
        |(k : ℝ) / ((N + 1 : ℕ) : ℝ) - 1 / 2| * p (N + 1) k t < ε := by
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((1 + C) / (ε ^ 2))
    refine ⟨N₀, fun N hN t ht => ?_⟩
    have hN_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
    have hN_gt : (1 + C) / (ε ^ 2) < ((N + 1 : ℕ) : ℝ) := by
      have : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
      push_cast; linarith
    have hpoint : ∀ u : ℝ, |u| ≤ ε / 2 + u ^ 2 / (2 * ε) := fun u => by
      have hsq : 0 ≤ (|u| - ε) ^ 2 := sq_nonneg _
      rw [sub_sq, sq_abs] at hsq
      have hdiv := div_le_div_of_nonneg_right (show 2 * ε * |u| ≤ ε ^ 2 + u ^ 2 by linarith)
        (by positivity : (0 : ℝ) ≤ 2 * ε)
      have hlhs : 2 * ε * |u| / (2 * ε) = |u| := by field_simp [hε.ne']
      have hrhs : (ε ^ 2 + u ^ 2) / (2 * ε) = ε / 2 + u ^ 2 / (2 * ε) := by field_simp [hε.ne']
      linarith
    have hsum_le :
        ∑ k ∈ Finset.range (N + 2), |(k : ℝ) / ((N + 1 : ℕ) : ℝ) - 1 / 2| * p (N + 1) k t ≤
          ε / 2 + secondMomentHalf (N + 1) (fun k => p (N + 1) k t) / (2 * ε) := by
      calc
        ∑ k ∈ Finset.range (N + 2), |(k : ℝ) / ((N + 1 : ℕ) : ℝ) - 1 / 2| * p (N + 1) k t
          ≤ ∑ k ∈ Finset.range (N + 2),
              (ε / 2 + ((k : ℝ) / ((N + 1 : ℕ) : ℝ) - 1 / 2) ^ 2 / (2 * ε)) * p (N + 1) k t :=
            Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (hpoint _)
              (hp_nonneg N t ht k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
        _ = ε / 2 + secondMomentHalf (N + 1) (fun k => p (N + 1) k t) / (2 * ε) := by
            simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, div_mul_eq_mul_div,
              ← Finset.sum_div, secondMomentHalf, hp_sum N t ht, mul_one]
    have htail : secondMomentHalf (N + 1) (fun k => p (N + 1) k t) / (2 * ε) < ε / 2 := by
      have h1 := div_le_div_of_nonneg_right (hV_bound N t ht) (by positivity : (0 : ℝ) ≤ 2 * ε)
      have h2 : ((1 + C) / ((N + 1 : ℕ) : ℝ)) / (2 * ε) < ε / 2 := by
        rw [div_div, div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
        have := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hN_gt
        nlinarith
      exact lt_of_le_of_lt h1 h2
    linarith
  have hm_diff_le : ∀ N, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |expectedFraction (N + 1) (fun k => p (N + 1) k t) - 1 / 2| ≤
        ∑ k ∈ Finset.range (N + 2),
          |(k : ℝ) / ((N + 1 : ℕ) : ℝ) - 1 / 2| * p (N + 1) k t := fun N t ht => by
    have hdiff : expectedFraction (N + 1) (fun k => p (N + 1) k t) - 1 / 2 =
        ∑ k ∈ Finset.range (N + 2), ((k : ℝ) / ((N + 1 : ℕ) : ℝ) - 1 / 2) * p (N + 1) k t := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, div_mul_eq_mul_div, ← Finset.sum_div,
        ← Finset.mul_sum, hp_sum N t ht, mul_one]
      rfl
    rw [hdiff]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    rw [abs_mul, abs_of_nonneg (hp_nonneg N t ht k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))]
  refine ⟨p, hp_sol, hp_nonneg, hp_sum, ?_, ?_⟩
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := hE_unif ε hε
    refine Filter.eventually_atTop.mpr ⟨N₀, fun N hN t ht => ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    exact lt_of_le_of_lt (hm_diff_le N t ht) (hN₀ N hN t ht)
  · intro ε hε
    obtain ⟨N₀, hN₀⟩ := hE_unif (ε / 2) (by linarith)
    refine ⟨N₀, fun N hN t ht => ?_⟩
    have htri :
        ∑ k ∈ Finset.range (N + 2),
            |(k : ℝ) / ((N + 1 : ℕ) : ℝ) -
              expectedFraction (N + 1) (fun j => p (N + 1) j t)| * p (N + 1) k t ≤
          2 * ∑ k ∈ Finset.range (N + 2),
            |(k : ℝ) / ((N + 1 : ℕ) : ℝ) - 1 / 2| * p (N + 1) k t := by
      calc
        ∑ k ∈ Finset.range (N + 2),
            |(k : ℝ) / ((N + 1 : ℕ) : ℝ) -
              expectedFraction (N + 1) (fun j => p (N + 1) j t)| * p (N + 1) k t
          ≤ ∑ k ∈ Finset.range (N + 2),
              (|(k : ℝ) / ((N + 1 : ℕ) : ℝ) - 1 / 2| +
                |expectedFraction (N + 1) (fun j => p (N + 1) j t) - 1 / 2|) *
                p (N + 1) k t :=
            Finset.sum_le_sum fun k hk =>
              mul_le_mul_of_nonneg_right
                (by
                  have h1 := abs_sub_le ((k : ℝ) / ((N + 1 : ℕ) : ℝ)) (1 / 2)
                    (expectedFraction (N + 1) (fun j => p (N + 1) j t))
                  rwa [abs_sub_comm (1 / 2)] at h1)
                (hp_nonneg N t ht k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
        _ = (∑ k ∈ Finset.range (N + 2),
              |(k : ℝ) / ((N + 1 : ℕ) : ℝ) - 1 / 2| * p (N + 1) k t) +
              |expectedFraction (N + 1) (fun j => p (N + 1) j t) - 1 / 2| := by
            simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hp_sum N t ht, mul_one]
        _ ≤ 2 * ∑ k ∈ Finset.range (N + 2),
              |(k : ℝ) / ((N + 1 : ℕ) : ℝ) - 1 / 2| * p (N + 1) k t := by
            linarith [hm_diff_le N t ht]
    linarith [hN₀ N hN t ht]

/-! ### Non-Vacuity Witnesses for the 2-, 3-, and M-Simplex Hydrodynamic Limits -/

private lemma cast_choose_two_eq (k : ℕ) :
    (Nat.choose k 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, ih, Nat.cast_add, Nat.cast_one]
    ring

private lemma cast_choose_three_eq (k : ℕ) :
    (Nat.choose k 3 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) / 6 := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.cast_add, ih, cast_choose_two_eq, Nat.cast_add, Nat.cast_one]
    ring

private lemma pairwiseBirthRate_div_le {N k : ℕ} (hk : k ≤ N + 1) {lam : ℝ} (hlam : 0 ≤ lam) :
    pairwiseBirthRate (N + 1) (lam * ((N + 1 : ℕ) : ℝ)⁻¹) k / ((N + 1 : ℕ) : ℝ) ≤ lam := by
  have hN_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
  set y : ℝ := (k : ℝ) / ((N + 1 : ℕ) : ℝ)
  have hy0 : 0 ≤ y := div_nonneg (Nat.cast_nonneg k) hN_pos.le
  have hy1 : y ≤ 1 := (div_le_one hN_pos).mpr (Nat.cast_le.mpr hk)
  have heq : pairwiseBirthRate (N + 1) (lam * ((N + 1 : ℕ) : ℝ)⁻¹) k / ((N + 1 : ℕ) : ℝ) =
      lam * (y * (1 - y)) := by
    simp only [pairwiseBirthRate_apply, Nat.cast_sub hk, y]; field_simp [hN_pos.ne']
  rw [heq]
  exact mul_le_of_le_one_right hlam (by nlinarith)

private lemma triangleBirthRate_div_le {N k : ℕ} (hk : k ≤ N + 1) {μ : ℝ} (hμ : 0 ≤ μ) :
    triangleBirthRate (N + 1) (μ * (((N + 1 : ℕ) : ℝ) ^ 2)⁻¹) k / ((N + 1 : ℕ) : ℝ) ≤
      μ / 2 := by
  have hN_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
  have h1 : (Nat.choose k 2 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ 2 / 2 := by
    rw [cast_choose_two_eq]
    have hk_le : (k : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hk
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have h2 : ((N + 1 - k : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le (N + 1) k
  rw [triangleBirthRate_apply]
  have hmul : μ * (((N + 1 : ℕ) : ℝ) ^ 2)⁻¹ * (Nat.choose k 2 : ℝ) *
      ((N + 1 - k : ℕ) : ℝ) ≤ μ * (((N + 1 : ℕ) : ℝ) ^ 2)⁻¹ *
      (((N + 1 : ℕ) : ℝ) ^ 2 / 2) * ((N + 1 : ℕ) : ℝ) := by gcongr
  calc
    μ * (((N + 1 : ℕ) : ℝ) ^ 2)⁻¹ * (Nat.choose k 2 : ℝ) *
        ((N + 1 - k : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)
      ≤ μ * (((N + 1 : ℕ) : ℝ) ^ 2)⁻¹ * (((N + 1 : ℕ) : ℝ) ^ 2 / 2) *
          ((N + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) := div_le_div_of_nonneg_right hmul hN_pos.le
    _ = μ / 2 := by field_simp [hN_pos.ne']

private lemma tetrahedronBirthRate_div_le {N k : ℕ} (hk : k ≤ N + 1) {θ : ℝ} (hθ : 0 ≤ θ) :
    tetrahedronBirthRate (N + 1) (θ * (((N + 1 : ℕ) : ℝ) ^ 3)⁻¹) k / ((N + 1 : ℕ) : ℝ) ≤
      θ / 6 := by
  rcases lt_or_ge k 3 with hk3 | hk3
  · rw [tetrahedronBirthRate_of_lt_three hk3, zero_div]; linarith
  · have hN_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
    have h1 : (Nat.choose k 3 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ 3 / 6 := by
      rw [cast_choose_three_eq]
      have hk_le : (k : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hk
      have hk3_r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
      have hp1 : (k : ℝ) * ((k : ℝ) - 1) ≤ ((N + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
      have hp2 : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) := by nlinarith
      nlinarith
    have h2 : ((N + 1 - k : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le (N + 1) k
    rw [tetrahedronBirthRate_apply]
    have hmul : θ * (((N + 1 : ℕ) : ℝ) ^ 3)⁻¹ * (Nat.choose k 3 : ℝ) *
        ((N + 1 - k : ℕ) : ℝ) ≤ θ * (((N + 1 : ℕ) : ℝ) ^ 3)⁻¹ *
        (((N + 1 : ℕ) : ℝ) ^ 3 / 6) * ((N + 1 : ℕ) : ℝ) := by gcongr
    calc
      θ * (((N + 1 : ℕ) : ℝ) ^ 3)⁻¹ * (Nat.choose k 3 : ℝ) *
          ((N + 1 - k : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)
        ≤ θ * (((N + 1 : ℕ) : ℝ) ^ 3)⁻¹ * (((N + 1 : ℕ) : ℝ) ^ 3 / 6) *
            ((N + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) := div_le_div_of_nonneg_right hmul hN_pos.le
      _ = θ / 6 := by field_simp [hN_pos.ne']

private lemma twoSimplex_drift_bound (N k : ℕ) (hk : k ≤ N + 1) :
    let b : ℕ → ℝ := fun j =>
      pairwiseBirthRate (N + 1) ((3 / 2 : ℝ) * ((N + 1 : ℕ) : ℝ)⁻¹) j +
        triangleBirthRate (N + 1) ((2 : ℝ) * (((N + 1 : ℕ) : ℝ) ^ 2)⁻¹) j
    let d : ℕ → ℝ := recoveryRate 1
    2 * ((k : ℝ) / ((N + 1 : ℕ) : ℝ) - 1 / 2) * ((b k - d k) / ((N + 1 : ℕ) : ℝ)) +
      (b k + d k) / ((N + 1 : ℕ) : ℝ) ^ 2 ≤ 6 / ((N + 1 : ℕ) : ℝ) := by
  intro b d
  have hN_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
  set y : ℝ := (k : ℝ) / ((N + 1 : ℕ) : ℝ)
  have hy0 : 0 ≤ y := div_nonneg (Nat.cast_nonneg k) hN_pos.le
  have hy1 : y ≤ 1 := (div_le_one hN_pos).mpr (Nat.cast_le.mpr hk)
  have hbk : b k / ((N + 1 : ℕ) : ℝ) =
      (3 / 2) * y * (1 - y) + y * (y - 1 / ((N + 1 : ℕ) : ℝ)) * (1 - y) := by
    simp only [b, pairwiseBirthRate_apply, triangleBirthRate_apply, cast_choose_two_eq,
      Nat.cast_sub hk, y]
    field_simp [hN_pos.ne']
  have hdk : d k / ((N + 1 : ℕ) : ℝ) = y := by simp only [d, recoveryRate_apply, one_mul, y]
  have hdiff : (b k - d k) / ((N + 1 : ℕ) : ℝ) =
      (y - 1 / 2) * (-y ^ 2 - y) - (1 / ((N + 1 : ℕ) : ℝ)) * (y * (1 - y)) := by
    rw [sub_div, hbk, hdk]; ring
  have hterm1 : 2 * (y - 1 / 2) * ((y - 1 / 2) * (-y ^ 2 - y)) ≤ 0 := by
    nlinarith [sq_nonneg (y - 1 / 2), sq_nonneg y]
  have hrem : -(2 * (y - 1 / 2) * ((1 / ((N + 1 : ℕ) : ℝ)) * (y * (1 - y)))) ≤
      1 / ((N + 1 : ℕ) : ℝ) := by
    have hinv0 : 0 ≤ 1 / ((N + 1 : ℕ) : ℝ) := by positivity
    have hyy0 : 0 ≤ y * (1 - y) := mul_nonneg hy0 (by linarith)
    have hyy1 : y * (1 - y) ≤ 1 := by nlinarith
    have hprod_le : (1 / ((N + 1 : ℕ) : ℝ)) * (y * (1 - y)) ≤ 1 / ((N + 1 : ℕ) : ℝ) := by
      nlinarith
    have hprod_ge : 0 ≤ (1 / ((N + 1 : ℕ) : ℝ)) * (y * (1 - y)) := mul_nonneg hinv0 hyy0
    nlinarith
  have hsum_le : (b k + d k) / ((N + 1 : ℕ) : ℝ) ^ 2 ≤ 5 / ((N + 1 : ℕ) : ℝ) := by
    rw [show (b k + d k) / ((N + 1 : ℕ) : ℝ) ^ 2 =
      (b k / ((N + 1 : ℕ) : ℝ) + d k / ((N + 1 : ℕ) : ℝ)) / ((N + 1 : ℕ) : ℝ) by
        field_simp [hN_pos.ne']]
    refine div_le_div_of_nonneg_right ?_ hN_pos.le
    have hpair := pairwiseBirthRate_div_le hk (by norm_num : (0 : ℝ) ≤ 3 / 2)
    have htri := triangleBirthRate_div_le hk (by norm_num : (0 : ℝ) ≤ 2)
    have hb_div : b k / ((N + 1 : ℕ) : ℝ) =
        pairwiseBirthRate (N + 1) ((3 / 2 : ℝ) * ((N + 1 : ℕ) : ℝ)⁻¹) k / ((N + 1 : ℕ) : ℝ) +
        triangleBirthRate (N + 1) ((2 : ℝ) * (((N + 1 : ℕ) : ℝ) ^ 2)⁻¹) k / ((N + 1 : ℕ) : ℝ) :=
      add_div _ _ _
    linarith
  have hsplit : 2 * (y - 1 / 2) * ((b k - d k) / ((N + 1 : ℕ) : ℝ)) =
      2 * (y - 1 / 2) * ((y - 1 / 2) * (-y ^ 2 - y)) -
        2 * (y - 1 / 2) * ((1 / ((N + 1 : ℕ) : ℝ)) * (y * (1 - y))) := by rw [hdiff]; ring
  have h6 : 1 / ((N + 1 : ℕ) : ℝ) + 5 / ((N + 1 : ℕ) : ℝ) = 6 / ((N + 1 : ℕ) : ℝ) := by ring
  linarith

private lemma threeSimplex_rem_bound {N k : ℕ} (hk : k ≤ N + 1) :
    let y : ℝ := (k : ℝ) / ((N + 1 : ℕ) : ℝ)
    2 * (y - 1 / 2) * ((1 - y) * (-(1 / ((N + 1 : ℕ) : ℝ)) * y -
      (3 / ((N + 1 : ℕ) : ℝ)) * y ^ 2 + (2 / ((N + 1 : ℕ) : ℝ) ^ 2) * y)) ≤
        6 / ((N + 1 : ℕ) : ℝ) := by
  intro y
  have hN_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
  have hN_ge1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
  have hy0 : 0 ≤ y := div_nonneg (Nat.cast_nonneg k) hN_pos.le
  have hy1 : y ≤ 1 := (div_le_one hN_pos).mpr (Nat.cast_le.mpr hk)
  have hinv2 : 2 / ((N + 1 : ℕ) : ℝ) ^ 2 ≤ 2 / ((N + 1 : ℕ) : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) hN_pos (by nlinarith)
  set r : ℝ := -(1 / ((N + 1 : ℕ) : ℝ)) * y - (3 / ((N + 1 : ℕ) : ℝ)) * y ^ 2 +
    (2 / ((N + 1 : ℕ) : ℝ) ^ 2) * y
  have hr_abs : |r| ≤ 6 / ((N + 1 : ℕ) : ℝ) := by
    have htri1 := abs_add_le
      (-(1 / ((N + 1 : ℕ) : ℝ)) * y - (3 / ((N + 1 : ℕ) : ℝ)) * y ^ 2)
      ((2 / ((N + 1 : ℕ) : ℝ) ^ 2) * y)
    have htri2 := abs_sub (-(1 / ((N + 1 : ℕ) : ℝ)) * y) ((3 / ((N + 1 : ℕ) : ℝ)) * y ^ 2)
    have ha : |-(1 / ((N + 1 : ℕ) : ℝ)) * y| ≤ 1 / ((N + 1 : ℕ) : ℝ) := by
      rw [abs_mul, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg hy0]
      nlinarith [div_nonneg zero_le_one hN_pos.le]
    have hb' : |(3 / ((N + 1 : ℕ) : ℝ)) * y ^ 2| ≤ 3 / ((N + 1 : ℕ) : ℝ) := by
      rw [abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (sq_nonneg y)]
      nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 3) hN_pos.le, show y ^ 2 ≤ 1 by nlinarith]
    have hc' : |(2 / ((N + 1 : ℕ) : ℝ) ^ 2) * y| ≤ 2 / ((N + 1 : ℕ) : ℝ) := by
      rw [abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hy0]
      nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg ((N + 1 : ℕ) : ℝ))]
    have hsum6 : 1 / ((N + 1 : ℕ) : ℝ) + 3 / ((N + 1 : ℕ) : ℝ) + 2 / ((N + 1 : ℕ) : ℝ) =
        6 / ((N + 1 : ℕ) : ℝ) := by ring
    dsimp [r]; linarith
  have hprod_abs : |2 * (y - 1 / 2) * ((1 - y) * r)| ≤ 6 / ((N + 1 : ℕ) : ℝ) := by
    rw [abs_mul (2 * (y - 1 / 2)), abs_mul (1 - y), abs_of_nonneg (by linarith : 0 ≤ 1 - y)]
    have habs_y : |2 * (y - 1 / 2)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have h1y_r : (1 - y) * |r| ≤ 6 / ((N + 1 : ℕ) : ℝ) := by nlinarith [abs_nonneg r]
    nlinarith [abs_nonneg (2 * (y - 1 / 2)), mul_nonneg (show 0 ≤ 1 - y by linarith) (abs_nonneg r)]
  exact (le_abs_self _).trans hprod_abs

private lemma threeSimplex_drift_bound (N k : ℕ) (hk : k ≤ N + 1) :
    let b : ℕ → ℝ := fun j =>
      pairwiseBirthRate (N + 1) ((5 / 4 : ℝ) * ((N + 1 : ℕ) : ℝ)⁻¹) j +
        triangleBirthRate (N + 1) ((2 : ℝ) * (((N + 1 : ℕ) : ℝ) ^ 2)⁻¹) j +
        tetrahedronBirthRate (N + 1) ((6 : ℝ) * (((N + 1 : ℕ) : ℝ) ^ 3)⁻¹) j
    let d : ℕ → ℝ := recoveryRate 1
    2 * ((k : ℝ) / ((N + 1 : ℕ) : ℝ) - 1 / 2) * ((b k - d k) / ((N + 1 : ℕ) : ℝ)) +
      (b k + d k) / ((N + 1 : ℕ) : ℝ) ^ 2 ≤ 17 / ((N + 1 : ℕ) : ℝ) := by
  intro b d
  have hN_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
  set y : ℝ := (k : ℝ) / ((N + 1 : ℕ) : ℝ)
  have hy0 : 0 ≤ y := div_nonneg (Nat.cast_nonneg k) hN_pos.le
  have hy1 : y ≤ 1 := (div_le_one hN_pos).mpr (Nat.cast_le.mpr hk)
  have hbk : b k / ((N + 1 : ℕ) : ℝ) =
      (5 / 4) * y * (1 - y) + y * (y - 1 / ((N + 1 : ℕ) : ℝ)) * (1 - y) +
        y * (y - 1 / ((N + 1 : ℕ) : ℝ)) * (y - 2 / ((N + 1 : ℕ) : ℝ)) * (1 - y) := by
    simp only [b, pairwiseBirthRate_apply, triangleBirthRate_apply, tetrahedronBirthRate_apply,
      cast_choose_two_eq, cast_choose_three_eq, Nat.cast_sub hk, y]
    field_simp [hN_pos.ne']
  have hdk : d k / ((N + 1 : ℕ) : ℝ) = y := by simp only [d, recoveryRate_apply, one_mul, y]
  have hdiff : (b k - d k) / ((N + 1 : ℕ) : ℝ) =
      (y - 1 / 2) * (-y ^ 3 - (1 / 2) * y ^ 2 - (1 / 2) * y) +
        (1 - y) * (-(1 / ((N + 1 : ℕ) : ℝ)) * y - (3 / ((N + 1 : ℕ) : ℝ)) * y ^ 2 +
          (2 / ((N + 1 : ℕ) : ℝ) ^ 2) * y) := by rw [sub_div, hbk, hdk]; ring
  have hterm1 :
      2 * (y - 1 / 2) * ((y - 1 / 2) * (-y ^ 3 - (1 / 2) * y ^ 2 - (1 / 2) * y)) ≤ 0 := by
    have hpoly : 0 ≤ y ^ 3 + (1 / 2) * y ^ 2 + (1 / 2) * y := by positivity
    nlinarith [sq_nonneg (y - 1 / 2)]
  have hrem := threeSimplex_rem_bound hk
  have hsum_le : (b k + d k) / ((N + 1 : ℕ) : ℝ) ^ 2 ≤ 11 / ((N + 1 : ℕ) : ℝ) := by
    rw [show (b k + d k) / ((N + 1 : ℕ) : ℝ) ^ 2 =
      (b k / ((N + 1 : ℕ) : ℝ) + d k / ((N + 1 : ℕ) : ℝ)) / ((N + 1 : ℕ) : ℝ) by
        field_simp [hN_pos.ne']]
    refine div_le_div_of_nonneg_right ?_ hN_pos.le
    have hpair := pairwiseBirthRate_div_le hk (by norm_num : (0 : ℝ) ≤ 5 / 4)
    have htri := triangleBirthRate_div_le hk (by norm_num : (0 : ℝ) ≤ 2)
    have htet := tetrahedronBirthRate_div_le hk (by norm_num : (0 : ℝ) ≤ 6)
    have hb_div : b k / ((N + 1 : ℕ) : ℝ) =
        pairwiseBirthRate (N + 1) ((5 / 4 : ℝ) * ((N + 1 : ℕ) : ℝ)⁻¹) k / ((N + 1 : ℕ) : ℝ) +
        triangleBirthRate (N + 1) ((2 : ℝ) * (((N + 1 : ℕ) : ℝ) ^ 2)⁻¹) k / ((N + 1 : ℕ) : ℝ) +
        tetrahedronBirthRate (N + 1) ((6 : ℝ) * (((N + 1 : ℕ) : ℝ) ^ 3)⁻¹) k /
          ((N + 1 : ℕ) : ℝ) := by simp only [b, add_div]
    linarith
  have hsplit : 2 * (y - 1 / 2) * ((b k - d k) / ((N + 1 : ℕ) : ℝ)) =
      2 * (y - 1 / 2) * ((y - 1 / 2) * (-y ^ 3 - (1 / 2) * y ^ 2 - (1 / 2) * y)) +
        2 * (y - 1 / 2) * ((1 - y) * (-(1 / ((N + 1 : ℕ) : ℝ)) * y -
          (3 / ((N + 1 : ℕ) : ℝ)) * y ^ 2 + (2 / ((N + 1 : ℕ) : ℝ) ^ 2) * y)) := by
    rw [hdiff]; ring
  have h17 : 6 / ((N + 1 : ℕ) : ℝ) + 11 / ((N + 1 : ℕ) : ℝ) = 17 / ((N + 1 : ℕ) : ℝ) := by ring
  linarith

/-- Strictly positive, non-degenerate CTMC trajectory witness inhabiting all hypotheses of
`twoSimplex_hydrodynamicLimit` on `[0, 1]` with interior limiting fraction `m_I(t) = 1 / 2`. -/
theorem twoSimplex_hydrodynamicLimit_nonvacuous :
    ∃ (T γ lam μ : ℝ) (p : ℕ → ℕ → ℝ → ℝ) (m_I : ℝ → ℝ),
      0 < T ∧ 0 < γ ∧ 0 < lam ∧ 0 < μ ∧
      (∀ t ∈ Set.Icc 0 T, 0 < m_I t ∧ m_I t < 1) ∧
      (∀ N, IsKolmogorovSolution (N + 1)
        (fun k => pairwiseBirthRate (N + 1) (lam * ((N + 1 : ℕ) : ℝ)⁻¹) k +
          triangleBirthRate (N + 1) (μ * (((N + 1 : ℕ) : ℝ) ^ 2)⁻¹) k)
        (recoveryRate γ) (p (N + 1))) ∧
      (∀ N, ∀ t ∈ Set.Icc 0 T, ∀ k ≤ N + 1, 0 ≤ p (N + 1) k t) ∧
      (∀ N, ∀ t ∈ Set.Icc 0 T, ∑ k ∈ Finset.range (N + 2), p (N + 1) k t = 1) ∧
      TendstoUniformlyOn
        (fun N t => expectedFraction (N + 1) (fun k => p (N + 1) k t))
        m_I Filter.atTop (Set.Icc 0 T) ∧
      (∀ ε > 0, ∃ N₀, ∀ N ≥ N₀, ∀ t ∈ Set.Icc 0 T,
        ∑ k ∈ Finset.range (N + 2),
          |(k : ℝ) / ((N + 1 : ℕ) : ℝ) -
            expectedFraction (N + 1) (fun j => p (N + 1) j t)| *
            p (N + 1) k t < ε) := by
  let b : ℕ → ℕ → ℝ := fun M k =>
    pairwiseBirthRate M ((3 / 2 : ℝ) * (M : ℝ)⁻¹) k +
      triangleBirthRate M ((2 : ℝ) * ((M : ℝ) ^ 2)⁻¹) k
  let d : ℕ → ℕ → ℝ := fun _ => recoveryRate 1
  obtain ⟨p, hp_sol, hp_nonneg, hp_sum, hm_unif, hfluct⟩ :=
    hydrodynamic_witness_of_drift_bound b d 6 (by norm_num)
      (fun N k _ => add_nonneg (by rw [pairwiseBirthRate_apply]; positivity)
        (by rw [triangleBirthRate_apply]; positivity))
      (fun N k _ => by simp only [d, recoveryRate_apply]; positivity)
      (fun N => by simp [b]) (fun N => recoveryRate_zero 1)
      (fun N k hk => twoSimplex_drift_bound N k hk)
  exact ⟨1, 1, 3 / 2, 2, p, fun _ => 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num,
    fun _ _ => by norm_num, hp_sol, hp_nonneg, hp_sum, hm_unif, hfluct⟩

/-- Strictly positive, non-degenerate CTMC trajectory witness inhabiting all hypotheses of
`threeSimplex_hydrodynamicLimit` on `[0, 1]` with interior limiting fraction `m_I(t) = 1 / 2`. -/
theorem threeSimplex_hydrodynamicLimit_nonvacuous :
    ∃ (T γ lam μ θ : ℝ) (p : ℕ → ℕ → ℝ → ℝ) (m_I : ℝ → ℝ),
      0 < T ∧ 0 < γ ∧ 0 < lam ∧ 0 < μ ∧ 0 < θ ∧
      (∀ t ∈ Set.Icc 0 T, 0 < m_I t ∧ m_I t < 1) ∧
      (∀ N, IsKolmogorovSolution (N + 1)
        (fun k => pairwiseBirthRate (N + 1) (lam * ((N + 1 : ℕ) : ℝ)⁻¹) k +
          triangleBirthRate (N + 1) (μ * (((N + 1 : ℕ) : ℝ) ^ 2)⁻¹) k +
          tetrahedronBirthRate (N + 1) (θ * (((N + 1 : ℕ) : ℝ) ^ 3)⁻¹) k)
        (recoveryRate γ) (p (N + 1))) ∧
      (∀ N, ∀ t ∈ Set.Icc 0 T, ∀ k ≤ N + 1, 0 ≤ p (N + 1) k t) ∧
      (∀ N, ∀ t ∈ Set.Icc 0 T, ∑ k ∈ Finset.range (N + 2), p (N + 1) k t = 1) ∧
      TendstoUniformlyOn
        (fun N t => expectedFraction (N + 1) (fun k => p (N + 1) k t))
        m_I Filter.atTop (Set.Icc 0 T) ∧
      (∀ ε > 0, ∃ N₀, ∀ N ≥ N₀, ∀ t ∈ Set.Icc 0 T,
        ∑ k ∈ Finset.range (N + 2),
          |(k : ℝ) / ((N + 1 : ℕ) : ℝ) -
            expectedFraction (N + 1) (fun j => p (N + 1) j t)| *
            p (N + 1) k t < ε) := by
  let b : ℕ → ℕ → ℝ := fun M k =>
    pairwiseBirthRate M ((5 / 4 : ℝ) * (M : ℝ)⁻¹) k +
      triangleBirthRate M ((2 : ℝ) * ((M : ℝ) ^ 2)⁻¹) k +
      tetrahedronBirthRate M ((6 : ℝ) * ((M : ℝ) ^ 3)⁻¹) k
  let d : ℕ → ℕ → ℝ := fun _ => recoveryRate 1
  obtain ⟨p, hp_sol, hp_nonneg, hp_sum, hm_unif, hfluct⟩ :=
    hydrodynamic_witness_of_drift_bound b d 17 (by norm_num)
      (fun N k _ => add_nonneg
        (add_nonneg (by rw [pairwiseBirthRate_apply]; positivity)
          (by rw [triangleBirthRate_apply]; positivity))
        (by rw [tetrahedronBirthRate_apply]; positivity))
      (fun N k _ => by simp only [d, recoveryRate_apply]; positivity)
      (fun N => by simp [b]) (fun N => recoveryRate_zero 1)
      (fun N k hk => threeSimplex_drift_bound N k hk)
  exact ⟨1, 1, 5 / 4, 2, 6, p, fun _ => 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, fun _ _ => by norm_num, hp_sol, hp_nonneg, hp_sum, hm_unif, hfluct⟩

/-- Strictly positive, non-degenerate CTMC trajectory witness inhabiting all hypotheses of
`mSimplex_hydrodynamicLimit` on `[0, 1]` with `M = 2` and interior limiting fraction
`m_I(t) = 1 / 2`. -/
theorem mSimplex_hydrodynamicLimit_nonvacuous :
    ∃ (T : ℝ) (M : ℕ) (γ : ℝ) (s : ℕ → ℝ) (p : ℕ → ℕ → ℝ → ℝ) (m_I : ℝ → ℝ),
      0 < T ∧ 1 ≤ M ∧ 0 < γ ∧ (∀ i ∈ Finset.Icc 1 M, 0 < s i) ∧
      (∀ t ∈ Set.Icc 0 T, 0 < m_I t ∧ m_I t < 1) ∧
      (∀ N, IsKolmogorovSolution (N + 1)
        (simplexBirthRate (N + 1) M (fun i => s i * (((N + 1 : ℕ) : ℝ) ^ i)⁻¹))
        (recoveryRate γ) (p (N + 1))) ∧
      (∀ N, ∀ t ∈ Set.Icc 0 T, ∀ k ≤ N + 1, 0 ≤ p (N + 1) k t) ∧
      (∀ N, ∀ t ∈ Set.Icc 0 T, ∑ k ∈ Finset.range (N + 2), p (N + 1) k t = 1) ∧
      TendstoUniformlyOn
        (fun N t => expectedFraction (N + 1) (fun k => p (N + 1) k t))
        m_I Filter.atTop (Set.Icc 0 T) ∧
      (∀ ε > 0, ∃ N₀, ∀ N ≥ N₀, ∀ t ∈ Set.Icc 0 T,
        ∑ k ∈ Finset.range (N + 2),
          |(k : ℝ) / ((N + 1 : ℕ) : ℝ) -
            expectedFraction (N + 1) (fun j => p (N + 1) j t)| *
            p (N + 1) k t < ε) := by
  obtain ⟨T, γ, lam, μ, p, m_I, hT, hγ, hlam, hμ, hm_int, hp_sol, hp_nonneg, hp_sum,
    hm_unif, hfluct⟩ := twoSimplex_hydrodynamicLimit_nonvacuous
  let s : ℕ → ℝ := fun i => if i = 1 then lam else if i = 2 then μ else 0
  have hs_pos : ∀ i ∈ Finset.Icc 1 2, 0 < s i := by
    intro i hi
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> simpa [s]
  have hrate : ∀ N,
      simplexBirthRate (N + 1) 2 (fun i => s i * (((N + 1 : ℕ) : ℝ) ^ i)⁻¹) =
        fun k => pairwiseBirthRate (N + 1) (lam * ((N + 1 : ℕ) : ℝ)⁻¹) k +
          triangleBirthRate (N + 1) (μ * (((N + 1 : ℕ) : ℝ) ^ 2)⁻¹) k := fun N => by
    funext k
    rw [simplexBirthRate_two_eq]
    simp [s]
  refine ⟨T, 2, γ, s, p, m_I, hT, by omega, hγ, hs_pos, hm_int, fun N => ?_, hp_nonneg, hp_sum,
    hm_unif, hfluct⟩
  rw [hrate N]
  exact hp_sol N

end Papers.arxiv_2309_12752
