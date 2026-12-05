module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mukesh Kumar Nagar, Arbind Kumar Lal,
   Sivaramakrishnan Sivasubramanian, "Inequalities among two rowed immanants of the
   $q$-Laplacian of Trees and Odd height peaks in generalized Dyck paths", arXiv:2307.15985,
   https://arxiv.org/abs/2307.15985, DOI: https://doi.org/10.1080/10236198.2022.2035727.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star
public import PaperLib.Combinatorics.SpectralGraph.TreeShiftMonotonicity
public import Papers.arxiv_2307_15985.TwoRowRecurrence

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Immanant Inequalities, $\mathrm{GTS}_n$ Monotonicity, and Tables

This module formalizes the main $q$-Laplacian immanant inequalities and worked examples of
`arXiv:2307.15985`:

1. **Hook immanant inequalities (`thm:hook_imm_ineqs`, `eqn:hook_imm_ineq`)**:
   `thm_hook_imm_ineqs`, `thm_hook_imm_ineqs_strong`, and their `Fin n` specializations
   `thm_hook_imm_ineqs_fin` and `thm_hook_imm_ineqs_strong_fin`.
2. **Repaired two-row immanant inequalities (`thm:two_row_imm_ineqs`)**:
   `thm_two_row_imm_ineqs` and `thm_two_row_imm_ineqs_fin` (in the valid $\ge$ direction as `k`
   decreases for $n \ge 5$).
3. **Why $n \ge 5$ is required (`rem:why_5`)**:
   `rem_why_5_starGraph_four`, `rem_why_5_pathGraph_four`, and
   `rem_why_5_pathGraph_four_violation` analyzing $S_4$ and $P_4$.
4. **Generalized tree shift poset monotonicity (`cor:gts_poset`)**:
   `twoRowNormImm_qLaplacian_le_of_genTreeShiftLE`, `cor_gts_poset_covers`,
   `cor_gts_poset_le`, and their `Fin n` specializations.
5. **Tables and recursive illustration (`eg:recursive-from-prev`)**:
   `example_recursive_from_prev` giving the exact $\alpha_{n,k,i}$ tables for $n = 6, 7, 8$
   and the highlighted Murnaghan--Nakayama recursive sums.

All results use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2307_15985

open scoped BigOperators

/-! ## 1. Hook Immanant Inequalities (`thm:hook_imm_ineqs`, `eqn:hook_imm_ineq`) -/

private lemma hookRatio_zero {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    alpha (hookPartitionOfFirst hm1 hmn) 0 /
        (TauCeti.spechtChar (hookPartitionOfFirst hm1 hmn) 1 : ℚ) = 1 := by
  rw [alpha_hookPartitionOfFirst hm1 hmn (Nat.zero_le n), Nat.sub_zero,
    spechtChar_hookPartitionOfFirst_one hm1 hmn, Int.cast_natCast,
    ← Nat.choose_symm (by omega : m - 1 ≤ n - 1),
    show n - 1 - (m - 1) = n - m by omega]
  exact div_self (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : n - m ≤ n - 1)).ne')

private lemma hookRatio_pred_eq {n k i : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) (hi : 2 * i ≤ n) :
    alpha (hookPartitionOfFirst (by omega : 1 ≤ k - 1) (by omega : k - 1 ≤ n)) i /
        (TauCeti.spechtChar
          (hookPartitionOfFirst (by omega : 1 ≤ k - 1) (by omega : k - 1 ≤ n)) 1 : ℚ) =
      ((k - 1 - i : ℕ) : ℚ) / ((k - 1 : ℕ) : ℚ) *
        (alpha (hookPartitionOfFirst (by omega : 1 ≤ k) hkn) i /
          (TauCeti.spechtChar (hookPartitionOfFirst (by omega : 1 ≤ k) hkn) 1 : ℚ)) := by
  rw [alpha_hookPartitionOfFirst (by omega : 1 ≤ k - 1) (by omega : k - 1 ≤ n) hi,
    alpha_hookPartitionOfFirst (by omega : 1 ≤ k) hkn hi,
    spechtChar_hookPartitionOfFirst_one (by omega : 1 ≤ k - 1) (by omega : k - 1 ≤ n),
    spechtChar_hookPartitionOfFirst_one (by omega : 1 ≤ k) hkn,
    Int.cast_natCast, Int.cast_natCast,
    ← Nat.choose_symm (by omega : k - 1 - 1 ≤ n - 1),
    ← Nat.choose_symm (by omega : k - 1 ≤ n - 1),
    show n - 1 - (k - 1 - 1) = n - k + 1 by omega,
    show n - 1 - (k - 1) = n - k by omega,
    show n - (k - 1) = n - k + 1 by omega]
  have hnum : (n - 1 - i).choose (n - k + 1) * (n - k + 1) =
      (n - 1 - i).choose (n - k) * (k - 1 - i) := by
    rw [Nat.choose_succ_right_eq (n - 1 - i) (n - k),
      show (n - 1 - i) - (n - k) = k - 1 - i by omega]
  have hden : (n - 1).choose (n - k + 1) * (n - k + 1) =
      (n - 1).choose (n - k) * (k - 1) := by
    rw [Nat.choose_succ_right_eq (n - 1) (n - k),
      show (n - 1) - (n - k) = k - 1 by omega]
  have hd1 : ((n - 1).choose (n - k + 1) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : n - k + 1 ≤ n - 1)).ne'
  have hd2 : ((n - 1).choose (n - k) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : n - k ≤ n - 1)).ne'
  have hk1_ne : ((k - 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs_ne : ((n - k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnum_q : ((n - 1 - i).choose (n - k + 1) : ℚ) * ((n - k + 1 : ℕ) : ℚ) =
      ((n - 1 - i).choose (n - k) : ℚ) * ((k - 1 - i : ℕ) : ℚ) := by
    exact_mod_cast hnum
  have hden_q : ((n - 1).choose (n - k + 1) : ℚ) * ((n - k + 1 : ℕ) : ℚ) =
      ((n - 1).choose (n - k) : ℚ) * ((k - 1 : ℕ) : ℚ) := by
    exact_mod_cast hden
  rw [div_mul_div_comm, div_eq_div_iff hd1 (mul_ne_zero hk1_ne hd2)]
  apply mul_right_cancel₀ hs_ne
  calc
    ((n - 1 - i).choose (n - k + 1) : ℚ) * (((k - 1 : ℕ) : ℚ) * ((n - 1).choose (n - k) : ℚ)) *
        ((n - k + 1 : ℕ) : ℚ)
      = (((n - 1 - i).choose (n - k + 1) : ℚ) * ((n - k + 1 : ℕ) : ℚ)) *
          (((k - 1 : ℕ) : ℚ) * ((n - 1).choose (n - k) : ℚ)) := by ring
    _ = ((n - 1 - i).choose (n - k) : ℚ) * ((k - 1 - i : ℕ) : ℚ) *
          (((n - 1).choose (n - k + 1) : ℚ) * ((n - k + 1 : ℕ) : ℚ)) := by
        rw [hnum_q, hden_q]; ring
    _ = ((k - 1 - i : ℕ) : ℚ) * ((n - 1 - i).choose (n - k) : ℚ) *
          ((n - 1).choose (n - k + 1) : ℚ) * ((n - k + 1 : ℕ) : ℚ) := by ring

private lemma hookRatio_nonneg {n m i : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) (hi : 2 * i ≤ n) :
    0 ≤ alpha (hookPartitionOfFirst hm1 hmn) i /
        (TauCeti.spechtChar (hookPartitionOfFirst hm1 hmn) 1 : ℚ) := by
  rw [alpha_hookPartitionOfFirst hm1 hmn hi, spechtChar_hookPartitionOfFirst_one hm1 hmn,
    Int.cast_natCast]
  positivity

private lemma hookNormImm_eq_add_sum {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {n : ℕ} (e : V ≃ Fin n)
    {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) (q : ℝ) :
    hookNormImm hm1 hmn ((T.qLaplacian q).submatrix e.symm e.symm) =
      (1 - q ^ 2) + ∑ i ∈ Finset.range (n / 2),
        Polynomial.eval (q ^ 2) ((T.qLaplacianPoly (i + 1)).map (Int.castRingHom ℝ)) *
          (2 : ℝ) ^ (i + 1) *
          ((alpha (hookPartitionOfFirst hm1 hmn) (i + 1) /
            (TauCeti.spechtChar (hookPartitionOfFirst hm1 hmn) 1 : ℚ) : ℚ) : ℝ) := by
  rw [hookNormImm_def, lem_prelim_part hT e _ q, Finset.sum_div]
  have hterm : ∀ i : ℕ,
      Polynomial.eval (q ^ 2) ((T.qLaplacianPoly i).map (Int.castRingHom ℝ)) * (2 : ℝ) ^ i *
          (alpha (hookPartitionOfFirst hm1 hmn) i : ℝ) /
          (TauCeti.spechtChar (hookPartitionOfFirst hm1 hmn) 1 : ℝ) =
        Polynomial.eval (q ^ 2) ((T.qLaplacianPoly i).map (Int.castRingHom ℝ)) * (2 : ℝ) ^ i *
          ((alpha (hookPartitionOfFirst hm1 hmn) i /
            (TauCeti.spechtChar (hookPartitionOfFirst hm1 hmn) 1 : ℚ) : ℚ) : ℝ) := fun i ↦ by
    rw [Rat.cast_div, Rat.cast_intCast, mul_div_assoc]
  simp_rw [hterm, Finset.sum_range_succ']
  have h0 : Polynomial.eval (q ^ 2) ((T.qLaplacianPoly 0).map (Int.castRingHom ℝ)) *
        (2 : ℝ) ^ 0 *
        ((alpha (hookPartitionOfFirst hm1 hmn) 0 /
          (TauCeti.spechtChar (hookPartitionOfFirst hm1 hmn) 1 : ℚ) : ℚ) : ℝ) =
      1 - q ^ 2 := by
    rw [hT.qLaplacianPoly_zero, hookRatio_zero hm1 hmn]
    simp
  rw [h0, add_comm]

/-- **Normalized hook immanant inequalities** (`thm:hook_imm_ineqs`, `eqn:hook_imm_ineq`):
for any tree `T` on `n` vertices, `2 ≤ k ≤ n`, and all `q : ℝ`,
$\overline{\mathrm{hook\_imm}}_{k-1}(L_q(T)) \le \overline{\mathrm{hook\_imm}}_k(L_q(T))$. -/
theorem thm_hook_imm_ineqs {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {n : ℕ} (e : V ≃ Fin n)
    {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) (q : ℝ) :
    hookNormImm (by omega : 1 ≤ k - 1) (by omega : k - 1 ≤ n)
        ((T.qLaplacian q).submatrix e.symm e.symm) ≤
      hookNormImm (by omega : 1 ≤ k) hkn ((T.qLaplacian q).submatrix e.symm e.symm) := by
  rw [hookNormImm_eq_add_sum hT e (by omega : 1 ≤ k - 1) (by omega : k - 1 ≤ n) q,
    hookNormImm_eq_add_sum hT e (by omega : 1 ≤ k) hkn q]
  refine add_le_add_right (Finset.sum_le_sum fun i hi ↦ ?_) _
  rw [Finset.mem_range] at hi
  have hi2 : 2 * (i + 1) ≤ n := by omega
  have hcoef : 0 ≤ Polynomial.eval (q ^ 2)
        ((T.qLaplacianPoly (i + 1)).map (Int.castRingHom ℝ)) * (2 : ℝ) ^ (i + 1) :=
    mul_nonneg (hT.qLaplacianPoly_eval_sq_nonneg (Nat.succ_pos i) q) (by positivity)
  refine mul_le_mul_of_nonneg_left ?_ hcoef
  exact_mod_cast show alpha (hookPartitionOfFirst (by omega : 1 ≤ k - 1)
      (by omega : k - 1 ≤ n)) (i + 1) /
      (TauCeti.spechtChar
        (hookPartitionOfFirst (by omega : 1 ≤ k - 1) (by omega : k - 1 ≤ n)) 1 : ℚ) ≤
      alpha (hookPartitionOfFirst (by omega : 1 ≤ k) hkn) (i + 1) /
        (TauCeti.spechtChar (hookPartitionOfFirst (by omega : 1 ≤ k) hkn) 1 : ℚ) by
    rw [hookRatio_pred_eq hk2 hkn hi2]
    have hfrac : ((k - 1 - (i + 1) : ℕ) : ℚ) / ((k - 1 : ℕ) : ℚ) ≤ 1 := by
      rw [div_le_one (Nat.cast_pos.mpr (by omega))]
      exact_mod_cast (by omega : k - 1 - (i + 1) ≤ k - 1)
    exact mul_le_of_le_one_left (hookRatio_nonneg (by omega) hkn hi2) hfrac

/-- **Strengthened hook immanant inequalities** (`thm:hook_imm_ineqs` second part):
for any tree `T` on `n` vertices, `2 ≤ k ≤ n`, and all `q : ℝ`,
$\overline{\mathrm{hook\_imm}}_{k-1}(L_q(T)) + \frac{q^2 - 1}{k - 1} \le
\frac{k - 2}{k - 1} \overline{\mathrm{hook\_imm}}_k(L_q(T))$. -/
theorem thm_hook_imm_ineqs_strong {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {n : ℕ} (e : V ≃ Fin n)
    {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) (q : ℝ) :
    hookNormImm (by omega : 1 ≤ k - 1) (by omega : k - 1 ≤ n)
        ((T.qLaplacian q).submatrix e.symm e.symm) + (q ^ 2 - 1) / ((k : ℝ) - 1) ≤
      ((k : ℝ) - 2) / ((k : ℝ) - 1) *
        hookNormImm (by omega : 1 ≤ k) hkn ((T.qLaplacian q).submatrix e.symm e.symm) := by
  rw [hookNormImm_eq_add_sum hT e (by omega : 1 ≤ k - 1) (by omega : k - 1 ≤ n) q,
    hookNormImm_eq_add_sum hT e (by omega : 1 ≤ k) hkn q,
    mul_add, Finset.mul_sum]
  have hk_ne : (k : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    linarith
  have hconst : (1 - q ^ 2) + (q ^ 2 - 1) / ((k : ℝ) - 1) =
      ((k : ℝ) - 2) / ((k : ℝ) - 1) * (1 - q ^ 2) := by
    field_simp
    ring
  rw [add_right_comm, hconst]
  refine add_le_add_right (Finset.sum_le_sum fun i hi ↦ ?_) _
  rw [Finset.mem_range] at hi
  have hi2 : 2 * (i + 1) ≤ n := by omega
  have hcoef : 0 ≤ Polynomial.eval (q ^ 2)
        ((T.qLaplacianPoly (i + 1)).map (Int.castRingHom ℝ)) * (2 : ℝ) ^ (i + 1) :=
    mul_nonneg (hT.qLaplacianPoly_eval_sq_nonneg (Nat.succ_pos i) q) (by positivity)
  have hr_q : alpha (hookPartitionOfFirst (by omega : 1 ≤ k - 1)
        (by omega : k - 1 ≤ n)) (i + 1) /
        (TauCeti.spechtChar
          (hookPartitionOfFirst (by omega : 1 ≤ k - 1) (by omega : k - 1 ≤ n)) 1 : ℚ) ≤
      ((k - 2 : ℕ) : ℚ) / ((k - 1 : ℕ) : ℚ) *
        (alpha (hookPartitionOfFirst (by omega : 1 ≤ k) hkn) (i + 1) /
          (TauCeti.spechtChar (hookPartitionOfFirst (by omega : 1 ≤ k) hkn) 1 : ℚ)) := by
    rw [hookRatio_pred_eq hk2 hkn hi2]
    refine mul_le_mul_of_nonneg_right ?_ (hookRatio_nonneg (by omega) hkn hi2)
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast (by omega : k - 1 - (i + 1) ≤ k - 2)
  have hr_r : ((alpha (hookPartitionOfFirst (by omega : 1 ≤ k - 1)
        (by omega : k - 1 ≤ n)) (i + 1) /
        (TauCeti.spechtChar
          (hookPartitionOfFirst (by omega : 1 ≤ k - 1) (by omega : k - 1 ≤ n)) 1 : ℚ) : ℚ) : ℝ) ≤
      ((k : ℝ) - 2) / ((k : ℝ) - 1) *
        ((alpha (hookPartitionOfFirst (by omega : 1 ≤ k) hkn) (i + 1) /
          (TauCeti.spechtChar (hookPartitionOfFirst (by omega : 1 ≤ k) hkn) 1 : ℚ) : ℚ) : ℝ) := by
    have hcast : (((k - 2 : ℕ) : ℚ) / ((k - 1 : ℕ) : ℚ) : ℝ) = ((k : ℝ) - 2) / ((k : ℝ) - 1) := by
      push_cast [Nat.cast_sub hk2, Nat.cast_sub (by omega : 1 ≤ k)]
      rfl
    rw [← hcast]
    exact_mod_cast hr_q
  calc
    Polynomial.eval (q ^ 2) ((T.qLaplacianPoly (i + 1)).map (Int.castRingHom ℝ)) *
        (2 : ℝ) ^ (i + 1) *
        ((alpha (hookPartitionOfFirst (by omega : 1 ≤ k - 1)
          (by omega : k - 1 ≤ n)) (i + 1) /
          (TauCeti.spechtChar
            (hookPartitionOfFirst (by omega : 1 ≤ k - 1)
              (by omega : k - 1 ≤ n)) 1 : ℚ) : ℚ) : ℝ)
      ≤ Polynomial.eval (q ^ 2) ((T.qLaplacianPoly (i + 1)).map (Int.castRingHom ℝ)) *
          (2 : ℝ) ^ (i + 1) *
          (((k : ℝ) - 2) / ((k : ℝ) - 1) *
            ((alpha (hookPartitionOfFirst (by omega : 1 ≤ k) hkn) (i + 1) /
              (TauCeti.spechtChar
                (hookPartitionOfFirst (by omega : 1 ≤ k) hkn) 1 : ℚ) : ℚ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hr_r hcoef
    _ = ((k : ℝ) - 2) / ((k : ℝ) - 1) *
          (Polynomial.eval (q ^ 2) ((T.qLaplacianPoly (i + 1)).map (Int.castRingHom ℝ)) *
            (2 : ℝ) ^ (i + 1) *
            ((alpha (hookPartitionOfFirst (by omega : 1 ≤ k) hkn) (i + 1) /
              (TauCeti.spechtChar
                (hookPartitionOfFirst (by omega : 1 ≤ k) hkn) 1 : ℚ) : ℚ) : ℝ)) := by ring

/-- Specialization of `thm_hook_imm_ineqs` to `V = Fin n`. -/
theorem thm_hook_imm_ineqs_fin {n : ℕ} {T : SimpleGraph (Fin n)} [DecidableRel T.Adj]
    (hT : T.IsTree) {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) (q : ℝ) :
    hookNormImm (by omega : 1 ≤ k - 1) (by omega : k - 1 ≤ n) (T.qLaplacian q) ≤
      hookNormImm (by omega : 1 ≤ k) hkn (T.qLaplacian q) := by
  simpa using thm_hook_imm_ineqs hT (Equiv.refl (Fin n)) hk2 hkn q

/-- Specialization of `thm_hook_imm_ineqs_strong` to `V = Fin n`. -/
theorem thm_hook_imm_ineqs_strong_fin {n : ℕ} {T : SimpleGraph (Fin n)} [DecidableRel T.Adj]
    (hT : T.IsTree) {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) (q : ℝ) :
    hookNormImm (by omega : 1 ≤ k - 1) (by omega : k - 1 ≤ n) (T.qLaplacian q) +
        (q ^ 2 - 1) / ((k : ℝ) - 1) ≤
      ((k : ℝ) - 2) / ((k : ℝ) - 1) * hookNormImm (by omega : 1 ≤ k) hkn (T.qLaplacian q) := by
  simpa using thm_hook_imm_ineqs_strong hT (Equiv.refl (Fin n)) hk2 hkn q

/-! ## 2. Repaired Two-Row Immanant Inequalities (`thm:two_row_imm_ineqs`) -/

private lemma twoRowNormImm_qLaplacian_step {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {n : ℕ} (e : V ≃ Fin n)
    (hn : 5 ≤ n) {k : ℕ} (hk1 : 1 ≤ k) (hkn : 2 * k ≤ n) (q : ℝ) :
    twoRowNormImm hkn ((T.qLaplacian q).submatrix e.symm e.symm) ≤
      twoRowNormImm (by omega : 2 * (k - 1) ≤ n) ((T.qLaplacian q).submatrix e.symm e.symm) := by
  rw [eqn_main_ratio hT e hkn q, eqn_main_ratio hT e (by omega : 2 * (k - 1) ≤ n) q,
    Finset.sum_range_succ', Finset.sum_range_succ']
  have h0k : twoRowAlpha n k 0 / twoRowAlpha n k 0 = 1 :=
    div_self (twoRowAlpha_zero_pos (Int.natCast_nonneg k) (by simpa using hkn)).ne'
  have h0p : twoRowAlpha n (k - 1 : ℕ) 0 / twoRowAlpha n (k - 1 : ℕ) 0 = 1 :=
    div_self (twoRowAlpha_zero_pos (Int.natCast_nonneg (k - 1)) (by simpa using by omega)).ne'
  rw [h0k, h0p]
  refine add_le_add (Finset.sum_le_sum fun i hi ↦ ?_) le_rfl
  rw [Finset.mem_range] at hi
  have hcoef : 0 ≤ Polynomial.eval (q ^ 2)
        ((T.qLaplacianPoly (i + 1)).map (Int.castRingHom ℝ)) * (2 : ℝ) ^ (i + 1) :=
    mul_nonneg (hT.qLaplacianPoly_eval_sq_nonneg (Nat.succ_pos i) q) (by positivity)
  refine mul_le_mul_of_nonneg_left ?_ hcoef
  have hineq := lem_main_ineq n (k - 1) (i + 1) hn (by omega) (by omega)
  rw [show ((k - 1 : ℕ) : ℤ) + 1 = (k : ℤ) by omega] at hineq
  exact_mod_cast hineq

/-- **Repaired two-rowed tree immanant inequalities** (`thm:two_row_imm_ineqs`):
for any tree `T` on `n ≥ 5` vertices, `2 ≤ k`, `2 * k ≤ n`, and all `q : ℝ`,
$\overline{\mathrm{TwoRow\_imm}}_k(L_q(T)) \le \overline{\mathrm{TwoRow\_imm}}_{k-1}(L_q(T))$. -/
theorem thm_two_row_imm_ineqs {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {n : ℕ} (e : V ≃ Fin n)
    (hn : 5 ≤ n) {k : ℕ} (hk2 : 2 ≤ k) (hkn : 2 * k ≤ n) (q : ℝ) :
    twoRowNormImm hkn ((T.qLaplacian q).submatrix e.symm e.symm) ≤
      twoRowNormImm (by omega : 2 * (k - 1) ≤ n) ((T.qLaplacian q).submatrix e.symm e.symm) :=
  twoRowNormImm_qLaplacian_step hT e hn (by omega) hkn q

/-- Specialization of `thm_two_row_imm_ineqs` to `V = Fin n`. -/
theorem thm_two_row_imm_ineqs_fin {n : ℕ} {T : SimpleGraph (Fin n)} [DecidableRel T.Adj]
    (hT : T.IsTree) (hn : 5 ≤ n) {k : ℕ} (hk2 : 2 ≤ k) (hkn : 2 * k ≤ n) (q : ℝ) :
    twoRowNormImm hkn (T.qLaplacian q) ≤
      twoRowNormImm (by omega : 2 * (k - 1) ≤ n) (T.qLaplacian q) := by
  simpa using thm_two_row_imm_ineqs hT (Equiv.refl (Fin n)) hn hk2 hkn q

/-! ## 3. Computable Generating-Polynomial DP for `twoRowAlpha` (`n = 4, 6, 7, 8`) -/

private def addLists : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: addLists xs ys

private lemma getD_addLists (xs ys : List ℤ) (i : ℕ) :
    (addLists xs ys).getD i 0 = xs.getD i 0 + ys.getD i 0 := by
  induction xs generalizing ys i with
  | nil => simp [addLists]
  | cons x xs ih =>
    cases ys with
    | nil => simp [addLists]
    | cons y ys =>
      cases i with
      | zero => simp [addLists]
      | succ i => simp only [addLists, List.getD_cons_succ]; exact ih ys i

private def stepBinom (xs : List ℤ) : List ℤ :=
  addLists xs (0 :: xs)

private lemma getD_stepBinom (xs : List ℤ) (j : ℕ) :
    (stepBinom xs).getD j 0 = xs.getD j 0 + (if 1 ≤ j then xs.getD (j - 1) 0 else 0) := by
  rw [stepBinom, getD_addLists]
  cases j with
  | zero => simp
  | succ j => simp

private def stepTrinom (xs : List ℤ) : List ℤ :=
  addLists xs (addLists (0 :: xs) (0 :: 0 :: xs))

private lemma getD_stepTrinom (xs : List ℤ) (j : ℕ) :
    (stepTrinom xs).getD j 0 =
      xs.getD j 0 + (if 1 ≤ j then xs.getD (j - 1) 0 else 0) +
        (if 2 ≤ j then xs.getD (j - 2) 0 else 0) := by
  rw [stepTrinom, getD_addLists, getD_addLists]
  rcases j with _ | _ | j <;> simp [add_assoc]

private lemma getD_stepTrinom_iter (b j : ℕ) :
    ((stepTrinom^[b]) [1]).getD j 0 =
      ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℤ) ^ b).coeff j := by
  induction b generalizing j with
  | zero =>
    rw [Function.iterate_zero, id_eq, pow_zero, Polynomial.coeff_one]
    cases j with
    | zero => rfl
    | succ j => simp
  | succ b ih =>
    rw [Function.iterate_succ_apply', getD_stepTrinom, pow_succ]
    have hmul : (1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℤ) ^ b *
          (1 + Polynomial.X + Polynomial.X ^ 2) =
        (1 + Polynomial.X + Polynomial.X ^ 2) ^ b +
          (1 + Polynomial.X + Polynomial.X ^ 2) ^ b * Polynomial.X ^ 1 +
          (1 + Polynomial.X + Polynomial.X ^ 2) ^ b * Polynomial.X ^ 2 := by ring
    rw [hmul, Polynomial.coeff_add, Polynomial.coeff_add,
      Polynomial.coeff_mul_X_pow', Polynomial.coeff_mul_X_pow']
    rcases j with _ | _ | j
    · rw [ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ih 0]
    · rw [ite_eq_left le_rfl, ite_eq_left le_rfl,
        ite_eq_right (by omega), ite_eq_right (by omega), ih 1, ih 0]
    · rw [ite_eq_left (by omega : 1 ≤ j + 2), ite_eq_left (by omega : 1 ≤ j + 2),
        ite_eq_left (by omega : 2 ≤ j + 2), ite_eq_left (by omega : 2 ≤ j + 2),
        Nat.add_sub_cancel, show j + 1 + 1 - 2 = j by omega, ih (j + 2), ih (j + 1), ih j]

private lemma getD_stepBinom_iter (a : ℕ) (p : Polynomial ℤ) (xs : List ℤ)
    (hxs : ∀ j : ℕ, xs.getD j 0 = p.coeff j) (j : ℕ) :
    ((stepBinom^[a]) xs).getD j 0 = ((1 + Polynomial.X) ^ a * p).coeff j := by
  induction a generalizing j with
  | zero => simpa using hxs j
  | succ a ih =>
    rw [Function.iterate_succ_apply', getD_stepBinom]
    have hmul : (1 + Polynomial.X : Polynomial ℤ) ^ (a + 1) * p =
        (1 + Polynomial.X) ^ a * p + ((1 + Polynomial.X) ^ a * p) * Polynomial.X ^ 1 := by
      ring
    rw [hmul, Polynomial.coeff_add, Polynomial.coeff_mul_X_pow']
    cases j with
    | zero => rw [ite_eq_right (by omega), ite_eq_right (by omega), ih 0]
    | succ j =>
      rw [ite_eq_left (by omega : 1 ≤ j + 1), ite_eq_left (by omega : 1 ≤ j + 1),
        Nat.add_sub_cancel, ih (j + 1), ih j]

private def pGenList (n i : ℕ) : List ℤ :=
  (stepBinom^[n - 2 * i]) ((stepTrinom^[i]) [1])

private lemma getD_pGenList (n i j : ℕ) :
    (pGenList n i).getD j 0 = (pGenPoly n i).coeff j := by
  rw [pGenList, pGenPoly_def]
  exact getD_stepBinom_iter (n - 2 * i) ((1 + Polynomial.X + Polynomial.X ^ 2) ^ i)
    ((stepTrinom^[i]) [1]) (getD_stepTrinom_iter i) j

private def twoRowAlphaIntDP (n : ℕ) (k : ℤ) (i : ℕ) : ℤ :=
  if 0 ≤ k ∧ 2 * k.toNat ≤ n ∧ 2 * i ≤ n then
    (pGenList n i).getD k.toNat 0 -
      (if 1 ≤ k then (pGenList n i).getD (k - 1).toNat 0 else 0)
  else 0

private lemma twoRowAlpha_eq_dp (n : ℕ) (k : ℤ) (i : ℕ) :
    twoRowAlpha n k i = (twoRowAlphaIntDP n k i : ℚ) := by
  by_cases h : 0 ≤ k ∧ 2 * k.toNat ≤ n ∧ 2 * i ≤ n
  · rw [twoRowAlphaIntDP, ite_eq_left h,
      twoRowAlpha_eq_pGenCoeff_diff h.2.2 (by omega : 2 * k ≤ (n : ℤ)),
      pGenCoeff_of_nonneg n i h.1, getD_pGenList]
    by_cases hk1 : 1 ≤ k
    · rw [ite_eq_left hk1, pGenCoeff_of_nonneg n i (by omega : 0 ≤ k - 1), getD_pGenList]
    · rw [ite_eq_right hk1, pGenCoeff_of_neg n i (by omega : k - 1 < 0)]
  · rw [twoRowAlphaIntDP, ite_eq_right h, twoRowAlpha_def, dite_eq_right h, Int.cast_zero]

/-! ## 4. Why $n \ge 5$ Is Needed (`rem:why_5`) -/

private lemma starGraph_four_mem_edgeSet_zero {e : Sym2 (Fin 4)}
    (he : e ∈ (SimpleGraph.starGraph (0 : Fin 4)).edgeSet) :
    (0 : Fin 4) ∈ e.toFinset := by
  induction e using Sym2.ind with | _ x y =>
  rw [SimpleGraph.mem_edgeSet, SimpleGraph.starGraph_adj] at he
  rw [Sym2.mem_toFinset, Sym2.mem_iff]
  exact he.2.imp Eq.symm Eq.symm

private lemma starGraph_four_edgeMatchings_two :
    (SimpleGraph.starGraph (0 : Fin 4)).edgeMatchings 2 = ∅ := by
  ext M
  simp only [SimpleGraph.mem_edgeMatchings_iff, Finset.notMem_empty, iff_false]
  intro hM
  rw [SimpleGraph.isEdgeMatching_iff_card] at hM
  obtain ⟨hE, hdisj, hcard⟩ := hM
  obtain ⟨e₁, e₂, hne, rfl⟩ := Finset.card_eq_two.mp hcard
  have h01 : (0 : Fin 4) ∈ e₁.toFinset :=
    starGraph_four_mem_edgeSet_zero (hE e₁ (Finset.mem_insert_self _ _))
  have h02 : (0 : Fin 4) ∈ e₂.toFinset :=
    starGraph_four_mem_edgeSet_zero
      (hE e₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  exact Finset.disjoint_left.mp
    (hdisj (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hne)
    h01 h02

private lemma starGraph_four_qLaplacianPoly_two :
    (SimpleGraph.starGraph (0 : Fin 4)).qLaplacianPoly 2 = 0 := by
  rw [SimpleGraph.qLaplacianPoly_def, Fintype.card_fin]
  have hIcc : (Finset.Icc 2 (4 / 2) : Finset ℕ) = {2} := by decide
  rw [hIcc, Finset.sum_singleton, SimpleGraph.matchingCoeffPoly_def,
    starGraph_four_edgeMatchings_two, Finset.sum_empty, mul_zero, smul_zero]

private lemma twoRowAlpha_four_one_zero : twoRowAlpha 4 1 0 = 3 := by
  rw [twoRowAlpha_eq_dp]; norm_cast

private lemma twoRowAlpha_four_two_zero : twoRowAlpha 4 2 0 = 2 := by
  rw [twoRowAlpha_eq_dp]; norm_cast

private lemma twoRowAlpha_four_one_one : twoRowAlpha 4 1 1 = 2 := by
  rw [twoRowAlpha_eq_dp]; norm_cast

private lemma twoRowAlpha_four_two_one : twoRowAlpha 4 2 1 = 1 := by
  rw [twoRowAlpha_eq_dp]; norm_cast

private lemma twoRowAlpha_four_one_two : twoRowAlpha 4 1 2 = 1 := by
  rw [twoRowAlpha_eq_dp]; norm_cast

private lemma twoRowAlpha_four_two_two : twoRowAlpha 4 2 2 = 1 := by
  rw [twoRowAlpha_eq_dp]; norm_cast

/-- For the 4-vertex star tree `SimpleGraph.starGraph (0 : Fin 4)`, the two-row inequality
$\overline{\mathrm{TwoRow\_imm}}_2(L_q(S_4)) \le \overline{\mathrm{TwoRow\_imm}}_1(L_q(S_4))$
still holds for all `q : ℝ` (`rem:why_5`). -/
theorem rem_why_5_starGraph_four (q : ℝ) :
    twoRowNormImm (by omega : 2 * 2 ≤ 4) ((SimpleGraph.starGraph (0 : Fin 4)).qLaplacian q) ≤
      twoRowNormImm (by omega : 2 * 1 ≤ 4)
        ((SimpleGraph.starGraph (0 : Fin 4)).qLaplacian q) := by
  have hT := SimpleGraph.isTree_starGraph (0 : Fin 4)
  rw [eqn_main_ratio_fin hT (by omega : 2 * 2 ≤ 4) q,
    eqn_main_ratio_fin hT (by omega : 2 * 1 ≤ 4) q, show 4 / 2 + 1 = 3 by omega,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    starGraph_four_qLaplacianPoly_two]
  simp only [Polynomial.map_zero, Polynomial.eval_zero, zero_mul, add_zero,
    Nat.cast_ofNat, Nat.cast_one]
  rw [twoRowAlpha_four_two_zero, twoRowAlpha_four_two_one,
    twoRowAlpha_four_one_zero, twoRowAlpha_four_one_one]
  have h1 : 0 ≤ Polynomial.eval (q ^ 2)
      (((SimpleGraph.starGraph (0 : Fin 4)).qLaplacianPoly 1).map (Int.castRingHom ℝ)) :=
    hT.qLaplacianPoly_eval_sq_nonneg le_rfl q
  norm_num
  nlinarith

private lemma pathGraph_four_degree_zero : (SimpleGraph.pathGraph 4).degree 0 = 1 := by
  have h : (SimpleGraph.pathGraph 4).neighborFinset 0 = {1} := by
    ext x
    fin_cases x <;> simp [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, h]
  decide

private lemma pathGraph_four_degree_one : (SimpleGraph.pathGraph 4).degree 1 = 2 := by
  have h : (SimpleGraph.pathGraph 4).neighborFinset 1 = {0, 2} := by
    ext x
    fin_cases x <;> simp [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, h]
  decide

private lemma pathGraph_four_degree_two : (SimpleGraph.pathGraph 4).degree 2 = 2 := by
  have h : (SimpleGraph.pathGraph 4).neighborFinset 2 = {1, 3} := by
    ext x
    fin_cases x <;> simp [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, h]
  decide

private lemma pathGraph_four_degree_three : (SimpleGraph.pathGraph 4).degree 3 = 1 := by
  have h : (SimpleGraph.pathGraph 4).neighborFinset 3 = {2} := by
    ext x
    fin_cases x <;> simp [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, h]
  decide

private lemma pathGraph_four_mem_edgeSet_iff (e : Sym2 (Fin 4)) :
    e ∈ (SimpleGraph.pathGraph 4).edgeSet ↔
      e = s(0, 1) ∨ e = s(1, 2) ∨ e = s(2, 3) := by
  induction e using Sym2.ind with | _ a b =>
  rw [SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj]
  fin_cases a <;> fin_cases b <;> simp

private lemma pathGraph_four_edgeMatchings_one :
    (SimpleGraph.pathGraph 4).edgeMatchings 1 = { {s(0, 1)}, {s(1, 2)}, {s(2, 3)} } := by
  ext M
  rw [SimpleGraph.mem_edgeMatchings_iff, SimpleGraph.isEdgeMatching_iff_card]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hE, _, hcard⟩
    obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hcard
    rcases (pathGraph_four_mem_edgeSet_iff e).mp (hE e (Finset.mem_singleton_self _)) with
      rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · refine ⟨fun e he ↦ ?_, fun _ he₁ _ he₂ hne ↦ ?_, Finset.card_singleton _⟩
      · rw [Finset.mem_singleton.mp he, pathGraph_four_mem_edgeSet_iff]; exact Or.inl rfl
      · exact absurd ((Finset.mem_singleton.mp he₁).trans (Finset.mem_singleton.mp he₂).symm) hne
    · refine ⟨fun e he ↦ ?_, fun _ he₁ _ he₂ hne ↦ ?_, Finset.card_singleton _⟩
      · rw [Finset.mem_singleton.mp he, pathGraph_four_mem_edgeSet_iff]
        exact Or.inr (Or.inl rfl)
      · exact absurd ((Finset.mem_singleton.mp he₁).trans (Finset.mem_singleton.mp he₂).symm) hne
    · refine ⟨fun e he ↦ ?_, fun _ he₁ _ he₂ hne ↦ ?_, Finset.card_singleton _⟩
      · rw [Finset.mem_singleton.mp he, pathGraph_four_mem_edgeSet_iff]
        exact Or.inr (Or.inr rfl)
      · exact absurd ((Finset.mem_singleton.mp he₁).trans (Finset.mem_singleton.mp he₂).symm) hne

private lemma pathGraph_four_edgeMatchings_two :
    (SimpleGraph.pathGraph 4).edgeMatchings 2 = { {s(0, 1), s(2, 3)} } := by
  ext M
  rw [SimpleGraph.mem_edgeMatchings_iff, SimpleGraph.isEdgeMatching_iff_card,
    Finset.mem_singleton]
  constructor
  · rintro ⟨hE, hdisj, hcard⟩
    obtain ⟨e₁, e₂, hne, rfl⟩ := Finset.card_eq_two.mp hcard
    have he1 := (pathGraph_four_mem_edgeSet_iff e₁).mp (hE e₁ (Finset.mem_insert_self _ _))
    have he2 := (pathGraph_four_mem_edgeSet_iff e₂).mp
      (hE e₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    have hdisj' := Finset.disjoint_left.mp
      (hdisj (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hne)
    rcases he1 with rfl | rfl | rfl <;> rcases he2 with rfl | rfl | rfl
    · exact absurd rfl hne
    · exact absurd (by decide : (1 : Fin 4) ∈ s(1, 2).toFinset) (hdisj' (by decide))
    · rfl
    · exact absurd (by decide : (1 : Fin 4) ∈ s(0, 1).toFinset) (hdisj' (by decide))
    · exact absurd rfl hne
    · exact absurd (by decide : (2 : Fin 4) ∈ s(2, 3).toFinset) (hdisj' (by decide))
    · rw [Finset.pair_comm]
    · exact absurd (by decide : (2 : Fin 4) ∈ s(1, 2).toFinset) (hdisj' (by decide))
    · exact absurd rfl hne
  · rintro rfl
    refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_, by decide⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rw [pathGraph_four_mem_edgeSet_iff]
      rcases he with rfl | rfl <;> tauto
    · simp only [Finset.mem_insert, Finset.mem_singleton] at he₁ he₂
      rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
      · exact absurd rfl hne
      · decide
      · decide
      · exact absurd rfl hne

private lemma pathGraph_four_matchingCoeffPoly_one :
    (SimpleGraph.pathGraph 4).matchingCoeffPoly 1 = 3 * Polynomial.X + 2 * Polynomial.X ^ 2 := by
  rw [SimpleGraph.matchingCoeffPoly_def, pow_one, pathGraph_four_edgeMatchings_one,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have hs01 : Finset.univ \ ({s(0, 1)} : Finset (Sym2 (Fin 4))).biUnion Sym2.toFinset = {2, 3} :=
    by decide
  have hs12 : Finset.univ \ ({s(1, 2)} : Finset (Sym2 (Fin 4))).biUnion Sym2.toFinset = {0, 3} :=
    by decide
  have hs23 : Finset.univ \ ({s(2, 3)} : Finset (Sym2 (Fin 4))).biUnion Sym2.toFinset = {0, 1} :=
    by decide
  rw [hs01, hs12, hs23, Finset.prod_pair (by decide), Finset.prod_pair (by decide),
    Finset.prod_pair (by decide), pathGraph_four_degree_zero, pathGraph_four_degree_one,
    pathGraph_four_degree_two, pathGraph_four_degree_three]
  norm_num
  ring

private lemma pathGraph_four_matchingCoeffPoly_two :
    (SimpleGraph.pathGraph 4).matchingCoeffPoly 2 = Polynomial.X ^ 2 := by
  rw [SimpleGraph.matchingCoeffPoly_def, pathGraph_four_edgeMatchings_two, Finset.sum_singleton]
  have hs :
      Finset.univ \ ({s(0, 1), s(2, 3)} : Finset (Sym2 (Fin 4))).biUnion Sym2.toFinset = ∅ :=
    by decide
  rw [hs, Finset.prod_empty, mul_one]

private lemma pathGraph_four_qLaplacianPoly_zero :
    (SimpleGraph.pathGraph 4).qLaplacianPoly 0 = 1 - Polynomial.X :=
  (SimpleGraph.isTree_pathGraph_add_one 3).qLaplacianPoly_zero

private lemma pathGraph_four_qLaplacianPoly_one :
    (SimpleGraph.pathGraph 4).qLaplacianPoly 1 = 3 * Polynomial.X := by
  rw [SimpleGraph.qLaplacianPoly_def, Fintype.card_fin]
  have hIcc : (Finset.Icc 1 (4 / 2) : Finset ℕ) = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by omega), pathGraph_four_matchingCoeffPoly_one,
    pathGraph_four_matchingCoeffPoly_two]
  norm_num

private lemma pathGraph_four_qLaplacianPoly_two :
    (SimpleGraph.pathGraph 4).qLaplacianPoly 2 = Polynomial.X ^ 2 := by
  rw [SimpleGraph.qLaplacianPoly_def, Fintype.card_fin]
  have hIcc : (Finset.Icc 2 (4 / 2) : Finset ℕ) = {2} := by decide
  rw [hIcc, Finset.sum_singleton, pathGraph_four_matchingCoeffPoly_two]
  norm_num

/-- Exact closed forms on the 4-vertex path tree `SimpleGraph.pathGraph 4` (`rem:why_5`):
$\overline{\mathrm{TwoRow\_imm}}_1(L_q(P_4)) = 1 + 3 q^2 + \frac{4}{3} q^4$ and
$\overline{\mathrm{TwoRow\_imm}}_2(L_q(P_4)) = 1 + 2 q^2 + 2 q^4$. -/
theorem rem_why_5_pathGraph_four (q : ℝ) :
    twoRowNormImm (by omega : 2 * 1 ≤ 4) ((SimpleGraph.pathGraph 4).qLaplacian q) =
        1 + 3 * q ^ 2 + (4 / 3 : ℝ) * q ^ 4 ∧
      twoRowNormImm (by omega : 2 * 2 ≤ 4) ((SimpleGraph.pathGraph 4).qLaplacian q) =
        1 + 2 * q ^ 2 + 2 * q ^ 4 := by
  have hT : (SimpleGraph.pathGraph 4).IsTree := SimpleGraph.isTree_pathGraph_add_one 3
  constructor
  · rw [eqn_main_ratio_fin hT (by omega : 2 * 1 ≤ 4) q, show 4 / 2 + 1 = 3 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      pathGraph_four_qLaplacianPoly_zero, pathGraph_four_qLaplacianPoly_one,
      pathGraph_four_qLaplacianPoly_two]
    simp only [Nat.cast_one]
    rw [twoRowAlpha_four_one_zero, twoRowAlpha_four_one_one, twoRowAlpha_four_one_two]
    simp
    ring
  · rw [eqn_main_ratio_fin hT (by omega : 2 * 2 ≤ 4) q, show 4 / 2 + 1 = 3 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      pathGraph_four_qLaplacianPoly_zero, pathGraph_four_qLaplacianPoly_one,
      pathGraph_four_qLaplacianPoly_two]
    simp only [Nat.cast_ofNat]
    rw [twoRowAlpha_four_two_zero, twoRowAlpha_four_two_one, twoRowAlpha_four_two_two]
    simp
    ring

/-- Explicit counterexample at `n = 4` showing why `thm_two_row_imm_ineqs` requires `n ≥ 5`
(`rem:why_5`): on `SimpleGraph.pathGraph 4` at `q = 2`,
$\overline{\mathrm{TwoRow\_imm}}_2(L_2(P_4)) = 41 > 103 / 3 =
\overline{\mathrm{TwoRow\_imm}}_1(L_2(P_4))$. -/
theorem rem_why_5_pathGraph_four_violation :
    ¬ (twoRowNormImm (by omega : 2 * 2 ≤ 4) ((SimpleGraph.pathGraph 4).qLaplacian (2 : ℝ)) ≤
      twoRowNormImm (by omega : 2 * 1 ≤ 4) ((SimpleGraph.pathGraph 4).qLaplacian (2 : ℝ))) := by
  obtain ⟨h1, h2⟩ := rem_why_5_pathGraph_four (2 : ℝ)
  rw [h1, h2]
  norm_num

/-! ## 5. Generalized Tree Shift Poset Monotonicity (`cor:gts_poset`) -/

/-- Same-shape $\mathrm{GTS}_n$ monotonicity for normalized two-rowed $q$-Laplacian immanants:
if `T₁ ≤_GTS T₂` (`GenTreeShiftLE T₁ T₂`) with `T₁.IsTree`, then for all `k` with `2 * k ≤ n`
and all `q : ℝ`,
$\overline{\mathrm{TwoRow\_imm}}_k(L_q(T_2)) \le \overline{\mathrm{TwoRow\_imm}}_k(L_q(T_1))$. -/
theorem twoRowNormImm_qLaplacian_le_of_genTreeShiftLE
    {V : Type*} [Fintype V] [DecidableEq V]
    {T₁ T₂ : SimpleGraph V} [DecidableRel T₁.Adj] [DecidableRel T₂.Adj]
    (hT₁ : T₁.IsTree) (hGTS : SimpleGraph.GenTreeShiftLE T₁ T₂)
    {n : ℕ} (e : V ≃ Fin n) {k : ℕ} (hkn : 2 * k ≤ n) (q : ℝ) :
    twoRowNormImm hkn ((T₂.qLaplacian q).submatrix e.symm e.symm) ≤
      twoRowNormImm hkn ((T₁.qLaplacian q).submatrix e.symm e.symm) := by
  have hT₂ : T₂.IsTree := hGTS.isTree_iff.mp hT₁
  rw [eqn_main_ratio hT₂ e hkn q, eqn_main_ratio hT₁ e hkn q]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hnn_q : 0 ≤ twoRowAlpha n k i / twoRowAlpha n k 0 :=
    div_nonneg (twoRowAlpha_nonneg n k i)
      (twoRowAlpha_zero_pos (Int.natCast_nonneg k) (by simpa using hkn)).le
  have hnn_r : 0 ≤ (2 : ℝ) ^ i * ((twoRowAlpha n k i / twoRowAlpha n k 0 : ℚ) : ℝ) :=
    mul_nonneg (by positivity) (by exact_mod_cast hnn_q)
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_right (hGTS.qLaplacianPoly_eval_sq_le i q) hnn_r

/-- Specialization of `twoRowNormImm_qLaplacian_le_of_genTreeShiftLE` to `V = Fin n`. -/
theorem twoRowNormImm_qLaplacian_le_of_genTreeShiftLE_fin
    {n : ℕ} {T₁ T₂ : SimpleGraph (Fin n)} [DecidableRel T₁.Adj] [DecidableRel T₂.Adj]
    (hT₁ : T₁.IsTree) (hGTS : SimpleGraph.GenTreeShiftLE T₁ T₂)
    {k : ℕ} (hkn : 2 * k ≤ n) (q : ℝ) :
    twoRowNormImm hkn (T₂.qLaplacian q) ≤ twoRowNormImm hkn (T₁.qLaplacian q) := by
  simpa using twoRowNormImm_qLaplacian_le_of_genTreeShiftLE hT₁ hGTS (Equiv.refl (Fin n)) hkn q

/-- Combined shape-and-tree monotonicity along `GenTreeShiftLE T₁ T₂` (`cor:gts_poset`
generalized from covers to arbitrary `≤` in $\mathrm{GTS}_n$): for `n ≥ 5`, `1 ≤ k ≤ ⌊n/2⌋`,
and all `q : ℝ`, both chains hold:
1. $\overline{\mathrm{TwoRow\_imm}}_k(L_q(T_2)) \le \overline{\mathrm{TwoRow\_imm}}_k(L_q(T_1))
   \le \overline{\mathrm{TwoRow\_imm}}_{k-1}(L_q(T_1))$,
2. $\overline{\mathrm{TwoRow\_imm}}_k(L_q(T_2)) \le
   \overline{\mathrm{TwoRow\_imm}}_{k-1}(L_q(T_2)) \le
   \overline{\mathrm{TwoRow\_imm}}_{k-1}(L_q(T_1))$. -/
theorem cor_gts_poset_le {V : Type*} [Fintype V] [DecidableEq V]
    {T₁ T₂ : SimpleGraph V} [DecidableRel T₁.Adj] [DecidableRel T₂.Adj]
    (hT₁ : T₁.IsTree) (hGTS : SimpleGraph.GenTreeShiftLE T₁ T₂) {n : ℕ} (e : V ≃ Fin n)
    (hn : 5 ≤ n) {k : ℕ} (hk1 : 1 ≤ k) (hkn : 2 * k ≤ n) (q : ℝ) :
    (twoRowNormImm hkn ((T₂.qLaplacian q).submatrix e.symm e.symm) ≤
        twoRowNormImm hkn ((T₁.qLaplacian q).submatrix e.symm e.symm) ∧
      twoRowNormImm hkn ((T₁.qLaplacian q).submatrix e.symm e.symm) ≤
        twoRowNormImm (by omega : 2 * (k - 1) ≤ n)
          ((T₁.qLaplacian q).submatrix e.symm e.symm)) ∧
    (twoRowNormImm hkn ((T₂.qLaplacian q).submatrix e.symm e.symm) ≤
        twoRowNormImm (by omega : 2 * (k - 1) ≤ n)
          ((T₂.qLaplacian q).submatrix e.symm e.symm) ∧
      twoRowNormImm (by omega : 2 * (k - 1) ≤ n)
          ((T₂.qLaplacian q).submatrix e.symm e.symm) ≤
        twoRowNormImm (by omega : 2 * (k - 1) ≤ n)
          ((T₁.qLaplacian q).submatrix e.symm e.symm)) := by
  have hT₂ : T₂.IsTree := hGTS.isTree_iff.mp hT₁
  exact ⟨⟨twoRowNormImm_qLaplacian_le_of_genTreeShiftLE hT₁ hGTS e hkn q,
      twoRowNormImm_qLaplacian_step hT₁ e hn hk1 hkn q⟩,
    ⟨twoRowNormImm_qLaplacian_step hT₂ e hn hk1 hkn q,
      twoRowNormImm_qLaplacian_le_of_genTreeShiftLE hT₁ hGTS e (by omega : 2 * (k - 1) ≤ n) q⟩⟩

/-- Combined shape-and-tree monotonicity along a covering relation `GenTreeShiftCovers T₁ T₂`
in $\mathrm{GTS}_n$ (`cor:gts_poset`, `draft.tex:848-859`). -/
theorem cor_gts_poset_covers {V : Type*} [Fintype V] [DecidableEq V]
    {T₁ T₂ : SimpleGraph V} [DecidableRel T₁.Adj] [DecidableRel T₂.Adj]
    (hcov : SimpleGraph.GenTreeShiftCovers T₁ T₂) {n : ℕ} (e : V ≃ Fin n)
    (hn : 5 ≤ n) {k : ℕ} (hk1 : 1 ≤ k) (hkn : 2 * k ≤ n) (q : ℝ) :
    (twoRowNormImm hkn ((T₂.qLaplacian q).submatrix e.symm e.symm) ≤
        twoRowNormImm hkn ((T₁.qLaplacian q).submatrix e.symm e.symm) ∧
      twoRowNormImm hkn ((T₁.qLaplacian q).submatrix e.symm e.symm) ≤
        twoRowNormImm (by omega : 2 * (k - 1) ≤ n)
          ((T₁.qLaplacian q).submatrix e.symm e.symm)) ∧
    (twoRowNormImm hkn ((T₂.qLaplacian q).submatrix e.symm e.symm) ≤
        twoRowNormImm (by omega : 2 * (k - 1) ≤ n)
          ((T₂.qLaplacian q).submatrix e.symm e.symm) ∧
      twoRowNormImm (by omega : 2 * (k - 1) ≤ n)
          ((T₂.qLaplacian q).submatrix e.symm e.symm) ≤
        twoRowNormImm (by omega : 2 * (k - 1) ≤ n)
          ((T₁.qLaplacian q).submatrix e.symm e.symm)) :=
  cor_gts_poset_le hcov.isTree_left (SimpleGraph.GenTreeShiftLE.of_covers hcov) e hn hk1 hkn q

/-- Specialization of `cor_gts_poset_le` to `V = Fin n`. -/
theorem cor_gts_poset_le_fin {n : ℕ} {T₁ T₂ : SimpleGraph (Fin n)}
    [DecidableRel T₁.Adj] [DecidableRel T₂.Adj]
    (hT₁ : T₁.IsTree) (hGTS : SimpleGraph.GenTreeShiftLE T₁ T₂)
    (hn : 5 ≤ n) {k : ℕ} (hk1 : 1 ≤ k) (hkn : 2 * k ≤ n) (q : ℝ) :
    (twoRowNormImm hkn (T₂.qLaplacian q) ≤ twoRowNormImm hkn (T₁.qLaplacian q) ∧
      twoRowNormImm hkn (T₁.qLaplacian q) ≤
        twoRowNormImm (by omega : 2 * (k - 1) ≤ n) (T₁.qLaplacian q)) ∧
    (twoRowNormImm hkn (T₂.qLaplacian q) ≤
        twoRowNormImm (by omega : 2 * (k - 1) ≤ n) (T₂.qLaplacian q) ∧
      twoRowNormImm (by omega : 2 * (k - 1) ≤ n) (T₂.qLaplacian q) ≤
        twoRowNormImm (by omega : 2 * (k - 1) ≤ n) (T₁.qLaplacian q)) := by
  simpa using cor_gts_poset_le hT₁ hGTS (Equiv.refl (Fin n)) hn hk1 hkn q

/-- Specialization of `cor_gts_poset_covers` to `V = Fin n`. -/
theorem cor_gts_poset_covers_fin {n : ℕ} {T₁ T₂ : SimpleGraph (Fin n)}
    [DecidableRel T₁.Adj] [DecidableRel T₂.Adj]
    (hcov : SimpleGraph.GenTreeShiftCovers T₁ T₂)
    (hn : 5 ≤ n) {k : ℕ} (hk1 : 1 ≤ k) (hkn : 2 * k ≤ n) (q : ℝ) :
    (twoRowNormImm hkn (T₂.qLaplacian q) ≤ twoRowNormImm hkn (T₁.qLaplacian q) ∧
      twoRowNormImm hkn (T₁.qLaplacian q) ≤
        twoRowNormImm (by omega : 2 * (k - 1) ≤ n) (T₁.qLaplacian q)) ∧
    (twoRowNormImm hkn (T₂.qLaplacian q) ≤
        twoRowNormImm (by omega : 2 * (k - 1) ≤ n) (T₂.qLaplacian q) ∧
      twoRowNormImm (by omega : 2 * (k - 1) ≤ n) (T₂.qLaplacian q) ≤
        twoRowNormImm (by omega : 2 * (k - 1) ≤ n) (T₁.qLaplacian q)) := by
  simpa using cor_gts_poset_covers hcov (Equiv.refl (Fin n)) hn hk1 hkn q

/-! ## 6. Tables for `n = 6, 7, 8` and Recursive Example (`eg:recursive-from-prev`) -/

/-- Exact tables of `twoRowAlpha n k i` for `n = 6, 7, 8` (`0 ≤ k, i ≤ n / 2`) together with
the highlighted recursive identities from `eg:recursive-from-prev` (`draft.tex:518-563`):
`twoRowAlpha 7 2 1 = twoRowAlpha 6 2 1 + twoRowAlpha 6 1 1`,
`twoRowAlpha 8 2 0 = twoRowAlpha 7 2 0 + twoRowAlpha 7 1 0`, and
`twoRowAlpha 8 3 2 = twoRowAlpha 7 3 2 + twoRowAlpha 7 2 2`. -/
theorem example_recursive_from_prev :
    ((List.range 4).map fun i ↦ (List.range 4).map fun k : ℕ ↦ twoRowAlpha 6 k i) =
        [ [1, 5, 9, 5],
          [1, 4, 6, 3],
          [1, 3, 4, 2],
          [1, 2, 3, 1] ] ∧
      ((List.range 4).map fun i ↦ (List.range 4).map fun k : ℕ ↦ twoRowAlpha 7 k i) =
        [ [1, 6, 14, 14],
          [1, 5, 10, 9],
          [1, 4, 7, 6],
          [1, 3, 5, 4] ] ∧
      ((List.range 5).map fun i ↦ (List.range 5).map fun k : ℕ ↦ twoRowAlpha 8 k i) =
        [ [1, 7, 20, 28, 14],
          [1, 6, 15, 19, 9],
          [1, 5, 11, 13, 6],
          [1, 4, 8, 9, 4],
          [1, 3, 6, 6, 3] ] ∧
      twoRowAlpha 7 2 1 = twoRowAlpha 6 2 1 + twoRowAlpha 6 1 1 ∧
      twoRowAlpha 8 2 0 = twoRowAlpha 7 2 0 + twoRowAlpha 7 1 0 ∧
      twoRowAlpha 8 3 2 = twoRowAlpha 7 3 2 + twoRowAlpha 7 2 2 := by
  simp_rw [twoRowAlpha_eq_dp]
  norm_cast

/-- Exact ratio table $\alpha_{6,k,i} / \alpha_{6,k,0}$ for $0 \le k, i \le 3$
(`draft.tex:610-616`). -/
theorem example_ratio_table_six :
    ((List.range 4).map fun i ↦
        (List.range 4).map fun k : ℕ ↦ twoRowAlpha 6 k i / twoRowAlpha 6 k 0) =
      [ [1, 1, 1, 1],
        [1, 4 / 5, 6 / 9, 3 / 5],
        [1, 3 / 5, 4 / 9, 2 / 5],
        [1, 2 / 5, 3 / 9, 1 / 5] ] := by
  have htab :
      [ [twoRowAlphaIntDP 6 0 0, twoRowAlphaIntDP 6 1 0,
          twoRowAlphaIntDP 6 2 0, twoRowAlphaIntDP 6 3 0],
        [twoRowAlphaIntDP 6 0 1, twoRowAlphaIntDP 6 1 1,
          twoRowAlphaIntDP 6 2 1, twoRowAlphaIntDP 6 3 1],
        [twoRowAlphaIntDP 6 0 2, twoRowAlphaIntDP 6 1 2,
          twoRowAlphaIntDP 6 2 2, twoRowAlphaIntDP 6 3 2],
        [twoRowAlphaIntDP 6 0 3, twoRowAlphaIntDP 6 1 3,
          twoRowAlphaIntDP 6 2 3, twoRowAlphaIntDP 6 3 3] ] =
        [ [1, 5, 9, 5],
          [1, 4, 6, 3],
          [1, 3, 4, 2],
          [1, 2, 3, 1] ] := by decide
  simp only [List.cons.injEq, and_true] at htab
  obtain ⟨⟨h00, h01, h02, h03⟩, ⟨h10, h11, h12, h13⟩,
    ⟨h20, h21, h22, h23⟩, ⟨h30, h31, h32, h33⟩⟩ := htab
  change
    [ [twoRowAlpha 6 0 0 / twoRowAlpha 6 0 0,
       twoRowAlpha 6 1 0 / twoRowAlpha 6 1 0,
       twoRowAlpha 6 2 0 / twoRowAlpha 6 2 0,
       twoRowAlpha 6 3 0 / twoRowAlpha 6 3 0],
      [twoRowAlpha 6 0 1 / twoRowAlpha 6 0 0,
       twoRowAlpha 6 1 1 / twoRowAlpha 6 1 0,
       twoRowAlpha 6 2 1 / twoRowAlpha 6 2 0,
       twoRowAlpha 6 3 1 / twoRowAlpha 6 3 0],
      [twoRowAlpha 6 0 2 / twoRowAlpha 6 0 0,
       twoRowAlpha 6 1 2 / twoRowAlpha 6 1 0,
       twoRowAlpha 6 2 2 / twoRowAlpha 6 2 0,
       twoRowAlpha 6 3 2 / twoRowAlpha 6 3 0],
      [twoRowAlpha 6 0 3 / twoRowAlpha 6 0 0,
       twoRowAlpha 6 1 3 / twoRowAlpha 6 1 0,
       twoRowAlpha 6 2 3 / twoRowAlpha 6 2 0,
       twoRowAlpha 6 3 3 / twoRowAlpha 6 3 0] ] = _
  simp only [twoRowAlpha_eq_dp, h00, h01, h02, h03, h10, h11, h12, h13,
    h20, h21, h22, h23, h30, h31, h32, h33]
  norm_num

/-- Worked polynomial coefficient tables for $p_{8,1}(x)$ and $p_{7,3}(x)$ in Section 4
(`draft.tex:908-925`, `draft.tex:948-962`). -/
theorem example_poly_seq_seven_eight :
    ((List.range 9).map fun k : ℕ ↦ pGenCoeff 8 1 k) =
        [1, 7, 22, 41, 50, 41, 22, 7, 1] ∧
      ((List.range 8).map fun k : ℕ ↦ pGenCoeff 7 3 k) =
        [1, 4, 9, 13, 13, 9, 4, 1] := by
  have h1 : ∀ k : ℕ, pGenCoeff 8 1 k = (pGenList 8 1).getD k 0 := fun k ↦ by
    rw [pGenCoeff_of_nonneg 8 1 (Int.natCast_nonneg k), Int.toNat_natCast, getD_pGenList]
  have h2 : ∀ k : ℕ, pGenCoeff 7 3 k = (pGenList 7 3).getD k 0 := fun k ↦ by
    rw [pGenCoeff_of_nonneg 7 3 (Int.natCast_nonneg k), Int.toNat_natCast, getD_pGenList]
  simp_rw [h1, h2]
  decide

end Papers.arxiv_2307_15985

end
