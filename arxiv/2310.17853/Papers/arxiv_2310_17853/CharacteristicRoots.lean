module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki, "Rahman polynomials",
   arXiv:2310.17853 (arXiv:2310.17853v2), https://arxiv.org/abs/2310.17853, DOI:
   https://doi.org/10.1007/s11139-024-00966-8. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_17853.PolynomialDefs
import PaperLib.Combinatorics.SpectralGraph.JoinSpectrum
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Order.IntermediateValue

/-!
# Rahman Polynomials: First Moments, Secular Equations, and Characteristic Roots

Binomial and multinomial weight recurrences, first-moment summation formulas for $K_n^{(1)}$ and
$K_n^{(2)}$, secular determinant factorizations for $F^{(1)}$ and $F^{(2)}$, eigenvalue sum rules,
spectral bounds, and interlacing existence of $n$ pairwise distinct real eigenvalues in Ryu Sasaki,
*Rahman polynomials*, `arXiv:2310.17853v2`, formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_17853.mul_binomWeight`, `mul_binomWeight_of_pos`, `mul_multinomWeight`,
  `sum_coord_mul_rahmanKernel1`, `sum_coord_mul_rahmanKernel2`: weight recurrences and first-moment
  summation formulas.
- `Papers.arxiv_2310_17853.det_sub_charMatrix1`, `det_sub_charMatrix2`,
  `charRoot_ne_alpha_type1`, `charRoot_ne_alpha_type2`, `sum_rule_type1`, `sum_rule_type2`,
  `sum_beta_mul_sysParam1`, `sum_beta_mul_sysParam2`, `charRoot_bounds_type1`,
  `charRoot_bounds_type2`, `exists_isCharRootSeq_charMatrix1`, `exists_isCharRootSeq_charMatrix2`:
  secular determinants, sum rules, eigenvalue bounds, and interlacing root existence.

## Source correspondence

Source file: `main.tex` (`arXiv:2310.17853v2`):

- `\label{sum1form}`, `\label{sumform2}` (`main.tex:562-580`):
  `mul_binomWeight`, `mul_binomWeight_of_pos`, `mul_multinomWeight`, `sum_coord_mul_rahmanKernel1`,
  `sum_coord_mul_rahmanKernel2`.
- `\label{char1eq}`, `\label{sum2rule}` (`main.tex:621-674`):
  `det_sub_charMatrix1`, `det_sub_charMatrix2`, `charRoot_ne_alpha_type1`,
  `charRoot_ne_alpha_type2`, `sum_rule_type1`, `sum_rule_type2`, `sum_beta_mul_sysParam1`,
  `sum_beta_mul_sysParam2`, `charRoot_bounds_type1`, `charRoot_bounds_type2`,
  `exists_isCharRootSeq_charMatrix1`, `exists_isCharRootSeq_charMatrix2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_17853

open Finset

/-! ### Part 1: Recurrences and First-Moment Summation Formulas -/

private abbrev unitVec {n : ℕ} (i : Fin n) : Fin n → ℕ := Pi.single i 1

private theorem sum_binom_one (t : ℕ) (α : ℝ) : ∑ x ∈ range (t + 1), binomWeight x t α = 1 := by
  have h := add_pow α (1 - α) t; rw [add_sub_cancel, one_pow] at h
  rw [h]; exact sum_congr rfl fun _ _ ↦ by rw [binomWeight_def]; ring

private theorem sum_multinom_one {n : ℕ} (s : ℕ) (β : Fin n → ℝ) :
    ∑ x ∈ simplexLattice n s, multinomWeight x s β = 1 := by
  let f : Fin (n + 1) → ℝ := Fin.cons (1 - ∑ i, β i) β
  have hpow := sum_pow_eq_sum_piAntidiag (univ : Finset (Fin (n + 1))) f s
  rw [show ∑ k, f k = 1 by rw [Fin.sum_univ_succ]; simp [f], one_pow] at hpow
  rw [hpow, ← sum_attach (simplexLattice n s), ← sum_attach (piAntidiag univ s)]
  refine Fintype.sum_equiv (simplexLatticeEquivPiAntidiag n s) _ _ fun x ↦ ?_
  rw [simplexLatticeEquivPiAntidiag_apply, multinomWeight_def,
    simplexChoose_of_le (mem_simplexLattice.mp x.2), Fin.prod_univ_succ]
  simp only [extendSimplex_zero, extendSimplex_succ, f, Fin.cons_zero, Fin.cons_succ]; ring

/-- Binomial weight recurrence: $x W_1(x; t, \alpha) = \alpha t W_1(x - 1; t - 1, \alpha)$
for $1 \le x$ and $1 \le t$, and $0$ otherwise. -/
theorem mul_binomWeight (x t : ℕ) (α : ℝ) :
    (x : ℝ) * binomWeight x t α =
      α * (t : ℝ) * if 1 ≤ x ∧ 1 ≤ t then binomWeight (x - 1) (t - 1) α else 0 := by
  cases x with
  | zero => simp
  | succ x' =>
    cases t with
    | zero => simp [binomWeight_of_gt]
    | succ t' =>
      simp only [le_add_iff_nonneg_left, zero_le, and_self, ↓reduceIte, add_tsub_cancel_right]
      rw [binomWeight_def, binomWeight_def, Nat.succ_sub_succ_eq_sub, pow_succ]
      have hch : ((t' + 1).choose (x' + 1) : ℝ) * ((x' + 1 : ℕ) : ℝ) =
          ((t' + 1 : ℕ) : ℝ) * (t'.choose x' : ℝ) := by
        exact_mod_cast (Nat.add_one_mul_choose_eq t' x').symm
      linear_combination α ^ x' * α * (1 - α) ^ (t' - x') * hch

/-- Binomial weight recurrence for $1 \le x$ and $1 \le t$. -/
theorem mul_binomWeight_of_pos {x t : ℕ} (hx : 1 ≤ x) (ht : 1 ≤ t) (α : ℝ) :
    (x : ℝ) * binomWeight x t α = α * (t : ℝ) * binomWeight (x - 1) (t - 1) α := by
  rw [mul_binomWeight, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx, ht⟩ h]

/-- Multinomial weight recurrence: $x_i W_n(\bm{x}; s, \bm{\beta}) =
\beta_i s W_n(\bm{x} - \bm{e}_i; s - 1, \bm{\beta})$ for $1 \le x_i$ and $1 \le s$. -/
theorem mul_multinomWeight {n s : ℕ} {x : Fin n → ℕ} {i : Fin n}
    (hx : 1 ≤ x i) (hs : 1 ≤ s) (β : Fin n → ℝ) :
    (x i : ℝ) * multinomWeight x s β =
      β i * (s : ℝ) * multinomWeight (x - Pi.single i 1) (s - 1) β := by
  change (x i : ℝ) * multinomWeight x s β =
    β i * (s : ℝ) * multinomWeight (x - unitVec i) (s - 1) β
  have hne : ∀ j ∈ univ.erase i, (x - unitVec i) j = x j := fun j hj ↦ by
    simp [unitVec, Pi.single_eq_of_ne (mem_erase.mp hj).1]
  have hsum : (∑ j, (x - unitVec i) j) + 1 = ∑ j, x j := by
    rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ x (mem_univ i),
      sum_congr rfl fun j hj ↦ hne j hj]
    simp only [unitVec, Pi.sub_apply, Pi.single_eq_same]
    change (x i - 1 + ∑ j ∈ univ.erase i, x j) + 1 = x i + ∑ j ∈ univ.erase i, x j
    omega
  by_cases hxs : ∑ j, x j ≤ s
  · have hrem : s - 1 - ∑ j, (x - unitVec i) j = s - ∑ j, x j := by omega
    have hch_nat : x i * simplexChoose s x = s * simplexChoose (s - 1) (x - unitVec i) := by
      have h1 := simplexChoose_mul_factorial hxs
      have h2 := simplexChoose_mul_factorial (by omega : ∑ j, (x - unitVec i) j ≤ s - 1)
      rw [hrem] at h2
      have hfac : ∏ j, (x j).factorial = x i * ∏ j, ((x - unitVec i) j).factorial := by
        rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ (mem_univ i),
          prod_congr rfl fun j hj ↦ congrArg Nat.factorial (hne j hj).symm, ← mul_assoc]
        simp only [unitVec, Pi.sub_apply, Pi.single_eq_same]
        rw [Nat.mul_factorial_pred (by omega)]
      have hmul_eq :
          (x i * simplexChoose s x) * ((s - ∑ j, x j).factorial *
              ∏ j, ((x - unitVec i) j).factorial) =
          (s * simplexChoose (s - 1) (x - unitVec i)) *
              ((s - ∑ j, x j).factorial * ∏ j, ((x - unitVec i) j).factorial) :=
        calc (x i * simplexChoose s x) * ((s - ∑ j, x j).factorial *
                ∏ j, ((x - unitVec i) j).factorial)
            = simplexChoose s x * ((s - ∑ j, x j).factorial *
                (x i * ∏ j, ((x - unitVec i) j).factorial)) := by ring
          _ = s.factorial := by rw [← hfac, h1]
          _ = s * (s - 1).factorial := (Nat.mul_factorial_pred (by omega : s ≠ 0)).symm
          _ = _ := by rw [← h2]; ring
      exact Nat.eq_of_mul_eq_mul_right (by positivity) hmul_eq
    have hch : (x i : ℝ) * (simplexChoose s x : ℝ) =
        (s : ℝ) * (simplexChoose (s - 1) (x - unitVec i) : ℝ) := by exact_mod_cast hch_nat
    have hpow : ∏ j, β j ^ x j = β i * ∏ j, β j ^ (x - unitVec i) j := by
      rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ (mem_univ i),
        prod_congr rfl fun j hj ↦ congrArg (β j ^ ·) (hne j hj).symm, ← mul_assoc]
      congr 1; simp only [unitVec, Pi.sub_apply, Pi.single_eq_same]
      conv_lhs => rw [show x i = (x i - 1) + 1 by omega, pow_succ']
    rw [multinomWeight_def, multinomWeight_def, hrem, hpow]
    linear_combination (1 - ∑ j, β j) ^ (s - ∑ j, x j) *
      (β i * ∏ j, β j ^ (x - unitVec i) j) * hch
  · rw [multinomWeight_of_gt (by omega), multinomWeight_of_gt (by omega)]; ring

private theorem sum_shift_simplex {n N : ℕ} {z : Fin n → ℕ} (hz : z ∈ simplexLattice n N)
    (f : (Fin n → ℕ) → ℝ) :
    ∑ x : simplexLattice n N, (if ∀ j, z j ≤ x.1 j then f (x.1 - z) else 0) =
      ∑ w ∈ simplexLattice n (N - ∑ j, z j), f w := by
  rw [univ_eq_attach, sum_attach (simplexLattice n N)
    (fun x ↦ if ∀ j, z j ≤ x j then f (x - z) else 0)]
  let emb : (Fin n → ℕ) ↪ (Fin n → ℕ) := ⟨fun w ↦ w + z, fun _ _ h ↦ funext fun j ↦ by
    have hj := congr_fun h j; simp only [Pi.add_apply] at hj; omega⟩
  have hsub : (simplexLattice n (N - ∑ j, z j)).map emb ⊆ simplexLattice n N := fun x hx ↦ by
    obtain ⟨w, hw, rfl⟩ := mem_map.mp hx; rw [mem_simplexLattice] at hz hw ⊢
    change ∑ j, (w j + z j) ≤ N; rw [sum_add_distrib]; omega
  rw [← sum_subset hsub, sum_map]
  · refine sum_congr rfl fun w _ ↦ ?_
    have hle : ∀ j, z j ≤ emb w j := fun j ↦ Nat.le_add_left (z j) (w j)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h,
      show emb w - z = w from funext fun j ↦ Nat.add_sub_cancel (w j) (z j)]
  · intro x hx hnot
    by_cases hle : ∀ j, z j ≤ x j
    · exfalso; apply hnot; rw [mem_map]
      refine ⟨x - z, ?_, funext fun j ↦ Nat.sub_add_cancel (hle j)⟩
      rw [mem_simplexLattice] at hx hz ⊢
      have : (∑ j, (x - z) j) + ∑ j, z j = ∑ j, x j := by
        rw [← sum_add_distrib]; exact sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (hle j)
      omega
    · exact ite_eq_right_iff.mpr fun h ↦ absurd h hle

private theorem sum_shift_single {n s' : ℕ} (i : Fin n) (g : (Fin n → ℕ) → ℝ)
    (hg0 : ∀ x ∈ simplexLattice n (s' + 1), x i = 0 → g x = 0) :
    ∑ x ∈ simplexLattice n (s' + 1), g x = ∑ w ∈ simplexLattice n s', g (w + unitVec i) := by
  have hz : unitVec i ∈ simplexLattice n (s' + 1) := by rw [mem_simplexLattice]; simp [unitVec]
  have h := sum_shift_simplex hz (fun w ↦ g (w + unitVec i))
  simp only [unitVec, sum_pi_single', mem_univ, ↓reduceIte, add_tsub_cancel_right] at h
  rw [← h, univ_eq_attach]
  refine (sum_attach (simplexLattice n (s' + 1)) g).symm.trans (sum_congr rfl fun x _ ↦ ?_)
  by_cases hxi : x.1 i = 0
  · rw [hg0 x.1 x.2 hxi, ite_eq_right_iff.mpr fun hle ↦ by have := hle i; simp at this; omega]
  · have hle : ∀ j, unitVec i j ≤ x.1 j := fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp only [unitVec, Pi.single_eq_same]; omega
      · simp [unitVec, hji]
    rw [ite_eq_left_iff.mpr fun hc ↦ absurd hle hc]
    congr 1; exact (funext fun j ↦ Nat.sub_add_cancel (hle j)).symm

private theorem sum_coord_multinom {n : ℕ} (s : ℕ) (β : Fin n → ℝ) (i : Fin n) :
    ∑ x ∈ simplexLattice n s, (x i : ℝ) * multinomWeight x s β = β i * (s : ℝ) := by
  cases s with
  | zero =>
    rw [sum_eq_zero fun x hx ↦ ?_]; · simp
    have := single_le_sum (f := x) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
    have := mem_simplexLattice.mp hx; simp [show x i = 0 by omega]
  | succ s' =>
    rw [sum_shift_single i _ (fun x _ hxi ↦ by simp [hxi])]
    have hstep : ∀ w ∈ simplexLattice n s', ((w + unitVec i) i : ℝ) *
        multinomWeight (w + unitVec i) (s' + 1) β =
        β i * ((s' + 1 : ℕ) : ℝ) * multinomWeight w s' β := fun w _ ↦ by
      have hback : (w + unitVec i) - unitVec i = w := funext fun _ ↦ Nat.add_sub_cancel _ _
      simpa [unitVec, hback] using
        mul_multinomWeight (by simp [unitVec] : 1 ≤ (w + unitVec i) i) (Nat.succ_pos s') β
    rw [sum_congr rfl hstep, ← mul_sum, sum_multinom_one, mul_one]

private theorem sum_box_eq_simplex {n N : ℕ} (y : simplexLattice n N) (α : Fin n → ℝ)
    (g : (Fin n → ℕ) → ℝ) :
    ∑ z ∈ simplexLattice n N, g z * ∏ j, binomWeight (z j) (y.1 j) (α j) =
      ∑ z ∈ Fintype.piFinset (fun j ↦ range (y.1 j + 1)),
        g z * ∏ j, binomWeight (z j) (y.1 j) (α j) := by
  have hsub : Fintype.piFinset (fun j ↦ range (y.1 j + 1)) ⊆ simplexLattice n N := fun z hz ↦ by
    rw [mem_simplexLattice]
    exact le_trans (sum_le_sum fun j _ ↦ by
      have := mem_range.mp (Fintype.mem_piFinset.mp hz j); omega) (mem_simplexLattice.mp y.2)
  refine (sum_subset hsub fun z _ hnot ↦ ?_).symm
  obtain ⟨j, hj⟩ : ∃ j, y.1 j < z j := by
    by_contra hall; push Not at hall
    exact hnot (Fintype.mem_piFinset.mpr fun j ↦ mem_range.mpr (Nat.lt_succ_of_le (hall j)))
  rw [prod_eq_zero (mem_univ j) (binomWeight_of_gt hj (α j)), mul_zero]

private theorem sum_prod_binom_one {n N : ℕ} (y : simplexLattice n N) (α : Fin n → ℝ) :
    ∑ z ∈ simplexLattice n N, ∏ j, binomWeight (z j) (y.1 j) (α j) = 1 := by
  have h := sum_box_eq_simplex y α (fun _ ↦ 1); simp only [one_mul] at h
  rw [h, ← prod_univ_sum (fun j ↦ range (y.1 j + 1)) (fun j t ↦ binomWeight t (y.1 j) (α j))]
  exact prod_eq_one fun j _ ↦ sum_binom_one (y.1 j) (α j)

private theorem sum_coord_prod_binom {n N : ℕ} (y : simplexLattice n N) (α : Fin n → ℝ)
    (i : Fin n) :
    ∑ z ∈ simplexLattice n N, (z i : ℝ) * ∏ j, binomWeight (z j) (y.1 j) (α j) =
      α i * (y.1 i : ℝ) := by
  have h1 : ∀ t : ℕ, ∑ x ∈ range (t + 1), (x : ℝ) * binomWeight x t (α i) = α i * (t : ℝ) := by
    intro t; cases t with
    | zero => simp
    | succ t' =>
      rw [sum_range_succ']; simp only [Nat.cast_zero, zero_mul, add_zero]
      rw [sum_congr rfl fun x _ ↦
          show ((x + 1 : ℕ) : ℝ) * binomWeight (x + 1) (t' + 1) (α i) =
            α i * ((t' + 1 : ℕ) : ℝ) * binomWeight x t' (α i) from
          mul_binomWeight_of_pos (Nat.succ_pos x) (Nat.succ_pos t') (α i),
        ← mul_sum, sum_binom_one, mul_one]
  rw [sum_box_eq_simplex,
    sum_congr rfl fun z _ ↦ show (z i : ℝ) * ∏ j, binomWeight (z j) (y.1 j) (α j) =
        ∏ j, (if j = i then (z j : ℝ) else 1) * binomWeight (z j) (y.1 j) (α j) by
      rw [prod_mul_distrib]; simp,
    ← prod_univ_sum (fun j ↦ range (y.1 j + 1))
      (fun j t ↦ (if j = i then (t : ℝ) else 1) * binomWeight t (y.1 j) (α j)),
    ← mul_prod_erase _ _ (mem_univ i),
    prod_eq_one fun j hj ↦ by
      simp only [(mem_erase.mp hj).1, ↓reduceIte, one_mul]; exact sum_binom_one _ _,
    mul_one]
  simp only [↓reduceIte]; exact h1 (y.1 i)

private theorem sum_conv_kernel {n N : ℕ} (α β : Fin n → ℝ) (y : simplexLattice n N)
    (S : (Fin n → ℕ) → ℕ) (hS : ∀ z, (∀ j, z j ≤ y.1 j) → S z ≤ N - ∑ j, z j) :
    ((∑ x : simplexLattice n N, ∑ z ∈ simplexLattice n N, if ∀ j, z j ≤ x.1 j then
        multinomWeight (x.1 - z) (S z) β * ∏ j, binomWeight (z j) (y.1 j) (α j) else 0) = 1) ∧
    ∀ i : Fin n,
      (∑ x : simplexLattice n N, (x.1 i : ℝ) * ∑ z ∈ simplexLattice n N, if ∀ j, z j ≤ x.1 j then
          multinomWeight (x.1 - z) (S z) β * ∏ j, binomWeight (z j) (y.1 j) (α j) else 0) =
        β i * (∑ z ∈ simplexLattice n N, (S z : ℝ) * ∏ j, binomWeight (z j) (y.1 j) (α j)) +
          α i * (y.1 i : ℝ) := by
  have hsub : ∀ z, (∀ j, z j ≤ y.1 j) → simplexLattice n (S z) ⊆ simplexLattice n (N - ∑ j, z j) :=
    fun z hzy w hw ↦ by rw [mem_simplexLattice] at hw ⊢; exact le_trans hw (hS z hzy)
  have hzero : ∀ z : Fin n → ℕ, ¬ (∀ j, z j ≤ y.1 j) →
      ∏ j, binomWeight (z j) (y.1 j) (α j) = 0 := fun z h ↦ by
    push Not at h; obtain ⟨j, hj⟩ := h; exact prod_eq_zero (mem_univ j) (binomWeight_of_gt hj (α j))
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [sum_comm]; refine (sum_congr rfl fun z hz ↦ ?_).trans (sum_prod_binom_one y α)
    by_cases hzy : ∀ j, z j ≤ y.1 j
    · rw [sum_shift_simplex hz (fun w ↦ multinomWeight w (S z) β *
          ∏ j, binomWeight (z j) (y.1 j) (α j)), ← sum_mul,
        ← sum_subset (hsub z hzy) fun w _ hnot ↦
          multinomWeight_of_gt (by rw [mem_simplexLattice] at hnot; omega) β,
        sum_multinom_one, one_mul]
    · simp [hzero z hzy]
  · simp_rw [mul_sum]; rw [sum_comm]
    have hin : ∀ z ∈ simplexLattice n N,
        (∑ x : simplexLattice n N, (x.1 i : ℝ) * if ∀ j, z j ≤ x.1 j then
            multinomWeight (x.1 - z) (S z) β * ∏ j, binomWeight (z j) (y.1 j) (α j) else 0) =
        (β i * (S z : ℝ) + (z i : ℝ)) * ∏ j, binomWeight (z j) (y.1 j) (α j) := fun z hz ↦ by
      by_cases hzy : ∀ j, z j ≤ y.1 j
      · rw [sum_congr rfl fun x _ ↦ show (x.1 i : ℝ) * (if ∀ j, z j ≤ x.1 j then
              multinomWeight (x.1 - z) (S z) β * ∏ j, binomWeight (z j) (y.1 j) (α j) else 0) =
            if ∀ j, z j ≤ x.1 j then (((x.1 - z) i : ℝ) + (z i : ℝ)) *
              (multinomWeight (x.1 - z) (S z) β * ∏ j, binomWeight (z j) (y.1 j) (α j)) else 0 by
            split_ifs with hle
            · congr 1; exact_mod_cast (Nat.sub_add_cancel (hle i)).symm
            · simp,
          sum_shift_simplex hz (fun w ↦ ((w i : ℝ) + (z i : ℝ)) *
            (multinomWeight w (S z) β * ∏ j, binomWeight (z j) (y.1 j) (α j))),
          ← sum_subset (hsub z hzy) (fun w _ hnot ↦ by
            rw [mem_simplexLattice] at hnot; rw [multinomWeight_of_gt (by omega) β]; ring),
          sum_congr rfl fun w _ ↦ show ((w i : ℝ) + (z i : ℝ)) *
            (multinomWeight w (S z) β * ∏ j, binomWeight (z j) (y.1 j) (α j)) =
            ((w i : ℝ) * multinomWeight w (S z) β) * (∏ j, binomWeight (z j) (y.1 j) (α j)) +
            (z i : ℝ) * multinomWeight w (S z) β * (∏ j, binomWeight (z j) (y.1 j) (α j)) by ring,
          sum_add_distrib, ← sum_mul, ← sum_mul, ← mul_sum, sum_coord_multinom,
          sum_multinom_one, mul_one]; ring
      · simp [hzero z hzy]
    rw [sum_congr rfl hin, sum_congr rfl fun z _ ↦ show (β i * (S z : ℝ) + (z i : ℝ)) *
        ∏ j, binomWeight (z j) (y.1 j) (α j) = β i * ((S z : ℝ) *
        ∏ j, binomWeight (z j) (y.1 j) (α j)) + (z i : ℝ) * ∏ j, binomWeight (z j) (y.1 j) (α j)
        by ring, sum_add_distrib, ← mul_sum, sum_coord_prod_binom]

/-- Type (1) first-moment summation formula:
$\sum_{\bm{x} \in \mathcal{X}} x_i K_n^{(1)}(\bm{x}, \bm{y}) =
\beta_i N - \beta_i \sum_j \alpha_j y_j + \alpha_i y_i$. -/
theorem sum_coord_mul_rahmanKernel1 {n N : ℕ} (α β : Fin n → ℝ)
    (y : simplexLattice n N) (i : Fin n) :
    ∑ x : simplexLattice n N, (x.1 i : ℝ) * rahmanKernel1 N α β x y =
      β i * (N : ℝ) - β i * (∑ j, α j * (y.1 j : ℝ)) + α i * (y.1 i : ℝ) := by
  simp_rw [rahmanKernel1_apply]
  rw [(sum_conv_kernel α β y (fun z ↦ N - ∑ j, z j) (fun _ _ ↦ le_rfl)).2 i]
  have hS : ∑ z ∈ simplexLattice n N, ((N - ∑ j, z j : ℕ) : ℝ) *
      ∏ j, binomWeight (z j) (y.1 j) (α j) = (N : ℝ) - ∑ j, α j * (y.1 j : ℝ) := by
    rw [sum_congr rfl fun z hz ↦ show ((N - ∑ j, z j : ℕ) : ℝ) *
          ∏ j, binomWeight (z j) (y.1 j) (α j) =
          (N : ℝ) * (∏ j, binomWeight (z j) (y.1 j) (α j)) -
            ∑ j, (z j : ℝ) * ∏ k, binomWeight (z k) (y.1 k) (α k) by
          rw [Nat.cast_sub (mem_simplexLattice.mp hz), Nat.cast_sum, ← sum_mul]; ring,
      sum_sub_distrib, ← mul_sum, sum_prod_binom_one, mul_one, sum_comm]
    simp_rw [sum_coord_prod_binom]
  rw [hS]; ring

/-- Type (2) first-moment summation formula:
$\sum_{\bm{x} \in \mathcal{X}} x_i K_n^{(2)}(\bm{x}, \bm{y}) =
\beta_i (N - |\bm{y}|) + \alpha_i y_i$. -/
theorem sum_coord_mul_rahmanKernel2 {n N : ℕ} (α β : Fin n → ℝ)
    (y : simplexLattice n N) (i : Fin n) :
    ∑ x : simplexLattice n N, (x.1 i : ℝ) * rahmanKernel2 N α β x y =
      β i * ((N : ℝ) - ∑ j, (y.1 j : ℝ)) + α i * (y.1 i : ℝ) := by
  simp_rw [rahmanKernel2_apply]
  rw [(sum_conv_kernel α β y (fun _ ↦ N - ∑ j, y.1 j)
      (fun z hzy ↦ by have := sum_le_sum fun j (_ : j ∈ univ) ↦ hzy j; omega)).2 i,
    ← mul_sum, sum_prod_binom_one, mul_one, Nat.cast_sub (mem_simplexLattice.mp y.2), Nat.cast_sum]

/-! ### Part 2: Secular Determinant, Eigenvalue Interlacing, and Sum Rules -/

/-- Secular determinant formula for Type (1) characteristic matrix $F^{(1)}$. -/
theorem det_sub_charMatrix1 {n : ℕ} (α β : Fin n → ℝ) (μ : ℝ) :
    (μ • (1 : Matrix (Fin n) (Fin n) ℝ) - charMatrix1 α β).det =
      (∏ i, (μ - α i)) + ∑ i, α i * β i * ∏ k ∈ univ.erase i, (μ - α k) := by
  rw [show μ • (1 : Matrix (Fin n) (Fin n) ℝ) - charMatrix1 α β =
      Matrix.diagonal (fun i ↦ μ - α i) + Matrix.vecMulVec α β by
    ext i j; rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, charMatrix1_apply,
      Matrix.add_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply]
    simp only [smul_eq_mul]; split_ifs <;> ring, Matrix.det_diagonal_add_vecMulVec_prod_erase]

/-- Secular determinant formula for Type (2) characteristic matrix $F^{(2)}$. -/
theorem det_sub_charMatrix2 {n : ℕ} (α β : Fin n → ℝ) (μ : ℝ) :
    (μ • (1 : Matrix (Fin n) (Fin n) ℝ) - charMatrix2 α β).det =
      (∏ i, (μ - α i)) + ∑ i, β i * ∏ k ∈ univ.erase i, (μ - α k) := by
  rw [show μ • (1 : Matrix (Fin n) (Fin n) ℝ) - charMatrix2 α β =
      Matrix.diagonal (fun i ↦ μ - α i) + Matrix.vecMulVec (fun _ ↦ 1) β by
    ext i j; rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, charMatrix2_apply,
      Matrix.add_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply]
    simp only [smul_eq_mul]; split_ifs <;> ring, Matrix.det_diagonal_add_vecMulVec_prod_erase]
  simp only [one_mul]

private theorem secular_eval_alpha {n : ℕ} (α w : Fin n → ℝ) (i₀ : Fin n) :
    (∏ i, (α i₀ - α i)) + ∑ i, w i * ∏ k ∈ univ.erase i, (α i₀ - α k) =
      w i₀ * ∏ k ∈ univ.erase i₀, (α i₀ - α k) := by
  rw [prod_eq_zero (mem_univ i₀) (sub_self _), zero_add]
  refine sum_eq_single i₀ (fun i _ hi ↦ ?_) (fun h ↦ absurd (mem_univ i₀) h)
  rw [prod_eq_zero (mem_erase.mpr ⟨hi.symm, mem_univ i₀⟩) (sub_self _), mul_zero]

private theorem secular_root_ne_alpha {n : ℕ} {α w : Fin n → ℝ} (hinj : Function.Injective α)
    (hw : ∀ i, w i ≠ 0) {μ : ℝ}
    (hμ : (∏ i, (μ - α i)) + ∑ i, w i * ∏ k ∈ univ.erase i, (μ - α k) = 0) (i : Fin n) :
    μ ≠ α i := by
  rintro rfl; rw [secular_eval_alpha] at hμ
  exact mul_ne_zero (hw i) (prod_ne_zero_iff.mpr fun k hk ↦
    sub_ne_zero.mpr fun h ↦ (mem_erase.mp hk).1 (hinj h.symm)) hμ

private theorem secular_sum_rule {n : ℕ} {α w : Fin n → ℝ} {μ : ℝ} (hne : ∀ i, μ ≠ α i)
    (hμ : (∏ i, (μ - α i)) + ∑ i, w i * ∏ k ∈ univ.erase i, (μ - α k) = 0) :
    ∑ i, w i / (μ - α i) = -1 := by
  have hsub : ∀ i, μ - α i ≠ 0 := fun i ↦ sub_ne_zero.mpr (hne i)
  have hdiv : ((∏ i, (μ - α i)) + ∑ i, w i * ∏ k ∈ univ.erase i, (μ - α k)) /
      (∏ i, (μ - α i)) = 0 := by rw [hμ, zero_div]
  rw [add_div, div_self (prod_ne_zero_iff.mpr fun i _ ↦ hsub i), sum_div,
    sum_congr rfl fun i _ ↦ show w i * (∏ k ∈ univ.erase i, (μ - α k)) / (∏ k, (μ - α k)) =
      w i / (μ - α i) by
      rw [← mul_prod_erase _ _ (mem_univ i)]
      field_simp [hsub i, prod_ne_zero_iff.mpr fun k _ ↦ hsub k]] at hdiv
  linarith

/-- Any real root $\mu$ of $\det(\mu I_n - F^{(1)}) = 0$ avoids all $\alpha_i$. -/
theorem charRoot_ne_alpha_type1 {n : ℕ} {α β : Fin n → ℝ}
    (hparam : IsValidRahmanParams α β) (hinj : Function.Injective α) {μ : ℝ}
    (hμ : (μ • (1 : Matrix (Fin n) (Fin n) ℝ) - charMatrix1 α β).det = 0) (i : Fin n) :
    μ ≠ α i := by
  rw [isValidRahmanParams_iff] at hparam; rw [det_sub_charMatrix1] at hμ
  exact secular_root_ne_alpha hinj
    (fun k ↦ mul_ne_zero (hparam.1 k).1.ne' (hparam.2.1 k).1.ne') hμ i

/-- Any real root $\mu$ of $\det(\mu I_n - F^{(2)}) = 0$ avoids all $\alpha_i$. -/
theorem charRoot_ne_alpha_type2 {n : ℕ} {α β : Fin n → ℝ}
    (hparam : IsValidRahmanParams α β) (hinj : Function.Injective α) {μ : ℝ}
    (hμ : (μ • (1 : Matrix (Fin n) (Fin n) ℝ) - charMatrix2 α β).det = 0) (i : Fin n) :
    μ ≠ α i := by
  rw [isValidRahmanParams_iff] at hparam; rw [det_sub_charMatrix2] at hμ
  exact secular_root_ne_alpha hinj (fun k ↦ (hparam.2.1 k).1.ne') hμ i

/-- Type (1) eigenvalue sum rule: $\sum_i \frac{\alpha_i \beta_i}{\mu - \alpha_i} = -1$. -/
theorem sum_rule_type1 {n : ℕ} {α β : Fin n → ℝ}
    (hparam : IsValidRahmanParams α β) (hinj : Function.Injective α) {μ : ℝ}
    (hμ : (μ • (1 : Matrix (Fin n) (Fin n) ℝ) - charMatrix1 α β).det = 0) :
    ∑ i, α i * β i / (μ - α i) = -1 :=
  secular_sum_rule (charRoot_ne_alpha_type1 hparam hinj hμ) (by rwa [det_sub_charMatrix1] at hμ)

/-- Type (2) eigenvalue sum rule: $\sum_i \frac{\beta_i}{\mu - \alpha_i} = -1$. -/
theorem sum_rule_type2 {n : ℕ} {α β : Fin n → ℝ}
    (hparam : IsValidRahmanParams α β) (hinj : Function.Injective α) {μ : ℝ}
    (hμ : (μ • (1 : Matrix (Fin n) (Fin n) ℝ) - charMatrix2 α β).det = 0) :
    ∑ i, β i / (μ - α i) = -1 :=
  secular_sum_rule (charRoot_ne_alpha_type2 hparam hinj hμ) (by rwa [det_sub_charMatrix2] at hμ)

/-- Equivalent Type (1) sum rule: $\sum_i \beta_i u^{(1)}_{ij} = 1 - \lambda_j$. -/
theorem sum_beta_mul_sysParam1 {n : ℕ} {α β lam : Fin n → ℝ}
    (hparam : IsValidRahmanParams α β) (hinj : Function.Injective α)
    (hlam : IsCharRootSeq (charMatrix1 α β) lam) (j : Fin n) :
    ∑ i, β i * sysParam1 α lam i j = 1 - lam j := by
  have hr := sum_rule_type1 hparam hinj (((isCharRootSeq_iff _ _).mp hlam).2 j)
  rw [sum_congr rfl fun i _ ↦ show β i * sysParam1 α lam i j =
      (lam j - 1) * (α i * β i / (lam j - α i)) by simp only [sysParam1_apply]; ring,
    ← mul_sum, hr]; ring

/-- Equivalent Type (2) sum rule: $\sum_i \beta_i u^{(2)}_{ij} = 1 - \lambda_j$. -/
theorem sum_beta_mul_sysParam2 {n : ℕ} {α β lam : Fin n → ℝ}
    (hparam : IsValidRahmanParams α β) (hinj : Function.Injective α)
    (hlam : IsCharRootSeq (charMatrix2 α β) lam) (j : Fin n) :
    ∑ i, β i * sysParam2 α lam i j = 1 - lam j := by
  have hr := sum_rule_type2 hparam hinj (((isCharRootSeq_iff _ _).mp hlam).2 j)
  rw [sum_congr rfl fun i _ ↦ show β i * sysParam2 α lam i j =
      (lam j - 1) * (β i / (lam j - α i)) by simp only [sysParam2_apply]; ring,
    ← mul_sum, hr]; ring

/-- Every real eigenvalue of $F^{(1)}$ satisfies $0 < \mu < 1$. -/
theorem charRoot_bounds_type1 {n : ℕ} {α β : Fin n → ℝ}
    (hparam : IsValidRahmanParams α β) (hinj : Function.Injective α) {μ : ℝ}
    (hμ : (μ • (1 : Matrix (Fin n) (Fin n) ℝ) - charMatrix1 α β).det = 0) :
    0 < μ ∧ μ < 1 := by
  have hr := sum_rule_type1 hparam hinj hμ; rw [isValidRahmanParams_iff] at hparam
  refine ⟨by_contra fun hle ↦ ?_, by_contra fun hge ↦ ?_⟩
  · push Not at hle
    have : -∑ i, β i ≤ ∑ i, α i * β i / (μ - α i) := by
      rw [← sum_neg_distrib]
      exact sum_le_sum fun i _ ↦ (le_div_iff_of_neg (by linarith [(hparam.1 i).1])).mpr
        (by nlinarith [(hparam.1 i).1, (hparam.2.1 i).1])
    linarith [hparam.2.2]
  · push Not at hge
    have : 0 ≤ ∑ i, α i * β i / (μ - α i) := sum_nonneg fun i _ ↦
      div_nonneg (mul_nonneg (hparam.1 i).1.le (hparam.2.1 i).1.le) (by linarith [(hparam.1 i).2])
    linarith

/-- Every real eigenvalue of $F^{(2)}$ satisfies $-1 < \mu < 1$. -/
theorem charRoot_bounds_type2 {n : ℕ} {α β : Fin n → ℝ}
    (hparam : IsValidRahmanParams α β) (hinj : Function.Injective α) {μ : ℝ}
    (hμ : (μ • (1 : Matrix (Fin n) (Fin n) ℝ) - charMatrix2 α β).det = 0) :
    -1 < μ ∧ μ < 1 := by
  have hr := sum_rule_type2 hparam hinj hμ; rw [isValidRahmanParams_iff] at hparam
  refine ⟨by_contra fun hle ↦ ?_, by_contra fun hge ↦ ?_⟩
  · push Not at hle
    have : -∑ i, β i ≤ ∑ i, β i / (μ - α i) := by
      rw [← sum_neg_distrib]
      exact sum_le_sum fun i _ ↦ (le_div_iff_of_neg (by linarith [(hparam.1 i).1])).mpr
        (by nlinarith [(hparam.1 i).1, (hparam.2.1 i).1])
    linarith [hparam.2.2]
  · push Not at hge
    have : 0 ≤ ∑ i, β i / (μ - α i) := sum_nonneg fun i _ ↦
      div_nonneg (hparam.2.1 i).1.le (by linarith [(hparam.1 i).2])
    linarith

private theorem exists_interlacing_roots {n : ℕ} (α w : Fin n → ℝ)
    (hα : ∀ i, 0 < α i ∧ α i < 1) (hinj : Function.Injective α)
    (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i < 1) :
    ∃ lam : Fin n → ℝ, Function.Injective lam ∧
      ∀ j, (∏ i, (lam j - α i)) + ∑ i, w i * ∏ k ∈ univ.erase i, (lam j - α k) = 0 := by
  let p : ℝ → ℝ := fun μ ↦ (∏ i, (μ - α i)) + ∑ i, w i * ∏ k ∈ univ.erase i, (μ - α k)
  have hp_cont : Continuous p := by fun_prop
  let σ : Equiv.Perm (Fin n) := Tuple.sort α
  have hσ : StrictMono (α ∘ σ) :=
    (Tuple.monotone_sort α).strictMono_of_injective (hinj.comp σ.injective)
  have hsign_alpha : ∀ m : Fin n, 0 < (-1 : ℝ) ^ (n - 1 - (m : ℕ)) * p (α (σ m)) := fun m ↦ by
    have hperm : ∏ k ∈ univ.erase (σ m), (α (σ m) - α k) =
        ∏ r ∈ univ.erase m, (α (σ m) - α (σ r)) :=
      (prod_equiv σ (fun r ↦ by simp [σ.injective.eq_iff]) (fun _ _ ↦ rfl)).symm
    have hunion : univ.erase m = Ioi m ∪ Iio m := by
      ext r; simp only [mem_erase, mem_univ, and_true, mem_union, mem_Ioi, mem_Iio]
      exact ne_iff_lt_or_gt.trans or_comm
    have hprod_pos : 0 < (-1 : ℝ) ^ (n - 1 - (m : ℕ)) *
        ∏ r ∈ univ.erase m, (α (σ m) - α (σ r)) := by
      rw [hunion, prod_union (disjoint_Ioi_Iio m), ← Fin.card_Ioi m, ← mul_assoc, ← prod_const,
        ← prod_mul_distrib]
      exact mul_pos
        (prod_pos fun r hr ↦ by have hlt : α (σ m) < α (σ r) := hσ (mem_Ioi.mp hr); linarith)
        (prod_pos fun r hr ↦ by have hlt : α (σ r) < α (σ m) := hσ (mem_Iio.mp hr); linarith)
    change 0 < (-1 : ℝ) ^ (n - 1 - (m : ℕ)) *
      ((∏ i, (α (σ m) - α i)) + ∑ i, w i * ∏ k ∈ univ.erase i, (α (σ m) - α k))
    rw [secular_eval_alpha α w (σ m), hperm]
    have := mul_pos (hw_pos (σ m)) hprod_pos; linarith
  have hsign_neg_one : 0 < (-1 : ℝ) ^ n * p (-1) := by
    have hprod_pos : 0 < (-1 : ℝ) ^ n * ∏ i, (-1 - α i) := by
      rw [show (-1 : ℝ) ^ n = ∏ _i : Fin n, (-1 : ℝ) by simp, ← prod_mul_distrib]
      exact prod_pos fun i _ ↦ by linarith [(hα i).1]
    have hfac : p (-1) = (∏ i, (-1 - α i)) * (1 + ∑ i, w i / (-1 - α i)) := by
      simp only [p, mul_add, mul_one, mul_sum]; congr 1
      refine sum_congr rfl fun i _ ↦ ?_
      rw [← mul_prod_erase _ _ (mem_univ i)]
      field_simp [show -1 - α i ≠ 0 by linarith [(hα i).1]]
    have hbrack : 0 < 1 + ∑ i, w i / (-1 - α i) := by
      have : -∑ i, w i ≤ ∑ i, w i / (-1 - α i) := by
        rw [← sum_neg_distrib]
        exact sum_le_sum fun i _ ↦ (le_div_iff_of_neg (by linarith [(hα i).1])).mpr
          (by nlinarith [hw_pos i, (hα i).1])
      linarith
    rw [hfac, ← mul_assoc]; exact mul_pos hprod_pos hbrack
  let leftPt : Fin n → ℝ := fun m ↦
    if hm : (m : ℕ) = 0 then -1 else α (σ ⟨(m : ℕ) - 1, by omega⟩)
  have hinterval : ∀ m : Fin n, ∃ r ∈ Set.Ioo (leftPt m) (α (σ m)), p r = 0 := fun m ↦ by
    have hlt : leftPt m < α (σ m) := by
      simp only [leftPt]; split_ifs with hm
      · linarith [(hα (σ m)).1]
      · exact hσ (show (⟨(m : ℕ) - 1, by omega⟩ : Fin n) < m by
          change (m : ℕ) - 1 < (m : ℕ); omega)
    have hL : 0 < (-1 : ℝ) ^ (n - (m : ℕ)) * p (leftPt m) := by
      simp only [leftPt]; split_ifs with hm
      · simpa [hm] using hsign_neg_one
      · simpa [show n - 1 - ((m : ℕ) - 1) = n - (m : ℕ) by omega] using
          hsign_alpha ⟨(m : ℕ) - 1, by omega⟩
    have hprod_neg : p (leftPt m) * p (α (σ m)) < 0 := by
      have hmul := mul_pos hL (hsign_alpha m)
      have hpow : (-1 : ℝ) ^ (n - (m : ℕ)) * (-1 : ℝ) ^ (n - 1 - (m : ℕ)) = -1 := by
        rw [← pow_add, show (n - (m : ℕ)) + (n - 1 - (m : ℕ)) = 2 * (n - 1 - (m : ℕ)) + 1 by omega,
          pow_succ, pow_mul]; norm_num
      have : ((-1 : ℝ) ^ (n - (m : ℕ)) * p (leftPt m)) *
          ((-1 : ℝ) ^ (n - 1 - (m : ℕ)) * p (α (σ m))) = -(p (leftPt m) * p (α (σ m))) := by
        linear_combination (p (leftPt m) * p (α (σ m))) * hpow
      linarith
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul hprod_neg.ne) with hneg | hpos
    · exact intermediate_value_Ioo hlt.le hp_cont.continuousOn ⟨hneg, by nlinarith⟩
    · exact intermediate_value_Ioo' hlt.le hp_cont.continuousOn ⟨by nlinarith, hpos⟩
  choose lam hlam_mem hlam_zero using hinterval
  refine ⟨lam, StrictMono.injective fun m₁ m₂ hlt ↦ ?_, hlam_zero⟩
  have hle : α (σ m₁) ≤ leftPt m₂ := by
    simp only [leftPt, show (m₂ : ℕ) ≠ 0 by omega, ↓reduceDIte]
    exact hσ.monotone (show m₁ ≤ ⟨(m₂ : ℕ) - 1, by omega⟩ by change (m₁ : ℕ) ≤ (m₂ : ℕ) - 1; omega)
  linarith [(hlam_mem m₁).2, (hlam_mem m₂).1]

/-- Existence of $n$ pairwise distinct real eigenvalues for $F^{(1)}(\bm{\alpha}, \bm{\beta})$. -/
theorem exists_isCharRootSeq_charMatrix1 {n : ℕ} {α β : Fin n → ℝ}
    (hparam : IsValidRahmanParams α β) (hinj : Function.Injective α) :
    ∃ lam : Fin n → ℝ, IsCharRootSeq (charMatrix1 α β) lam := by
  rw [isValidRahmanParams_iff] at hparam
  obtain ⟨lam, hi, hz⟩ := exists_interlacing_roots α (fun i ↦ α i * β i) hparam.1 hinj
    (fun i ↦ mul_pos (hparam.1 i).1 (hparam.2.1 i).1)
    (lt_of_le_of_lt (sum_le_sum fun i _ ↦ by nlinarith [(hparam.1 i).2, (hparam.2.1 i).1])
      hparam.2.2)
  exact ⟨lam, (isCharRootSeq_iff _ _).mpr ⟨hi, fun j ↦ by rw [det_sub_charMatrix1]; exact hz j⟩⟩

/-- Existence of $n$ pairwise distinct real eigenvalues for $F^{(2)}(\bm{\alpha}, \bm{\beta})$. -/
theorem exists_isCharRootSeq_charMatrix2 {n : ℕ} {α β : Fin n → ℝ}
    (hparam : IsValidRahmanParams α β) (hinj : Function.Injective α) :
    ∃ lam : Fin n → ℝ, IsCharRootSeq (charMatrix2 α β) lam := by
  rw [isValidRahmanParams_iff] at hparam
  obtain ⟨lam, hi, hz⟩ :=
    exists_interlacing_roots α β hparam.1 hinj (fun i ↦ (hparam.2.1 i).1) hparam.2.2
  exact ⟨lam, (isCharRootSeq_iff _ _).mpr ⟨hi, fun j ↦ by rw [det_sub_charMatrix2]; exact hz j⟩⟩

end Papers.arxiv_2310_17853
