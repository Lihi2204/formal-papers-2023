module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Danchev, Esther García, Miguel Gómez
   Lozano, "Decomposition of matrices into a sum of invertible matrices and matrices of fixed
   index", arXiv:2302.12751, https://arxiv.org/abs/2302.12751v1, DOI:
   https://doi.org/10.13001/ela.2023.7851. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.CompanionMatrix
public import PaperLib.LinearAlgebra.JordanNormalForm.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Nilpotent.Defs

import PaperLib.LinearAlgebra.JordanNormalForm.Decomposition
import PaperLib.LinearAlgebra.Matrix.RationalCanonicalForm
import PaperLib.LinearAlgebra.Matrix.SylvesterRank
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Nilpotent Perturbation Blocks and Rank Bounds

Necessary rank bounds for decomposing square matrices over a field into an invertible matrix plus a
nilpotent matrix of bounded index, companion-block embeddings into $M_n(F)$, and the nilpotent
building-block matrices $N_{r,s,k}$ with disjoint-support orthogonality and change-of-basis
similarity from `arXiv:2302.12751v1` (`main.tex`, lines 93–199).

## Main declarations

- `Papers.arxiv_2302_12751.finrank_ker_pow_le_mul`,
  `Papers.arxiv_2302_12751.mul_rank_le_of_pow_eq_zero`,
  `Papers.arxiv_2302_12751.rank_le_of_pow_eq_zero_div_mod`,
  `Papers.arxiv_2302_12751.cast_rank_le_sub_div_of_pow_eq_zero`,
  `Papers.arxiv_2302_12751.rank_ge_div_of_eq_isUnit_add_pow_eq_zero`:
  nullity growth of powers, Euclidean-division rank bounds on $N$ with $N^k = 0$, and
  $\mathrm{rank}(A) \ge n / k$.
- `Papers.arxiv_2302_12751.matUnit`,
  `Papers.arxiv_2302_12751.not_exists_isUnit_add_pow_eq_zero_matUnit_one_two`:
  1-indexed matrix units $e_{i,j}$ and the rank-one obstruction for $e_{1,2}$ ($k \ge 2$,
  $n \ge k + 2$).
- `Papers.arxiv_2302_12751.topLeftBlock`,
  `Papers.arxiv_2302_12751.companionWithZeroBlocks`,
  `Papers.arxiv_2302_12751.nilpotentSubdiagBlock`:
  embeddings of companion blocks of types (i)–(iii) into $M_n(F)$, ranks, and nilpotency index.
- `Papers.arxiv_2302_12751.nilpotentBlockMatrix`,
  `Papers.arxiv_2302_12751.nilpotentBlockSupport`,
  `Papers.arxiv_2302_12751.mul_eq_zero_of_disjoint_support`,
  `Papers.arxiv_2302_12751.sum_pow_eq_sum_pow_of_pairwise_mul_eq_zero`:
  perturbation blocks $N_{r,s,k}$, 1-indexed support, and pairwise orthogonal power additivity.
- `Papers.arxiv_2302_12751.isSimilar_nilpotentBlockMatrix`,
  `Papers.arxiv_2302_12751.rank_and_nilpotencyClass_nilpotentBlockMatrix`,
  `Papers.arxiv_2302_12751.nilpotentBlockMatrix_two_one_one_two_eq_zero`,
  `Papers.arxiv_2302_12751.not_isNilpotent_nilpotentBlockMatrix_three_two_one_three`:
  similarity of $N_{r,s,k}$ to $N$ when $r < s$, plus boundary counterexamples when
  $r \in \{s, \dots, s + k - 2\}$.

## Source correspondence

- Remark 1.1 (`\label{necessarycondition}`, `main.tex` lines 93–101): `finrank_ker_pow_le_mul`,
  `mul_rank_le_of_pow_eq_zero`, `rank_le_mul_pred_of_pow_eq_zero_of_dvd`,
  `rank_le_mul_pred_add_pred_of_pow_eq_zero`, `rank_le_of_pow_eq_zero_div_mod`,
  `cast_rank_le_sub_div_of_pow_eq_zero`, `div_le_cast_rank_iff`,
  `rank_ge_div_of_eq_isUnit_add_pow_eq_zero`, `not_exists_isUnit_add_pow_eq_zero_matUnit_one_two`.
- Section 2 companion blocks (`main.tex` lines 119–149): `topLeftBlock`,
  `rank_topLeftBlock`, `companionWithZeroBlocks`,
  `rank_companionWithZeroBlocks`, `nilpotentSubdiagBlock`,
  `nilpotentSubdiagBlock_eq_topLeftBlock_companion`, `nilpotencyClass_nilpotentSubdiagBlock`,
  `rank_nilpotentSubdiagBlock`.
- Definition 2.1 (`main.tex` lines 153–157): `nilpotentBlockMatrix`, `nilpotentBlockSupport`,
  `nilpotentBlockMatrix_apply_eq_zero_of_notMem`, `mul_eq_zero_of_disjoint_support`,
  `sum_pow_eq_sum_pow_of_pairwise_mul_eq_zero`.
- Lemma 2.2 (`\label{Nrsk}`, `main.tex` lines 161–199): `isSimilar_nilpotentBlockMatrix_of_notMem`,
  `isSimilar_nilpotentBlockMatrix`, `rank_nilpotentBlockMatrix`, `nilpotentBlockMatrix_pow_eq_zero`,
  `nilpotentBlockMatrix_pow_pred_ne_zero`, `nilpotencyClass_nilpotentBlockMatrix`,
  `rank_and_nilpotencyClass_nilpotentBlockMatrix`.

## Formalization Notes

In `arXiv:2302.12751v1`, Definition 2.1 (`main.tex` line 153) defines $N_{r,s,k}$ for
$1 \le r < s \le n$ and $s + k - 2 \le n$, whereas Lemma 2.2 (`\label{Nrsk}`, `main.tex` line 161)
writes $1 \le r, s \le n$ without repeating $r < s$. When $r$ meets $\{s, \dots, s + k - 2\}$,
$N_{1,1,2} = 0$ in $M_2(F)$ (`nilpotentBlockMatrix_two_one_one_two_eq_zero`) and $N_{2,1,3}$ in
$M_3(F)$ is not nilpotent (`not_isNilpotent_nilpotentBlockMatrix_three_two_one_three`). Retaining
$r < s$ (or $r \notin \{s, \dots, s + k - 2\}$) restores Lemma 2.2.
-/

public section

namespace Papers.arxiv_2302_12751

open PaperLib Matrix Polynomial

/-! ### 1. Necessary rank bounds and 1-indexed matrix units -/

section RankBounds

variable {F : Type*} [Field F]

/-- The kernel dimension of the $k$-th power of an $n \times n$ matrix over a field is at most $k$
times the kernel dimension of the matrix. -/
theorem finrank_ker_pow_le_mul {n : ℕ} (M : Matrix (Fin n) (Fin n) F) (k : ℕ) :
    Module.finrank F (LinearMap.ker (M ^ k).mulVecLin) ≤
      k * Module.finrank F (LinearMap.ker M.mulVecLin) := by
  induction k with
  | zero =>
    rw [pow_zero, Matrix.mulVecLin_one, LinearMap.ker_id, finrank_bot, zero_mul]
  | succ k ih =>
    rw [pow_succ', Matrix.mulVecLin_mul, Nat.succ_mul, add_comm]
    exact (LinearMap.finrank_ker_comp_le_finrank_ker_add_finrank_ker
      M.mulVecLin (M ^ k).mulVecLin).trans (Nat.add_le_add_left ih _)

/-- If $N \in M_n(F)$ satisfies $N^k = 0$, then $k \cdot \mathrm{rank}(N) \le n (k - 1)$. -/
theorem mul_rank_le_of_pow_eq_zero {n k : ℕ} {N : Matrix (Fin n) (Fin n) F} (hN : N ^ k = 0) :
    k * N.rank ≤ n * (k - 1) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · have hle := finrank_ker_pow_le_mul N k
    rw [hN, Matrix.mulVecLin_zero, LinearMap.ker_zero, finrank_top, Module.finrank_fin_fun] at hle
    have hrn := N.mulVecLin.finrank_range_add_finrank_ker
    rw [← Matrix.rank, Module.finrank_fin_fun] at hrn
    have hmul : k * N.rank + k * Module.finrank F (LinearMap.ker N.mulVecLin) = n * k := by
      rw [← mul_add, hrn, mul_comm]
    have hpred : n * k = n * (k - 1) + n := by
      conv_lhs => rw [← Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk0)]
      rw [mul_add, mul_one]
    omega

/-- When $n = c k$ with $1 \le k$ and $N^k = 0$, one has $\mathrm{rank}(N) \le c (k - 1)$. -/
theorem rank_le_mul_pred_of_pow_eq_zero_of_dvd {n k c : ℕ} (hk : 1 ≤ k) (hn : n = c * k)
    {N : Matrix (Fin n) (Fin n) F} (hN : N ^ k = 0) :
    N.rank ≤ c * (k - 1) := by
  subst hn
  have hmul := mul_rank_le_of_pow_eq_zero hN
  rw [show c * k * (k - 1) = k * (c * (k - 1)) by ring] at hmul
  exact Nat.le_of_mul_le_mul_left hmul hk

/-- When $n = c k + d$ with $1 \le k$, $0 < d$, and $N^k = 0$, one has
$\mathrm{rank}(N) \le c (k - 1) + d - 1$. -/
theorem rank_le_mul_pred_add_pred_of_pow_eq_zero {n k c d : ℕ} (hk : 1 ≤ k)
    (hn : n = c * k + d) (hd : 0 < d) {N : Matrix (Fin n) (Fin n) F} (hN : N ^ k = 0) :
    N.rank ≤ c * (k - 1) + d - 1 := by
  subst hn
  have hmul := mul_rank_le_of_pow_eq_zero hN
  have hlt : N.rank < c * (k - 1) + d := by
    by_contra! hge
    have h1 := (Nat.mul_le_mul_left k hge).trans hmul
    have h2 : d * (k - 1) + d = k * d := by
      calc d * (k - 1) + d = d * ((k - 1) + 1) := by ring
        _ = k * d := by rw [Nat.sub_add_cancel hk, mul_comm]
    have h3 : k * (c * (k - 1) + d) = c * k * (k - 1) + k * d := by ring
    have h4 : (c * k + d) * (k - 1) = c * k * (k - 1) + d * (k - 1) := by ring
    omega
  omega

/-- Piecewise Euclidean-division bound on $\mathrm{rank}(N)$ when $N^k = 0$ and $n = c k + d$
($d < k$), together with its rational comparison to $n - n / k$. -/
theorem rank_le_of_pow_eq_zero_div_mod {n k c d : ℕ} (hk : 1 ≤ k) (hn : n = c * k + d)
    (hdk : d < k) {N : Matrix (Fin n) (Fin n) F} (hN : N ^ k = 0) :
    N.rank ≤ (if d = 0 then c * (k - 1) else c * (k - 1) + d - 1) ∧
      ((if d = 0 then c * (k - 1) else c * (k - 1) + d - 1 : ℕ) : ℚ) ≤
        (n : ℚ) - (n : ℚ) / (k : ℚ) := by
  have hk_pos : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk
  have hk_ne : (k : ℚ) ≠ 0 := hk_pos.ne'
  rcases eq_or_lt_of_le (Nat.zero_le d) with rfl | hd
  · refine ⟨by simpa using rank_le_mul_pred_of_pow_eq_zero_of_dvd hk (by omega) hN, ?_⟩
    simp only [↓reduceIte, hn, add_zero, Nat.cast_mul, Nat.cast_sub hk, Nat.cast_one]
    have hdiv := mul_div_cancel_right₀ (c : ℚ) hk_ne
    linarith
  · refine ⟨by simpa [hd.ne'] using rank_le_mul_pred_add_pred_of_pow_eq_zero hk hn hd hN, ?_⟩
    have h1 : 1 ≤ c * (k - 1) + d := by omega
    simp only [hd.ne', ↓reduceIte, hn, Nat.cast_sub h1, Nat.cast_add, Nat.cast_mul,
      Nat.cast_sub hk, Nat.cast_one]
    have hdiv : ((c : ℚ) * (k : ℚ) + (d : ℚ)) / (k : ℚ) = (c : ℚ) + (d : ℚ) / (k : ℚ) := by
      rw [add_div, mul_div_cancel_right₀ (c : ℚ) hk_ne]
    have hdle : (d : ℚ) / (k : ℚ) ≤ 1 := (div_le_one hk_pos).mpr (Nat.cast_le.mpr hdk.le)
    linarith

/-- Unified rational rank bound $\mathrm{rank}(N) \le n - n / k$ for $N^k = 0$ ($1 \le k$). -/
theorem cast_rank_le_sub_div_of_pow_eq_zero {n k : ℕ} (hk : 1 ≤ k)
    {N : Matrix (Fin n) (Fin n) F} (hN : N ^ k = 0) :
    (N.rank : ℚ) ≤ (n : ℚ) - (n : ℚ) / (k : ℚ) := by
  have hdiv : n = (n / k) * k + n % k := by rw [mul_comm]; exact (Nat.div_add_mod n k).symm
  obtain ⟨h1, h2⟩ := rank_le_of_pow_eq_zero_div_mod hk hdiv (Nat.mod_lt n hk) hN
  exact (Nat.cast_le.mpr h1).trans h2

theorem div_le_cast_rank_iff {n k : ℕ} (hk : 1 ≤ k) (A : Matrix (Fin n) (Fin n) F) :
    ((n : ℚ) / (k : ℚ) ≤ (A.rank : ℚ)) ↔ n ≤ k * A.rank := by
  rw [div_le_iff₀' (Nat.cast_pos.mpr hk), ← Nat.cast_mul, Nat.cast_le]

/-- Necessary rank condition $n / k \le \mathrm{rank}(A)$ (and $n \le k \cdot \mathrm{rank}(A)$)
whenever $A = U + N$ with $U$ invertible and $N^k = 0$ ($1 \le k$). -/
theorem rank_ge_div_of_eq_isUnit_add_pow_eq_zero {n k : ℕ} (hk : 1 ≤ k)
    {A U N : Matrix (Fin n) (Fin n) F} (hU : IsUnit U) (hN : N ^ k = 0) (hA : A = U + N) :
    (n : ℚ) / (k : ℚ) ≤ (A.rank : ℚ) ∧ n ≤ k * A.rank := by
  have hUeq : U = A + (-N) := by rw [hA]; abel
  have hle : n ≤ A.rank + N.rank := by
    calc
      n = U.rank := ((Matrix.rank_of_isUnit U hU).trans (Fintype.card_fin n)).symm
      _ = (A + (-N)).rank := by rw [hUeq]
      _ ≤ A.rank + (-N).rank := Matrix.rank_add_le A (-N)
      _ = A.rank + N.rank := by rw [Matrix.rank_neg]
  have hle_rat : (n : ℚ) ≤ (A.rank : ℚ) + (N.rank : ℚ) := by exact_mod_cast hle
  have hN_rat := cast_rank_le_sub_div_of_pow_eq_zero hk hN
  have hdiv : (n : ℚ) / (k : ℚ) ≤ (A.rank : ℚ) := by linarith
  exact ⟨hdiv, (div_le_cast_rank_iff hk A).mp hdiv⟩

end RankBounds

section MatUnit

/-- The 1-indexed $n \times n$ matrix unit $e_{i,j}$ over `F`. -/
def matUnit (F : Type*) [Zero F] [One F] (n i j : ℕ) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun a b ↦ if a.1 + 1 = i ∧ b.1 + 1 = j then 1 else 0

theorem matUnit_def (F : Type*) [Zero F] [One F] (n i j : ℕ) :
    matUnit F n i j = Matrix.of fun a b ↦ if a.1 + 1 = i ∧ b.1 + 1 = j then 1 else 0 := by
  rfl

@[simp, grind =]
theorem matUnit_apply (F : Type*) [Zero F] [One F] (n i j : ℕ) (a b : Fin n) :
    matUnit F n i j a b = if a.1 + 1 = i ∧ b.1 + 1 = j then 1 else 0 := by
  rfl

/-- For $1 \le i, j \le n$, `matUnit F n i j` equals `Matrix.single ⟨i - 1, _⟩ ⟨j - 1, _⟩ 1`. -/
theorem matUnit_eq_single (F : Type*) [Zero F] [One F] {n i j : ℕ}
    (hi1 : 1 ≤ i) (hin : i ≤ n) (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    matUnit F n i j = Matrix.single ⟨i - 1, by omega⟩ ⟨j - 1, by omega⟩ (1 : F) := by
  ext a b
  simp only [matUnit_apply, Matrix.single_apply, Fin.ext_iff]
  split_ifs with h1 h2
  · rfl
  · exact False.elim (h2 ⟨by omega, by omega⟩)
  · exact False.elim (h1 ⟨by omega, by omega⟩)
  · rfl

/-- Action of `matUnit F n i j` ($1 \le i, j \le n$) on `v : Fin n → F`. -/
theorem matUnit_mulVec {F : Type*} [NonAssocSemiring F] {n i j : ℕ}
    (hi1 : 1 ≤ i) (hin : i ≤ n) (hj1 : 1 ≤ j) (hjn : j ≤ n) (v : Fin n → F) :
    matUnit F n i j *ᵥ v = v ⟨j - 1, by omega⟩ • Pi.single ⟨i - 1, by omega⟩ (1 : F) := by
  rw [matUnit_eq_single F hi1 hin hj1 hjn, Matrix.single_mulVec_eq, one_mul]

/-- Product of two 1-indexed matrix units when the inner index satisfies $1 \le j \le n$. -/
theorem matUnit_mul_matUnit (F : Type*) [NonAssocSemiring F] {n : ℕ} (i : ℕ) {j : ℕ}
    (hj1 : 1 ≤ j) (hjn : j ≤ n) (l m : ℕ) :
    matUnit F n i j * matUnit F n l m = if j = l then matUnit F n i m else 0 := by
  ext a b
  rw [Matrix.mul_apply]
  by_cases hjl : j = l
  · subst hjl
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, matUnit_apply]
    let c₀ : Fin n := ⟨j - 1, by omega⟩
    rw [Finset.sum_eq_single c₀]
    · simp only [matUnit_apply, c₀, Nat.sub_add_cancel hj1, and_true, true_and]
      by_cases ha : a.1 + 1 = i <;> by_cases hb : b.1 + 1 = m <;> simp [ha, hb]
    · intro c _ hc
      have hcj : c.1 + 1 ≠ j := fun h ↦ hc (Fin.ext (by dsimp [c₀]; omega))
      simp [hcj]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ c₀))
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjl, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    simp only [matUnit_apply]
    split_ifs with h1 h2
    · omega
    · exact mul_zero _
    · exact zero_mul _
    · exact zero_mul _

/-- Every in-range 1-indexed matrix unit over a field has rank $1$. -/
theorem rank_matUnit (F : Type*) [Field F] {n i j : ℕ}
    (hi1 : 1 ≤ i) (hin : i ≤ n) (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    (matUnit F n i j).rank = 1 := by
  let r₀ : Fin n := ⟨i - 1, by omega⟩
  let c₀ : Fin n := ⟨j - 1, by omega⟩
  let v₀ : Fin n → F := Pi.single r₀ (1 : F)
  have hrange : LinearMap.range (matUnit F n i j).mulVecLin = Submodule.span F {v₀} := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      rw [Matrix.mulVecLin_apply, matUnit_mulVec hi1 hin hj1 hjn]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨Pi.single c₀ 1, ?_⟩
      rw [Matrix.mulVecLin_apply, matUnit_mulVec hi1 hin hj1 hjn]
      change (Pi.single c₀ (1 : F) : Fin n → F) c₀ • v₀ = v₀
      rw [Pi.single_eq_same, one_smul]
  have hne : v₀ ≠ 0 := fun h ↦
    (one_ne_zero (α := F)) (by simpa [v₀] using congrFun h r₀)
  rw [Matrix.rank, hrange, finrank_span_singleton hne]

/-- For $k \ge 2$ and $n \ge k + 2$, $e_{1,2} \in M_n(F)$ has rank $1$ and cannot be written as
$U + N$ with $U$ invertible and $N^k = 0$. -/
theorem not_exists_isUnit_add_pow_eq_zero_matUnit_one_two {F : Type*} [Field F] {n k : ℕ}
    (hk : 2 ≤ k) (hn : k + 2 ≤ n) :
    (matUnit F n 1 2).rank = 1 ∧
      ¬ ∃ U N : Matrix (Fin n) (Fin n) F, IsUnit U ∧ N ^ k = 0 ∧ matUnit F n 1 2 = U + N := by
  have hrk : (matUnit F n 1 2).rank = 1 := rank_matUnit F le_rfl (by omega) (by omega) (by omega)
  refine ⟨hrk, fun ⟨U, N, hU, hN, hA⟩ ↦ ?_⟩
  have hle := (rank_ge_div_of_eq_isUnit_add_pow_eq_zero (Nat.one_le_of_lt hk) hU hN hA).2
  rw [hrk, mul_one] at hle
  omega

end MatUnit

/-! ### 2. Companion block embeddings into $M_n(F)$ -/

section CompanionBlocks

/-- Embeds a $t \times t$ matrix `M` into the top-left corner of $M_n(F)$, padding with `0`. -/
def topLeftBlock {F : Type*} [Zero F] (n : ℕ) {t : ℕ}
    (M : Matrix (Fin t) (Fin t) F) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j ↦
    if hi : i.1 < t then if hj : j.1 < t then M ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0 else 0

theorem topLeftBlock_def {F : Type*} [Zero F] (n : ℕ) {t : ℕ} (M : Matrix (Fin t) (Fin t) F) :
    topLeftBlock n M = Matrix.of fun i j ↦
      if hi : i.1 < t then if hj : j.1 < t then M ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0 else 0 := by
  rfl

@[simp, grind =]
theorem topLeftBlock_apply_lt {F : Type*} [Zero F] (n : ℕ) {t : ℕ}
    (M : Matrix (Fin t) (Fin t) F) {i j : Fin n} (hi : i.1 < t) (hj : j.1 < t) :
    topLeftBlock n M i j = M ⟨i.1, hi⟩ ⟨j.1, hj⟩ := by
  simp [topLeftBlock_def, hi, hj]

@[simp]
theorem topLeftBlock_apply_ge_left {F : Type*} [Zero F] (n : ℕ) {t : ℕ}
    (M : Matrix (Fin t) (Fin t) F) {i : Fin n} (hi : t ≤ i.1) (j : Fin n) :
    topLeftBlock n M i j = 0 := by
  simp [topLeftBlock_def, Nat.not_lt.mpr hi]

@[simp]
theorem topLeftBlock_apply_ge_right {F : Type*} [Zero F] (n : ℕ) {t : ℕ}
    (M : Matrix (Fin t) (Fin t) F) (i : Fin n) {j : Fin n} (hj : t ≤ j.1) :
    topLeftBlock n M i j = 0 := by
  by_cases hi : i.1 < t <;> simp [topLeftBlock_def, hi, Nat.not_lt.mpr hj]

private def topLeftSizes (n t : ℕ) : Fin (n - t + 1) → ℕ :=
  Fin.cons t (fun _ ↦ 1)

private def topLeftBlockFamily {F : Type*} [Zero F] (n t : ℕ) (M : Matrix (Fin t) (Fin t) F) :
    ∀ i : Fin (n - t + 1), Matrix (Fin (topLeftSizes n t i)) (Fin (topLeftSizes n t i)) F :=
  Fin.cases M (fun _ ↦ 0)

private theorem topLeftBlock_eq_sigmaBlockDiag_zero {F : Type*} [Zero F] {n t : ℕ} (htn : t ≤ n)
    (M : Matrix (Fin t) (Fin t) F) :
    topLeftBlock n M =
      Matrix.sigmaBlockDiag (topLeftSizes n t)
        (by
          simp only [topLeftSizes, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
          omega)
        (topLeftBlockFamily n t M) := by
  let r : Fin (n - t + 1) → ℕ := topLeftSizes n t
  have hsum : ∑ i, r i = n := by
    simp only [r, topLeftSizes, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    omega
  let B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) F := topLeftBlockFamily n t M
  let e : (Σ i : Fin (n - t + 1), Fin (r i)) ≃ Fin n := finSigmaFinEquiv.trans (finCongr hsum)
  have hval_zero (j : Fin (r 0)) : (e ⟨0, j⟩).1 = j.1 := by simp [e, finSigmaFinEquiv_apply]
  have hval_succ (k : Fin (n - t)) (j : Fin (r k.succ)) : t ≤ (e ⟨k.succ, j⟩).1 := by
    simp only [e, Equiv.trans_apply, finCongr_apply_coe, finSigmaFinEquiv_apply]
    let f : Fin k.succ.1 → ℕ := fun i ↦ r (Fin.castLE k.succ.2.le i)
    have hge : f ⟨0, Nat.succ_pos k.1⟩ ≤ ∑ i : Fin k.succ.1, f i :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
    change r (Fin.castLE k.succ.2.le ⟨0, Nat.succ_pos k.1⟩) ≤
      ∑ x : Fin k.succ.1, r (Fin.castLE k.succ.2.le x) at hge
    have hr0 : r (Fin.castLE k.succ.2.le ⟨0, Nat.succ_pos k.1⟩) = t := rfl
    omega
  ext a b
  obtain ⟨⟨k₁, i₁⟩, rfl⟩ := e.surjective a
  obtain ⟨⟨k₂, i₂⟩, rfl⟩ := e.surjective b
  revert i₁ i₂
  refine Fin.cases (motive := fun k₁ ↦ ∀ (i₁ : Fin (r k₁)) (i₂ : Fin (r k₂)),
    topLeftBlock n M (e ⟨k₁, i₁⟩) (e ⟨k₂, i₂⟩) =
      Matrix.sigmaBlockDiag r hsum B (e ⟨k₁, i₁⟩) (e ⟨k₂, i₂⟩)) ?_ (fun l₁ ↦ ?_) k₁
  · intro i₁ i₂
    revert i₂
    refine Fin.cases (motive := fun k₂ ↦ ∀ (i₂ : Fin (r k₂)),
      topLeftBlock n M (e ⟨0, i₁⟩) (e ⟨k₂, i₂⟩) =
        Matrix.sigmaBlockDiag r hsum B (e ⟨0, i₁⟩) (e ⟨k₂, i₂⟩)) ?_ (fun l₂ ↦ ?_) k₂
    · intro i₂
      have ha : (e ⟨0, i₁⟩).1 < t := (hval_zero i₁).trans_lt i₁.2
      have hb : (e ⟨0, i₂⟩).1 < t := (hval_zero i₂).trans_lt i₂.2
      rw [topLeftBlock_apply_lt n M ha hb]
      change M ⟨(e ⟨0, i₁⟩).1, ha⟩ ⟨(e ⟨0, i₂⟩).1, hb⟩ =
        Matrix.sigmaBlockDiag r hsum B (Fin.cast hsum (finSigmaFinEquiv ⟨0, i₁⟩))
          (Fin.cast hsum (finSigmaFinEquiv ⟨0, i₂⟩))
      rw [Matrix.sigmaBlockDiag_apply_same]
      change M ⟨(e ⟨0, i₁⟩).1, ha⟩ ⟨(e ⟨0, i₂⟩).1, hb⟩ = M i₁ i₂
      congr 1 <;> exact Fin.ext (hval_zero _)
    · intro i₂
      rw [topLeftBlock_apply_ge_right n M _ (hval_succ l₂ i₂)]
      exact (Matrix.sigmaBlockDiag_apply_ne r hsum B (Fin.succ_ne_zero l₂).symm i₁ i₂).symm
  · intro i₁ i₂
    rw [topLeftBlock_apply_ge_left n M (hval_succ l₁ i₁)]
    by_cases hk : l₁.succ = k₂
    · subst hk
      change 0 = Matrix.sigmaBlockDiag r hsum B (Fin.cast hsum (finSigmaFinEquiv ⟨l₁.succ, i₁⟩))
        (Fin.cast hsum (finSigmaFinEquiv ⟨l₁.succ, i₂⟩))
      rw [Matrix.sigmaBlockDiag_apply_same]
      rfl
    · exact (Matrix.sigmaBlockDiag_apply_ne r hsum B hk i₁ i₂).symm

/-- Embedding a $t \times t$ matrix over a field into $M_n(F)$ for $t \le n$ preserves rank. -/
theorem rank_topLeftBlock {F : Type*} [Field F] {n t : ℕ} (htn : t ≤ n)
    (M : Matrix (Fin t) (Fin t) F) :
    (topLeftBlock n M).rank = M.rank := by
  rw [topLeftBlock_eq_sigmaBlockDiag_zero htn M, Matrix.rank_sigmaBlockDiag, Fin.sum_univ_succ]
  have hr0 : (topLeftBlockFamily n t M 0).rank = M.rank := rfl
  have hrs (x : Fin (n - t)) : (topLeftBlockFamily n t M x.succ).rank = 0 :=
    Matrix.rank_zero (n := Fin 1) (m := Fin 1) (R := F)
  simp only [hr0, hrs, Finset.sum_const_zero, add_zero]

/-- An $n \times n$ matrix consisting of `Matrix.companion t q` in the top-left corner and $n - t$
zero $1 \times 1$ companion blocks on the remaining diagonal. -/
def companionWithZeroBlocks (F : Type*) [Ring F] (n t : ℕ) (q : Polynomial F) :
    Matrix (Fin n) (Fin n) F :=
  topLeftBlock n (Matrix.companion t q)

theorem companionWithZeroBlocks_def (F : Type*) [Ring F] (n t : ℕ) (q : Polynomial F) :
    companionWithZeroBlocks F n t q = topLeftBlock n (Matrix.companion t q) := by
  rfl

/-- When $1 \le t \le n$ and $q(0) \ne 0$, `companionWithZeroBlocks F n t q` has rank $t$. -/
theorem rank_companionWithZeroBlocks {F : Type*} [Field F] {n t : ℕ} {q : Polynomial F}
    (ht1 : 1 ≤ t) (htn : t ≤ n) (hq : q.coeff 0 ≠ 0) :
    (companionWithZeroBlocks F n t q).rank = t := by
  rw [companionWithZeroBlocks_def, rank_topLeftBlock htn]
  obtain ⟨d, rfl⟩ : ∃ d, t = d + 1 := ⟨t - 1, (Nat.sub_add_cancel ht1).symm⟩
  have hunit : IsUnit (Matrix.companion (d + 1) q) :=
    ⟨Matrix.companionUnit d q hq.isUnit.unit hq.isUnit.unit_spec.symm,
      Matrix.coe_companionUnit d q hq.isUnit.unit hq.isUnit.unit_spec.symm⟩
  exact (Matrix.rank_of_isUnit _ hunit).trans (Fintype.card_fin (d + 1))

/-- The $n \times n$ subdiagonal nilpotent Jordan block $\sum_{i=1}^{t-1} e_{i+1,i}$ of top-left
size $t$, padded with $n - t$ zero blocks of size $1$. -/
def nilpotentSubdiagBlock (F : Type*) [Semiring F] (n t : ℕ) : Matrix (Fin n) (Fin n) F :=
  ∑ i ∈ Finset.Icc 1 (t - 1), matUnit F n (i + 1) i

theorem nilpotentSubdiagBlock_def (F : Type*) [Semiring F] (n t : ℕ) :
    nilpotentSubdiagBlock F n t = ∑ i ∈ Finset.Icc 1 (t - 1), matUnit F n (i + 1) i := by
  rfl

@[simp, grind =]
theorem nilpotentSubdiagBlock_apply (F : Type*) [Semiring F] (n t : ℕ) (a b : Fin n) :
    nilpotentSubdiagBlock F n t a b = if b.1 + 1 < t ∧ a.1 = b.1 + 1 then 1 else 0 := by
  rw [nilpotentSubdiagBlock_def, Matrix.sum_apply]
  by_cases h : b.1 + 1 < t ∧ a.1 = b.1 + 1
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h hn, Finset.sum_eq_single (b.1 + 1)]
    · simp [matUnit_apply, h.2]
    · intro i _ hi
      simp [matUnit_apply, hi.symm]
    · intro hmem
      exact False.elim (hmem (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    rw [matUnit_apply, ite_eq_right_iff]
    exact fun ⟨ha, hb⟩ ↦ False.elim (h ⟨by omega, by omega⟩)

/-- Over any ring, `nilpotentSubdiagBlock F n t` equals
`topLeftBlock n (Matrix.companion t (Polynomial.X ^ t))`. -/
theorem nilpotentSubdiagBlock_eq_topLeftBlock_companion (F : Type*) [Ring F] (n t : ℕ) :
    nilpotentSubdiagBlock F n t = topLeftBlock n (Matrix.companion t (Polynomial.X ^ t)) := by
  ext a b
  by_cases ha : a.1 < t <;> by_cases hb : b.1 < t
  · rw [nilpotentSubdiagBlock_apply, topLeftBlock_apply_lt n _ ha hb, Matrix.companion_apply]
    dsimp only
    by_cases hbt : b.1 + 1 < t
    · simp [hbt]
    · simp [hbt, Polynomial.coeff_X_pow, Nat.ne_of_lt ha]
  · rw [nilpotentSubdiagBlock_apply, topLeftBlock_apply_ge_right n _ a (Nat.not_lt.mp hb)]
    exact ite_eq_right_iff.mpr fun ⟨hbt, _⟩ ↦ False.elim (hb (by omega))
  · rw [nilpotentSubdiagBlock_apply, topLeftBlock_apply_ge_left n _ (Nat.not_lt.mp ha) b]
    exact ite_eq_right_iff.mpr fun ⟨hbt, hab⟩ ↦ False.elim (ha (by omega))
  · rw [nilpotentSubdiagBlock_apply, topLeftBlock_apply_ge_left n _ (Nat.not_lt.mp ha) b]
    exact ite_eq_right_iff.mpr fun ⟨hbt, _⟩ ↦ False.elim (hb (by omega))

private theorem nilpotentSubdiagBlock_pow_succ_apply (F : Type*) [Semiring F] (n t m : ℕ)
    (a b : Fin n) :
    (nilpotentSubdiagBlock F n t ^ (m + 1)) a b =
      if b.1 + m + 1 < t ∧ a.1 = b.1 + m + 1 then 1 else 0 := by
  induction m generalizing a b with
  | zero => rw [zero_add, pow_one, nilpotentSubdiagBlock_apply]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    by_cases h : b.1 + (m + 1) + 1 < t ∧ a.1 = b.1 + (m + 1) + 1
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h hn]
      let c₀ : Fin n := ⟨b.1 + 1, by omega⟩
      rw [Finset.sum_eq_single c₀]
      · rw [ih a c₀, nilpotentSubdiagBlock_apply]
        have hc1 : c₀.1 + m + 1 < t ∧ a.1 = c₀.1 + m + 1 :=
          ⟨by dsimp [c₀]; omega, by dsimp [c₀]; omega⟩
        have hc2 : b.1 + 1 < t ∧ c₀.1 = b.1 + 1 := ⟨by omega, rfl⟩
        rw [ite_eq_left_iff.mpr fun hn ↦ absurd hc1 hn,
          ite_eq_left_iff.mpr fun hn ↦ absurd hc2 hn, mul_one]
      · intro c _ hc
        rw [nilpotentSubdiagBlock_apply,
          ite_eq_right_iff.mpr fun ⟨_, hcb⟩ ↦ False.elim (hc (Fin.ext hcb)), mul_zero]
      · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ c₀))
    · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      rw [ih a c, nilpotentSubdiagBlock_apply]
      split_ifs with h1 h2
      · exact False.elim (h ⟨by omega, by omega⟩)
      · exact mul_zero _
      · exact zero_mul _
      · exact zero_mul _

/-- For $1 \le k$, `nilpotentSubdiagBlock F n k ^ k = 0`. -/
theorem nilpotentSubdiagBlock_pow_eq_zero (F : Type*) [Semiring F] (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    nilpotentSubdiagBlock F n k ^ k = 0 := by
  ext a b
  rw [← Nat.sub_add_cancel hk, nilpotentSubdiagBlock_pow_succ_apply, Matrix.zero_apply]
  exact ite_eq_right_iff.mpr fun ⟨hlt, _⟩ ↦ by omega

/-- For $2 \le k \le n$ over a nontrivial semiring, `nilpotentSubdiagBlock F n k ^ (k - 1) ≠ 0`. -/
theorem nilpotentSubdiagBlock_pow_pred_ne_zero (F : Type*) [Semiring F] [Nontrivial F]
    {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    nilpotentSubdiagBlock F n k ^ (k - 1) ≠ 0 := by
  intro hzero
  have hk_eq : k - 1 = (k - 2) + 1 := by omega
  have hab : (nilpotentSubdiagBlock F n k ^ ((k - 2) + 1)) ⟨k - 1, by omega⟩ ⟨0, by omega⟩ = 0 := by
    rw [← hk_eq, hzero, Matrix.zero_apply]
  rw [nilpotentSubdiagBlock_pow_succ_apply] at hab
  have hcond : (0 : ℕ) + (k - 2) + 1 < k ∧ k - 1 = 0 + (k - 2) + 1 := ⟨by omega, by omega⟩
  rw [ite_eq_left_iff.mpr fun hn ↦ absurd hcond hn] at hab
  exact one_ne_zero hab

/-- For $2 \le k \le n$ over a nontrivial semiring, `nilpotentSubdiagBlock F n k` has nilpotency
index $k$. -/
theorem nilpotencyClass_nilpotentSubdiagBlock (F : Type*) [Semiring F] [Nontrivial F]
    {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    nilpotencyClass (nilpotentSubdiagBlock F n k) = k := by
  have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel (Nat.one_le_of_lt hk)).symm
  conv_rhs => rw [hk_eq]
  rw [nilpotencyClass_eq_succ_iff, ← hk_eq]
  exact ⟨nilpotentSubdiagBlock_pow_eq_zero F n (Nat.one_le_of_lt hk),
    nilpotentSubdiagBlock_pow_pred_ne_zero F hk hkn⟩

/-- Over a field, `nilpotentSubdiagBlock F n t` has rank $t - 1$ whenever $t \le n$. -/
theorem rank_nilpotentSubdiagBlock (F : Type*) [Field F] {n t : ℕ} (htn : t ≤ n) :
    (nilpotentSubdiagBlock F n t).rank = t - 1 := by
  let S : Matrix (Fin n) (Fin n) F := nilpotentSubdiagBlock F n t
  have hmulVec (v : Fin n → F) (a : Fin n) :
      (S *ᵥ v) a = if h : 1 ≤ a.1 ∧ a.1 < t then v ⟨a.1 - 1, by omega⟩ else 0 := by
    rw [Matrix.mulVec, dotProduct]
    by_cases ha : 1 ≤ a.1 ∧ a.1 < t
    · rw [dite_eq_left ha, Finset.sum_eq_single ⟨a.1 - 1, by omega⟩]
      · dsimp only [S]
        rw [nilpotentSubdiagBlock_apply]
        have hb : a.1 - 1 + 1 < t ∧ a.1 = a.1 - 1 + 1 := ⟨by omega, by omega⟩
        rw [ite_eq_left_iff.mpr fun hn ↦ absurd hb hn, one_mul]
      · intro b _ hb
        dsimp only [S]
        rw [nilpotentSubdiagBlock_apply,
          ite_eq_right_iff.mpr fun ⟨_, hab⟩ ↦ False.elim (hb (Fin.ext (by dsimp; omega))),
          zero_mul]
      · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
    · rw [dite_eq_right ha]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      dsimp only [S]
      rw [nilpotentSubdiagBlock_apply,
        ite_eq_right_iff.mpr fun ⟨hbt, hab⟩ ↦ False.elim (ha ⟨by omega, by omega⟩), zero_mul]
  let Φ : LinearMap.ker S.mulVecLin ≃ₗ[F] (Fin (n - (t - 1)) → F) :=
    { toFun := fun v k ↦ v.1 ⟨k.1 + (t - 1), by omega⟩
      invFun := fun w ↦ ⟨fun j ↦ if hj : t - 1 ≤ j.1 then w ⟨j.1 - (t - 1), by omega⟩ else 0, by
        rw [LinearMap.mem_ker]
        ext a
        rw [Matrix.mulVecLin_apply, hmulVec, Pi.zero_apply]
        by_cases ha : 1 ≤ a.1 ∧ a.1 < t
        · rw [dite_eq_left ha]
          have hnot : ¬ t - 1 ≤ a.1 - 1 := by omega
          exact dite_eq_right hnot
        · exact dite_eq_right ha⟩
      left_inv := fun v ↦ Subtype.ext <| funext fun j ↦ by
        dsimp only
        by_cases hj : t - 1 ≤ j.1
        · rw [dite_eq_left hj]
          exact congrArg v.1 (Fin.ext (Nat.sub_add_cancel hj))
        · rw [dite_eq_right hj]
          have hjlt : j.1 < t - 1 := Nat.not_le.mp hj
          have hjt : j.1 + 1 < t := by omega
          have hv := congrFun (LinearMap.mem_ker.mp v.2) ⟨j.1 + 1, by omega⟩
          rw [Matrix.mulVecLin_apply, hmulVec, Pi.zero_apply,
            dite_eq_left ⟨Nat.succ_pos j.1, hjt⟩] at hv
          exact hv.symm
      right_inv := fun w ↦ funext fun k ↦ by
        dsimp only
        rw [dite_eq_left (Nat.le_add_left _ _)]
        exact congrArg w (Fin.ext (Nat.add_sub_cancel _ _))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hker : Module.finrank F (LinearMap.ker S.mulVecLin) = n - (t - 1) :=
    Φ.finrank_eq.trans (Module.finrank_fin_fun F)
  have hrn := S.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, hker, Module.finrank_fin_fun] at hrn
  change S.rank = t - 1
  omega

end CompanionBlocks

/-! ### 3. Nilpotent perturbation blocks $N_{r,s,k}$ and disjoint-support orthogonality -/

section NilpotentBlockDef

/-- The $n \times n$ nilpotent perturbation block
$N_{r,s,k} = e_{r,r} + e_{s,r} - e_{r,s+k-2} - \sum_{i=0}^{k-2} e_{s,s+i} +
\sum_{i=0}^{k-3} e_{s+i+1,s+i}$. -/
def nilpotentBlockMatrix (F : Type*) [Ring F] (n r s k : ℕ) : Matrix (Fin n) (Fin n) F :=
  matUnit F n r r + matUnit F n s r - matUnit F n r (s + k - 2)
    - ∑ i ∈ Finset.range (k - 1), matUnit F n s (s + i)
    + ∑ i ∈ Finset.range (k - 2), matUnit F n (s + i + 1) (s + i)

theorem nilpotentBlockMatrix_def (F : Type*) [Ring F] (n r s k : ℕ) :
    nilpotentBlockMatrix F n r s k =
      matUnit F n r r + matUnit F n s r - matUnit F n r (s + k - 2)
        - ∑ i ∈ Finset.range (k - 1), matUnit F n s (s + i)
        + ∑ i ∈ Finset.range (k - 2), matUnit F n (s + i + 1) (s + i) := by
  rfl

/-- The 1-indexed coordinate support $\{r\} \cup \{m \in \mathbb{N} \mid s \le m \le s + k - 2\}$
of `nilpotentBlockMatrix F n r s k`. -/
def nilpotentBlockSupport (r s k : ℕ) : Set ℕ :=
  {r} ∪ {m : ℕ | s ≤ m ∧ m ≤ s + k - 2}

theorem nilpotentBlockSupport_def (r s k : ℕ) :
    nilpotentBlockSupport r s k = {r} ∪ {m : ℕ | s ≤ m ∧ m ≤ s + k - 2} := by
  rfl

@[simp, grind =]
theorem mem_nilpotentBlockSupport {r s k m : ℕ} :
    m ∈ nilpotentBlockSupport r s k ↔ m = r ∨ (s ≤ m ∧ m ≤ s + k - 2) :=
  Iff.rfl

/-- For $k \ge 2$, every entry of `nilpotentBlockMatrix F n r s k` outside
`nilpotentBlockSupport r s k` vanishes. -/
theorem nilpotentBlockMatrix_apply_eq_zero_of_notMem {F : Type*} [Ring F] {n r s k : ℕ}
    (hk : 2 ≤ k) {a b : Fin n}
    (hab : a.1 + 1 ∉ nilpotentBlockSupport r s k ∨ b.1 + 1 ∉ nilpotentBlockSupport r s k) :
    nilpotentBlockMatrix F n r s k a b = 0 := by
  have hunit {i j : ℕ} (hi : i ∈ nilpotentBlockSupport r s k)
      (hj : j ∈ nilpotentBlockSupport r s k) : matUnit F n i j a b = 0 := by
    rw [matUnit_apply, ite_eq_right_iff]
    exact fun ⟨rfl, rfl⟩ ↦ False.elim (hab.elim (fun ha ↦ ha hi) (fun hb ↦ hb hj))
  have hr : r ∈ nilpotentBlockSupport r s k := Or.inl rfl
  have hs : s ∈ nilpotentBlockSupport r s k := Or.inr ⟨le_rfl, by omega⟩
  rw [nilpotentBlockMatrix_def]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply]
  rw [hunit hr hr, hunit hs hr, hunit hr (Or.inr ⟨by omega, le_rfl⟩),
    Finset.sum_eq_zero, Finset.sum_eq_zero]
  · simp
  · intro i hi
    rw [Finset.mem_range] at hi
    exact hunit (Or.inr ⟨by omega, by omega⟩) (Or.inr ⟨by omega, by omega⟩)
  · intro i hi
    rw [Finset.mem_range] at hi
    exact hunit hs (Or.inr ⟨by omega, by omega⟩)

/-- Two square matrices supported on disjoint index subsets multiply to `0`. -/
theorem mul_eq_zero_of_disjoint_support {ι R : Type*} [Fintype ι] [NonUnitalNonAssocSemiring R]
    {S₁ S₂ : Set ι} (hdisj : Disjoint S₁ S₂) {M₁ M₂ : Matrix ι ι R}
    (h₁ : ∀ a b, (a ∉ S₁ ∨ b ∉ S₁) → M₁ a b = 0)
    (h₂ : ∀ a b, (a ∉ S₂ ∨ b ∉ S₂) → M₂ a b = 0) :
    M₁ * M₂ = 0 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  by_cases hc : c ∈ S₁
  · rw [h₂ c b (Or.inl (Disjoint.notMem_of_mem_left hdisj hc)), mul_zero]
  · rw [h₁ a c (Or.inr hc), zero_mul]

/-- Two nilpotent block matrices $N_{r_1,s_1,k_1}$ and $N_{r_2,s_2,k_2}$ ($k_1, k_2 \ge 2$) with
disjoint 1-indexed supports satisfy $N_{r_1,s_1,k_1} N_{r_2,s_2,k_2} = 0$. -/
theorem nilpotentBlockMatrix_mul_eq_zero_of_disjoint (F : Type*) [Ring F] (n : ℕ)
    {r₁ s₁ k₁ r₂ s₂ k₂ : ℕ} (hk₁ : 2 ≤ k₁) (hk₂ : 2 ≤ k₂)
    (hdisj : Disjoint (nilpotentBlockSupport r₁ s₁ k₁) (nilpotentBlockSupport r₂ s₂ k₂)) :
    nilpotentBlockMatrix F n r₁ s₁ k₁ * nilpotentBlockMatrix F n r₂ s₂ k₂ = 0 := by
  refine mul_eq_zero_of_disjoint_support
    (S₁ := {a : Fin n | a.1 + 1 ∈ nilpotentBlockSupport r₁ s₁ k₁})
    (S₂ := {a : Fin n | a.1 + 1 ∈ nilpotentBlockSupport r₂ s₂ k₂}) ?_
    (fun _ _ hab ↦ nilpotentBlockMatrix_apply_eq_zero_of_notMem hk₁ hab)
    (fun _ _ hab ↦ nilpotentBlockMatrix_apply_eq_zero_of_notMem hk₂ hab)
  rw [Set.disjoint_left] at hdisj ⊢
  exact fun _ ha₁ ha₂ ↦ hdisj ha₁ ha₂

private theorem add_pow_of_mul_eq_zero {R : Type*} [Semiring R] {x y : R}
    (hxy : x * y = 0) (hyx : y * x = 0) {k : ℕ} (hk : 1 ≤ k) :
    (x + y) ^ k = x ^ k + y ^ k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  induction m with
  | zero => simp
  | succ m ih =>
    have hxm_y : x ^ (m + 1) * y = 0 := by rw [pow_succ, mul_assoc, hxy, mul_zero]
    have hym_x : y ^ (m + 1) * x = 0 := by rw [pow_succ, mul_assoc, hyx, mul_zero]
    rw [pow_succ (x + y), ih (Nat.succ_pos m), add_mul, mul_add, mul_add, hxm_y, hym_x,
      add_zero, zero_add, ← pow_succ, ← pow_succ]

/-- For a finite family of pairwise orthogonal elements (`i ≠ j → f i * f j = 0`) in a semiring and
$k \ge 1$, the $k$-th power of their sum equals the sum of their $k$-th powers. -/
theorem sum_pow_eq_sum_pow_of_pairwise_mul_eq_zero {ι R : Type*} [Semiring R] (I : Finset ι)
    (f : ι → R) {k : ℕ} (hk : 1 ≤ k) (horth : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → f i * f j = 0) :
    (∑ i ∈ I, f i) ^ k = ∑ i ∈ I, f i ^ k := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, zero_pow (Nat.one_le_iff_ne_zero.mp hk)]
  | insert a s ha ih =>
    have ha_mem : a ∈ insert a s := Finset.mem_insert_self a s
    have hxy : f a * ∑ i ∈ s, f i = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun i hi ↦
        horth a ha_mem i (Finset.mem_insert_of_mem hi) fun h ↦ ha (h ▸ hi)
    have hyx : (∑ i ∈ s, f i) * f a = 0 := by
      rw [Finset.sum_mul]
      exact Finset.sum_eq_zero fun i hi ↦
        horth i (Finset.mem_insert_of_mem hi) a ha_mem fun h ↦ ha (h.symm ▸ hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_of_mul_eq_zero hxy hyx hk,
      ih fun i hi j hj hne ↦ horth i (Finset.mem_insert_of_mem hi) j
        (Finset.mem_insert_of_mem hj) hne]

/-- If a finite family in a semiring is pairwise orthogonal and each $k$-th power ($k \ge 1$)
vanishes, then the $k$-th power of their sum vanishes. -/
theorem sum_pow_eq_zero_of_pairwise_mul_eq_zero {ι R : Type*} [Semiring R] (I : Finset ι)
    (f : ι → R) {k : ℕ} (hk : 1 ≤ k) (horth : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → f i * f j = 0)
    (hzero : ∀ i ∈ I, f i ^ k = 0) :
    (∑ i ∈ I, f i) ^ k = 0 := by
  rw [sum_pow_eq_sum_pow_of_pairwise_mul_eq_zero I f hk horth]
  exact Finset.sum_eq_zero hzero

end NilpotentBlockDef

/-! ### 4. Change-of-basis similarity of $N_{r,s,k}$ and boundary counterexamples -/

section SimilarityAndRank

private theorem nilpotentSubdiagBlock_eq_sum_range (F : Type*) [Semiring F] (n t : ℕ) :
    nilpotentSubdiagBlock F n t = ∑ m ∈ Finset.range (t - 1), matUnit F n (2 + m) (1 + m) := by
  rw [nilpotentSubdiagBlock_def]
  refine Finset.sum_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_Icc] at hi
    exact Finset.mem_range.mpr (by omega)
  · intro i₁ hi₁ i₂ hi₂ heq
    rw [Finset.mem_Icc] at hi₁ hi₂
    omega
  · intro m hm
    rw [Finset.mem_range] at hm
    exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel m 1⟩
  · intro i hi
    rw [Finset.mem_Icc] at hi
    rw [show 2 + (i - 1) = i + 1 by omega, show 1 + (i - 1) = i by omega]

private theorem isSimilar_nilpotentBlockMatrix_one_two (F : Type*) [Ring F] {n k : ℕ}
    (hk : 2 ≤ k) (hkn : k ≤ n) :
    Matrix.IsSimilar (nilpotentBlockMatrix F n 1 2 k) (nilpotentSubdiagBlock F n k) := by
  let R : Matrix (Fin n) (Fin n) F := ∑ j ∈ Finset.range (k - 1), matUnit F n 1 (2 + j)
  let N := nilpotentSubdiagBlock F n k
  have hR2 : R * R = 0 := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_eq_zero fun j₁ hj₁ ↦ Finset.sum_eq_zero fun j₂ _ ↦ ?_
    rw [Finset.mem_range] at hj₁
    rw [matUnit_mul_matUnit F 1 (by omega) (by omega), ite_eq_right_iff.mpr (by omega)]
  have h1 : (1 - R) * (1 + R) = 1 := by
    calc (1 - R) * (1 + R) = 1 + R - R - R * R := by noncomm_ring
      _ = 1 := by rw [hR2]; abel
  have h2 : (1 + R) * (1 - R) = 1 := by
    calc (1 + R) * (1 - R) = 1 - R + R - R * R := by noncomm_ring
      _ = 1 := by rw [hR2]; abel
  suffices hconj : (1 + R) * N * (1 - R) = nilpotentBlockMatrix F n 1 2 k by
    refine ⟨⟨1 - R, 1 + R, h1, h2⟩, ?_⟩
    rw [← hconj]
    change (1 - R) * ((1 + R) * N * (1 - R)) * (1 + R) = N
    calc (1 - R) * ((1 + R) * N * (1 - R)) * (1 + R)
        = ((1 - R) * (1 + R)) * N * ((1 - R) * (1 + R)) := by simp only [mul_assoc]
      _ = N := by rw [h1, one_mul, mul_one]
  have hN_sum : N = ∑ m ∈ Finset.range (k - 1), matUnit F n (2 + m) (1 + m) :=
    nilpotentSubdiagBlock_eq_sum_range F n k
  have hNR : N * R = ∑ j ∈ Finset.range (k - 1), matUnit F n 2 (2 + j) := by
    rw [hN_sum, Finset.sum_mul, Finset.sum_eq_single 0]
    · rw [Nat.add_zero, Nat.add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [matUnit_mul_matUnit F 2 le_rfl (by omega), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · intro m hm hm0
      rw [Finset.mem_range] at hm
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [matUnit_mul_matUnit F (2 + m) (by omega) (by omega), ite_eq_right_iff.mpr (by omega)]
    · exact fun h0 ↦ False.elim (h0 (Finset.mem_range.mpr (by omega)))
  have hRN : R * N = ∑ m ∈ Finset.range (k - 1), matUnit F n 1 (1 + m) := by
    rw [hN_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    rw [Finset.sum_mul, Finset.sum_eq_single m]
    · rw [matUnit_mul_matUnit F 1 (by omega) (by omega), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · intro j hj hjm
      rw [Finset.mem_range] at hj
      rw [matUnit_mul_matUnit F 1 (by omega) (by omega), ite_eq_right_iff.mpr (by omega)]
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_range.mpr hm))
  have hRNR : R * N * R = R := by
    rw [hRN, Finset.sum_mul, Finset.sum_eq_single 0]
    · rw [Nat.add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [matUnit_mul_matUnit F 1 le_rfl (by omega), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · intro m hm hm0
      rw [Finset.mem_range] at hm
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [matUnit_mul_matUnit F 1 (by omega) (by omega), ite_eq_right_iff.mpr (by omega)]
    · exact fun h0 ↦ False.elim (h0 (Finset.mem_range.mpr (by omega)))
  have hk1 : k - 1 = (k - 2) + 1 := by omega
  have hRN_split : R * N = (∑ i ∈ Finset.range (k - 2), matUnit F n 1 (2 + i)) +
      matUnit F n 1 1 := by
    rw [hRN, hk1, Finset.sum_range_succ']
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [show 1 + (i + 1) = 2 + i by omega]
  have hR_split : R = (∑ i ∈ Finset.range (k - 2), matUnit F n 1 (2 + i)) + matUnit F n 1 k := by
    change (∑ j ∈ Finset.range (k - 1), matUnit F n 1 (2 + j)) = _
    rw [hk1, Finset.sum_range_succ, show 2 + (k - 2) = k by omega]
  have hN_split : N = (∑ i ∈ Finset.range (k - 2), matUnit F n (2 + i + 1) (2 + i)) +
      matUnit F n 2 1 := by
    rw [hN_sum, hk1, Finset.sum_range_succ']
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [show 2 + (i + 1) = 2 + i + 1 by omega, show 1 + (i + 1) = 2 + i by omega]
  calc
    (1 + R) * N * (1 - R) = N + R * N - R * N * R - N * R := by noncomm_ring
    _ = N + R * N - R - N * R := by rw [hRNR]
    _ = nilpotentBlockMatrix F n 1 2 k := by
        rw [hRN_split, hNR, hN_split, hR_split, nilpotentBlockMatrix_def,
          show 2 + k - 2 = k by omega]
        abel

/-- Whenever $k \ge 2$, $1 \le r \le n$, $1 \le s$, $s + k - 2 \le n$, and
$r \notin \{s, \dots, s + k - 2\}$, `nilpotentBlockMatrix F n r s k` is similar over any ring `F`
to `nilpotentSubdiagBlock F n k`. -/
theorem isSimilar_nilpotentBlockMatrix_of_notMem (F : Type*) [Ring F] {n k r s : ℕ}
    (hk : 2 ≤ k) (hr1 : 1 ≤ r) (hrn : r ≤ n) (hs1 : 1 ≤ s) (hsk : s + k - 2 ≤ n)
    (hdisj : ¬ (s ≤ r ∧ r ≤ s + k - 2)) :
    Matrix.IsSimilar (nilpotentBlockMatrix F n r s k) (nilpotentSubdiagBlock F n k) := by
  have hkn : k ≤ n := by omega
  let gNat : ℕ → ℕ := fun m ↦ if m = 0 then r else s + (m - 1)
  let g : Fin k → Fin n := fun i ↦ ⟨gNat i.1 - 1, by dsimp [gNat]; split_ifs <;> omega⟩
  have hg_val (i : Fin k) : (g i).1 + 1 = gNat i.1 := by
    dsimp [g, gNat]
    split_ifs <;> omega
  have hg : Function.Injective g := by
    intro i j hij
    have hval := congrArg (fun x : Fin n ↦ x.1 + 1) hij
    rw [hg_val, hg_val] at hval
    dsimp only [gNat] at hval
    by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
    · exact Fin.ext (hi.trans hj.symm)
    · simp only [hi, hj, ↓reduceIte] at hval; exact False.elim (hdisj ⟨by omega, by omega⟩)
    · simp only [hi, hj, ↓reduceIte] at hval; exact False.elim (hdisj ⟨by omega, by omega⟩)
    · simp only [hi, hj, ↓reduceIte] at hval; exact Fin.ext (by omega)
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (Fin.castLE hkn) g
    (Fin.castLE_injective hkn) hg
  have hunit {a b : ℕ} (ha1 : 1 ≤ a) (hak : a ≤ k) (hb1 : 1 ≤ b) (hbk : b ≤ k) :
      (matUnit F n a b).submatrix σ.symm σ.symm =
        matUnit F n (gNat (a - 1)) (gNat (b - 1)) := by
    have hga := hσ ⟨a - 1, by omega⟩
    have hgb := hσ ⟨b - 1, by omega⟩
    simp only [Fin.castLE_mk] at hga hgb
    rw [matUnit_eq_single F ha1 (hak.trans hkn) hb1 (hbk.trans hkn),
      Matrix.submatrix_single_equiv, Equiv.symm_symm, hga, hgb,
      matUnit_eq_single F (by dsimp [gNat]; split_ifs <;> omega)
        (by dsimp [gNat]; split_ifs <;> omega) (by dsimp [gNat]; split_ifs <;> omega)
        (by dsimp [gNat]; split_ifs <;> omega)]
  have hreindex_mat :
      (nilpotentBlockMatrix F n 1 2 k).reindex σ σ = nilpotentBlockMatrix F n r s k := by
    have hsum1 : (∑ i ∈ Finset.range (k - 1), matUnit F n 2 (2 + i)).submatrix σ.symm σ.symm =
        ∑ i ∈ Finset.range (k - 1), matUnit F n s (s + i) := by
      ext x y
      simp only [Matrix.submatrix_apply, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i < k - 1 := Finset.mem_range.mp hi
      have hu := congrFun (congrFun (hunit (a := 2) (b := 2 + i)
        (by omega) hk (by omega) (by omega)) x) y
      have hg1 : gNat (2 - 1) = s := rfl
      have hg2 : gNat (2 + i - 1) = s + i := by
        dsimp [gNat]
        rw [ite_eq_right_iff.mpr (by omega)]
        omega
      rw [hg1, hg2] at hu
      exact hu
    have hsum2 :
        (∑ i ∈ Finset.range (k - 2), matUnit F n (2 + i + 1) (2 + i)).submatrix σ.symm σ.symm =
          ∑ i ∈ Finset.range (k - 2), matUnit F n (s + i + 1) (s + i) := by
      ext x y
      simp only [Matrix.submatrix_apply, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i < k - 2 := Finset.mem_range.mp hi
      have hu := congrFun (congrFun (hunit (a := 2 + i + 1) (b := 2 + i)
        (by omega) (by omega) (by omega) (by omega)) x) y
      have hg1 : gNat (2 + i + 1 - 1) = s + i + 1 := by
        dsimp [gNat]
        rw [ite_eq_right_iff.mpr (by omega)]
        omega
      have hg2 : gNat (2 + i - 1) = s + i := by
        dsimp [gNat]
        rw [ite_eq_right_iff.mpr (by omega)]
        omega
      rw [hg1, hg2] at hu
      exact hu
    have hgk : gNat (k - 1) = s + k - 2 := by
      dsimp [gNat]
      rw [ite_eq_right_iff.mpr (by omega)]
      omega
    have h11 := hunit (a := 1) (b := 1) le_rfl (by omega) le_rfl (by omega)
    have h21 := hunit (a := 2) (b := 1) (by omega) hk le_rfl (by omega)
    have h1k := hunit (a := 1) (b := k) le_rfl (by omega) (by omega) le_rfl
    have hg0 : gNat 0 = r := rfl
    have hg1 : gNat (2 - 1) = s := rfl
    simp only [Nat.sub_self, hg0, hg1, hgk] at h11 h21 h1k
    ext x y
    rw [nilpotentBlockMatrix_def, nilpotentBlockMatrix_def, show 2 + k - 2 = k by omega]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply, Matrix.sub_apply]
    have e11 := congrFun (congrFun h11 x) y
    have e21 := congrFun (congrFun h21 x) y
    have e1k := congrFun (congrFun h1k x) y
    have es1 := congrFun (congrFun hsum1 x) y
    have es2 := congrFun (congrFun hsum2 x) y
    simp only [Matrix.submatrix_apply] at e11 e21 e1k es1 es2
    rw [e11, e21, e1k, es1, es2]
  refine (?_ : Matrix.IsSimilar (nilpotentBlockMatrix F n r s k)
    (nilpotentBlockMatrix F n 1 2 k)).trans (isSimilar_nilpotentBlockMatrix_one_two F hk hkn)
  rw [← hreindex_mat]
  exact (Matrix.IsSimilar.reindex σ (nilpotentBlockMatrix F n 1 2 k)).symm

/-- When $2 \le k$, $1 \le r < s$, and $s + k - 2 \le n$, `nilpotentBlockMatrix F n r s k` is
similar over any ring `F` to `nilpotentSubdiagBlock F n k`. -/
theorem isSimilar_nilpotentBlockMatrix (F : Type*) [Ring F] {n k r s : ℕ}
    (hk : 2 ≤ k) (hr : 1 ≤ r) (hrs : r < s) (hsk : s + k - 2 ≤ n) :
    Matrix.IsSimilar (nilpotentBlockMatrix F n r s k) (nilpotentSubdiagBlock F n k) :=
  isSimilar_nilpotentBlockMatrix_of_notMem F hk hr (by omega) (by omega) hsk (by omega)

/-- Over a field, `nilpotentBlockMatrix F n r s k` has rank $k - 1$ whenever $2 \le k$,
$1 \le r < s$, and $s + k - 2 \le n$. -/
theorem rank_nilpotentBlockMatrix {F : Type*} [Field F] {n k r s : ℕ}
    (hk : 2 ≤ k) (hr : 1 ≤ r) (hrs : r < s) (hsk : s + k - 2 ≤ n) :
    (nilpotentBlockMatrix F n r s k).rank = k - 1 := by
  have hker := (isSimilar_nilpotentBlockMatrix F hk hr hrs hsk).finrank_ker_eq
  have hrn1 := (nilpotentBlockMatrix F n r s k).mulVecLin.finrank_range_add_finrank_ker
  have hrn2 := (nilpotentSubdiagBlock F n k).mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, Module.finrank_fin_fun] at hrn1 hrn2
  have hsub := rank_nilpotentSubdiagBlock F (n := n) (t := k) (by omega)
  omega

/-- Over any ring, `nilpotentBlockMatrix F n r s k ^ k = 0` whenever $2 \le k$, $1 \le r < s$, and
$s + k - 2 \le n$. -/
theorem nilpotentBlockMatrix_pow_eq_zero (F : Type*) [Ring F] {n k r s : ℕ}
    (hk : 2 ≤ k) (hr : 1 ≤ r) (hrs : r < s) (hsk : s + k - 2 ≤ n) :
    nilpotentBlockMatrix F n r s k ^ k = 0 := by
  have hsim := (isSimilar_nilpotentBlockMatrix F hk hr hrs hsk).pow k
  rw [nilpotentSubdiagBlock_pow_eq_zero F n (Nat.one_le_of_lt hk)] at hsim
  exact hsim.eq_zero_of_isSimilar_zero

/-- Over a nontrivial ring, `nilpotentBlockMatrix F n r s k ^ (k - 1) ≠ 0` whenever $2 \le k$,
$1 \le r < s$, and $s + k - 2 \le n$. -/
theorem nilpotentBlockMatrix_pow_pred_ne_zero (F : Type*) [Ring F] [Nontrivial F] {n k r s : ℕ}
    (hk : 2 ≤ k) (hr : 1 ≤ r) (hrs : r < s) (hsk : s + k - 2 ≤ n) :
    nilpotentBlockMatrix F n r s k ^ (k - 1) ≠ 0 := fun hzero ↦ by
  have hsim := ((isSimilar_nilpotentBlockMatrix F hk hr hrs hsk).symm).pow (k - 1)
  rw [hzero] at hsim
  exact nilpotentSubdiagBlock_pow_pred_ne_zero F hk (by omega) hsim.eq_zero_of_isSimilar_zero

/-- Over a nontrivial ring, `nilpotentBlockMatrix F n r s k` has nilpotency index $k$ whenever
$2 \le k$, $1 \le r < s$, and $s + k - 2 \le n$. -/
theorem nilpotencyClass_nilpotentBlockMatrix (F : Type*) [Ring F] [Nontrivial F] {n k r s : ℕ}
    (hk : 2 ≤ k) (hr : 1 ≤ r) (hrs : r < s) (hsk : s + k - 2 ≤ n) :
    nilpotencyClass (nilpotentBlockMatrix F n r s k) = k := by
  have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel (Nat.one_le_of_lt hk)).symm
  conv_rhs => rw [hk_eq]
  rw [nilpotencyClass_eq_succ_iff, ← hk_eq]
  exact ⟨nilpotentBlockMatrix_pow_eq_zero F hk hr hrs hsk,
    nilpotentBlockMatrix_pow_pred_ne_zero F hk hr hrs hsk⟩

/-- Combined rank and nilpotency-index characterization of `nilpotentBlockMatrix F n r s k` over a
field for $2 \le k$, $1 \le r < s$, and $s + k - 2 \le n$. -/
theorem rank_and_nilpotencyClass_nilpotentBlockMatrix {F : Type*} [Field F] {n k r s : ℕ}
    (hk : 2 ≤ k) (hr : 1 ≤ r) (hrs : r < s) (hsk : s + k - 2 ≤ n) :
    (nilpotentBlockMatrix F n r s k).rank = k - 1 ∧
      nilpotentBlockMatrix F n r s k ^ k = 0 ∧
      nilpotencyClass (nilpotentBlockMatrix F n r s k) = k :=
  ⟨rank_nilpotentBlockMatrix hk hr hrs hsk, nilpotentBlockMatrix_pow_eq_zero F hk hr hrs hsk,
    nilpotencyClass_nilpotentBlockMatrix F hk hr hrs hsk⟩

/-- At $(n, r, s, k) = (2, 1, 1, 2)$ where $r = s$, `nilpotentBlockMatrix F 2 1 1 2` vanishes and
has rank $0 \ne 2 - 1$ and nilpotency index $1 \ne 2$ over any field. -/
theorem nilpotentBlockMatrix_two_one_one_two_eq_zero (F : Type*) [Field F] :
    nilpotentBlockMatrix F 2 1 1 2 = 0 ∧
      (nilpotentBlockMatrix F 2 1 1 2).rank = 0 ∧
      nilpotencyClass (nilpotentBlockMatrix F 2 1 1 2) = 1 := by
  have hzero : nilpotentBlockMatrix F 2 1 1 2 = 0 := by
    rw [nilpotentBlockMatrix_def]
    simp only [Nat.reduceAdd, Nat.reduceSub, Finset.sum_range_one, Finset.sum_range_zero, add_zero]
    abel
  exact ⟨hzero, by rw [hzero, Matrix.rank_zero], by rw [hzero, nilpotencyClass_zero]⟩

/-- At $(n, r, s, k) = (3, 2, 1, 3)$ where $r > s$ collides with $\{s, s + 1\}$,
`nilpotentBlockMatrix F 3 2 1 3` is not nilpotent over any field (in arbitrary characteristic). -/
theorem not_isNilpotent_nilpotentBlockMatrix_three_two_one_three (F : Type*) [Field F] :
    ¬ IsNilpotent (nilpotentBlockMatrix F 3 2 1 3) := by
  let M := nilpotentBlockMatrix F 3 2 1 3
  have hrow0 (c : Fin 3) : M 0 c = if c = 0 then -1 else 0 := by
    change nilpotentBlockMatrix F 3 2 1 3 0 c = _
    rw [nilpotentBlockMatrix_def]
    simp only [Nat.reduceAdd, Nat.reduceSub, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Matrix.add_apply, Matrix.sub_apply]
    fin_cases c <;> simp [matUnit_apply]
  have hpow0 (m : ℕ) : (M ^ m) 0 0 = (-1 : F) ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Matrix.mul_apply, Finset.sum_eq_single 0]
      · rw [hrow0 0, ite_eq_left_iff.mpr fun hn ↦ absurd rfl hn, ih, pow_succ']
      · intro c _ hc
        rw [hrow0 c, ite_eq_right_iff.mpr fun hp ↦ absurd hp hc, zero_mul]
      · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ 0))
  rintro ⟨m, hm⟩
  have h0 := congrFun (congrFun hm 0) 0
  rw [hpow0 m, Matrix.zero_apply] at h0
  exact (isUnit_one.neg.pow m).ne_zero h0

end SimilarityAndRank

end Papers.arxiv_2302_12751
