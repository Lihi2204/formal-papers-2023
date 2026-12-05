module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yatharth Dubey, Siyue Liu, "On the smallest
   support size of integer solutions to linear equations", arXiv:2307.08826,
   https://arxiv.org/abs/2307.08826, DOI: https://doi.org/10.1007/s10107-025-02202-7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2307_08826.SupportBound
public import Papers.arxiv_2307_08826.TightExample
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard

/-!
# Hadamard Subdeterminant Bounds and Asymptotic Support Estimates

This module formalizes under standard Lean axioms the combined prime-power subdeterminant theorem,
Hadamard's determinant inequality in entrywise supremum norm, the prime-power upper bound on the
worst-case integer linear rank $h(m, t)$, and the explicit and asymptotic
$O\bigl(m \log(\sqrt{m}\, t) / \log \log(\sqrt{m}\, t)\bigr)$ upper bounds from Sections 1 and 3.3
of Yatharth Dubey and Siyue Liu, *On the smallest support size of integer solutions to linear
equations* (`arXiv:2307.08826`), together with concrete non-degenerate evaluations on the
prime-quotient block family.

Combining the prime-power lower bound on $\Gamma(A) / \gcd(A)$ with Hadamard's determinant
inequality $|\det(B)| \le (\sqrt{m}\, \|B\|_\infty)^m$ yields
$$p_2^m p_3^m \cdots p_{\lfloor h(m,t)/m \rfloor}^m
  p_{\lceil h(m,t)/m \rceil}^{h(m,t) - m \lfloor h(m,t)/m \rfloor} \le (\sqrt{m}\, t)^m$$
for $t \ge 1$. Using the elementary lower bound $p_i \ge i + 1$ for $i \ge 1$, the odd-prime
product $\prod_{i=2}^k p_i$ dominates $k! \ge (k / e)^k$ directly from the exponential power
series, avoiding any external analytic number theory assumptions while establishing both a uniform
explicit constant bound over $\sqrt{m}\, t > e$ and the canonical `Asymptotics.IsBigO` estimates.

## Main declarations

* `Papers.arxiv_2307_08826.subdet_ratio_ge_primeSupportBound_and_tight`: combined statement
  pairing the prime-power lower bound $\Gamma(A) / \gcd(A) \ge \mathrm{primeSupportBound}(m, f(A))$
  for full-row-rank integer matrices with its asymptotic tightness for arbitrarily large row counts
  and entry norms.
* `Papers.arxiv_2307_08826.abs_det_le_sqrt_mul_norm_pow`,
  `Papers.arxiv_2307_08826.maxSubdet_le_sqrt_mul_norm_pow`, and
  `Papers.arxiv_2307_08826.maxSubdet_le_sqrt_mul_pow`: Hadamard's determinant inequality
  $|\det(B)| \le (\sqrt{m}\, \|B\|_\infty)^m$ for real $m \times m$ matrices and the resulting
  subdeterminant bounds $\Gamma(A) \le (\sqrt{m}\, \|A\|_\infty)^m \le (\sqrt{m}\, t)^m$.
* `Papers.arxiv_2307_08826.primeSupportBound_maxMinSupport_le_sqrt_mul_pow`: the prime-power
  bound $\mathrm{primeSupportBound}(m, h(m, t)) \le (\sqrt{m}\, t)^m$ for all $m \in \mathbb{N}$
  and $t \ge 1$.
* `Papers.arxiv_2307_08826.add_one_le_nthPrimeOne`,
  `Papers.arxiv_2307_08826.factorial_le_prod_nthPrimeOne`, and
  `Papers.arxiv_2307_08826.div_exp_one_pow_le_prod_nthPrimeOne`: elementary lower bounds
  $i + 1 \le p_i$ ($i \ge 1$) and $(k / e)^k \le k! \le \prod_{i=2}^k p_i$.
* `Papers.arxiv_2307_08826.maxMinSupport_le_mul_log_div_log_log`: explicit uniform bound
  $h(m, t) \le 18 \cdot m \log(\sqrt{m}\, t) / \log \log(\sqrt{m}\, t)$ whenever
  $\sqrt{m}\, t > e$.
* `Papers.arxiv_2307_08826.comap_sqrt_mul_atTop_neBot`,
  `Papers.arxiv_2307_08826.maxMinSupport_isBigO`,
  `Papers.arxiv_2307_08826.maxMinSupport_isBigO_atTop_prod`, and
  `Papers.arxiv_2307_08826.maxMinSupport_isBigO_right`: filter non-vacuity and asymptotic
  $O\bigl(m \log(\sqrt{m}\, t) / \log \log(\sqrt{m}\, t)\bigr)$ bounds as $\sqrt{m}\, t \to \infty$,
  along $\mathrm{atTop} \times^s \mathrm{atTop}$, and for fixed $m \ge 1$ as $t \to \infty$.
* `Papers.arxiv_2307_08826.tightMatrix_two_three_summary`: concrete non-degenerate evaluation on
  `tightMatrix 2 3` ($2 \times 6$, $\|A\|_\infty = 15$, $\mathrm{rank}(A) = 2$, $\gcd(A) = 1$,
  $f(A) = 6$, $\Gamma(A) = 225 = \mathrm{primeSupportBound}(2, 6)$, $e < 15\sqrt{2}$) jointly
  inhabiting the hypotheses of all main results.

## Source correspondence

* Section 1 (`main.tex`, lines 92–99, Theorem 1 (`thm:integer:equation:support:bound`), equation
  `eq:log:bound`) and Section 3.3 (`main.tex`, lines 384–405):
  `maxMinSupport_le_mul_log_div_log_log`, `comap_sqrt_mul_atTop_neBot`, `maxMinSupport_isBigO`,
  `maxMinSupport_isBigO_atTop_prod`, and `maxMinSupport_isBigO_right`.
* Section 1 (`main.tex`, lines 115–123, Theorem 2 (`thm:main`), equation
  `eq:integer:equation:bound`): `subdet_ratio_ge_primeSupportBound_and_tight`.
* Section 3.3 (`main.tex`, lines 366–368, Hadamard's inequality): `abs_det_le_sqrt_mul_norm_pow`,
  `maxSubdet_le_sqrt_mul_norm_pow`, and `maxSubdet_le_sqrt_mul_pow`.
* Section 3.3 (`main.tex`, lines 369–379, Corollary 9 (`cor:integer:equation:support`), equation
  `eq:integer:equation:bound2`): `primeSupportBound_maxMinSupport_le_sqrt_mul_pow`.

## Formalization Notes

None.
-/

public section

open Asymptotics
open scoped Matrix Matrix.Norms.Elementwise

namespace Papers.arxiv_2307_08826

/-! ### Combined prime-power subdeterminant bound and asymptotic tightness -/

/-- Combined statement of the prime-power subdeterminant ratio bound and its tightness:
(1) for every full-row-rank $m \times n$ integer matrix $A$,
$\Gamma(A) / \gcd(A) \ge p_2^m p_3^m \cdots p_{\lfloor f(A)/m \rfloor}^m
p_{\lceil f(A)/m \rceil}^{f(A) - m \lfloor f(A)/m \rfloor}$; and
(2) for arbitrarily large row threshold $m_0$ and entry-norm threshold $t$, there exist $m \ge m_0$
($m \ge 1$), a full-row-rank $m \times n$ integer matrix $A$ with $\|A\|_\infty > t$, and a lattice
vector $b \in \mathcal{L}(A)$ attaining $\mathrm{minSupportSize}(A, b) = f(A)$ for which equality
holds. -/
theorem subdet_ratio_ge_primeSupportBound_and_tight :
    (∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ), A.rank = m →
      (primeSupportBound m (integerLinearRank A) : ℝ) ≤
        (maxSubdet A : ℝ) / (A.minorGcd : ℝ)) ∧
    (∀ (m₀ : ℕ) (t : ℝ),
      ∃ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ),
        m₀ ≤ m ∧ 1 ≤ m ∧ A.rank = m ∧ t < ‖A‖ ∧ b ∈ colLattice A ∧
          minSupportSize A b = integerLinearRank A ∧
          (maxSubdet A : ℝ) / (A.minorGcd : ℝ) =
            (primeSupportBound m (integerLinearRank A) : ℝ)) :=
  ⟨fun _ hA ↦ primeSupportBound_le_maxSubdet_div_minorGcd hA,
    exists_arbitrarily_large_tight_matrix⟩

/-! ### Hadamard's determinant inequality in entrywise supremum norm -/

section HadamardBound

/-- **Hadamard's determinant inequality (entrywise supremum norm form).** For any $m \times m$ real
matrix $B$, $|\det(B)| \le (\sqrt{m}\, \|B\|_\infty)^m$. -/
theorem abs_det_le_sqrt_mul_norm_pow {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) :
    |B.det| ≤ (Real.sqrt (m : ℝ) * ‖B‖) ^ m := by
  let v : Fin m → EuclideanSpace ℝ (Fin m) := fun j ↦ WithLp.toLp 2 (B.col j)
  have hgram : Matrix.gram ℝ v = Bᵀ * B := by
    ext i j
    simp [Matrix.gram_apply, v, EuclideanSpace.inner_toLp_toLp, Matrix.mul_apply, dotProduct,
      mul_comm]
  have hdet : RCLike.re (Matrix.gram ℝ v).det = B.det ^ 2 := by
    rw [hgram, Matrix.det_mul, Matrix.det_transpose, ← sq]
    rfl
  have hcol_sq (j : Fin m) : ‖v j‖ ^ 2 ≤ (Real.sqrt (m : ℝ) * ‖B‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
    calc
      (∑ i : Fin m, ‖(v j) i‖ ^ 2) ≤ ∑ _i : Fin m, ‖B‖ ^ 2 := by
        gcongr with i
        exact Matrix.norm_apply_le_norm B
      _ = (m : ℝ) * ‖B‖ ^ 2 := by simp
  have hpow := Matrix.re_det_gram_le_pow (𝕜 := ℝ) hcol_sq
  rw [hdet, Fintype.card_fin, ← pow_mul, mul_comm 2 m, pow_mul] at hpow
  have hrhs_nonneg : 0 ≤ (Real.sqrt (m : ℝ) * ‖B‖) ^ m :=
    pow_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg B)) m
  have habs : |B.det| ≤ |(Real.sqrt (m : ℝ) * ‖B‖) ^ m| := sq_le_sq.mp hpow
  rwa [abs_of_nonneg hrhs_nonneg] at habs

/-- Every maximal subdeterminant of an $m \times n$ integer matrix $A$ has absolute value at most
$(\sqrt{m}\, \|A\|_\infty)^m$. -/
theorem maxSubdet_le_sqrt_mul_norm_pow {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    (maxSubdet A : ℝ) ≤ (Real.sqrt (m : ℝ) * ‖A‖) ^ m := by
  by_cases hne : (Finset.univ : Finset (Fin m ↪ Fin n)).Nonempty
  · obtain ⟨e, -, he⟩ := Finset.exists_mem_eq_sup Finset.univ hne
      (fun e : Fin m ↪ Fin n ↦ (A.submatrix id e).det.natAbs)
    rw [maxSubdet_def, he]
    let B : Matrix (Fin m) (Fin m) ℝ := (A.submatrix id e).map Int.cast
    have hB_det : ((A.submatrix id e).det.natAbs : ℝ) = |B.det| := by
      have hmap : B.det = (((A.submatrix id e).det : ℤ) : ℝ) := by
        simpa [B] using (RingHom.map_det (Int.castRingHom ℝ) (A.submatrix id e)).symm
      rw [hmap, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    have hB_norm : ‖B‖ ≤ ‖A‖ := by
      rw [Matrix.norm_le_iff (norm_nonneg A)]
      intro i j
      change ‖((A i (e j) : ℤ) : ℝ)‖ ≤ ‖A‖
      rw [Real.norm_eq_abs, ← Int.norm_eq_abs]
      exact Matrix.norm_apply_le_norm A
    have hmul_le : Real.sqrt (m : ℝ) * ‖B‖ ≤ Real.sqrt (m : ℝ) * ‖A‖ :=
      mul_le_mul_of_nonneg_left hB_norm (Real.sqrt_nonneg _)
    rw [hB_det]
    exact (abs_det_le_sqrt_mul_norm_pow B).trans
      (pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg B)) hmul_le m)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [maxSubdet_def, hne, Finset.sup_empty, Nat.bot_eq_zero, Nat.cast_zero]
    exact pow_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg A)) m

/-- For any $m \times n$ integer matrix $A$ with $\|A\|_\infty \le t$, the largest absolute
$m \times m$ subdeterminant satisfies $\Gamma(A) \le (\sqrt{m}\, t)^m$. -/
theorem maxSubdet_le_sqrt_mul_pow {m n t : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : ‖A‖ ≤ (t : ℝ)) :
    (maxSubdet A : ℝ) ≤ (Real.sqrt (m : ℝ) * (t : ℝ)) ^ m :=
  (maxSubdet_le_sqrt_mul_norm_pow A).trans
    (pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg A))
      (mul_le_mul_of_nonneg_left hA (Real.sqrt_nonneg _)) m)

end HadamardBound

/-! ### Prime-power upper bound on worst-case minimum support `h(m, t)` -/

section CorollaryBound

/-- For every row count $m \in \mathbb{N}$ and entry bound $t \ge 1$, the worst-case integer linear
rank $h(m, t)$ satisfies
$p_2^m p_3^m \cdots p_{\lfloor h(m,t)/m \rfloor}^m
p_{\lceil h(m,t)/m \rceil}^{h(m,t) - m \lfloor h(m,t)/m \rfloor} \le (\sqrt{m}\, t)^m$. -/
theorem primeSupportBound_maxMinSupport_le_sqrt_mul_pow {m t : ℕ} (ht : 1 ≤ t) :
    (primeSupportBound m (maxMinSupport m t) : ℝ) ≤ (Real.sqrt (m : ℝ) * (t : ℝ)) ^ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain ⟨n, A, -, hEq⟩ := exists_matrix_integerLinearRank_eq_maxMinSupport 0 t
    obtain ⟨b, -, hbEq⟩ := exists_mem_colLattice_minSupportSize_eq A
    have hb0 : b = 0 := Subsingleton.elim b 0
    have hmms0 : maxMinSupport 0 t = 0 := by
      rw [← hEq, ← hbEq, hb0, minSupportSize_zero]
    have hpsb0 : primeSupportBound 0 0 = 1 := by
      rw [primeSupportBound_def]
      simp
    rw [hmms0, hpsb0, Nat.cast_one, pow_zero]
  · obtain ⟨n, A, hrank, hnorm, hilr⟩ :=
      exists_fullRowRank_integerLinearRank_eq_maxMinSupport hm ht
    have hgcd_pos : 0 < A.minorGcd := rank_eq_rows_iff_minorGcd_pos.mp hrank
    have hgcd_ge_one : (1 : ℝ) ≤ (A.minorGcd : ℝ) := by
      exact_mod_cast (Int.add_one_le_iff.mpr hgcd_pos)
    rw [← hilr]
    calc
      (primeSupportBound m (integerLinearRank A) : ℝ) ≤
          (maxSubdet A : ℝ) / (A.minorGcd : ℝ) :=
        primeSupportBound_le_maxSubdet_div_minorGcd hrank
      _ ≤ (maxSubdet A : ℝ) := div_le_self (Nat.cast_nonneg _) hgcd_ge_one
      _ ≤ (Real.sqrt (m : ℝ) * (t : ℝ)) ^ m := maxSubdet_le_sqrt_mul_pow hnorm

end CorollaryBound

/-! ### Elementary odd-prime product bounds and asymptotic `O(m log(√m t) / log log(√m t))` bound -/

section AsymptoticUpperBound

/-- For every index $i \ge 1$, the $i$-th prime satisfies $i + 1 \le p_i$. -/
theorem add_one_le_nthPrimeOne {i : ℕ} (hi : 1 ≤ i) : i + 1 ≤ nthPrimeOne i := by
  induction i, hi using Nat.le_induction with
  | base => simp
  | succ d hd ih =>
    have hlt : nthPrimeOne d < nthPrimeOne (d + 1) :=
      strictMonoOn_nthPrimeOne (Set.mem_Ici.mpr hd) (Set.mem_Ici.mpr (by omega))
        (Nat.lt_succ_self d)
    omega

/-- For every $k \in \mathbb{N}$, the product $\prod_{i=2}^k p_i$ of the first $k - 1$ odd primes is
at least $k!$. -/
theorem factorial_le_prod_nthPrimeOne (k : ℕ) :
    k.factorial ≤ ∏ i ∈ Finset.Icc 2 k, nthPrimeOne i := by
  cases k with
  | zero => simp
  | succ k =>
    induction k with
    | zero => simp
    | succ d ih =>
      have hIcc : Finset.Icc 2 (d + 2) = insert (d + 2) (Finset.Icc 2 (d + 1)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotMem : d + 2 ∉ Finset.Icc 2 (d + 1) := by simp
      have hp : d + 2 ≤ nthPrimeOne (d + 2) :=
        (Nat.le_succ (d + 2)).trans (add_one_le_nthPrimeOne (by omega))
      rw [Nat.factorial_succ (d + 1), hIcc, Finset.prod_insert hnotMem]
      exact Nat.mul_le_mul hp ih

private lemma div_exp_one_pow_le_factorial (k : ℕ) :
    ((k : ℝ) / Real.exp 1) ^ k ≤ (k.factorial : ℝ) := by
  have hexp_eq : Real.exp (k : ℝ) = Real.exp 1 ^ k := by
    simp
  have h := (div_le_iff₀ (by positivity : (0 : ℝ) < (k.factorial : ℝ))).mp
    (Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k)
  rw [hexp_eq, mul_comm] at h
  rwa [div_pow, div_le_iff₀ (by positivity)]

/-- For every $k \in \mathbb{N}$, $(k / e)^k \le \prod_{i=2}^k p_i$. -/
theorem div_exp_one_pow_le_prod_nthPrimeOne (k : ℕ) :
    ((k : ℝ) / Real.exp 1) ^ k ≤ ∏ i ∈ Finset.Icc 2 k, (nthPrimeOne i : ℝ) := by
  calc
    ((k : ℝ) / Real.exp 1) ^ k ≤ (k.factorial : ℝ) := div_exp_one_pow_le_factorial k
    _ ≤ ((∏ i ∈ Finset.Icc 2 k, nthPrimeOne i : ℕ) : ℝ) := by
      exact_mod_cast factorial_le_prod_nthPrimeOne k
    _ = ∏ i ∈ Finset.Icc 2 k, (nthPrimeOne i : ℝ) := by simp

private lemma log_le_sub_one_of_pos {x : ℝ} (hx : 0 < x) : Real.log x ≤ x - 1 := by
  have h := Real.add_one_le_exp (Real.log x)
  rw [Real.exp_log hx] at h
  linarith

private lemma exp_two_lt_nine : Real.exp 2 < 9 := by
  have h1 : Real.exp 1 < 3 := Real.exp_one_lt_three
  have hpos : 0 < Real.exp 1 := Real.exp_pos 1
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  nlinarith

/-- **Explicit uniform upper bound on $h(m, t)$.** Whenever $\sqrt{m}\, t > e$ (the full regime in
which $\log(\sqrt{m}\, t) > 1$ and $\log \log(\sqrt{m}\, t) > 0$), the worst-case minimum support
size satisfies
$$h(m, t) \le 18 \cdot \frac{m \log(\sqrt{m}\, t)}{\log \log(\sqrt{m}\, t)}.$$ -/
theorem maxMinSupport_le_mul_log_div_log_log {m t : ℕ}
    (hmt : Real.exp 1 < Real.sqrt (m : ℝ) * (t : ℝ)) :
    (maxMinSupport m t : ℝ) ≤
      18 * ((m : ℝ) * Real.log (Real.sqrt (m : ℝ) * (t : ℝ)) /
        Real.log (Real.log (Real.sqrt (m : ℝ) * (t : ℝ)))) := by
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hm : 1 ≤ m := by
    by_contra! hm0
    have hm_zero : m = 0 := Nat.lt_one_iff.mp hm0
    subst hm_zero
    simp only [Nat.cast_zero, Real.sqrt_zero, zero_mul] at hmt
    linarith
  have ht : 1 ≤ t := by
    by_contra! ht0
    have ht_zero : t = 0 := Nat.lt_one_iff.mp ht0
    subst ht_zero
    simp only [Nat.cast_zero, mul_zero] at hmt
    linarith
  set X : ℝ := Real.sqrt (m : ℝ) * (t : ℝ)
  have hX_pos : 0 < X := hexp_pos.trans hmt
  set L : ℝ := Real.log X
  have hL_gt_one : 1 < L := by
    have h := Real.log_lt_log hexp_pos hmt
    rwa [Real.log_exp] at h
  have hL_pos : 0 < L := zero_lt_one.trans hL_gt_one
  set LL : ℝ := Real.log L
  have hLL_pos : 0 < LL := Real.log_pos hL_gt_one
  set n : ℕ := maxMinSupport m t
  set k : ℕ := n / m
  have hmn : m ≤ n := by
    obtain ⟨n₀, A, hrank, -, hilr⟩ :=
      exists_fullRowRank_integerLinearRank_eq_maxMinSupport hm ht
    rw [show n = integerLinearRank A from hilr.symm]
    exact rows_le_integerLinearRank_of_rank_eq hrank
  have hk : 1 ≤ k := Nat.div_pos hmn hm
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hn_lt : n < m * (k + 1) := by
    have hdiv := Nat.div_add_mod n m
    have hmod := Nat.mod_lt n hm
    calc
      n = m * k + n % m := hdiv.symm
      _ < m * k + m := by omega
      _ = m * (k + 1) := by ring
  have hn_real_le : (n : ℝ) ≤ (m : ℝ) * ((k : ℝ) + 1) := by
    exact_mod_cast hn_lt.le
  -- Deduce `k * (log k - 1) ≤ L` from `(k / e)^k ≤ ∏_{i=2}^k p_i` and the Hadamard support bound.
  have hpow_m : (((k : ℝ) / Real.exp 1) ^ k) ^ m ≤ X ^ m := by
    have hmono : primeSupportBound m (k * m) ≤ primeSupportBound m n :=
      primeSupportBound_mono_cols hm (Nat.le_mul_of_pos_left m hk) (Nat.div_mul_le_self n m)
    have hkm : (primeSupportBound m (k * m) : ℝ) =
        (∏ i ∈ Finset.Icc 2 k, (nthPrimeOne i : ℝ)) ^ m := by
      rw [primeSupportBound_mul hm hk, Finset.prod_pow]
      simp
    calc
      (((k : ℝ) / Real.exp 1) ^ k) ^ m ≤
          (∏ i ∈ Finset.Icc 2 k, (nthPrimeOne i : ℝ)) ^ m := by
        gcongr
        exact div_exp_one_pow_le_prod_nthPrimeOne k
      _ = (primeSupportBound m (k * m) : ℝ) := hkm.symm
      _ ≤ (primeSupportBound m n : ℝ) := by exact_mod_cast hmono
      _ ≤ X ^ m := primeSupportBound_maxMinSupport_le_sqrt_mul_pow ht
  have hpow_le_X : ((k : ℝ) / Real.exp 1) ^ k ≤ X := by
    by_contra! hgt
    exact hpow_m.not_gt (pow_lt_pow_left₀ hgt hX_pos.le (by omega))
  have hk_log : (k : ℝ) * (Real.log (k : ℝ) - 1) ≤ L := by
    have hlog := Real.log_le_log (by positivity) hpow_le_X
    rw [Real.log_pow, Real.log_div hk_pos.ne' hexp_pos.ne', Real.log_exp] at hlog
    exact hlog
  -- Split into bounded-regime `L ≤ e^2` and asymptotic regime `L > e^2`.
  rcases le_or_gt L (Real.exp 2) with hL_le | hL_gt
  · have hLL_le_two : LL ≤ 2 := by
      have h := Real.log_le_log hL_pos hL_le
      rwa [Real.log_exp] at h
    have hL_lt_nine : L < 9 := hL_le.trans_lt exp_two_lt_nine
    have hk_le_eight : k ≤ 8 := by
      by_contra! hk9
      have hk9_real : (9 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk9
      have hexp2_lt_k : Real.exp 2 < (k : ℝ) := exp_two_lt_nine.trans_le hk9_real
      have htwo_lt_logk : 2 < Real.log (k : ℝ) := by
        have h := Real.log_lt_log (Real.exp_pos 2) hexp2_lt_k
        rwa [Real.log_exp] at h
      nlinarith
    have hn_le_nine : (n : ℝ) ≤ 9 * (m : ℝ) := by
      have hk1 : (k : ℝ) + 1 ≤ 9 := by exact_mod_cast (show k + 1 ≤ 9 by omega)
      nlinarith
    have hnine_le : 9 * (m : ℝ) ≤ 18 * ((m : ℝ) * L / LL) := by
      rw [mul_div_assoc', le_div_iff₀ hLL_pos]
      have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      nlinarith
    exact hn_le_nine.trans hnine_le
  · have htwo_lt_LL : 2 < LL := by
      have h := Real.log_lt_log (Real.exp_pos 2) hL_gt
      rwa [Real.log_exp] at h
    have hlog2_lt_one : Real.log 2 < 1 := by
      have h := Real.log_lt_log zero_lt_two Real.exp_one_gt_two
      rwa [Real.log_exp] at h
    have hone_lt_log4 : 1 < Real.log 4 := by
      have hexp_lt_four : Real.exp 1 < 4 := Real.exp_one_lt_three.trans (by norm_num)
      have h := Real.log_lt_log hexp_pos hexp_lt_four
      rwa [Real.log_exp] at h
    have hlog_LL : Real.log LL < LL / 2 := by
      have hsub := log_le_sub_one_of_pos (by linarith : 0 < LL / 2)
      rw [Real.log_div hLL_pos.ne' two_ne_zero] at hsub
      linarith
    have hk_lt : (k : ℝ) < 4 * L / LL := by
      by_contra! hk_ge
      have h4L_pos : 0 < 4 * L / LL := by positivity
      have hlog_ge := Real.log_le_log h4L_pos hk_ge
      rw [Real.log_div (by positivity) hLL_pos.ne',
        Real.log_mul (by norm_num) hL_pos.ne'] at hlog_ge
      have hlogk_sub : LL / 2 < Real.log (k : ℝ) - 1 := by linarith
      have hprod_lt : (4 * L / LL) * (LL / 2) < (k : ℝ) * (Real.log (k : ℝ) - 1) := by
        calc
          (4 * L / LL) * (LL / 2) ≤ (k : ℝ) * (LL / 2) :=
            mul_le_mul_of_nonneg_right hk_ge (by positivity)
          _ < (k : ℝ) * (Real.log (k : ℝ) - 1) :=
            mul_lt_mul_of_pos_left hlogk_sub hk_pos
      have hprod_eq : (4 * L / LL) * (LL / 2) = 2 * L := by
        field_simp [hLL_pos.ne']
        ring
      linarith
    have hone_lt_div : 1 < L / LL := by
      have hLL_lt_L : LL < L := by linarith [log_le_sub_one_of_pos hL_pos]
      exact (one_lt_div hLL_pos).mpr hLL_lt_L
    have hk1_lt : (k : ℝ) + 1 < 5 * (L / LL) := by
      have h4 : 4 * L / LL = 4 * (L / LL) := mul_div_assoc 4 L LL
      linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hratio_pos : 0 < (m : ℝ) * L / LL := by positivity
    calc
      (n : ℝ) ≤ (m : ℝ) * ((k : ℝ) + 1) := hn_real_le
      _ ≤ (m : ℝ) * (5 * (L / LL)) := mul_le_mul_of_nonneg_left hk1_lt.le hm_pos.le
      _ = 5 * ((m : ℝ) * L / LL) := by ring
      _ ≤ 18 * ((m : ℝ) * L / LL) := by linarith

private lemma tendsto_sqrt_mul_atTop_prod :
    Filter.Tendsto (fun p : ℕ × ℕ ↦ Real.sqrt (p.1 : ℝ) * (p.2 : ℝ))
      (Filter.atTop ×ˢ Filter.atTop) Filter.atTop := by
  have hev : (fun p : ℕ × ℕ ↦ (p.2 : ℝ)) ≤ᶠ[Filter.atTop ×ˢ Filter.atTop]
      (fun p : ℕ × ℕ ↦ Real.sqrt (p.1 : ℝ) * (p.2 : ℝ)) := by
    filter_upwards [Filter.tendsto_fst.eventually (Filter.eventually_ge_atTop 1)] with p hp
    have h1 : (1 : ℝ) ≤ Real.sqrt (p.1 : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hp)
    nlinarith [Nat.cast_nonneg (α := ℝ) p.2]
  exact Filter.tendsto_atTop_mono' _ hev (tendsto_natCast_atTop_atTop.comp Filter.tendsto_snd)

private lemma tendsto_sqrt_mul_atTop_right {m : ℕ} (hm : 1 ≤ m) :
    Filter.Tendsto (fun t : ℕ ↦ Real.sqrt (m : ℝ) * (t : ℝ)) Filter.atTop Filter.atTop := by
  have h1 : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hm)
  exact Filter.tendsto_atTop_mono
    (fun t : ℕ ↦ by nlinarith [Nat.cast_nonneg (α := ℝ) t]) tendsto_natCast_atTop_atTop

/-- The pullback filter $\mathrm{comap}\,(p \mapsto \sqrt{p_1}\, p_2)\,\mathrm{atTop}$ on
$\mathbb{N} \times \mathbb{N}$ is nontrivial (`NeBot`). -/
theorem comap_sqrt_mul_atTop_neBot :
    Filter.NeBot
      (Filter.comap (fun p : ℕ × ℕ ↦ Real.sqrt (p.1 : ℝ) * (p.2 : ℝ)) Filter.atTop) :=
  Filter.NeBot.mono
    (inferInstance : Filter.NeBot ((Filter.atTop : Filter ℕ) ×ˢ (Filter.atTop : Filter ℕ)))
    tendsto_sqrt_mul_atTop_prod.le_comap

scoped instance :
    Filter.NeBot
      (Filter.comap (fun p : ℕ × ℕ ↦ Real.sqrt (p.1 : ℝ) * (p.2 : ℝ)) Filter.atTop) :=
  comap_sqrt_mul_atTop_neBot

/-- **Asymptotic upper bound on $h(m, t)$ as $\sqrt{m}\, t \to \infty$.** We have
$$h(m, t) = O\!\left(\frac{m \log(\sqrt{m}\, t)}{\log \log(\sqrt{m}\, t)}\right)$$
along the filter $\mathrm{comap}\,(p \mapsto \sqrt{p_1}\, p_2)\,\mathrm{atTop}$ on
$\mathbb{N} \times \mathbb{N}$. -/
theorem maxMinSupport_isBigO :
    (fun p : ℕ × ℕ ↦ (maxMinSupport p.1 p.2 : ℝ)) =O[
      Filter.comap (fun p : ℕ × ℕ ↦ Real.sqrt (p.1 : ℝ) * (p.2 : ℝ)) Filter.atTop]
    (fun p : ℕ × ℕ ↦
      (p.1 : ℝ) * Real.log (Real.sqrt (p.1 : ℝ) * (p.2 : ℝ)) /
        Real.log (Real.log (Real.sqrt (p.1 : ℝ) * (p.2 : ℝ)))) := by
  refine IsBigO.of_bound 18 ?_
  filter_upwards [Filter.preimage_mem_comap (Filter.Ici_mem_atTop (Real.exp 1 + 1))] with p hp
  have hmt : Real.exp 1 < Real.sqrt (p.1 : ℝ) * (p.2 : ℝ) := by
    change Real.exp 1 + 1 ≤ Real.sqrt (p.1 : ℝ) * (p.2 : ℝ) at hp
    linarith
  have hL_gt_one : 1 < Real.log (Real.sqrt (p.1 : ℝ) * (p.2 : ℝ)) := by
    have h := Real.log_lt_log (Real.exp_pos 1) hmt
    rwa [Real.log_exp] at h
  have hLL_pos : 0 < Real.log (Real.log (Real.sqrt (p.1 : ℝ) * (p.2 : ℝ))) :=
    Real.log_pos hL_gt_one
  have hrhs_nonneg :
      0 ≤ (p.1 : ℝ) * Real.log (Real.sqrt (p.1 : ℝ) * (p.2 : ℝ)) /
        Real.log (Real.log (Real.sqrt (p.1 : ℝ) * (p.2 : ℝ))) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg p.1) (zero_lt_one.trans hL_gt_one).le) hLL_pos.le
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrhs_nonneg]
  exact maxMinSupport_le_mul_log_div_log_log hmt

/-- Product-filter specialization of the asymptotic upper bound on $h(m, t)$ along
$\mathrm{atTop} \times^s \mathrm{atTop}$ on $\mathbb{N} \times \mathbb{N}$. -/
theorem maxMinSupport_isBigO_atTop_prod :
    (fun p : ℕ × ℕ ↦ (maxMinSupport p.1 p.2 : ℝ)) =O[Filter.atTop ×ˢ Filter.atTop]
    (fun p : ℕ × ℕ ↦
      (p.1 : ℝ) * Real.log (Real.sqrt (p.1 : ℝ) * (p.2 : ℝ)) /
        Real.log (Real.log (Real.sqrt (p.1 : ℝ) * (p.2 : ℝ)))) :=
  maxMinSupport_isBigO.mono tendsto_sqrt_mul_atTop_prod.le_comap

/-- Fixed-row specialization of the asymptotic upper bound on $h(m, t)$ for any $m \ge 1$ as
$t \to \infty$. -/
theorem maxMinSupport_isBigO_right {m : ℕ} (hm : 1 ≤ m) :
    (fun t : ℕ ↦ (maxMinSupport m t : ℝ)) =O[Filter.atTop]
    (fun t : ℕ ↦
      (m : ℝ) * Real.log (Real.sqrt (m : ℝ) * (t : ℝ)) /
        Real.log (Real.log (Real.sqrt (m : ℝ) * (t : ℝ)))) := by
  have htend :
      Filter.Tendsto (fun t : ℕ ↦ (m, t)) Filter.atTop
        (Filter.comap (fun p : ℕ × ℕ ↦ Real.sqrt (p.1 : ℝ) * (p.2 : ℝ)) Filter.atTop) :=
    Filter.tendsto_comap_iff.mpr (tendsto_sqrt_mul_atTop_right hm)
  exact maxMinSupport_isBigO.comp_tendsto htend

end AsymptoticUpperBound

/-! ### Concrete non-degenerate intended-domain sanity checks (`m = 2, k = 3`) -/

section SanityChecks

private lemma nthPrimeOne_three : nthPrimeOne 3 = 5 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, nthPrimeOne_succ, Nat.nth_prime_two_eq_five]

private lemma prod_Icc_two_three_nthPrimeOne :
    (∏ s ∈ Finset.Icc 2 3, nthPrimeOne s) = 15 := by
  have hIcc : Finset.Icc 2 3 = {2, 3} := by decide
  rw [hIcc, Finset.prod_pair (by decide), nthPrimeOne_two, nthPrimeOne_three]
  norm_num

/-- Exact entrywise supremum norm `‖tightMatrix 2 3‖ = 15` on the $2 \times 6$ prime-quotient
block matrix. -/
theorem norm_tightMatrix_two_three : ‖tightMatrix 2 3‖ = 15 := by
  rw [norm_tightMatrix (by decide) (by decide), ← Nat.cast_prod, prod_Icc_two_three_nthPrimeOne]
  norm_num

/-- Exact maximal subdeterminant `maxSubdet (tightMatrix 2 3) = 225` and matching prime-power bound
`primeSupportBound 2 6 = 225`. -/
theorem maxSubdet_tightMatrix_two_three :
    maxSubdet (tightMatrix 2 3) = 225 ∧ primeSupportBound 2 6 = 225 := by
  have hsub : maxSubdet (tightMatrix 2 3) = 225 := by
    rw [maxSubdet_tightMatrix (by decide), Finset.prod_pow, prod_Icc_two_three_nthPrimeOne]
    norm_num
  refine ⟨hsub, ?_⟩
  have hpsb := maxSubdet_tightMatrix_eq_primeSupportBound (m := 2) (k := 3) (by decide) (by decide)
  simpa [hsub] using hpsb.symm

/-- Exact evaluation `truncatedPrimeOmega 2 225 = 4` ($225 = 3^2 \cdot 5^2$). -/
theorem truncatedPrimeOmega_two_225 : truncatedPrimeOmega 2 225 = 4 := by
  let q : Fin 4 → ℕ := ![3, 3, 5, 5]
  have hprod : (∏ i : Fin 4, q i) = 225 := by decide
  have hprime : ∀ i : Fin 4, (q i).Prime := by
    intro i
    fin_cases i <;> decide
  have hmult : ∀ p : ℕ, (Finset.univ.filter fun i : Fin 4 ↦ q i = p).card ≤ 2 := by
    intro p
    by_cases hp3 : p = 3
    · subst hp3
      decide
    · by_cases hp5 : p = 5
      · subst hp5
        decide
      · have hempty : (Finset.univ.filter fun i : Fin 4 ↦ q i = p) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro i _
          fin_cases i <;> simp [q] <;> omega
        rw [hempty, Finset.card_empty]
        decide
  rw [← hprod, truncatedPrimeOmega_prod_primes_eq_card hprime hmult, Fintype.card_fin]

/-- Non-degenerate joint-inhabitation witness on `tightMatrix 2 3 : Matrix (Fin 2) (Fin (3 * 2)) ℤ`
($m = 2$, $k = 3$, $n = 6$, $t = 15$): simultaneously inhabits and verifies full row rank,
integral independence, unit minor greatest common divisor, exact integer linear rank $6$, exact
attainment of both the prime-power subdeterminant bound $225$ and the truncated prime
$\Omega$-function bound $2 + \Omega_2(225) = 6$ on an explicit nonsingular $2 \times 2$ minor,
nontrivial lower and Hadamard upper bounds $225 \le \mathrm{primeSupportBound}(2, h(2, 15)) \le
450$, and the explicit logarithmic upper bound at $(m, t) = (2, 15)$ where $e < 15\sqrt{2}$. -/
theorem tightMatrix_two_three_summary :
    (tightMatrix 2 3).rank = 2 ∧
      IsIntegrallyIndependentMatrix (tightMatrix 2 3) ∧
      (tightMatrix 2 3).minorGcd = 1 ∧
      ‖tightMatrix 2 3‖ = 15 ∧
      minSupportSize (tightMatrix 2 3) (tightTarget 2 3) = 6 ∧
      integerLinearRank (tightMatrix 2 3) = 6 ∧
      maxSubdet (tightMatrix 2 3) = 225 ∧
      primeSupportBound 2 6 = 225 ∧
      (∃ (τ : Finset (Fin (3 * 2))) (hτ : τ.card = 2),
        ((tightMatrix 2 3).submatrix id (τ.orderEmbOfFin hτ)).det = 225 ∧
          integerLinearRank (tightMatrix 2 3) =
            2 + truncatedPrimeOmega 2
              (((tightMatrix 2 3).submatrix id (τ.orderEmbOfFin hτ)).det.natAbs /
                (tightMatrix 2 3).minorGcd.natAbs)) ∧
      6 ≤ maxMinSupport 2 15 ∧
      (225 : ℝ) ≤ (primeSupportBound 2 (maxMinSupport 2 15) : ℝ) ∧
      (primeSupportBound 2 (maxMinSupport 2 15) : ℝ) ≤ 450 ∧
      Real.exp 1 < Real.sqrt (2 : ℝ) * (15 : ℝ) ∧
      (maxMinSupport 2 15 : ℝ) ≤
        18 * ((2 : ℝ) * Real.log (Real.sqrt (2 : ℝ) * (15 : ℝ)) /
          Real.log (Real.log (Real.sqrt (2 : ℝ) * (15 : ℝ)))) := by
  have hnorm : ‖tightMatrix 2 3‖ = (15 : ℝ) := norm_tightMatrix_two_three
  have hilr : integerLinearRank (tightMatrix 2 3) = 6 := integerLinearRank_tightMatrix 2 3
  have hmms_ge : 6 ≤ maxMinSupport 2 15 := by
    have hle := integerLinearRank_le_maxMinSupport (t := 15) hnorm.le
    rwa [hilr] at hle
  have hpsb_eq : primeSupportBound 2 6 = 225 := maxSubdet_tightMatrix_two_three.2
  have hminor :
      ∃ (τ : Finset (Fin (3 * 2))) (hτ : τ.card = 2),
        ((tightMatrix 2 3).submatrix id (τ.orderEmbOfFin hτ)).det = 225 ∧
          integerLinearRank (tightMatrix 2 3) =
            2 + truncatedPrimeOmega 2
              (((tightMatrix 2 3).submatrix id (τ.orderEmbOfFin hτ)).det.natAbs /
                (tightMatrix 2 3).minorGcd.natAbs) := by
    let d := tightDiagEmb 2 3 (fun _ ↦ ⟨0, by decide⟩)
    let τ : Finset (Fin (3 * 2)) := Finset.univ.map d
    have hτ : τ.card = 2 := by simp [τ]
    have hd_sm : StrictMono d := by
      intro a b hab
      rw [Fin.lt_def] at hab ⊢
      simp only [d, tightDiagEmb_apply, val_tightCol]
      omega
    have hemb : (τ.orderEmbOfFin hτ : Fin 2 → Fin (3 * 2)) = d :=
      ((τ.orderEmbOfFin hτ).strictMono.range_inj_of_wellFoundedLT hd_sm).mp (by
        rw [Finset.range_orderEmbOfFin]
        ext j
        simp [τ])
    have hdet : ((tightMatrix 2 3).submatrix id (τ.orderEmbOfFin hτ)).det = 225 := by
      rw [hemb, det_submatrix_tightDiagEmb]
      have herase : (Finset.Icc 1 3).erase 1 = Finset.Icc 2 3 := by decide
      simp only [Nat.zero_add, herase, ← Nat.cast_prod, prod_Icc_two_three_nthPrimeOne]
      norm_num
    refine ⟨τ, hτ, hdet, ?_⟩
    rw [hilr, hdet, minorGcd_tightMatrix (by decide)]
    change 6 = 2 + truncatedPrimeOmega 2 225
    rw [truncatedPrimeOmega_two_225]
  have hpsb_ge : (225 : ℝ) ≤ (primeSupportBound 2 (maxMinSupport 2 15) : ℝ) := by
    have hmono := primeSupportBound_mono_cols (m := 2) (n₁ := 6) (n₂ := maxMinSupport 2 15)
      (by decide) (by decide) hmms_ge
    rw [hpsb_eq] at hmono
    exact_mod_cast hmono
  have hpsb_le : (primeSupportBound 2 (maxMinSupport 2 15) : ℝ) ≤ 450 := by
    have hcor := primeSupportBound_maxMinSupport_le_sqrt_mul_pow (m := 2) (t := 15) (by decide)
    have hrhs : (Real.sqrt ((2 : ℕ) : ℝ) * ((15 : ℕ) : ℝ)) ^ 2 = 450 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      norm_num
    exact hcor.trans_eq hrhs
  have hexp_lt : Real.exp 1 < Real.sqrt (2 : ℝ) * (15 : ℝ) := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (2 : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith [Real.exp_one_lt_three]
  exact ⟨rank_tightMatrix (by decide),
    isIntegrallyIndependentMatrix_tightMatrix 2 3,
    minorGcd_tightMatrix (by decide),
    norm_tightMatrix_two_three,
    minSupportSize_tightMatrix_tightTarget 2 3,
    hilr,
    maxSubdet_tightMatrix_two_three.1,
    hpsb_eq,
    hminor,
    hmms_ge,
    hpsb_ge,
    hpsb_le,
    hexp_lt,
    maxMinSupport_le_mul_log_div_log_log (m := 2) (t := 15) (by simpa using hexp_lt)⟩

end SanityChecks

end Papers.arxiv_2307_08826
