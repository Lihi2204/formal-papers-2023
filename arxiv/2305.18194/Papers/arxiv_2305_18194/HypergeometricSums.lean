module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fridolin Melong, Mahouton Norbert
   Hounkonnou, "Multi-parameter Fermi-Dirac and Bose-Einstein Stochastic Distributions",
   arXiv:2305.18194 (v1), https://arxiv.org/abs/2305.18194. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.QCalculus.TwinNumber
import Papers.arxiv_2305_18194.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized Multivariate Hypergeometric Sums (Section 2)

This module formalizes Section 2 of `arXiv:2305.18194v1`, proving the sound $(p, q)$-hypergeometric
sum identities; formal disproofs of the refuted claims live in `HypergeometricRefutations`.

## Sound Identities Proved

- `qBinom_cauchy_vandermonde`, `pq_cauchy_vandermonde`: the one-parameter and $(p, q)$
  Chu--Vandermonde identities.
- `qBinom_multiset_vandermonde`, `pq_multiset_vandermonde`: the multiset Chu--Vandermonde
  identities (repairing the Section 4.1 Cauchy identity at `main.tex:1052`).
- `qBinom_eq_sum_binary_desc`, `qBinom_band_sum_eq`, `pq_hs1_band_repaired`: the binary Hamming
  weight and sharp band sum identities ($n - 1 \le \sum_{j=1}^k r_j \le n$).
- `charalambides_hs2`, `pq_hs2_repaired`: Charalambides' ($p = 1$) Eq. (6) identity and its
  repaired twin-basic $(p, q)$ form with $\tau_1^{k n}$ normalization.
- `pq_hsa_repaired`, `pq_hsb_repaired`: repaired multivariate $\mathcal{R}(p, q)$-Cauchy
  identities (requiring $\sum r_j = n$ when $\sum m_j = k + 1$ in Eq. (8) and replacing
  $(m_j - 1)$ by $m_j$ when $\sum m_j = k$ in Eq. (11)).

## Formal Disproofs (in `HypergeometricRefutations`)

The corresponding standard-Lean-axioms disproofs (`refute_prop_2_1_hs1`,
`refute_prop_2_1_hs1_js`, `refute_prop_2_1_hs2`, `refute_thm_2_2_hsa`, `refute_thm_2_2_hsa_js`,
`refute_thm_2_2_hsb`, `refute_remark_2_3_a_*`, and `refute_cauchy_l1052`) are placed in
`Papers.arxiv_2305_18194.HypergeometricRefutations`.
-/

namespace Papers.arxiv_2305_18194

section AuxiliarySums

/-- Sum of entries of a binary tuple `x : Fin k → Fin 2`. -/
@[expose] public def binarySum {k : ℕ} (x : Fin k → Fin 2) : ℕ :=
  ∑ j : Fin k, (x j : ℕ)

public lemma binarySum_def {k : ℕ} (x : Fin k → Fin 2) :
    binarySum x = ∑ j : Fin k, (x j : ℕ) :=
  rfl

/-- 1-based ascending weighted index sum $\sum_{j=1}^k j x_j$. -/
@[expose] public def weightedAscSum {k : ℕ} (x : Fin k → ℕ) : ℕ :=
  ∑ j : Fin k, (j.1 + 1) * x j

public lemma weightedAscSum_def {k : ℕ} (x : Fin k → ℕ) :
    weightedAscSum x = ∑ j : Fin k, (j.1 + 1) * x j :=
  rfl

/-- Reversed weighted index sum $\sum_{j=1}^k (k - j + 1) x_j$ (for 1-based $j \in \{1,\dots,k\}$,
using 0-based `j : Fin k`, $k - (j.1 + 1) + 1 = k - j.1$). -/
@[expose] public def weightedDescSum {k : ℕ} (x : Fin k → ℕ) : ℕ :=
  ∑ j : Fin k, (k - j.1) * x j

public lemma weightedDescSum_def {k : ℕ} (x : Fin k → ℕ) :
    weightedDescSum x = ∑ j : Fin k, (k - j.1) * x j :=
  rfl

/-- Partial prefix sums $s_j = \sum_{i=1}^j a_i$ for `a : Fin ν → ℕ` at index `j : Fin ν`. -/
@[expose] public def prefixSum {ν : ℕ} (a : Fin ν → ℕ) (j : Fin ν) : ℕ :=
  ∑ i : Fin ν, if i ≤ j then a i else 0

public lemma prefixSum_def {ν : ℕ} (a : Fin ν → ℕ) (j : Fin ν) :
    prefixSum a j = ∑ i : Fin ν, if i ≤ j then a i else 0 :=
  rfl

@[simp]
public lemma binarySum_zero (x : Fin 0 → Fin 2) : binarySum x = 0 := by
  simp [binarySum]

@[simp]
public lemma weightedAscSum_zero (x : Fin 0 → ℕ) : weightedAscSum x = 0 := by
  simp [weightedAscSum]

@[simp]
public lemma weightedDescSum_zero (x : Fin 0 → ℕ) : weightedDescSum x = 0 := by
  simp [weightedDescSum]

public lemma binarySum_cons {k : ℕ} (hd : Fin 2) (tl : Fin k → Fin 2) :
    binarySum (Fin.cons hd tl) = (hd : ℕ) + binarySum tl := by
  simp [binarySum, Fin.sum_univ_succ]

public lemma weightedAscSum_snoc {k : ℕ} (init : Fin k → ℕ) (last : ℕ) :
    weightedAscSum (Fin.snoc init last) = weightedAscSum init + (k + 1) * last := by
  simp only [weightedAscSum, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
    Fin.val_castSucc, Fin.val_last]

public lemma weightedDescSum_cons {k : ℕ} (hd : ℕ) (tl : Fin k → ℕ) :
    weightedDescSum (Fin.cons hd tl) = (k + 1) * hd + weightedDescSum tl := by
  simp only [weightedDescSum, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero,
    Fin.val_succ, Nat.sub_zero, Nat.succ_sub_succ_eq_sub]

public lemma binarySum_snoc {k : ℕ} (init : Fin k → Fin 2) (last : Fin 2) :
    binarySum (Fin.snoc init last) = binarySum init + (last : ℕ) := by
  simp [binarySum, Fin.sum_univ_castSucc]

public lemma weightedDescSum_snoc {k : ℕ} (init : Fin k → ℕ) (last : ℕ) :
    weightedDescSum (Fin.snoc init last) =
      weightedDescSum init + (∑ j : Fin k, init j) + last := by
  simp only [weightedDescSum, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
    Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel_left, one_mul]
  have hsum :
      (∑ x : Fin k, (k + 1 - x.1) * init x) =
        (∑ j : Fin k, (k - j.1) * init j) + ∑ j : Fin k, init j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hk : k + 1 - j.1 = (k - j.1) + 1 := by omega
    rw [hk, add_mul, one_mul]
  rw [hsum]

public lemma weightedDescSum_binary_snoc {k : ℕ} (init : Fin k → Fin 2) (last : Fin 2) :
    weightedDescSum (fun j : Fin (k + 1) ↦
        (Fin.snoc (α := fun _ ↦ Fin 2) init last j : ℕ)) =
      weightedDescSum (fun j ↦ (init j : ℕ)) + binarySum (Fin.snoc init last) := by
  have hfun : (fun j : Fin (k + 1) ↦
      (Fin.snoc (α := fun _ ↦ Fin 2) init last j : ℕ)) =
      Fin.snoc (fun j : Fin k ↦ (init j : ℕ)) (last : ℕ) := by
    ext j
    refine Fin.lastCases ?_ ?_ j
    · simp
    · intro i; simp
  rw [hfun, weightedDescSum_snoc, binarySum_snoc, binarySum, add_assoc]

public lemma weightedDescSum_ge_triangular {k : ℕ} (x : Fin k → Fin 2) :
    (binarySum x * (binarySum x + 1)) / 2 ≤ weightedDescSum (fun j ↦ (x j : ℕ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hx : x = Fin.snoc (Fin.init x) (x (Fin.last k)) := (Fin.snoc_init_self x).symm
    rw [hx, weightedDescSum_binary_snoc, binarySum_snoc]
    have ih' := ih (Fin.init x)
    set n := binarySum (Fin.init x)
    set last := x (Fin.last k)
    have htri : ∀ a : ℕ, (a + (last : ℕ)) * (a + (last : ℕ) + 1) / 2 ≤
        a * (a + 1) / 2 + (a + (last : ℕ)) := by
      intro a
      rcases Nat.lt_or_ge (last : ℕ) 1 with h0 | h1
      · have hv : (last : ℕ) = 0 := by omega
        simp [hv]
      · have hv : (last : ℕ) = 1 := by omega
        rw [hv]
        have hdiv : (a + 1) * (a + 1 + 1) / 2 = a * (a + 1) / 2 + (a + 1) := by
          have heq : (a + 1) * (a + 1 + 1) = a * (a + 1) + 2 * (a + 1) := by ring
          rw [heq, Nat.add_mul_div_left _ _ (by decide)]
        omega
    exact (htri n).trans (Nat.add_le_add_right ih' _)

public lemma weightedAscSum_rev {k : ℕ} (x : Fin k → ℕ) :
    weightedAscSum (fun j ↦ x (Fin.rev j)) = weightedDescSum x := by
  simp only [weightedAscSum, weightedDescSum]
  refine Fintype.sum_equiv (Fin.revPerm) _ _ fun j ↦ ?_
  simp only [Fin.revPerm_apply, Fin.val_rev]
  have hj : j.1 + 1 ≤ k := j.2
  have hsub : k - (k - (j.1 + 1)) = j.1 + 1 := by omega
  rw [hsub]

public lemma binarySum_rev {k : ℕ} (x : Fin k → Fin 2) :
    binarySum (fun j ↦ x (Fin.rev j)) = binarySum x := by
  simp only [binarySum]
  exact Fintype.sum_equiv (Fin.revPerm) _ _ fun _ ↦ rfl

@[simp]
public lemma prefixSum_zero {ν : ℕ} (a : Fin (ν + 1) → ℕ) :
    prefixSum a 0 = a 0 := by
  simp [prefixSum]

public lemma prefixSum_succ {ν : ℕ} (a : Fin (ν + 1) → ℕ) (j : Fin ν) :
    prefixSum a j.succ = a 0 + prefixSum (Fin.tail a) j := by
  simp only [prefixSum, Fin.sum_univ_succ, Fin.zero_le, ↓reduceIte, Fin.succ_le_succ_iff,
    Fin.tail]

public lemma prefixSum_le_total {ν : ℕ} (a : Fin ν → ℕ) (j : Fin ν) :
    prefixSum a j ≤ ∑ i : Fin ν, a i := by
  unfold prefixSum
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs <;> omega

end AuxiliarySums

section CauchyVandermondeAndMultiset

/-- One-parameter $q$-Chu--Vandermonde identity:
$\binom{m + k}{n}_q = \sum_{r=0}^n q^{(m - r)(n - r)} \binom{m}{r}_q \binom{k}{n - r}_q$
for all $m, k, n \in \mathbb{N}$. -/
public theorem qBinom_cauchy_vandermonde (q : ℝ) :
    ∀ m k n : ℕ,
      QAnalogue.qBinom q (m + k) n =
        ∑ r ∈ Finset.range (n + 1),
          q ^ ((m - r) * (n - r)) * QAnalogue.qBinom q m r * QAnalogue.qBinom q k (n - r)
  | 0, k, n => by
    rw [zero_add, Finset.sum_range_succ']
    simp only [Nat.sub_zero, QAnalogue.qBinom_zero_right, zero_mul, pow_zero, one_mul]
    have hrest :
        ∑ r ∈ Finset.range n,
          q ^ ((0 - (r + 1)) * (n - (r + 1))) * QAnalogue.qBinom q 0 (r + 1) *
            QAnalogue.qBinom q k (n - (r + 1)) = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      simp
    rw [hrest, zero_add]
  | m + 1, k, 0 => by simp
  | m + 1, k, n + 1 => by
    have ih1 := qBinom_cauchy_vandermonde q m k (n + 1)
    have ih2 := qBinom_cauchy_vandermonde q m k n
    rw [Nat.succ_add, QAnalogue.qBinom_succ_succ, ih1, ih2, Finset.mul_sum]
    rw [Finset.sum_range_succ' (fun r ↦
      q ^ ((m + 1 - r) * (n + 1 - r)) * QAnalogue.qBinom q (m + 1) r *
        QAnalogue.qBinom q k (n + 1 - r)) (n + 1)]
    have hfirst_split := Finset.sum_range_succ' (fun r ↦
      q ^ (n + 1) * (q ^ ((m - r) * (n + 1 - r)) * QAnalogue.qBinom q m r *
        QAnalogue.qBinom q k (n + 1 - r))) (n + 1)
    rw [hfirst_split]
    clear hfirst_split ih1 ih2
    simp only [Nat.sub_zero, QAnalogue.qBinom_zero_right, mul_one,
      Nat.succ_sub_succ_eq_sub, QAnalogue.qBinom_succ_succ]
    have hhead :
        q ^ (n + 1) * (q ^ (m * (n + 1)) * QAnalogue.qBinom q k (n + 1)) =
          q ^ ((m + 1) * (n + 1)) * QAnalogue.qBinom q k (n + 1) := by
      rw [← mul_assoc, ← pow_add]
      congr 2
      ring
    have htail :
        (∑ x ∈ Finset.range (n + 1),
          q ^ (n + 1) *
            (q ^ ((m - (x + 1)) * (n - x)) * QAnalogue.qBinom q m (x + 1) *
              QAnalogue.qBinom q k (n - x))) +
          ∑ x ∈ Finset.range (n + 1),
            q ^ ((m - x) * (n - x)) * QAnalogue.qBinom q m x * QAnalogue.qBinom q k (n - x) =
        ∑ r ∈ Finset.range (n + 1),
          q ^ ((m - r) * (n - r)) *
            (q ^ (r + 1) * QAnalogue.qBinom q m (r + 1) + QAnalogue.qBinom q m r) *
            QAnalogue.qBinom q k (n - r) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrle : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rcases le_or_gt (r + 1) m with hrm | hmr
      · have hle_rm : r ≤ m := by omega
        have hexp :
            (n + 1) + (m - (r + 1)) * (n - r) = (m - r) * (n - r) + (r + 1) := by
          zify [hrle, hrm, hle_rm]
          ring
        calc
          q ^ (n + 1) *
              (q ^ ((m - (r + 1)) * (n - r)) * QAnalogue.qBinom q m (r + 1) *
                QAnalogue.qBinom q k (n - r)) +
            q ^ ((m - r) * (n - r)) * QAnalogue.qBinom q m r * QAnalogue.qBinom q k (n - r)
            = q ^ ((n + 1) + (m - (r + 1)) * (n - r)) *
                QAnalogue.qBinom q m (r + 1) * QAnalogue.qBinom q k (n - r) +
              q ^ ((m - r) * (n - r)) * QAnalogue.qBinom q m r *
                QAnalogue.qBinom q k (n - r) := by rw [pow_add]; ring
          _ = q ^ ((m - r) * (n - r) + (r + 1)) *
                QAnalogue.qBinom q m (r + 1) * QAnalogue.qBinom q k (n - r) +
              q ^ ((m - r) * (n - r)) * QAnalogue.qBinom q m r *
                QAnalogue.qBinom q k (n - r) := by rw [hexp]
          _ = q ^ ((m - r) * (n - r)) *
                (q ^ (r + 1) * QAnalogue.qBinom q m (r + 1) + QAnalogue.qBinom q m r) *
                QAnalogue.qBinom q k (n - r) := by rw [pow_add]; ring
      · rw [QAnalogue.qBinom_eq_zero_of_lt q hmr]
        ring
    calc
      (∑ x ∈ Finset.range (n + 1),
          q ^ (n + 1) * (q ^ ((m - (x + 1)) * (n - x)) * QAnalogue.qBinom q m (x + 1) *
            QAnalogue.qBinom q k (n - x))) +
          q ^ (n + 1) * (q ^ (m * (n + 1)) * QAnalogue.qBinom q k (n + 1)) +
          ∑ r ∈ Finset.range (n + 1),
            q ^ ((m - r) * (n - r)) * QAnalogue.qBinom q m r * QAnalogue.qBinom q k (n - r)
        = ((∑ x ∈ Finset.range (n + 1),
              q ^ (n + 1) * (q ^ ((m - (x + 1)) * (n - x)) * QAnalogue.qBinom q m (x + 1) *
                QAnalogue.qBinom q k (n - x))) +
            ∑ r ∈ Finset.range (n + 1),
              q ^ ((m - r) * (n - r)) * QAnalogue.qBinom q m r * QAnalogue.qBinom q k (n - r)) +
            q ^ (n + 1) * (q ^ (m * (n + 1)) * QAnalogue.qBinom q k (n + 1)) := by ring
      _ = (∑ r ∈ Finset.range (n + 1),
            q ^ ((m - r) * (n - r)) *
              (q ^ (r + 1) * QAnalogue.qBinom q m (r + 1) + QAnalogue.qBinom q m r) *
              QAnalogue.qBinom q k (n - r)) +
            q ^ ((m + 1) * (n + 1)) * QAnalogue.qBinom q k (n + 1) := by rw [htail, hhead]

/-- Alternate reflected form of one-parameter $q$-Chu--Vandermonde:
$\binom{m + k}{n}_q = \sum_{r=0}^n q^{r (k - (n - r))} \binom{m}{r}_q \binom{k}{n - r}_q$. -/
public theorem qBinom_cauchy_vandermonde' (q : ℝ) (m k n : ℕ) :
    QAnalogue.qBinom q (m + k) n =
      ∑ r ∈ Finset.range (n + 1),
        q ^ (r * (k - (n - r))) * QAnalogue.qBinom q m r * QAnalogue.qBinom q k (n - r) := by
  rw [add_comm m k, qBinom_cauchy_vandermonde q k m n, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrle : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hsub1 : n + 1 - 1 - r = n - r := by omega
  have hsub2 : n - (n - r) = r := Nat.sub_sub_self hrle
  rw [hsub1, hsub2]
  ring

/-- Twin-basic $(p, q)$-Chu--Vandermonde identity (for $p \ne 0$):
$\binom{m + k}{n}_{p, q} = \sum_{r=0}^n p^{(m - r)(n - r)} q^{r (k - (n - r))}
\binom{m}{r}_{p, q} \binom{k}{n - r}_{p, q}$. -/
public theorem pq_cauchy_vandermonde {p : ℝ} (hp : p ≠ 0) (q : ℝ) (m k n : ℕ) :
    QCalculus.pqBinom p q (m + k) n =
      ∑ r ∈ Finset.range (n + 1),
        p ^ ((m - r) * (n - r)) * q ^ (r * (k - (n - r))) * QCalculus.pqBinom p q m r *
          QCalculus.pqBinom p q k (n - r) := by
  rw [pqBinom_eq_pow_mul_qBinom hp q, qBinom_eq_qAnalogue_qBinom, qBinom_cauchy_vandermonde',
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrle : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [pqBinom_eq_pow_mul_qBinom hp q m r, pqBinom_eq_pow_mul_qBinom hp q k (n - r),
    qBinom_eq_qAnalogue_qBinom, qBinom_eq_qAnalogue_qBinom]
  rcases le_or_gt r m with hrm | hmr
  · rcases le_or_gt (n - r) k with hnk | hkn
    · have htot :
          n * (m + k - n) =
            (m - r) * (n - r) + r * (m - r) + (n - r) * (k - (n - r)) +
              r * (k - (n - r)) := by
        zify [hrle, hrm, hnk, show n ≤ m + k by omega]
        ring
      have hdiv : (q / p) ^ (r * (k - (n - r))) =
          q ^ (r * (k - (n - r))) / p ^ (r * (k - (n - r))) := div_pow q p _
      have hp0 : p ^ (r * (k - (n - r))) ≠ 0 := pow_ne_zero _ hp
      calc
        p ^ (n * (m + k - n)) *
            ((q / p) ^ (r * (k - (n - r))) * QAnalogue.qBinom (q / p) m r *
              QAnalogue.qBinom (q / p) k (n - r))
          = (p ^ (n * (m + k - n)) / p ^ (r * (k - (n - r)))) *
              (q ^ (r * (k - (n - r))) * QAnalogue.qBinom (q / p) m r *
                QAnalogue.qBinom (q / p) k (n - r)) := by rw [hdiv]; ring
        _ = p ^ ((m - r) * (n - r) + r * (m - r) + (n - r) * (k - (n - r))) *
              (q ^ (r * (k - (n - r))) * QAnalogue.qBinom (q / p) m r *
                QAnalogue.qBinom (q / p) k (n - r)) := by
            congr 1
            rw [htot, pow_add _ _ (r * (k - (n - r))), mul_div_cancel_right₀ _ hp0]
        _ = p ^ ((m - r) * (n - r)) * q ^ (r * (k - (n - r))) *
              (p ^ (r * (m - r)) * QAnalogue.qBinom (q / p) m r) *
              (p ^ ((n - r) * (k - (n - r))) * QAnalogue.qBinom (q / p) k (n - r)) := by
            rw [pow_add, pow_add]; ring
    · simp [QAnalogue.qBinom_eq_zero_of_lt (q / p) hkn]
  · simp [QAnalogue.qBinom_eq_zero_of_lt (q / p) hmr]

/-- Alternate symmetric form of $(p, q)$-Chu--Vandermonde (for $p \ne 0$):
$\binom{m + k}{n}_{p, q} = \sum_{r=0}^n p^{r (k - (n - r))} q^{(m - r)(n - r)}
\binom{m}{r}_{p, q} \binom{k}{n - r}_{p, q}$. -/
public theorem pq_cauchy_vandermonde' {p : ℝ} (hp : p ≠ 0) (q : ℝ) (m k n : ℕ) :
    QCalculus.pqBinom p q (m + k) n =
      ∑ r ∈ Finset.range (n + 1),
        p ^ (r * (k - (n - r))) * q ^ ((m - r) * (n - r)) * QCalculus.pqBinom p q m r *
          QCalculus.pqBinom p q k (n - r) := by
  rw [add_comm m k, pq_cauchy_vandermonde hp q k m n, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrle : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hsub1 : n + 1 - 1 - r = n - r := by omega
  have hsub2 : n - (n - r) = r := Nat.sub_sub_self hrle
  rw [hsub1, hsub2]
  ring

/-- Auxiliary base case $A = 1$ for multiset $q$-Vandermonde:
$\binom{B + n}{n}_q = \sum_{r=0}^n q^{B r} \binom{B + n - r - 1}{n - r}_q$. -/
private theorem qBinom_multiset_vandermonde_one (q : ℝ) (B : ℕ) (hB : 1 ≤ B) :
    ∀ n : ℕ,
      QAnalogue.qBinom q (B + n) n =
        ∑ r ∈ Finset.range (n + 1),
          q ^ (B * r) * QAnalogue.qBinom q (B + (n - r) - 1) (n - r)
  | 0 => by simp
  | n + 1 => by
    have ih := qBinom_multiset_vandermonde_one q B hB n
    have hsucc : B + (n + 1) = (B + n) + 1 := by omega
    rw [hsucc, QAnalogue.qBinom_succ_succ', ih, Finset.mul_sum,
      Finset.sum_range_succ' (fun r ↦
        q ^ (B * r) * QAnalogue.qBinom q (B + (n + 1 - r) - 1) (n + 1 - r)) (n + 1)]
    have hsub1 : B + n - n = B := by omega
    have h0 : B + (n + 1 - 0) - 1 = B + n := by omega
    rw [hsub1, h0, mul_zero, pow_zero, one_mul, Nat.sub_zero, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Nat.succ_sub_succ_eq_sub, mul_add, mul_one, pow_add]
    ring

/-- One-parameter multiset $q$-Chu--Vandermonde identity (for $A, B \ge 1$):
$\binom{A + B - 1 + n}{n}_q =
\sum_{r=0}^n q^{B r} \binom{A + r - 1}{r}_q \binom{B + n - r - 1}{n - r}_q$. -/
public theorem qBinom_multiset_vandermonde (q : ℝ) :
    ∀ k A B n : ℕ, k = A + n → 1 ≤ A → 1 ≤ B →
      QAnalogue.qBinom q (A + B - 1 + n) n =
        ∑ r ∈ Finset.range (n + 1),
          q ^ (B * r) * QAnalogue.qBinom q (A + r - 1) r *
            QAnalogue.qBinom q (B + (n - r) - 1) (n - r)
  | _, 0, _, _, _, hA, _ => absurd hA (by omega)
  | _, 1, B, n, _, _, hB => by
    simpa [Nat.add_sub_cancel_left] using qBinom_multiset_vandermonde_one q B hB n
  | _, A + 2, B, 0, _, _, _ => by simp
  | k + 1, A + 2, B, n + 1, hk, _, hB => by
    have ih1 := qBinom_multiset_vandermonde q k (A + 1) B (n + 1) (by omega) (by omega) hB
    have ih2 := qBinom_multiset_vandermonde q k (A + 2) B n (by omega) (by omega) hB
    have hM : A + 2 + B - 1 + (n + 1) = (A + 1 + B - 1 + (n + 1)) + 1 := by omega
    have hM2 : A + 1 + B - 1 + (n + 1) = A + 2 + B - 1 + n := by omega
    have hexp_diff : A + 1 + B - 1 + (n + 1) - n = A + 1 + B := by omega
    rw [hM, QAnalogue.qBinom_succ_succ', hexp_diff, ih1, hM2, ih2, Finset.mul_sum]
    have hsplit :
        ∑ r ∈ Finset.range (n + 2),
          q ^ (B * r) * QAnalogue.qBinom q (A + 2 + r - 1) r *
            QAnalogue.qBinom q (B + (n + 1 - r) - 1) (n + 1 - r) =
          QAnalogue.qBinom q (B + n) (n + 1) +
            ∑ r ∈ Finset.range (n + 1),
              q ^ (B * (r + 1)) * QAnalogue.qBinom q (A + 2 + (r + 1) - 1) (r + 1) *
                QAnalogue.qBinom q (B + (n - r) - 1) (n - r) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, mul_zero, pow_zero, one_mul,
        QAnalogue.qBinom_zero_right, mul_one, Nat.succ_sub_succ_eq_sub]
      have hBn : B + (n + 1) - 1 = B + n := by omega
      rw [hBn, add_comm]
    rw [hsplit]
    have hlhs_split :
        ∑ r ∈ Finset.range (n + 2),
          q ^ (B * r) * QAnalogue.qBinom q (A + 1 + r - 1) r *
            QAnalogue.qBinom q (B + (n + 1 - r) - 1) (n + 1 - r) =
          QAnalogue.qBinom q (B + n) (n + 1) +
            ∑ r ∈ Finset.range (n + 1),
              q ^ (B * (r + 1)) * QAnalogue.qBinom q (A + 1 + (r + 1) - 1) (r + 1) *
                QAnalogue.qBinom q (B + (n - r) - 1) (n - r) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, mul_zero, pow_zero, one_mul,
        QAnalogue.qBinom_zero_right, mul_one, Nat.succ_sub_succ_eq_sub]
      have hBn : B + (n + 1) - 1 = B + n := by omega
      rw [hBn, add_comm]
    rw [hlhs_split, add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hstep1 : A + 2 + (r + 1) - 1 = (A + 1 + (r + 1) - 1) + 1 := by omega
    have hstep2 : (A + 1 + (r + 1) - 1) - r = A + 1 := by omega
    have hstep3 : A + 2 + r - 1 = A + 1 + (r + 1) - 1 := by omega
    rw [hstep1, QAnalogue.qBinom_succ_succ', hstep2, ← hstep3]
    have hpow1 : q ^ (A + 1 + B) * (q ^ (B * r) * QAnalogue.qBinom q (A + 2 + r - 1) r *
        QAnalogue.qBinom q (B + (n - r) - 1) (n - r)) =
        q ^ (B * (r + 1)) * (q ^ (A + 1) * QAnalogue.qBinom q (A + 2 + r - 1) r) *
          QAnalogue.qBinom q (B + (n - r) - 1) (n - r) := by
      have hmul : B * (r + 1) = B * r + B := by ring
      rw [hmul, pow_add, pow_add]
      ring
    rw [hpow1]
    ring

/-- Twin-basic $(p, q)$-multiset Chu--Vandermonde identity (for $p \ne 0$ and $A, B \ge 1$,
repairing the Cauchy formula at `main.tex:1052`):
$\binom{A + B - 1 + n}{n}_{p, q} =
\sum_{r=0}^n p^{(n - r) A} q^{B r} \binom{A + r - 1}{r}_{p, q}
\binom{B + n - r - 1}{n - r}_{p, q}$. -/
public theorem pq_multiset_vandermonde {p : ℝ} (hp : p ≠ 0) (q : ℝ) {A B : ℕ}
    (hA : 1 ≤ A) (hB : 1 ≤ B) (n : ℕ) :
    QCalculus.pqBinom p q (A + B - 1 + n) n =
      ∑ r ∈ Finset.range (n + 1),
        p ^ ((n - r) * A) * q ^ (B * r) * QCalculus.pqBinom p q (A + r - 1) r *
          QCalculus.pqBinom p q (B + (n - r) - 1) (n - r) := by
  rw [pqBinom_eq_pow_mul_qBinom hp q, qBinom_eq_qAnalogue_qBinom,
    qBinom_multiset_vandermonde (q / p) (A + n) A B n rfl hA hB, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrle : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [pqBinom_eq_pow_mul_qBinom hp q (A + r - 1) r,
    pqBinom_eq_pow_mul_qBinom hp q (B + (n - r) - 1) (n - r),
    qBinom_eq_qAnalogue_qBinom, qBinom_eq_qAnalogue_qBinom]
  have h1 : A + B - 1 + n - n = A + B - 1 := by omega
  have h2 : A + r - 1 - r = A - 1 := by omega
  have h3 : B + (n - r) - 1 - (n - r) = B - 1 := by omega
  have hAB : 1 ≤ A + B := by omega
  have hexp : n * (A + B - 1) = (n - r) * A + r * (A - 1) + (n - r) * (B - 1) + B * r := by
    zify [hrle, hA, hB, hAB]
    ring
  have hdiv : (q / p) ^ (B * r) = q ^ (B * r) / p ^ (B * r) := div_pow q p _
  have hp0 : p ^ (B * r) ≠ 0 := pow_ne_zero _ hp
  rw [h1, h2, h3]
  calc
    p ^ (n * (A + B - 1)) *
        ((q / p) ^ (B * r) * QAnalogue.qBinom (q / p) (A + r - 1) r *
          QAnalogue.qBinom (q / p) (B + (n - r) - 1) (n - r))
      = (p ^ (n * (A + B - 1)) / p ^ (B * r)) *
          (q ^ (B * r) * QAnalogue.qBinom (q / p) (A + r - 1) r *
            QAnalogue.qBinom (q / p) (B + (n - r) - 1) (n - r)) := by rw [hdiv]; ring
    _ = p ^ ((n - r) * A + r * (A - 1) + (n - r) * (B - 1)) *
          (q ^ (B * r) * QAnalogue.qBinom (q / p) (A + r - 1) r *
            QAnalogue.qBinom (q / p) (B + (n - r) - 1) (n - r)) := by
        congr 1
        rw [hexp, pow_add _ _ (B * r), mul_div_cancel_right₀ _ hp0]
    _ = p ^ ((n - r) * A) * q ^ (B * r) *
          (p ^ (r * (A - 1)) * QAnalogue.qBinom (q / p) (A + r - 1) r) *
          (p ^ ((n - r) * (B - 1)) * QAnalogue.qBinom (q / p) (B + (n - r) - 1) (n - r)) := by
        rw [pow_add, pow_add]; ring

end CauchyVandermondeAndMultiset

section SoundProp21AndThm22Repairs

private lemma sum_fin_univ_cons {k : ℕ} {α : Type*} [AddCommMonoid α]
    (f : (Fin (k + 1) → Fin 2) → α) :
    (∑ x : Fin (k + 1) → Fin 2, f x) =
      (∑ tl : Fin k → Fin 2, f (Fin.cons 0 tl)) +
        ∑ tl : Fin k → Fin 2, f (Fin.cons 1 tl) := by
  rw [← (Fin.consEquiv (fun _ : Fin (k + 1) ↦ Fin 2)).sum_comp]
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  rfl

private lemma sum_fin_univ_snoc {k : ℕ} {α : Type*} [AddCommMonoid α]
    (f : (Fin (k + 1) → Fin 2) → α) :
    (∑ x : Fin (k + 1) → Fin 2, f x) =
      (∑ init : Fin k → Fin 2, f (Fin.snoc init 0)) +
        ∑ init : Fin k → Fin 2, f (Fin.snoc init 1) := by
  rw [← (Fin.snocEquiv (fun _ : Fin (k + 1) ↦ Fin 2)).sum_comp]
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  rfl

/-- Exact combinatorial $q$-binomial sum over fixed Hamming weight:
$\binom{m}{n}_q = \sum_{x \in \{0, 1\}^m, \, \sum_{j=1}^m x_j = n}
q^{\sum_{j=1}^m (m - j + 1) x_j - \frac{n(n+1)}{2}}$. -/
public theorem qBinom_eq_sum_binary_desc (q : ℝ) :
    ∀ k n : ℕ,
      QAnalogue.qBinom q k n =
        ∑ x : Fin k → Fin 2 with binarySum x = n,
          q ^ (weightedDescSum (fun j ↦ (x j : ℕ)) - (n * (n + 1)) / 2)
  | 0, 0 => by
    simp only [QAnalogue.qBinom_zero_right]
    rw [Finset.filter_true_of_mem (fun x _ ↦ binarySum_zero x)]
    rw [Fintype.sum_unique]
    simp
  | 0, n + 1 => by
    simp only [QAnalogue.qBinom_zero_left_succ]
    symm
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, binarySum_zero] at hx
    omega
  | k + 1, 0 => by
    simp only [QAnalogue.qBinom_zero_right]
    have hzero :
        Finset.univ.filter (fun x : Fin (k + 1) → Fin 2 ↦ binarySum x = 0) =
          {fun _ ↦ 0} := by
      ext x
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Finset.mem_singleton, binarySum]
      constructor
      · intro hx
        ext j
        exact Finset.sum_eq_zero_iff.mp hx j (Finset.mem_univ j)
      · rintro rfl
        simp
    rw [hzero, Finset.sum_singleton]
    simp [weightedDescSum]
  | k + 1, n + 1 => by
    have ih1 := qBinom_eq_sum_binary_desc q k (n + 1)
    have ih2 := qBinom_eq_sum_binary_desc q k n
    rw [QAnalogue.qBinom_succ_succ', ih1, ih2]
    have hsplit :
        (∑ x : Fin (k + 1) → Fin 2 with binarySum x = n + 1,
          q ^ (weightedDescSum (fun j ↦ (x j : ℕ)) - ((n + 1) * (n + 2)) / 2)) =
        (∑ tl : Fin k → Fin 2 with binarySum tl = n + 1,
          q ^ (weightedDescSum (fun j ↦ (tl j : ℕ)) - ((n + 1) * (n + 2)) / 2)) +
        ∑ tl : Fin k → Fin 2 with binarySum tl = n,
          q ^ ((k + 1) + weightedDescSum (fun j ↦ (tl j : ℕ)) - ((n + 1) * (n + 2)) / 2) := by
      rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, sum_fin_univ_cons]
      congr 1
      · refine Finset.sum_congr rfl fun tl _ ↦ ?_
        have hbin : binarySum (Fin.cons (0 : Fin 2) tl) = binarySum tl := by
          simp [binarySum_cons]
        have hwt : weightedDescSum (fun j : Fin (k + 1) ↦
            (Fin.cons (α := fun _ ↦ Fin 2) (0 : Fin 2) tl j : ℕ)) =
            weightedDescSum (fun j ↦ (tl j : ℕ)) := by
          have hcons : (fun j : Fin (k + 1) ↦
              (Fin.cons (α := fun _ ↦ Fin 2) (0 : Fin 2) tl j : ℕ)) =
              Fin.cons 0 (fun j ↦ (tl j : ℕ)) := by
            ext j; refine Fin.cases rfl (fun _ ↦ rfl) j
          rw [hcons, weightedDescSum_cons, mul_zero, zero_add]
        rw [hbin, hwt]
      · refine Finset.sum_congr rfl fun tl _ ↦ ?_
        have hbin : binarySum (Fin.cons (1 : Fin 2) tl) = 1 + binarySum tl := by
          simp [binarySum_cons]
        have hwt : weightedDescSum (fun j : Fin (k + 1) ↦
            (Fin.cons (α := fun _ ↦ Fin 2) (1 : Fin 2) tl j : ℕ)) =
            (k + 1) + weightedDescSum (fun j ↦ (tl j : ℕ)) := by
          have hcons : (fun j : Fin (k + 1) ↦
              (Fin.cons (α := fun _ ↦ Fin 2) (1 : Fin 2) tl j : ℕ)) =
              Fin.cons 1 (fun j ↦ (tl j : ℕ)) := by
            ext j; refine Fin.cases rfl (fun _ ↦ rfl) j
          rw [hcons, weightedDescSum_cons, mul_one]
        have heq : (1 + binarySum tl = n + 1) ↔ (binarySum tl = n) := by omega
        simp only [hbin, hwt, heq]
    rw [hsplit]
    congr 1
    rcases lt_or_ge k n with hlt | hle
    · have hemp : Finset.univ.filter (fun tl : Fin k → Fin 2 ↦ binarySum tl = n) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro tl _ hbin
        have hle1 : binarySum tl ≤ k := by
          unfold binarySum
          have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k)))
            fun j _ ↦ show (tl j : ℕ) ≤ 1 by omega
          simpa using hsum
        omega
      simp only [hemp, Finset.sum_empty, mul_zero]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun tl htl ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at htl
      have hmin : (n * (n + 1)) / 2 ≤ weightedDescSum (fun j ↦ (tl j : ℕ)) := by
        simpa [htl] using weightedDescSum_ge_triangular tl
      have htri : ((n + 1) * (n + 2)) / 2 = (n * (n + 1)) / 2 + (n + 1) := by
        have heq : (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) := by ring
        rw [heq, Nat.add_mul_div_left _ _ (by decide)]
      have hsub : k + 1 + weightedDescSum (fun j ↦ (tl j : ℕ)) - ((n + 1) * (n + 2)) / 2 =
          (k - n) + (weightedDescSum (fun j ↦ (tl j : ℕ)) - (n * (n + 1)) / 2) := by
        omega
      rw [hsub, pow_add]

/-- Sharp binary band identity for `QAnalogue.qBinom`:
$\binom{k + 1}{n}_q = \sum_{x \in \{0, 1\}^k, \, n - 1 \le \sum x_j \le n}
q^{\sum_{j=1}^k (k - j + 1) x_j - \binom{n}{2}}$
(correcting Proposition 2.1 Eq. (4) by restricting $\sum x_j \le n$ to the band
$n - 1 \le \sum x_j \le n$). -/
public theorem qBinom_band_sum_eq (q : ℝ) (k n : ℕ) :
    QAnalogue.qBinom q (k + 1) n =
      ∑ x : Fin k → Fin 2 with n - 1 ≤ binarySum x ∧ binarySum x ≤ n,
        q ^ (weightedDescSum (fun j ↦ (x j : ℕ)) - (n * (n - 1)) / 2) := by
  rw [qBinom_eq_sum_binary_desc q (k + 1) n, Finset.sum_filter, sum_fin_univ_snoc]
  have hterm0 :
      (∑ init : Fin k → Fin 2,
        if binarySum (Fin.snoc init 0) = n then
          q ^ (weightedDescSum (fun j : Fin (k + 1) ↦
            (Fin.snoc (α := fun _ ↦ Fin 2) init 0 j : ℕ)) - (n * (n + 1)) / 2)
        else 0) =
      ∑ init : Fin k → Fin 2,
        if binarySum init = n then
          q ^ (weightedDescSum (fun j ↦ (init j : ℕ)) - (n * (n - 1)) / 2)
        else 0 := by
    refine Finset.sum_congr rfl fun init _ ↦ ?_
    have hbin : binarySum (Fin.snoc init (0 : Fin 2)) = binarySum init := by
      simp [binarySum_snoc]
    have hwt : weightedDescSum (fun j : Fin (k + 1) ↦
        (Fin.snoc (α := fun _ ↦ Fin 2) init (0 : Fin 2) j : ℕ)) =
        weightedDescSum (fun j ↦ (init j : ℕ)) + binarySum init := by
      simpa [hbin] using weightedDescSum_binary_snoc init 0
    rw [hbin, hwt]
    split_ifs with heq
    · rw [heq]
      cases n with
      | zero => simp
      | succ m =>
        have htri : (m + 1) * (m + 1 + 1) / 2 = (m + 1) * m / 2 + (m + 1) := by
          have h1 : (m + 1) * (m + 1 + 1) = (m + 1) * m + 2 * (m + 1) := by ring
          rw [h1, Nat.add_mul_div_left _ _ (by decide)]
        have hge := weightedDescSum_ge_triangular init
        rw [heq] at hge
        have hsub :
            weightedDescSum (fun j ↦ (init j : ℕ)) + (m + 1) - (m + 1) * (m + 1 + 1) / 2 =
              weightedDescSum (fun j ↦ (init j : ℕ)) - (m + 1) * m / 2 := by
          omega
        simp only [Nat.add_sub_cancel, hsub]
    · rfl
  have hterm1 :
      (∑ init : Fin k → Fin 2,
        if binarySum (Fin.snoc init 1) = n then
          q ^ (weightedDescSum (fun j : Fin (k + 1) ↦
            (Fin.snoc (α := fun _ ↦ Fin 2) init 1 j : ℕ)) - (n * (n + 1)) / 2)
        else 0) =
      ∑ init : Fin k → Fin 2,
        if 1 ≤ n ∧ binarySum init = n - 1 then
          q ^ (weightedDescSum (fun j ↦ (init j : ℕ)) - (n * (n - 1)) / 2)
        else 0 := by
    refine Finset.sum_congr rfl fun init _ ↦ ?_
    have hbin : binarySum (Fin.snoc init (1 : Fin 2)) = binarySum init + 1 := by
      simp [binarySum_snoc]
    have hwt : weightedDescSum (fun j : Fin (k + 1) ↦
        (Fin.snoc (α := fun _ ↦ Fin 2) init (1 : Fin 2) j : ℕ)) =
        weightedDescSum (fun j ↦ (init j : ℕ)) + (binarySum init + 1) := by
      simpa [hbin] using weightedDescSum_binary_snoc init 1
    rw [hbin, hwt]
    have hiff : (binarySum init + 1 = n) ↔ (1 ≤ n ∧ binarySum init = n - 1) := by omega
    simp only [hiff]
    split_ifs with hcond
    · obtain ⟨hn1, heq⟩ := hcond
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn1
      simp only [Nat.add_sub_cancel] at heq ⊢
      have htri : (m + 1) * (m + 2) / 2 = m * (m + 1) / 2 + (m + 1) := by
        have h1 : (m + 1) * (m + 2) = m * (m + 1) + 2 * (m + 1) := by ring
        rw [h1, Nat.add_mul_div_left _ _ (by decide)]
      have htri_le : m * (m + 1) / 2 ≤ weightedDescSum (fun j ↦ (init j : ℕ)) := by
        simpa [heq] using weightedDescSum_ge_triangular init
      have hsub :
          weightedDescSum (fun j ↦ (init j : ℕ)) + (binarySum init + 1) -
            (m + 1) * (m + 2) / 2 =
          weightedDescSum (fun j ↦ (init j : ℕ)) - (m + 1) * m / 2 := by
        have hcomm : (m + 1) * m = m * (m + 1) := mul_comm _ _
        omega
      rw [hsub]
    · rfl
  rw [hterm0, hterm1, ← Finset.sum_add_distrib, Finset.sum_filter]
  refine Finset.sum_congr rfl fun init _ ↦ ?_
  by_cases hn0 : n = 0
  · subst hn0; simp
  · have hn1 : 1 ≤ n := Nat.pos_iff_ne_zero.mpr hn0
    split_ifs <;> first | omega | simp

private lemma sum_desc_weights (k : ℕ) :
    ∑ j : Fin k, (k - j.1) = k * (k + 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub, ih]
    have hdiv : (k + 1) * (k + 2) / 2 = (k + 1) + k * (k + 1) / 2 := by
      have heq : (k + 1) * (k + 2) = 2 * (k + 1) + k * (k + 1) := by ring
      rw [heq, Nat.mul_add_div (by decide)]
    exact hdiv.symm

private lemma weightedDescSum_complement {k : ℕ} (x : Fin k → Fin 2) :
    weightedDescSum (fun j ↦ (x j : ℕ)) + weightedDescSum (fun j ↦ 1 - (x j : ℕ)) =
      k * (k + 1) / 2 := by
  rw [← sum_desc_weights k, weightedDescSum, weightedDescSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : (x j : ℕ) ≤ 1 := by omega
  have h2 : (x j : ℕ) + (1 - (x j : ℕ)) = 1 := by omega
  calc
    (k - j.1) * (x j : ℕ) + (k - j.1) * (1 - (x j : ℕ))
      = (k - j.1) * ((x j : ℕ) + (1 - (x j : ℕ))) := by ring
    _ = k - j.1 := by rw [h2, mul_one]

/-- Repaired Proposition 2.1 Eq. (4) for $(p, q)$-binomials (for $p \ne 0$ and $n \le k + 1$):
$\binom{k + 1}{n}_{p, q} =
\sum_{x \in \{0, 1\}^k, \, n - 1 \le \sum x_j \le n}
p^{n(k + 1 - n) - (\sum (k - j + 1) x_j - \binom{n}{2})}
q^{\sum (k - j + 1) x_j - \binom{n}{2}}$. -/
public theorem pq_hs1_band_repaired {p : ℝ} (hp : p ≠ 0) (q : ℝ) {k n : ℕ} (hnk : n ≤ k + 1) :
    QCalculus.pqBinom p q (k + 1) n =
      ∑ x : Fin k → Fin 2 with n - 1 ≤ binarySum x ∧ binarySum x ≤ n,
        p ^ (n * (k + 1 - n) - (weightedDescSum (fun j ↦ (x j : ℕ)) - (n * (n - 1)) / 2)) *
          q ^ (weightedDescSum (fun j ↦ (x j : ℕ)) - (n * (n - 1)) / 2) := by
  rw [pqBinom_eq_pow_mul_qBinom hp q, qBinom_eq_qAnalogue_qBinom, qBinom_band_sum_eq,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
  let x' : Fin k → Fin 2 := fun j ↦ ⟨1 - (x j : ℕ), by omega⟩
  have hbin_x : binarySum x ≤ k := by
    unfold binarySum
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k)))
      fun j _ ↦ show (x j : ℕ) ≤ 1 by omega
    simpa using hsum
  have hbin_comp : binarySum x' = k - binarySum x := by
    unfold binarySum
    have hadd : (∑ j : Fin k, (x j : ℕ)) + ∑ j : Fin k, (x' j : ℕ) = k := by
      rw [← Finset.sum_add_distrib]
      have h1 : ∀ j : Fin k, (x j : ℕ) + (x' j : ℕ) = 1 := fun j ↦ by
        simp [x']; omega
      simp [h1]
    omega
  have htri_comp := weightedDescSum_ge_triangular x'
  rw [hbin_comp] at htri_comp
  have hcomp_sum : weightedDescSum (fun j ↦ (x j : ℕ)) + weightedDescSum (fun j ↦ (x' j : ℕ)) =
      k * (k + 1) / 2 := by
    simpa [x'] using weightedDescSum_complement x
  have h2_bound :
      weightedDescSum (fun j ↦ (x j : ℕ)) - n * (n - 1) / 2 ≤ n * (k + 1 - n) := by
    have heven_k : Even (k * (k + 1)) := Nat.even_mul_succ_self k
    have hmul_k : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
      Nat.two_mul_div_two_of_even heven_k
    have heven_c : Even ((k - binarySum x) * (k - binarySum x + 1)) :=
      Nat.even_mul_succ_self (k - binarySum x)
    have hmul_c : 2 * ((k - binarySum x) * (k - binarySum x + 1) / 2) =
        (k - binarySum x) * (k - binarySum x + 1) :=
      Nat.two_mul_div_two_of_even heven_c
    have h2 :
        2 * weightedDescSum (fun j ↦ (x j : ℕ)) ≤
          k * (k + 1) - (k - binarySum x) * (k - binarySum x + 1) := by
      omega
    have hmul_n : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
      have heven : Even (n * (n - 1)) := by
        cases n with
        | zero => simp
        | succ m =>
          simpa [Nat.add_sub_cancel, mul_comm] using Nat.even_mul_succ_self m
      exact Nat.two_mul_div_two_of_even heven
    have hle_tri : (k - binarySum x) * (k - binarySum x + 1) ≤ k * (k + 1) :=
      Nat.mul_le_mul (Nat.sub_le _ _) (by omega)
    have hdiff_le :
        k * (k + 1) - (k - binarySum x) * (k - binarySum x + 1) ≤
          2 * (n * (k + 1 - n)) + n * (n - 1) := by
      rcases hx with ⟨hle, hge⟩
      have hb_le : binarySum x ≤ k := hbin_x
      zify [hle, hge, hb_le, hnk, hle_tri]
      rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn0
      · simp at hge
        simp [hge]
      · have hn1 : 1 ≤ n := hn0
        zify [hn1]
        nlinarith
    omega
  set E := weightedDescSum (fun j ↦ (x j : ℕ)) - n * (n - 1) / 2
  have hdiv : (q / p) ^ E = q ^ E / p ^ E := div_pow q p E
  have hpE : p ^ E ≠ 0 := pow_ne_zero E hp
  have hadd_sub : n * (k + 1 - n) = (n * (k + 1 - n) - E) + E := (Nat.sub_add_cancel h2_bound).symm
  rw [hdiv]
  calc
    p ^ (n * (k + 1 - n)) * (q ^ E / p ^ E)
      = (p ^ (n * (k + 1 - n)) / p ^ E) * q ^ E := by ring
    _ = p ^ (n * (k + 1 - n) - E) * q ^ E := by
        congr 1
        conv_lhs => rw [hadd_sub, pow_add]
        exact mul_div_cancel_right₀ _ hpE

/-- Exact bounded-sum identity for `QAnalogue.qBinom q (k + n) n`:
$\binom{k + n}{n}_q =
\sum_{r \in \mathbb{N}^k, \sum r_j \le n} q^{\sum_{j=1}^k (k - j + 1) r_j}$. -/
public theorem qBinom_hs2_eq (q : ℝ) :
    ∀ k n : ℕ,
      QAnalogue.qBinom q (k + n) n =
        ∑ r : Fin k → Fin (n + 1) with (∑ j : Fin k, (r j : ℕ)) ≤ n,
          q ^ (weightedDescSum (fun j ↦ (r j : ℕ)))
  | 0, n => by
    have heq : 0 + n = n := zero_add n
    rw [heq, QAnalogue.qBinom_self]
    rw [Finset.filter_true_of_mem (fun r _ ↦ by simp)]
    rw [Fintype.sum_unique]
    simp
  | k + 1, 0 => by
    rw [add_zero, QAnalogue.qBinom_zero_right]
    have hsing :
        (Finset.univ.filter fun r : Fin (k + 1) → Fin 1 ↦
          (∑ j : Fin (k + 1), (r j : ℕ)) ≤ 0) = {0} := by
      ext r
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro _; ext j; exact congrArg Fin.val (Fin.eq_zero (r j))
      · rintro rfl; simp
    rw [hsing, Finset.sum_singleton]
    simp [weightedDescSum]
  | k + 1, n + 1 => by
    have ih1 := qBinom_hs2_eq q k (n + 1)
    have ih2 := qBinom_hs2_eq q (k + 1) n
    have hsucc : k + 1 + (n + 1) = (k + (n + 1)) + 1 := by omega
    have hsub : k + (n + 1) - n = k + 1 := by omega
    have hcomm : k + 1 + n = k + (n + 1) := by omega
    rw [hcomm] at ih2
    rw [hsucc, QAnalogue.qBinom_succ_succ', hsub, ih1, ih2]
    have hsum_split :
        (∑ r : Fin (k + 1) → Fin (n + 2) with (∑ j : Fin (k + 1), (r j : ℕ)) ≤ n + 1,
          q ^ (weightedDescSum (fun j ↦ (r j : ℕ)))) =
        (∑ r₀ : Fin (n + 2), ∑ tl : Fin k → Fin (n + 2),
          if (r₀ : ℕ) + (∑ j : Fin k, (tl j : ℕ)) ≤ n + 1 then
            q ^ ((k + 1) * (r₀ : ℕ) + weightedDescSum (fun j ↦ (tl j : ℕ)))
          else 0) := by
      rw [Finset.sum_filter, ← (Fin.consEquiv (fun _ : Fin (k + 1) ↦ Fin (n + 2))).sum_comp,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r₀ _ ↦ Finset.sum_congr rfl fun tl _ ↦ ?_
      have hsum :
          (∑ j : Fin (k + 1),
              (Fin.consEquiv (fun _ : Fin (k + 1) ↦ Fin (n + 2)) (r₀, tl) j : ℕ)) =
            (r₀ : ℕ) + ∑ j : Fin k, (tl j : ℕ) := by
        change (∑ j : Fin (k + 1), (Fin.cons (α := fun _ ↦ Fin (n + 2)) r₀ tl j : ℕ)) = _
        simp [Fin.sum_univ_succ]
      have hwt :
          weightedDescSum (fun j : Fin (k + 1) ↦
              (Fin.consEquiv (fun _ : Fin (k + 1) ↦ Fin (n + 2)) (r₀, tl) j : ℕ)) =
            (k + 1) * (r₀ : ℕ) + weightedDescSum (fun j ↦ (tl j : ℕ)) := by
        have hfun :
            (fun j : Fin (k + 1) ↦
                (Fin.consEquiv (fun _ : Fin (k + 1) ↦ Fin (n + 2)) (r₀, tl) j : ℕ)) =
              Fin.cons (r₀ : ℕ) (fun j ↦ (tl j : ℕ)) := by
          ext j; change (Fin.cons (α := fun _ ↦ Fin (n + 2)) r₀ tl j : ℕ) = _
          refine Fin.cases rfl (fun _ ↦ rfl) j
        rw [hfun, weightedDescSum_cons]
      refine ite_congr (propext ?_) (fun _ ↦ congrArg (q ^ ·) hwt) (fun _ ↦ rfl)
      rw [hsum]
    rw [hsum_split, Fin.sum_univ_succ]
    simp only [Fin.val_zero, mul_zero, zero_add, Fin.val_succ]
    have hzero_case :
        (∑ tl : Fin k → Fin (n + 2),
          if (∑ j : Fin k, (tl j : ℕ)) ≤ n + 1 then
            q ^ (weightedDescSum (fun j ↦ (tl j : ℕ)))
          else 0) =
        ∑ r : Fin k → Fin (n + 2) with (∑ j : Fin k, (r j : ℕ)) ≤ n + 1,
          q ^ (weightedDescSum (fun j ↦ (r j : ℕ))) := by
      rw [Finset.sum_filter]
    have hpos_case :
        (∑ r₀ : Fin (n + 1), ∑ tl : Fin k → Fin (n + 2),
          if (r₀ : ℕ) + 1 + (∑ j : Fin k, (tl j : ℕ)) ≤ n + 1 then
            q ^ ((k + 1) * ((r₀ : ℕ) + 1) + weightedDescSum (fun j ↦ (tl j : ℕ)))
          else 0) =
        q ^ (k + 1) *
          ∑ r : Fin (k + 1) → Fin (n + 1) with (∑ j : Fin (k + 1), (r j : ℕ)) ≤ n,
            q ^ (weightedDescSum (fun j ↦ (r j : ℕ))) := by
      rw [Finset.sum_filter, ← (Fin.consEquiv (fun _ : Fin (k + 1) ↦ Fin (n + 1))).sum_comp,
        Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r₀ _ ↦ ?_
      have hrhs_eq :
          (q ^ (k + 1) * ∑ tl : Fin k → Fin (n + 1),
            if (∑ j : Fin (k + 1),
                (Fin.consEquiv (fun _ : Fin (k + 1) ↦ Fin (n + 1)) (r₀, tl) j : ℕ)) ≤ n then
              q ^ (weightedDescSum (fun j ↦
                (Fin.consEquiv (fun _ : Fin (k + 1) ↦ Fin (n + 1)) (r₀, tl) j : ℕ)))
            else 0) =
          ∑ tl : Fin k → Fin (n + 1) with (r₀ : ℕ) + (∑ j : Fin k, (tl j : ℕ)) ≤ n,
            q ^ (k + 1) * q ^ ((k + 1) * (r₀ : ℕ) + weightedDescSum (fun j ↦ (tl j : ℕ))) := by
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun tl _ ↦ ?_
        have hsum :
            (∑ j : Fin (k + 1),
                (Fin.consEquiv (fun _ : Fin (k + 1) ↦ Fin (n + 1)) (r₀, tl) j : ℕ)) =
              (r₀ : ℕ) + ∑ j : Fin k, (tl j : ℕ) := by
          change (∑ j : Fin (k + 1), (Fin.cons (α := fun _ ↦ Fin (n + 1)) r₀ tl j : ℕ)) = _
          simp [Fin.sum_univ_succ]
        have hwt :
            weightedDescSum (fun j : Fin (k + 1) ↦
                (Fin.consEquiv (fun _ : Fin (k + 1) ↦ Fin (n + 1)) (r₀, tl) j : ℕ)) =
              (k + 1) * (r₀ : ℕ) + weightedDescSum (fun j ↦ (tl j : ℕ)) := by
          have hfun :
              (fun j : Fin (k + 1) ↦
                  (Fin.consEquiv (fun _ : Fin (k + 1) ↦ Fin (n + 1)) (r₀, tl) j : ℕ)) =
                Fin.cons (r₀ : ℕ) (fun j ↦ (tl j : ℕ)) := by
            ext j; change (Fin.cons (α := fun _ ↦ Fin (n + 1)) r₀ tl j : ℕ) = _
            refine Fin.cases rfl (fun _ ↦ rfl) j
          rw [hfun, weightedDescSum_cons]
        rw [mul_ite, mul_zero]
        refine ite_congr (propext ?_) (fun _ ↦ congrArg (q ^ (k + 1) * q ^ ·) hwt) (fun _ ↦ rfl)
        rw [hsum]
      have hlhs_eq :
          (∑ tl : Fin k → Fin (n + 2),
            if (r₀ : ℕ) + 1 + (∑ j : Fin k, (tl j : ℕ)) ≤ n + 1 then
              q ^ ((k + 1) * ((r₀ : ℕ) + 1) + weightedDescSum (fun j ↦ (tl j : ℕ)))
            else 0) =
          ∑ tl : Fin k → Fin (n + 2) with (r₀ : ℕ) + 1 + (∑ j : Fin k, (tl j : ℕ)) ≤ n + 1,
            q ^ ((k + 1) * ((r₀ : ℕ) + 1) + weightedDescSum (fun j ↦ (tl j : ℕ))) := by
        rw [Finset.sum_filter]
      rw [hrhs_eq, hlhs_eq]
      symm
      refine Finset.sum_nbij' (i := fun tl j ↦ (tl j).castSucc)
        (j := fun tl j ↦ if h : (tl j : ℕ) < n + 1 then ⟨(tl j : ℕ), h⟩ else 0)
        ?_ ?_ ?_ ?_ ?_
      · intro tl htl
        have hmem := (Finset.mem_filter.mp htl).2
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        simp only [Fin.val_castSucc]
        omega
      · intro tl htl
        have hmem := (Finset.mem_filter.mp htl).2
        have hsum : (r₀ : ℕ) + (∑ j : Fin k, (tl j : ℕ)) ≤ n := by omega
        have hlt : ∀ j : Fin k, (tl j : ℕ) < n + 1 := fun j ↦ by
          have h1 := Finset.single_le_sum (fun i _ ↦ Nat.zero_le (tl i : ℕ)) (Finset.mem_univ j)
          omega
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        simp only [hlt, ↓reduceDIte]
        exact hsum
      · intro tl _
        ext j
        have hlt : (tl j : ℕ) < n + 1 := (tl j).2
        simp [hlt]
      · intro tl htl
        have hmem := (Finset.mem_filter.mp htl).2
        have hsum : (r₀ : ℕ) + (∑ j : Fin k, (tl j : ℕ)) ≤ n := by omega
        have hlt : ∀ j : Fin k, (tl j : ℕ) < n + 1 := fun j ↦ by
          have h1 := Finset.single_le_sum (fun i _ ↦ Nat.zero_le (tl i : ℕ)) (Finset.mem_univ j)
          omega
        ext j; simp [hlt j]
      · intro tl _
        simp only [Fin.val_castSucc, ← pow_add]
        congr 1
        ring
    rw [hzero_case, hpos_case]

/-- Charalambides' ($p = 1$) Eq. (6) identity:
$\sum_{r \in \{0, \dots, n\}^k, \sum r_j \le n} q^{\sum_{j=1}^k j r_j} = \binom{k + n}{n}_q$. -/
public theorem charalambides_hs2 (q : ℝ) (k n : ℕ) :
    ∑ r : Fin k → Fin (n + 1) with (∑ j : Fin k, (r j : ℕ)) ≤ n,
      q ^ (weightedAscSum (fun j ↦ (r j : ℕ))) =
    QAnalogue.qBinom q (k + n) n := by
  rw [qBinom_hs2_eq]
  refine Finset.sum_nbij' (i := fun r j ↦ r (Fin.rev j)) (j := fun r j ↦ r (Fin.rev j))
    ?_ ?_ ?_ ?_ ?_
  · intro r hr
    have hmem := (Finset.mem_filter.mp hr).2
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    have heq : (∑ j : Fin k, (r j.rev : ℕ)) = ∑ j : Fin k, (r j : ℕ) :=
      Fintype.sum_equiv Fin.revPerm (fun j ↦ (r j.rev : ℕ)) (fun j ↦ (r j : ℕ)) fun _ ↦ rfl
    rw [heq]
    exact hmem
  · intro r hr
    have hmem := (Finset.mem_filter.mp hr).2
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    have heq : (∑ j : Fin k, (r j.rev : ℕ)) = ∑ j : Fin k, (r j : ℕ) :=
      Fintype.sum_equiv Fin.revPerm (fun j ↦ (r j.rev : ℕ)) (fun j ↦ (r j : ℕ)) fun _ ↦ rfl
    rw [heq]
    exact hmem
  · intro r _; ext j; simp
  · intro r _; ext j; simp
  · intro r _
    have hwt : weightedDescSum (fun j ↦ (r (Fin.rev j) : ℕ)) =
        weightedAscSum (fun j ↦ (r j : ℕ)) := by
      have hrev := weightedAscSum_rev (fun j ↦ (r (Fin.rev j) : ℕ))
      simpa using hrev.symm
    rw [hwt]

/-- Repaired Proposition 2.1 Eq. (6) for $(p, q)$-binomials (for $p \ne 0$):
$\binom{k + n}{n}_{p, q} =
\sum_{r \in \{0, \dots, n\}^k, \sum r_j \le n}
p^{k n - \sum_{j=1}^k j r_j} q^{\sum_{j=1}^k j r_j}$
(the paper omits the required factor $\tau_1^{k n}$ and therefore fails whenever $\tau_1 \ne 1$). -/
public theorem pq_hs2_repaired {p : ℝ} (hp : p ≠ 0) (q : ℝ) (k n : ℕ) :
    QCalculus.pqBinom p q (k + n) n =
      ∑ r : Fin k → Fin (n + 1) with (∑ j : Fin k, (r j : ℕ)) ≤ n,
        p ^ (k * n - weightedAscSum (fun j ↦ (r j : ℕ))) *
          q ^ (weightedAscSum (fun j ↦ (r j : ℕ))) := by
  rw [pqBinom_eq_pow_mul_qBinom hp q, qBinom_eq_qAnalogue_qBinom,
    Nat.add_sub_cancel, mul_comm n k, ← charalambides_hs2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
  have hle : weightedAscSum (fun j ↦ (r j : ℕ)) ≤ k * n := by
    unfold weightedAscSum
    calc
      ∑ j : Fin k, (j.1 + 1) * (r j : ℕ)
        ≤ ∑ j : Fin k, k * (r j : ℕ) :=
          Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_right _ j.2
      _ = k * ∑ j : Fin k, (r j : ℕ) := by rw [Finset.mul_sum]
      _ ≤ k * n := Nat.mul_le_mul_left k hr
  set W := weightedAscSum (fun j ↦ (r j : ℕ))
  have hdiv : (q / p) ^ W = q ^ W / p ^ W := div_pow q p W
  have hpW : p ^ W ≠ 0 := pow_ne_zero W hp
  have hadd : k * n = (k * n - W) + W := (Nat.sub_add_cancel hle).symm
  rw [hdiv]
  calc
    p ^ (k * n) * (q ^ W / p ^ W)
      = (p ^ (k * n) / p ^ W) * q ^ W := by ring
    _ = p ^ (k * n - W) * q ^ W := by
        congr 1
        conv_lhs => rw [hadd, pow_add]
        exact mul_div_cancel_right₀ _ hpW

/-- Repaired Theorem 2.2 Eq. (8): exact multivariate $(p, q)$-Chu--Vandermonde block sum
requiring $\sum_{j=1}^\nu r_j = n$ (whereas the paper uses $\sum r_j \le n$) when
$\sum_{j=1}^\nu m_j = k + 1$. With $s_j = \sum_{i=1}^j r_i$ and $n_j = \sum_{i=1}^j m_i$,
$\binom{k + 1}{n}_{p, q} =
\sum_{r : \forall j, r_j \le m_j, \, \sum r_j = n}
\prod_{j=1}^\nu p^{(m_j - r_j)(n - s_j)} q^{r_j (k + 1 - n_j - (n - s_j))}
\binom{m_j}{r_j}_{p, q}$. -/
public theorem pq_hsa_repaired {p : ℝ} (hp : p ≠ 0) (q : ℝ) :
    ∀ {ν : ℕ} (m : Fin ν → ℕ) (n : ℕ),
      QCalculus.pqBinom p q (∑ j : Fin ν, m j) n =
        ∑ r : Fin ν → Fin (n + 1) with
            (∀ j : Fin ν, (r j : ℕ) ≤ m j) ∧ (∑ j : Fin ν, (r j : ℕ)) = n,
          ∏ j : Fin ν,
            p ^ ((m j - (r j : ℕ)) * (n - prefixSum (fun i ↦ (r i : ℕ)) j)) *
              q ^ ((r j : ℕ) * ((∑ i : Fin ν, m i) - prefixSum m j -
                (n - prefixSum (fun i ↦ (r i : ℕ)) j))) *
              QCalculus.pqBinom p q (m j) (r j : ℕ)
  | 0, m, n => by
    simp only [Fin.sum_univ_zero, Fin.prod_univ_zero]
    cases n with
    | zero =>
      simp only [QCalculus.pqBinom_zero_right]
      rw [Finset.filter_true_of_mem (fun r _ ↦ ⟨fun j ↦ j.elim0, by simp⟩)]
      rw [Fintype.sum_unique]
    | succ n =>
      simp only [QCalculus.pqBinom_zero_succ]
      symm
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have h2 := (Finset.mem_filter.mp hr).2.2
      exact absurd h2 (Nat.succ_ne_zero n).symm
  | ν + 1, m, n => by
    rw [Fin.sum_univ_succ, pq_cauchy_vandermonde hp q (m 0) (∑ j : Fin ν, m j.succ) n]
    have ih : ∀ r₀ : ℕ,
        QCalculus.pqBinom p q (∑ j : Fin ν, m j.succ) (n - r₀) =
          ∑ tl : Fin ν → Fin (n - r₀ + 1) with
              (∀ j : Fin ν, (tl j : ℕ) ≤ m j.succ) ∧
                (∑ j : Fin ν, (tl j : ℕ)) = n - r₀,
            ∏ j : Fin ν,
              p ^ ((m j.succ - (tl j : ℕ)) *
                  (n - r₀ - prefixSum (fun i ↦ (tl i : ℕ)) j)) *
                q ^ ((tl j : ℕ) * ((∑ i : Fin ν, m i.succ) -
                  prefixSum (Fin.tail m) j -
                  (n - r₀ - prefixSum (fun i ↦ (tl i : ℕ)) j))) *
                QCalculus.pqBinom p q (m j.succ) (tl j : ℕ) :=
      fun r₀ ↦ pq_hsa_repaired hp q (Fin.tail m) (n - r₀)
    have hsplit_lhs :
        (∑ r₀ ∈ Finset.range (n + 1),
          p ^ ((m 0 - r₀) * (n - r₀)) * q ^ (r₀ * ((∑ j : Fin ν, m j.succ) - (n - r₀))) *
            QCalculus.pqBinom p q (m 0) r₀ *
            QCalculus.pqBinom p q (∑ j : Fin ν, m j.succ) (n - r₀)) =
        ∑ r₀ : Fin (n + 1),
          ∑ tl : Fin ν → Fin (n + 1),
            if (r₀ : ℕ) ≤ m 0 ∧ (∀ j : Fin ν, (tl j : ℕ) ≤ m j.succ) ∧
                (∑ j : Fin ν, (tl j : ℕ)) = n - (r₀ : ℕ) then
              (p ^ ((m 0 - (r₀ : ℕ)) * (n - (r₀ : ℕ))) *
                q ^ ((r₀ : ℕ) * ((∑ j : Fin ν, m j.succ) - (n - (r₀ : ℕ)))) *
                QCalculus.pqBinom p q (m 0) (r₀ : ℕ)) *
              ∏ j : Fin ν,
                p ^ ((m j.succ - (tl j : ℕ)) *
                    (n - (r₀ : ℕ) - prefixSum (fun i ↦ (tl i : ℕ)) j)) *
                  q ^ ((tl j : ℕ) * ((∑ i : Fin ν, m i.succ) -
                    prefixSum (Fin.tail m) j -
                    (n - (r₀ : ℕ) - prefixSum (fun i ↦ (tl i : ℕ)) j))) *
                  QCalculus.pqBinom p q (m j.succ) (tl j : ℕ)
            else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun r₀ _ ↦ ?_
      by_cases hr₀ : (r₀ : ℕ) ≤ m 0
      · rw [ih (r₀ : ℕ), Finset.mul_sum, Finset.sum_filter]
        have heq_sum :
            (∑ x : Fin ν → Fin (n - (r₀ : ℕ) + 1),
              if (∀ j : Fin ν, (x j : ℕ) ≤ m j.succ) ∧
                  (∑ j : Fin ν, (x j : ℕ)) = n - (r₀ : ℕ) then
                (p ^ ((m 0 - (r₀ : ℕ)) * (n - (r₀ : ℕ))) *
                  q ^ ((r₀ : ℕ) * ((∑ j : Fin ν, m j.succ) - (n - (r₀ : ℕ)))) *
                  QCalculus.pqBinom p q (m 0) (r₀ : ℕ)) *
                ∏ j : Fin ν,
                  p ^ ((m j.succ - (x j : ℕ)) *
                      (n - (r₀ : ℕ) - prefixSum (fun i ↦ (x i : ℕ)) j)) *
                    q ^ ((x j : ℕ) * ((∑ i : Fin ν, m i.succ) -
                      prefixSum (Fin.tail m) j -
                      (n - (r₀ : ℕ) - prefixSum (fun i ↦ (x i : ℕ)) j))) *
                    QCalculus.pqBinom p q (m j.succ) (x j : ℕ)
              else 0) =
            ∑ tl : Fin ν → Fin (n + 1),
              if (r₀ : ℕ) ≤ m 0 ∧ (∀ j : Fin ν, (tl j : ℕ) ≤ m j.succ) ∧
                  (∑ j : Fin ν, (tl j : ℕ)) = n - (r₀ : ℕ) then
                (p ^ ((m 0 - (r₀ : ℕ)) * (n - (r₀ : ℕ))) *
                  q ^ ((r₀ : ℕ) * ((∑ j : Fin ν, m j.succ) - (n - (r₀ : ℕ)))) *
                  QCalculus.pqBinom p q (m 0) (r₀ : ℕ)) *
                ∏ j : Fin ν,
                  p ^ ((m j.succ - (tl j : ℕ)) *
                      (n - (r₀ : ℕ) - prefixSum (fun i ↦ (tl i : ℕ)) j)) *
                    q ^ ((tl j : ℕ) * ((∑ i : Fin ν, m i.succ) -
                      prefixSum (Fin.tail m) j -
                      (n - (r₀ : ℕ) - prefixSum (fun i ↦ (tl i : ℕ)) j))) *
                    QCalculus.pqBinom p q (m j.succ) (tl j : ℕ)
              else 0 := by
          rw [← Finset.sum_filter, ← Finset.sum_filter]
          refine Finset.sum_nbij'
            (i := fun x j ↦ ⟨(x j : ℕ), by omega⟩)
            (j := fun tl j ↦ if h : (tl j : ℕ) < n - (r₀ : ℕ) + 1 then ⟨(tl j : ℕ), h⟩ else 0)
            ?_ ?_ ?_ ?_ ?_
          · intro x hx
            have hmem := (Finset.mem_filter.mp hx).2
            exact Finset.mem_coe.mpr
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₀, hmem.1, hmem.2⟩)
          · intro tl htl
            have hmem := (Finset.mem_filter.mp htl).2
            have hle : ∀ j : Fin ν, (tl j : ℕ) < n - (r₀ : ℕ) + 1 := fun j ↦ by
              have h1 := Finset.single_le_sum (fun i _ ↦ Nat.zero_le (tl i : ℕ))
                (Finset.mem_univ j)
              omega
            refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩)
            · intro j; simp [hle j, hmem.2.1 j]
            · simp_rw [hle]
              exact hmem.2.2
          · intro x _
            ext j
            have hj : (x j : ℕ) < n - (r₀ : ℕ) + 1 := (x j).2
            simp [hj]
          · intro tl htl
            have hmem := (Finset.mem_filter.mp htl).2
            have hle : ∀ j : Fin ν, (tl j : ℕ) < n - (r₀ : ℕ) + 1 := fun j ↦ by
              have h1 := Finset.single_le_sum (fun i _ ↦ Nat.zero_le (tl i : ℕ))
                (Finset.mem_univ j)
              omega
            ext j
            simp [hle j]
          · intro x _; rfl
        rw [← heq_sum]
      · have hlt : m 0 < (r₀ : ℕ) := Nat.lt_of_not_le hr₀
        rw [QCalculus.pqBinom_eq_zero_of_lt p q hlt]
        simp [hr₀]
    rw [hsplit_lhs, Finset.sum_filter,
      ← (Fin.consEquiv (fun _ : Fin (ν + 1) ↦ Fin (n + 1))).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r₀ _ ↦ Finset.sum_congr rfl fun tl _ ↦ ?_
    dsimp only [Fin.consEquiv, Equiv.coe_fn_mk]
    let r : Fin (ν + 1) → Fin (n + 1) := Fin.cons r₀ tl
    have hrsum : (∑ j : Fin (ν + 1), (r j : ℕ)) = (r₀ : ℕ) + ∑ j : Fin ν, (tl j : ℕ) := by
      simp [r, Fin.sum_univ_succ]
    have hr₀le : (r₀ : ℕ) ≤ n := Nat.lt_succ_iff.mp r₀.2
    have hiff :
        ((∀ j : Fin (ν + 1), (r j : ℕ) ≤ m j) ∧ (∑ j : Fin (ν + 1), (r j : ℕ)) = n) ↔
          ((r₀ : ℕ) ≤ m 0 ∧ (∀ j : Fin ν, (tl j : ℕ) ≤ m j.succ) ∧
            (∑ j : Fin ν, (tl j : ℕ)) = n - (r₀ : ℕ)) := by
      rw [Fin.forall_fin_succ, hrsum]
      constructor
      · intro h
        refine ⟨h.1.1, h.1.2, by omega⟩
      · intro h
        have hle_tot : ∑ j : Fin ν, (tl j : ℕ) = n - (r₀ : ℕ) := h.2.2
        refine ⟨⟨h.1, h.2.1⟩, by omega⟩
    by_cases hcond : (r₀ : ℕ) ≤ m 0 ∧ (∀ j : Fin ν, (tl j : ℕ) ≤ m j.succ) ∧
        (∑ j : Fin ν, (tl j : ℕ)) = n - (r₀ : ℕ)
    · have hR : (∀ j : Fin (ν + 1), (r j : ℕ) ≤ m j) ∧
          (∑ j : Fin (ν + 1), (r j : ℕ)) = n := hiff.mpr hcond
      change (if (r₀ : ℕ) ≤ m 0 ∧ (∀ j : Fin ν, (tl j : ℕ) ≤ m j.succ) ∧
          (∑ j : Fin ν, (tl j : ℕ)) = n - (r₀ : ℕ) then _ else 0) =
        if (∀ j : Fin (ν + 1), (r j : ℕ) ≤ m j) ∧ (∑ j : Fin (ν + 1), (r j : ℕ)) = n then _
        else 0
      refine ite_congr (propext hiff.symm) (fun _ ↦ ?_) (fun _ ↦ rfl)
      conv_rhs => rw [Fin.prod_univ_succ]
      refine congrArg₂ (· * · : ℝ → ℝ → ℝ) ?_ ?_
      · have h0 : prefixSum (fun i ↦ (Fin.cons (α := fun _ ↦ Fin (n + 1)) r₀ tl i : ℕ)) 0 =
            (r₀ : ℕ) := by
          simp [prefixSum_zero]
        have hm0 : prefixSum m 0 = m 0 := prefixSum_zero m
        have hm_tot : (m 0 + ∑ j : Fin ν, m j.succ) - prefixSum m 0 = ∑ j : Fin ν, m j.succ := by
          rw [hm0]; omega
        have hcons0 : (Fin.cons (α := fun _ ↦ Fin (n + 1)) r₀ tl 0) = r₀ := rfl
        rw [hcons0, h0, hm_tot]
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hr_pref :
            prefixSum (fun i ↦ (Fin.cons (α := fun _ ↦ Fin (n + 1)) r₀ tl i : ℕ)) j.succ =
              (r₀ : ℕ) + prefixSum (fun i ↦ (tl i : ℕ)) j := by
          have htail :
              Fin.tail (fun i ↦ (Fin.cons (α := fun _ ↦ Fin (n + 1)) r₀ tl i : ℕ)) =
                fun i ↦ (tl i : ℕ) := rfl
          rw [prefixSum_succ, htail]
          rfl
        have hm_pref : prefixSum m j.succ = m 0 + prefixSum (Fin.tail m) j :=
          prefixSum_succ m j
        have hm_tot :
            (m 0 + ∑ i : Fin ν, m i.succ) - prefixSum m j.succ =
              (∑ i : Fin ν, m i.succ) - prefixSum (Fin.tail m) j := by
          rw [hm_pref]
          omega
        have hr_rem :
            n - prefixSum (fun i ↦ (Fin.cons (α := fun _ ↦ Fin (n + 1)) r₀ tl i : ℕ)) j.succ =
              n - (r₀ : ℕ) - prefixSum (fun i ↦ (tl i : ℕ)) j := by
          rw [hr_pref]
          omega
        have hconss : (Fin.cons (α := fun _ ↦ Fin (n + 1)) r₀ tl j.succ) = tl j := rfl
        rw [hconss, hr_rem, hm_tot]
    · have hR : ¬ ((∀ j : Fin (ν + 1), (r j : ℕ) ≤ m j) ∧
          (∑ j : Fin (ν + 1), (r j : ℕ)) = n) := fun h ↦ hcond (hiff.mp h)
      change (if (r₀ : ℕ) ≤ m 0 ∧ (∀ j : Fin ν, (tl j : ℕ) ≤ m j.succ) ∧
          (∑ j : Fin ν, (tl j : ℕ)) = n - (r₀ : ℕ) then _ else 0) =
        if (∀ j : Fin (ν + 1), (r j : ℕ) ≤ m j) ∧ (∑ j : Fin (ν + 1), (r j : ℕ)) = n then _
        else 0
      simp only [hcond, hR, ↓reduceIte]

/-- Repaired Theorem 2.2 Eq. (11): exact multivariate $(p, q)$-multiset Chu--Vandermonde
identity for positive block sizes $m_j \ge 1$ with $\sum_{j=1}^\nu m_j = k$ (replacing the
paper's erroneous $(m_j - 1)$ exponent on $\tau_1$ by $m_j$). With $s_j = \sum_{i=1}^j r_i$
and $n_j = \sum_{i=1}^j m_i$:
$\binom{k + n}{n}_{p, q} =
\sum_{r : \sum r_j \le n}
\prod_{j=1}^\nu p^{(n - s_j) m_j} q^{(k - n_j + 1) r_j} \binom{m_j + r_j - 1}{r_j}_{p, q}$. -/
public theorem pq_hsb_repaired {p : ℝ} (hp : p ≠ 0) (q : ℝ) :
    ∀ {ν : ℕ} (m : Fin ν → ℕ), (∀ j : Fin ν, 1 ≤ m j) → 1 ≤ ν → ∀ n : ℕ,
      QCalculus.pqBinom p q ((∑ j : Fin ν, m j) + n) n =
        ∑ r : Fin ν → Fin (n + 1) with (∑ j : Fin ν, (r j : ℕ)) ≤ n,
          ∏ j : Fin ν,
            p ^ ((n - prefixSum (fun i ↦ (r i : ℕ)) j) * m j) *
              q ^ (((∑ i : Fin ν, m i) - prefixSum m j + 1) * (r j : ℕ)) *
              QCalculus.pqBinom p q (m j + (r j : ℕ) - 1) (r j : ℕ)
  | 0, _, _, hν, _ => absurd hν (by omega)
  | 1, m, hm, _, n => by
    have hm_sum : (∑ j : Fin 1, m j) = m 0 := Fin.sum_univ_one m
    have h0_pref : prefixSum m 0 = m 0 := prefixSum_zero m
    rw [hm_sum]
    have hsing :
        (∑ r : Fin 1 → Fin (n + 1) with (∑ j : Fin 1, (r j : ℕ)) ≤ n,
          ∏ j : Fin 1,
            p ^ ((n - prefixSum (fun i ↦ (r i : ℕ)) j) * m j) *
              q ^ ((m 0 - prefixSum m j + 1) * (r j : ℕ)) *
              QCalculus.pqBinom p q (m j + (r j : ℕ) - 1) (r j : ℕ)) =
        ∑ r₀ ∈ Finset.range (n + 1),
          p ^ ((n - r₀) * m 0) * q ^ r₀ * QCalculus.pqBinom p q (m 0 + r₀ - 1) r₀ := by
      rw [Finset.sum_filter, ← Fin.sum_univ_eq_sum_range]
      refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin (n + 1))) _ _ fun r ↦ ?_
      have hrle : (r 0 : ℕ) ≤ n := Nat.lt_succ_iff.mp (r 0).2
      simp [prefixSum_zero, h0_pref, hrle]
    rw [hsing]
    have hm0 : 1 ≤ m 0 := hm 0
    simpa [Nat.add_sub_cancel, one_mul] using
      pq_multiset_vandermonde hp q hm0 (le_refl 1) n
  | ν + 2, m, hm, _, n => by
    have hm0 : 1 ≤ m 0 := hm 0
    have hm_tail : ∀ j : Fin (ν + 1), 1 ≤ (Fin.tail m) j := fun j ↦ hm j.succ
    let B : ℕ := (∑ j : Fin (ν + 1), m j.succ) + 1
    have hB_pos : 1 ≤ B := Nat.succ_pos _
    have ih : ∀ n' : ℕ,
        QCalculus.pqBinom p q ((∑ j : Fin (ν + 1), m j.succ) + n') n' =
          ∑ tl : Fin (ν + 1) → Fin (n' + 1) with
              (∑ j : Fin (ν + 1), (tl j : ℕ)) ≤ n',
            ∏ j : Fin (ν + 1),
              p ^ ((n' - prefixSum (fun i ↦ (tl i : ℕ)) j) * m j.succ) *
                q ^ (((∑ i : Fin (ν + 1), m i.succ) - prefixSum (Fin.tail m) j + 1) *
                  (tl j : ℕ)) *
                QCalculus.pqBinom p q (m j.succ + (tl j : ℕ) - 1) (tl j : ℕ) :=
      fun n' ↦ pq_hsb_repaired hp q (Fin.tail m) hm_tail (Nat.succ_pos ν) n'
    rw [Fin.sum_univ_succ]
    have hM : (m 0 + ∑ j : Fin (ν + 1), m j.succ) + n = m 0 + B - 1 + n := by
      dsimp only [B]
      omega
    rw [hM, pq_multiset_vandermonde hp q hm0 hB_pos n]
    have hlhs_expand :
        (∑ r₀ ∈ Finset.range (n + 1),
          p ^ ((n - r₀) * m 0) * q ^ (B * r₀) * QCalculus.pqBinom p q (m 0 + r₀ - 1) r₀ *
            QCalculus.pqBinom p q (B + (n - r₀) - 1) (n - r₀)) =
        ∑ r₀ : Fin (n + 1),
          ∑ tl : Fin (ν + 1) → Fin (n + 1),
            if (∑ j : Fin (ν + 1), (tl j : ℕ)) ≤ n - (r₀ : ℕ) then
              p ^ ((n - (r₀ : ℕ)) * m 0) * q ^ (B * (r₀ : ℕ)) *
                QCalculus.pqBinom p q (m 0 + (r₀ : ℕ) - 1) (r₀ : ℕ) *
                ∏ j : Fin (ν + 1),
                  p ^ ((n - (r₀ : ℕ) - prefixSum (fun i ↦ (tl i : ℕ)) j) * m j.succ) *
                    q ^ (((∑ i : Fin (ν + 1), m i.succ) - prefixSum (Fin.tail m) j + 1) *
                      (tl j : ℕ)) *
                    QCalculus.pqBinom p q (m j.succ + (tl j : ℕ) - 1) (tl j : ℕ)
            else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun r₀ _ ↦ ?_
      have harg : B + (n - (r₀ : ℕ)) - 1 = (∑ j : Fin (ν + 1), m j.succ) + (n - (r₀ : ℕ)) := by
        dsimp only [B]
        omega
      rw [harg, ih (n - (r₀ : ℕ)), Finset.mul_sum, Finset.sum_filter]
      have heq_sum :
          (∑ x : Fin (ν + 1) → Fin (n - (r₀ : ℕ) + 1),
            if (∑ j : Fin (ν + 1), (x j : ℕ)) ≤ n - (r₀ : ℕ) then
              p ^ ((n - (r₀ : ℕ)) * m 0) * q ^ (B * (r₀ : ℕ)) *
                QCalculus.pqBinom p q (m 0 + (r₀ : ℕ) - 1) (r₀ : ℕ) *
                ∏ j : Fin (ν + 1),
                  p ^ ((n - (r₀ : ℕ) - prefixSum (fun i ↦ (x i : ℕ)) j) * m j.succ) *
                    q ^ (((∑ i : Fin (ν + 1), m i.succ) - prefixSum (Fin.tail m) j + 1) *
                      (x j : ℕ)) *
                    QCalculus.pqBinom p q (m j.succ + (x j : ℕ) - 1) (x j : ℕ)
            else 0) =
          ∑ tl : Fin (ν + 1) → Fin (n + 1),
            if (∑ j : Fin (ν + 1), (tl j : ℕ)) ≤ n - (r₀ : ℕ) then
              p ^ ((n - (r₀ : ℕ)) * m 0) * q ^ (B * (r₀ : ℕ)) *
                QCalculus.pqBinom p q (m 0 + (r₀ : ℕ) - 1) (r₀ : ℕ) *
                ∏ j : Fin (ν + 1),
                  p ^ ((n - (r₀ : ℕ) - prefixSum (fun i ↦ (tl i : ℕ)) j) * m j.succ) *
                    q ^ (((∑ i : Fin (ν + 1), m i.succ) - prefixSum (Fin.tail m) j + 1) *
                      (tl j : ℕ)) *
                    QCalculus.pqBinom p q (m j.succ + (tl j : ℕ) - 1) (tl j : ℕ)
            else 0 := by
        rw [← Finset.sum_filter, ← Finset.sum_filter]
        refine Finset.sum_nbij'
          (i := fun x j ↦ ⟨(x j : ℕ), by omega⟩)
          (j := fun tl j ↦ if h : (tl j : ℕ) < n - (r₀ : ℕ) + 1 then ⟨(tl j : ℕ), h⟩ else 0)
          ?_ ?_ ?_ ?_ ?_
        · intro x hx
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp hx).2⟩)
        · intro tl htl
          have hmem := (Finset.mem_filter.mp htl).2
          have hle : ∀ j : Fin (ν + 1), (tl j : ℕ) < n - (r₀ : ℕ) + 1 := fun j ↦ by
            have h1 := Finset.single_le_sum (fun i _ ↦ Nat.zero_le (tl i : ℕ))
              (Finset.mem_univ j)
            omega
          refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
          simp_rw [hle]
          exact hmem
        · intro x _; ext j; have : (x j : ℕ) < n - (r₀ : ℕ) + 1 := (x j).2; simp [this]
        · intro tl htl
          have hmem := (Finset.mem_filter.mp htl).2
          have hle : ∀ j : Fin (ν + 1), (tl j : ℕ) < n - (r₀ : ℕ) + 1 := fun j ↦ by
            have h1 := Finset.single_le_sum (fun i _ ↦ Nat.zero_le (tl i : ℕ))
              (Finset.mem_univ j)
            omega
          ext j; simp [hle j]
        · intro x _; rfl
      rw [← heq_sum]
    rw [hlhs_expand, Finset.sum_filter,
      ← (Fin.consEquiv (fun _ : Fin (ν + 2) ↦ Fin (n + 1))).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r₀ _ ↦ Finset.sum_congr rfl fun tl _ ↦ ?_
    dsimp only [Fin.consEquiv, Equiv.coe_fn_mk]
    let r : Fin (ν + 2) → Fin (n + 1) := Fin.cons r₀ tl
    have hrsum : (∑ j : Fin (ν + 2), (r j : ℕ)) =
        (r₀ : ℕ) + ∑ j : Fin (ν + 1), (tl j : ℕ) := by
      simp [r, Fin.sum_univ_succ]
    have hr₀le : (r₀ : ℕ) ≤ n := Nat.lt_succ_iff.mp r₀.2
    have hiff :
        ((∑ j : Fin (ν + 2), (r j : ℕ)) ≤ n) ↔
          ((∑ j : Fin (ν + 1), (tl j : ℕ)) ≤ n - (r₀ : ℕ)) := by
      rw [hrsum]; omega
    by_cases hcond : (∑ j : Fin (ν + 1), (tl j : ℕ)) ≤ n - (r₀ : ℕ)
    · have hR : (∑ j : Fin (ν + 2), (r j : ℕ)) ≤ n := hiff.mpr hcond
      change (if (∑ j : Fin (ν + 1), (tl j : ℕ)) ≤ n - (r₀ : ℕ) then _ else 0) =
        if (∑ j : Fin (ν + 2), (r j : ℕ)) ≤ n then _ else 0
      refine ite_congr (propext hiff.symm) (fun _ ↦ ?_) (fun _ ↦ rfl)
      conv_rhs => rw [Fin.prod_univ_succ]
      refine congrArg₂ (· * · : ℝ → ℝ → ℝ) ?_ ?_
      · have h0 : prefixSum (fun i ↦ (Fin.cons (α := fun _ ↦ Fin (n + 1)) r₀ tl i : ℕ)) 0 =
            (r₀ : ℕ) := by
          simp [prefixSum_zero]
        have hm0_pref : prefixSum m 0 = m 0 := prefixSum_zero m
        have hB : (m 0 + ∑ i : Fin (ν + 1), m i.succ) - prefixSum m 0 + 1 = B := by
          dsimp only [B]; rw [hm0_pref]; omega
        have hcons0 : (Fin.cons (α := fun _ ↦ Fin (n + 1)) r₀ tl 0) = r₀ := rfl
        rw [hcons0, h0, hB]
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hr_pref :
            prefixSum (fun i ↦ (Fin.cons (α := fun _ ↦ Fin (n + 1)) r₀ tl i : ℕ)) j.succ =
              (r₀ : ℕ) + prefixSum (fun i ↦ (tl i : ℕ)) j := by
          have htail :
              Fin.tail (fun i ↦ (Fin.cons (α := fun _ ↦ Fin (n + 1)) r₀ tl i : ℕ)) =
                fun i ↦ (tl i : ℕ) := rfl
          rw [prefixSum_succ, htail]
          rfl
        have hm_pref : prefixSum m j.succ = m 0 + prefixSum (Fin.tail m) j :=
          prefixSum_succ m j
        have hm_tot :
            (m 0 + ∑ i : Fin (ν + 1), m i.succ) - prefixSum m j.succ + 1 =
              (∑ i : Fin (ν + 1), m i.succ) - prefixSum (Fin.tail m) j + 1 := by
          rw [hm_pref]
          omega
        have hr_rem :
            n - prefixSum (fun i ↦ (Fin.cons (α := fun _ ↦ Fin (n + 1)) r₀ tl i : ℕ)) j.succ =
              n - (r₀ : ℕ) - prefixSum (fun i ↦ (tl i : ℕ)) j := by
          rw [hr_pref]; omega
        have hconss : (Fin.cons (α := fun _ ↦ Fin (n + 1)) r₀ tl j.succ) = tl j := rfl
        rw [hconss, hr_rem, hm_tot]
    · have hR : ¬ ((∑ j : Fin (ν + 2), (r j : ℕ)) ≤ n) := fun h ↦ hcond (hiff.mp h)
      change (if (∑ j : Fin (ν + 1), (tl j : ℕ)) ≤ n - (r₀ : ℕ) then _ else 0) =
        if (∑ j : Fin (ν + 2), (r j : ℕ)) ≤ n then _ else 0
      simp only [hcond, hR, ↓reduceIte]

end SoundProp21AndThm22Repairs

end Papers.arxiv_2305_18194
