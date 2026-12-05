module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco López, "Deformed Newton's
   $(s,t)$-Binomial Series and Generating Functions of Generalized Central Binomial Coefficients
   and Generalized Catalan Numbers", arXiv:2306.07431 (v1), https://arxiv.org/abs/2306.07431.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_07431.DeformedBinomial
public import PaperLib.Analysis.QCalculus.QBinomial
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Specializations and Infinite-Product Representations of Deformed Powers

This module formalizes the finite $q$-binomial specialization of Section 1 (lines 89–93) and the
specializations and infinite-product representations of Section 3.1 (lines 370–404) of Ronald
Orozco López, *Deformed Newton's $(s,t)$-Binomial Series and Generating Functions of Generalized
Central Binomial Coefficients and Generalized Catalan Numbers* (`arXiv:2306.07431v1`), under
standard Lean axioms.

## Main declarations

- `deformedBinomPow_pq_gauss`: the $(p,q)$-Gauss binomial formula (`eqn_gauss_bin`, lines
  370–373) for $(x \oplus_{p,q} (-a))_{p+q,-pq}^{(n)} = (x \ominus a)_{p,q}^n$.
- `deformedBinomPow_jhc`, `deformedBinomPow_jhc_swap`, `deformedBinomPow_was`,
  `deformedBinomPow_golden`: Jackson–Hahn–Cigler $q$-addition, Ward–Al-Salam $q$-addition, and
  Golden Binomial specializations, plus `QAnalogue.qBinom` bridges
  (`fibonomial_one_add_q_eq_qBinom`, `deformedBinomPow_jhc_qBinom`,
  `deformedBinomPow_was_qBinom`).
- `pqAddPow_one_q_eq_qBinom`, `deformedBinomPow_q_binom`: the finite $q$-binomial theorem
  (lines 89–93) connecting the $(1 + q, -q, 1, q)$ specialization to `pqAddPow` and
  `QAnalogue.qBinom`.
- `classicalBinomPow`, `deformedBinomPow_classical`: $(u,v)$-deformed classical power at
  $(s, t) = (2, -1)$.
- `deformedInfProd`, `deformedSubInfProd`, `deformedBinomPow_phi_eq_div_infProd`:
  infinite-product representations (`eqn_power_inf`) for integer exponents $n \in \mathbb{N}$.
- `phi_one_add_q`, `phi'_one_add_q`, `deformedInfProd_one_add_q_eq`,
  `deformedBinomSeries_q_analog_eq_div_infProd`: complex-exponent $q$-analog extension at
  $(s, t) = (1 + q, -q)$ for $\lVert q \rVert < 1$ via `QCalculus.tsum_qBinomial`.
- `not_multipliable_deformedInfProd_of_norm_gt_one`,
  `not_hasProd_ne_zero_deformedInfProd_of_norm_gt_one`,
  `deformedBinomPow_phi_eq_div_infProd_witness`: divergence for
  $\lvert \varphi_{s,t} \rvert > 1$, $\lvert \varphi'_{s,t} \rvert < \lvert \varphi_{s,t} \rvert$,
  and joint non-vacuity witnesses at $(s, t, x, y, n) = (3/2, -1/2, 1, 1/3, 2)$.

## Source correspondence

- Section 1 (lines 89–93): `pqAddPow_one_q_eq_qBinom`, `deformedBinomPow_q_binom`.
- Section 3.1 (`eqn_gauss_bin`, lines 370–404): `deformedBinomPow_pq_gauss`,
  `deformedBinomPow_jhc`, `deformedBinomPow_jhc_swap`, `deformedBinomPow_was`,
  `deformedBinomPow_golden`, `classicalBinomPow`, `deformedBinomPow_classical`,
  `deformedInfProd`, `deformedSubInfProd`, `deformedBinomPow_phi_eq_div_infProd`,
  `deformedBinomSeries_q_analog_eq_div_infProd`.
-/

namespace Papers.arxiv_2306_07431

open Filter Topology

public section

/-! ### Classical, Golden, $(p,q)$-Gauss, and $q$-Addition Specializations -/

/-- The $(p,q)$-Gauss binomial formula (`eqn_gauss_bin`, lines 370–373): for nonzero
$p, q \in \mathbb{C}$ with $p \ne q$ and $p^k \ne q^k$ for all $k \ge 1$,
$(x \oplus_{p,q} (-a))_{p+q,-pq}^{(n)} = (x \ominus a)_{p,q}^n$. -/
theorem deformedBinomPow_pq_gauss {p q : ℂ} (hp : p ≠ 0) (hq : q ≠ 0) (hpq : p ≠ q)
    (hpow : ∀ k : ℕ, 1 ≤ k → p ^ k ≠ q ^ k) (x a : ℂ) (n : ℕ) :
    deformedBinomPow (p + q) (-p * q) p q x (-a) n = pqSubPow p q x a n := by
  have ht : -p * q ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hp) hq
  have hd : (p + q) ^ 2 + 4 * (-p * q) ≠ 0 := by
    rw [show (p + q) ^ 2 + 4 * (-p * q) = (p - q) ^ 2 by ring]
    exact pow_ne_zero 2 (sub_ne_zero.mpr hpq)
  have hfk : ∀ k : ℕ, 1 ≤ k → genFib (p + q) (-p * q) k ≠ 0 := fun k hk => by
    rw [genFib_natCast hd]
    intro h0
    have hmul := genFibSeq_pq p q k
    rw [h0, mul_zero] at hmul
    exact hpow k hk (sub_eq_zero.mp hmul.symm)
  have hsum := phi_add_phi' (p + q) (-p * q)
  have hprod := phi_mul_phi' (p + q) (-p * q)
  have hroot : (phi (p + q) (-p * q) - p) * (phi (p + q) (-p * q) - q) = 0 := by
    linear_combination phi (p + q) (-p * q) * hsum - hprod
  rcases mul_eq_zero.mp hroot with hp_eq | hq_eq
  · have hφ : phi (p + q) (-p * q) = p := sub_eq_zero.mp hp_eq
    have hφ' : phi' (p + q) (-p * q) = q := by linear_combination hsum - hφ
    have hsub := deformedSubBinomPow_phi_eq_pqSubPow ht hd hfk x a n
    rwa [hφ, hφ'] at hsub
  · have hφ : phi (p + q) (-p * q) = q := sub_eq_zero.mp hq_eq
    have hφ' : phi' (p + q) (-p * q) = p := by linear_combination hsum - hφ
    have hadd := deformedAddBinomPow_phi_eq_pqAddPow ht hd hfk (-a) x n
    rw [hφ, hφ', pqAddPow_def] at hadd
    rw [deformedBinomPow_symm hfk, hadd, pqSubPow_def]
    refine Finset.prod_congr rfl fun k _ => ?_
    ring

/-- Jackson–Hahn–Cigler $q$-addition specialization (line 376):
$(x \oplus_{q,1} y)_{1+q,-q}^{(n)} =
\sum_{k=0}^n \fibonomial{n}{k}_{1+q,-q} q^{\binom{n-k}{2}} x^{n-k} y^k$. -/
theorem deformedBinomPow_jhc (q x y : ℂ) (n : ℕ) :
    deformedBinomPow (1 + q) (-q) q 1 x y n =
      ∑ k ∈ Finset.range (n + 1),
        fibonomial (1 + q) (-q) n k * q ^ ((n - k).choose 2) * x ^ (n - k) * y ^ k := by
  simp only [deformedBinomPow_def]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [chooseTwo_nat_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), Complex.cpow_natCast,
    Complex.one_cpow, mul_one]

/-- Swapped Jackson–Hahn–Cigler $q$-addition specialization (line 376):
$(x \oplus_{1,q} y)_{1+q,-q}^{(n)} =
\sum_{k=0}^n \fibonomial{n}{k}_{1+q,-q} q^{\binom{k}{2}} x^{n-k} y^k$. -/
theorem deformedBinomPow_jhc_swap (q x y : ℂ) (n : ℕ) :
    deformedBinomPow (1 + q) (-q) 1 q x y n =
      ∑ k ∈ Finset.range (n + 1),
        fibonomial (1 + q) (-q) n k * q ^ (k.choose 2) * x ^ (n - k) * y ^ k := by
  simp only [deformedBinomPow_def]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.one_cpow, mul_one, chooseTwo_natCast, Complex.cpow_natCast]

/-- Ward–Al-Salam $q$-addition specialization (line 380):
$(x \oplus_{1,1} y)_{1+q,-q}^{(n)} =
\sum_{k=0}^n \fibonomial{n}{k}_{1+q,-q} x^{n-k} y^k$. -/
theorem deformedBinomPow_was (q x y : ℂ) (n : ℕ) :
    deformedBinomPow (1 + q) (-q) 1 1 x y n =
      ∑ k ∈ Finset.range (n + 1), fibonomial (1 + q) (-q) n k * x ^ (n - k) * y ^ k := by
  simp only [deformedBinomPow_def]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.one_cpow, Complex.one_cpow, mul_one, mul_one]

/-- Golden Binomial specialization (line 384):
$(x \oplus_{-1,1} y)_{1,1}^{(n)} =
\sum_{k=0}^n \fibonomial{n}{k}_{1,1} (-1)^{\binom{k}{2}} x^k y^{n-k}$. -/
theorem deformedBinomPow_golden (x y : ℂ) (n : ℕ) :
    deformedBinomPow 1 1 (-1) 1 x y n =
      ∑ k ∈ Finset.range (n + 1),
        fibonomial 1 1 n k * (-1 : ℂ) ^ (k.choose 2) * x ^ k * y ^ (n - k) := by
  have hfk : ∀ k : ℕ, 1 ≤ k → genFib 1 1 k ≠ 0 := fun k hk => by
    rw [genFib_natCast (by norm_num), genFibSeq_def,
      LinearRecurrence.lucasU_one_neg_one_eq_fib]
    exact Nat.cast_ne_zero.mpr (Nat.fib_pos.mpr hk).ne'
  rw [deformedBinomPow_symm hfk (-1) 1 x y n, deformedBinomPow_def]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.one_cpow, mul_one, chooseTwo_natCast, Complex.cpow_natCast]
  ring

private lemma genFibSeq_one_add_q (q : ℂ) (m : ℕ) :
    genFibSeq (1 + q) (-q) m = QAnalogue.qInt q m := by
  induction m using Nat.twoStepInduction with
  | zero => simp [QAnalogue.qInt_zero]
  | one => simp [QAnalogue.qInt_one_right]
  | more j ih1 ih2 =>
    rw [genFibSeq_succ_succ, ih1, ih2, show j + 2 = (j + 1) + 1 by rfl,
      QAnalogue.qInt_succ q (j + 1), QAnalogue.qInt_succ q j]
    ring

private lemma prod_qInt_sub_eq_qBinom_mul_qFactorial (q : ℂ) :
    ∀ k n : ℕ, k ≤ n →
      (∏ j ∈ Finset.range k, QAnalogue.qInt q (n - j)) =
        QAnalogue.qBinom q n k * QAnalogue.qFactorial q k
  | 0, _, _ => by simp [QAnalogue.qBinom_zero_right, QAnalogue.qFactorial_zero]
  | k + 1, n, hkn => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have ih := prod_qInt_sub_eq_qBinom_mul_qFactorial q k m (by omega)
    have hshift :
        (∏ j ∈ Finset.range k, QAnalogue.qInt q (m + 1 - (j + 1))) =
          ∏ j ∈ Finset.range k, QAnalogue.qInt q (m - j) :=
      Finset.prod_congr rfl fun j _ => by rw [Nat.succ_sub_succ]
    rw [Finset.prod_range_succ', Nat.sub_zero, QAnalogue.qFactorial_succ, hshift, ih,
      mul_comm _ (QAnalogue.qInt q (m + 1)), ← mul_assoc, ← QAnalogue.qBinom_succ_mul_qInt]
    ring

/-- Identification of the $(1 + q, -q)$-fibonomial coefficient with `QAnalogue.qBinom q n k` for
$q \ne 1$ and $[k]_q! \ne 0$. -/
theorem fibonomial_one_add_q_eq_qBinom {q : ℂ} (hq1 : q ≠ 1) {n k : ℕ}
    (hk : QAnalogue.qFactorial q k ≠ 0) :
    fibonomial (1 + q) (-q) n k = QAnalogue.qBinom q n k := by
  have hd : (1 + q) ^ 2 + 4 * (-q) ≠ 0 := by
    rw [show (1 + q) ^ 2 + 4 * (-q) = (1 - q) ^ 2 by ring]
    exact pow_ne_zero 2 (sub_ne_zero.mpr hq1.symm)
  by_cases hnk : n < k
  · rw [fibonomial_nat_of_lt _ _ hnk, QAnalogue.qBinom_eq_zero_of_lt _ hnk]
  · have hkn : k ≤ n := Nat.le_of_not_lt hnk
    have hfac : genFibFactorial (1 + q) (-q) k = QAnalogue.qFactorial q k := by
      simp only [genFibFactorial_def, QAnalogue.qFactorial_def]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [show (j : ℂ) + 1 = ((j + 1 : ℕ) : ℂ) by push_cast; rfl, genFib_natCast hd,
        genFibSeq_one_add_q]
    have hnum : (∏ j ∈ Finset.range k, genFib (1 + q) (-q) ((n : ℂ) - j)) =
        ∏ j ∈ Finset.range k, QAnalogue.qInt q (n - j) :=
      Finset.prod_congr rfl fun j hj => by
        rw [← Nat.cast_sub ((Finset.mem_range.mp hj).le.trans hkn), genFib_natCast hd,
          genFibSeq_one_add_q]
    rw [fibonomial_def, hnum, hfac, prod_qInt_sub_eq_qBinom_mul_qFactorial q k n hkn,
      mul_div_cancel_right₀ _ hk]

/-- Bridge between Jackson–Hahn–Cigler $q$-addition and `QAnalogue.qBinom` (line 376) for
$\lVert q \rVert < 1$:
$(x \oplus_{q,1} y)_{1+q,-q}^{(n)} =
\sum_{k=0}^n \binom{n}{k}_q q^{\binom{k}{2}} x^k y^{n-k}$. -/
theorem deformedBinomPow_jhc_qBinom {q : ℂ} (hq : ‖q‖ < 1) (x y : ℂ) (n : ℕ) :
    deformedBinomPow (1 + q) (-q) q 1 x y n =
      ∑ k ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n k * q ^ (k.choose 2) * x ^ k * y ^ (n - k) := by
  have hq1 : q ≠ 1 := by rintro rfl; norm_num at hq
  rw [deformedBinomPow_jhc, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hfac := QCalculus.qFactorial_ne_zero_of_norm_lt_one hq (n - k)
  rw [show n + 1 - 1 - k = n - k by omega, fibonomial_one_add_q_eq_qBinom hq1 hfac,
    QAnalogue.qBinom_sub_self q hkn, Nat.sub_sub_self hkn]

/-- Bridge between Ward–Al-Salam $q$-addition and `QAnalogue.qBinom` (line 380) for
$\lVert q \rVert < 1$:
$(x \oplus_{1,1} y)_{1+q,-q}^{(n)} = \sum_{k=0}^n \binom{n}{k}_q x^k y^{n-k}$. -/
theorem deformedBinomPow_was_qBinom {q : ℂ} (hq : ‖q‖ < 1) (x y : ℂ) (n : ℕ) :
    deformedBinomPow (1 + q) (-q) 1 1 x y n =
      ∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom q n k * x ^ k * y ^ (n - k) := by
  have hq1 : q ≠ 1 := by rintro rfl; norm_num at hq
  rw [deformedBinomPow_was, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hfac := QCalculus.qFactorial_ne_zero_of_norm_lt_one hq (n - k)
  rw [show n + 1 - 1 - k = n - k by omega, fibonomial_one_add_q_eq_qBinom hq1 hfac,
    QAnalogue.qBinom_sub_self q hkn, Nat.sub_sub_self hkn]

/-- Finite $q$-binomial theorem (lines 89–93) in post-quantum form:
$(1 \oplus z)_{1,q}^n = \prod_{k=0}^{n-1}(1 + q^k z) =
\sum_{k=0}^n q^{\binom{k}{2}} \binom{n}{k}_q z^k$ for all $q, z \in \mathbb{C}$ and
$n \in \mathbb{N}$. -/
theorem pqAddPow_one_q_eq_qBinom (q z : ℂ) (n : ℕ) :
    pqAddPow 1 q 1 z n =
      ∑ k ∈ Finset.range (n + 1), q ^ (k.choose 2) * QAnalogue.qBinom q n k * z ^ k := by
  induction n with
  | zero => simp [pqAddPow_def]
  | succ n ih =>
    rw [pqAddPow_def, Finset.prod_range_succ, ← pqAddPow_def, ih, one_pow, one_mul]
    have hterm : ∀ k ∈ Finset.range (n + 1),
        q ^ ((k + 1).choose 2) * QAnalogue.qBinom q (n + 1) (k + 1) * z ^ (k + 1) =
          q ^ ((k + 1).choose 2) * QAnalogue.qBinom q n (k + 1) * z ^ (k + 1) +
            (q ^ (k.choose 2) * QAnalogue.qBinom q n k * z ^ k) * (q ^ n * z) := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hch : (k + 1).choose 2 = k.choose 2 + k := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      have hadd : k + (n - k) = n := Nat.add_sub_cancel' hkn
      rw [QAnalogue.qBinom_succ_succ', mul_add, add_mul, hch, pow_add, pow_add, pow_succ]
      have hpow : q ^ k * q ^ (n - k) = q ^ n := by rw [← pow_add, hadd]
      linear_combination q ^ (k.choose 2) * QAnalogue.qBinom q n k * z ^ k * z * hpow
    have htop :
        ∑ k ∈ Finset.range (n + 1),
            q ^ ((k + 1).choose 2) * QAnalogue.qBinom q n (k + 1) * z ^ (k + 1) =
          ∑ k ∈ Finset.range n,
            q ^ ((k + 1).choose 2) * QAnalogue.qBinom q n (k + 1) * z ^ (k + 1) := by
      rw [Finset.sum_range_succ, QAnalogue.qBinom_eq_zero_of_lt q (Nat.lt_succ_self n)]
      simp
    have hsplit :
        (∑ k ∈ Finset.range (n + 1), q ^ (k.choose 2) * QAnalogue.qBinom q n k * z ^ k) =
          1 + ∑ k ∈ Finset.range n,
            q ^ ((k + 1).choose 2) * QAnalogue.qBinom q n (k + 1) * z ^ (k + 1) := by
      rw [Finset.sum_range_succ']
      simp [add_comm]
    have hrhs :
        (∑ k ∈ Finset.range (n + 2), q ^ (k.choose 2) * QAnalogue.qBinom q (n + 1) k * z ^ k) =
          (∑ k ∈ Finset.range n,
              q ^ ((k + 1).choose 2) * QAnalogue.qBinom q n (k + 1) * z ^ (k + 1)) +
            (∑ k ∈ Finset.range (n + 1), q ^ (k.choose 2) * QAnalogue.qBinom q n k * z ^ k) *
              (q ^ n * z) + 1 := by
      rw [Finset.sum_range_succ', Finset.sum_congr rfl hterm, Finset.sum_add_distrib, htop,
        ← Finset.sum_mul]
      simp only [Nat.choose_zero_succ, pow_zero, QAnalogue.qBinom_zero_right, mul_one]
    rw [hrhs, hsplit]
    ring

/-- Finite $q$-binomial theorem (lines 89–93) connecting the repaired $(s, t, u, v) =
(1 + q, -q, 1, q)$ specialization of Eq. (`eqn_st_bin_theo`) to `pqAddPow` and `QAnalogue.qBinom`
for $\lVert q \rVert < 1$ (note that `main.tex` line 89 prints $s = u = q, t = v = 1$):
$(1 \oplus_{1,q} z)_{1+q,-q}^{(n)} = \prod_{k=0}^{n-1}(1 + q^k z) =
\sum_{k=0}^n q^{\binom{k}{2}} \binom{n}{k}_q z^k$. -/
theorem deformedBinomPow_q_binom {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) (n : ℕ) :
    deformedBinomPow (1 + q) (-q) 1 q 1 z n = pqAddPow 1 q 1 z n ∧
      deformedBinomPow (1 + q) (-q) 1 q 1 z n =
        ∑ k ∈ Finset.range (n + 1), q ^ (k.choose 2) * QAnalogue.qBinom q n k * z ^ k := by
  have hq1 : q ≠ 1 := by rintro rfl; norm_num at hq
  have hsum :
      deformedBinomPow (1 + q) (-q) 1 q 1 z n =
        ∑ k ∈ Finset.range (n + 1), q ^ (k.choose 2) * QAnalogue.qBinom q n k * z ^ k := by
    rw [deformedBinomPow_jhc_swap]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [fibonomial_one_add_q_eq_qBinom hq1 (QCalculus.qFactorial_ne_zero_of_norm_lt_one hq k),
      one_pow, mul_one]
    ring
  exact ⟨hsum.trans (pqAddPow_one_q_eq_qBinom q z n).symm, hsum⟩

/-- Classical $(u,v)$-deformed $n$-th power
$(x \oplus_{u,v} y)^{(n)} =
\sum_{k=0}^n \binom{n}{k} u^{\binom{n-k}{2}} v^{\binom{k}{2}} x^{n-k} y^k$
(line 388, corresponding to the degenerate $(s, t) = (2, -1)$ limit where $\{m\}_{2,-1} = m$). -/
noncomputable def classicalBinomPow (u v x y : ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1),
    (n.choose k : ℂ) * u ^ ((n - k).choose 2) * v ^ (k.choose 2) * x ^ (n - k) * y ^ k

lemma classicalBinomPow_def (u v x y : ℂ) (n : ℕ) :
    classicalBinomPow u v x y n =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) * u ^ ((n - k).choose 2) * v ^ (k.choose 2) * x ^ (n - k) * y ^ k := by
  rfl

/-- Classical specialization $(s, t) = (2, -1)$ (line 388): evaluating the sequence-based
$(2, -1)$-fibonomials
$\frac{\prod_{j=0}^{k-1} \{n-j\}_{2,-1}}{\prod_{j=0}^{k-1} \{j+1\}_{2,-1}} = \binom{n}{k}$
recovers `classicalBinomPow`. -/
theorem deformedBinomPow_classical (u v x y : ℂ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
        ((∏ j ∈ Finset.range k, genFibSeq (2 : ℂ) (-1) (n - j)) /
          (∏ j ∈ Finset.range k, genFibSeq (2 : ℂ) (-1) (j + 1))) *
          u ^ chooseTwo (n - k) * v ^ chooseTwo k * x ^ (n - k) * y ^ k) =
      classicalBinomPow u v x y n := by
  have hseq : ∀ m : ℕ, genFibSeq (2 : ℂ) (-1) m = m := fun m => by
    induction m using Nat.twoStepInduction with
    | zero => simp
    | one => simp
    | more j ih1 ih2 => rw [genFibSeq_succ_succ, ih1, ih2]; push_cast; ring
  have hden : ∀ k : ℕ,
      (∏ j ∈ Finset.range k, genFibSeq (2 : ℂ) (-1) (j + 1)) = (k.factorial : ℂ) := fun k => by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, ih, hseq (m + 1), Nat.factorial_succ]; push_cast; ring
  simp only [classicalBinomPow_def]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hnum : (∏ j ∈ Finset.range k, genFibSeq (2 : ℂ) (-1) (n - j)) =
      (n.descFactorial k : ℂ) := by
    rw [Nat.descFactorial_eq_prod_range]; push_cast
    exact Finset.prod_congr rfl fun j _ => hseq (n - j)
  have hbin : (n.descFactorial k : ℂ) / (k.factorial : ℂ) = (n.choose k : ℂ) := by
    rw [Nat.choose_eq_descFactorial_div_factorial,
      Nat.cast_div (Nat.factorial_dvd_descFactorial n k)
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
  rw [hnum, hden k, hbin, chooseTwo_nat_sub hkn, chooseTwo_natCast, Complex.cpow_natCast,
    Complex.cpow_natCast]

/-! ### Infinite-Product Representations (Lines 390–404) -/

/-- The infinite product $(x \oplus_{\varphi, \varphi'} y)_{s,t}^{(\infty)} =
\prod_{k=0}^\infty (\varphi_{s,t}^k x + \varphi'_{s,t}{}^k y)$ (line 393). -/
noncomputable def deformedInfProd (s t x y : ℂ) : ℂ :=
  ∏' k : ℕ, (phi s t ^ k * x + phi' s t ^ k * y)

/-- The difference infinite product $(x \ominus_{\varphi, \varphi'} y)_{s,t}^{(\infty)} =
(x \oplus_{\varphi, \varphi'} (-y))_{s,t}^{(\infty)}$ (line 392). -/
noncomputable def deformedSubInfProd (s t x y : ℂ) : ℂ :=
  deformedInfProd s t x (-y)

lemma deformedInfProd_def (s t x y : ℂ) :
    deformedInfProd s t x y = ∏' k : ℕ, (phi s t ^ k * x + phi' s t ^ k * y) := by rfl

lemma deformedSubInfProd_def (s t x y : ℂ) :
    deformedSubInfProd s t x y = deformedInfProd s t x (-y) := by rfl

lemma deformedSubInfProd_eq_tprod (s t x y : ℂ) :
    deformedSubInfProd s t x y = ∏' k : ℕ, (phi s t ^ k * x - phi' s t ^ k * y) := by
  simp only [deformedSubInfProd_def, deformedInfProd_def, mul_neg, sub_eq_add_neg]

/-- Telescopic infinite-product identity (`eqn_power_inf`, line 397):
$(x \oplus_{\varphi, \varphi'} y)_{s,t}^{(n)} =
\frac{(x \oplus_{\varphi, \varphi'} y)_{s,t}^{(\infty)}}
{(x \varphi_{s,t}^n \oplus_{\varphi, \varphi'} y \varphi'_{s,t}{}^n)_{s,t}^{(\infty)}}$
for $n \in \mathbb{N}$ under multipliability and nonvanishing of the denominator. -/
theorem deformedBinomPow_phi_eq_div_infProd {s t : ℂ} (ht : t ≠ 0) (hd : s ^ 2 + 4 * t ≠ 0)
    (hfk : ∀ k : ℕ, 1 ≤ k → genFib s t k ≠ 0) (x y : ℂ) (n : ℕ)
    (hmult : Multipliable (fun k : ℕ =>
      phi s t ^ k * (x * phi s t ^ n) + phi' s t ^ k * (y * phi' s t ^ n)))
    (hden : deformedInfProd s t (x * phi s t ^ n) (y * phi' s t ^ n) ≠ 0) :
    deformedBinomPow s t (phi s t) (phi' s t) x y n =
      deformedInfProd s t x y / deformedInfProd s t (x * phi s t ^ n) (y * phi' s t ^ n) := by
  let f : ℕ → ℂ := fun k => phi s t ^ k * x + phi' s t ^ k * y
  have hshift : (fun k : ℕ => f (k + n)) =
      fun k : ℕ => phi s t ^ k * (x * phi s t ^ n) + phi' s t ^ k * (y * phi' s t ^ n) := by
    ext k; dsimp only [f]; rw [pow_add, pow_add]; ring
  have hprod_split := (hshift ▸ hmult).prod_mul_tprod_nat_mul'
  have hfin : (∏ i ∈ Finset.range n, f i) = deformedBinomPow s t (phi s t) (phi' s t) x y n := by
    rw [deformedAddBinomPow_phi_eq_pqAddPow ht hd hfk, pqAddPow_def]
  rw [hfin, hshift] at hprod_split
  rw [deformedInfProd_def, deformedInfProd_def]
  exact eq_div_of_mul_eq hden hprod_split

/-- Difference version of `eqn_power_inf` (lines 392 and 397):
$(x \ominus_{\varphi, \varphi'} y)_{s,t}^{(n)} =
\frac{(x \ominus_{\varphi, \varphi'} y)_{s,t}^{(\infty)}}
{(x \varphi_{s,t}^n \ominus_{\varphi, \varphi'} y \varphi'_{s,t}{}^n)_{s,t}^{(\infty)}}$. -/
theorem deformedSubBinomPow_phi_eq_div_subInfProd {s t : ℂ} (ht : t ≠ 0) (hd : s ^ 2 + 4 * t ≠ 0)
    (hfk : ∀ k : ℕ, 1 ≤ k → genFib s t k ≠ 0) (x y : ℂ) (n : ℕ)
    (hmult : Multipliable (fun k : ℕ =>
      phi s t ^ k * (x * phi s t ^ n) - phi' s t ^ k * (y * phi' s t ^ n)))
    (hden : deformedSubInfProd s t (x * phi s t ^ n) (y * phi' s t ^ n) ≠ 0) :
    deformedBinomPow s t (phi s t) (phi' s t) x (-y) n =
      deformedSubInfProd s t x y /
        deformedSubInfProd s t (x * phi s t ^ n) (y * phi' s t ^ n) := by
  have hmult' : Multipliable (fun k : ℕ =>
      phi s t ^ k * (x * phi s t ^ n) + phi' s t ^ k * (-y * phi' s t ^ n)) := by
    simpa [mul_neg, neg_mul, sub_eq_add_neg] using hmult
  have hden' : deformedInfProd s t (x * phi s t ^ n) (-y * phi' s t ^ n) ≠ 0 := by
    simpa [deformedSubInfProd_def, neg_mul] using hden
  simpa [deformedSubInfProd_def, neg_mul] using
    deformedBinomPow_phi_eq_div_infProd ht hd hfk x (-y) n hmult' hden'

/-! ### Complex-Exponent $q$-Analog Extension and Convergence Boundaries -/

/-- For $\lVert q \rVert < 1$, the principal characteristic root at $(s, t) = (1 + q, -q)$ is
$\varphi_{1+q,-q} = 1$. -/
theorem phi_one_add_q {q : ℂ} (hq : ‖q‖ < 1) : phi (1 + q) (-q) = 1 := by
  have hre : 0 < (1 - q).re := by
    have hle := Complex.re_le_norm q
    simp only [Complex.sub_re, Complex.one_re]; linarith
  have harg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre))
  have hsqrt : ((1 + q) ^ 2 + 4 * (-q)) ^ ((1 : ℂ) / 2) = 1 - q := by
    rw [show (1 + q) ^ 2 + 4 * (-q) = (1 - q) ^ (2 : ℕ) by ring,
      show (1 : ℂ) / 2 = ((2 : ℕ)⁻¹ : ℂ) by norm_num]
    exact Complex.pow_cpow_nat_inv
      (by simpa using harg.1) (by simpa using harg.2.le)
  rw [phi_def, hsqrt]; ring

/-- For $\lVert q \rVert < 1$, the conjugate characteristic root at $(s, t) = (1 + q, -q)$ is
$\varphi'_{1+q,-q} = q$. -/
theorem phi'_one_add_q {q : ℂ} (hq : ‖q‖ < 1) : phi' (1 + q) (-q) = q := by
  have hsum := phi_add_phi' (1 + q) (-q)
  rw [phi_one_add_q hq] at hsum; linear_combination hsum

/-- Identification of the $(1 + q, -q)$-infinite product with `TauCeti.qPochhammerInf` for
$\lVert q \rVert < 1$:
$(1 \oplus_{\varphi, \varphi'} z)_{1+q,-q}^{(\infty)} = (-z; q)_\infty$. -/
theorem deformedInfProd_one_add_q_eq {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    deformedInfProd (1 + q) (-q) 1 z = TauCeti.qPochhammerInf (-z) q := by
  let f : ℕ → ℂ := fun k => 1 - q ^ k * (-z)
  have hsplit := (by simpa [f] using TauCeti.multipliable_one_sub_pow_mul hq (-z) :
    Multipliable (fun n : ℕ => f (n + 1))).prod_mul_tprod_nat_mul'
  simp only [Finset.prod_range_one, f, pow_zero, one_mul] at hsplit
  rw [deformedInfProd_def, TauCeti.qPochhammerInf_def, hsplit]
  exact tprod_congr fun k => by
    rw [phi_one_add_q hq, phi'_one_add_q hq, one_pow, one_mul]; ring

/-- Difference infinite product as `TauCeti.qPochhammerInf` for $\lVert q \rVert < 1$:
$(1 \ominus_{\varphi, \varphi'} z)_{1+q,-q}^{(\infty)} = (z; q)_\infty$. -/
theorem deformedSubInfProd_one_add_q_eq {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    deformedSubInfProd (1 + q) (-q) 1 z = TauCeti.qPochhammerInf z q := by
  rw [deformedSubInfProd_def, deformedInfProd_one_add_q_eq hq, neg_neg]

private lemma qBinomial_term_eq_deformedBinom_term {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (z α : ℂ) (k : ℕ) :
    fibonomial (1 + q) (-q) α k * 1 ^ chooseTwo (α - k) * q ^ chooseTwo k *
        1 ^ (α - k) * z ^ k =
      TauCeti.qPochhammer (q ^ (-α)) q k / TauCeti.qPochhammer q q k * (-(q ^ α * z)) ^ k := by
  have hφ := phi_one_add_q hq
  have hφ' := phi'_one_add_q hq
  have h1qk : (1 - q) ^ k ≠ 0 := pow_ne_zero k (sub_ne_zero.mpr fun h => by
    rw [← h] at hq; norm_num at hq)
  have hfib : ∀ β : ℂ, genFib (1 + q) (-q) β = (1 - q ^ β) / (1 - q) := fun β => by
    rw [genFib_def, hφ, hφ', Complex.one_cpow]
  have hnum : (∏ j ∈ Finset.range k, genFib (1 + q) (-q) (α - j)) =
      (∏ j ∈ Finset.range k, (1 - q ^ (α - j))) / (1 - q) ^ k := by
    simp only [hfib, Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
  have hden : genFibFactorial (1 + q) (-q) k = TauCeti.qPochhammer q q k / (1 - q) ^ k := by
    simp only [genFibFactorial_def, hfib, Finset.prod_div_distrib, Finset.prod_const,
      Finset.card_range, TauCeti.qPochhammer_def]
    congr 1; refine Finset.prod_congr rfl fun j _ => ?_
    rw [show ((j : ℂ) + 1) = ((j + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.cpow_natCast,
      pow_succ']
  have hterm : ∀ j ∈ Finset.range k,
      1 - q ^ (α - j) = (-(q ^ α) * q ^ (-(j : ℂ))) * (1 - q ^ (-α) * q ^ j) := fun j _ => by
    have hj1 : q ^ α * q ^ (-(j : ℂ)) = q ^ (α - j) := by
      rw [← Complex.cpow_add _ _ hq0, sub_eq_add_neg]
    have hj2 : q ^ α * q ^ (-α) = 1 := by
      rw [← Complex.cpow_add _ _ hq0, add_neg_cancel, Complex.cpow_zero]
    have hj3 : q ^ (-(j : ℂ)) * (q ^ j : ℂ) = 1 := by
      rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ hq0, neg_add_cancel, Complex.cpow_zero]
    calc
      1 - q ^ (α - j) = -(q ^ α * q ^ (-(j : ℂ))) +
          (q ^ α * q ^ (-α)) * (q ^ (-(j : ℂ)) * q ^ j) := by rw [hj1, hj2, hj3]; ring
      _ = (-(q ^ α) * q ^ (-(j : ℂ))) * (1 - q ^ (-α) * q ^ j) := by ring
  have hpow_neg : ∀ m : ℕ, (∏ j ∈ Finset.range m, q ^ (-(j : ℂ))) =
      q ^ (-((m.choose 2 : ℕ) : ℂ)) := fun m => by
    induction m with
    | zero => simp
    | succ r ih =>
      rw [Finset.prod_range_succ, ih, ← Complex.cpow_add _ _ hq0, Nat.choose_succ_succ,
        Nat.choose_one_right]
      congr 1; push_cast; ring
  have hprod_num : (∏ j ∈ Finset.range k, (1 - q ^ (α - j))) =
      (-(q ^ α)) ^ k * q ^ (-((k.choose 2 : ℕ) : ℂ)) * TauCeti.qPochhammer (q ^ (-α)) q k := by
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_range, hpow_neg k, TauCeti.qPochhammer_def]
  have hq_ch : q ^ (-((k.choose 2 : ℕ) : ℂ)) * q ^ chooseTwo k = 1 := by
    rw [chooseTwo_natCast, ← Complex.cpow_add _ _ hq0, neg_add_cancel, Complex.cpow_zero]
  rw [Complex.one_cpow, Complex.one_cpow, mul_one, mul_one, fibonomial_def, hnum, hden]
  rw [show (∏ j ∈ Finset.range k, (1 - q ^ (α - j))) / (1 - q) ^ k /
      (TauCeti.qPochhammer q q k / (1 - q) ^ k) =
      (∏ j ∈ Finset.range k, (1 - q ^ (α - j))) / TauCeti.qPochhammer q q k by
    field_simp [h1qk], hprod_num]
  simp only [div_mul_eq_mul_div]; congr 1
  calc
    (-(q ^ α)) ^ k * q ^ (-((k.choose 2 : ℕ) : ℂ)) *
        TauCeti.qPochhammer (q ^ (-α)) q k * q ^ chooseTwo k * z ^ k =
      TauCeti.qPochhammer (q ^ (-α)) q k *
        (q ^ (-((k.choose 2 : ℕ) : ℂ)) * q ^ chooseTwo k) *
        ((-(q ^ α)) ^ k * z ^ k) := by ring
    _ = TauCeti.qPochhammer (q ^ (-α)) q k * (-(q ^ α * z)) ^ k := by
      rw [hq_ch, mul_one, ← mul_pow]; ring

/-- Complex-exponent $q$-analog infinite-product identity (`main.tex` line 402 at
$(s, t, u, v, x, y) = (1 + q, -q, 1, q, 1, z)$): for $\lVert q \rVert < 1$,
$\alpha \in \mathbb{C}$, and $\lVert q^\alpha z \rVert < 1$,
$(1 \oplus_{1,q} z)_{1+q,-q}^{(\alpha)} =
\frac{(1 \oplus_{\varphi, \varphi'} z)_{1+q,-q}^{(\infty)}}
{(1 \oplus_{\varphi, \varphi'} q^\alpha z)_{1+q,-q}^{(\infty)}}$
via `QCalculus.tsum_qBinomial`. -/
theorem deformedBinomSeries_q_analog_eq_div_infProd {q z : ℂ} (hq : ‖q‖ < 1)
    (α : ℂ) (hz : ‖q ^ α * z‖ < 1) :
    deformedBinomSeries (1 + q) (-q) 1 q 1 z α =
      deformedInfProd (1 + q) (-q) 1 z / deformedInfProd (1 + q) (-q) 1 (q ^ α * z) := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [deformedInfProd_one_add_q_eq hq, deformedInfProd_one_add_q_eq hq,
      TauCeti.qPochhammerInf_zero_right, TauCeti.qPochhammerInf_zero_right]
    simp only [add_zero, neg_zero]
    by_cases hα : α = 0
    · subst hα; simp only [Complex.cpow_zero, one_mul] at hz ⊢
      have hne : 1 - -z ≠ 0 := fun h => by
        rw [sub_neg_eq_add] at h
        rw [eq_neg_of_add_eq_zero_right h] at hz; norm_num at hz
      rw [div_self hne, deformedBinomSeries_def, tsum_eq_single 0]
      · simp
      · intro n hn
        simp [show fibonomial (1 : ℂ) 0 0 n = 0 by
          simpa using fibonomial_nat_of_lt (1 : ℂ) 0 (Nat.pos_of_ne_zero hn)]
    · rw [Complex.zero_cpow hα, zero_mul, neg_zero, sub_zero, div_one, sub_neg_eq_add,
        deformedBinomSeries_def, tsum_eq_sum (s := Finset.range 2)]
      · have h1 : fibonomial (1 : ℂ) 0 α 1 = 1 := by
          have hφ : phi (1 : ℂ) 0 = 1 := by simpa using phi_one_add_q (q := 0) (by norm_num)
          have hφ' : phi' (1 : ℂ) 0 = 0 := by simpa using phi'_one_add_q (q := 0) (by norm_num)
          simp [fibonomial_def, genFib_def, hφ, hφ', Complex.zero_cpow hα]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
          fibonomial_zero, chooseTwo_zero, Complex.cpow_zero, pow_zero, one_mul, mul_one,
          Nat.cast_one, chooseTwo_one, pow_one, h1, Complex.one_cpow]
      · intro n hn
        have hn2 : 2 ≤ n := by simpa only [Finset.mem_range, not_lt] using hn
        have hch : chooseTwo (n : ℂ) ≠ 0 := by
          rw [chooseTwo_natCast, Nat.cast_ne_zero]; exact (Nat.choose_pos hn2).ne'
        simp [Complex.zero_cpow hch]
  · have hnorm : ‖-(q ^ α * z)‖ < 1 := by simpa only [norm_neg] using hz
    have htsum := QCalculus.tsum_qBinomial (q ^ (-α)) hq hnorm
    have hmul : q ^ (-α) * (-(q ^ α * z)) = -z := by
      have h1 : q ^ (-α) * q ^ α = 1 := by
        rw [← Complex.cpow_add _ _ hq0, neg_add_cancel, Complex.cpow_zero]
      calc q ^ (-α) * (-(q ^ α * z)) = -(q ^ (-α) * q ^ α) * z := by ring
        _ = -z := by rw [h1]; ring
    rw [deformedInfProd_one_add_q_eq hq, deformedInfProd_one_add_q_eq hq, deformedBinomSeries_def,
      tsum_congr (qBinomial_term_eq_deformedBinom_term hq hq0 z α), htsum, hmul]

/-- Divergence of the infinite product $(x \oplus_{\varphi, \varphi'} y)_{s,t}^{(\infty)}$ when
$\lVert \varphi_{s,t} \rVert > 1$, $\lVert \varphi'_{s,t} \rVert < \lVert \varphi_{s,t} \rVert$,
$x \ne 0$, and no factor vanishes (if a factor vanishes, `HasProd ... 0` holds trivially). -/
theorem not_multipliable_deformedInfProd_of_norm_gt_one {s t : ℂ} (hφ : 1 < ‖phi s t‖)
    (hlt : ‖phi' s t‖ < ‖phi s t‖) {x : ℂ} (hx : x ≠ 0) (y : ℂ)
    (hne : ∀ k : ℕ, phi s t ^ k * x + phi' s t ^ k * y ≠ 0) :
    ¬ Multipliable (fun k : ℕ => phi s t ^ k * x + phi' s t ^ k * y) := by
  rintro ⟨a, ha⟩
  let f : ℕ → ℂ := fun k => phi s t ^ k * x + phi' s t ^ k * y
  obtain ⟨S₀, hS₀⟩ := Metric.tendsto_atTop.mp ha 1 zero_lt_one
  let p : ℂ := ∏ i ∈ S₀, f i
  have hpos_p : 0 < ‖p‖ := norm_pos_iff.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => hne i)
  have hpos_φ : 0 < ‖phi s t‖ := lt_trans zero_lt_one hφ
  have hpos_x : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hr_lim : Tendsto (fun k : ℕ => (‖phi' s t‖ / ‖phi s t‖) ^ k * ‖y‖) atTop (nhds 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg (norm_nonneg _) hpos_φ.le) ((div_lt_one hpos_φ).mpr hlt)).mul_const ‖y‖
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (Filter.tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hφ) (2 * (‖a‖ + 2) / (‖p‖ * ‖x‖)))
  obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp hr_lim (‖x‖ / 2) (half_pos hpos_x)
  let k : ℕ := max (S₀.sup id + 1) (max N₁ N₃)
  have hk_mem : k ∉ S₀ := fun hm => by
    have hle : k ≤ S₀.sup id := Finset.le_sup (f := id) hm
    have hge : S₀.sup id + 1 ≤ k := le_max_left _ _
    omega
  have hk1 := hN₁ k ((le_max_left _ _).trans (le_max_right _ _))
  have hk3 : (‖phi' s t‖ / ‖phi s t‖) ^ k * ‖y‖ < ‖x‖ / 2 := by
    have hd := hN₃ k ((le_max_right _ _).trans (le_max_right _ _))
    rw [Real.dist_eq, sub_zero] at hd; exact (abs_lt.mp hd).2
  have hdiv : ‖phi' s t‖ ^ k * ‖y‖ = ‖phi s t‖ ^ k * ((‖phi' s t‖ / ‖phi s t‖) ^ k * ‖y‖) := by
    rw [div_pow, ← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero k hpos_φ.ne')]
  have hlow : ‖phi s t‖ ^ k * (‖x‖ - (‖phi' s t‖ / ‖phi s t‖) ^ k * ‖y‖) ≤ ‖f k‖ := by
    have htri := norm_sub_norm_le (phi s t ^ k * x) (-(phi' s t ^ k * y))
    rw [sub_neg_eq_add, norm_neg, norm_mul, norm_pow, norm_mul, norm_pow, hdiv, ← mul_sub] at htri
    exact htri
  have hfk_ge : (‖a‖ + 2) / ‖p‖ ≤ ‖f k‖ := calc
    (‖a‖ + 2) / ‖p‖ = (2 * (‖a‖ + 2) / (‖p‖ * ‖x‖)) * (‖x‖ / 2) := by
      have := hpos_p.ne'; have := hpos_x.ne'; field_simp [*]
    _ ≤ ‖phi s t‖ ^ k * (‖x‖ / 2) := mul_le_mul_of_nonneg_right hk1 (by positivity)
    _ ≤ ‖phi s t‖ ^ k * (‖x‖ - (‖phi' s t‖ / ‖phi s t‖) ^ k * ‖y‖) :=
      mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hpos_φ.le k)
    _ ≤ ‖f k‖ := hlow
  have hdist := hS₀ (insert k S₀) (Finset.subset_insert k S₀)
  rw [Finset.prod_insert hk_mem] at hdist
  have hnorm_bd : ‖f k * p‖ < ‖a‖ + 1 := by
    have htri := norm_sub_norm_le (f k * p) a
    rw [← dist_eq_norm] at htri; linarith
  have hnorm_ge : ‖a‖ + 2 ≤ ‖f k * p‖ := by
    rw [norm_mul]
    calc ‖a‖ + 2 = ((‖a‖ + 2) / ‖p‖) * ‖p‖ := by have := hpos_p.ne'; field_simp [*]
      _ ≤ ‖f k‖ * ‖p‖ := mul_le_mul_of_nonneg_right hfk_ge hpos_p.le
  linarith

/-- No nonzero value can be the unconditional infinite product limit when
$\lVert \varphi_{s,t} \rVert > 1$, $\lVert \varphi'_{s,t} \rVert < \lVert \varphi_{s,t} \rVert$,
and $x \ne 0$. -/
theorem not_hasProd_ne_zero_deformedInfProd_of_norm_gt_one {s t : ℂ} (hφ : 1 < ‖phi s t‖)
    (hlt : ‖phi' s t‖ < ‖phi s t‖) {x : ℂ} (hx : x ≠ 0) (y : ℂ) {a : ℂ} (ha0 : a ≠ 0) :
    ¬ HasProd (fun k : ℕ => phi s t ^ k * x + phi' s t ^ k * y) a := fun ha => by
  have hne : ∀ k : ℕ, phi s t ^ k * x + phi' s t ^ k * y ≠ 0 := fun k hk => by
    have hzero : Tendsto (fun S : Finset ℕ => ∏ i ∈ S, (phi s t ^ i * x + phi' s t ^ i * y))
        atTop (nhds 0) :=
      tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨{k}, fun S hS =>
        (Finset.prod_eq_zero (hS (Finset.mem_singleton_self k)) hk).symm⟩)
    exact ha0 (tendsto_nhds_unique ha hzero)
  exact not_multipliable_deformedInfProd_of_norm_gt_one hφ hlt hx y hne ha.multipliable

/-- Whenever $\lVert \varphi_{s,t} \rVert > 1$,
$\lVert \varphi'_{s,t} \rVert < \lVert \varphi_{s,t} \rVert$, and $x \ne 0$, the infinite product
cannot both be multipliable and have nonzero value. -/
theorem not_multipliable_and_ne_zero_deformedInfProd_of_norm_gt_one {s t : ℂ}
    (hφ : 1 < ‖phi s t‖) (hlt : ‖phi' s t‖ < ‖phi s t‖) {x : ℂ} (hx : x ≠ 0) (y : ℂ) :
    ¬ (Multipliable (fun k : ℕ => phi s t ^ k * x + phi' s t ^ k * y) ∧
        deformedInfProd s t x y ≠ 0) := fun ⟨hmult, hne0⟩ => by
  rw [deformedInfProd_def] at hne0
  exact not_hasProd_ne_zero_deformedInfProd_of_norm_gt_one hφ hlt hx y hne0 hmult.hasProd

/-- Joint non-vacuity witness for `deformedBinomPow_phi_eq_div_infProd` at
$(s, t, x, y, n) = (3/2, -1/2, 1, 1/3, 2)$ (where $s = 1 + q$, $t = -q$ at $q = 1/2$, so
$\varphi = 1$ and $\varphi' = 1/2$): establishes multipliability, nonvanishing of the denominator
infinite product, the quotient identity, and the concrete value $14/9$. -/
theorem deformedBinomPow_phi_eq_div_infProd_witness :
    Multipliable (fun k : ℕ =>
      phi (3 / 2) (-1 / 2) ^ k * (1 * phi (3 / 2) (-1 / 2) ^ 2) +
        phi' (3 / 2) (-1 / 2) ^ k * ((1 / 3) * phi' (3 / 2) (-1 / 2) ^ 2)) ∧
    deformedInfProd (3 / 2) (-1 / 2) (1 * phi (3 / 2) (-1 / 2) ^ 2)
      ((1 / 3) * phi' (3 / 2) (-1 / 2) ^ 2) ≠ 0 ∧
    deformedBinomPow (3 / 2) (-1 / 2) (phi (3 / 2) (-1 / 2)) (phi' (3 / 2) (-1 / 2)) 1 (1 / 3) 2 =
      deformedInfProd (3 / 2) (-1 / 2) 1 (1 / 3) /
        deformedInfProd (3 / 2) (-1 / 2) (1 * phi (3 / 2) (-1 / 2) ^ 2)
          ((1 / 3) * phi' (3 / 2) (-1 / 2) ^ 2) ∧
    deformedBinomPow (3 / 2) (-1 / 2) (phi (3 / 2) (-1 / 2)) (phi' (3 / 2) (-1 / 2)) 1 (1 / 3) 2 =
      14 / 9 := by
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hs : (3 / 2 : ℂ) = 1 + 1 / 2 := by norm_num
  have ht' : (-1 / 2 : ℂ) = -(1 / 2) := by norm_num
  have hφ : phi (3 / 2) (-1 / 2) = 1 := by rw [hs, ht', phi_one_add_q hq]
  have hφ' : phi' (3 / 2) (-1 / 2) = 1 / 2 := by rw [hs, ht', phi'_one_add_q hq]
  have hmult : Multipliable (fun k : ℕ =>
      phi (3 / 2) (-1 / 2) ^ k * (1 * phi (3 / 2) (-1 / 2) ^ 2) +
        phi' (3 / 2) (-1 / 2) ^ k * ((1 / 3) * phi' (3 / 2) (-1 / 2) ^ 2)) :=
    (TauCeti.multipliable_one_sub_pow_mul hq (-(1 / 6 : ℂ))).congr fun k => by
      rw [hφ, hφ']; ring
  have hden : deformedInfProd (3 / 2) (-1 / 2) (1 * phi (3 / 2) (-1 / 2) ^ 2)
      ((1 / 3) * phi' (3 / 2) (-1 / 2) ^ 2) ≠ 0 := by
    rw [hφ, hφ', one_pow, mul_one, hs, ht',
      show (1 / 3 : ℂ) * (1 / 2) ^ 2 = 1 / 12 by norm_num, deformedInfProd_one_add_q_eq hq]
    exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num)
  have hfk : ∀ k : ℕ, 1 ≤ k → genFib (3 / 2) (-1 / 2) k ≠ 0 := fun k hk => by
    rw [genFib_def, hφ, hφ', Complex.one_cpow, Complex.cpow_natCast]
    refine div_ne_zero (sub_ne_zero.mpr fun h1 => ?_) (by norm_num)
    have hnorm : ‖(1 / 2 : ℂ) ^ k‖ = (1 / 2 : ℝ) ^ k := by norm_num
    rw [← h1, norm_one] at hnorm
    have hlt : (1 / 2 : ℝ) ^ k < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    linarith
  have heq := deformedBinomPow_phi_eq_div_infProd (by norm_num) (by norm_num) hfk 1 (1 / 3) 2
    hmult hden
  have hval : deformedBinomPow (3 / 2) (-1 / 2) (phi (3 / 2) (-1 / 2))
      (phi' (3 / 2) (-1 / 2)) 1 (1 / 3) 2 = 14 / 9 := by
    rw [deformedAddBinomPow_phi_eq_pqAddPow (by norm_num) (by norm_num) hfk, pqAddPow_def, hφ,
      hφ', Finset.prod_range_succ, Finset.prod_range_one]
    norm_num
  exact ⟨hmult, hden, heq, hval⟩

/-- Joint non-vacuity witness for `deformedBinomSeries_q_analog_eq_div_infProd` at
$(q, z, \alpha) = (1/2, 1/3, 1/2)$. -/
theorem deformedBinomSeries_q_analog_witness :
    ‖(1 / 2 : ℂ)‖ < 1 ∧ ‖(1 / 2 : ℂ) ^ (1 / 2 : ℂ) * (1 / 3)‖ < 1 ∧
    deformedInfProd (3 / 2) (-1 / 2) 1 ((1 / 2 : ℂ) ^ (1 / 2 : ℂ) * (1 / 3)) ≠ 0 ∧
    deformedBinomSeries (3 / 2) (-1 / 2) 1 (1 / 2) 1 (1 / 3) (1 / 2) =
      deformedInfProd (3 / 2) (-1 / 2) 1 (1 / 3) /
        deformedInfProd (3 / 2) (-1 / 2) 1 ((1 / 2 : ℂ) ^ (1 / 2 : ℂ) * (1 / 3)) := by
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hnorm_pow : ‖(1 / 2 : ℂ) ^ (1 / 2 : ℂ)‖ = (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := by
    simpa [Complex.norm_real] using
      Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 1 / 2) (1 / 2 : ℂ)
  have hle : ‖(1 / 2 : ℂ) ^ (1 / 2 : ℂ)‖ ≤ 1 := by
    rw [hnorm_pow]
    exact Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
  have hz : ‖(1 / 2 : ℂ) ^ (1 / 2 : ℂ) * (1 / 3)‖ < 1 := by
    rw [norm_mul, show ‖(1 / 3 : ℂ)‖ = 1 / 3 by norm_num]
    linarith
  have hs : (3 / 2 : ℂ) = 1 + 1 / 2 := by norm_num
  have ht : (-1 / 2 : ℂ) = -(1 / 2) := by norm_num
  have hden : deformedInfProd (3 / 2) (-1 / 2) 1 ((1 / 2 : ℂ) ^ (1 / 2 : ℂ) * (1 / 3)) ≠ 0 := by
    rw [hs, ht, deformedInfProd_one_add_q_eq hq]
    exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by simpa [norm_neg] using hz)
  have heq := deformedBinomSeries_q_analog_eq_div_infProd hq (1 / 2) hz
  rw [← hs, ← ht] at heq
  exact ⟨hq, hz, hden, heq⟩

end

end Papers.arxiv_2306_07431
