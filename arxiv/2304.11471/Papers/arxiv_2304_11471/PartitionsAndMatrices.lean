module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Krattenthaler, Thomas W. Müller,
   "The congruence properties of Romik's sequence of Taylor coefficients of Jacobi's theta
   function $\theta_3$", arXiv:2304.11471, https://arxiv.org/abs/2304.11471. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import Mathlib.RingTheory.Binomial
public import Papers.arxiv_2304_11471.Defs

/-!
# Partition Multiplicity Tuples, Triangular Matrices $\mathbf{R}$ and $\mathbf{R}^{-1}$, and $d(n)$

This module formalizes the partition multiplicity sets $\mathcal{P}_{N, K}$ and
$\mathcal{P}^o_{N, K}$, set-partition factorial divisibility, the integer partition-sum formulas
for the infinite lower-triangular matrices $\mathbf{R}$, $\mathbf{R}^{-1}$, and $r$, and Romik's
sequence $d(n)$ from Sections 1--2 of Krattenthaler and Müller (`arXiv:2304.11471`) under standard
Lean axioms.

## Main declarations

* `partitionTuples`, `oddPartitionTuples`, `oddPartitionTuples_zero_one_bound`,
  `partitionProdFactorial_dvd`, `evenPartitionProdFactorial_dvd`: partition multiplicity sets
  $\mathcal{P}_{N, K}$ and $\mathcal{P}^o_{N, K}$ and set-partition factorial divisibility.
* `romikROf`, `romikRInvShiftPoly`, `romikRInvOf`, `romikR`, `romikRInv`, `romikr`: explicit
  integer partition-sum definitions of $\mathbf{R}_y$, $\mathbf{R}_y^{-1}$, $\mathbf{R}$,
  $\mathbf{R}^{-1}$, and $r$, with checkerboard parity and lower-triangular vanishing.
* `romikD`, `romikD_eq`, `romikV_eq_sum_romikr_mul_romikD`, `romikV_eq_sum_romikR_mul_romikD`:
  Romik's sequence $d(n)$ of Taylor coefficients of $\theta_3$ and its triangular linear relation
  with $v(n)$.

## Source correspondence

* `main.tex` (`arXiv:2304.11471`, Sections 1--2):
  * `\eqref{eq:ci1}`, `\eqref{eq:ci2}`, `\eqref{eq:ci1alle}`, `\eqref{eq:ci2alle}`:
    `partitionTuples`, `oddPartitionTuples`, `partitionProdFactorial_dvd`,
    `evenPartitionProdFactorial_dvd`.
  * `\eqref{eq:d-def2}`, `\eqref{eq:d-def}`, `\eqref{eq:R}`, `\eqref{eq:R^(-1)p}`,
    `\eqref{eq:R^(-1)}`: `romikROf`, `romikRInvShiftPoly`, `romikRInvOf`, `romikR`, `romikRInv`,
    `romikr`, `romikD`, `romikV_eq_sum_romikr_mul_romikD`, `romikV_eq_sum_romikR_mul_romikD`.

## Formalization Notes

None.
-/

public section

open scoped Finset Nat

namespace Papers.arxiv_2304_11471

section Partitions

/-- The finite set $\mathcal{P}_{N, K}$ of partition multiplicity tuples $(c_1, \dots, c_N)$
satisfying $\sum_{i=1}^N c_i = K$ and $\sum_{i=1}^N i c_i = N$. -/
def partitionTuples (N K : ℕ) : Finset (ℕ →₀ ℕ) :=
  (Finset.finsuppAntidiag (Finset.Icc 1 N) K).filter
    fun c ↦ ∑ i ∈ Finset.Icc 1 N, i * c i = N

/-- The finite set $\mathcal{P}^o_{N, K}$ of odd-part partition multiplicity tuples in
$\mathcal{P}_{N, K}$ (with $c_i = 0$ for all even $i \in \{1, \dots, N\}$). -/
def oddPartitionTuples (N K : ℕ) : Finset (ℕ →₀ ℕ) :=
  (partitionTuples N K).filter
    fun c ↦ ∑ i ∈ (Finset.Icc 1 N).filter (fun i ↦ i % 2 = 0), c i = 0

/-- Membership characterization for `partitionTuples`. -/
@[simp, grind =]
theorem mem_partitionTuples {N K : ℕ} {c : ℕ →₀ ℕ} :
    c ∈ partitionTuples N K ↔
      c.support ⊆ Finset.Icc 1 N ∧
        (∑ i ∈ Finset.Icc 1 N, c i = K) ∧ (∑ i ∈ Finset.Icc 1 N, i * c i = N) := by
  simp only [partitionTuples, Finset.mem_filter, Finset.mem_finsuppAntidiag]
  tauto

/-- Membership characterization for `oddPartitionTuples`. -/
@[simp, grind =]
theorem mem_oddPartitionTuples {N K : ℕ} {c : ℕ →₀ ℕ} :
    c ∈ oddPartitionTuples N K ↔
      c ∈ partitionTuples N K ∧ ∀ i ∈ Finset.Icc 1 N, Even i → c i = 0 := by
  simp only [oddPartitionTuples, Finset.mem_filter, Finset.sum_eq_zero_iff, Nat.even_iff]
  tauto

/-- If $N$ and $K$ have opposite parities, $\mathcal{P}^o_{N, K}$ is empty. -/
theorem oddPartitionTuples_eq_empty_of_parity_ne {N K : ℕ} (hNK : N % 2 ≠ K % 2) :
    oddPartitionTuples N K = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro c hc
  rw [mem_oddPartitionTuples, mem_partitionTuples] at hc
  rcases hc with ⟨⟨_, hsumK, hsumN⟩, heven⟩
  have hmod : (∑ i ∈ Finset.Icc 1 N, i * c i) % 2 = (∑ i ∈ Finset.Icc 1 N, c i) % 2 := by
    conv_lhs => rw [Finset.sum_nat_mod]
    conv_rhs => rw [Finset.sum_nat_mod]
    refine congrArg (· % 2) (Finset.sum_congr rfl fun i hi ↦ ?_)
    rcases Nat.even_or_odd i with hi_even | ⟨m, rfl⟩
    · simp [heven i hi hi_even]
    · rw [add_mul, one_mul, mul_assoc, Nat.mul_add_mod_self_left]
  rw [hsumN, hsumK] at hmod
  exact hNK hmod

/-- For $c \in \mathcal{P}^o_{2d + m, m}$ with $c_1 = 0$, every nonzero coordinate index $i$
satisfies $3 \le i \le 2d + 1$, and $m \le d$. -/
theorem oddPartitionTuples_zero_one_bound {d m : ℕ} {c : ℕ →₀ ℕ}
    (hc : c ∈ oddPartitionTuples (2 * d + m) m) (hc1 : c 1 = 0) :
    (∀ i : ℕ, c i ≠ 0 → 3 ≤ i ∧ i ≤ 2 * d + 1) ∧ m ≤ d := by
  rw [mem_oddPartitionTuples, mem_partitionTuples] at hc
  rcases hc with ⟨⟨hsupp, hsumK, hsumN⟩, heven⟩
  have h3 : ∀ j ∈ Finset.Icc 1 (2 * d + m), 3 * c j ≤ j * c j := by
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    rcases lt_trichotomy j 2 with hj1 | rfl | hj3
    · have : j = 1 := by omega
      subst this
      simp [hc1]
    · simp [heven 2 hj even_two]
    · exact Nat.mul_le_mul_right (c j) hj3
  have hm_le : m ≤ d := by
    have hsum3 : 3 * m ≤ 2 * d + m := by
      calc
        3 * m = 3 * ∑ j ∈ Finset.Icc 1 (2 * d + m), c j := by rw [hsumK]
        _ = ∑ j ∈ Finset.Icc 1 (2 * d + m), 3 * c j := Finset.mul_sum _ _ _
        _ ≤ ∑ j ∈ Finset.Icc 1 (2 * d + m), j * c j := Finset.sum_le_sum h3
        _ = 2 * d + m := hsumN
    omega
  refine ⟨fun i hi ↦ ?_, hm_le⟩
  have hi_mem : i ∈ Finset.Icc 1 (2 * d + m) := hsupp (Finsupp.mem_support_iff.mpr hi)
  have hi_icc := Finset.mem_Icc.mp hi_mem
  obtain ⟨u, hu⟩ := Nat.not_even_iff_odd.mp fun h ↦ hi (heven i hi_mem h)
  have hi3 : 3 ≤ i := by
    rcases eq_or_ne i 1 with rfl | hi1
    · exact absurd hc1 hi
    · omega
  have hsum_split : i + 3 * (m - 1) ≤ 2 * d + m := by
    have hrest :
        ∑ j ∈ (Finset.Icc 1 (2 * d + m)).erase i, 3 * c j ≤
          ∑ j ∈ (Finset.Icc 1 (2 * d + m)).erase i, j * c j :=
      Finset.sum_le_sum fun j hj ↦ h3 j (Finset.mem_of_mem_erase hj)
    have hsum_erase :
        ∑ j ∈ (Finset.Icc 1 (2 * d + m)).erase i, c j = m - c i := by
      have := Finset.add_sum_erase (Finset.Icc 1 (2 * d + m)) c hi_mem
      omega
    have hsumN_erase :
        i * c i + ∑ j ∈ (Finset.Icc 1 (2 * d + m)).erase i, j * c j = 2 * d + m := by
      rw [Finset.add_sum_erase (Finset.Icc 1 (2 * d + m)) (fun j ↦ j * c j) hi_mem, hsumN]
    have hci_le : i + 3 * (c i - 1) ≤ i * c i := by
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_one_of_ne_zero hi
      rw [hr, Nat.add_sub_cancel, mul_add, mul_one]
      have h3r : 3 * r ≤ i * r := Nat.mul_le_mul_right r hi3
      omega
    calc
      i + 3 * (m - 1)
          = i + 3 * (c i - 1) + 3 * (m - c i) := by
            have hle : c i ≤ m := by
              have := Finset.single_le_sum (f := fun j ↦ c j) (fun _ _ ↦ Nat.zero_le _) hi_mem
              omega
            omega
      _ ≤ i * c i + ∑ j ∈ (Finset.Icc 1 (2 * d + m)).erase i, 3 * c j := by
            rw [← Finset.mul_sum, hsum_erase]
            omega
      _ ≤ i * c i + ∑ j ∈ (Finset.Icc 1 (2 * d + m)).erase i, j * c j :=
            Nat.add_le_add_left hrest _
      _ = 2 * d + m := hsumN_erase
  have hm1 : 1 ≤ m := by
    have hle : c i ≤ ∑ j ∈ Finset.Icc 1 (2 * d + m), c j :=
      Finset.single_le_sum (f := fun j ↦ c j) (fun _ _ ↦ Nat.zero_le _) hi_mem
    omega
  exact ⟨hi3, by omega⟩

private lemma pow_factorial_mul_factorial_dvd {a : ℕ} (ha : 1 ≤ a) (k : ℕ) :
    a ! ^ k * k ! ∣ (a * k)! := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul : a * (k + 1) = (a * k + (a - 1)) + 1 := by
      rw [mul_add, mul_one]
      omega
    have hadd : (a * k + (a - 1))! =
        (a * k + (a - 1)).choose (a - 1) * (a * k)! * (a - 1)! :=
      (Nat.add_choose_mul_factorial_mul_factorial (a * k) (a - 1)).symm
    have ha_fac : a ! = a * (a - 1)! := by
      conv_lhs => rw [show a = (a - 1) + 1 by omega, Nat.factorial_succ]
      congr 1
      omega
    have hde : a ! ^ (k + 1) * (k + 1)! = (a ! * (k + 1)) * (a ! ^ k * k !) := by
      rw [pow_succ', Nat.factorial_succ]
      ring
    have hnum : (a * (k + 1))! =
        (a * k + (a - 1)).choose (a - 1) * ((a ! * (k + 1)) * (a * k)!) := by
      rw [hmul, Nat.factorial_succ, hadd, ← hmul, ha_fac]
      ring
    rw [hde, hnum]
    exact dvd_mul_of_dvd_right (mul_dvd_mul_left _ ih) _

private lemma prod_factorial_dvd_of_subset {s : Finset ℕ} (hs : ∀ i ∈ s, 1 ≤ i) (c : ℕ → ℕ) :
    (∏ i ∈ s, (i ! ^ c i * (c i)!)) ∣ (∑ i ∈ s, i * c i)! := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hadd : (a * c a + ∑ i ∈ s, i * c i)! =
        (a * c a + ∑ i ∈ s, i * c i).choose (∑ i ∈ s, i * c i) *
          ((a * c a)! * (∑ i ∈ s, i * c i)!) := by
      rw [← Nat.add_choose_mul_factorial_mul_factorial]
      ring
    rw [hadd]
    exact dvd_mul_of_dvd_right
      (mul_dvd_mul (pow_factorial_mul_factorial_dvd (hs a (Finset.mem_insert_self a s)) (c a))
        (ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi))) _

/-- Set-partition factorial divisibility: whenever $\sum_{i=1}^N i c_i = N$,
$\prod_{i=1}^N i!^{c_i} c_i! \mid N!$. -/
theorem partitionProdFactorial_dvd {N : ℕ} {c : ℕ → ℕ}
    (hN : ∑ i ∈ Finset.Icc 1 N, i * c i = N) :
    (∏ i ∈ Finset.Icc 1 N, (i ! ^ c i * (c i)!)) ∣ N ! := by
  conv_rhs => rw [← hN]
  exact prod_factorial_dvd_of_subset (fun i hi ↦ (Finset.mem_Icc.mp hi).1) c

/-- Even-block set-partition factorial divisibility: whenever $\sum_{i=1}^n i c_i = n$,
$\prod_{i=1}^n (2i)!^{c_i} c_i! \mid (2n)!$. -/
theorem evenPartitionProdFactorial_dvd {n : ℕ} {c : ℕ → ℕ}
    (hn : ∑ i ∈ Finset.Icc 1 n, i * c i = n) :
    (∏ i ∈ Finset.Icc 1 n, ((2 * i)! ^ c i * (c i)!)) ∣ (2 * n)! := by
  let c' : ℕ → ℕ := fun j ↦ if Even j then c (j / 2) else 0
  have hinj : Set.InjOn (fun i : ℕ ↦ 2 * i) ↑(Finset.Icc 1 n) := fun a _ b _ hab ↦ by
    dsimp only at hab
    omega
  have hsub : (Finset.Icc 1 n).image (fun i ↦ 2 * i) ⊆ Finset.Icc 1 (2 * n) := by
    intro j hj
    simp only [Finset.mem_image, Finset.mem_Icc] at hj ⊢
    rcases hj with ⟨i, hi, rfl⟩
    omega
  have hsum : ∑ j ∈ Finset.Icc 1 (2 * n), j * c' j = 2 * n := by
    have hbij :
        ∑ j ∈ Finset.Icc 1 (2 * n), j * c' j = ∑ i ∈ Finset.Icc 1 n, 2 * (i * c i) := by
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [c']
        rw [ite_eq_left (even_two_mul i), Nat.mul_div_cancel_left _ (by omega : 0 < 2), mul_assoc]
      · intro j hj1 hj2
        simp only [Finset.mem_image, Finset.mem_Icc, not_exists, not_and] at hj2
        rcases Nat.even_or_odd j with ⟨i, hi⟩ | hj_odd
        · have hj1' := Finset.mem_Icc.mp hj1
          exact absurd (by omega) (hj2 i ⟨by omega, by omega⟩)
        · simp [c', Nat.not_even_iff_odd.mpr hj_odd]
    rw [hbij, ← Finset.mul_sum, hn]
  have hdvd := partitionProdFactorial_dvd hsum
  have hprod :
      ∏ j ∈ Finset.Icc 1 (2 * n), (j ! ^ c' j * (c' j)!) =
        ∏ i ∈ Finset.Icc 1 n, ((2 * i)! ^ c i * (c i)!) := by
    rw [← Finset.prod_subset hsub]
    · rw [Finset.prod_image hinj]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp only [c']
      rw [ite_eq_left (even_two_mul i), Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
    · intro j hj1 hj2
      simp only [Finset.mem_image, Finset.mem_Icc, not_exists, not_and] at hj2
      rcases Nat.even_or_odd j with ⟨i, hi⟩ | hj_odd
      · have hj1' := Finset.mem_Icc.mp hj1
        exact absurd (by omega) (hj2 i ⟨by omega, by omega⟩)
      · simp [c', Nat.not_even_iff_odd.mpr hj_odd]
  rwa [hprod] at hdvd

end Partitions

section MatricesAndRomikD

/-- Integer partition-sum formula for the $(n, k)$-entry of the generalized matrix $\mathbf{R}_y$:
$R_y(n, k) = \sum_{c \in \mathcal{P}^o_{n, k}} 2^{(n - k)/2} \frac{n!}{\prod_{i=1}^n i!^{c_i} c_i!}
\prod_{i=1}^n y\big(\tfrac{i - 1}{2}\big)^{c_i}$. -/
def romikROf (y : ℕ → ℤ) (n k : ℕ) : ℤ :=
  ∑ c ∈ oddPartitionTuples n k,
    ((2 ^ ((n - k) / 2) * (n ! / ∏ i ∈ Finset.Icc 1 n, (i ! ^ c i * (c i)!)) : ℕ) : ℤ) *
      ∏ i ∈ Finset.Icc 1 n, y ((i - 1) / 2) ^ c i

/-- Definitional expansion of `romikROf`. -/
theorem romikROf_def (y : ℕ → ℤ) (n k : ℕ) :
    romikROf y n k =
      ∑ c ∈ oddPartitionTuples n k,
        ((2 ^ ((n - k) / 2) * (n ! / ∏ i ∈ Finset.Icc 1 n, (i ! ^ c i * (c i)!)) : ℕ) : ℤ) *
          ∏ i ∈ Finset.Icc 1 n, y ((i - 1) / 2) ^ c i := by
  rfl

/-- Polynomial extension $R^{-1}_y(2d + k, k)$ in $k \in \mathbb{Z}$:
$R^{-1}_y(2d + k, k) = \sum_{m=0}^d \sum_{\substack{c \in \mathcal{P}^o_{2d+m, m} \\ c_1 = 0}}
(-1)^m 2^d \binom{2d + m + k - 1}{2d + m}
\frac{(2d + m)!}{\prod_{i=1}^{2d+1} i!^{c_i} c_i!}
\prod_{i=1}^{2d+1} y\big(\tfrac{i - 1}{2}\big)^{c_i}$. -/
def romikRInvShiftPoly (y : ℕ → ℤ) (d : ℕ) (k : ℤ) : ℤ :=
  ∑ m ∈ Finset.range (d + 1),
    ∑ c ∈ (oddPartitionTuples (2 * d + m) m).filter (fun c ↦ c 1 = 0),
      (-1 : ℤ) ^ m * (2 ^ d : ℤ) *
        Ring.choose ((2 * d + m : ℤ) + k - 1) (2 * d + m) *
        (((2 * d + m)! / ∏ i ∈ Finset.Icc 1 (2 * d + 1), (i ! ^ c i * (c i)!)) : ℤ) *
        ∏ i ∈ Finset.Icc 1 (2 * d + 1), y ((i - 1) / 2) ^ c i

/-- Definitional expansion of `romikRInvShiftPoly`. -/
theorem romikRInvShiftPoly_def (y : ℕ → ℤ) (d : ℕ) (k : ℤ) :
    romikRInvShiftPoly y d k =
      ∑ m ∈ Finset.range (d + 1),
        ∑ c ∈ (oddPartitionTuples (2 * d + m) m).filter (fun c ↦ c 1 = 0),
          (-1 : ℤ) ^ m * (2 ^ d : ℤ) *
            Ring.choose ((2 * d + m : ℤ) + k - 1) (2 * d + m) *
            (((2 * d + m)! / ∏ i ∈ Finset.Icc 1 (2 * d + 1), (i ! ^ c i * (c i)!)) : ℤ) *
            ∏ i ∈ Finset.Icc 1 (2 * d + 1), y ((i - 1) / 2) ^ c i := by
  rfl

/-- Integer partition-sum formula for the $(n, k)$-entry of the inverse matrix
$\mathbf{R}_y^{-1}$, defined via `romikRInvShiftPoly` when $k \le n$ and $n \equiv k \pmod{2}$,
and $0$ otherwise. -/
def romikRInvOf (y : ℕ → ℤ) (n k : ℕ) : ℤ :=
  if k ≤ n ∧ n % 2 = k % 2 then romikRInvShiftPoly y ((n - k) / 2) (k : ℤ) else 0

/-- Definitional expansion of `romikRInvOf`. -/
theorem romikRInvOf_def (y : ℕ → ℤ) (n k : ℕ) :
    romikRInvOf y n k =
      if k ≤ n ∧ n % 2 = k % 2 then romikRInvShiftPoly y ((n - k) / 2) (k : ℤ) else 0 := by
  rfl

/-- Romik's infinite matrix $\mathbf{R} = (R(n, k))_{n, k \ge 0}$. -/
def romikR (n k : ℕ) : ℤ :=
  romikROf romikU n k

/-- Definitional expansion of `romikR`. -/
theorem romikR_def (n k : ℕ) : romikR n k = romikROf romikU n k := by
  rfl

/-- Inverse matrix $\mathbf{R}^{-1} = (R^{-1}(n, k))_{n, k \ge 0}$ of $\mathbf{R}$. -/
def romikRInv (n k : ℕ) : ℤ :=
  romikRInvOf romikU n k

/-- Definitional expansion of `romikRInv`. -/
theorem romikRInv_def (n k : ℕ) : romikRInv n k = romikRInvOf romikU n k := by
  rfl

/-- Romik's even-indexed submatrix $r(n, k) = R(2n, 2k)$. -/
def romikr (n k : ℕ) : ℤ :=
  romikR (2 * n) (2 * k)

/-- Definitional expansion of `romikr`. -/
theorem romikr_def (n k : ℕ) : romikr n k = romikR (2 * n) (2 * k) := by
  rfl

/-- Relation `romikRInvOf y (k + 2 * d) k = romikRInvShiftPoly y d (k : ℤ)` for all $d, k \ge 0$. -/
theorem romikRInvOf_add_two_mul (y : ℕ → ℤ) (d k : ℕ) :
    romikRInvOf y (k + 2 * d) k = romikRInvShiftPoly y d (k : ℤ) := by
  rw [romikRInvOf_def, ite_eq_left ⟨Nat.le_add_right k (2 * d), by omega⟩,
    Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (by omega : 0 < 2)]

private lemma romikRInvShiftPoly_eq_zero_of_choose_zero (y : ℕ → ℤ) (d : ℕ) (k : ℤ)
    (h0 : ∀ m ∈ Finset.range (d + 1), (∃ c, c ∈ (oddPartitionTuples (2 * d + m) m).filter
      (fun c ↦ c 1 = 0)) → Ring.choose ((2 * d + m : ℤ) + k - 1) (2 * d + m) = 0) :
    romikRInvShiftPoly y d k = 0 := by
  rw [romikRInvShiftPoly_def]
  refine Finset.sum_eq_zero fun m hm ↦ Finset.sum_eq_zero fun c hc ↦ ?_
  rw [h0 m hm ⟨c, hc⟩, mul_zero, zero_mul, zero_mul]

/-- Vanishing of `romikRInvShiftPoly y d k` on $-2d < k \le 0$ when $d \ge 1$. -/
theorem romikRInvShiftPoly_eq_zero_of_nonpos (y : ℕ → ℤ) {d : ℕ} (hd : 1 ≤ d) {k : ℤ}
    (hk1 : -2 * (d : ℤ) < k) (hk2 : k ≤ 0) :
    romikRInvShiftPoly y d k = 0 := by
  refine romikRInvShiftPoly_eq_zero_of_choose_zero y d k fun m _ ⟨c, hc⟩ ↦ ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exfalso
    rw [Finset.mem_filter, mem_oddPartitionTuples, mem_partitionTuples] at hc
    rcases hc with ⟨⟨⟨_, hsumK, hsumN⟩, _⟩, _⟩
    have hc0 : ∀ i ∈ Finset.Icc 1 (2 * d + 0), c i = 0 := Finset.sum_eq_zero_iff.mp hsumK
    have hN0 : ∑ i ∈ Finset.Icc 1 (2 * d + 0), i * c i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [hc0 i hi]
    omega
  · have ha : 0 ≤ (2 * d + m : ℤ) + k - 1 := by omega
    obtain ⟨a, ha_eq⟩ := Int.eq_ofNat_of_zero_le ha
    rw [ha_eq, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

/-- Vanishing of `romikRInvShiftPoly y d k` on $-2d \le k < 0$. -/
theorem romikRInvShiftPoly_eq_zero_of_neg (y : ℕ → ℤ) (d : ℕ) {k : ℤ}
    (hk1 : -2 * (d : ℤ) ≤ k) (hk2 : k < 0) :
    romikRInvShiftPoly y d k = 0 := by
  have hd : 1 ≤ d := by omega
  refine romikRInvShiftPoly_eq_zero_of_choose_zero y d k fun m _ ⟨c, hc⟩ ↦ ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exfalso
    rw [Finset.mem_filter, mem_oddPartitionTuples, mem_partitionTuples] at hc
    rcases hc with ⟨⟨⟨_, hsumK, hsumN⟩, _⟩, _⟩
    have hc0 : ∀ i ∈ Finset.Icc 1 (2 * d + 0), c i = 0 := Finset.sum_eq_zero_iff.mp hsumK
    have hN0 : ∑ i ∈ Finset.Icc 1 (2 * d + 0), i * c i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [hc0 i hi]
    omega
  · have ha : 0 ≤ (2 * d + m : ℤ) + k - 1 := by omega
    obtain ⟨a, ha_eq⟩ := Int.eq_ofNat_of_zero_le ha
    rw [ha_eq, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

/-- Checkerboard parity vanishing of `romikROf`: $R_y(n, k) = 0$ if $n \not\equiv k \pmod{2}$. -/
theorem romikROf_eq_zero_of_parity_ne (y : ℕ → ℤ) {n k : ℕ} (hnk : n % 2 ≠ k % 2) :
    romikROf y n k = 0 := by
  rw [romikROf_def, oddPartitionTuples_eq_empty_of_parity_ne hnk, Finset.sum_empty]

/-- Lower-triangular vanishing of `romikROf`: $R_y(n, k) = 0$ whenever $n < k$. -/
theorem romikROf_eq_zero_of_lt (y : ℕ → ℤ) {n k : ℕ} (hnk : n < k) :
    romikROf y n k = 0 := by
  rw [romikROf_def]
  refine Finset.sum_eq_zero fun c hc ↦ ?_
  exfalso
  rw [mem_oddPartitionTuples, mem_partitionTuples] at hc
  rcases hc with ⟨⟨_, hsumK, hsumN⟩, _⟩
  have hle : ∑ i ∈ Finset.Icc 1 n, c i ≤ ∑ i ∈ Finset.Icc 1 n, i * c i :=
    Finset.sum_le_sum fun i hi ↦ Nat.le_mul_of_pos_left (c i) (Finset.mem_Icc.mp hi).1
  omega

/-- Diagonal entry of `romikROf`: $R_y(n, n) = y(0)^n$. -/
theorem romikROf_self (y : ℕ → ℤ) (n : ℕ) :
    romikROf y n n = y 0 ^ n := by
  rw [romikROf_def]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hset : oddPartitionTuples 0 0 = {0} := by
      ext c
      simp [mem_oddPartitionTuples, mem_partitionTuples, Finsupp.ext_iff]
    simp [hset]
  · have hn1 : 1 ≤ n := Nat.succ_le_of_lt hn
    have h1_mem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn1⟩
    have hset : oddPartitionTuples n n = {Finsupp.single 1 n} := by
      ext c
      simp only [Finset.mem_singleton, mem_oddPartitionTuples, mem_partitionTuples]
      constructor
      · rintro ⟨⟨hsupp, hsumK, hsumN⟩, _⟩
        have hzero : ∀ i ∈ Finset.Icc 1 n, (i - 1) * c i = 0 := by
          have hsum0 : ∑ i ∈ Finset.Icc 1 n, (i - 1) * c i = 0 := by
            have h1 : ∑ i ∈ Finset.Icc 1 n, (i - 1) * c i + ∑ i ∈ Finset.Icc 1 n, c i =
                ∑ i ∈ Finset.Icc 1 n, i * c i := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              have hi1 := (Finset.mem_Icc.mp hi).1
              zify [hi1]
              ring
            omega
          exact Finset.sum_eq_zero_iff.mp hsum0
        ext i
        rcases eq_or_ne i 1 with rfl | hi1
        · have hsum_single : ∑ j ∈ Finset.Icc 1 n, c j = c 1 := by
            refine Finset.sum_eq_single 1 (fun j hj hj1 ↦ ?_) (fun h1 ↦ absurd h1_mem h1)
            rcases Nat.mul_eq_zero.mp (hzero j hj) with hsub | hcj
            · have hj_ge1 := (Finset.mem_Icc.mp hj).1
              exact absurd (by omega : j = 1) hj1
            · exact hcj
          rw [← hsum_single, hsumK, Finsupp.single_eq_same]
        · rw [Finsupp.single_eq_of_ne hi1]
          by_cases hi_supp : i ∈ c.support
          · have hi_icc := hsupp hi_supp
            have hi_ge1 := (Finset.mem_Icc.mp hi_icc).1
            rcases Nat.mul_eq_zero.mp (hzero i hi_icc) with hsub | hci
            · exact absurd (by omega : i = 1) hi1
            · exact hci
          · exact Finsupp.notMem_support_iff.mp hi_supp
      · rintro rfl
        refine ⟨⟨Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.mpr h1_mem),
          ?_, ?_⟩, ?_⟩
        · rw [Finset.sum_eq_single 1 (fun j _ hj1 ↦ by simp [hj1]) (fun h ↦ absurd h1_mem h)]
          simp
        · rw [Finset.sum_eq_single 1 (fun j _ hj1 ↦ by simp [hj1]) (fun h ↦ absurd h1_mem h)]
          simp
        · intro i _ hi_even
          have hi1 : i ≠ 1 := fun h ↦ absurd (h ▸ hi_even) Nat.not_even_one
          simp [hi1]
    rw [hset, Finset.sum_singleton, Nat.sub_self, Nat.zero_div, pow_zero, one_mul]
    have hprod1 : ∏ i ∈ Finset.Icc 1 n,
        (i ! ^ (Finsupp.single 1 n) i * ((Finsupp.single 1 n) i)!) = n ! := by
      rw [Finset.prod_eq_single 1 (fun j _ hj1 ↦ by simp [hj1]) (fun h ↦ absurd h1_mem h)]
      simp
    have hprod2 : ∏ i ∈ Finset.Icc 1 n, y ((i - 1) / 2) ^ (Finsupp.single 1 n) i = y 0 ^ n := by
      rw [Finset.prod_eq_single 1 (fun j _ hj1 ↦ by simp [hj1]) (fun h ↦ absurd h1_mem h)]
      simp
    rw [hprod1, hprod2, Nat.div_self (Nat.factorial_pos n), Nat.cast_one, one_mul]

/-- When $y(0) = 1$, `romikROf y` has $1$s along the main diagonal. -/
theorem romikROf_self_of_zero_eq_one {y : ℕ → ℤ} (hy0 : y 0 = 1) (n : ℕ) :
    romikROf y n n = 1 := by
  rw [romikROf_self, hy0, one_pow]

/-- Zero-column evaluation of `romikROf`: $R_y(n, 0) = \delta_{n, 0}$. -/
theorem romikROf_zero_right (y : ℕ → ℤ) (n : ℕ) :
    romikROf y n 0 = if n = 0 then 1 else 0 := by
  split_ifs with hn
  · subst hn
    simpa using romikROf_self y 0
  · rw [romikROf_def]
    refine Finset.sum_eq_zero fun c hc ↦ ?_
    exfalso
    rw [mem_oddPartitionTuples, mem_partitionTuples] at hc
    rcases hc with ⟨⟨_, hsumK, hsumN⟩, _⟩
    have h0 : ∀ i ∈ Finset.Icc 1 n, c i = 0 := Finset.sum_eq_zero_iff.mp hsumK
    have hN0 : ∑ i ∈ Finset.Icc 1 n, i * c i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [h0 i hi]
    omega

/-- Checkerboard parity vanishing of `romikRInvOf`. -/
theorem romikRInvOf_eq_zero_of_parity_ne (y : ℕ → ℤ) {n k : ℕ} (hnk : n % 2 ≠ k % 2) :
    romikRInvOf y n k = 0 := by
  rw [romikRInvOf_def, ite_eq_right]
  exact fun h ↦ hnk h.2

/-- Lower-triangular vanishing of `romikRInvOf`. -/
theorem romikRInvOf_eq_zero_of_lt (y : ℕ → ℤ) {n k : ℕ} (hnk : n < k) :
    romikRInvOf y n k = 0 := by
  rw [romikRInvOf_def, ite_eq_right]
  exact fun h ↦ not_le_of_gt hnk h.1

/-- Diagonal entries of `romikRInvOf` equal $1$. -/
theorem romikRInvOf_self (y : ℕ → ℤ) (n : ℕ) :
    romikRInvOf y n n = 1 := by
  have h := romikRInvOf_add_two_mul y 0 n
  rw [mul_zero, add_zero] at h
  rw [h, romikRInvShiftPoly_def, Finset.sum_range_one]
  have hset : (oddPartitionTuples 0 0).filter (fun c ↦ c 1 = 0) = {0} := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_singleton, mem_oddPartitionTuples,
      mem_partitionTuples, Finsupp.ext_iff]
    constructor
    · rintro ⟨⟨⟨hsupp, _, _⟩, _⟩, _⟩ a
      by_cases ha : a ∈ c.support
      · have := hsupp ha
        simp at this
      · exact Finsupp.notMem_support_iff.mp ha
    · rintro h
      have hc0 : c = 0 := Finsupp.ext h
      subst hc0
      simp
  simp only [mul_zero, add_zero]
  rw [hset]
  simp

@[simp]
theorem romikRInvOf_zero_zero (y : ℕ → ℤ) : romikRInvOf y 0 0 = 1 :=
  romikRInvOf_self y 0

@[simp]
theorem romikRInvOf_succ_zero (y : ℕ → ℤ) (n : ℕ) : romikRInvOf y (n + 1) 0 = 0 := by
  rcases Nat.even_or_odd (n + 1) with ⟨d, hd⟩ | ⟨d, hd⟩
  · have hd1 : 1 ≤ d := by omega
    rw [show n + 1 = 0 + 2 * d by omega, romikRInvOf_add_two_mul, Nat.cast_zero]
    exact romikRInvShiftPoly_eq_zero_of_nonpos y hd1 (by omega) (le_refl 0)
  · exact romikRInvOf_eq_zero_of_parity_ne y (by omega)

/-- Zero-column evaluation of `romikRInvOf`: $R_y^{-1}(n, 0) = \delta_{n, 0}$. -/
theorem romikRInvOf_zero_right (y : ℕ → ℤ) (n : ℕ) :
    romikRInvOf y n 0 = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp
  | succ n => simp

/-- Checkerboard parity vanishing of `romikR`. -/
theorem romikR_eq_zero_of_parity_ne {n k : ℕ} (hnk : n % 2 ≠ k % 2) : romikR n k = 0 :=
  romikROf_eq_zero_of_parity_ne romikU hnk

/-- Lower-triangular vanishing of `romikR`. -/
theorem romikR_eq_zero_of_lt {n k : ℕ} (hnk : n < k) : romikR n k = 0 :=
  romikROf_eq_zero_of_lt romikU hnk

@[simp]
theorem romikR_self (n : ℕ) : romikR n n = 1 :=
  romikROf_self_of_zero_eq_one romikU_zero n

@[simp]
theorem romikR_zero_right (n : ℕ) : romikR n 0 = if n = 0 then 1 else 0 :=
  romikROf_zero_right romikU n

/-- Checkerboard parity vanishing of `romikRInv`. -/
theorem romikRInv_eq_zero_of_parity_ne {n k : ℕ} (hnk : n % 2 ≠ k % 2) : romikRInv n k = 0 :=
  romikRInvOf_eq_zero_of_parity_ne romikU hnk

/-- Lower-triangular vanishing of `romikRInv`. -/
theorem romikRInv_eq_zero_of_lt {n k : ℕ} (hnk : n < k) : romikRInv n k = 0 :=
  romikRInvOf_eq_zero_of_lt romikU hnk

@[simp]
theorem romikRInv_self (n : ℕ) : romikRInv n n = 1 :=
  romikRInvOf_self romikU n

/-- Evaluation of `romikRInv` at $(0, 0)$. -/
theorem romikRInv_zero_zero : romikRInv 0 0 = 1 :=
  romikRInvOf_zero_zero romikU

@[simp]
theorem romikRInv_succ_zero (n : ℕ) : romikRInv (n + 1) 0 = 0 :=
  romikRInvOf_succ_zero romikU n

@[simp]
theorem romikRInv_zero_right (n : ℕ) : romikRInv n 0 = if n = 0 then 1 else 0 :=
  romikRInvOf_zero_right romikU n

/-- Lower-triangular vanishing of `romikr`. -/
theorem romikr_eq_zero_of_lt {n k : ℕ} (hnk : n < k) : romikr n k = 0 :=
  romikR_eq_zero_of_lt (by omega)

@[simp]
theorem romikr_self (n : ℕ) : romikr n n = 1 :=
  romikR_self (2 * n)

@[simp]
theorem romikr_zero_right (n : ℕ) : romikr n 0 = if n = 0 then 1 else 0 := by
  simp [romikr_def]

/-- Romik's sequence $(d(n))_{n \ge 0}$ defined by strong recursion: $d(0) = 1$ and
$d(n) = v(n) - \sum_{k=0}^{n-1} r(n, k) d(k)$ for $n \ge 1$. -/
def romikD : ℕ → ℤ
  | 0 => 1
  | l + 1 =>
    romikV (l + 1) - ∑ j : Fin (l + 1), romikr (l + 1) j.1 * romikD j.1
termination_by m => m
decreasing_by exact j.2

@[simp]
theorem romikD_zero : romikD 0 = 1 := by
  rw [romikD]

/-- Recursive unfolding of `romikD` for $n > 0$:
$d(n) = v(n) - \sum_{k=0}^{n-1} r(n, k) d(k)$. -/
theorem romikD_eq {n : ℕ} (hn : 0 < n) :
    romikD n = romikV n - ∑ k ∈ Finset.range n, romikr n k * romikD k := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  rw [romikD]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun k ↦ romikr (l + 1) k * romikD k) (l + 1)

/-- Triangular linear system $v(n) = \sum_{k=0}^n r(n, k) d(k)$ for all $n \ge 0$. -/
theorem romikV_eq_sum_romikr_mul_romikD (n : ℕ) :
    romikV n = ∑ k ∈ Finset.range (n + 1), romikr n k * romikD k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [Finset.sum_range_succ, romikr_self, one_mul, romikD_eq hn]
    ring

/-- Equivalent triangular linear system $v(n) = \sum_{k=0}^n R(2n, 2k) d(k)$ via $\mathbf{R}$. -/
theorem romikV_eq_sum_romikR_mul_romikD (n : ℕ) :
    romikV n = ∑ k ∈ Finset.range (n + 1), romikR (2 * n) (2 * k) * romikD k :=
  romikV_eq_sum_romikr_mul_romikD n

end MatricesAndRomikD

end Papers.arxiv_2304_11471

end
