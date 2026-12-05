module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Blau, Joshua Harrington, Sarah Lohrey,
   Eliel Sosis, Tony W. H. Wong, "Arithmetic progressions of integers that are relatively prime
   to their digital sums", arXiv:2308.05228 (v1), https://arxiv.org/abs/2308.05228v1, DOI:
   https://doi.org/10.1216/rmj.2026.56.13. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_05228.Basic

import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# General Existence and Finiteness Theorems for $b$-Anti-Niven Arithmetic Progressions

General criteria for the occurrence of $b$-anti-Niven numbers in infinite arithmetic progressions,
nonexistence of infinite $b$-anti-Niven arithmetic progressions, and existence of infinitely many
$b$-anti-Niven arithmetic progressions of any prescribed finite length (in Lean with standard
axioms):

1. **Coprime-digit-sum multiples**: when $\gcd(n, d, b - 1) = 1$ ($b \ge 2$, $n, d > 0$), $d$
   admits a positive multiple $d'$ whose base-$b$ digit sum is coprime to $s_b(n)$, constructed
   via repunit multiples $d + b^d \cdot d(b^m - 1)$ with digit sum $s_b(d) + m(b - 1)$.
2. **Characterization of progressions containing a $b$-anti-Niven term**: the infinite progression
   $\{n + j d : j \ge 0\}$ contains at least one $b$-anti-Niven number if and only if
   $\gcd(n, d, b - 1) = 1$, proved via Dirichlet's theorem on primes in arithmetic progressions
   and a pair of digit-disjoint power sums whose difference is $b^{m_k}(b - 1) d'$.
3. **Nonexistence of infinite $b$-anti-Niven progressions**: every infinite arithmetic progression
   $\{n + j d : j \ge 0\}$ ($b \ge 2$, $n, d > 0$) contains infinitely many non-$b$-anti-Niven
   terms, constructed via Fermat's little theorem and digit-disjoint sums of powers of $b$; hence
   no infinite $b$-anti-Niven $d$-AP exists.
4. **Arbitrarily long finite $b$-anti-Niven progressions**: for every base $b \ge 2$ and every
   positive length $t$, there exist infinitely many pairs $(n, d)$ forming a $b$-anti-Niven
   $d$-AP of length $t$.

## Main declarations

- `exists_mul_coprime_digitSum`: existence of a positive multiple $d'$ of $d$ with
  $\gcd(s_b(n), s_b(d')) = 1$ when $\gcd(n, d, b - 1) = 1$.
- `exists_isAntiNiven_add_mul_iff`: $\{n + j d : j \ge 0\}$ contains a $b$-anti-Niven number if
  and only if $\gcd(n, d, b - 1) = 1$.
- `infinite_not_coprime_digitSum_add_mul`, `infinite_not_isAntiNiven_add_mul`: infinitely many
  indices $j \in \mathbb{N}$ satisfy $\gcd(s_b(n + j d), n + j d) > 1$ and hence
  $\neg \mathrm{IsAntiNiven}\; b\; (n + j d)$.
- `not_isInfiniteAntiNivenAP`, `not_exists_isInfiniteAntiNivenAP`: nonexistence of infinite
  $b$-anti-Niven $d$-APs.
- `infinite_isAntiNivenAP_of_length`, `exists_isAntiNivenAP_of_length`: existence of infinitely
  many (and in particular at least one) $b$-anti-Niven $d$-APs of any positive length $t$.

## Source correspondence

- `main.tex` (`arXiv:2308.05228v1`), Section 2:
  - Cited Proposition 2.6 of Harrington–Litman–Wong (proved unconditionally):
    `exists_mul_coprime_digitSum`.
  - Theorem 2.2 (lines 154–165): `exists_isAntiNiven_add_mul_iff`.
  - Theorem 2.3 (lines 168–170): `infinite_not_coprime_digitSum_add_mul`,
    `infinite_not_isAntiNiven_add_mul`, `not_isInfiniteAntiNivenAP`,
    `not_exists_isInfiniteAntiNivenAP`.
  - Theorem 2.4 (`\label{thm:arbitrary}`, lines 174–188, together with the infinitude remark in
    Section 1, line 138): `exists_isAntiNivenAP_of_length`, `infinite_isAntiNivenAP_of_length`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_05228

/-! ### Private arithmetic and digit-disjoint sum helpers -/

private lemma lt_pow_of_lt {b x L : ℕ} (hb : 2 ≤ b) (hx : x < L) : x < b ^ L :=
  calc
    x < L := hx
    _ < 2 ^ L := L.lt_two_pow_self
    _ ≤ b ^ L := Nat.pow_le_pow_left hb L

private lemma exists_mem_of_prime_dvd_prod {q : ℕ} (hq : q.Prime) {S : Finset ℕ}
    (hdvd : q ∣ ∏ r ∈ S, r) : ∃ r ∈ S, q ∣ r := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    exact False.elim (hq.not_dvd_one hdvd)
  | insert a S haS ih =>
    rw [Finset.prod_insert haS] at hdvd
    rcases hq.dvd_mul.mp hdvd with hqa | hqS
    · exact ⟨a, Finset.mem_insert_self a S, hqa⟩
    · obtain ⟨r, hrS, hqr⟩ := ih hqS
      exact ⟨r, Finset.mem_insert_of_mem hrS, hqr⟩

private lemma add_sum_pow_mul_lt {b n d L : ℕ} {e : ℕ → ℕ} (hb : 2 ≤ b) (hn : n < b ^ L)
    (hd : d < b ^ L) (he0 : L ≤ e 0) :
    ∀ m : ℕ, (∀ i < m, e i + L ≤ e (i + 1)) →
      n + (∑ i ∈ Finset.range m, b ^ e i) * d < b ^ e m
  | 0, _ => by
    rw [Finset.range_zero, Finset.sum_empty, zero_mul, add_zero]
    exact hn.trans_le (Nat.pow_le_pow_right (by omega) he0)
  | m + 1, hstep => by
    let x := n + (∑ i ∈ Finset.range m, b ^ e i) * d
    have hx : x < b ^ e m := add_sum_pow_mul_lt hb hn hd he0 m fun i hi ↦ hstep i (by omega)
    have hem : e m + L ≤ e (m + 1) := hstep m (by omega)
    have hsplit : n + (∑ i ∈ Finset.range (m + 1), b ^ e i) * d = x + b ^ e m * d := by
      rw [Finset.sum_range_succ]
      dsimp [x]
      ring
    rw [hsplit]
    calc
      x + b ^ e m * d < b ^ e m + b ^ e m * d := by omega
      _ = b ^ e m * (1 + d) := by ring
      _ ≤ b ^ e m * b ^ L := Nat.mul_le_mul_left (b ^ e m) (by omega)
      _ = b ^ (e m + L) := (pow_add b (e m) L).symm
      _ ≤ b ^ e (m + 1) := Nat.pow_le_pow_right (by omega) hem

private lemma digitSum_add_sum_pow_mul {b n d L : ℕ} {e : ℕ → ℕ} (hb : 2 ≤ b) (hn : n < b ^ L)
    (hd : d < b ^ L) (he0 : L ≤ e 0) :
    ∀ k : ℕ, (∀ i, i + 1 < k → e i + L ≤ e (i + 1)) →
      digitSum b (n + (∑ i ∈ Finset.range k, b ^ e i) * d) = digitSum b n + k * digitSum b d
  | 0, _ => by simp
  | k + 1, hstep => by
    let x := n + (∑ i ∈ Finset.range k, b ^ e i) * d
    have hx : x < b ^ e k :=
      add_sum_pow_mul_lt hb hn hd he0 k fun i hi ↦ hstep i (by omega)
    have hih : digitSum b x = digitSum b n + k * digitSum b d :=
      digitSum_add_sum_pow_mul hb hn hd he0 k fun i hi ↦ hstep i (by omega)
    have hsplit : n + (∑ i ∈ Finset.range (k + 1), b ^ e i) * d = x + b ^ e k * d := by
      rw [Finset.sum_range_succ]
      dsimp [x]
      ring
    rw [hsplit, digitSum_add_mul_pow hb hx, hih]
    ring

/-! ### 1. Coprime-digit-sum multiple lemma -/

private lemma gcd_digitSum_eq_one {b n d : ℕ} (hb : 2 ≤ b) (hn : 0 < n) (hd : 0 < d)
    (hgcd : Nat.gcd n (Nat.gcd d (b - 1)) = 1) :
    Nat.gcd (digitSum b n) (Nat.gcd (digitSum b d) (b - 1)) = 1 := by
  by_contra hne
  obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hne
  have hq_sn : q ∣ digitSum b n := dvd_trans hqdvd (Nat.gcd_dvd_left _ _)
  have hq_rest : q ∣ Nat.gcd (digitSum b d) (b - 1) := dvd_trans hqdvd (Nat.gcd_dvd_right _ _)
  have hq_sd : q ∣ digitSum b d := dvd_trans hq_rest (Nat.gcd_dvd_left _ _)
  have hq_b1 : q ∣ b - 1 := dvd_trans hq_rest (Nat.gcd_dvd_right _ _)
  have hq_n : q ∣ n := (dvd_iff_dvd_digitSum hb hq.pos hq_b1 hn).mpr hq_sn
  have hq_d : q ∣ d := (dvd_iff_dvd_digitSum hb hq.pos hq_b1 hd).mpr hq_sd
  have hq_one : q ∣ 1 := hgcd ▸ Nat.dvd_gcd hq_n (Nat.dvd_gcd hq_d hq_b1)
  exact hq.not_dvd_one hq_one

/-- For $b \ge 2$ and positive integers $n, d$ satisfying $\gcd(n, d, b - 1) = 1$, there exists a
positive multiple $d'$ of $d$ such that $\gcd(s_b(n), s_b(d')) = 1$. -/
theorem exists_mul_coprime_digitSum {b n d : ℕ} (hb : 2 ≤ b) (hn : 0 < n) (hd : 0 < d)
    (hgcd : Nat.gcd n (Nat.gcd d (b - 1)) = 1) :
    ∃ d', 0 < d' ∧ d ∣ d' ∧ (digitSum b n).Coprime (digitSum b d') := by
  classical
  let sn := digitSum b n
  let sd := digitSum b d
  have hsn_pos : 0 < sn := digitSum_pos hb hn
  have hgcd_s : Nat.gcd sn (Nat.gcd sd (b - 1)) = 1 := gcd_digitSum_eq_one hb hn hd hgcd
  obtain ⟨P, hP_ge, hP⟩ := Nat.exists_infinite_primes (max sn d + 1)
  have hsn_lt_P : sn < P := lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_left sn d)) hP_ge
  have hd_lt_P : d < P := lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_right sn d)) hP_ge
  let S : Finset ℕ := (Finset.range (sn + 1)).filter fun q ↦ q.Prime ∧ q ∣ sn ∧ ¬ q ∣ sd
  let Q : ℕ := ∏ q ∈ S, q
  have hQ_pos : 0 < Q := Finset.prod_pos fun q hq ↦ (Finset.mem_filter.mp hq).2.1.pos
  let m : ℕ := P * Q
  have hd_lt_m : d < m := lt_of_lt_of_le hd_lt_P (Nat.le_mul_of_pos_right P hQ_pos)
  have hm1 : 1 ≤ m := by omega
  have hd_le_bm : d ≤ b ^ m := (lt_pow_of_lt hb hd_lt_m).le
  have hd_lt_bd : d < b ^ d :=
    calc
      d < 2 ^ d := d.lt_two_pow_self
      _ ≤ b ^ d := Nat.pow_le_pow_left hb d
  let d' : ℕ := d + b ^ d * (d * (b ^ m - 1))
  refine ⟨d', by omega, ⟨1 + b ^ d * (b ^ m - 1), by dsimp [d']; ring⟩, ?_⟩
  have hds_d' : digitSum b d' = sd + m * (b - 1) := by
    dsimp [d', sd]
    rw [digitSum_add_mul_pow hb hd_lt_bd, digitSum_mul_pow_sub_one hb hm1 hd hd_le_bm]
  rw [hds_d', Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hne
  have hq_sn : q ∣ sn := dvd_trans hqdvd (Nat.gcd_dvd_left _ _)
  have hq_sum : q ∣ sd + m * (b - 1) := dvd_trans hqdvd (Nat.gcd_dvd_right _ _)
  by_cases hq_sd : q ∣ sd
  · have hq_mb : q ∣ m * (b - 1) := (Nat.dvd_add_right hq_sd).mp hq_sum
    rcases hq.dvd_mul.mp hq_mb with hq_m | hq_b1
    · rcases hq.dvd_mul.mp hq_m with hq_P | hq_Q
      · have hq_le_sn : q ≤ sn := Nat.le_of_dvd hsn_pos hq_sn
        rcases (Nat.dvd_prime hP).mp hq_P with hq1 | hq_eq_P
        · exact hq.ne_one hq1
        · omega
      · obtain ⟨r, hrS, hqr⟩ := exists_mem_of_prime_dvd_prod hq hq_Q
        have hr_prop := (Finset.mem_filter.mp hrS).2
        rcases (Nat.dvd_prime hr_prop.1).mp hqr with hq1 | rfl
        · exact hq.ne_one hq1
        · exact hr_prop.2.2 hq_sd
    · have hq_one : q ∣ 1 := hgcd_s ▸ Nat.dvd_gcd hq_sn (Nat.dvd_gcd hq_sd hq_b1)
      exact hq.not_dvd_one hq_one
  · have hq_le_sn : q ≤ sn := Nat.le_of_dvd hsn_pos hq_sn
    have hq_mem : q ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hq, hq_sn, hq_sd⟩
    have hq_Q : q ∣ Q := Finset.dvd_prod_of_mem (fun r ↦ r) hq_mem
    have hq_mb : q ∣ m * (b - 1) :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq_Q P) (b - 1)
    exact hq_sd ((Nat.dvd_add_left hq_mb).mp hq_sum)

/-! ### 2. Criterion for an infinite $d$-AP to contain a $b$-anti-Niven number -/

/-- For $b \ge 2$ and positive integers $n, d$, the infinite arithmetic progression
$\{n + j d : j \in \mathbb{N}\}$ contains at least one $b$-anti-Niven number if and only if
$\gcd(n, d, b - 1) = 1$. -/
theorem exists_isAntiNiven_add_mul_iff {b n d : ℕ} (hb : 2 ≤ b) (hn : 0 < n) (hd : 0 < d) :
    (∃ j : ℕ, IsAntiNiven b (n + j * d)) ↔ Nat.gcd n (Nat.gcd d (b - 1)) = 1 := by
  constructor
  · rintro ⟨j, hj⟩
    let δ := Nat.gcd n (Nat.gcd d (b - 1))
    have hδ_pos : 0 < δ :=
      Nat.gcd_pos_of_pos_right n (Nat.gcd_pos_of_pos_right d (by omega))
    by_contra hne
    have hδ_gt : 1 < δ := by omega
    have hδ_n : δ ∣ n := Nat.gcd_dvd_left _ _
    have hδ_rest : δ ∣ Nat.gcd d (b - 1) := Nat.gcd_dvd_right _ _
    have hδ_d : δ ∣ d := dvd_trans hδ_rest (Nat.gcd_dvd_left _ _)
    have hδ_b1 : δ ∣ b - 1 := dvd_trans hδ_rest (Nat.gcd_dvd_right _ _)
    have hδ_njd : δ ∣ n + j * d := dvd_add hδ_n (dvd_mul_of_dvd_right hδ_d j)
    exact not_isAntiNiven_of_dvd_sub_one hb hδ_gt hδ_b1 hδ_njd hj
  · intro hgcd
    obtain ⟨d', hd'_pos, ⟨c, hd'c⟩, hcop⟩ := exists_mul_coprime_digitSum hb hn hd hgcd
    let sn := digitSum b n
    let sd' := digitSum b d'
    have hsd'_pos : 0 < sd' := digitSum_pos hb hd'_pos
    obtain ⟨p, hp_gt, hp, hp_mod⟩ :=
      Nat.forall_exists_prime_gt_and_modEq (max (max b d') sn) hsd'_pos.ne' hcop
    have hb_lt_p : b < p :=
      lt_of_le_of_lt (le_trans (le_max_left b d') (le_max_left (max b d') sn)) hp_gt
    have hd'_lt_p : d' < p :=
      lt_of_le_of_lt (le_trans (le_max_right b d') (le_max_left (max b d') sn)) hp_gt
    have hsn_lt_p : sn < p := lt_of_le_of_lt (le_max_right (max b d') sn) hp_gt
    obtain ⟨k, hk⟩ : sd' ∣ p - sn := (Nat.modEq_iff_dvd' hsn_lt_p.le).mp hp_mod.symm
    have hp_eq : p = sn + k * sd' := by
      have hmul : sd' * k = k * sd' := mul_comm sd' k
      omega
    have hk_pos : 1 ≤ k := by
      rcases eq_or_ne k 0 with rfl | hk0
      · omega
      · omega
    let m := k - 1
    have hkm : k = m + 1 := by omega
    let L := max n d' + 1
    have hn_lt : n < b ^ L := lt_pow_of_lt hb (Nat.lt_succ_of_le (le_max_left n d'))
    have hd'_lt : d' < b ^ L := lt_pow_of_lt hb (Nat.lt_succ_of_le (le_max_right n d'))
    let e₀ : ℕ → ℕ := fun i ↦ (i + 1) * L
    let e₁ : ℕ → ℕ := fun i ↦ (i + 1) * L + if i = m then 1 else 0
    let j₀ := ∑ i ∈ Finset.range (m + 1), b ^ e₀ i
    let j₁ := ∑ i ∈ Finset.range (m + 1), b ^ e₁ i
    have hds₀ : digitSum b (n + j₀ * d') = p := by
      have hsum := digitSum_add_sum_pow_mul (e := e₀) hb hn_lt hd'_lt
        (by dsimp [e₀]; omega) (m + 1) (fun i _ ↦ by dsimp [e₀]; ring_nf; omega)
      dsimp [j₀]
      rw [hsum, ← hkm, ← hp_eq]
    have hds₁ : digitSum b (n + j₁ * d') = p := by
      have hsum := digitSum_add_sum_pow_mul (e := e₁) hb hn_lt hd'_lt
        (by dsimp [e₁]; omega) (m + 1) fun i hi ↦ by
          have hstep_eq : (i + 1 + 1) * L = (i + 1) * L + L := by ring
          dsimp [e₁]
          rw [hstep_eq]
          split_ifs <;> omega
      dsimp [j₁]
      rw [hsum, ← hkm, ← hp_eq]
    have hj_rel : j₁ = j₀ + b ^ ((m + 1) * L) * (b - 1) := by
      dsimp [j₀, j₁]
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hinit : ∑ i ∈ Finset.range m, b ^ e₁ i = ∑ i ∈ Finset.range m, b ^ e₀ i := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hlt_im : i < m := Finset.mem_range.mp hi
        dsimp [e₀, e₁]
        split_ifs with him
        · omega
        · simp
      have hlast : b ^ e₁ m = b ^ e₀ m + b ^ ((m + 1) * L) * (b - 1) := by
        have he₁m : e₁ m = (m + 1) * L + 1 := by simp [e₁]
        have he₀m : e₀ m = (m + 1) * L := rfl
        have hb_split : b = 1 + (b - 1) := by omega
        calc
          b ^ e₁ m = b ^ ((m + 1) * L) * b := by rw [he₁m, pow_succ]
          _ = b ^ ((m + 1) * L) * (1 + (b - 1)) := by nth_rw 2 [hb_split]
          _ = b ^ e₀ m + b ^ ((m + 1) * L) * (b - 1) := by rw [he₀m]; ring
      rw [hinit, hlast, add_assoc]
    have hdiff : n + j₁ * d' = (n + j₀ * d') + b ^ ((m + 1) * L) * (b - 1) * d' := by
      rw [hj_rel]
      ring
    have hnot_dvd_diff : ¬ p ∣ b ^ ((m + 1) * L) * (b - 1) * d' := by
      intro hdvd
      rcases hp.dvd_mul.mp hdvd with hdvd_left | hdvd_d'
      · rcases hp.dvd_mul.mp hdvd_left with hdvd_pow | hdvd_b1
        · have hp_le_b : p ≤ b := Nat.le_of_dvd (by omega) (hp.dvd_of_dvd_pow hdvd_pow)
          omega
        · have hp_le_b1 : p ≤ b - 1 := Nat.le_of_dvd (by omega) hdvd_b1
          omega
      · have hp_le_d' : p ≤ d' := Nat.le_of_dvd hd'_pos hdvd_d'
        omega
    by_cases hp0 : p ∣ n + j₀ * d'
    · have hp1 : ¬ p ∣ n + j₁ * d' := by
        intro hdvd1
        rw [hdiff] at hdvd1
        exact hnot_dvd_diff ((Nat.dvd_add_right hp0).mp hdvd1)
      refine ⟨j₁ * c, ?_⟩
      have heq1 : n + j₁ * c * d = n + j₁ * d' := by
        rw [hd'c]
        ring
      rw [heq1, isAntiNiven_iff, hds₁]
      exact ⟨by omega, hp.coprime_iff_not_dvd.mpr hp1⟩
    · refine ⟨j₀ * c, ?_⟩
      have heq0 : n + j₀ * c * d = n + j₀ * d' := by
        rw [hd'c]
        ring
      rw [heq0, isAntiNiven_iff, hds₀]
      exact ⟨by omega, hp.coprime_iff_not_dvd.mpr hp0⟩

/-! ### 3. Nonexistence of infinite $b$-anti-Niven $d$-APs -/

private lemma exists_lt_prime_dvd_add_mul {p u v : ℕ} (hp : p.Prime) (hv : ¬ p ∣ v) :
    ∃ x < p, p ∣ u + x * v := by
  have hv_pos : 0 < v := by
    rcases eq_or_ne v 0 with rfl | hv0
    · exact False.elim (hv (dvd_zero p))
    · exact Nat.pos_of_ne_zero hv0
  let f : Fin p → Fin p := fun j ↦ ⟨(u + j.1 * v) % p, Nat.mod_lt _ hp.pos⟩
  have hinj : Function.Injective f := by
    intro i j hij
    have hmod : (u + i.1 * v) % p = (u + j.1 * v) % p := congrArg Fin.val hij
    have hstep : ∀ a c : Fin p, a < c → (u + a.1 * v) % p = (u + c.1 * v) % p → False := by
      intro a c hac hmod_ac
      have hlt_mul : a.1 * v < c.1 * v := Nat.mul_lt_mul_of_pos_right hac hv_pos
      have hle_add : u + a.1 * v ≤ u + c.1 * v := by omega
      have hdvd_diff : p ∣ (u + c.1 * v) - (u + a.1 * v) :=
        (Nat.modEq_iff_dvd' hle_add).mp hmod_ac
      rw [Nat.add_sub_add_left, ← Nat.sub_mul] at hdvd_diff
      rcases hp.dvd_mul.mp hdvd_diff with hdvd_ca | hdvd_v
      · have hle_p : p ≤ c.1 - a.1 := Nat.le_of_dvd (by omega) hdvd_ca
        omega
      · exact hv hdvd_v
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact False.elim (hstep i j hlt hmod)
    · rfl
    · exact False.elim (hstep j i hgt hmod.symm)
  obtain ⟨x, hx⟩ := Finite.injective_iff_surjective.mp hinj ⟨0, hp.pos⟩
  exact ⟨x.1, x.2, Nat.dvd_of_mod_eq_zero (congrArg Fin.val hx)⟩

private lemma modEq_sum_finset {ι : Type*} (s : Finset ι) {f g : ι → ℕ} {m : ℕ}
    (h : ∀ i ∈ s, f i ≡ g i [MOD m]) :
    ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [MOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- For any base $b \ge 2$, any starting integer $n \in \mathbb{N}$, and any positive step $d > 0$,
infinitely many indices $j \in \mathbb{N}$ satisfy $\gcd(s_b(n + j d), n + j d) > 1$. -/
theorem infinite_not_coprime_digitSum_add_mul {b : ℕ} (hb : 2 ≤ b) (n : ℕ) {d : ℕ} (hd : 0 < d) :
    {j : ℕ | ¬ (digitSum b (n + j * d)).Coprime (n + j * d)}.Infinite := by
  refine Set.infinite_iff_exists_gt.mpr fun B ↦ ?_
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (max (max b d) B + 1)
  have hb_lt_p : b < p :=
    lt_of_lt_of_le (Nat.lt_succ_of_le (le_trans (le_max_left b d) (le_max_left _ B))) hp_ge
  have hd_lt_p : d < p :=
    lt_of_lt_of_le (Nat.lt_succ_of_le (le_trans (le_max_right b d) (le_max_left _ B))) hp_ge
  have hnot_pb : ¬ p ∣ b := fun hdvd ↦ by
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  have hnot_pb1 : ¬ p ∣ b - 1 := fun hdvd ↦ by
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  have hnot_pd : ¬ p ∣ d := fun hdvd ↦ by
    have hle := Nat.le_of_dvd hd hdvd
    omega
  have hsd_pos : 0 < digitSum b d := digitSum_pos hb hd
  have hsd_le : digitSum b d ≤ d := digitSum_le hb
  have hnot_psd : ¬ p ∣ digitSum b d := fun hdvd ↦ by
    have hle := Nat.le_of_dvd hsd_pos hdvd
    omega
  obtain ⟨k₀, _hk₀_lt, hk₀_dvd⟩ := exists_lt_prime_dvd_add_mul hp (u := digitSum b n) hnot_psd
  let k := p + k₀
  have hp_dvd_ds : p ∣ digitSum b n + k * digitSum b d := by
    have hrew : digitSum b n + k * digitSum b d =
        (digitSum b n + k₀ * digitSum b d) + p * digitSum b d := by
      dsimp [k]
      ring
    rw [hrew]
    exact dvd_add hk₀_dvd (dvd_mul_right p (digitSum b d))
  have hnot_pbd : ¬ p ∣ (b - 1) * d := fun hdvd ↦
    (hp.dvd_mul.mp hdvd).elim hnot_pb1 hnot_pd
  obtain ⟨r, hr_lt, hr_dvd⟩ :=
    exists_lt_prime_dvd_add_mul hp (u := n + k * d) hnot_pbd
  have hr_le_k : r ≤ k := by dsimp [k]; omega
  let L := max (max n d) B + 1
  have hn_lt : n < b ^ L :=
    lt_pow_of_lt hb (Nat.lt_succ_of_le (le_trans (le_max_left n d) (le_max_left _ B)))
  have hd_lt : d < b ^ L :=
    lt_pow_of_lt hb (Nat.lt_succ_of_le (le_trans (le_max_right n d) (le_max_left _ B)))
  have hB_lt_bL : B < b ^ L :=
    lt_pow_of_lt hb (Nat.lt_succ_of_le (le_max_right _ B))
  let e : ℕ → ℕ := fun i ↦ (i + 1) * L * (p - 1) + if i < r then 1 else 0
  let j := ∑ i ∈ Finset.range k, b ^ e i
  have he0 : L ≤ e 0 := by
    have hp2 : 2 ≤ p - 1 := by omega
    have hmul : L * 2 ≤ 1 * L * (p - 1) := by
      rw [one_mul]
      exact Nat.mul_le_mul_left L hp2
    dsimp [e]
    omega
  have hstep : ∀ i, i + 1 < k → e i + L ≤ e (i + 1) := by
    intro i _hi
    have hp2 : 2 ≤ p - 1 := by omega
    have hL2 : L + 1 ≤ L * (p - 1) := by
      have hmul : L * 2 ≤ L * (p - 1) := Nat.mul_le_mul_left L hp2
      omega
    have hbase : (i + 1 + 1) * L * (p - 1) = (i + 1) * L * (p - 1) + L * (p - 1) := by ring
    dsimp [e]
    split_ifs <;> omega
  have hj_gt : B < j := by
    have h0_mem : 0 ∈ Finset.range k := Finset.mem_range.mpr (by dsimp [k]; omega)
    have hle_j : b ^ e 0 ≤ j :=
      Finset.single_le_sum (fun x _hx ↦ Nat.zero_le (b ^ e x)) h0_mem
    have hbL_le : b ^ L ≤ b ^ e 0 := Nat.pow_le_pow_right (by omega) he0
    exact lt_of_lt_of_le hB_lt_bL (hbL_le.trans hle_j)
  have hds_eq : digitSum b (n + j * d) = digitSum b n + k * digitSum b d :=
    digitSum_add_sum_pow_mul hb hn_lt hd_lt he0 k hstep
  have hcop_bp : b.Coprime p := (hp.coprime_iff_not_dvd.mpr hnot_pb).symm
  have hflt : b ^ (p - 1) ≡ 1 [MOD p] := Nat.ModEq.pow_card_sub_one_eq_one hp hcop_bp
  have hterm_mod : ∀ i ∈ Finset.range k, b ^ e i ≡ (if i < r then b else 1) [MOD p] := by
    intro i _hi
    have hpow1 : b ^ ((i + 1) * L * (p - 1)) ≡ 1 [MOD p] := by
      have hexp : (i + 1) * L * (p - 1) = (p - 1) * ((i + 1) * L) := by ring
      rw [hexp, pow_mul]
      simpa using hflt.pow ((i + 1) * L)
    dsimp [e]
    split_ifs with hir
    · rw [pow_succ]
      simpa using hpow1.mul_right b
    · simpa using hpow1
  have hsum_ite : ∑ i ∈ Finset.range k, (if i < r then b else 1) = k + r * (b - 1) := by
    have hk_split : k = r + (k - r) := (Nat.add_sub_of_le hr_le_k).symm
    rw [hk_split, Finset.sum_range_add]
    have hleft : ∑ x ∈ Finset.range r, (if x < r then b else 1) = r * b := by
      have hcongr : ∑ x ∈ Finset.range r, (if x < r then b else 1) =
          ∑ _x ∈ Finset.range r, b := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        exact ite_eq_left_iff.mpr fun hnx ↦ False.elim (hnx (Finset.mem_range.mp hx))
      rw [hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hright : ∑ x ∈ Finset.range (k - r), (if r + x < r then b else 1) = k - r := by
      have hcongr : ∑ x ∈ Finset.range (k - r), (if r + x < r then b else 1) =
          ∑ _x ∈ Finset.range (k - r), 1 := by
        refine Finset.sum_congr rfl fun x _hx ↦ ?_
        exact ite_eq_right_iff.mpr fun hlt ↦ by omega
      rw [hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    rw [hleft, hright]
    have hb_eq : b = (b - 1) + 1 := by omega
    calc
      r * b + (k - r) = r * ((b - 1) + 1) + (k - r) := by nth_rw 1 [hb_eq]
      _ = r * (b - 1) + (r + (k - r)) := by ring
      _ = r + (k - r) + r * (b - 1) := by ring
  have hj_mod : j ≡ k + r * (b - 1) [MOD p] := by
    dsimp [j]
    rw [← hsum_ite]
    exact modEq_sum_finset (Finset.range k) hterm_mod
  have hnjd_mod : n + j * d ≡ (n + k * d) + r * ((b - 1) * d) [MOD p] := by
    have hmul := (hj_mod.mul_right d).add_left n
    have hring : n + (k + r * (b - 1)) * d = (n + k * d) + r * ((b - 1) * d) := by ring
    rwa [hring] at hmul
  have hp_dvd_njd : p ∣ n + j * d :=
    Nat.modEq_zero_iff_dvd.mp (hnjd_mod.trans (Nat.modEq_zero_iff_dvd.mpr hr_dvd))
  refine ⟨j, ?_, hj_gt⟩
  rw [Set.mem_ofPred_eq, hds_eq]
  intro hcop_j
  have hp_one : p ∣ 1 := hcop_j.gcd_eq_one ▸ Nat.dvd_gcd hp_dvd_ds hp_dvd_njd
  exact hp.not_dvd_one hp_one

/-- Every infinite arithmetic progression $\{n + j d : j \in \mathbb{N}\}$ with $b \ge 2$ and
$n, d > 0$ contains infinitely many terms that are not $b$-anti-Niven. -/
theorem infinite_not_isAntiNiven_add_mul {b n d : ℕ} (hb : 2 ≤ b) (hn : 0 < n) (hd : 0 < d) :
    {j : ℕ | ¬ IsAntiNiven b (n + j * d)}.Infinite := by
  have heq : {j : ℕ | ¬ IsAntiNiven b (n + j * d)} =
      {j : ℕ | ¬ (digitSum b (n + j * d)).Coprime (n + j * d)} := by
    ext j
    simp only [Set.mem_ofPred_eq, isAntiNiven_iff, not_and]
    exact ⟨fun h ↦ h (Nat.add_pos_left hn (j * d)), fun h _ ↦ h⟩
  rw [heq]
  exact infinite_not_coprime_digitSum_add_mul hb n hd

/-- For $b \ge 2$ and positive integers $n, d$, the infinite arithmetic progression
$\{n + j d : j \in \mathbb{N}\}$ is never an infinite $b$-anti-Niven $d$-AP. -/
theorem not_isInfiniteAntiNivenAP {b n d : ℕ} (hb : 2 ≤ b) (hn : 0 < n) (hd : 0 < d) :
    ¬ IsInfiniteAntiNivenAP b n d := by
  intro hap
  obtain ⟨j, hj⟩ := (infinite_not_isAntiNiven_add_mul hb hn hd).nonempty
  exact hj ((isInfiniteAntiNivenAP_iff.mp hap).2.2 j)

/-- For any base $b \ge 2$ and any positive common difference $d$, there exists no infinite
$b$-anti-Niven $d$-AP. -/
theorem not_exists_isInfiniteAntiNivenAP {b d : ℕ} (hb : 2 ≤ b) (hd : 0 < d) :
    ¬ ∃ n, IsInfiniteAntiNivenAP b n d := by
  rintro ⟨n, hap⟩
  exact not_isInfiniteAntiNivenAP hb (isInfiniteAntiNivenAP_iff.mp hap).1 hd hap

/-! ### 4. Arbitrarily long finite $b$-anti-Niven $d$-APs -/

private lemma isAntiNivenAP_of_pow_bound {b t m : ℕ} (hb : 2 ≤ b) (ht : 0 < t) (hm : 1 ≤ m)
    (hbound : t * (m * (b - 1) + 1) ≤ b ^ m) :
    IsAntiNivenAP b (b * (b ^ m - 1) * (m * (b - 1) + 1) + 1)
      (b * (b ^ m - 1) * (m * (b - 1) + 1)) t := by
  let s := m * (b - 1) + 1
  let d := b * (b ^ m - 1) * s
  change IsAntiNivenAP b (d + 1) d t
  have hbm_gt : 1 < b ^ m := Nat.one_lt_pow (by omega) (by omega)
  have hs_pos : 0 < s := by dsimp [s]; omega
  have hd_pos : 0 < d := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hs_pos
  rw [isAntiNivenAP_iff]
  refine ⟨by omega, hd_pos, ht, fun j hj ↦ ?_⟩
  rw [isAntiNiven_iff]
  refine ⟨by omega, ?_⟩
  let j_tilde := (j + 1) * s
  have hj1 : 1 ≤ j_tilde := Nat.mul_pos (by omega) hs_pos
  have hj_le : j_tilde ≤ b ^ m :=
    (Nat.mul_le_mul_right s (by omega)).trans hbound
  have hterm : (d + 1) + j * d = 1 + b * (j_tilde * (b ^ m - 1)) := by
    dsimp [d, j_tilde]
    ring
  have hds : digitSum b ((d + 1) + j * d) = s := by
    rw [hterm, digitSum_add_base_mul hb (by omega), digitSum_mul_pow_sub_one hb hm hj1 hj_le]
    dsimp [s]
    omega
  rw [hds, Nat.coprime_iff_gcd_eq_one]
  apply Nat.eq_one_of_dvd_one
  let g := Nat.gcd s ((d + 1) + j * d)
  change g ∣ 1
  have hg_s : g ∣ s := Nat.gcd_dvd_left _ _
  have hg_n : g ∣ (d + 1) + j * d := Nat.gcd_dvd_right _ _
  have hmod1 : (d + 1) + j * d = s * ((j + 1) * b * (b ^ m - 1)) + 1 := by
    dsimp [d]
    ring
  rw [hmod1] at hg_n
  exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hg_s _)).mp hg_n

/-- For every base $b \ge 2$ and every positive length $t$, there exist infinitely many pairs
$(n, d) \in \mathbb{N} \times \mathbb{N}$ such that $\{n + j d : 0 \le j < t\}$ is a
$b$-anti-Niven $d$-AP of length $t$. -/
theorem infinite_isAntiNivenAP_of_length {b t : ℕ} (hb : 2 ≤ b) (ht : 0 < t) :
    {nd : ℕ × ℕ | IsAntiNivenAP b nd.1 nd.2 t}.Infinite := by
  let u : ℕ → ℕ := fun k ↦ t + 3 * b + k
  let m : ℕ → ℕ := fun k ↦ 3 * u k
  let s : ℕ → ℕ := fun k ↦ m k * (b - 1) + 1
  let d : ℕ → ℕ := fun k ↦ b * (b ^ m k - 1) * s k
  have hd_mono : StrictMono d := by
    intro x y hxy
    have hm_lt : m x < m y := by dsimp [m, u]; omega
    have hpow_lt : b ^ m x < b ^ m y := Nat.pow_lt_pow_right (by omega) hm_lt
    have hpow_gt : 1 < b ^ m x := Nat.one_lt_pow (by dsimp [m, u]; omega) (by omega)
    have hsub_lt : b ^ m x - 1 < b ^ m y - 1 := by omega
    have hs_lt : s x < s y := by
      have hmul : m x * (b - 1) < m y * (b - 1) := Nat.mul_lt_mul_of_pos_right hm_lt (by omega)
      dsimp [s]
      omega
    calc
      b * (b ^ m x - 1) * s x < b * (b ^ m y - 1) * s x :=
        Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hsub_lt (by omega))
          (by dsimp [s]; omega)
      _ < b * (b ^ m y - 1) * s y :=
        Nat.mul_lt_mul_of_pos_left hs_lt (Nat.mul_pos (by omega) (by omega))
  refine Set.infinite_of_injective_forall_mem (f := fun k ↦ (d k + 1, d k)) ?_ ?_
  · intro x y hxy
    exact hd_mono.injective (congrArg Prod.snd hxy)
  · intro k
    have hu_pow : u k + 1 ≤ b ^ u k := by
      have hlt := lt_pow_of_lt hb (Nat.lt_succ_self (u k))
      have hle : b ^ u k * 2 ≤ b ^ (u k + 1) := by
        rw [pow_succ]
        exact Nat.mul_le_mul_left (b ^ u k) hb
      have hlt2 : u k < b ^ u k :=
        calc
          u k < 2 ^ u k := (u k).lt_two_pow_self
          _ ≤ b ^ u k := Nat.pow_le_pow_left hb (u k)
      omega
    have ht_le : t ≤ u k + 1 := by dsimp [u]; omega
    have hm_le : m k * (b - 1) + 1 ≤ (u k + 1) * (u k + 1) := by
      have h3b : 3 * (b - 1) ≤ u k := by dsimp [u]; omega
      have hmul : u k * (3 * (b - 1)) ≤ u k * u k := Nat.mul_le_mul_left (u k) h3b
      have hsq : (u k + 1) * (u k + 1) = u k * u k + 2 * u k + 1 := by ring
      have hm_eq : m k * (b - 1) + 1 = u k * (3 * (b - 1)) + 1 := by dsimp [m]; ring
      omega
    have hbound : t * (m k * (b - 1) + 1) ≤ b ^ m k := by
      calc
        t * (m k * (b - 1) + 1) ≤ (u k + 1) * ((u k + 1) * (u k + 1)) :=
          Nat.mul_le_mul ht_le hm_le
        _ ≤ b ^ u k * (b ^ u k * b ^ u k) :=
          Nat.mul_le_mul hu_pow (Nat.mul_le_mul hu_pow hu_pow)
        _ = b ^ m k := by
          rw [← pow_add, ← pow_add]
          congr 1
          dsimp [m]
          omega
    exact isAntiNivenAP_of_pow_bound hb ht (by dsimp [m, u]; omega) hbound

/-- For every base $b \ge 2$ and every positive length $t$, there exist positive integers $n$ and
$d$ such that $\{n + j d : 0 \le j < t\}$ is a $b$-anti-Niven $d$-AP of length $t$. -/
theorem exists_isAntiNivenAP_of_length {b t : ℕ} (hb : 2 ≤ b) (ht : 0 < t) :
    ∃ n d, IsAntiNivenAP b n d t := by
  obtain ⟨⟨n, d⟩, hap⟩ := (infinite_isAntiNivenAP_of_length hb ht).nonempty
  exact ⟨n, d, hap⟩

end Papers.arxiv_2308_05228

end
