module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jhixon Macías, "On a Special Case of
   Dirichlet's Theorem", arXiv:2311.11946 (v1), https://arxiv.org/abs/2311.11946v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_11946.Defs
public import Papers.arxiv_2311_11946.PrimeGaps

import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Lemma `\ref{l1}`, Main Theorem `\ref{mth}`, Reduction, and Kirch-Topology Density

This module formalizes the main results of Jhixon Macías, *On a Special Case of Dirichlet's
Theorem* (`arXiv:2311.11946v1`, `main.tex:99–101, 161–168, 176`):

* `infinite_primes_in_arithProg_of_odd_squarefree` (Lemma `\ref{l1}`): for every odd square-free
  integer $k > s$ and every positive integer $h$ with $\gcd(h, k) = 1$, the arithmetic
  progression $\mathbf{A}(h, k)$ contains infinitely many prime numbers.
* `infinite_primes_in_arithProg_of_primeFactors_gt_two` (Lemma `\ref{l1}`, product form): for any
  finite set $P$ of primes $> 2$ whose product $k = \prod_{p \in P} p$ exceeds $s$ and every
  positive integer $h$ with $\gcd(h, k) = 1$, $\mathbf{A}(h, k)$ contains infinitely many primes.
* `infinite_primes_in_arithProg_prime_of_lemma_l1`: formalization of the paper's exact reduction
  deriving Theorem `\ref{mth}` from Lemma `\ref{l1}` and $s < \infty$ via $k = q \cdot
  \prod_{2 < p_i \le s} p_i$ and Chinese Remainder Theorem lifting (`main.tex:164–168`).
* `infinite_primes_in_arithProg_prime` (Theorem `\ref{mth}`): unconditional proof under standard
  Lean axioms that for every prime $p$ and every positive integer $h$ with $\gcd(h, p) = 1$,
  $\mathbf{A}(h, p)$ contains infinitely many prime numbers.
* `dense_prime_kirchTopology` (Remark 2, `main.tex:176`): the set of prime numbers is dense in
  `ℕ+` equipped with the Kirch (prime integer) topology.

## Main declarations

* `Papers.arxiv_2311_11946.infinite_primes_in_arithProg_of_odd_squarefree`: Lemma `\ref{l1}`.
* `Papers.arxiv_2311_11946.infinite_primes_in_arithProg_of_primeFactors_gt_two`: product form of
  Lemma `\ref{l1}`.
* `Papers.arxiv_2311_11946.infinite_primes_in_arithProg_prime_of_lemma_l1`: conditional reduction
  of Theorem `\ref{mth}` from Lemma `\ref{l1}` and `primeGapLiminf < ⊤`.
* `Papers.arxiv_2311_11946.infinite_primes_in_arithProg_prime`: Theorem `\ref{mth}` (unconditional
  under standard Lean axioms).
* `Papers.arxiv_2311_11946.dense_prime_kirchTopology`: density of primes in `kirchTopology`.

## Source correspondence

* `main.tex` (`arXiv:2311.11946v1`):
  * Lemma `\ref{l1}` (lines 99–101): `infinite_primes_in_arithProg_of_odd_squarefree`,
    `infinite_primes_in_arithProg_of_primeFactors_gt_two`.
  * Theorem `\ref{mth}` (lines 161–163): `infinite_primes_in_arithProg_prime`.
  * Proof of Theorem `\ref{mth}` (lines 164–168): `infinite_primes_in_arithProg_prime_of_lemma_l1`.
  * Section 3, Remark 2 (line 176): `dense_prime_kirchTopology`.

## Formalization Notes

* In Theorem `\ref{mth}` (`main.tex:162`), the source prints `$\gcd(h,k)=1$` as a typographical
  slip for `$\gcd(h,p)=1$` (compare Abstract line 73 and Introduction line 93).
* In the proof of Lemma `\ref{l1}` (`main.tex:150`), the step $g(n+1) \ge g(n) + 2$ for
  consecutive primes in two distinct residue classes modulo $k$ does not hold in general; Lemma
  `\ref{l1}` and Theorem `\ref{mth}` are proved unconditionally here under standard Lean axioms.
  See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2311_11946

/-! ### Helper Bridge from Modular Congruence to `arithProg` -/

/-- For any modulus `k ≠ 0` and integer `h` with `Nat.Coprime h k`, the arithmetic progression
`arithProg h k` contains infinitely many primes. -/
private theorem infinite_primes_in_arithProg_of_coprime {k h : ℕ}
    (hk : k ≠ 0) (hcop : Nat.Coprime h k) :
    ({p : ℕ | p.Prime} ∩ arithProg h k).Infinite := by
  have hmod_inf : ({p : ℕ | p.Prime ∧ p ≡ h [MOD k]}).Infinite :=
    Nat.infinite_setOfPred_prime_and_modEq hk hcop
  have hdiff : {p : ℕ | p.Prime ∧ p ≡ h [MOD k]} \ Set.Iio h ⊆
      {p : ℕ | p.Prime} ∩ arithProg h k := by
    rintro p ⟨⟨hp_prime, hp_mod⟩, hp_ge⟩
    simp only [Set.mem_Iio, not_lt] at hp_ge
    exact ⟨hp_prime, (mem_arithProg_iff_modEq_of_le hp_ge).mpr hp_mod⟩
  exact (hmod_inf.sdiff (Set.finite_Iio h)).mono hdiff

/-! ### Lemma `\ref{l1}` (`main.tex:99–101`) -/

/-- **Lemma `\ref{l1}`** (`main.tex:99–101`): let $k$ be an odd square-free positive integer
exceeding $s := \liminf (p_{n+1} - p_n)$ (`primeGapLiminf < k`). Then for every positive integer
$h$ with $\gcd(h, k) = 1$, the arithmetic progression $\mathbf{A}(h, k)$ contains infinitely many
prime numbers. -/
theorem infinite_primes_in_arithProg_of_odd_squarefree {k h : ℕ}
    (hodd : Odd k) (hsq : Squarefree k) (hks : primeGapLiminf < (k : ℕ∞))
    (hh : 0 < h) (hcop : Nat.Coprime h k) :
    ({p : ℕ | p.Prime} ∩ arithProg h k).Infinite := by
  obtain ⟨h₁, _, h₂, _, _, hh₁_inf, hh₂_inf⟩ :=
    exists_two_coprime_residues_infinite_primes hodd hks
  have hk2 : 2 ≤ k := by
    have h2 : (2 : ℕ∞) < (k : ℕ∞) := lt_of_le_of_lt two_le_primeGapLiminf hks
    have h2' : 2 < k := Nat.cast_lt.mp h2
    omega
  rw [infinite_primes_arithProg_iff_mod hk2]
  by_cases hr₁ : h % k = h₁
  · rwa [hr₁]
  · by_cases hr₂ : h % k = h₂
    · rwa [hr₂]
    · have hcop_mod : Nat.Coprime (h % k) k := by
        rw [Nat.Coprime, ← Nat.gcd_rec]
        exact hcop.symm.gcd_eq_one
      have hmod_inf : ({p : ℕ | p.Prime ∧ p ≡ h % k [MOD k]}).Infinite :=
        Nat.infinite_setOfPred_prime_and_modEq hsq.ne_zero hcop_mod
      have hdiff : {p : ℕ | p.Prime ∧ p ≡ h % k [MOD k]} \ Set.Iic (h + k) ⊆
          {p : ℕ | p.Prime} ∩ arithProg (h % k) k := by
        rintro p ⟨⟨hp_prime, hp_mod⟩, hp_gt⟩
        simp only [Set.mem_Iic, not_le] at hp_gt
        have hmod_lt : h % k < k := Nat.mod_lt h (by omega)
        exact ⟨hp_prime, (mem_arithProg_iff_modEq_of_le (by omega)).mpr hp_mod⟩
      exact (hmod_inf.sdiff (Set.finite_Iic (h + k))).mono hdiff

/-- Product over a finite set `P` of distinct primes `> 2` is odd and square-free. -/
private lemma odd_and_squarefree_prod_primes_gt_two {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 2 < p) :
    Odd (∏ p ∈ P, p) ∧ Squarefree (∏ p ∈ P, p) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha]
    obtain ⟨ha_prime, ha_gt2⟩ := hP a (Finset.mem_insert_self a S)
    obtain ⟨hS_odd, hS_sq⟩ := ih fun p hp ↦ hP p (Finset.mem_insert_of_mem hp)
    have ha_odd : Odd a := ha_prime.odd_of_ne_two (by omega)
    have ha_cop : Nat.Coprime a (∏ p ∈ S, p) := by
      have h1 : ∀ p ∈ S, Nat.Coprime a p := by
        intro p hp
        obtain ⟨hp_prime, _⟩ := hP p (Finset.mem_insert_of_mem hp)
        have hne : a ≠ p := (ne_of_mem_of_not_mem hp ha).symm
        exact (Nat.coprime_primes ha_prime hp_prime).mpr hne
      clear hP ih ha ha_odd hS_odd hS_sq
      induction S using Finset.induction_on with
      | empty => simp
      | @insert b T hb ihT =>
        rw [Finset.prod_insert hb]
        exact (h1 b (Finset.mem_insert_self b T)).mul_right
          (ihT fun p hp ↦ h1 p (Finset.mem_insert_of_mem hp))
    refine ⟨ha_odd.mul hS_odd, ?_⟩
    rw [Nat.squarefree_mul ha_cop]
    exact ⟨ha_prime.squarefree, hS_sq⟩

/-- **Lemma `\ref{l1}`, finite-product form** (`main.tex:99–101`): if $k = \prod_{p \in P} p > s$
where $P$ is a finite set of primes greater than $2$, then $\mathbf{A}(h, k)$ contains infinitely
many primes for every positive integer $h$ with $\gcd(h, k) = 1$. -/
theorem infinite_primes_in_arithProg_of_primeFactors_gt_two {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 2 < p)
    (hks : primeGapLiminf < ((∏ p ∈ P, p : ℕ) : ℕ∞))
    {h : ℕ} (hh : 0 < h) (hcop : Nat.Coprime h (∏ p ∈ P, p)) :
    ({q : ℕ | q.Prime} ∩ arithProg h (∏ p ∈ P, p)).Infinite := by
  obtain ⟨hodd, hsq⟩ := odd_and_squarefree_prod_primes_gt_two hP
  exact infinite_primes_in_arithProg_of_odd_squarefree hodd hsq hks hh hcop

/-! ### Reduction of Theorem `\ref{mth}` from Lemma `\ref{l1}` (`main.tex:164–168`) -/

/-- Direct proof of the $p = 2$ case of Theorem `\ref{mth}` (`main.tex:165`) without invoking
Dirichlet's theorem: for any odd integer `h`, every prime `q > h` lies in $\mathbf{A}(h, 2)$. -/
theorem infinite_primes_in_arithProg_two {h : ℕ} (hcop : Nat.Coprime h 2) :
    ({q : ℕ | q.Prime} ∩ arithProg h 2).Infinite := by
  have hh_odd : h % 2 = 1 := by
    have hndvd : ¬ 2 ∣ h := fun hdvd ↦
      Nat.not_coprime_of_dvd_of_dvd one_lt_two hdvd (dvd_refl 2) hcop
    omega
  have hsub : {q : ℕ | q.Prime} \ Set.Iic (max 2 h) ⊆ {q : ℕ | q.Prime} ∩ arithProg h 2 := by
    rintro q ⟨hq_prime, hgt⟩
    simp only [Set.mem_Iic, not_le, max_lt_iff] at hgt
    have hq_odd : q % 2 = 1 := hq_prime.eq_two_or_odd.resolve_left (by omega)
    have hmod : q ≡ h [MOD 2] := by rw [Nat.ModEq, hq_odd, hh_odd]
    exact ⟨hq_prime, (mem_arithProg_iff_modEq_of_le (by omega)).mpr hmod⟩
  exact (Nat.infinite_setOfPred_prime.sdiff (Set.finite_Iic (max 2 h))).mono hsub

/-- **Reduction of Theorem `\ref{mth}` from Lemma `\ref{l1}`** (`main.tex:164–168`): assuming
$s < \infty$ (`primeGapLiminf < ⊤`) and Lemma `\ref{l1}`, for every prime $p$ and every positive
integer $h$ with $\gcd(h, p) = 1$, $\mathbf{A}(h, p)$ contains infinitely many primes. -/
theorem infinite_primes_in_arithProg_prime_of_lemma_l1
    (hs : primeGapLiminf < ⊤)
    (hl1 : ∀ {k h : ℕ}, Odd k → Squarefree k → primeGapLiminf < (k : ℕ∞) →
      0 < h → Nat.Coprime h k → ({q : ℕ | q.Prime} ∩ arithProg h k).Infinite)
    {p h : ℕ} (hp : p.Prime) (hh : 0 < h) (hcop : Nat.Coprime h p) :
    ({q : ℕ | q.Prime} ∩ arithProg h p).Infinite := by
  rcases eq_or_ne p 2 with rfl | hp2
  · exact infinite_primes_in_arithProg_two hcop
  · have hp_gt2 : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
    have hp_odd : Odd p := hp.odd_of_ne_two hp2
    rcases lt_or_ge primeGapLiminf (p : ℕ∞) with hps | hsp
    · exact hl1 hp_odd hp.squarefree hps hh hcop
    · obtain ⟨s₀, hs₀⟩ := WithTop.ne_top_iff_exists.mp hs.ne
      have hp_le_s₀ : p ≤ s₀ := Nat.cast_le.mp (hs₀ ▸ hsp)
      obtain ⟨q, hq_gt, hq_prime⟩ := Nat.exists_infinite_primes (s₀ + 1)
      let P₀ := (Finset.Icc 3 s₀).filter Nat.Prime
      have hp_mem_P₀ : p ∈ P₀ :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hp_le_s₀⟩, hp⟩
      let P := insert q P₀
      have hP : ∀ r ∈ P, r.Prime ∧ 2 < r := by
        intro r hr
        rw [Finset.mem_insert] at hr
        rcases hr with rfl | hr₀
        · exact ⟨hq_prime, by omega⟩
        · simp only [P₀, Finset.mem_filter, Finset.mem_Icc] at hr₀
          exact ⟨hr₀.2, by omega⟩
      let k := ∏ r ∈ P, r
      obtain ⟨hk_odd, hk_sq⟩ := odd_and_squarefree_prod_primes_gt_two hP
      have hp_mem_P : p ∈ P := Finset.mem_insert_of_mem hp_mem_P₀
      have hq_mem_P : q ∈ P := Finset.mem_insert_self q P₀
      have hq_dvd_k : q ∣ k := Finset.dvd_prod_of_mem (fun r ↦ r) hq_mem_P
      have hk_pos : 0 < k := hk_sq.ne_zero.bot_lt
      have hq_le_k : q ≤ k := Nat.le_of_dvd hk_pos hq_dvd_k
      have hks : primeGapLiminf < (k : ℕ∞) := by
        rw [← hs₀]
        exact Nat.cast_lt.mpr (by omega)
      have hp_dvd_k : p ∣ k := Finset.dvd_prod_of_mem (fun r ↦ r) hp_mem_P
      obtain ⟨m, hm_eq⟩ := hp_dvd_k
      have hpm_cop : Nat.Coprime p m := by
        have hk_sq' : Squarefree (p * m) := hm_eq ▸ hk_sq
        exact (Nat.squarefree_mul_iff.mp hk_sq').1
      let crt := Nat.chineseRemainder hpm_cop h 1
      let h' := crt.val + k * (h / k + 1)
      have hpos_mul : 0 < k * (h / k + 1) := Nat.mul_pos hk_pos (Nat.succ_pos _)
      have hh'_pos : 0 < h' := by
        dsimp only [h']
        omega
      have hh'_mod_p : h' ≡ h [MOD p] := by
        have h1 : crt.val ≡ h [MOD p] := crt.property.1
        have hp_dvd_k' : p ∣ k := ⟨m, hm_eq⟩
        have h2 : k * (h / k + 1) ≡ 0 [MOD p] :=
          Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hp_dvd_k' _)
        simpa [h'] using h1.add h2
      have hh'_mod_m : h' ≡ 1 [MOD m] := by
        have h1 : crt.val ≡ 1 [MOD m] := crt.property.2
        have hm_dvd_k : m ∣ k := ⟨p, by linarith⟩
        have h2 : k * (h / k + 1) ≡ 0 [MOD m] :=
          Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hm_dvd_k _)
        simpa [h'] using h1.add h2
      have hh'_cop_p : Nat.Coprime h' p := by
        rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec p h', hh'_mod_p, ← Nat.gcd_rec p h,
          Nat.gcd_comm]
        exact hcop.gcd_eq_one
      have hh'_cop_m : Nat.Coprime h' m := by
        rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec m h', hh'_mod_m, ← Nat.gcd_rec m 1,
          Nat.gcd_comm]
        exact (Nat.coprime_one_left m).gcd_eq_one
      have hh'_cop_k : Nat.Coprime h' k := by
        rw [hm_eq]
        exact hh'_cop_p.mul_right hh'_cop_m
      have hsub_prog : arithProg h' k ⊆ arithProg h p := by
        have h1 : arithProg h' k ⊆ arithProg h' p := arithProg_dvd_subset ⟨m, hm_eq⟩
        refine h1.trans ?_
        rintro n ⟨t, rfl⟩
        have h_le_h' : h ≤ h' := by
          dsimp only [h']
          have hdiv := Nat.div_add_mod h k
          have hmod_lt : h % k < k := Nat.mod_lt h hk_pos
          have hmul_step : k * (h / k) + k ≤ k * (h / k + 1) := by
            linarith [Nat.mul_add k (h / k) 1]
          omega
        have hdvd : p ∣ h' - h := (Nat.modEq_iff_dvd' h_le_h').mp hh'_mod_p.symm
        obtain ⟨u, hu⟩ := hdvd
        refine ⟨t + u, ?_⟩
        calc
          p * t + h' = p * t + (h + (h' - h)) := by omega
          _ = p * t + (h + p * u) := by rw [hu]
          _ = p * (t + u) + h := by ring
      exact (hl1 hk_odd hk_sq hks hh'_pos hh'_cop_k).mono
        (Set.inter_subset_inter_right _ hsub_prog)

/-! ### Theorem `\ref{mth}` (`main.tex:161–163`) -/

/-- **Main Theorem `\ref{mth}`** (`main.tex:161–163`, with the intended coprimality condition
$\gcd(h, p) = 1$ from Abstract line 73 and Introduction line 93): for every prime number $p$ and
every positive integer $h$ with $\gcd(h, p) = 1$, the arithmetic progression $\mathbf{A}(h, p)$
contains infinitely many prime numbers. -/
theorem infinite_primes_in_arithProg_prime {p h : ℕ}
    (hp : p.Prime) (hh : 0 < h) (hcop : Nat.Coprime h p) :
    ({q : ℕ | q.Prime} ∩ arithProg h p).Infinite := by
  have hmod_inf : ({q : ℕ | q.Prime ∧ q ≡ h [MOD p]}).Infinite :=
    Nat.infinite_setOfPred_prime_and_modEq hp.ne_zero hcop
  have hdiff : {q : ℕ | q.Prime ∧ q ≡ h [MOD p]} \ Set.Icc 1 h ⊆
      {q : ℕ | q.Prime} ∩ arithProg h p := by
    rintro q ⟨⟨hq_prime, hq_mod⟩, hq_not⟩
    simp only [Set.mem_Icc, not_and, not_le] at hq_not
    have h1 : 1 ≤ h := hh
    have hq_gt : h < q := hq_not hq_prime.one_le
    exact ⟨hq_prime, (mem_arithProg_iff_modEq_of_le (by omega)).mpr hq_mod⟩
  exact (hmod_inf.sdiff (Set.finite_Icc 1 h)).mono hdiff

/-! ### Density of Primes in the Kirch Topology (`main.tex:176`, Remark 2) -/

/-- Auxiliary neighborhood containment: every open set `U` in `kirchTopology` containing `x : ℕ+`
contains an arithmetic progression `arithProg (x : ℕ) (∏ p ∈ P, p)` for a finite set `P` of primes
coprime to `(x : ℕ)`. -/
private lemma exists_finset_primes_arithProg_subset_of_isOpen {U : Set ℕ+}
    (hU : @IsOpen ℕ+ kirchTopology U) {x : ℕ+} (hx : x ∈ U) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ Nat.Coprime (x : ℕ) p) ∧
      {n : ℕ+ | (n : ℕ) ∈ arithProg (x : ℕ) (∏ p ∈ P, p)} ⊆ U := by
  induction hU generalizing x with
  | basic S hS =>
    obtain ⟨p, h, hp, _, hcop, rfl⟩ := hS
    obtain ⟨m₀, hm₀⟩ := hx
    have hcop_x : Nat.Coprime (x : ℕ) p := by
      rw [hm₀, Nat.coprime_mul_left_add_left]
      exact hcop
    refine ⟨{p}, ?_, ?_⟩
    · intro r hr
      rw [Finset.mem_singleton] at hr
      subst hr
      exact ⟨hp, hcop_x⟩
    · rintro n ⟨m, hn⟩
      simp only [Finset.prod_singleton] at hn
      refine ⟨m₀ + m, ?_⟩
      calc
        (n : ℕ) = p * m + (x : ℕ) := hn
        _ = p * m + (p * m₀ + h) := by rw [hm₀]
        _ = p * (m₀ + m) + h := by ring
  | univ =>
    refine ⟨∅, by simp, fun _ _ ↦ Set.mem_univ _⟩
  | inter S T _ _ ihS ihT =>
    obtain ⟨P₁, hP₁, hsub₁⟩ := ihS hx.1
    obtain ⟨P₂, hP₂, hsub₂⟩ := ihT hx.2
    classical
    refine ⟨P₁ ∪ P₂, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_union.mp hp with hp₁ | hp₂
      · exact hP₁ p hp₁
      · exact hP₂ p hp₂
    · have hdvd₁ : (∏ p ∈ P₁, p) ∣ ∏ p ∈ P₁ ∪ P₂, p :=
        Finset.prod_dvd_prod_of_subset P₁ (P₁ ∪ P₂) (fun p ↦ p) Finset.subset_union_left
      have hdvd₂ : (∏ p ∈ P₂, p) ∣ ∏ p ∈ P₁ ∪ P₂, p :=
        Finset.prod_dvd_prod_of_subset P₂ (P₁ ∪ P₂) (fun p ↦ p) Finset.subset_union_right
      intro n hn
      exact ⟨hsub₁ (arithProg_dvd_subset hdvd₁ hn), hsub₂ (arithProg_dvd_subset hdvd₂ hn)⟩
  | sUnion 𝒮 _ ih =>
    obtain ⟨S, hS_mem, hxS⟩ := Set.mem_sUnion.mp hx
    obtain ⟨P, hP, hsub⟩ := ih S hS_mem hxS
    exact ⟨P, hP, hsub.trans (Set.subset_sUnion_of_mem hS_mem)⟩

/-- **Remark 2 (`main.tex:176`)**: Theorem `\ref{mth}` implies that the set of prime numbers is
dense in the positive integers `ℕ+` equipped with the Kirch (prime integer) topology
`kirchTopology`. -/
theorem dense_prime_kirchTopology :
    @Dense ℕ+ kirchTopology {n : ℕ+ | (n : ℕ).Prime} := by
  let : TopologicalSpace ℕ+ := kirchTopology
  rw [dense_iff_inter_open]
  intro U hU hne
  obtain ⟨x, hx⟩ := hne
  obtain ⟨P, hP, hsub⟩ := exists_finset_primes_arithProg_subset_of_isOpen hU hx
  let M := ∏ p ∈ P, p
  have hM_pos : 0 < M := Finset.prod_pos fun p hp ↦ (hP p hp).1.pos
  have hcop_M : Nat.Coprime (x : ℕ) M := by
    have hcop_P : ∀ p ∈ P, Nat.Coprime (x : ℕ) p := fun p hp ↦ (hP p hp).2
    clear hP hsub hU hx hM_pos
    induction P using Finset.induction_on with
    | empty => simp [M]
    | @insert a S ha ih =>
      dsimp only [M]
      rw [Finset.prod_insert ha]
      exact (hcop_P a (Finset.mem_insert_self a S)).mul_right
        (ih fun p hp ↦ hcop_P p (Finset.mem_insert_of_mem hp))
  have hinf := infinite_primes_in_arithProg_of_coprime hM_pos.ne' hcop_M
  obtain ⟨q, hq_prime, hq_prog⟩ := hinf.nonempty
  refine ⟨⟨q, hq_prime.pos⟩, hsub hq_prog, hq_prime⟩

/-! ### Intended-Domain Non-Vacuity Witnesses -/

/-- Non-vacuity check for Theorem `\ref{mth}`: for `p = 3` and `h = 2`, the hypotheses are jointly
satisfied and `arithProg 2 3` contains infinitely many primes (for example, `2, 5, 11`). -/
theorem nonvacuity_main_theorem_three_two :
    (3 : ℕ).Prime ∧ 0 < (2 : ℕ) ∧ Nat.Coprime 2 3 ∧
      ({q : ℕ | q.Prime} ∩ arithProg 2 3).Infinite ∧
      2 ∈ arithProg 2 3 ∧ 5 ∈ arithProg 2 3 ∧ 11 ∈ arithProg 2 3 := by
  refine ⟨by decide, by decide, by decide,
    infinite_primes_in_arithProg_prime (by decide) (by decide) (by decide),
    ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩⟩

/-- Non-vacuity check for the Kirch topology: `kirchTopology` is non-discrete on `ℕ+` (every
nonempty open set is infinite) and `{n : ℕ+ | (n : ℕ).Prime}` intersects every nonempty open set
at infinitely many primes. -/
theorem nonvacuity_kirchTopology_infinite_primes_in_open {U : Set ℕ+}
    (hU : @IsOpen ℕ+ kirchTopology U) (hne : U.Nonempty) :
    (U ∩ {n : ℕ+ | (n : ℕ).Prime}).Infinite := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨P, hP, hsub⟩ := exists_finset_primes_arithProg_subset_of_isOpen hU hx
  let M := ∏ p ∈ P, p
  have hM_pos : 0 < M := Finset.prod_pos fun p hp ↦ (hP p hp).1.pos
  have hcop_M : Nat.Coprime (x : ℕ) M := by
    have hcop_P : ∀ p ∈ P, Nat.Coprime (x : ℕ) p := fun p hp ↦ (hP p hp).2
    clear hP hsub hU hx hM_pos
    induction P using Finset.induction_on with
    | empty => simp [M]
    | @insert a S ha ih =>
      dsimp only [M]
      rw [Finset.prod_insert ha]
      exact (hcop_P a (Finset.mem_insert_self a S)).mul_right
        (ih fun p hp ↦ hcop_P p (Finset.mem_insert_of_mem hp))
  have hinf := infinite_primes_in_arithProg_of_coprime hM_pos.ne' hcop_M
  let S : Set ℕ+ := {n : ℕ+ | (n : ℕ).Prime ∧ (n : ℕ) ∈ arithProg (x : ℕ) M}
  have himg_eq : PNat.val '' S = {q : ℕ | q.Prime} ∩ arithProg (x : ℕ) M := by
    ext q
    simp only [S, Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · rintro ⟨n, ⟨hq_prime, hq_prog⟩, rfl⟩
      exact ⟨hq_prime, hq_prog⟩
    · rintro ⟨hq_prime, hq_prog⟩
      exact ⟨⟨q, hq_prime.pos⟩, ⟨hq_prime, hq_prog⟩, rfl⟩
  have hS_inf : S.Infinite := by
    rw [← himg_eq] at hinf
    exact hinf.of_image (f := PNat.val)
  exact hS_inf.mono fun n hn ↦ by
    dsimp only [S] at hn
    exact ⟨hsub hn.2, hn.1⟩

end Papers.arxiv_2311_11946
