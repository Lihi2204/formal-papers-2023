module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Gaitanas, "Some new primality
   criteria based on Lucas sequences", arXiv:2306.13638 (v1), https://arxiv.org/abs/2306.13638.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.Divisors
public import Papers.arxiv_2306_13638.CarmichaelAndLegendre
public import Papers.arxiv_2306_13638.Congruences

/-!
# Primality Criteria via Mersenne and Fibonacci Quotient Sums

Formalizes Subsection 4.1 (Theorems 4.3 and 4.6, and the concluding Remark) of Konstantinos
Gaitanas, *Some new primality criteria based on Lucas sequences* (`arXiv:2306.13638v1`) under
standard Lean axioms:

- **Totient fiber counting**: for `2 ≤ n` and `d ∈ n.properDivisors`, the number of integers
  `k ∈ Finset.Ico 1 n` with `Nat.gcd n k = d` equals `Nat.totient (n / d)`
  (`card_Ico_gcd_eq_totient`).
- **Theorem 4.3** (`\label{theorem.,eq23,eq24}`, `mersenne_quotient_sum_dvd_iff_prime`): for
  `2 ≤ n`, `∑ k ∈ Finset.Ico 1 n, (2 ^ (k * n) - 1) / (2 ^ k - 1) ≡ 0 [MOD 2 ^ n - 1]` holds if
  and only if `n` is prime, including the `n = 12` residue `3354`
  (`mersenne_quotient_sum_twelve_modEq`).
- **Theorem 4.6** (`\label{eq25}`, `fib_quotient_sum_dvd_iff_prime`): for `2 ≤ n` with
  `n % 4 = 1` and `n ∉ ({9, 25} : Set ℕ)`,
  `∑ k ∈ Finset.Ico 1 n, ((Nat.fib (k * n) / Nat.fib k : ℕ) : ℤ) ≡ 0 [ZMOD (Nat.fib n : ℤ)]`
  holds if and only if `n` is prime.
- **Remark (`main.tex:292-295`)**: when `n % 4 = 3`, the Fibonacci quotient sum vanishes modulo
  `F_n` unconditionally (`fib_quotient_sum_modEq_zero_of_mod_four_eq_three`), verified explicitly on
  the composite witness `n = 15` (`fib_quotient_sum_fifteen_modEq_zero`).
-/

public section

namespace Papers.arxiv_2306_13638

/-! ### Totient Fiber Counting and Proper-Divisor Sums -/

private lemma nat_modEq_sum {ι : Type*} (s : Finset ι) (f g : ι → ℕ) (m : ℕ)
    (h : ∀ x ∈ s, f x ≡ g x [MOD m]) :
    ∑ x ∈ s, f x ≡ ∑ x ∈ s, g x [MOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun x hx ↦ h x (Finset.mem_insert_of_mem hx))

private lemma int_modEq_sum {ι : Type*} (s : Finset ι) (f g : ι → ℤ) (m : ℤ)
    (h : ∀ x ∈ s, f x ≡ g x [ZMOD m]) :
    ∑ x ∈ s, f x ≡ ∑ x ∈ s, g x [ZMOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun x hx ↦ h x (Finset.mem_insert_of_mem hx))

/-- For `2 ≤ q`, `Nat.totient q` equals the number of `m ∈ Finset.Ico 1 q` coprime to `q`. -/
private lemma totient_eq_card_Ico_coprime {q : ℕ} (hq : 2 ≤ q) :
    Nat.totient q = ((Finset.Ico 1 q).filter (fun m ↦ Nat.Coprime q m)).card := by
  rw [Nat.totient_eq_card_coprime]
  congr 1
  ext m
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  constructor
  · rintro ⟨hm, hcop⟩
    refine ⟨⟨?_, hm⟩, hcop⟩
    by_contra! h0
    have hm0 : m = 0 := by omega
    subst hm0
    simp at hcop
    omega
  · rintro ⟨⟨_, hm⟩, hcop⟩
    exact ⟨hm, hcop⟩

/-- **Totient fiber count** (Section 2 of `arXiv:2306.13638v1`): for `2 ≤ n` and
`d ∈ n.properDivisors`, the number of `k ∈ Finset.Ico 1 n` with `Nat.gcd n k = d` is
`Nat.totient (n / d)`. -/
theorem card_Ico_gcd_eq_totient {n d : ℕ} (hn : 2 ≤ n) (hd : d ∈ n.properDivisors) :
    ((Finset.Ico 1 n).filter (fun k ↦ Nat.gcd n k = d)).card = Nat.totient (n / d) := by
  rw [Nat.mem_properDivisors] at hd
  obtain ⟨hdn, hd_lt⟩ := hd
  have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdn (by omega)
  have hq_ge2 : 2 ≤ n / d := by
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdn
    by_contra! hlt
    interval_cases hq : n / d <;> omega
  rw [totient_eq_card_Ico_coprime hq_ge2]
  refine Finset.card_bij (fun k _ ↦ k / d) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Ico] at hk ⊢
    obtain ⟨⟨hk1, hkn⟩, hgcd⟩ := hk
    have hdk : d ∣ k := hgcd ▸ Nat.gcd_dvd_right n k
    have hmul_k : d * (k / d) = k := Nat.mul_div_cancel' hdk
    have hmul_n : d * (n / d) = n := Nat.mul_div_cancel' hdn
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rcases Nat.eq_zero_or_pos (k / d) with hk0 | hk_pos
      · rw [hk0, mul_zero] at hmul_k
        omega
      · exact hk_pos
    · by_cases hlt : k / d < n / d
      · exact hlt
      · have hnk : n ≤ k := by
          calc n = d * (n / d) := hmul_n.symm
            _ ≤ d * (k / d) := Nat.mul_le_mul_left d (Nat.not_lt.mp hlt)
            _ = k := hmul_k
        omega
    · have hg : d * Nat.gcd (n / d) (k / d) = d * 1 := by
        calc d * Nat.gcd (n / d) (k / d) = Nat.gcd (d * (n / d)) (d * (k / d)) :=
              (Nat.gcd_mul_left d _ _).symm
          _ = Nat.gcd n k := by rw [hmul_n, hmul_k]
          _ = d * 1 := by rw [hgcd, mul_one]
      exact Nat.eq_of_mul_eq_mul_left hd_pos hg
  · intro k₁ hk₁ k₂ hk₂ heq
    simp only [Finset.mem_filter] at hk₁ hk₂
    have hd1 : d ∣ k₁ := hk₁.2 ▸ Nat.gcd_dvd_right n k₁
    have hd2 : d ∣ k₂ := hk₂.2 ▸ Nat.gcd_dvd_right n k₂
    rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, heq]
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Ico] at hm ⊢
    obtain ⟨⟨hm1, hmq⟩, hcop⟩ := hm
    have hmul_n : d * (n / d) = n := Nat.mul_div_cancel' hdn
    refine ⟨d * m, ⟨⟨?_, ?_⟩, ?_⟩, Nat.mul_div_cancel_left m hd_pos⟩
    · exact Nat.mul_pos hd_pos hm1
    · calc d * m < d * (n / d) := Nat.mul_lt_mul_of_pos_left hmq hd_pos
        _ = n := hmul_n
    · calc Nat.gcd n (d * m) = Nat.gcd (d * (n / d)) (d * m) := by rw [hmul_n]
        _ = d * Nat.gcd (n / d) m := Nat.gcd_mul_left d (n / d) m
        _ = d * 1 := by rw [hcop.gcd_eq_one]
        _ = d := mul_one d

/-- Grouping a sum over `k ∈ Finset.Ico 1 n` that depends only on `Nat.gcd n k` into a sum over
`d ∈ n.properDivisors` weighted by `Nat.totient (n / d)`. -/
private lemma sum_Ico_comp_gcd {M : Type*} [AddCommMonoid M] (n : ℕ) (hn : 2 ≤ n)
    (f : ℕ → M) :
    ∑ k ∈ Finset.Ico 1 n, f (Nat.gcd n k) =
      ∑ d ∈ n.properDivisors, Nat.totient (n / d) • f d := by
  have hmaps : ∀ k ∈ Finset.Ico 1 n, Nat.gcd n k ∈ n.properDivisors := by
    intro k hk
    simp only [Finset.mem_Ico] at hk
    rw [Nat.mem_properDivisors]
    refine ⟨Nat.gcd_dvd_left n k, ?_⟩
    have hle : Nat.gcd n k ≤ k := Nat.gcd_le_right n (by omega)
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [Finset.sum_congr rfl (fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]),
    Finset.sum_const, card_Ico_gcd_eq_totient hn hd]

/-- When `n` is prime, `n.properDivisors = {1}`. -/
private lemma properDivisors_eq_singleton_one_of_prime {n : ℕ} (hp : n.Prime) :
    n.properDivisors = {1} := by
  ext d
  rw [Nat.mem_properDivisors, Finset.mem_singleton]
  constructor
  · rintro ⟨hdn, hd_lt⟩
    rcases (Nat.dvd_prime hp).mp hdn with rfl | rfl
    · rfl
    · omega
  · rintro rfl
    exact ⟨one_dvd n, hp.one_lt⟩

/-! ### Largest Proper Divisor and Divisor-LCM Divisibility -/

/-- For composite `n ≥ 2`, the largest proper divisor `D = n / n.minFac` belongs to
`n.properDivisors`, satisfies `n / D = n.minFac` (so `n / D` is prime, `n / D ≤ D`, and
`Nat.totient (n / D) = n / D - 1`), and strictly bounds every other proper divisor
`d ∈ n.properDivisors` (`1 ≤ d < D`). -/
private lemma exists_largest_properDivisor_of_not_prime {n : ℕ} (hn : 2 ≤ n)
    (hnp : ¬ n.Prime) :
    ∃ D : ℕ, D ∈ n.properDivisors ∧ 2 ≤ D ∧
      n / D = n.minFac ∧ (n / D).Prime ∧ n / D ≤ D ∧ Nat.totient (n / D) = n / D - 1 ∧
      ∀ d ∈ n.properDivisors, d ≠ D → 1 ≤ d ∧ d < D := by
  set q := n.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega : n ≠ 1)
  have hqn : q ∣ n := Nat.minFac_dvd n
  set D := n / q with hD_def
  clear_value D
  have hDq : D * q = n := hD_def ▸ Nat.div_mul_cancel hqn
  have hDn : D ∣ n := ⟨q, hDq.symm⟩
  have hD_ge2 : 2 ≤ D := by
    by_contra! hlt
    interval_cases D
    · simp at hDq
      omega
    · rw [one_mul] at hDq
      exact hnp (hDq ▸ hq)
  have hD_lt : D < n := hD_def ▸ Nat.div_lt_self (by omega) hq.one_lt
  have hD_mem : D ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨hDn, hD_lt⟩
  have hquot : n / D = q :=
    Nat.div_eq_of_eq_mul_left (by omega : 0 < D) (hDq.symm.trans (mul_comm D q))
  have hq_le_D : q ≤ D := Nat.minFac_le_of_dvd hD_ge2 hDn
  refine ⟨D, hD_mem, hD_ge2, hquot, hquot ▸ hq, hquot ▸ hq_le_D, ?_, fun d hd hdD ↦ ?_⟩
  · rw [hquot, Nat.totient_prime hq]
  · rw [Nat.mem_properDivisors] at hd
    obtain ⟨hdn, hd_lt⟩ := hd
    have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdn (by omega)
    have hnd_ge2 : 2 ≤ n / d := by
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdn
      by_contra! hlt
      interval_cases hnd : n / d <;> omega
    have hnd_dvd : n / d ∣ n := Nat.div_dvd_of_dvd hdn
    have hq_le_nd : q ≤ n / d := Nat.minFac_le_of_dvd hnd_ge2 hnd_dvd
    have hd_le_D : d ≤ D := by
      have h1 : d * q ≤ d * (n / d) := Nat.mul_le_mul_left d hq_le_nd
      rw [Nat.mul_div_cancel' hdn, ← hDq] at h1
      exact Nat.le_of_mul_le_mul_right h1 hq.pos
    exact ⟨hd_pos, lt_of_le_of_ne hd_le_D hdD⟩

/-- If `p` is prime and divides none of `g d` for `d ∈ T`, then `p` does not divide `T.lcm g`. -/
private lemma not_prime_dvd_finset_lcm {p : ℕ} (hp : p.Prime) (T : Finset ℕ) (g : ℕ → ℕ)
    (h : ∀ d ∈ T, ¬ p ∣ g d) : ¬ p ∣ T.lcm g := by
  classical
  induction T using Finset.induction with
  | empty =>
    rw [Finset.lcm_empty]
    exact hp.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.lcm_insert]
    intro hdvd
    have hmul : Nat.lcm (g a) (s.lcm g) ∣ g a * s.lcm g := Nat.lcm_dvd_mul (g a) (s.lcm g)
    rcases hp.dvd_mul.mp (dvd_trans hdvd hmul) with hpa | hps
    · exact h a (Finset.mem_insert_self a s) hpa
    · exact ih (fun d hd ↦ h d (Finset.mem_insert_of_mem hd)) hps

/-- For positive `a, b : ℕ` and prime `p`, if `¬ p ∣ b`, then `¬ p ∣ Nat.lcm a b / a`. -/
private lemma not_prime_dvd_lcm_div_left {p a b : ℕ} (ha : 0 < a) (hpb : ¬ p ∣ b) :
    ¬ p ∣ Nat.lcm a b / a := by
  intro hdvd
  have hmul : a * ((Nat.lcm a b / a) * Nat.gcd a b) = a * b := by
    calc a * ((Nat.lcm a b / a) * Nat.gcd a b)
      _ = (a * (Nat.lcm a b / a)) * Nat.gcd a b := by ring
      _ = Nat.lcm a b * Nat.gcd a b := by rw [Nat.mul_div_cancel' (Nat.dvd_lcm_left a b)]
      _ = a * b := Nat.lcm_mul_gcd a b
  have hdvd_b : Nat.lcm a b / a ∣ b :=
    ⟨Nat.gcd a b, (Nat.eq_of_mul_eq_mul_left ha hmul).symm⟩
  exact hpb (dvd_trans hdvd hdvd_b)

/-- **Divisor-LCM divisibility lemma** (Equations (24) and (25) of `arXiv:2306.13638v1`):
if `g : ℕ → ℕ` is positive on `S`, satisfies `g d ∣ g n` for every `d ∈ S`, and `p` is a prime
dividing `g D` (`D ∈ S`) but no `g d` for `d ∈ S \ {D}`, then any divisibility
`(g n : ℤ) ∣ ∑ d ∈ S, c d * ((g n / g d : ℕ) : ℤ)` forces `(p : ℤ) ∣ c D`. -/
private lemma prime_dvd_coeff_of_lcm_quotient_sum_dvd {n D p : ℕ} (S : Finset ℕ)
    (g : ℕ → ℕ) (c : ℕ → ℤ) (hp : p.Prime) (hD : D ∈ S) (hgn_pos : 0 < g n)
    (hg_pos : ∀ d ∈ S, 0 < g d) (hg_dvd : ∀ d ∈ S, g d ∣ g n)
    (hpD : p ∣ g D) (hp_other : ∀ d ∈ S, d ≠ D → ¬ p ∣ g d)
    (hsum : (g n : ℤ) ∣ ∑ d ∈ S, c d * ((g n / g d : ℕ) : ℤ)) :
    (p : ℤ) ∣ c D := by
  classical
  set L := S.lcm g
  have hL_dvd : L ∣ g n := Finset.lcm_dvd hg_dvd
  have hL_pos : 0 < L := by
    rw [Nat.pos_iff_ne_zero]
    exact Finset.lcm_ne_zero_iff.mpr fun d hd ↦ (hg_pos d hd).ne'
  set M := g n / L
  have hM_mul : M * L = g n := Nat.div_mul_cancel hL_dvd
  have hM_pos : 0 < M := by
    obtain ⟨M', hM'⟩ := hL_dvd
    have hM_eq : M = M' := by
      change g n / L = M'
      rw [hM', Nat.mul_div_cancel_left _ hL_pos]
    have hM'_pos : 0 < M' := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, mul_zero] at hM'
      omega
    omega
  have hterm_eq : ∀ d ∈ S, (g n / g d : ℕ) = M * (L / g d) := by
    intro d hd
    have hgd_L : g d ∣ L := Finset.dvd_lcm hd
    apply Nat.eq_of_mul_eq_mul_left (hg_pos d hd)
    calc g d * (g n / g d) = g n := Nat.mul_div_cancel' (hg_dvd d hd)
      _ = M * L := hM_mul.symm
      _ = M * (g d * (L / g d)) := by rw [Nat.mul_div_cancel' hgd_L]
      _ = g d * (M * (L / g d)) := by ring
  have hsum_L : (L : ℤ) ∣ ∑ d ∈ S, c d * ((L / g d : ℕ) : ℤ) := by
    obtain ⟨w, hw⟩ := hsum
    refine ⟨w, ?_⟩
    have hfactor : ∑ d ∈ S, c d * ((g n / g d : ℕ) : ℤ) =
        (M : ℤ) * ∑ d ∈ S, c d * ((L / g d : ℕ) : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [hterm_eq d hd, Nat.cast_mul]
      ring
    rw [hfactor, ← hM_mul, Nat.cast_mul] at hw
    have hM_ne : (M : ℤ) ≠ 0 := by exact_mod_cast hM_pos.ne'
    exact mul_left_cancel₀ hM_ne (by linarith)
  have hpL : p ∣ L := dvd_trans hpD (Finset.dvd_lcm hD)
  have hp_L_int : (p : ℤ) ∣ (L : ℤ) := Int.natCast_dvd_natCast.mpr hpL
  have hp_sum : (p : ℤ) ∣ ∑ d ∈ S, c d * ((L / g d : ℕ) : ℤ) :=
    dvd_trans hp_L_int hsum_L
  rw [← Finset.add_sum_erase S _ hD] at hp_sum
  have hp_rest : (p : ℤ) ∣ ∑ d ∈ S.erase D, c d * ((L / g d : ℕ) : ℤ) := by
    refine Finset.dvd_sum fun d hd ↦ ?_
    obtain ⟨hd_ne, hdS⟩ := Finset.mem_erase.mp hd
    have hgd_L : g d ∣ L := Finset.dvd_lcm hdS
    have hp_quot : p ∣ L / g d := by
      have hmul_L : g d * (L / g d) = L := Nat.mul_div_cancel' hgd_L
      rcases hp.dvd_mul.mp (hmul_L ▸ hpL) with h1 | h2
      · exact absurd h1 (hp_other d hdS hd_ne)
      · exact h2
    exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hp_quot) _
  have hp_D_term : (p : ℤ) ∣ c D * ((L / g D : ℕ) : ℤ) :=
    (dvd_add_left hp_rest).mp hp_sum
  have hS_decomp : S = insert D (S.erase D) := (Finset.insert_erase hD).symm
  have hL_eq : L = Nat.lcm (g D) ((S.erase D).lcm g) := by
    change S.lcm g = GCDMonoid.lcm (g D) ((S.erase D).lcm g)
    conv_lhs => rw [hS_decomp]
    rw [Finset.lcm_insert]
  have hnot_other_lcm : ¬ p ∣ (S.erase D).lcm g :=
    not_prime_dvd_finset_lcm hp (S.erase D) g fun d hd ↦
      hp_other d (Finset.mem_of_mem_erase hd) (Finset.ne_of_mem_erase hd)
  have hnot_quot : ¬ p ∣ L / g D := by
    rw [hL_eq]
    exact not_prime_dvd_lcm_div_left (hg_pos D hD) hnot_other_lcm
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_mul.mp hp_D_term with hpc | hpq
  · exact hpc
  · exact absurd (Int.natCast_dvd_natCast.mp hpq) hnot_quot

/-! ### Theorem 4.3: Mersenne Quotient Sum Primality Criterion -/

private lemma pos_two_pow_sub_one {m : ℕ} (hm : 1 ≤ m) : 0 < 2 ^ m - 1 := by
  have h2 : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
  exact Nat.sub_pos_of_lt h2

private lemma two_pow_sub_one_dvd_of_dvd {d n : ℕ} (hdn : d ∣ n) : 2 ^ d - 1 ∣ 2 ^ n - 1 := by
  have hdvd := lucasU_dvd_of_dvd (3 : ℤ) 2 hdn
  rw [lucasU_three_two_eq_two_pow_sub_one, lucasU_three_two_eq_two_pow_sub_one] at hdvd
  have hdvd' : ((2 ^ d - 1 : ℕ) : ℤ) ∣ ((2 ^ n - 1 : ℕ) : ℤ) := by
    simpa [Int.ofNat_sub (Nat.one_le_two_pow (n := d)),
      Int.ofNat_sub (Nat.one_le_two_pow (n := n))] using hdvd
  exact Int.natCast_dvd_natCast.mp hdvd'

/-- **Equation (23)** of `arXiv:2306.13638v1`: for `2 ≤ n`,
`∑ k ∈ Finset.Ico 1 n, (2 ^ (k * n) - 1) / (2 ^ k - 1)` is congruent modulo `2 ^ n - 1` to
`∑ d ∈ n.properDivisors, d * Nat.totient (n / d) * ((2 ^ n - 1) / (2 ^ d - 1))`. -/
theorem mersenne_quotient_sum_modEq_totient {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ Finset.Ico 1 n, (2 ^ (k * n) - 1) / (2 ^ k - 1) ≡
      ∑ d ∈ n.properDivisors, d * Nat.totient (n / d) * ((2 ^ n - 1) / (2 ^ d - 1))
        [MOD 2 ^ n - 1] := by
  have h1 : ∑ k ∈ Finset.Ico 1 n, (2 ^ (k * n) - 1) / (2 ^ k - 1) ≡
      ∑ k ∈ Finset.Ico 1 n, Nat.gcd n k * ((2 ^ n - 1) / (2 ^ Nat.gcd n k - 1))
        [MOD 2 ^ n - 1] := by
    refine nat_modEq_sum (Finset.Ico 1 n) _ _ _ fun k hk ↦ ?_
    simp only [Finset.mem_Ico] at hk
    exact mersenne_mul_div_modEq hk.1 (by omega)
  have h2 : ∑ k ∈ Finset.Ico 1 n, Nat.gcd n k * ((2 ^ n - 1) / (2 ^ Nat.gcd n k - 1)) =
      ∑ d ∈ n.properDivisors, d * Nat.totient (n / d) * ((2 ^ n - 1) / (2 ^ d - 1)) := by
    rw [sum_Ico_comp_gcd n hn fun d ↦ d * ((2 ^ n - 1) / (2 ^ d - 1))]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [smul_eq_mul]
    ring
  rwa [h2] at h1

/-- Explicit `n = 12` residue in the proof of Theorem 4.3 (`main.tex:257`):
`∑ k ∈ Finset.Ico 1 12, (2 ^ (k * 12) - 1) / (2 ^ k - 1) ≡ 3354 [MOD 2 ^ 12 - 1]`. -/
theorem mersenne_quotient_sum_twelve_modEq :
    ∑ k ∈ Finset.Ico 1 12, (2 ^ (k * 12) - 1) / (2 ^ k - 1) ≡ 3354 [MOD 2 ^ 12 - 1] := by
  have h := mersenne_quotient_sum_modEq_totient (n := 12) (by decide)
  have hval : (∑ d ∈ (12 : ℕ).properDivisors,
      d * Nat.totient (12 / d) * ((2 ^ 12 - 1) / (2 ^ d - 1))) % (2 ^ 12 - 1) = 3354 := by
    decide
  rw [Nat.ModEq] at h ⊢
  omega

/-- Composite `n = 12` fails the divisibility criterion of Theorem 4.3 (`main.tex:257`). -/
theorem not_mersenne_twelve_dvd_quotient_sum :
    ¬ (2 ^ 12 - 1 ∣ ∑ k ∈ Finset.Ico 1 12, (2 ^ (k * 12) - 1) / (2 ^ k - 1)) := by
  intro hdvd
  have h0 : ∑ k ∈ Finset.Ico 1 12, (2 ^ (k * 12) - 1) / (2 ^ k - 1) ≡ 0 [MOD 2 ^ 12 - 1] :=
    Nat.modEq_zero_iff_dvd.mpr hdvd
  have h3354 := h0.symm.trans mersenne_quotient_sum_twelve_modEq
  rw [Nat.ModEq] at h3354
  norm_num at h3354

/-- **Theorem 4.3** of `arXiv:2306.13638v1`: for `2 ≤ n`,
`2 ^ n - 1` divides `∑ k ∈ Finset.Ico 1 n, (2 ^ (k * n) - 1) / (2 ^ k - 1)` if and only if
`n` is prime. -/
theorem mersenne_quotient_sum_dvd_iff_prime {n : ℕ} (hn : 2 ≤ n) :
    (2 ^ n - 1 ∣ ∑ k ∈ Finset.Ico 1 n, (2 ^ (k * n) - 1) / (2 ^ k - 1)) ↔ n.Prime := by
  rw [← Nat.modEq_zero_iff_dvd]
  have hcong := mersenne_quotient_sum_modEq_totient hn
  constructor
  · intro h0
    by_contra hnp
    have hsum_mod0 : ∑ d ∈ n.properDivisors,
        d * Nat.totient (n / d) * ((2 ^ n - 1) / (2 ^ d - 1)) ≡ 0 [MOD 2 ^ n - 1] :=
      hcong.symm.trans h0
    obtain ⟨D, hD_mem, hD_ge2, hq_minFac, hq_prime, hq_le_D, htot_D, hD_max⟩ :=
      exists_largest_properDivisor_of_not_prime hn hnp
    have htot_pos : 0 < n / D - 1 := Nat.sub_pos_of_lt hq_prime.one_lt
    rcases eq_or_ne D 2 with rfl | hD2
    · have hDn : 2 ∣ n := (Nat.mem_properDivisors.mp hD_mem).1
      have hq_ge2 := hq_prime.two_le
      obtain ⟨k2, hk2⟩ := hDn
      have hq2 : n / 2 = k2 := by
        rw [hk2]
        exact Nat.mul_div_cancel_left k2 (by decide : 0 < 2)
      rw [hq2] at hq_le_D hq_ge2
      have hk2_eq2 : k2 = 2 := by omega
      subst hk2_eq2
      subst hk2
      have h0_dvd : 2 ^ 4 - 1 ∣ ∑ k ∈ Finset.Ico 1 4, (2 ^ (k * 4) - 1) / (2 ^ k - 1) :=
        Nat.modEq_zero_iff_dvd.mp h0
      norm_num [Finset.sum_Ico_succ_top] at h0_dvd
    · rcases eq_or_ne D 6 with rfl | hD6
      · have hDn : 6 ∣ n := (Nat.mem_properDivisors.mp hD_mem).1
        have h2n : 2 ∣ n := dvd_trans (by decide : 2 ∣ 6) hDn
        have hq_le2 : n / 6 ≤ 2 := hq_minFac ▸ Nat.minFac_le_of_dvd (by decide) h2n
        have hq_ge2 := hq_prime.two_le
        obtain ⟨k6, hk6⟩ := hDn
        have hq6 : n / 6 = k6 := by
          rw [hk6]
          exact Nat.mul_div_cancel_left k6 (by decide : 0 < 6)
        rw [hq6] at hq_le2 hq_ge2
        have hk6_eq2 : k6 = 2 := by omega
        subst hk6_eq2
        subst hk6
        have h0_dvd : 2 ^ 12 - 1 ∣ ∑ k ∈ Finset.Ico 1 12, (2 ^ (k * 12) - 1) / (2 ^ k - 1) :=
          Nat.modEq_zero_iff_dvd.mp h0
        exact not_mersenne_twelve_dvd_quotient_sum h0_dvd
      · obtain ⟨p, hp, hpD, hp_lt⟩ := exists_prime_dvd_mersenne_of_ne_six (by omega : 3 ≤ D) hD6
        have hsum_int : ((2 ^ n - 1 : ℕ) : ℤ) ∣
            ∑ d ∈ n.properDivisors,
              ((d * Nat.totient (n / d) : ℕ) : ℤ) * (((2 ^ n - 1) / (2 ^ d - 1) : ℕ) : ℤ) := by
          have hdvd_nat : 2 ^ n - 1 ∣
              ∑ d ∈ n.properDivisors, d * Nat.totient (n / d) * ((2 ^ n - 1) / (2 ^ d - 1)) :=
            Nat.modEq_zero_iff_dvd.mp hsum_mod0
          exact_mod_cast hdvd_nat
        have hp_coeff : (p : ℤ) ∣ ((D * Nat.totient (n / D) : ℕ) : ℤ) :=
          prime_dvd_coeff_of_lcm_quotient_sum_dvd n.properDivisors (fun d ↦ 2 ^ d - 1)
            (fun d ↦ ((d * Nat.totient (n / d) : ℕ) : ℤ)) hp hD_mem
            (pos_two_pow_sub_one (by omega))
            (fun d hd ↦ pos_two_pow_sub_one
              (Nat.pos_of_dvd_of_pos (Nat.mem_properDivisors.mp hd).1 (by omega)))
            (fun d hd ↦ two_pow_sub_one_dvd_of_dvd (Nat.mem_properDivisors.mp hd).1)
            hpD
            (fun d hd hdD ↦ hp_lt d (hD_max d hd hdD).1 (hD_max d hd hdD).2)
            hsum_int
        have hp_nat : p ∣ D * Nat.totient (n / D) := Int.natCast_dvd_natCast.mp hp_coeff
        have hp_gt_D : D < p := by
          by_contra! hp_le
          have hp2_ge : 2 ≤ p := hp.two_le
          have hp_lt_D : p - 1 < D := Nat.lt_of_lt_of_le (Nat.sub_lt hp.pos (by decide)) hp_le
          have hflt : p ∣ 2 ^ (p - 1) - 1 := by
            have h2p : ¬ p ∣ 2 := by
              intro hp2
              have hp_eq2 : p = 2 :=
                ((Nat.dvd_prime Nat.prime_two).mp hp2).resolve_left hp.ne_one
              subst hp_eq2
              have h2D_odd : Odd (2 ^ D - 1) := by
                obtain ⟨kD, rfl⟩ : ∃ kD, D = kD + 1 := ⟨D - 1, by omega⟩
                have hpow1 : 1 ≤ 2 ^ kD := Nat.one_le_two_pow
                refine ⟨2 ^ kD - 1, ?_⟩
                rw [pow_succ']
                omega
              exact (Nat.not_even_iff_odd.mpr h2D_odd) (even_iff_two_dvd.mpr hpD)
            have hcop2 : Nat.Coprime 2 p := (hp.coprime_iff_not_dvd.mpr h2p).symm
            have hmod1 : 2 ^ (p - 1) ≡ 1 [MOD p] := by
              rw [← Nat.totient_prime hp]
              exact Nat.ModEq.pow_totient hcop2
            exact (Nat.modEq_iff_dvd' (Nat.one_le_two_pow)).mp hmod1.symm
          exact hp_lt (p - 1) (by omega) hp_lt_D hflt
        rcases hp.dvd_mul.mp hp_nat with hp_div_D | hp_div_tot
        · have := Nat.le_of_dvd (by omega) hp_div_D
          omega
        · rw [htot_D] at hp_div_tot
          have := Nat.le_of_dvd htot_pos hp_div_tot
          omega
  · intro hp
    have hprop := properDivisors_eq_singleton_one_of_prime hp
    refine hcong.trans ?_
    rw [hprop, Finset.sum_singleton, Nat.div_one, Nat.totient_prime hp]
    norm_num [Nat.modEq_zero_iff_dvd]

/-- Congruence formulation of **Theorem 4.3**: for `2 ≤ n`,
`∑ k ∈ Finset.Ico 1 n, (2 ^ (k * n) - 1) / (2 ^ k - 1) ≡ 0 [MOD 2 ^ n - 1]` if and only if
`n` is prime. -/
theorem mersenne_quotient_sum_modEq_zero_iff_prime {n : ℕ} (hn : 2 ≤ n) :
    (∑ k ∈ Finset.Ico 1 n, (2 ^ (k * n) - 1) / (2 ^ k - 1) ≡ 0 [MOD 2 ^ n - 1]) ↔ n.Prime := by
  rw [Nat.modEq_zero_iff_dvd]
  exact mersenne_quotient_sum_dvd_iff_prime hn

/-! ### Theorem 4.6 and the `n ≡ 3 [MOD 4]` Remark -/

private lemma fib_dvd_of_dvd {d n : ℕ} (hdn : d ∣ n) : Nat.fib d ∣ Nat.fib n :=
  Nat.fib_dvd d n hdn

/-- Odd-index sign decomposition (`main.tex:280`): for odd `n` and `d ∣ n` with `1 ≤ k`,
`(-1 : ℤ) ^ ((k * n - k - n + d) / 2) =`
`(-1 : ℤ) ^ ((d - 1) / 2) * ((-1 : ℤ) ^ ((n - 1) / 2)) ^ (k - 1)`. -/
private lemma neg_one_pow_fib_exp_eq_of_odd {n d k : ℕ} (hn_odd : Odd n) (hdn : d ∣ n)
    (hk : 1 ≤ k) :
    (-1 : ℤ) ^ ((k * n - k - n + d) / 2) =
      (-1 : ℤ) ^ ((d - 1) / 2) * ((-1 : ℤ) ^ ((n - 1) / 2)) ^ (k - 1) := by
  have hd_odd : Odd d := hn_odd.of_dvd_nat hdn
  obtain ⟨u, rfl⟩ := hd_odd
  obtain ⟨v, rfl⟩ := hn_odd
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have h1 : (2 * u + 1 - 1) / 2 = u := by
    rw [show 2 * u + 1 - 1 = 2 * u by omega, Nat.mul_div_cancel_left _ (by decide)]
  have h2 : (2 * v + 1 - 1) / 2 = v := by
    rw [show 2 * v + 1 - 1 = 2 * v by omega, Nat.mul_div_cancel_left _ (by decide)]
  have h3 : (r.succ * (2 * v + 1) - r.succ - (2 * v + 1) + (2 * u + 1)) / 2 = u + v * r := by
    rw [Nat.succ_eq_add_one]
    rcases eq_or_ne r 0 with rfl | hr0
    · omega
    · rcases eq_or_ne v 0 with rfl | hv0
      · omega
      · have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
        have hv1 : 1 ≤ v := Nat.one_le_iff_ne_zero.mpr hv0
        have hvr1 : 1 ≤ v * r := Nat.mul_pos hv1 hr1
        have hge : (r + 1) + (2 * v + 1) ≤ (r + 1) * (2 * v + 1) :=
          calc (r + 1) + (2 * v + 1)
              ≤ 2 * (v * r) + r + (2 * v + 1) := by omega
            _ = (r + 1) * (2 * v + 1) := by ring
        have hnum : (r + 1) * (2 * v + 1) - (r + 1) - (2 * v + 1) + (2 * u + 1) =
            2 * (u + v * r) := by
          zify [show (r + 1) ≤ (r + 1) * (2 * v + 1) by omega,
                show (2 * v + 1) ≤ (r + 1) * (2 * v + 1) - (r + 1) by omega]
          ring
        rw [hnum, Nat.mul_div_cancel_left _ (by decide)]
  rw [h1, h2, h3, Nat.succ_sub_one, ← pow_mul, ← pow_add]

/-- Reduction of the Fibonacci quotient sum modulo `F_n` for any odd `n ≥ 3`
(`main.tex:279-281`). -/
private lemma fib_quotient_sum_modEq_of_odd {n : ℕ} (hn : 3 ≤ n) (hn_odd : Odd n) :
    ∑ k ∈ Finset.Ico 1 n, ((Nat.fib (k * n) / Nat.fib k : ℕ) : ℤ) ≡
      ∑ d ∈ n.properDivisors,
        (d : ℤ) * (-1 : ℤ) ^ ((d - 1) / 2) * ((Nat.fib n / Nat.fib d : ℕ) : ℤ) *
          ∑ m ∈ (Finset.Ico 1 (n / d)).filter (fun m ↦ Nat.Coprime (n / d) m),
            ((-1 : ℤ) ^ ((n - 1) / 2)) ^ (d * m - 1) [ZMOD (Nat.fib n : ℤ)] := by
  have hstep1 : ∑ k ∈ Finset.Ico 1 n, ((Nat.fib (k * n) / Nat.fib k : ℕ) : ℤ) ≡
      ∑ k ∈ Finset.Ico 1 n,
        (Nat.gcd n k : ℤ) * ((Nat.fib n / Nat.fib (Nat.gcd n k) : ℕ) : ℤ) *
          (-1 : ℤ) ^ ((k * n - k - n + Nat.gcd n k) / 2) [ZMOD (Nat.fib n : ℤ)] := by
    refine int_modEq_sum (Finset.Ico 1 n) _ _ _ fun k hk ↦ ?_
    simp only [Finset.mem_Ico] at hk
    have h := fib_mul_div_modEq_fib hk.1 (by omega : 1 ≤ n)
    dsimp only at h
    have hnot_even : ¬ (Even n ∧ Even k ∧ Odd (n / Nat.gcd n k) ∧ Odd (k / Nat.gcd n k)) :=
      fun he ↦ (Nat.not_even_iff_odd.mpr hn_odd) he.1
    rw [ite_eq_right_iff.mpr fun he ↦ absurd he hnot_even] at h
    exact h
  have hmaps : ∀ k ∈ Finset.Ico 1 n, Nat.gcd n k ∈ n.properDivisors := by
    intro k hk
    simp only [Finset.mem_Ico] at hk
    rw [Nat.mem_properDivisors]
    refine ⟨Nat.gcd_dvd_left n k, ?_⟩
    have hle : Nat.gcd n k ≤ k := Nat.gcd_le_right n (by omega)
    omega
  refine hstep1.trans ?_
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hsum_eq : ∑ d ∈ n.properDivisors,
      ∑ k ∈ (Finset.Ico 1 n).filter (fun k ↦ Nat.gcd n k = d),
        (Nat.gcd n k : ℤ) * ((Nat.fib n / Nat.fib (Nat.gcd n k) : ℕ) : ℤ) *
          (-1 : ℤ) ^ ((k * n - k - n + Nat.gcd n k) / 2) =
      ∑ d ∈ n.properDivisors,
        (d : ℤ) * (-1 : ℤ) ^ ((d - 1) / 2) * ((Nat.fib n / Nat.fib d : ℕ) : ℤ) *
          ∑ m ∈ (Finset.Ico 1 (n / d)).filter (fun m ↦ Nat.Coprime (n / d) m),
            ((-1 : ℤ) ^ ((n - 1) / 2)) ^ (d * m - 1) := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hdn : d ∣ n := (Nat.mem_properDivisors.mp hd).1
    have hd_lt : d < n := (Nat.mem_properDivisors.mp hd).2
    have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdn (by omega)
    have hq_ge2 : 2 ≤ n / d := by
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdn
      by_contra! hlt
      interval_cases hq : n / d <;> omega
    have hfib_eq : ∑ k ∈ (Finset.Ico 1 n).filter (fun k ↦ Nat.gcd n k = d),
        (Nat.gcd n k : ℤ) * ((Nat.fib n / Nat.fib (Nat.gcd n k) : ℕ) : ℤ) *
          (-1 : ℤ) ^ ((k * n - k - n + Nat.gcd n k) / 2) =
        ∑ k ∈ (Finset.Ico 1 n).filter (fun k ↦ Nat.gcd n k = d),
          (d : ℤ) * (-1 : ℤ) ^ ((d - 1) / 2) * ((Nat.fib n / Nat.fib d : ℕ) : ℤ) *
            ((-1 : ℤ) ^ ((n - 1) / 2)) ^ (k - 1) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_Ico] at hk
      rw [hk.2, neg_one_pow_fib_exp_eq_of_odd hn_odd hdn hk.1.1]
      ring
    rw [hfib_eq, ← Finset.mul_sum]
    congr 1
    symm
    refine Finset.sum_bij (fun m _ ↦ d * m) ?_ ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Ico] at hm ⊢
      obtain ⟨⟨hm1, hmq⟩, hcop⟩ := hm
      have hmul_n : d * (n / d) = n := Nat.mul_div_cancel' hdn
      refine ⟨⟨Nat.mul_pos hd_pos hm1, ?_⟩, ?_⟩
      · calc d * m < d * (n / d) := Nat.mul_lt_mul_of_pos_left hmq hd_pos
          _ = n := hmul_n
      · calc Nat.gcd n (d * m) = Nat.gcd (d * (n / d)) (d * m) := by rw [hmul_n]
          _ = d * Nat.gcd (n / d) m := Nat.gcd_mul_left d (n / d) m
          _ = d * 1 := by rw [hcop.gcd_eq_one]
          _ = d := mul_one d
    · intro m₁ _ m₂ _ heq
      exact Nat.eq_of_mul_eq_mul_left hd_pos heq
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Ico] at hk ⊢
      obtain ⟨⟨hk1, hkn⟩, hgcd⟩ := hk
      have hdk : d ∣ k := hgcd ▸ Nat.gcd_dvd_right n k
      have hmul_k : d * (k / d) = k := Nat.mul_div_cancel' hdk
      have hmul_n : d * (n / d) = n := Nat.mul_div_cancel' hdn
      refine ⟨k / d, ⟨⟨?_, ?_⟩, ?_⟩, hmul_k⟩
      · rcases Nat.eq_zero_or_pos (k / d) with hk0 | hk_pos
        · rw [hk0, mul_zero] at hmul_k
          omega
        · exact hk_pos
      · by_cases hlt : k / d < n / d
        · exact hlt
        · have hnk : n ≤ k := by
            calc n = d * (n / d) := hmul_n.symm
              _ ≤ d * (k / d) := Nat.mul_le_mul_left d (Nat.not_lt.mp hlt)
              _ = k := hmul_k
          omega
      · have hg : d * Nat.gcd (n / d) (k / d) = d * 1 := by
          calc d * Nat.gcd (n / d) (k / d) = Nat.gcd (d * (n / d)) (d * (k / d)) :=
                (Nat.gcd_mul_left d _ _).symm
            _ = Nat.gcd n k := by rw [hmul_n, hmul_k]
            _ = d * 1 := by rw [hgcd, mul_one]
        exact Nat.eq_of_mul_eq_mul_left hd_pos hg
    · intro _ _
      rfl
  rw [hsum_eq]

/-- **Equation (25) congruence** for `n ≡ 1 [MOD 4]` (`main.tex:283`):
`∑ k ∈ Finset.Ico 1 n, ((Nat.fib (k * n) / Nat.fib k : ℕ) : ℤ)` is congruent modulo `F_n` to
`∑ d ∈ n.properDivisors, (d : ℤ) * (-1 : ℤ) ^ ((d - 1) / 2) * (Nat.totient (n / d) : ℤ) *`
`((Nat.fib n / Nat.fib d : ℕ) : ℤ)`. -/
theorem fib_quotient_sum_modEq_totient_of_mod_four_eq_one {n : ℕ} (hn : 2 ≤ n)
    (hn4 : n % 4 = 1) :
    ∑ k ∈ Finset.Ico 1 n, ((Nat.fib (k * n) / Nat.fib k : ℕ) : ℤ) ≡
      ∑ d ∈ n.properDivisors,
        (d : ℤ) * (-1 : ℤ) ^ ((d - 1) / 2) * (Nat.totient (n / d) : ℤ) *
          ((Nat.fib n / Nat.fib d : ℕ) : ℤ) [ZMOD (Nat.fib n : ℤ)] := by
  have hn3 : 3 ≤ n := by omega
  have hn_odd : Odd n := ⟨n / 2, by omega⟩
  have heven_half : Even ((n - 1) / 2) := ⟨n / 4, by omega⟩
  have hbase : (-1 : ℤ) ^ ((n - 1) / 2) = 1 := heven_half.neg_one_pow
  refine (fib_quotient_sum_modEq_of_odd hn3 hn_odd).trans ?_
  have hsum_eq : ∑ d ∈ n.properDivisors,
      (d : ℤ) * (-1 : ℤ) ^ ((d - 1) / 2) * ((Nat.fib n / Nat.fib d : ℕ) : ℤ) *
        ∑ m ∈ (Finset.Ico 1 (n / d)).filter (fun m ↦ Nat.Coprime (n / d) m),
          ((-1 : ℤ) ^ ((n - 1) / 2)) ^ (d * m - 1) =
      ∑ d ∈ n.properDivisors,
        (d : ℤ) * (-1 : ℤ) ^ ((d - 1) / 2) * (Nat.totient (n / d) : ℤ) *
          ((Nat.fib n / Nat.fib d : ℕ) : ℤ) := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hdn : d ∣ n := (Nat.mem_properDivisors.mp hd).1
    have hd_lt : d < n := (Nat.mem_properDivisors.mp hd).2
    have hq_ge2 : 2 ≤ n / d := by
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdn
      by_contra! hlt
      interval_cases hq : n / d <;> omega
    simp only [hbase, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← totient_eq_card_Ico_coprime hq_ge2]
    ring
  rw [hsum_eq]

/-- **Theorem 4.6** of `arXiv:2306.13638v1`: for `2 ≤ n` with `n % 4 = 1` and
`n ∉ ({9, 25} : Set ℕ)`, `(Nat.fib n : ℤ)` divides
`∑ k ∈ Finset.Ico 1 n, ((Nat.fib (k * n) / Nat.fib k : ℕ) : ℤ)` if and only if `n` is prime. -/
theorem fib_quotient_sum_dvd_iff_prime {n : ℕ} (hn : 2 ≤ n) (hn4 : n % 4 = 1)
    (hn9 : n ≠ 9) (hn25 : n ≠ 25) :
    ((Nat.fib n : ℤ) ∣ ∑ k ∈ Finset.Ico 1 n, ((Nat.fib (k * n) / Nat.fib k : ℕ) : ℤ)) ↔
      n.Prime := by
  rw [← Int.modEq_zero_iff_dvd]
  have hcong := fib_quotient_sum_modEq_totient_of_mod_four_eq_one hn hn4
  constructor
  · intro h0
    by_contra hnp
    have hn_odd : Odd n := ⟨n / 2, by omega⟩
    have hsum_mod0 : ∑ d ∈ n.properDivisors,
        (d : ℤ) * (-1 : ℤ) ^ ((d - 1) / 2) * (Nat.totient (n / d) : ℤ) *
          ((Nat.fib n / Nat.fib d : ℕ) : ℤ) ≡ 0 [ZMOD (Nat.fib n : ℤ)] :=
      hcong.symm.trans h0
    obtain ⟨D, hD_mem, hD_ge2, _, hq_prime, hq_le_D, htot_D, hD_max⟩ :=
      exists_largest_properDivisor_of_not_prime hn hnp
    have hDn : D ∣ n := (Nat.mem_properDivisors.mp hD_mem).1
    have hD_odd : Odd D := hn_odd.of_dvd_nat hDn
    have hD3 : 3 ≤ D := by
      obtain ⟨m, rfl⟩ := hD_odd
      omega
    have hD6 : D ≠ 6 := by
      obtain ⟨m, rfl⟩ := hD_odd
      omega
    have hD12 : D ≠ 12 := by
      obtain ⟨m, rfl⟩ := hD_odd
      omega
    obtain ⟨p, hp, hpD, hp_lt⟩ := exists_prime_dvd_fib_of_ne_six_twelve hD3 hD6 hD12
    have hprim_lb : D - 1 ≤ p := sub_one_le_prime_of_fib_primitive hD3 hp hpD hp_lt
    have hp_coeff : (p : ℤ) ∣
        (D : ℤ) * (-1 : ℤ) ^ ((D - 1) / 2) * (Nat.totient (n / D) : ℤ) :=
      prime_dvd_coeff_of_lcm_quotient_sum_dvd n.properDivisors Nat.fib
        (fun d ↦ (d : ℤ) * (-1 : ℤ) ^ ((d - 1) / 2) * (Nat.totient (n / d) : ℤ))
        hp hD_mem (Nat.fib_pos.mpr (by omega))
        (fun d hd ↦ Nat.fib_pos.mpr (Nat.pos_of_dvd_of_pos
          (Nat.mem_properDivisors.mp hd).1 (by omega)))
        (fun d hd ↦ fib_dvd_of_dvd (Nat.mem_properDivisors.mp hd).1)
        hpD
        (fun d hd hdD ↦ hp_lt d (hD_max d hd hdD).1 (hD_max d hd hdD).2)
        (Int.modEq_zero_iff_dvd.mp hsum_mod0)
    have hp_int := Nat.prime_iff_prime_int.mp hp
    have hnot_sign : ¬ (p : ℤ) ∣ (-1 : ℤ) ^ ((D - 1) / 2) := by
      intro hdvd
      have hdvd1 : (-1 : ℤ) ^ ((D - 1) / 2) ∣ 1 :=
        ⟨(-1 : ℤ) ^ ((D - 1) / 2), by
          rw [← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul _)]⟩
      exact hp_int.not_dvd_one (dvd_trans hdvd hdvd1)
    rcases hp_int.dvd_mul.mp hp_coeff with hp_D_sign | hp_tot
    · rcases hp_int.dvd_mul.mp hp_D_sign with hp_div_D | hp_sign
      · have hp_dvd_D_nat : p ∣ D := Int.natCast_dvd_natCast.mp hp_div_D
        have hp_le_D : p ≤ D := Nat.le_of_dvd (by omega) hp_dvd_D_nat
        have hp_eq_D : p = D := by
          rcases eq_or_ne p D with rfl | hne
          · rfl
          · have hp_eq_sub : p = D - 1 := by omega
            have hg1 : Nat.gcd (D - 1) D = 1 := by
              have hD_succ : D = (D - 1) + 1 := by omega
              conv_lhs => arg 2; rw [hD_succ]
              rw [Nat.gcd_self_add_right, Nat.gcd_one_right]
            have hp_dvd1 : p ∣ 1 := hg1 ▸ Nat.dvd_gcd (hp_eq_sub ▸ dvd_rfl) hp_dvd_D_nat
            exact absurd hp_dvd1 hp.not_dvd_one
        subst hp_eq_D
        have hp_odd : p ≠ 2 := by
          obtain ⟨m, hm⟩ := hD_odd
          omega
        by_cases hp5 : p = 5
        · clear hcong h0 hsum_mod0 hD_mem hD_ge2 hD_odd hD3 hD6 hD12 hpD hp_lt hprim_lb
            hp_coeff hnot_sign hp_D_sign hp_div_D hp_dvd_D_nat hp_le_D hp_odd
          subst hp5
          have hq_odd : Odd (n / 5) := hn_odd.of_dvd_nat (Nat.div_dvd_of_dvd hDn)
          have hq_ge2 := hq_prime.two_le
          obtain ⟨u, hu⟩ := hq_odd
          have hmul5 : 5 * (n / 5) = n := Nat.mul_div_cancel' hDn
          omega
        · have : Fact p.Prime := ⟨hp⟩
          have hleg := prime_dvd_fib_sub_legendreSym (p := p) hp_odd
          have hne_zero : ((5 : ℤ) : ZMod p) ≠ 0 := by
            intro h0z
            have hp_dvd5 : p ∣ 5 :=
              (ZMod.natCast_eq_zero_iff 5 p).mp (by simpa using h0z)
            rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hp_dvd5 with hp1 | hp5'
            · exact hp.ne_one hp1
            · exact hp5 hp5'
          have hleg_pm1 : legendreSym p 5 = 1 ∨ legendreSym p 5 = -1 :=
            legendreSym.eq_one_or_neg_one p hne_zero
          have hcop_idx : Nat.Coprime p ((p : ℤ) - legendreSym p 5).natAbs := by
            rcases hleg_pm1 with h1 | hm1
            · rw [h1]
              have heq : ((p : ℤ) - 1).natAbs = p - 1 := by omega
              rw [heq]
              have hp_succ : p = (p - 1) + 1 := by omega
              conv_lhs => rw [hp_succ]
              rw [Nat.coprime_self_add_left]
              exact Nat.coprime_one_left _
            · rw [hm1]
              have heq : ((p : ℤ) - -1).natAbs = p + 1 := by omega
              rw [heq, Nat.coprime_self_add_right]
              exact Nat.coprime_one_right _
          have hg_fib := Nat.fib_gcd p ((p : ℤ) - legendreSym p 5).natAbs
          rw [hcop_idx.gcd_eq_one, Nat.fib_one] at hg_fib
          have hp_dvd1 : p ∣ 1 := hg_fib ▸ Nat.dvd_gcd hpD hleg
          exact hp.not_dvd_one hp_dvd1
      · exact hnot_sign hp_sign
    · have hp_div_tot : p ∣ Nat.totient (n / D) := Int.natCast_dvd_natCast.mp hp_tot
      rw [htot_D] at hp_div_tot
      have htot_pos : 0 < n / D - 1 := by
        have := hq_prime.two_le
        omega
      have hp_le_tot : p ≤ n / D - 1 := Nat.le_of_dvd htot_pos hp_div_tot
      have hq_le : n / D ≤ D := hq_le_D
      have hq_eq_D : n / D = D := by omega
      have hp_eq_sub : p = D - 1 := by omega
      have hp_even : Even p := by
        obtain ⟨m, rfl⟩ := hD_odd
        exact ⟨m, by omega⟩
      have hp_eq2 : p = 2 := (Nat.Prime.even_iff hp).mp hp_even
      subst hp_eq2
      have hD_eq3 : D = 3 := by omega
      subst hD_eq3
      have hmul3 : 3 * (n / 3) = n := Nat.mul_div_cancel' hDn
      omega
  · intro hp
    have hprop := properDivisors_eq_singleton_one_of_prime hp
    refine hcong.trans ?_
    rw [hprop, Finset.sum_singleton, Nat.div_one, Nat.totient_prime hp]
    norm_num [Int.modEq_zero_iff_dvd]

/-- Congruence formulation of **Theorem 4.6**: for `2 ≤ n` with `n % 4 = 1` and
`n ∉ ({9, 25} : Set ℕ)`,
`∑ k ∈ Finset.Ico 1 n, ((Nat.fib (k * n) / Nat.fib k : ℕ) : ℤ) ≡ 0 [ZMOD (Nat.fib n : ℤ)]`
if and only if `n` is prime. -/
theorem fib_quotient_sum_modEq_zero_iff_prime {n : ℕ} (hn : 2 ≤ n) (hn4 : n % 4 = 1)
    (hn9 : n ≠ 9) (hn25 : n ≠ 25) :
    (∑ k ∈ Finset.Ico 1 n, ((Nat.fib (k * n) / Nat.fib k : ℕ) : ℤ) ≡ 0 [ZMOD (Nat.fib n : ℤ)]) ↔
      n.Prime := by
  rw [Int.modEq_zero_iff_dvd]
  exact fib_quotient_sum_dvd_iff_prime hn hn4 hn9 hn25

/-- **Involution pairing lemma** (`main.tex:294`): for any odd `m ≥ 3`,
`∑ x ∈ (Finset.Ico 1 m).filter (fun x ↦ Nat.Coprime m x), (-1 : ℤ) ^ x = 0` via the
fixed-point-free parity-reversing involution `x ↦ m - x`. -/
theorem sum_Ico_coprime_neg_one_pow_eq_zero {m : ℕ} (hm : 3 ≤ m) (hm_odd : Odd m) :
    ∑ x ∈ (Finset.Ico 1 m).filter (fun x ↦ Nat.Coprime m x), (-1 : ℤ) ^ x = 0 := by
  set S := (Finset.Ico 1 m).filter (fun x ↦ Nat.Coprime m x)
  have hmaps : ∀ x ∈ S, m - x ∈ S := by
    intro x hx
    simp only [S, Finset.mem_filter, Finset.mem_Ico] at hx ⊢
    obtain ⟨⟨hx1, hxm⟩, hcop⟩ := hx
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [Nat.coprime_comm] at hcop ⊢
    exact (Nat.coprime_self_sub_left (by omega : x ≤ m)).mpr hcop
  have hbij : ∑ x ∈ S, (-1 : ℤ) ^ (m - x) = ∑ x ∈ S, (-1 : ℤ) ^ x := by
    refine Finset.sum_bij (fun x _ ↦ m - x) hmaps ?_ ?_ ?_
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [S, Finset.mem_filter, Finset.mem_Ico] at hx₁ hx₂
      omega
    · intro y hy
      refine ⟨m - y, hmaps y hy, ?_⟩
      simp only [S, Finset.mem_filter, Finset.mem_Ico] at hy
      omega
    · intro _ _
      rfl
  have hanti : ∀ x ∈ S, (-1 : ℤ) ^ x + (-1 : ℤ) ^ (m - x) = 0 := by
    intro x hx
    simp only [S, Finset.mem_filter, Finset.mem_Ico] at hx
    rcases Nat.even_or_odd x with hx_even | hx_odd
    · have hsub_odd : Odd (m - x) := by
        obtain ⟨u, rfl⟩ := hm_odd
        obtain ⟨v, rfl⟩ := hx_even
        exact ⟨u - v, by omega⟩
      rw [hx_even.neg_one_pow, hsub_odd.neg_one_pow]
      ring
    · have hsub_even : Even (m - x) := by
        obtain ⟨u, rfl⟩ := hm_odd
        obtain ⟨v, rfl⟩ := hx_odd
        exact ⟨u - v, by omega⟩
      rw [hx_odd.neg_one_pow, hsub_even.neg_one_pow]
      ring
  have htwice : (2 : ℤ) * ∑ x ∈ S, (-1 : ℤ) ^ x = 0 := by
    calc (2 : ℤ) * ∑ x ∈ S, (-1 : ℤ) ^ x
      _ = ∑ x ∈ S, (-1 : ℤ) ^ x + ∑ x ∈ S, (-1 : ℤ) ^ (m - x) := by
          rw [hbij]; ring
      _ = ∑ x ∈ S, ((-1 : ℤ) ^ x + (-1 : ℤ) ^ (m - x)) := (Finset.sum_add_distrib).symm
      _ = ∑ _x ∈ S, (0 : ℤ) := Finset.sum_congr rfl hanti
      _ = 0 := Finset.sum_const_zero
  linarith

/-- **Remark (`main.tex:292-295`)**: if `n % 4 = 3`, then
`∑ k ∈ Finset.Ico 1 n, ((Nat.fib (k * n) / Nat.fib k : ℕ) : ℤ) ≡ 0 [ZMOD (Nat.fib n : ℤ)]`
holds unconditionally (for both prime and composite `n`). -/
theorem fib_quotient_sum_modEq_zero_of_mod_four_eq_three {n : ℕ} (hn4 : n % 4 = 3) :
    ∑ k ∈ Finset.Ico 1 n, ((Nat.fib (k * n) / Nat.fib k : ℕ) : ℤ) ≡ 0 [ZMOD (Nat.fib n : ℤ)] := by
  have hn3 : 3 ≤ n := by omega
  have hn_odd : Odd n := ⟨n / 2, by omega⟩
  have hodd_half : Odd ((n - 1) / 2) := ⟨n / 4, by omega⟩
  have hbase : (-1 : ℤ) ^ ((n - 1) / 2) = -1 := hodd_half.neg_one_pow
  refine (fib_quotient_sum_modEq_of_odd hn3 hn_odd).trans ?_
  have hsum_zero : ∑ d ∈ n.properDivisors,
      (d : ℤ) * (-1 : ℤ) ^ ((d - 1) / 2) * ((Nat.fib n / Nat.fib d : ℕ) : ℤ) *
        ∑ m ∈ (Finset.Ico 1 (n / d)).filter (fun m ↦ Nat.Coprime (n / d) m),
          ((-1 : ℤ) ^ ((n - 1) / 2)) ^ (d * m - 1) = 0 := by
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    have hdn : d ∣ n := (Nat.mem_properDivisors.mp hd).1
    have hd_lt : d < n := (Nat.mem_properDivisors.mp hd).2
    have hd_odd : Odd d := hn_odd.of_dvd_nat hdn
    have hq_odd : Odd (n / d) := hn_odd.of_dvd_nat (Nat.div_dvd_of_dvd hdn)
    have hq_ge3 : 3 ≤ n / d := by
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdn
      have hq_ge2 : 2 ≤ n / d := by
        by_contra! hlt
        interval_cases hq : n / d <;> omega
      obtain ⟨u, hu⟩ := hq_odd
      omega
    have hinner : ∑ m ∈ (Finset.Ico 1 (n / d)).filter (fun m ↦ Nat.Coprime (n / d) m),
        ((-1 : ℤ) ^ ((n - 1) / 2)) ^ (d * m - 1) = 0 := by
      have hterm : ∀ m ∈ (Finset.Ico 1 (n / d)).filter (fun m ↦ Nat.Coprime (n / d) m),
          ((-1 : ℤ) ^ ((n - 1) / 2)) ^ (d * m - 1) = -((-1 : ℤ) ^ m) := by
        intro m hm
        simp only [Finset.mem_filter, Finset.mem_Ico] at hm
        obtain ⟨⟨hm1, _⟩, _⟩ := hm
        rw [hbase]
        rcases Nat.even_or_odd m with hm_even | hm_odd
        · have hdm_odd : Odd (d * m - 1) := by
            obtain ⟨u, rfl⟩ := hd_odd
            obtain ⟨v, rfl⟩ := hm_even
            have hpos : 1 ≤ (2 * u + 1) * v := Nat.mul_pos (by omega) (by omega)
            have hprod : (2 * u + 1) * (v + v) = 2 * ((2 * u + 1) * v) := by ring
            exact ⟨(2 * u + 1) * v - 1, by omega⟩
          rw [hdm_odd.neg_one_pow, hm_even.neg_one_pow]
        · have hdm_even : Even (d * m - 1) := by
            obtain ⟨u, rfl⟩ := hd_odd
            obtain ⟨v, rfl⟩ := hm_odd
            have hprod : (2 * u + 1) * (2 * v + 1) = 2 * ((2 * u + 1) * v + u) + 1 := by ring
            exact ⟨(2 * u + 1) * v + u, by omega⟩
          rw [hdm_even.neg_one_pow, hm_odd.neg_one_pow]
          ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib,
        sum_Ico_coprime_neg_one_pow_eq_zero hq_ge3 hq_odd, neg_zero]
    rw [hinner, mul_zero]
  rw [hsum_zero]

/-- Composite witness `n = 15 ≡ 3 [MOD 4]` for the concluding Remark (`main.tex:292-295`):
`15` is composite, yet `(Nat.fib 15 : ℤ)` divides
`∑ k ∈ Finset.Ico 1 15, ((Nat.fib (k * 15) / Nat.fib k : ℕ) : ℤ)`. -/
theorem fib_quotient_sum_fifteen_modEq_zero :
    15 % 4 = 3 ∧ ¬ Nat.Prime 15 ∧
      (∑ k ∈ Finset.Ico 1 15, ((Nat.fib (k * 15) / Nat.fib k : ℕ) : ℤ) ≡
        0 [ZMOD (Nat.fib 15 : ℤ)]) :=
  ⟨by decide, by decide, fib_quotient_sum_modEq_zero_of_mod_four_eq_three (by decide)⟩

end Papers.arxiv_2306_13638
