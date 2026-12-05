module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arya Chandran, K Vishnu Namboothiri, "A
   Menon-type Identity derived using Cohen-Ramanujan sum", arXiv:2307.00346 (v1),
   https://arxiv.org/abs/2307.00346v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.Menon
public import PaperLib.NumberTheory.ArithmeticFunction.CohenRamanujan.Basic
public import PaperLib.NumberTheory.ArithmeticFunction.CohenRamanujan.Sums

/-!
# Generalized GCDs on $\mathbb{Z}$, Cohen's Totient $\varphi_s$, and Cohen–Hölder Formula

This module develops the integer and finite-family generalized greatest common divisors, complete
and $s$-reduced residue systems, Cohen's totient function $\varphi_s$, Euler-type product formulas
(together with the Section 2 product-index bridge and counterexample), and the Cohen–Hölder closed
form for Cohen–Ramanujan sums from Sections 1–2 of Arya Chandran and K Vishnu Namboothiri,
*A Menon-type Identity derived using Cohen-Ramanujan sum* (`arXiv:2307.00346v1`), building directly
on `PaperLib.NumberTheory.CohenRamanujan` and
`PaperLib.NumberTheory.ArithmeticFunction.Menon`:

1. **$s$-th root parts, $s$-th power divisor sets, and generalized GCDs on $\mathbb{Z}$**: defines
   `nthRootPart` ($L_s(n)$), `powDivisorRoots` ($\mathcal{R}_s(n)$), `powDivisors`
   ($\mathcal{D}_s(n)$), `intGenGcd` ($(a, b)_s$ on $\mathbb{Z}$), and `finsetGenGcd` (generalized
   greatest common divisor of a finite family of integers), proving their `IsGreatest`
   characterizations, universal $s$-th power divisibility laws, congruence invariance, and divisor
   fiber factorization $(j, n^s)_s = \delta^s$ with $(j / \delta^s, (n / \delta)^s)_s = 1$.
2. **Complete and $s$-reduced residue systems and Cohen's totient $\varphi_s$**: defines
   `IsCompleteResidueSystem`, `sReducedResidueSystem`, and `cohenTotient` ($\varphi_s$), proving
   residue-system invariance $|N_M| = \varphi_s(n) = \Phi_s(n^s)$, characteristic-zero Euler-type
   product formulas for $\Phi_s(n)$ and $\varphi_s(n)$, the $p^s \mid n^s \iff p \mid n$ prime
   filter bridge and composite $s = 2, n = 6$ counterexample to the printed $p^s \mid n$ subscript,
   the identities $\varphi_s(n) = \Phi_s(n^s) = J_s(n)$ and $\Phi_1 = J_1 = \varphi_1 = \varphi$,
   and uniform cardinality $\Phi_s(n^s) / \Phi_s(d^s)$ of $s$-reduced congruence fibers modulo
   $d^s$ for $d \mid n$.
3. **Exponential bridge and properties `CRS1`–`CRS4` for Cohen–Ramanujan sums**: bridges
   `Complex.cohenRamanujanSum` to the paper's explicit $e^{2\pi i n h / r^s}$ sum, establishes the
   Möbius-divisor formula (`cohenRamanujanSum_eq_sum_divisors`), proves the Cohen–Hölder closed
   forms $c_r^s(n) = \varphi_s(r)\,\mu(d) / \varphi_s(d) = \Phi_s(r^s)\,\mu(d) / \Phi_s(d^s)$ for
   $d^s = r^s / (n, r^s)_s$ (`cohenRamanujanSum_eq_cohenTotient_mul_moebius_div`,
   `cohenRamanujanSum_eq_kleeTotient_mul_moebius_div`), and records $c_r^s(1) = \mu(r)$
   (`cohenRamanujanSum_one_right`).

## Main declarations

- `Papers.arxiv_2307_00346.nthRootPart`, `Papers.arxiv_2307_00346.powDivisorRoots`,
  `Papers.arxiv_2307_00346.powDivisors`, `Papers.arxiv_2307_00346.intGenGcd`,
  `Papers.arxiv_2307_00346.finsetGenGcd`: $s$-th root parts, $s$-th power divisor sets, and
  generalized greatest common divisors over $\mathbb{Z}$ and finite families.
- `Papers.arxiv_2307_00346.isGreatest_natGenGcd`,
  `Papers.arxiv_2307_00346.isGreatest_intGenGcd`,
  `Papers.arxiv_2307_00346.isGreatest_finsetGenGcd`: greatest-$s$-th-power characterizations.
- `Papers.arxiv_2307_00346.IsCompleteResidueSystem`,
  `Papers.arxiv_2307_00346.sReducedResidueSystem`,
  `Papers.arxiv_2307_00346.cohenTotient`,
  `Papers.arxiv_2307_00346.card_sReducedResidueSystem`: complete and $s$-reduced residue systems
  and Cohen's totient function $\varphi_s$.
- `Papers.arxiv_2307_00346.cast_kleeTotient_eq_mul_prod`,
  `Papers.arxiv_2307_00346.cast_cohenTotient_eq_pow_mul_prod`,
  `Papers.arxiv_2307_00346.cast_cohenTotient_eq_pow_mul_prod_pow_dvd_pow`,
  `Papers.arxiv_2307_00346.cohenTotient_two_six_ne_pow_mul_prod_pow_dvd`,
  `Papers.arxiv_2307_00346.cohenTotient_eq_kleeTotient_pow`,
  `Papers.arxiv_2307_00346.cohenTotient_eq_jordanTotient`: product formulas, Section 2
  discrepancy counterexample, and totient identifications.
- `Papers.arxiv_2307_00346.card_filter_genGcd_eq_one_and_modEq`: uniform cardinality of
  $s$-reduced congruence fibers modulo $d^s$.
- `Papers.arxiv_2307_00346.cohenRamanujanSum_eq_sum_exp`,
  `Papers.arxiv_2307_00346.cohenRamanujanSum_eq_sum_divisors`,
  `Papers.arxiv_2307_00346.cohenRamanujanSum_eq_cohenTotient_mul_moebius_div`,
  `Papers.arxiv_2307_00346.cohenRamanujanSum_eq_kleeTotient_mul_moebius_div`,
  `Papers.arxiv_2307_00346.cohenRamanujanSum_one_right`: exponential sum form and properties
  `CRS1`, `CRS2`, and `CRS4` of Cohen–Ramanujan sums.

## Source correspondence

- `main.tex` (`arXiv:2307.00346v1`):
  - Section 1, generalized gcd $(a, b)_s$ and $s = 1$ reduction (lines 57–58):
    `intGenGcd`, `intGenGcd_def`, `isGreatest_natGenGcd`, `isGreatest_intGenGcd`,
    `isGreatest_finsetGenGcd`, `intGenGcd_one_left`, `natGenGcd_one_left_all`.
  - Section 1, eq. (3) (`\label{Coh1}`, lines 83–87):
    `cohenRamanujanSum_eq_sum_exp`.
  - Section 2, $s$-power-free integers (line 95):
    `isPowerFree_iff_forall_one_lt`.
  - Section 2, complete and $s$-reduced residue systems and Cohen's totient $\varphi_s$
    (lines 97–98): `IsCompleteResidueSystem`, `isCompleteResidueSystem_Icc_one`,
    `sReducedResidueSystem`, `cohenTotient`, `card_sReducedResidueSystem`.
  - Section 2, product formulas and totient identities (lines 100–106):
    `cast_kleeTotient_eq_mul_prod`, `cast_cohenTotient_eq_pow_mul_prod`,
    `primeFactors_pow_filter_pow_dvd`, `cast_cohenTotient_eq_pow_mul_prod_pow_dvd_pow`,
    `cohenTotient_two_six_ne_pow_mul_prod_pow_dvd`,
    `not_forall_cohenTotient_eq_pow_mul_prod_pow_dvd`, `cohenTotient_eq_kleeTotient_pow`,
    `cohenTotient_eq_jordanTotient`, `cohenTotient_one_left`.
  - Section 2, Cohen–Ramanujan sum properties `CRS1`–`CRS4` (lines 113–118):
    `cohenRamanujanSum_eq_sum_divisors`, `intCohenRamanujanSum_eq_holder`,
    `intCohenRamanujanSum_mul_kleeTotient_eq`,
    `cohenRamanujanSum_eq_cohenTotient_mul_moebius_div`,
    `cohenRamanujanSum_eq_kleeTotient_mul_moebius_div`, `cohenRamanujanSum_one_right`.

## Formalization Notes

- **Section 2 (lines 104–105)**: the displayed inline product formula for Cohen's totient writes
  $\varphi_s(n) = n^s \prod_{p^s \mid n,\, p\text{ prime}} (1 - 1 / p^s)$ instead of indexing over
  primes $p \mid n$ (equivalently, primes $p$ with $p^s \mid n^s$, as used in Section 3 line 135).
  At $s = 2, n = 6$, $\varphi_2(6) = 24$ whereas the $p^2 \mid 6$ product evaluates to $36$
  (`cohenTotient_two_six_ne_pow_mul_prod_pow_dvd`,
  `not_forall_cohenTotient_eq_pow_mul_prod_pow_dvd`). The sharp repaired statements are
  `cast_cohenTotient_eq_pow_mul_prod` and `cast_cohenTotient_eq_pow_mul_prod_pow_dvd_pow`.
-/

public section

open scoped ArithmeticFunction.Moebius ArithmeticFunction.sigma ArithmeticFunction.zeta
open PaperLib

namespace Papers.arxiv_2307_00346

/-! ### $s$-power-free characterization, $s$-th root part $L_s(n)$, and $s$-th power divisors -/

/-- A natural number $a$ is $s$-power-free (`Nat.IsPowerFree s a`) if and only if $a > 0$ and no
$s$-th power $l^s$ with $l > 1$ divides $a$. -/
theorem isPowerFree_iff_forall_one_lt (s a : ℕ) :
    Nat.IsPowerFree s a ↔ 0 < a ∧ ∀ l : ℕ, 1 < l → ¬ l ^ s ∣ a := by
  rw [Nat.isPowerFree_iff, Nat.pos_iff_ne_zero]
  refine and_congr_right fun _ ↦ ⟨fun h l hl hld ↦ ?_, fun h p hp ↦ h p hp.one_lt⟩
  have hp : l.minFac.Prime := Nat.minFac_prime hl.ne'
  exact h l.minFac hp ((pow_dvd_pow_of_dvd (Nat.minFac_dvd l) s).trans hld)

/-- The $s$-th root part $L_s(n)$ of $n \in \mathbb{N}$, equal to $0$ when $s = 0$ or $n = 0$ and
to $\prod_{p \in \mathcal{P}(n)} p^{\lfloor v_p(n) / s \rfloor}$ when $s, n \ge 1$. -/
def nthRootPart (s n : ℕ) : ℕ :=
  if s = 0 ∨ n = 0 then 0 else ∏ p ∈ n.primeFactors, p ^ (n.factorization p / s)

/-- Definitional unfolding of `nthRootPart`. -/
theorem nthRootPart_def (s n : ℕ) :
    nthRootPart s n =
      if s = 0 ∨ n = 0 then 0 else ∏ p ∈ n.primeFactors, p ^ (n.factorization p / s) := by rfl

@[simp]
theorem nthRootPart_zero_left (n : ℕ) : nthRootPart 0 n = 0 := by simp [nthRootPart_def]

@[simp]
theorem nthRootPart_zero_right (s : ℕ) : nthRootPart s 0 = 0 := by simp [nthRootPart_def]

/-- For $s \ge 1$, the $s$-th root part of $1$ is $1$. -/
theorem nthRootPart_one_right {s : ℕ} (hs : 0 < s) : nthRootPart s 1 = 1 := by
  simp [nthRootPart_def, hs.ne']

/-- For $s \ge 1$ and $n \ge 1$, the $s$-th root part $L_s(n)$ is strictly positive. -/
theorem nthRootPart_pos {s n : ℕ} (hs : 0 < s) (hn : 0 < n) : 0 < nthRootPart s n := by
  rw [nthRootPart_def, ite_eq_right (not_or.mpr ⟨hs.ne', hn.ne'⟩)]
  exact Finset.prod_pos fun p hp ↦ pow_pos (Nat.pos_of_mem_primeFactors hp) _

private theorem factorization_nthRootPart {s n : ℕ} (hs : 0 < s) (hn : 0 < n) (p : ℕ) :
    (nthRootPart s n).factorization p = n.factorization p / s := by
  rw [nthRootPart_def, ite_eq_right (not_or.mpr ⟨hs.ne', hn.ne'⟩)]
  have hne : ∀ q ∈ n.primeFactors, q ^ (n.factorization q / s) ≠ 0 :=
    fun q hq ↦ pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero
  rw [Nat.factorization_prod_apply hne]
  by_cases hp : p ∈ n.primeFactors
  · rw [Finset.sum_eq_single p]
    · exact Nat.factorization_pow_self (Nat.prime_of_mem_primeFactors hp)
    · intro q hq hqp
      rw [(Nat.prime_of_mem_primeFactors hq).factorization_pow]
      simp [hqp]
    · intro habs; exact absurd hp habs
  · rw [Finsupp.notMem_support_iff.mp hp, Nat.zero_div]
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    have hqp : q ≠ p := fun h ↦ hp (h ▸ hq)
    rw [(Nat.prime_of_mem_primeFactors hq).factorization_pow]
    simp [hqp]

/-- Universal divisibility property of `nthRootPart`: for every $s \ge 1$ and all
$l, n \in \mathbb{N}$, $l^s \mid n$ if and only if $l \mid L_s(n)$. -/
theorem pow_dvd_iff_dvd_nthRootPart {s l n : ℕ} (hs : 0 < s) :
    l ^ s ∣ n ↔ l ∣ nthRootPart s n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rcases eq_or_ne l 0 with rfl | hl
    · rw [zero_pow hs.ne', zero_dvd_iff, zero_dvd_iff]
      exact iff_of_false hn (nthRootPart_pos hs (Nat.pos_of_ne_zero hn)).ne'
    · have hls : l ^ s ≠ 0 := pow_ne_zero s hl
      have hL : nthRootPart s n ≠ 0 := (nthRootPart_pos hs (Nat.pos_of_ne_zero hn)).ne'
      rw [← Nat.factorization_le_iff_dvd hls hn, ← Nat.factorization_le_iff_dvd hl hL,
        Finsupp.le_def, Finsupp.le_def]
      refine forall_congr' fun p ↦ ?_
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        factorization_nthRootPart hs (Nat.pos_of_ne_zero hn) p, mul_comm,
        Nat.le_div_iff_mul_le hs]

private theorem nthRootPart_dvd_self {s n : ℕ} (hs : 0 < s) : nthRootPart s n ∣ n := by
  simpa using
    (pow_dvd_pow (nthRootPart s n) hs).trans ((pow_dvd_iff_dvd_nthRootPart hs).mpr dvd_rfl)

/-- Power-scaling of the $s$-th root part: for $s \ge 1$ and all $c, n \in \mathbb{N}$,
$L_s(c^s n) = c\,L_s(n)$. -/
theorem nthRootPart_pow_mul {s : ℕ} (hs : 0 < s) (c n : ℕ) :
    nthRootPart s (c ^ s * n) = c * nthRootPart s n := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [zero_pow hs.ne']
  · rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hcs : c ^ s ≠ 0 := pow_ne_zero s hc
      have hL : nthRootPart s n ≠ 0 := (nthRootPart_pos hs (Nat.pos_of_ne_zero hn)).ne'
      refine Nat.eq_of_factorization_eq
        (nthRootPart_pos hs (Nat.pos_of_ne_zero (mul_ne_zero hcs hn))).ne' (mul_ne_zero hc hL)
        fun p ↦ ?_
      rw [factorization_nthRootPart hs (Nat.pos_of_ne_zero (mul_ne_zero hcs hn)) p,
        Nat.factorization_mul hcs hn, Finsupp.add_apply, Nat.factorization_pow,
        Finsupp.smul_apply, smul_eq_mul, Nat.factorization_mul hc hL, Finsupp.add_apply,
        factorization_nthRootPart hs (Nat.pos_of_ne_zero hn) p, mul_comm s,
        add_comm (c.factorization p * s), Nat.add_mul_div_right _ _ hs, add_comm]

@[simp]
theorem nthRootPart_pow {s : ℕ} (hs : 0 < s) (n : ℕ) : nthRootPart s (n ^ s) = n := by
  simpa [nthRootPart_one_right hs] using nthRootPart_pow_mul hs n 1

@[simp]
theorem nthRootPart_one_left (n : ℕ) : nthRootPart 1 n = n := by
  simpa using nthRootPart_pow zero_lt_one n

/-- For a prime $p$, $s \ge 1$, and $k \in \mathbb{N}$, $L_s(p^k) = p^{\lfloor k / s \rfloor}$. -/
theorem nthRootPart_prime_pow {p s : ℕ} (hp : p.Prime) (hs : 0 < s) (k : ℕ) :
    nthRootPart s (p ^ k) = p ^ (k / s) := by
  have hpk : 0 < p ^ k := pow_pos hp.pos k
  refine Nat.eq_of_factorization_eq (nthRootPart_pos hs hpk).ne' (pow_ne_zero _ hp.ne_zero)
    fun q ↦ ?_
  rw [factorization_nthRootPart hs hpk q, Nat.factorization_pow, Nat.factorization_pow,
    Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
  by_cases hqp : q = p
  · subst hqp; simp [hp.factorization_self]
  · by_cases hq : q.Prime
    · rw [hp.factorization]; simp [Ne.symm hqp]
    · simp [Nat.factorization_eq_zero_of_not_prime p hq]

/-- Multiplicativity of `nthRootPart` on coprime arguments: if $\gcd(m, n) = 1$ and $s \ge 1$, then
$L_s(m n) = L_s(m)\,L_s(n)$. -/
theorem nthRootPart_mul_of_coprime {m n s : ℕ} (hmn : m.Coprime n) (hs : 0 < s) :
    nthRootPart s (m * n) = nthRootPart s m * nthRootPart s n := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hLm : nthRootPart s m ≠ 0 := (nthRootPart_pos hs (Nat.pos_of_ne_zero hm)).ne'
      have hLn : nthRootPart s n ≠ 0 := (nthRootPart_pos hs (Nat.pos_of_ne_zero hn)).ne'
      refine Nat.eq_of_factorization_eq
        (nthRootPart_pos hs (Nat.pos_of_ne_zero (mul_ne_zero hm hn))).ne' (mul_ne_zero hLm hLn)
        fun p ↦ ?_
      rw [factorization_nthRootPart hs (Nat.pos_of_ne_zero (mul_ne_zero hm hn)) p,
        Nat.factorization_mul hm hn, Finsupp.add_apply, Nat.factorization_mul hLm hLn,
        Finsupp.add_apply, factorization_nthRootPart hs (Nat.pos_of_ne_zero hm) p,
        factorization_nthRootPart hs (Nat.pos_of_ne_zero hn) p]
      by_cases hp : p.Prime
      · by_cases hpm : p ∣ m
        · have hpn : ¬ p ∣ n := fun hpn ↦ hp.not_dvd_one (hmn.gcd_eq_one ▸ Nat.dvd_gcd hpm hpn)
          simp [Nat.factorization_eq_zero_of_not_dvd hpn]
        · simp [Nat.factorization_eq_zero_of_not_dvd hpm]
      · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Finite set $\mathcal{R}_s(n) = \{d \in \mathcal{D}(n) : d^s \mid n\}$ of $s$-th power divisor
roots of $n$ (empty at $n = 0$). -/
def powDivisorRoots (s n : ℕ) : Finset ℕ := n.divisors.filter fun d ↦ d ^ s ∣ n

/-- Definitional unfolding of `powDivisorRoots`. -/
theorem powDivisorRoots_def (s n : ℕ) :
    powDivisorRoots s n = n.divisors.filter fun d ↦ d ^ s ∣ n := by rfl

@[simp, grind =]
theorem mem_powDivisorRoots_iff {s n d : ℕ} :
    d ∈ powDivisorRoots s n ↔ d ∈ n.divisors ∧ d ^ s ∣ n := Finset.mem_filter

/-- For $s \ge 1$ and every $n \in \mathbb{N}$, $\mathcal{R}_s(n) = \mathcal{D}(L_s(n))$. -/
theorem powDivisorRoots_eq_divisors_nthRootPart {s : ℕ} (hs : 0 < s) (n : ℕ) :
    powDivisorRoots s n = (nthRootPart s n).divisors := by
  rcases eq_or_ne n 0 with rfl | hn
  · ext d; simp
  · ext d
    rw [mem_powDivisorRoots_iff, Nat.mem_divisors, Nat.mem_divisors, pow_dvd_iff_dvd_nthRootPart hs]
    have hL : nthRootPart s n ≠ 0 := (nthRootPart_pos hs (Nat.pos_of_ne_zero hn)).ne'
    refine ⟨fun h ↦ ⟨h.2, hL⟩, fun ⟨hd, _⟩ ↦ ⟨⟨hd.trans (nthRootPart_dvd_self hs), hn⟩, hd⟩⟩

/-- For $s \ge 1$ and every $n \in \mathbb{N}$, $\mathcal{R}_s(n^s) = \mathcal{D}(n)$. -/
theorem powDivisorRoots_pow {s : ℕ} (hs : 0 < s) (n : ℕ) :
    powDivisorRoots s (n ^ s) = n.divisors := by
  rw [powDivisorRoots_eq_divisors_nthRootPart hs, nthRootPart_pow hs]

/-- Finite set $\mathcal{D}_s(n) = \{m \in \mathcal{D}(n) : \exists d \ge 1,\, m = d^s\}$ of $s$-th
power divisors of $n$ (empty at $n = 0$). -/
def powDivisors (s n : ℕ) : Finset ℕ :=
  n.divisors.filter fun m ↦ ∃ d < m + 1, 1 ≤ d ∧ m = d ^ s

/-- Definitional unfolding of `powDivisors`. -/
theorem powDivisors_def (s n : ℕ) :
    powDivisors s n = n.divisors.filter fun m ↦ ∃ d < m + 1, 1 ≤ d ∧ m = d ^ s := by rfl

@[simp, grind =]
theorem mem_powDivisors_iff {s n m : ℕ} :
    m ∈ powDivisors s n ↔ m ∈ n.divisors ∧ ∃ d : ℕ, 0 < d ∧ m = d ^ s := by
  rw [powDivisors_def, Finset.mem_filter]
  refine and_congr_right fun _ ↦ ⟨fun ⟨d, _, hd1, hm⟩ ↦ ⟨d, hd1, hm⟩, ?_⟩
  rintro ⟨d, hd, rfl⟩
  rcases eq_or_ne s 0 with rfl | hs0
  · simp only [pow_zero]; exact ⟨1, by omega, le_rfl, trivial⟩
  · have hle : d ≤ d ^ s := Nat.le_self_pow hs0 d
    exact ⟨d, by omega, hd, rfl⟩

/-- For $s \ge 1$ and every $n \in \mathbb{N}$, the $s$-th power map $d \mapsto d^s$ maps
$\mathcal{R}_s(n)$ onto $\mathcal{D}_s(n)$. -/
theorem image_pow_powDivisorRoots {s : ℕ} (hs : 0 < s) (n : ℕ) :
    (powDivisorRoots s n).image (· ^ s) = powDivisors s n := by
  ext m
  simp only [Finset.mem_image, mem_powDivisorRoots_iff, mem_powDivisors_iff]
  constructor
  · rintro ⟨d, ⟨hd_mem, hd_pow⟩, rfl⟩
    exact ⟨Nat.mem_divisors.mpr ⟨hd_pow, (Nat.mem_divisors.mp hd_mem).2⟩,
      d, Nat.pos_of_mem_divisors hd_mem, rfl⟩
  · rintro ⟨hm_mem, d, _, rfl⟩
    obtain ⟨hds, hn0⟩ := Nat.mem_divisors.mp hm_mem
    have hd : d ∣ n := by simpa using (pow_dvd_pow d hs).trans hds
    exact ⟨d, ⟨Nat.mem_divisors.mpr ⟨hd, hn0⟩, hds⟩, rfl⟩

/-- For $s \ge 1$ and every $n \in \mathbb{N}$, $|\mathcal{D}_s(n)| = |\mathcal{R}_s(n)|$. -/
theorem card_powDivisors_eq_card_powDivisorRoots {s : ℕ} (hs : 0 < s) (n : ℕ) :
    (powDivisors s n).card = (powDivisorRoots s n).card := by
  rw [← image_pow_powDivisorRoots hs n,
    Finset.card_image_of_injective _ (Nat.pow_left_injective hs.ne')]

/-- For $s \ge 1$ and every $n \in \mathbb{N}$, `ArithmeticFunction.powDivisorCount s n` equals
$|\mathcal{R}_s(n)|$. -/
theorem powDivisorCount_eq_card_powDivisorRoots {s : ℕ} (hs : 0 < s) (n : ℕ) :
    ArithmeticFunction.powDivisorCount s n = (powDivisorRoots s n).card := by
  rw [ArithmeticFunction.powDivisorCount_apply, ite_eq_right hs.ne', powDivisorRoots_def]

/-- For $s \ge 1$ and every $n \in \mathbb{N}$, `ArithmeticFunction.powDivisorCount s n` equals
$|\mathcal{D}_s(n)|$. -/
theorem powDivisorCount_eq_card_powDivisors {s : ℕ} (hs : 0 < s) (n : ℕ) :
    ArithmeticFunction.powDivisorCount s n = (powDivisors s n).card := by
  rw [powDivisorCount_eq_card_powDivisorRoots hs, card_powDivisors_eq_card_powDivisorRoots hs]

/-! ### Generalized greatest common divisors $(a, b)_s$ on `ℕ`, `ℤ`, and `Finset` -/

/-- Closed formula for `Nat.genGcd` in terms of `nthRootPart`: for $s \ge 1$ and all
$a, b \in \mathbb{N}$, $(a, b)_s = L_s(\gcd(a, b))^s$. -/
theorem natGenGcd_eq_nthRootPart_gcd_pow {s : ℕ} (hs : 0 < s) (a b : ℕ) :
    Nat.genGcd s a b = (nthRootPart s (a.gcd b)) ^ s := by
  by_cases hab : a = 0 ∧ b = 0
  · rcases hab with ⟨rfl, rfl⟩
    simp [zero_pow hs.ne']
  · have hab' : a ≠ 0 ∨ b ≠ 0 := not_and_or.mp hab
    obtain ⟨l, _, hl⟩ := Nat.exists_pow_eq_genGcd hs hab'
    apply Nat.dvd_antisymm
    · have hlg : l ^ s ∣ a.gcd b := hl ▸ Nat.genGcd_dvd_gcd hs
      exact hl ▸ pow_dvd_pow_of_dvd ((pow_dvd_iff_dvd_nthRootPart hs).mp hlg) s
    · have hLg : (nthRootPart s (a.gcd b)) ^ s ∣ a.gcd b :=
        (pow_dvd_iff_dvd_nthRootPart hs).mpr dvd_rfl
      exact (Nat.pow_dvd_genGcd_iff hs hab').mpr
        ⟨hLg.trans (Nat.gcd_dvd_left a b), hLg.trans (Nat.gcd_dvd_right a b)⟩

/-- For $s \ge 1$ and $(a, b) \neq (0, 0)$ in $\mathbb{N}$, `Nat.genGcd s a b` is the greatest
positive $s$-th power dividing both $a$ and $b$. -/
theorem isGreatest_natGenGcd {s : ℕ} (hs : 0 < s) {a b : ℕ} (hab : a ≠ 0 ∨ b ≠ 0) :
    IsGreatest {m : ℕ | (∃ l : ℕ, 0 < l ∧ m = l ^ s) ∧ m ∣ a ∧ m ∣ b} (Nat.genGcd s a b) := by
  obtain ⟨l₀, hl₀, hgen⟩ := Nat.exists_pow_eq_genGcd hs hab
  refine ⟨⟨⟨l₀, hl₀, hgen⟩, Nat.genGcd_dvd_left hs, Nat.genGcd_dvd_right hs⟩, ?_⟩
  rintro m ⟨⟨l, _, rfl⟩, hma, hmb⟩
  exact Nat.le_of_dvd (Nat.genGcd_pos hs hab) ((Nat.pow_dvd_genGcd_iff hs hab).mpr ⟨hma, hmb⟩)

/-- At $s = 1$, `Nat.genGcd 1 a b = a.gcd b` for all $a, b \in \mathbb{N}$. -/
theorem natGenGcd_one_left_all (a b : ℕ) : Nat.genGcd 1 a b = a.gcd b := by
  rw [natGenGcd_eq_nthRootPart_gcd_pow zero_lt_one, nthRootPart_one_left, pow_one]

/-- Cohen's generalized greatest common divisor $(a, b)_s \in \mathbb{N}$ of two integers
$a, b \in \mathbb{Z}$, defined via `Nat.genGcd` on their absolute values (vanishing when $s = 0$ or
$a = b = 0$, and equal otherwise to the largest $l^s$ with $l \ge 1$ dividing both $a$ and $b$). -/
def intGenGcd (s : ℕ) (a b : ℤ) : ℕ :=
  Nat.genGcd s a.natAbs b.natAbs

/-- Definitional unfolding of `intGenGcd`. -/
theorem intGenGcd_def (s : ℕ) (a b : ℤ) :
    intGenGcd s a b = Nat.genGcd s a.natAbs b.natAbs := by rfl

@[simp]
theorem intGenGcd_zero_left (a b : ℤ) : intGenGcd 0 a b = 0 := by simp [intGenGcd_def]

@[simp]
theorem intGenGcd_zero_zero (s : ℕ) : intGenGcd s 0 0 = 0 := by simp [intGenGcd_def]

@[simp, grind =]
theorem intGenGcd_natCast (s m n : ℕ) : intGenGcd s (m : ℤ) (n : ℤ) = Nat.genGcd s m n := by
  simp [intGenGcd_def]

@[simp]
theorem intGenGcd_neg_left (s : ℕ) (a b : ℤ) : intGenGcd s (-a) b = intGenGcd s a b := by
  simp [intGenGcd_def]

@[simp]
theorem intGenGcd_neg_right (s : ℕ) (a b : ℤ) : intGenGcd s a (-b) = intGenGcd s a b := by
  simp [intGenGcd_def]

/-- Symmetry of `intGenGcd` in $a$ and $b$. -/
theorem intGenGcd_comm (s : ℕ) (a b : ℤ) : intGenGcd s a b = intGenGcd s b a := by
  rw [intGenGcd_def, intGenGcd_def, Nat.genGcd_comm]

/-- Closed formula for `intGenGcd`: for $s \ge 1$ and all $a, b \in \mathbb{Z}$,
$(a, b)_s = L_s(\gcd(a, b))^s$. -/
theorem intGenGcd_eq_nthRootPart_gcd_pow {s : ℕ} (hs : 0 < s) (a b : ℤ) :
    intGenGcd s a b = (nthRootPart s (Int.gcd a b)) ^ s :=
  natGenGcd_eq_nthRootPart_gcd_pow hs a.natAbs b.natAbs

/-- For $s \ge 1$ and $(a, b) \neq (0, 0)$ in $\mathbb{Z}$, `intGenGcd s a b` is the greatest
positive $s$-th power dividing both $a$ and $b$. -/
theorem isGreatest_intGenGcd {s : ℕ} (hs : 0 < s) {a b : ℤ} (hab : a ≠ 0 ∨ b ≠ 0) :
    IsGreatest {m : ℕ | (∃ l : ℕ, 0 < l ∧ m = l ^ s) ∧ (m : ℤ) ∣ a ∧ (m : ℤ) ∣ b}
      (intGenGcd s a b) := by
  have hab_nat : a.natAbs ≠ 0 ∨ b.natAbs ≠ 0 :=
    hab.imp Int.natAbs_ne_zero.mpr Int.natAbs_ne_zero.mpr
  have hset : {m : ℕ | (∃ l : ℕ, 0 < l ∧ m = l ^ s) ∧ (m : ℤ) ∣ a ∧ (m : ℤ) ∣ b} =
      {m : ℕ | (∃ l : ℕ, 0 < l ∧ m = l ^ s) ∧ m ∣ a.natAbs ∧ m ∣ b.natAbs} := by
    ext m
    simp [Int.ofNat_dvd_left]
  rw [hset, intGenGcd_def]
  exact isGreatest_natGenGcd hs hab_nat

/-- Universal $s$-th power divisibility property of `intGenGcd`: for $s \ge 1$ and all
$a, b, d \in \mathbb{Z}$, $d^s \mid (a, b)_s$ if and only if $d^s \mid a$ and $d^s \mid b$. -/
theorem pow_dvd_intGenGcd_iff {s : ℕ} (hs : 0 < s) {d a b : ℤ} :
    d ^ s ∣ (intGenGcd s a b : ℤ) ↔ d ^ s ∣ a ∧ d ^ s ∣ b := by
  rw [intGenGcd_eq_nthRootPart_gcd_pow hs, ← Int.natAbs_dvd_natAbs, Int.natAbs_pow,
    Int.natAbs_natCast, Nat.pow_dvd_pow_iff hs.ne', ← pow_dvd_iff_dvd_nthRootPart hs,
    show Int.gcd a b = a.natAbs.gcd b.natAbs from rfl, Nat.dvd_gcd_iff,
    ← Int.natAbs_pow, Int.natAbs_dvd_natAbs, Int.natAbs_dvd_natAbs]

/-- Homogeneity of `intGenGcd` under $s$-th powers: for $s \ge 1$ and all $c, a, b \in \mathbb{Z}$,
$(c^s a, c^s b)_s = |c|^s (a, b)_s$. -/
theorem intGenGcd_pow_mul {s : ℕ} (hs : 0 < s) (c a b : ℤ) :
    intGenGcd s (c ^ s * a) (c ^ s * b) = c.natAbs ^ s * intGenGcd s a b := by
  rw [intGenGcd_eq_nthRootPart_gcd_pow hs, intGenGcd_eq_nthRootPart_gcd_pow hs,
    Int.gcd_mul_left, Int.natAbs_pow, nthRootPart_pow_mul hs, mul_pow]

/-- Homogeneity of `Nat.genGcd` under $s$-th powers for all $c, a, b \in \mathbb{N}$ when
$s \ge 1$: $(c^s a, c^s b)_s = c^s (a, b)_s$. -/
theorem natGenGcd_pow_mul {s : ℕ} (hs : 0 < s) (c a b : ℕ) :
    Nat.genGcd s (c ^ s * a) (c ^ s * b) = c ^ s * Nat.genGcd s a b := by
  simpa [← intGenGcd_natCast] using intGenGcd_pow_mul hs (c : ℤ) (a : ℤ) (b : ℤ)

/-- Periodicity of `intGenGcd` modulo $b$: for $s \ge 1$ and all $a, b, k \in \mathbb{Z}$,
$(a + k b, b)_s = (a, b)_s$. -/
theorem intGenGcd_add_mul_self_left {s : ℕ} (hs : 0 < s) (a b k : ℤ) :
    intGenGcd s (a + k * b) b = intGenGcd s a b := by
  have hgcd : Int.gcd (a + k * b) b = Int.gcd a b := by
    apply Nat.dvd_antisymm
    · rw [← Int.ofNat_dvd, Int.dvd_coe_gcd_iff]
      have h1 := Int.gcd_dvd_left (a + k * b) b
      have h2 := Int.gcd_dvd_right (a + k * b) b
      exact ⟨(dvd_add_left (dvd_mul_of_dvd_right h2 k)).mp h1, h2⟩
    · rw [← Int.ofNat_dvd, Int.dvd_coe_gcd_iff]
      exact ⟨dvd_add (Int.gcd_dvd_left a b) (dvd_mul_of_dvd_right (Int.gcd_dvd_right a b) k),
        Int.gcd_dvd_right a b⟩
  rw [intGenGcd_eq_nthRootPart_gcd_pow hs, intGenGcd_eq_nthRootPart_gcd_pow hs, hgcd]

/-- Reduction of the first argument modulo $b$ preserves `intGenGcd` for $s \ge 1$. -/
theorem intGenGcd_emod_left {s : ℕ} (hs : 0 < s) (a b : ℤ) :
    intGenGcd s (a % b) b = intGenGcd s a b := by
  have heq : a % b + (a / b) * b = a := by rw [mul_comm, Int.emod_add_mul_ediv]
  simpa only [heq] using (intGenGcd_add_mul_self_left hs (a % b) b (a / b)).symm

/-- Congruence modulo $b$ preserves `intGenGcd` in the first argument for $s \ge 1$. -/
theorem intGenGcd_eq_of_modEq {s : ℕ} {a a' b : ℤ} (hs : 0 < s) (h : a ≡ a' [ZMOD b]) :
    intGenGcd s a b = intGenGcd s a' b := by
  rw [← intGenGcd_emod_left hs a b, ← intGenGcd_emod_left hs a' b, h]

/-- For $s \ge 1$, $n \ge 1$, and $j \in \mathbb{Z}$, $\delta := L_s(\gcd(j, n^s))$ belongs to
$\mathcal{D}(n)$. -/
theorem nthRootPart_gcd_pow_mem_divisors {s n : ℕ} (hs : 0 < s) (hn : 0 < n) (j : ℤ) :
    nthRootPart s (Int.gcd j (n ^ s : ℤ)) ∈ n.divisors := by
  rw [Nat.mem_divisors, ← Nat.pow_dvd_pow_iff hs.ne']
  refine ⟨?_, hn.ne'⟩
  have h1 : (nthRootPart s (Int.gcd j (n ^ s : ℤ))) ^ s ∣ Int.gcd j (n ^ s : ℤ) :=
    (pow_dvd_iff_dvd_nthRootPart hs).mpr dvd_rfl
  have h2 : Int.gcd j (n ^ s : ℤ) ∣ n ^ s := by
    rw [← Int.ofNat_dvd, Nat.cast_pow]
    exact Int.gcd_dvd_right j (n ^ s : ℤ)
  exact h1.trans h2

/-- For $s \ge 1$, $n \in \mathbb{N}$, and $j \in \mathbb{Z}$, $\delta^s$ divides $j$ where
$\delta := L_s(\gcd(j, n^s))$. -/
theorem pow_nthRootPart_gcd_pow_dvd {s n : ℕ} (hs : 0 < s) (j : ℤ) :
    (nthRootPart s (Int.gcd j (n ^ s : ℤ)) : ℤ) ^ s ∣ j := by
  rw [← Nat.cast_pow]
  exact (Int.ofNat_dvd.mpr ((pow_dvd_iff_dvd_nthRootPart hs).mpr dvd_rfl)).trans
    (Int.gcd_dvd_left j (n ^ s : ℤ))

/-- Factoring out $\delta := L_s(\gcd(j, n^s))$ ($s, n \ge 1$) leaves a relatively $s$-prime pair
$(j / \delta^s, (n / \delta)^s)_s = 1$. -/
theorem intGenGcd_div_pow_nthRootPart_eq_one {s n : ℕ} (hs : 0 < s) (hn : 0 < n) (j : ℤ) :
    intGenGcd s (j / (nthRootPart s (Int.gcd j (n ^ s : ℤ)) : ℤ) ^ s)
      (((n / nthRootPart s (Int.gcd j (n ^ s : ℤ)) : ℕ) : ℤ) ^ s) = 1 := by
  set δ := nthRootPart s (Int.gcd j (n ^ s : ℤ))
  have hmem : δ ∈ n.divisors := nthRootPart_gcd_pow_mem_divisors hs hn j
  have hδ_pos : 0 < δ := Nat.pos_of_mem_divisors hmem
  have hj_eq : (δ : ℤ) ^ s * (j / (δ : ℤ) ^ s) = j :=
    Int.mul_ediv_cancel' (pow_nthRootPart_gcd_pow_dvd hs j)
  have hn_eq : (δ : ℤ) ^ s * ((n / δ : ℕ) : ℤ) ^ s = (n : ℤ) ^ s := by
    rw [← mul_pow, ← Nat.cast_mul, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hmem)]
  have hmul : δ ^ s * intGenGcd s (j / (δ : ℤ) ^ s) (((n / δ : ℕ) : ℤ) ^ s) = δ ^ s := by
    calc
      δ ^ s * intGenGcd s (j / (δ : ℤ) ^ s) (((n / δ : ℕ) : ℤ) ^ s)
        = (δ : ℤ).natAbs ^ s * intGenGcd s (j / (δ : ℤ) ^ s) (((n / δ : ℕ) : ℤ) ^ s) := by
            rw [Int.natAbs_natCast]
      _ = intGenGcd s ((δ : ℤ) ^ s * (j / (δ : ℤ) ^ s))
            ((δ : ℤ) ^ s * ((n / δ : ℕ) : ℤ) ^ s) := (intGenGcd_pow_mul hs (δ : ℤ) _ _).symm
      _ = δ ^ s := by rw [hj_eq, hn_eq, intGenGcd_eq_nthRootPart_gcd_pow hs j (n ^ s : ℤ)]
  exact Nat.eq_of_mul_eq_mul_left (pow_pos hδ_pos s) (hmul.trans (mul_one _).symm)

/-- For $s \ge 1$, $n \ge 1$, and every $j \in \mathbb{Z}$, there exists a unique positive divisor
$\delta \in \mathcal{D}(n)$ satisfying $(j, n^s)_s = \delta^s$. -/
theorem existsUnique_mem_divisors_intGenGcd_pow_eq {s n : ℕ} (hs : 0 < s) (hn : 0 < n) (j : ℤ) :
    ∃! δ : ℕ, δ ∈ n.divisors ∧ intGenGcd s j (n ^ s : ℤ) = δ ^ s := by
  refine ⟨nthRootPart s (Int.gcd j (n ^ s : ℤ)),
    ⟨nthRootPart_gcd_pow_mem_divisors hs hn j, intGenGcd_eq_nthRootPart_gcd_pow hs j (n ^ s : ℤ)⟩,
    ?_⟩
  rintro δ' ⟨_, hδ'⟩
  exact Nat.pow_left_injective hs.ne'
    (hδ'.symm.trans (intGenGcd_eq_nthRootPart_gcd_pow hs j (n ^ s : ℤ)))

/-- At $s = 1$, Cohen's generalized gcd on $\mathbb{Z}$ reduces to `Int.gcd`. -/
@[simp]
theorem intGenGcd_one_left (a b : ℤ) : intGenGcd 1 a b = Int.gcd a b := by
  rw [intGenGcd_eq_nthRootPart_gcd_pow zero_lt_one, nthRootPart_one_left, pow_one]

/-- At $s = 2$, $(a, b)_2 = 1$ if and only if $\gcd(a, b)$ is squarefree. -/
theorem intGenGcd_two_eq_one_iff_squarefree {a b : ℤ} :
    intGenGcd 2 a b = 1 ↔ Squarefree (Int.gcd a b) := by
  by_cases hab : a = 0 ∧ b = 0
  · rcases hab with ⟨rfl, rfl⟩
    simp [not_squarefree_zero]
  · have hab_nat : a.natAbs ≠ 0 ∨ b.natAbs ≠ 0 :=
      (not_and_or.mp hab).imp Int.natAbs_ne_zero.mpr Int.natAbs_ne_zero.mpr
    rw [intGenGcd_def, ← Nat.isPowerFree_two_left_iff, Nat.isPowerFree_iff,
      Nat.genGcd_eq_one_iff_prime (by omega)]
    have hgcd_ne : Int.gcd a b ≠ 0 := mt Int.gcd_eq_zero_iff.mp hab
    refine ⟨fun h ↦ ⟨hgcd_ne, fun p hp hpg ↦ h p hp ?_⟩, fun ⟨_, h⟩ p hp ⟨hpa, hpb⟩ ↦ ?_⟩
    · exact ⟨hpg.trans (Nat.gcd_dvd_left _ _), hpg.trans (Nat.gcd_dvd_right _ _)⟩
    · exact h p hp (Nat.dvd_gcd hpa hpb)

/-- Generalized greatest common divisor $(x_i)_{i \in I, s} \in \mathbb{N}$ of a finite family
$x : \iota \to \mathbb{Z}$ over $I$, defined via `Nat.genGcd` on `|(I.gcd x)|` (vanishing when
$s = 0$ or all $x_i = 0$, and equal otherwise to the largest $l^s$ with $l \ge 1$ dividing every
$x_i$ for $i \in I$). -/
def finsetGenGcd {ι : Type*} (s : ℕ) (I : Finset ι) (x : ι → ℤ) : ℕ :=
  Nat.genGcd s (I.gcd x).natAbs 0

/-- Definitional unfolding of `finsetGenGcd`. -/
theorem finsetGenGcd_def {ι : Type*} (s : ℕ) (I : Finset ι) (x : ι → ℤ) :
    finsetGenGcd s I x = Nat.genGcd s (I.gcd x).natAbs 0 := by rfl

@[simp]
theorem finsetGenGcd_zero_left {ι : Type*} (I : Finset ι) (x : ι → ℤ) :
    finsetGenGcd 0 I x = 0 := by simp [finsetGenGcd_def]

/-- Closed formula for `finsetGenGcd`: for $s \ge 1$ and any finite family $(x_i)_{i \in I}$ in
$\mathbb{Z}$, $(x_i)_{i \in I, s} = L_s(|{\gcd_{i \in I} x_i}|)^s$. -/
theorem finsetGenGcd_eq_nthRootPart_gcd_pow {ι : Type*} {s : ℕ} (hs : 0 < s) (I : Finset ι)
    (x : ι → ℤ) :
    finsetGenGcd s I x = (nthRootPart s (I.gcd x).natAbs) ^ s := by
  rw [finsetGenGcd_def, natGenGcd_eq_nthRootPart_gcd_pow hs, Nat.gcd_zero_right]

/-- For $s \ge 1$ and any finite family with some $x_i \neq 0$ ($i \in I$), `finsetGenGcd s I x` is
the greatest positive $s$-th power dividing every $x_i$ ($i \in I$). -/
theorem isGreatest_finsetGenGcd {ι : Type*} {s : ℕ} (hs : 0 < s) {I : Finset ι} {x : ι → ℤ}
    (hx : ∃ i ∈ I, x i ≠ 0) :
    IsGreatest {m : ℕ | (∃ l : ℕ, 0 < l ∧ m = l ^ s) ∧ ∀ i ∈ I, (m : ℤ) ∣ x i}
      (finsetGenGcd s I x) := by
  have hG_ne : (I.gcd x).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Finset.gcd_ne_zero_iff.mpr hx)
  have hset : {m : ℕ | (∃ l : ℕ, 0 < l ∧ m = l ^ s) ∧ ∀ i ∈ I, (m : ℤ) ∣ x i} =
      {m : ℕ | (∃ l : ℕ, 0 < l ∧ m = l ^ s) ∧ m ∣ (I.gcd x).natAbs ∧ m ∣ 0} := by
    ext m
    simp only [Set.mem_ofPred_eq, dvd_zero, and_true]
    rw [← Finset.dvd_gcd_iff, Int.ofNat_dvd_left]
  rw [hset, finsetGenGcd_def]
  exact isGreatest_natGenGcd hs (Or.inl hG_ne)

/-- Universal $s$-th power divisibility property of `finsetGenGcd`: for $s \ge 1$ and $d \in
\mathbb{Z}$, $d^s \mid (x_i)_{i \in I, s}$ if and only if $d^s \mid x_i$ for every $i \in I$. -/
theorem pow_dvd_finsetGenGcd_iff {ι : Type*} {s : ℕ} (hs : 0 < s) {I : Finset ι} {x : ι → ℤ}
    {d : ℤ} :
    d ^ s ∣ (finsetGenGcd s I x : ℤ) ↔ ∀ i ∈ I, d ^ s ∣ x i := by
  rw [finsetGenGcd_eq_nthRootPart_gcd_pow hs, ← Int.natAbs_dvd_natAbs, Int.natAbs_pow,
    Int.natAbs_natCast, Nat.pow_dvd_pow_iff hs.ne', ← pow_dvd_iff_dvd_nthRootPart hs,
    ← Int.natAbs_pow, Int.natAbs_dvd_natAbs, Finset.dvd_gcd_iff]

/-! ### Complete and $s$-reduced residue systems and Cohen's totient $\varphi_s$ -/

/-- A finite subset $M \subset \mathbb{Z}$ is a complete residue system modulo $N$ if reduction
modulo $N$ maps $M$ bijectively onto $\mathbb{Z}/N\mathbb{Z}$. -/
def IsCompleteResidueSystem (N : ℕ) (M : Finset ℤ) : Prop :=
  Set.BijOn (fun x : ℤ ↦ (x : ZMod N)) (M : Set ℤ) Set.univ

/-- Definitional unfolding of `IsCompleteResidueSystem`. -/
theorem isCompleteResidueSystem_def (N : ℕ) (M : Finset ℤ) :
    IsCompleteResidueSystem N M =
      Set.BijOn (fun x : ℤ ↦ (x : ZMod N)) (M : Set ℤ) Set.univ := by rfl

@[simp, grind =]
theorem isCompleteResidueSystem_iff {N : ℕ} {M : Finset ℤ} :
    IsCompleteResidueSystem N M ↔
      Set.BijOn (fun x : ℤ ↦ (x : ZMod N)) (M : Set ℤ) Set.univ := by rfl

/-- For every positive modulus $N \ge 1$, the integer interval $\{1, \dots, N\}$ is a complete
residue system modulo $N$. -/
theorem isCompleteResidueSystem_Icc_one {N : ℕ} (hN : 0 < N) :
    IsCompleteResidueSystem N (Finset.Icc 1 (N : ℤ)) := by
  have : NeZero N := ⟨hN.ne'⟩
  refine ⟨Set.mapsTo_univ _ _, ?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_Icc, Set.mem_Icc] at hx hy
    rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd] at hxy
    have hzero := Nat.eq_zero_of_dvd_of_lt (Int.ofNat_dvd_left.mp hxy) (by omega)
    omega
  · intro z _
    rcases eq_or_ne z 0 with rfl | hz
    · refine ⟨(N : ℤ), ?_, by simp⟩
      simp only [Finset.coe_Icc, Set.mem_Icc]; omega
    · have hv_pos : 0 < z.val := Nat.pos_of_ne_zero fun hv ↦ hz (by
        rw [← ZMod.natCast_zmod_val z, hv, Nat.cast_zero])
      have hv_lt : z.val < N := ZMod.val_lt z
      refine ⟨(z.val : ℤ), ?_, by simp⟩
      simp only [Finset.coe_Icc, Set.mem_Icc]; omega

/-- The $s$-reduced residue system $N_M = \{x \in M : (x, n^s)_s = 1\}$ extracted from a finite set
$M \subset \mathbb{Z}$ modulo $n^s$. -/
def sReducedResidueSystem (s n : ℕ) (M : Finset ℤ) : Finset ℤ :=
  M.filter fun x ↦ intGenGcd s x (n ^ s : ℤ) = 1

/-- Definitional unfolding of `sReducedResidueSystem`. -/
theorem sReducedResidueSystem_def (s n : ℕ) (M : Finset ℤ) :
    sReducedResidueSystem s n M = M.filter fun x ↦ intGenGcd s x (n ^ s : ℤ) = 1 := by rfl

@[simp, grind =]
theorem mem_sReducedResidueSystem_iff {s n : ℕ} {M : Finset ℤ} {x : ℤ} :
    x ∈ sReducedResidueSystem s n M ↔ x ∈ M ∧ intGenGcd s x (n ^ s : ℤ) = 1 :=
  Finset.mem_filter

/-- Cohen's totient function $\varphi_s \in \mathcal{A}(\mathbb{N})$, vanishing at $0$ and mapping
$n \ge 1$ to the cardinality of the standard $s$-reduced residue system
$\{x \in \{1, \dots, n^s\} : (x, n^s)_s = 1\}$. -/
def cohenTotient (s : ℕ) : ArithmeticFunction ℕ where
  toFun n := if n = 0 then 0 else (sReducedResidueSystem s n (Finset.Icc 1 (n ^ s : ℤ))).card
  map_zero' := rfl

/-- Unfolded `ZeroHom` definition of `cohenTotient`. -/
theorem cohenTotient_def (s : ℕ) :
    cohenTotient s =
      ⟨fun n ↦ if n = 0 then 0 else (sReducedResidueSystem s n (Finset.Icc 1 (n ^ s : ℤ))).card,
        rfl⟩ := by rfl

/-- Evaluation of `cohenTotient` at any nonzero $n \in \mathbb{N}$. -/
theorem cohenTotient_apply_of_ne_zero {s n : ℕ} (hn : n ≠ 0) :
    cohenTotient s n = (sReducedResidueSystem s n (Finset.Icc 1 (n ^ s : ℤ))).card := by
  rw [cohenTotient_def]; exact ite_eq_right hn

@[simp]
theorem cohenTotient_zero_left : cohenTotient 0 = 0 := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [cohenTotient_apply_of_ne_zero hn, sReducedResidueSystem_def]

/-- For every $s, n \in \mathbb{N}$, Cohen's totient satisfies $\varphi_s(n) = \Phi_s(n^s)$. -/
theorem cohenTotient_eq_kleeTotient_pow (s n : ℕ) :
    cohenTotient s n = ArithmeticFunction.kleeTotient s (n ^ s) := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [ArithmeticFunction.kleeTotient_zero_left]
  · rcases eq_or_ne n 0 with rfl | hn
    · simp [zero_pow hs]
    · rw [cohenTotient_apply_of_ne_zero hn, ArithmeticFunction.kleeTotient_apply, ite_eq_right hs]
      refine (Finset.card_bij (fun (m : ℕ) _ ↦ (m : ℤ)) ?_ ?_ ?_).symm
      · intro m hm
        rw [Finset.mem_filter, Finset.mem_Icc] at hm
        rw [mem_sReducedResidueSystem_iff, Finset.mem_Icc]
        refine ⟨⟨by exact_mod_cast hm.1.1, ?_⟩, ?_⟩
        · rw [← Nat.cast_pow]; exact_mod_cast hm.1.2
        · rw [← Nat.cast_pow, intGenGcd_natCast]; exact hm.2
      · intro m₁ _ m₂ _ h; exact Nat.cast_injective h
      · intro x hx
        rw [mem_sReducedResidueSystem_iff, Finset.mem_Icc] at hx
        have hx_eq : (x.toNat : ℤ) = x := Int.toNat_of_nonneg (by omega)
        refine ⟨x.toNat, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, ?_⟩, hx_eq⟩
        · exact Nat.cast_le.mp (by rw [hx_eq, Nat.cast_pow]; exact hx.1.2)
        · rw [← intGenGcd_natCast, hx_eq, Nat.cast_pow]; exact hx.2

private theorem card_sReducedResidueSystem_eq_zmod {s n : ℕ} {M : Finset ℤ} (hs : 0 < s)
    (hn : 0 < n) (hM : IsCompleteResidueSystem (n ^ s) M) :
    have : NeZero (n ^ s) := ⟨(pow_pos hn s).ne'⟩
    (sReducedResidueSystem s n M).card =
      ((Finset.univ : Finset (ZMod (n ^ s))).filter
        fun z ↦ intGenGcd s (z.val : ℤ) (n ^ s : ℤ) = 1).card := by
  have : NeZero (n ^ s) := ⟨(pow_pos hn s).ne'⟩
  refine Finset.card_bij (fun x _ ↦ (x : ZMod (n ^ s))) ?_ ?_ ?_
  · intro x hx
    rw [mem_sReducedResidueSystem_iff] at hx
    have hmod : (((x : ZMod (n ^ s)).val : ℤ)) ≡ x [ZMOD (n ^ s : ℤ)] := by
      rw [← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff]; simp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (intGenGcd_eq_of_modEq hs hmod).trans hx.2⟩
  · intro x₁ hx₁ x₂ hx₂ h
    exact hM.injOn (mem_sReducedResidueSystem_iff.mp hx₁).1
      (mem_sReducedResidueSystem_iff.mp hx₂).1 h
  · intro z hz
    rw [Finset.mem_filter] at hz
    obtain ⟨x, hxM, rfl⟩ := hM.surjOn (Set.mem_univ z)
    have hmod : x ≡ (((x : ZMod (n ^ s)).val : ℤ)) [ZMOD (n ^ s : ℤ)] := by
      rw [← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff]; simp
    exact ⟨x, mem_sReducedResidueSystem_iff.mpr
      ⟨hxM, (intGenGcd_eq_of_modEq hs hmod).trans hz.2⟩, rfl⟩

/-- Every $s$-reduced residue system $N_M$ extracted from a complete residue system $M$ modulo $n^s$
($s, n \ge 1$) has cardinality $\varphi_s(n)$. -/
theorem card_sReducedResidueSystem {s n : ℕ} {M : Finset ℤ} (hs : 0 < s) (hn : 0 < n)
    (hM : IsCompleteResidueSystem (n ^ s) M) :
    (sReducedResidueSystem s n M).card = cohenTotient s n := by
  have hM₀ : IsCompleteResidueSystem (n ^ s) (Finset.Icc 1 (n ^ s : ℤ)) := by
    rw [← Nat.cast_pow]; exact isCompleteResidueSystem_Icc_one (pow_pos hn s)
  rw [cohenTotient_apply_of_ne_zero hn.ne',
    card_sReducedResidueSystem_eq_zmod hs hn hM, card_sReducedResidueSystem_eq_zmod hs hn hM₀]

/-! ### Multiplicativity, prime-power formulas, product formulas, and totient identities -/

/-- For every $s \ge 1$, Cohen's totient $\varphi_s$ coincides with Jordan's totient $J_s$. -/
theorem cohenTotient_eq_jordanTotient {s : ℕ} (hs : 0 < s) :
    cohenTotient s = ArithmeticFunction.jordanTotient s := by
  ext n
  rw [cohenTotient_eq_kleeTotient_pow, ArithmeticFunction.kleeTotient_pow_eq_jordanTotient hs]

/-- At $s = 1$, Cohen's totient $\varphi_1$ coincides with Euler's totient $\varphi$. -/
@[simp]
theorem cohenTotient_one_left : cohenTotient 1 = ArithmeticFunction.totient := by
  rw [cohenTotient_eq_jordanTotient zero_lt_one, ArithmeticFunction.jordanTotient_one_left]

/-- For every $s \ge 1$, Cohen's totient function $\varphi_s$ is multiplicative. -/
theorem isMultiplicative_cohenTotient {s : ℕ} (hs : 0 < s) :
    (cohenTotient s).IsMultiplicative := by
  rw [cohenTotient_eq_jordanTotient hs]
  exact ArithmeticFunction.isMultiplicative_jordanTotient s

/-- For $s \ge 1$ and $n \ge 1$, Cohen's totient $\varphi_s(n)$ is strictly positive. -/
theorem cohenTotient_pos {s n : ℕ} (hs : 0 < s) (hn : 0 < n) : 0 < cohenTotient s n := by
  rw [cohenTotient_eq_kleeTotient_pow]
  exact ArithmeticFunction.kleeTotient_pos hs (pow_pos hn s)

/-- Closed-form prime-power evaluation of Klee's totient $\Phi_s$: for $s \ge 1$, any prime $p$,
and $k \in \mathbb{N}$, $\Phi_s(p^k) = p^k$ if $k < s$ and $\Phi_s(p^k) = p^{k - s}(p^s - 1)$ if
$k \ge s$. -/
theorem kleeTotient_apply_prime_pow {s p k : ℕ} (hs : 0 < s) (hp : p.Prime) :
    ArithmeticFunction.kleeTotient s (p ^ k) =
      if k < s then p ^ k else p ^ (k - s) * (p ^ s - 1) := by
  apply Nat.cast_injective (R := ℤ)
  rw [ArithmeticFunction.kleeTotient_eq_sum_moebius_int hs (pow_pos hp.pos k),
    ← powDivisorRoots_def, powDivisorRoots_eq_divisors_nthRootPart hs,
    nthRootPart_prime_pow hp hs k, Nat.sum_divisors_prime_pow hp]
  by_cases hks : k < s
  · rw [ite_eq_left hks, Nat.div_eq_of_lt hks, Finset.sum_range_one, pow_zero, one_pow,
      Nat.div_one, ArithmeticFunction.moebius_apply_one, one_mul]
  · rw [ite_eq_right hks]
    have hsk : s ≤ k := le_of_not_gt hks
    have hdiv_pos : 0 < k / s := Nat.div_pos hsk hs
    have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (k / s + 1) := by
      intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rw [Finset.mem_range]; omega
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair zero_ne_one, pow_zero, pow_one, one_pow, Nat.div_one,
        Nat.pow_div hsk hp.pos, ArithmeticFunction.moebius_apply_one,
        ArithmeticFunction.moebius_apply_prime hp, Nat.cast_mul,
        Nat.cast_sub (Nat.one_le_pow s p hp.pos), Nat.cast_pow, Nat.cast_pow, Nat.cast_pow,
        Nat.cast_one]
      have hpow : (p : ℤ) ^ k = (p : ℤ) ^ (k - s) * (p : ℤ) ^ s := by
        rw [← pow_add, Nat.sub_add_cancel hsk]
      rw [hpow]; ring
    · intro j _ hj01
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj01
      rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega), ite_eq_right (by omega),
        zero_mul]

/-- Closed-form prime-power evaluation of Cohen's totient $\varphi_s$: for $s \ge 1$, any prime $p$,
and $r \neq 0$, $\varphi_s(p^r) = p^{s(r - 1)}(p^s - 1)$. -/
theorem cohenTotient_apply_prime_pow {s p r : ℕ} (hs : 0 < s) (hp : p.Prime) (hr : r ≠ 0) :
    cohenTotient s (p ^ r) = p ^ (s * (r - 1)) * (p ^ s - 1) := by
  rw [cohenTotient_eq_jordanTotient hs, ArithmeticFunction.jordanTotient_apply_prime_pow hp hr]

/-- Over any field $K$ of characteristic zero, for $s \ge 1$ and $n \ge 1$,
$\Phi_s(n) = n \prod_{p \in \mathcal{P}(n),\, p^s \mid n} (1 - 1 / p^s)$. -/
theorem cast_kleeTotient_eq_mul_prod {K : Type*} [Field K] [CharZero K] {s n : ℕ} (hs : 0 < s)
    (hn : 0 < n) :
    (ArithmeticFunction.kleeTotient s n : K) =
      (n : K) * ∏ p ∈ n.primeFactors.filter (fun p ↦ p ^ s ∣ n), (1 - 1 / (p : K) ^ s) := by
  have hn_eq : (n : K) = ∏ p ∈ n.primeFactors, ((p ^ (n.factorization p) : ℕ) : K) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn.ne']
    rw [Nat.prod_factorization_eq_prod_primeFactors, Nat.cast_prod]
  rw [(ArithmeticFunction.isMultiplicative_kleeTotient hs).multiplicative_factorization _ hn.ne',
    Nat.prod_factorization_eq_prod_primeFactors, Nat.cast_prod, hn_eq, Finset.prod_filter,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp_mem ↦ ?_
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  set k := n.factorization p
  rw [kleeTotient_apply_prime_pow hs hp]
  have hdvd_iff : p ^ s ∣ n ↔ s ≤ k := hp.pow_dvd_iff_le_factorization hn.ne'
  by_cases hks : k < s
  · rw [ite_eq_left hks, ite_eq_right (fun h ↦ not_le_of_gt hks (hdvd_iff.mp h)), mul_one]
  · have hsk : s ≤ k := le_of_not_gt hks
    have hpK : (p : K) ^ s ≠ 0 := pow_ne_zero s (Nat.cast_ne_zero.mpr hp.ne_zero)
    rw [ite_eq_right hks, ite_eq_left (hdvd_iff.mpr hsk), Nat.cast_mul,
      Nat.cast_sub (Nat.one_le_pow s p hp.pos), Nat.cast_pow, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_one]
    have hpow : (p : K) ^ k = (p : K) ^ (k - s) * (p : K) ^ s := by
      rw [← pow_add, Nat.sub_add_cancel hsk]
    rw [hpow, mul_assoc]
    congr 1
    rw [mul_sub, mul_one, mul_one_div_cancel hpK]

/-- Over any field $K$ of characteristic zero, for $s \ge 1$ and $n \ge 1$,
$\varphi_s(n) = n^s \prod_{p \in \mathcal{P}(n)} (1 - 1 / p^s)$. -/
theorem cast_cohenTotient_eq_pow_mul_prod {K : Type*} [Field K] [CharZero K] {s n : ℕ}
    (hs : 0 < s) (hn : 0 < n) :
    (cohenTotient s n : K) =
      (n : K) ^ s * ∏ p ∈ n.primeFactors, (1 - 1 / (p : K) ^ s) := by
  rw [cohenTotient_eq_kleeTotient_pow, cast_kleeTotient_eq_mul_prod hs (pow_pos hn s), Nat.cast_pow]
  congr 1
  rw [Nat.primeFactors_pow n hs.ne',
    Finset.filter_eq_self.mpr fun p hp ↦ pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hp) s]

/-- For $s \ge 1$ and $n \ge 1$, filtering the prime factors of $n^s$ by $p^s \mid n^s$ recovers
the full prime-factor set of $n$. -/
theorem primeFactors_pow_filter_pow_dvd {s n : ℕ} (hs : 0 < s) (hn : 0 < n) :
    (n ^ s).primeFactors.filter (fun p ↦ p ^ s ∣ n ^ s) = n.primeFactors := by
  ext p
  rw [Finset.mem_filter, Nat.mem_primeFactors_of_ne_zero (pow_pos hn s).ne',
    Nat.mem_primeFactors_of_ne_zero hn.ne']
  refine ⟨fun ⟨⟨hp, hpn⟩, _⟩ ↦ ⟨hp, hp.dvd_of_dvd_pow hpn⟩,
    fun ⟨hp, hpn⟩ ↦ ⟨⟨hp, dvd_trans hpn (dvd_pow_self n hs.ne')⟩, pow_dvd_pow_of_dvd hpn s⟩⟩

/-- Over any field $K$ of characteristic zero, for $s \ge 1$ and $n \ge 1$, Cohen's totient
satisfies $\varphi_s(n) = n^s \prod_{p \in \mathcal{P}(n^s),\, p^s \mid n^s} (1 - 1 / p^s)$,
bridging Klee's product formula for $\Phi_s(n^s)$ to $\varphi_s(n) = n^s \prod_{p \mid n}
(1 - 1 / p^s)$. -/
theorem cast_cohenTotient_eq_pow_mul_prod_pow_dvd_pow {K : Type*} [Field K] [CharZero K]
    {s n : ℕ} (hs : 0 < s) (hn : 0 < n) :
    (cohenTotient s n : K) =
      (n : K) ^ s *
        ∏ p ∈ (n ^ s).primeFactors.filter (fun p ↦ p ^ s ∣ n ^ s), (1 - 1 / (p : K) ^ s) := by
  rw [primeFactors_pow_filter_pow_dvd hs hn, cast_cohenTotient_eq_pow_mul_prod hs hn]

/-- At $r = 6 = 2 \cdot 3$, Cohen's totient evaluates to $\varphi_2(6) = 24$. -/
theorem cohenTotient_two_six : cohenTotient 2 6 = 24 := by
  rw [show (6 : ℕ) = 2 ^ 1 * 3 ^ 1 by norm_num,
    (isMultiplicative_cohenTotient zero_lt_two).map_mul_of_coprime (by decide),
    cohenTotient_apply_prime_pow zero_lt_two Nat.prime_two one_ne_zero,
    cohenTotient_apply_prime_pow zero_lt_two Nat.prime_three one_ne_zero]
  norm_num

/-- At $n = 36 = 6^2$, Klee's totient evaluates to $\Phi_2(36) = 24$. -/
theorem kleeTotient_two_thirty_six : ArithmeticFunction.kleeTotient 2 36 = 24 := by
  rw [show (36 : ℕ) = 6 ^ 2 by norm_num, ← cohenTotient_eq_kleeTotient_pow, cohenTotient_two_six]

/-- At $n = 36 = 6^2$, the square-divisor count evaluates to $\tau_2(36) = 4$. -/
theorem powDivisorCount_two_thirty_six : ArithmeticFunction.powDivisorCount 2 36 = 4 := by
  rw [show (36 : ℕ) = 6 ^ 2 by norm_num,
    ArithmeticFunction.powDivisorCount_pow_eq_sigma_zero (by omega),
    ArithmeticFunction.sigma_zero_apply]
  decide

/-- At composite $n = 6$ and $s = 2$, Cohen's totient evaluates to $\varphi_2(6) = 24$, whereas the
product indexed over primes $p \mid 6$ with $p^2 \mid 6$ evaluates to $6^2 \cdot 1 = 36 \neq 24$. -/
theorem cohenTotient_two_six_ne_pow_mul_prod_pow_dvd :
    (cohenTotient 2 6 : ℚ) ≠
      (6 : ℚ) ^ 2 * ∏ p ∈ (6 : ℕ).primeFactors.filter (fun p ↦ p ^ 2 ∣ 6),
        (1 - 1 / (p : ℚ) ^ 2) := by
  have hfilt : (6 : ℕ).primeFactors.filter (fun p ↦ p ^ 2 ∣ 6) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro p hp hdvd
    have hp_gt1 : 1 < p := (Nat.prime_of_mem_primeFactors hp).one_lt
    rcases lt_or_ge p 3 with hp2 | hp3
    · have hp_eq : p = 2 := by omega
      subst hp_eq
      omega
    · have h9 : 9 ≤ p ^ 2 := by nlinarith
      have hle : p ^ 2 ≤ 6 := Nat.le_of_dvd (by omega) hdvd
      omega
  rw [cohenTotient_two_six, hfilt, Finset.prod_empty]
  norm_num

/-- It is not true for all positive integers $s, n$ that $\varphi_s(n)$ equals
$n^s \prod_{p \in \mathcal{P}(n),\, p^s \mid n} (1 - 1 / p^s)$. -/
theorem not_forall_cohenTotient_eq_pow_mul_prod_pow_dvd :
    ¬ ∀ s n : ℕ, 0 < s → 0 < n →
      (cohenTotient s n : ℚ) =
        (n : ℚ) ^ s * ∏ p ∈ n.primeFactors.filter (fun p ↦ p ^ s ∣ n),
          (1 - 1 / (p : ℚ) ^ s) := by
  intro h
  exact cohenTotient_two_six_ne_pow_mul_prod_pow_dvd (h 2 6 (by omega) (by omega))

/-- Divisibility of $\Phi_s$ along divisibility of base arguments: for $s \ge 1$ and $d \mid n$ in
$\mathbb{N}$, $\Phi_s(d^s) \mid \Phi_s(n^s)$. -/
theorem kleeTotient_pow_dvd_of_dvd {s d n : ℕ} (hs : 0 < s) (hd : d ∣ n) :
    ArithmeticFunction.kleeTotient s (d ^ s) ∣ ArithmeticFunction.kleeTotient s (n ^ s) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [zero_pow hs.ne']
  · have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hn hd
    rw [ArithmeticFunction.kleeTotient_pow_eq_jordanTotient hs,
      ArithmeticFunction.kleeTotient_pow_eq_jordanTotient hs,
      (ArithmeticFunction.isMultiplicative_jordanTotient s).multiplicative_factorization _ hd0,
      (ArithmeticFunction.isMultiplicative_jordanTotient s).multiplicative_factorization _ hn,
      Nat.prod_factorization_eq_prod_primeFactors, Nat.prod_factorization_eq_prod_primeFactors]
    refine dvd_trans (Finset.prod_dvd_prod_of_dvd _ _ fun p hp ↦ ?_)
      (Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono hd hn))
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hvd : d.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
    have hle : d.factorization p ≤ n.factorization p :=
      (Nat.factorization_le_iff_dvd hd0 hn).mpr hd p
    rw [ArithmeticFunction.jordanTotient_apply_prime_pow hp_prime hvd,
      ArithmeticFunction.jordanTotient_apply_prime_pow hp_prime (by omega)]
    exact mul_dvd_mul_right
      (pow_dvd_pow p (Nat.mul_le_mul_left s (Nat.sub_le_sub_right hle 1))) _

/-- Divisibility of Cohen's totient $\varphi_s$: for $s \ge 1$ and $d \mid n$ in $\mathbb{N}$,
$\varphi_s(d) \mid \varphi_s(n)$. -/
theorem cohenTotient_dvd_of_dvd {s d n : ℕ} (hs : 0 < s) (hd : d ∣ n) :
    cohenTotient s d ∣ cohenTotient s n := by
  rw [cohenTotient_eq_kleeTotient_pow, cohenTotient_eq_kleeTotient_pow]
  exact kleeTotient_pow_dvd_of_dvd hs hd

/-! ### Congruence fibers modulo $d^s$ -/

private theorem intGenGcd_pow_eq_one_iff_forall_primeFactors {s k : ℕ} (hs : 0 < s) (hk : 0 < k)
    (x : ℤ) :
    intGenGcd s x (k ^ s : ℤ) = 1 ↔ ∀ p ∈ k.primeFactors, ¬ (p : ℤ) ^ s ∣ x := by
  refine ⟨fun h p hp hdvd ↦ ?_, fun h ↦ ?_⟩
  · have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hd1 : (p : ℤ) ^ s ∣ (intGenGcd s x (k ^ s : ℤ) : ℤ) :=
      (pow_dvd_intGenGcd_iff hs).mpr
        ⟨hdvd, pow_dvd_pow_of_dvd (Int.ofNat_dvd.mpr (Nat.dvd_of_mem_primeFactors hp)) s⟩
    rw [h, Nat.cast_one] at hd1
    have hd1' : p ^ s ∣ 1 := by exact_mod_cast hd1
    exact absurd (Nat.le_of_dvd zero_lt_one hd1')
      (not_le_of_gt (one_lt_pow₀ hp_prime.one_lt hs.ne'))
  · by_contra hne
    set δ := nthRootPart s (Int.gcd x (k ^ s : ℤ))
    have hmem : δ ∈ k.divisors := nthRootPart_gcd_pow_mem_divisors hs hk x
    have hgen : intGenGcd s x (k ^ s : ℤ) = δ ^ s := intGenGcd_eq_nthRootPart_gcd_pow hs x _
    have hδ_ne1 : δ ≠ 1 := fun h1 ↦ hne (by rw [hgen, h1, one_pow])
    have hp_mem : δ.minFac ∈ k.primeFactors := Nat.mem_primeFactors.mpr
      ⟨Nat.minFac_prime hδ_ne1, (Nat.minFac_dvd δ).trans (Nat.dvd_of_mem_divisors hmem), hk.ne'⟩
    exact h δ.minFac hp_mem
      ((pow_dvd_pow_of_dvd (Int.ofNat_dvd.mpr (Nat.minFac_dvd δ)) s).trans
        (pow_nthRootPart_gcd_pow_dvd hs x))

private theorem card_zmod_modEq_fiber {N D : ℕ} (hN : 0 < N) (hdvd : D ∣ N) (a : ℤ) :
    have : NeZero N := ⟨hN.ne'⟩
    ((Finset.univ : Finset (ZMod N)).filter fun z ↦ (z.val : ℤ) ≡ a [ZMOD (D : ℤ)]).card =
      N / D := by
  have hD : 0 < D := Nat.pos_of_dvd_of_pos hdvd hN
  have hQ : 0 < N / D := Nat.div_pos (Nat.le_of_dvd hN hdvd) hD
  have : NeZero D := ⟨hD.ne'⟩
  have : NeZero (N / D) := ⟨hQ.ne'⟩
  have : NeZero N := ⟨hN.ne'⟩
  have hmul : D * (N / D) = N := Nat.mul_div_cancel' hdvd
  set r := (a : ZMod D).val
  have hr_lt : r < D := ZMod.val_lt (a : ZMod D)
  have hr_mod : (r : ℤ) ≡ a [ZMOD (D : ℤ)] := by rw [← ZMod.intCast_eq_intCast_iff]; simp [r]
  have hlt_N : ∀ q : ZMod (N / D), r + D * q.val < N := fun q ↦ by
    calc r + D * q.val < D + D * q.val := Nat.add_lt_add_right hr_lt _
    _ = D * (q.val + 1) := by ring
    _ ≤ D * (N / D) := Nat.mul_le_mul_left D (ZMod.val_lt q)
    _ = N := hmul
  rw [← ZMod.card (N / D), ← Finset.card_univ]
  refine (Finset.card_bij
    (fun (q : ZMod (N / D)) _ ↦ ((r + D * q.val : ℕ) : ZMod N)) ?_ ?_ ?_).symm
  · intro q _
    rw [Finset.mem_filter, ZMod.val_natCast_of_lt (hlt_N q)]
    refine ⟨Finset.mem_univ _, (?_ : _ ≡ (r : ℤ) [ZMOD (D : ℤ)]).trans hr_mod⟩
    rw [Nat.cast_add, Nat.cast_mul]
    exact Int.modEq_add_fac_self
  · intro q₁ _ q₂ _ h
    have hval := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (hlt_N q₁), ZMod.val_natCast_of_lt (hlt_N q₂)] at hval
    have hq_eq : q₁.val = q₂.val := Nat.eq_of_mul_eq_mul_left hD (Nat.add_left_cancel hval)
    rw [← ZMod.natCast_zmod_val q₁, ← ZMod.natCast_zmod_val q₂, hq_eq]
  · intro z hz
    rw [Finset.mem_filter] at hz
    have hrem : z.val % D = r := by
      have h1 : z.val ≡ r [MOD D] := Int.natCast_modEq_iff.mp (hz.2.trans hr_mod.symm)
      simpa [Nat.ModEq, Nat.mod_eq_of_lt hr_lt] using h1
    have hq_lt : z.val / D < N / D :=
      Nat.div_lt_of_lt_mul (by simpa [mul_comm, hmul] using ZMod.val_lt z)
    refine ⟨((z.val / D : ℕ) : ZMod (N / D)), Finset.mem_univ _, ?_⟩
    rw [ZMod.val_natCast_of_lt hq_lt, ← hrem, Nat.mod_add_div, ZMod.natCast_zmod_val]

private theorem val_natCast_modEq (M m : ℕ) :
    ((m : ZMod M).val : ℤ) ≡ (m : ℤ) [ZMOD (M : ℤ)] := by
  rw [Int.natCast_modEq_iff, ZMod.val_natCast]
  exact Nat.mod_modEq m M

/-- Uniform cardinality of $s$-reduced congruence fibers: for $s \ge 1$, $n \ge 1$, $d \mid n$, and
$a \in \mathbb{Z}$ with $(a, d^s)_s = 1$,
$|\{m \in \{1, \dots, n^s\} : (m, n^s)_s = 1 \text{ and } m \equiv a \pmod{d^s}\}| =
\Phi_s(n^s) / \Phi_s(d^s)$. -/
theorem card_filter_genGcd_eq_one_and_modEq {s n d : ℕ} (hs : 0 < s) (hn : 0 < n) (hd : d ∣ n)
    {a : ℤ} (ha : intGenGcd s a (d ^ s : ℤ) = 1) :
    ((Finset.Icc 1 (n ^ s)).filter
      fun m ↦ Nat.genGcd s m (n ^ s) = 1 ∧ (m : ℤ) ≡ a [ZMOD (d ^ s : ℤ)]).card =
      ArithmeticFunction.kleeTotient s (n ^ s) / ArithmeticFunction.kleeTotient s (d ^ s) := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hn
  set n₁ := ∏ p ∈ d.primeFactors, p ^ (n.factorization p)
  set n₂ := ∏ p ∈ n.primeFactors \ d.primeFactors, p ^ (n.factorization p)
  have hsub_pf : d.primeFactors ⊆ n.primeFactors := Nat.primeFactors_mono hd hn.ne'
  have hn_mul : n₁ * n₂ = n := by
    rw [mul_comm, Finset.prod_sdiff hsub_pf, ← Nat.prod_factorization_eq_prod_primeFactors,
      Nat.prod_factorization_pow_eq_self hn.ne']
  have hn₁_pos : 0 < n₁ := Finset.prod_pos fun p hp ↦ pow_pos (Nat.pos_of_mem_primeFactors hp) _
  have hn₂_pos : 0 < n₂ :=
    Finset.prod_pos fun p hp ↦ pow_pos (Nat.pos_of_mem_primeFactors (Finset.sdiff_subset hp)) _
  have hcop : n₁.Coprime n₂ := by
    rw [Nat.coprime_prod_left_iff]; intro p hp; rw [Nat.coprime_prod_right_iff]; intro q hq
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors (Finset.sdiff_subset hq))).mpr
      fun heq ↦ (Finset.mem_sdiff.mp hq).2 (heq ▸ hp)).pow _ _
  have hd_dvd_n₁ : d ∣ n₁ := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hd_pos.ne',
      Nat.prod_factorization_eq_prod_primeFactors]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun p _ ↦
      pow_dvd_pow p ((Nat.factorization_le_iff_dvd hd_pos.ne' hn.ne').mpr hd p)
  have hpf_n₁ : n₁.primeFactors = d.primeFactors := by
    refine Finset.Subset.antisymm (fun p hp ↦ ?_) (Nat.primeFactors_mono hd_dvd_n₁ hn₁_pos.ne')
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    obtain ⟨q, hq_mem, hq_dvd⟩ := hp_prime.prime.exists_mem_finset_dvd
      (Nat.dvd_of_mem_primeFactors hp)
    have hqp : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime
      (Nat.prime_of_mem_primeFactors hq_mem)).mp (hp_prime.dvd_of_dvd_pow hq_dvd)
    exact hqp ▸ hq_mem
  have : NeZero (n₁ ^ s) := ⟨(pow_pos hn₁_pos s).ne'⟩
  have : NeZero (n₂ ^ s) := ⟨(pow_pos hn₂_pos s).ne'⟩
  let φ : ℕ → ZMod (n₁ ^ s) × ZMod (n₂ ^ s) := fun m ↦ ((m : ZMod (n₁ ^ s)), (m : ZMod (n₂ ^ s)))
  have hinj : Set.InjOn φ (Finset.Icc 1 (n ^ s)) := by
    intro m₁ hm₁ m₂ hm₂ h
    simp only [Finset.coe_Icc, Set.mem_Icc] at hm₁ hm₂
    have hm1 : m₁ ≡ m₂ [MOD n₁ ^ s] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (Prod.mk.inj h).1
    have hm2 : m₁ ≡ m₂ [MOD n₂ ^ s] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (Prod.mk.inj h).2
    have hmn : (m₁ : ℤ) ≡ (m₂ : ℤ) [ZMOD ((n ^ s : ℕ) : ℤ)] := by
      rw [← hn_mul, mul_pow, Int.natCast_modEq_iff]
      exact (Nat.modEq_and_modEq_iff_modEq_mul (hcop.pow s s)).mp ⟨hm1, hm2⟩
    rw [Int.modEq_iff_dvd] at hmn
    have hzero := Nat.eq_zero_of_dvd_of_lt (Int.ofNat_dvd_left.mp hmn) (by omega)
    omega
  have himg : (Finset.Icc 1 (n ^ s)).image φ = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_image_of_injOn hinj, Finset.card_univ, Fintype.card_prod, ZMod.card, ZMod.card,
      Nat.card_Icc, ← mul_pow, hn_mul]
    have hpos := pow_pos hn s; omega
  have hbij :
      ((Finset.Icc 1 (n ^ s)).filter
        fun m ↦ Nat.genGcd s m (n ^ s) = 1 ∧ (m : ℤ) ≡ a [ZMOD (d ^ s : ℤ)]).card =
      ((Finset.univ : Finset (ZMod (n₁ ^ s))).filter
          fun z₁ ↦ (z₁.val : ℤ) ≡ a [ZMOD (d ^ s : ℤ)]).card *
        ((Finset.univ : Finset (ZMod (n₂ ^ s))).filter
          fun z₂ ↦ intGenGcd s (z₂.val : ℤ) (n₂ ^ s : ℤ) = 1).card := by
    rw [← Finset.card_product]
    refine Finset.card_bij (fun m _ ↦ φ m) ?_ (fun _ hm₁ _ hm₂ h ↦ hinj
      (Finset.mem_filter.mp hm₁).1 (Finset.mem_filter.mp hm₂).1 h) ?_
    · intro m hm
      rw [Finset.mem_filter] at hm
      have hm_n₁ : (((m : ZMod (n₁ ^ s)).val : ℤ)) ≡ (m : ℤ) [ZMOD (n₁ ^ s : ℤ)] := by
        simpa using val_natCast_modEq (n₁ ^ s) m
      have hm_n₂ : (((m : ZMod (n₂ ^ s)).val : ℤ)) ≡ (m : ℤ) [ZMOD (n₂ ^ s : ℤ)] := by
        simpa using val_natCast_modEq (n₂ ^ s) m
      have hm_d := hm_n₁.of_dvd (pow_dvd_pow_of_dvd (Int.ofNat_dvd.mpr hd_dvd_n₁) s)
      have hz₂ : intGenGcd s ((m : ZMod (n₂ ^ s)).val : ℤ) (n₂ ^ s : ℤ) = 1 := by
        rw [intGenGcd_eq_of_modEq hs hm_n₂, intGenGcd_pow_eq_one_iff_forall_primeFactors hs hn₂_pos]
        have hgn : intGenGcd s (m : ℤ) (n ^ s : ℤ) = 1 := by
          rw [← Nat.cast_pow, intGenGcd_natCast]
          exact hm.2.1
        intro p hp
        exact (intGenGcd_pow_eq_one_iff_forall_primeFactors hs hn _).mp hgn p
          (Nat.primeFactors_mono ⟨n₁, by rw [← hn_mul, mul_comm]⟩ hn.ne' hp)
      exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm_d.trans hm.2.2⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz₂⟩⟩
    · rintro ⟨w₁, w₂⟩ hw
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hw
      obtain ⟨m, hm_Icc, hφ⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_univ (w₁, w₂))
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hφ
      have hm_n₁ : (((m : ZMod (n₁ ^ s)).val : ℤ)) ≡ (m : ℤ) [ZMOD (n₁ ^ s : ℤ)] := by
        simpa using val_natCast_modEq (n₁ ^ s) m
      have hm_n₂ : (((m : ZMod (n₂ ^ s)).val : ℤ)) ≡ (m : ℤ) [ZMOD (n₂ ^ s : ℤ)] := by
        simpa using val_natCast_modEq (n₂ ^ s) m
      have hm_d := hm_n₁.of_dvd (pow_dvd_pow_of_dvd (Int.ofNat_dvd.mpr hd_dvd_n₁) s)
      refine ⟨m, Finset.mem_filter.mpr ⟨hm_Icc, ?_, hm_d.symm.trans hw.1.2⟩, rfl⟩
      rw [← intGenGcd_natCast, Nat.cast_pow, intGenGcd_pow_eq_one_iff_forall_primeFactors hs hn]
      have hg₁ : intGenGcd s (m : ℤ) (n₁ ^ s : ℤ) = 1 := by
        rw [← intGenGcd_eq_of_modEq hs hm_n₁,
          intGenGcd_pow_eq_one_iff_forall_primeFactors hs hn₁_pos, hpf_n₁,
          ← intGenGcd_pow_eq_one_iff_forall_primeFactors hs hd_pos,
          intGenGcd_eq_of_modEq hs hw.1.2]
        exact ha
      have hg₂ : intGenGcd s (m : ℤ) (n₂ ^ s : ℤ) = 1 := by
        rw [← intGenGcd_eq_of_modEq hs hm_n₂]; exact hw.2.2
      intro p hp
      have hpf_u : n.primeFactors = n₁.primeFactors ∪ n₂.primeFactors := by
        rw [← hn_mul, Nat.primeFactors_mul hn₁_pos.ne' hn₂_pos.ne']
      rcases Finset.mem_union.mp (hpf_u ▸ hp) with hp₁ | hp₂
      · exact (intGenGcd_pow_eq_one_iff_forall_primeFactors hs hn₁_pos _).mp hg₁ p hp₁
      · exact (intGenGcd_pow_eq_one_iff_forall_primeFactors hs hn₂_pos _).mp hg₂ p hp₂
  have hcard1 :
      ((Finset.univ : Finset (ZMod (n₁ ^ s))).filter
        fun z₁ ↦ (z₁.val : ℤ) ≡ a [ZMOD (d ^ s : ℤ)]).card = (n₁ / d) ^ s := by
    have hdvd_pow : d ^ s ∣ n₁ ^ s := pow_dvd_pow_of_dvd hd_dvd_n₁ s
    have hdiv_pow : n₁ ^ s / d ^ s = (n₁ / d) ^ s := by
      have : (n₁ / d) ^ s * d ^ s = n₁ ^ s := by
        rw [← mul_pow, mul_comm, Nat.mul_div_cancel' hd_dvd_n₁]
      rw [← this, Nat.mul_div_cancel _ (pow_pos hd_pos s)]
    simpa [Nat.cast_pow, hdiv_pow] using card_zmod_modEq_fiber (pow_pos hn₁_pos s) hdvd_pow a
  have hcard2 :
      ((Finset.univ : Finset (ZMod (n₂ ^ s))).filter
        fun z₂ ↦ intGenGcd s (z₂.val : ℤ) (n₂ ^ s : ℤ) = 1).card =
        ArithmeticFunction.kleeTotient s (n₂ ^ s) := by
    have hM₂ : IsCompleteResidueSystem (n₂ ^ s) (Finset.Icc 1 (n₂ ^ s : ℤ)) := by
      rw [← Nat.cast_pow]; exact isCompleteResidueSystem_Icc_one (pow_pos hn₂_pos s)
    rw [← card_sReducedResidueSystem_eq_zmod hs hn₂_pos hM₂,
      ← cohenTotient_apply_of_ne_zero hn₂_pos.ne', cohenTotient_eq_kleeTotient_pow]
  have hquot_n₁ :
      ArithmeticFunction.kleeTotient s (n₁ ^ s) =
        (n₁ / d) ^ s * ArithmeticFunction.kleeTotient s (d ^ s) := by
    apply Nat.cast_injective (R := ℚ)
    rw [Nat.cast_mul, Nat.cast_pow, ← cohenTotient_eq_kleeTotient_pow,
      ← cohenTotient_eq_kleeTotient_pow, cast_cohenTotient_eq_pow_mul_prod hs hn₁_pos,
      cast_cohenTotient_eq_pow_mul_prod hs hd_pos, hpf_n₁, ← mul_assoc, ← mul_pow,
      ← Nat.cast_mul, mul_comm (n₁ / d) d, Nat.mul_div_cancel' hd_dvd_n₁]
  have htot_mul :
      ArithmeticFunction.kleeTotient s (n ^ s) =
        ((n₁ / d) ^ s * ArithmeticFunction.kleeTotient s (n₂ ^ s)) *
          ArithmeticFunction.kleeTotient s (d ^ s) := by
    rw [← hn_mul, mul_pow,
      (ArithmeticFunction.isMultiplicative_kleeTotient hs).map_mul_of_coprime (hcop.pow s s),
      hquot_n₁]
    ring
  rw [hbij, hcard1, hcard2, htot_mul,
    Nat.mul_div_cancel _ (ArithmeticFunction.kleeTotient_pos hs (pow_pos hd_pos s))]

/-- Specialization of `card_filter_genGcd_eq_one_and_modEq` when $(a, n^s)_s = 1$. -/
theorem card_filter_genGcd_eq_one_and_modEq_of_intGenGcd_pow {s n d : ℕ} (hs : 0 < s) (hn : 0 < n)
    (hd : d ∣ n) {a : ℤ} (ha : intGenGcd s a (n ^ s : ℤ) = 1) :
    ((Finset.Icc 1 (n ^ s)).filter
      fun m ↦ Nat.genGcd s m (n ^ s) = 1 ∧ (m : ℤ) ≡ a [ZMOD (d ^ s : ℤ)]).card =
      ArithmeticFunction.kleeTotient s (n ^ s) / ArithmeticFunction.kleeTotient s (d ^ s) := by
  refine card_filter_genGcd_eq_one_and_modEq hs hn hd ?_
  rw [intGenGcd_pow_eq_one_iff_forall_primeFactors hs (Nat.pos_of_dvd_of_pos hd hn)]
  intro p hp
  exact (intGenGcd_pow_eq_one_iff_forall_primeFactors hs hn a).mp ha p
    (Nat.primeFactors_mono hd hn.ne' hp)

/-! ### Exponential bridge and properties `CRS1`–`CRS4` for Cohen–Ramanujan sums -/

/-- Explicit exponential-sum representation of `Complex.cohenRamanujanSum` for $s \ge 1$ and
$r \ge 1$: $c_r^s(n) = \sum_{1 \le h \le r^s,\, (h, r^s)_s = 1} e^{2\pi i n h / r^s}$. -/
theorem cohenRamanujanSum_eq_sum_exp {s r : ℕ} (hs : 0 < s) (hr : 0 < r) (n : ℤ) :
    Complex.cohenRamanujanSum s r n =
      ∑ h ∈ (Finset.Icc 1 (r ^ s)).filter (fun h ↦ Nat.genGcd s h (r ^ s) = 1),
        Complex.exp (2 * ↑Real.pi * Complex.I * (n : ℂ) * (h : ℂ) / ((r ^ s : ℕ) : ℂ)) := by
  rw [Complex.cohenRamanujanSum_def, ite_eq_right (not_or.mpr ⟨hs.ne', hr.ne'⟩)]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [CircleMethod.stdExp_def]
  congr 1
  push_cast
  ring

/-- Möbius-divisor formula for `Complex.cohenRamanujanSum`: for $s \ge 1$, $r \ge 1$, and
$n \in \mathbb{Z}$, $c_r^s(n) = \sum_{d \mid r,\, d^s \mid n} \mu(r / d)\,d^s$. -/
theorem cohenRamanujanSum_eq_sum_divisors {s r : ℕ} (hs : 0 < s) (hr : 0 < r) (n : ℤ) :
    Complex.cohenRamanujanSum s r n =
      ∑ d ∈ r.divisors.filter (fun d ↦ ((d ^ s : ℕ) : ℤ) ∣ n),
        (μ (r / d) : ℂ) * ((d ^ s : ℕ) : ℂ) := by
  rw [Complex.cohenRamanujanSum_eq_int, Int.cohenRamanujanSum_def,
    ite_eq_right (not_or.mpr ⟨hs.ne', hr.ne'⟩)]
  push_cast
  rfl

private def cohenHolderArith (s : ℕ) (n : ℤ) : ArithmeticFunction ℤ where
  toFun r :=
    if r = 0 then 0
    else
      let d := r / nthRootPart s (Int.gcd n (r ^ s : ℤ))
      μ d * ((ArithmeticFunction.kleeTotient s (r ^ s) /
        ArithmeticFunction.kleeTotient s (d ^ s) : ℕ) : ℤ)
  map_zero' := rfl

private lemma isMultiplicative_cohenHolderArith {s : ℕ} (hs : 0 < s) (n : ℤ) :
    (cohenHolderArith s n).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨?_, fun {r₁ r₂} hr₁ hr₂ hcop ↦ ?_⟩
  · simp only [cohenHolderArith, ArithmeticFunction.coe_mk, one_ne_zero, ↓reduceIte, one_pow,
      Nat.cast_one, Int.gcd_one_right, nthRootPart_one_right hs, Nat.div_self one_pos,
      ArithmeticFunction.moebius_apply_one, ArithmeticFunction.kleeTotient_one_right hs, mul_one]
  have hr₁_pos : 0 < r₁ := Nat.pos_of_ne_zero hr₁
  have hr₂_pos : 0 < r₂ := Nat.pos_of_ne_zero hr₂
  set δ₁ := nthRootPart s (Int.gcd n (r₁ ^ s : ℤ))
  set δ₂ := nthRootPart s (Int.gcd n (r₂ ^ s : ℤ))
  have hδ₁_dvd : δ₁ ∣ r₁ :=
    Nat.dvd_of_mem_divisors (nthRootPart_gcd_pow_mem_divisors hs hr₁_pos n)
  have hδ₂_dvd : δ₂ ∣ r₂ :=
    Nat.dvd_of_mem_divisors (nthRootPart_gcd_pow_mem_divisors hs hr₂_pos n)
  have hpow_cop : (r₁ ^ s).Coprime (r₂ ^ s) := hcop.pow s s
  have hg_cop : (Int.gcd n (r₁ ^ s : ℤ)).Coprime (Int.gcd n (r₂ ^ s : ℤ)) :=
    hpow_cop.coprime_dvd_left (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right n _))
      |>.coprime_dvd_right (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right n _))
  have hgcd_mul :
      Int.gcd n (((r₁ * r₂) ^ s : ℕ) : ℤ) = Int.gcd n (r₁ ^ s : ℤ) * Int.gcd n (r₂ ^ s : ℤ) := by
    rw [mul_pow, Int.gcd_def, Int.gcd_def, Int.gcd_def, Int.natAbs_natCast,
      Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_natCast]
    exact hpow_cop.gcd_mul n.natAbs
  have hδ_mul : nthRootPart s (Int.gcd n (((r₁ * r₂) ^ s : ℕ) : ℤ)) = δ₁ * δ₂ := by
    rw [hgcd_mul, nthRootPart_mul_of_coprime hg_cop hs]
  set d₁ := r₁ / δ₁; set d₂ := r₂ / δ₂
  have hd₁_dvd : d₁ ∣ r₁ := Nat.div_dvd_of_dvd hδ₁_dvd
  have hd₂_dvd : d₂ ∣ r₂ := Nat.div_dvd_of_dvd hδ₂_dvd
  have hd_cop : d₁.Coprime d₂ := hcop.coprime_dvd_left hd₁_dvd |>.coprime_dvd_right hd₂_dvd
  have hd_mul : (r₁ * r₂) / nthRootPart s (Int.gcd n (((r₁ * r₂) ^ s : ℕ) : ℤ)) = d₁ * d₂ := by
    rw [hδ_mul, Nat.div_mul_div_comm hδ₁_dvd hδ₂_dvd]
  have hk_r : ArithmeticFunction.kleeTotient s ((r₁ * r₂) ^ s) =
      ArithmeticFunction.kleeTotient s (r₁ ^ s) * ArithmeticFunction.kleeTotient s (r₂ ^ s) := by
    rw [mul_pow]
    exact (ArithmeticFunction.isMultiplicative_kleeTotient hs).map_mul_of_coprime hpow_cop
  have hk_d : ArithmeticFunction.kleeTotient s ((d₁ * d₂) ^ s) =
      ArithmeticFunction.kleeTotient s (d₁ ^ s) * ArithmeticFunction.kleeTotient s (d₂ ^ s) := by
    rw [mul_pow]
    exact (ArithmeticFunction.isMultiplicative_kleeTotient hs).map_mul_of_coprime (hd_cop.pow s s)
  have hdiv₁ := kleeTotient_pow_dvd_of_dvd hs hd₁_dvd
  have hdiv₂ := kleeTotient_pow_dvd_of_dvd hs hd₂_dvd
  dsimp only [cohenHolderArith, ArithmeticFunction.coe_mk]
  rw [ite_eq_right hr₁, ite_eq_right hr₂, ite_eq_right (mul_ne_zero hr₁ hr₂)]
  simp only [Nat.cast_pow] at hd_mul ⊢
  rw [hd_mul, hk_r, hk_d, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hd_cop,
    ← Nat.div_mul_div_comm hdiv₁ hdiv₂]
  push_cast; ring

private def intCohenRamanujanArith (s : ℕ) (n : ℤ) : ArithmeticFunction ℤ where
  toFun r := Int.cohenRamanujanSum s r n
  map_zero' := Int.cohenRamanujanSum_zero_right s n

private lemma isMultiplicative_intCohenRamanujanArith {s : ℕ} (hs : 0 < s) (n : ℤ) :
    (intCohenRamanujanArith s n).IsMultiplicative :=
  ⟨Int.cohenRamanujanSum_one_middle hs n, fun hcop ↦ Int.cohenRamanujanSum_mul_of_coprime hcop n⟩

private lemma intCohenRamanujanArith_prime_pow {s : ℕ} (hs : 0 < s) (n : ℤ) {p : ℕ}
    (hp : p.Prime) (k : ℕ) :
    intCohenRamanujanArith s n (p ^ k) = cohenHolderArith s n (p ^ k) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [pow_zero, (isMultiplicative_intCohenRamanujanArith hs n).map_one,
      (isMultiplicative_cohenHolderArith hs n).map_one]
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
  have hpk_ne : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
  have hgcd_dvd : Int.gcd n (((p ^ k) ^ s : ℕ) : ℤ) ∣ p ^ (k * s) := by
    rw [← pow_mul]; exact Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right n _)
  obtain ⟨m, hm_le, hgcd_eq⟩ := (Nat.dvd_prime_pow hp).mp hgcd_dvd
  set j := m / s
  have hj_le : j ≤ k := Nat.div_le_of_le_mul (by rwa [mul_comm])
  have hδ_eq : nthRootPart s (Int.gcd n ((p ^ k : ℤ) ^ s)) = p ^ j := by
    rw [show Int.gcd n ((p ^ k : ℤ) ^ s) = p ^ m by simpa [Nat.cast_pow] using hgcd_eq,
      nthRootPart_prime_pow hp hs m]
  have hdvd_iff : ∀ e : ℕ, e ≤ k → ((((p ^ e) ^ s : ℕ) : ℤ) ∣ n ↔ e ≤ j) := fun e hek ↦ by
    have he_pow_dvd : p ^ (e * s) ∣ p ^ (k * s) := Nat.pow_dvd_pow p (Nat.mul_le_mul_right s hek)
    rw [← pow_mul, Int.ofNat_dvd_left]
    have hgcd_nat : n.natAbs.gcd (p ^ (k * s)) = p ^ m := by rwa [← pow_mul] at hgcd_eq
    refine ⟨fun h ↦ (Nat.le_div_iff_mul_le hs).mpr
      ((Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp (hgcd_nat ▸ Nat.dvd_gcd h he_pow_dvd)),
      fun hej ↦ (hgcd_nat ▸ Nat.pow_dvd_pow p ((Nat.le_div_iff_mul_le hs).mp hej)).trans
        (Nat.gcd_dvd_left _ _)⟩
  have hlhs : intCohenRamanujanArith s n (p ^ k) =
      ∑ e ∈ Finset.range (j + 1), μ (p ^ (k - e)) * (p ^ e : ℤ) ^ s := by
    change Int.cohenRamanujanSum s (p ^ k) n = _
    rw [Int.cohenRamanujanSum_def, ite_eq_right (not_or.mpr ⟨hs.ne', hpk_ne⟩),
      Finset.sum_filter, Nat.sum_divisors_prime_pow hp]
    have hsub : Finset.range (j + 1) ⊆ Finset.range (k + 1) :=
      Finset.range_mono (Nat.succ_le_succ hj_le)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun e he ↦ ?_
      have hej : e ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
      have hek : e ≤ k := hej.trans hj_le
      rw [ite_eq_left ((hdvd_iff e hek).mpr hej), Nat.pow_div hek hp.pos, Nat.cast_pow,
        Nat.cast_pow]
    · intro e he hnot
      have hek : e ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
      have hnej : ¬ e ≤ j := fun h ↦ hnot (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr h))
      rw [ite_eq_right (mt (hdvd_iff e hek).mp hnej)]
  have hkt_eval : ∀ r : ℕ, 0 < r →
      ArithmeticFunction.kleeTotient s ((p ^ r) ^ s) = p ^ (s * (r - 1)) * (p ^ s - 1) :=
    fun r hr0 ↦ by
      rw [← cohenTotient_eq_kleeTotient_pow, cohenTotient_apply_prime_pow hs hp hr0.ne']
  have hkt1 : ArithmeticFunction.kleeTotient s (p ^ s) = p ^ s - 1 := by
    simpa using hkt_eval 1 one_pos
  have hrhs : cohenHolderArith s n (p ^ k) =
      μ (p ^ (k - j)) * ((ArithmeticFunction.kleeTotient s ((p ^ k) ^ s) /
        ArithmeticFunction.kleeTotient s ((p ^ (k - j)) ^ s) : ℕ) : ℤ) := by
    simp only [cohenHolderArith, ArithmeticFunction.coe_mk, ite_eq_right hpk_ne, Nat.cast_pow,
      hδ_eq, Nat.pow_div hj_le hp.pos]
  rw [hlhs, hrhs]
  have hps_pos : 0 < p ^ s - 1 := Nat.sub_pos_of_lt (one_lt_pow₀ hp.one_lt hs.ne')
  rcases Nat.lt_or_eq_of_le hj_le with hj_lt | rfl
  · have hj1_le : j + 1 ≤ k := hj_lt
    rcases Nat.lt_or_eq_of_le hj1_le with hj_lt2 | hk_eq
    · rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega), ite_eq_right (by omega),
        zero_mul]
      refine Finset.sum_eq_zero fun e he ↦ ?_
      have hej : e ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
      rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega), ite_eq_right (by omega),
        zero_mul]
    · subst hk_eq
      rw [Finset.sum_range_succ, Finset.sum_eq_zero]
      · rw [Nat.add_sub_cancel_left, pow_one, ArithmeticFunction.moebius_apply_prime hp,
          hkt_eval (j + 1) (by omega), hkt1, Nat.add_sub_cancel,
          Nat.mul_div_cancel _ hps_pos, zero_add]
        push_cast; rw [← pow_mul, mul_comm j s]
      · intro e he
        have hej : e < j := Finset.mem_range.mp he
        rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega), ite_eq_right (by omega),
          zero_mul]
  · obtain ⟨a, ha⟩ : ∃ a, j = a + 1 := ⟨j - 1, (Nat.sub_add_cancel hk_pos).symm⟩
    rw [ha, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_zero]
    · rw [Nat.sub_self, Nat.add_sub_cancel_left, pow_zero, pow_one,
        ArithmeticFunction.moebius_apply_one, ArithmeticFunction.moebius_apply_prime hp,
        hkt_eval (a + 1) (by omega), Nat.add_sub_cancel, one_pow,
        ArithmeticFunction.kleeTotient_one_right hs, Nat.div_one, zero_add,
        Nat.cast_mul, Nat.cast_sub (Nat.one_le_pow s p hp.pos),
        Nat.cast_pow, Nat.cast_pow, Nat.cast_one, ← pow_mul, ← pow_mul]
      have hmul1 : (a + 1) * s = s * a + s := by ring
      have hmul2 : a * s = s * a := by ring
      rw [hmul1, hmul2, pow_add]; ring
    · intro e he
      have hea : e < a := Finset.mem_range.mp he
      rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega), ite_eq_right (by omega),
        zero_mul]

/-- Cohen–Hölder closed form in integer division form: for $s, r \ge 1$ and $n \in \mathbb{Z}$,
with $d := r / L_s(\gcd(n, r^s))$,
$c_r^{s,\mathbb{Z}}(n) = \mu(d)\,\bigl(\Phi_s(r^s) / \Phi_s(d^s)\bigr)$. -/
theorem intCohenRamanujanSum_eq_holder {s r : ℕ} (hs : 0 < s) (hr : 0 < r) (n : ℤ) :
    Int.cohenRamanujanSum s r n =
      μ (r / nthRootPart s (Int.gcd n (r ^ s : ℤ))) *
        ((ArithmeticFunction.kleeTotient s (r ^ s) /
          ArithmeticFunction.kleeTotient s
            ((r / nthRootPart s (Int.gcd n (r ^ s : ℤ))) ^ s) : ℕ) : ℤ) := by
  have heq : intCohenRamanujanArith s n = cohenHolderArith s n :=
    (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers
      (intCohenRamanujanArith s n)
      (isMultiplicative_intCohenRamanujanArith hs n)
      (cohenHolderArith s n)
      (isMultiplicative_cohenHolderArith hs n)).mpr
      fun p k hp ↦ intCohenRamanujanArith_prime_pow hs n hp k
  have h := DFunLike.congr_fun heq r
  simpa [intCohenRamanujanArith, cohenHolderArith, hr.ne', Nat.cast_pow] using h

/-- Cohen–Hölder product identity in $\mathbb{Z}$: for $s, r \ge 1$ and $n \in \mathbb{Z}$, with
$d := r / L_s(\gcd(n, r^s))$, $c_r^{s,\mathbb{Z}}(n)\,\Phi_s(d^s) = \Phi_s(r^s)\,\mu(d)$. -/
theorem intCohenRamanujanSum_mul_kleeTotient_eq {s r : ℕ} (hs : 0 < s) (hr : 0 < r) (n : ℤ) :
    Int.cohenRamanujanSum s r n *
        (ArithmeticFunction.kleeTotient s
          ((r / nthRootPart s (Int.gcd n (r ^ s : ℤ))) ^ s) : ℤ) =
      (ArithmeticFunction.kleeTotient s (r ^ s) : ℤ) *
        μ (r / nthRootPart s (Int.gcd n (r ^ s : ℤ))) := by
  have hδ_mem := nthRootPart_gcd_pow_mem_divisors hs hr n
  have hd_dvd : r / nthRootPart s (Int.gcd n (r ^ s : ℤ)) ∣ r :=
    Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hδ_mem)
  have hkt_dvd := kleeTotient_pow_dvd_of_dvd hs hd_dvd
  rw [intCohenRamanujanSum_eq_holder hs hr n, mul_assoc, ← Nat.cast_mul,
    Nat.div_mul_cancel hkt_dvd, mul_comm]

private lemma div_nthRootPart_eq_of_pow_eq_div_intGenGcd {s r d : ℕ} (hs : 0 < s) (hr : 0 < r)
    (n : ℤ) (hd : d ^ s = r ^ s / intGenGcd s n (r ^ s : ℤ)) :
    d = r / nthRootPart s (Int.gcd n (r ^ s : ℤ)) := by
  set δ := nthRootPart s (Int.gcd n (r ^ s : ℤ))
  have hδ_mem : δ ∈ r.divisors := nthRootPart_gcd_pow_mem_divisors hs hr n
  have hδ_pos : 0 < δ := Nat.pos_of_mem_divisors hδ_mem
  have hδ_dvd : δ ∣ r := Nat.dvd_of_mem_divisors hδ_mem
  have hgen : intGenGcd s n (r ^ s : ℤ) = δ ^ s := intGenGcd_eq_nthRootPart_gcd_pow hs n _
  have hpow_div : r ^ s / δ ^ s = (r / δ) ^ s := by
    have hmul : (r / δ) ^ s * δ ^ s = r ^ s := by rw [← mul_pow, Nat.div_mul_cancel hδ_dvd]
    rw [← hmul, Nat.mul_div_cancel _ (pow_pos hδ_pos s)]
  rw [hgen, hpow_div] at hd
  exact Nat.pow_left_injective hs.ne' hd

/-- Cohen–Hölder closed form in terms of Klee's totient $\Phi_s$: for $s, r \ge 1$,
$n \in \mathbb{Z}$, and $d \in \mathbb{N}$ satisfying $d^s = r^s / (n, r^s)_s$,
$c_r^s(n) = \Phi_s(r^s)\,\mu(d) / \Phi_s(d^s)$. -/
theorem cohenRamanujanSum_eq_kleeTotient_mul_moebius_div {s r d : ℕ} (hs : 0 < s) (hr : 0 < r)
    (n : ℤ) (hd : d ^ s = r ^ s / intGenGcd s n (r ^ s : ℤ)) :
    Complex.cohenRamanujanSum s r n =
      (ArithmeticFunction.kleeTotient s (r ^ s) : ℂ) * (μ d : ℂ) /
        (ArithmeticFunction.kleeTotient s (d ^ s) : ℂ) := by
  have hd_eq : d = r / nthRootPart s (Int.gcd n (r ^ s : ℤ)) :=
    div_nthRootPart_eq_of_pow_eq_div_intGenGcd hs hr n hd
  have hδ_mem := nthRootPart_gcd_pow_mem_divisors hs hr n
  have hd_pos : 0 < d := hd_eq ▸ Nat.div_pos
    (Nat.le_of_dvd hr (Nat.dvd_of_mem_divisors hδ_mem)) (Nat.pos_of_mem_divisors hδ_mem)
  have hkt_ne : (ArithmeticFunction.kleeTotient s (d ^ s) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ArithmeticFunction.kleeTotient_pos hs (pow_pos hd_pos s)).ne'
  have hZ := congrArg (Int.cast (R := ℂ)) (intCohenRamanujanSum_mul_kleeTotient_eq hs hr n)
  push_cast at hZ
  rw [← Complex.cohenRamanujanSum_eq_int s r n, ← hd_eq] at hZ
  exact eq_div_of_mul_eq hkt_ne hZ

/-- Cohen–Hölder closed form in terms of Cohen's totient $\varphi_s$: for $s, r \ge 1$,
$n \in \mathbb{Z}$, and $d \in \mathbb{N}$ satisfying $d^s = r^s / (n, r^s)_s$,
$c_r^s(n) = \varphi_s(r)\,\mu(d) / \varphi_s(d)$. -/
theorem cohenRamanujanSum_eq_cohenTotient_mul_moebius_div {s r d : ℕ} (hs : 0 < s) (hr : 0 < r)
    (n : ℤ) (hd : d ^ s = r ^ s / intGenGcd s n (r ^ s : ℤ)) :
    Complex.cohenRamanujanSum s r n =
      (cohenTotient s r : ℂ) * (μ d : ℂ) / (cohenTotient s d : ℂ) := by
  rw [cohenTotient_eq_kleeTotient_pow, cohenTotient_eq_kleeTotient_pow]
  exact cohenRamanujanSum_eq_kleeTotient_mul_moebius_div hs hr n hd

/-- Evaluation at $n = 1$: for $s \ge 1$ and every $r \in \mathbb{N}$,
`Complex.cohenRamanujanSum s r 1 = μ r`. -/
theorem cohenRamanujanSum_one_right {s : ℕ} (hs : 0 < s) (r : ℕ) :
    Complex.cohenRamanujanSum s r 1 = (μ r : ℂ) := by
  simpa using Complex.cohenRamanujanSum_isPowerFree (r := r) hs (Nat.isPowerFree_one_right hs)

end Papers.arxiv_2307_00346

end
